module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0CaseBW02

/-!
# Theorem 5: Complete Case (b) Closure of Stratum `core` (`O1SingCell1`, `Dom = ∅`)

This module formalizes **Theorem 5** (`astra_verify_sing1_dom0_report.md` §7,
`sing1_dom0_final_report.md` §5): complete unconditional Case (b) closure on stratum `core`
across ALL dead-face configurations, usable-face configurations, all 4 branches of the
all-unusable space `ann(im J₂)` (degrees `r = 1..6`, dims `2, 9, 17, 17, 9, 2, 0`), Order `r + 2`
closure of the double-vanishing subspace `E_bad4` (Subcases 4A, 4B, and repaired two-equation 4C),
and the final pencil cancellation finish!

## Main Results
1. **Core Renaming Infrastructure & Exact Order-`(r + 2)` Formal-Series Extraction:**
   - `aeval_jacLin_core_eq_rename`: on `core`, every `jacLin (coreJac c)` is a pure variable
     renaming `coreRen c : Fin 7 → Fin 11`, with `coreRen 0` injective.
   - `coeff_hom_succ_succ_aeval_ser_of_pderiv_zero`, `caseB_order_r_succ_succ_of_ser_eq`:
     exact Order-`(r + 2)` formal power-series extraction for multiaffine homogeneous `P_r` whose
     first lag derivatives vanish on `im J_c` (third lower jets drop out identically, and the
     quadratic-quadratic contribution has exact strict-pair form with zero diagonal terms!).
2. **`DF-4` (Face 4 Dead on `core`) & Usable Face 2 (`Sf = {1, 2}, U = {3, 4}`):**
   - `core_df4_subcase_3a`, `core_df4_subcase_3b`, `core_df4_subcase_3c`: projected surjectivity
     exclusions when `w₀₁` or `w₀₂` is alive on `Fam₀`.
   - `core_df4_3d_census_Sf12_U3`, `core_df4_3d_census_Sf1_U23`, `core_df4_3d_kills_H45`:
     all 4 `DF-4 (3d)` families force `H 4 5 = 0`.
   - `core_census_Sf12_U34`, `core_usable_face2_kills_hess`: all 3 usable-face-2 families
     (`r = 1, 2, 3`, dims `1, 2, 1`) force `H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0`.
3. **All Three Faces Unusable (`Sf = {1}, U = {2, 3, 4}`) — Branches 1, 2, 3:**
   - `core_ann_imJ2_pderiv4_eq_zero`: every `P ∈ ann(im J₂)` satisfies `(∂_{l₁} P)(J₂) = 0`
     and vanishes in degrees `r ≥ 7`.
   - `core_ann_imJ2_branch1_kills_hess`, `core_ann_imJ2_branch2_kills_hess`,
     `core_ann_imJ2_branch3_kills_hess`: pure all-degree algebraic kills of Branches 1–3.
4. **Branch 4 (`E_bad4`), Order `r + 2`, and Final Pencil Finish (Theorem 5):**
   - `core_ebad4_canonical_decomp`, `core_ebad4_ell4_ell3_eq_zero`.
   - `core_ebad4_subcase4A_kills_hess`, `core_ebad4_subcase4B_kills_hess`,
     `core_ebad4_subcase4C_kills_hess_or_deg2` (using Astra's repaired two-equation kill at
     `y₀₃₄ = y₀₂₄` and `y₀₂₃ = y₀₁₃`, plus the 1-monomial kill of `T = s₀`).
   - `theorem5_core_caseB_all_unusable_single` and `theorem5_core_caseB_pencil_kills_hess`:
     for two `K`-linearly independent Case (b) pencil members `(A, B)`, unconditionally proves
     `H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

/-! ## Section 1. Core Renaming Infrastructure, `pderiv` Helpers & Order `r + 2` Series Extraction -/

section CoreCaseBInfra

variable {K : Type*} [Field K]

abbrev SerCore (σ : Type*) (R : Type*) [CommSemiring R] := PowerSeries (MvPolynomial σ R)

/-- On stratum `core`, the linear face map `coreJac c` sends each `X i` (`i : Fin 7`) to a
single variable `X (coreRen c i)` (`Fin 11`). -/
def coreRen : Fin 4 → Fin 7 → Fin 11
  | 0 => ![1, 5, 6, 7, 10, 9, 8]
  | 1 => ![2, 5, 8, 9, 10, 9, 8]
  | 2 => ![3, 6, 8, 10, 10, 10, 8]
  | 3 => ![4, 7, 9, 10, 10, 10, 9]

theorem coreRen_0_injective : Function.Injective (coreRen 0) := by decide

private theorem sum_univ_eleven_core {M : Type*} [AddCommMonoid M] (f : Fin 11 → M) :
    (∑ j : Fin 11, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem jacLin_core_eq_X (c : Fin 4) (i : Fin 7) :
    jacLin (coreJac c : Matrix (Fin 7) (Fin 11) K) i = X (coreRen c i) := by
  fin_cases c <;> fin_cases i <;>
    (dsimp only [jacLin, coreRen]; rw [sum_univ_eleven_core];
     dsimp [coreJac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)

theorem aeval_jacLin_core_eq_rename (c : Fin 4) (P : MvPolynomial (Fin 7) K) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) c)) P = MvPolynomial.rename (coreRen c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, jacLin_core_eq_X, MvPolynomial.rename_X]

theorem aeval_core0_injective :
    Function.Injective (fun P : MvPolynomial (Fin 7) K ↦ MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P) := by
  intro P Q h
  dsimp only at h
  rw [aeval_jacLin_core_eq_rename, aeval_jacLin_core_eq_rename] at h
  exact MvPolynomial.rename_injective (coreRen 0) coreRen_0_injective h

theorem aeval_core0_eq_zero_iff (P : MvPolynomial (Fin 7) K) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P = 0 ↔ P = 0 := by
  constructor
  · intro h; exact aeval_core0_injective (by dsimp only; rw [h, map_zero])
  · intro h; rw [h, map_zero]

theorem mem_vars_aeval_core0_iff (P : MvPolynomial (Fin 7) K) (i : Fin 7) :
    coreRen 0 i ∈ (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P).vars ↔ i ∈ P.vars := by
  rw [aeval_jacLin_core_eq_rename]
  constructor
  · intro hmem
    rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 0) P hmem) with ⟨a, ha, heq⟩
    rw [← coreRen_0_injective heq]; exact ha
  · intro hi
    rcases (MvPolynomial.mem_vars_iff_mem_support i).mp hi with ⟨d, hd, hdi⟩
    refine (MvPolynomial.mem_vars_iff_mem_support (coreRen 0 i)).mpr
      ⟨Finsupp.mapDomain (coreRen 0) d, ?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain _ coreRen_0_injective]
      exact MvPolynomial.mem_support_iff.mp hd
    · rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective coreRen_0_injective]
      exact Finsupp.mem_support_iff.mp hdi

theorem notMem_vars_aeval_core (c : Fin 4) (P : MvPolynomial (Fin 7) K) (j : Fin 11)
    (hj : ∀ i : Fin 7, coreRen c i ≠ j) :
    j ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) c)) P).vars := by
  rw [aeval_jacLin_core_eq_rename]
  intro hmem
  rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen c) P hmem) with ⟨i, _, hi⟩
  exact hj i hi

/-- Instant left-inverse injectivity on `core`: if `vars P ⊆ S` and `g : Fin 11 → MvPolynomial (Fin 7) K`
satisfies `g (coreRen c i) = X i` for all `i ∈ S`, then `aeval (jacLin (coreJac c)) P = 0 → P = 0`! -/
theorem eq_zero_of_aeval_core_eq_zero_of_injOn {c : Fin 4} {S : Finset (Fin 7)}
    {P : MvPolynomial (Fin 7) K} (hvars : ∀ i, i ∈ P.vars → i ∈ S)
    (g : Fin 11 → MvPolynomial (Fin 7) K) (hg : ∀ i ∈ S, g (coreRen c i) = X i)
    (hzero : MvPolynomial.aeval (jacLin (coreJac (K := K) c)) P = 0) : P = 0 := by
  have hback : MvPolynomial.aeval g (MvPolynomial.aeval (jacLin (coreJac (K := K) c)) P) = P := by
    rw [aeval_jacLin_core_eq_rename, MvPolynomial.aeval_rename]
    have hcomp : ∀ Q : MvPolynomial (Fin 7) K, (∀ i ∈ Q.vars, i ∈ S) →
        MvPolynomial.aeval (g ∘ coreRen c) Q = Q := by
      intro Q hQ
      rw [Q.as_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, aeval_C, algebraMap_eq]
      congr 1
      dsimp only [Finsupp.prod]
      rw [map_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiS : i ∈ S := hQ i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩)
      rw [map_pow, aeval_X, Function.comp_apply, hg i hiS]
    exact hcomp P hvars
  rw [← hback, hzero, map_zero]

theorem pderiv_eq_zero_of_notMem_vars {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {i : σ} (hi : i ∉ P.vars) : pderiv i P = 0 := by
  ext d
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hc : P.coeff (d + Finsupp.single i 1) = 0 := by
    by_contra hne
    exact hi ((MvPolynomial.mem_vars_iff_mem_support i).mpr
      ⟨d + Finsupp.single i 1, MvPolynomial.mem_support_iff.mpr hne, by rw [Finsupp.mem_support_iff]; simp⟩)
  rw [hc, zero_mul]

theorem mem_vars_of_pderiv_ne_zero {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {i : σ} (h : pderiv i P ≠ 0) : i ∈ P.vars := by
  by_contra hnot
  exact h (pderiv_eq_zero_of_notMem_vars hnot)

theorem pderiv_ne_zero_of_mem_vars [CharZero K] {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {i : σ} (hi : i ∈ P.vars) : pderiv i P ≠ 0 := by
  rcases (MvPolynomial.mem_vars_iff_mem_support i).mp hi with ⟨d, hd, hdi⟩
  have hdi_pos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi)
  intro h0
  have hc := congrArg (fun f : MvPolynomial σ K ↦ f.coeff (d - Finsupp.single i 1)) h0
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
    ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji; simp; omega
    · simp [Ne.symm hji]
  rw [hadd] at hc
  have hcast : (((d - Finsupp.single i 1 : σ →₀ ℕ) i) : K) + 1 = (d i : K) := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    have : d i - 1 + 1 = d i := by omega
    exact_mod_cast this
  rw [hcast] at hc
  rcases mul_eq_zero.mp hc with hP0 | hnat0
  · exact MvPolynomial.mem_support_iff.mp hd hP0
  · exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdi_pos)) hnat0

/-- Factoring `coreRen 2` and `coreRen 3` through each other and through `coreRen 1`. -/
theorem aeval_core2_eq_rename_core3 (P : MvPolynomial (Fin 7) K) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P =
      MvPolynomial.rename ![0, 1, 2, 3, 3, 5, 6, 6, 8, 8, 10]
        (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P) := by
  rw [aeval_jacLin_core_eq_rename, aeval_jacLin_core_eq_rename, MvPolynomial.rename_rename]
  have hcomp : (![0, 1, 2, 3, 3, 5, 6, 6, 8, 8, 10] : Fin 11 → Fin 11) ∘ coreRen 3 = coreRen 2 := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]

theorem aeval_core3_eq_rename_core2 (P : MvPolynomial (Fin 7) K) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P =
      MvPolynomial.rename ![0, 1, 2, 4, 4, 5, 7, 7, 9, 9, 10]
        (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P) := by
  rw [aeval_jacLin_core_eq_rename, aeval_jacLin_core_eq_rename, MvPolynomial.rename_rename]
  have hcomp : (![0, 1, 2, 4, 4, 5, 7, 7, 9, 9, 10] : Fin 11 → Fin 11) ∘ coreRen 2 = coreRen 3 := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]

theorem aeval_core3_eq_rename_core1 (P : MvPolynomial (Fin 7) K) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P =
      MvPolynomial.rename ![0, 1, 4, 3, 4, 7, 6, 7, 9, 10, 10]
        (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P) := by
  rw [aeval_jacLin_core_eq_rename, aeval_jacLin_core_eq_rename, MvPolynomial.rename_rename]
  have hcomp : (![0, 1, 4, 3, 4, 7, 6, 7, 9, 10, 10] : Fin 11 → Fin 11) ∘ coreRen 1 = coreRen 3 := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]

theorem aeval_core2_eq_rename_core1 (P : MvPolynomial (Fin 7) K) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P =
      MvPolynomial.rename ![0, 1, 3, 3, 4, 6, 6, 7, 8, 10, 10]
        (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P) := by
  rw [aeval_jacLin_core_eq_rename, aeval_jacLin_core_eq_rename, MvPolynomial.rename_rename]
  have hcomp : (![0, 1, 3, 3, 4, 6, 6, 7, 8, 10, 10] : Fin 11 → Fin 11) ∘ coreRen 1 = coreRen 2 := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]

theorem aeval_core2_eq_zero_iff_core3 (P : MvPolynomial (Fin 7) K) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P = 0 ↔
    MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P = 0 := by
  constructor
  · intro h; rw [aeval_core3_eq_rename_core2, h, map_zero]
  · intro h; rw [aeval_core2_eq_rename_core3, h, map_zero]

theorem aeval_core3_eq_zero_of_core1 {P : MvPolynomial (Fin 7) K}
    (h : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P = 0) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P = 0 := by
  rw [aeval_core3_eq_rename_core1, h, map_zero]

theorem aeval_core2_eq_zero_of_core1 {P : MvPolynomial (Fin 7) K}
    (h : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P = 0) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P = 0 := by
  rw [aeval_core2_eq_rename_core1, h, map_zero]

/-- If `P` is multiaffine and `j` has a unique preimage `i₀` under `f`, then
`rename f P` has `degreeOf j ≤ 1`. -/
theorem degreeOf_rename_le_one_of_unique_preimage {P : MvPolynomial (Fin 7) K}
    (hMA : IsMultiaffine P) (f : Fin 7 → Fin 11) (j : Fin 11) (i₀ : Fin 7)
    (huniq : ∀ i : Fin 7, f i = j → i = i₀) :
    (MvPolynomial.rename f P).degreeOf j ≤ 1 := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  rw [P.as_sum, map_sum] at hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
  have hex : ∃ m ∈ P.support, (MvPolynomial.rename f (monomial m (P.coeff m))).coeff d ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hd (Finset.sum_eq_zero fun m hm ↦ hnone m hm)
  rcases hex with ⟨m, hm, hmc⟩
  rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial] at hmc
  split_ifs at hmc with hdm
  · subst hdm
    rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
    have hle : (∑ i ∈ m.support, (Finsupp.single (f i) (m i)) j) ≤ m i₀ := by
      calc (∑ i ∈ m.support, (Finsupp.single (f i) (m i)) j)
          ≤ ∑ i : Fin 7, (Finsupp.single (f i) (m i)) j :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        _ = (Finsupp.single (f i₀) (m i₀)) j := by
            rw [Finset.sum_eq_single i₀]
            · intro i _ hi
              rw [Finsupp.single_eq_of_ne (fun h ↦ hi (huniq i h.symm))]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
        _ ≤ m i₀ := by
            simp only [Finsupp.single_apply]; split_ifs <;> omega
    have hm_le : m i₀ ≤ 1 := MvPolynomial.degreeOf_le_iff.mp (hMA i₀) m hm
    omega
  · exact absurd rfl hmc

/-- If `P` is multiaffine and `j` has a unique preimage `i₀` under `coreRen c`, then
`aeval (jacLin (coreJac c)) P` has `degreeOf j ≤ 1` (so `pderiv j (pderiv j _) = 0`). -/
theorem degreeOf_aeval_core_le_one {c : Fin 4} {P : MvPolynomial (Fin 7) K}
    (hMA : IsMultiaffine P) (j : Fin 11) (i₀ : Fin 7)
    (huniq : ∀ i : Fin 7, coreRen c i = j → i = i₀) :
    (MvPolynomial.aeval (jacLin (coreJac (K := K) c)) P).degreeOf j ≤ 1 := by
  rw [aeval_jacLin_core_eq_rename]
  exact degreeOf_rename_le_one_of_unique_preimage hMA (coreRen c) j i₀ huniq

/-- Exact `pderiv` of `lowerQuad H m` at any source variable `j : Fin 11` absent from `lowVarIdx m`! -/
theorem pderiv_lowerQuad_eq_zero_of_none (H : Fin 7 → Fin 7 → K) (m : Fin 4) (j : Fin 11)
    (hnone : lowVarSlot m j = none) :
    pderiv j (lowerQuad H m) = 0 := by
  have hne : ∀ a : Fin 7, lowVarIdx m a ≠ j := fun a ha ↦ by
    have hsome : lowVarSlot m (lowVarIdx m a) = some a := by fin_cases m <;> fin_cases a <;> rfl
    rw [ha, hnone] at hsome; cases hsome
  dsimp only [lowerQuad]
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  split_ifs
  · simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (hne _)]
  · simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (hne _)]
  · exact map_zero _

private theorem lowerQuad_isHomogeneous (H : Fin 7 → Fin 7 → K) (m : Fin 4) :
    (lowerQuad H m).IsHomogeneous 2 := by
  dsimp only [lowerQuad]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦ ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ ↦ ?_
  split_ifs
  · simpa using ((MvPolynomial.isHomogeneous_C (Fin 11) _).mul (MvPolynomial.isHomogeneous_X K (lowVarIdx m a))).mul
      (MvPolynomial.isHomogeneous_X K (lowVarIdx m b))
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 11) _).mul ((MvPolynomial.isHomogeneous_X K (lowVarIdx m a)).pow 2)
  · exact MvPolynomial.isHomogeneous_zero (Fin 11) K 2

/-- Exact `pderiv` of `lowerQuad H m` at `lowVarIdx m a` (for any symmetric `H` over `CharZero K`):
`pderiv (lowVarIdx m a) (lowerQuad H m) = ∑ b : Fin 7, C (H a b) * X (lowVarIdx m b)`! -/
theorem pderiv_lowerQuad_slot [CharZero K] (H : Fin 7 → Fin 7 → K) (hSym : ∀ i j, H i j = H j i)
    (m : Fin 4) (a : Fin 7) :
    pderiv (lowVarIdx m a) (lowerQuad H m) =
      ∑ b : Fin 7, C (H a b) * X (lowVarIdx m b) := by
  have hinj := lowVarIdx_injective m
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  ext d
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_sum]
  by_cases hsum1 : ∑ j : Fin 11, d j = 1
  · have hex : ∃ k : Fin 11, d = Finsupp.single k 1 := by
      have hne : d ≠ 0 := fun h0 ↦ by simp [h0] at hsum1
      obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hk1 : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
      have hle : d k ≤ 1 := by
        rw [← hsum1]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      have hdk : d k = 1 := le_antisymm hle hk1
      refine ⟨k, ?_⟩
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [hdk]
      · rw [Finsupp.single_eq_of_ne hjk]
        by_contra hdj
        have hpos : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr hdj
        have hpair : d k + d j ≤ ∑ i : Fin 11, d i :=
          Finset.add_le_sum (s := Finset.univ) (f := fun i ↦ d i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ k) (Finset.mem_univ j) (Ne.symm hjk)
        omega
    rcases hex with ⟨k, rfl⟩
    by_cases hk : k = lowVarIdx m a
    · subst hk
      have h2eq : Finsupp.single (lowVarIdx m a) 1 + Finsupp.single (lowVarIdx m a) 1 =
          mon11 (fun j ↦ if j = lowVarIdx m a then 2 else 0) := by
        ext j; simp only [Finsupp.add_apply, Finsupp.single_apply, mon11_apply]
        split_ifs <;> omega
      rw [h2eq, coeff_lowerQuad_mon11_sq H m _ (lowVarIdx m a) (by intro j; simp)]
      have hslot : lowVarSlot m (lowVarIdx m a) = some a := by fin_cases m <;> fin_cases a <;> rfl
      rw [hslot]
      dsimp only
      simp only [Finsupp.single_eq_same, Nat.cast_one]
      have hR : (∑ b : Fin 7, (C (H a b) * X (lowVarIdx m b) : MvPolynomial (Fin 11) K).coeff
          (Finsupp.single (lowVarIdx m a) 1)) = H a a := by
        rw [Finset.sum_eq_single a]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
        · intro b _ hba
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
            ite_eq_right (fun h ↦ hba (hinj (Finsupp.single_left_injective (by norm_num) h))), mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
      rw [hR]; field_simp; ring
    · have hne_eq : Finsupp.single k 1 + Finsupp.single (lowVarIdx m a) 1 =
          mon11 (fun j ↦ (if j = k then 1 else 0) + (if j = lowVarIdx m a then 1 else 0)) := by
        ext j; simp only [Finsupp.add_apply, Finsupp.single_apply, mon11_apply]
        split_ifs <;> omega
      rw [hne_eq, coeff_lowerQuad_mon11_ne H hSym m _ k (lowVarIdx m a) hk
        (by intro j; simp)]
      have hslot_a : lowVarSlot m (lowVarIdx m a) = some a := by fin_cases m <;> fin_cases a <;> rfl
      rw [hslot_a, Finsupp.single_eq_of_ne (Ne.symm hk), Nat.cast_zero, zero_add, mul_one]
      cases hslot_k : lowVarSlot m k with
      | none =>
        dsimp only
        symm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right, mul_zero]
        intro h
        have hbk : lowVarIdx m b = k := Finsupp.single_left_injective (by norm_num) h
        have hsome : lowVarSlot m (lowVarIdx m b) = some b := by fin_cases m <;> fin_cases b <;> rfl
        rw [hbk, hslot_k] at hsome; cases hsome
      | some b0 =>
        dsimp only
        have hbk0 : lowVarIdx m b0 = k := by
          fin_cases m <;> fin_cases b0 <;> fin_cases k <;> simp [lowVarSlot, lowVarIdx] at hslot_k ⊢
        rw [Finset.sum_eq_single b0]
        · rw [hbk0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one, hSym b0 a]
        · intro b _ hbb0
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
            ite_eq_right (fun h ↦ hbb0 (hinj ((Finsupp.single_left_injective (by norm_num) h).trans hbk0.symm))),
            mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ b0))
  · have hR : (∑ b : Fin 7, (C (H a b) * X (lowVarIdx m b) : MvPolynomial (Fin 11) K).coeff d) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right, mul_zero]
      intro h; apply hsum1; rw [← h]; simp
    rw [hR]
    have hL : (lowerQuad H m).coeff (d + Finsupp.single (lowVarIdx m a) 1) = 0 := by
      by_contra hnz
      have hw := lowerQuad_isHomogeneous H m hnz
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.add_apply, Finset.sum_add_distrib] at hw
      have hs1 : (∑ j : Fin 11, (Finsupp.single (lowVarIdx m a) 1) j) = 1 := by simp
      omega
    rw [hL, zero_mul]

/-- Exact Order-`(r + 2)` coefficient of `aeval F P` for a **multiaffine** homogeneous `P`
of degree `r` when `F i` has `constantCoeff = 0`, `coeff 2 (F i) = 0` for `i < 4`,
`coeff 3 (F i) = 0` for `i < 4`, and `(pderiv (4 + k) P)(coeff 1 ∘ F) = 0` for all `k : Fin 3`:
all `coeff 3` terms drop out and ONLY the 3 strict second-partial pairs `(4,5), (4,6), (5,6)` remain! -/
theorem coeff_hom_succ_succ_aeval_ser_of_pderiv_zero {F : Fin 7 → SerCore (Fin 11) K}
    (hF0 : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF2_dir : ∀ i : Fin 4, PowerSeries.coeff 2 (F (Fin.castAdd 3 i)) = 0)
    (hF3_dir : ∀ i : Fin 4, PowerSeries.coeff 3 (F (Fin.castAdd 3 i)) = 0)
    {P : MvPolynomial (Fin 7) K} {r : ℕ} (hMA : IsMultiaffine P) (hP : P.IsHomogeneous r)
    (hpd_zero : ∀ k : Fin 3,
      MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (F j)) (pderiv (Fin.natAdd 4 k) P) = 0) :
    PowerSeries.coeff (r + 2) (MvPolynomial.aeval F P) =
      MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (F j)) (pderiv 4 (pderiv 5 P)) *
        PowerSeries.coeff 2 (F 4) * PowerSeries.coeff 2 (F 5) +
      MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (F j)) (pderiv 4 (pderiv 6 P)) *
        PowerSeries.coeff 2 (F 4) * PowerSeries.coeff 2 (F 6) +
      MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (F j)) (pderiv 5 (pderiv 6 P)) *
        PowerSeries.coeff 2 (F 5) * PowerSeries.coeff 2 (F 6) := by
  let L : Fin 7 → MvPolynomial (Fin 11) K := fun j ↦ PowerSeries.coeff 1 (F j)
  let Q : Fin 7 → MvPolynomial (Fin 11) K := fun j ↦ PowerSeries.coeff 2 (F j)
  let R : Fin 7 → MvPolynomial (Fin 11) K := fun j ↦ PowerSeries.coeff 3 (F j)
  -- Helper: for ANY subset `s : Finset (Fin 7)` of cardinality `n`, exact `coeff (n + 2)` of `∏ i ∈ s, F i`!
  have hprod_van : ∀ (s : Finset (Fin 7)) (m : ℕ), m < s.card →
      PowerSeries.coeff m (∏ i ∈ s, F i) = 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => intro m hm; simp at hm
    | @insert a t hat ih =>
      intro m hm; rw [Finset.card_insert_of_notMem hat] at hm
      rw [Finset.prod_insert hat, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hF0 a, zero_mul]
      · rw [ih p.2 (by omega), mul_zero]
  have hprod_top : ∀ s : Finset (Fin 7),
      PowerSeries.coeff s.card (∏ i ∈ s, F i) = ∏ i ∈ s, L i := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat, Finset.prod_insert hat,
        PowerSeries.coeff_mul, Finset.sum_eq_single (1, t.card)]
      · rw [ih]
      · intro p hp hne
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hF0 a, zero_mul]
        · rw [hprod_van t p.2 (by rcases p with ⟨p1, p2⟩; dsimp only at hadd hne hp1 ⊢; by_contra hge; exact hne (Prod.ext (by omega) (by omega))), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by ring)))
  have hprod_succ : ∀ s : Finset (Fin 7),
      PowerSeries.coeff (s.card + 1) (∏ i ∈ s, F i) =
      ∑ i ∈ s, Q i * ∏ j ∈ s.erase i, L j := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat, PowerSeries.coeff_mul]
      have hsub : ({(1, t.card + 1), (2, t.card)} : Finset (ℕ × ℕ)) ⊆
          Finset.antidiagonal (t.card + 1 + 1) := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rw [Finset.mem_antidiagonal]; rcases hp with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · have hne : ((1, t.card + 1) : ℕ × ℕ) ≠ (2, t.card) := by intro h; have := (Prod.mk.inj h).1; omega
        rw [Finset.sum_pair hne, ih, hprod_top t, Finset.sum_insert hat, Finset.erase_insert hat,
          Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a := fun h ↦ hat (h ▸ hi)
        rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [hat])]
        change L a * (Q i * ∏ j ∈ t.erase i, L j) = Q i * (L a * ∏ j ∈ t.erase i, L j); ring
      · intro p hp hnot
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hF0 a, zero_mul]
        · have hp2 : p.2 < t.card := by
            rcases p with ⟨p1, p2⟩; dsimp only at hadd hp1
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
            by_contra hge
            by_cases h1 : p1 = 1
            · exact hnot.1 ⟨h1, by omega⟩
            · by_cases h2 : p1 = 2
              · exact hnot.2 ⟨h2, by omega⟩
              · omega
          rw [hprod_van t p.2 hp2, mul_zero]
  have hprod_succ2 : ∀ s : Finset (Fin 7),
      PowerSeries.coeff (s.card + 2) (∏ i ∈ s, F i) =
      (∑ i ∈ s, R i * ∏ j ∈ s.erase i, L j) +
      ∑ i ∈ s, ∑ j ∈ s.filter (fun k ↦ i < k),
        Q i * Q j * ∏ k ∈ (s.erase i).erase j, L k := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat, PowerSeries.coeff_mul]
      have hsub : ({(1, t.card + 2), (2, t.card + 1), (3, t.card)} : Finset (ℕ × ℕ)) ⊆
          Finset.antidiagonal (t.card + 1 + 2) := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rw [Finset.mem_antidiagonal]; rcases hp with rfl | rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h; omega),
            Finset.sum_pair (by intro h; have := (Prod.mk.inj h).1; omega),
            ih, hprod_succ t, hprod_top t]
        change L a * ((∑ i ∈ t, R i * ∏ j ∈ t.erase i, L j) +
            ∑ i ∈ t, ∑ j ∈ t.filter (fun k ↦ i < k), Q i * Q j * ∏ k ∈ (t.erase i).erase j, L k) +
          (Q a * (∑ i ∈ t, Q i * ∏ j ∈ t.erase i, L j) + R a * ∏ i ∈ t, L i) = _
        -- Expand RHS by splitting `insert a t`
        rw [Finset.sum_insert hat, Finset.erase_insert hat]
        have hR_split : (∑ i ∈ t, R i * ∏ j ∈ (insert a t).erase i, L j) =
            L a * ∑ i ∈ t, R i * ∏ j ∈ t.erase i, L j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hia : i ≠ a := fun h ↦ hat (h ▸ hi)
          rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [hat])]; ring
        rw [hR_split]
        -- Split double sum on RHS into: (i = a, j ∈ t with a < j), (i ∈ t, j = a with i < a), (i ∈ t, j ∈ t with i < j)
        rw [Finset.sum_insert hat]
        have hQa_gt : (∑ j ∈ (insert a t).filter (fun k ↦ a < k),
            Q a * Q j * ∏ k ∈ ((insert a t).erase a).erase j, L k) =
            ∑ j ∈ t.filter (fun k ↦ a < k), Q a * Q j * ∏ k ∈ t.erase j, L k := by
          rw [Finset.erase_insert hat, Finset.filter_insert, ite_eq_right (lt_irrefl a)]
        rw [hQa_gt]
        have hInner : (∑ i ∈ t, ∑ j ∈ (insert a t).filter (fun k ↦ i < k),
            Q i * Q j * ∏ k ∈ ((insert a t).erase i).erase j, L k) =
            (∑ i ∈ t.filter (fun k ↦ k < a), Q a * Q i * ∏ k ∈ t.erase i, L k) +
            L a * ∑ i ∈ t, ∑ j ∈ t.filter (fun k ↦ i < k), Q i * Q j * ∏ k ∈ (t.erase i).erase j, L k := by
          rw [Finset.mul_sum]
          have h1 : ∀ i ∈ t, (∑ j ∈ (insert a t).filter (fun k ↦ i < k),
              Q i * Q j * ∏ k ∈ ((insert a t).erase i).erase j, L k) =
              (if i < a then Q a * Q i * ∏ k ∈ t.erase i, L k else 0) +
              L a * ∑ j ∈ t.filter (fun k ↦ i < k), Q i * Q j * ∏ k ∈ (t.erase i).erase j, L k := by
            intro i hi
            have hia : i ≠ a := fun h ↦ hat (h ▸ hi)
            rw [Finset.filter_insert, Finset.mul_sum]
            have htail : (∑ j ∈ t.filter (fun k ↦ i < k),
                Q i * Q j * ∏ k ∈ ((insert a t).erase i).erase j, L k) =
                ∑ j ∈ t.filter (fun k ↦ i < k), L a * (Q i * Q j * ∏ k ∈ (t.erase i).erase j, L k) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hja : j ≠ a := fun h ↦ hat (h ▸ (Finset.mem_filter.mp hj).1)
              rw [Finset.erase_insert_of_ne hia.symm, Finset.erase_insert_of_ne hja.symm,
                Finset.prod_insert (by simp [hat])]; ring
            by_cases hlt : i < a
            · have hat_er : a ∉ t.erase i := fun h ↦ hat (Finset.mem_of_mem_erase h)
              rw [ite_eq_left hlt, ite_eq_left hlt, Finset.sum_insert (by simp [hat]),
                htail, Finset.erase_insert_of_ne hia.symm, Finset.erase_insert hat_er]
              congr 1; ring
            · rw [ite_eq_right hlt, ite_eq_right hlt, zero_add, htail]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rw [hInner]
        -- Combine `t.filter (a < ·)` and `t.filter (· < a)` = ALL of `t` (since `a ∉ t`)!
        have hpart : (∑ j ∈ t.filter (fun k ↦ a < k), Q a * Q j * ∏ k ∈ t.erase j, L k) +
            (∑ i ∈ t.filter (fun k ↦ k < a), Q a * Q i * ∏ k ∈ t.erase i, L k) =
            Q a * ∑ i ∈ t, Q i * ∏ j ∈ t.erase i, L j := by
          rw [← Finset.sum_union (by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            have h1 := (Finset.mem_filter.mp hk1).2
            have h2 := (Finset.mem_filter.mp hk2).2
            exact lt_asymm h1 h2)]
          have hunion : t.filter (fun k ↦ a < k) ∪ t.filter (fun k ↦ k < a) = t := by
            ext k; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
            · intro hk
              have hka : k ≠ a := fun h ↦ hat (h ▸ hk)
              rcases lt_or_gt_of_ne hka with hlt | hgt
              · exact Or.inr ⟨hk, hlt⟩
              · exact Or.inl ⟨hk, hgt⟩
          rw [hunion, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        linear_combination -hpart
      · intro p hp hnot
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hF0 a, zero_mul]
        · have hp2 : p.2 < t.card := by
            rcases p with ⟨p1, p2⟩; dsimp only at hadd hp1
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
            by_contra hge
            by_cases h1 : p1 = 1
            · exact hnot.1 ⟨h1, by omega⟩
            · by_cases h2 : p1 = 2
              · exact hnot.2.1 ⟨h2, by omega⟩
              · by_cases h3 : p1 = 3
                · exact hnot.2.2 ⟨h3, by omega⟩
                · omega
          rw [hprod_van t p.2 hp2, mul_zero]
  -- Now expand `P.as_sum`, apply `hprod_succ2` to each multiaffine monomial `d ∈ P.support`, and identify derivatives!
  have hcoeff_alg (c : K) (u : SerCore (Fin 11) K) (n : ℕ) :
      PowerSeries.coeff n (algebraMap K (SerCore (Fin 11) K) c * u) = C c * PowerSeries.coeff n u := by
    have halg : algebraMap K (SerCore (Fin 11) K) c = PowerSeries.C (C c) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (SerCore (Fin 11) K)]; rfl
    rw [halg, PowerSeries.coeff_C_mul]
  -- Identify `pderiv i (monomial d c)` for multiaffine `d`
  have hpd_ma (d : Fin 7 →₀ ℕ) (hd_ma : ∀ i, d i ≤ 1) (c : K) (i : Fin 7) :
      MvPolynomial.aeval L (pderiv i (monomial d c)) =
      if i ∈ d.support then C c * ∏ j ∈ d.support.erase i, L j else 0 := by
    have hd_val : ∀ k ∈ d.support, d k = 1 := fun k hk ↦ by
      have h1 := hd_ma k; have h0 := Finsupp.mem_support_iff.mp hk; omega
    by_cases hi : i ∈ d.support
    · rw [ite_eq_left hi]
      have hdi : d i = 1 := hd_val i hi
      have hpd_m : pderiv i (monomial d c) = monomial (d - Finsupp.single i 1) c := by
        ext s; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hiff : d - Finsupp.single i 1 = s ↔ d = s + Finsupp.single i 1 := by
          constructor
          · intro h; rw [← h]; ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hji : j = i
            · subst hji; simp [hdi]
            · simp [Ne.symm hji]
          · intro h; rw [h]; ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
            by_cases hji : j = i
            · subst hji; simp
            · simp [Ne.symm hji]
        by_cases heq : d = s + Finsupp.single i 1
        · rw [ite_eq_left heq, ite_eq_left (hiff.mpr heq)]
          have hsi : s i = 0 := by
            have := congrFun (congrArg DFunLike.coe heq) i
            simp only [Finsupp.add_apply, Finsupp.single_eq_same, hdi] at this; omega
          simp [hsi]
        · rw [ite_eq_right heq, ite_eq_right (mt hiff.mp heq), zero_mul]
      rw [hpd_m, MvPolynomial.monomial_eq, map_mul, aeval_C, algebraMap_eq]
      congr 1
      dsimp only [Finsupp.prod]
      rw [map_prod]
      have hsup : (d - Finsupp.single i 1).support = d.support.erase i := by
        ext j; simp only [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hji : j = i
        · subst hji; simp [hdi]
        · simp [hji, Ne.symm hji]
      rw [hsup]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hdj : (d - Finsupp.single i 1 : Fin 7 →₀ ℕ) j = 1 := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, Nat.sub_zero]
        exact hd_val j (Finset.mem_erase.mp hj).2
      rw [hdj, pow_one, aeval_X]
    · rw [ite_eq_right hi]
      have hpd0 : pderiv i (monomial d c) = 0 := by
        ext s; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        have hne : d ≠ s + Finsupp.single i 1 := fun h ↦ hi (by
          rw [Finsupp.mem_support_iff, h]; simp)
        rw [ite_eq_right hne, zero_mul]
      rw [hpd0, map_zero]
  -- Similarly for `pderiv i (pderiv j (monomial d c))` with `i ≠ j`!
  have hpd2_ma (d : Fin 7 →₀ ℕ) (hd_ma : ∀ k, d k ≤ 1) (c : K) (i j : Fin 7) (hij : i ≠ j) :
      MvPolynomial.aeval L (pderiv i (pderiv j (monomial d c))) =
      if i ∈ d.support ∧ j ∈ d.support then C c * ∏ k ∈ (d.support.erase i).erase j, L k else 0 := by
    have hd_val : ∀ k ∈ d.support, d k = 1 := fun k hk ↦ by
      have h1 := hd_ma k; have h0 := Finsupp.mem_support_iff.mp hk; omega
    by_cases hj : j ∈ d.support
    · have hdj : d j = 1 := hd_val j hj
      have hpd_j : pderiv j (monomial d c) = monomial (d - Finsupp.single j 1) c := by
        ext s; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hiff : d - Finsupp.single j 1 = s ↔ d = s + Finsupp.single j 1 := by
          constructor
          · intro h; rw [← h]; ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hkj : k = j
            · subst hkj; simp [hdj]
            · simp [Ne.symm hkj]
          · intro h; rw [h]; ext k; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [Ne.symm hkj]
        by_cases heq : d = s + Finsupp.single j 1
        · rw [ite_eq_left heq, ite_eq_left (hiff.mpr heq)]
          have hsj : s j = 0 := by
            have := congrFun (congrArg DFunLike.coe heq) j
            simp only [Finsupp.add_apply, Finsupp.single_eq_same, hdj] at this; omega
          simp [hsj]
        · rw [ite_eq_right heq, ite_eq_right (mt hiff.mp heq), zero_mul]
      rw [hpd_j, hpd_ma (d - Finsupp.single j 1) (fun k ↦ le_trans (Nat.sub_le _ _) (hd_ma k)) c i]
      have hsup : (d - Finsupp.single j 1).support = d.support.erase j := by
        ext k; simp only [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hkj : k = j
        · subst hkj; simp [hdj]
        · simp [hkj, Ne.symm hkj]
      rw [hsup]
      by_cases hi : i ∈ d.support
      · have hmem : i ∈ d.support.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
        rw [ite_eq_left hmem, ite_eq_left ⟨hi, hj⟩, Finset.erase_right_comm]
      · have hnmem : i ∉ d.support.erase j := fun h ↦ hi (Finset.mem_of_mem_erase h)
        rw [ite_eq_right hnmem, ite_eq_right (fun h ↦ hi h.1)]
    · have hpd0 : pderiv j (monomial d c) = 0 := by
        ext s; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        have hne : d ≠ s + Finsupp.single j 1 := fun h ↦ hj (by
          rw [Finsupp.mem_support_iff, h]; simp)
        rw [ite_eq_right hne, zero_mul]
      rw [hpd0, map_zero, map_zero, ite_eq_right (fun h ↦ hj h.2)]
  -- Expand LHS via `P.as_sum`!
  have hLHS : PowerSeries.coeff (r + 2) (MvPolynomial.aeval F P) =
      (∑ i : Fin 7, MvPolynomial.aeval L (pderiv i P) * R i) +
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun k ↦ i < k),
        MvPolynomial.aeval L (pderiv i (pderiv j P)) * Q i * Q j := by
    rw [P.as_sum, map_sum, map_sum]
    have hmon (d : Fin 7 →₀ ℕ) (hd : d ∈ P.support) :
        PowerSeries.coeff (r + 2) (MvPolynomial.aeval F (monomial d (P.coeff d))) =
        (∑ i : Fin 7, MvPolynomial.aeval L (pderiv i (monomial d (P.coeff d))) * R i) +
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun k ↦ i < k),
          MvPolynomial.aeval L (pderiv i (pderiv j (monomial d (P.coeff d)))) * Q i * Q j := by
      have hd_ma : ∀ i, d i ≤ 1 := fun i ↦ MvPolynomial.degreeOf_le_iff.mp (hMA i) d hd
      have hd_val : ∀ k ∈ d.support, d k = 1 := fun k hk ↦ by
        have h1 := hd_ma k; have h0 := Finsupp.mem_support_iff.mp hk; omega
      have hcard : d.support.card = r := by
        have hdeg := hP (MvPolynomial.mem_support_iff.mp hd)
        rw [Finsupp.weight_apply] at hdeg
        simp only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        rw [← hdeg, Finset.card_eq_sum_ones]
        exact (Finset.sum_congr rfl fun k hk ↦ (hd_val k hk).symm)
      conv_lhs => rw [MvPolynomial.monomial_eq, map_mul (MvPolynomial.aeval F), aeval_C, hcoeff_alg]
      have hprodF : MvPolynomial.aeval F (d.prod fun i e ↦ (X i : MvPolynomial (Fin 7) K) ^ e) =
          ∏ i ∈ d.support, F i := by
        dsimp only [Finsupp.prod]; rw [map_prod]
        refine Finset.prod_congr rfl fun i hi ↦ by rw [hd_val i hi, pow_one, aeval_X]
      rw [hprodF, ← hcard, hprod_succ2 d.support, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · symm
        rw [← Finset.sum_subset (Finset.subset_univ d.support)]
        · refine Finset.sum_congr rfl fun i hi ↦ by rw [hpd_ma d hd_ma _ i, ite_eq_left hi]; ring
        · intro i _ hnot; rw [hpd_ma d hd_ma _ i, ite_eq_right hnot, zero_mul]
      · symm
        rw [← Finset.sum_subset (Finset.subset_univ d.support)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ d.support))]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjmem := (Finset.mem_filter.mp hj).1
            have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
            rw [hpd2_ma d hd_ma _ i j hij, ite_eq_left ⟨hi, hjmem⟩]; ring
          · intro j hj hnot
            have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
            have hjnot : j ∉ d.support := fun hjm ↦ hnot (Finset.mem_filter.mpr ⟨hjm, (Finset.mem_filter.mp hj).2⟩)
            rw [hpd2_ma d hd_ma _ i j hij, ite_eq_right (fun h ↦ hjnot h.2), zero_mul, zero_mul]
        · intro i _ hnot
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
          rw [hpd2_ma d hd_ma _ i j hij, ite_eq_right (fun h ↦ hnot h.1), zero_mul, zero_mul]
    rw [Finset.sum_congr rfl hmon, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, map_sum, Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hLHS]
  have hR_zero : (∑ i : Fin 7, MvPolynomial.aeval L (pderiv i P) * R i) = 0 := by
    have hr0 : R 0 = 0 := hF3_dir 0
    have hr1 : R 1 = 0 := hF3_dir 1
    have hr2 : R 2 = 0 := hF3_dir 2
    have hr3 : R 3 = 0 := hF3_dir 3
    have hp4 : MvPolynomial.aeval L (pderiv 4 P) = 0 := hpd_zero 0
    have hp5 : MvPolynomial.aeval L (pderiv 5 P) = 0 := hpd_zero 1
    have hp6 : MvPolynomial.aeval L (pderiv 6 P) = 0 := hpd_zero 2
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    match i with
    | 0 => rw [hr0, mul_zero]
    | 1 => rw [hr1, mul_zero]
    | 2 => rw [hr2, mul_zero]
    | 3 => rw [hr3, mul_zero]
    | 4 => rw [hp4, zero_mul]
    | 5 => rw [hp5, zero_mul]
    | 6 => rw [hp6, zero_mul]
  rw [hR_zero, zero_add]
  have hQ0 : Q 0 = 0 := hF2_dir 0
  have hQ1 : Q 1 = 0 := hF2_dir 1
  have hQ2 : Q 2 = 0 := hF2_dir 2
  have hQ3 : Q 3 = 0 := hF2_dir 3
  have hsum7 : ∀ f : Fin 7 → MvPolynomial (Fin 11) K,
      (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f ↦ by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [hsum7]
  have h0_z : (∑ j ∈ Finset.univ.filter (fun k : Fin 7 ↦ (0 : Fin 7) < k),
      MvPolynomial.aeval L (pderiv 0 (pderiv j P)) * Q 0 * Q j) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by rw [hQ0, mul_zero, zero_mul]
  have h1_z : (∑ j ∈ Finset.univ.filter (fun k : Fin 7 ↦ (1 : Fin 7) < k),
      MvPolynomial.aeval L (pderiv 1 (pderiv j P)) * Q 1 * Q j) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by rw [hQ1, mul_zero, zero_mul]
  have h2_z : (∑ j ∈ Finset.univ.filter (fun k : Fin 7 ↦ (2 : Fin 7) < k),
      MvPolynomial.aeval L (pderiv 2 (pderiv j P)) * Q 2 * Q j) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by rw [hQ2, mul_zero, zero_mul]
  have h3_z : (∑ j ∈ Finset.univ.filter (fun k : Fin 7 ↦ (3 : Fin 7) < k),
      MvPolynomial.aeval L (pderiv 3 (pderiv j P)) * Q 3 * Q j) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by rw [hQ3, mul_zero, zero_mul]
  have h4_eq : (∑ j ∈ Finset.univ.filter (fun k : Fin 7 ↦ (4 : Fin 7) < k),
      MvPolynomial.aeval L (pderiv 4 (pderiv j P)) * Q 4 * Q j) =
      MvPolynomial.aeval L (pderiv 4 (pderiv 5 P)) * Q 4 * Q 5 +
      MvPolynomial.aeval L (pderiv 4 (pderiv 6 P)) * Q 4 * Q 6 := by
    rw [Finset.sum_congr (by decide : Finset.univ.filter (fun k : Fin 7 ↦ (4 : Fin 7) < k) = {5, 6}) (fun _ _ ↦ rfl),
      Finset.sum_pair (by decide : (5 : Fin 7) ≠ 6)]
  have h5_eq : (∑ j ∈ Finset.univ.filter (fun k : Fin 7 ↦ (5 : Fin 7) < k),
      MvPolynomial.aeval L (pderiv 5 (pderiv j P)) * Q 5 * Q j) =
      MvPolynomial.aeval L (pderiv 5 (pderiv 6 P)) * Q 5 * Q 6 := by
    rw [Finset.sum_congr (by decide : Finset.univ.filter (fun k : Fin 7 ↦ (5 : Fin 7) < k) = {6}) (fun _ _ ↦ rfl),
      Finset.sum_singleton]
  have h6_eq : (∑ j ∈ Finset.univ.filter (fun k : Fin 7 ↦ (6 : Fin 7) < k),
      MvPolynomial.aeval L (pderiv 6 (pderiv j P)) * Q 6 * Q j) = 0 := by
    rw [Finset.sum_congr (by decide : Finset.univ.filter (fun k : Fin 7 ↦ (6 : Fin 7) < k) = ∅) (fun _ _ ↦ rfl),
      Finset.sum_empty]
  rw [h0_z, h1_z, h2_z, h3_z, h4_eq, h5_eq, h6_eq]
  ring

/-- Exact Order-`(r + 2)` formal-series bridge for Case (b) on an unusable face `c` where
`ell_c = 0` (`PowerSeries.coeff 1 U = 0`) and ALL first lag derivatives of `P_r` vanish on `im J_c`! -/
theorem caseB_order_r_succ_succ_of_ser_eq {M : Fin 4 → Matrix (Fin 7) (Fin 11) K}
    {H : Fin 7 → Fin 7 → K}
    {Ψ : Fin 4 → Fin 7 → SerCore (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (M c) i)
    (h2_dir : ∀ c (i : Fin 4), PowerSeries.coeff 2 (Ψ c (Fin.castAdd 3 i)) = 0)
    (h3_dir : ∀ c (i : Fin 4), PowerSeries.coeff 3 (Ψ c (Fin.castAdd 3 i)) = 0)
    (h2_lag : ∀ c (k : Fin 3), PowerSeries.coeff 2 (Ψ c (Fin.natAdd 4 k)) = lowerQuad H (upSolveFace c k))
    {P_r P_1 P_2 : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P_r) (hPr : P_r.IsHomogeneous r)
    (hP1 : P_1.IsHomogeneous (r + 1)) (hP2 : P_2.IsHomogeneous (r + 2))
    {c : Fin 4} {U : SerCore (Fin 11) K}
    (hU0 : PowerSeries.constantCoeff U = 0) (hU1 : PowerSeries.coeff 1 U = 0)
    (hpd_zero : ∀ k : Fin 3, MvPolynomial.aeval (jacLin (M c)) (pderiv (Fin.natAdd 4 k) P_r) = 0)
    (heq : MvPolynomial.aeval (Ψ c) (P_r + P_1 + P_2) = U * MvPolynomial.aeval (Ψ 0) (P_r + P_1 + P_2)) :
    MvPolynomial.aeval (jacLin (M c)) P_2 +
      (∑ k : Fin 3, MvPolynomial.aeval (jacLin (M c)) (pderiv (Fin.natAdd 4 k) P_1) *
        lowerQuad H (upSolveFace c k)) +
      MvPolynomial.aeval (jacLin (M c)) (pderiv 4 (pderiv 5 P_r)) *
        lowerQuad H (upSolveFace c 0) * lowerQuad H (upSolveFace c 1) +
      MvPolynomial.aeval (jacLin (M c)) (pderiv 4 (pderiv 6 P_r)) *
        lowerQuad H (upSolveFace c 0) * lowerQuad H (upSolveFace c 2) +
      MvPolynomial.aeval (jacLin (M c)) (pderiv 5 (pderiv 6 P_r)) *
        lowerQuad H (upSolveFace c 1) * lowerQuad H (upSolveFace c 2) =
      PowerSeries.coeff 2 U * MvPolynomial.aeval (jacLin (M 0)) P_r := by
  have hc := congrArg (PowerSeries.coeff (r + 2)) heq
  rw [map_add, map_add, map_add, map_add] at hc
  -- LHS: `coeff (r + 2)` of `aeval (Ψ c) P_r`, `P_1`, `P_2`!
  have h1c : (fun j ↦ PowerSeries.coeff 1 (Ψ c j)) = jacLin (M c) := funext (h1 c)
  have h10 : (fun j ↦ PowerSeries.coeff 1 (Ψ 0 j)) = jacLin (M 0) := funext (h1 0)
  have hL_r : PowerSeries.coeff (r + 2) (MvPolynomial.aeval (Ψ c) P_r) =
      MvPolynomial.aeval (jacLin (M c)) (pderiv 4 (pderiv 5 P_r)) *
        lowerQuad H (upSolveFace c 0) * lowerQuad H (upSolveFace c 1) +
      MvPolynomial.aeval (jacLin (M c)) (pderiv 4 (pderiv 6 P_r)) *
        lowerQuad H (upSolveFace c 0) * lowerQuad H (upSolveFace c 2) +
      MvPolynomial.aeval (jacLin (M c)) (pderiv 5 (pderiv 6 P_r)) *
        lowerQuad H (upSolveFace c 1) * lowerQuad H (upSolveFace c 2) := by
    rw [coeff_hom_succ_succ_aeval_ser_of_pderiv_zero (h0 c) (h2_dir c) (h3_dir c) hMA hPr
      (by simpa only [h1c] using hpd_zero)]
    simp only [h1c]
    have h4 : PowerSeries.coeff 2 (Ψ c 4) = lowerQuad H (upSolveFace c 0) := h2_lag c 0
    have h5 : PowerSeries.coeff 2 (Ψ c 5) = lowerQuad H (upSolveFace c 1) := h2_lag c 1
    have h6 : PowerSeries.coeff 2 (Ψ c 6) = lowerQuad H (upSolveFace c 2) := h2_lag c 2
    rw [h4, h5, h6]
  have hL_1 : PowerSeries.coeff (r + 2) (MvPolynomial.aeval (Ψ c) P_1) =
      ∑ k : Fin 3, MvPolynomial.aeval (jacLin (M c)) (pderiv (Fin.natAdd 4 k) P_1) *
        lowerQuad H (upSolveFace c k) := by
    rw [show r + 2 = (r + 1) + 1 from rfl, coeff_hom_succ_aeval_ser (h0 c) hP1]
    simp only [h1c]
    have hsum7 : ∀ f : Fin 7 → MvPolynomial (Fin 11) K,
        (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + (f 4 + f 5 + f 6) := fun f ↦ by
      simp [Fin.sum_univ_succ, add_assoc]
    rw [hsum7, Fin.sum_univ_three]
    have hq0 : PowerSeries.coeff 2 (Ψ c 0) = 0 := h2_dir c 0
    have hq1 : PowerSeries.coeff 2 (Ψ c 1) = 0 := h2_dir c 1
    have hq2 : PowerSeries.coeff 2 (Ψ c 2) = 0 := h2_dir c 2
    have hq3 : PowerSeries.coeff 2 (Ψ c 3) = 0 := h2_dir c 3
    have hq4 : PowerSeries.coeff 2 (Ψ c 4) = lowerQuad H (upSolveFace c 0) := h2_lag c 0
    have hq5 : PowerSeries.coeff 2 (Ψ c 5) = lowerQuad H (upSolveFace c 1) := h2_lag c 1
    have hq6 : PowerSeries.coeff 2 (Ψ c 6) = lowerQuad H (upSolveFace c 2) := h2_lag c 2
    rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6]
    simp only [mul_zero, add_zero, zero_add]; rfl
  have hL_2 : PowerSeries.coeff (r + 2) (MvPolynomial.aeval (Ψ c) P_2) =
      MvPolynomial.aeval (jacLin (M c)) P_2 := by
    rw [coeff_hom_aeval_ser (h0 c) hP2, h1c]
  -- RHS: `coeff (r + 2)` of `U * aeval (Ψ 0) (P_r + P_1 + P_2)` = `coeff 2 U * aeval (J_0) P_r`!
  have hvan_lt : ∀ (Q : MvPolynomial (Fin 7) K) (d m : ℕ), Q.IsHomogeneous d → m < d →
      PowerSeries.coeff m (MvPolynomial.aeval (Ψ 0) Q) = 0 := by
    intro Q d m hQ hm
    rw [Q.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hdeg := hQ (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [MvPolynomial.monomial_eq, map_mul (MvPolynomial.aeval (Ψ 0)), aeval_C]
    have halg : algebraMap K (SerCore (Fin 11) K) (Q.coeff s) = PowerSeries.C (C (Q.coeff s)) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (SerCore (Fin 11) K)]; rfl
    rw [halg, PowerSeries.coeff_C_mul]
    have hprodF : MvPolynomial.aeval (Ψ 0) (s.prod fun i e ↦ (X i : MvPolynomial (Fin 7) K) ^ e) =
        ∏ i : Fin 7, Ψ 0 i ^ s i := by
      dsimp only [Finsupp.prod]
      rw [map_prod, ← Finset.prod_subset (Finset.subset_univ s.support)]
      · refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, aeval_X]
      · intro i _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
    rw [hprodF]
    have hvan_p : ∀ (u : Finset (Fin 7)) (k : ℕ), k < ∑ i ∈ u, s i →
        PowerSeries.coeff k (∏ i ∈ u, Ψ 0 i ^ s i) = 0 := by
      intro u; induction u using Finset.induction_on with
      | empty => intro k hk; simp at hk
      | @insert a t hat ih =>
        intro k hk; rw [Finset.sum_insert hat] at hk
        rw [Finset.prod_insert hat, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 < s a
        · have hlt : ∀ (f : SerCore (Fin 11) K) (e n : ℕ), PowerSeries.constantCoeff f = 0 → n < e →
              PowerSeries.coeff n (f ^ e) = 0 := by
            intro f e; induction e with
            | zero => intro n _ hn; omega
            | succ e ihe =>
              intro n hf0 hn; rw [pow_succ, PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun q hq ↦ ?_
              have hqa := Finset.mem_antidiagonal.mp hq
              by_cases hq2 : q.2 = 0
              · rw [hq2, PowerSeries.coeff_zero_eq_constantCoeff, hf0, mul_zero]
              · rw [ihe q.1 hf0 (by omega), zero_mul]
          rw [hlt _ _ _ (h0 0 a) hp1, zero_mul]
        · rw [ih p.2 (by omega), mul_zero]
    rw [hvan_p Finset.univ m (by omega), mul_zero]
  have hR : PowerSeries.coeff (r + 2) (U * (MvPolynomial.aeval (Ψ 0) P_r + MvPolynomial.aeval (Ψ 0) P_1 + MvPolynomial.aeval (Ψ 0) P_2)) =
      PowerSeries.coeff 2 U * MvPolynomial.aeval (jacLin (M 0)) P_r := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (2, r)]
    · rw [map_add, map_add, coeff_hom_aeval_ser (h0 0) hPr, h10,
        hvan_lt P_1 (r + 1) r hP1 (by omega), hvan_lt P_2 (r + 2) r hP2 (by omega), add_zero, add_zero]
    · intro p hp hne
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp1_0 : p.1 = 0
      · rw [hp1_0, PowerSeries.coeff_zero_eq_constantCoeff, hU0, zero_mul]
      · by_cases hp1_1 : p.1 = 1
        · rw [hp1_1, hU1, zero_mul]
        · have hp2 : p.2 < r := by
            rcases p with ⟨p1, p2⟩; dsimp only at hadd hne hp1_0 hp1_1 ⊢
            by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          rw [map_add, map_add, hvan_lt P_r r p.2 hPr hp2, hvan_lt P_1 (r + 1) p.2 hP1 (by omega),
            hvan_lt P_2 (r + 2) p.2 hP2 (by omega), add_zero, add_zero, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
  rw [map_add, map_add, hL_r, hL_1, hL_2, hR] at hc
  linear_combination hc

end CoreCaseBInfra

/-! ## Section 2. `core` `DF-4` (All 4 Subcases `(3a)–(3d)`) & Usable Face 2 (`Sf = {1, 2}, U = {3, 4}`) -/

section CoreDF4AndUsableFace2

variable {K : Type*} [Field K]

private theorem sum3_up_core (M : Matrix (Fin 7) (Fin 11) K) (c : Fin 4) (H : Fin 7 → Fin 7 → K) (P : MvPolynomial (Fin 7) K) :
    (∑ k : Fin 3, MvPolynomial.aeval (jacLin M) (pderiv (Fin.natAdd 4 k) P) *
      lowerQuad H (upSolveFace c k)) =
    MvPolynomial.aeval (jacLin M) (pderiv 4 P) * lowerQuad H (upSolveFace c 0) +
    MvPolynomial.aeval (jacLin M) (pderiv 5 P) * lowerQuad H (upSolveFace c 1) +
    MvPolynomial.aeval (jacLin M) (pderiv 6 P) * lowerQuad H (upSolveFace c 2) := by
  rw [Fin.sum_univ_three]; rfl

private theorem upSolveFace_c1 : upSolveFace 1 0 = 0 ∧ upSolveFace 1 1 = 2 ∧ upSolveFace 1 2 = 3 := ⟨rfl, rfl, rfl⟩
private theorem upSolveFace_c2 : upSolveFace 2 0 = 0 ∧ upSolveFace 2 1 = 1 ∧ upSolveFace 2 2 = 3 := ⟨rfl, rfl, rfl⟩
private theorem upSolveFace_c3 : upSolveFace 3 0 = 0 ∧ upSolveFace 3 1 = 1 ∧ upSolveFace 3 2 = 2 := ⟨rfl, rfl, rfl⟩

private theorem coreJac_1_col6_zero : ∀ i : Fin 7, (coreJac 1 : Matrix (Fin 7) (Fin 11) K) i 6 = 0 :=
  fun i ↦ by fin_cases i <;> rfl
private theorem coreJac_1_col7_zero : ∀ i : Fin 7, (coreJac 1 : Matrix (Fin 7) (Fin 11) K) i 7 = 0 :=
  fun i ↦ by fin_cases i <;> rfl
private theorem coreJac_2_col7_zero : ∀ i : Fin 7, (coreJac 2 : Matrix (Fin 7) (Fin 11) K) i 7 = 0 :=
  fun i ↦ by fin_cases i <;> rfl
private theorem coreJac_2_col9_zero : ∀ i : Fin 7, (coreJac 2 : Matrix (Fin 7) (Fin 11) K) i 9 = 0 :=
  fun i ↦ by fin_cases i <;> rfl
private theorem coreJac_3_col6_zero : ∀ i : Fin 7, (coreJac 3 : Matrix (Fin 7) (Fin 11) K) i 6 = 0 :=
  fun i ↦ by fin_cases i <;> rfl

private theorem extract_zcol_core {c : Fin 4} {P_next : MvPolynomial (Fin 7) K}
    {lhsQ rhsE : MvPolynomial (Fin 11) K}
    (hO : MvPolynomial.aeval (jacLin (coreJac (K := K) c)) P_next + lhsQ = rhsE)
    (z : Fin 11) (hcol : ∀ i : Fin 7, (coreJac c : Matrix (Fin 7) (Fin 11) K) i z = 0)
    (v : Fin 11 → ℕ) (hvz : v z ≠ 0) :
    lhsQ.coeff (mon11 v) = rhsE.coeff (mon11 v) := by
  have hc := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (mon11 v)) hO
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_aeval_jacLin_mon11_eq_zero_of_col_zero _ _ z hcol v hvz, zero_add] at hc
  exact hc

private theorem coeff_X_sub_X_mul_core (a b : Fin 11) (f : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    ((X a - X b) * f).coeff (mon11 v) =
      (if v a = 0 then 0 else f.coeff (mon11 (dec1 v a))) -
      (if v b = 0 then 0 else f.coeff (mon11 (dec1 v b))) := by
  rw [sub_mul, MvPolynomial.coeff_sub, coeff_X_mul_mon11, coeff_X_mul_mon11]

/-- **`core` `DF-4` Subcase `(3a)` (`vars ⊆ {s₀, w₀₃}`):**
`coreJac 2` projects surjectively onto `{0, 3}` (so `3 ∈ U` forces `P = 0`), and `W(1, 3)` vanishes
on `{0, 3}` (so `3 ∈ S_f` forces `P` constant, i.e., `P = 0` for `r ≥ 1`)! -/
theorem core_df4_subcase_3a [CharZero K] {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hHom : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 0 ∨ i = 3)
    (hface3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P = 0 ∨
      MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P = MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P) :
    P = 0 := by
  rcases hface3 with hzero3 | hinv3
  · exact eq_zero_of_aeval_core_eq_zero_of_injOn (S := {0, 3})
      (fun i hi ↦ by rcases hvars i hi with rfl | rfl <;> simp)
      ![0, 0, 0, X 0, 0, 0, 0, 0, 0, 0, X 3]
      (fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> rfl)
      hzero3
  · have h3 := vars_subset_of_p0_face3_eq (0 : K) hinv3
    have hvars0 : ∀ i : Fin 7, i ∉ P.vars := fun i hi ↦ by
      rcases hvars i hi with rfl | rfl
      · exact h3 0 (by decide) (by decide) hi
      · exact h3 3 (by decide) (by decide) hi
    exact eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := ∅)
      (fun i ↦ by
        rw [MvPolynomial.degreeOf_le_iff]; intro d hd
        by_contra hgt
        exact hvars0 i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr (by omega)⟩))
      hHom (fun i hi ↦ False.elim (hvars0 i hi)) (by simp; omega)

/-- **`core` `DF-4` Subcase `(3b)` (`vars ⊆ {s₀, w₀₁, l₁}`):**
`coreJac 2` projects surjectively onto `{0, 1, 4}` (so `3 ∈ U` forces `P = 0`), and `W(1, 3)` on
`{0, 1, 4}` has only `l₁` (so `3 ∈ S_f` forces `P` to depend ONLY on `l₁`)! -/
theorem core_df4_subcase_3b [CharZero K] {P : MvPolynomial (Fin 7) K}
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 0 ∨ i = 1 ∨ i = 4) :
    (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P = 0 → P = 0) ∧
    (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P = MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P →
      ∀ i : Fin 7, i ∈ P.vars → i = 4) := by
  constructor
  · intro hzero3
    exact eq_zero_of_aeval_core_eq_zero_of_injOn (S := {0, 1, 4})
      (fun i hi ↦ by rcases hvars i hi with rfl | rfl | rfl <;> simp)
      ![0, 0, 0, X 0, 0, 0, X 1, 0, 0, 0, X 4]
      (fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
      hzero3
  · intro hinv3 i hi
    have h3 := vars_subset_of_p0_face3_eq (0 : K) hinv3
    rcases hvars i hi with rfl | rfl | rfl
    · exact False.elim (h3 0 (by decide) (by decide) hi)
    · exact False.elim (h3 1 (by decide) (by decide) hi)
    · rfl

/-- **`core` `DF-4` Subcase `(3c)` (`vars ⊆ {s₀, w₀₁, w₀₂, w₀₃}`):**
`coreJac 2` projects surjectively onto all 4 direct coordinates `{0, 1, 2, 3}` (so `3 ∈ U` forces
`P = 0`), and `W(1, 3)` vanishes on `{0, 1, 2, 3}` (so `3 ∈ S_f` forces `P = 0` for `r ≥ 1`)! -/
theorem core_df4_subcase_3c [CharZero K] {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hHom : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3)
    (hface3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P = 0 ∨
      MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P = MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P) :
    P = 0 := by
  rcases hface3 with hzero3 | hinv3
  · exact eq_zero_of_aeval_core_eq_zero_of_injOn (S := {0, 1, 2, 3})
      (fun i hi ↦ by rcases hvars i hi with rfl | rfl | rfl | rfl <;> simp)
      ![0, 0, 0, X 0, 0, 0, X 1, 0, X 2, 0, X 3]
      (fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> rfl)
      hzero3
  · have h3 := vars_subset_of_p0_face3_eq (0 : K) hinv3
    have hvars0 : ∀ i : Fin 7, i ∉ P.vars := fun i hi ↦ by
      rcases hvars i hi with rfl | rfl | rfl | rfl
      · exact h3 0 (by decide) (by decide) hi
      · exact h3 1 (by decide) (by decide) hi
      · exact h3 2 (by decide) (by decide) hi
      · exact h3 3 (by decide) (by decide) hi
    exact eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := ∅)
      (fun i ↦ by
        rw [MvPolynomial.degreeOf_le_iff]; intro d hd
        by_contra hgt
        exact hvars0 i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr (by omega)⟩))
      hHom (fun i hi ↦ False.elim (hvars0 i hi)) (by simp; omega)

/-- **`core` `DF-4` Subcase `(3d)`, Configuration A (`vars ⊆ {s₀, w₀₃, l₁, l₂}`, `Sf = {1, 2}, U = {3}`):**
ONLY `r = 1, P = C c * (l₂ - l₁)` survives (`P = 0` for all `r ≥ 2`)! -/
theorem core_df4_3d_census_Sf12_U3 [CharZero K]
    {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5)
    (hinv2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P = MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P)
    (hzero3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P = 0) :
    (r = 1 ∧ ∃ c : K, P = C c * (X 5 - X 4)) ∨ (2 ≤ r ∧ P = 0) := by
  have h2 := vars_subset_of_p0_face2_eq (0 : K) hinv2
  have hvars45 : ∀ i : Fin 7, i ∈ P.vars → i = 4 ∨ i = 5 := fun i hi ↦ by
    rcases hvars i hi with rfl | rfl | rfl | rfl
    · exact False.elim (h2.1 hi)
    · exact False.elim (h2.2.2 hi)
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨R, Q, hPQR, h5R, h5Q, hMA_R, hMA_Q, hR_sub, hQ_sub⟩ := multiaffine_decomp_var hMA 5
  have hQ_vars : ∀ i : Fin 7, i ∈ Q.vars → i = 4 := fun i hi ↦ by
    rcases hvars45 i (hQ_sub i hi) with rfl | rfl
    · rfl
    · exact False.elim (h5Q hi)
  have hR_vars : ∀ i : Fin 7, i ∈ R.vars → i = 4 := fun i hi ↦ by
    rcases hvars45 i (hR_sub i hi) with rfl | rfl
    · rfl
    · exact False.elim (h5R hi)
  -- On `coreJac 2`: `X 4 ↦ X 10, X 5 ↦ X 10`, so `(R + X 4 * Q)(J₃) = 0`!
  have hQR0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (R + X 4 * Q) = 0 := by
    rw [← hzero3, hPQR, map_add, map_mul, map_add, map_mul, aeval_X, aeval_X,
      jacLin_core_eq_X, jacLin_core_eq_X]; rfl
  have hR_eq : R = -(X 4 * Q) := by
    have heq := eq_zero_of_aeval_core_eq_zero_of_injOn (c := 2) (S := {4}) (P := R + X 4 * Q)
      (fun i hi ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with hR' | hL'
        · simp [hR_vars i hR']
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL') with hX | hQ'
          · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX; simp [hX]
          · simp [hQ_vars i hQ'])
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, X 4]
      (fun i hi ↦ by rw [Finset.mem_singleton] at hi; subst hi; rfl)
      hQR0
    linear_combination heq
  have hPQ : P = (X 5 - X 4) * Q := by rw [hPQR, hR_eq]; ring
  have hL_hom : (X 5 - X 4 : MvPolynomial (Fin 7) K).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K 5).sub (MvPolynomial.isHomogeneous_X K 4)
  have hL_ne : (X 5 - X 4 : MvPolynomial (Fin 7) K) ≠ 0 := by
    intro h0; have := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff (Finsupp.single 5 1)) h0
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  have hQ_hom : Q.IsHomogeneous (r - 1) :=
    isHomogeneous_of_mul_hom_one hL_hom hL_ne (by rw [show r - 1 + 1 = r from by omega, ← hPQ]; exact hHom)
  have h4Q : (4 : Fin 7) ∉ Q.vars := by
    intro h4
    rcases (MvPolynomial.mem_vars_iff_mem_support 4).mp h4 with ⟨d, hd, hd4⟩
    have hd4_eq : d 4 = 1 := by
      have hle := MvPolynomial.degreeOf_le_iff.mp (hMA_Q 4) d hd
      have hne := Finsupp.mem_support_iff.mp hd4; omega
    have hd5 : d 5 = 0 := by
      by_contra h5; exact h5Q ((MvPolynomial.mem_vars_iff_mem_support 5).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h5⟩)
    have hcoeff_P : P.coeff (d + Finsupp.single 4 1) = -Q.coeff d := by
      rw [hPQ, sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul',
        ite_eq_right (by rw [Finsupp.mem_support_iff]; simp [hd5]),
        ite_eq_left (by rw [Finsupp.mem_support_iff]; simp)]
      have hsub : d + Finsupp.single 4 1 - Finsupp.single 4 1 = d := by
        ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hj : j = 4
        · subst hj; simp
        · simp [Ne.symm hj]
      rw [hsub, zero_sub]
    have hnz : P.coeff (d + Finsupp.single 4 1) ≠ 0 := by
      rw [hcoeff_P]; exact neg_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
    have hdeg4 := MvPolynomial.degreeOf_le_iff.mp (hMA 4) (d + Finsupp.single 4 1) (MvPolynomial.mem_support_iff.mpr hnz)
    simp [hd4_eq] at hdeg4
  by_cases hr1 : r = 1
  · subst hr1; left; obtain ⟨c, rfl⟩ := exists_C_of_isHomogeneous_zero hQ_hom
    exact ⟨rfl, c, by rw [hPQ]; ring⟩
  · right; refine ⟨by omega, ?_⟩
    have hQ0 : Q = 0 := eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := ∅) hMA_Q hQ_hom
      (fun i hi ↦ False.elim (h4Q (hQ_vars i hi ▸ hi))) (by simp; omega)
    rw [hPQ, hQ0, mul_zero]

/-- **`core` `DF-4` Subcase `(3d)`, Configuration B (`vars ⊆ {s₀, w₀₃, l₁, l₂}`, `Sf = {1}, U = {2, 3}`):**
ONLY `P = (l₂ - w₀₃) * Q(s₀, l₁)` survives (`r = 1, 2, 3`, dims `1, 2, 1`; `P = 0` for `r ≥ 4`)! -/
theorem core_df4_3d_census_Sf1_U23 [CharZero K]
    {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5)
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P = 0) :
    (r = 1 ∧ ∃ c : K, P = C c * (X 5 - X 3)) ∨
    (r = 2 ∧ ∃ a₀ a₁ : K, P = (X 5 - X 3) * (C a₀ * X 0 + C a₁ * X 4)) ∨
    (r = 3 ∧ ∃ c : K, P = C c * ((X 5 - X 3) * X 0 * X 4)) ∨
    (4 ≤ r ∧ P = 0) := by
  obtain ⟨R, Q, hPQR, h5R, h5Q, hMA_R, hMA_Q, hR_sub, hQ_sub⟩ := multiaffine_decomp_var hMA 5
  have hQ_vars : ∀ i : Fin 7, i ∈ Q.vars → i = 0 ∨ i = 3 ∨ i = 4 := fun i hi ↦ by
    rcases hvars i (hQ_sub i hi) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim (h5Q hi)
  have hR_vars : ∀ i : Fin 7, i ∈ R.vars → i = 0 ∨ i = 3 ∨ i = 4 := fun i hi ↦ by
    rcases hvars i (hR_sub i hi) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim (h5R hi)
  have hQR0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (R + X 3 * Q) = 0 := by
    rw [← hzero2, hPQR, map_add, map_mul, map_add, map_mul, aeval_X, aeval_X,
      jacLin_core_eq_X, jacLin_core_eq_X]; rfl
  have hR_eq : R = -(X 3 * Q) := by
    have heq := eq_zero_of_aeval_core_eq_zero_of_injOn (c := 1) (S := {0, 3, 4}) (P := R + X 3 * Q)
      (fun i hi ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with hR' | hL'
        · rcases hR_vars i hR' with rfl | rfl | rfl <;> simp
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL') with hX | hQ'
          · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX; simp [hX]
          · rcases hQ_vars i hQ' with rfl | rfl | rfl <;> simp)
      ![0, 0, X 0, 0, 0, 0, 0, 0, 0, X 3, X 4]
      (fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
      hQR0
    linear_combination heq
  have hPQ : P = (X 5 - X 3) * Q := by rw [hPQR, hR_eq]; ring
  have h3Q : (3 : Fin 7) ∉ Q.vars := by
    intro h3
    rcases (MvPolynomial.mem_vars_iff_mem_support 3).mp h3 with ⟨d, hd, hd3⟩
    have hd3_eq : d 3 = 1 := by
      have hle := MvPolynomial.degreeOf_le_iff.mp (hMA_Q 3) d hd
      have hne := Finsupp.mem_support_iff.mp hd3; omega
    have hd5 : d 5 = 0 := by
      by_contra h5; exact h5Q ((MvPolynomial.mem_vars_iff_mem_support 5).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h5⟩)
    have hcoeff_P : P.coeff (d + Finsupp.single 3 1) = -Q.coeff d := by
      rw [hPQ, sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul',
        ite_eq_right (by rw [Finsupp.mem_support_iff]; simp [hd5]),
        ite_eq_left (by rw [Finsupp.mem_support_iff]; simp)]
      have hsub : d + Finsupp.single 3 1 - Finsupp.single 3 1 = d := by
        ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hj : j = 3
        · subst hj; simp
        · simp [Ne.symm hj]
      rw [hsub, zero_sub]
    have hnz : P.coeff (d + Finsupp.single 3 1) ≠ 0 := by
      rw [hcoeff_P]; exact neg_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
    have hdeg3 := MvPolynomial.degreeOf_le_iff.mp (hMA 3) (d + Finsupp.single 3 1) (MvPolynomial.mem_support_iff.mpr hnz)
    simp [hd3_eq] at hdeg3
  have hQ_vars04 : ∀ i : Fin 7, i ∈ Q.vars → i = 0 ∨ i = 4 := fun i hi ↦ by
    rcases hQ_vars i hi with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (h3Q hi)
    · exact Or.inr rfl
  have hL_hom : (X 5 - X 3 : MvPolynomial (Fin 7) K).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K 5).sub (MvPolynomial.isHomogeneous_X K 3)
  have hL_ne : (X 5 - X 3 : MvPolynomial (Fin 7) K) ≠ 0 := by
    intro h0; have := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff (Finsupp.single 5 1)) h0
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  have hQ_hom : Q.IsHomogeneous (r - 1) :=
    isHomogeneous_of_mul_hom_one hL_hom hL_ne (by rw [show r - 1 + 1 = r from by omega, ← hPQ]; exact hHom)
  by_cases hr1 : r = 1
  · subst hr1; left; obtain ⟨c, rfl⟩ := exists_C_of_isHomogeneous_zero hQ_hom
    exact ⟨rfl, c, by rw [hPQ]; ring⟩
  · by_cases hr2 : r = 2
    · subst hr2; right; left
      obtain ⟨a₀, a₁, rfl⟩ := exists_lin_of_vars_pair (by decide : (0 : Fin 7) ≠ 4) hQ_hom hQ_vars04
      exact ⟨rfl, a₀, a₁, hPQ⟩
    · by_cases hr3 : r = 3
      · subst hr3; right; right; left
        obtain ⟨c, rfl⟩ := exists_C_mul_X_mul_X_of_vars_pair (by decide : (0 : Fin 7) ≠ 4) hMA_Q hQ_hom hQ_vars04
        exact ⟨rfl, c, by rw [hPQ]; ring⟩
      · right; right; right; refine ⟨by omega, ?_⟩
        have hQ0 : Q = 0 := eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := {0, 4}) hMA_Q hQ_hom
          (fun i hi ↦ by rcases hQ_vars04 i hi with rfl | rfl <;> simp) (by simp; omega)
        rw [hPQ, hQ0, mul_zero]

/-- **`core` `DF-4 (3d)`, Family 1 (`Sf = {1, 2}, U = {3}`, `r = 1`: `P = l₂ - l₁`):**
2 zero-column monomials on Face 3 kill `H 4 5 = 0`! -/
theorem core_df4_3d_sf12_r1_kills_H45
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_next : MvPolynomial (Fin 7) K} {e3 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) (X 5 - X 4 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (X 5 - X 4 : MvPolynomial (Fin 7) K)) :
    H 4 5 = 0 := by
  have hpd4 : pderiv (4 : Fin 7) (X 5 - X 4 : MvPolynomial (Fin 7) K) = -1 := by simp [map_sub, pderiv_X]
  have hpd5 : pderiv (5 : Fin 7) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 1 := by simp [map_sub, pderiv_X]
  have hpd6 : pderiv (6 : Fin 7) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by simp [map_sub, pderiv_X]
  have hP0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = X 9 - X 10 := by
    simp [jacLin_core_eq_X, coreRen]
  rw [sum3_up_core, upSolveFace_c2.1, upSolveFace_c2.2.1, upSolveFace_c2.2.2,
    hpd4, hpd5, hpd6, hP0, map_neg, map_one, map_zero, neg_one_mul, one_mul, zero_mul, add_zero] at hO3
  have hO3' : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next + (lowerQuad H 1 - lowerQuad H 0) =
      (X 9 - X 10) * linForm11 e3 := by convert hO3 using 1 <;> ring
  have he3_7 : e3 7 = 0 := by
    have h := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0] (by decide)
    rw [MvPolynomial.coeff_sub, coeff_X_sub_X_mul_core,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 7 9 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 7 9 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [coeff_linForm11_mon11 e3 _ 7 (by decide)] at h
    linear_combination -h
  have h := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] (by decide)
  rw [MvPolynomial.coeff_sub, coeff_X_sub_X_mul_core,
    coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide),
    coeff_lowerQuad_mon11_ne H hSym 0 _ 7 10 (by decide) (by decide)] at h
  dsimp [lowVarSlot] at h
  rw [coeff_linForm11_mon11 e3 _ 7 (by decide)] at h
  rw [hSym 4 5]; linear_combination h - he3_7

/-- **`core` `DF-4 (3d)`, Family 2 (`Sf = {1}, U = {2, 3}`, `r = 1`: `P = l₂ - w₀₃`):**
2 zero-column monomials on Face 3 kill `H 4 5 = 0`! -/
theorem core_df4_3d_sf1_r1_kills_H45
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_next : MvPolynomial (Fin 7) K} {e3 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) (X 5 - X 3 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (X 5 - X 3 : MvPolynomial (Fin 7) K)) :
    H 4 5 = 0 := by
  have hpd4 : pderiv (4 : Fin 7) (X 5 - X 3 : MvPolynomial (Fin 7) K) = 0 := by simp [map_sub, pderiv_X]
  have hpd5 : pderiv (5 : Fin 7) (X 5 - X 3 : MvPolynomial (Fin 7) K) = 1 := by simp [map_sub, pderiv_X]
  have hpd6 : pderiv (6 : Fin 7) (X 5 - X 3 : MvPolynomial (Fin 7) K) = 0 := by simp [map_sub, pderiv_X]
  have hP0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (X 5 - X 3 : MvPolynomial (Fin 7) K) = X 9 - X 7 := by
    simp [jacLin_core_eq_X, coreRen]
  rw [sum3_up_core, upSolveFace_c2.1, upSolveFace_c2.2.1, upSolveFace_c2.2.2,
    hpd4, hpd5, hpd6, hP0, map_one, map_zero, zero_mul, one_mul, zero_mul, zero_add, add_zero] at hO3
  have hO3' : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next + lowerQuad H 1 =
      (X 9 - X 7) * linForm11 e3 := by convert hO3 using 1; ring
  have he3_10 : e3 10 = 0 := by
    have h := extract_zcol_core hO3' 9 coreJac_2_col9_zero ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] (by decide)
    rw [coeff_X_sub_X_mul_core, coeff_lowerQuad_mon11_ne H hSym 1 _ 9 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [coeff_linForm11_mon11 e3 _ 10 (by decide)] at h
    linear_combination -h
  have h := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] (by decide)
  rw [coeff_X_sub_X_mul_core, coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide)] at h
  dsimp [lowVarSlot] at h
  rw [coeff_linForm11_mon11 e3 _ 10 (by decide)] at h
  rw [hSym 4 5]; linear_combination h - he3_10

/-- **`core` `DF-4 (3d)`, Family 3 (`Sf = {1}, U = {2, 3}`, `r = 2`: `P = (l₂ - w₀₃)(a₀ s₀ + a₁ l₁)`):**
Universal over ALL `(a₀, a₁) ≠ (0, 0)` via 3 zero-column monomials! -/
theorem core_df4_3d_sf1_r2_kills_H45
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {a₀ a₁ : K} (ha : a₀ ≠ 0 ∨ a₁ ≠ 0)
    {P_next : MvPolynomial (Fin 7) K} {e2 e3 : Fin 11 → K}
    (hO2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 1))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 3) * (C a₀ * X 0 + C a₁ * X 4))) *
             lowerQuad H (upSolveFace 1 k) =
           linForm11 e2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 5 - X 3) * (C a₀ * X 0 + C a₁ * X 4)))
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 3) * (C a₀ * X 0 + C a₁ * X 4))) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 5 - X 3) * (C a₀ * X 0 + C a₁ * X 4))) :
    H 4 5 = 0 := by
  let P : MvPolynomial (Fin 7) K := (X 5 - X 3) * (C a₀ * X 0 + C a₁ * X 4)
  have hpd4 : pderiv (4 : Fin 7) P = C a₁ * (X 5 - X 3) := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hpd5 : pderiv (5 : Fin 7) P = C a₀ * X 0 + C a₁ * X 4 := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hpd6 : pderiv (6 : Fin 7) P = 0 := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hP0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P = (X 9 - X 7) * (C a₀ * X 1 + C a₁ * X 10) := by
    dsimp only [P]; simp [algebraMap_eq, jacLin_core_eq_X, coreRen]
  have hJ2_d : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (X 5 - X 3 : MvPolynomial (Fin 7) K) = 0 := by
    simp [jacLin_core_eq_X, coreRen]
  have hJ3_d : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (X 5 - X 3 : MvPolynomial (Fin 7) K) = 0 := by
    simp [jacLin_core_eq_X, coreRen]
  have hJ2_Q : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (C a₀ * X 0 + C a₁ * X 4) = C a₀ * X 2 + C a₁ * X 10 := by
    simp [algebraMap_eq, jacLin_core_eq_X, coreRen]
  have hJ3_Q : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (C a₀ * X 0 + C a₁ * X 4) = C a₀ * X 3 + C a₁ * X 10 := by
    simp [algebraMap_eq, jacLin_core_eq_X, coreRen]
  rw [sum3_up_core, upSolveFace_c1.1, upSolveFace_c1.2.1, upSolveFace_c1.2.2] at hO2
  rw [sum3_up_core, upSolveFace_c2.1, upSolveFace_c2.2.1, upSolveFace_c2.2.2] at hO3
  rw [show ((X 5 - X 3) * (C a₀ * X 0 + C a₁ * X 4) : MvPolynomial (Fin 7) K) = P from rfl] at hO2 hO3
  rw [hpd4, hpd5, hpd6, hP0, map_mul, hJ2_d, mul_zero, zero_mul, zero_add, hJ2_Q, map_zero, zero_mul, add_zero] at hO2
  rw [hpd4, hpd5, hpd6, hP0, map_mul, hJ3_d, mul_zero, zero_mul, zero_add, hJ3_Q, map_zero, zero_mul, add_zero] at hO3
  have hO2' : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_next +
      (C a₀ * (X 2 * lowerQuad H 2) + C a₁ * (X 10 * lowerQuad H 2)) =
      C a₀ * (X 1 * ((X 9 - X 7) * linForm11 e2)) + C a₁ * (X 10 * ((X 9 - X 7) * linForm11 e2)) := by
    convert hO2 using 1 <;> ring
  have hO3' : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
      (C a₀ * (X 3 * lowerQuad H 1) + C a₁ * (X 10 * lowerQuad H 1)) =
      C a₀ * (X 1 * ((X 9 - X 7) * linForm11 e3)) + C a₁ * (X 10 * ((X 9 - X 7) * linForm11 e3)) := by
    convert hO3 using 1 <;> ring
  by_cases ha0 : a₀ ≠ 0
  · -- Face 2 at [2, 7, 9] (zcol = 7, v1 = v10 = 0 kills RHS immediately!)
    have h := extract_zcol_core hO2' 7 coreJac_1_col7_zero ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
    rw [ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 11 → ℕ) 2 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 11 → ℕ) 10 = 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 11 → ℕ) 1 = 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 11 → ℕ) 10 = 0),
      coeff_lowerQuad_mon11_ne H hSym 2 _ 7 9 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    have hmul : a₀ * H 4 5 = 0 := by rw [hSym 4 5]; linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left ha0
  · push Not at ha0; subst ha0
    have ha1 : a₁ ≠ 0 := ha.resolve_left (by simp)
    -- Face 3 at [9, 10^2] (zcol = 9) kills `a₁ * e3 10`; [7, 10^2] (zcol = 7) kills `a₁ * H 4 5`!
    have h1 := extract_zcol_core hO3' 9 coreJac_2_col9_zero ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, zero_mul, zero_add] at h1
    rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2] : Fin 11 → ℕ) 10 ≠ 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2] : Fin 11 → ℕ) 10 ≠ 0),
      coeff_X_sub_X_mul_core,
      ite_eq_right (by decide : dec1 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2] 10 9 ≠ 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2] 10 7 = 0),
      coeff_lowerQuad_mon11_ne H hSym 1 _ 9 10 (by decide) (by decide)] at h1
    dsimp [lowVarSlot] at h1
    rw [coeff_linForm11_mon11 e3 _ 10 (by decide)] at h1
    have h2 := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, zero_mul, zero_add] at h2
    rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2] : Fin 11 → ℕ) 10 ≠ 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2] : Fin 11 → ℕ) 10 ≠ 0),
      coeff_X_sub_X_mul_core,
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2] 10 9 = 0),
      ite_eq_right (by decide : dec1 ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2] 10 7 ≠ 0),
      coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide)] at h2
    dsimp [lowVarSlot] at h2
    rw [coeff_linForm11_mon11 e3 _ 10 (by decide)] at h2
    have hmul : a₁ * H 4 5 = 0 := by rw [hSym 4 5]; linear_combination h2 + h1
    exact (mul_eq_zero.mp hmul).resolve_left ha1

/-- **`core` `DF-4 (3d)`, Family 4 (`Sf = {1}, U = {2, 3}`, `r = 3`: `P = (l₂ - w₀₃) s₀ l₁`):**
ONE single zero-column monomial on Face 2 (`[2, 7, 9, 10]`, `zcol = 7`) kills `H 4 5 = 0`! -/
theorem core_df4_3d_sf1_r3_kills_H45
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_next : MvPolynomial (Fin 7) K} {e2 : Fin 11 → K}
    (hO2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 1))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 3) * X 0 * X 4 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 1 k) =
           linForm11 e2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 5 - X 3) * X 0 * X 4 : MvPolynomial (Fin 7) K)) :
    H 4 5 = 0 := by
  let P : MvPolynomial (Fin 7) K := (X 5 - X 3) * X 0 * X 4
  have hpd4 : pderiv (4 : Fin 7) P = (X 5 - X 3) * X 0 := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hpd5 : pderiv (5 : Fin 7) P = X 0 * X 4 := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hpd6 : pderiv (6 : Fin 7) P = 0 := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hP0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P = X 1 * (X 10 * (X 9 - X 7)) := by
    dsimp only [P]; simp [jacLin_core_eq_X, coreRen]; ring
  have hJ2_d : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) ((X 5 - X 3) * X 0 : MvPolynomial (Fin 7) K) = 0 := by
    simp [jacLin_core_eq_X, coreRen]
  have hJ2_Q : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (X 0 * X 4 : MvPolynomial (Fin 7) K) = X 2 * X 10 := by
    simp [jacLin_core_eq_X, coreRen]
  rw [sum3_up_core, upSolveFace_c1.1, upSolveFace_c1.2.1, upSolveFace_c1.2.2,
    show ((X 5 - X 3) * X 0 * X 4 : MvPolynomial (Fin 7) K) = P from rfl,
    hpd4, hpd5, hpd6, hP0, hJ2_d, hJ2_Q, map_zero, zero_mul, zero_mul, zero_add, add_zero] at hO2
  have hO2' : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_next + X 2 * (X 10 * lowerQuad H 2) =
      X 1 * (X 10 * (X 9 - X 7) * linForm11 e2) := by convert hO2 using 1 <;> ring
  have h := extract_zcol_core hO2' 7 coreJac_1_col7_zero ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1] (by decide)
  rw [coeff_X_mul_mon11, coeff_X_mul_mon11, coeff_X_mul_mon11,
    ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1] : Fin 11 → ℕ) 2 ≠ 0),
    ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1] 2 10 ≠ 0),
    ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1] : Fin 11 → ℕ) 1 = 0),
    coeff_lowerQuad_mon11_ne H hSym 2 _ 7 9 (by decide) (by decide)] at h
  dsimp [lowVarSlot] at h
  rw [hSym 4 5]; linear_combination h

/-- **Unified `core` `DF-4 (3d)` Kill (`vars ⊆ {s₀, w₀₃, l₁, l₂}`):**
In BOTH configurations (`Sf = {1, 2}, U = {3}` and `Sf = {1}, U = {2, 3}`), forces `H 4 5 = 0`! -/
theorem core_df4_3d_kills_H45 [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_r P_next : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P_r) (hHom : P_r.IsHomogeneous r) (hr : 1 ≤ r) (hPne : P_r ≠ 0)
    (hvars : ∀ i : Fin 7, i ∈ P_r.vars → i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5)
    {e2 e3 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r)
    (hzero3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_r = 0)
    (hface2 :
      (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_r = MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r) ∨
      (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_r = 0 ∧
       MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_next +
         ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv (Fin.natAdd 4 k) P_r) *
           lowerQuad H (upSolveFace 1 k) =
         linForm11 e2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r)) :
    H 4 5 = 0 := by
  have hscale (c : K) (hc : c ≠ 0) (Q : MvPolynomial (Fin 7) K) (hPQ : P_r = C c * Q)
      (fc : Fin 4) (ec : Fin 11 → K)
      (hO : MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) P_next +
            ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (pderiv (Fin.natAdd 4 k) P_r) *
              lowerQuad H (upSolveFace fc k) =
            linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r) :
      MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (C c⁻¹ * P_next) +
        ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (pderiv (Fin.natAdd 4 k) Q) *
          lowerQuad H (upSolveFace fc k) =
        linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q := by
    have hmul := congrArg (fun f : MvPolynomial (Fin 11) K ↦ C c⁻¹ * f) hO
    rw [hPQ, mul_add, Finset.mul_sum] at hmul
    have hL1 : C c⁻¹ * MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) P_next =
        MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (C c⁻¹ * P_next) := by
      rw [map_mul, aeval_C, algebraMap_eq]
    have hL2 : ∀ k : Fin 3,
        C c⁻¹ * (MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (pderiv (Fin.natAdd 4 k) (C c * Q)) *
          lowerQuad H (upSolveFace fc k)) =
        MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (pderiv (Fin.natAdd 4 k) Q) *
          lowerQuad H (upSolveFace fc k) := fun k ↦ by
      rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
        map_mul, aeval_C, algebraMap_eq, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    have hR : C c⁻¹ * (linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (C c * Q)) =
        linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q := by
      rw [map_mul, aeval_C, algebraMap_eq]
      calc C c⁻¹ * (linForm11 ec * (C c * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q))
          = (C c⁻¹ * C c) * (linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q) := by ring
        _ = linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q := by
          rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [hL1, hR] at hmul; simp_rw [hL2] at hmul; exact hmul
  rcases hface2 with hinv2 | ⟨hzero2, hO2⟩
  · rcases core_df4_3d_census_Sf12_U3 hMA hHom hr hvars hinv2 hzero3 with ⟨_, c, hPQ⟩ | ⟨_, hP0⟩
    · have hc : c ≠ 0 := fun h0 ↦ hPne (by rw [hPQ, h0, map_zero, zero_mul])
      exact core_df4_3d_sf12_r1_kills_H45 hSym (hscale c hc _ hPQ 2 e3 hO3)
    · exact absurd hP0 hPne
  · rcases core_df4_3d_census_Sf1_U23 hMA hHom hr hvars hzero2 with
      ⟨_, c, hPQ⟩ | ⟨_, a₀, a₁, hPQ⟩ | ⟨_, c, hPQ⟩ | ⟨_, hP0⟩
    · have hc : c ≠ 0 := fun h0 ↦ hPne (by rw [hPQ, h0, map_zero, zero_mul])
      exact core_df4_3d_sf1_r1_kills_H45 hSym (hscale c hc _ hPQ 2 e3 hO3)
    · have ha : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hPne (by rw [hPQ, hnone.1, hnone.2]; simp)
      rw [hPQ] at hO2 hO3
      exact core_df4_3d_sf1_r2_kills_H45 hSym ha hO2 hO3
    · have hc : c ≠ 0 := fun h0 ↦ hPne (by rw [hPQ, h0, map_zero, zero_mul])
      exact core_df4_3d_sf1_r3_kills_H45 hSym (hscale c hc _ hPQ 1 e2 hO2)
    · exact absurd hP0 hPne

/-- **`core` Usable Face 2 Census (`Sf = {1, 2}, U = {3, 4}`, ALL degrees `r ≥ 1`):**
ONLY `P = (l₂ - l₁) * Q(w₀₁, l₃)` survives (`r = 1, 2, 3`, dims `1, 2, 1`; `P = 0` for `r ≥ 4`)! -/
theorem core_census_Sf12_U34 [CharZero K]
    {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hinv2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P = MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P)
    (hzero4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P = 0) :
    (r = 1 ∧ ∃ c : K, P = C c * (X 5 - X 4)) ∨
    (r = 2 ∧ ∃ a₀ a₁ : K, P = (X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6)) ∨
    (r = 3 ∧ ∃ c : K, P = C c * ((X 5 - X 4) * X 1 * X 6)) ∨
    (4 ≤ r ∧ P = 0) := by
  have h2 := vars_subset_of_p0_face2_eq (0 : K) hinv2
  have hvarsP : ∀ i : Fin 7, i ∈ P.vars → i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6 := fun i hi ↦ by
    fin_cases i
    · exact False.elim (h2.1 hi)
    · exact Or.inl rfl
    · exact False.elim (h2.2.1 hi)
    · exact False.elim (h2.2.2 hi)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨R, Q, hPQR, h5R, h5Q, hMA_R, hMA_Q, hR_sub, hQ_sub⟩ := multiaffine_decomp_var hMA 5
  have hQ_vars : ∀ i : Fin 7, i ∈ Q.vars → i = 1 ∨ i = 4 ∨ i = 6 := fun i hi ↦ by
    rcases hvarsP i (hQ_sub i hi) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (h5Q hi)
    · exact Or.inr (Or.inr rfl)
  have hR_vars : ∀ i : Fin 7, i ∈ R.vars → i = 1 ∨ i = 4 ∨ i = 6 := fun i hi ↦ by
    rcases hvarsP i (hR_sub i hi) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (h5R hi)
    · exact Or.inr (Or.inr rfl)
  have hQR0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (R + X 4 * Q) = 0 := by
    rw [← hzero4, hPQR, map_add, map_mul, map_add, map_mul, aeval_X, aeval_X,
      jacLin_core_eq_X, jacLin_core_eq_X]; rfl
  have hR_eq : R = -(X 4 * Q) := by
    have heq := eq_zero_of_aeval_core_eq_zero_of_injOn (c := 3) (S := {1, 4, 6}) (P := R + X 4 * Q)
      (fun i hi ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with hR' | hL'
        · rcases hR_vars i hR' with rfl | rfl | rfl <;> simp
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL') with hX | hQ'
          · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX; simp [hX]
          · rcases hQ_vars i hQ' with rfl | rfl | rfl <;> simp)
      ![0, 0, 0, 0, 0, 0, 0, X 1, 0, X 6, X 4]
      (fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
      hQR0
    linear_combination heq
  have hPQ : P = (X 5 - X 4) * Q := by rw [hPQR, hR_eq]; ring
  have h4Q : (4 : Fin 7) ∉ Q.vars := by
    intro h4
    rcases (MvPolynomial.mem_vars_iff_mem_support 4).mp h4 with ⟨d, hd, hd4⟩
    have hd4_eq : d 4 = 1 := by
      have hle := MvPolynomial.degreeOf_le_iff.mp (hMA_Q 4) d hd
      have hne := Finsupp.mem_support_iff.mp hd4; omega
    have hd5 : d 5 = 0 := by
      by_contra h5; exact h5Q ((MvPolynomial.mem_vars_iff_mem_support 5).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h5⟩)
    have hcoeff_P : P.coeff (d + Finsupp.single 4 1) = -Q.coeff d := by
      rw [hPQ, sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul',
        ite_eq_right (by rw [Finsupp.mem_support_iff]; simp [hd5]),
        ite_eq_left (by rw [Finsupp.mem_support_iff]; simp)]
      have hsub : d + Finsupp.single 4 1 - Finsupp.single 4 1 = d := by
        ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hj : j = 4
        · subst hj; simp
        · simp [Ne.symm hj]
      rw [hsub, zero_sub]
    have hnz : P.coeff (d + Finsupp.single 4 1) ≠ 0 := by
      rw [hcoeff_P]; exact neg_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
    have hdeg4 := MvPolynomial.degreeOf_le_iff.mp (hMA 4) (d + Finsupp.single 4 1) (MvPolynomial.mem_support_iff.mpr hnz)
    simp [hd4_eq] at hdeg4
  have hQ_vars16 : ∀ i : Fin 7, i ∈ Q.vars → i = 1 ∨ i = 6 := fun i hi ↦ by
    rcases hQ_vars i hi with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (h4Q hi)
    · exact Or.inr rfl
  have hL_hom : (X 5 - X 4 : MvPolynomial (Fin 7) K).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K 5).sub (MvPolynomial.isHomogeneous_X K 4)
  have hL_ne : (X 5 - X 4 : MvPolynomial (Fin 7) K) ≠ 0 := by
    intro h0; have := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff (Finsupp.single 5 1)) h0
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  have hQ_hom : Q.IsHomogeneous (r - 1) :=
    isHomogeneous_of_mul_hom_one hL_hom hL_ne (by rw [show r - 1 + 1 = r from by omega, ← hPQ]; exact hHom)
  by_cases hr1 : r = 1
  · subst hr1; left; obtain ⟨c, rfl⟩ := exists_C_of_isHomogeneous_zero hQ_hom
    exact ⟨rfl, c, by rw [hPQ]; ring⟩
  · by_cases hr2 : r = 2
    · subst hr2; right; left
      obtain ⟨a₀, a₁, rfl⟩ := exists_lin_of_vars_pair (by decide : (1 : Fin 7) ≠ 6) hQ_hom hQ_vars16
      exact ⟨rfl, a₀, a₁, hPQ⟩
    · by_cases hr3 : r = 3
      · subst hr3; right; right; left
        obtain ⟨c, rfl⟩ := exists_C_mul_X_mul_X_of_vars_pair (by decide : (1 : Fin 7) ≠ 6) hMA_Q hQ_hom hQ_vars16
        exact ⟨rfl, c, by rw [hPQ]; ring⟩
      · right; right; right; refine ⟨by omega, ?_⟩
        have hQ0 : Q = 0 := eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := {1, 6}) hMA_Q hQ_hom
          (fun i hi ↦ by rcases hQ_vars16 i hi with rfl | rfl <;> simp) (by simp; omega)
        rw [hPQ, hQ0, mul_zero]

/-- **`core` Usable Face 2, Family 1 (`r = 1`: `P = l₂ - l₁`):**
5 zero-column monomials kill `H 4 5 = H 4 6 = H 5 6 = 0`! -/
theorem core_u2_r1_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_next : MvPolynomial (Fin 7) K} {e3 e4 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) (X 5 - X 4 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (X 5 - X 4 : MvPolynomial (Fin 7) K))
    (hO4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 3))
               (pderiv (Fin.natAdd 4 k) (X 5 - X 4 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (X 5 - X 4 : MvPolynomial (Fin 7) K)) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have hH45 : H 4 5 = 0 := core_df4_3d_sf12_r1_kills_H45 hSym hO3
  have hpd4 : pderiv (4 : Fin 7) (X 5 - X 4 : MvPolynomial (Fin 7) K) = -1 := by simp [map_sub, pderiv_X]
  have hpd5 : pderiv (5 : Fin 7) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 1 := by simp [map_sub, pderiv_X]
  have hpd6 : pderiv (6 : Fin 7) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by simp [map_sub, pderiv_X]
  have hP0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = X 9 - X 10 := by
    simp [jacLin_core_eq_X, coreRen]
  rw [sum3_up_core, upSolveFace_c2.1, upSolveFace_c2.2.1, upSolveFace_c2.2.2,
    hpd4, hpd5, hpd6, hP0, map_neg, map_one, map_zero, neg_one_mul, one_mul, zero_mul, add_zero] at hO3
  rw [sum3_up_core, upSolveFace_c3.1, upSolveFace_c3.2.1, upSolveFace_c3.2.2,
    hpd4, hpd5, hpd6, hP0, map_neg, map_one, map_zero, neg_one_mul, one_mul, zero_mul, add_zero] at hO4
  have hO3' : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next + (lowerQuad H 1 - lowerQuad H 0) =
      (X 9 - X 10) * linForm11 e3 := by convert hO3 using 1 <;> ring
  have hO4' : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next + (lowerQuad H 1 - lowerQuad H 0) =
      (X 9 - X 10) * linForm11 e4 := by convert hO4 using 1 <;> ring
  have hH56 : H 5 6 = 0 := by
    have h := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0] (by decide)
    rw [MvPolynomial.coeff_sub, coeff_X_sub_X_mul_core,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 7 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h; rw [hSym 5 6]; linear_combination h
  have he4_6 : e4 6 = 0 := by
    have h := extract_zcol_core hO4' 6 coreJac_3_col6_zero ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0] (by decide)
    rw [MvPolynomial.coeff_sub, coeff_X_sub_X_mul_core,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 9 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 9 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h; rw [coeff_linForm11_mon11 e4 _ 6 (by decide)] at h; linear_combination -h
  have hH46 : H 4 6 = 0 := by
    have h := extract_zcol_core hO4' 6 coreJac_3_col6_zero ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1] (by decide)
    rw [MvPolynomial.coeff_sub, coeff_X_sub_X_mul_core,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h; rw [coeff_linForm11_mon11 e4 _ 6 (by decide)] at h
    rw [hSym 4 6]; linear_combination h - he4_6
  exact ⟨hH45, hH46, hH56⟩

/-- **`core` Usable Face 2, Family 2 (`r = 2`: `P = (l₂ - l₁)(a₀ w₀₁ + a₁ l₃)`):**
Universal over ALL `(a₀, a₁) ≠ (0, 0)` via 7 zero-column monomials! -/
theorem core_u2_r2_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {a₀ a₁ : K} (ha : a₀ ≠ 0 ∨ a₁ ≠ 0)
    {P_next : MvPolynomial (Fin 7) K} {e3 e4 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6))) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6)))
    (hO4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 3))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6))) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6))) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  let P : MvPolynomial (Fin 7) K := (X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6)
  have hpd4 : pderiv (4 : Fin 7) P = -(C a₀ * X 1 + C a₁ * X 6) := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hpd5 : pderiv (5 : Fin 7) P = C a₀ * X 1 + C a₁ * X 6 := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hpd6 : pderiv (6 : Fin 7) P = C a₁ * (X 5 - X 4) := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hP0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P = (X 9 - X 10) * (C a₀ * X 5 + C a₁ * X 8) := by
    dsimp only [P]; simp [algebraMap_eq, jacLin_core_eq_X, coreRen]
  have hJ3_Q : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (C a₀ * X 1 + C a₁ * X 6) = C a₀ * X 6 + C a₁ * X 8 := by
    simp [algebraMap_eq, jacLin_core_eq_X, coreRen]
  have hJ4_Q : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (C a₀ * X 1 + C a₁ * X 6) = C a₀ * X 7 + C a₁ * X 9 := by
    simp [algebraMap_eq, jacLin_core_eq_X, coreRen]
  have hJ3_d : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by
    simp [jacLin_core_eq_X, coreRen]
  have hJ4_d : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by
    simp [jacLin_core_eq_X, coreRen]
  rw [sum3_up_core, upSolveFace_c2.1, upSolveFace_c2.2.1, upSolveFace_c2.2.2] at hO3
  rw [sum3_up_core, upSolveFace_c3.1, upSolveFace_c3.2.1, upSolveFace_c3.2.2] at hO4
  rw [show ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6) : MvPolynomial (Fin 7) K) = P from rfl] at hO3 hO4
  rw [hpd4, hpd5, hpd6, hP0, map_neg, map_mul, hJ3_Q, hJ3_d, mul_zero, zero_mul, add_zero] at hO3
  rw [hpd4, hpd5, hpd6, hP0, map_neg, map_mul, hJ4_Q, hJ4_d, mul_zero, zero_mul, add_zero] at hO4
  have hO3' : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
      (C a₀ * (X 6 * (lowerQuad H 1 - lowerQuad H 0)) + C a₁ * (X 8 * (lowerQuad H 1 - lowerQuad H 0))) =
      C a₀ * (X 5 * ((X 9 - X 10) * linForm11 e3)) + C a₁ * (X 8 * ((X 9 - X 10) * linForm11 e3)) := by
    convert hO3 using 1 <;> ring
  have hO4' : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
      (C a₀ * (X 7 * (lowerQuad H 1 - lowerQuad H 0)) + C a₁ * (X 9 * (lowerQuad H 1 - lowerQuad H 0))) =
      C a₀ * (X 5 * ((X 9 - X 10) * linForm11 e4)) + C a₁ * (X 8 * ((X 9 - X 10) * linForm11 e4)) := by
    convert hO4 using 1 <;> ring
  -- 1. H56: face 3 at [6^2, 7] and [6, 7, 8]
  have hH56_0 : a₀ * H 5 6 = 0 := by
    have h := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
    rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 6 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 8 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 5 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 8 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 7 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h; rw [hSym 5 6]; linear_combination h
  have hH56_1 : a₁ * H 5 6 = 0 := by
    have h := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
    rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] : Fin 11 → ℕ) 6 ≠ 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] : Fin 11 → ℕ) 8 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] : Fin 11 → ℕ) 5 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] : Fin 11 → ℕ) 8 ≠ 0),
      coeff_X_sub_X_mul_core,
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] 8 9 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] 8 10 = 0),
      MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 7 8 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 7 8 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 7 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h; rw [hSym 5 6]; linear_combination h
  have hH56 : H 5 6 = 0 := ha.elim (fun h0 ↦ (mul_eq_zero.mp hH56_0).resolve_left h0)
    (fun h1 ↦ (mul_eq_zero.mp hH56_1).resolve_left h1)
  -- 2. H46: face 4 at [6, 7, 10] and [6, 9, 10] (v5 = v8 = 0 kills RHS immediately!)
  have hH46_0 : a₀ * H 4 6 = 0 := by
    have h := extract_zcol_core hO4' 6 coreJac_3_col6_zero ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
    rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 7 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 9 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 5 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 8 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h; rw [hSym 4 6]; linear_combination h
  have hH46_1 : a₁ * H 4 6 = 0 := by
    have h := extract_zcol_core hO4' 6 coreJac_3_col6_zero ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
    rw [ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 7 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 9 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 5 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 8 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h; rw [hSym 4 6]; linear_combination h
  have hH46 : H 4 6 = 0 := ha.elim (fun h0 ↦ (mul_eq_zero.mp hH46_0).resolve_left h0)
    (fun h1 ↦ (mul_eq_zero.mp hH46_1).resolve_left h1)
  -- 3. H45: face 3 at [6, 7, 10] (`a₀ ≠ 0`); if `a₀ = 0`, `[7, 8, 9]` and `[7, 8, 10]`!
  have hH45 : H 4 5 = 0 := by
    by_cases ha0 : a₀ ≠ 0
    · have h := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] (by decide)
      simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
      rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 6 ≠ 0),
        ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 8 = 0),
        ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 5 = 0),
        ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 8 = 0),
        MvPolynomial.coeff_sub,
        coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide),
        coeff_lowerQuad_mon11_ne H hSym 0 _ 7 10 (by decide) (by decide)] at h
      dsimp [lowVarSlot] at h
      have hmul : a₀ * H 4 5 = 0 := by rw [hSym 4 5]; linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left ha0
    · push Not at ha0; subst ha0
      have ha1 : a₁ ≠ 0 := ha.resolve_left (by simp)
      have h1 := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0] (by decide)
      simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, zero_mul, zero_add] at h1
      rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0] : Fin 11 → ℕ) 8 ≠ 0),
        ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0] : Fin 11 → ℕ) 8 ≠ 0),
        coeff_X_sub_X_mul_core,
        ite_eq_right (by decide : dec1 ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0] 8 9 ≠ 0),
        ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0] 8 10 = 0),
        MvPolynomial.coeff_sub,
        coeff_lowerQuad_mon11_ne H hSym 1 _ 7 9 (by decide) (by decide),
        coeff_lowerQuad_mon11_ne H hSym 0 _ 7 9 (by decide) (by decide)] at h1
      dsimp [lowVarSlot] at h1; rw [coeff_linForm11_mon11 e3 _ 7 (by decide)] at h1
      have h2 := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] (by decide)
      simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, zero_mul, zero_add] at h2
      rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] : Fin 11 → ℕ) 8 ≠ 0),
        ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] : Fin 11 → ℕ) 8 ≠ 0),
        coeff_X_sub_X_mul_core,
        ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] 8 9 = 0),
        ite_eq_right (by decide : dec1 ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] 8 10 ≠ 0),
        MvPolynomial.coeff_sub,
        coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide),
        coeff_lowerQuad_mon11_ne H hSym 0 _ 7 10 (by decide) (by decide)] at h2
      dsimp [lowVarSlot] at h2; rw [coeff_linForm11_mon11 e3 _ 7 (by decide)] at h2
      have hmul : a₁ * H 4 5 = 0 := by rw [hSym 4 5]; linear_combination h2 + h1
      exact (mul_eq_zero.mp hmul).resolve_left ha1
  exact ⟨hH45, hH46, hH56⟩

/-- **`core` Usable Face 2, Family 3 (`r = 3`: `P = (l₂ - l₁) w₀₁ l₃`):**
3 single pure-H zero-column monomials kill `H 4 5 = H 4 6 = H 5 6 = 0`! -/
theorem core_u2_r3_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_next : MvPolynomial (Fin 7) K} {e3 e4 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * X 1 * X 6 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 5 - X 4) * X 1 * X 6 : MvPolynomial (Fin 7) K))
    (hO4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 3))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * X 1 * X 6 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 5 - X 4) * X 1 * X 6 : MvPolynomial (Fin 7) K)) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  let P : MvPolynomial (Fin 7) K := (X 5 - X 4) * X 1 * X 6
  have hpd4 : pderiv (4 : Fin 7) P = -(X 1 * X 6) := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hpd5 : pderiv (5 : Fin 7) P = X 1 * X 6 := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hpd6 : pderiv (6 : Fin 7) P = (X 5 - X 4) * X 1 := by dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hP0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P = X 5 * (X 8 * (X 9 - X 10)) := by
    dsimp only [P]; simp [jacLin_core_eq_X, coreRen]; ring
  have hJ3_Q : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (X 1 * X 6 : MvPolynomial (Fin 7) K) = X 6 * X 8 := by
    simp [jacLin_core_eq_X, coreRen]
  have hJ4_Q : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (X 1 * X 6 : MvPolynomial (Fin 7) K) = X 7 * X 9 := by
    simp [jacLin_core_eq_X, coreRen]
  have hJ3_d : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) ((X 5 - X 4) * X 1 : MvPolynomial (Fin 7) K) = 0 := by
    simp [jacLin_core_eq_X, coreRen]
  have hJ4_d : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) ((X 5 - X 4) * X 1 : MvPolynomial (Fin 7) K) = 0 := by
    simp [jacLin_core_eq_X, coreRen]
  rw [sum3_up_core, upSolveFace_c2.1, upSolveFace_c2.2.1, upSolveFace_c2.2.2] at hO3
  rw [sum3_up_core, upSolveFace_c3.1, upSolveFace_c3.2.1, upSolveFace_c3.2.2] at hO4
  rw [show ((X 5 - X 4) * X 1 * X 6 : MvPolynomial (Fin 7) K) = P from rfl] at hO3 hO4
  rw [hpd4, hpd5, hpd6, hP0, map_neg, hJ3_Q, hJ3_d, zero_mul, add_zero] at hO3
  rw [hpd4, hpd5, hpd6, hP0, map_neg, hJ4_Q, hJ4_d, zero_mul, add_zero] at hO4
  have hO3' : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next + X 6 * (X 8 * (lowerQuad H 1 - lowerQuad H 0)) =
      X 5 * (X 8 * (X 9 - X 10) * linForm11 e3) := by convert hO3 using 1 <;> ring
  have hO4' : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next + X 7 * (X 9 * (lowerQuad H 1 - lowerQuad H 0)) =
      X 5 * (X 8 * (X 9 - X 10) * linForm11 e4) := by convert hO4 using 1 <;> ring
  have hH45 : H 4 5 = 0 := by
    have h := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1] (by decide)
    rw [coeff_X_mul_mon11, coeff_X_mul_mon11, coeff_X_mul_mon11,
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1] : Fin 11 → ℕ) 6 ≠ 0),
      ite_eq_right (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1] 6 8 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1] : Fin 11 → ℕ) 5 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 7 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h; rw [hSym 4 5]; linear_combination h
  have hH56 : H 5 6 = 0 := by
    have h := extract_zcol_core hO3' 7 coreJac_2_col7_zero ![0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0] (by decide)
    rw [coeff_X_mul_mon11, coeff_X_mul_mon11, coeff_X_mul_mon11,
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0] : Fin 11 → ℕ) 6 ≠ 0),
      ite_eq_right (by decide : dec1 ![0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0] 6 8 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0] : Fin 11 → ℕ) 5 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 7 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h; rw [hSym 5 6]; linear_combination h
  have hH46 : H 4 6 = 0 := by
    have h := extract_zcol_core hO4' 6 coreJac_3_col6_zero ![0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1] (by decide)
    rw [coeff_X_mul_mon11, coeff_X_mul_mon11, coeff_X_mul_mon11,
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1] : Fin 11 → ℕ) 7 ≠ 0),
      ite_eq_right (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1] 7 9 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1] : Fin 11 → ℕ) 5 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h; rw [hSym 4 6]; linear_combination h
  exact ⟨hH45, hH46, hH56⟩

/-- **Unified `core` Usable Face 2 Kill (`Sf = {1, 2}, U = {3, 4}`, ALL degrees `r ≥ 1`):**
Forces `H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0`! -/
theorem core_usable_face2_kills_hess [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_r P_next : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P_r) (hHom : P_r.IsHomogeneous r) (hr : 1 ≤ r) (hPne : P_r ≠ 0)
    {e3 e4 : Fin 11 → K}
    (hinv2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_r = MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r)
    (hzero4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_r = 0)
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r)
    (hO4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have hscale (c : K) (hc : c ≠ 0) (Q : MvPolynomial (Fin 7) K) (hPQ : P_r = C c * Q)
      (fc : Fin 4) (ec : Fin 11 → K)
      (hO : MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) P_next +
            ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (pderiv (Fin.natAdd 4 k) P_r) *
              lowerQuad H (upSolveFace fc k) =
            linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r) :
      MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (C c⁻¹ * P_next) +
        ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (pderiv (Fin.natAdd 4 k) Q) *
          lowerQuad H (upSolveFace fc k) =
        linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q := by
    have hmul := congrArg (fun f : MvPolynomial (Fin 11) K ↦ C c⁻¹ * f) hO
    rw [hPQ, mul_add, Finset.mul_sum] at hmul
    have hL1 : C c⁻¹ * MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) P_next =
        MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (C c⁻¹ * P_next) := by
      rw [map_mul, aeval_C, algebraMap_eq]
    have hL2 : ∀ k : Fin 3,
        C c⁻¹ * (MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (pderiv (Fin.natAdd 4 k) (C c * Q)) *
          lowerQuad H (upSolveFace fc k)) =
        MvPolynomial.aeval (jacLin (coreJac (K := K) fc)) (pderiv (Fin.natAdd 4 k) Q) *
          lowerQuad H (upSolveFace fc k) := fun k ↦ by
      rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
        map_mul, aeval_C, algebraMap_eq, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    have hR : C c⁻¹ * (linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (C c * Q)) =
        linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q := by
      rw [map_mul, aeval_C, algebraMap_eq]
      calc C c⁻¹ * (linForm11 ec * (C c * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q))
          = (C c⁻¹ * C c) * (linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q) := by ring
        _ = linForm11 ec * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q := by
          rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [hL1, hR] at hmul; simp_rw [hL2] at hmul; exact hmul
  rcases core_census_Sf12_U34 hMA hHom hr hinv2 hzero4 with
    ⟨_, c, hPQ⟩ | ⟨_, a₀, a₁, hPQ⟩ | ⟨_, c, hPQ⟩ | ⟨_, hP0⟩
  · have hc : c ≠ 0 := fun h0 ↦ hPne (by rw [hPQ, h0, map_zero, zero_mul])
    exact core_u2_r1_kills_hess hSym (hscale c hc _ hPQ 2 e3 hO3) (hscale c hc _ hPQ 3 e4 hO4)
  · have ha : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hPne (by rw [hPQ, hnone.1, hnone.2]; simp)
    rw [hPQ] at hO3 hO4
    exact core_u2_r2_kills_hess hSym ha hO3 hO4
  · have hc : c ≠ 0 := fun h0 ↦ hPne (by rw [hPQ, h0, map_zero, zero_mul])
    exact core_u2_r3_kills_hess hSym (hscale c hc _ hPQ 2 e3 hO3) (hscale c hc _ hPQ 3 e4 hO4)
  · exact absurd hP0 hPne

end CoreDF4AndUsableFace2

/-! ## Section 3. All Three Faces Unusable (`Sf = {1}, U = {2, 3, 4}`): Branches 1, 2, 3 -/

section CoreAllUnusableBranches123

variable {K : Type*} [Field K]

private theorem two_mv_ne_zero [CharZero K] {σ : Type*} : (2 : MvPolynomial σ K) ≠ 0 := by
  intro h0; have := congrArg (fun f : MvPolynomial σ K ↦ f.coeff 0) h0; simp at this

private theorem eq_zero_of_C_eq_zero {σ : Type*} {c : K} (h : (C c : MvPolynomial σ K) = 0) : c = 0 := by
  have := congrArg (fun f : MvPolynomial σ K ↦ f.coeff 0) h; simpa using this

private theorem pderiv_two_eq_zero {σ : Type*} [DecidableEq σ] (j : σ) :
    pderiv j (2 : MvPolynomial σ K) = 0 := by
  rw [show (2 : MvPolynomial σ K) = C 2 from (map_ofNat (C : K →+* MvPolynomial σ K) 2).symm, pderiv_C]

private theorem aeval_eq_of_eq_on_vars {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {f g : σ → S} {P : MvPolynomial σ R}
    (h : ∀ i ∈ P.vars, f i = g i) : MvPolynomial.aeval f P = MvPolynomial.aeval g P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, aeval_C, aeval_C]
  congr 1; dsimp only [Finsupp.prod]; rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [map_pow, map_pow, aeval_X, aeval_X,
    h i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩)]

/-- Chain rule for `pderiv j (rename f P)`! -/
theorem pderiv_rename_eq_sum {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (f : σ → τ) (j : τ) (P : MvPolynomial σ K) :
    pderiv j (MvPolynomial.rename f P) =
      ∑ i ∈ Finset.univ.filter (fun i : σ ↦ f i = j), MvPolynomial.rename f (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, pderiv_C]
    symm; refine Finset.sum_eq_zero fun i _ ↦ by rw [pderiv_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_add, map_add]
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, pderiv_X, hp,
      smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have hsplit : (∑ i ∈ Finset.univ.filter (fun i : σ ↦ f i = j),
        MvPolynomial.rename f (pderiv i (p * X k))) =
        (∑ i ∈ Finset.univ.filter (fun i : σ ↦ f i = j),
          X (f k) * MvPolynomial.rename f (pderiv i p)) +
        ∑ i ∈ Finset.univ.filter (fun i : σ ↦ f i = j),
          MvPolynomial.rename f p * MvPolynomial.rename f (pderiv i (X k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        MvPolynomial.rename_X]; ring
    rw [hsplit, add_comm]
    congr 1
    by_cases hfk : f k = j
    · subst hfk
      rw [Pi.single_eq_same, mul_one]
      have hmem : k ∈ Finset.univ.filter (fun i : σ ↦ f i = f k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
      rw [Finset.sum_eq_single k]
      · rw [pderiv_X, Pi.single_eq_same, map_one, mul_one]
      · intro i _ hik; rw [pderiv_X, Pi.single_eq_of_ne hik.symm, map_zero, mul_zero]
      · intro hnot; exact False.elim (hnot hmem)
    · rw [Pi.single_eq_of_ne hfk, mul_zero]
      symm; refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≠ k := fun h ↦ hfk (h ▸ (Finset.mem_filter.mp hi).2)
      rw [pderiv_X, Pi.single_eq_of_ne hik.symm, map_zero, mul_zero]

/-- Special case: when `j` has a UNIQUE preimage `i₀` under `coreRen c`,
`pderiv j (aeval (J_c) P) = aeval (J_c) (pderiv i₀ P)`. -/
theorem pderiv_aeval_core_unique (c : Fin 4) (j : Fin 11) (i₀ : Fin 7)
    (huniq : Finset.univ.filter (fun i : Fin 7 ↦ coreRen c i = j) = {i₀})
    (P : MvPolynomial (Fin 7) K) :
    pderiv j (MvPolynomial.aeval (jacLin (coreJac (K := K) c)) P) =
      MvPolynomial.aeval (jacLin (coreJac (K := K) c)) (pderiv i₀ P) := by
  rw [aeval_jacLin_core_eq_rename, aeval_jacLin_core_eq_rename, pderiv_rename_eq_sum, huniq,
    Finset.sum_singleton]

/-- Every `P ∈ ann(im J₂)` satisfies `(∂_{l₁} P)(J₂) = 0`, `(∂_{l₁} P)(J₃) = 0`, and `(∂_{l₁} P)(J₄) = 0`! -/
theorem core_ann_imJ2_pderiv4_eq_zero {P : MvPolynomial (Fin 7) K}
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P = 0) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 4 P) = 0 ∧
    MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 4 P) = 0 ∧
    MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 4 P) = 0 := by
  have h1 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 4 P) = 0 := by
    rw [← pderiv_aeval_core_unique 1 10 4 (by decide) P, hzero2, map_zero]
  exact ⟨h1, aeval_core2_eq_zero_of_core1 h1, aeval_core3_eq_zero_of_core1 h1⟩

/-- Every `P ∈ ann(im J₂)` satisfies `(∂_{w₀₂} P)(J₂) = -(∂_{l₃} P)(J₂)`. -/
theorem core_ann_imJ2_pderiv2_eq_neg_pderiv6 {P : MvPolynomial (Fin 7) K}
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P = 0) :
    MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 2 P) =
      -MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 6 P) := by
  have h := congrArg (pderiv (8 : Fin 11)) hzero2
  rw [aeval_jacLin_core_eq_rename, pderiv_rename_eq_sum, map_zero] at h
  have hf : Finset.univ.filter (fun i : Fin 7 ↦ coreRen 1 i = 8) = {2, 6} := by decide
  rw [hf, Finset.sum_pair (by decide : (2 : Fin 7) ≠ 6),
    ← aeval_jacLin_core_eq_rename, ← aeval_jacLin_core_eq_rename] at h
  linear_combination h

/-- No nonzero multiaffine homogeneous `P ∈ ann(im J₂)` exists in degree `r ≥ 7`! -/
theorem core_ann_imJ2_eq_zero_of_deg_ge_7 {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous r) (hr : 7 ≤ r)
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P = 0) :
    P = 0 := by
  by_cases hr7 : r = 7
  · subst hr7
    -- Every monomial `d ∈ P.support` must be `fun _ ↦ 1`!
    let full : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
    have hfull_apply : ∀ i : Fin 7, full i = 1 := fun i ↦ rfl
    have hPeq : P = monomial full (P.coeff full) := by
      ext d
      rw [MvPolynomial.coeff_monomial]
      by_cases hd : d = full
      · subst hd; rw [ite_eq_left rfl]
      · rw [ite_eq_right (Ne.symm hd)]
        by_contra hnz
        have hmem : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hnz
        have hle : ∀ i : Fin 7, d i ≤ 1 := fun i ↦ MvPolynomial.degreeOf_le_iff.mp (hMA i) d hmem
        have hsum : ∑ i : Fin 7, d i = 7 := by
          have hw := hHom hnz
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw
          simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
        have heq1 : ∀ i : Fin 7, d i = 1 := fun i ↦ by
          by_contra hne1
          have h0 : d i = 0 := by have := hle i; omega
          have hlt : ∑ j : Fin 7, d j ≤ 6 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h0, zero_add]
            calc ∑ j ∈ Finset.univ.erase i, d j
                ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := Finset.sum_le_sum fun j _ ↦ hle j
              _ = (Finset.univ.erase i).card := by simp
              _ = 6 := by simp
          omega
        exact hd (Finsupp.ext fun i ↦ (heq1 i).trans (hfull_apply i).symm)
    rw [hPeq, aeval_jacLin_core_eq_rename, MvPolynomial.rename_monomial] at hzero2
    have hc := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.mapDomain (coreRen 1) full)) hzero2
    rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rw [hPeq, hc, map_zero]
  · exact eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := Finset.univ) hMA hHom
      (fun _ _ ↦ Finset.mem_univ _) (by simp; omega)

/-- Polynomial-domain variable-absence lemma: if `f * g = h`, `j ∉ h.vars`, and `j ∈ g.vars`,
then `f = 0`! Proved cleanly via the univariate polynomial map `toPoly j`. -/
theorem eq_zero_of_mul_eq_notMem_vars {σ : Type*} [DecidableEq σ]
    {f g h : MvPolynomial σ K} {j : σ}
    (heq : f * g = h) (hh : j ∉ h.vars) (hg : j ∈ g.vars) : f = 0 := by
  let toP : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
    MvPolynomial.aeval (fun k ↦ if k = j then Polynomial.X else Polynomial.C (X k))
  have heval_back : ∀ p : MvPolynomial σ K, Polynomial.eval (X j) (toP p) = p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a => simp [toP, algebraMap_eq]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, Polynomial.eval_mul, hp]
      dsimp only [toP]; rw [aeval_X]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
  have htoP_inj : ∀ p : MvPolynomial σ K, toP p = 0 → p = 0 := fun p hp ↦ by
    rw [← heval_back p, hp, Polynomial.eval_zero]
  have htoP_const : ∀ p : MvPolynomial σ K, j ∉ p.vars → toP p = Polynomial.C p := fun p hp ↦ by
    rw [p.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, aeval_C, Polynomial.C_eq_algebraMap]
    have halg : algebraMap K (Polynomial (MvPolynomial σ K)) (p.coeff d) =
        Polynomial.C (C (p.coeff d)) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (Polynomial (MvPolynomial σ K))]; rfl
    rw [halg]; congr 1
    dsimp only [Finsupp.prod]; rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := fun hkj ↦ hp ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨d, hd, hkj ▸ hk⟩)
    rw [map_pow, map_pow]; dsimp only [toP]; rw [aeval_X, ite_eq_right hkj]
  have hcoeff_notMem : ∀ (p : MvPolynomial σ K) (n : ℕ), j ∉ ((toP p).coeff n).vars := by
    intro p; induction p using MvPolynomial.induction_on with
    | C a =>
      intro n
      have hC : toP (C a) = Polynomial.C (C a) := htoP_const (C a) (by simp)
      rw [hC, Polynomial.coeff_C]; split_ifs <;> simp
    | add p q hp hq =>
      intro n; rw [map_add, Polynomial.coeff_add]
      intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h1 | h2
      · exact hp n h1
      · exact hq n h2
    | mul_X p k hp =>
      intro n; rw [map_mul]; dsimp only [toP]; rw [aeval_X]
      by_cases hkj : k = j
      · subst hkj; rw [ite_eq_left rfl]
        cases n with
        | zero => simp
        | succ n => rw [Polynomial.coeff_mul_X]; exact hp n
      · rw [ite_eq_right hkj, Polynomial.coeff_mul_C]
        intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hp n h1
        · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h2; exact hkj h2.symm
  by_contra hf
  have htoP_f : toP f ≠ 0 := fun h0 ↦ hf (htoP_inj f h0)
  have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
  have htoP_g : toP g ≠ 0 := fun h0 ↦ hg_ne (htoP_inj g h0)
  have hdeg_g : 0 < (toP g).natDegree := by
    by_contra hle; push Not at hle
    have h0 : (toP g).natDegree = 0 := Nat.eq_zero_of_le_zero hle
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hgeq : g = (toP g).coeff 0 := calc
      g = Polynomial.eval (X j) (toP g) := (heval_back g).symm
      _ = Polynomial.eval (X j) (Polynomial.C ((toP g).coeff 0)) := by conv_lhs => rw [hC]
      _ = (toP g).coeff 0 := Polynomial.eval_C
    rw [hgeq] at hg
    exact hcoeff_notMem g 0 hg
  have hdeg_h : (toP h).natDegree = 0 := by rw [htoP_const h hh, Polynomial.natDegree_C]
  have hmul : toP f * toP g = toP h := by rw [← map_mul, heq]
  have hdeg_mul := Polynomial.natDegree_mul htoP_f htoP_g
  rw [hmul, hdeg_h] at hdeg_mul
  omega

/-- If `P.degreeOf j ≤ 1`, then `pderiv j (pderiv j P) = 0`! -/
theorem pderiv_sq_eq_zero_of_degreeOf_le_one {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {j : σ} (h : P.degreeOf j ≤ 1) :
    pderiv j (pderiv j P) = 0 := by
  ext d
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hc : P.coeff (d + Finsupp.single j 1 + Finsupp.single j 1) = 0 := by
    by_contra hnz
    have hle := MvPolynomial.degreeOf_le_iff.mp h (d + Finsupp.single j 1 + Finsupp.single j 1)
      (MvPolynomial.mem_support_iff.mpr hnz)
    simp at hle
  rw [hc, zero_mul, zero_mul]

theorem pderiv_linForm11 (e : Fin 11 → K) (j : Fin 11) :
    pderiv j (linForm11 e) = C (e j) := by
  dsimp only [linForm11]
  rw [map_sum, Finset.sum_eq_single j]
  · rw [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same]; simp
  · intro i _ hij
    rw [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_of_ne hij]; simp
  · intro hnot; exact False.elim (hnot (Finset.mem_univ j))

theorem notMem_vars_lowerQuad_of_none [CharZero K] (H : Fin 7 → Fin 7 → K) (m : Fin 4) (j : Fin 11)
    (hnone : lowVarSlot m j = none) :
    j ∉ (lowerQuad H m).vars := fun hmem ↦
  pderiv_ne_zero_of_mem_vars hmem (pderiv_lowerQuad_eq_zero_of_none H m j hnone)

/-- Extract `H a b = 0` for all `b : Fin 7` from `∑ b, C (H a b) * X (lowVarIdx m b) = 0`. -/
theorem eq_zero_of_sum_lowVarIdx_eq_zero {H : Fin 7 → Fin 7 → K} {m : Fin 4} {a : Fin 7}
    (h : (∑ b : Fin 7, (C (H a b) * X (lowVarIdx m b) : MvPolynomial (Fin 11) K)) = 0) :
    ∀ b : Fin 7, H a b = 0 := fun b ↦ by
  have hc := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single (lowVarIdx m b) 1)) h
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finset.sum_eq_single b] at hc
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one] at hc; exact hc
  · intro k _ hkb
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      ite_eq_right (fun heq ↦ hkb (lowVarIdx_injective m (Finsupp.single_left_injective (by norm_num) heq))),
      mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ b))

/-- **Reusable Face-3 Column-5 Kill (`∂₂ ≠ 0` on `core` `ann(im J₂)`):**
If `P ∈ ann(im J₂)` has `(pderiv 5 P)(J₄) ≠ 0`, then Face 3 Order `r + 1` forces `linForm11 e3 = 0`
AND `∀ b : Fin 7, H 5 b = 0` (in particular `H 4 5 = 0` and `H 5 6 = 0`)! -/
theorem core_face3_kills_ell3_and_col5 [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_r P_next : MvPolynomial (Fin 7) K} {e3 : Fin 11 → K}
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_r = 0)
    (hd2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_r) ≠ 0)
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r) :
    linForm11 e3 = 0 ∧ ∀ b : Fin 7, H 5 b = 0 := by
  have hp4_3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 4 P_r) = 0 :=
    (core_ann_imJ2_pderiv4_eq_zero hzero2).2.1
  rw [sum3_up_core, upSolveFace_c2.1, upSolveFace_c2.2.1, upSolveFace_c2.2.2, hp4_3, zero_mul, zero_add] at hO3
  -- `9 ∉ LHS.vars` (`9 ∉ J₃, L₂, L₄`), while `5 ∈ P_r.vars` (`hd2 ≠ 0`) ⇒ `9 ∈ P_r(J₁).vars` ⇒ `linForm11 e3 = 0`!
  have h5_vars : (5 : Fin 7) ∈ P_r.vars := mem_vars_of_pderiv_ne_zero fun h0 ↦ hd2 (by rw [h0, map_zero])
  have h9_P0 : (9 : Fin 11) ∈ (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r).vars :=
    (mem_vars_aeval_core0_iff P_r 5).mpr h5_vars
  have h9_LHS : (9 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
      (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_r) * lowerQuad H 1 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 6 P_r) * lowerQuad H 3)).vars := by
    intro hmem
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hmem) with h1 | h2
    · exact notMem_vars_aeval_core 2 P_next 9 (by decide) h1
    · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h2) with h2a | h2b
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2a) with hA | hB
        · exact notMem_vars_aeval_core 2 _ 9 (by decide) hA
        · exact notMem_vars_lowerQuad_of_none H 1 9 rfl hB
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2b) with hA | hB
        · exact notMem_vars_aeval_core 2 _ 9 (by decide) hA
        · exact notMem_vars_lowerQuad_of_none H 3 9 rfl hB
  have he3 : linForm11 e3 = 0 := eq_zero_of_mul_eq_notMem_vars hO3.symm h9_LHS h9_P0
  rw [he3, zero_mul] at hO3
  -- Now take `pderiv 7` (`7 ∉ J₃, L₄`, `7 = lowVarIdx 1 5`)!
  have hd7 := congrArg (pderiv (7 : Fin 11)) hO3
  rw [map_add, map_add, map_zero,
    pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 2 P_next 7 (by decide)), zero_add,
    Derivation.leibniz, Derivation.leibniz,
    pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 2 (pderiv 5 P_r) 7 (by decide)),
    pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 2 (pderiv 6 P_r) 7 (by decide)),
    pderiv_lowerQuad_eq_zero_of_none H 3 7 rfl] at hd7
  simp only [smul_eq_mul, mul_zero, add_zero] at hd7
  have h7_slot : pderiv (7 : Fin 11) (lowerQuad H 1) = ∑ b : Fin 7, C (H 5 b) * X (lowVarIdx 1 b) :=
    pderiv_lowerQuad_slot H hSym 1 5
  rw [h7_slot] at hd7
  have hd2_3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_r) ≠ 0 :=
    mt (aeval_core2_eq_zero_iff_core3 _).mp hd2
  have hsum0 := (mul_eq_zero.mp hd7).resolve_left hd2_3
  exact ⟨he3, eq_zero_of_sum_lowVarIdx_eq_zero hsum0⟩

/-- **Reusable Face-4 Column-6 Kill (`∂₃ ≠ 0` on `core` `ann(im J₂)`):**
If `P ∈ ann(im J₂)` has `(pderiv 6 P)(J₄) ≠ 0`, then Face 4 Order `r + 1` forces `linForm11 e4 = 0`
AND `∀ b : Fin 7, H 6 b = 0` (in particular `H 4 6 = 0` and `H 5 6 = 0`)! -/
theorem core_face4_kills_ell4_and_col6 [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_r P_next : MvPolynomial (Fin 7) K} {e4 : Fin 11 → K}
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_r = 0)
    (hd3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_r) ≠ 0)
    (hO4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r) :
    linForm11 e4 = 0 ∧ ∀ b : Fin 7, H 6 b = 0 := by
  have hp4_4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 4 P_r) = 0 :=
    (core_ann_imJ2_pderiv4_eq_zero hzero2).2.2
  rw [sum3_up_core, upSolveFace_c3.1, upSolveFace_c3.2.1, upSolveFace_c3.2.2, hp4_4, zero_mul, zero_add] at hO4
  have h6_vars : (6 : Fin 7) ∈ P_r.vars := mem_vars_of_pderiv_ne_zero fun h0 ↦ hd3 (by rw [h0, map_zero])
  have h8_P0 : (8 : Fin 11) ∈ (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r).vars :=
    (mem_vars_aeval_core0_iff P_r 6).mpr h6_vars
  have h8_LHS : (8 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
      (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_r) * lowerQuad H 1 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_r) * lowerQuad H 2)).vars := by
    intro hmem
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hmem) with h1 | h2
    · exact notMem_vars_aeval_core 3 P_next 8 (by decide) h1
    · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h2) with h2a | h2b
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2a) with hA | hB
        · exact notMem_vars_aeval_core 3 _ 8 (by decide) hA
        · exact notMem_vars_lowerQuad_of_none H 1 8 rfl hB
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2b) with hA | hB
        · exact notMem_vars_aeval_core 3 _ 8 (by decide) hA
        · exact notMem_vars_lowerQuad_of_none H 2 8 rfl hB
  have he4 : linForm11 e4 = 0 := eq_zero_of_mul_eq_notMem_vars hO4.symm h8_LHS h8_P0
  rw [he4, zero_mul] at hO4
  -- Take `pderiv 5` (`5 ∉ J₄, L₂`, `5 = lowVarIdx 2 6`)!
  have hd5 := congrArg (pderiv (5 : Fin 11)) hO4
  rw [map_add, map_add, map_zero,
    pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 P_next 5 (by decide)), zero_add,
    Derivation.leibniz, Derivation.leibniz,
    pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 5 P_r) 5 (by decide)),
    pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 6 P_r) 5 (by decide)),
    pderiv_lowerQuad_eq_zero_of_none H 1 5 rfl] at hd5
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero] at hd5
  have h5_slot : pderiv (5 : Fin 11) (lowerQuad H 2) = ∑ b : Fin 7, C (H 6 b) * X (lowVarIdx 2 b) :=
    pderiv_lowerQuad_slot H hSym 2 6
  rw [h5_slot] at hd5
  have hsum0 := (mul_eq_zero.mp hd5).resolve_left hd3
  exact ⟨he4, eq_zero_of_sum_lowVarIdx_eq_zero hsum0⟩

/-- **Branch 1 (`∂₂ ≠ 0 ∧ ∂₃ ≠ 0` on `core` `ann(im J₂)`, ALL degrees):**
Immediate two-line combination of `core_face3_kills_ell3_and_col5` and `core_face4_kills_ell4_and_col6`! -/
theorem core_ann_imJ2_branch1_kills_hess [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_r P_next : MvPolynomial (Fin 7) K} {e3 e4 : Fin 11 → K}
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_r = 0)
    (hd2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_r) ≠ 0)
    (hd3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_r) ≠ 0)
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r)
    (hO4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have h5 := (core_face3_kills_ell3_and_col5 hSym hzero2 hd2 hO3).2
  have h6 := (core_face4_kills_ell4_and_col6 hSym hzero2 hd3 hO4).2
  exact ⟨by rw [hSym]; exact h5 4, by rw [hSym]; exact h6 4, h5 6⟩

/-- **Branch 2 (`∂₂ ≠ 0 ∧ ∂₃ = 0` on `core` `ann(im J₂)`, ALL degrees):**
Uses `H 6 6 = 0` (inactive axis) + exact `y₀₂₄ = y₀₁₄` specialization on Face 4! -/
theorem core_ann_imJ2_branch2_kills_hess [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i) (hH66 : H 6 6 = 0)
    {P_r P_next : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine P_r) {e3 e4 : Fin 11 → K}
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_r = 0)
    (hd2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_r) ≠ 0)
    (hd3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_r) = 0)
    (hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r)
    (hO4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have h5 := (core_face3_kills_ell3_and_col5 hSym hzero2 hd2 hO3).2
  have hH45 : H 4 5 = 0 := by rw [hSym]; exact h5 4
  have hH56 : H 5 6 = 0 := h5 6
  have hp4_4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 4 P_r) = 0 :=
    (core_ann_imJ2_pderiv4_eq_zero hzero2).2.2
  rw [sum3_up_core, upSolveFace_c3.1, upSolveFace_c3.2.1, upSolveFace_c3.2.2,
    hp4_4, hd3, zero_mul, zero_mul, zero_add, add_zero] at hO4
  have hH46 : H 4 6 = 0 := by
    by_cases h6 : (6 : Fin 7) ∈ P_r.vars
    · -- `8 ∈ P_r(J₁).vars` while `8 ∉ J₄, L₂` ⇒ `linForm11 e4 = 0`, then `pderiv 6` kills col 6!
      have h8_P0 : (8 : Fin 11) ∈ (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r).vars :=
        (mem_vars_aeval_core0_iff P_r 6).mpr h6
      have h8_LHS : (8 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
          MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_r) * lowerQuad H 1).vars := by
        intro hm
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h1 | h2
        · exact notMem_vars_aeval_core 3 P_next 8 (by decide) h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hA | hB
          · exact notMem_vars_aeval_core 3 _ 8 (by decide) hA
          · exact notMem_vars_lowerQuad_of_none H 1 8 rfl hB
      have he4 : linForm11 e4 = 0 := eq_zero_of_mul_eq_notMem_vars hO4.symm h8_LHS h8_P0
      rw [he4, zero_mul] at hO4
      have hd6 := congrArg (pderiv (6 : Fin 11)) hO4
      rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 P_next 6 (by decide)),
        zero_add, Derivation.leibniz,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 5 P_r) 6 (by decide)),
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        show (6 : Fin 11) = lowVarIdx 1 6 from rfl, pderiv_lowerQuad_slot H hSym 1 6] at hd6
      have hcol6 := eq_zero_of_sum_lowVarIdx_eq_zero ((mul_eq_zero.mp hd6).resolve_left hd2)
      rw [hSym]; exact hcol6 4
    · -- `6 ∉ P_r.vars`: since `P_r(J₂) = 0`, `P_r = (X 5 - X 3) * Q` with `3, 5, 6 ∉ Q.vars`!
      obtain ⟨R, Q, hPQR, h5R, h5Q, hMA_R, hMA_Q, hR_sub, hQ_sub⟩ := multiaffine_decomp_var hMA 5
      have h6R : (6 : Fin 7) ∉ R.vars := fun h ↦ h6 (hR_sub 6 h)
      have h6Q : (6 : Fin 7) ∉ Q.vars := fun h ↦ h6 (hQ_sub 6 h)
      have hQR0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (R + X 3 * Q) = 0 := by
        rw [← hzero2, hPQR, map_add, map_mul, map_add, map_mul, aeval_X, aeval_X,
          jacLin_core_eq_X, jacLin_core_eq_X]; rfl
      have hR_eq : R = -(X 3 * Q) := by
        have heq := eq_zero_of_aeval_core_eq_zero_of_injOn (c := 1) (S := {0, 1, 2, 3, 4}) (P := R + X 3 * Q)
          (fun i hi ↦ by
            have hnot56 : i ≠ 5 ∧ i ≠ 6 := by
              rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with hR' | hL'
              · exact ⟨fun h ↦ h5R (h ▸ hR'), fun h ↦ h6R (h ▸ hR')⟩
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL') with hX | hQ'
                · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX; subst hX; decide
                · exact ⟨fun h ↦ h5Q (h ▸ hQ'), fun h ↦ h6Q (h ▸ hQ')⟩
            fin_cases i <;> simp at hnot56 ⊢)
          ![0, 0, X 0, 0, 0, X 1, 0, 0, X 2, X 3, X 4]
          (fun i hi ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl)
          hQR0
        linear_combination heq
      have hPQ : P_r = (X 5 - X 3) * Q := by rw [hPQR, hR_eq]; ring
      have h3Q : (3 : Fin 7) ∉ Q.vars := by
        intro h3
        rcases (MvPolynomial.mem_vars_iff_mem_support 3).mp h3 with ⟨d, hd, hd3⟩
        have hd3_eq : d 3 = 1 := by have := MvPolynomial.degreeOf_le_iff.mp (hMA_Q 3) d hd; have := Finsupp.mem_support_iff.mp hd3; omega
        have hd5 : d 5 = 0 := by by_contra h5'; exact h5Q ((MvPolynomial.mem_vars_iff_mem_support 5).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h5'⟩)
        have hcoeff_P : P_r.coeff (d + Finsupp.single 3 1) = -Q.coeff d := by
          rw [hPQ, sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul',
            ite_eq_right (by rw [Finsupp.mem_support_iff]; simp [hd5]),
            ite_eq_left (by rw [Finsupp.mem_support_iff]; simp)]
          have hsub : d + Finsupp.single 3 1 - Finsupp.single 3 1 = d := by
            ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
            by_cases hj : j = 3
            · subst hj; simp
            · simp [Ne.symm hj]
          rw [hsub, zero_sub]
        have hnz : P_r.coeff (d + Finsupp.single 3 1) ≠ 0 := by rw [hcoeff_P]; exact neg_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
        have hdeg3 := MvPolynomial.degreeOf_le_iff.mp (hMA 3) (d + Finsupp.single 3 1) (MvPolynomial.mem_support_iff.mpr hnz)
        simp [hd3_eq] at hdeg3
      have hpd5P : pderiv 5 P_r = Q := by
        rw [hPQ, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars h5Q]; simp [pderiv_X]
      rw [hpd5P] at hd2 hO4
      rw [hPQ, map_mul, map_sub, aeval_X, aeval_X, jacLin_core_eq_X, jacLin_core_eq_X,
        show coreRen 0 5 = 9 from rfl, show coreRen 0 3 = 7 from rfl] at hO4
      -- Split on `1 ∈ Q.vars` (`w₀₁`), then `2 ∈ Q.vars` (`w₀₂`)!
      by_cases h1Q : (1 : Fin 7) ∈ Q.vars
      · -- `5 ∈ P_r(J₁).vars` while `5 ∉ J₄, L₂` ⇒ `linForm11 e4 = 0`, then `pderiv 6` kills col 6!
        have h5_P0 : (5 : Fin 11) ∈ ((X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q).vars := by
          have h1P : (1 : Fin 7) ∈ P_r.vars := by
            rcases (MvPolynomial.mem_vars_iff_mem_support 1).mp h1Q with ⟨d, hd, hd1⟩
            have hd5 : d 5 = 0 := by by_contra h5'; exact h5Q ((MvPolynomial.mem_vars_iff_mem_support 5).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h5'⟩)
            refine (MvPolynomial.mem_vars_iff_mem_support 1).mpr ⟨d + Finsupp.single 5 1, ?_, by simp [Finsupp.mem_support_iff.mp hd1]⟩
            rw [MvPolynomial.mem_support_iff, hPQ, sub_mul, MvPolynomial.coeff_sub,
              MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul',
              ite_eq_left (by rw [Finsupp.mem_support_iff]; simp)]
            have hsub : d + Finsupp.single 5 1 - Finsupp.single 5 1 = d := by
              ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
              by_cases hj : j = 5
              · subst hj; simp
              · simp [Ne.symm hj]
            have h3z : (if 3 ∈ (d + Finsupp.single 5 1).support then Q.coeff (d + Finsupp.single 5 1 - Finsupp.single 3 1) else 0) = 0 := by
              split_ifs
              · by_contra hnz
                exact h5Q ((MvPolynomial.mem_vars_iff_mem_support 5).mpr ⟨_, MvPolynomial.mem_support_iff.mpr hnz, by rw [Finsupp.mem_support_iff]; simp [hd5]⟩)
              · rfl
            rw [hsub, h3z, sub_zero]; exact MvPolynomial.mem_support_iff.mp hd
          have hmem := (mem_vars_aeval_core0_iff P_r 1).mpr h1P
          rwa [hPQ, map_mul, map_sub, aeval_X, aeval_X, jacLin_core_eq_X, jacLin_core_eq_X] at hmem
        have h5_LHS : (5 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
            MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q * lowerQuad H 1).vars := by
          intro hm
          rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h1 | h2
          · exact notMem_vars_aeval_core 3 P_next 5 (by decide) h1
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hA | hB
            · exact notMem_vars_aeval_core 3 Q 5 (by decide) hA
            · exact notMem_vars_lowerQuad_of_none H 1 5 rfl hB
        have he4 : linForm11 e4 = 0 := eq_zero_of_mul_eq_notMem_vars hO4.symm h5_LHS h5_P0
        rw [he4, zero_mul] at hO4
        have hd6 := congrArg (pderiv (6 : Fin 11)) hO4
        rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 P_next 6 (by decide)),
          zero_add, Derivation.leibniz,
          pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 Q 6 (by decide)),
          smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
          show (6 : Fin 11) = lowVarIdx 1 6 from rfl, pderiv_lowerQuad_slot H hSym 1 6] at hd6
        have hcol6 := eq_zero_of_sum_lowVarIdx_eq_zero ((mul_eq_zero.mp hd6).resolve_left hd2)
        rw [hSym]; exact hcol6 4
      · -- `1 ∉ Q.vars`: so `Q.vars ⊆ {0, 2, 4}`! Decompose `Q = Q₀ + X 2 * Q₁`!
        obtain ⟨Q₀, Q₁, hQ01, h2Q0, h2Q1, _, _, hQ0_sub, hQ1_sub⟩ := multiaffine_decomp_var hMA_Q 2
        have hQ0_vars : ∀ i ∈ Q₀.vars, i = 0 ∨ i = 4 := fun i hi ↦ by
          have hm := hQ0_sub i hi
          fin_cases i
          · exact Or.inl rfl
          · exact False.elim (h1Q hm)
          · exact False.elim (h2Q0 hi)
          · exact False.elim (h3Q hm)
          · exact Or.inr rfl
          · exact False.elim (h5Q hm)
          · exact False.elim (h6Q hm)
        have hQ1_vars : ∀ i ∈ Q₁.vars, i = 0 ∨ i = 4 := fun i hi ↦ by
          have hm := hQ1_sub i hi
          fin_cases i
          · exact Or.inl rfl
          · exact False.elim (h1Q hm)
          · exact False.elim (h2Q1 hi)
          · exact False.elim (h3Q hm)
          · exact Or.inr rfl
          · exact False.elim (h5Q hm)
          · exact False.elim (h6Q hm)
        have h6_Q0J1 : (6 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q₀).vars := by
          intro hm; exact h2Q0 ((mem_vars_aeval_core0_iff Q₀ 2).mp hm)
        have h6_Q1J1 : (6 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q₁).vars := by
          intro hm; exact h2Q1 ((mem_vars_aeval_core0_iff Q₁ 2).mp hm)
        have hpd6_Q2 : pderiv (6 : Fin 11) (pderiv (6 : Fin 11) (lowerQuad H 1)) = 0 := by
          rw [show (6 : Fin 11) = lowVarIdx 1 6 from rfl, pderiv_lowerQuad_slot H hSym 1 6, map_sum]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
          by_cases hb6 : b = 6
          · subst hb6; rw [hH66, map_zero, zero_mul]
          · have hne : lowVarIdx 1 b ≠ lowVarIdx 1 6 := fun h ↦ hb6 (lowVarIdx_injective 1 h)
            rw [Pi.single_eq_of_ne hne, mul_zero]
        have hpd6_QJ1 : pderiv (6 : Fin 11) (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q) =
            MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q₁ := by
          rw [hQ01, map_add, map_mul, aeval_X, jacLin_core_eq_X, show coreRen 0 2 = 6 from rfl]
          rw [map_add, pderiv_eq_zero_of_notMem_vars h6_Q0J1, zero_add, Derivation.leibniz, pderiv_X,
            Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars h6_Q1J1]; simp
        have hpd6_rhs : pderiv (6 : Fin 11) (linForm11 e4 * ((X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q)) =
            C (e4 6) * ((X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q) +
            linForm11 e4 * ((X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q₁) := by
          rw [Derivation.leibniz, pderiv_linForm11, Derivation.leibniz, hpd6_QJ1,
            show pderiv (6 : Fin 11) (X 9 - X 7 : MvPolynomial (Fin 11) K) = 0 from by simp [pderiv_X]]
          simp only [smul_eq_mul, mul_zero, add_zero]; ring
        have hd6 := congrArg (pderiv (6 : Fin 11)) hO4
        rw [map_add, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 P_next 6 (by decide)),
          zero_add, Derivation.leibniz,
          pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 Q 6 (by decide)),
          smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hpd6_rhs] at hd6
        by_cases hQ1z : Q₁ = 0
        · -- `Q = Q₀` (`Q.vars ⊆ {0, 4}`), so `9 ∉ Q(J₄).vars` and `9 ∉ L_6(L₂).vars` while `9 ∈ ((X 9 - X 7) * Q(J₁)).vars`!
          rw [hQ1z, map_zero, mul_zero, mul_zero, add_zero] at hd6
          have h9_Q0J1 : (9 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q).vars := by
            intro hm; exact h5Q ((mem_vars_aeval_core0_iff Q 5).mp hm)
          have hQ_ne : Q ≠ 0 := fun h0 ↦ hd2 (by rw [h0, map_zero])
          have hQJ1_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q ≠ 0 :=
            mt (aeval_core0_eq_zero_iff Q).mp hQ_ne
          have h9_fac : (9 : Fin 11) ∈ ((X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q).vars := by
            apply mem_vars_of_pderiv_ne_zero
            rw [Derivation.leibniz, pderiv_eq_zero_of_notMem_vars h9_Q0J1,
              show pderiv (9 : Fin 11) (X 9 - X 7 : MvPolynomial (Fin 11) K) = 1 from by simp [pderiv_X]]
            simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using hQJ1_ne
          have h9_LHS : (9 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q *
              pderiv 6 (lowerQuad H 1)).vars := by
            intro hm
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with hA | hB
            · rw [hQ01, hQ1z, mul_zero, add_zero, aeval_jacLin_core_eq_rename] at hA
              rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) Q₀ hA) with ⟨a, ha, ha9⟩
              rcases hQ0_vars a ha with rfl | rfl <;> exact absurd ha9 (by decide)
            · rw [show (6 : Fin 11) = lowVarIdx 1 6 from rfl, pderiv_lowerQuad_slot H hSym 1 6] at hB
              have hsub := MvPolynomial.vars_sum_subset _ _ hB
              rcases Finset.mem_biUnion.mp hsub with ⟨b, _, hb⟩
              rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with hC | hX
              · simp at hC
              · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX
                fin_cases b <;> exact absurd hX (by decide)
          have he4_6 : C (e4 6) = (0 : MvPolynomial (Fin 11) K) :=
            eq_zero_of_mul_eq_notMem_vars hd6.symm h9_LHS h9_fac
          rw [he4_6, zero_mul, show (6 : Fin 11) = lowVarIdx 1 6 from rfl, pderiv_lowerQuad_slot H hSym 1 6] at hd6
          have hcol6 := eq_zero_of_sum_lowVarIdx_eq_zero ((mul_eq_zero.mp hd6).resolve_left hd2)
          rw [hSym]; exact hcol6 4
        · -- `Q₁ ≠ 0`: `pderiv 6` again kills LHS (`H 6 6 = 0`) ⇒ `e4 6 = 0`; then set `X 9 ↦ X 7`!
          have hd66 := congrArg (pderiv (6 : Fin 11)) hd6
          rw [Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 Q 6 (by decide)),
            hpd6_Q2, map_add, Derivation.leibniz, pderiv_C, Derivation.leibniz,
            show pderiv (6 : Fin 11) (X 9 - X 7 : MvPolynomial (Fin 11) K) = 0 from by simp [pderiv_X],
            hpd6_QJ1, Derivation.leibniz, pderiv_linForm11, Derivation.leibniz,
            show pderiv (6 : Fin 11) (X 9 - X 7 : MvPolynomial (Fin 11) K) = 0 from by simp [pderiv_X],
            pderiv_eq_zero_of_notMem_vars h6_Q1J1] at hd66
          simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd66
          have he4_6_eq : (2 : MvPolynomial (Fin 11) K) * C (e4 6) *
              ((X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q₁) = 0 := by
            linear_combination -hd66
          have hfac_ne : (X 9 - X 7 : MvPolynomial (Fin 11) K) *
              MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q₁ ≠ 0 := by
            refine mul_ne_zero ?_ (mt (aeval_core0_eq_zero_iff Q₁).mp hQ1z)
            intro h0; have := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 9 1)) h0
            simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
          have h2e : (2 : MvPolynomial (Fin 11) K) * C (e4 6) = 0 :=
            (mul_eq_zero.mp he4_6_eq).resolve_right hfac_ne
          have he4_6 : C (e4 6) = (0 : MvPolynomial (Fin 11) K) := (mul_eq_zero.mp h2e).resolve_left two_mv_ne_zero
          rw [he4_6, zero_mul, zero_add, show (6 : Fin 11) = lowVarIdx 1 6 from rfl, pderiv_lowerQuad_slot H hSym 1 6] at hd6
          -- Specialize `X 9 ↦ X 7` (kills RHS `(X 9 - X 7)`, preserves `L_6(L₂)`, leaves `Q₀(x₄, x₁₀) + x₇ Q₁(x₄, x₁₀) ≠ 0`!)
          let σ : Fin 11 → MvPolynomial (Fin 11) K := fun j ↦ if j = 9 then X 7 else X j
          have hspec := congrArg (MvPolynomial.aeval σ) hd6
          have hR0 : MvPolynomial.aeval σ (linForm11 e4 * ((X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) Q₁)) = 0 := by
            rw [map_mul, map_mul, map_sub, aeval_X, aeval_X]; simp [σ]
          have hL_quad : MvPolynomial.aeval σ (∑ b : Fin 7, (C (H 6 b) * X (lowVarIdx 1 b) : MvPolynomial (Fin 11) K)) =
              ∑ b : Fin 7, C (H 6 b) * X (lowVarIdx 1 b) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [map_mul, aeval_C, algebraMap_eq, aeval_X]
            have hne9 : lowVarIdx 1 b ≠ 9 := by fin_cases b <;> decide
            simp [σ, hne9]
          have hfix_σ : ∀ F : MvPolynomial (Fin 7) K, (∀ a ∈ F.vars, a = 0 ∨ a = 4) →
              MvPolynomial.aeval σ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F) =
              MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F := by
            intro F hF
            rw [aeval_jacLin_core_eq_rename, MvPolynomial.aeval_rename]
            rw [← MvPolynomial.aeval_X_left_apply (MvPolynomial.rename (coreRen 3) F), MvPolynomial.aeval_rename]
            refine aeval_eq_of_eq_on_vars fun a ha ↦ ?_
            rcases hF a ha with rfl | rfl <;> simp [σ, coreRen]
          have hQ_spec_ne : MvPolynomial.aeval σ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q) ≠ 0 := by
            rw [hQ01, map_add, map_mul, aeval_X, jacLin_core_eq_X, show coreRen 3 2 = 9 from rfl]
            rw [map_add, map_mul, aeval_X, hfix_σ Q₀ hQ0_vars, hfix_σ Q₁ hQ1_vars]
            simp only [σ, ite_true]
            have h7_Q0 : (7 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q₀).vars := by
              rw [aeval_jacLin_core_eq_rename]
              intro hm; rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) Q₀ hm) with ⟨a, ha, ha7⟩
              rcases hQ0_vars a ha with rfl | rfl <;> exact absurd ha7 (by decide)
            have h7_Q1 : (7 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q₁).vars := by
              rw [aeval_jacLin_core_eq_rename]
              intro hm; rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) Q₁ hm) with ⟨a, ha, ha7⟩
              rcases hQ1_vars a ha with rfl | rfl <;> exact absurd ha7 (by decide)
            have hQ1_3_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q₁ ≠ 0 := by
              intro h0
              exact hQ1z (eq_zero_of_aeval_core_eq_zero_of_injOn (c := 3) (S := {0, 4})
                (fun i hi ↦ by rcases hQ1_vars i hi with rfl | rfl <;> simp)
                ![0, 0, 0, 0, X 0, 0, 0, 0, 0, 0, X 4]
                (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> rfl)
                h0)
            intro h0
            have hpd7 := congrArg (pderiv (7 : Fin 11)) h0
            rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars h7_Q0, zero_add, Derivation.leibniz,
              pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars h7_Q1] at hpd7
            simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hpd7
            exact hQ1_3_ne hpd7
          rw [map_mul, hR0, hL_quad] at hspec
          have hcol6 := eq_zero_of_sum_lowVarIdx_eq_zero ((mul_eq_zero.mp hspec).resolve_left hQ_spec_ne)
          rw [hSym]; exact hcol6 4
  exact ⟨hH45, hH46, hH56⟩

/-- Factoring any multiaffine `F` with `2, 6 ∉ F.vars` and `F(J₂) = 0` as `(X 5 - X 3) * Q`
with `2, 3, 5, 6 ∉ Q.vars` (`Q.vars ⊆ {0, 1, 4}`). Reused in Branch 3 and Branch 4! -/
private theorem core_ann_imJ2_factor_53 {F : MvPolynomial (Fin 7) K}
    (hMA : IsMultiaffine F) (h2F : (2 : Fin 7) ∉ F.vars) (h6F : (6 : Fin 7) ∉ F.vars)
    (hzero : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) F = 0) :
    ∃ Q : MvPolynomial (Fin 7) K,
      F = (X 5 - X 3) * Q ∧ IsMultiaffine Q ∧
      ∀ i ∈ Q.vars, i = 0 ∨ i = 1 ∨ i = 4 := by
  obtain ⟨R, Q, hF, h5R, h5Q, _, hMA_Q, hR_sub, hQ_sub⟩ := multiaffine_decomp_var hMA 5
  have h2R : (2 : Fin 7) ∉ R.vars := fun h ↦ h2F (hR_sub 2 h)
  have h6R : (6 : Fin 7) ∉ R.vars := fun h ↦ h6F (hR_sub 6 h)
  have h2Q : (2 : Fin 7) ∉ Q.vars := fun h ↦ h2F (hQ_sub 2 h)
  have h6Q : (6 : Fin 7) ∉ Q.vars := fun h ↦ h6F (hQ_sub 6 h)
  have hQR0 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (R + X 3 * Q) = 0 := by
    rw [← hzero, hF, map_add, map_mul, map_add, map_mul, aeval_X, aeval_X,
      jacLin_core_eq_X, jacLin_core_eq_X]; rfl
  have hR_eq : R = -(X 3 * Q) := by
    have heq := eq_zero_of_aeval_core_eq_zero_of_injOn (c := 1) (S := {0, 1, 3, 4}) (P := R + X 3 * Q)
      (fun i hi ↦ by
        have hnot : i ≠ 2 ∧ i ≠ 5 ∧ i ≠ 6 := by
          rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with hR' | hL'
          · exact ⟨fun h ↦ h2R (h ▸ hR'), fun h ↦ h5R (h ▸ hR'), fun h ↦ h6R (h ▸ hR')⟩
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL') with hX | hQ'
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX; subst hX; decide
            · exact ⟨fun h ↦ h2Q (h ▸ hQ'), fun h ↦ h5Q (h ▸ hQ'), fun h ↦ h6Q (h ▸ hQ')⟩
        fin_cases i <;> simp at hnot ⊢)
      ![0, 0, X 0, 0, 0, X 1, 0, 0, 0, X 3, X 4]
      (fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> rfl)
      hQR0
    linear_combination heq
  have hFQ : F = (X 5 - X 3) * Q := by rw [hF, hR_eq]; ring
  have h3Q : (3 : Fin 7) ∉ Q.vars := by
    intro h3
    rcases (MvPolynomial.mem_vars_iff_mem_support 3).mp h3 with ⟨d, hd, hd3⟩
    have hd3_eq : d 3 = 1 := by have := MvPolynomial.degreeOf_le_iff.mp (hMA_Q 3) d hd; have := Finsupp.mem_support_iff.mp hd3; omega
    have hd5 : d 5 = 0 := by by_contra h5'; exact h5Q ((MvPolynomial.mem_vars_iff_mem_support 5).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h5'⟩)
    have hcoeff_F : F.coeff (d + Finsupp.single 3 1) = -Q.coeff d := by
      rw [hFQ, sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul',
        ite_eq_right (by rw [Finsupp.mem_support_iff]; simp [hd5]),
        ite_eq_left (by rw [Finsupp.mem_support_iff]; simp)]
      have hsub : d + Finsupp.single 3 1 - Finsupp.single 3 1 = d := by
        ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hj : j = 3
        · subst hj; simp
        · simp [Ne.symm hj]
      rw [hsub, zero_sub]
    have hnz : F.coeff (d + Finsupp.single 3 1) ≠ 0 := by rw [hcoeff_F]; exact neg_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
    have hdeg3 := MvPolynomial.degreeOf_le_iff.mp (hMA 3) (d + Finsupp.single 3 1) (MvPolynomial.mem_support_iff.mpr hnz)
    simp [hd3_eq] at hdeg3
  refine ⟨Q, hFQ, hMA_Q, fun i hi ↦ ?_⟩
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact False.elim (h2Q hi)
  · exact False.elim (h3Q hi)
  · exact Or.inr (Or.inr rfl)
  · exact False.elim (h5Q hi)
  · exact False.elim (h6Q hi)

private def coreBr3Sig2 {K : Type*} [Field K] (j : Fin 11) : MvPolynomial (Fin 11) K :=
  if j = 8 then X 8 else if j = 9 then X 10 else if j = 10 then X 10 else 0

private def coreBr3Sig4 {K : Type*} [Field K] (j : Fin 11) : MvPolynomial (Fin 11) K :=
  if j = 9 then X 8 else if j = 10 then X 10 else 0

/-- Helper for Case B of Branch 3 (split out to keep kernel checking instant). -/
private theorem core_ann_imJ2_branch3_caseB {H : Fin 7 → Fin 7 → K}
    {P_next B D C_ : MvPolynomial (Fin 7) K}
    (hBDC : B = D + X 1 * C_)
    (hD_vars : ∀ i ∈ D.vars, i = 4 ∨ i = 5)
    (hD_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) D ≠ 0)
    (hO2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_next +
        MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) B * lowerQuad H 3 =
        -(C (H 3 5) * X 3 + C (H 4 5) * X 8) *
          ((X 8 - X 6) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) B))
    (hO4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
        MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) B * lowerQuad H 2 = 0) :
    H 4 5 = 0 := by
  have hPnext_eq : MvPolynomial.aeval (coreBr3Sig2 (K := K)) (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_next) =
      MvPolynomial.aeval (coreBr3Sig4 (K := K)) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next) := by
    rw [aeval_jacLin_core_eq_rename, aeval_jacLin_core_eq_rename,
      MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
    refine aeval_eq_of_eq_on_vars fun i _ ↦ ?_
    fin_cases i <;> simp [coreBr3Sig2, coreBr3Sig4, coreRen]
  have hB_eq_D : ∀ (f : Fin 7 → MvPolynomial (Fin 11) K), f 1 = 0 → f 4 = X 10 → f 5 = X 10 →
      MvPolynomial.aeval f B = MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) D := by
    intro f hf1 hf4 hf5
    rw [hBDC, map_add, map_mul, aeval_X, hf1, zero_mul, add_zero]
    refine aeval_eq_of_eq_on_vars fun i hi ↦ ?_
    rcases hD_vars i hi with rfl | rfl
    · rw [hf4, jacLin_core_eq_X, show coreRen 3 4 = 10 from rfl]
    · rw [hf5, jacLin_core_eq_X, show coreRen 3 5 = 10 from rfl]
  have hB_s2 : MvPolynomial.aeval (coreBr3Sig2 (K := K)) (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) B) =
      MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) D := by
    rw [aeval_jacLin_core_eq_rename, MvPolynomial.aeval_rename]
    exact hB_eq_D (coreBr3Sig2 ∘ coreRen 0) (by simp [coreBr3Sig2, coreRen])
      (by simp [coreBr3Sig2, coreRen]) (by simp [coreBr3Sig2, coreRen])
  have hB_s4 : MvPolynomial.aeval (coreBr3Sig4 (K := K)) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) B) =
      MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) D := by
    rw [aeval_jacLin_core_eq_rename, MvPolynomial.aeval_rename]
    exact hB_eq_D (coreBr3Sig4 ∘ coreRen 3) (by simp [coreBr3Sig4, coreRen])
      (by simp [coreBr3Sig4, coreRen]) (by simp [coreBr3Sig4, coreRen])
  have haeval_quad_slot4 : ∀ (c : Fin 4) (σ : Fin 11 → MvPolynomial (Fin 11) K),
      σ (lowVarIdx c 4) = X 8 → (∀ a : Fin 7, a ≠ 4 → σ (lowVarIdx c a) = 0) →
      MvPolynomial.aeval σ (lowerQuad H c) = C (H 4 4 / 2) * X 8 ^ 2 := by
    intro c σ h4 hrest
    dsimp only [lowerQuad]; rw [map_sum, Finset.sum_eq_single (4 : Fin 7)]
    · rw [map_sum, Finset.sum_eq_single (4 : Fin 7)]
      · simp only [lt_irrefl, ite_false, ite_true, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X, h4]
      · intro b _ hb4
        split_ifs with hlt heq
        · simp [hrest b hb4]
        · exact False.elim (hb4 heq.symm)
        · simp
      · intro h; exact False.elim (h (Finset.mem_univ 4))
    · intro a _ ha4; rw [map_sum]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs <;> simp [hrest a ha4]
    · intro h; exact False.elim (h (Finset.mem_univ 4))
  have hQ3_s2 : MvPolynomial.aeval (coreBr3Sig2 (K := K)) (lowerQuad H 3) = C (H 4 4 / 2) * X 8 ^ 2 :=
    haeval_quad_slot4 3 coreBr3Sig2 (by simp [coreBr3Sig2, lowVarIdx])
      (fun a ha ↦ by fin_cases a <;> first | exact False.elim (ha rfl) | simp [coreBr3Sig2, lowVarIdx])
  have hQ2_s4 : MvPolynomial.aeval (coreBr3Sig4 (K := K)) (lowerQuad H 2) = C (H 4 4 / 2) * X 8 ^ 2 :=
    haeval_quad_slot4 2 coreBr3Sig4 (by simp [coreBr3Sig4, lowVarIdx])
      (fun a ha ↦ by fin_cases a <;> first | exact False.elim (ha rfl) | simp [coreBr3Sig4, lowVarIdx])
  have hs2 := congrArg (MvPolynomial.aeval (coreBr3Sig2 (K := K))) hO2
  have hs4 := congrArg (MvPolynomial.aeval (coreBr3Sig4 (K := K))) hO4
  rw [map_add, map_mul, hB_s2, hQ3_s2, map_mul, map_mul, map_neg, map_add, map_mul, map_mul,
    map_sub, aeval_C, aeval_C, algebraMap_eq, aeval_X, aeval_X, aeval_X, hB_s2,
    show coreBr3Sig2 (K := K) 3 = 0 from by simp [coreBr3Sig2],
    show coreBr3Sig2 (K := K) 6 = 0 from by simp [coreBr3Sig2],
    show coreBr3Sig2 (K := K) 8 = X 8 from by simp [coreBr3Sig2]] at hs2
  rw [map_add, map_mul, map_zero, hB_s4, hQ2_s4] at hs4
  have hdiff : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) D * (C (H 4 5) * X 8 ^ 2) = 0 := by
    rw [hPnext_eq] at hs2
    linear_combination hs2 - hs4
  have hH45_X : C (H 4 5) * (X 8 : MvPolynomial (Fin 11) K) ^ 2 = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hD_ne
  have hX8_ne : (X 8 : MvPolynomial (Fin 11) K) ^ 2 ≠ 0 := pow_ne_zero 2 (MvPolynomial.X_ne_zero 8)
  exact eq_zero_of_C_eq_zero ((mul_eq_zero.mp hH45_X).resolve_right hX8_ne)

/-- **Branch 3 (`∂₂ = 0 ∧ ∂₃ ≠ 0` on `core` `ann(im J₂)`, ALL degrees):**
Pure algebraic all-degree kill (ZERO matrix certificates, ZERO irreducible factors!):
1. Face 4 kills `ell₄ = 0` and ALL of column 6 (`H_{*, 6} = 0`), then `0, 1, 2 ∉ J₄` kills `H 0 5 = H 1 5 = H 2 5 = 0`!
2. Face 2 `pderiv 6` gives `(∂₆ P)(J₂) * (C (H 3 5) X 3 + C (H 4 5) X 8) = ell₂ * (∂₂ P)(J₁)`:
   if `s₀` or `w₀₃` appears in `∂₂ P`, missing variables `1, 7` kill `ell₂ = 0 ⇒ H 4 5 = 0`!
3. Otherwise `P = (X 6 - X 2) * B(w₀₁, l₁, l₂)`: `C(J₄) ≠ 0` is killed by `pderiv 9 (pderiv 7 (pderiv 7 Face4))`;
   `D(J₄) ≠ 0` is killed by subtracting Face 2 and Face 4 at `(0, 0, s, t, t, t, s)`! -/
theorem core_ann_imJ2_branch3_kills_hess [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i) (hH55 : H 5 5 = 0)
    {P_r P_next : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine P_r) (hMA_next : IsMultiaffine P_next)
    {e2 e4 : Fin 11 → K}
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_r = 0)
    (hd2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_r) = 0)
    (hd3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_r) ≠ 0)
    (hO2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 1 k) =
           linForm11 e2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r)
    (hO4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have ⟨he4, hcol6⟩ := core_face4_kills_ell4_and_col6 hSym hzero2 hd3 hO4
  have hH46 : H 4 6 = 0 := by rw [hSym]; exact hcol6 4
  have hH56 : H 5 6 = 0 := by rw [hSym]; exact hcol6 5
  -- Simplify `hO4` using `he4 = 0`, `hp4_4 = 0`, `hd2 = 0`!
  have hp4_2 := (core_ann_imJ2_pderiv4_eq_zero hzero2).1
  have hp4_4 := (core_ann_imJ2_pderiv4_eq_zero hzero2).2.2
  rw [sum3_up_core, upSolveFace_c3.1, upSolveFace_c3.2.1, upSolveFace_c3.2.2,
    hp4_4, hd2, he4, zero_mul, zero_mul, zero_mul, zero_add, zero_add] at hO4
  -- Step 1: Kill `H 0 5, H 1 5, H 2 5` via `pderiv 0, 1, 2` of `hO4` (`0, 1, 2 ∉ J₄`, `H_{*, 6} = 0`)!
  have hkill_row5 (a : Fin 7) (j : Fin 11) (hj_slot : lowVarIdx 2 a = j)
      (hj_notJ4 : ∀ i : Fin 7, coreRen 3 i ≠ j) : H 5 a = 0 := by
    have hdj := congrArg (pderiv j) hO4
    rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 P_next j hj_notJ4),
      zero_add, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 6 P_r) j hj_notJ4),
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero, ← hj_slot,
      pderiv_lowerQuad_slot H hSym 2 a] at hdj
    have hsum0 := (mul_eq_zero.mp hdj).resolve_left hd3
    rw [hSym]; exact eq_zero_of_sum_lowVarIdx_eq_zero hsum0 5
  have hH50 : H 5 0 = 0 := hkill_row5 0 0 rfl (by decide)
  have hH51 : H 5 1 = 0 := hkill_row5 1 1 rfl (by decide)
  have hH52 : H 5 2 = 0 := hkill_row5 2 2 rfl (by decide)
  -- Exact `pderiv 6 (lowerQuad H 3)` (`L₄ = ![0,1,2,3,8,6,5]`): ONLY `C (H 3 5) * X 3 + C (H 4 5) * X 8`!
  have hL4_d6 : pderiv (6 : Fin 11) (lowerQuad H 3) = C (H 3 5) * X 3 + C (H 4 5) * X 8 := by
    have h := pderiv_lowerQuad_slot H hSym 3 5
    have hsum7 : ∀ f : Fin 7 → MvPolynomial (Fin 11) K,
        (∑ b : Fin 7, f b) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f ↦ by
      simp [Fin.sum_univ_succ, add_assoc]
    rw [hsum7] at h
    dsimp [lowVarIdx] at h
    rw [hH50, hH51, hH52, hH55, hH56, hSym 5 3, hSym 5 4] at h
    simpa only [map_zero, zero_mul, zero_add, add_zero] using h
  -- Step 2: Take `pderiv 6` (and `pderiv 6 (pderiv 6 _)`) of Face 2 (`hO2`)!
  rw [sum3_up_core, upSolveFace_c1.1, upSolveFace_c1.2.1, upSolveFace_c1.2.2, hp4_2, zero_mul, zero_add] at hO2
  have hd3_2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 6 P_r) ≠ 0 := fun h0 ↦
    hd3 (aeval_core3_eq_zero_of_core1 h0)
  have hd2P_ne : pderiv 2 P_r ≠ 0 := by
    intro h0
    have h := core_ann_imJ2_pderiv2_eq_neg_pderiv6 hzero2
    rw [h0, map_zero] at h
    exact hd3_2 (neg_eq_zero.mp h.symm)
  have hd2P_J1_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (pderiv 2 P_r) ≠ 0 :=
    mt (aeval_core0_eq_zero_iff _).mp hd2P_ne
  have hpd6_PJ1 : pderiv (6 : Fin 11) (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r) =
      MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (pderiv 2 P_r) :=
    pderiv_aeval_core_unique 0 6 2 (by decide) P_r
  have hpd6_d2PJ1 : pderiv (6 : Fin 11) (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (pderiv 2 P_r)) = 0 := by
    rw [pderiv_aeval_core_unique 0 6 2 (by decide), pderiv_sq_eq_zero_of_degreeOf_le_one (hMA 2), map_zero]
  have hd6_O2 := congrArg (pderiv (6 : Fin 11)) hO2
  rw [map_add, map_add,
    pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 1 P_next 6 (by decide)), zero_add,
    Derivation.leibniz, Derivation.leibniz,
    pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 1 (pderiv 5 P_r) 6 (by decide)),
    pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 1 (pderiv 6 P_r) 6 (by decide)),
    pderiv_lowerQuad_eq_zero_of_none H 2 6 rfl, hL4_d6,
    Derivation.leibniz, pderiv_linForm11, hpd6_PJ1] at hd6_O2
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero] at hd6_O2
  -- `pderiv 6` again kills LHS (since `6 ∉ J₂` and `6 ∉ {3, 8}`), forcing `e2 6 = 0`!
  have he2_6 : C (e2 6) = (0 : MvPolynomial (Fin 11) K) := by
    have hd66 := congrArg (pderiv (6 : Fin 11)) hd6_O2
    rw [Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 1 (pderiv 6 P_r) 6 (by decide)),
      show pderiv (6 : Fin 11) (C (H 3 5) * X 3 + C (H 4 5) * X 8 : MvPolynomial (Fin 11) K) = 0 from by
        simp [Derivation.leibniz, pderiv_X],
      map_add, Derivation.leibniz, pderiv_linForm11, hpd6_d2PJ1,
      Derivation.leibniz, pderiv_C, hpd6_PJ1] at hd66
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd66
    have h2e : (2 : MvPolynomial (Fin 11) K) * C (e2 6) *
        MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (pderiv 2 P_r) = 0 := by
      linear_combination -hd66
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2e).resolve_right hd2P_J1_ne)).resolve_left two_mv_ne_zero
  rw [he2_6, mul_zero, add_zero] at hd6_O2
  -- Now `hd6_O2 : (∂₆ P)(J₂) * (C (H 3 5) * X 3 + C (H 4 5) * X 8) = linForm11 e2 * (∂₂ P)(J₁)`!
  have hH45 : H 4 5 = 0 := by
    by_cases h03 : (0 : Fin 7) ∈ (pderiv 2 P_r).vars ∨ (3 : Fin 7) ∈ (pderiv 2 P_r).vars
    · -- `1` or `7` appears in `(∂₂ P)(J₁)` while absent from `LHS` ⇒ `linForm11 e2 = 0` ⇒ `H 4 5 = 0`!
      have he2_zero : linForm11 e2 = 0 := by
        rcases h03 with h0 | h3
        · refine eq_zero_of_mul_eq_notMem_vars hd6_O2.symm ?_ ((mem_vars_aeval_core0_iff _ 0).mpr h0)
          intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with hA | hB
          · exact notMem_vars_aeval_core 1 _ 1 (by decide) hA
          · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hB) with hB1 | hB2
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hB1) with hC | hX
              · simp at hC
              · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX; exact absurd hX (by decide)
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hB2) with hC | hX
              · simp at hC
              · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX; exact absurd hX (by decide)
        · refine eq_zero_of_mul_eq_notMem_vars hd6_O2.symm ?_ ((mem_vars_aeval_core0_iff _ 3).mpr h3)
          intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with hA | hB
          · exact notMem_vars_aeval_core 1 _ 7 (by decide) hA
          · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hB) with hB1 | hB2
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hB1) with hC | hX
              · simp at hC
              · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX; exact absurd hX (by decide)
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hB2) with hC | hX
              · simp at hC
              · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX; exact absurd hX (by decide)
      rw [he2_zero, zero_mul] at hd6_O2
      have hlin0 := (mul_eq_zero.mp hd6_O2).resolve_left hd3_2
      have hc8 := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 8 1)) hlin0
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at hc8
      exact hc8
    · -- `0, 3 ∉ (∂₂ P_r).vars`: prove `P_r = (X 6 - X 2) * B` with `B.vars ⊆ {1, 4, 5}`, `B(J₄) ≠ 0`!
      push Not at h03
      obtain ⟨P₀, P₁, hP01, h6P0, h6P1, hMA_P0, hMA_P1, _, _⟩ := multiaffine_decomp_var hMA 6
      obtain ⟨C₀₀, C₀₁, hP0d, h2C00, h2C01, hMA_C00, hMA_C01, hC00_sub, hC01_sub⟩ := multiaffine_decomp_var hMA_P0 2
      obtain ⟨C₁₀, C₁₁, hP1d, h2C10, h2C11, hMA_C10, hMA_C11, hC10_sub, hC11_sub⟩ := multiaffine_decomp_var hMA_P1 2
      have h6C00 : (6 : Fin 7) ∉ C₀₀.vars := fun h ↦ h6P0 (hC00_sub 6 h)
      have h6C01 : (6 : Fin 7) ∉ C₀₁.vars := fun h ↦ h6P0 (hC01_sub 6 h)
      have h6C10 : (6 : Fin 7) ∉ C₁₀.vars := fun h ↦ h6P1 (hC10_sub 6 h)
      have h6C11 : (6 : Fin 7) ∉ C₁₁.vars := fun h ↦ h6P1 (hC11_sub 6 h)
      have hP_exp : P_r = C₀₀ + X 2 * C₀₁ + X 6 * C₁₀ + X 6 * X 2 * C₁₁ := by
        rw [hP01, hP0d, hP1d]; ring
      have hpd2_exp : pderiv 2 P_r = C₀₁ + X 6 * C₁₁ := by
        rw [hP_exp]
        simp [Derivation.leibniz, pderiv_X, pderiv_eq_zero_of_notMem_vars h2C00,
          pderiv_eq_zero_of_notMem_vars h2C01, pderiv_eq_zero_of_notMem_vars h2C10,
          pderiv_eq_zero_of_notMem_vars h2C11]
        ring
      -- From `0, 3 ∉ (C₀₁ + X 6 * C₁₁).vars` and `6 ∉ C₀₁, C₁₁`, both `C₀₁, C₁₁` are free of `0, 3`!
      have hnot_var_decomp {A B : MvPolynomial (Fin 7) K} (h6A : (6 : Fin 7) ∉ A.vars)
          (h6B : (6 : Fin 7) ∉ B.vars) {k : Fin 7} (hk6 : k ≠ 6) (hk : k ∉ (A + X 6 * B).vars) :
          k ∉ A.vars ∧ k ∉ B.vars := by
        constructor
        · intro hkA
          rcases (MvPolynomial.mem_vars_iff_mem_support k).mp hkA with ⟨d, hd, hdk⟩
          have hd6 : d 6 = 0 := by by_contra h6; exact h6A ((MvPolynomial.mem_vars_iff_mem_support 6).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h6⟩)
          exact hk ((MvPolynomial.mem_vars_iff_mem_support k).mpr ⟨d, by
            rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              MvPolynomial.coeff_X_mul', ite_eq_right (by rw [Finsupp.mem_support_iff]; simp [hd6]), add_zero]
            exact MvPolynomial.mem_support_iff.mp hd, hdk⟩)
        · intro hkB
          rcases (MvPolynomial.mem_vars_iff_mem_support k).mp hkB with ⟨d, hd, hdk⟩
          have hAc : A.coeff (d + Finsupp.single 6 1) = 0 := by
            by_contra hnz; exact h6A ((MvPolynomial.mem_vars_iff_mem_support 6).mpr ⟨_, MvPolynomial.mem_support_iff.mpr hnz, by rw [Finsupp.mem_support_iff]; simp⟩)
          exact hk ((MvPolynomial.mem_vars_iff_mem_support k).mpr ⟨d + Finsupp.single 6 1, by
            rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hAc, zero_add,
              MvPolynomial.coeff_X_mul', ite_eq_left (by rw [Finsupp.mem_support_iff]; simp)]
            have hsub : d + Finsupp.single 6 1 - Finsupp.single 6 1 = d := by
              ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
              by_cases hj : j = 6
              · subst hj; simp
              · simp [Ne.symm hj]
            rw [hsub]; exact MvPolynomial.mem_support_iff.mp hd, by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hk6, add_zero]
            exact Finsupp.mem_support_iff.mp hdk⟩)
      have h0_C := hnot_var_decomp h6C01 h6C11 (by decide) (hpd2_exp ▸ h03.1)
      have h3_C := hnot_var_decomp h6C01 h6C11 (by decide) (hpd2_exp ▸ h03.2)
      -- Helper: `8 ∉ (F(J₂)).vars` whenever `2, 6 ∉ F.vars`!
      have h8_not_J2 : ∀ F : MvPolynomial (Fin 7) K, (2 : Fin 7) ∉ F.vars → (6 : Fin 7) ∉ F.vars →
          (8 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) F).vars := by
        intro F h2F h6F hm
        rw [aeval_jacLin_core_eq_rename] at hm
        rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 1) F hm) with ⟨a, ha, ha8⟩
        fin_cases a <;> first | exact absurd ha8 (by decide) | exact h2F ha | exact h6F ha
      -- Expand `P_r(J₂) = 0` as a quadratic in `X 8`!
      have hJ2_quad : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) C₀₀ +
          X 8 * MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (C₀₁ + C₁₀) +
          X 8 ^ 2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) C₁₁ = 0 := by
        rw [← hzero2, hP_exp]
        simp only [map_add, map_mul, aeval_X, jacLin_core_eq_X,
          show coreRen 1 2 = 8 from rfl, show coreRen 1 6 = 8 from rfl]
        ring
      have h8_00 := h8_not_J2 C₀₀ h2C00 h6C00
      have h8_11 := h8_not_J2 C₁₁ h2C11 h6C11
      have h8_0110 : (8 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (C₀₁ + C₁₀)).vars := by
        intro hm; rw [map_add] at hm
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with hA | hB
        · exact h8_not_J2 C₀₁ h2C01 h6C01 hA
        · exact h8_not_J2 C₁₀ h2C10 h6C10 hB
      -- `pderiv 8 (pderiv 8 hJ2_quad)` gives `2 * C₁₁(J₂) = 0` ⇒ `C₁₁ = 0`!
      have hC11_0 : C₁₁ = 0 := by
        have hd8 := congrArg (pderiv (8 : Fin 11)) hJ2_quad
        rw [map_add, map_add, map_zero, pderiv_eq_zero_of_notMem_vars h8_00, zero_add,
          Derivation.leibniz, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars h8_0110,
          Derivation.leibniz, pderiv_pow, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars h8_11,
          show (2 : ℕ) - 1 = 1 from rfl] at hd8
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, pow_one, Nat.cast_ofNat] at hd8
        have hd88 := congrArg (pderiv (8 : Fin 11)) hd8
        rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars h8_0110, zero_add,
          Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars h8_11,
          pderiv_two_eq_zero 8, pderiv_X, Pi.single_eq_same] at hd88
        simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hd88
        have hC11_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) C₁₁ = 0 :=
          (mul_eq_zero.mp (by linear_combination hd88)).resolve_left two_mv_ne_zero
        exact eq_zero_of_aeval_core_eq_zero_of_injOn (c := 1) (S := {1, 4, 5})
          (fun i hi ↦ by
            fin_cases i
            · exact False.elim (h0_C.2 hi)
            · simp
            · exact False.elim (h2C11 hi)
            · exact False.elim (h3_C.2 hi)
            · simp
            · simp
            · exact False.elim (h6C11 hi))
          ![0, 0, 0, 0, 0, X 1, 0, 0, 0, X 5, X 4]
          (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
          hC11_J2
      rw [hC11_0, map_zero, mul_zero, add_zero] at hJ2_quad
      -- `pderiv 8 hJ2_quad` gives `(C₀₁ + C₁₀)(J₂) = 0`, hence `C₀₀(J₂) = 0`!
      have h0110_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (C₀₁ + C₁₀) = 0 := by
        have hd8 := congrArg (pderiv (8 : Fin 11)) hJ2_quad
        rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars h8_00, zero_add,
          Derivation.leibniz, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars h8_0110] at hd8
        simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using hd8
      have h00_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) C₀₀ = 0 := by
        rw [h0110_J2, mul_zero, add_zero] at hJ2_quad; exact hJ2_quad
      -- Factor `C₀₀ = (X 5 - X 3) * E` and `C₀₁ + C₁₀ = (X 5 - X 3) * F`!
      obtain ⟨E, hC00_E, _, hE_vars⟩ := core_ann_imJ2_factor_53 hMA_C00 h2C00 h6C00 h00_J2
      -- Note `C₀₁ + C₁₀` is multiaffine? Actually `IsMultiaffine` is closed under `+`!
      have hMA_sum : IsMultiaffine (C₀₁ + C₁₀) := fun i ↦
        le_trans (MvPolynomial.degreeOf_add_le i C₀₁ C₁₀) (max_le (hMA_C01 i) (hMA_C10 i))
      have h2sum : (2 : Fin 7) ∉ (C₀₁ + C₁₀).vars := fun h ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h) with h1 | h2
        · exact h2C01 h1
        · exact h2C10 h2
      have h6sum : (6 : Fin 7) ∉ (C₀₁ + C₁₀).vars := fun h ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h) with h1 | h2
        · exact h6C01 h1
        · exact h6C10 h2
      obtain ⟨F, hSum_F, _, hF_vars⟩ := core_ann_imJ2_factor_53 hMA_sum h2sum h6sum h0110_J2
      have hC10_eq : C₁₀ = -C₀₁ + (X 5 - X 3) * F := by linear_combination hSum_F
      have hP_EF : P_r = (X 5 - X 3) * (E + X 6 * F) + (X 2 - X 6) * C₀₁ := by
        rw [hP_exp, hC11_0, hC00_E, hC10_eq]; ring
      -- Use `hd2 : (pderiv 5 P_r)(J₄) = 0` to kill `E = 0` and `F = 0`!
      have h5E : (5 : Fin 7) ∉ E.vars := fun h ↦ by rcases hE_vars 5 h with h | h | h <;> exact absurd h (by decide)
      have h5F : (5 : Fin 7) ∉ F.vars := fun h ↦ by rcases hF_vars 5 h with h | h | h <;> exact absurd h (by decide)
      have hEF_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) E +
          X 9 * MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F = 0 := by
        have hpd5 : pderiv 5 P_r = (E + X 6 * F) + (X 2 - X 6) * pderiv 5 C₀₁ := by
          rw [hP_EF, map_add, Derivation.leibniz, Derivation.leibniz,
            show pderiv (5 : Fin 7) (X 5 - X 3 : MvPolynomial (Fin 7) K) = 1 from by simp [pderiv_X],
            show pderiv (5 : Fin 7) (X 2 - X 6 : MvPolynomial (Fin 7) K) = 0 from by simp [pderiv_X],
            map_add, pderiv_eq_zero_of_notMem_vars h5E, Derivation.leibniz, pderiv_X,
            pderiv_eq_zero_of_notMem_vars h5F]
          simp [Pi.single_eq_of_ne]
        rw [hpd5, map_add, map_add, map_mul, map_mul, map_sub, aeval_X, aeval_X,
          jacLin_core_eq_X, jacLin_core_eq_X,
          show coreRen 3 2 = 9 from rfl, show coreRen 3 6 = 9 from rfl] at hd2
        simpa only [sub_self, zero_mul, add_zero] using hd2
      have h9_E : (9 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) E).vars := by
        rw [aeval_jacLin_core_eq_rename]; intro hm
        rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) E hm) with ⟨a, ha, ha9⟩
        rcases hE_vars a ha with rfl | rfl | rfl <;> exact absurd ha9 (by decide)
      have h9_F : (9 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F).vars := by
        rw [aeval_jacLin_core_eq_rename]; intro hm
        rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) F hm) with ⟨a, ha, ha9⟩
        rcases hF_vars a ha with rfl | rfl | rfl <;> exact absurd ha9 (by decide)
      have hF_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F = 0 := by
        have hd9 := congrArg (pderiv (9 : Fin 11)) hEF_J4
        rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars h9_E, zero_add,
          Derivation.leibniz, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars h9_F] at hd9
        simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using hd9
      have hF_0 : F = 0 := eq_zero_of_aeval_core_eq_zero_of_injOn (c := 3) (S := {0, 1, 4})
        (fun i hi ↦ by rcases hF_vars i hi with rfl | rfl | rfl <;> simp)
        ![0, 0, 0, 0, X 0, 0, 0, X 1, 0, 0, X 4]
        (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
        hF_J4
      have hE_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) E = 0 := by
        rw [hF_J4, mul_zero, add_zero] at hEF_J4; exact hEF_J4
      have hE_0 : E = 0 := eq_zero_of_aeval_core_eq_zero_of_injOn (c := 3) (S := {0, 1, 4})
        (fun i hi ↦ by rcases hE_vars i hi with rfl | rfl | rfl <;> simp)
        ![0, 0, 0, 0, X 0, 0, 0, X 1, 0, 0, X 4]
        (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
        hE_J4
      -- THEREFORE `P_r = (X 6 - X 2) * B` with `B = -C₀₁`, `B.vars ⊆ {1, 4, 5}`!
      let B : MvPolynomial (Fin 7) K := -C₀₁
      have hPB : P_r = (X 6 - X 2) * B := by rw [hP_EF, hE_0, hF_0]; dsimp only [B]; ring
      have hMA_B : IsMultiaffine B := fun i ↦ by dsimp only [B]; rw [MvPolynomial.degreeOf_neg]; exact hMA_C01 i
      have hB_vars : ∀ i ∈ B.vars, i = 1 ∨ i = 4 ∨ i = 5 := fun i hi ↦ by
        dsimp only [B] at hi; rw [MvPolynomial.vars_neg] at hi
        fin_cases i
        · exact False.elim (h0_C.1 hi)
        · exact Or.inl rfl
        · exact False.elim (h2C01 hi)
        · exact False.elim (h3_C.1 hi)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact False.elim (h6C01 hi)
      have hpd6_PB : pderiv 6 P_r = B := by
        rw [hPB, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (fun h ↦ by rcases hB_vars 6 h with h | h | h <;> exact absurd h (by decide))]
        simp [pderiv_X]
      have hpd2_PB : pderiv 2 P_r = -B := by
        rw [hPB, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (fun h ↦ by rcases hB_vars 2 h with h | h | h <;> exact absurd h (by decide))]
        simp [pderiv_X]
      rw [hpd6_PB] at hd3 hO4
      -- Decompose `B = D + X 1 * C` with `C.vars, D.vars ⊆ {4, 5}`!
      obtain ⟨D, C_, hBDC, h1D, h1C, _, _, hD_sub, hC_sub⟩ := multiaffine_decomp_var hMA_B 1
      have hC_vars : ∀ i ∈ C_.vars, i = 4 ∨ i = 5 := fun i hi ↦ by
        rcases hB_vars i (hC_sub i hi) with rfl | rfl | rfl
        · exact False.elim (h1C hi)
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hD_vars : ∀ i ∈ D.vars, i = 4 ∨ i = 5 := fun i hi ↦ by
        rcases hB_vars i (hD_sub i hi) with rfl | rfl | rfl
        · exact False.elim (h1D hi)
        · exact Or.inl rfl
        · exact Or.inr rfl
      by_cases hC_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) C_ ≠ 0
      · -- Case A (`C(J₄) ≠ 0`): `pderiv 9 (pderiv 7 (pderiv 7 hO4))` gives `2 * C(J₄) * C (H 4 5) = 0`!
        have h7_Pnext : pderiv (7 : Fin 11) (pderiv (7 : Fin 11) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_next)) = 0 :=
          pderiv_sq_eq_zero_of_degreeOf_le_one (degreeOf_aeval_core_le_one hMA_next 7 1 (by
            intro i hi; fin_cases i <;> simp [coreRen] at hi ⊢))
        have h7_C : (7 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) C_).vars := by
          rw [aeval_jacLin_core_eq_rename]; intro hm
          rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) C_ hm) with ⟨a, ha, ha7⟩
          rcases hC_vars a ha with rfl | rfl <;> exact absurd ha7 (by decide)
        have h7_D : (7 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) D).vars := by
          rw [aeval_jacLin_core_eq_rename]; intro hm
          rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) D hm) with ⟨a, ha, ha7⟩
          rcases hD_vars a ha with rfl | rfl <;> exact absurd ha7 (by decide)
        have h9_C : (9 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) C_).vars := by
          rw [aeval_jacLin_core_eq_rename]; intro hm
          rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) C_ hm) with ⟨a, ha, ha9⟩
          rcases hC_vars a ha with rfl | rfl <;> exact absurd ha9 (by decide)
        have hB_J4_exp : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) B =
            MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) D +
            X 7 * MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) C_ := by
          rw [hBDC, map_add, map_mul, aeval_X, jacLin_core_eq_X]; rfl
        have h77_Q2 : pderiv (7 : Fin 11) (pderiv (7 : Fin 11) (lowerQuad H 2)) = 0 := by
          rw [show (7 : Fin 11) = lowVarIdx 2 5 from rfl, pderiv_lowerQuad_slot H hSym 2 5, map_sum]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
          by_cases hb5 : b = 5
          · subst hb5; rw [hH55, map_zero, zero_mul]
          · have hne : lowVarIdx 2 b ≠ lowVarIdx 2 5 := fun h ↦ hb5 (lowVarIdx_injective 2 h)
            rw [Pi.single_eq_of_ne hne, mul_zero]
        have h97_Q2 : pderiv (9 : Fin 11) (pderiv (7 : Fin 11) (lowerQuad H 2)) = C (H 4 5) := by
          rw [show (7 : Fin 11) = lowVarIdx 2 5 from rfl, pderiv_lowerQuad_slot H hSym 2 5, map_sum,
            Finset.sum_eq_single 4]
          · rw [Derivation.leibniz, pderiv_C, pderiv_X]; dsimp [lowVarIdx]; simp [hSym 4 5]
          · intro b _ hb4
            rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
            have hne : lowVarIdx 2 b ≠ 9 := fun h ↦ hb4 (lowVarIdx_injective 2 h)
            rw [Pi.single_eq_of_ne hne, mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ 4))
        have hd7 := congrArg (fun f ↦ pderiv (9 : Fin 11) (pderiv (7 : Fin 11) (pderiv (7 : Fin 11) f))) hO4
        rw [map_add, map_add, map_add, map_zero, map_zero, map_zero, h7_Pnext, map_zero, zero_add,
          hB_J4_exp] at hd7
        -- Compute `pderiv 7 (pderiv 7 ((D + X 7 * C) * Q2))` = `2 * C * pderiv 7 Q2`!
        have hpd7_B : pderiv (7 : Fin 11) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) D +
            X 7 * MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) C_) =
            MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) C_ := by
          rw [map_add, pderiv_eq_zero_of_notMem_vars h7_D, zero_add, Derivation.leibniz,
            pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars h7_C]; simp
        have hpd77_prod : pderiv (7 : Fin 11) (pderiv (7 : Fin 11)
            ((MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) D +
              X 7 * MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) C_) * lowerQuad H 2)) =
            (2 : MvPolynomial (Fin 11) K) * MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) C_ *
              pderiv (7 : Fin 11) (lowerQuad H 2) := by
          rw [Derivation.leibniz, hpd7_B, smul_eq_mul, smul_eq_mul, map_add,
            Derivation.leibniz, Derivation.leibniz,
            hpd7_B, pderiv_eq_zero_of_notMem_vars h7_C, h77_Q2]
          simp only [smul_eq_mul, mul_zero, zero_add]; ring
        rw [hpd77_prod, Derivation.leibniz, Derivation.leibniz,
          pderiv_two_eq_zero 9, pderiv_eq_zero_of_notMem_vars h9_C, h97_Q2] at hd7
        simp only [smul_eq_mul, mul_zero, add_zero] at hd7
        have hC_H45 : C (H 4 5) = (0 : MvPolynomial (Fin 11) K) :=
          (mul_eq_zero.mp hd7).resolve_left (mul_ne_zero two_mv_ne_zero hC_ne)
        exact eq_zero_of_C_eq_zero hC_H45
      · -- Case B (`C(J₄) = 0`, so `D(J₄) ≠ 0`): subtract Face 2 and Face 4 at `(0, 0, s, t, t, t, s)`!
        push Not at hC_ne
        have hD_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) D ≠ 0 := by
          intro hD0
          apply hd3
          rw [hBDC, map_add, map_mul, hD0, hC_ne, mul_zero, add_zero]
        -- Since `B.vars ⊆ {1, 4, 5}`, `B(J₂) = B(J₁)`!
        have hB_J2_eq_J1 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) B =
            MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) B := by
          refine aeval_eq_of_eq_on_vars fun i hi ↦ ?_
          rcases hB_vars i hi with rfl | rfl | rfl <;> simp [jacLin_core_eq_X, coreRen]
        -- Solve `linForm11 e2 = -(C (H 3 5) * X 3 + C (H 4 5) * X 8)` from `hd6_O2`!
        rw [hpd6_PB, hpd2_PB, map_neg] at hd6_O2
        rw [show -(MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) C₀₁) =
          MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) B from by dsimp only [B]; rw [map_neg],
          hB_J2_eq_J1,
          show MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) (-B) =
            -(MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) B) from map_neg _ _] at hd6_O2
        have hB_J1_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) B ≠ 0 := by
          rw [← hB_J2_eq_J1]; exact fun h0 ↦ hd3 (aeval_core3_eq_zero_of_core1 h0)
        have he2_eq : linForm11 e2 = -(C (H 3 5) * X 3 + C (H 4 5) * X 8) := by
          have hfac : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) B *
              (linForm11 e2 + (C (H 3 5) * X 3 + C (H 4 5) * X 8)) = 0 := by
            linear_combination hd6_O2
          linear_combination (mul_eq_zero.mp hfac).resolve_left hB_J1_ne
        -- On `hO2`, `(pderiv 5 P_r)(J₂) = 0` because `P_r = (X 6 - X 2) * B` and `(X 6 - X 2)(J₂) = 0`!
        have hpd5_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 5 P_r) = 0 := by
          rw [hPB, Derivation.leibniz, show pderiv (5 : Fin 7) (X 6 - X 2 : MvPolynomial (Fin 7) K) = 0 from by simp [pderiv_X]]
          simp [jacLin_core_eq_X, coreRen]
        rw [hpd5_J2, hpd6_PB, hB_J2_eq_J1, zero_mul, zero_add, he2_eq, hPB, map_mul, map_sub,
          aeval_X, aeval_X, jacLin_core_eq_X, jacLin_core_eq_X,
          show coreRen 0 6 = 8 from rfl, show coreRen 0 2 = 6 from rfl] at hO2
        exact core_ann_imJ2_branch3_caseB hBDC hD_vars hD_ne hO2 hO4
  exact ⟨hH45, hH46, hH56⟩

end CoreAllUnusableBranches123

/-! ## Section 4: Branch 4 (`E_bad4`, Subcases 4A / 4B / 4C) and Theorem 5 (All-Unusable Pencil Finish) -/

section CoreBranch4Ebad4AndTheorem5

variable {K : Type*} [Field K]

/-- Single-variable specialization `a ↦ b` (identity elsewhere) on `Fin 11`. -/
private def subVarFn (a b : Fin 11) : Fin 11 → Fin 11 := fun j ↦ if j = a then b else j

private theorem vars_pderiv_subset {σ : Type*} [DecidableEq σ] (i : σ) (P : MvPolynomial σ K) :
    (pderiv i P).vars ⊆ P.vars := by
  intro j hj
  rcases (MvPolynomial.mem_vars_iff_mem_support j).mp hj with ⟨d, hd, hdj⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  refine (MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨d + Finsupp.single i 1,
    MvPolynomial.mem_support_iff.mpr (fun h0 ↦ hd (by rw [h0, zero_mul])), ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply]
  have := Finsupp.mem_support_iff.mp hdj; omega

private theorem degreeOf_pderiv_le_self {σ : Type*} [DecidableEq σ] (i j : σ) (P : MvPolynomial σ K) :
    (pderiv i P).degreeOf j ≤ P.degreeOf j := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  have hd' : d + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (fun h0 ↦ hd (by rw [h0, zero_mul]))
  have hle := MvPolynomial.degreeOf_le_iff.mp (le_refl (P.degreeOf j)) _ hd'
  rw [Finsupp.add_apply] at hle; omega

private theorem rename_subVarFn_of_notMem {a b : Fin 11} {F : MvPolynomial (Fin 11) K}
    (ha : a ∉ F.vars) : MvPolynomial.rename (subVarFn a b) F = F := by
  rw [F.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.rename_C]
  congr 1; dsimp only [Finsupp.prod]; rw [map_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hja : j ≠ a := fun h ↦ ha ((MvPolynomial.mem_vars_iff_mem_support a).mpr ⟨d, hd, h ▸ hj⟩)
  rw [map_pow, MvPolynomial.rename_X, show subVarFn a b j = j from by simp [subVarFn, hja]]

private theorem notMem_vars_rename_subVarFn_of_ne {a b : Fin 11} (hab : a ≠ b)
    (F : MvPolynomial (Fin 11) K) :
    a ∉ (MvPolynomial.rename (subVarFn a b) F).vars := by
  intro hm
  rcases Finset.mem_image.mp (MvPolynomial.vars_rename (subVarFn a b) F hm) with ⟨i, _, hi⟩
  dsimp only [subVarFn] at hi
  split_ifs at hi with hia
  · exact hab hi.symm
  · exact hia hi

private theorem notMem_vars_rename_subVarFn_preserve {a b j : Fin 11} (hjb : j ≠ b)
    {F : MvPolynomial (Fin 11) K} (hj : j ∉ F.vars) :
    j ∉ (MvPolynomial.rename (subVarFn a b) F).vars := by
  intro hm
  rcases Finset.mem_image.mp (MvPolynomial.vars_rename (subVarFn a b) F hm) with ⟨i, hi, hij⟩
  dsimp only [subVarFn] at hij
  split_ifs at hij with hia
  · exact hjb hij.symm
  · exact hj (hij ▸ hi)

private theorem pderiv_rename_subVarFn_of_ne {a b j : Fin 11} (hja : j ≠ a) (hjb : j ≠ b)
    (F : MvPolynomial (Fin 11) K) :
    pderiv j (MvPolynomial.rename (subVarFn a b) F) =
      MvPolynomial.rename (subVarFn a b) (pderiv j F) := by
  rw [pderiv_rename_eq_sum]
  have hfilt : Finset.univ.filter (fun i : Fin 11 ↦ subVarFn a b i = j) = {j} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    dsimp only [subVarFn]
    by_cases hia : i = a
    · subst hia; simp [hja.symm, hjb.symm]
    · rw [ite_eq_right hia]
  rw [hfilt, Finset.sum_singleton]

private theorem pderiv_rename_subVarFn_target {a b : Fin 11} (hab : a ≠ b)
    (F : MvPolynomial (Fin 11) K) :
    pderiv b (MvPolynomial.rename (subVarFn a b) F) =
      MvPolynomial.rename (subVarFn a b) (pderiv b F) +
      MvPolynomial.rename (subVarFn a b) (pderiv a F) := by
  rw [pderiv_rename_eq_sum]
  have hfilt : Finset.univ.filter (fun i : Fin 11 ↦ subVarFn a b i = b) = {b, a} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    dsimp only [subVarFn]
    by_cases hia : i = a
    · subst hia; simp
    · rw [ite_eq_right hia]; simp [hia]
  rw [hfilt, Finset.sum_pair hab.symm]

private theorem pderiv_lowerQuad_sq_eq_zero [CharZero K] (H : Fin 7 → Fin 7 → K)
    (hSym : ∀ i j, H i j = H j i) (c : Fin 4) (s : Fin 7) (hHss : H s s = 0) :
    pderiv (lowVarIdx c s) (pderiv (lowVarIdx c s) (lowerQuad H c)) = 0 := by
  rw [pderiv_lowerQuad_slot H hSym c s, map_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  by_cases hbs : b = s
  · subst hbs; rw [hHss, map_zero, zero_mul]
  · have hne : lowVarIdx c b ≠ lowVarIdx c s := fun h ↦ hbs (lowVarIdx_injective c h)
    rw [Pi.single_eq_of_ne hne, mul_zero]

/-- Canonical decomposition of Branch 4 (`E_bad4`): every multiaffine `P` with
`P(J₂) = 0`, `(∂₅ P)(J₄) = 0`, and `(∂₆ P)(J₄) = 0` decomposes as
`P = (X 6 - X 2) * ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U)`
with `S.vars ⊆ {0, 1, 4}` and `T.vars, U.vars ⊆ {0, 1}`. -/
theorem core_ebad4_canonical_decomp [CharZero K] {P : MvPolynomial (Fin 7) K}
    (hMA : IsMultiaffine P)
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P = 0)
    (hd5_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P) = 0)
    (hd6_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P) = 0) :
    ∃ S T U : MvPolynomial (Fin 7) K,
      P = (X 6 - X 2) * ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U) ∧
      IsMultiaffine S ∧ IsMultiaffine T ∧ IsMultiaffine U ∧
      (∀ i ∈ S.vars, i = 0 ∨ i = 1 ∨ i = 4) ∧
      (∀ i ∈ T.vars, i = 0 ∨ i = 1) ∧
      (∀ i ∈ U.vars, i = 0 ∨ i = 1) := by
  -- Step 1: Decompose `P` in `X 6, X 2`.
  obtain ⟨P₀, P₁, hP01, h6P0, h6P1, hMA_P0, hMA_P1, _, _⟩ := multiaffine_decomp_var hMA 6
  obtain ⟨C₀₀, C₀₁, hP0d, h2C00, h2C01, hMA_C00, hMA_C01, hC00_sub, hC01_sub⟩ := multiaffine_decomp_var hMA_P0 2
  obtain ⟨C₁₀, C₁₁, hP1d, h2C10, h2C11, hMA_C10, hMA_C11, hC10_sub, hC11_sub⟩ := multiaffine_decomp_var hMA_P1 2
  have h6C00 : (6 : Fin 7) ∉ C₀₀.vars := fun h ↦ h6P0 (hC00_sub 6 h)
  have h6C01 : (6 : Fin 7) ∉ C₀₁.vars := fun h ↦ h6P0 (hC01_sub 6 h)
  have h6C10 : (6 : Fin 7) ∉ C₁₀.vars := fun h ↦ h6P1 (hC10_sub 6 h)
  have h6C11 : (6 : Fin 7) ∉ C₁₁.vars := fun h ↦ h6P1 (hC11_sub 6 h)
  have hP_exp : P = C₀₀ + X 2 * C₀₁ + X 6 * C₁₀ + X 6 * X 2 * C₁₁ := by
    rw [hP01, hP0d, hP1d]; ring
  -- Helpers: `8 ∉ F(J₂)` and `9 ∉ F(J₄)` when `2, 6 ∉ F.vars`.
  have h8_J2 : ∀ F : MvPolynomial (Fin 7) K, (2 : Fin 7) ∉ F.vars → (6 : Fin 7) ∉ F.vars →
      (8 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) F).vars := by
    intro F h2F h6F hm; rw [aeval_jacLin_core_eq_rename] at hm
    rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 1) F hm) with ⟨a, ha, ha8⟩
    fin_cases a <;> first | exact absurd ha8 (by decide) | exact h2F ha | exact h6F ha
  have h9_J4 : ∀ F : MvPolynomial (Fin 7) K, (2 : Fin 7) ∉ F.vars → (6 : Fin 7) ∉ F.vars →
      (9 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F).vars := by
    intro F h2F h6F hm; rw [aeval_jacLin_core_eq_rename] at hm
    rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) F hm) with ⟨a, ha, ha9⟩
    fin_cases a <;> first | exact absurd ha9 (by decide) | exact h2F ha | exact h6F ha
  -- Step 2: `hd6_J4` gives `C₁₀(J₄) + X 9 * C₁₁(J₄) = 0` ⇒ `C₁₁(J₄) = 0` and `C₁₀(J₄) = 0`.
  have hpd6 : pderiv 6 P = C₁₀ + X 2 * C₁₁ := by
    rw [hP_exp]
    simp [Derivation.leibniz, pderiv_X, pderiv_eq_zero_of_notMem_vars h6C00,
      pderiv_eq_zero_of_notMem_vars h6C01, pderiv_eq_zero_of_notMem_vars h6C10,
      pderiv_eq_zero_of_notMem_vars h6C11]
    ring
  rw [hpd6, map_add, map_mul, aeval_X, jacLin_core_eq_X, show coreRen 3 2 = 9 from rfl] at hd6_J4
  have hC11_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) C₁₁ = 0 := by
    have hd9 := congrArg (pderiv (9 : Fin 11)) hd6_J4
    rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars (h9_J4 C₁₀ h2C10 h6C10), zero_add,
      Derivation.leibniz, pderiv_X, Pi.single_eq_same,
      pderiv_eq_zero_of_notMem_vars (h9_J4 C₁₁ h2C11 h6C11)] at hd9
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using hd9
  have hC10_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) C₁₀ = 0 := by
    rw [hC11_J4, mul_zero, add_zero] at hd6_J4; exact hd6_J4
  -- Step 3: `hzero2` gives `C₁₁(J₂) = 0`, `(C₀₁ + C₁₀)(J₂) = 0`, `C₀₀(J₂) = 0`.
  have hJ2_quad : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) C₀₀ +
      X 8 * MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (C₀₁ + C₁₀) +
      X 8 ^ 2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) C₁₁ = 0 := by
    rw [← hzero2, hP_exp]
    simp only [map_add, map_mul, aeval_X, jacLin_core_eq_X,
      show coreRen 1 2 = 8 from rfl, show coreRen 1 6 = 8 from rfl]
    ring
  have h8_00 := h8_J2 C₀₀ h2C00 h6C00
  have h8_11 := h8_J2 C₁₁ h2C11 h6C11
  have h8_sum : (8 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (C₀₁ + C₁₀)).vars := by
    intro hm; rw [map_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with hA | hB
    · exact h8_J2 C₀₁ h2C01 h6C01 hA
    · exact h8_J2 C₁₀ h2C10 h6C10 hB
  have hC11_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) C₁₁ = 0 := by
    have hd8 := congrArg (pderiv (8 : Fin 11)) hJ2_quad
    rw [map_add, map_add, map_zero, pderiv_eq_zero_of_notMem_vars h8_00, zero_add,
      Derivation.leibniz, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars h8_sum,
      Derivation.leibniz, pderiv_pow, pderiv_X, Pi.single_eq_same,
      pderiv_eq_zero_of_notMem_vars h8_11, show (2 : ℕ) - 1 = 1 from rfl] at hd8
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, pow_one, Nat.cast_ofNat] at hd8
    have hd88 := congrArg (pderiv (8 : Fin 11)) hd8
    rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars h8_sum, zero_add,
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars h8_11,
      pderiv_two_eq_zero 8, pderiv_X, Pi.single_eq_same] at hd88
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hd88
    exact (mul_eq_zero.mp (by linear_combination hd88)).resolve_left two_mv_ne_zero
  rw [hC11_J2, mul_zero, add_zero] at hJ2_quad
  have hSum_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (C₀₁ + C₁₀) = 0 := by
    have hd8 := congrArg (pderiv (8 : Fin 11)) hJ2_quad
    rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars h8_00, zero_add,
      Derivation.leibniz, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars h8_sum] at hd8
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using hd8
  have hC00_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) C₀₀ = 0 := by
    rw [hSum_J2, mul_zero, add_zero] at hJ2_quad; exact hJ2_quad
  -- Step 4: Factor `C₁₁, C₀₁ + C₁₀, C₀₀` by `(X 5 - X 3)`.
  obtain ⟨Q₁₁, hC11_Q, _, hQ11_vars⟩ := core_ann_imJ2_factor_53 hMA_C11 h2C11 h6C11 hC11_J2
  have hMA_sum : IsMultiaffine (C₀₁ + C₁₀) := fun i ↦
    le_trans (MvPolynomial.degreeOf_add_le i C₀₁ C₁₀) (max_le (hMA_C01 i) (hMA_C10 i))
  have h2sum : (2 : Fin 7) ∉ (C₀₁ + C₁₀).vars := fun h ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h) with h1 | h2
    · exact h2C01 h1
    · exact h2C10 h2
  have h6sum : (6 : Fin 7) ∉ (C₀₁ + C₁₀).vars := fun h ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h) with h1 | h2
    · exact h6C01 h1
    · exact h6C10 h2
  obtain ⟨Q_s, hSum_Q, _, hQs_vars⟩ := core_ann_imJ2_factor_53 hMA_sum h2sum h6sum hSum_J2
  obtain ⟨Q₀₀, hC00_Q, _, hQ00_vars⟩ := core_ann_imJ2_factor_53 hMA_C00 h2C00 h6C00 hC00_J2
  have hC01_eq : C₀₁ = -C₁₀ + (X 5 - X 3) * Q_s := by linear_combination hSum_Q
  have hP_Q : P = (X 5 - X 3) * (Q₀₀ + X 2 * Q_s + X 6 * X 2 * Q₁₁) + (X 6 - X 2) * C₁₀ := by
    rw [hP_exp, hC11_Q, hC00_Q, hC01_eq]; ring
  -- Step 5: `hd5_J4` kills `Q₁₁ = Q_s = Q₀₀ = 0`, giving `P = (X 6 - X 2) * C₁₀`.
  have h5_not : ∀ Q : MvPolynomial (Fin 7) K, (∀ i ∈ Q.vars, i = 0 ∨ i = 1 ∨ i = 4) → (5 : Fin 7) ∉ Q.vars :=
    fun Q hQ h5 ↦ by rcases hQ 5 h5 with h | h | h <;> exact absurd h (by decide)
  have h9_Q_J4 : ∀ Q : MvPolynomial (Fin 7) K, (∀ i ∈ Q.vars, i = 0 ∨ i = 1 ∨ i = 4) →
      (9 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q).vars := by
    intro Q hQ hm; rw [aeval_jacLin_core_eq_rename] at hm
    rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) Q hm) with ⟨a, ha, ha9⟩
    rcases hQ a ha with rfl | rfl | rfl <;> exact absurd ha9 (by decide)
  have hpd5_P : pderiv 5 P = (Q₀₀ + X 2 * Q_s + X 6 * X 2 * Q₁₁) + (X 6 - X 2) * pderiv 5 C₁₀ := by
    rw [hP_Q, map_add, Derivation.leibniz, Derivation.leibniz,
      show pderiv (5 : Fin 7) (X 5 - X 3 : MvPolynomial (Fin 7) K) = 1 from by simp [pderiv_X],
      show pderiv (5 : Fin 7) (X 6 - X 2 : MvPolynomial (Fin 7) K) = 0 from by simp [pderiv_X]]
    have hpd5_mid : pderiv (5 : Fin 7) (Q₀₀ + X 2 * Q_s + X 6 * X 2 * Q₁₁) = 0 := by
      simp [Derivation.leibniz, pderiv_X, pderiv_eq_zero_of_notMem_vars (h5_not Q₀₀ hQ00_vars),
        pderiv_eq_zero_of_notMem_vars (h5_not Q_s hQs_vars),
        pderiv_eq_zero_of_notMem_vars (h5_not Q₁₁ hQ11_vars)]
    rw [hpd5_mid]; simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
  have hQ_quad : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q₀₀ +
      X 9 * MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q_s +
      X 9 ^ 2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q₁₁ = 0 := by
    rw [hpd5_P] at hd5_J4
    simp only [map_add, map_mul, map_sub, aeval_X, jacLin_core_eq_X,
      show coreRen 3 2 = 9 from rfl, show coreRen 3 6 = 9 from rfl, sub_self, zero_mul, add_zero] at hd5_J4
    linear_combination hd5_J4
  have hQ11_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q₁₁ = 0 := by
    have hd9 := congrArg (pderiv (9 : Fin 11)) hQ_quad
    rw [map_add, map_add, map_zero, pderiv_eq_zero_of_notMem_vars (h9_Q_J4 Q₀₀ hQ00_vars), zero_add,
      Derivation.leibniz, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars (h9_Q_J4 Q_s hQs_vars),
      Derivation.leibniz, pderiv_pow, pderiv_X, Pi.single_eq_same,
      pderiv_eq_zero_of_notMem_vars (h9_Q_J4 Q₁₁ hQ11_vars), show (2 : ℕ) - 1 = 1 from rfl] at hd9
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, pow_one, Nat.cast_ofNat] at hd9
    have hd99 := congrArg (pderiv (9 : Fin 11)) hd9
    rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars (h9_Q_J4 Q_s hQs_vars), zero_add,
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h9_Q_J4 Q₁₁ hQ11_vars),
      pderiv_two_eq_zero 9, pderiv_X, Pi.single_eq_same] at hd99
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hd99
    exact (mul_eq_zero.mp (by linear_combination hd99)).resolve_left two_mv_ne_zero
  rw [hQ11_J4, mul_zero, add_zero] at hQ_quad
  have hQs_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q_s = 0 := by
    have hd9 := congrArg (pderiv (9 : Fin 11)) hQ_quad
    rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars (h9_Q_J4 Q₀₀ hQ00_vars), zero_add,
      Derivation.leibniz, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars (h9_Q_J4 Q_s hQs_vars)] at hd9
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using hd9
  have hQ00_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q₀₀ = 0 := by
    rw [hQs_J4, mul_zero, add_zero] at hQ_quad; exact hQ_quad
  have hinj014 : ∀ Q : MvPolynomial (Fin 7) K, (∀ i ∈ Q.vars, i = 0 ∨ i = 1 ∨ i = 4) →
      MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) Q = 0 → Q = 0 := fun Q hQ h0 ↦
    eq_zero_of_aeval_core_eq_zero_of_injOn (c := 3) (S := {0, 1, 4})
      (fun i hi ↦ by rcases hQ i hi with rfl | rfl | rfl <;> simp)
      ![0, 0, 0, 0, X 0, 0, 0, X 1, 0, 0, X 4]
      (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
      h0
  have hQ11_0 : Q₁₁ = 0 := hinj014 Q₁₁ hQ11_vars hQ11_J4
  have hQs_0 : Q_s = 0 := hinj014 Q_s hQs_vars hQs_J4
  have hQ00_0 : Q₀₀ = 0 := hinj014 Q₀₀ hQ00_vars hQ00_J4
  have hP_fac : P = (X 6 - X 2) * C₁₀ := by rw [hP_Q, hQ00_0, hQs_0, hQ11_0]; ring
  -- Step 6: Decompose `C₁₀` in `X 5, X 4, X 3` and kill coefficients via `C₁₀(J₄) = 0`.
  obtain ⟨B₀, B₁, hB01, h5B0, h5B1, hMA_B0, hMA_B1, hB0_sub, hB1_sub⟩ := multiaffine_decomp_var hMA_C10 5
  obtain ⟨D₀₀, D₀₁, hB0d, h4D00, h4D01, hMA_D00, hMA_D01, hD00_sub, hD01_sub⟩ := multiaffine_decomp_var hMA_B0 4
  obtain ⟨D₁₀, D₁₁, hB1d, h4D10, h4D11, hMA_D10, hMA_D11, hD10_sub, hD11_sub⟩ := multiaffine_decomp_var hMA_B1 4
  obtain ⟨A₀₀₀, A₀₀₁, hD00d, h3A000, h3A001, hMA_000, hMA_001, h000_sub, h001_sub⟩ := multiaffine_decomp_var hMA_D00 3
  obtain ⟨A₀₁₀, A₀₁₁, hD01d, h3A010, h3A011, hMA_010, hMA_011, h010_sub, h011_sub⟩ := multiaffine_decomp_var hMA_D01 3
  obtain ⟨A₁₀₀, A₁₀₁, hD10d, h3A100, h3A101, hMA_100, hMA_101, h100_sub, h101_sub⟩ := multiaffine_decomp_var hMA_D10 3
  obtain ⟨A₁₁₀, A₁₁₁, hD11d, h3A110, h3A111, hMA_110, hMA_111, h110_sub, h111_sub⟩ := multiaffine_decomp_var hMA_D11 3
  have hvars01 : ∀ {F : MvPolynomial (Fin 7) K},
      (2 : Fin 7) ∉ F.vars → (3 : Fin 7) ∉ F.vars → (4 : Fin 7) ∉ F.vars →
      (5 : Fin 7) ∉ F.vars → (6 : Fin 7) ∉ F.vars → ∀ i ∈ F.vars, i = 0 ∨ i = 1 := by
    intro F h2 h3 h4 h5 h6 i hi
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (h2 hi)
    · exact False.elim (h3 hi)
    · exact False.elim (h4 hi)
    · exact False.elim (h5 hi)
    · exact False.elim (h6 hi)
  have hA000_v : ∀ i ∈ A₀₀₀.vars, i = 0 ∨ i = 1 := hvars01
    (fun h ↦ h2C10 (hB0_sub 2 (hD00_sub 2 (h000_sub 2 h)))) h3A000
    (fun h ↦ h4D00 (h000_sub 4 h)) (fun h ↦ h5B0 (hD00_sub 5 (h000_sub 5 h)))
    (fun h ↦ h6C10 (hB0_sub 6 (hD00_sub 6 (h000_sub 6 h))))
  have hA001_v : ∀ i ∈ A₀₀₁.vars, i = 0 ∨ i = 1 := hvars01
    (fun h ↦ h2C10 (hB0_sub 2 (hD00_sub 2 (h001_sub 2 h)))) h3A001
    (fun h ↦ h4D00 (h001_sub 4 h)) (fun h ↦ h5B0 (hD00_sub 5 (h001_sub 5 h)))
    (fun h ↦ h6C10 (hB0_sub 6 (hD00_sub 6 (h001_sub 6 h))))
  have hA010_v : ∀ i ∈ A₀₁₀.vars, i = 0 ∨ i = 1 := hvars01
    (fun h ↦ h2C10 (hB0_sub 2 (hD01_sub 2 (h010_sub 2 h)))) h3A010
    (fun h ↦ h4D01 (h010_sub 4 h)) (fun h ↦ h5B0 (hD01_sub 5 (h010_sub 5 h)))
    (fun h ↦ h6C10 (hB0_sub 6 (hD01_sub 6 (h010_sub 6 h))))
  have hA011_v : ∀ i ∈ A₀₁₁.vars, i = 0 ∨ i = 1 := hvars01
    (fun h ↦ h2C10 (hB0_sub 2 (hD01_sub 2 (h011_sub 2 h)))) h3A011
    (fun h ↦ h4D01 (h011_sub 4 h)) (fun h ↦ h5B0 (hD01_sub 5 (h011_sub 5 h)))
    (fun h ↦ h6C10 (hB0_sub 6 (hD01_sub 6 (h011_sub 6 h))))
  have hA100_v : ∀ i ∈ A₁₀₀.vars, i = 0 ∨ i = 1 := hvars01
    (fun h ↦ h2C10 (hB1_sub 2 (hD10_sub 2 (h100_sub 2 h)))) h3A100
    (fun h ↦ h4D10 (h100_sub 4 h)) (fun h ↦ h5B1 (hD10_sub 5 (h100_sub 5 h)))
    (fun h ↦ h6C10 (hB1_sub 6 (hD10_sub 6 (h100_sub 6 h))))
  have hA101_v : ∀ i ∈ A₁₀₁.vars, i = 0 ∨ i = 1 := hvars01
    (fun h ↦ h2C10 (hB1_sub 2 (hD10_sub 2 (h101_sub 2 h)))) h3A101
    (fun h ↦ h4D10 (h101_sub 4 h)) (fun h ↦ h5B1 (hD10_sub 5 (h101_sub 5 h)))
    (fun h ↦ h6C10 (hB1_sub 6 (hD10_sub 6 (h101_sub 6 h))))
  have hA110_v : ∀ i ∈ A₁₁₀.vars, i = 0 ∨ i = 1 := hvars01
    (fun h ↦ h2C10 (hB1_sub 2 (hD11_sub 2 (h110_sub 2 h)))) h3A110
    (fun h ↦ h4D11 (h110_sub 4 h)) (fun h ↦ h5B1 (hD11_sub 5 (h110_sub 5 h)))
    (fun h ↦ h6C10 (hB1_sub 6 (hD11_sub 6 (h110_sub 6 h))))
  have hA111_v : ∀ i ∈ A₁₁₁.vars, i = 0 ∨ i = 1 := hvars01
    (fun h ↦ h2C10 (hB1_sub 2 (hD11_sub 2 (h111_sub 2 h)))) h3A111
    (fun h ↦ h4D11 (h111_sub 4 h)) (fun h ↦ h5B1 (hD11_sub 5 (h111_sub 5 h)))
    (fun h ↦ h6C10 (hB1_sub 6 (hD11_sub 6 (h111_sub 6 h))))
  have hC10_exp : C₁₀ = A₀₀₀ + X 3 * A₀₀₁ + X 4 * A₀₁₀ + X 5 * A₁₀₀ +
      X 4 * X 3 * A₀₁₁ + X 5 * X 3 * A₁₀₁ + X 5 * X 4 * A₁₁₀ + X 5 * X 4 * X 3 * A₁₁₁ := by
    rw [hB01, hB0d, hB1d, hD00d, hD01d, hD10d, hD11d]; ring
  -- Expand `C₁₀(J₄) = 0` as a cubic in `X 10` with coefficients free of `X 10`!
  let K₀ := A₀₀₀
  let K₁ := A₀₀₁ + A₀₁₀ + A₁₀₀
  let K₂ := A₀₁₁ + A₁₀₁ + A₁₁₀
  let K₃ := A₁₁₁
  have h10_J4 : ∀ F : MvPolynomial (Fin 7) K, (∀ i ∈ F.vars, i = 0 ∨ i = 1) →
      (10 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F).vars := by
    intro F hF hm; rw [aeval_jacLin_core_eq_rename] at hm
    rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) F hm) with ⟨a, ha, ha10⟩
    rcases hF a ha with rfl | rfl <;> exact absurd ha10 (by decide)
  have hK0_v : ∀ i ∈ K₀.vars, i = 0 ∨ i = 1 := hA000_v
  have hK1_v : ∀ i ∈ K₁.vars, i = 0 ∨ i = 1 := fun i hi ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h12) with h1 | h2
      · exact hA001_v i h1
      · exact hA010_v i h2
    · exact hA100_v i h3
  have hK2_v : ∀ i ∈ K₂.vars, i = 0 ∨ i = 1 := fun i hi ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h12) with h1 | h2
      · exact hA011_v i h1
      · exact hA101_v i h2
    · exact hA110_v i h3
  have hK3_v : ∀ i ∈ K₃.vars, i = 0 ∨ i = 1 := hA111_v
  have hcubic : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) K₀ +
      X 10 * MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) K₁ +
      X 10 ^ 2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) K₂ +
      X 10 ^ 3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) K₃ = 0 := by
    rw [hC10_exp] at hC10_J4
    simp only [K₀, K₁, K₂, K₃, map_add, map_mul, aeval_X, jacLin_core_eq_X,
      show coreRen 3 3 = 10 from rfl, show coreRen 3 4 = 10 from rfl,
      show coreRen 3 5 = 10 from rfl] at hC10_J4 ⊢
    linear_combination hC10_J4
  have hpd10_1 := congrArg (pderiv (10 : Fin 11)) hcubic
  rw [map_add, map_add, map_add, map_zero, pderiv_eq_zero_of_notMem_vars (h10_J4 K₀ hK0_v), zero_add,
    Derivation.leibniz, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars (h10_J4 K₁ hK1_v),
    Derivation.leibniz, pderiv_pow, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars (h10_J4 K₂ hK2_v),
    Derivation.leibniz, pderiv_pow, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars (h10_J4 K₃ hK3_v),
    show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl] at hpd10_1
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, pow_one, Nat.cast_ofNat] at hpd10_1
  have hpd10_2 := congrArg (pderiv (10 : Fin 11)) hpd10_1
  rw [map_add, map_add, map_zero, pderiv_eq_zero_of_notMem_vars (h10_J4 K₁ hK1_v), zero_add,
    Derivation.leibniz, Derivation.leibniz, pderiv_two_eq_zero 10, pderiv_X, Pi.single_eq_same,
    pderiv_eq_zero_of_notMem_vars (h10_J4 K₂ hK2_v),
    Derivation.leibniz, Derivation.leibniz,
    show pderiv (10 : Fin 11) (3 : MvPolynomial (Fin 11) K) = 0 from by
      rw [show (3 : MvPolynomial (Fin 11) K) = C 3 from (map_ofNat (C : K →+* MvPolynomial (Fin 11) K) 3).symm, pderiv_C],
    pderiv_pow, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars (h10_J4 K₃ hK3_v),
    show (2 : ℕ) - 1 = 1 from rfl] at hpd10_2
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, pow_one, Nat.cast_ofNat] at hpd10_2
  have hpd10_3 := congrArg (pderiv (10 : Fin 11)) hpd10_2
  rw [map_add, map_zero,
    Derivation.leibniz, pderiv_two_eq_zero 10, pderiv_eq_zero_of_notMem_vars (h10_J4 K₂ hK2_v),
    Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
    show pderiv (10 : Fin 11) (3 : MvPolynomial (Fin 11) K) = 0 from by
      rw [show (3 : MvPolynomial (Fin 11) K) = C 3 from (map_ofNat (C : K →+* MvPolynomial (Fin 11) K) 3).symm, pderiv_C],
    pderiv_two_eq_zero 10, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars (h10_J4 K₃ hK3_v)] at hpd10_3
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at hpd10_3
  have hsix_ne : (6 : MvPolynomial (Fin 11) K) ≠ 0 := by
    intro h0; have := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff 0) h0; simp at this
  have hK3_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) K₃ = 0 :=
    (mul_eq_zero.mp (by linear_combination hpd10_3 : (6 : MvPolynomial (Fin 11) K) *
      MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) K₃ = 0)).resolve_left hsix_ne
  rw [hK3_J4, zero_mul, add_zero] at hpd10_2
  have hK2_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) K₂ = 0 :=
    (mul_eq_zero.mp (by linear_combination hpd10_2 : (2 : MvPolynomial (Fin 11) K) *
      MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) K₂ = 0)).resolve_left two_mv_ne_zero
  rw [hK3_J4, hK2_J4, zero_mul, zero_mul, add_zero, add_zero] at hpd10_1
  have hK1_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) K₁ = 0 := hpd10_1
  rw [hK3_J4, hK2_J4, hK1_J4, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hcubic
  have hK0_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) K₀ = 0 := hcubic
  have hK3_0 : A₁₁₁ = 0 := hinj014 K₃ (fun i hi ↦ by rcases hK3_v i hi with h | h <;> simp [h]) hK3_J4
  have hK2_0 : A₀₁₁ + A₁₀₁ + A₁₁₀ = 0 := hinj014 K₂ (fun i hi ↦ by rcases hK2_v i hi with h | h <;> simp [h]) hK2_J4
  have hK1_0 : A₀₀₁ + A₀₁₀ + A₁₀₀ = 0 := hinj014 K₁ (fun i hi ↦ by rcases hK1_v i hi with h | h <;> simp [h]) hK1_J4
  have hK0_0 : A₀₀₀ = 0 := hinj014 K₀ (fun i hi ↦ by rcases hK0_v i hi with h | h <;> simp [h]) hK0_J4
  refine ⟨A₁₀₀ + X 4 * A₁₁₀, A₀₁₀, -A₁₀₁, ?_, ?_, hMA_010, ?_, ?_, hA010_v, ?_⟩
  · have hA011_eq : A₀₁₁ = -(A₁₀₁ + A₁₁₀) := by linear_combination hK2_0
    have hA001_eq : A₀₀₁ = -(A₀₁₀ + A₁₀₀) := by linear_combination hK1_0
    rw [hP_fac, hC10_exp, hK0_0, hK3_0, hA011_eq, hA001_eq]; ring
  · intro i
    refine le_trans (MvPolynomial.degreeOf_add_le i _ _) (max_le (hMA_100 i) ?_)
    by_cases hi4 : i = 4
    · subst hi4
      have h0 : A₁₁₀.degreeOf 4 = 0 := Nat.le_zero.mp (MvPolynomial.degreeOf_le_iff.mpr fun d hd ↦ by
        by_contra hnz
        rcases hA110_v 4 ((MvPolynomial.mem_vars_iff_mem_support 4).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr (by omega)⟩) with h | h <;>
          exact absurd h (by decide))
      exact le_trans (MvPolynomial.degreeOf_mul_le 4 _ _) (by rw [MvPolynomial.degreeOf_X, h0]; simp)
    · exact le_trans (MvPolynomial.degreeOf_mul_le i _ _) (by rw [MvPolynomial.degreeOf_X, ite_eq_right hi4, zero_add]; exact hMA_110 i)
  · intro i; rw [MvPolynomial.degreeOf_neg]; exact hMA_101 i
  · intro i hi
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with h1 | h2
    · rcases hA100_v i h1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hX | hA
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX; exact Or.inr (Or.inr hX)
      · rcases hA110_v i hA with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
  · intro i hi; rw [MvPolynomial.vars_neg] at hi; exact hA101_v i hi

/-- **Branch 4, Subcase 4A:** `P = (X 6 - X 2) * (X 5 - X 3) * S` (`S ≠ 0`, `S.vars ⊆ {0, 1, 4}`)
kills `(H 4 5, H 4 6, H 5 6)` via Face 4 Order `r+2` (⇒ `H_{*,6} = 0`), Face 2 Order `r+1`
(⇒ `ell₂ = 0`, `P₁(J₂) = 0`, `(∂₄ P₁)(J₃) = 0`), Face 3 Order `r+2` (⇒ `1 ∉ S.vars`),
and Face 2 vs Face 3 Order `r+2` subtraction (⇒ `H 4 5 = 0`). -/
theorem core_ebad4_subcase4A_kills_hess [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i) (hH55 : H 5 5 = 0)
    {S P_1 P_2 : MvPolynomial (Fin 7) K}
    (hMA_S : IsMultiaffine S) (hMA_1 : IsMultiaffine P_1)
    (hS_ne : S ≠ 0) (hS_vars : ∀ i ∈ S.vars, i = 0 ∨ i = 1 ∨ i = 4)
    {L2 q2 q3 q4 : MvPolynomial (Fin 11) K}
    (hO2_1 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_1 =
      L2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 5 - X 3) * S))
    (hO2_2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_2 +
      (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 4 P_1) * lowerQuad H 0 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 5 P_1) * lowerQuad H 2 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 6 P_1) * lowerQuad H 3) +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) S * lowerQuad H 2 * lowerQuad H 3 =
      q2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 5 - X 3) * S))
    (hO3_2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_2 +
      (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 4 P_1) * lowerQuad H 0 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_1) * lowerQuad H 1 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 6 P_1) * lowerQuad H 3) +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) S * lowerQuad H 1 * lowerQuad H 3 =
      q3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 5 - X 3) * S))
    (hO4_2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_2 +
      (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 4 P_1) * lowerQuad H 0 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_1) * lowerQuad H 1 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_1) * lowerQuad H 2) +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) S * lowerQuad H 1 * lowerQuad H 2 =
      q4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 5 - X 3) * S)) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have hPJ1 : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 5 - X 3) * S) =
      (X 8 - X 6) * (X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) S := by
    simp only [map_mul, map_sub, aeval_X, jacLin_core_eq_X,
      show coreRen 0 6 = 8 from rfl, show coreRen 0 2 = 6 from rfl,
      show coreRen 0 5 = 9 from rfl, show coreRen 0 3 = 7 from rfl]
  rw [hPJ1] at hO2_1 hO2_2 hO3_2 hO4_2
  -- Step 1 (`H 4 6 = 0 ∧ H 5 6 = 0`): specialize `hO4_2` by `8 ↦ 6` (kills RHS, fixes `J₄, L₂, L₃`), then `pderiv 6 (pderiv 5 _)`.
  have hH6_all : ∀ b : Fin 7, H 6 b = 0 := by
    have hr := congrArg (MvPolynomial.rename (subVarFn 8 6)) hO4_2
    have hR0 : MvPolynomial.rename (subVarFn 8 6)
        (q4 * ((X 8 - X 6) * (X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) S)) = 0 := by
      simp [map_mul, map_sub, MvPolynomial.rename_X, subVarFn]
    rw [hR0, map_add, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul,
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 P_2 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (pderiv 4 P_1) 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (pderiv 5 P_1) 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (pderiv 6 P_1) 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 S 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 1 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 2 8 (by decide))] at hr
    have h5_Q0 : (5 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 8 6) (lowerQuad H 0)).vars :=
      notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 0 5 (by decide))
    have hd5 := congrArg (pderiv (5 : Fin 11)) hr
    rw [map_add, map_add, map_add, map_add, map_zero,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 P_2 5 (by decide)), zero_add,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 4 P_1) 5 (by decide)),
      pderiv_eq_zero_of_notMem_vars h5_Q0,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 5 P_1) 5 (by decide)),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 1 5 (by decide)),
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 6 P_1) 5 (by decide)),
      Derivation.leibniz, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 S 5 (by decide)),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 1 5 (by decide))] at hd5
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd5
    have hd65 := congrArg (pderiv (6 : Fin 11)) hd5
    have h6_pd5Q2 : (6 : Fin 11) ∉ (pderiv (5 : Fin 11) (lowerQuad H 2)).vars := fun hm ↦
      notMem_vars_lowerQuad_of_none H 2 6 (by decide) (vars_pderiv_subset _ _ hm)
    rw [map_add, map_zero, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 6 P_1) 6 (by decide)),
      pderiv_eq_zero_of_notMem_vars h6_pd5Q2,
      Derivation.leibniz, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 S 6 (by decide)),
      pderiv_eq_zero_of_notMem_vars h6_pd5Q2] at hd65
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd65
    have hSJ4_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) S ≠ 0 := fun h0 ↦ hS_ne
      (eq_zero_of_aeval_core_eq_zero_of_injOn (c := 3) (S := {0, 1, 4})
        (fun i hi ↦ by rcases hS_vars i hi with rfl | rfl | rfl <;> simp)
        ![0, 0, 0, 0, X 0, 0, 0, X 1, 0, 0, X 4]
        (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
        h0)
    have hprod0 : pderiv (6 : Fin 11) (lowerQuad H 1) * pderiv (5 : Fin 11) (lowerQuad H 2) = 0 :=
      (mul_eq_zero.mp (by linear_combination hd65 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) S *
        (pderiv (6 : Fin 11) (lowerQuad H 1) * pderiv (5 : Fin 11) (lowerQuad H 2)) = 0)).resolve_left hSJ4_ne
    rcases mul_eq_zero.mp hprod0 with hQ1 | hQ2
    · rw [show (6 : Fin 11) = lowVarIdx 1 6 from rfl, pderiv_lowerQuad_slot H hSym 1 6] at hQ1
      exact eq_zero_of_sum_lowVarIdx_eq_zero hQ1
    · rw [show (5 : Fin 11) = lowVarIdx 2 6 from rfl, pderiv_lowerQuad_slot H hSym 2 6] at hQ2
      exact eq_zero_of_sum_lowVarIdx_eq_zero hQ2
  have hH46 : H 4 6 = 0 := by rw [hSym]; exact hH6_all 4
  have hH56 : H 5 6 = 0 := by rw [hSym]; exact hH6_all 5
  -- Step 2 (`P_1(J₂) = 0` ⇒ `(∂₄ P_1)(J₂) = 0` ⇒ `(∂₄ P_1)(J₃) = 0`): from `hO2_1` since `7 ∉ J₂` while `7 ∈ P(J₁)`.
  have hSJ1_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) S ≠ 0 :=
    mt (aeval_core0_eq_zero_iff S).mp hS_ne
  have h7_SJ1 : (7 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) S).vars := by
    intro hm; rcases hS_vars 3 ((mem_vars_aeval_core0_iff S 3).mp hm) with h | h | h <;> exact absurd h (by decide)
  have h7_PJ1 : (7 : Fin 11) ∈ ((X 8 - X 6) * (X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) S).vars := by
    apply mem_vars_of_pderiv_ne_zero
    rw [Derivation.leibniz, pderiv_eq_zero_of_notMem_vars h7_SJ1, Derivation.leibniz,
      show pderiv (7 : Fin 11) (X 8 - X 6 : MvPolynomial (Fin 11) K) = 0 from by simp [pderiv_X],
      show pderiv (7 : Fin 11) (X 9 - X 7 : MvPolynomial (Fin 11) K) = -1 from by simp [pderiv_X]]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_neg, mul_one, neg_ne_zero]
    refine mul_ne_zero hSJ1_ne ?_
    intro h0; have := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 8 1)) h0
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  have hL2_0 : L2 = 0 :=
    eq_zero_of_mul_eq_notMem_vars hO2_1.symm (notMem_vars_aeval_core 1 P_1 7 (by decide)) h7_PJ1
  rw [hL2_0, zero_mul] at hO2_1
  have hd4P1_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 4 P_1) = 0 :=
    (core_ann_imJ2_pderiv4_eq_zero hO2_1).1
  have hd4P1_J3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 4 P_1) = 0 :=
    (core_ann_imJ2_pderiv4_eq_zero hO2_1).2.1
  rw [hd4P1_J2, zero_mul, zero_add] at hO2_2
  rw [hd4P1_J3, zero_mul, zero_add] at hO3_2
  -- Step 3 (`H 4 5 = 0`): assume `H 4 5 ≠ 0` and derive contradiction from Face 3 & Face 2 Order `r+2`!
  have hH45 : H 4 5 = 0 := by
    by_contra hH45_ne
    -- Face 3 Order `r+2`: `9 ↦ 7` kills RHS and fixes ALL of LHS (`9 ∉ J₃, L₂, L₄`), then `pderiv 7`!
    have hr3 := congrArg (MvPolynomial.rename (subVarFn 9 7)) hO3_2
    have hR3_0 : MvPolynomial.rename (subVarFn 9 7)
        (q3 * ((X 8 - X 6) * (X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) S)) = 0 := by
      simp [map_mul, map_sub, MvPolynomial.rename_X, subVarFn]
    rw [hR3_0, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 2 P_2 9 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 2 (pderiv 5 P_1) 9 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 2 (pderiv 6 P_1) 9 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 2 S 9 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 1 9 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 3 9 (by decide))] at hr3
    have hd7_3 := congrArg (pderiv (7 : Fin 11)) hr3
    rw [map_add, map_add, map_add, map_zero,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 2 P_2 7 (by decide)), zero_add,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 2 (pderiv 5 P_1) 7 (by decide)),
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 2 (pderiv 6 P_1) 7 (by decide)),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 3 7 (by decide)),
      Derivation.leibniz, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 2 S 7 (by decide)),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 3 7 (by decide))] at hd7_3
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd7_3
    have hpd7_Q1_ne : pderiv (7 : Fin 11) (lowerQuad H 1) ≠ 0 := by
      intro h0
      rw [show (7 : Fin 11) = lowVarIdx 1 5 from rfl, pderiv_lowerQuad_slot H hSym 1 5] at h0
      exact hH45_ne (by rw [hSym]; exact eq_zero_of_sum_lowVarIdx_eq_zero h0 4)
    have hEq3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_1) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) S * lowerQuad H 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination hd7_3 :
        (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_1) +
          MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) S * lowerQuad H 3) *
        pderiv (7 : Fin 11) (lowerQuad H 1) = 0)).resolve_right hpd7_Q1_ne
    -- Prove `1 ∉ S.vars` by taking `pderiv 6 (pderiv 6 hEq3)`!
    have h1S : (1 : Fin 7) ∉ S.vars := by
      have hMA_d5P1 : IsMultiaffine (pderiv 5 P_1) := fun i ↦
        le_trans (degreeOf_pderiv_le_self 5 i P_1) (hMA_1 i)
      have h66_d5P1 : pderiv (6 : Fin 11) (pderiv (6 : Fin 11)
          (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_1))) = 0 :=
        pderiv_sq_eq_zero_of_degreeOf_le_one (degreeOf_aeval_core_le_one hMA_d5P1 6 1
          (fun i hi ↦ by fin_cases i <;> simp [coreRen] at hi ⊢))
      have h66_S : pderiv (6 : Fin 11) (pderiv (6 : Fin 11)
          (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) S)) = 0 :=
        pderiv_sq_eq_zero_of_degreeOf_le_one (degreeOf_aeval_core_le_one hMA_S 6 1
          (fun i hi ↦ by fin_cases i <;> simp [coreRen] at hi ⊢))
      have h66_Q3 : pderiv (6 : Fin 11) (pderiv (6 : Fin 11) (lowerQuad H 3)) = 0 :=
        pderiv_lowerQuad_sq_eq_zero H hSym 3 5 hH55
      have hd66 := congrArg (fun f ↦ pderiv (6 : Fin 11) (pderiv (6 : Fin 11) f)) hEq3
      rw [map_add, map_add, map_zero, map_zero, h66_d5P1, zero_add,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.leibniz, Derivation.leibniz,
        h66_S, h66_Q3] at hd66
      simp only [smul_eq_mul, mul_zero, zero_add] at hd66
      have hpd6_Q3_ne : pderiv (6 : Fin 11) (lowerQuad H 3) ≠ 0 := by
        intro h0
        rw [show (6 : Fin 11) = lowVarIdx 3 5 from rfl, pderiv_lowerQuad_slot H hSym 3 5] at h0
        exact hH45_ne (by rw [hSym]; exact eq_zero_of_sum_lowVarIdx_eq_zero h0 4)
      have hpd6_S : pderiv (6 : Fin 11) (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) S) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hd66 :
          (2 : MvPolynomial (Fin 11) K) * pderiv (6 : Fin 11) (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) S) *
            pderiv (6 : Fin 11) (lowerQuad H 3) = 0)).resolve_right hpd6_Q3_ne)).resolve_left two_mv_ne_zero
      rw [pderiv_aeval_core_unique 2 6 1 (by decide) S] at hpd6_S
      have h1_d1S : (1 : Fin 7) ∉ (pderiv 1 S).vars := by
        intro h1m
        have h0 := pderiv_sq_eq_zero_of_degreeOf_le_one (hMA_S 1)
        exact pderiv_ne_zero_of_mem_vars h1m h0
      have hd1S_0 : pderiv 1 S = 0 := eq_zero_of_aeval_core_eq_zero_of_injOn (c := 2) (S := {0, 4})
        (fun i hi ↦ by
          have hiS := vars_pderiv_subset 1 S hi
          rcases hS_vars i hiS with rfl | rfl | rfl
          · simp
          · exact False.elim (h1_d1S hi)
          · simp)
        ![0, 0, 0, X 0, 0, 0, 0, 0, 0, 0, X 4]
        (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> rfl)
        hpd6_S
      exact fun h1 ↦ pderiv_ne_zero_of_mem_vars h1 hd1S_0
    -- Face 2 Order `r+2`: `6 ↦ 8` kills RHS and fixes `J₂, L₃`, then `pderiv 7` (`7 ∉ J₂, rename(L₄)`)!
    have hr2 := congrArg (MvPolynomial.rename (subVarFn 6 8)) hO2_2
    have hR2_0 : MvPolynomial.rename (subVarFn 6 8)
        (q2 * ((X 8 - X 6) * (X 9 - X 7) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) S)) = 0 := by
      simp [map_mul, map_sub, MvPolynomial.rename_X, subVarFn]
    rw [hR2_0, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 1 P_2 6 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 1 (pderiv 5 P_1) 6 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 1 (pderiv 6 P_1) 6 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 1 S 6 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 2 6 (by decide))] at hr2
    have h7_renQ3 : (7 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 6 8) (lowerQuad H 3)).vars :=
      notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 3 7 (by decide))
    have hd7_2 := congrArg (pderiv (7 : Fin 11)) hr2
    rw [map_add, map_add, map_add, map_zero,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 1 P_2 7 (by decide)), zero_add,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 1 (pderiv 5 P_1) 7 (by decide)),
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 1 (pderiv 6 P_1) 7 (by decide)),
      pderiv_eq_zero_of_notMem_vars h7_renQ3,
      Derivation.leibniz, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 1 S 7 (by decide)),
      pderiv_eq_zero_of_notMem_vars h7_renQ3] at hd7_2
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd7_2
    have hpd7_Q2_ne : pderiv (7 : Fin 11) (lowerQuad H 2) ≠ 0 := by
      intro h0
      rw [show (7 : Fin 11) = lowVarIdx 2 5 from rfl, pderiv_lowerQuad_slot H hSym 2 5] at h0
      exact hH45_ne (by rw [hSym]; exact eq_zero_of_sum_lowVarIdx_eq_zero h0 4)
    have hEq2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 5 P_1) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) S *
          MvPolynomial.rename (subVarFn 6 8) (lowerQuad H 3) = 0 :=
      (mul_eq_zero.mp (by linear_combination hd7_2 :
        (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 5 P_1) +
          MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) S *
            MvPolynomial.rename (subVarFn 6 8) (lowerQuad H 3)) *
        pderiv (7 : Fin 11) (lowerQuad H 2) = 0)).resolve_right hpd7_Q2_ne
    -- Specialize `hEq3` by `τ₃` and `hEq2` by `τ₂` so `J₃` and `J₂` coincide!
    let τ₃ : Fin 11 → MvPolynomial (Fin 11) K := fun j ↦
      match j with | 3 => X 3 | 8 => X 8 | 10 => X 10 | _ => 0
    let τ₂ : Fin 11 → MvPolynomial (Fin 11) K := fun j ↦
      match j with | 2 => X 3 | 8 => X 8 | 9 => X 10 | 10 => X 10 | _ => 0
    have hmatch : ∀ F : MvPolynomial (Fin 7) K,
        MvPolynomial.aeval τ₂ (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) F) =
        MvPolynomial.aeval τ₃ (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) F) := fun F ↦ by
      rw [aeval_jacLin_core_eq_rename, aeval_jacLin_core_eq_rename,
        MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
      refine aeval_eq_of_eq_on_vars fun i _ ↦ ?_
      fin_cases i <;> rfl
    have ht3 := congrArg (MvPolynomial.aeval τ₃) hEq3
    have ht2 := congrArg (MvPolynomial.aeval τ₂) hEq2
    rw [map_add, map_mul, map_zero] at ht3 ht2
    rw [hmatch (pderiv 5 P_1), hmatch S] at ht2
    have hdiff : MvPolynomial.aeval τ₃ (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) S) *
        (MvPolynomial.aeval τ₂ (MvPolynomial.rename (subVarFn 6 8) (lowerQuad H 3)) -
         MvPolynomial.aeval τ₃ (lowerQuad H 3)) = 0 := by
      linear_combination ht2 - ht3
    have hS_t3_ne : MvPolynomial.aeval τ₃ (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) S) ≠ 0 := by
      have hfix : MvPolynomial.aeval τ₃ (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) S) =
          MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) S := by
        rw [aeval_jacLin_core_eq_rename, MvPolynomial.aeval_rename,
          ← MvPolynomial.aeval_X_left_apply (MvPolynomial.rename (coreRen 2) S), MvPolynomial.aeval_rename]
        refine aeval_eq_of_eq_on_vars fun i hi ↦ ?_
        rcases hS_vars i hi with rfl | rfl | rfl
        · rfl
        · exact False.elim (h1S hi)
        · rfl
      rw [hfix]
      exact fun h0 ↦ hS_ne (eq_zero_of_aeval_core_eq_zero_of_injOn (c := 2) (S := {0, 4})
        (fun i hi ↦ by rcases hS_vars i hi with rfl | rfl | rfl <;> [simp; exact False.elim (h1S hi); simp])
        ![0, 0, 0, X 0, 0, 0, 0, 0, 0, 0, X 4]
        (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> rfl)
        h0)
    have hQdiff : MvPolynomial.aeval τ₂ (MvPolynomial.rename (subVarFn 6 8) (lowerQuad H 3)) -
        MvPolynomial.aeval τ₃ (lowerQuad H 3) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hS_t3_ne
    -- Extract the `X 8 ^ 2` coefficient of `hQdiff`!
    classical
    have hcoeff88 : ∀ (f : Fin 11 → MvPolynomial (Fin 11) K),
        (∀ a : Fin 7, f (lowVarIdx 3 a) = 0 ∨ f (lowVarIdx 3 a) = X 3 ∨ f (lowVarIdx 3 a) = X 8) →
        (MvPolynomial.aeval f (lowerQuad H 3)).coeff (Finsupp.single 8 2) =
          ∑ a : Fin 7, ∑ b : Fin 7,
            (if a < b then (if f (lowVarIdx 3 a) = X 8 ∧ f (lowVarIdx 3 b) = X 8 then H a b else 0)
             else if a = b then (if f (lowVarIdx 3 a) = X 8 then H a a / 2 else 0)
             else 0) := by
      intro f hf
      dsimp only [lowerQuad]; rw [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hX38 : ((X 3 : MvPolynomial (Fin 11) K) * X 8).coeff (Finsupp.single 8 2) = 0 := by
        rw [MvPolynomial.coeff_X_mul']; simp
      have hX83 : ((X 8 : MvPolynomial (Fin 11) K) * X 3).coeff (Finsupp.single 8 2) = 0 := by
        rw [mul_comm]; exact hX38
      have hX33 : ((X 3 : MvPolynomial (Fin 11) K) * X 3).coeff (Finsupp.single 8 2) = 0 := by
        rw [MvPolynomial.coeff_X_mul']; simp
      have hX88 : ((X 8 : MvPolynomial (Fin 11) K) * X 8).coeff (Finsupp.single 8 2) = 1 := by
        rw [show (X 8 : MvPolynomial (Fin 11) K) * X 8 = MvPolynomial.monomial (Finsupp.single 8 2) 1 from by
          rw [MvPolynomial.monomial_eq]; simp [sq]]
        simp [MvPolynomial.coeff_monomial]
      have hX3_ne_X8 : (X 3 : MvPolynomial (Fin 11) K) ≠ X 8 := fun h ↦ by
        have := congrArg (fun p : MvPolynomial (Fin 11) K ↦ p.coeff (Finsupp.single 3 1)) h
        simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
      have h0_ne_X8 : (0 : MvPolynomial (Fin 11) K) ≠ X 8 := (MvPolynomial.X_ne_zero 8).symm
      by_cases hab : a < b
      · simp only [hab, ite_true, map_mul, aeval_C, algebraMap_eq, aeval_X, mul_assoc, MvPolynomial.coeff_C_mul]
        rcases hf a with ha | ha | ha <;> rcases hf b with hb | hb | hb <;>
          simp [ha, hb, hX38, hX83, hX33, hX88, hX3_ne_X8, h0_ne_X8]
      · by_cases haeq : a = b
        · subst haeq
          simp only [lt_irrefl, ite_false, ite_true, map_mul, aeval_C, algebraMap_eq, aeval_X,
            MvPolynomial.coeff_C_mul, sq]
          rcases hf a with ha | ha | ha <;>
            simp [ha, hX33, hX88, hX3_ne_X8, h0_ne_X8]
        · simp [hab, haeq]
    have hc := congrArg (fun p : MvPolynomial (Fin 11) K ↦ p.coeff (Finsupp.single 8 2)) hQdiff
    rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.aeval_rename] at hc
    rw [hcoeff88 (τ₂ ∘ subVarFn 6 8) (fun a ↦ by fin_cases a <;> simp [lowVarIdx, subVarFn, τ₂]),
      hcoeff88 τ₃ (fun a ↦ by fin_cases a <;> simp [lowVarIdx, τ₃])] at hc
    have hX3_ne_X8 : (X 3 : MvPolynomial (Fin 11) K) ≠ X 8 := fun h ↦ by
      have := congrArg (fun p : MvPolynomial (Fin 11) K ↦ p.coeff (Finsupp.single 3 1)) h
      simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
    have h0_ne_X8 : (0 : MvPolynomial (Fin 11) K) ≠ X 8 := (MvPolynomial.X_ne_zero 8).symm
    have hsum_t2 : (∑ a : Fin 7, ∑ b : Fin 7,
        (if a < b then (if (τ₂ ∘ subVarFn 6 8) (lowVarIdx 3 a) = X 8 ∧ (τ₂ ∘ subVarFn 6 8) (lowVarIdx 3 b) = X 8 then H a b else 0)
         else if a = b then (if (τ₂ ∘ subVarFn 6 8) (lowVarIdx 3 a) = X 8 then H a a / 2 else 0)
         else 0)) = H 4 4 / 2 + H 4 5 + H 5 5 / 2 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Function.comp_apply, lowVarIdx, subVarFn, τ₂]
      simp [h0_ne_X8, hX3_ne_X8]
    have hsum_t3 : (∑ a : Fin 7, ∑ b : Fin 7,
        (if a < b then (if τ₃ (lowVarIdx 3 a) = X 8 ∧ τ₃ (lowVarIdx 3 b) = X 8 then H a b else 0)
         else if a = b then (if τ₃ (lowVarIdx 3 a) = X 8 then H a a / 2 else 0)
         else 0)) = H 4 4 / 2 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, lowVarIdx, τ₃]
      simp [h0_ne_X8, hX3_ne_X8]
    rw [hsum_t2, hsum_t3, hH55, zero_div] at hc
    exact hH45_ne (by linear_combination hc)
  exact ⟨hH45, hH46, hH56⟩

/-- **Branch 4, Subcase 4B:** `P = (X 6 - X 2) * ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U)`
with `(T, U) ≠ (0, 0)` and `3 ∈ P.vars` kills `(H 4 5, H 4 6, H 5 6)` via Face 2 Order `r+1`
(⇒ `ell₂ = 0` and rows `0, 1, 3, 5` of `H` vanish) + Face 4 Order `r+2` (⇒ `H 4 6 = 0`). -/
theorem core_ebad4_subcase4B_kills_hess [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i) (hH66 : H 6 6 = 0)
    {S T U P_1 P_2 : MvPolynomial (Fin 7) K}
    (hS_vars : ∀ i ∈ S.vars, i = 0 ∨ i = 1 ∨ i = 4)
    (hT_vars : ∀ i ∈ T.vars, i = 0 ∨ i = 1)
    (hU_vars : ∀ i ∈ U.vars, i = 0 ∨ i = 1)
    (hTU : T ≠ 0 ∨ U ≠ 0)
    (h3P : (3 : Fin 7) ∈ ((X 6 - X 2) * ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U)).vars)
    {L2 q4 : MvPolynomial (Fin 11) K}
    (hO2_1 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_1 +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 1))
        ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U) * lowerQuad H 3 =
      L2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0))
        ((X 6 - X 2) * ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U)))
    (hO4_2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_2 +
      (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 4 P_1) * lowerQuad H 0 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_1) * lowerQuad H 1 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_1) * lowerQuad H 2) +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (T + X 3 * U) * lowerQuad H 0 * lowerQuad H 2 +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (S - X 3 * U) * lowerQuad H 1 * lowerQuad H 2 =
      q4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0))
        ((X 6 - X 2) * ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U))) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  -- Step 1 (`ell₂ = 0` ⇒ rows `0, 1, 3, 5` of `H` vanish, including `H 4 5 = H 5 6 = 0`):
  have h7_LHS : (7 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_1 +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 1))
        ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U) * lowerQuad H 3).vars := by
    intro hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with hA | hB
    · exact notMem_vars_aeval_core 1 P_1 7 (by decide) hA
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hB) with hB1 | hB2
      · exact notMem_vars_aeval_core 1 _ 7 (by decide) hB1
      · exact notMem_vars_lowerQuad_of_none H 3 7 (by decide) hB2
  have hL2_0 : L2 = 0 :=
    eq_zero_of_mul_eq_notMem_vars hO2_1.symm h7_LHS ((mem_vars_aeval_core0_iff _ 3).mpr h3P)
  rw [hL2_0, zero_mul] at hO2_1
  -- Show `(pderiv 6 P)(J₂) = (X 10 - X 9) * (T(J₂) + X 9 * U(J₂)) ≠ 0`!
  have hd6_J2_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 1))
      ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U) ≠ 0 := by
    have heq : MvPolynomial.aeval (jacLin (coreJac (K := K) 1))
        ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U) =
        (X 10 - X 9) * (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) T +
          X 9 * MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) U) := by
      simp only [map_add, map_mul, map_sub, aeval_X, jacLin_core_eq_X,
        show coreRen 1 3 = 9 from rfl, show coreRen 1 4 = 10 from rfl,
        show coreRen 1 5 = 9 from rfl]; ring
    rw [heq]
    refine mul_ne_zero ?_ ?_
    · intro h0; have := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 10 1)) h0
      simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
    · have h9_TU : ∀ F : MvPolynomial (Fin 7) K, (∀ i ∈ F.vars, i = 0 ∨ i = 1) →
          (9 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) F).vars := by
        intro F hF hm; rw [aeval_jacLin_core_eq_rename] at hm
        rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 1) F hm) with ⟨a, ha, ha9⟩
        rcases hF a ha with rfl | rfl <;> exact absurd ha9 (by decide)
      have hinj01 : ∀ F : MvPolynomial (Fin 7) K, (∀ i ∈ F.vars, i = 0 ∨ i = 1) →
          MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) F = 0 → F = 0 := fun F hF h0 ↦
        eq_zero_of_aeval_core_eq_zero_of_injOn (c := 1) (S := {0, 1})
          (fun i hi ↦ by rcases hF i hi with rfl | rfl <;> simp)
          ![0, 0, X 0, 0, 0, X 1, 0, 0, 0, 0, 0]
          (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> rfl)
          h0
      intro h0
      have hd9 := congrArg (pderiv (9 : Fin 11)) h0
      rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars (h9_TU T hT_vars), zero_add,
        Derivation.leibniz, pderiv_X, Pi.single_eq_same,
        pderiv_eq_zero_of_notMem_vars (h9_TU U hU_vars)] at hd9
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hd9
      have hU0 : U = 0 := hinj01 U hU_vars hd9
      rw [hd9, mul_zero, add_zero] at h0
      have hT0 : T = 0 := hinj01 T hT_vars h0
      rcases hTU with ht | hu
      · exact ht hT0
      · exact hu hU0
  -- Kill rows `0, 1, 3, 5` of `H` via `pderiv j hO2_1` for `j = 0, 1, 3, 6`!
  have hkill_row : ∀ s : Fin 7, (∀ i : Fin 7, coreRen 1 i ≠ lowVarIdx 3 s) → ∀ b : Fin 7, H s b = 0 := by
    intro s hs
    have hdj := congrArg (pderiv (lowVarIdx 3 s)) hO2_1
    rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 1 P_1 _ hs), zero_add,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 1 _ _ hs),
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hdj
    have hpdQ3 : pderiv (lowVarIdx 3 s) (lowerQuad H 3) = 0 := (mul_eq_zero.mp hdj).resolve_left hd6_J2_ne
    rw [pderiv_lowerQuad_slot H hSym 3 s] at hpdQ3
    exact eq_zero_of_sum_lowVarIdx_eq_zero hpdQ3
  have hH0 : ∀ b, H 0 b = 0 := hkill_row 0 (by decide)
  have hH1 : ∀ b, H 1 b = 0 := hkill_row 1 (by decide)
  have hH3 : ∀ b, H 3 b = 0 := hkill_row 3 (by decide)
  have hH5 : ∀ b, H 5 b = 0 := hkill_row 5 (by decide)
  have hH45 : H 4 5 = 0 := by rw [hSym]; exact hH5 4
  have hH56 : H 5 6 = 0 := hH5 6
  -- Simplify `pderiv 8 Q₀`, `pderiv 6 Q₁`, `pderiv 5 Q₂`!
  have hpd8_Q0 : pderiv (8 : Fin 11) (lowerQuad H 0) = C (H 2 6) * X 3 + C (H 4 6) * X 10 := by
    rw [show (8 : Fin 11) = lowVarIdx 0 6 from rfl, pderiv_lowerQuad_slot H hSym 0 6]
    simp [Fin.sum_univ_succ, lowVarIdx, hSym 6 0, hH0 6, hSym 6 1, hH1 6, hSym 6 3, hH3 6,
      hSym 6 5, hH5 6, hH66, hSym 6 2, hSym 6 4]
  have hpd6_Q1 : pderiv (6 : Fin 11) (lowerQuad H 1) = C (H 2 6) * X 3 + C (H 4 6) * X 10 := by
    rw [show (6 : Fin 11) = lowVarIdx 1 6 from rfl, pderiv_lowerQuad_slot H hSym 1 6]
    simp [Fin.sum_univ_succ, lowVarIdx, hSym 6 0, hH0 6, hSym 6 1, hH1 6, hSym 6 3, hH3 6,
      hSym 6 5, hH5 6, hH66, hSym 6 2, hSym 6 4]
  have hpd5_Q2 : pderiv (5 : Fin 11) (lowerQuad H 2) = C (H 2 6) * X 2 + C (H 4 6) * X 9 := by
    rw [show (5 : Fin 11) = lowVarIdx 2 6 from rfl, pderiv_lowerQuad_slot H hSym 2 6]
    simp [Fin.sum_univ_succ, lowVarIdx, hSym 6 0, hH0 6, hSym 6 1, hH1 6, hSym 6 3, hH3 6,
      hSym 6 5, hH5 6, hH66, hSym 6 2, hSym 6 4]
  -- Step 2 (`H 4 6 = 0`): split on `S + T ≠ 0` vs `S + T = 0` on Face 4 Order `r+2`!
  have hH46 : H 4 6 = 0 := by
    by_cases hST : S + T ≠ 0
    · -- Subcase `S + T ≠ 0`: specialize `hO4_2` by `8 ↦ 6` (kills `X 8 - X 6` in RHS), then `pderiv 6 (pderiv 5 _)`.
      have hr := congrArg (MvPolynomial.rename (subVarFn 8 6)) hO4_2
      have hR0 : MvPolynomial.rename (subVarFn 8 6)
          (q4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0))
            ((X 6 - X 2) * ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U))) = 0 := by
        simp [map_mul, map_sub, jacLin_core_eq_X, MvPolynomial.rename_X,
          show coreRen 0 6 = 8 from rfl, show coreRen 0 2 = 6 from rfl, subVarFn]
      rw [hR0, map_add, map_add, map_add, map_add, map_add,
        map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
        rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 P_2 8 (by decide)),
        rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (pderiv 4 P_1) 8 (by decide)),
        rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (pderiv 5 P_1) 8 (by decide)),
        rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (pderiv 6 P_1) 8 (by decide)),
        rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (T + X 3 * U) 8 (by decide)),
        rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (S - X 3 * U) 8 (by decide)),
        rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 1 8 (by decide)),
        rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 2 8 (by decide))] at hr
      have h5_Q0 : (5 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 8 6) (lowerQuad H 0)).vars :=
        notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 0 5 (by decide))
      have hd5 := congrArg (pderiv (5 : Fin 11)) hr
      rw [map_add, map_add, map_add, map_add, map_add, map_zero,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 P_2 5 (by decide)), zero_add,
        Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 4 P_1) 5 (by decide)),
        pderiv_eq_zero_of_notMem_vars h5_Q0,
        Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 5 P_1) 5 (by decide)),
        pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 1 5 (by decide)),
        Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 6 P_1) 5 (by decide)),
        Derivation.leibniz, Derivation.leibniz,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (T + X 3 * U) 5 (by decide)),
        pderiv_eq_zero_of_notMem_vars h5_Q0,
        Derivation.leibniz, Derivation.leibniz,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (S - X 3 * U) 5 (by decide)),
        pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 1 5 (by decide))] at hd5
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd5
      have hd65 := congrArg (pderiv (6 : Fin 11)) hd5
      have h6_pd5Q2 : (6 : Fin 11) ∉ (pderiv (5 : Fin 11) (lowerQuad H 2)).vars := fun hm ↦
        notMem_vars_lowerQuad_of_none H 2 6 (by decide) (vars_pderiv_subset _ _ hm)
      rw [map_add, map_add, map_zero,
        Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 6 P_1) 6 (by decide)),
        pderiv_eq_zero_of_notMem_vars h6_pd5Q2,
        Derivation.leibniz, Derivation.leibniz,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (T + X 3 * U) 6 (by decide)),
        pderiv_eq_zero_of_notMem_vars h6_pd5Q2,
        Derivation.leibniz, Derivation.leibniz,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (S - X 3 * U) 6 (by decide)),
        pderiv_eq_zero_of_notMem_vars h6_pd5Q2,
        pderiv_rename_subVarFn_target (by decide),
        pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 0 6 (by decide)), map_zero, zero_add,
        hpd8_Q0, hpd6_Q1, hpd5_Q2] at hd65
      have hren_lin : MvPolynomial.rename (subVarFn 8 6) (C (H 2 6) * X 3 + C (H 4 6) * X 10) =
          C (H 2 6) * X 3 + C (H 4 6) * X 10 := by
        simp [map_add, map_mul, MvPolynomial.rename_X, subVarFn]
      rw [hren_lin] at hd65
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd65
      have hfac : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (S + T) *
          ((C (H 2 6) * X 3 + C (H 4 6) * X 10) * (C (H 2 6) * X 2 + C (H 4 6) * X 9)) = 0 := by
        rw [map_add]
        have hsum_eq : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (T + X 3 * U) +
            MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (S - X 3 * U) =
            MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) S +
            MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) T := by
          simp only [map_add, map_sub]; ring
        linear_combination hd65 - hsum_eq * ((C (H 2 6) * X 3 + C (H 4 6) * X 10) * (C (H 2 6) * X 2 + C (H 4 6) * X 9))
      have hST_J4_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (S + T) ≠ 0 := fun h0 ↦ hST
        (eq_zero_of_aeval_core_eq_zero_of_injOn (c := 3) (S := {0, 1, 4})
          (fun i hi ↦ by
            rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with h1 | h2
            · rcases hS_vars i h1 with rfl | rfl | rfl <;> simp
            · rcases hT_vars i h2 with rfl | rfl <;> simp)
          ![0, 0, 0, 0, X 0, 0, 0, X 1, 0, 0, X 4]
          (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
          h0)
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hST_J4_ne) with h1 | h2
      · have hc := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 10 1)) h1
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at hc
        exact hc
      · have hc := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 9 1)) h2
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at hc
        exact hc
    · -- Subcase `S + T = 0`: `S = -T`, so `P = (X 6 - X 2) * (X 4 - X 5) * (T + X 3 * U)`; specialize `10 ↦ 9` and `pderiv 8 (pderiv 5 _)`!
      push Not at hST
      have hS_neg : S = -T := by linear_combination hST
      have hP_fac : (X 6 - X 2) * ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U) =
          (X 6 - X 2) * (X 4 - X 5) * (T + X 3 * U) := by rw [hS_neg]; ring
      rw [hP_fac] at hO4_2
      have hr := congrArg (MvPolynomial.rename (subVarFn 10 9)) hO4_2
      have hR0 : MvPolynomial.rename (subVarFn 10 9)
          (q4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0))
            ((X 6 - X 2) * (X 4 - X 5) * (T + X 3 * U))) = 0 := by
        simp [map_mul, map_sub, jacLin_core_eq_X, MvPolynomial.rename_X,
          show coreRen 0 4 = 10 from rfl, show coreRen 0 5 = 9 from rfl, subVarFn]
      rw [hR0, map_add, map_add, map_add, map_add, map_add,
        map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at hr
      have h5_J4 : ∀ F : MvPolynomial (Fin 7) K,
          (5 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F)).vars :=
        fun F ↦ notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_aeval_core 3 F 5 (by decide))
      have h8_J4 : ∀ F : MvPolynomial (Fin 7) K,
          (8 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F)).vars :=
        fun F ↦ notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_aeval_core 3 F 8 (by decide))
      have h5_Q0 : (5 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (lowerQuad H 0)).vars :=
        notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 0 5 (by decide))
      have h5_Q1 : (5 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (lowerQuad H 1)).vars :=
        notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 1 5 (by decide))
      have h8_Q1 : (8 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (lowerQuad H 1)).vars :=
        notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 1 8 (by decide))
      have h8_Q2 : (8 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (lowerQuad H 2)).vars :=
        notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 2 8 (by decide))
      have hd5 := congrArg (pderiv (5 : Fin 11)) hr
      rw [map_add, map_add, map_add, map_add, map_add, map_zero,
        pderiv_eq_zero_of_notMem_vars (h5_J4 P_2), zero_add,
        Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h5_J4 (pderiv 4 P_1)), pderiv_eq_zero_of_notMem_vars h5_Q0,
        Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h5_J4 (pderiv 5 P_1)), pderiv_eq_zero_of_notMem_vars h5_Q1,
        Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h5_J4 (pderiv 6 P_1)),
        Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h5_J4 (T + X 3 * U)), pderiv_eq_zero_of_notMem_vars h5_Q0,
        Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h5_J4 (S - X 3 * U)), pderiv_eq_zero_of_notMem_vars h5_Q1] at hd5
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd5
      have hd85 := congrArg (pderiv (8 : Fin 11)) hd5
      have h8_pd5Q2 : (8 : Fin 11) ∉ (pderiv (5 : Fin 11) (MvPolynomial.rename (subVarFn 10 9) (lowerQuad H 2))).vars :=
        fun hm ↦ h8_Q2 (vars_pderiv_subset _ _ hm)
      rw [map_add, map_add, map_zero,
        Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h8_J4 (pderiv 6 P_1)), pderiv_eq_zero_of_notMem_vars h8_pd5Q2,
        Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h8_J4 (T + X 3 * U)), pderiv_eq_zero_of_notMem_vars h8_pd5Q2,
        Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h8_J4 (S - X 3 * U)),
        pderiv_eq_zero_of_notMem_vars h8_Q1, pderiv_eq_zero_of_notMem_vars h8_pd5Q2,
        pderiv_rename_subVarFn_of_ne (by decide) (by decide),
        pderiv_rename_subVarFn_of_ne (by decide) (by decide),
        hpd8_Q0, hpd5_Q2] at hd85
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add,
        map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, subVarFn,
        show (3 : Fin 11) ≠ 10 from by decide, show (2 : Fin 11) ≠ 10 from by decide,
        show (9 : Fin 11) ≠ 10 from by decide, ite_false, ite_true] at hd85
      have hTU_ne : MvPolynomial.rename (subVarFn 10 9)
          (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (T + X 3 * U)) ≠ 0 := by
        have h910_01 : ∀ F : MvPolynomial (Fin 7) K, (∀ i ∈ F.vars, i = 0 ∨ i = 1) →
            (10 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F).vars ∧
            (9 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F).vars := by
          intro F hF
          constructor
          · intro hm; rw [aeval_jacLin_core_eq_rename] at hm
            rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) F hm) with ⟨a, ha, hae⟩
            rcases hF a ha with rfl | rfl <;> exact absurd hae (by decide)
          · intro hm; rw [aeval_jacLin_core_eq_rename] at hm
            rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) F hm) with ⟨a, ha, hae⟩
            rcases hF a ha with rfl | rfl <;> exact absurd hae (by decide)
        rw [map_add, map_mul, aeval_X, jacLin_core_eq_X, show coreRen 3 3 = 10 from rfl,
          map_add, map_mul, MvPolynomial.rename_X, show subVarFn 10 9 10 = 9 from rfl,
          rename_subVarFn_of_notMem (h910_01 T hT_vars).1,
          rename_subVarFn_of_notMem (h910_01 U hU_vars).1]
        intro h0
        have hd9 := congrArg (pderiv (9 : Fin 11)) h0
        rw [map_add, map_zero, pderiv_eq_zero_of_notMem_vars (h910_01 T hT_vars).2, zero_add,
          Derivation.leibniz, pderiv_X, Pi.single_eq_same,
          pderiv_eq_zero_of_notMem_vars (h910_01 U hU_vars).2] at hd9
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hd9
        have hinj3 : ∀ F : MvPolynomial (Fin 7) K, (∀ i ∈ F.vars, i = 0 ∨ i = 1) →
            MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F = 0 → F = 0 := fun F hF hF0 ↦
          eq_zero_of_aeval_core_eq_zero_of_injOn (c := 3) (S := {0, 1})
            (fun i hi ↦ by rcases hF i hi with rfl | rfl <;> simp)
            ![0, 0, 0, 0, X 0, 0, 0, X 1, 0, 0, 0]
            (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> rfl)
            hF0
        have hU0 := hinj3 U hU_vars hd9
        rw [hd9, mul_zero, add_zero] at h0
        have hT0 := hinj3 T hT_vars h0
        rcases hTU with ht | hu
        · exact ht hT0
        · exact hu hU0
      rw [map_add, map_mul, map_add, map_mul] at hTU_ne
      have hprod0 : ((C (H 2 6) * X 3 + C (H 4 6) * X 9) * (C (H 2 6) * X 2 + C (H 4 6) * X 9) : MvPolynomial (Fin 11) K) = 0 :=
        (mul_eq_zero.mp (by linear_combination hd85 :
          (MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) T) +
            MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (X 3)) *
              MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) U)) *
            ((C (H 2 6) * X 3 + C (H 4 6) * X 9) * (C (H 2 6) * X 2 + C (H 4 6) * X 9)) = 0)).resolve_left hTU_ne
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · have hc := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 9 1)) h1
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at hc; exact hc
      · have hc := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 9 1)) h2
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at hc; exact hc
  exact ⟨hH45, hH46, hH56⟩

/-- **Branch 4, Subcase 4C (Repaired Two-Equation Kill + 1-Monomial Degree-3 Kill):**
`P = (X 6 - X 2) * (X 4 - X 5) * T` (`T ≠ 0`, `T.vars ⊆ {0, 1}`, `P.IsHomogeneous r`)
EITHER kills `(H 4 5, H 4 6, H 5 6)` OR lies on the unique 1D degree-2 line
`r = 2 ∧ ∃ c ≠ 0, P = C c * (X 6 - X 2) * (X 4 - X 5)`. -/
theorem core_ebad4_subcase4C_kills_hess_or_deg2 [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    (hH55 : H 5 5 = 0) (hH66 : H 6 6 = 0)
    {T P_1 P_2 : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA_T : IsMultiaffine T) (hMA_1 : IsMultiaffine P_1)
    (hT_ne : T ≠ 0) (hT_vars : ∀ i ∈ T.vars, i = 0 ∨ i = 1)
    (hPhom : ((X 6 - X 2) * (X 4 - X 5) * T).IsHomogeneous r)
    {L2 q3 q4 : MvPolynomial (Fin 11) K}
    (hO2_1 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_1 +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) ((X 4 - X 5) * T) * lowerQuad H 3 =
      L2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 4 - X 5) * T))
    (hO3_2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_2 +
      (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 4 P_1) * lowerQuad H 0 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_1) * lowerQuad H 1 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 6 P_1) * lowerQuad H 3) +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) T * lowerQuad H 0 * lowerQuad H 3 +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (-T) * lowerQuad H 1 * lowerQuad H 3 =
      q3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 4 - X 5) * T))
    (hO4_2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_2 +
      (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 4 P_1) * lowerQuad H 0 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_1) * lowerQuad H 1 +
       MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_1) * lowerQuad H 2) +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) T * lowerQuad H 0 * lowerQuad H 2 +
      MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (-T) * lowerQuad H 1 * lowerQuad H 2 =
      q4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 4 - X 5) * T)) :
    (H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0) ∨
      (r = 2 ∧ ∃ c : K, c ≠ 0 ∧ (X 6 - X 2) * (X 4 - X 5) * T = C c * (X 6 - X 2) * (X 4 - X 5)) := by
  have hTJ4_ne : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) T ≠ 0 := fun h0 ↦ hT_ne
    (eq_zero_of_aeval_core_eq_zero_of_injOn (c := 3) (S := {0, 1})
      (fun i hi ↦ by rcases hT_vars i hi with rfl | rfl <;> simp)
      ![0, 0, 0, 0, X 0, 0, 0, X 1, 0, 0, 0]
      (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> rfl)
      h0)
  have h10_TJ4 : (10 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) T).vars := by
    intro hm; rw [aeval_jacLin_core_eq_rename] at hm
    rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 3) T hm) with ⟨a, ha, ha10⟩
    rcases hT_vars a ha with rfl | rfl <;> exact absurd ha10 (by decide)
  -- Step 1 (Repaired Two-Equation Kill on Face 4 Order `r+2` ⇒ `H 4 6 = 0 ∧ H 5 6 = 0`):
  -- Equation 1 (`10 ↦ 9`, then `pderiv 8 (pderiv 5 _)`): `L = 0 ∨ M = 0`.
  have hEq1 : pderiv (5 : Fin 11) (lowerQuad H 2) = 0 ∨
      MvPolynomial.rename (subVarFn 10 9) (pderiv (8 : Fin 11) (lowerQuad H 0)) = 0 := by
    have hr := congrArg (MvPolynomial.rename (subVarFn 10 9)) hO4_2
    have hR0 : MvPolynomial.rename (subVarFn 10 9)
        (q4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 4 - X 5) * T)) = 0 := by
      simp [map_mul, map_sub, jacLin_core_eq_X, MvPolynomial.rename_X,
        show coreRen 0 4 = 10 from rfl, show coreRen 0 5 = 9 from rfl, subVarFn]
    rw [hR0, map_add, map_add, map_add, map_add, map_add,
      map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      rename_subVarFn_of_notMem h10_TJ4,
      rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 2 10 (by decide))] at hr
    have h5_J4 : ∀ F : MvPolynomial (Fin 7) K,
        (5 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F)).vars :=
      fun F ↦ notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_aeval_core 3 F 5 (by decide))
    have h8_J4 : ∀ F : MvPolynomial (Fin 7) K,
        (8 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) F)).vars :=
      fun F ↦ notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_aeval_core 3 F 8 (by decide))
    have h5_Q0 : (5 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (lowerQuad H 0)).vars :=
      notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 0 5 (by decide))
    have h5_Q1 : (5 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (lowerQuad H 1)).vars :=
      notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 1 5 (by decide))
    have h8_Q1 : (8 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (lowerQuad H 1)).vars :=
      notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 1 8 (by decide))
    have hd5 := congrArg (pderiv (5 : Fin 11)) hr
    rw [map_add, map_add, map_add, map_add, map_add, map_zero,
      pderiv_eq_zero_of_notMem_vars (h5_J4 P_2), zero_add,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h5_J4 (pderiv 4 P_1)), pderiv_eq_zero_of_notMem_vars h5_Q0,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h5_J4 (pderiv 5 P_1)), pderiv_eq_zero_of_notMem_vars h5_Q1,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h5_J4 (pderiv 6 P_1)),
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 T 5 (by decide)),
      pderiv_eq_zero_of_notMem_vars h5_Q0,
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h5_J4 (-T)), pderiv_eq_zero_of_notMem_vars h5_Q1] at hd5
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd5
    have h8_pd5Q2 : (8 : Fin 11) ∉ (pderiv (5 : Fin 11) (lowerQuad H 2)).vars := fun hm ↦
      notMem_vars_lowerQuad_of_none H 2 8 (by decide) (vars_pderiv_subset _ _ hm)
    have hd85 := congrArg (pderiv (8 : Fin 11)) hd5
    rw [map_add, map_add, map_zero,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h8_J4 (pderiv 6 P_1)), pderiv_eq_zero_of_notMem_vars h8_pd5Q2,
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 T 8 (by decide)),
      pderiv_eq_zero_of_notMem_vars h8_pd5Q2,
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h8_J4 (-T)),
      pderiv_eq_zero_of_notMem_vars h8_Q1, pderiv_eq_zero_of_notMem_vars h8_pd5Q2,
      pderiv_rename_subVarFn_of_ne (by decide) (by decide)] at hd85
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd85
    have hprod0 : MvPolynomial.rename (subVarFn 10 9) (pderiv (8 : Fin 11) (lowerQuad H 0)) *
        pderiv (5 : Fin 11) (lowerQuad H 2) = 0 :=
      (mul_eq_zero.mp (by linear_combination hd85 :
        MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) T *
          (MvPolynomial.rename (subVarFn 10 9) (pderiv (8 : Fin 11) (lowerQuad H 0)) *
            pderiv (5 : Fin 11) (lowerQuad H 2)) = 0)).resolve_left hTJ4_ne
    exact (mul_eq_zero.mp hprod0).symm
  -- Equation 2 (`8 ↦ 6`, then `pderiv 6 (pderiv 5 _)`): `L = 0 ∨ D = 0`.
  have hEq2 : pderiv (5 : Fin 11) (lowerQuad H 2) = 0 ∨
      MvPolynomial.rename (subVarFn 8 6) (pderiv (8 : Fin 11) (lowerQuad H 0)) -
        pderiv (6 : Fin 11) (lowerQuad H 1) = 0 := by
    have hr := congrArg (MvPolynomial.rename (subVarFn 8 6)) hO4_2
    have hR0 : MvPolynomial.rename (subVarFn 8 6)
        (q4 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 4 - X 5) * T)) = 0 := by
      simp [map_mul, map_sub, jacLin_core_eq_X, MvPolynomial.rename_X,
        show coreRen 0 6 = 8 from rfl, show coreRen 0 2 = 6 from rfl, subVarFn]
    rw [hR0, map_add, map_add, map_add, map_add, map_add,
      map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 P_2 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (pderiv 4 P_1) 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (pderiv 5 P_1) 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (pderiv 6 P_1) 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 T 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_aeval_core 3 (-T) 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 1 8 (by decide)),
      rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 2 8 (by decide))] at hr
    have h5_Q0 : (5 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 8 6) (lowerQuad H 0)).vars :=
      notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 0 5 (by decide))
    have hd5 := congrArg (pderiv (5 : Fin 11)) hr
    rw [map_add, map_add, map_add, map_add, map_add, map_zero,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 P_2 5 (by decide)), zero_add,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 4 P_1) 5 (by decide)),
      pderiv_eq_zero_of_notMem_vars h5_Q0,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 5 P_1) 5 (by decide)),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 1 5 (by decide)),
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 6 P_1) 5 (by decide)),
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 T 5 (by decide)),
      pderiv_eq_zero_of_notMem_vars h5_Q0,
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (-T) 5 (by decide)),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 1 5 (by decide))] at hd5
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd5
    have h6_pd5Q2 : (6 : Fin 11) ∉ (pderiv (5 : Fin 11) (lowerQuad H 2)).vars := fun hm ↦
      notMem_vars_lowerQuad_of_none H 2 6 (by decide) (vars_pderiv_subset _ _ hm)
    have hd65 := congrArg (pderiv (6 : Fin 11)) hd5
    rw [map_add, map_add, map_zero,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (pderiv 6 P_1) 6 (by decide)),
      pderiv_eq_zero_of_notMem_vars h6_pd5Q2,
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 T 6 (by decide)),
      pderiv_eq_zero_of_notMem_vars h6_pd5Q2,
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 3 (-T) 6 (by decide)),
      pderiv_eq_zero_of_notMem_vars h6_pd5Q2,
      pderiv_rename_subVarFn_target (by decide),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 0 6 (by decide)), map_zero, zero_add,
      map_neg] at hd65
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hd65
    have hprod0 : (MvPolynomial.rename (subVarFn 8 6) (pderiv (8 : Fin 11) (lowerQuad H 0)) -
        pderiv (6 : Fin 11) (lowerQuad H 1)) * pderiv (5 : Fin 11) (lowerQuad H 2) = 0 :=
      (mul_eq_zero.mp (by linear_combination hd65 :
        MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) T *
          ((MvPolynomial.rename (subVarFn 8 6) (pderiv (8 : Fin 11) (lowerQuad H 0)) -
            pderiv (6 : Fin 11) (lowerQuad H 1)) * pderiv (5 : Fin 11) (lowerQuad H 2)) = 0)).resolve_left hTJ4_ne
    exact (mul_eq_zero.mp hprod0).symm
  -- Combine `hEq1` and `hEq2` to get `H 4 6 = 0 ∧ H 5 6 = 0`!
  have hH46_56 : H 4 6 = 0 ∧ H 5 6 = 0 := by
    rcases hEq1 with hL | hM
    · rw [show (5 : Fin 11) = lowVarIdx 2 6 from rfl, pderiv_lowerQuad_slot H hSym 2 6] at hL
      have hcol6 := eq_zero_of_sum_lowVarIdx_eq_zero hL
      exact ⟨by rw [hSym]; exact hcol6 4, by rw [hSym]; exact hcol6 5⟩
    · rcases hEq2 with hL | hD
      · rw [show (5 : Fin 11) = lowVarIdx 2 6 from rfl, pderiv_lowerQuad_slot H hSym 2 6] at hL
        have hcol6 := eq_zero_of_sum_lowVarIdx_eq_zero hL
        exact ⟨by rw [hSym]; exact hcol6 4, by rw [hSym]; exact hcol6 5⟩
      · -- Both `M = 0` and `D = 0`: `X 7` coeff of `D = 0` gives `H 5 6 = 0`, `X 9` coeff of `M = 0` gives `H 4 6 + H 5 6 = 0`!
        rw [show (8 : Fin 11) = lowVarIdx 0 6 from rfl, pderiv_lowerQuad_slot H hSym 0 6,
          show (6 : Fin 11) = lowVarIdx 1 6 from rfl, pderiv_lowerQuad_slot H hSym 1 6] at hD
        have hc7 := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 7 1)) hD
        simp [Fin.sum_univ_succ, lowVarIdx, subVarFn, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          Finsupp.single_eq_single_iff, hH66] at hc7
        have hH56 : H 5 6 = 0 := by rw [hSym]; exact hc7
        rw [show (8 : Fin 11) = lowVarIdx 0 6 from rfl, pderiv_lowerQuad_slot H hSym 0 6] at hM
        have hc9 := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 9 1)) hM
        simp [Fin.sum_univ_succ, lowVarIdx, subVarFn, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          Finsupp.single_eq_single_iff, hH66, hSym 6 5, hH56] at hc9
        exact ⟨by rw [hSym]; exact hc9, hH56⟩
  -- Step 2: if `H 4 5 = 0`, done; else prove `1 ∉ T.vars` from Face 3 Order `r+2` and conclude `r = 2`!
  by_cases hH45 : H 4 5 = 0
  · exact Or.inl ⟨hH45, hH46_56.1, hH46_56.2⟩
  · -- Face 3 Order `r+2`, specialize `10 ↦ 9` (kills RHS `X 10 - X 9`), then `pderiv 7`!
    have h10_TJ3 : (10 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) T).vars := by
      intro hm; rw [aeval_jacLin_core_eq_rename] at hm
      rcases Finset.mem_image.mp (MvPolynomial.vars_rename (coreRen 2) T hm) with ⟨a, ha, ha10⟩
      rcases hT_vars a ha with rfl | rfl <;> exact absurd ha10 (by decide)
    have hr3 := congrArg (MvPolynomial.rename (subVarFn 10 9)) hO3_2
    have hR3_0 : MvPolynomial.rename (subVarFn 10 9)
        (q3 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 4 - X 5) * T)) = 0 := by
      simp [map_mul, map_sub, jacLin_core_eq_X, MvPolynomial.rename_X,
        show coreRen 0 4 = 10 from rfl, show coreRen 0 5 = 9 from rfl, subVarFn]
    rw [hR3_0, map_add, map_add, map_add, map_add, map_add,
      map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      rename_subVarFn_of_notMem h10_TJ3,
      rename_subVarFn_of_notMem (notMem_vars_lowerQuad_of_none H 3 10 (by decide)),
      map_neg, map_neg, rename_subVarFn_of_notMem h10_TJ3] at hr3
    have h7_J3 : ∀ F : MvPolynomial (Fin 7) K,
        (7 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) F)).vars :=
      fun F ↦ notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_aeval_core 2 F 7 (by decide))
    have h7_Q0 : (7 : Fin 11) ∉ (MvPolynomial.rename (subVarFn 10 9) (lowerQuad H 0)).vars :=
      notMem_vars_rename_subVarFn_preserve (by decide) (notMem_vars_lowerQuad_of_none H 0 7 (by decide))
    have hd7 := congrArg (pderiv (7 : Fin 11)) hr3
    rw [map_add, map_add, map_add, map_add, map_add, map_zero,
      pderiv_eq_zero_of_notMem_vars (h7_J3 P_2), zero_add,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h7_J3 (pderiv 4 P_1)), pderiv_eq_zero_of_notMem_vars h7_Q0,
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h7_J3 (pderiv 5 P_1)),
      Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (h7_J3 (pderiv 6 P_1)),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 3 7 (by decide)),
      Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 2 T 7 (by decide)),
      pderiv_eq_zero_of_notMem_vars h7_Q0,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 3 7 (by decide)),
      Derivation.leibniz, Derivation.leibniz, map_neg,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval_core 2 T 7 (by decide)),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_lowerQuad_of_none H 3 7 (by decide)),
      pderiv_rename_subVarFn_of_ne (by decide) (by decide)] at hd7
    simp only [smul_eq_mul, mul_zero, neg_zero, add_zero, zero_add] at hd7
    have hpd7_Q1_ne : MvPolynomial.rename (subVarFn 10 9) (pderiv (7 : Fin 11) (lowerQuad H 1)) ≠ 0 := by
      intro h0
      rw [show (7 : Fin 11) = lowVarIdx 1 5 from rfl, pderiv_lowerQuad_slot H hSym 1 5] at h0
      have hc9 := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 9 1)) h0
      simp [Fin.sum_univ_succ, lowVarIdx, subVarFn, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        Finsupp.single_eq_single_iff] at hc9
      exact hH45 (by rw [hSym]; exact hc9)
    have hEq3 : MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_1)) -
        MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) T * lowerQuad H 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination hd7 :
        (MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_1)) -
          MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) T * lowerQuad H 3) *
        MvPolynomial.rename (subVarFn 10 9) (pderiv (7 : Fin 11) (lowerQuad H 1)) = 0)).resolve_right hpd7_Q1_ne
    -- Take `pderiv 6 (pderiv 6 hEq3)` to prove `1 ∉ T.vars`!
    have h1T : (1 : Fin 7) ∉ T.vars := by
      have hMA_d5P1 : IsMultiaffine (pderiv 5 P_1) := fun i ↦
        le_trans (degreeOf_pderiv_le_self 5 i P_1) (hMA_1 i)
      have h66_d5P1 : pderiv (6 : Fin 11) (pderiv (6 : Fin 11)
          (MvPolynomial.rename (subVarFn 10 9) (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_1)))) = 0 := by
        rw [pderiv_rename_subVarFn_of_ne (by decide) (by decide),
          pderiv_rename_subVarFn_of_ne (by decide) (by decide),
          pderiv_sq_eq_zero_of_degreeOf_le_one (degreeOf_aeval_core_le_one hMA_d5P1 6 1
            (fun i hi ↦ by fin_cases i <;> simp [coreRen] at hi ⊢)), map_zero]
      have h66_T : pderiv (6 : Fin 11) (pderiv (6 : Fin 11)
          (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) T)) = 0 :=
        pderiv_sq_eq_zero_of_degreeOf_le_one (degreeOf_aeval_core_le_one hMA_T 6 1
          (fun i hi ↦ by fin_cases i <;> simp [coreRen] at hi ⊢))
      have h66_Q3 : pderiv (6 : Fin 11) (pderiv (6 : Fin 11) (lowerQuad H 3)) = 0 :=
        pderiv_lowerQuad_sq_eq_zero H hSym 3 5 hH55
      have hd66 := congrArg (fun f ↦ pderiv (6 : Fin 11) (pderiv (6 : Fin 11) f)) hEq3
      rw [map_sub, map_sub, map_zero, map_zero, h66_d5P1, zero_sub, neg_eq_zero,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.leibniz, Derivation.leibniz,
        h66_T, h66_Q3] at hd66
      simp only [smul_eq_mul, mul_zero, zero_add] at hd66
      have hpd6_Q3_ne : pderiv (6 : Fin 11) (lowerQuad H 3) ≠ 0 := by
        intro h0
        rw [show (6 : Fin 11) = lowVarIdx 3 5 from rfl, pderiv_lowerQuad_slot H hSym 3 5] at h0
        exact hH45 (by rw [hSym]; exact eq_zero_of_sum_lowVarIdx_eq_zero h0 4)
      have hpd6_T : pderiv (6 : Fin 11) (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) T) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hd66 :
          (2 : MvPolynomial (Fin 11) K) * pderiv (6 : Fin 11) (MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) T) *
            pderiv (6 : Fin 11) (lowerQuad H 3) = 0)).resolve_right hpd6_Q3_ne)).resolve_left two_mv_ne_zero
      rw [pderiv_aeval_core_unique 2 6 1 (by decide) T] at hpd6_T
      have h1_d1T : (1 : Fin 7) ∉ (pderiv 1 T).vars := by
        intro h1m
        have h0 := pderiv_sq_eq_zero_of_degreeOf_le_one (hMA_T 1)
        exact pderiv_ne_zero_of_mem_vars h1m h0
      have hd1T_0 : pderiv 1 T = 0 := eq_zero_of_aeval_core_eq_zero_of_injOn (c := 2) (S := {0})
        (fun i hi ↦ by
          have hiT := vars_pderiv_subset 1 T hi
          rcases hT_vars i hiT with rfl | rfl
          · simp
          · exact False.elim (h1_d1T hi))
        ![0, 0, 0, X 0, 0, 0, 0, 0, 0, 0, 0]
        (fun i hi ↦ by simp only [Finset.mem_singleton] at hi; subst hi; rfl)
        hpd6_T
      exact fun h1 ↦ pderiv_ne_zero_of_mem_vars h1 hd1T_0
    -- Step 3: Since `T.vars ⊆ {0}` and `IsMultiaffine T`, `T = C c₀ + C c₁ * X 0`!
    obtain ⟨T₀, T₁, hT01, h0T0, h0T1, _, _, hT0_sub, hT1_sub⟩ := multiaffine_decomp_var hMA_T 0
    have hconst_of_empty : ∀ F : MvPolynomial (Fin 7) K, F.vars = ∅ → F = C (F.coeff 0) := fun F hF ↦ by
      ext d
      by_cases hd0 : d = 0
      · subst hd0; simp [MvPolynomial.coeff_C]
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hd0)]
        by_contra hnz
        rcases Finsupp.support_nonempty_iff.mpr hd0 with ⟨i, hi⟩
        have him : i ∈ F.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hnz, hi⟩
        rw [hF] at him; exact Finset.notMem_empty i him
    have hT0_e : T₀.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      rcases hT_vars i (hT0_sub i hi) with rfl | rfl
      · exact h0T0 hi
      · exact h1T (hT0_sub 1 hi)
    have hT1_e : T₁.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      rcases hT_vars i (hT1_sub i hi) with rfl | rfl
      · exact h0T1 hi
      · exact h1T (hT1_sub 1 hi)
    let c₀ : K := T₀.coeff 0
    let c₁ : K := T₁.coeff 0
    have hT_lin : T = C c₀ + C c₁ * X 0 := by
      rw [hT01, hconst_of_empty T₀ hT0_e, hconst_of_empty T₁ hT1_e]; ring
    -- Homogeneity of `(X 6 - X 2) * (X 4 - X 5) * (C c₀ + C c₁ * X 0)` of degree `r`:
    -- Check coefficients of monomials `(6, 4)` (degree 2, coeff `c₀`) and `(0, 6, 4)` (degree 3, coeff `c₁`)!
    have hX2_mon : ∀ (a b : Fin 7), (X a : MvPolynomial (Fin 7) K) * X b =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := fun a b ↦ by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hX3_mon : ∀ (a b c : Fin 7), (X a : MvPolynomial (Fin 7) K) * (X b * X c) =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1 := fun a b c ↦ by
      rw [hX2_mon, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_assoc]
    have hmon_ne : ∀ (m₁ m₂ : Fin 7 →₀ ℕ), (∃ i : Fin 7, m₁ i ≠ m₂ i) → m₁ ≠ m₂ := fun _ _ ⟨i, hi⟩ heq ↦ hi (heq ▸ rfl)
    have hcoeff_m2 : (((X 6 - X 2) * (X 4 - X 5) * T : MvPolynomial (Fin 7) K).coeff
        (Finsupp.single 6 1 + Finsupp.single 4 1)) = c₀ := by
      rw [hT_lin]
      have hexp : (X 6 - X 2) * (X 4 - X 5) * (C c₀ + C c₁ * X 0 : MvPolynomial (Fin 7) K) =
          C c₀ * (X 6 * X 4) - C c₀ * (X 6 * X 5) - C c₀ * (X 2 * X 4) + C c₀ * (X 2 * X 5) +
          C c₁ * (X 0 * (X 6 * X 4)) - C c₁ * (X 0 * (X 6 * X 5)) -
          C c₁ * (X 0 * (X 2 * X 4)) + C c₁ * (X 0 * (X 2 * X 5)) := by ring
      rw [hexp, hX3_mon 0 6 4, hX3_mon 0 6 5, hX3_mon 0 2 4, hX3_mon 0 2 5,
        hX2_mon 6 4, hX2_mon 6 5, hX2_mon 2 4, hX2_mon 2 5]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial, ite_true, mul_one]
      rw [ite_eq_right (hmon_ne _ _ ⟨4, by simp⟩), ite_eq_right (hmon_ne _ _ ⟨6, by simp⟩),
        ite_eq_right (hmon_ne _ _ ⟨6, by simp⟩), ite_eq_right (hmon_ne _ _ ⟨0, by simp⟩),
        ite_eq_right (hmon_ne _ _ ⟨0, by simp⟩), ite_eq_right (hmon_ne _ _ ⟨0, by simp⟩),
        ite_eq_right (hmon_ne _ _ ⟨0, by simp⟩)]; ring
    have hcoeff_m3 : (((X 6 - X 2) * (X 4 - X 5) * T : MvPolynomial (Fin 7) K).coeff
        (Finsupp.single 0 1 + Finsupp.single 6 1 + Finsupp.single 4 1)) = c₁ := by
      rw [hT_lin]
      have hexp : (X 6 - X 2) * (X 4 - X 5) * (C c₀ + C c₁ * X 0 : MvPolynomial (Fin 7) K) =
          C c₀ * (X 6 * X 4) - C c₀ * (X 6 * X 5) - C c₀ * (X 2 * X 4) + C c₀ * (X 2 * X 5) +
          C c₁ * (X 0 * (X 6 * X 4)) - C c₁ * (X 0 * (X 6 * X 5)) -
          C c₁ * (X 0 * (X 2 * X 4)) + C c₁ * (X 0 * (X 2 * X 5)) := by ring
      rw [hexp, hX3_mon 0 6 4, hX3_mon 0 6 5, hX3_mon 0 2 4, hX3_mon 0 2 5,
        hX2_mon 6 4, hX2_mon 6 5, hX2_mon 2 4, hX2_mon 2 5]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial, ite_true, mul_one]
      rw [ite_eq_right (hmon_ne _ _ ⟨0, by simp⟩), ite_eq_right (hmon_ne _ _ ⟨0, by simp⟩),
        ite_eq_right (hmon_ne _ _ ⟨0, by simp⟩), ite_eq_right (hmon_ne _ _ ⟨0, by simp⟩),
        ite_eq_right (hmon_ne _ _ ⟨4, by simp⟩), ite_eq_right (hmon_ne _ _ ⟨6, by simp⟩),
        ite_eq_right (hmon_ne _ _ ⟨6, by simp⟩)]; ring
    have hdeg_m2 : (Finsupp.weight (1 : Fin 7 → ℕ)) (Finsupp.single (6 : Fin 7) 1 + Finsupp.single 4 1) = 2 := by
      rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply]; simp
    have hdeg_m3 : (Finsupp.weight (1 : Fin 7 → ℕ)) (Finsupp.single (0 : Fin 7) 1 + Finsupp.single 6 1 + Finsupp.single 4 1) = 3 := by
      rw [map_add, map_add, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.weight_apply]; simp
    by_cases hc1 : c₁ = 0
    · -- `c₁ = 0` ⇒ `T = C c₀`, `c₀ ≠ 0`, `r = 2` (unique degree-2 line!).
      have hc0_ne : c₀ ≠ 0 := fun hc0 ↦ hT_ne (by rw [hT_lin, hc0, hc1]; simp)
      have hr2 : r = 2 := by
        have h := hPhom (by rw [hcoeff_m2]; exact hc0_ne)
        rw [hdeg_m2] at h; exact h.symm
      exact Or.inr ⟨hr2, c₀, hc0_ne, by rw [hT_lin, hc1]; simp; ring⟩
    · -- `c₁ ≠ 0` ⇒ `r = 3`, `c₀ = 0`, `T = C c₁ * X 0`: ONE-MONOMIAL KILL on Face 2 `[2, 6, 8, 9]`!
      have hr3 : r = 3 := by
        have h := hPhom (by rw [hcoeff_m3]; exact hc1)
        rw [hdeg_m3] at h; exact h.symm
      have hc0 : c₀ = 0 := by
        by_contra hc0_ne
        have h := hPhom (by rw [hcoeff_m2]; exact hc0_ne)
        rw [hdeg_m2, hr3] at h; omega
      have hT_x0 : T = C c₁ * X 0 := by rw [hT_lin, hc0]; simp
      rw [hT_x0] at hO2_1
      let m : Fin 11 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 6 1 + Finsupp.single 8 1 + Finsupp.single 9 1
      have hcm := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff m) hO2_1
      -- Term 1: `P_1(J₂)` has `6 ∉ vars`, so coeff at `m` (`m 6 = 1`) is `0`!
      have hc_P1 : (MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_1).coeff m = 0 := by
        by_contra hnz
        exact notMem_vars_aeval_core 1 P_1 6 (by decide)
          ((MvPolynomial.mem_vars_iff_mem_support 6).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hnz, by
            rw [Finsupp.mem_support_iff]; simp [m]⟩)
      -- Term 3 (RHS): divisible by `X 1`, while `m 1 = 0`, so coeff at `m` is `0`!
      have hc_RHS : (L2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0))
          ((X 6 - X 2) * (X 4 - X 5) * (C c₁ * X 0))).coeff m = 0 := by
        have hfac1 : L2 * MvPolynomial.aeval (jacLin (coreJac (K := K) 0))
            ((X 6 - X 2) * (X 4 - X 5) * (C c₁ * X 0)) =
            X 1 * (L2 * (X 8 - X 6) * (X 10 - X 9) * C c₁) := by
          simp only [map_mul, map_sub, aeval_C, algebraMap_eq, aeval_X, jacLin_core_eq_X,
            show coreRen 0 6 = 8 from rfl, show coreRen 0 2 = 6 from rfl,
            show coreRen 0 4 = 10 from rfl, show coreRen 0 5 = 9 from rfl,
            show coreRen 0 0 = 1 from rfl]; ring
        rw [hfac1, MvPolynomial.coeff_X_mul']
        simp [m, Finsupp.mem_support_iff]
      -- Term 2: `C c₁ * (X 10 - X 9) * X 2 * Q₃` has coeff `-c₁ * H 4 5` at `m`!
      have hc_T2 : (MvPolynomial.aeval (jacLin (coreJac (K := K) 1))
          ((X 4 - X 5) * (C c₁ * X 0)) * lowerQuad H 3).coeff m = -c₁ * H 4 5 := by
        have hrew : MvPolynomial.aeval (jacLin (coreJac (K := K) 1))
            ((X 4 - X 5) * (C c₁ * X 0)) * lowerQuad H 3 =
            C c₁ * (X 10 * (X 2 * lowerQuad H 3)) - C c₁ * (X 9 * (X 2 * lowerQuad H 3)) := by
          simp only [map_mul, map_sub, aeval_C, algebraMap_eq, aeval_X, jacLin_core_eq_X,
            show coreRen 1 4 = 10 from rfl, show coreRen 1 5 = 9 from rfl,
            show coreRen 1 0 = 2 from rfl]; ring
        rw [hrew, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X_mul', ite_eq_right (by simp [m, Finsupp.mem_support_iff]), mul_zero, zero_sub,
          MvPolynomial.coeff_X_mul', ite_eq_left (by simp [m, Finsupp.mem_support_iff]),
          MvPolynomial.coeff_X_mul']
        have hm9 : m - Finsupp.single 9 1 = Finsupp.single 2 1 + Finsupp.single 6 1 + Finsupp.single 8 1 := by
          ext j; simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          fin_cases j <;> simp
        have hm92 : m - Finsupp.single 9 1 - Finsupp.single 2 1 = Finsupp.single 6 1 + Finsupp.single 8 1 := by
          rw [hm9]; ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          fin_cases j <;> simp
        rw [ite_eq_left (by rw [hm9]; simp [Finsupp.mem_support_iff]), hm92]
        -- Compute `(lowerQuad H 3).coeff (single 6 1 + single 8 1) = H 4 5`!
        have hQ3_c : (lowerQuad H 3).coeff (Finsupp.single 6 1 + Finsupp.single 8 1) = H 4 5 := by
          have hX2_11 : ∀ (u v : Fin 11), (X u : MvPolynomial (Fin 11) K) * X v =
              MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := fun u v ↦ by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          dsimp only [lowerQuad]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (4 : Fin 7)]
          · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (5 : Fin 7)]
            · simp only [show (4 : Fin 7) < 5 from by decide, ite_true, mul_assoc, hX2_11,
                MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
                show lowVarIdx 3 4 = 8 from rfl, show lowVarIdx 3 5 = 6 from rfl,
                add_comm (Finsupp.single (8 : Fin 11) 1) (Finsupp.single 6 1), mul_one]
            · intro b _ hb5
              split_ifs with hlt heq
              · rw [mul_assoc, hX2_11, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_right, mul_zero]
                intro hEq
                have h6 := congrArg (fun f : Fin 11 →₀ ℕ ↦ f 6) hEq
                have hvb : lowVarIdx 3 b ≠ 6 := fun h ↦ hb5 (lowVarIdx_injective 3 h)
                simp [show lowVarIdx 3 4 = 8 from rfl, hvb.symm] at h6
              · rw [sq, hX2_11, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_right, mul_zero]
                intro hEq
                have h6 := congrArg (fun f : Fin 11 →₀ ℕ ↦ f 6) hEq
                simp [show lowVarIdx 3 4 = 8 from rfl] at h6
              · simp
            · intro h; exact False.elim (h (Finset.mem_univ 5))
          · intro a _ ha4
            rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun b _ ↦ ?_
            split_ifs with hlt heq
            · rw [mul_assoc, hX2_11, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_right, mul_zero]
              intro hEq
              have h8 := congrArg (fun f : Fin 11 →₀ ℕ ↦ f 8) hEq
              have hva : lowVarIdx 3 a ≠ 8 := fun h ↦ ha4 (lowVarIdx_injective 3 h)
              by_cases hb4 : b = 4
              · subst hb4
                have h6 := congrArg (fun f : Fin 11 →₀ ℕ ↦ f 6) hEq
                have hva6 : lowVarIdx 3 a ≠ 6 := by
                  intro h; have ha5 : a = 5 := lowVarIdx_injective 3 h; subst ha5; exact absurd hlt (by decide)
                simp [show lowVarIdx 3 4 = 8 from rfl, hva6.symm] at h6
              · have hvb : lowVarIdx 3 b ≠ 8 := fun h ↦ hb4 (lowVarIdx_injective 3 h)
                simp [hva.symm, hvb.symm] at h8
            · rw [sq, hX2_11, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_right, mul_zero]
              intro hEq
              have h8 := congrArg (fun f : Fin 11 →₀ ℕ ↦ f 8) hEq
              have hva : lowVarIdx 3 a ≠ 8 := fun h ↦ ha4 (lowVarIdx_injective 3 h)
              simp [hva.symm] at h8
            · simp
          · intro h; exact False.elim (h (Finset.mem_univ 4))
        rw [hQ3_c]; ring
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc_P1, zero_add, hc_T2, hc_RHS] at hcm
      exact False.elim (hH45 ((mul_eq_zero.mp hcm).resolve_left (neg_ne_zero.mpr hc1)))

/-- **Complete Branch 4 (`E_bad4`):** combines `core_ebad4_canonical_decomp` with Subcases 4A, 4B, 4C
directly from the formal-series Case (b) equations on `core`! -/
theorem core_ebad4_kills_hess_or_deg2 [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    (hH55 : H 5 5 = 0) (hH66 : H 6 6 = 0)
    {Ψ : Fin 4 → Fin 7 → SerCore (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (coreJac c) i)
    (h2_dir : ∀ c (i : Fin 4), PowerSeries.coeff 2 (Ψ c (Fin.castAdd 3 i)) = 0)
    (h3_dir : ∀ c (i : Fin 4), PowerSeries.coeff 3 (Ψ c (Fin.castAdd 3 i)) = 0)
    (h2_lag : ∀ c (k : Fin 3), PowerSeries.coeff 2 (Ψ c (Fin.natAdd 4 k)) = lowerQuad H (upSolveFace c k))
    {P_r P_1 P_2 : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA_r : IsMultiaffine P_r) (hMA_1 : IsMultiaffine P_1)
    (hPr_hom : P_r.IsHomogeneous r) (hP1_hom : P_1.IsHomogeneous (r + 1)) (hP2_hom : P_2.IsHomogeneous (r + 2))
    (hPr_ne : P_r ≠ 0)
    (hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_r = 0)
    (hd5_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_r) = 0)
    (hd6_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_r) = 0)
    {U : Fin 3 → SerCore (Fin 11) K}
    (hU0 : ∀ c, PowerSeries.constantCoeff (U c) = 0)
    (hser_coeff1 : ∀ c : Fin 3, PowerSeries.coeff (r + 1) (MvPolynomial.aeval (Ψ c.succ) (P_r + P_1 + P_2)) =
      PowerSeries.coeff (r + 1) (U c * MvPolynomial.aeval (Ψ 0) (P_r + P_1 + P_2)))
    (hser_coeff2 : ∀ c : Fin 3, PowerSeries.coeff (r + 2) (MvPolynomial.aeval (Ψ c.succ) (P_r + P_1 + P_2)) =
      PowerSeries.coeff (r + 2) (U c * MvPolynomial.aeval (Ψ 0) (P_r + P_1 + P_2))) :
    (H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0) ∨
      (r = 2 ∧ ∃ c : K, c ≠ 0 ∧ P_r = C c * (X 6 - X 2) * (X 4 - X 5)) := by
  -- Canonical decomposition `P_r = (X 6 - X 2) * ((X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U_p)`.
  obtain ⟨S, T, U_p, hPr_eq, hMA_S, hMA_T, _, hS_vars, hT_vars, hU_vars⟩ :=
    core_ebad4_canonical_decomp hMA_r hzero2 hd5_J4 hd6_J4
  -- Helper: extract Order `r + 1` equation on face `c.succ` from `hser_coeff1 c`!
  have hvan_lt : ∀ (Q : MvPolynomial (Fin 7) K) (c : Fin 4) (d m : ℕ), Q.IsHomogeneous d → m < d →
      PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) Q) = 0 := by
    intro Q c d m hQ hm
    rw [Q.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hdeg := hQ (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [MvPolynomial.monomial_eq, map_mul (MvPolynomial.aeval (Ψ c)), aeval_C]
    have halg : algebraMap K (SerCore (Fin 11) K) (Q.coeff s) = PowerSeries.C (C (Q.coeff s)) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (SerCore (Fin 11) K)]; rfl
    rw [halg, PowerSeries.coeff_C_mul]
    have hprodF : MvPolynomial.aeval (Ψ c) (s.prod fun i e ↦ (X i : MvPolynomial (Fin 7) K) ^ e) =
        ∏ i : Fin 7, Ψ c i ^ s i := by
      dsimp only [Finsupp.prod]
      rw [map_prod, ← Finset.prod_subset (Finset.subset_univ s.support)]
      · refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, aeval_X]
      · intro i _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
    rw [hprodF]
    have hvan_p : ∀ (u : Finset (Fin 7)) (k : ℕ), k < ∑ i ∈ u, s i →
        PowerSeries.coeff k (∏ i ∈ u, Ψ c i ^ s i) = 0 := by
      intro u; induction u using Finset.induction_on with
      | empty => intro k hk; simp at hk
      | @insert a t hat ih =>
        intro k hk; rw [Finset.sum_insert hat] at hk
        rw [Finset.prod_insert hat, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 < s a
        · have hlt : ∀ (f : SerCore (Fin 11) K) (e n : ℕ), PowerSeries.constantCoeff f = 0 → n < e →
              PowerSeries.coeff n (f ^ e) = 0 := by
            intro f e; induction e with
            | zero => intro n _ hn; omega
            | succ e ihe =>
              intro n hf0 hn; rw [pow_succ, PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun q hq ↦ ?_
              have hqa := Finset.mem_antidiagonal.mp hq
              by_cases hq2 : q.2 = 0
              · rw [hq2, PowerSeries.coeff_zero_eq_constantCoeff, hf0, mul_zero]
              · rw [ihe q.1 hf0 (by omega), zero_mul]
          rw [hlt _ _ _ (h0 c a) hp1, zero_mul]
        · rw [ih p.2 (by omega), mul_zero]
    rw [hvan_p Finset.univ m (by omega), mul_zero]
  have hO_succ : ∀ c : Fin 3,
      MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) P_1 +
        (MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 P_r) * lowerQuad H (upSolveFace c.succ 0) +
         MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 5 P_r) * lowerQuad H (upSolveFace c.succ 1) +
         MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 6 P_r) * lowerQuad H (upSolveFace c.succ 2)) =
      PowerSeries.coeff 1 (U c) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r := by
    intro c
    have hc := hser_coeff1 c
    rw [map_add, map_add, map_add, map_add] at hc
    have h1c : (fun j ↦ PowerSeries.coeff 1 (Ψ c.succ j)) = jacLin (coreJac c.succ) := funext (h1 c.succ)
    have h10 : (fun j ↦ PowerSeries.coeff 1 (Ψ 0 j)) = jacLin (coreJac 0) := funext (h1 0)
    have hLr : PowerSeries.coeff (r + 1) (MvPolynomial.aeval (Ψ c.succ) P_r) =
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 P_r) * lowerQuad H (upSolveFace c.succ 0) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 5 P_r) * lowerQuad H (upSolveFace c.succ 1) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 6 P_r) * lowerQuad H (upSolveFace c.succ 2) := by
      rw [coeff_hom_succ_aeval_ser (h0 c.succ) hPr_hom, h1c]
      have hsum7 : ∀ f : Fin 7 → MvPolynomial (Fin 11) K,
          (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + (f 4 + f 5 + f 6) := fun f ↦ by
        simp [Fin.sum_univ_succ, add_assoc]
      rw [hsum7]
      have hq0 : PowerSeries.coeff 2 (Ψ c.succ 0) = 0 := h2_dir c.succ 0
      have hq1 : PowerSeries.coeff 2 (Ψ c.succ 1) = 0 := h2_dir c.succ 1
      have hq2 : PowerSeries.coeff 2 (Ψ c.succ 2) = 0 := h2_dir c.succ 2
      have hq3 : PowerSeries.coeff 2 (Ψ c.succ 3) = 0 := h2_dir c.succ 3
      have hq4 : PowerSeries.coeff 2 (Ψ c.succ 4) = lowerQuad H (upSolveFace c.succ 0) := h2_lag c.succ 0
      have hq5 : PowerSeries.coeff 2 (Ψ c.succ 5) = lowerQuad H (upSolveFace c.succ 1) := h2_lag c.succ 1
      have hq6 : PowerSeries.coeff 2 (Ψ c.succ 6) = lowerQuad H (upSolveFace c.succ 2) := h2_lag c.succ 2
      rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6]; simp only [mul_zero, add_zero, zero_add]
    have hL1 : PowerSeries.coeff (r + 1) (MvPolynomial.aeval (Ψ c.succ) P_1) =
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) P_1 := by
      rw [coeff_hom_aeval_ser (h0 c.succ) hP1_hom, h1c]
    have hL2 : PowerSeries.coeff (r + 1) (MvPolynomial.aeval (Ψ c.succ) P_2) = 0 :=
      hvan_lt P_2 c.succ (r + 2) (r + 1) hP2_hom (by omega)
    have hR : PowerSeries.coeff (r + 1) (U c * MvPolynomial.aeval (Ψ 0) (P_r + P_1 + P_2)) =
        PowerSeries.coeff 1 (U c) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r := by
      rw [map_add, map_add, PowerSeries.coeff_mul, Finset.sum_eq_single (1, r)]
      · rw [map_add, map_add, coeff_hom_aeval_ser (h0 0) hPr_hom, h10,
          hvan_lt P_1 0 (r + 1) r hP1_hom (by omega), hvan_lt P_2 0 (r + 2) r hP2_hom (by omega), add_zero, add_zero]
      · intro p hp hne
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hU0 c, zero_mul]
        · by_cases hp1' : p.1 = 1
          · exact False.elim (hne (Prod.ext hp1' (by omega)))
          · have hp2 : p.2 < r := by omega
            rw [map_add, map_add, hvan_lt P_r 0 r p.2 hPr_hom hp2,
              hvan_lt P_1 0 (r + 1) p.2 hP1_hom (by omega), hvan_lt P_2 0 (r + 2) p.2 hP2_hom (by omega),
              add_zero, add_zero, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
    rw [hLr, hL1, hL2, hR, add_zero] at hc
    linear_combination hc
  -- Helper: extract Order `r + 2` equation on face `c.succ` when `coeff 1 (U c) = 0` and `(∂_{4+k} P_r)(J_{c.succ}) = 0`!
  have hO_succ2 : ∀ (c : Fin 3),
      PowerSeries.coeff 1 (U c) = 0 →
      (∀ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv (Fin.natAdd 4 k) P_r) = 0) →
      MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) P_2 +
        (MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 P_1) * lowerQuad H (upSolveFace c.succ 0) +
         MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 5 P_1) * lowerQuad H (upSolveFace c.succ 1) +
         MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 6 P_1) * lowerQuad H (upSolveFace c.succ 2)) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 (pderiv 5 P_r)) *
          lowerQuad H (upSolveFace c.succ 0) * lowerQuad H (upSolveFace c.succ 1) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 (pderiv 6 P_r)) *
          lowerQuad H (upSolveFace c.succ 0) * lowerQuad H (upSolveFace c.succ 2) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 5 (pderiv 6 P_r)) *
          lowerQuad H (upSolveFace c.succ 1) * lowerQuad H (upSolveFace c.succ 2) =
        PowerSeries.coeff 2 (U c) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r := by
    intro c hU1 hpd0
    have hc := hser_coeff2 c
    rw [map_add, map_add, map_add, map_add] at hc
    have h1c : (fun j ↦ PowerSeries.coeff 1 (Ψ c.succ j)) = jacLin (coreJac c.succ) := funext (h1 c.succ)
    have h10 : (fun j ↦ PowerSeries.coeff 1 (Ψ 0 j)) = jacLin (coreJac 0) := funext (h1 0)
    have hLr : PowerSeries.coeff (r + 2) (MvPolynomial.aeval (Ψ c.succ) P_r) =
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 (pderiv 5 P_r)) *
          lowerQuad H (upSolveFace c.succ 0) * lowerQuad H (upSolveFace c.succ 1) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 (pderiv 6 P_r)) *
          lowerQuad H (upSolveFace c.succ 0) * lowerQuad H (upSolveFace c.succ 2) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 5 (pderiv 6 P_r)) *
          lowerQuad H (upSolveFace c.succ 1) * lowerQuad H (upSolveFace c.succ 2) := by
      rw [coeff_hom_succ_succ_aeval_ser_of_pderiv_zero (h0 c.succ) (h2_dir c.succ) (h3_dir c.succ) hMA_r hPr_hom
        (by simpa only [h1c] using hpd0)]
      simp only [h1c]
      have h4 : PowerSeries.coeff 2 (Ψ c.succ 4) = lowerQuad H (upSolveFace c.succ 0) := h2_lag c.succ 0
      have h5 : PowerSeries.coeff 2 (Ψ c.succ 5) = lowerQuad H (upSolveFace c.succ 1) := h2_lag c.succ 1
      have h6 : PowerSeries.coeff 2 (Ψ c.succ 6) = lowerQuad H (upSolveFace c.succ 2) := h2_lag c.succ 2
      rw [h4, h5, h6]
    have hL1 : PowerSeries.coeff (r + 2) (MvPolynomial.aeval (Ψ c.succ) P_1) =
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 P_1) * lowerQuad H (upSolveFace c.succ 0) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 5 P_1) * lowerQuad H (upSolveFace c.succ 1) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 6 P_1) * lowerQuad H (upSolveFace c.succ 2) := by
      rw [show r + 2 = (r + 1) + 1 from rfl, coeff_hom_succ_aeval_ser (h0 c.succ) hP1_hom, h1c]
      have hsum7 : ∀ f : Fin 7 → MvPolynomial (Fin 11) K,
          (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + (f 4 + f 5 + f 6) := fun f ↦ by
        simp [Fin.sum_univ_succ, add_assoc]
      rw [hsum7]
      have hq0 : PowerSeries.coeff 2 (Ψ c.succ 0) = 0 := h2_dir c.succ 0
      have hq1 : PowerSeries.coeff 2 (Ψ c.succ 1) = 0 := h2_dir c.succ 1
      have hq2 : PowerSeries.coeff 2 (Ψ c.succ 2) = 0 := h2_dir c.succ 2
      have hq3 : PowerSeries.coeff 2 (Ψ c.succ 3) = 0 := h2_dir c.succ 3
      have hq4 : PowerSeries.coeff 2 (Ψ c.succ 4) = lowerQuad H (upSolveFace c.succ 0) := h2_lag c.succ 0
      have hq5 : PowerSeries.coeff 2 (Ψ c.succ 5) = lowerQuad H (upSolveFace c.succ 1) := h2_lag c.succ 1
      have hq6 : PowerSeries.coeff 2 (Ψ c.succ 6) = lowerQuad H (upSolveFace c.succ 2) := h2_lag c.succ 2
      rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6]; simp only [mul_zero, add_zero, zero_add]
    have hL2 : PowerSeries.coeff (r + 2) (MvPolynomial.aeval (Ψ c.succ) P_2) =
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) P_2 := by
      rw [coeff_hom_aeval_ser (h0 c.succ) hP2_hom, h1c]
    have hR : PowerSeries.coeff (r + 2) (U c * MvPolynomial.aeval (Ψ 0) (P_r + P_1 + P_2)) =
        PowerSeries.coeff 2 (U c) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r := by
      rw [map_add, map_add, PowerSeries.coeff_mul, Finset.sum_eq_single (2, r)]
      · rw [map_add, map_add, coeff_hom_aeval_ser (h0 0) hPr_hom, h10,
          hvan_lt P_1 0 (r + 1) r hP1_hom (by omega), hvan_lt P_2 0 (r + 2) r hP2_hom (by omega), add_zero, add_zero]
      · intro p hp hne
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hU0 c, zero_mul]
        · by_cases hp1' : p.1 = 1
          · rw [hp1', hU1, zero_mul]
          · by_cases hp1'' : p.1 = 2
            · exact False.elim (hne (Prod.ext hp1'' (by omega)))
            · have hp2 : p.2 < r := by omega
              rw [map_add, map_add, hvan_lt P_r 0 r p.2 hPr_hom hp2,
                hvan_lt P_1 0 (r + 1) p.2 hP1_hom (by omega), hvan_lt P_2 0 (r + 2) p.2 hP2_hom (by omega),
                add_zero, add_zero, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
    rw [hLr, hL1, hL2, hR] at hc
    linear_combination hc
  -- Compute exact partials of `P_r` from `hPr_eq`!
  have hnot_vars : ∀ (F : MvPolynomial (Fin 7) K), (∀ i ∈ F.vars, i = 0 ∨ i = 1) →
      (3 : Fin 7) ∉ F.vars ∧ (4 : Fin 7) ∉ F.vars ∧ (5 : Fin 7) ∉ F.vars ∧ (6 : Fin 7) ∉ F.vars := fun F hF ↦
    ⟨fun h ↦ by rcases hF 3 h with h | h <;> exact absurd h (by decide),
     fun h ↦ by rcases hF 4 h with h | h <;> exact absurd h (by decide),
     fun h ↦ by rcases hF 5 h with h | h <;> exact absurd h (by decide),
     fun h ↦ by rcases hF 6 h with h | h <;> exact absurd h (by decide)⟩
  have hS356 : (3 : Fin 7) ∉ S.vars ∧ (5 : Fin 7) ∉ S.vars ∧ (6 : Fin 7) ∉ S.vars :=
    ⟨fun h ↦ by rcases hS_vars 3 h with h | h | h <;> exact absurd h (by decide),
     fun h ↦ by rcases hS_vars 5 h with h | h | h <;> exact absurd h (by decide),
     fun h ↦ by rcases hS_vars 6 h with h | h | h <;> exact absurd h (by decide)⟩
  have hpd6_Pr : pderiv 6 P_r = (X 5 - X 3) * S + (X 4 - X 3) * T + X 3 * (X 4 - X 5) * U_p := by
    rw [hPr_eq]
    simp [Derivation.leibniz, pderiv_X, pderiv_eq_zero_of_notMem_vars hS356.2.2,
      pderiv_eq_zero_of_notMem_vars (hnot_vars T hT_vars).2.2.2,
      pderiv_eq_zero_of_notMem_vars (hnot_vars U_p hU_vars).2.2.2]
  have hpd5_Pr : pderiv 5 P_r = (X 6 - X 2) * (S - X 3 * U_p) := by
    rw [hPr_eq]
    conv_lhs =>
      simp [Derivation.leibniz, pderiv_X, pderiv_eq_zero_of_notMem_vars hS356.2.1,
        pderiv_eq_zero_of_notMem_vars (hnot_vars T hT_vars).2.2.1,
        pderiv_eq_zero_of_notMem_vars (hnot_vars U_p hU_vars).2.2.1]
    ring
  have hpd4_Pr : pderiv 4 P_r = (X 6 - X 2) * ((X 5 - X 3) * pderiv 4 S + T + X 3 * U_p) := by
    rw [hPr_eq]
    conv_lhs =>
      simp [Derivation.leibniz, pderiv_X,
        pderiv_eq_zero_of_notMem_vars (hnot_vars T hT_vars).2.1,
        pderiv_eq_zero_of_notMem_vars (hnot_vars U_p hU_vars).2.1]
    ring
  have hpd45_Pr : pderiv 4 (pderiv 5 P_r) = (X 6 - X 2) * pderiv 4 S := by
    rw [hpd5_Pr]
    simp [Derivation.leibniz, pderiv_X, pderiv_eq_zero_of_notMem_vars (hnot_vars U_p hU_vars).2.1]
  have hpd46_Pr : pderiv 4 (pderiv 6 P_r) = (X 5 - X 3) * pderiv 4 S + T + X 3 * U_p := by
    rw [hpd6_Pr]
    simp [Derivation.leibniz, pderiv_X,
      pderiv_eq_zero_of_notMem_vars (hnot_vars T hT_vars).2.1,
      pderiv_eq_zero_of_notMem_vars (hnot_vars U_p hU_vars).2.1]
    ring
  have hpd56_Pr : pderiv 5 (pderiv 6 P_r) = S - X 3 * U_p := by
    rw [hpd6_Pr]
    simp [Derivation.leibniz, pderiv_X, pderiv_eq_zero_of_notMem_vars hS356.2.1,
      pderiv_eq_zero_of_notMem_vars (hnot_vars T hT_vars).2.2.1,
      pderiv_eq_zero_of_notMem_vars (hnot_vars U_p hU_vars).2.2.1]
    ring
  -- Check `6 ∈ P_r.vars` (since `pderiv 6 P_r ≠ 0` whenever `P_r ≠ 0`!) ⇒ `ell₄ = 0`!
  have h6_Pr : (6 : Fin 7) ∈ P_r.vars := by
    apply mem_vars_of_pderiv_ne_zero
    intro h0; apply hPr_ne; rw [hPr_eq, ← hpd6_Pr, h0, mul_zero]
  have hpd_J4 : ∀ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv (Fin.natAdd 4 k) P_r) = 0 := by
    intro k; fin_cases k
    · change MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 4 P_r) = 0
      rw [hpd4_Pr, map_mul, map_sub, aeval_X, aeval_X, jacLin_core_eq_X, jacLin_core_eq_X,
        show coreRen 3 6 = 9 from rfl, show coreRen 3 2 = 9 from rfl, sub_self, zero_mul]
    · exact hd5_J4
    · exact hd6_J4
  have hpd_J3 : ∀ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv (Fin.natAdd 4 k) P_r) = 0 := by
    intro k; fin_cases k
    · change MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 4 P_r) = 0
      rw [hpd4_Pr, map_mul, map_sub, aeval_X, aeval_X, jacLin_core_eq_X, jacLin_core_eq_X,
        show coreRen 2 6 = 8 from rfl, show coreRen 2 2 = 8 from rfl, sub_self, zero_mul]
    · change MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 5 P_r) = 0
      rw [hpd5_Pr, map_mul, map_sub, aeval_X, aeval_X, jacLin_core_eq_X, jacLin_core_eq_X,
        show coreRen 2 6 = 8 from rfl, show coreRen 2 2 = 8 from rfl, sub_self, zero_mul]
    · change MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv 6 P_r) = 0
      rw [hpd6_Pr]
      simp [map_add, map_mul, map_sub, jacLin_core_eq_X,
        show coreRen 2 3 = 10 from rfl, show coreRen 2 4 = 10 from rfl, show coreRen 2 5 = 10 from rfl]
  have hU1_3 : PowerSeries.coeff 1 (U 2) = 0 := by
    have hO4 := hO_succ 2
    rw [show (Fin.succ 2 : Fin 4) = 3 from rfl,
      show (4 : Fin 7) = Fin.natAdd 4 (0 : Fin 3) from rfl,
      show (5 : Fin 7) = Fin.natAdd 4 (1 : Fin 3) from rfl,
      show (6 : Fin 7) = Fin.natAdd 4 (2 : Fin 3) from rfl,
      hpd_J4 0, hpd_J4 1, hpd_J4 2, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero] at hO4
    exact eq_zero_of_mul_eq_notMem_vars hO4.symm (notMem_vars_aeval_core 3 P_1 8 (by decide))
      ((mem_vars_aeval_core0_iff P_r 6).mpr h6_Pr)
  -- Also `P_1(J₄) = 0` ⇒ `P_1(J₃) = 0` ⇒ `coeff 1 (U 1) = 0`!
  have hP1_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_1 = 0 := by
    have hO4 := hO_succ 2
    rw [show (Fin.succ 2 : Fin 4) = 3 from rfl, hU1_3, zero_mul,
      show (4 : Fin 7) = Fin.natAdd 4 (0 : Fin 3) from rfl,
      show (5 : Fin 7) = Fin.natAdd 4 (1 : Fin 3) from rfl,
      show (6 : Fin 7) = Fin.natAdd 4 (2 : Fin 3) from rfl,
      hpd_J4 0, hpd_J4 1, hpd_J4 2, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero] at hO4
    exact hO4
  have hU1_2 : PowerSeries.coeff 1 (U 1) = 0 := by
    have hO3 := hO_succ 1
    rw [show (Fin.succ 1 : Fin 4) = 2 from rfl,
      show (4 : Fin 7) = Fin.natAdd 4 (0 : Fin 3) from rfl,
      show (5 : Fin 7) = Fin.natAdd 4 (1 : Fin 3) from rfl,
      show (6 : Fin 7) = Fin.natAdd 4 (2 : Fin 3) from rfl,
      hpd_J3 0, hpd_J3 1, hpd_J3 2, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero,
      (aeval_core2_eq_zero_iff_core3 P_1).mpr hP1_J4] at hO3
    exact (mul_eq_zero.mp hO3.symm).resolve_right (mt (aeval_core0_eq_zero_iff P_r).mp hPr_ne)
  -- Dispatch into Subcases 4A, 4B, 4C!
  by_cases hTU : T = 0 ∧ U_p = 0
  · -- **Subcase 4A** (`T = U_p = 0`): `P_r = (X 6 - X 2) * (X 5 - X 3) * S`!
    rcases hTU with ⟨hT0, hU0p⟩
    have hPr_4A : P_r = (X 6 - X 2) * (X 5 - X 3) * S := by rw [hPr_eq, hT0, hU0p]; ring
    have hS_ne : S ≠ 0 := fun hS0 ↦ hPr_ne (by rw [hPr_4A, hS0, mul_zero])
    have hpd_J2 : ∀ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv (Fin.natAdd 4 k) P_r) = 0 := by
      intro k; fin_cases k
      · change MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 4 P_r) = 0
        rw [hpd4_Pr, map_mul, map_sub, aeval_X, aeval_X, jacLin_core_eq_X, jacLin_core_eq_X,
          show coreRen 1 6 = 8 from rfl, show coreRen 1 2 = 8 from rfl, sub_self, zero_mul]
      · change MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 5 P_r) = 0
        rw [hpd5_Pr, map_mul, map_sub, aeval_X, aeval_X, jacLin_core_eq_X, jacLin_core_eq_X,
          show coreRen 1 6 = 8 from rfl, show coreRen 1 2 = 8 from rfl, sub_self, zero_mul]
      · change MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 6 P_r) = 0
        rw [hpd6_Pr, hT0, hU0p]
        simp [map_mul, map_sub, jacLin_core_eq_X,
          show coreRen 1 5 = 9 from rfl, show coreRen 1 3 = 9 from rfl]
    have hO2_1 := hO_succ 0
    rw [show (Fin.succ 0 : Fin 4) = 1 from rfl,
      show (4 : Fin 7) = Fin.natAdd 4 (0 : Fin 3) from rfl,
      show (5 : Fin 7) = Fin.natAdd 4 (1 : Fin 3) from rfl,
      show (6 : Fin 7) = Fin.natAdd 4 (2 : Fin 3) from rfl,
      hpd_J2 0, hpd_J2 1, hpd_J2 2, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero,
      hPr_4A] at hO2_1
    -- `coeff 1 (U 0) = 0` from `hO2_1` (`7 ∉ J₂` while `7 ∈ P(J₁)`):
    have hU1_1 : PowerSeries.coeff 1 (U 0) = 0 := by
      have h7_SJ1 : (7 : Fin 11) ∉ (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) S).vars := by
        intro hm; rcases hS_vars 3 ((mem_vars_aeval_core0_iff S 3).mp hm) with h | h | h <;> exact absurd h (by decide)
      have h7_PJ1 : (7 : Fin 11) ∈ (MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) ((X 6 - X 2) * (X 5 - X 3) * S)).vars := by
        apply mem_vars_of_pderiv_ne_zero
        simp only [map_mul, map_sub, aeval_X, jacLin_core_eq_X,
          show coreRen 0 6 = 8 from rfl, show coreRen 0 2 = 6 from rfl,
          show coreRen 0 5 = 9 from rfl, show coreRen 0 3 = 7 from rfl]
        rw [Derivation.leibniz, pderiv_eq_zero_of_notMem_vars h7_SJ1, Derivation.leibniz,
          show pderiv (7 : Fin 11) (X 8 - X 6 : MvPolynomial (Fin 11) K) = 0 from by simp [pderiv_X],
          show pderiv (7 : Fin 11) (X 9 - X 7 : MvPolynomial (Fin 11) K) = -1 from by simp [pderiv_X]]
        simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_neg, mul_one, neg_ne_zero]
        refine mul_ne_zero (mt (aeval_core0_eq_zero_iff S).mp hS_ne) ?_
        intro h0; have := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 8 1)) h0
        simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
      exact eq_zero_of_mul_eq_notMem_vars hO2_1.symm (notMem_vars_aeval_core 1 P_1 7 (by decide)) h7_PJ1
    have hO2_2 := hO_succ2 0 hU1_1 hpd_J2
    have hO3_2 := hO_succ2 1 hU1_2 hpd_J3
    have hO4_2 := hO_succ2 2 hU1_3 hpd_J4
    have h45_0 : ∀ c : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 (pderiv 5 P_r)) = 0 := by
      intro c; rw [hpd45_Pr]; fin_cases c <;>
        simp [map_mul, map_sub, jacLin_core_eq_X, coreRen]
    have h46_0 : ∀ c : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 (pderiv 6 P_r)) = 0 := by
      intro c; rw [hpd46_Pr, hT0, hU0p]; fin_cases c <;>
        simp [map_mul, map_sub, jacLin_core_eq_X, coreRen]
    have h56_S : pderiv 5 (pderiv 6 P_r) = S := by rw [hpd56_Pr, hU0p]; ring
    rw [h45_0 0, h46_0 0, show (Fin.succ 0 : Fin 4) = 1 from rfl, upSolveFace_c1.1, upSolveFace_c1.2.1, upSolveFace_c1.2.2,
      h56_S, hPr_4A] at hO2_2
    rw [h45_0 1, h46_0 1, show (Fin.succ 1 : Fin 4) = 2 from rfl, upSolveFace_c2.1, upSolveFace_c2.2.1, upSolveFace_c2.2.2,
      h56_S, hPr_4A] at hO3_2
    rw [h45_0 2, h46_0 2, show (Fin.succ 2 : Fin 4) = 3 from rfl, upSolveFace_c3.1, upSolveFace_c3.2.1, upSolveFace_c3.2.2,
      h56_S, hPr_4A] at hO4_2
    simp only [zero_mul, add_zero] at hO2_2 hO3_2 hO4_2
    exact Or.inl (core_ebad4_subcase4A_kills_hess hSym hH55 hMA_S hMA_1 hS_ne hS_vars hO2_1 hO2_2 hO3_2 hO4_2)
  · -- `(T, U_p) ≠ (0, 0)`: split on `3 ∈ P_r.vars` (Subcase 4B) vs `3 ∉ P_r.vars` (Subcase 4C)!
    have hTU_or : T ≠ 0 ∨ U_p ≠ 0 := by tauto
    by_cases h3P : (3 : Fin 7) ∈ P_r.vars
    · -- **Subcase 4B**:
      have hO2_1 := hO_succ 0
      rw [show (Fin.succ 0 : Fin 4) = 1 from rfl, upSolveFace_c1.1, upSolveFace_c1.2.1, upSolveFace_c1.2.2] at hO2_1
      have hd4_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 4 P_r) = 0 := by
        rw [hpd4_Pr]; simp [map_mul, map_sub, jacLin_core_eq_X, coreRen]
      have hd5_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 5 P_r) = 0 := by
        rw [hpd5_Pr]; simp [map_mul, map_sub, jacLin_core_eq_X, coreRen]
      rw [hd4_J2, hd5_J2, zero_mul, zero_mul, zero_add, zero_add, hpd6_Pr, hPr_eq] at hO2_1
      have hO4_2 := hO_succ2 2 hU1_3 hpd_J4
      rw [show (Fin.succ 2 : Fin 4) = 3 from rfl, upSolveFace_c3.1, upSolveFace_c3.2.1, upSolveFace_c3.2.2] at hO4_2
      have h45_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 4 (pderiv 5 P_r)) = 0 := by
        rw [hpd45_Pr]; simp [map_mul, map_sub, jacLin_core_eq_X, coreRen]
      have h46_J4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 4 (pderiv 6 P_r)) =
          MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (T + X 3 * U_p) := by
        rw [hpd46_Pr]
        simp [map_add, map_mul, map_sub, jacLin_core_eq_X,
          show coreRen 3 5 = 10 from rfl, show coreRen 3 3 = 10 from rfl]
      rw [h45_J4, zero_mul, zero_mul, add_zero, h46_J4, hpd56_Pr, hPr_eq] at hO4_2
      exact Or.inl (core_ebad4_subcase4B_kills_hess hSym hH66 hS_vars hT_vars hU_vars hTU_or
        (hPr_eq ▸ h3P) hO2_1 hO4_2)
    · -- **Subcase 4C** (`3 ∉ P_r.vars`): forces `U_p = 0` and `S = -T`!
      have hd3_0 : pderiv 3 P_r = 0 := pderiv_eq_zero_of_notMem_vars h3P
      have hd3_eq : pderiv 3 P_r = (X 6 - X 2) * (-S - T + (X 4 - X 5) * U_p) := by
        rw [hPr_eq]
        conv_lhs =>
          simp [Derivation.leibniz, pderiv_X, pderiv_eq_zero_of_notMem_vars hS356.1,
            pderiv_eq_zero_of_notMem_vars (hnot_vars T hT_vars).1,
            pderiv_eq_zero_of_notMem_vars (hnot_vars U_p hU_vars).1]
        ring
      rw [hd3_eq] at hd3_0
      have h62_ne : (X 6 - X 2 : MvPolynomial (Fin 7) K) ≠ 0 := fun h0 ↦ by
        have := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff (Finsupp.single 6 1)) h0
        simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
      have hSTU_0 : -S - T + (X 4 - X 5) * U_p = 0 := (mul_eq_zero.mp hd3_0).resolve_left h62_ne
      have hU0p : U_p = 0 := by
        have hd5 := congrArg (pderiv (5 : Fin 7)) hSTU_0
        rw [map_add, map_sub, map_neg, map_zero, pderiv_eq_zero_of_notMem_vars hS356.2.1,
          pderiv_eq_zero_of_notMem_vars (hnot_vars T hT_vars).2.2.1, Derivation.leibniz,
          pderiv_eq_zero_of_notMem_vars (hnot_vars U_p hU_vars).2.2.1,
          show pderiv (5 : Fin 7) (X 4 - X 5 : MvPolynomial (Fin 7) K) = -1 from by simp [pderiv_X]] at hd5
        simp only [smul_eq_mul, neg_zero, sub_zero, zero_add, mul_zero, mul_neg, mul_one, neg_eq_zero] at hd5
        exact hd5
      have hS_neg : S = -T := by rw [hU0p, mul_zero, add_zero] at hSTU_0; linear_combination -hSTU_0
      have hT_ne : T ≠ 0 := by rcases hTU_or with ht | hu; exact ht; exact False.elim (hu hU0p)
      have hPr_4C : P_r = (X 6 - X 2) * (X 4 - X 5) * T := by rw [hPr_eq, hU0p, hS_neg]; ring
      have hO2_1 := hO_succ 0
      rw [show (Fin.succ 0 : Fin 4) = 1 from rfl, upSolveFace_c1.1, upSolveFace_c1.2.1, upSolveFace_c1.2.2] at hO2_1
      have hd4_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 4 P_r) = 0 := by
        rw [hpd4_Pr]; simp [map_mul, map_sub, jacLin_core_eq_X, coreRen]
      have hd5_J2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv 5 P_r) = 0 := by
        rw [hpd5_Pr]; simp [map_mul, map_sub, jacLin_core_eq_X, coreRen]
      have hpd6_4C : pderiv 6 P_r = (X 4 - X 5) * T := by rw [hpd6_Pr, hU0p, hS_neg]; ring
      rw [hd4_J2, hd5_J2, zero_mul, zero_mul, zero_add, zero_add, hpd6_4C, hPr_4C] at hO2_1
      have hO3_2 := hO_succ2 1 hU1_2 hpd_J3
      have hO4_2 := hO_succ2 2 hU1_3 hpd_J4
      have h45_0 : pderiv 4 (pderiv 5 P_r) = 0 := by
        rw [hpd45_Pr, hS_neg, map_neg, pderiv_eq_zero_of_notMem_vars (hnot_vars T hT_vars).2.1, neg_zero, mul_zero]
      have h46_T : pderiv 4 (pderiv 6 P_r) = T := by
        rw [hpd46_Pr, hS_neg, hU0p, map_neg, pderiv_eq_zero_of_notMem_vars (hnot_vars T hT_vars).2.1]; ring
      have h56_negT : pderiv 5 (pderiv 6 P_r) = -T := by rw [hpd56_Pr, hS_neg, hU0p]; ring
      rw [show (Fin.succ 1 : Fin 4) = 2 from rfl, upSolveFace_c2.1, upSolveFace_c2.2.1, upSolveFace_c2.2.2,
        h45_0, map_zero, zero_mul, zero_mul, add_zero, h46_T, h56_negT, hPr_4C] at hO3_2
      rw [show (Fin.succ 2 : Fin 4) = 3 from rfl, upSolveFace_c3.1, upSolveFace_c3.2.1, upSolveFace_c3.2.2,
        h45_0, map_zero, zero_mul, zero_mul, add_zero, h46_T, h56_negT, hPr_4C] at hO4_2
      rcases core_ebad4_subcase4C_kills_hess_or_deg2 hSym hH55 hH66 hMA_T hMA_1 hT_ne hT_vars
        (hPr_4C ▸ hPr_hom) hO2_1 hO3_2 hO4_2 with hkill | ⟨hr2, c, hc_ne, hline⟩
      · exact Or.inl hkill
      · exact Or.inr ⟨hr2, c, hc_ne, by rw [hPr_4C]; exact hline⟩

/-- Any degree-1 homogeneous polynomial in `Fin 11` is `linForm11` of its linear coefficients. -/
private theorem eq_linForm11_of_isHomogeneous_one {L : MvPolynomial (Fin 11) K}
    (hL : L.IsHomogeneous 1) :
    L = linForm11 (fun j ↦ L.coeff (Finsupp.single j 1)) := by
  ext d
  dsimp only [linForm11]
  rw [MvPolynomial.coeff_sum]
  by_cases hsum : (Finsupp.weight (1 : Fin 11 → ℕ)) d = 1
  · rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hsum
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hsum
    have hex : ∃ j : Fin 11, d = Finsupp.single j 1 := by
      have hne : d ≠ 0 := fun h0 ↦ by simp [h0] at hsum
      rcases Finsupp.support_nonempty_iff.mpr hne with ⟨j, hj⟩
      have hdj_pos : 1 ≤ d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hdj_le : d j ≤ ∑ i : Fin 11, d i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hdj_eq : d j = 1 := by omega
      refine ⟨j, ?_⟩
      ext i
      by_cases hij : i = j
      · subst hij; simp [hdj_eq]
      · rw [Finsupp.single_eq_of_ne hij]
        by_contra hdi
        have h2 : d j + d i ≤ ∑ k : Fin 11, d k := by
          have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ j)
          have hle : d i ≤ ∑ k ∈ Finset.univ.erase j, d k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
          omega
        omega
    rcases hex with ⟨j, rfl⟩
    rw [Finset.sum_eq_single j]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro k _ hkj; simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hkj]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  · have hLd : L.coeff d = 0 := by by_contra hnz; exact hsum (hL hnz)
    rw [hLd]; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with heq
    · subst heq; exact False.elim (hsum (by simp [Finsupp.weight_apply]))
    · simp

private theorem isMultiaffine_homogeneousComponent {P : MvPolynomial (Fin 7) K}
    (hMA : IsMultiaffine P) (k : ℕ) : IsMultiaffine (P.homogeneousComponent k) := fun i ↦ by
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  have hd' : d ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
    split_ifs at hd
    · exact MvPolynomial.mem_support_iff.mpr hd
    · exact False.elim (hd rfl)
  exact MvPolynomial.degreeOf_le_iff.mp (hMA i) d hd'

private theorem sum_homogeneousComponent_fin7_multiaffine {P : MvPolynomial (Fin 7) K}
    (hMA : IsMultiaffine P) :
    P = ∑ k ∈ Finset.range 8, P.homogeneousComponent k := by
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d ∈ P.support
  · have hdeg : d.degree < 8 := by
      rw [Finsupp.degree_apply]
      have hle : ∑ i ∈ d.support, d i ≤ ∑ _i ∈ d.support, 1 :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.degreeOf_le_iff.mp (hMA i) d hd
      have hcard : d.support.card ≤ 7 := by
        have := Finset.card_le_univ d.support; simpa using this
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
      omega
    rw [Finset.sum_eq_single d.degree]
    · rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl]
    · intro k _ hkd; rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right (Ne.symm hkd)]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hdeg))
  · rw [MvPolynomial.notMem_support_iff.mp hd]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs <;> [exact MvPolynomial.notMem_support_iff.mp hd; rfl]

/-- **Theorem 5 (Single-Member All-Unusable Classification on `core`):**
For EVERY nonzero multiaffine formal-series Case (b) solution `A` on `core` with `A₀ = 0`,
if `r ≥ 1` is the minimal nonzero homogeneous degree of `A`, then EITHER
`H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0` OR `r = 2` and the leading form `A₂` lies on the
unique 1-dimensional line `span((X 6 - X 2) * (X 4 - X 5))`. -/
theorem theorem5_core_caseB_all_unusable_single [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    (hH55 : H 5 5 = 0) (hH66 : H 6 6 = 0)
    {Ψ : Fin 4 → Fin 7 → SerCore (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (coreJac c) i)
    (h2_dir : ∀ c (i : Fin 4), PowerSeries.coeff 2 (Ψ c (Fin.castAdd 3 i)) = 0)
    (h3_dir : ∀ c (i : Fin 4), PowerSeries.coeff 3 (Ψ c (Fin.castAdd 3 i)) = 0)
    (h2_lag : ∀ c (k : Fin 3), PowerSeries.coeff 2 (Ψ c (Fin.natAdd 4 k)) = lowerQuad H (upSolveFace c k))
    {U : Fin 3 → SerCore (Fin 11) K}
    (hU0 : ∀ c, PowerSeries.constantCoeff (U c) = 0)
    (hU1_hom : ∀ c, (PowerSeries.coeff 1 (U c)).IsHomogeneous 1)
    {A : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine A)
    {r : ℕ} (hr_pos : 1 ≤ r)
    (hmin : ∀ k < r, A.homogeneousComponent k = 0)
    (hPr_ne : A.homogeneousComponent r ≠ 0)
    (hser : ∀ c : Fin 3, MvPolynomial.aeval (Ψ c.succ) A = U c * MvPolynomial.aeval (Ψ 0) A) :
    (H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0) ∨
      (r = 2 ∧ ∃ c : K, c ≠ 0 ∧ A.homogeneousComponent 2 = C c * (X 6 - X 2) * (X 4 - X 5)) := by
  let P_r := A.homogeneousComponent r
  let P_1 := A.homogeneousComponent (r + 1)
  let P_2 := A.homogeneousComponent (r + 2)
  have hMA_r : IsMultiaffine P_r := isMultiaffine_homogeneousComponent hMA r
  have hMA_1 : IsMultiaffine P_1 := isMultiaffine_homogeneousComponent hMA (r + 1)
  have hPr_hom : P_r.IsHomogeneous r := MvPolynomial.homogeneousComponent_isHomogeneous r A
  have hP1_hom : P_1.IsHomogeneous (r + 1) := MvPolynomial.homogeneousComponent_isHomogeneous (r + 1) A
  have hP2_hom : P_2.IsHomogeneous (r + 2) := MvPolynomial.homogeneousComponent_isHomogeneous (r + 2) A
  -- Vanishing of low-order series coefficients for homogeneous polynomials.
  have hvan_lt : ∀ (Q : MvPolynomial (Fin 7) K) (c : Fin 4) (d m : ℕ), Q.IsHomogeneous d → m < d →
      PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) Q) = 0 := by
    intro Q c d m hQ hm
    rw [Q.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hdeg := hQ (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [MvPolynomial.monomial_eq, map_mul (MvPolynomial.aeval (Ψ c)), aeval_C]
    have halg : algebraMap K (SerCore (Fin 11) K) (Q.coeff s) = PowerSeries.C (C (Q.coeff s)) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (SerCore (Fin 11) K)]; rfl
    rw [halg, PowerSeries.coeff_C_mul]
    have hprodF : MvPolynomial.aeval (Ψ c) (s.prod fun i e ↦ (X i : MvPolynomial (Fin 7) K) ^ e) =
        ∏ i : Fin 7, Ψ c i ^ s i := by
      dsimp only [Finsupp.prod]
      rw [map_prod, ← Finset.prod_subset (Finset.subset_univ s.support)]
      · refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, aeval_X]
      · intro i _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
    rw [hprodF]
    have hvan_p : ∀ (u : Finset (Fin 7)) (k : ℕ), k < ∑ i ∈ u, s i →
        PowerSeries.coeff k (∏ i ∈ u, Ψ c i ^ s i) = 0 := by
      intro u; induction u using Finset.induction_on with
      | empty => intro k hk; simp at hk
      | @insert a t hat ih =>
        intro k hk; rw [Finset.sum_insert hat] at hk
        rw [Finset.prod_insert hat, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 < s a
        · have hlt : ∀ (f : SerCore (Fin 11) K) (e n : ℕ), PowerSeries.constantCoeff f = 0 → n < e →
              PowerSeries.coeff n (f ^ e) = 0 := by
            intro f e; induction e with
            | zero => intro n _ hn; omega
            | succ e ihe =>
              intro n hf0 hn; rw [pow_succ, PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun q hq ↦ ?_
              have hqa := Finset.mem_antidiagonal.mp hq
              by_cases hq2 : q.2 = 0
              · rw [hq2, PowerSeries.coeff_zero_eq_constantCoeff, hf0, mul_zero]
              · rw [ihe q.1 hf0 (by omega), zero_mul]
          rw [hlt _ _ _ (h0 c a) hp1, zero_mul]
        · rw [ih p.2 (by omega), mul_zero]
    rw [hvan_p Finset.univ m (by omega), mul_zero]
  -- Truncation identity: for any `m ≤ r + 2`, `coeff m (aeval (Ψ c) A) = coeff m (aeval (Ψ c) (P_r + P_1 + P_2))`!
  have htrunc : ∀ (c : Fin 4) (m : ℕ), m ≤ r + 2 →
      PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) A) =
      PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) (P_r + P_1 + P_2)) := by
    intro c m hm
    have hA_eq : A = P_r + P_1 + P_2 + ∑ k ∈ (Finset.range 8).filter (fun k ↦ r + 3 ≤ k), A.homogeneousComponent k := by
      conv_lhs => rw [sum_homogeneousComponent_fin7_multiaffine hMA]
      have hgt7 : ∀ k ≥ 8, A.homogeneousComponent k = 0 := fun k hk ↦ by
        ext d; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hkd
        · by_contra hnz
          have hle : ∑ i ∈ d.support, d i ≤ ∑ _i ∈ d.support, 1 :=
            Finset.sum_le_sum fun i _ ↦
              MvPolynomial.degreeOf_le_iff.mp (hMA i) d (MvPolynomial.mem_support_iff.mpr hnz)
          have hcard : d.support.card ≤ 7 := by
            have := Finset.card_le_univ d.support; simpa using this
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
          rw [Finsupp.degree_apply] at hkd
          omega
        · rfl
      have hsplit : ∀ k ∈ Finset.range 8,
          A.homogeneousComponent k =
          (if k = r then P_r else 0) + (if k = r + 1 then P_1 else 0) +
          (if k = r + 2 then P_2 else 0) + (if r + 3 ≤ k then A.homogeneousComponent k else 0) := by
        intro k _
        by_cases hkr : k < r
        · rw [hmin k hkr, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]; simp
        · by_cases h0' : k = r
          · subst h0'; simp [P_r]
          · by_cases h1' : k = r + 1
            · subst h1'; simp [P_1]
            · by_cases h2' : k = r + 2
              · subst h2'; simp [P_2]
              · have hge : r + 3 ≤ k := by omega
                simp [h0', h1', h2', hge]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_filter]
      have hsum_ite : ∀ (n : ℕ) (X_ : MvPolynomial (Fin 7) K), (n ≥ 8 → X_ = 0) →
          (∑ k ∈ Finset.range 8, if k = n then X_ else 0) = X_ := by
        intro n X_ hge8
        by_cases hn8 : n < 8
        · rw [Finset.sum_ite_eq' (Finset.range 8) n (fun _ ↦ X_), ite_eq_left (Finset.mem_range.mpr hn8)]
        · rw [hge8 (by omega), Finset.sum_eq_zero (fun k _ ↦ by split_ifs <;> rfl)]
      rw [hsum_ite r P_r (fun h ↦ hgt7 r h), hsum_ite (r + 1) P_1 (fun h ↦ hgt7 (r + 1) h),
        hsum_ite (r + 2) P_2 (fun h ↦ hgt7 (r + 2) h)]
    conv_lhs => rw [hA_eq, map_add, map_add, map_sum, map_sum]
    have htail0 : ∑ k ∈ (Finset.range 8).filter (fun k ↦ r + 3 ≤ k),
        PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) (A.homogeneousComponent k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk3 : r + 3 ≤ k := (Finset.mem_filter.mp hk).2
      exact hvan_lt (A.homogeneousComponent k) c k m (MvPolynomial.homogeneousComponent_isHomogeneous k A) (by omega)
    rw [htail0, add_zero]
  -- Same truncation for `U c * aeval (Ψ 0) A` at `m ≤ r + 2`!
  have htrunc_U : ∀ (c : Fin 3) (m : ℕ), m ≤ r + 2 →
      PowerSeries.coeff m (U c * MvPolynomial.aeval (Ψ 0) A) =
      PowerSeries.coeff m (U c * MvPolynomial.aeval (Ψ 0) (P_r + P_1 + P_2)) := by
    intro c m hm
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hadd := Finset.mem_antidiagonal.mp hp
    rw [htrunc 0 p.2 (by omega)]
  have hser_c1 : ∀ c : Fin 3, PowerSeries.coeff (r + 1) (MvPolynomial.aeval (Ψ c.succ) (P_r + P_1 + P_2)) =
      PowerSeries.coeff (r + 1) (U c * MvPolynomial.aeval (Ψ 0) (P_r + P_1 + P_2)) := fun c ↦ by
    rw [← htrunc c.succ (r + 1) (by omega), ← htrunc_U c (r + 1) (by omega), hser c]
  have hser_c2 : ∀ c : Fin 3, PowerSeries.coeff (r + 2) (MvPolynomial.aeval (Ψ c.succ) (P_r + P_1 + P_2)) =
      PowerSeries.coeff (r + 2) (U c * MvPolynomial.aeval (Ψ 0) (P_r + P_1 + P_2)) := fun c ↦ by
    rw [← htrunc c.succ (r + 2) (by omega), ← htrunc_U c (r + 2) (by omega), hser c]
  -- Extract Order `r` vanishing: `P_r(J₂) = 0`!
  have hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_r = 0 := by
    have hc := congrArg (PowerSeries.coeff r) (hser 0)
    rw [show (Fin.succ 0 : Fin 4) = 1 from rfl, htrunc 1 r (by omega), htrunc_U 0 r (by omega),
      map_add, map_add, map_add, map_add] at hc
    have h11 : (fun j ↦ PowerSeries.coeff 1 (Ψ 1 j)) = jacLin (coreJac 1) := funext (h1 1)
    rw [coeff_hom_aeval_ser (h0 1) hPr_hom, h11,
      hvan_lt P_1 1 (r + 1) r hP1_hom (by omega), hvan_lt P_2 1 (r + 2) r hP2_hom (by omega),
      add_zero, add_zero] at hc
    have hR0 : PowerSeries.coeff r (U 0 * MvPolynomial.aeval (Ψ 0) (P_r + P_1 + P_2)) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hU0 0, zero_mul]
      · rw [map_add, map_add, map_add, map_add,
          hvan_lt P_r 0 r p.2 hPr_hom (by omega), hvan_lt P_1 0 (r + 1) p.2 hP1_hom (by omega),
          hvan_lt P_2 0 (r + 2) p.2 hP2_hom (by omega), add_zero, add_zero, mul_zero]
    rw [hR0] at hc; exact hc
  -- Extract Order `r + 1` on Faces 2, 3, 4 with `linForm11 e_c`!
  let e : Fin 3 → Fin 11 → K := fun c j ↦ (PowerSeries.coeff 1 (U c)).coeff (Finsupp.single j 1)
  have hO_succ : ∀ c : Fin 3,
      MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) P_1 +
        (MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 P_r) * lowerQuad H (upSolveFace c.succ 0) +
         MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 5 P_r) * lowerQuad H (upSolveFace c.succ 1) +
         MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 6 P_r) * lowerQuad H (upSolveFace c.succ 2)) =
      linForm11 (e c) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r := by
    intro c
    have hc := hser_c1 c
    rw [map_add, map_add, map_add, map_add] at hc
    have h1c : (fun j ↦ PowerSeries.coeff 1 (Ψ c.succ j)) = jacLin (coreJac c.succ) := funext (h1 c.succ)
    have h10 : (fun j ↦ PowerSeries.coeff 1 (Ψ 0 j)) = jacLin (coreJac 0) := funext (h1 0)
    have hLr : PowerSeries.coeff (r + 1) (MvPolynomial.aeval (Ψ c.succ) P_r) =
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 4 P_r) * lowerQuad H (upSolveFace c.succ 0) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 5 P_r) * lowerQuad H (upSolveFace c.succ 1) +
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) (pderiv 6 P_r) * lowerQuad H (upSolveFace c.succ 2) := by
      rw [coeff_hom_succ_aeval_ser (h0 c.succ) hPr_hom, h1c]
      have hsum7 : ∀ f : Fin 7 → MvPolynomial (Fin 11) K,
          (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + (f 4 + f 5 + f 6) := fun f ↦ by
        simp [Fin.sum_univ_succ, add_assoc]
      rw [hsum7]
      have hq0 : PowerSeries.coeff 2 (Ψ c.succ 0) = 0 := h2_dir c.succ 0
      have hq1 : PowerSeries.coeff 2 (Ψ c.succ 1) = 0 := h2_dir c.succ 1
      have hq2 : PowerSeries.coeff 2 (Ψ c.succ 2) = 0 := h2_dir c.succ 2
      have hq3 : PowerSeries.coeff 2 (Ψ c.succ 3) = 0 := h2_dir c.succ 3
      have hq4 : PowerSeries.coeff 2 (Ψ c.succ 4) = lowerQuad H (upSolveFace c.succ 0) := h2_lag c.succ 0
      have hq5 : PowerSeries.coeff 2 (Ψ c.succ 5) = lowerQuad H (upSolveFace c.succ 1) := h2_lag c.succ 1
      have hq6 : PowerSeries.coeff 2 (Ψ c.succ 6) = lowerQuad H (upSolveFace c.succ 2) := h2_lag c.succ 2
      rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6]; simp only [mul_zero, add_zero, zero_add]
    have hL1 : PowerSeries.coeff (r + 1) (MvPolynomial.aeval (Ψ c.succ) P_1) =
        MvPolynomial.aeval (jacLin (coreJac (K := K) c.succ)) P_1 := by
      rw [coeff_hom_aeval_ser (h0 c.succ) hP1_hom, h1c]
    have hL2 : PowerSeries.coeff (r + 1) (MvPolynomial.aeval (Ψ c.succ) P_2) = 0 :=
      hvan_lt P_2 c.succ (r + 2) (r + 1) hP2_hom (by omega)
    have hR : PowerSeries.coeff (r + 1) (U c * MvPolynomial.aeval (Ψ 0) (P_r + P_1 + P_2)) =
        linForm11 (e c) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r := by
      rw [map_add, map_add, PowerSeries.coeff_mul, Finset.sum_eq_single (1, r)]
      · rw [map_add, map_add, coeff_hom_aeval_ser (h0 0) hPr_hom, h10,
          hvan_lt P_1 0 (r + 1) r hP1_hom (by omega), hvan_lt P_2 0 (r + 2) r hP2_hom (by omega),
          add_zero, add_zero, ← eq_linForm11_of_isHomogeneous_one (hU1_hom c)]
      · intro p hp hne
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hU0 c, zero_mul]
        · by_cases hp1' : p.1 = 1
          · exact False.elim (hne (Prod.ext hp1' (by omega)))
          · have hp2 : p.2 < r := by omega
            rw [map_add, map_add, hvan_lt P_r 0 r p.2 hPr_hom hp2,
              hvan_lt P_1 0 (r + 1) p.2 hP1_hom (by omega), hvan_lt P_2 0 (r + 2) p.2 hP2_hom (by omega),
              add_zero, add_zero, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
    rw [hLr, hL1, hL2, hR, add_zero] at hc
    linear_combination hc
  -- Convert `hO_succ` to `∑ k : Fin 3` form expected by Branches 1, 2, 3!
  have hO2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) P_1 +
      ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) (pderiv (Fin.natAdd 4 k) P_r) *
        lowerQuad H (upSolveFace 1 k) =
      linForm11 (e 0) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r := by
    rw [sum3_up_core]; exact hO_succ 0
  have hO3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) P_1 +
      ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) (pderiv (Fin.natAdd 4 k) P_r) *
        lowerQuad H (upSolveFace 2 k) =
      linForm11 (e 1) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r := by
    rw [sum3_up_core]; exact hO_succ 1
  have hO4 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) P_1 +
      ∑ k : Fin 3, MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv (Fin.natAdd 4 k) P_r) *
        lowerQuad H (upSolveFace 3 k) =
      linForm11 (e 2) * MvPolynomial.aeval (jacLin (coreJac (K := K) 0)) P_r := by
    rw [sum3_up_core]; exact hO_succ 2
  -- Note `hr_pos` guarantees `r ≥ 1` (not even needed for the 4 branches, kept for clarity!).
  have _ := hr_pos
  -- Dispatch the 4 Branches (`hd5_J4`, `hd6_J4`)!
  by_cases hd5 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 5 P_r) ≠ 0
  · by_cases hd6 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_r) ≠ 0
    · -- Branch 1!
      exact Or.inl (core_ann_imJ2_branch1_kills_hess hSym hzero2 hd5 hd6 hO3 hO4)
    · -- Branch 2!
      push Not at hd6
      exact Or.inl (core_ann_imJ2_branch2_kills_hess hSym hH66 hMA_r hzero2 hd5 hd6 hO3 hO4)
  · push Not at hd5
    by_cases hd6 : MvPolynomial.aeval (jacLin (coreJac (K := K) 3)) (pderiv 6 P_r) ≠ 0
    · -- Branch 3!
      exact Or.inl (core_ann_imJ2_branch3_kills_hess hSym hH55 hMA_r hMA_1 hzero2 hd5 hd6 hO2 hO4)
    · -- Branch 4 (`E_bad4`)!
      push Not at hd6
      rcases core_ebad4_kills_hess_or_deg2 hSym hH55 hH66 h0 h1 h2_dir h3_dir h2_lag
        hMA_r hMA_1 hPr_hom hP1_hom hP2_hom hPr_ne hzero2 hd5 hd6 hU0 hser_c1 hser_c2 with
        hkill | ⟨hr2, c, hc_ne, hline⟩
      · exact Or.inl hkill
      · subst hr2; exact Or.inr ⟨rfl, c, hc_ne, hline⟩

/-- **Theorem 5 (Complete All-Unusable Pencil Kill on `core`, Astra §7):**
Given ANY TWO `K`-linearly independent multiaffine formal-series Case (b) solutions `A, B`
on `core` (with `A₀ = B₀ = 0`, sharing the proportionality multipliers `U c`),
the lower quadratic Hessian mixed entries MUST vanish:
`H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0`! -/
theorem theorem5_core_caseB_pencil_kills_hess [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    (hH55 : H 5 5 = 0) (hH66 : H 6 6 = 0)
    {Ψ : Fin 4 → Fin 7 → SerCore (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (coreJac c) i)
    (h2_dir : ∀ c (i : Fin 4), PowerSeries.coeff 2 (Ψ c (Fin.castAdd 3 i)) = 0)
    (h3_dir : ∀ c (i : Fin 4), PowerSeries.coeff 3 (Ψ c (Fin.castAdd 3 i)) = 0)
    (h2_lag : ∀ c (k : Fin 3), PowerSeries.coeff 2 (Ψ c (Fin.natAdd 4 k)) = lowerQuad H (upSolveFace c k))
    {U : Fin 3 → SerCore (Fin 11) K}
    (hU0 : ∀ c, PowerSeries.constantCoeff (U c) = 0)
    (hU1_hom : ∀ c, (PowerSeries.coeff 1 (U c)).IsHomogeneous 1)
    {A B : MvPolynomial (Fin 7) K}
    (hMA_A : IsMultiaffine A) (hMA_B : IsMultiaffine B)
    (hA0 : A.homogeneousComponent 0 = 0) (hB0 : B.homogeneousComponent 0 = 0)
    (hIndep : ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → C a * A + C b * B ≠ 0)
    (hser_A : ∀ c : Fin 3, MvPolynomial.aeval (Ψ c.succ) A = U c * MvPolynomial.aeval (Ψ 0) A)
    (hser_B : ∀ c : Fin 3, MvPolynomial.aeval (Ψ c.succ) B = U c * MvPolynomial.aeval (Ψ 0) B) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  -- Helper: every nonzero multiaffine `F` with `F₀ = 0` has a minimal nonzero homogeneous degree `r ≥ 1`!
  have hmin_deg : ∀ F : MvPolynomial (Fin 7) K, IsMultiaffine F → F.homogeneousComponent 0 = 0 → F ≠ 0 →
      ∃ r : ℕ, 1 ≤ r ∧ (∀ k < r, F.homogeneousComponent k = 0) ∧ F.homogeneousComponent r ≠ 0 := by
    classical
    intro F hMA_F hF0 hFne
    have hex : ∃ k : ℕ, F.homogeneousComponent k ≠ 0 := by
      by_contra hall; push Not at hall
      apply hFne
      rw [sum_homogeneousComponent_fin7_multiaffine hMA_F]
      exact Finset.sum_eq_zero fun k _ ↦ hall k
    let r := Nat.find hex
    have hr_ne : F.homogeneousComponent r ≠ 0 := Nat.find_spec hex
    have hr_min : ∀ k < r, F.homogeneousComponent k = 0 := fun k hk ↦ by
      by_contra hne; exact Nat.find_min hex hk hne
    have hr_pos : 1 ≤ r := by
      by_contra hlt; have hr0 : r = 0 := by omega
      rw [hr0] at hr_ne; exact hr_ne hF0
    exact ⟨r, hr_pos, hr_min, hr_ne⟩
  have hA_ne : A ≠ 0 := by
    have := hIndep 1 0 (Or.inl one_ne_zero); simpa using this
  have hB_ne : B ≠ 0 := by
    have := hIndep 0 1 (Or.inr one_ne_zero); simpa using this
  obtain ⟨rA, hrA_pos, hrA_min, hrA_ne⟩ := hmin_deg A hMA_A hA0 hA_ne
  obtain ⟨rB, hrB_pos, hrB_min, hrB_ne⟩ := hmin_deg B hMA_B hB0 hB_ne
  rcases theorem5_core_caseB_all_unusable_single hSym hH55 hH66 h0 h1 h2_dir h3_dir h2_lag
      hU0 hU1_hom hMA_A hrA_pos hrA_min hrA_ne hser_A with hkill | ⟨hrA2, cA, hcA_ne, hA2⟩
  · exact hkill
  · rcases theorem5_core_caseB_all_unusable_single hSym hH55 hH66 h0 h1 h2_dir h3_dir h2_lag
        hU0 hU1_hom hMA_B hrB_pos hrB_min hrB_ne hser_B with hkill | ⟨hrB2, cB, hcB_ne, hB2⟩
    · exact hkill
    · -- Both `A` and `B` start at degree 2 on `span((X 6 - X 2) * (X 4 - X 5))`: cancel to order ≥ 3!
      let D : MvPolynomial (Fin 7) K := C cB * A + C (-cA) * B
      have hD_ne : D ≠ 0 := hIndep cB (-cA) (Or.inl hcB_ne)
      have hMA_D : IsMultiaffine D := fun i ↦ by
        refine le_trans (MvPolynomial.degreeOf_add_le i _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.degreeOf_mul_le i _ _) (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hMA_A i)
        · exact le_trans (MvPolynomial.degreeOf_mul_le i _ _) (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hMA_B i)
      have hD_hom_comp : ∀ k : ℕ, D.homogeneousComponent k =
          C cB * A.homogeneousComponent k + C (-cA) * B.homogeneousComponent k := fun k ↦ by
        ext d
        simp only [D, MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, MvPolynomial.coeff_C_mul]
        split_ifs <;> simp
      have hD0 : D.homogeneousComponent 0 = 0 := by rw [hD_hom_comp 0, hA0, hB0]; simp
      have hD1 : D.homogeneousComponent 1 = 0 := by
        rw [hD_hom_comp 1, hrA_min 1 (by omega), hrB_min 1 (by omega)]; simp
      have hD2 : D.homogeneousComponent 2 = 0 := by
        rw [hD_hom_comp 2, hA2, hB2, map_neg]; ring
      have hser_D : ∀ c : Fin 3, MvPolynomial.aeval (Ψ c.succ) D = U c * MvPolynomial.aeval (Ψ 0) D := fun c ↦ by
        simp only [D, map_add, map_mul, aeval_C]
        rw [hser_A c, hser_B c]; ring
      obtain ⟨rD, hrD_pos, hrD_min, hrD_ne⟩ := hmin_deg D hMA_D hD0 hD_ne
      rcases theorem5_core_caseB_all_unusable_single hSym hH55 hH66 h0 h1 h2_dir h3_dir h2_lag
          hU0 hU1_hom hMA_D hrD_pos hrD_min hrD_ne hser_D with hkill | ⟨hrD2, _, _, _⟩
      · exact hkill
      · rw [hrD2] at hrD_ne; exact False.elim (hrD_ne hD2)

end CoreBranch4Ebad4AndTheorem5

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

end
