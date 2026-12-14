module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0Reg

/-!
# Sing `{1}` `Dom = ∅`: Case (b) on `w02` (Theorem 4) + Reusable Case (b) Engine

This module provides:
1. **Reusable Case (b) multiaffine & monomial-extraction engine** (`CaseBInfra` & `CaseBOrderBridge`),
   shared with `World2S2ZSing1Dom0CaseBCore.lean`:
   - `IsMultiaffine P`: `∀ i : Fin 7, P.degreeOf i ≤ 1`,
   - `linForm11 e`: homogeneous degree-1 form `∑ j : Fin 11, C (e j) * X j`,
   - `mon11` / `dec1` monomial peeling (`coeff_X_mul_mon11`, `coeff_C_mul_mon11`, `coeff_lowerQuad_mon11_ne`,
     `coeff_linForm11_mon11`),
   - Exact power-series Order `r` and Order `r + 1` extraction (`coeff_hom_aeval_ser`,
     `coeff_hom_succ_aeval_ser`, `caseB_order_r_usable_of_ser_eq`,
     `caseB_order_r_and_succ_unusable_of_ser_eq`),
   - Unified closure-invariance (`notMem_vars_of_aeval_jacLin_eq`, `vars_subset_of_p0_face2_eq`,
     `vars_subset_of_p0_face3_eq`) and projection-surjectivity (`eq_zero_of_aeval_jacLin_eq_zero_of_proj_surj`)
     lemmas.
2. **Dead-face & usable-face exclusions on `w02` (and shared `p = 0` usable-face-4 pencil kill):**
   - `p0_usable_face4_pencil_impossible`: No two `K`-linearly independent multiaffine polynomials
     with zero constant term can both satisfy usable face-4 invariance on `core` or `w02`.
   - `p0_usable_face3_of_unusable_face4_eq_zero`, `p0_df3_unusable_face4_eq_zero`,
     `p0_df2_unusable_face4_eq_zero`, `w02_df4_face3_eq_zero`.
3. **Exact algebraic multiaffine degree censuses on `w02` (all degrees `r ≥ 1`):**
   - `w02_census_Sf12_U34`: `dim = 1, 2, 1` in degrees `1, 2, 3`, and `0` for `r ≥ 4`.
   - `w02_census_Sf1_U234`: `dim = 0, 1, 2, 1` in degrees `1, 2, 3, 4`, and `0` for `r ≥ 5`.
4. **Theorem 4 (`w02`, Case (b) universal Order `r + 1` kills):**
   All 6 `w02` families (9 projective loci, completely arbitrary `P_next`, zero `H_ii` assumptions needed!),
   unified in `theorem4_w02_caseB_kills_hess`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Matrix Function

abbrev Ser (σ : Type*) (K : Type*) [CommSemiring K] :=
  PowerSeries (MvPolynomial σ K)

/-! ## Section 1. Reusable Case (b) Multiaffine & Monomial-Peeling Infrastructure -/

section CaseBInfra

variable {K : Type*} [Field K]

/-- A 7-variable polynomial is multiaffine if its degree in every variable is at most 1. -/
def IsMultiaffine (P : MvPolynomial (Fin 7) K) : Prop :=
  ∀ i : Fin 7, P.degreeOf i ≤ 1

/-- Homogeneous degree-1 linear form on `D0` (`Fin 11`). -/
def linForm11 (e : Fin 11 → K) : MvPolynomial (Fin 11) K :=
  ∑ j : Fin 11, C (e j) * X j

/-- Exponent vector in `Fin 11 →₀ ℕ` built from a plain function `Fin 11 → ℕ`. -/
def mon11 (v : Fin 11 → ℕ) : Fin 11 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm v

/-- Decrement coordinate `a` of `v : Fin 11 → ℕ` by 1. -/
def dec1 (v : Fin 11 → ℕ) (a : Fin 11) : Fin 11 → ℕ :=
  fun i ↦ if i = a then v i - 1 else v i

theorem mon11_apply (v : Fin 11 → ℕ) (i : Fin 11) : mon11 v i = v i := rfl

theorem mon11_eq_single_one (v : Fin 11 → ℕ) (a : Fin 11)
    (h : ∀ i : Fin 11, v i = if i = a then 1 else 0) :
    mon11 v = Finsupp.single a 1 := by
  ext i
  rw [mon11_apply, h i, Finsupp.single_apply]
  by_cases hia : i = a
  · subst hia; simp
  · simp [hia, Ne.symm hia]

theorem mon11_eq_single_add_single (v : Fin 11 → ℕ) (a b : Fin 11)
    (h : ∀ i : Fin 11, v i = (if i = a then 1 else 0) + (if i = b then 1 else 0)) :
    mon11 v = Finsupp.single a 1 + Finsupp.single b 1 := by
  ext i
  rw [mon11_apply, h i, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hia : i = a <;> by_cases hib : i = b
  · subst hia; subst hib; simp
  · subst hia; simp [hib, Ne.symm hib]
  · subst hib; simp [hia, Ne.symm hia]
  · simp [hia, hib, Ne.symm hia, Ne.symm hib]

theorem mon11_eq_single_two (v : Fin 11 → ℕ) (a : Fin 11)
    (h : ∀ i : Fin 11, v i = if i = a then 2 else 0) :
    mon11 v = Finsupp.single a 2 := by
  ext i
  rw [mon11_apply, h i, Finsupp.single_apply]
  by_cases hia : i = a
  · subst hia; simp
  · simp [hia, Ne.symm hia]

/-- Exact peeling of `X a * f` at `mon11 v`: drops to `0` immediately when `v a = 0`! -/
theorem coeff_X_mul_mon11 (a : Fin 11) (f : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    (X a * f).coeff (mon11 v) = if v a = 0 then 0 else f.coeff (mon11 (dec1 v a)) := by
  rw [MvPolynomial.coeff_X_mul']
  by_cases h0 : v a = 0
  · have hnot : a ∉ (mon11 v).support := by
      rw [Finsupp.mem_support_iff, mon11_apply]; exact not_not.mpr h0
    rw [ite_eq_right hnot, ite_eq_left h0]
  · have hmem : a ∈ (mon11 v).support := by
      rw [Finsupp.mem_support_iff, mon11_apply]; exact h0
    rw [ite_eq_left hmem, ite_eq_right h0]
    congr 1
    ext i
    simp only [Finsupp.tsub_apply, mon11_apply, dec1, Finsupp.single_apply]
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia, Ne.symm hia]

theorem coeff_C_mul_mon11 (r : K) (f : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    (C r * f).coeff (mon11 v) = r * f.coeff (mon11 v) :=
  MvPolynomial.coeff_C_mul _ _ _

theorem coeff_add_mon11 (f g : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    (f + g).coeff (mon11 v) = f.coeff (mon11 v) + g.coeff (mon11 v) := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem coeff_sub_mon11 (f g : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    (f - g).coeff (mon11 v) = f.coeff (mon11 v) - g.coeff (mon11 v) := by
  rw [MvPolynomial.coeff_sub]

theorem coeff_neg_mon11 (f : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    (-f).coeff (mon11 v) = -f.coeff (mon11 v) := by
  rw [MvPolynomial.coeff_neg]

theorem coeff_linForm11_mon11 (e : Fin 11 → K) (v : Fin 11 → ℕ) (a : Fin 11)
    (h : ∀ i : Fin 11, v i = if i = a then 1 else 0) :
    (linForm11 e).coeff (mon11 v) = e a := by
  rw [mon11_eq_single_one v a h]
  dsimp only [linForm11]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single a]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
  · intro j _ hja
    rw [MvPolynomial.coeff_C_mul, X, MvPolynomial.coeff_monomial,
      ite_eq_right (fun heq ↦ hja <| by
        have := congrFun (congrArg DFunLike.coe heq) j
        simp [hja] at this), mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem coeff_lowerQuad_mon11_ne (H : Fin 7 → Fin 7 → K) (hSym : ∀ i j, H i j = H j i)
    (m : Fin 4) (v : Fin 11 → ℕ) (a b : Fin 11) (hab : a ≠ b)
    (h : ∀ i : Fin 11, v i = (if i = a then 1 else 0) + (if i = b then 1 else 0)) :
    (lowerQuad H m).coeff (mon11 v) =
      match lowVarSlot m a, lowVarSlot m b with
      | some i, some j => H i j
      | _, _ => 0 := by
  rw [mon11_eq_single_add_single v a b h]
  exact coeff_lowerQuad_ne H hSym m hab

theorem coeff_lowerQuad_mon11_sq (H : Fin 7 → Fin 7 → K)
    (m : Fin 4) (v : Fin 11 → ℕ) (a : Fin 11)
    (h : ∀ i : Fin 11, v i = if i = a then 2 else 0) :
    (lowerQuad H m).coeff (mon11 v) =
      match lowVarSlot m a with
      | some i => H i i / 2
      | none => 0 := by
  rw [mon11_eq_single_two v a h]
  exact coeff_lowerQuad_sq H m a

/-- Annihilating `(aeval (jacLin M) P).coeff (mon11 v)` whenever `v z ≥ 1` at a zero column `z` of `M`. -/
theorem coeff_aeval_jacLin_mon11_eq_zero_of_col_zero (M : Matrix (Fin 7) (Fin 11) K)
    (P : MvPolynomial (Fin 7) K) (z : Fin 11) (hcol : ∀ i : Fin 7, M i z = 0)
    (v : Fin 11 → ℕ) (hvz : v z ≠ 0) :
    (MvPolynomial.aeval (jacLin M) P).coeff (mon11 v) = 0 :=
  coeff_aeval_eq_zero_of_var_absent (jacLin M) P z
    (var_absent_jacLin_of_col_zero M z hcol) (mon11 v) hvz

/-! ### 1.1 Variable-Support, Projection-Surjectivity, and Multiaffine Decomposition Lemmas -/

private theorem eval_aeval_cb {σ τ : Type*} (f : σ → MvPolynomial τ K) (g : τ → K) (P : MvPolynomial σ K) :
    MvPolynomial.eval g (MvPolynomial.aeval f P) = MvPolynomial.eval (fun i ↦ MvPolynomial.eval g (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i ih => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ih]

private theorem eval_eq_of_eq_on_vars_cb {σ : Type*} {f g : σ → K}
    {P : MvPolynomial σ K} (h : ∀ i ∈ P.vars, f i = g i) :
    MvPolynomial.eval f P = MvPolynomial.eval g P := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  refine Finsupp.prod_congr fun i hi ↦ ?_
  rw [h i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩)]

/-- If `P` only uses variables in `S`, `aeval (jacLin M) P = 0`, and `M` projects surjectively
onto `S`, then `P = 0` (works over any `CharZero K` field). -/
theorem eq_zero_of_aeval_jacLin_eq_zero_of_proj_surj [CharZero K]
    {M : Matrix (Fin 7) (Fin 11) K} {S : Finset (Fin 7)} {P : MvPolynomial (Fin 7) K}
    (hvars : ∀ i, i ∈ P.vars → i ∈ S)
    (hzero : MvPolynomial.aeval (jacLin M) P = 0)
    (hsurj : ∀ y : Fin 7 → K, ∃ n : Fin 11 → K, ∀ i ∈ S, RegCascade.act M n i = y i) :
    P = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 7) K)) one_ne_zero fun y _ ↦ ?_
  obtain ⟨n, hn⟩ := hsurj y
  have heq_eval : MvPolynomial.eval y P = MvPolynomial.eval (RegCascade.act M n) P :=
    eval_eq_of_eq_on_vars_cb fun i hi ↦ (hn i (hvars i hi)).symm
  rw [heq_eval]
  have hpull : MvPolynomial.eval (RegCascade.act M n) P =
      MvPolynomial.eval n (MvPolynomial.aeval (jacLin M) P) := by
    rw [eval_aeval_cb]
    refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ ?_)
    dsimp only [RegCascade.act, jacLin]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hpull, hzero, map_zero]

private theorem sum_univ_eleven_cb {α : Type*} [AddCommMonoid α] (f : Fin 11 → α) :
    (∑ j : Fin 11, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- General translation-closure variable-elimination bridge: if `P ∘ J_c = P ∘ J_1` on `stratumJac p q`
and every `J₁ J_c⁻¹`-closed submodule contains `e_i`, then `i ∉ P.vars`. -/
theorem notMem_vars_of_aeval_jacLin_eq [CharZero K] {p q : K} {c : Fin 4} {P : MvPolynomial (Fin 7) K}
    (hinv : MvPolynomial.aeval (jacLin (stratumJac p q c)) P =
            MvPolynomial.aeval (jacLin (stratumJac p q 0)) P)
    (i : Fin 7)
    (hi : ∀ T : Submodule K (Fin 7 → K),
      (∀ n : Fin 11 → K, RegCascade.act (stratumJac p q c) n ∈ T → RegCascade.act (stratumJac p q 0) n ∈ T) →
      Pi.single i (1 : K) ∈ T) :
    i ∉ P.vars := by
  classical
  let T : Submodule K (Fin 7 → K) :=
    { carrier := {e | ∀ x : Fin 7 → K, MvPolynomial.eval (x + e) P = MvPolynomial.eval x P}
      add_mem' := fun {u v} hu hv x ↦ by rw [← add_assoc, hv, hu]
      zero_mem' := fun x ↦ by simp
      smul_mem' := by
        intro a e he x
        let g : Polynomial K := MvPolynomial.aeval (fun j ↦ Polynomial.C (x j) + Polynomial.C (e j) * Polynomial.X) P
        have hev_all : ∀ Q : MvPolynomial (Fin 7) K, ∀ t : K,
            (MvPolynomial.aeval (fun j ↦ Polynomial.C (x j) + Polynomial.C (e j) * Polynomial.X) Q).eval t =
              MvPolynomial.eval (x + t • e) Q := fun Q t ↦ by
          induction Q using MvPolynomial.induction_on with
          | C r => simp
          | add p₁ p₂ hp₁ hp₂ => rw [map_add, Polynomial.eval_add, map_add, hp₁, hp₂]
          | mul_X p₁ k ih =>
            rw [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, ih]
            simp [mul_comm]
        have hev (t : K) : g.eval t = MvPolynomial.eval (x + t • e) P := hev_all P t
        have hge (n : ℕ) : g.eval (n : K) = MvPolynomial.eval x P := by
          have hstep : ∀ k : ℕ, MvPolynomial.eval (x + (k : K) • e) P = MvPolynomial.eval x P := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, he, ih]
          rw [hev, hstep n]
        have hconst : g = Polynomial.C (MvPolynomial.eval x P) := by
          by_contra hne
          have hdiff : g - Polynomial.C (MvPolynomial.eval x P) ≠ 0 := sub_ne_zero.mpr hne
          have hinf : ∀ n : ℕ, (g - Polynomial.C (MvPolynomial.eval x P)).IsRoot (n : K) := fun n ↦ by
            simp [Polynomial.IsRoot, hge n]
          have hcard : ∀ N : ℕ, N ≤ (g - Polynomial.C (MvPolynomial.eval x P)).roots.card := fun N ↦ by
            have hsub : (Finset.range N).image (fun n : ℕ ↦ (n : K)) ⊆
                (g - Polynomial.C (MvPolynomial.eval x P)).roots.toFinset := by
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
              exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff).mpr (hinf n))
            calc N = (Finset.range N).card := (Finset.card_range N).symm
              _ = ((Finset.range N).image (fun n : ℕ ↦ (n : K))).card :=
                  (Finset.card_image_of_injective _ Nat.cast_injective).symm
              _ ≤ (g - Polynomial.C (MvPolynomial.eval x P)).roots.toFinset.card := Finset.card_le_card hsub
              _ ≤ (g - Polynomial.C (MvPolynomial.eval x P)).roots.card := Multiset.toFinset_card_le _
          exact absurd (hcard ((g - Polynomial.C (MvPolynomial.eval x P)).roots.card + 1)) (by omega)
        rw [← hev a, hconst, Polynomial.eval_C] }
  have hJ1_surj : Function.Surjective (RegCascade.act (stratumJac p q 0)) := by
    intro y
    refine ⟨![0, y 0, 0, 0, 0, y 1, y 2, y 3, y 6 - p * y 0, y 5 - p * y 0, y 4 - p * y 0], ?_⟩
    ext k
    dsimp only [RegCascade.act]
    rw [sum_univ_eleven_cb]
    fin_cases k <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)
  have hclos : ∀ n : Fin 11 → K, RegCascade.act (stratumJac p q c) n ∈ T →
      RegCascade.act (stratumJac p q 0) n ∈ T := by
    intro n hn x
    obtain ⟨m, rfl⟩ := hJ1_surj x
    have heval_pull (fc : Fin 4) (u : Fin 11 → K) :
        MvPolynomial.eval (RegCascade.act (stratumJac p q fc) u) P =
          MvPolynomial.eval u (MvPolynomial.aeval (jacLin (stratumJac p q fc)) P) := by
      rw [eval_aeval_cb]
      refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun k ↦ ?_)
      dsimp only [RegCascade.act, jacLin]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp
    have hadd_act (fc : Fin 4) : RegCascade.act (stratumJac p q fc) (m + n) =
        RegCascade.act (stratumJac p q fc) m + RegCascade.act (stratumJac p q fc) n := by
      ext k; simp only [RegCascade.act, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    calc MvPolynomial.eval (RegCascade.act (stratumJac p q 0) m + RegCascade.act (stratumJac p q 0) n) P
        = MvPolynomial.eval (RegCascade.act (stratumJac p q 0) (m + n)) P := by rw [hadd_act]
      _ = MvPolynomial.eval (m + n) (MvPolynomial.aeval (jacLin (stratumJac p q 0)) P) := heval_pull 0 _
      _ = MvPolynomial.eval (m + n) (MvPolynomial.aeval (jacLin (stratumJac p q c)) P) := by rw [hinv]
      _ = MvPolynomial.eval (RegCascade.act (stratumJac p q c) (m + n)) P := (heval_pull c _).symm
      _ = MvPolynomial.eval (RegCascade.act (stratumJac p q c) m + RegCascade.act (stratumJac p q c) n) P := by rw [hadd_act]
      _ = MvPolynomial.eval (RegCascade.act (stratumJac p q c) m) P := hn _
      _ = MvPolynomial.eval m (MvPolynomial.aeval (jacLin (stratumJac p q c)) P) := heval_pull c _
      _ = MvPolynomial.eval m (MvPolynomial.aeval (jacLin (stratumJac p q 0)) P) := by rw [hinv]
      _ = MvPolynomial.eval (RegCascade.act (stratumJac p q 0) m) P := (heval_pull 0 _).symm
  have hei : Pi.single i (1 : K) ∈ T := hi T hclos
  intro himem
  have hpd0 : pderiv i P = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 7) K)) one_ne_zero fun x _ ↦ ?_
    have hconst : polyInVar i x P = Polynomial.C (MvPolynomial.eval x P) := by
      by_contra hne
      have hdiff : polyInVar i x P - Polynomial.C (MvPolynomial.eval x P) ≠ 0 := sub_ne_zero.mpr hne
      have hinf : ∀ n : ℕ, (polyInVar i x P - Polynomial.C (MvPolynomial.eval x P)).IsRoot (n : K) := fun n ↦ by
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, eval_polyInVar]
        have hupd : update x i (n : K) = x + ((n : K) - x i) • Pi.single i 1 := by
          ext j; by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hupd, (T.smul_mem ((n : K) - x i) hei) x, sub_self]
      have hcard : ∀ N : ℕ, N ≤ (polyInVar i x P - Polynomial.C (MvPolynomial.eval x P)).roots.card := fun N ↦ by
        have hsub : (Finset.range N).image (fun n : ℕ ↦ (n : K)) ⊆
            (polyInVar i x P - Polynomial.C (MvPolynomial.eval x P)).roots.toFinset := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff).mpr (hinf n))
        calc N = (Finset.range N).card := (Finset.card_range N).symm
          _ = ((Finset.range N).image (fun n : ℕ ↦ (n : K))).card :=
              (Finset.card_image_of_injective _ Nat.cast_injective).symm
          _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Multiset.toFinset_card_le _
      exact absurd (hcard ((polyInVar i x P - Polynomial.C (MvPolynomial.eval x P)).roots.card + 1)) (by omega)
    have hder : ∀ f : MvPolynomial (Fin 7) K, polyInVar i x (pderiv i f) = (polyInVar i x f).derivative := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C r => simp [polyInVar]
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [polyInVar, map_add] at hp₁ hp₂ ⊢; rw [hp₁, hp₂]
      | mul_X p₁ k ih =>
        simp only [polyInVar, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul,
          Polynomial.derivative_mul, aeval_X] at ih ⊢
        by_cases hki : k = i
        · subst hki; simp only [Pi.single_eq_same, map_one, mul_one, update_self, Polynomial.derivative_X]; rw [ih]; ring
        · simp only [Pi.single_eq_of_ne hki, map_zero, mul_zero, update_of_ne hki, Polynomial.derivative_C, add_zero]; rw [ih]; ring
    have hev := congrArg (fun f : Polynomial K ↦ f.eval (x i)) (hder P)
    rw [eval_polyInVar, update_eq_self, hconst, Polynomial.derivative_C, Polynomial.eval_zero] at hev
    exact hev
  obtain ⟨s, hs, hsi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp himem
  have hsi_ne : s i ≠ 0 := Finsupp.mem_support_iff.mp hsi
  have hsub : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
    ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Ne.symm hj]
  have hc := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff (s - Finsupp.single i 1)) hpd0
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv, hsub] at hc
  have hcast : ((s i - 1 : ℕ) : K) + 1 = (s i : K) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hsi_ne)]
  have hcast_ne : (((s - Finsupp.single i 1 : Fin 7 →₀ ℕ) i : ℕ) : K) + 1 ≠ 0 := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hcast]
    exact Nat.cast_ne_zero.mpr hsi_ne
  exact MvPolynomial.mem_support_iff.mp hs ((mul_eq_zero.mp hc).resolve_right hcast_ne)

/-- Usable face 2 on `core` / `w02` kills `s₀, w₀₂, w₀₃` (`0, 2, 3 ∉ P.vars`). -/
theorem vars_subset_of_p0_face2_eq [CharZero K] (q : K) {P : MvPolynomial (Fin 7) K}
    (hinv : MvPolynomial.aeval (jacLin (stratumJac 0 q 1)) P =
            MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P) :
    0 ∉ P.vars ∧ 2 ∉ P.vars ∧ 3 ∉ P.vars :=
  ⟨notMem_vars_of_aeval_jacLin_eq hinv 0 fun T h ↦ (closure_p0_face2 q T h).1,
   notMem_vars_of_aeval_jacLin_eq hinv 2 fun T h ↦ (closure_p0_face2 q T h).2.1,
   notMem_vars_of_aeval_jacLin_eq hinv 3 fun T h ↦ (closure_p0_face2 q T h).2.2⟩

/-- Usable face 3 on `core` / `w02` kills `{s₀, w₀₁, w₀₂, w₀₃, l₂}` (`vars P ⊆ {l₁, l₃}`). -/
theorem vars_subset_of_p0_face3_eq [CharZero K] (q : K) {P : MvPolynomial (Fin 7) K}
    (hinv : MvPolynomial.aeval (jacLin (stratumJac 0 q 2)) P =
            MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P) :
    ∀ i : Fin 7, i ≠ 4 → i ≠ 6 → i ∉ P.vars := by
  intro i hi4 hi6
  fin_cases i
  · exact notMem_vars_of_aeval_jacLin_eq hinv 0 fun T h ↦ (closure_p0_face3 q T h).1
  · exact notMem_vars_of_aeval_jacLin_eq hinv 1 fun T h ↦ (closure_p0_face3 q T h).2.1
  · exact notMem_vars_of_aeval_jacLin_eq hinv 2 fun T h ↦ (closure_p0_face3 q T h).2.2.1
  · exact notMem_vars_of_aeval_jacLin_eq hinv 3 fun T h ↦ (closure_p0_face3 q T h).2.2.2.1
  · exact absurd rfl hi4
  · exact notMem_vars_of_aeval_jacLin_eq hinv 5 fun T h ↦ (closure_p0_face3 q T h).2.2.2.2
  · exact absurd rfl hi6

/-- Exact multiaffine decomposition of `P` with respect to a single variable `k`:
`P = P₀ + X k * P₁` with `k ∉ P₀.vars`, `k ∉ P₁.vars`, and `P₀, P₁` multiaffine. -/
theorem multiaffine_decomp_var {P : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine P) (k : Fin 7) :
    ∃ P₀ P₁ : MvPolynomial (Fin 7) K,
      P = P₀ + X k * P₁ ∧ k ∉ P₀.vars ∧ k ∉ P₁.vars ∧
      IsMultiaffine P₀ ∧ IsMultiaffine P₁ ∧
      (∀ i, i ∈ P₀.vars → i ∈ P.vars) ∧ (∀ i, i ∈ P₁.vars → i ∈ P.vars) := by
  classical
  let P₀ : MvPolynomial (Fin 7) K :=
    ∑ s ∈ P.support.filter (fun s ↦ s k = 0), monomial s (P.coeff s)
  let P₁ : MvPolynomial (Fin 7) K :=
    ∑ s ∈ P.support.filter (fun s ↦ s k = 1), monomial (s - Finsupp.single k 1) (P.coeff s)
  have hP0_coeff (d : Fin 7 →₀ ℕ) : P₀.coeff d = if d k = 0 then P.coeff d else 0 := by
    dsimp only [P₀]
    rw [MvPolynomial.coeff_sum]
    by_cases hd0 : d k = 0
    · rw [ite_eq_left hd0]
      by_cases hmem : d ∈ P.support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro s _ hsd; simp [MvPolynomial.coeff_monomial, hsd]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hd0⟩) hnot
      · have hcz : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hmem
        rw [hcz]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hsd : s ≠ d := fun h ↦ hmem (h ▸ (Finset.mem_filter.mp hs).1)
        simp [MvPolynomial.coeff_monomial, hsd]
    · rw [ite_eq_right hd0]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsd : s ≠ d := fun h ↦ hd0 (h ▸ (Finset.mem_filter.mp hs).2)
      simp [MvPolynomial.coeff_monomial, hsd]
  have hP1_coeff (d : Fin 7 →₀ ℕ) :
      P₁.coeff d = if d k = 0 then P.coeff (d + Finsupp.single k 1) else 0 := by
    dsimp only [P₁]
    rw [MvPolynomial.coeff_sum]
    by_cases hd0 : d k = 0
    · rw [ite_eq_left hd0]
      let s0 := d + Finsupp.single k 1
      have hs0k : s0 k = 1 := by simp [s0, hd0]
      have hs0sub : s0 - Finsupp.single k 1 = d := by
        ext i; simp only [s0, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hik : i = k
        · subst hik; simp
        · simp [Ne.symm hik]
      by_cases hmem : s0 ∈ P.support
      · rw [Finset.sum_eq_single s0]
        · rw [hs0sub, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        · intro s hs hne
          have hsub_ne : s - Finsupp.single k 1 ≠ d := by
            intro heq; apply hne
            have hsk : s k = 1 := (Finset.mem_filter.mp hs).2
            ext i; have hi := congrFun (congrArg DFunLike.coe heq) i
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hi
            simp only [s0, Finsupp.add_apply, Finsupp.single_apply]
            by_cases hik : i = k
            · subst hik; simp [hsk, hd0]
            · simp [Ne.symm hik] at hi ⊢; exact hi
          simp [MvPolynomial.coeff_monomial, hsub_ne]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hs0k⟩) hnot
      · have hcz : P.coeff s0 = 0 := MvPolynomial.notMem_support_iff.mp hmem
        rw [hcz]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hsub_ne : s - Finsupp.single k 1 ≠ d := by
          intro heq; apply hmem
          have hsk : s k = 1 := (Finset.mem_filter.mp hs).2
          have hseq : s = s0 := by
            ext i; have hi := congrFun (congrArg DFunLike.coe heq) i
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hi
            simp only [s0, Finsupp.add_apply, Finsupp.single_apply]
            by_cases hik : i = k
            · subst hik; simp [hsk, hd0]
            · simp [Ne.symm hik] at hi ⊢; exact hi
          exact hseq ▸ (Finset.mem_filter.mp hs).1
        simp [MvPolynomial.coeff_monomial, hsub_ne]
    · rw [ite_eq_right hd0]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsk : s k = 1 := (Finset.mem_filter.mp hs).2
      have hsub_ne : s - Finsupp.single k 1 ≠ d := by
        intro heq; apply hd0
        have := congrFun (congrArg DFunLike.coe heq) k
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hsk, Nat.sub_self] at this
        exact this.symm
      simp [MvPolynomial.coeff_monomial, hsub_ne]
  refine ⟨P₀, P₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext d
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP0_coeff, MvPolynomial.coeff_X_mul']
    by_cases hd0 : d k = 0
    · have hnot : k ∉ d.support := by rw [Finsupp.mem_support_iff]; exact not_not.mpr hd0
      rw [ite_eq_left hd0, ite_eq_right hnot, add_zero]
    · have hmem : k ∈ d.support := Finsupp.mem_support_iff.mpr hd0
      by_cases hd1 : d k = 1
      · have hsubk : (d - Finsupp.single k 1 : Fin 7 →₀ ℕ) k = 0 := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hd1]
        have hadd : d - Finsupp.single k 1 + Finsupp.single k 1 = d := by
          ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hik : i = k
          · subst hik; simp [hd1]
          · simp [Ne.symm hik]
        rw [ite_eq_right hd0, zero_add, ite_eq_left hmem, hP1_coeff, ite_eq_left hsubk, hadd]
      · have hge2 : 2 ≤ d k := by omega
        have hcz : P.coeff d = 0 := by
          by_contra hne
          have := MvPolynomial.degreeOf_le_iff.mp (hMA k) d (MvPolynomial.mem_support_iff.mpr hne)
          omega
        have hsubk : (d - Finsupp.single k 1 : Fin 7 →₀ ℕ) k ≠ 0 := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [hcz, ite_eq_right hd0, zero_add, ite_eq_left hmem, hP1_coeff, ite_eq_right hsubk]
  · intro hmem
    obtain ⟨d, hd, hdk⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp hmem
    have hcz := MvPolynomial.mem_support_iff.mp hd
    rw [hP0_coeff] at hcz
    by_cases hd0 : d k = 0
    · exact (Finsupp.mem_support_iff.mp hdk) hd0
    · exact hcz (ite_eq_right hd0)
  · intro hmem
    obtain ⟨d, hd, hdk⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp hmem
    have hcz := MvPolynomial.mem_support_iff.mp hd
    rw [hP1_coeff] at hcz
    by_cases hd0 : d k = 0
    · exact (Finsupp.mem_support_iff.mp hdk) hd0
    · exact hcz (ite_eq_right hd0)
  · intro i
    rw [MvPolynomial.degreeOf_le_iff]
    intro d hd
    have hcz := MvPolynomial.mem_support_iff.mp hd
    rw [hP0_coeff] at hcz
    split_ifs at hcz with hd0
    · exact MvPolynomial.degreeOf_le_iff.mp (hMA i) d (MvPolynomial.mem_support_iff.mpr hcz)
    · exact absurd rfl hcz
  · intro i
    rw [MvPolynomial.degreeOf_le_iff]
    intro d hd
    have hcz := MvPolynomial.mem_support_iff.mp hd
    rw [hP1_coeff] at hcz
    split_ifs at hcz with hd0
    · have hle := MvPolynomial.degreeOf_le_iff.mp (hMA i) (d + Finsupp.single k 1) (MvPolynomial.mem_support_iff.mpr hcz)
      simp only [Finsupp.add_apply] at hle
      omega
    · exact absurd rfl hcz
  · intro i hi
    obtain ⟨d, hd, hdi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
    have hcz := MvPolynomial.mem_support_iff.mp hd
    rw [hP0_coeff] at hcz
    split_ifs at hcz with hd0
    · exact (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hcz, hdi⟩
    · exact absurd rfl hcz
  · intro i hi
    obtain ⟨d, hd, hdi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
    have hcz := MvPolynomial.mem_support_iff.mp hd
    rw [hP1_coeff] at hcz
    split_ifs at hcz with hd0
    · refine (MvPolynomial.mem_vars_iff_mem_support i).mpr
        ⟨d + Finsupp.single k 1, MvPolynomial.mem_support_iff.mpr hcz, ?_⟩
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      have := Finsupp.mem_support_iff.mp hdi
      omega
    · exact absurd rfl hcz

/-- A multiaffine homogeneous polynomial `P` of degree `r` whose variables lie in a subset `S`
vanishes whenever `r > S.card`! -/
theorem eq_zero_of_isMultiaffine_isHomogeneous_gt_card {P : MvPolynomial (Fin 7) K} {r : ℕ}
    {S : Finset (Fin 7)} (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous r)
    (hvars : ∀ i, i ∈ P.vars → i ∈ S) (hgt : S.card < r) :
    P = 0 := by
  ext d
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hne
  have hdeg := hHom hne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  have hle : ∑ i : Fin 7, d i ≤ S.card := by
    calc ∑ i : Fin 7, d i
        = ∑ i ∈ S, d i + ∑ i ∈ Finset.univ \ S, d i := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
      _ = ∑ i ∈ S, d i := by
          have h0 : ∑ i ∈ Finset.univ \ S, d i = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hnotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
            by_contra hdi
            have hmem : i ∈ P.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr
              ⟨d, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hdi⟩
            exact hnotS (hvars i hmem)
          rw [h0, add_zero]
      _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ ↦
          MvPolynomial.degreeOf_le_iff.mp (hMA i) d (MvPolynomial.mem_support_iff.mpr hne)
      _ = S.card := by simp
  omega

/-- A multiaffine homogeneous polynomial of degree `0` is a constant `C c`. -/
theorem exists_C_of_isHomogeneous_zero {P : MvPolynomial (Fin 7) K} (hHom : P.IsHomogeneous 0) :
    ∃ c : K, P = C c := by
  refine ⟨P.coeff 0, ?_⟩
  ext d
  rw [MvPolynomial.coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right (Ne.symm hd)]
    by_contra hne
    have hdeg := hHom hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
    have hpos : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hle := Finset.single_le_sum (f := fun j : Fin 7 ↦ d j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- A homogeneous polynomial of degree `1` whose variables lie in `{a}` is `C c * X a`. -/
theorem exists_C_mul_X_of_vars_singleton {P : MvPolynomial (Fin 7) K} {a : Fin 7}
    (hHom : P.IsHomogeneous 1) (hvars : ∀ i, i ∈ P.vars → i = a) :
    ∃ c : K, P = C c * X a := by
  refine ⟨P.coeff (Finsupp.single a 1), ?_⟩
  ext d
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases hda : d = Finsupp.single a 1
  · subst hda; simp
  · rw [ite_eq_right (Ne.symm hda), mul_zero]
    by_contra hne
    have hdeg := hHom hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hzero : ∀ i : Fin 7, i ≠ a → d i = 0 := fun i hia ↦ by
      by_contra hdi
      exact hia (hvars i ((MvPolynomial.mem_vars_iff_mem_support i).mpr
        ⟨d, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hdi⟩))
    have ha1 : d a = 1 := by
      have hsum : ∑ i : Fin 7, d i = d a := Finset.sum_eq_single a (fun i _ hia ↦ hzero i hia)
        (fun h ↦ absurd (Finset.mem_univ a) h)
      omega
    apply hda
    ext i
    by_cases hia : i = a
    · subst hia; simp [ha1]
    · simp [hzero i hia, Ne.symm hia]

/-- A homogeneous polynomial of degree `1` whose variables lie in `{a, b}` (`a ≠ b`) is `C c₀ * X a + C c₁ * X b`. -/
theorem exists_lin_of_vars_pair {P : MvPolynomial (Fin 7) K} {a b : Fin 7} (hab : a ≠ b)
    (hHom : P.IsHomogeneous 1) (hvars : ∀ i, i ∈ P.vars → i = a ∨ i = b) :
    ∃ c₀ c₁ : K, P = C c₀ * X a + C c₁ * X b := by
  refine ⟨P.coeff (Finsupp.single a 1), P.coeff (Finsupp.single b 1), ?_⟩
  ext d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  by_cases hda : d = Finsupp.single a 1
  · subst hda
    have hne : Finsupp.single b 1 ≠ Finsupp.single a 1 := fun h ↦ hab <| by
      have := congrFun (congrArg DFunLike.coe h) a; simp [hab] at this
    simp [hne]
  · by_cases hdb : d = Finsupp.single b 1
    · subst hdb
      have hne : Finsupp.single a 1 ≠ Finsupp.single b 1 := fun h ↦ hab <| by
        have := congrFun (congrArg DFunLike.coe h) a; simp [hab] at this
      simp [hne]
    · rw [ite_eq_right (Ne.symm hda), ite_eq_right (Ne.symm hdb), mul_zero, mul_zero, add_zero]
      by_contra hne
      have hdeg := hHom hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      have hzero : ∀ i : Fin 7, i ≠ a → i ≠ b → d i = 0 := fun i hia hib ↦ by
        by_contra hdi
        rcases hvars i ((MvPolynomial.mem_vars_iff_mem_support i).mpr
          ⟨d, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hdi⟩) with rfl | rfl
        · exact hia rfl
        · exact hib rfl
      have hsum : d a + d b = 1 := by
        have hs : ∑ i : Fin 7, d i = d a + d b := by
          rw [Finset.sum_eq_add a b hab (fun i _ hi ↦ hzero i hi.1 hi.2)
            (fun h ↦ absurd (Finset.mem_univ a) h) (fun h ↦ absurd (Finset.mem_univ b) h)]
        omega
      by_cases ha1 : d a = 1
      · apply hda; ext i
        by_cases hia : i = a
        · subst hia; simp [ha1]
        · by_cases hib : i = b
          · subst hib; simp [Ne.symm hab]; omega
          · simp [hzero i hia hib, Ne.symm hia]
      · apply hdb; ext i
        by_cases hib : i = b
        · subst hib; simp; omega
        · by_cases hia : i = a
          · subst hia; simp [hab]; omega
          · simp [hzero i hia hib, Ne.symm hib]

/-- A multiaffine homogeneous polynomial of degree `2` whose variables lie in `{a, b}` (`a ≠ b`)
is `C c * (X a * X b)`. -/
theorem exists_C_mul_X_mul_X_of_vars_pair {P : MvPolynomial (Fin 7) K} {a b : Fin 7} (hab : a ≠ b)
    (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous 2) (hvars : ∀ i, i ∈ P.vars → i = a ∨ i = b) :
    ∃ c : K, P = C c * (X a * X b) := by
  refine ⟨P.coeff (Finsupp.single a 1 + Finsupp.single b 1), ?_⟩
  have hmon : C (P.coeff (Finsupp.single a 1 + Finsupp.single b 1)) * (X a * X b) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) (P.coeff (Finsupp.single a 1 + Finsupp.single b 1)) := by
    rw [X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
  rw [hmon]
  ext d
  rw [MvPolynomial.coeff_monomial]
  by_cases hd : d = Finsupp.single a 1 + Finsupp.single b 1
  · subst hd; simp
  · rw [ite_eq_right (Ne.symm hd)]
    by_contra hne
    have hdeg := hHom hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hzero : ∀ i : Fin 7, i ≠ a → i ≠ b → d i = 0 := fun i hia hib ↦ by
      by_contra hdi
      rcases hvars i ((MvPolynomial.mem_vars_iff_mem_support i).mpr
        ⟨d, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hdi⟩) with rfl | rfl
      · exact hia rfl
      · exact hib rfl
    have hsum : d a + d b = 2 := by
      have hs : ∑ i : Fin 7, d i = d a + d b := by
        rw [Finset.sum_eq_add a b hab (fun i _ hi ↦ hzero i hi.1 hi.2)
          (fun h ↦ absurd (Finset.mem_univ a) h) (fun h ↦ absurd (Finset.mem_univ b) h)]
      omega
    have hda_le : d a ≤ 1 := MvPolynomial.degreeOf_le_iff.mp (hMA a) d (MvPolynomial.mem_support_iff.mpr hne)
    have hdb_le : d b ≤ 1 := MvPolynomial.degreeOf_le_iff.mp (hMA b) d (MvPolynomial.mem_support_iff.mpr hne)
    apply hd; ext i
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hia : i = a
    · subst hia; simp [Ne.symm hab]; omega
    · by_cases hib : i = b
      · subst hib; simp [hab]; omega
      · simp [hzero i hia hib, Ne.symm hia, Ne.symm hib]

/-- If `P` is homogeneous of degree `r + 1` and `P = (X a - X b) * Q` (or more generally
`P = L * Q` with `L` homogeneous of degree `1`, `L ≠ 0`), then `Q` is homogeneous of degree `r`. -/
theorem isHomogeneous_of_mul_hom_one {L Q : MvPolynomial (Fin 7) K} {r : ℕ}
    (hL : L.IsHomogeneous 1) (hL0 : L ≠ 0) (hMul : (L * Q).IsHomogeneous (r + 1)) :
    Q.IsHomogeneous r := by
  classical
  have hdeg_eq (s : Fin 7 →₀ ℕ) : Finsupp.degree s = ∑ i : Fin 7, s i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi
  have hhc_self {f : MvPolynomial (Fin 7) K} {n : ℕ} (hf : f.IsHomogeneous n) :
      f.homogeneousComponent n = f := by
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hsn : Finsupp.degree s = n
    · rw [ite_eq_left hsn]
    · rw [ite_eq_right hsn]
      by_contra hne
      have hd := hf (Ne.symm hne)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hd
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hd
      exact hsn (hdeg_eq s ▸ hd)
  have hhc_zero {f : MvPolynomial (Fin 7) K} {n m : ℕ} (hf : f.IsHomogeneous n) (hnm : n ≠ m) :
      f.homogeneousComponent m = 0 := by
    ext s
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_homogeneousComponent]
    by_cases hsm : Finsupp.degree s = m
    · rw [ite_eq_left hsm]
      by_contra hne
      have hd := hf hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hd
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hd
      exact hnm (hd.symm.trans (hdeg_eq s ▸ hsm))
    · rw [ite_eq_right hsm]
  intro d hd
  by_contra hdeg_ne
  let k := ∑ i : Fin 7, d i
  have hk_ne : k ≠ r := by
    intro hk; apply hdeg_ne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]; exact hk
  have hQk_ne : Q.homogeneousComponent k ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff d) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_homogeneousComponent,
      ite_eq_left (hdeg_eq d)] at hc
    exact hd hc
  have hprod_ne : L * Q.homogeneousComponent k ≠ 0 := mul_ne_zero hL0 hQk_ne
  have hprod_hom : (L * Q.homogeneousComponent k).IsHomogeneous (k + 1) := by
    simpa [add_comm] using hL.mul (MvPolynomial.homogeneousComponent_isHomogeneous k Q)
  have hcomp_eq : (L * Q).homogeneousComponent (k + 1) = L * Q.homogeneousComponent k := by
    have hsum : L * Q = ∑ m ∈ (Q.support.image (fun s ↦ ∑ i : Fin 7, s i)), L * Q.homogeneousComponent m := by
      have hQsum : Q = ∑ m ∈ (Q.support.image (fun s ↦ ∑ i : Fin 7, s i)), Q.homogeneousComponent m := by
        ext s
        rw [MvPolynomial.coeff_sum]
        by_cases hs : s ∈ Q.support
        · rw [Finset.sum_eq_single (∑ i : Fin 7, s i)]
          · rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (hdeg_eq s)]
          · intro m _ hm
            rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right (hdeg_eq s ▸ Ne.symm hm)]
          · intro hnot; exact absurd (Finset.mem_image.mpr ⟨s, hs, rfl⟩) hnot
        · rw [MvPolynomial.notMem_support_iff.mp hs]
          symm
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [MvPolynomial.coeff_homogeneousComponent]
          split_ifs; exact MvPolynomial.notMem_support_iff.mp hs; rfl
      conv_lhs => rw [hQsum, Finset.mul_sum]
    rw [hsum, map_sum]
    by_cases hkmem : k ∈ Q.support.image (fun s ↦ ∑ i : Fin 7, s i)
    · rw [Finset.sum_eq_single k]
      · exact hhc_self hprod_hom
      · intro m _ hmk
        have hm_hom : (L * Q.homogeneousComponent m).IsHomogeneous (m + 1) := by
          simpa [add_comm] using hL.mul (MvPolynomial.homogeneousComponent_isHomogeneous m Q)
        exact hhc_zero hm_hom (by omega)
      · intro hnot; exact absurd hkmem hnot
    · exact absurd (Finset.mem_image.mpr ⟨d, MvPolynomial.mem_support_iff.mpr hd, rfl⟩) hkmem
  have hcomp_zero : (L * Q).homogeneousComponent (k + 1) = 0 :=
    hhc_zero hMul (by omega)
  rw [hcomp_eq] at hcomp_zero
  exact hprod_ne hcomp_zero

end CaseBInfra

/-! ## Section 2. Power-Series Order `r` and Order `r + 1` Bridge -/

section CaseBOrderBridge

variable {K : Type*} [Field K]

/-- Product of `d` power series with zero constant term has `coeff k = 0` for `k < d`,
`coeff d = ∏ coeff 1`, and `coeff (d + 1) = ∑_i (coeff 2 i) * ∏_{j ≠ i} coeff 1 j`. -/
private theorem coeff_lt_of_prod_zero_const {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Ser (Fin 11) K) (h0 : ∀ i ∈ s, PowerSeries.constantCoeff (g i) = 0) :
    ∀ k < s.card, PowerSeries.coeff k (∏ i ∈ s, g i) = 0 := by
  induction s using Finset.induction_on with
  | empty => intro k hk; simp at hk
  | @insert a t hat ih =>
    intro k hk
    rw [Finset.card_insert_of_notMem hat] at hk
    rw [Finset.prod_insert hat, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hadd := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0 a (Finset.mem_insert_self a t), zero_mul]
    · have hp2 : p.2 < t.card := by omega
      rw [ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) p.2 hp2, mul_zero]

private theorem coeff_card_of_prod_zero_const {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Ser (Fin 11) K) (h0 : ∀ i ∈ s, PowerSeries.constantCoeff (g i) = 0) :
    PowerSeries.coeff s.card (∏ i ∈ s, g i) = ∏ i ∈ s, PowerSeries.coeff 1 (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat, Finset.prod_insert hat,
      PowerSeries.coeff_mul, Finset.sum_eq_single (1, t.card)]
    · rw [ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))]
    · intro p hp hne
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0 a (Finset.mem_insert_self a t), zero_mul]
      · have hp2 : p.2 < t.card := by
          rcases p with ⟨p1, p2⟩; dsimp only at hadd hne hp1 ⊢
          by_contra hge
          have hp1_eq : p1 = 1 := by omega
          have hp2_eq : p2 = t.card := by omega
          exact hne (Prod.ext hp1_eq hp2_eq)
        rw [coeff_lt_of_prod_zero_const t g (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) p.2 hp2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot

private theorem coeff_card_succ_of_prod_zero_const {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Ser (Fin 11) K) (h0 : ∀ i ∈ s, PowerSeries.constantCoeff (g i) = 0) :
    PowerSeries.coeff (s.card + 1) (∏ i ∈ s, g i) =
      ∑ i ∈ s, PowerSeries.coeff 2 (g i) * ∏ j ∈ s.erase i, PowerSeries.coeff 1 (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat, PowerSeries.coeff_mul]
    have hsub : ({(1, t.card + 1), (2, t.card)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (t.card + 1 + 1) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.mem_antidiagonal]
      rcases hp with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · have hne : ((1, t.card + 1) : ℕ × ℕ) ≠ (2, t.card) := by
        intro h; have := (Prod.mk.inj h).1; omega
      rw [Finset.sum_pair hne, coeff_card_of_prod_zero_const t g (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hat,
        Finset.erase_insert hat, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ hat (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [hat])]
      ring
    · intro p hp hnot
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0 a (Finset.mem_insert_self a t), zero_mul]
      · have hp2 : p.2 < t.card := by
          rcases p with ⟨p1, p2⟩; dsimp only at hadd hp1
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
          by_contra hge
          by_cases hp1_1 : p1 = 1
          · exact hnot.1 ⟨hp1_1, by omega⟩
          · by_cases hp1_2 : p1 = 2
            · exact hnot.2 ⟨hp1_2, by omega⟩
            · omega
        rw [coeff_lt_of_prod_zero_const t g (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) p.2 hp2, mul_zero]

private theorem coeff_lt_pow_zero_const (u : Ser (Fin 11) K) (h0 : PowerSeries.constantCoeff u = 0)
    (n : ℕ) : ∀ k < n, PowerSeries.coeff k (u ^ n) = 0 := by
  have hprod : u ^ n = ∏ _i ∈ Finset.range n, u := by simp
  rw [hprod]
  intro k hk
  exact coeff_lt_of_prod_zero_const (Finset.range n) (fun _ ↦ u) (fun _ _ ↦ h0) k (by simpa using hk)

private theorem coeff_pow_zero_const (u : Ser (Fin 11) K) (h0 : PowerSeries.constantCoeff u = 0)
    (n : ℕ) : PowerSeries.coeff n (u ^ n) = (PowerSeries.coeff 1 u) ^ n := by
  have hprod : u ^ n = ∏ _i ∈ Finset.range n, u := by simp
  rw [hprod]
  simpa using coeff_card_of_prod_zero_const (Finset.range n) (fun _ ↦ u) (fun _ _ ↦ h0)

private theorem coeff_pow_succ_zero_const (u : Ser (Fin 11) K) (h0 : PowerSeries.constantCoeff u = 0)
    (n : ℕ) : PowerSeries.coeff (n + 1) (u ^ n) = (n : MvPolynomial (Fin 11) K) * PowerSeries.coeff 2 u * (PowerSeries.coeff 1 u) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hprod : u ^ (m + 1) = ∏ _i ∈ Finset.range (m + 1), u := by simp
    rw [hprod]
    have h1 := coeff_card_succ_of_prod_zero_const (Finset.range (m + 1)) (fun _ ↦ u) (fun _ _ ↦ h0)
    simp only [Finset.card_range] at h1
    rw [h1]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        PowerSeries.coeff 2 u * ∏ _j ∈ (Finset.range (m + 1)).erase i, PowerSeries.coeff 1 u =
        PowerSeries.coeff 2 u * (PowerSeries.coeff 1 u) ^ m := fun i hi ↦ by
      rw [Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.add_sub_cancel]
    ring

private theorem coeff_hom_lt_aeval_ser {F : Fin 7 → Ser (Fin 11) K}
    (hF0 : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    {P : MvPolynomial (Fin 7) K} {r : ℕ} (hP : P.IsHomogeneous r) {k : ℕ} (hk : k < r) :
    PowerSeries.coeff k (MvPolynomial.aeval F P) = 0 := by
  have hcoeff_alg (c : K) (u : Ser (Fin 11) K) (d : ℕ) :
      PowerSeries.coeff d (algebraMap K (Ser (Fin 11) K) c * u) = C c * PowerSeries.coeff d u := by
    have halg : algebraMap K (Ser (Fin 11) K) c = PowerSeries.C (C c) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (Ser (Fin 11) K)]; rfl
    rw [halg, PowerSeries.coeff_C_mul]
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [MvPolynomial.monomial_eq, map_mul (MvPolynomial.aeval F), aeval_C, hcoeff_alg]
  have hprod_eq : MvPolynomial.aeval F (d.prod fun i e ↦ (X i : MvPolynomial (Fin 7) K) ^ e) =
      ∏ i : Fin 7, F i ^ d i := by
    dsimp only [Finsupp.prod]
    rw [map_prod, ← Finset.prod_subset (Finset.subset_univ d.support)]
    · refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, aeval_X]
    · intro i _ hnot
      have h0 : d i = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [h0, pow_zero]
  rw [hprod_eq]
  have hvan : ∀ (s : Finset (Fin 7)) (m : ℕ), m < ∑ i ∈ s, d i →
      PowerSeries.coeff m (∏ i ∈ s, F i ^ d i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro m hm; simp at hm
    | @insert a t hat ih =>
      intro m hm
      rw [Finset.sum_insert hat] at hm
      rw [Finset.prod_insert hat, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 < d a
      · rw [coeff_lt_pow_zero_const (F a) (hF0 a) (d a) p.1 hp1, zero_mul]
      · rw [ih p.2 (by omega), mul_zero]
  rw [hvan Finset.univ k (hdeg.symm ▸ hk), mul_zero]

/-- Exact Order-`r` coefficient of `aeval F P` for homogeneous `P` of degree `r`. -/
theorem coeff_hom_aeval_ser {F : Fin 7 → Ser (Fin 11) K}
    (hF0 : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    {P : MvPolynomial (Fin 7) K} {r : ℕ} (hP : P.IsHomogeneous r) :
    PowerSeries.coeff r (MvPolynomial.aeval F P) =
      MvPolynomial.aeval (fun i ↦ PowerSeries.coeff 1 (F i)) P := by
  have hcoeff_alg (c : K) (u : Ser (Fin 11) K) (d : ℕ) :
      PowerSeries.coeff d (algebraMap K (Ser (Fin 11) K) c * u) = C c * PowerSeries.coeff d u := by
    have halg : algebraMap K (Ser (Fin 11) K) c = PowerSeries.C (C c) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (Ser (Fin 11) K)]; rfl
    rw [halg, PowerSeries.coeff_C_mul]
  rw [P.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [MvPolynomial.monomial_eq, map_mul (MvPolynomial.aeval F), aeval_C, hcoeff_alg,
    map_mul (MvPolynomial.aeval _), aeval_C, algebraMap_eq]
  congr 1
  have hprodF : MvPolynomial.aeval F (d.prod fun i e ↦ (X i : MvPolynomial (Fin 7) K) ^ e) = ∏ i : Fin 7, F i ^ d i := by
    dsimp only [Finsupp.prod]
    rw [map_prod, ← Finset.prod_subset (Finset.subset_univ d.support)]
    · refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, aeval_X]
    · intro i _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
  have hprod1 : MvPolynomial.aeval (fun i ↦ PowerSeries.coeff 1 (F i)) (d.prod fun i e ↦ (X i : MvPolynomial (Fin 7) K) ^ e) =
      ∏ i : Fin 7, (PowerSeries.coeff 1 (F i)) ^ d i := by
    dsimp only [Finsupp.prod]
    rw [map_prod, ← Finset.prod_subset (Finset.subset_univ d.support)]
    · refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, aeval_X]
    · intro i _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
  rw [hprodF, hprod1, ← hdeg]
  have hprod_coeff : ∀ s : Finset (Fin 7),
      PowerSeries.coeff (∑ i ∈ s, d i) (∏ i ∈ s, F i ^ d i) =
      ∏ i ∈ s, (PowerSeries.coeff 1 (F i)) ^ d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.prod_insert hat, Finset.prod_insert hat,
        PowerSeries.coeff_mul, Finset.sum_eq_single (d a, ∑ i ∈ t, d i)]
      · rw [coeff_pow_zero_const (F a) (hF0 a), ih]
      · intro p hp hne
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 < d a
        · rw [coeff_lt_pow_zero_const (F a) (hF0 a) (d a) p.1 hp1, zero_mul]
        · have hp2 : p.2 < ∑ i ∈ t, d i := by
            rcases p with ⟨p1, p2⟩; dsimp only at hadd hne hp1 ⊢
            by_contra hge
            exact hne (Prod.ext (by omega) (by omega))
          have hvan : ∀ (u : Finset (Fin 7)) (m : ℕ), m < ∑ i ∈ u, d i →
              PowerSeries.coeff m (∏ i ∈ u, F i ^ d i) = 0 := by
            intro u; induction u using Finset.induction_on with
            | empty => intro m hm; simp at hm
            | @insert x y hxy ihy =>
              intro m hm; rw [Finset.sum_insert hxy] at hm
              rw [Finset.prod_insert hxy, PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun q hq ↦ ?_
              have hqadd := Finset.mem_antidiagonal.mp hq
              by_cases hq1 : q.1 < d x
              · rw [coeff_lt_pow_zero_const (F x) (hF0 x) (d x) q.1 hq1, zero_mul]
              · rw [ihy q.2 (by omega), mul_zero]
          rw [hvan t p.2 hp2, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  exact hprod_coeff Finset.univ

/-- Exact Order-`(r + 1)` coefficient of `aeval F P` for homogeneous `P` of degree `r`:
`∑ i : Fin 7, aeval (coeff 1 ∘ F) (pderiv i P) * coeff 2 (F i)`! -/
theorem coeff_hom_succ_aeval_ser {F : Fin 7 → Ser (Fin 11) K}
    (hF0 : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    {P : MvPolynomial (Fin 7) K} {r : ℕ} (hP : P.IsHomogeneous r) :
    PowerSeries.coeff (r + 1) (MvPolynomial.aeval F P) =
      ∑ i : Fin 7, MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (F j)) (pderiv i P) *
        PowerSeries.coeff 2 (F i) := by
  have hcoeff_alg (c : K) (u : Ser (Fin 11) K) (d : ℕ) :
      PowerSeries.coeff d (algebraMap K (Ser (Fin 11) K) c * u) = C c * PowerSeries.coeff d u := by
    have halg : algebraMap K (Ser (Fin 11) K) c = PowerSeries.C (C c) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (Ser (Fin 11) K)]; rfl
    rw [halg, PowerSeries.coeff_C_mul]
  rw [P.as_sum, map_sum, map_sum]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  have hL : PowerSeries.coeff (r + 1) (MvPolynomial.aeval F (monomial d (P.coeff d))) =
      C (P.coeff d) * ∑ i : Fin 7,
        ((d i : MvPolynomial (Fin 11) K) * PowerSeries.coeff 2 (F i) *
          (PowerSeries.coeff 1 (F i)) ^ (d i - 1)) *
        ∏ j ∈ Finset.univ.erase i, (PowerSeries.coeff 1 (F j)) ^ d j := by
    rw [MvPolynomial.monomial_eq, map_mul (MvPolynomial.aeval F), aeval_C, hcoeff_alg]
    congr 1
    have hprodF : MvPolynomial.aeval F (d.prod fun i e ↦ (X i : MvPolynomial (Fin 7) K) ^ e) = ∏ i : Fin 7, F i ^ d i := by
      dsimp only [Finsupp.prod]
      rw [map_prod, ← Finset.prod_subset (Finset.subset_univ d.support)]
      · refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, aeval_X]
      · intro i _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
    rw [hprodF, ← hdeg]
    have hvan : ∀ (u : Finset (Fin 7)) (m : ℕ), m < ∑ i ∈ u, d i →
        PowerSeries.coeff m (∏ i ∈ u, F i ^ d i) = 0 := by
      intro u; induction u using Finset.induction_on with
      | empty => intro m hm; simp at hm
      | @insert x y hxy ihy =>
        intro m hm; rw [Finset.sum_insert hxy] at hm
        rw [Finset.prod_insert hxy, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hqadd := Finset.mem_antidiagonal.mp hq
        by_cases hq1 : q.1 < d x
        · rw [coeff_lt_pow_zero_const (F x) (hF0 x) (d x) q.1 hq1, zero_mul]
        · rw [ihy q.2 (by omega), mul_zero]
    have htop : ∀ u : Finset (Fin 7),
        PowerSeries.coeff (∑ i ∈ u, d i) (∏ i ∈ u, F i ^ d i) =
        ∏ i ∈ u, (PowerSeries.coeff 1 (F i)) ^ d i := by
      intro u; induction u using Finset.induction_on with
      | empty => simp
      | @insert x y hxy ihy =>
        rw [Finset.sum_insert hxy, Finset.prod_insert hxy, Finset.prod_insert hxy,
          PowerSeries.coeff_mul, Finset.sum_eq_single (d x, ∑ i ∈ y, d i)]
        · rw [coeff_pow_zero_const (F x) (hF0 x), ihy]
        · intro p hp hne
          have hadd := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 < d x
          · rw [coeff_lt_pow_zero_const (F x) (hF0 x) (d x) p.1 hp1, zero_mul]
          · rw [hvan y p.2 (by rcases p with ⟨p1, p2⟩; dsimp only at hadd hne hp1 ⊢; by_contra hge; exact hne (Prod.ext (by omega) (by omega))), mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
    have hsucc : ∀ s : Finset (Fin 7),
        PowerSeries.coeff ((∑ i ∈ s, d i) + 1) (∏ i ∈ s, F i ^ d i) =
        ∑ i ∈ s, ((d i : MvPolynomial (Fin 11) K) * PowerSeries.coeff 2 (F i) *
          (PowerSeries.coeff 1 (F i)) ^ (d i - 1)) *
          ∏ j ∈ s.erase i, (PowerSeries.coeff 1 (F j)) ^ d j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.prod_insert hat, PowerSeries.coeff_mul]
        have hsub : ({(d a, (∑ i ∈ t, d i) + 1), (d a + 1, ∑ i ∈ t, d i)} : Finset (ℕ × ℕ)) ⊆
            Finset.antidiagonal (d a + ∑ i ∈ t, d i + 1) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rw [Finset.mem_antidiagonal]
          rcases hp with rfl | rfl <;> omega
        rw [← Finset.sum_subset hsub]
        · have hne : ((d a, (∑ i ∈ t, d i) + 1) : ℕ × ℕ) ≠ (d a + 1, ∑ i ∈ t, d i) := by
            intro h; have := (Prod.mk.inj h).1; omega
          rw [Finset.sum_pair hne, coeff_pow_zero_const (F a) (hF0 a),
            coeff_pow_succ_zero_const (F a) (hF0 a), htop t, ih, Finset.sum_insert hat,
            Finset.erase_insert hat, Finset.mul_sum, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hia : i ≠ a := fun h ↦ hat (h ▸ hi)
          rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [hat])]
          ring
        · intro p hp hnot
          have hadd := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 < d a
          · rw [coeff_lt_pow_zero_const (F a) (hF0 a) (d a) p.1 hp1, zero_mul]
          · have hp2 : p.2 < ∑ i ∈ t, d i := by
              rcases p with ⟨p1, p2⟩; dsimp only at hadd hp1
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
              by_contra hge
              by_cases h1 : p1 = d a
              · exact hnot.1 ⟨h1, by omega⟩
              · by_cases h2 : p1 = d a + 1
                · exact hnot.2 ⟨h2, by omega⟩
                · omega
            rw [hvan t p.2 hp2, mul_zero]
    exact hsucc Finset.univ
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpd_mon : pderiv i (monomial d (P.coeff d)) =
      if d i = 0 then 0 else monomial (d - Finsupp.single i 1) (P.coeff d * (d i : K)) := by
    ext s
    rw [MvPolynomial.coeff_pderiv]
    by_cases hdi : d i = 0
    · rw [ite_eq_left hdi, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial]
      have hne : d ≠ s + Finsupp.single i 1 := fun h ↦ by
        have := congrFun (congrArg DFunLike.coe h) i
        simp [hdi] at this
      rw [ite_eq_right hne, zero_mul]
    · rw [ite_eq_right hdi, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : d - Finsupp.single i 1 = s ↔ d = s + Finsupp.single i 1 := by
        constructor
        · intro h; rw [← h]
          ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hji : j = i
          · subst hji; simp; omega
          · simp [Ne.symm hji]
        · intro h; rw [h]
          ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          by_cases hji : j = i
          · subst hji; simp
          · simp [Ne.symm hji]
      by_cases heq : d = s + Finsupp.single i 1
      · rw [ite_eq_left heq, ite_eq_left (hiff.mpr heq)]
        have hsi : (s i : K) + 1 = (d i : K) := by
          have := congrFun (congrArg DFunLike.coe heq) i
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
          rw [this, Nat.cast_add_one]
        rw [hsi]
      · rw [ite_eq_right heq, ite_eq_right (mt hiff.mp heq), zero_mul]
  rw [hpd_mon]
  by_cases hdi : d i = 0
  · simp [hdi]
  · rw [ite_eq_right hdi, MvPolynomial.monomial_eq, map_mul (MvPolynomial.aeval _), aeval_C,
      algebraMap_eq, map_mul, map_natCast]
    have hprod1 : MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (F j))
        ((d - Finsupp.single i 1).prod fun j e ↦ (X j : MvPolynomial (Fin 7) K) ^ e) =
        (PowerSeries.coeff 1 (F i)) ^ (d i - 1) *
        ∏ j ∈ Finset.univ.erase i, (PowerSeries.coeff 1 (F j)) ^ d j := by
      dsimp only [Finsupp.prod]
      rw [map_prod, Finset.prod_subset (Finset.subset_univ _)]
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, map_pow, aeval_X]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji.symm]
      · intro j _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero, map_one]
    rw [hprod1]; ring

/-- Order-`r` usable-face extraction from a formal power-series identity `aeval (Ψ c) P = U * aeval (Ψ 0) P`
with `constantCoeff U = 1`. -/
theorem caseB_order_r_usable_of_ser_eq {M : Fin 4 → Matrix (Fin 7) (Fin 11) K}
    {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (M c) i)
    {P_r P_next : MvPolynomial (Fin 7) K} {r : ℕ}
    (hPr : P_r.IsHomogeneous r) (hPnext : P_next.IsHomogeneous (r + 1))
    {c : Fin 4} {U : Ser (Fin 11) K} (hU0 : PowerSeries.constantCoeff U = 1)
    (heq : MvPolynomial.aeval (Ψ c) (P_r + P_next) = U * MvPolynomial.aeval (Ψ 0) (P_r + P_next)) :
    MvPolynomial.aeval (jacLin (M c)) P_r = MvPolynomial.aeval (jacLin (M 0)) P_r := by
  have hc := congrArg (PowerSeries.coeff r) heq
  rw [map_add, map_add, map_add, coeff_hom_aeval_ser (h0 c) hPr,
    coeff_hom_lt_aeval_ser (h0 c) hPnext (Nat.lt_succ_self r), add_zero] at hc
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, r)] at hc
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU0, one_mul, map_add,
      coeff_hom_aeval_ser (h0 0) hPr,
      coeff_hom_lt_aeval_ser (h0 0) hPnext (Nat.lt_succ_self r), add_zero] at hc
    simpa only [h1] using hc
  · intro p hp hne
    have hadd := Finset.mem_antidiagonal.mp hp
    have hp2 : p.2 < r := by
      rcases p with ⟨p1, p2⟩; dsimp only at hadd hne ⊢
      by_contra hge; exact hne (Prod.ext (by omega) (by omega))
    rw [map_add, coeff_hom_lt_aeval_ser (h0 0) hPr hp2,
      coeff_hom_lt_aeval_ser (h0 0) hPnext (Nat.lt_succ_of_lt hp2), add_zero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add r)) hnot

/-- Exact Order-`r` and Order-`(r + 1)` unusable-face extraction from `aeval (Ψ c) (P_r + P_next) = U * aeval (Ψ 0) (P_r + P_next)`
with `constantCoeff U = 0` and `coeff 1 U = linForm11 e`. -/
theorem caseB_order_r_and_succ_unusable_of_ser_eq {M : Fin 4 → Matrix (Fin 7) (Fin 11) K}
    {H : Fin 7 → Fin 7 → K} {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (M c) i)
    (h2 : ∀ c i, PowerSeries.coeff 2 (Ψ c i) = upperQuad H c i)
    {P_r P_next : MvPolynomial (Fin 7) K} {r : ℕ}
    (hPr : P_r.IsHomogeneous r) (hPnext : P_next.IsHomogeneous (r + 1))
    {c : Fin 4} {U : Ser (Fin 11) K} {e : Fin 11 → K}
    (hU0 : PowerSeries.constantCoeff U = 0) (hU1 : PowerSeries.coeff 1 U = linForm11 e)
    (heq : MvPolynomial.aeval (Ψ c) (P_r + P_next) = U * MvPolynomial.aeval (Ψ 0) (P_r + P_next)) :
    MvPolynomial.aeval (jacLin (M c)) P_r = 0 ∧
    MvPolynomial.aeval (jacLin (M c)) P_next +
      ∑ k : Fin 3, MvPolynomial.aeval (jacLin (M c)) (pderiv (Fin.natAdd 4 k) P_r) *
        lowerQuad H (upSolveFace c k) =
      linForm11 e * MvPolynomial.aeval (jacLin (M 0)) P_r := by
  constructor
  · have hc := congrArg (PowerSeries.coeff r) heq
    rw [map_add, map_add, map_add, coeff_hom_aeval_ser (h0 c) hPr,
      coeff_hom_lt_aeval_ser (h0 c) hPnext (Nat.lt_succ_self r), add_zero] at hc
    rw [PowerSeries.coeff_mul] at hc
    have hR0 : ∑ p ∈ Finset.antidiagonal r, PowerSeries.coeff p.1 U *
        PowerSeries.coeff p.2 (MvPolynomial.aeval (Ψ 0) P_r + MvPolynomial.aeval (Ψ 0) P_next) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hU0, zero_mul]
      · have hp2 : p.2 < r := by omega
        rw [map_add, coeff_hom_lt_aeval_ser (h0 0) hPr hp2,
          coeff_hom_lt_aeval_ser (h0 0) hPnext (Nat.lt_succ_of_lt hp2), add_zero, mul_zero]
    rw [hR0] at hc
    simpa only [h1] using hc
  · have hc := congrArg (PowerSeries.coeff (r + 1)) heq
    rw [map_add, map_add, map_add, coeff_hom_succ_aeval_ser (h0 c) hPr,
      coeff_hom_aeval_ser (h0 c) hPnext] at hc
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, r)] at hc
    · rw [hU1, map_add, coeff_hom_aeval_ser (h0 0) hPr,
        coeff_hom_lt_aeval_ser (h0 0) hPnext (Nat.lt_succ_self r), add_zero] at hc
      have hsum3 : (∑ i : Fin 7, MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (Ψ c j)) (pderiv i P_r) *
            PowerSeries.coeff 2 (Ψ c i)) =
          ∑ k : Fin 3, MvPolynomial.aeval (jacLin (M c)) (pderiv (Fin.natAdd 4 k) P_r) *
            lowerQuad H (upSolveFace c k) := by
        simp only [h1, h2, Fin.sum_univ_seven, Fin.sum_univ_three, upperQuad, mul_zero, zero_add]
        rfl
      rw [hsum3, add_comm] at hc
      simpa only [h1] using hc
    · intro p hp hne
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hU0, zero_mul]
      · have hp2 : p.2 < r := by
          rcases p with ⟨p1, p2⟩; dsimp only at hadd hne hp1 ⊢
          by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [map_add, coeff_hom_lt_aeval_ser (h0 0) hPr hp2,
          coeff_hom_lt_aeval_ser (h0 0) hPnext (Nat.lt_succ_of_lt hp2), add_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot

end CaseBOrderBridge

/-! ## Section 3. Dead-Face / Usable-Face Exclusions & Exact `w02` Multiaffine Degree Census -/

section W02CensusAndExclusions

variable {K : Type*} [Field K] [CharZero K]

/-- **Shared `p = 0` (`core` / `w02`) Usable Face-4 Pencil Exclusion:**
If `P` is multiaffine, homogeneous of degree `r ≥ 1`, and satisfies usable face-4 invariance
`aeval (jacLin (stratumJac 0 q 3)) P = aeval (jacLin (stratumJac 0 q 0)) P`, then:
- `r = 1`: `∃ c : K, P = C c * X 4`,
- `r ≥ 2`: `P = 0`.
Hence NO two `K`-linearly independent multiaffine polynomials vanishing at `0` can both satisfy
usable face-4 invariance (in Case (b), canceling the 1D degree-1 leading form leaves a nonzero
pencil member of order `≥ 2`, impossible)! -/
theorem p0_usable_face4_leading_form (q : K) {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hinv : MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P =
            MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P) :
    (r = 1 ∧ ∃ c : K, P = C c * X 4) ∨ (2 ≤ r ∧ P = 0) := by
  have hvars : ∀ i : Fin 7, i ∈ P.vars → i = 4 := fun i hi ↦ by
    by_contra hne; exact reg_order1_face4_vars_subset_l1 q P hinv i hne hi
  by_cases hr1 : r = 1
  · subst hr1; exact Or.inl ⟨rfl, exists_C_mul_X_of_vars_singleton hHom hvars⟩
  · right; refine ⟨by omega, ?_⟩
    exact eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := {4}) hMA hHom
      (fun i hi ↦ by simp [hvars i hi]) (by simp; omega)

/-- **Shared `p = 0` (`core` / `w02`) Usable Face-3 + Unusable Face-4 Exclusion:**
Usable face 3 restricts `vars P ⊆ {l₁, l₃}`, on which `stratumJac 0 q 3` (face 4) is surjective,
so unusable face 4 forces `P = 0`. -/
theorem p0_usable_face3_of_unusable_face4_eq_zero (q : K) {P : MvPolynomial (Fin 7) K}
    (hinv3 : MvPolynomial.aeval (jacLin (stratumJac 0 q 2)) P =
             MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P)
    (hzero4 : MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P = 0) :
    P = 0 := by
  refine eq_zero_of_aeval_jacLin_eq_zero_of_proj_surj (S := {4, 6}) ?_ hzero4 ?_
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne; push Not at hne
    exact vars_subset_of_p0_face3_eq q hinv3 i hne.1 hne.2 hi
  · intro y
    refine ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, y 6, y 4], ?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    dsimp only [RegCascade.act]
    rw [sum_univ_eleven_cb]
    rcases hi with rfl | rfl <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)

/-- **Shared `p = 0` (`core` / `w02`) `DF-3` + Unusable Face-4 Exclusion:**
When face 3 is dead (`vars P ⊆ {s₀, w₀₃, l₃}`), `stratumJac 0 q 3` (face 4) projects surjectively
onto `{s₀, w₀₃, l₃}`, forcing `P = 0`. -/
theorem p0_df3_unusable_face4_eq_zero (q : K) {P : MvPolynomial (Fin 7) K}
    (hdead : ∀ i, i ∈ P.vars → i ∈ ({0, 3, 6} : Finset (Fin 7)))
    (hzero4 : MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P = 0) :
    P = 0 := by
  refine eq_zero_of_aeval_jacLin_eq_zero_of_proj_surj hdead hzero4 ?_
  intro y
  refine ⟨![0, 0, 0, 0, y 0, 0, 0, 0, 0, y 6, y 3], ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  dsimp only [RegCascade.act]
  rw [sum_univ_eleven_cb]
  rcases hi with rfl | rfl | rfl <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)

/-- **Shared `p = 0` (`core` / `w02`) `DF-2` + Unusable Face-4 Exclusion:**
When face 2 is dead (`vars P ⊆ {s₀, w₀₁, l₁}`), `stratumJac 0 q 3` (face 4) projects surjectively
onto `{s₀, w₀₁, l₁}`, forcing `P = 0`. -/
theorem p0_df2_unusable_face4_eq_zero (q : K) {P : MvPolynomial (Fin 7) K}
    (hdead : ∀ i, i ∈ P.vars → i ∈ ({0, 1, 4} : Finset (Fin 7)))
    (hzero4 : MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P = 0) :
    P = 0 := by
  refine eq_zero_of_aeval_jacLin_eq_zero_of_proj_surj hdead hzero4 ?_
  intro y
  refine ⟨![0, 0, 0, 0, y 0, 0, 0, y 1, 0, 0, y 4], ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  dsimp only [RegCascade.act]
  rw [sum_univ_eleven_cb]
  rcases hi with rfl | rfl | rfl <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)

/-- **`w02` `DF-4` Exclusion:**
When face 4 is dead on `w02`, all lags `{l₁, l₂, l₃}` are dead (`vars P ⊆ {s₀, w₀₁, w₀₂, w₀₃}`):
face 3 can be neither unusable (surjective projection onto `{0, 1, 2, 3}`) nor usable (`vars P ⊆ {4, 6}`). -/
theorem w02_df4_face3_eq_zero {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hHom : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hdead : ∀ i, i ∈ P.vars → i ∈ ({0, 1, 2, 3} : Finset (Fin 7)))
    (h3 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P = 0 ∨
          MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P = MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P) :
    P = 0 := by
  rcases h3 with hzero3 | hinv3
  · refine eq_zero_of_aeval_jacLin_eq_zero_of_proj_surj hdead hzero3 ?_
    intro y
    refine ⟨![0, 0, 0, y 0, 0, 0, y 1, 0, y 2, 0, y 3], ?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    dsimp only [RegCascade.act]
    rw [sum_univ_eleven_cb]
    rcases hi with rfl | rfl | rfl | rfl <;>
      (dsimp [w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)
  · have hvars_empty : ∀ i : Fin 7, i ∉ P.vars := fun i hi ↦ by
      have h1 := hdead i hi
      have h2 := vars_subset_of_p0_face3_eq (1 : K) hinv3 i
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl <;> exact h2 (by decide) (by decide) hi
    exact eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := ∅)
      (fun i ↦ by
        rw [MvPolynomial.degreeOf_le_iff]
        intro d hd; by_contra hgt
        exact hvars_empty i ((MvPolynomial.mem_vars_iff_mem_support i).mpr
          ⟨d, hd, Finsupp.mem_support_iff.mpr (by omega)⟩))
      hHom (fun i hi ↦ absurd hi (hvars_empty i)) (by simp; omega)

/-- **Hyperplane Factorization Lemma on `w02`, Face 4:**
For any multiaffine `P`, `aeval (jacLin (w02Jac (K := K) 3)) P = 0` holds iff `P = (X 5 - X 4) * Q`
for a multiaffine `Q` with `4 ∉ Q.vars` and `5 ∉ Q.vars`. -/
theorem w02_face4_factor {P : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine P)
    (hzero4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P = 0) :
    ∃ Q : MvPolynomial (Fin 7) K,
      P = (X 5 - X 4) * Q ∧ 4 ∉ Q.vars ∧ 5 ∉ Q.vars ∧ IsMultiaffine Q := by
  obtain ⟨A, B, hAB, h4A, h4B, hMA_A, hMA_B, _, _⟩ := multiaffine_decomp_var hMA 4
  obtain ⟨P₀₀, P₀₁, hA, h5_00, h5_01, hMA_00, hMA_01, hv00, hv01⟩ := multiaffine_decomp_var hMA_A 5
  obtain ⟨P₁₀, P₁₁, hB, h5_10, h5_11, hMA_10, hMA_11, hv10, hv11⟩ := multiaffine_decomp_var hMA_B 5
  have h4_00 : 4 ∉ P₀₀.vars := fun h ↦ h4A (hv00 4 h)
  have h4_01 : 4 ∉ P₀₁.vars := fun h ↦ h4A (hv01 4 h)
  have h4_10 : 4 ∉ P₁₀.vars := fun h ↦ h4B (hv10 4 h)
  have h4_11 : 4 ∉ P₁₁.vars := fun h ↦ h4B (hv11 4 h)
  -- On `w02Jac 3`, `(s₀, w₀₁, w₀₂, w₀₃, l₁ = l₂, l₃)` hit every point `(y 0, y 1, y 2, y 3, t, t, y 6)`!
  have heval_all (y : Fin 7 → K) (t : K) :
      MvPolynomial.eval y P₀₀ + t * (MvPolynomial.eval y P₀₁ + MvPolynomial.eval y P₁₀) +
        t ^ 2 * MvPolynomial.eval y P₁₁ = 0 := by
    let n : Fin 11 → K := ![0, 0, 0, t - y 3, y 0, 0, 0, y 1, 0, y 2, y 3]
    -- Wait: `l₃ = y02 + y024` so set `y02 = y 6 - y 2`!
    let n' : Fin 11 → K := ![0, 0, y 6 - y 2, t - y 3, y 0, 0, 0, y 1, 0, y 2, y 3]
    have hact : RegCascade.act (w02Jac (K := K) 3) n' = Function.update (Function.update y 4 t) 5 t := by
      ext i
      dsimp only [RegCascade.act]
      rw [sum_univ_eleven_cb]
      fin_cases i <;>
        (dsimp [n', w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, Function.update]; ring)
    have hp0 : MvPolynomial.eval (RegCascade.act (w02Jac (K := K) 3) n') P = 0 := by
      have hpull : MvPolynomial.eval (RegCascade.act (w02Jac (K := K) 3) n') P =
          MvPolynomial.eval n' (MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P) := by
        rw [eval_aeval_cb]
        refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ ?_)
        dsimp only [RegCascade.act, jacLin]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hpull, hzero4, map_zero]
    rw [hact, hAB, hA, hB] at hp0
    have heq_f (f : MvPolynomial (Fin 7) K) (h4 : 4 ∉ f.vars) (h5 : 5 ∉ f.vars) :
        MvPolynomial.eval (Function.update (Function.update y 4 t) 5 t) f = MvPolynomial.eval y f := by
      refine eval_eq_of_eq_on_vars_cb fun i hi ↦ ?_
      have hi5 : i ≠ 5 := fun h ↦ h5 (h ▸ hi)
      have hi4 : i ≠ 4 := fun h ↦ h4 (h ▸ hi)
      simp [hi5, hi4]
    simp only [map_add, map_mul, eval_X, Function.update_self, Function.update_of_ne (by decide : (4 : Fin 7) ≠ 5),
      heq_f P₀₀ h4_00 h5_00, heq_f P₀₁ h4_01 h5_01, heq_f P₁₀ h4_10 h5_10, heq_f P₁₁ h4_11 h5_11] at hp0
    linear_combination hp0
  have hP00_zero : P₀₀ = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 7) K)) one_ne_zero fun y _ ↦ ?_
    have h0 := heval_all y 0
    linear_combination h0
  have hP11_zero : P₁₁ = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 7) K)) one_ne_zero fun y _ ↦ ?_
    have h0 := heval_all y 0
    have h1 := heval_all y 1
    have hm1 := heval_all y (-1)
    have h2 : (2 : K) * MvPolynomial.eval y P₁₁ = 0 := by linear_combination h1 + hm1 - 2 * h0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hsum_zero : P₀₁ + P₁₀ = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 7) K)) one_ne_zero fun y _ ↦ ?_
    have h0 := heval_all y 0
    have h1 := heval_all y 1
    have hm1 := heval_all y (-1)
    have h2 : (2 : K) * (MvPolynomial.eval y P₀₁ + MvPolynomial.eval y P₁₀) = 0 := by
      linear_combination h1 - hm1
    rw [map_add]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hP10 : P₁₀ = -P₀₁ := eq_neg_of_add_eq_zero_right hsum_zero
  refine ⟨P₀₁, ?_, h4_01, h5_01, hMA_01⟩
  rw [hAB, hA, hB, hP00_zero, hP11_zero, hP10]
  ring

/-- **Exact Multiaffine Degree Census on `w02`, `Sf = {1, 2}, U = {3, 4}` (all degrees `r ≥ 1`):**
Dimensions are `1, 2, 1` in degrees `1, 2, 3` and `0` for `r ≥ 4`! -/
theorem w02_census_Sf12_U34 {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hinv2 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) P = MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P)
    (hzero4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P = 0) :
    (r = 1 ∧ ∃ c : K, P = C c * (X 5 - X 4)) ∨
    (r = 2 ∧ ∃ a₀ a₁ : K, P = (X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6)) ∨
    (r = 3 ∧ ∃ c : K, P = C c * ((X 5 - X 4) * X 1 * X 6)) ∨
    (4 ≤ r ∧ P = 0) := by
  obtain ⟨Q, hPQ, h4Q, h5Q, hMA_Q⟩ := w02_face4_factor hMA hzero4
  have hL_hom : (X 5 - X 4 : MvPolynomial (Fin 7) K).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K 5).sub (MvPolynomial.isHomogeneous_X K 4)
  have hL_ne : (X 5 - X 4 : MvPolynomial (Fin 7) K) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff (Finsupp.single 5 1)) h0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    simp [Finsupp.single_eq_single_iff] at hc
  have hQ_hom : Q.IsHomogeneous (r - 1) := by
    have hr' : r - 1 + 1 = r := Nat.sub_add_cancel hr
    exact isHomogeneous_of_mul_hom_one hL_hom hL_ne (by rw [hr', ← hPQ]; exact hHom)
  -- Cancel `(X 5 - X 4) ∘ J₂ = (X 5 - X 4) ∘ J₁ ≠ 0` to get `Q ∘ J₂ = Q ∘ J₁`!
  have hL_eq : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) (X 5 - X 4 : MvPolynomial (Fin 7) K) =
      MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) (X 5 - X 4 : MvPolynomial (Fin 7) K) := by
    simp only [map_sub, aeval_X, jacLin, sum_univ_eleven_cb]
    dsimp [w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]
  have hL_pull_ne : MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) (X 5 - X 4 : MvPolynomial (Fin 7) K) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 2 1)) h0
    simp only [map_sub, aeval_X, MvPolynomial.coeff_sub, coeff_jacLin, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    dsimp [w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at hc
    norm_num at hc
  have hQ_inv2 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) Q = MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) Q := by
    rw [hPQ, map_mul, map_mul, hL_eq] at hinv2
    exact mul_left_cancel₀ hL_pull_ne hinv2
  have hQ_023 := vars_subset_of_p0_face2_eq (1 : K) hQ_inv2
  have hQ_vars : ∀ i : Fin 7, i ∈ Q.vars → i = 1 ∨ i = 6 := fun i hi ↦ by
    fin_cases i
    · exact absurd hi hQ_023.1
    · exact Or.inl rfl
    · exact absurd hi hQ_023.2.1
    · exact absurd hi hQ_023.2.2
    · exact absurd hi h4Q
    · exact absurd hi h5Q
    · exact Or.inr rfl
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨c, rfl⟩ := exists_C_of_isHomogeneous_zero hQ_hom
    exact Or.inl ⟨rfl, c, by rw [hPQ]; ring⟩
  · by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨a₀, a₁, rfl⟩ := exists_lin_of_vars_pair (by decide : (1 : Fin 7) ≠ 6) hQ_hom hQ_vars
      exact Or.inr (Or.inl ⟨rfl, a₀, a₁, hPQ⟩)
    · by_cases hr3 : r = 3
      · subst hr3
        obtain ⟨c, rfl⟩ := exists_C_mul_X_mul_X_of_vars_pair (by decide : (1 : Fin 7) ≠ 6) hMA_Q hQ_hom hQ_vars
        exact Or.inr (Or.inr (Or.inl ⟨rfl, c, by rw [hPQ]; ring⟩))
      · right; right; right
        refine ⟨by omega, ?_⟩
        have hQ0 : Q = 0 := eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := {1, 6}) hMA_Q hQ_hom
          (fun i hi ↦ by rcases hQ_vars i hi with rfl | rfl <;> simp) (by simp; omega)
        rw [hPQ, hQ0, mul_zero]

/-- **Exact Multiaffine Degree Census on `w02`, `Sf = {1}, U = {2, 3, 4}` (all degrees `r ≥ 1`):**
Dimensions are `0, 1, 2, 1` in degrees `1, 2, 3, 4` and `0` for `r ≥ 5`! -/
theorem w02_census_Sf1_U234 {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hzero2 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) P = 0)
    (hzero4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P = 0) :
    (r = 1 ∧ P = 0) ∨
    (r = 2 ∧ ∃ c : K, P = C c * ((X 5 - X 4) * (X 6 - X 0 - X 2))) ∨
    (r = 3 ∧ ∃ a₀ a₁ : K, P = (X 5 - X 4) * (X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3)) ∨
    (r = 4 ∧ ∃ c : K, P = C c * ((X 5 - X 4) * (X 6 - X 0 - X 2) * X 1 * X 3)) ∨
    (5 ≤ r ∧ P = 0) := by
  obtain ⟨Q, hPQ, h4Q, h5Q, hMA_Q⟩ := w02_face4_factor hMA hzero4
  have hL_hom : (X 5 - X 4 : MvPolynomial (Fin 7) K).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K 5).sub (MvPolynomial.isHomogeneous_X K 4)
  have hL_ne : (X 5 - X 4 : MvPolynomial (Fin 7) K) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff (Finsupp.single 5 1)) h0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    simp [Finsupp.single_eq_single_iff] at hc
  have hQ_hom : Q.IsHomogeneous (r - 1) := by
    have hr' : r - 1 + 1 = r := Nat.sub_add_cancel hr
    exact isHomogeneous_of_mul_hom_one hL_hom hL_ne (by rw [hr', ← hPQ]; exact hHom)
  -- On `w02Jac 1`, `(X 5 - X 4) ∘ J₂ ≠ 0`, so `Q ∘ J₂ = 0`!
  have hL2_ne : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) (X 5 - X 4 : MvPolynomial (Fin 7) K) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single 2 1)) h0
    simp only [map_sub, aeval_X, MvPolynomial.coeff_sub, coeff_jacLin, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    dsimp [w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at hc
    norm_num at hc
  have hQ_zero2 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) Q = 0 := by
    rw [hPQ, map_mul] at hzero2
    exact (mul_eq_zero.mp hzero2).resolve_left hL2_ne
  -- Factor `Q = Q₀ + X 6 * Q₁` where `4, 5, 6 ∉ Q₀.vars, Q₁.vars`; on `w02Jac 1`, `X 6 = X 0 + X 2`!
  obtain ⟨Q₀, Q₁, hQ, h6_0, h6_1, hMA_Q0, hMA_Q1, hv0, hv1⟩ := multiaffine_decomp_var hMA_Q 6
  have h4_Q0 : 4 ∉ Q₀.vars := fun h ↦ h4Q (hv0 4 h)
  have h5_Q0 : 5 ∉ Q₀.vars := fun h ↦ h5Q (hv0 5 h)
  have h4_Q1 : 4 ∉ Q₁.vars := fun h ↦ h4Q (hv1 4 h)
  have h5_Q1 : 5 ∉ Q₁.vars := fun h ↦ h5Q (hv1 5 h)
  -- Evaluate `Q ∘ J₂ = 0` at `n = ![0, 0, y 0, 0, 0, y 1, 0, 0, y 2, y 3, 0]`:
  -- `s₀ = y 0, w₀₁ = y 1, w₀₂ = y 2, w₀₃ = y 3, l₃ = y 0 + y 2`!
  have hQ_rel : Q₀ + (X 0 + X 2) * Q₁ = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 7) K)) one_ne_zero fun y _ ↦ ?_
    let n : Fin 11 → K := ![0, 0, y 0, 0, 0, y 1, 0, 0, y 2, y 3, 0]
    have hact_i (i : Fin 7) (hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 7))) :
        RegCascade.act (w02Jac (K := K) 1) n i = y i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      dsimp only [RegCascade.act]; rw [sum_univ_eleven_cb]
      rcases hi with rfl | rfl | rfl | rfl <;>
        (dsimp [n, w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)
    have hact6 : RegCascade.act (w02Jac (K := K) 1) n 6 = y 0 + y 2 := by
      dsimp only [RegCascade.act]; rw [sum_univ_eleven_cb]
      dsimp [n, w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring
    have hevQ : MvPolynomial.eval (RegCascade.act (w02Jac (K := K) 1) n) Q = 0 := by
      have hpull : MvPolynomial.eval (RegCascade.act (w02Jac (K := K) 1) n) Q =
          MvPolynomial.eval n (MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) Q) := by
        rw [eval_aeval_cb]
        refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun i ↦ ?_)
        dsimp only [RegCascade.act, jacLin]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hpull, hQ_zero2, map_zero]
    have heq_f (f : MvPolynomial (Fin 7) K) (h4 : 4 ∉ f.vars) (h5 : 5 ∉ f.vars) (h6 : 6 ∉ f.vars) :
        MvPolynomial.eval (RegCascade.act (w02Jac (K := K) 1) n) f = MvPolynomial.eval y f := by
      refine eval_eq_of_eq_on_vars_cb fun i hi ↦ ?_
      fin_cases i
      · exact hact_i 0 (by decide)
      · exact hact_i 1 (by decide)
      · exact hact_i 2 (by decide)
      · exact hact_i 3 (by decide)
      · exact absurd hi h4
      · exact absurd hi h5
      · exact absurd hi h6
    rw [hQ, map_add, map_mul, eval_X, hact6, heq_f Q₀ h4_Q0 h5_Q0 h6_0, heq_f Q₁ h4_Q1 h5_Q1 h6_1] at hevQ
    simpa [map_add, map_mul, eval_X] using hevQ
  -- Multiaffinity of `Q₀` forces `0 ∉ Q₁.vars` and `2 ∉ Q₁.vars`!
  have hQ0_eq : Q₀ = -((X 0 + X 2) * Q₁) := eq_neg_of_add_eq_zero_left hQ_rel
  have h0_Q1 : 0 ∉ Q₁.vars := by
    intro hmem
    obtain ⟨A, B, hAB, h0A, h0B, _, _, _, _⟩ := multiaffine_decomp_var hMA_Q1 0
    have hB_ne : B ≠ 0 := by
      intro h0; subst h0; rw [mul_zero, add_zero] at hAB; exact h0A (hAB ▸ hmem)
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hB_ne
    have hd0 : d 0 = 0 := by
      by_contra hne
      exact h0B ((MvPolynomial.mem_vars_iff_mem_support 0).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩)
    -- Coefficient of `d + single 0 2` in `Q₀` must be 0 (since `degreeOf 0 Q₀ ≤ 1`),
    -- but in `-(X 0 + X 2) * (A + X 0 * B)` it equals `-B.coeff d ≠ 0`!
    let e := d + Finsupp.single 0 2
    have hQ0_e : Q₀.coeff e = 0 := by
      by_contra hne
      have hle := MvPolynomial.degreeOf_le_iff.mp (hMA_Q0 0) e (MvPolynomial.mem_support_iff.mpr hne)
      simp only [e, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    have hRHS_e : (-((X 0 + X 2) * Q₁)).coeff e = -B.coeff d := by
      rw [hAB]
      have hexp : -((X 0 + X 2) * (A + X 0 * B)) = -(X 0 * A) - (X 2 * A) - (X 2 * (X 0 * B)) - (X 0 * (X 0 * B)) := by ring
      rw [hexp, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg]
      have hc0 (f : MvPolynomial (Fin 7) K) (h0f : 0 ∉ f.vars) (m : Fin 7 →₀ ℕ) (hm0 : m 0 ≠ 0) : f.coeff m = 0 := by
        by_contra hne
        exact h0f ((MvPolynomial.mem_vars_iff_mem_support 0).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hm0⟩)
      have h1 : (X 0 * A).coeff e = 0 := by
        rw [MvPolynomial.coeff_X_mul']
        split_ifs with hle
        · exact hc0 A h0A _ (by simp [e, hd0])
        · rfl
      have h2 : (X 2 * A).coeff e = 0 := by
        rw [MvPolynomial.coeff_X_mul']
        split_ifs with hle
        · exact hc0 A h0A _ (by simp [e, hd0])
        · rfl
      have h3 : (X 2 * (X 0 * B)).coeff e = 0 := by
        rw [MvPolynomial.coeff_X_mul']
        split_ifs with hle1
        · rw [MvPolynomial.coeff_X_mul']
          split_ifs with hle2
          · exact hc0 B h0B _ (by simp [e, hd0])
          · rfl
        · rfl
      have h4 : (X 0 * (X 0 * B)).coeff e = B.coeff d := by
        have hmem1 : 0 ∈ e.support := by rw [Finsupp.mem_support_iff]; simp [e]
        have hmem2 : 0 ∈ (e - Finsupp.single 0 1).support := by rw [Finsupp.mem_support_iff]; simp [e]
        rw [MvPolynomial.coeff_X_mul', ite_eq_left hmem1, MvPolynomial.coeff_X_mul', ite_eq_left hmem2]
        congr 1; ext i
        simp only [Finsupp.tsub_apply, e, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hi : i = 0
        · subst hi; simp
        · simp [Ne.symm hi]
      rw [h1, h2, h3, h4]; ring
    rw [hQ0_eq, hRHS_e] at hQ0_e
    exact MvPolynomial.mem_support_iff.mp hd (neg_eq_zero.mp hQ0_e)
  have h2_Q1 : 2 ∉ Q₁.vars := by
    intro hmem
    obtain ⟨A, B, hAB, h2A, h2B, _, _, _, _⟩ := multiaffine_decomp_var hMA_Q1 2
    have hB_ne : B ≠ 0 := by
      intro h0; subst h0; rw [mul_zero, add_zero] at hAB; exact h2A (hAB ▸ hmem)
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hB_ne
    have hd2 : d 2 = 0 := by
      by_contra hne
      exact h2B ((MvPolynomial.mem_vars_iff_mem_support 2).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩)
    let e := d + Finsupp.single 2 2
    have hQ0_e : Q₀.coeff e = 0 := by
      by_contra hne
      have hle := MvPolynomial.degreeOf_le_iff.mp (hMA_Q0 2) e (MvPolynomial.mem_support_iff.mpr hne)
      simp only [e, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    have hRHS_e : (-((X 0 + X 2) * Q₁)).coeff e = -B.coeff d := by
      rw [hAB]
      have hexp : -((X 0 + X 2) * (A + X 2 * B)) = -(X 0 * A) - (X 2 * A) - (X 0 * (X 2 * B)) - (X 2 * (X 2 * B)) := by ring
      rw [hexp, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg]
      have hc2 (f : MvPolynomial (Fin 7) K) (h2f : 2 ∉ f.vars) (m : Fin 7 →₀ ℕ) (hm2 : m 2 ≠ 0) : f.coeff m = 0 := by
        by_contra hne
        exact h2f ((MvPolynomial.mem_vars_iff_mem_support 2).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hm2⟩)
      have h1 : (X 0 * A).coeff e = 0 := by
        rw [MvPolynomial.coeff_X_mul']; split_ifs; exact hc2 A h2A _ (by simp [e, hd2]); rfl
      have h2 : (X 2 * A).coeff e = 0 := by
        rw [MvPolynomial.coeff_X_mul']; split_ifs; exact hc2 A h2A _ (by simp [e, hd2]); rfl
      have h3 : (X 0 * (X 2 * B)).coeff e = 0 := by
        rw [MvPolynomial.coeff_X_mul']; split_ifs
        · rw [MvPolynomial.coeff_X_mul']; split_ifs; exact hc2 B h2B _ (by simp [e, hd2]); rfl
        · rfl
      have h4 : (X 2 * (X 2 * B)).coeff e = B.coeff d := by
        have hmem1 : 2 ∈ e.support := by rw [Finsupp.mem_support_iff]; simp [e]
        have hmem2 : 2 ∈ (e - Finsupp.single 2 1).support := by rw [Finsupp.mem_support_iff]; simp [e]
        rw [MvPolynomial.coeff_X_mul', ite_eq_left hmem1, MvPolynomial.coeff_X_mul', ite_eq_left hmem2]
        congr 1; ext i
        simp only [Finsupp.tsub_apply, e, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hi : i = 2
        · subst hi; simp
        · simp [Ne.symm hi]
      rw [h1, h2, h3, h4]; ring
    rw [hQ0_eq, hRHS_e] at hQ0_e
    exact MvPolynomial.mem_support_iff.mp hd (neg_eq_zero.mp hQ0_e)
  have hQ_fac : Q = (X 6 - X 0 - X 2) * Q₁ := by rw [hQ, hQ0_eq]; ring
  have hQ1_vars : ∀ i : Fin 7, i ∈ Q₁.vars → i = 1 ∨ i = 3 := fun i hi ↦ by
    fin_cases i
    · exact absurd hi h0_Q1
    · exact Or.inl rfl
    · exact absurd hi h2_Q1
    · exact Or.inr rfl
    · exact absurd hi h4_Q1
    · exact absurd hi h5_Q1
    · exact absurd hi h6_1
  by_cases hr1 : r = 1
  · subst hr1
    left; refine ⟨rfl, ?_⟩
    -- `Q` has degree 0, so `Q = C c`, and `(X 6 - X 0 - X 2) * Q₁ = C c` forces `Q₁ = 0`!
    obtain ⟨c, hcQ⟩ := exists_C_of_isHomogeneous_zero hQ_hom
    have hQ1_zero : Q₁ = 0 := by
      by_contra hne
      obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hne
      have hd6 : d 6 = 0 := by
        by_contra h6; exact h6_1 ((MvPolynomial.mem_vars_iff_mem_support 6).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h6⟩)
      have hce := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff (d + Finsupp.single 6 1)) (hcQ.symm.trans hQ_fac)
      have hne0 : d + Finsupp.single 6 1 ≠ 0 := fun h0 ↦ by
        have := congrFun (congrArg DFunLike.coe h0) 6; simp at this
      rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne0)] at hce
      have hR : ((X 6 - X 0 - X 2) * Q₁).coeff (d + Finsupp.single 6 1) = Q₁.coeff d := by
        have hexp : (X 6 - X 0 - X 2) * Q₁ = X 6 * Q₁ - X 0 * Q₁ - X 2 * Q₁ := by ring
        rw [hexp, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
        have hmem6 : 6 ∈ (d + Finsupp.single 6 1).support := by rw [Finsupp.mem_support_iff]; simp
        have h1 : (X 6 * Q₁).coeff (d + Finsupp.single 6 1) = Q₁.coeff d := by
          rw [MvPolynomial.coeff_X_mul', ite_eq_left hmem6]
          congr 1; ext i; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          by_cases hi : i = 6
          · subst hi; simp
          · simp [Ne.symm hi]
        have hc6 (m : Fin 7 →₀ ℕ) (hm6 : m 6 ≠ 0) : Q₁.coeff m = 0 := by
          by_contra hnz
          exact h6_1 ((MvPolynomial.mem_vars_iff_mem_support 6).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr hm6⟩)
        have h2 : (X 0 * Q₁).coeff (d + Finsupp.single 6 1) = 0 := by
          rw [MvPolynomial.coeff_X_mul']; split_ifs; exact hc6 _ (by simp [hd6]); rfl
        have h3 : (X 2 * Q₁).coeff (d + Finsupp.single 6 1) = 0 := by
          rw [MvPolynomial.coeff_X_mul']; split_ifs; exact hc6 _ (by simp [hd6]); rfl
        rw [h1, h2, h3]; ring
      rw [hR] at hce
      exact MvPolynomial.mem_support_iff.mp hd hce.symm
    rw [hPQ, hQ_fac, hQ1_zero, mul_zero, mul_zero]
  · have hr2_le : 2 ≤ r := by omega
    have hL2_hom : (X 6 - X 0 - X 2 : MvPolynomial (Fin 7) K).IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_X K 6).sub (MvPolynomial.isHomogeneous_X K 0)).sub (MvPolynomial.isHomogeneous_X K 2)
    have hL2_ne : (X 6 - X 0 - X 2 : MvPolynomial (Fin 7) K) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff (Finsupp.single 6 1)) h0
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
        MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      simp [Finsupp.single_eq_single_iff] at hc
    have hQ1_hom : Q₁.IsHomogeneous (r - 2) := by
      have hr' : r - 2 + 1 = r - 1 := by omega
      exact isHomogeneous_of_mul_hom_one hL2_hom hL2_ne (by rw [hr', ← hQ_fac]; exact hQ_hom)
    by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨c, rfl⟩ := exists_C_of_isHomogeneous_zero hQ1_hom
      exact Or.inr (Or.inl ⟨rfl, c, by rw [hPQ, hQ_fac]; ring⟩)
    · by_cases hr3 : r = 3
      · subst hr3
        obtain ⟨a₀, a₁, rfl⟩ := exists_lin_of_vars_pair (by decide : (1 : Fin 7) ≠ 3) hQ1_hom hQ1_vars
        exact Or.inr (Or.inr (Or.inl ⟨rfl, a₀, a₁, by rw [hPQ, hQ_fac]; ring⟩))
      · by_cases hr4 : r = 4
        · subst hr4
          obtain ⟨c, rfl⟩ := exists_C_mul_X_mul_X_of_vars_pair (by decide : (1 : Fin 7) ≠ 3) hMA_Q1 hQ1_hom hQ1_vars
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, by rw [hPQ, hQ_fac]; ring⟩)))
        · right; right; right; right
          refine ⟨by omega, ?_⟩
          have hQ1_zero : Q₁ = 0 := eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := {1, 3}) hMA_Q1 hQ1_hom
            (fun i hi ↦ by rcases hQ1_vars i hi with rfl | rfl <;> simp) (by simp; omega)
          rw [hPQ, hQ_fac, hQ1_zero, mul_zero, mul_zero]

end W02CensusAndExclusions

/-! ## Section 4. All 6 Universal `w02` Case (b) Order `r + 1` Kills + Theorem 4 -/

section W02CaseBKills

variable {K : Type*} [Field K]

-- Pre-expanded concrete `jacLin (w02Jac (K := K) c) i` identities for instant simplification!
private theorem jacLin_w02_0 :
    jacLin (w02Jac 0 : Matrix (Fin 7) (Fin 11) K) 0 = X 1 ∧
    jacLin (w02Jac 0 : Matrix (Fin 7) (Fin 11) K) 1 = X 5 ∧
    jacLin (w02Jac 0 : Matrix (Fin 7) (Fin 11) K) 2 = X 6 ∧
    jacLin (w02Jac 0 : Matrix (Fin 7) (Fin 11) K) 3 = X 7 ∧
    jacLin (w02Jac 0 : Matrix (Fin 7) (Fin 11) K) 4 = X 3 + X 10 ∧
    jacLin (w02Jac 0 : Matrix (Fin 7) (Fin 11) K) 5 = X 2 + X 9 ∧
    jacLin (w02Jac 0 : Matrix (Fin 7) (Fin 11) K) 6 = X 2 + X 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [jacLin]; rw [sum_univ_eleven_cb];
     dsimp [w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; simp; try ring)

private theorem jacLin_w02_1 :
    jacLin (w02Jac 1 : Matrix (Fin 7) (Fin 11) K) 0 = X 2 ∧
    jacLin (w02Jac 1 : Matrix (Fin 7) (Fin 11) K) 1 = X 5 ∧
    jacLin (w02Jac 1 : Matrix (Fin 7) (Fin 11) K) 2 = X 8 ∧
    jacLin (w02Jac 1 : Matrix (Fin 7) (Fin 11) K) 3 = X 9 ∧
    jacLin (w02Jac 1 : Matrix (Fin 7) (Fin 11) K) 4 = X 3 + X 10 ∧
    jacLin (w02Jac 1 : Matrix (Fin 7) (Fin 11) K) 5 = X 2 + X 9 ∧
    jacLin (w02Jac 1 : Matrix (Fin 7) (Fin 11) K) 6 = X 2 + X 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [jacLin]; rw [sum_univ_eleven_cb];
     dsimp [w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; simp; try ring)

private theorem jacLin_w02_2 :
    jacLin (w02Jac 2 : Matrix (Fin 7) (Fin 11) K) 0 = X 3 ∧
    jacLin (w02Jac 2 : Matrix (Fin 7) (Fin 11) K) 1 = X 6 ∧
    jacLin (w02Jac 2 : Matrix (Fin 7) (Fin 11) K) 2 = X 8 ∧
    jacLin (w02Jac 2 : Matrix (Fin 7) (Fin 11) K) 3 = X 10 ∧
    jacLin (w02Jac 2 : Matrix (Fin 7) (Fin 11) K) 4 = X 3 + X 10 ∧
    jacLin (w02Jac 2 : Matrix (Fin 7) (Fin 11) K) 5 = X 3 + X 10 ∧
    jacLin (w02Jac 2 : Matrix (Fin 7) (Fin 11) K) 6 = X 2 + X 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [jacLin]; rw [sum_univ_eleven_cb];
     dsimp [w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; simp; try ring)

private theorem jacLin_w02_3 :
    jacLin (w02Jac 3 : Matrix (Fin 7) (Fin 11) K) 0 = X 4 ∧
    jacLin (w02Jac 3 : Matrix (Fin 7) (Fin 11) K) 1 = X 7 ∧
    jacLin (w02Jac 3 : Matrix (Fin 7) (Fin 11) K) 2 = X 9 ∧
    jacLin (w02Jac 3 : Matrix (Fin 7) (Fin 11) K) 3 = X 10 ∧
    jacLin (w02Jac 3 : Matrix (Fin 7) (Fin 11) K) 4 = X 3 + X 10 ∧
    jacLin (w02Jac 3 : Matrix (Fin 7) (Fin 11) K) 5 = X 3 + X 10 ∧
    jacLin (w02Jac 3 : Matrix (Fin 7) (Fin 11) K) 6 = X 2 + X 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [jacLin]; rw [sum_univ_eleven_cb];
     dsimp [w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; simp; try ring)

-- Zero columns of `w02Jac 1, 2, 3` (annihilate completely arbitrary `P_next`!)
private theorem w02Jac_1_col6_zero : ∀ i : Fin 7, (w02Jac 1 : Matrix (Fin 7) (Fin 11) K) i 6 = 0 :=
  fun i ↦ by fin_cases i <;> rfl
private theorem w02Jac_2_col7_zero : ∀ i : Fin 7, (w02Jac 2 : Matrix (Fin 7) (Fin 11) K) i 7 = 0 :=
  fun i ↦ by fin_cases i <;> rfl
private theorem w02Jac_2_col9_zero : ∀ i : Fin 7, (w02Jac 2 : Matrix (Fin 7) (Fin 11) K) i 9 = 0 :=
  fun i ↦ by fin_cases i <;> rfl
private theorem w02Jac_3_col6_zero : ∀ i : Fin 7, (w02Jac 3 : Matrix (Fin 7) (Fin 11) K) i 6 = 0 :=
  fun i ↦ by fin_cases i <;> rfl
private theorem w02Jac_3_col8_zero : ∀ i : Fin 7, (w02Jac 3 : Matrix (Fin 7) (Fin 11) K) i 8 = 0 :=
  fun i ↦ by fin_cases i <;> rfl

/-- Helper: extract a zero-column monomial equation from an Order `r+1` identity! -/
private theorem extract_zcol_eq {c : Fin 4} {P_next : MvPolynomial (Fin 7) K}
    {lhsQ rhsE : MvPolynomial (Fin 11) K}
    (hO : MvPolynomial.aeval (jacLin (w02Jac (K := K) c)) P_next + lhsQ = rhsE)
    (z : Fin 11) (hcol : ∀ i : Fin 7, (w02Jac c : Matrix (Fin 7) (Fin 11) K) i z = 0)
    (v : Fin 11 → ℕ) (hvz : v z ≠ 0) :
    lhsQ.coeff (mon11 v) = rhsE.coeff (mon11 v) := by
  have hc := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (mon11 v)) hO
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_aeval_jacLin_mon11_eq_zero_of_col_zero _ _ z hcol v hvz, zero_add] at hc
  exact hc

/-- Helper: simplify `((X a + X b) * f).coeff (mon11 v)` and `((X a - X b) * f).coeff (mon11 v)`. -/
private theorem coeff_X_add_X_mul (a b : Fin 11) (f : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    ((X a + X b) * f).coeff (mon11 v) =
      (if v a = 0 then 0 else f.coeff (mon11 (dec1 v a))) +
      (if v b = 0 then 0 else f.coeff (mon11 (dec1 v b))) := by
  rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_mon11, coeff_X_mul_mon11]

private theorem coeff_X_sub_X_mul (a b : Fin 11) (f : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    ((X a - X b) * f).coeff (mon11 v) =
      (if v a = 0 then 0 else f.coeff (mon11 (dec1 v a))) -
      (if v b = 0 then 0 else f.coeff (mon11 (dec1 v b))) := by
  rw [sub_mul, MvPolynomial.coeff_sub, coeff_X_mul_mon11, coeff_X_mul_mon11]

private theorem coeff_four_lin_mul (a b c d : Fin 11) (f : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    ((X a + X b - X c - X d) * f).coeff (mon11 v) =
      (if v a = 0 then 0 else f.coeff (mon11 (dec1 v a))) +
      (if v b = 0 then 0 else f.coeff (mon11 (dec1 v b))) -
      (if v c = 0 then 0 else f.coeff (mon11 (dec1 v c))) -
      (if v d = 0 then 0 else f.coeff (mon11 (dec1 v d))) := by
  have h : (X a + X b - X c - X d) * f = X a * f + X b * f - X c * f - X d * f := by ring
  rw [h, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_X_mul_mon11, coeff_X_mul_mon11, coeff_X_mul_mon11, coeff_X_mul_mon11]

private theorem coeff_three_lin_mul (a b c : Fin 11) (f : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    ((X a + X b - X c) * f).coeff (mon11 v) =
      (if v a = 0 then 0 else f.coeff (mon11 (dec1 v a))) +
      (if v b = 0 then 0 else f.coeff (mon11 (dec1 v b))) -
      (if v c = 0 then 0 else f.coeff (mon11 (dec1 v c))) := by
  have h : (X a + X b - X c) * f = X a * f + X b * f - X c * f := by ring
  rw [h, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_X_mul_mon11, coeff_X_mul_mon11, coeff_X_mul_mon11]

private theorem coeff_two_lin_mul_neg (a b : Fin 11) (f : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    ((X a - X b) * f).coeff (mon11 v) =
      (if v a = 0 then 0 else f.coeff (mon11 (dec1 v a))) -
      (if v b = 0 then 0 else f.coeff (mon11 (dec1 v b))) :=
  coeff_X_sub_X_mul a b f v

private theorem coeff_linForm11_mul_sub (e : Fin 11 → K) (f : MvPolynomial (Fin 11) K) (v : Fin 11 → ℕ) :
    (linForm11 e * f).coeff (mon11 v) = (f * linForm11 e).coeff (mon11 v) := by
  rw [mul_comm]

private theorem sum3_up_eq (M : Matrix (Fin 7) (Fin 11) K) (c : Fin 4) (H : Fin 7 → Fin 7 → K) (P : MvPolynomial (Fin 7) K) :
    (∑ k : Fin 3, MvPolynomial.aeval (jacLin M) (pderiv (Fin.natAdd 4 k) P) *
      lowerQuad H (upSolveFace c k)) =
    MvPolynomial.aeval (jacLin M) (pderiv 4 P) * lowerQuad H (upSolveFace c 0) +
    MvPolynomial.aeval (jacLin M) (pderiv 5 P) * lowerQuad H (upSolveFace c 1) +
    MvPolynomial.aeval (jacLin M) (pderiv 6 P) * lowerQuad H (upSolveFace c 2) := by
  rw [Fin.sum_univ_three]; rfl

private theorem upSolveFace_1 :
    upSolveFace 1 0 = 0 ∧ upSolveFace 1 1 = 2 ∧ upSolveFace 1 2 = 3 := ⟨rfl, rfl, rfl⟩
private theorem upSolveFace_2 :
    upSolveFace 2 0 = 0 ∧ upSolveFace 2 1 = 1 ∧ upSolveFace 2 2 = 3 := ⟨rfl, rfl, rfl⟩
private theorem upSolveFace_3 :
    upSolveFace 3 0 = 0 ∧ upSolveFace 3 1 = 1 ∧ upSolveFace 3 2 = 2 := ⟨rfl, rfl, rfl⟩

/-- **Theorem 4, Family 1 (`w02`, `Sf = {1, 2}, U = {3, 4}`, `r = 1`: `P = l₂ - l₁`):**
5 zero-column monomials kill `H₄₅, H₄₆, H₅₆` for completely arbitrary `P_next`! -/
theorem w02_caseB_sf12_r1_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_next : MvPolynomial (Fin 7) K} {e3 e4 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) (X 5 - X 4 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) (X 5 - X 4 : MvPolynomial (Fin 7) K))
    (hO4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 3))
               (pderiv (Fin.natAdd 4 k) (X 5 - X 4 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) (X 5 - X 4 : MvPolynomial (Fin 7) K)) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have hpd4 : pderiv (4 : Fin 7) (X 5 - X 4 : MvPolynomial (Fin 7) K) = -1 := by
    simp [map_sub, pderiv_X]
  have hpd5 : pderiv (5 : Fin 7) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 1 := by
    simp [map_sub, pderiv_X]
  have hpd6 : pderiv (6 : Fin 7) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by
    simp [map_sub, pderiv_X]
  have hP0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) (X 5 - X 4 : MvPolynomial (Fin 7) K) =
      (X 2 + X 9 - X 3 - X 10 : MvPolynomial (Fin 11) K) := by
    simp only [map_sub, aeval_X, jacLin_w02_0.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.1]; ring
  rw [sum3_up_eq, upSolveFace_2.1, upSolveFace_2.2.1, upSolveFace_2.2.2] at hO3
  rw [sum3_up_eq, upSolveFace_3.1, upSolveFace_3.2.1, upSolveFace_3.2.2] at hO4
  rw [hpd4, hpd5, hpd6, hP0, map_neg, map_one, map_zero, neg_one_mul, one_mul, zero_mul, add_zero] at hO3 hO4
  -- 1. H56 from face 3 at [6, 7] (zcol = 7)
  have hH56 : H 5 6 = 0 := by
    have h := extract_zcol_eq hO3 7 w02Jac_2_col7_zero ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0] (by decide)
    rw [coeff_linForm11_mul_sub, coeff_four_lin_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_neg,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 7 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    simp only [hSym 5 6] at h ⊢
    linear_combination h
  -- 2. e3 7 = 0 from face 3 at [2, 7] (zcol = 7)
  have he3_7 : e3 7 = 0 := by
    have h := extract_zcol_eq hO3 7 w02Jac_2_col7_zero ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] (by decide)
    rw [coeff_linForm11_mul_sub, coeff_four_lin_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_neg,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 2 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 2 7 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [coeff_linForm11_mon11 e3 _ 7 (by decide)] at h
    linear_combination -h
  -- 3. H45 from face 3 at [7, 10] (zcol = 7)
  have hH45 : H 4 5 = 0 := by
    have h := extract_zcol_eq hO3 7 w02Jac_2_col7_zero ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] (by decide)
    rw [coeff_linForm11_mul_sub, coeff_four_lin_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_neg,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 7 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [coeff_linForm11_mon11 e3 _ 7 (by decide)] at h
    rw [hSym 4 5]
    linear_combination h - he3_7
  -- 4. e4 6 = 0 from face 4 at [2, 6] (zcol = 6)
  have he4_6 : e4 6 = 0 := by
    have h := extract_zcol_eq hO4 6 w02Jac_3_col6_zero ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0] (by decide)
    rw [coeff_linForm11_mul_sub, coeff_four_lin_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_neg,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 2 6 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 2 6 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [coeff_linForm11_mon11 e4 _ 6 (by decide)] at h
    linear_combination -h
  -- 5. H46 from face 4 at [6, 10] (zcol = 6)
  have hH46 : H 4 6 = 0 := by
    have h := extract_zcol_eq hO4 6 w02Jac_3_col6_zero ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1] (by decide)
    rw [coeff_linForm11_mul_sub, coeff_four_lin_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_neg,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [coeff_linForm11_mon11 e4 _ 6 (by decide)] at h
    rw [hSym 4 6]
    linear_combination h - he4_6
  exact ⟨hH45, hH46, hH56⟩

/-- **Theorem 4, Family 2 (`w02`, `Sf = {1, 2}, U = {3, 4}`, `r = 2`: `P = (l₂ - l₁)(a₀ w₀₁ + a₁ l₃)`):**
Universal over ALL `(a₀, a₁) ≠ (0, 0)` (all 3 projective loci!) via 7 zero-column monomials! -/
theorem w02_caseB_sf12_r2_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {a₀ a₁ : K} (ha : a₀ ≠ 0 ∨ a₁ ≠ 0)
    {P_next : MvPolynomial (Fin 7) K} {e3 e4 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6))) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6)))
    (hO4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 3))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6))) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6))) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  let P : MvPolynomial (Fin 7) K := (X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6)
  have hpd4 : pderiv (4 : Fin 7) P = -(C a₀ * X 1 + C a₁ * X 6) := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hpd5 : pderiv (5 : Fin 7) P = C a₀ * X 1 + C a₁ * X 6 := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hpd6 : pderiv (6 : Fin 7) P = C a₁ * (X 5 - X 4) := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hP0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P =
      (X 2 + X 9 - X 3 - X 10) * (C a₀ * X 5 + C a₁ * (X 2 + X 8)) := by
    dsimp only [P]
    simp only [map_mul, map_add, map_sub, aeval_C, aeval_X, algebraMap_eq,
      jacLin_w02_0.2.1, jacLin_w02_0.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.2]
    ring
  have hJ3_Q : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) (C a₀ * X 1 + C a₁ * X 6) =
      C a₀ * X 6 + C a₁ * (X 2 + X 8) := by
    simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_eq, jacLin_w02_2.2.1, jacLin_w02_2.2.2.2.2.2.2]
  have hJ4_Q : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) (C a₀ * X 1 + C a₁ * X 6) =
      C a₀ * X 7 + C a₁ * (X 2 + X 9) := by
    simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_eq, jacLin_w02_3.2.1, jacLin_w02_3.2.2.2.2.2.2]
  have hJ3_diff : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_sub, aeval_X, jacLin_w02_2.2.2.2.2.1, jacLin_w02_2.2.2.2.2.2.1, sub_self]
  have hJ4_diff : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_sub, aeval_X, jacLin_w02_3.2.2.2.2.1, jacLin_w02_3.2.2.2.2.2.1, sub_self]
  rw [sum3_up_eq, upSolveFace_2.1, upSolveFace_2.2.1, upSolveFace_2.2.2] at hO3
  rw [sum3_up_eq, upSolveFace_3.1, upSolveFace_3.2.1, upSolveFace_3.2.2] at hO4
  rw [show ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 6) : MvPolynomial (Fin 7) K) = P from rfl] at hO3 hO4
  rw [hpd4, hpd5, hpd6, hP0, map_neg, map_mul, hJ3_Q, hJ3_diff, mul_zero, zero_mul, add_zero] at hO3
  rw [hpd4, hpd5, hpd6, hP0, map_neg, map_mul, hJ4_Q, hJ4_diff, mul_zero, zero_mul, add_zero] at hO4
  -- Rewrite LHS of `hO3`, `hO4` cleanly as `(C a₀ * X 6 + C a₁ * (X 2 + X 8)) * (lowerQuad H 1 - lowerQuad H 0)`
  have hO3' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P_next +
      (C a₀ * (X 6 * (lowerQuad H 1 - lowerQuad H 0)) +
       C a₁ * ((X 2 + X 8) * (lowerQuad H 1 - lowerQuad H 0))) =
      (X 2 + X 9 - X 3 - X 10) * (C a₀ * (X 5 * linForm11 e3) + C a₁ * ((X 2 + X 8) * linForm11 e3)) := by
    convert hO3 using 1 <;> ring
  have hO4' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
      (C a₀ * (X 7 * (lowerQuad H 1 - lowerQuad H 0)) +
       C a₁ * ((X 2 + X 9) * (lowerQuad H 1 - lowerQuad H 0))) =
      (X 2 + X 9 - X 3 - X 10) * (C a₀ * (X 5 * linForm11 e4) + C a₁ * ((X 2 + X 8) * linForm11 e4)) := by
    convert hO4 using 1 <;> ring
  -- 1. H56: face 3 at [6^2, 7] gives `a₀ * H 5 6 = 0`; at [2, 6, 7] gives `a₁ * H 5 6 = 0`!
  have hH56_0 : a₀ * H 5 6 = 0 := by
    have h := extract_zcol_eq hO3' 7 w02Jac_2_col7_zero ![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, coeff_X_add_X_mul, coeff_four_lin_mul] at h
    rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 6 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 2 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 8 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 9 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 3 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 10 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 7 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 5 6]; linear_combination h
  have hH56_1 : a₁ * H 5 6 = 0 := by
    have h := extract_zcol_eq hO3' 7 w02Jac_2_col7_zero ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, coeff_X_add_X_mul, coeff_four_lin_mul] at h
    rw [ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 6 ≠ 0),
      ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 2 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 8 = 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 9 = 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 3 = 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 10 = 0),
      MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 2 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 2 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 7 (by decide) (by decide)] at h
    rw [ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] 2 5 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] 2 2 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] 2 8 = 0)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 5 6]; linear_combination h
  have hH56 : H 5 6 = 0 := ha.elim (fun h0 ↦ (mul_eq_zero.mp hH56_0).resolve_left h0)
    (fun h1 ↦ (mul_eq_zero.mp hH56_1).resolve_left h1)
  -- 2. H46: face 4 at [6, 7, 10] gives `a₀ * H 4 6 = 0`; at [6, 9, 10] gives `a₁ * H 4 6 = 0`!
  have hH46_0 : a₀ * H 4 6 = 0 := by
    have h := extract_zcol_eq hO4' 6 w02Jac_3_col6_zero ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, coeff_X_add_X_mul, coeff_four_lin_mul] at h
    rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 7 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 2 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 9 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 3 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 10 ≠ 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
    rw [ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] 10 5 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] 10 2 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] 10 8 = 0)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 4 6]; linear_combination h
  have hH46_1 : a₁ * H 4 6 = 0 := by
    have h := extract_zcol_eq hO4' 6 w02Jac_3_col6_zero ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, coeff_X_add_X_mul, coeff_four_lin_mul] at h
    rw [ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 7 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 2 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 9 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 3 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 10 ≠ 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
    rw [ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] 9 5 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] 9 2 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] 9 8 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] 10 5 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] 10 2 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] 10 8 = 0)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 4 6]; linear_combination h
  have hH46 : H 4 6 = 0 := ha.elim (fun h0 ↦ (mul_eq_zero.mp hH46_0).resolve_left h0)
    (fun h1 ↦ (mul_eq_zero.mp hH46_1).resolve_left h1)
  -- 3. H45: face 3 at [6, 7, 10] gives `a₀ * H 4 5 = 0`; if `a₀ = 0`, `[2, 7, 9]` kills `a₁ * e3 7` and `[2, 7, 10]` kills `a₁ * H 4 5`!
  have hH45 : H 4 5 = 0 := by
    by_cases ha0 : a₀ ≠ 0
    · have h := extract_zcol_eq hO3' 7 w02Jac_2_col7_zero ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] (by decide)
      simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, coeff_X_add_X_mul, coeff_four_lin_mul] at h
      rw [ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 6 ≠ 0),
        ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 2 = 0),
        ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 8 = 0),
        ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 9 = 0),
        ite_eq_left (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 3 = 0),
        ite_eq_right (by decide : (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 10 ≠ 0),
        MvPolynomial.coeff_sub,
        coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide),
        coeff_lowerQuad_mon11_ne H hSym 0 _ 7 10 (by decide) (by decide)] at h
      rw [ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] 10 5 = 0),
        ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] 10 2 = 0),
        ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] 10 8 = 0)] at h
      dsimp [lowVarSlot] at h
      have hmul : a₀ * H 4 5 = 0 := by rw [hSym 4 5]; linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left ha0
    · push Not at ha0
      have ha1 : a₁ ≠ 0 := ha.resolve_left (by simp [ha0])
      have h1 := extract_zcol_eq hO3' 7 w02Jac_2_col7_zero ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] (by decide)
      simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, coeff_X_add_X_mul, coeff_four_lin_mul] at h1
      rw [ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 11 → ℕ) 6 = 0),
        ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 11 → ℕ) 2 ≠ 0),
        ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 11 → ℕ) 8 = 0),
        ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 11 → ℕ) 9 ≠ 0),
        ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 11 → ℕ) 3 = 0),
        ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 11 → ℕ) 10 = 0),
        MvPolynomial.coeff_sub,
        coeff_lowerQuad_mon11_ne H hSym 1 _ 7 9 (by decide) (by decide),
        coeff_lowerQuad_mon11_ne H hSym 0 _ 7 9 (by decide) (by decide)] at h1
      rw [ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] 2 5 = 0),
        ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] 2 2 = 0),
        ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] 2 8 = 0),
        ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] 9 5 = 0),
        ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] 9 2 ≠ 0),
        ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] 9 8 = 0),
        coeff_linForm11_mon11 e3 _ 7 (by decide)] at h1
      dsimp [lowVarSlot] at h1
      have h2 := extract_zcol_eq hO3' 7 w02Jac_2_col7_zero ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] (by decide)
      simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, coeff_X_add_X_mul, coeff_four_lin_mul] at h2
      rw [ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 6 = 0),
        ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 2 ≠ 0),
        ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 8 = 0),
        ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 9 = 0),
        ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 3 = 0),
        ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 10 ≠ 0),
        MvPolynomial.coeff_sub,
        coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide),
        coeff_lowerQuad_mon11_ne H hSym 0 _ 7 10 (by decide) (by decide)] at h2
      rw [ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 5 = 0),
        ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 = 0),
        ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 8 = 0),
        ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 10 5 = 0),
        ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 10 2 ≠ 0),
        ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 10 8 = 0),
        coeff_linForm11_mon11 e3 _ 7 (by decide)] at h2
      dsimp [lowVarSlot] at h2
      have hmul : a₁ * H 4 5 = 0 := by rw [hSym 4 5]; linear_combination h2 + h1
      exact (mul_eq_zero.mp hmul).resolve_left ha1
  exact ⟨hH45, hH46, hH56⟩

/-- **Theorem 4, Family 3 (`w02`, `Sf = {1, 2}, U = {3, 4}`, `r = 3`: `P = (l₂ - l₁) w₀₁ l₃`):**
3 single pure-H zero-column monomials kill `H₄₅, H₄₆, H₅₆` immediately! -/
theorem w02_caseB_sf12_r3_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_next : MvPolynomial (Fin 7) K} {e3 e4 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * X 1 * X 6 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) ((X 5 - X 4) * X 1 * X 6 : MvPolynomial (Fin 7) K))
    (hO4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 3))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * X 1 * X 6 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) ((X 5 - X 4) * X 1 * X 6 : MvPolynomial (Fin 7) K)) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  let P : MvPolynomial (Fin 7) K := (X 5 - X 4) * X 1 * X 6
  have hpd4 : pderiv (4 : Fin 7) P = -(X 1 * X 6) := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hpd5 : pderiv (5 : Fin 7) P = X 1 * X 6 := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hpd6 : pderiv (6 : Fin 7) P = (X 5 - X 4) * X 1 := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hP0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P =
      X 5 * ((X 2 + X 9 - X 3 - X 10) * (X 2 + X 8)) := by
    dsimp only [P]
    simp only [map_mul, map_sub, aeval_X,
      jacLin_w02_0.2.1, jacLin_w02_0.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.2]
    ring
  have hJ3_Q : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) (X 1 * X 6 : MvPolynomial (Fin 7) K) =
      X 6 * (X 2 + X 8) := by
    simp only [map_mul, aeval_X, jacLin_w02_2.2.1, jacLin_w02_2.2.2.2.2.2.2]
  have hJ4_Q : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) (X 1 * X 6 : MvPolynomial (Fin 7) K) =
      X 7 * (X 2 + X 9) := by
    simp only [map_mul, aeval_X, jacLin_w02_3.2.1, jacLin_w02_3.2.2.2.2.2.2]
  have hJ3_d : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) ((X 5 - X 4) * X 1 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_mul, map_sub, aeval_X, jacLin_w02_2.2.2.2.2.1, jacLin_w02_2.2.2.2.2.2.1, sub_self, zero_mul]
  have hJ4_d : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) ((X 5 - X 4) * X 1 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_mul, map_sub, aeval_X, jacLin_w02_3.2.2.2.2.1, jacLin_w02_3.2.2.2.2.2.1, sub_self, zero_mul]
  rw [sum3_up_eq, upSolveFace_2.1, upSolveFace_2.2.1, upSolveFace_2.2.2] at hO3
  rw [sum3_up_eq, upSolveFace_3.1, upSolveFace_3.2.1, upSolveFace_3.2.2] at hO4
  rw [show ((X 5 - X 4) * X 1 * X 6 : MvPolynomial (Fin 7) K) = P from rfl] at hO3 hO4
  rw [hpd4, hpd5, hpd6, hP0, map_neg, hJ3_Q, hJ3_d, zero_mul, add_zero] at hO3
  rw [hpd4, hpd5, hpd6, hP0, map_neg, hJ4_Q, hJ4_d, zero_mul, add_zero] at hO4
  have hO3' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P_next +
      X 6 * ((X 2 + X 8) * (lowerQuad H 1 - lowerQuad H 0)) =
      X 5 * ((X 2 + X 9 - X 3 - X 10) * (X 2 + X 8) * linForm11 e3) := by
    convert hO3 using 1 <;> ring
  have hO4' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
      X 7 * ((X 2 + X 9) * (lowerQuad H 1 - lowerQuad H 0)) =
      X 5 * ((X 2 + X 9 - X 3 - X 10) * (X 2 + X 8) * linForm11 e4) := by
    convert hO4 using 1 <;> ring
  -- Notice RHS has a factor `X 5`, so at EVERY monomial with `v 5 = 0`, RHS is 0 in ONE rewrite!
  have hH45 : H 4 5 = 0 := by
    have h := extract_zcol_eq hO3' 7 w02Jac_2_col7_zero ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] (by decide)
    rw [coeff_X_mul_mon11, coeff_X_mul_mon11,
      ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 6 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 5 = 0),
      coeff_X_add_X_mul,
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] 6 2 ≠ 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] 6 8 = 0),
      add_zero, MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 7 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 4 5]; linear_combination h
  have hH46 : H 4 6 = 0 := by
    have h := extract_zcol_eq hO4' 6 w02Jac_3_col6_zero ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] (by decide)
    rw [coeff_X_mul_mon11, coeff_X_mul_mon11,
      ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 7 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] : Fin 11 → ℕ) 5 = 0),
      coeff_X_add_X_mul,
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] 7 2 ≠ 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] 7 9 = 0),
      add_zero, MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 4 6]; linear_combination h
  have hH56 : H 5 6 = 0 := by
    have h := extract_zcol_eq hO3' 7 w02Jac_2_col7_zero ![0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0] (by decide)
    rw [coeff_X_mul_mon11, coeff_X_mul_mon11,
      ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 6 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0] : Fin 11 → ℕ) 5 = 0),
      coeff_X_add_X_mul,
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0] 6 2 ≠ 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0] 6 8 = 0),
      add_zero, MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 7 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 5 6]; linear_combination h
  exact ⟨hH45, hH46, hH56⟩

/-- **Theorem 4, Family 4 (`w02`, `Sf = {1}, U = {2, 3, 4}`, `r = 2`: `P = (l₂ - l₁)(l₃ - s₀ - w₀₂)`):**
4 zero-column monomials kill `H₄₅, H₄₆, H₅₆` immediately! -/
theorem w02_caseB_sf1_r2_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_next : MvPolynomial (Fin 7) K} {e3 e4 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (X 6 - X 0 - X 2) : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) ((X 5 - X 4) * (X 6 - X 0 - X 2) : MvPolynomial (Fin 7) K))
    (hO4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 3))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (X 6 - X 0 - X 2) : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) ((X 5 - X 4) * (X 6 - X 0 - X 2) : MvPolynomial (Fin 7) K)) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  let P : MvPolynomial (Fin 7) K := (X 5 - X 4) * (X 6 - X 0 - X 2)
  have hpd4 : pderiv (4 : Fin 7) P = -(X 6 - X 0 - X 2) := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hpd5 : pderiv (5 : Fin 7) P = X 6 - X 0 - X 2 := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hpd6 : pderiv (6 : Fin 7) P = X 5 - X 4 := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]
  have hP0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P =
      (X 2 + X 9 - X 3 - X 10) * (X 2 + X 8 - X 1 - X 6) := by
    dsimp only [P]
    simp only [map_mul, map_sub, aeval_X,
      jacLin_w02_0.1, jacLin_w02_0.2.2.1, jacLin_w02_0.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.2]
    ring
  have hJ3_Q : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) (X 6 - X 0 - X 2 : MvPolynomial (Fin 7) K) =
      X 2 - X 3 := by
    simp only [map_sub, aeval_X, jacLin_w02_2.1, jacLin_w02_2.2.2.1, jacLin_w02_2.2.2.2.2.2.2]; ring
  have hJ4_Q : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) (X 6 - X 0 - X 2 : MvPolynomial (Fin 7) K) =
      X 2 - X 4 := by
    simp only [map_sub, aeval_X, jacLin_w02_3.1, jacLin_w02_3.2.2.1, jacLin_w02_3.2.2.2.2.2.2]; ring
  have hJ3_d : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_sub, aeval_X, jacLin_w02_2.2.2.2.2.1, jacLin_w02_2.2.2.2.2.2.1, sub_self]
  have hJ4_d : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_sub, aeval_X, jacLin_w02_3.2.2.2.2.1, jacLin_w02_3.2.2.2.2.2.1, sub_self]
  rw [sum3_up_eq, upSolveFace_2.1, upSolveFace_2.2.1, upSolveFace_2.2.2] at hO3
  rw [sum3_up_eq, upSolveFace_3.1, upSolveFace_3.2.1, upSolveFace_3.2.2] at hO4
  rw [show ((X 5 - X 4) * (X 6 - X 0 - X 2) : MvPolynomial (Fin 7) K) = P from rfl] at hO3 hO4
  rw [hpd4, hpd5, hpd6, hP0, map_neg, hJ3_Q, hJ3_d, zero_mul, add_zero] at hO3
  rw [hpd4, hpd5, hpd6, hP0, map_neg, hJ4_Q, hJ4_d, zero_mul, add_zero] at hO4
  have hO3' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P_next +
      (X 2 - X 3) * (lowerQuad H 1 - lowerQuad H 0) =
      (X 2 + X 8 - X 1 - X 6) * ((X 2 + X 9 - X 3 - X 10) * linForm11 e3) := by
    convert hO3 using 1 <;> ring
  have hO4' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
      (X 2 - X 4) * (lowerQuad H 1 - lowerQuad H 0) =
      (X 2 + X 8 - X 1 - X 6) * ((X 2 + X 9 - X 3 - X 10) * linForm11 e4) := by
    convert hO4 using 1 <;> ring
  -- 1. H45: face 3 at [3, 7, 10] (zcol = 7; note `v 2 = v 8 = v 1 = v 6 = 0` kills RHS immediately!)
  have hH45 : H 4 5 = 0 := by
    have h := extract_zcol_eq hO3' 7 w02Jac_2_col7_zero ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1] (by decide)
    rw [coeff_X_sub_X_mul, coeff_four_lin_mul,
      ite_eq_left (by decide : (![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 2 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 3 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 8 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 1 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1] : Fin 11 → ℕ) 6 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 7 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 7 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 4 5]; linear_combination -h
  -- 2. H56: face 4 at [4, 6, 7] (zcol = 6)
  have hH56 : H 5 6 = 0 := by
    have h := extract_zcol_eq hO4' 6 w02Jac_3_col6_zero ![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] (by decide)
    rw [coeff_X_sub_X_mul, coeff_four_lin_mul,
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 2 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 4 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 2 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 8 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 1 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] : Fin 11 → ℕ) 6 ≠ 0),
      coeff_four_lin_mul,
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] 6 2 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] 6 9 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] 6 3 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] 6 10 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 7 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 7 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 5 6]; linear_combination -h
  -- 3. e4 4 = 0 from face 4 at [4, 6, 9] (zcol = 6)
  have he4_4 : e4 4 = 0 := by
    have h := extract_zcol_eq hO4' 6 w02Jac_3_col6_zero ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] (by decide)
    rw [coeff_X_sub_X_mul, coeff_four_lin_mul,
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] : Fin 11 → ℕ) 2 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] : Fin 11 → ℕ) 4 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] : Fin 11 → ℕ) 2 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] : Fin 11 → ℕ) 8 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] : Fin 11 → ℕ) 1 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] : Fin 11 → ℕ) 6 ≠ 0),
      coeff_four_lin_mul,
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] 6 2 = 0),
      ite_eq_right (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] 6 9 ≠ 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] 6 3 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] 6 10 = 0),
      coeff_linForm11_mon11 e4 _ 4 (by decide),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 9 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 9 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    linear_combination h
  -- 4. H46 from face 4 at [4, 6, 10] (zcol = 6)
  have hH46 : H 4 6 = 0 := by
    have h := extract_zcol_eq hO4' 6 w02Jac_3_col6_zero ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] (by decide)
    rw [coeff_X_sub_X_mul, coeff_four_lin_mul,
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] : Fin 11 → ℕ) 2 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] : Fin 11 → ℕ) 4 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] : Fin 11 → ℕ) 2 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] : Fin 11 → ℕ) 8 = 0),
      ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] : Fin 11 → ℕ) 1 = 0),
      ite_eq_right (by decide : (![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] : Fin 11 → ℕ) 6 ≠ 0),
      coeff_four_lin_mul,
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] 6 2 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] 6 9 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] 6 3 = 0),
      ite_eq_right (by decide : dec1 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] 6 10 ≠ 0),
      coeff_linForm11_mon11 e4 _ 4 (by decide),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 4 6]; linear_combination -h - he4_4
  exact ⟨hH45, hH46, hH56⟩

/-- **Theorem 4, Family 5 (`w02`, `Sf = {1}, U = {2, 3, 4}`, `r = 3`:
`P = (l₂ - l₁)(l₃ - s₀ - w₀₂)(a₀ w₀₁ + a₁ w₀₃)`):**
Universal over ALL `(a₀, a₁) ≠ (0, 0)` via 6 zero-column monomials (NO `ell` elimination needed at all)! -/
theorem w02_caseB_sf1_r3_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {a₀ a₁ : K} (ha : a₀ ≠ 0 ∨ a₁ ≠ 0)
    {P_next : MvPolynomial (Fin 7) K} {e2 e3 e4 : Fin 11 → K}
    (hO2 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 1))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3))) *
             lowerQuad H (upSolveFace 1 k) =
           linForm11 e2 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0))
             ((X 5 - X 4) * (X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3)))
    (hO3 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 2))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3))) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0))
             ((X 5 - X 4) * (X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3)))
    (hO4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 3))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3))) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0))
             ((X 5 - X 4) * (X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3))) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  let P : MvPolynomial (Fin 7) K := (X 5 - X 4) * (X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3)
  have hpd4 : pderiv (4 : Fin 7) P = -((X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3)) := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hpd5 : pderiv (5 : Fin 7) P = (X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3) := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hpd6 : pderiv (6 : Fin 7) P = (X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 3) := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hP0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P =
      (C a₀ * X 5 + C a₁ * X 7) * ((X 2 + X 9 - X 3 - X 10) * (X 2 + X 8 - X 1 - X 6)) := by
    dsimp only [P]
    simp only [map_mul, map_add, map_sub, aeval_C, aeval_X, algebraMap_eq,
      jacLin_w02_0.1, jacLin_w02_0.2.1, jacLin_w02_0.2.2.1, jacLin_w02_0.2.2.2.1,
      jacLin_w02_0.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.2]
    ring
  -- On `w02Jac 1`: `X 6 - X 0 - X 2 ↦ 0`! Only `pderiv 6` survives!
  have hJ2_Q0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) (X 6 - X 0 - X 2 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_sub, aeval_X, jacLin_w02_1.1, jacLin_w02_1.2.2.1, jacLin_w02_1.2.2.2.2.2.2]; ring
  have hJ2_d : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) ((X 5 - X 4) * (C a₀ * X 1 + C a₁ * X 3)) =
      (C a₀ * X 5 + C a₁ * X 9) * (X 2 + X 9 - X 3 - X 10) := by
    simp only [map_mul, map_add, map_sub, aeval_C, aeval_X, algebraMap_eq,
      jacLin_w02_1.2.1, jacLin_w02_1.2.2.2.1, jacLin_w02_1.2.2.2.2.1, jacLin_w02_1.2.2.2.2.2.1]; ring
  -- On `w02Jac 2`: `X 5 - X 4 ↦ 0`!
  have hJ3_d0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_sub, aeval_X, jacLin_w02_2.2.2.2.2.1, jacLin_w02_2.2.2.2.2.2.1, sub_self]
  have hJ3_Q : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) ((X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3)) =
      (C a₀ * X 6 + C a₁ * X 10) * (X 2 - X 3) := by
    simp only [map_mul, map_add, map_sub, aeval_C, aeval_X, algebraMap_eq,
      jacLin_w02_2.1, jacLin_w02_2.2.1, jacLin_w02_2.2.2.1, jacLin_w02_2.2.2.2.1, jacLin_w02_2.2.2.2.2.2.2]; ring
  -- On `w02Jac 3`: `X 5 - X 4 ↦ 0`!
  have hJ4_d0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_sub, aeval_X, jacLin_w02_3.2.2.2.2.1, jacLin_w02_3.2.2.2.2.2.1, sub_self]
  have hJ4_Q : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) ((X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3)) =
      (C a₀ * X 7 + C a₁ * X 10) * (X 2 - X 4) := by
    simp only [map_mul, map_add, map_sub, aeval_C, aeval_X, algebraMap_eq,
      jacLin_w02_3.1, jacLin_w02_3.2.1, jacLin_w02_3.2.2.1, jacLin_w02_3.2.2.2.1, jacLin_w02_3.2.2.2.2.2.2]; ring
  rw [sum3_up_eq, upSolveFace_1.1, upSolveFace_1.2.1, upSolveFace_1.2.2] at hO2
  rw [sum3_up_eq, upSolveFace_2.1, upSolveFace_2.2.1, upSolveFace_2.2.2] at hO3
  rw [sum3_up_eq, upSolveFace_3.1, upSolveFace_3.2.1, upSolveFace_3.2.2] at hO4
  rw [show ((X 5 - X 4) * (X 6 - X 0 - X 2) * (C a₀ * X 1 + C a₁ * X 3) : MvPolynomial (Fin 7) K) = P from rfl] at hO2 hO3 hO4
  rw [hpd4, hpd5, hpd6, hP0, map_neg, map_mul, hJ2_Q0, zero_mul, neg_zero, zero_mul, zero_mul, add_zero, zero_add, hJ2_d] at hO2
  rw [hpd4, hpd5, hpd6, hP0, map_neg, hJ3_Q, map_mul, hJ3_d0, zero_mul, zero_mul, add_zero] at hO3
  rw [hpd4, hpd5, hpd6, hP0, map_neg, hJ4_Q, map_mul, hJ4_d0, zero_mul, zero_mul, add_zero] at hO4
  have hO2' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) P_next +
      (C a₀ * (X 5 * ((X 2 + X 9 - X 3 - X 10) * lowerQuad H 3)) +
       C a₁ * (X 9 * ((X 2 + X 9 - X 3 - X 10) * lowerQuad H 3))) =
      C a₀ * (X 5 * ((X 2 + X 9 - X 3 - X 10) * ((X 2 + X 8 - X 1 - X 6) * linForm11 e2))) +
      C a₁ * (X 7 * ((X 2 + X 9 - X 3 - X 10) * ((X 2 + X 8 - X 1 - X 6) * linForm11 e2))) := by
    convert hO2 using 1 <;> ring
  have hO3' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P_next +
      (C a₀ * (X 6 * ((X 2 - X 3) * (lowerQuad H 1 - lowerQuad H 0))) +
       C a₁ * (X 10 * ((X 2 - X 3) * (lowerQuad H 1 - lowerQuad H 0)))) =
      C a₀ * (X 5 * ((X 2 + X 9 - X 3 - X 10) * ((X 2 + X 8 - X 1 - X 6) * linForm11 e3))) +
      C a₁ * (X 7 * ((X 2 + X 9 - X 3 - X 10) * ((X 2 + X 8 - X 1 - X 6) * linForm11 e3))) := by
    convert hO3 using 1 <;> ring
  have hO4' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
      (C a₀ * (X 7 * ((X 2 - X 4) * (lowerQuad H 1 - lowerQuad H 0))) +
       C a₁ * (X 10 * ((X 2 - X 4) * (lowerQuad H 1 - lowerQuad H 0)))) =
      C a₀ * (X 5 * ((X 2 + X 9 - X 3 - X 10) * ((X 2 + X 8 - X 1 - X 6) * linForm11 e4))) +
      C a₁ * (X 7 * ((X 2 + X 9 - X 3 - X 10) * ((X 2 + X 8 - X 1 - X 6) * linForm11 e4))) := by
    convert hO4 using 1 <;> ring
  -- Notice RHS ALWAYS has `X 5` or `X 7`! So at EVERY monomial with `v 5 = 0` AND `v 7 = 0`, RHS = 0 in TWO lines!!
  -- 1. H45: face 3 at [2, 6, 9, 10] (zcol = 9, v5=v7=0) gives `-a₀ * H 4 5 = 0`;
  --         face 2 at [2, 6, 8, 9] (zcol = 6, v5=v7=0) gives `a₁ * H 4 5 = 0`!
  have hH45_0 : a₀ * H 4 5 = 0 := by
    have h := extract_zcol_eq hO3' 9 w02Jac_2_col9_zero ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
    rw [ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 6 ≠ 0),
      ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 10 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 5 = 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] : Fin 11 → ℕ) 7 = 0),
      coeff_X_sub_X_mul, coeff_X_sub_X_mul,
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] 6 2 ≠ 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] 6 3 = 0),
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] 10 2 ≠ 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] 10 3 = 0),
      MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 9 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 9 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 9 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 9 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 4 5]; linear_combination -h
  have hH45_1 : a₁ * H 4 5 = 0 := by
    have h := extract_zcol_eq hO2' 6 w02Jac_1_col6_zero ![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
    rw [ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] : Fin 11 → ℕ) 5 = 0),
      ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] : Fin 11 → ℕ) 9 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] : Fin 11 → ℕ) 7 = 0),
      coeff_four_lin_mul,
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] 9 2 ≠ 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] 9 9 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] 9 3 = 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] 9 10 = 0),
      coeff_lowerQuad_mon11_ne H hSym 3 _ 6 8 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 4 5]; linear_combination h
  have hH45 : H 4 5 = 0 := ha.elim (fun h0 ↦ (mul_eq_zero.mp hH45_0).resolve_left h0)
    (fun h1 ↦ (mul_eq_zero.mp hH45_1).resolve_left h1)
  -- 2. H56: face 3 at [2, 6, 8, 9] (zcol = 9, v5=v7=0) gives `-a₀ * H 5 6 = 0`;
  --         face 3 at [2, 8, 9, 10] (zcol = 9, v5=v7=0) gives `-a₁ * H 5 6 = 0`!
  have hH56_0 : a₀ * H 5 6 = 0 := by
    have h := extract_zcol_eq hO3' 9 w02Jac_2_col9_zero ![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
    rw [ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] : Fin 11 → ℕ) 6 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] : Fin 11 → ℕ) 10 = 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] : Fin 11 → ℕ) 5 = 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] : Fin 11 → ℕ) 7 = 0),
      coeff_X_sub_X_mul,
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] 6 2 ≠ 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] 6 3 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 8 9 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 8 9 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 5 6]; linear_combination -h
  have hH56_1 : a₁ * H 5 6 = 0 := by
    have h := extract_zcol_eq hO3' 9 w02Jac_2_col9_zero ![0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] (by decide)
    simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
    rw [ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] : Fin 11 → ℕ) 6 = 0),
      ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] : Fin 11 → ℕ) 10 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] : Fin 11 → ℕ) 5 = 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] : Fin 11 → ℕ) 7 = 0),
      coeff_X_sub_X_mul,
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] 10 2 ≠ 0),
      ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] 10 3 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 8 9 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 8 9 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 5 6]; linear_combination -h
  have hH56 : H 5 6 = 0 := ha.elim (fun h0 ↦ (mul_eq_zero.mp hH56_0).resolve_left h0)
    (fun h1 ↦ (mul_eq_zero.mp hH56_1).resolve_left h1)
  -- 3. H46: face 4 at [2, 6, 10^2] (zcol = 6, v5=v7=0) gives `a₁ * H 4 6 = 0`!
  --         If `a₁ = 0`, then `a₀ ≠ 0`, and face 4 at [4, 7, 8, 10] (zcol = 8, v5=0) gives `a₀ * H 4 6 = 0`!
  have hH46 : H 4 6 = 0 := by
    by_cases ha1 : a₁ ≠ 0
    · have h := extract_zcol_eq hO4' 6 w02Jac_3_col6_zero ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2] (by decide)
      simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11] at h
      rw [ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2] : Fin 11 → ℕ) 7 = 0),
        ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2] : Fin 11 → ℕ) 10 ≠ 0),
        ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2] : Fin 11 → ℕ) 5 = 0),
        coeff_X_sub_X_mul,
        ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2] 10 2 ≠ 0),
        ite_eq_left (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2] 10 4 = 0),
        MvPolynomial.coeff_sub,
        coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
        coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
      dsimp [lowVarSlot] at h
      have hmul : a₁ * H 4 6 = 0 := by rw [hSym 4 6]; linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left ha1
    · push Not at ha1
      have ha0 : a₀ ≠ 0 := ha.resolve_right (by simp [ha1])
      subst ha1
      have h := extract_zcol_eq hO4' 8 w02Jac_3_col8_zero ![0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] (by decide)
      simp only [coeff_add_mon11, coeff_C_mul_mon11, coeff_X_mul_mon11, zero_mul, add_zero] at h
      rw [ite_eq_right (by decide : (![0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] : Fin 11 → ℕ) 7 ≠ 0),
        ite_eq_left (by decide : (![0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] : Fin 11 → ℕ) 5 = 0),
        coeff_X_sub_X_mul,
        ite_eq_left (by decide : dec1 ![0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] 7 2 = 0),
        ite_eq_right (by decide : dec1 ![0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] 7 4 ≠ 0),
        MvPolynomial.coeff_sub,
        coeff_lowerQuad_mon11_ne H hSym 1 _ 8 10 (by decide) (by decide),
        coeff_lowerQuad_mon11_ne H hSym 0 _ 8 10 (by decide) (by decide)] at h
      dsimp [lowVarSlot] at h
      have hmul : a₀ * H 4 6 = 0 := by rw [hSym 4 6]; linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left ha0
  exact ⟨hH45, hH46, hH56⟩

/-- **Theorem 4, Family 6 (`w02`, `Sf = {1}, U = {2, 3, 4}`, `r = 4`:
`P = (l₂ - l₁)(l₃ - s₀ - w₀₂) w₀₁ w₀₃`):**
3 single pure-H zero-column monomials kill `H₄₅, H₄₆, H₅₆` immediately! -/
theorem w02_caseB_sf1_r4_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_next : MvPolynomial (Fin 7) K} {e2 e4 : Fin 11 → K}
    (hO2 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 1))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (X 6 - X 0 - X 2) * X 1 * X 3 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 1 k) =
           linForm11 e2 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0))
             ((X 5 - X 4) * (X 6 - X 0 - X 2) * X 1 * X 3 : MvPolynomial (Fin 7) K))
    (hO4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 3))
               (pderiv (Fin.natAdd 4 k) ((X 5 - X 4) * (X 6 - X 0 - X 2) * X 1 * X 3 : MvPolynomial (Fin 7) K)) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0))
             ((X 5 - X 4) * (X 6 - X 0 - X 2) * X 1 * X 3 : MvPolynomial (Fin 7) K)) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  let P : MvPolynomial (Fin 7) K := (X 5 - X 4) * (X 6 - X 0 - X 2) * X 1 * X 3
  have hpd4 : pderiv (4 : Fin 7) P = -((X 6 - X 0 - X 2) * X 1 * X 3) := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hpd5 : pderiv (5 : Fin 7) P = (X 6 - X 0 - X 2) * X 1 * X 3 := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hpd6 : pderiv (6 : Fin 7) P = (X 5 - X 4) * X 1 * X 3 := by
    dsimp only [P]; simp [Derivation.leibniz, pderiv_X]; ring
  have hP0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P =
      X 5 * (X 7 * ((X 2 + X 9 - X 3 - X 10) * (X 2 + X 8 - X 1 - X 6))) := by
    dsimp only [P]
    simp only [map_mul, map_sub, aeval_X,
      jacLin_w02_0.1, jacLin_w02_0.2.1, jacLin_w02_0.2.2.1, jacLin_w02_0.2.2.2.1,
      jacLin_w02_0.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.1, jacLin_w02_0.2.2.2.2.2.2]
    ring
  have hJ2_Q0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) (X 6 - X 0 - X 2 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_sub, aeval_X, jacLin_w02_1.1, jacLin_w02_1.2.2.1, jacLin_w02_1.2.2.2.2.2.2]; ring
  have hJ2_d : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) ((X 5 - X 4) * X 1 * X 3 : MvPolynomial (Fin 7) K) =
      X 5 * (X 9 * (X 2 + X 9 - X 3 - X 10)) := by
    simp only [map_mul, map_sub, aeval_X,
      jacLin_w02_1.2.1, jacLin_w02_1.2.2.2.1, jacLin_w02_1.2.2.2.2.1, jacLin_w02_1.2.2.2.2.2.1]; ring
  have hJ4_d0 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) (X 5 - X 4 : MvPolynomial (Fin 7) K) = 0 := by
    simp only [map_sub, aeval_X, jacLin_w02_3.2.2.2.2.1, jacLin_w02_3.2.2.2.2.2.1, sub_self]
  have hJ4_Q : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) ((X 6 - X 0 - X 2) * X 1 * X 3 : MvPolynomial (Fin 7) K) =
      X 7 * (X 10 * (X 2 - X 4)) := by
    simp only [map_mul, map_sub, aeval_X,
      jacLin_w02_3.1, jacLin_w02_3.2.1, jacLin_w02_3.2.2.1, jacLin_w02_3.2.2.2.1, jacLin_w02_3.2.2.2.2.2.2]; ring
  rw [sum3_up_eq, upSolveFace_1.1, upSolveFace_1.2.1, upSolveFace_1.2.2] at hO2
  rw [sum3_up_eq, upSolveFace_3.1, upSolveFace_3.2.1, upSolveFace_3.2.2] at hO4
  rw [show ((X 5 - X 4) * (X 6 - X 0 - X 2) * X 1 * X 3 : MvPolynomial (Fin 7) K) = P from rfl] at hO2 hO4
  rw [hpd4, hpd5, hpd6, hP0, map_neg, map_mul, map_mul, hJ2_Q0, zero_mul, zero_mul, neg_zero,
    zero_mul, zero_mul, add_zero, zero_add, hJ2_d] at hO2
  rw [hpd4, hpd5, hpd6, hP0, map_neg, hJ4_Q, map_mul, map_mul, hJ4_d0, zero_mul, zero_mul, zero_mul, add_zero] at hO4
  have hO2' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) P_next +
      X 5 * (X 9 * ((X 2 + X 9 - X 3 - X 10) * lowerQuad H 3)) =
      X 7 * (X 5 * ((X 2 + X 9 - X 3 - X 10) * (X 2 + X 8 - X 1 - X 6) * linForm11 e2)) := by
    convert hO2 using 1 <;> ring
  have hO4' : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
      X 7 * (X 10 * ((X 2 - X 4) * (lowerQuad H 1 - lowerQuad H 0))) =
      X 5 * (X 7 * ((X 2 + X 9 - X 3 - X 10) * (X 2 + X 8 - X 1 - X 6) * linForm11 e4)) := by
    convert hO4 using 1 <;> ring
  -- 1. H45: face 2 at [2, 5, 6, 8, 9] (zcol = 6, v7=0 kills RHS!)
  have hH45 : H 4 5 = 0 := by
    have h := extract_zcol_eq hO2' 6 w02Jac_1_col6_zero ![0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0] (by decide)
    rw [coeff_X_mul_mon11, coeff_X_mul_mon11, coeff_X_mul_mon11,
      ite_eq_right (by decide : (![0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0] : Fin 11 → ℕ) 5 ≠ 0),
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0] 5 9 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0] : Fin 11 → ℕ) 7 = 0),
      coeff_four_lin_mul,
      ite_eq_right (by decide : dec1 (dec1 ![0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0] 5) 9 2 ≠ 0),
      ite_eq_left (by decide : dec1 (dec1 ![0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0] 5) 9 9 = 0),
      ite_eq_left (by decide : dec1 (dec1 ![0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0] 5) 9 3 = 0),
      ite_eq_left (by decide : dec1 (dec1 ![0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0] 5) 9 10 = 0),
      coeff_lowerQuad_mon11_ne H hSym 3 _ 6 8 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 4 5]; linear_combination h
  -- 2. H46: face 4 at [2, 6, 7, 10^2] (zcol = 6, v5=0 kills RHS!)
  have hH46 : H 4 6 = 0 := by
    have h := extract_zcol_eq hO4' 6 w02Jac_3_col6_zero ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 2] (by decide)
    rw [coeff_X_mul_mon11, coeff_X_mul_mon11, coeff_X_mul_mon11,
      ite_eq_right (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 2] : Fin 11 → ℕ) 7 ≠ 0),
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 2] 7 10 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 2] : Fin 11 → ℕ) 5 = 0),
      coeff_X_sub_X_mul,
      ite_eq_right (by decide : dec1 (dec1 ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 2] 7) 10 2 ≠ 0),
      ite_eq_left (by decide : dec1 (dec1 ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 2] 7) 10 4 = 0),
      MvPolynomial.coeff_sub,
      coeff_lowerQuad_mon11_ne H hSym 1 _ 6 10 (by decide) (by decide),
      coeff_lowerQuad_mon11_ne H hSym 0 _ 6 10 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 4 6]; linear_combination h
  -- 3. H56: face 2 at [2, 5^2, 6, 9] (zcol = 6, v7=0 kills RHS!)
  have hH56 : H 5 6 = 0 := by
    have h := extract_zcol_eq hO2' 6 w02Jac_1_col6_zero ![0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0] (by decide)
    rw [coeff_X_mul_mon11, coeff_X_mul_mon11, coeff_X_mul_mon11,
      ite_eq_right (by decide : (![0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0] : Fin 11 → ℕ) 5 ≠ 0),
      ite_eq_right (by decide : dec1 ![0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0] 5 9 ≠ 0),
      ite_eq_left (by decide : (![0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0] : Fin 11 → ℕ) 7 = 0),
      coeff_four_lin_mul,
      ite_eq_right (by decide : dec1 (dec1 ![0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0] 5) 9 2 ≠ 0),
      ite_eq_left (by decide : dec1 (dec1 ![0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0] 5) 9 9 = 0),
      ite_eq_left (by decide : dec1 (dec1 ![0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0] 5) 9 3 = 0),
      ite_eq_left (by decide : dec1 (dec1 ![0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0] 5) 9 10 = 0),
      coeff_lowerQuad_mon11_ne H hSym 3 _ 5 6 (by decide) (by decide)] at h
    dsimp [lowVarSlot] at h
    rw [hSym 5 6]; linear_combination h
  exact ⟨hH45, hH46, hH56⟩

/-- **Unified Theorem 4 (`w02`, Case (b), All Degrees `r ≥ 1`, Both Face Configurations):**
For ANY nonzero multiaffine homogeneous leading form `P_r` of ANY degree `r ≥ 1`, ANY `P_next`,
and ANY symmetric lower Hessian `H`: if `(P_r, P_next)` satisfies the `w02` Case (b) Order `r` and
Order `r + 1` equations for either:
- **Configuration A (`Sf = {1, 2}, U = {3, 4}`):** face 2 usable, faces 3 & 4 unusable, OR
- **Configuration B (`Sf = {1}, U = {2, 3, 4}`):** faces 2, 3 & 4 unusable,
then **`H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0`**! -/
theorem theorem4_w02_caseB_kills_hess [CharZero K]
    {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {P_r P_next : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P_r) (hHom : P_r.IsHomogeneous r) (hr : 1 ≤ r) (hPne : P_r ≠ 0)
    {e2 e3 e4 : Fin 11 → K}
    (hO3 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 2)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 2 k) =
           linForm11 e3 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P_r)
    (hO4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_next +
           ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) (pderiv (Fin.natAdd 4 k) P_r) *
             lowerQuad H (upSolveFace 3 k) =
           linForm11 e4 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P_r)
    (hzero4 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 3)) P_r = 0)
    (hface2 :
      (MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) P_r = MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P_r) ∨
      (MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) P_r = 0 ∧
       MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) P_next +
         ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) (pderiv (Fin.natAdd 4 k) P_r) *
           lowerQuad H (upSolveFace 1 k) =
         linForm11 e2 * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P_r)) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  -- Helper: scale an Order `r + 1` equation by `c⁻¹` when `P_r = C c * Q` with `c ≠ 0`!
  have hscale (c : K) (hc : c ≠ 0) (Q : MvPolynomial (Fin 7) K) (hPQ : P_r = C c * Q)
      (fc : Fin 4) (ec : Fin 11 → K)
      (hO : MvPolynomial.aeval (jacLin (w02Jac (K := K) fc)) P_next +
            ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) fc)) (pderiv (Fin.natAdd 4 k) P_r) *
              lowerQuad H (upSolveFace fc k) =
            linForm11 ec * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) P_r) :
      MvPolynomial.aeval (jacLin (w02Jac (K := K) fc)) (C c⁻¹ * P_next) +
        ∑ k : Fin 3, MvPolynomial.aeval (jacLin (w02Jac (K := K) fc)) (pderiv (Fin.natAdd 4 k) Q) *
          lowerQuad H (upSolveFace fc k) =
        linForm11 ec * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) Q := by
    have hmul := congrArg (fun f : MvPolynomial (Fin 11) K ↦ C c⁻¹ * f) hO
    rw [hPQ, mul_add, Finset.mul_sum] at hmul
    have hL1 : C c⁻¹ * MvPolynomial.aeval (jacLin (w02Jac (K := K) fc)) P_next =
        MvPolynomial.aeval (jacLin (w02Jac (K := K) fc)) (C c⁻¹ * P_next) := by
      rw [map_mul, aeval_C, algebraMap_eq]
    have hL2 : ∀ k : Fin 3,
        C c⁻¹ * (MvPolynomial.aeval (jacLin (w02Jac (K := K) fc)) (pderiv (Fin.natAdd 4 k) (C c * Q)) *
          lowerQuad H (upSolveFace fc k)) =
        MvPolynomial.aeval (jacLin (w02Jac (K := K) fc)) (pderiv (Fin.natAdd 4 k) Q) *
          lowerQuad H (upSolveFace fc k) := fun k ↦ by
      rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
        map_mul, aeval_C, algebraMap_eq, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    have hR : C c⁻¹ * (linForm11 ec * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) (C c * Q)) =
        linForm11 ec * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) Q := by
      rw [map_mul, aeval_C, algebraMap_eq]
      calc C c⁻¹ * (linForm11 ec * (C c * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) Q))
          = (C c⁻¹ * C c) * (linForm11 ec * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) Q) := by ring
        _ = linForm11 ec * MvPolynomial.aeval (jacLin (w02Jac (K := K) 0)) Q := by
          rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [hL1, hR] at hmul
    simp_rw [hL2] at hmul
    exact hmul
  rcases hface2 with hinv2 | ⟨hzero2, hO2⟩
  · rcases w02_census_Sf12_U34 hMA hHom hr hinv2 hzero4 with
      ⟨_, c, hPQ⟩ | ⟨_, a₀, a₁, hPQ⟩ | ⟨_, c, hPQ⟩ | ⟨_, hP0⟩
    · have hc : c ≠ 0 := fun h0 ↦ hPne (by rw [hPQ, h0, map_zero, zero_mul])
      exact w02_caseB_sf12_r1_kills_hess hSym
        (hscale c hc _ hPQ 2 e3 hO3) (hscale c hc _ hPQ 3 e4 hO4)
    · have ha : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hPne (by rw [hPQ, hnone.1, hnone.2]; simp)
      rw [hPQ] at hO3 hO4
      exact w02_caseB_sf12_r2_kills_hess hSym ha hO3 hO4
    · have hc : c ≠ 0 := fun h0 ↦ hPne (by rw [hPQ, h0, map_zero, zero_mul])
      exact w02_caseB_sf12_r3_kills_hess hSym
        (hscale c hc _ hPQ 2 e3 hO3) (hscale c hc _ hPQ 3 e4 hO4)
    · exact absurd hP0 hPne
  · rcases w02_census_Sf1_U234 hMA hHom hr hzero2 hzero4 with
      ⟨_, hP0⟩ | ⟨_, c, hPQ⟩ | ⟨_, a₀, a₁, hPQ⟩ | ⟨_, c, hPQ⟩ | ⟨_, hP0⟩
    · exact absurd hP0 hPne
    · have hc : c ≠ 0 := fun h0 ↦ hPne (by rw [hPQ, h0, map_zero, zero_mul])
      exact w02_caseB_sf1_r2_kills_hess hSym
        (hscale c hc _ hPQ 2 e3 hO3) (hscale c hc _ hPQ 3 e4 hO4)
    · have ha : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hPne (by rw [hPQ, hnone.1, hnone.2]; simp)
      rw [hPQ] at hO2 hO3 hO4
      exact w02_caseB_sf1_r3_kills_hess hSym ha hO2 hO3 hO4
    · have hc : c ≠ 0 := fun h0 ↦ hPne (by rw [hPQ, h0, map_zero, zero_mul])
      exact w02_caseB_sf1_r4_kills_hess hSym
        (hscale c hc _ hPQ 1 e2 hO2) (hscale c hc _ hPQ 3 e4 hO4)
    · exact absurd hP0 hPne

end W02CaseBKills

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

end
