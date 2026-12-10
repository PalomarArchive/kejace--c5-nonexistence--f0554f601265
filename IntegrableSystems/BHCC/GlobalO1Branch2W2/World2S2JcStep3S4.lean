import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcStep3Base
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcPolarity

/-!
# World II, Subcase S2, `G ≡ 0` (`Q ∈ J_c`): Complete `s = 4` Step 1 (Polarity) & Step 1→2→3 Chain

Proves the pure-kernel `s = 4` polarity engine and chains it with `step2_div_bot4V_of_indep_lagW3`
(`World2S2JcZeroMobius.lean`) and `step3_kill_div_bot4V_of_Wbot_ne` (`World2S2JcStep3Base.lean`),
over arbitrary characteristic `[Field K] [Infinite K]`:

1. **Exact polynomial cross-identity (`clFull_cross_s4`):**
   Over `MvPolynomial (InitialVertex 4) K`, the cleared upper-face polynomials `clFullS4 P i Q`
   satisfy `clFullS4 P i B * clFullS4 P j A = clFullS4 P j B * clFullS4 P i A`, and evaluate
   under ANY ring homomorphism `MvPolynomial (InitialVertex 4) K →+* S` to the cleared upper
   profile whenever the lower slopes `A(L_k)` are units in `S`.
2. **Gauss's Lemma over the non-singular fraction field (`coprime_singV_over_frac`):**
   For any `AllDegCandidate P` and any `j : Fin 5`, splitting the 15 non-top variables of lower
   face `L_j` into the 4 weight-1 variables `singV r` (`r : Fin 4`) and the 11 remaining variables
   in `F := FractionRing (MvPolynomial (NonSing5 j) K)` produces multiaffine coprime polynomials
   `A4, B4 ∈ MvPolynomial (Fin 4) F` with `A4 ≠ 0` and `B4 ≠ 0`.
3. **Symmetric Multiaffine Polarity Step (`polarity_kill_mobiusDisc_at_U0`):**
   Applying `multiaffine_polarity_lemma` to both `(A4, B4)` and `(B4, A4)` inside
   `(MvPolynomial (Fin 4) F)⟦ε⟧` forces `mobiusDisc P (lagW3 q)` to vanish on `U_0` over the
   codimension-4 subspace `{b (initWt1' k) = 0 | k ≠ j}`.
4. **3-Slot Möbius Sweep (`step1_indep_lagW3_of_s4`):**
   Varying `edge5' 0 m` (`m ≠ 0, j`) sweeps the remaining 3 `lagW3` coordinates of `U_0`
   independently, proving `mobiusDisc P (lagW3 q) = 0` on ALL of `{w bot4V = 0}` for every
   `q : Fin 4`, hence full `lagW3`-independence of `B / A` on `{bot4V = 0}`.
5. **Complete `s = 4` Step 1→2→3 Chain (`s4_kill_step123`):**
   Composes Step 1 + Step 2 (`step2_div_bot4V_of_indep_lagW3`) + Step 3
   (`step3_kill_div_bot4V_of_Wbot_ne`), reducing the minimal `s = 4` stratum to the single
   degenerate condition `W_{bot4V}|_{singV 0 = 0} = 0` (which factors as
   `mobiusDisc P bot4V = H * killVarBT bot4V A`!).
-/

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

section Step3S4

universe u_K
variable {K : Type u_K} [Field K]

/-! ### 1. Finite combinatorial helpers for the 4-cube and 5-cube -/

/-- Index `r : Fin 4` of a weight-1 vertex `u : Vertex 4` (`u = singV r`). -/
private def singVIdx (u : Vertex 4) : Fin 4 :=
  if u = singV 0 then 0
  else if u = singV 1 then 1
  else if u = singV 2 then 2
  else 3

private theorem eq_singV_of_wt1_s4 (u : Vertex 4) (hu : Cube.weight u = 1) :
    u = singV (singVIdx u) := by
  revert u hu; decide

private theorem singV_wt_s4 (r : Fin 4) : Cube.weight (singV r) = 1 := by
  revert r; decide

private theorem singVIdx_singV_s4 (r : Fin 4) : singVIdx (singV r) = r := by
  revert r; decide

private theorem singV_inj_s4 : Injective singV :=
  fun r₁ r₂ h ↦ (by decide : ∀ a b : Fin 4, singV a = singV b → a = b) r₁ r₂ h

private theorem lagW3_inj_s4 : Injective lagW3 :=
  fun q₁ q₂ h ↦ (by decide : ∀ a b : Fin 4, lagW3 a = lagW3 b → a = b) q₁ q₂ h

private theorem top4V_ins_true_ne4_s4 (i : Fin 5) :
    Cube.weight (Fin.insertNth i true top4V : Vertex 5) ≠ 4 := by
  revert i; decide

private theorem singV_ne_top4V_s4 (r : Fin 4) : singV r ≠ top4V := by
  revert r; decide

private theorem eq_top4V_of_wt4_s4 (u : Vertex 4) (hu : Cube.weight u = 4) : u = top4V := by
  revert u hu; decide

private theorem eq_lagW3_of_wt3_s4 (u : Vertex 4) (hu : Cube.weight u = 3) :
    u = lagW3 (lagW3Idx u) := by
  revert u hu; decide

private theorem lagW3_wt_s4 (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by
  revert q; decide

private theorem lagW3_wt4_ins_s4 (i : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 := by
  revert i q; decide

private theorem lagW3_missCoord_ins_s4 (i : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth i true (lagW3 q) : Vertex 5) = i.succAbove q := by
  revert i q; decide

private theorem wt_ins_false_lt4_s4 (l : Fin 5) (u : Vertex 4) (hu : u ≠ top4V) :
    Cube.weight (Fin.insertNth l false u : Vertex 5) < 4 := by
  revert l u hu; decide

private theorem not_wt_ins_false_top4V_lt4_s4 (l : Fin 5) :
    ¬ Cube.weight (Fin.insertNth l false top4V : Vertex 5) < 4 := by
  revert l; decide

private theorem wt_ins_true_lt4_s4 (i : Fin 5) (u : Vertex 4) (hu : Cube.weight u ≤ 2) :
    Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 := by
  revert i u hu; decide

private theorem wt_ins_true_ne4_of_ne3_s4 (i : Fin 5) (u : Vertex 4) (hu : Cube.weight u ≠ 3) :
    Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4 := by
  revert i u hu; decide

private theorem eq_top4V_of_ins_true_ge5_s4 (i : Fin 5) (u : Vertex 4)
    (hlt : ¬ Cube.weight (Fin.insertNth i true u : Vertex 5) < 4)
    (hw4 : Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4) : u = top4V := by
  revert i u hlt hw4; decide

private theorem wt_eq3_of_ins_true_nlt4_ne_top4V_s4 (i : Fin 5) (u : Vertex 4)
    (hut : u ≠ top4V) (hlt : ¬ Cube.weight (Fin.insertNth i true u : Vertex 5) < 4) :
    Cube.weight u = 3 := by
  revert i u hut hlt; decide

private theorem v5_ins_same_s4 (i : Fin 5) (b : Bool) (u : Vertex 4) :
    (Fin.insertNth i b u : Vertex 5) i = b := by
  revert i b u; decide

private theorem v5_rem_ins_s4 (i : Fin 5) (b : Bool) (u : Vertex 4) :
    Fin.removeNth i (Fin.insertNth i b u : Vertex 5) = u := by
  revert i b u; decide

private theorem ins_true_rem_s4 (i : Fin 5) (x : Vertex 5) (hx : x i = true) :
    (Fin.insertNth i true (Fin.removeNth i x) : Vertex 5) = x := by
  revert i x hx; decide

private theorem ins_false_rem_s4 (i : Fin 5) (x : Vertex 5) (hx : x i = false) :
    (Fin.insertNth i false (Fin.removeNth i x) : Vertex 5) = x := by
  revert i x hx; decide

private def initWt1' (i : Fin 5) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k = i), by revert i; decide⟩

private theorem wt1_false_initWt1_succAbove (j : Fin 5) (r : Fin 4) :
    Cube.weight (initWt1' (j.succAbove r)).1 = 1 ∧ (initWt1' (j.succAbove r)).1 j = false := by
  revert j r; decide

private theorem ins_false_singV_eq_initWt1 (j : Fin 5) (r : Fin 4) :
    (Fin.insertNth j false (singV r) : Vertex 5) = (initWt1' (j.succAbove r)).1 := by
  revert j r; decide

private theorem initWt1_bit_eq (k m : Fin 5) :
    (initWt1' k).1 m = decide (m = k) := by
  revert k m; decide

private theorem initWt1_wt_s4 (k : Fin 5) : Cube.weight (initWt1' k).1 = 1 := by
  revert k; decide

/-- All initial vertices of the 5-cube EXCEPT the 4 weight-1 vertices of lower face `L_j`. -/
private abbrev NonSing5 (j : Fin 5) : Type :=
  {M : InitialVertex 4 // ¬ (Cube.weight M.1 = 1 ∧ M.1 j = false)}

/-- For a weight-1 vertex `M` with `M.1 j = false`, its unique index `r : Fin 4` such that
`M = initWt1' (j.succAbove r)`. -/
private def sing5Idx (j : Fin 5) (M : InitialVertex 4) : Fin 4 :=
  singVIdx (Fin.removeNth j M.1)

private theorem eq_initWt1_succAbove_of_wt1_false (j : Fin 5) (M : InitialVertex 4)
    (hw : Cube.weight M.1 = 1) (hf : M.1 j = false) :
    M = initWt1' (j.succAbove (sing5Idx j M)) := by
  apply Subtype.ext
  revert j M hw hf; decide

private theorem sing5Idx_initWt1_succAbove (j : Fin 5) (r : Fin 4) :
    sing5Idx j (initWt1' (j.succAbove r)) = r := by
  revert j r; decide

private theorem not_wt1_false_of_ins_false_ne_wt1 (j : Fin 5) (u : Vertex 4)
    (hu_top : u ≠ top4V) (hu_wt1 : Cube.weight u ≠ 1) :
    ¬ (Cube.weight (Fin.insertNth j false u : Vertex 5) = 1 ∧
      (Fin.insertNth j false u : Vertex 5) j = false) := by
  revert j u hu_top hu_wt1; decide

private theorem eval_aeval_s4 {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ K) (a : τ → K) (Q : MvPolynomial σ K) :
    eval a (aeval f Q) = eval (fun v ↦ eval a (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem rename_eq_of_eq_on_vars_s4 {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : MvPolynomial σ K} {g₁ g₂ : σ → τ} (h : ∀ x ∈ f.vars, g₁ x = g₂ x) :
    rename g₁ f = rename g₂ f := by
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [monomial_eq, map_mul, map_mul, rename_C, rename_C, Finsupp.prod, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [map_pow, map_pow, rename_X, rename_X, h x (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hx⟩)]

/-! ### 2. Cleared upper-face polynomial `clFullS4` and exact polynomial cross-identity -/

private def lowSubS4 (l : Fin 5) : Vertex 4 → MvPolynomial (InitialVertex 4) K :=
  fun u ↦ if hu : u = top4V then 0 else X ⟨Fin.insertNth l false u, wt_ins_false_lt4_s4 l u hu⟩

private theorem eval_lowSubS4 (l : Fin 5) (b : InitialData 4 K) (Q : MvPolynomial (Vertex 4) K) :
    eval b (aeval (lowSubS4 (K := K) l) Q) = eval (lower4 b l) Q := by
  rw [eval_aeval_s4]
  refine congrArg (fun f ↦ eval f Q) (funext fun u ↦ ?_)
  unfold lowSubS4 lower4 ext0
  by_cases hu : u = top4V
  · subst hu; rw [dite_eq_left rfl, dite_eq_right (not_wt_ins_false_top4V_lt4_s4 l), map_zero]
  · rw [dite_eq_right hu, dite_eq_left (wt_ins_false_lt4_s4 l u hu), eval_X]

/-- Full cleared polynomial `(∏_{m ≠ i} A(L_m)) * Q(U_i)` in `MvPolynomial (InitialVertex 4) K`. -/
private def clFullS4 (P : MvPolynomial (Vertex 4) K) (i : Fin 5)
    (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (InitialVertex 4) K :=
  ∑ d ∈ Q.support, C (Q.coeff d) *
    ∏ u : Vertex 4,
      if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
        (X ⟨Fin.insertNth i true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
        let m := missCoord (Fin.insertNth i true u : Vertex 5)
        if d u = 0 then aeval (lowSubS4 (K := K) m) (pderiv top4V P)
        else -aeval (lowSubS4 (K := K) m) (killVarBT top4V P)
      else 1

/-- Evaluation of `clFullS4 P i Q` under ANY ring homomorphism `φ : K →+* S` and assignment
`x : InitialVertex 4 → S`, provided `A_m := eval₂ φ (lower4 x m) (pderiv top4V P)` satisfies
`A_m * z_m + B_m = 0` for all `m ≠ i`! -/
private theorem eval₂_clFullS4 {S : Type*} [CommRing S] (φ : K →+* S)
    (P : MvPolynomial (Vertex 4) K) (i : Fin 5)
    {Q : MvPolynomial (Vertex 4) K} (hQma : IsMultiAffine Q) (hQtop : Q.degreeOf top4V = 0)
    (x : InitialVertex 4 → S) (z : Fin 5 → S)
    (hz : ∀ m : Fin 5, m ≠ i →
      eval₂ φ (fun u ↦ if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
          (pderiv top4V P) * z m =
        -eval₂ φ (fun u ↦ if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
          (killVarBT top4V P)) :
    eval₂ φ x (clFullS4 P i Q) =
      (∏ m ∈ Finset.univ.erase i,
        eval₂ φ (fun u ↦ if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
          (pderiv top4V P)) *
      eval₂ φ (fun u ↦
        if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then x ⟨Fin.insertNth i true u, hw⟩
        else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then z (missCoord (Fin.insertNth i true u : Vertex 5))
        else 0) Q := by
  let lowX (m : Fin 5) (u : Vertex 4) : S :=
    if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩
  let upX (u : Vertex 4) : S :=
    if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then x ⟨Fin.insertNth i true u, hw⟩
    else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then z (missCoord (Fin.insertNth i true u : Vertex 5))
    else 0
  have hev_low (m : Fin 5) (R : MvPolynomial (Vertex 4) K) :
      eval₂ φ x (aeval (lowSubS4 (K := K) m) R) = eval₂ φ (lowX m) R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
    | mul_X p u hp =>
      simp only [map_mul, eval₂_mul, aeval_X, hp, eval₂_X]
      congr 1; dsimp only [lowSubS4, lowX]
      by_cases hu : u = top4V
      · rw [dite_eq_left hu, dite_eq_left hu, eval₂_zero]
      · rw [dite_eq_right hu, dite_eq_right hu, eval₂_X]
  have hsum : eval₂ φ upX Q = ∑ d ∈ Q.support, φ (Q.coeff d) * ∏ u : Vertex 4, (upX u) ^ d u := by
    conv_lhs => rw [Q.as_sum, eval₂_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [eval₂_monomial, Finsupp.prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ d.support)]
    · intro u _ hu; simp [Finsupp.notMem_support_iff.mp hu]
  rw [hsum, Finset.mul_sum]; unfold clFullS4; rw [eval₂_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_prod]
  have hden : (∏ u : Vertex 4,
      if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
      then eval₂ φ (lowX (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) =
      ∏ m ∈ Finset.univ.erase i, eval₂ φ (lowX m) (pderiv top4V P) := by
    have hsub : (Finset.univ.image (lagW3 : Fin 4 → Vertex 4)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_image (fun q₁ _ q₂ _ he ↦ lagW3_inj_s4 he)]
      have hbij : (Finset.univ.erase i) = Finset.univ.image i.succAbove := by
        ext l; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        exact ⟨fun h ↦ Fin.exists_succAbove_eq h, fun ⟨q, hq⟩ ↦ hq ▸ Fin.succAbove_ne i q⟩
      rw [hbij, Finset.prod_image (fun q₁ _ q₂ _ he ↦ Fin.succAbove_right_injective he)]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [ite_eq_left (lagW3_wt4_ins_s4 i q), lagW3_missCoord_ins_s4]
    · intro u _ hu
      have hne3 : Cube.weight u ≠ 3 := fun h3 ↦
        hu (Finset.mem_image.mpr ⟨lagW3Idx u, Finset.mem_univ _, (eq_lagW3_of_wt3_s4 u h3).symm⟩)
      rw [ite_eq_right (wt_ins_true_ne4_of_ne3_s4 i u hne3)]
  have hpart : (∏ u : Vertex 4,
      eval₂ φ x (if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
        (X ⟨Fin.insertNth i true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
        let m := missCoord (Fin.insertNth i true u : Vertex 5)
        if d u = 0 then aeval (lowSubS4 (K := K) m) (pderiv top4V P)
        else -aeval (lowSubS4 (K := K) m) (killVarBT top4V P)
      else 1)) =
      (∏ u : Vertex 4,
        if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
        then eval₂ φ (lowX (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) *
      (∏ u : Vertex 4, (upX u) ^ d u) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4
    · rw [dite_eq_left hlt, ite_eq_right (by omega : Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4), one_mul]
      dsimp only [upX]; rw [dite_eq_left hlt, eval₂_pow, eval₂_X]
    · rw [dite_eq_right hlt]
      by_cases hw4 : Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
      · rw [ite_eq_left hw4, ite_eq_left hw4]
        have hdu : d u = 0 ∨ d u = 1 := by have := (monomial_le_degreeOf u hd).trans (hQma u); omega
        dsimp only [upX]; rw [dite_eq_right hlt, ite_eq_left hw4]
        have h3 : Cube.weight u = 3 := by
          have hut : u ≠ top4V := fun h ↦ by subst h; exact absurd hw4 (top4V_ins_true_ne4_s4 i)
          exact wt_eq3_of_ins_true_nlt4_ne_top4V_s4 i u hut hlt
        have hmiss_ne : missCoord (Fin.insertNth i true u : Vertex 5) ≠ i := by
          rw [eq_lagW3_of_wt3_s4 u h3, lagW3_missCoord_ins_s4]; exact Fin.succAbove_ne i _
        rcases hdu with hd0 | hd1
        · rw [ite_eq_left hd0, hd0, pow_zero, mul_one, hev_low]
        · rw [ite_eq_right (by omega : d u ≠ 0), hd1, pow_one, eval₂_neg, hev_low, hz _ hmiss_ne]
      · rw [ite_eq_right hw4, ite_eq_right hw4, one_mul, eval₂_one]
        have hu_top : u = top4V := eq_top4V_of_ins_true_ge5_s4 i u hlt hw4
        subst hu_top
        have hdu0 : d top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hd).trans (le_of_eq hQtop))
        rw [hdu0, pow_zero]
  rw [hpart, hden]; ring

/-- Evaluation of `clFullS4 P i Q` in a ring `S` when `lagW3 q` (with `missCoord = i.succAbove q = j`)
is left CLEARED (`a0 * A_j - a1 * B_j`) instead of dividing by `A_j`! -/
private theorem eval₂_clFullS4_split_slot {S : Type*} [CommRing S] (φ : K →+* S)
    (P : MvPolynomial (Vertex 4) K) (i : Fin 5) (q : Fin 4)
    {Q : MvPolynomial (Vertex 4) K} (hQma : IsMultiAffine Q) (hQtop : Q.degreeOf top4V = 0)
    (x : InitialVertex 4 → S) (z : Fin 5 → S)
    (hz : ∀ m : Fin 5, m ≠ i → m ≠ i.succAbove q →
      eval₂ φ (fun u ↦ if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
          (pderiv top4V P) * z m =
        -eval₂ φ (fun u ↦ if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
          (killVarBT top4V P)) :
    let lowX (m : Fin 5) (u : Vertex 4) : S :=
      if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩
    let upX0 (u : Vertex 4) : S :=
      if u = lagW3 q then 0
      else if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then x ⟨Fin.insertNth i true u, hw⟩
      else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then z (missCoord (Fin.insertNth i true u : Vertex 5))
      else 0
    eval₂ φ x (clFullS4 P i Q) =
      (∏ m ∈ (Finset.univ.erase i).erase (i.succAbove q), eval₂ φ (lowX m) (pderiv top4V P)) *
        (eval₂ φ upX0 (killVarBT (lagW3 q) Q) * eval₂ φ (lowX (i.succAbove q)) (pderiv top4V P) -
         eval₂ φ upX0 (pderiv (lagW3 q) Q) * eval₂ φ (lowX (i.succAbove q)) (killVarBT top4V P)) := by
  intro lowX upX0
  have hev_low (m : Fin 5) (R : MvPolynomial (Vertex 4) K) :
      eval₂ φ x (aeval (lowSubS4 (K := K) m) R) = eval₂ φ (lowX m) R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp [MvPolynomial.algebraMap_eq]
    | add p r hp hr => simp only [map_add, eval₂_add, hp, hr]
    | mul_X p u hp =>
      simp only [map_mul, eval₂_mul, aeval_X, hp, eval₂_X]
      congr 1; dsimp only [lowSubS4, lowX]
      by_cases hu : u = top4V
      · rw [dite_eq_left hu, dite_eq_left hu, eval₂_zero]
      · rw [dite_eq_right hu, dite_eq_right hu, eval₂_X]
  set j := i.succAbove q
  have hji : j ≠ i := Fin.succAbove_ne i q
  have hden : (∏ u ∈ Finset.univ.erase (lagW3 q),
      if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
      then eval₂ φ (lowX (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) =
      ∏ m ∈ (Finset.univ.erase i).erase j, eval₂ φ (lowX m) (pderiv top4V P) := by
    have hsub : ((Finset.univ.erase q).image (lagW3 : Fin 4 → Vertex 4)) ⊆ Finset.univ.erase (lagW3 q) := by
      intro u hu
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_erase.mpr ⟨fun he ↦ (Finset.mem_erase.mp hr).1 (lagW3_inj_s4 he), Finset.mem_univ _⟩
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_image (fun q₁ _ q₂ _ he ↦ lagW3_inj_s4 he)]
      have hbij : (Finset.univ.erase i).erase j = (Finset.univ.erase q).image i.succAbove := by
        ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
        constructor
        · rintro ⟨hmj, hmi⟩
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hmi
          exact ⟨r, fun h ↦ hmj (congrArg i.succAbove h), rfl⟩
        · rintro ⟨r, hrq, rfl⟩
          exact ⟨fun h ↦ hrq (Fin.succAbove_right_injective h), Fin.succAbove_ne i r⟩
      rw [hbij, Finset.prod_image (fun q₁ _ q₂ _ he ↦ Fin.succAbove_right_injective he)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [ite_eq_left (lagW3_wt4_ins_s4 i r), lagW3_missCoord_ins_s4]
    · intro u hu hnot
      have huq : u ≠ lagW3 q := (Finset.mem_erase.mp hu).1
      have hne3 : Cube.weight u ≠ 3 := fun h3 ↦ by
        apply hnot
        refine Finset.mem_image.mpr ⟨lagW3Idx u, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
          (eq_lagW3_of_wt3_s4 u h3).symm⟩
        intro heq; apply huq; rw [eq_lagW3_of_wt3_s4 u h3, heq]
      rw [ite_eq_right (wt_ins_true_ne4_of_ne3_s4 i u hne3)]
  have hterm (d : Vertex 4 →₀ ℕ) (hd : d ∈ Q.support) :
      eval₂ φ x (C (Q.coeff d) * ∏ u : Vertex 4,
        if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
          (X ⟨Fin.insertNth i true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
        else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
          let m := missCoord (Fin.insertNth i true u : Vertex 5)
          if d u = 0 then aeval (lowSubS4 (K := K) m) (pderiv top4V P)
          else -aeval (lowSubS4 (K := K) m) (killVarBT top4V P)
        else 1) =
      (∏ m ∈ (Finset.univ.erase i).erase j, eval₂ φ (lowX m) (pderiv top4V P)) *
        (φ (Q.coeff d) * (∏ u ∈ Finset.univ.erase (lagW3 q), (upX0 u) ^ d u) *
          if d (lagW3 q) = 0 then eval₂ φ (lowX j) (pderiv top4V P)
          else -eval₂ φ (lowX j) (killVarBT top4V P)) := by
    rw [eval₂_mul, eval₂_C, eval₂_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (lagW3 q))]
    have hslot_q :
        eval₂ φ x (if hw : Cube.weight (Fin.insertNth i true (lagW3 q) : Vertex 5) < 4 then
            (X ⟨Fin.insertNth i true (lagW3 q), hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d (lagW3 q)
          else if Cube.weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 then
            let m := missCoord (Fin.insertNth i true (lagW3 q) : Vertex 5)
            if d (lagW3 q) = 0 then aeval (lowSubS4 (K := K) m) (pderiv top4V P)
            else -aeval (lowSubS4 (K := K) m) (killVarBT top4V P)
          else 1) =
        if d (lagW3 q) = 0 then eval₂ φ (lowX j) (pderiv top4V P)
        else -eval₂ φ (lowX j) (killVarBT top4V P) := by
      rw [dite_eq_right (by rw [lagW3_wt4_ins_s4]; omega), ite_eq_left (lagW3_wt4_ins_s4 i q),
        lagW3_missCoord_ins_s4]
      by_cases hd0 : d (lagW3 q) = 0
      · rw [ite_eq_left hd0, ite_eq_left hd0, hev_low]
      · rw [ite_eq_right hd0, ite_eq_right hd0, eval₂_neg, hev_low]
    have hrest : (∏ u ∈ Finset.univ.erase (lagW3 q),
        eval₂ φ x (if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
          (X ⟨Fin.insertNth i true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
        else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
          let m := missCoord (Fin.insertNth i true u : Vertex 5)
          if d u = 0 then aeval (lowSubS4 (K := K) m) (pderiv top4V P)
          else -aeval (lowSubS4 (K := K) m) (killVarBT top4V P)
        else 1)) =
        (∏ u ∈ Finset.univ.erase (lagW3 q),
          if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
          then eval₂ φ (lowX (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) *
        (∏ u ∈ Finset.univ.erase (lagW3 q), (upX0 u) ^ d u) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have huq : u ≠ lagW3 q := (Finset.mem_erase.mp hu).1
      by_cases hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4
      · rw [dite_eq_left hlt, ite_eq_right (by omega : Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4), one_mul]
        dsimp only [upX0]; rw [ite_eq_right huq, dite_eq_left hlt, eval₂_pow, eval₂_X]
      · rw [dite_eq_right hlt]
        by_cases hw4 : Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
        · rw [ite_eq_left hw4, ite_eq_left hw4]
          have hdu : d u = 0 ∨ d u = 1 := by have := (monomial_le_degreeOf u hd).trans (hQma u); omega
          dsimp only [upX0]; rw [ite_eq_right huq, dite_eq_right hlt, ite_eq_left hw4]
          have h3 : Cube.weight u = 3 := by
            have hut : u ≠ top4V := fun h ↦ by subst h; exact absurd hw4 (top4V_ins_true_ne4_s4 i)
            exact wt_eq3_of_ins_true_nlt4_ne_top4V_s4 i u hut hlt
          have hrq : lagW3Idx u ≠ q := fun heq ↦ huq (by rw [eq_lagW3_of_wt3_s4 u h3, heq])
          have hmiss_ne_i : missCoord (Fin.insertNth i true u : Vertex 5) ≠ i := by
            rw [eq_lagW3_of_wt3_s4 u h3, lagW3_missCoord_ins_s4]; exact Fin.succAbove_ne i _
          have hmiss_ne_j : missCoord (Fin.insertNth i true u : Vertex 5) ≠ j := by
            rw [eq_lagW3_of_wt3_s4 u h3, lagW3_missCoord_ins_s4]
            exact fun heq ↦ hrq (Fin.succAbove_right_injective heq)
          rcases hdu with hd0 | hd1
          · rw [ite_eq_left hd0, hd0, pow_zero, mul_one, hev_low]
          · rw [ite_eq_right (by omega : d u ≠ 0), hd1, pow_one, eval₂_neg, hev_low, hz _ hmiss_ne_i hmiss_ne_j]
        · rw [ite_eq_right hw4, ite_eq_right hw4, one_mul, eval₂_one]
          have hu_top : u = top4V := eq_top4V_of_ins_true_ge5_s4 i u hlt hw4
          subst hu_top
          have hdu0 : d top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hd).trans (le_of_eq hQtop))
          rw [hdu0, pow_zero]
    rw [hslot_q, hrest, hden]; ring
  -- Now compare the sum over `d ∈ Q.support` with `eval₂ φ upX0 (killVarBT (lagW3 q) Q) * A_j - eval₂ φ upX0 (pderiv (lagW3 q) Q) * B_j`!
  have hQ_eval_split (t : S) :
      eval₂ φ (update upX0 (lagW3 q) t) Q =
        eval₂ φ upX0 (killVarBT (lagW3 q) Q) + t * eval₂ φ upX0 (pderiv (lagW3 q) Q) := by
    have hdec := eq_killVarBT_add_X_mul_pderiv (hQma (lagW3 q))
    conv_lhs => rw [hdec]
    rw [eval₂_add, eval₂_mul, eval₂_X, update_self]
    have h1 := eval₂_eq_of_degreeOf_zero_bt φ (degreeOf_killVarBT_self (lagW3 q) Q)
      (f := update upX0 (lagW3 q) t) (g := upX0) (fun u hu ↦ update_of_ne hu t upX0)
    have h2 := eval₂_eq_of_degreeOf_zero_bt φ (degreeOf_pderiv_self_eq_zero_bt (hQma (lagW3 q)))
      (f := update upX0 (lagW3 q) t) (g := upX0) (fun u hu ↦ update_of_ne hu t upX0)
    rw [h1, h2]
  have hsum_split :
      (∑ d ∈ Q.support, φ (Q.coeff d) * (∏ u ∈ Finset.univ.erase (lagW3 q), (upX0 u) ^ d u) *
          if d (lagW3 q) = 0 then eval₂ φ (lowX j) (pderiv top4V P)
          else -eval₂ φ (lowX j) (killVarBT top4V P)) =
        eval₂ φ upX0 (killVarBT (lagW3 q) Q) * eval₂ φ (lowX j) (pderiv top4V P) -
        eval₂ φ upX0 (pderiv (lagW3 q) Q) * eval₂ φ (lowX j) (killVarBT top4V P) := by
    have h0 := hQ_eval_split 0
    have h1 := hQ_eval_split 1
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have hkill_sum : eval₂ φ upX0 (killVarBT (lagW3 q) Q) =
        ∑ d ∈ Q.support, if d (lagW3 q) = 0 then φ (Q.coeff d) * ∏ u ∈ Finset.univ.erase (lagW3 q), (upX0 u) ^ d u else 0 := by
      conv_lhs => rw [← h0, Q.as_sum, eval₂_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [eval₂_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ d.support)]
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (lagW3 q)), update_self]
        have hprod_eq : (∏ u ∈ Finset.univ.erase (lagW3 q), update upX0 (lagW3 q) 0 u ^ d u) =
            ∏ u ∈ Finset.univ.erase (lagW3 q), upX0 u ^ d u :=
          Finset.prod_congr rfl fun u hu ↦ by rw [update_of_ne (Finset.mem_erase.mp hu).1]
        rw [hprod_eq]
        by_cases hd0 : d (lagW3 q) = 0
        · rw [ite_eq_left hd0, hd0, pow_zero, one_mul]
        · rw [ite_eq_right hd0, zero_pow hd0, zero_mul, mul_zero]
      · intro u _ hu; simp [Finsupp.notMem_support_iff.mp hu]
    have hpd_sum : eval₂ φ upX0 (pderiv (lagW3 q) Q) =
        ∑ d ∈ Q.support, if d (lagW3 q) = 0 then 0 else φ (Q.coeff d) * ∏ u ∈ Finset.univ.erase (lagW3 q), (upX0 u) ^ d u := by
      have hsub_eq : eval₂ φ upX0 (pderiv (lagW3 q) Q) =
          eval₂ φ (update upX0 (lagW3 q) 1) Q - eval₂ φ (update upX0 (lagW3 q) 0) Q := by
        linear_combination -h1 + h0
      rw [hsub_eq, h0, hkill_sum]
      conv_lhs => arg 1; rw [Q.as_sum, eval₂_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [eval₂_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ d.support)]
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (lagW3 q)), update_self, one_pow, one_mul]
        have hprod_eq : (∏ u ∈ Finset.univ.erase (lagW3 q), update upX0 (lagW3 q) 1 u ^ d u) =
            ∏ u ∈ Finset.univ.erase (lagW3 q), upX0 u ^ d u :=
          Finset.prod_congr rfl fun u hu ↦ by rw [update_of_ne (Finset.mem_erase.mp hu).1]
        rw [hprod_eq]
        by_cases hd0 : d (lagW3 q) = 0
        · rw [ite_eq_left hd0, ite_eq_left hd0, sub_self]
        · rw [ite_eq_right hd0, ite_eq_right hd0, sub_zero]
      · intro u _ hu; simp [Finsupp.notMem_support_iff.mp hu]
    rw [hkill_sum, hpd_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd0 : d (lagW3 q) = 0
    · rw [ite_eq_left hd0, ite_eq_left hd0, ite_eq_left hd0, zero_mul, sub_zero]
    · rw [ite_eq_right hd0, ite_eq_right hd0, ite_eq_right hd0, zero_mul, zero_sub]; ring
  unfold clFullS4
  rw [eval₂_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_split]

/-- **Exact polynomial cross-identity:** `clFullS4 P i B * clFullS4 P j A = clFullS4 P j B * clFullS4 P i A`
in `MvPolynomial (InitialVertex 4) K` for every `AllDegCandidate P`! -/
theorem clFullS4_cross [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) (i j : Fin 5) :
    clFullS4 P i (killVarBT top4V P) * clFullS4 P j (pderiv top4V P) =
      clFullS4 P j (killVarBT top4V P) * clFullS4 P i (pderiv top4V P) := by
  have hMA := hC.multiAffine
  have hcross : ∀ a b : Fin 5, crossPoly4 (polyFn P) a b = 0 := fun a b ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent a b
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V v P).trans (hMA v)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun v ↦ (degreeOf_killVarBT_le top4V v P).trans (hMA v)
  have hA_ne : pderiv top4V P ≠ 0 := by
    intro h0; exact mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport top4V) (by
      have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
      rw [h0, mul_zero, add_zero] at hdec; rw [hdec]; exact hB_top)
  have hlowA_ne (m : Fin 5) : aeval (lowSubS4 (K := K) m) (pderiv top4V P) ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA_ne
    let b₀ : InitialData 4 K := fun M ↦ w₀ (Fin.removeNth m M.1)
    intro h0; have he := congrArg (MvPolynomial.eval b₀) h0
    rw [map_zero, eval_lowSubS4] at he
    have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 b₀ m u = w₀ u := fun u hu ↦ by
      unfold lower4 ext0; rw [dite_eq_left (wt_ins_false_lt4_s4 m u hu)]; dsimp only [b₀]; rw [v5_rem_ins_s4]
    change eval₂ (RingHom.id K) _ _ = 0 at he
    rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hA_top harg] at he; exact hw₀ he
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := ∏ m : Fin 5, aeval (lowSubS4 (K := K) m) (pderiv top4V P))
    (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlowA_ne m) fun b hb ↦ ?_)
  rw [map_prod] at hb
  have hreg (m : Fin 5) : eval (lower4 b m) (pderiv top4V P) ≠ 0 := by
    have h1 := Finset.prod_ne_zero_iff.mp hb m (Finset.mem_univ m)
    rwa [eval_lowSubS4] at h1
  have hlowX_eq (m : Fin 5) :
      (fun u ↦ if hu : u = top4V then (0 : K) else b ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩) =
        lower4 b m := by
    funext u; unfold lower4 ext0
    by_cases hu : u = top4V
    · subst hu; rw [dite_eq_left rfl, dite_eq_right (not_wt_ins_false_top4V_lt4_s4 m)]
    · rw [dite_eq_right hu, dite_eq_left (wt_ins_false_lt4_s4 m u hu)]
  have hz (m : Fin 5) :
      eval₂ (RingHom.id K) (fun u ↦ if hu : u = top4V then 0 else b ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
          (pderiv top4V P) * lowVal P b m =
        -eval₂ (RingHom.id K) (fun u ↦ if hu : u = top4V then 0 else b ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
          (killVarBT top4V P) := by
    rw [hlowX_eq m]; unfold lowVal
    change eval (lower4 b m) (pderiv top4V P) * (-eval (lower4 b m) (killVarBT top4V P) / eval (lower4 b m) (pderiv top4V P)) =
      -eval (lower4 b m) (killVarBT top4V P)
    exact mul_div_cancel₀ _ (hreg m)
  have hev_i (Q : MvPolynomial (Vertex 4) K) (hQma : IsMultiAffine Q) (hQtop : Q.degreeOf top4V = 0) (k : Fin 5) :
      eval b (clFullS4 P k Q) =
        (∏ m ∈ Finset.univ.erase k, eval (lower4 b m) (pderiv top4V P)) * eval (upLimB b (lowVal P b) k) Q := by
    have h1 := eval₂_clFullS4 (RingHom.id K) P k hQma hQtop b (lowVal P b) (fun m _ ↦ hz m)
    have hprod : (∏ m ∈ Finset.univ.erase k,
        eval₂ (RingHom.id K) (fun u ↦ if hu : u = top4V then 0 else b ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
          (pderiv top4V P)) =
        ∏ m ∈ Finset.univ.erase k, eval (lower4 b m) (pderiv top4V P) :=
      Finset.prod_congr rfl fun m _ ↦ by rw [hlowX_eq m]; rfl
    rw [hprod] at h1; exact h1
  rw [map_sub, map_mul, map_mul,
    hev_i _ hB_ma hB_top i, hev_i _ hA_ma hA_top j,
    hev_i _ hB_ma hB_top j, hev_i _ hA_ma hA_top i]
  have hcr := upLimB_topAt_cross_eq hMA hcross b hreg 0 i j
  unfold topAt at hcr
  simp only [map_add, map_mul, map_zero, zero_mul, add_zero] at hcr
  linear_combination
    (∏ m ∈ Finset.univ.erase i, eval (lower4 b m) (pderiv top4V P)) *
    (∏ m ∈ Finset.univ.erase j, eval (lower4 b m) (pderiv top4V P)) * hcr

/-! ### 3. Gauss's Lemma: coprimality of `(A_4, B_4)` over `FractionRing (MvPolynomial (NonSing5 j) K)` -/

/-- Split a polynomial `Q : MvPolynomial (Vertex 4) K` (with `Q.degreeOf top4V = 0`) into a
4-variable polynomial in `MvPolynomial (Fin 4) (FractionRing (MvPolynomial (NonSing5 j) K))`,
sending `singV r ↦ X r` and every other non-top `u` to `C (ι (X ⟨Fin.insertNth j false u, _⟩))`. -/
private def splitSing4 (j : Fin 5) (Q : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Fin 4) (FractionRing (MvPolynomial (NonSing5 j) K)) :=
  let R := MvPolynomial (NonSing5 j) K
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  eval₂ (MvPolynomial.C.comp (ι.comp MvPolynomial.C))
    (fun u : Vertex 4 ↦
      if hu : u = top4V then 0
      else if hw : Cube.weight u = 1 then MvPolynomial.X (singVIdx u)
      else MvPolynomial.C (ι (MvPolynomial.X ⟨⟨Fin.insertNth j false u, wt_ins_false_lt4_s4 j u hu⟩,
        not_wt1_false_of_ins_false_ne_wt1 j u hu hw⟩))) Q

private theorem splitSing4_degreeOf_le (j : Fin 5) {Q : MvPolynomial (Vertex 4) K}
    (hQma : IsMultiAffine Q) (r : Fin 4) : (splitSing4 j Q).degreeOf r ≤ 1 := by
  let R := MvPolynomial (NonSing5 j) K
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  let φ : Vertex 4 → MvPolynomial (Fin 4) F := fun u ↦
    if hu : u = top4V then 0
    else if hw : Cube.weight u = 1 then MvPolynomial.X (singVIdx u)
    else MvPolynomial.C (ι (MvPolynomial.X ⟨⟨Fin.insertNth j false u, wt_ins_false_lt4_s4 j u hu⟩,
      not_wt1_false_of_ins_false_ne_wt1 j u hu hw⟩))
  have hφ_deg (u : Vertex 4) : (φ u).degreeOf r ≤ if u = singV r then 1 else 0 := by
    dsimp only [φ]
    by_cases hu : u = top4V
    · rw [dite_eq_left hu, degreeOf_zero]; exact Nat.zero_le _
    · rw [dite_eq_right hu]
      by_cases hw : Cube.weight u = 1
      · rw [dite_eq_left hw, degreeOf_X]
        by_cases hur : u = singV r
        · subst hur; rw [singVIdx_singV_s4, ite_eq_left rfl, ite_eq_left rfl]
        · have hne : singVIdx u ≠ r := fun h ↦ hur (by rw [eq_singV_of_wt1_s4 u hw, h])
          rw [ite_eq_right hne.symm, ite_eq_right hur]
      · rw [dite_eq_right hw, degreeOf_C]; exact Nat.zero_le _
  change (eval₂ (MvPolynomial.C.comp (ι.comp MvPolynomial.C)) φ Q).degreeOf r ≤ 1
  rw [Q.as_sum, eval₂_sum, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hsupp : m ∈ (∑ d ∈ Q.support, eval₂ (MvPolynomial.C.comp (ι.comp MvPolynomial.C)) φ (monomial d (Q.coeff d))).support := hm
  obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hsupp)
  have hle_mon : m r ≤ (eval₂ (MvPolynomial.C.comp (ι.comp MvPolynomial.C)) φ (monomial d (Q.coeff d))).degreeOf r :=
    monomial_le_degreeOf r hmd
  refine hle_mon.trans ?_
  rw [eval₂_monomial]
  refine (degreeOf_mul_le r _ _).trans ?_
  simp only [RingHom.comp_apply, degreeOf_C, zero_add, Finsupp.prod]
  have hprod_le : (∏ u ∈ d.support, φ u ^ d u).degreeOf r ≤ ∑ u ∈ d.support, d u * (φ u).degreeOf r := by
    induction d.support using Finset.induction_on with
    | empty => simp [degreeOf_one]
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has]
      exact (degreeOf_mul_le r _ _).trans (Nat.add_le_add (degreeOf_pow_le r _ _) ih)
  refine hprod_le.trans ?_
  have hsum_le : (∑ u ∈ d.support, d u * (φ u).degreeOf r) ≤ ∑ u ∈ d.support, if u = singV r then d u else 0 := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have h1 := Nat.mul_le_mul_left (d u) (hφ_deg u)
    by_cases hur : u = singV r
    · simp only [hur, ↓reduceIte, mul_one] at h1 ⊢; exact h1
    · simp only [hur, ↓reduceIte, mul_zero] at h1 ⊢; exact h1
  refine hsum_le.trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · exact (monomial_le_degreeOf (singV r) hd).trans (hQma (singV r))
  · exact Nat.zero_le 1

/-- **Gauss's Lemma for `(A_4, B_4)` over `F = FractionRing (MvPolynomial (NonSing5 j) K)`:**
For every `AllDegCandidate P` and `j : Fin 5`, `splitSing4 j (pderiv top4V P)` and
`splitSing4 j (killVarBT top4V P)` are nonzero and coprime in `MvPolynomial (Fin 4) F`! -/
theorem coprime_splitSing4_AB [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) (j : Fin 5) :
    splitSing4 j (pderiv top4V P) ≠ 0 ∧
    splitSing4 j (killVarBT top4V P) ≠ 0 ∧
    ∀ q : MvPolynomial (Fin 4) (FractionRing (MvPolynomial (NonSing5 j) K)),
      q ∣ splitSing4 j (pderiv top4V P) → q ∣ splitSing4 j (killVarBT top4V P) → IsUnit q := by
  classical
  let R := MvPolynomial (NonSing5 j) K
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  have hι_inj : Injective ι := IsFractionRing.injective R F
  -- Embed `Vertex 4` (off `top4V`) injectively into `Fin 4 ⊕ NonSing5 j`!
  let embV : Vertex 4 → Fin 4 ⊕ NonSing5 j := fun u ↦
    if hu : u = top4V then Sum.inl 0
    else if hw : Cube.weight u = 1 then Sum.inl (singVIdx u)
    else Sum.inr ⟨⟨Fin.insertNth j false u, wt_ins_false_lt4_s4 j u hu⟩,
      not_wt1_false_of_ins_false_ne_wt1 j u hu hw⟩
  have hembV_inj : ∀ u₁ u₂ : Vertex 4, u₁ ≠ top4V → u₂ ≠ top4V → embV u₁ = embV u₂ → u₁ = u₂ := by
    intro u₁ u₂ h1 h2 heq
    dsimp only [embV] at heq
    rw [dite_eq_right h1, dite_eq_right h2] at heq
    by_cases hw1 : Cube.weight u₁ = 1 <;> by_cases hw2 : Cube.weight u₂ = 1
    · rw [dite_eq_left hw1, dite_eq_left hw2] at heq
      have hr : singVIdx u₁ = singVIdx u₂ := Sum.inl.inj heq
      rw [eq_singV_of_wt1_s4 u₁ hw1, eq_singV_of_wt1_s4 u₂ hw2, hr]
    · rw [dite_eq_left hw1, dite_eq_right hw2] at heq; exact absurd heq (by simp)
    · rw [dite_eq_right hw1, dite_eq_left hw2] at heq; exact absurd heq (by simp)
    · rw [dite_eq_right hw1, dite_eq_right hw2] at heq
      have hv : (Fin.insertNth j false u₁ : Vertex 5) = Fin.insertNth j false u₂ :=
        congrArg (fun x : NonSing5 j ↦ x.1.1) (Sum.inr.inj heq)
      have hrem := congrArg (Fin.removeNth j) hv
      simpa [v5_rem_ins_s4] using hrem
  -- Ring isomorphism `eSum : MvPolynomial (Fin 4 ⊕ NonSing5 j) K ≃+* MvPolynomial (Fin 4) R`
  let eSum : MvPolynomial (Fin 4 ⊕ NonSing5 j) K ≃+* MvPolynomial (Fin 4) R :=
    (MvPolynomial.sumAlgEquiv K (Fin 4) (NonSing5 j)).toRingEquiv
  have hsplit_eq (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) :
      splitSing4 j Q = MvPolynomial.map ι (eSum (rename embV Q)) := by
    have hvars : ∀ u ∈ Q.vars, u ≠ top4V := fun u hu htop ↦
      mem_vars_iff_degreeOf_ne_zero.mp hu (htop ▸ hQt)
    rw [Q.as_sum, map_sum, map_sum, map_sum]
    unfold splitSing4; rw [eval₂_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval₂_monomial, RingHom.comp_apply, RingHom.comp_apply, monomial_eq, map_mul, map_mul, map_mul, rename_C,
      show eSum (C (Q.coeff d)) = C (C (Q.coeff d)) from by dsimp only [eSum]; simp,
      map_C, Finsupp.prod, Finsupp.prod, map_prod, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hut : u ≠ top4V := hvars u (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hu⟩)
    rw [map_pow, map_pow, map_pow, rename_X]
    congr 1
    dsimp only [embV]; rw [dite_eq_right hut, dite_eq_right hut]
    by_cases hw : Cube.weight u = 1
    · rw [dite_eq_left hw, dite_eq_left hw]
      dsimp only [eSum]; simp
    · rw [dite_eq_right hw, dite_eq_right hw]
      dsimp only [eSum]; simp; rfl
  have hMA := hC.multiAffine
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ne : pderiv top4V P ≠ 0 := by
    intro h0; exact mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport top4V) (by
      have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
      rw [h0, mul_zero, add_zero] at hdec; rw [hdec]; exact hB_top)
  have hB_ne : killVarBT top4V P ≠ 0 := by
    intro h0
    have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
    rw [h0, zero_add] at hdec
    rcases hC.irreducible.isUnit_or_isUnit hdec with huX | huA
    · have h1 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) huX.exists_right_inv.choose_spec
      simp at h1
    · obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp huA
      have hdeg0 : P.degreeOf bot4V = 0 := by
        rw [hdec, hc]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le bot4V _ _).trans (by
          rw [degreeOf_X_of_ne (by decide), degreeOf_C]))
      exact mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport bot4V) hdeg0
  -- Left inverse `invEmb : Fin 4 ⊕ NonSing5 j → Vertex 4` on `embV (Vertex 4 \ {top4V})`
  let invEmb : Fin 4 ⊕ NonSing5 j → Vertex 4 := fun s ↦
    match s with
    | Sum.inl r => singV r
    | Sum.inr M => Fin.removeNth j M.1.1
  have hinv_emb (u : Vertex 4) (hu : u ≠ top4V) : invEmb (embV u) = u := by
    dsimp only [embV]; rw [dite_eq_right hu]
    by_cases hw : Cube.weight u = 1
    · rw [dite_eq_left hw]; exact (eq_singV_of_wt1_s4 u hw).symm
    · rw [dite_eq_right hw]; exact v5_rem_ins_s4 j false u
  have hren_left_inv (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) :
      rename invEmb (rename embV Q) = Q := by
    rw [rename_rename]
    have h1 := rename_eq_of_eq_on_vars_s4 (f := Q) (g₁ := invEmb ∘ embV) (g₂ := id) fun u hu ↦ by
      have hut : u ≠ top4V := fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp hu (h ▸ hQt)
      exact hinv_emb u hut
    rwa [rename_id, AlgHom.id_apply] at h1
  have hmap_inj : Injective (MvPolynomial.map ι : MvPolynomial (Fin 4) R →+* MvPolynomial (Fin 4) F) :=
    MvPolynomial.map_injective ι hι_inj
  have hA4_ne : splitSing4 j (pderiv top4V P) ≠ 0 := by
    rw [hsplit_eq _ hA_top]; intro h0
    have h1 : rename embV (pderiv top4V P) = 0 := eSum.injective (hmap_inj (h0.trans (map_zero _).symm))
    exact hA_ne (by rw [← hren_left_inv _ hA_top, h1, map_zero])
  have hB4_ne : splitSing4 j (killVarBT top4V P) ≠ 0 := by
    rw [hsplit_eq _ hB_top]; intro h0
    have h1 : rename embV (killVarBT top4V P) = 0 := eSum.injective (hmap_inj (h0.trans (map_zero _).symm))
    exact hB_ne (by rw [← hren_left_inv _ hB_top, h1, map_zero])
  refine ⟨hA4_ne, hB4_ne, ?_⟩
  intro q hqA hqB
  by_contra hnot_u
  -- Since `q` is not a unit in `MvPolynomial (Fin 4) F` and `q ∣ A4 ≠ 0`, `q` has some variable `r₀ : Fin 4`!
  have hq_ne : q ≠ 0 := fun h0 ↦ hA4_ne (by obtain ⟨c, hc⟩ := hqA; rw [hc, h0, zero_mul])
  have hex_r : ∃ r₀ : Fin 4, r₀ ∈ q.vars := by
    by_contra hnone; push Not at hnone
    have hv : q.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hnone
    have hCeq : q = C (q.coeff 0) := by
      ext m; rw [coeff_C]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [ite_eq_right (Ne.symm hm)]
        by_contra hq0
        obtain ⟨r, hr⟩ : ∃ r : Fin 4, m r ≠ 0 := by
          by_contra hall; push Not at hall; exact hm (Finsupp.ext hall)
        exact hnone r (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨m, mem_support_iff.mpr hq0, Finsupp.mem_support_iff.mpr hr⟩)
    have hc0 : q.coeff 0 ≠ 0 := fun h0 ↦ hq_ne (by rw [hCeq, h0, map_zero])
    exact hnot_u (by rw [hCeq]; exact (isUnit_iff_ne_zero.mpr hc0).map C)
  obtain ⟨r₀, hr₀⟩ := hex_r
  obtain ⟨uA, huA⟩ := hqA
  obtain ⟨uB, huB⟩ := hqB
  -- Clear denominators of `q, uA, uB` simultaneously using a single nonzero `d : R`!
  have hclear (p : MvPolynomial (Fin 4) F) :
      ∃ (d : R) (pR : MvPolynomial (Fin 4) R), d ≠ 0 ∧ MvPolynomial.map ι pR = C (ι d) * p := by
    have hcoeff (m : Fin 4 →₀ ℕ) : ∃ (n d : R), d ≠ 0 ∧ ι d * p.coeff m = ι n := by
      obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors R) (p.coeff m)
      exact ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, by rw [mul_comm]; exact hnd⟩
    choose num den hden hspec using hcoeff
    let D : R := ∏ m ∈ p.support, den m
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden m
    let pR : MvPolynomial (Fin 4) R :=
      ∑ m ∈ p.support, monomial m (num m * ∏ m' ∈ p.support.erase m, den m')
    refine ⟨D, pR, hD_ne, ?_⟩
    ext m
    rw [coeff_map, coeff_C_mul]
    dsimp only [pR]
    rw [coeff_sum]
    simp_rw [coeff_monomial]
    rw [Finset.sum_ite_eq']
    by_cases hm : m ∈ p.support
    · rw [ite_eq_left hm, map_mul, map_prod]
      have hD_split : D = den m * ∏ m' ∈ p.support.erase m, den m' :=
        (Finset.mul_prod_erase p.support den hm).symm
      rw [hD_split, map_mul, map_prod]
      calc ι (num m) * ∏ x ∈ p.support.erase m, ι (den x)
          = (ι (den m) * p.coeff m) * ∏ x ∈ p.support.erase m, ι (den x) := by rw [hspec m]
        _ = ι (den m) * (∏ x ∈ p.support.erase m, ι (den x)) * p.coeff m := by ring
    · rw [ite_eq_right hm, map_zero, notMem_support_iff.mp hm, mul_zero]
  obtain ⟨dq, qR, hdq, hqR⟩ := hclear q
  obtain ⟨dA, uAR, hdA, huAR⟩ := hclear uA
  obtain ⟨dB, uBR, hdB, huBR⟩ := hclear uB
  -- Lift `C (dq * dA) * A_R = qR * uAR` and `C (dq * dB) * B_R = qR * uBR` to `MvPolynomial (Fin 4 ⊕ NonSing5 j) K`!
  have hrelA : C (dq * dA) * eSum (rename embV (pderiv top4V P)) = qR * uAR := by
    apply hmap_inj
    simp only [map_mul, map_C, hqR, huAR, ← hsplit_eq _ hA_top, huA]; ring
  have hrelB : C (dq * dB) * eSum (rename embV (killVarBT top4V P)) = qR * uBR := by
    apply hmap_inj
    simp only [map_mul, map_C, hqR, huBR, ← hsplit_eq _ hB_top, huB]; ring
  let qF : MvPolynomial (Fin 4 ⊕ NonSing5 j) K := eSum.symm qR
  have hqF_r₀ : qF.degreeOf (Sum.inl r₀) ≠ 0 := by
    intro h0
    have hqR_r₀ : qR.degreeOf r₀ = 0 := by
      -- `qR = eSum qF`, and `eSum` preserves `degreeOf` in the left summand!
      have h1 : qR = eSum qF := (eSum.apply_symm_apply qR).symm
      rw [h1]
      have hvars_qF : ∀ s ∈ qF.vars, s ≠ Sum.inl r₀ := fun s hs he ↦
        mem_vars_iff_degreeOf_ne_zero.mp hs (he ▸ h0)
      rw [qF.as_sum, map_sum, degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
      obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
      refine (monomial_le_degreeOf r₀ hdm).trans ?_
      rw [monomial_eq, map_mul, show eSum (C (qF.coeff m)) = C (C (qF.coeff m)) from by dsimp only [eSum]; simp]
      refine (degreeOf_mul_le r₀ _ _).trans ?_
      rw [degreeOf_C, zero_add, Finsupp.prod, map_prod]
      have hprod0 : (∏ s ∈ m.support, eSum (X s ^ m s)).degreeOf r₀ = 0 := by
        have hle : (∏ s ∈ m.support, eSum (X s ^ m s)).degreeOf r₀ ≤ ∑ s ∈ m.support, (eSum (X s ^ m s)).degreeOf r₀ := by
          induction m.support using Finset.induction_on with
          | empty => simp [degreeOf_one]
          | @insert a s has ih =>
            rw [Finset.prod_insert has, Finset.sum_insert has]
            exact (degreeOf_mul_le r₀ _ _).trans (Nat.add_le_add le_rfl ih)
        refine Nat.eq_zero_of_le_zero (hle.trans ?_)
        rw [Finset.sum_eq_zero]
        intro s hs
        rw [map_pow]
        refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le r₀ _ _).trans ?_)
        cases s with
        | inl r =>
          have hne : r ≠ r₀ := fun he ↦ hvars_qF (Sum.inl r) (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨m, hm, hs⟩) (congrArg Sum.inl he)
          dsimp only [eSum]; simp [degreeOf_X, hne.symm]
        | inr v => dsimp only [eSum]; simp [degreeOf_C]
      exact le_of_eq hprod0
    have hq_r₀ : q.degreeOf r₀ = 0 := by
      have h1 : (C (ι dq) * q).degreeOf r₀ = 0 := by
        rw [← hqR, degreeOf_eq_sup]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
        have hd' : d ∈ qR.support := by
          rw [mem_support_iff] at hd ⊢; rw [coeff_map] at hd; exact fun h0 ↦ hd (by rw [h0, map_zero])
        exact (monomial_le_degreeOf r₀ hd').trans (le_of_eq hqR_r₀)
      rw [MvPolynomial.degreeOf_mul_eq (by simpa [C_eq_zero] using fun h ↦ hdq (hι_inj (h.trans (map_zero ι).symm))) hq_ne,
        degreeOf_C, zero_add] at h1
      exact h1
    exact mem_vars_iff_degreeOf_ne_zero.mp hr₀ hq_r₀
  -- Factor `qF` in the UFD `MvPolynomial (Fin 4 ⊕ NonSing5 j) K` to find an irreducible `π ∣ qF` with `π.degreeOf (Sum.inl r₀) ≠ 0`!
  have hqF_ne : qF ≠ 0 := fun h0 ↦ hqF_r₀ (by rw [h0, degreeOf_zero])
  obtain ⟨factors, hfac_irr, hfac_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors qF hqF_ne
  obtain ⟨π, hπ_mem, hπ_deg⟩ : ∃ π ∈ factors, π.degreeOf (Sum.inl r₀) ≠ 0 := by
    by_contra hall; push Not at hall
    have hprod_deg : factors.prod.degreeOf (Sum.inl r₀) = 0 := by
      clear hfac_ass hfac_irr
      induction factors using Multiset.induction_on with
      | empty => simp [degreeOf_one]
      | @cons a s ih =>
        rw [Multiset.prod_cons]
        have ha0 := hall a (Multiset.mem_cons_self a s)
        have hs0 := ih (fun x hx ↦ hall x (Multiset.mem_cons_of_mem hx))
        exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ha0, hs0]))
    obtain ⟨u, hu⟩ := hfac_ass
    obtain ⟨cu, _, hu_C⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    have hqF_0 : qF.degreeOf (Sum.inl r₀) = 0 := by
      rw [← hu, hu_C]
      exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hprod_deg, degreeOf_C]))
    exact hqF_r₀ hqF_0
  have hπ_prime : Prime π := hfac_irr π hπ_mem
  have hπ_dvd_qF : π ∣ qF := dvd_trans (Multiset.dvd_prod hπ_mem) hfac_ass.dvd
  -- `π` cannot divide `eSum.symm (C c)` for any `c : R`, since `eSum.symm (C c)` has `degreeOf (Sum.inl r₀) = 0`!
  have hπ_nd_C (c : R) (hc : c ≠ 0) : ¬ π ∣ eSum.symm (C c) := by
    intro hdvd
    have hdeg0 : (eSum.symm (C c)).degreeOf (Sum.inl r₀) = 0 := by
      have heq : eSum.symm (C c) = rename Sum.inr c := by
        apply eSum.injective
        rw [eSum.apply_symm_apply]
        clear hc hdvd
        induction c using MvPolynomial.induction_on with
        | C a => dsimp only [eSum]; simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | mul_X p₁ v hp₁ => simp only [map_mul, rename_X, hp₁]; dsimp only [eSum]; simp
      rw [heq]
      by_contra hne
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename Sum.inr c (mem_vars_iff_degreeOf_ne_zero.mpr hne))
      exact absurd hv (by simp)
    obtain ⟨w, hw⟩ := hdvd
    have hw_ne : w ≠ 0 := fun h0 ↦ hc (by
      have h1 : eSum.symm (C c) = 0 := by rw [hw, h0, mul_zero]
      have h2 := congrArg eSum h1
      rw [eSum.apply_symm_apply, map_zero] at h2
      exact C_injective _ _ (h2.trans (map_zero C).symm))
    rw [hw, MvPolynomial.degreeOf_mul_eq hπ_prime.ne_zero hw_ne] at hdeg0
    exact hπ_deg (by omega)
  have hπ_dvd_A : π ∣ rename embV (pderiv top4V P) := by
    have h1 : eSum.symm (C (dq * dA)) * rename embV (pderiv top4V P) = qF * eSum.symm uAR := by
      have h2 := congrArg eSum.symm hrelA
      simpa only [map_mul, eSum.symm_apply_apply] using h2
    have hd : π ∣ eSum.symm (C (dq * dA)) * rename embV (pderiv top4V P) := by
      rw [h1]; exact dvd_mul_of_dvd_left hπ_dvd_qF _
    exact (hπ_prime.dvd_or_dvd hd).resolve_left (hπ_nd_C (dq * dA) (mul_ne_zero hdq hdA))
  have hπ_dvd_B : π ∣ rename embV (killVarBT top4V P) := by
    have h1 : eSum.symm (C (dq * dB)) * rename embV (killVarBT top4V P) = qF * eSum.symm uBR := by
      have h2 := congrArg eSum.symm hrelB
      simpa only [map_mul, eSum.symm_apply_apply] using h2
    have hd : π ∣ eSum.symm (C (dq * dB)) * rename embV (killVarBT top4V P) := by
      rw [h1]; exact dvd_mul_of_dvd_left hπ_dvd_qF _
    exact (hπ_prime.dvd_or_dvd hd).resolve_left (hπ_nd_C (dq * dB) (mul_ne_zero hdq hdB))
  -- Pull `π` back along `invEmb` to contradict irreducibility of `P`!
  have hπ'_dvd_A : rename invEmb π ∣ pderiv top4V P := by
    obtain ⟨w, hw⟩ := hπ_dvd_A
    have h1 := congrArg (rename invEmb) hw
    rw [hren_left_inv _ hA_top, map_mul] at h1; exact ⟨rename invEmb w, h1⟩
  have hπ'_dvd_B : rename invEmb π ∣ killVarBT top4V P := by
    obtain ⟨w, hw⟩ := hπ_dvd_B
    have h1 := congrArg (rename invEmb) hw
    rw [hren_left_inv _ hB_top, map_mul] at h1; exact ⟨rename invEmb w, h1⟩
  have hπ'_dvd_P : rename invEmb π ∣ P := by
    rw [eq_killVarBT_add_X_mul_pderiv (hMA top4V)]
    exact dvd_add hπ'_dvd_B (dvd_mul_of_dvd_right hπ'_dvd_A _)
  have hπ'_not_u : ¬ IsUnit (rename invEmb π) := by
    intro hu
    have hπ_in_range : ∀ s ∈ π.vars, ∃ u : Vertex 4, u ≠ top4V ∧ embV u = s := fun s hs ↦ by
      have hrenA_ne : rename embV (pderiv top4V P) ≠ 0 := fun h0 ↦ hA_ne (by rw [← hren_left_inv _ hA_top, h0, map_zero])
      obtain ⟨w, hw⟩ := hπ_dvd_A
      have hw_ne : w ≠ 0 := fun h0 ↦ hrenA_ne (by rw [hw, h0, mul_zero])
      have hs_A : s ∈ (rename embV (pderiv top4V P)).vars := by
        have hdeg_pos : 0 < (rename embV (pderiv top4V P)).degreeOf s := by
          rw [hw, MvPolynomial.degreeOf_mul_eq hπ_prime.ne_zero hw_ne]
          have := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hs); omega
        exact mem_vars_iff_degreeOf_ne_zero.mpr (ne_of_gt hdeg_pos)
      obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp (vars_rename embV (pderiv top4V P) hs_A)
      exact ⟨u, fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp huA (h ▸ hA_top), rfl⟩
    have hpull : rename embV (rename invEmb π) = π := by
      rw [rename_rename]
      have h1 := rename_eq_of_eq_on_vars_s4 (f := π) (g₁ := embV ∘ invEmb) (g₂ := id) fun s hs ↦ by
        obtain ⟨u, hut, rfl⟩ := hπ_in_range s hs
        simp only [comp_apply, id_eq, hinv_emb u hut]
      rwa [rename_id, AlgHom.id_apply] at h1
    exact hπ_prime.not_isUnit (by rw [← hpull]; exact hu.map (rename embV))
  obtain ⟨w, hw⟩ := hπ'_dvd_P
  have hw_u : IsUnit w := (hC.irreducible.isUnit_or_isUnit hw).resolve_left hπ'_not_u
  obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hw_u
  have hP_top0 : P.degreeOf top4V = 0 := by
    have hπ'_top0 : (rename invEmb π).degreeOf top4V = 0 := by
      obtain ⟨wA, hwA⟩ := hπ'_dvd_A
      have hwA_ne : wA ≠ 0 := fun h0 ↦ hA_ne (by rw [hwA, h0, mul_zero])
      have hπ'_ne : rename invEmb π ≠ 0 := fun h0 ↦ hA_ne (by rw [hwA, h0, zero_mul])
      have h0 := hA_top; rw [hwA, MvPolynomial.degreeOf_mul_eq hπ'_ne hwA_ne] at h0; omega
    rw [hw, hc]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le top4V _ _).trans (by rw [hπ'_top0, degreeOf_C]))
  exact mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport top4V) hP_top0

/-! ### 4. Symmetric Multiaffine Polarity Step (`polarity_kill_mobiusDisc_at_U0`) -/

set_option maxHeartbeats 4000000 in
/-- **Step 1a (Symmetric Polarity):**
Let `P` be an `AllDegCandidate P` vanishing on `{∀ r, w (singV r) = 0}` (`hV4`).
Fix `q : Fin 4` and `j := (0 : Fin 5).succAbove q`.
Suppose that on the codimension-4 subspace `Z_j := {b | ∀ r, b (initWt1' (j.succAbove r)) = 0}`:
- every other lower face `L_m` (`m ≠ j`) has `A(L_m) ≠ 0` generically (`hA_min4`), AND
- `U_j` does not have `A(U_j) = B(U_j) = 0` identically (`hUj_ne`).
Then for EVERY `b : InitialData 4 K` on `Z_j` with `∀ m ≠ j, A(L_m) ≠ 0`,
`mobiusDisc P (lagW3 q)` vanishes at the `lagW3 q`-free profile of `U_0`! -/
theorem polarity_kill_mobiusDisc_at_U0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P)
    (hV4 : ∀ w : Vertex 4 → K, (∀ r : Fin 4, w (singV r) = 0) → eval w P = 0)
    (q : Fin 4)
    (hA_min4 : ∀ m : Fin 5, m ≠ (0 : Fin 5).succAbove q →
      ∃ b : InitialData 4 K, (∀ r : Fin 4, b (initWt1' (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
        eval (lower4 b m) (pderiv top4V P) ≠ 0)
    (hUj_ne : ∃ b : InitialData 4 K,
      (∀ r : Fin 4, b (initWt1' (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
      (∀ m : Fin 5, m ≠ (0 : Fin 5).succAbove q → eval (lower4 b m) (pderiv top4V P) ≠ 0) ∧
      (eval (upLimB b (lowVal P b) ((0 : Fin 5).succAbove q)) (pderiv top4V P) ≠ 0 ∨
       eval (upLimB b (lowVal P b) ((0 : Fin 5).succAbove q)) (killVarBT top4V P) ≠ 0)) :
    ∀ b : InitialData 4 K,
      (∀ r : Fin 4, b (initWt1' (((0 : Fin 5).succAbove q).succAbove r)) = 0) →
      (∀ m : Fin 5, m ≠ (0 : Fin 5).succAbove q → eval (lower4 b m) (pderiv top4V P) ≠ 0) →
      eval (update (upLimB b (lowVal P b) 0) (lagW3 q) 0) (mobiusDisc P (lagW3 q)) = 0 := by
  classical
  set j : Fin 5 := (0 : Fin 5).succAbove q
  have hj0 : j ≠ 0 := Fin.succAbove_ne 0 q
  have hMA := hC.multiAffine
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V v P).trans (hMA v)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun v ↦ (degreeOf_killVarBT_le top4V v P).trans (hMA v)
  -- Work over `R := MvPolynomial (NonSing5 j) K`, `F := FractionRing R`, `S := MvPolynomial (Fin 4) F`, `PS := PowerSeries S`!
  let R := MvPolynomial (NonSing5 j) K
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  have hι_inj : Injective ι := IsFractionRing.injective R F
  let φF : K →+* F := ι.comp MvPolynomial.C
  let φPS : K →+* PowerSeries (MvPolynomial (Fin 4) F) := PowerSeries.C.comp (MvPolynomial.C.comp φF)
  -- Generic `ε = 0` datum `b0F : InitialVertex 4 → F` and scaled datum `bPS : InitialVertex 4 → PS`
  let b0R : InitialVertex 4 → R := fun M ↦
    if h : Cube.weight M.1 = 1 ∧ M.1 j = false then 0 else MvPolynomial.X ⟨M, h⟩
  let b0F : InitialVertex 4 → F := fun M ↦ ι (b0R M)
  let bPS : InitialVertex 4 → PowerSeries (MvPolynomial (Fin 4) F) := fun M ↦
    if h : Cube.weight M.1 = 1 ∧ M.1 j = false then
      PowerSeries.C (MvPolynomial.X (sing5Idx j M)) * PowerSeries.X
    else PowerSeries.C (MvPolynomial.C (ι (MvPolynomial.X ⟨M, h⟩)))
  have hconst_bPS (M : InitialVertex 4) :
      PowerSeries.constantCoeff (bPS M) = MvPolynomial.C (b0F M) := by
    dsimp only [bPS, b0F, b0R]
    by_cases h : Cube.weight M.1 = 1 ∧ M.1 j = false
    · rw [dite_eq_left h, dite_eq_left h, map_zero, map_zero]
      simp [PowerSeries.constantCoeff_X]
    · rw [dite_eq_right h, dite_eq_right h, PowerSeries.constantCoeff_C]
  -- Helper: constantCoeff of `eval₂ φPS bPS G` equals `C (eval₂ φF b0F G)`!
  have hconst_eval₂ (G : MvPolynomial (InitialVertex 4) K) :
      PowerSeries.constantCoeff (eval₂ φPS bPS G) = MvPolynomial.C (eval₂ φF b0F G) := by
    induction G using MvPolynomial.induction_on with
    | C c => simp [φPS, φF]
    | add p₁ p₂ h1 h2 => simp only [eval₂_add, map_add, h1, h2]
    | mul_X p₁ M h1 => simp only [eval₂_mul, eval₂_X, map_mul, h1, hconst_bPS]
  -- Helper: `eval₂ φF b0F G` equals `ι (eval₂ C b0R G)`!
  have hev_b0F (G : MvPolynomial (InitialVertex 4) K) :
      eval₂ φF b0F G = ι (eval₂ MvPolynomial.C b0R G) := by
    induction G using MvPolynomial.induction_on with
    | C c => simp [φF]
    | add p₁ p₂ h1 h2 => simp only [eval₂_add, map_add, h1, h2]
    | mul_X p₁ M h1 => simp only [eval₂_mul, eval₂_X, map_mul, h1, b0F]
  -- Helper: evaluating `b0R` at any `b : InitialData 4 K` on `Z_j` recovers `b`!
  have hev_b0R (b : InitialData 4 K) (hb : ∀ r : Fin 4, b (initWt1' (j.succAbove r)) = 0)
      (G : MvPolynomial (InitialVertex 4) K) :
      eval (fun x : NonSing5 j ↦ b x.1) (eval₂ MvPolynomial.C b0R G) = eval b G := by
    induction G using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ h1 h2 => simp only [eval₂_add, map_add, h1, h2]
    | mul_X p₁ M h1 =>
      simp only [eval₂_mul, eval₂_X, map_mul, h1, eval_X]
      congr 1; dsimp only [b0R]
      by_cases h : Cube.weight M.1 = 1 ∧ M.1 j = false
      · rw [dite_eq_left h, map_zero, eq_initWt1_succAbove_of_wt1_false j M h.1 h.2, hb]
      · rw [dite_eq_right h, eval_X]
  -- On `L_j`, `eval₂ φPS bPS (aeval (lowSubS4 j) Q) = scalePS (splitSing4 j Q)`!
  let lowX_PS (m : Fin 5) (u : Vertex 4) : PowerSeries (MvPolynomial (Fin 4) F) :=
    if hu : u = top4V then 0 else bPS ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩
  let lowX_F (m : Fin 5) (u : Vertex 4) : F :=
    if hu : u = top4V then 0 else b0F ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩
  have hLj_scale (Q : MvPolynomial (Vertex 4) K) :
      eval₂ φPS (lowX_PS j) Q = scalePS (splitSing4 j Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [splitSing4, scalePS_C, φPS, φF]; rfl
    | add p₁ p₂ h1 h2 =>
      rw [eval₂_add, show splitSing4 j (p₁ + p₂) = splitSing4 j p₁ + splitSing4 j p₂ from by unfold splitSing4; rw [eval₂_add],
        map_add, h1, h2]
    | mul_X p₁ u h1 =>
      simp only [eval₂_mul, eval₂_X, h1]
      have hsp : splitSing4 j (p₁ * X u) = splitSing4 j p₁ * splitSing4 j (X u) := by
        unfold splitSing4; rw [eval₂_mul]
      rw [hsp, map_mul, ← h1]; congr 1
      unfold splitSing4; rw [eval₂_X]
      dsimp only [lowX_PS]
      by_cases hu : u = top4V
      · rw [dite_eq_left hu, dite_eq_left hu, map_zero]
      · rw [dite_eq_right hu, dite_eq_right hu]
        dsimp only [bPS]
        by_cases hw : Cube.weight u = 1
        · rw [dite_eq_left hw, scalePS_X]
          have hwt1 : Cube.weight (Fin.insertNth j false u : Vertex 5) = 1 ∧
              (Fin.insertNth j false u : Vertex 5) j = false := by
            rw [eq_singV_of_wt1_s4 u hw, ins_false_singV_eq_initWt1]; exact wt1_false_initWt1_succAbove j _
          rw [dite_eq_left hwt1]
          have hidx : sing5Idx j ⟨Fin.insertNth j false u, wt_ins_false_lt4_s4 j u hu⟩ = singVIdx u := by
            unfold sing5Idx; simp [v5_rem_ins_s4]
          rw [hidx]
        · rw [dite_eq_right hw, scalePS_C]
          have hnot := not_wt1_false_of_ins_false_ne_wt1 j u hu hw
          rw [dite_eq_right hnot]
  -- `eval 0 (splitSing4 j (pderiv top4V P)) = 0` and `eval 0 (splitSing4 j (killVarBT top4V P)) = 0` by `hV4`!
  have hAB_V4 (Q : MvPolynomial (Vertex 4) K)
      (hQ0 : ∀ w : Vertex 4 → K, (∀ r : Fin 4, w (singV r) = 0) → eval w Q = 0) :
      eval (0 : Fin 4 → F) (splitSing4 j Q) = 0 := by
    have hev_eq : eval (0 : Fin 4 → F) (splitSing4 j Q) =
        ι (eval₂ MvPolynomial.C (fun u : Vertex 4 ↦
          if hu : u = top4V then 0
          else if hw : Cube.weight u = 1 then 0
          else MvPolynomial.X ⟨⟨Fin.insertNth j false u, wt_ins_false_lt4_s4 j u hu⟩,
            not_wt1_false_of_ins_false_ne_wt1 j u hu hw⟩) Q) := by
      unfold splitSing4
      clear hQ0
      induction Q using MvPolynomial.induction_on with
      | C c => simp [RingHom.comp_apply]; rfl
      | add p₁ p₂ h1 h2 => rw [eval₂_add, eval₂_add, map_add, map_add, h1, h2]
      | mul_X p₁ u h1 =>
        rw [eval₂_mul, eval₂_mul, map_mul, map_mul, h1]; congr 1
        rw [eval₂_X, eval₂_X]
        by_cases hu : u = top4V
        · rw [dite_eq_left hu, dite_eq_left hu, map_zero, map_zero]
        · rw [dite_eq_right hu, dite_eq_right hu]
          by_cases hw : Cube.weight u = 1
          · rw [dite_eq_left hw, dite_eq_left hw, eval_X, map_zero]; rfl
          · rw [dite_eq_right hw, dite_eq_right hw, eval_C]
    rw [hev_eq]
    have hR0 : eval₂ MvPolynomial.C (fun u : Vertex 4 ↦
        if hu : u = top4V then (0 : R)
        else if hw : Cube.weight u = 1 then 0
        else MvPolynomial.X ⟨⟨Fin.insertNth j false u, wt_ins_false_lt4_s4 j u hu⟩,
          not_wt1_false_of_ins_false_ne_wt1 j u hu hw⟩) Q = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : R)) one_ne_zero fun a _ ↦ ?_
      have hev_a : eval a (eval₂ MvPolynomial.C (fun u : Vertex 4 ↦
          if hu : u = top4V then (0 : R)
          else if hw : Cube.weight u = 1 then 0
          else MvPolynomial.X ⟨⟨Fin.insertNth j false u, wt_ins_false_lt4_s4 j u hu⟩,
            not_wt1_false_of_ins_false_ne_wt1 j u hu hw⟩) Q) =
          eval (fun u : Vertex 4 ↦
            if hu : u = top4V then (0 : K)
            else if hw : Cube.weight u = 1 then 0
            else a ⟨⟨Fin.insertNth j false u, wt_ins_false_lt4_s4 j u hu⟩,
              not_wt1_false_of_ins_false_ne_wt1 j u hu hw⟩) Q := by
        clear hQ0 hev_eq
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ h1 h2 => rw [eval₂_add, map_add, map_add, h1, h2]
        | mul_X p₁ u h1 =>
          rw [eval₂_mul, map_mul, map_mul, h1]; congr 1
          rw [eval₂_X, eval_X]
          by_cases hu : u = top4V
          · rw [dite_eq_left hu, dite_eq_left hu, map_zero]
          · rw [dite_eq_right hu, dite_eq_right hu]
            by_cases hw : Cube.weight u = 1
            · rw [dite_eq_left hw, dite_eq_left hw, map_zero]
            · rw [dite_eq_right hw, dite_eq_right hw, eval_X]
      rw [hev_a]
      refine hQ0 _ fun r ↦ ?_
      rw [dite_eq_right (singV_ne_top4V_s4 r), dite_eq_left (singV_wt_s4 r)]
    rw [hR0, map_zero]
  have hA4_0 : eval (0 : Fin 4 → F) (splitSing4 j (pderiv top4V P)) = 0 := by
    refine hAB_V4 _ fun w hw ↦ ?_
    have h0 := hV4 (update w top4V 0) (fun r ↦ by rw [update_of_ne (singV_ne_top4V_s4 r), hw r])
    have h1 := hV4 (update w top4V 1) (fun r ↦ by rw [update_of_ne (singV_ne_top4V_s4 r), hw r])
    have hdec1 := congrArg (MvPolynomial.eval (update w top4V 1)) (eq_killVarBT_add_X_mul_pderiv (hMA top4V))
    simp only [map_add, map_mul, eval_X, update_self, one_mul, eval_killVarBT, update_idem] at hdec1
    have hpd_eq : eval (update w top4V 1) (pderiv top4V P) = eval w (pderiv top4V P) :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
        (fun u hu ↦ update_of_ne hu 1 w)
    rw [h1, h0, hpd_eq, zero_add] at hdec1
    exact hdec1.symm
  have hB4_0 : eval (0 : Fin 4 → F) (splitSing4 j (killVarBT top4V P)) = 0 := by
    refine hAB_V4 _ fun w hw ↦ ?_
    rw [eval_killVarBT]; exact hV4 _ (fun r ↦ by rw [update_of_ne (singV_ne_top4V_s4 r), hw r])
  -- For EVERY `m ≠ j`, `eval₂ φF (lowX_F m) (pderiv top4V P) ≠ 0` in `F`, so `AmPS` is a UNIT in `PS`!
  have hev_low_F (m : Fin 5) (Q : MvPolynomial (Vertex 4) K) :
      eval₂ φF b0F (aeval (lowSubS4 (K := K) m) Q) = eval₂ φF (lowX_F m) Q := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [MvPolynomial.algebraMap_eq]
    | add p₁ p₂ h1 h2 => simp only [map_add, eval₂_add, h1, h2]
    | mul_X p₁ u h1 =>
      simp only [map_mul, eval₂_mul, aeval_X, h1, eval₂_X]; congr 1
      dsimp only [lowSubS4, lowX_F]
      by_cases hu : u = top4V
      · rw [dite_eq_left hu, dite_eq_left hu, eval₂_zero]
      · rw [dite_eq_right hu, dite_eq_right hu, eval₂_X]
  have hev_low_PS (m : Fin 5) (Q : MvPolynomial (Vertex 4) K) :
      eval₂ φPS bPS (aeval (lowSubS4 (K := K) m) Q) = eval₂ φPS (lowX_PS m) Q := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [MvPolynomial.algebraMap_eq]
    | add p₁ p₂ h1 h2 => simp only [map_add, eval₂_add, h1, h2]
    | mul_X p₁ u h1 =>
      simp only [map_mul, eval₂_mul, aeval_X, h1, eval₂_X]; congr 1
      dsimp only [lowSubS4, lowX_PS]
      by_cases hu : u = top4V
      · rw [dite_eq_left hu, dite_eq_left hu, eval₂_zero]
      · rw [dite_eq_right hu, dite_eq_right hu, eval₂_X]
  have hAm_F_ne (m : Fin 5) (hmj : m ≠ j) : eval₂ φF (lowX_F m) (pderiv top4V P) ≠ 0 := by
    obtain ⟨b₁, hb₁_z, hb₁_A⟩ := hA_min4 m hmj
    intro h0
    rw [← hev_low_F, hev_b0F] at h0
    have hR0 : eval₂ MvPolynomial.C b0R (aeval (lowSubS4 (K := K) m) (pderiv top4V P)) = 0 :=
      hι_inj (h0.trans (map_zero ι).symm)
    have he := congrArg (MvPolynomial.eval (fun x : NonSing5 j ↦ b₁ x.1)) hR0
    rw [map_zero, hev_b0R b₁ hb₁_z, eval_lowSubS4] at he
    exact hb₁_A he
  have hAm_PS_unit (m : Fin 5) (hmj : m ≠ j) : IsUnit (eval₂ φPS (lowX_PS m) (pderiv top4V P)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← hev_low_PS, hconst_eval₂, hev_low_F]
    exact (isUnit_iff_ne_zero.mpr (hAm_F_ne m hmj)).map MvPolynomial.C
  let zPS (m : Fin 5) : PowerSeries (MvPolynomial (Fin 4) F) :=
    if hmj : m = j then 0
    else -eval₂ φPS (lowX_PS m) (killVarBT top4V P) * ↑(hAm_PS_unit m hmj).unit⁻¹
  let zF (m : Fin 5) : F :=
    if m = j then 0
    else -eval₂ φF (lowX_F m) (killVarBT top4V P) / eval₂ φF (lowX_F m) (pderiv top4V P)
  have hzPS_eq (m : Fin 5) (hmj : m ≠ j) :
      eval₂ φPS (lowX_PS m) (pderiv top4V P) * zPS m = -eval₂ φPS (lowX_PS m) (killVarBT top4V P) := by
    dsimp only [zPS]; rw [dite_eq_right hmj]
    calc eval₂ φPS (lowX_PS m) (pderiv top4V P) *
          (-eval₂ φPS (lowX_PS m) (killVarBT top4V P) * ↑(hAm_PS_unit m hmj).unit⁻¹)
        = -eval₂ φPS (lowX_PS m) (killVarBT top4V P) *
          (eval₂ φPS (lowX_PS m) (pderiv top4V P) * ↑(hAm_PS_unit m hmj).unit⁻¹) := by ring
      _ = -eval₂ φPS (lowX_PS m) (killVarBT top4V P) * 1 := by rw [(hAm_PS_unit m hmj).mul_val_inv]
      _ = -eval₂ φPS (lowX_PS m) (killVarBT top4V P) := mul_one _
  have hconst_zPS (m : Fin 5) (hmj : m ≠ j) : PowerSeries.constantCoeff (zPS m) = MvPolynomial.C (zF m) := by
    have h1 := congrArg PowerSeries.constantCoeff (hzPS_eq m hmj)
    rw [map_mul, map_neg, ← hev_low_PS m (pderiv top4V P), ← hev_low_PS m (killVarBT top4V P),
      hconst_eval₂ (aeval (lowSubS4 (K := K) m) (pderiv top4V P)),
      hconst_eval₂ (aeval (lowSubS4 (K := K) m) (killVarBT top4V P)),
      hev_low_F m (pderiv top4V P), hev_low_F m (killVarBT top4V P)] at h1
    have hAm_ne := hAm_F_ne m hmj
    have h2 : MvPolynomial.C (eval₂ φF (lowX_F m) (pderiv top4V P)) *
        (PowerSeries.constantCoeff (zPS m) - MvPolynomial.C (zF m)) = 0 := by
      rw [mul_sub, h1, ← map_mul]
      dsimp only [zF]; rw [ite_eq_right hmj]
      have h3 : eval₂ φF (lowX_F m) (pderiv top4V P) *
          (-eval₂ φF (lowX_F m) (killVarBT top4V P) / eval₂ φF (lowX_F m) (pderiv top4V P)) =
          -eval₂ φF (lowX_F m) (killVarBT top4V P) :=
        (mul_comm _ _).trans (div_mul_cancel₀ _ hAm_ne)
      rw [h3, map_neg, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by simpa [C_eq_zero] using hAm_ne))
  -- Apply `eval₂ φPS bPS` to `clFullS4_cross hC 0 j` and cancel the unit products!
  have hcr_PS := congrArg (eval₂ φPS bPS) (clFullS4_cross hC 0 j)
  rw [eval₂_mul, eval₂_mul] at hcr_PS
  have hcl_j_A := eval₂_clFullS4 φPS P j hA_ma hA_top bPS zPS (fun m hm ↦ hzPS_eq m hm)
  have hcl_j_B := eval₂_clFullS4 φPS P j hB_ma hB_top bPS zPS (fun m hm ↦ hzPS_eq m hm)
  have hcl_0_A := eval₂_clFullS4_split_slot φPS P 0 q hA_ma hA_top bPS zPS (fun m _ hmj ↦ hzPS_eq m hmj)
  have hcl_0_B := eval₂_clFullS4_split_slot φPS P 0 q hB_ma hB_top bPS zPS (fun m _ hmj ↦ hzPS_eq m hmj)
  rw [hcl_j_A, hcl_j_B, hcl_0_A, hcl_0_B] at hcr_PS
  -- Cancel the unit factors `∏ m ∈ univ.erase j, A_m` and `∏ m ∈ (univ.erase 0).erase j, A_m`!
  have hU_prod_j : IsUnit (∏ m ∈ Finset.univ.erase j, eval₂ φPS (lowX_PS m) (pderiv top4V P)) :=
    Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      (fun m hm ↦ hAm_PS_unit m (Finset.mem_erase.mp hm).1)
  have hU_prod_0j : IsUnit (∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase j, eval₂ φPS (lowX_PS m) (pderiv top4V P)) :=
    Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      (fun m hm ↦ hAm_PS_unit m (Finset.mem_erase.mp hm).1)
  let upX0_PS (u : Vertex 4) : PowerSeries (MvPolynomial (Fin 4) F) :=
    if u = lagW3 q then 0
    else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 then bPS ⟨Fin.insertNth 0 true u, hw⟩
    else if Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4 then zPS (missCoord (Fin.insertNth 0 true u : Vertex 5))
    else 0
  let upXj_PS (u : Vertex 4) : PowerSeries (MvPolynomial (Fin 4) F) :=
    if hw : Cube.weight (Fin.insertNth j true u : Vertex 5) < 4 then bPS ⟨Fin.insertNth j true u, hw⟩
    else if Cube.weight (Fin.insertNth j true u : Vertex 5) = 4 then zPS (missCoord (Fin.insertNth j true u : Vertex 5))
    else 0
  set A_Uj := eval₂ φPS upXj_PS (pderiv top4V P)
  set B_Uj := eval₂ φPS upXj_PS (killVarBT top4V P)
  set a0PS := eval₂ φPS upX0_PS (killVarBT (lagW3 q) (pderiv top4V P))
  set a1PS := eval₂ φPS upX0_PS (pderiv (lagW3 q) (pderiv top4V P))
  set b0PS := eval₂ φPS upX0_PS (killVarBT (lagW3 q) (killVarBT top4V P))
  set b1PS := eval₂ φPS upX0_PS (pderiv (lagW3 q) (killVarBT top4V P))
  have hrel_PS :
      (b0PS * A_Uj - a0PS * B_Uj) * scalePS (splitSing4 j (pderiv top4V P)) -
      (b1PS * A_Uj - a1PS * B_Uj) * scalePS (splitSing4 j (killVarBT top4V P)) = 0 := by
    have hmul : (∏ m ∈ Finset.univ.erase j, eval₂ φPS (lowX_PS m) (pderiv top4V P)) *
        (∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase j, eval₂ φPS (lowX_PS m) (pderiv top4V P)) *
        ((b0PS * A_Uj - a0PS * B_Uj) * scalePS (splitSing4 j (pderiv top4V P)) -
         (b1PS * A_Uj - a1PS * B_Uj) * scalePS (splitSing4 j (killVarBT top4V P))) = 0 := by
      have hLjA := hLj_scale (pderiv top4V P)
      have hLjB := hLj_scale (killVarBT top4V P)
      rw [← hLjA, ← hLjB]
      change _ * _ * ((b0PS * A_Uj - a0PS * B_Uj) * eval₂ φPS (lowX_PS j) (pderiv top4V P) -
        (b1PS * A_Uj - a1PS * B_Uj) * eval₂ φPS (lowX_PS j) (killVarBT top4V P)) = 0
      linear_combination hcr_PS
    exact (hU_prod_j.mul hU_prod_0j).mul_left_cancel (hmul.trans (mul_zero _).symm)
  -- Apply `multiaffine_polarity_lemma` TWICE to kill the constant terms of BOTH `b1PS * A_Uj - a1PS * B_Uj` and `b0PS * A_Uj - a0PS * B_Uj`!
  obtain ⟨hA4_ne, hB4_ne, hAB4_cop⟩ := coprime_splitSing4_AB hC j
  let upX0_F (u : Vertex 4) : F :=
    if u = lagW3 q then 0
    else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 then b0F ⟨Fin.insertNth 0 true u, hw⟩
    else if Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4 then zF (missCoord (Fin.insertNth 0 true u : Vertex 5))
    else 0
  let upXj_F (u : Vertex 4) : F :=
    if hw : Cube.weight (Fin.insertNth j true u : Vertex 5) < 4 then b0F ⟨Fin.insertNth j true u, hw⟩
    else if Cube.weight (Fin.insertNth j true u : Vertex 5) = 4 then zF (missCoord (Fin.insertNth j true u : Vertex 5))
    else 0
  have hconst_upX0 (Q : MvPolynomial (Vertex 4) K) :
      PowerSeries.constantCoeff (eval₂ φPS upX0_PS Q) = MvPolynomial.C (eval₂ φF upX0_F Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [φPS, φF]
    | add p₁ p₂ h1 h2 => simp only [eval₂_add, map_add, h1, h2]
    | mul_X p₁ u h1 =>
      simp only [eval₂_mul, eval₂_X, map_mul, h1]; congr 1
      dsimp only [upX0_PS, upX0_F]
      by_cases huq : u = lagW3 q
      · rw [ite_eq_left huq, ite_eq_left huq, map_zero, map_zero]
      · rw [ite_eq_right huq, ite_eq_right huq]
        by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4
        · rw [dite_eq_left hlt, dite_eq_left hlt, hconst_bPS]
        · rw [dite_eq_right hlt, dite_eq_right hlt]
          by_cases hw4 : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4
          · rw [ite_eq_left hw4, ite_eq_left hw4]
            have h3 : Cube.weight u = 3 := wt_eq3_of_ins_true_nlt4_ne_top4V_s4 0 u
              (fun h ↦ by subst h; exact absurd hw4 (by decide)) hlt
            have hmj : missCoord (Fin.insertNth (0 : Fin 5) true u : Vertex 5) ≠ j := by
              rw [eq_lagW3_of_wt3_s4 u h3, lagW3_missCoord_ins_s4]
              exact fun he ↦ huq (by rw [eq_lagW3_of_wt3_s4 u h3, Fin.succAbove_right_injective he])
            exact hconst_zPS _ hmj
          · rw [ite_eq_right hw4, ite_eq_right hw4, map_zero, map_zero]
  have hconst_upXj (Q : MvPolynomial (Vertex 4) K) :
      PowerSeries.constantCoeff (eval₂ φPS upXj_PS Q) = MvPolynomial.C (eval₂ φF upXj_F Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [φPS, φF]
    | add p₁ p₂ h1 h2 => simp only [eval₂_add, map_add, h1, h2]
    | mul_X p₁ u h1 =>
      simp only [eval₂_mul, eval₂_X, map_mul, h1]; congr 1
      dsimp only [upXj_PS, upXj_F]
      by_cases hlt : Cube.weight (Fin.insertNth j true u : Vertex 5) < 4
      · rw [dite_eq_left hlt, dite_eq_left hlt, hconst_bPS]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
        by_cases hw4 : Cube.weight (Fin.insertNth j true u : Vertex 5) = 4
        · rw [ite_eq_left hw4, ite_eq_left hw4]
          have h3 : Cube.weight u = 3 := wt_eq3_of_ins_true_nlt4_ne_top4V_s4 j u
            (fun h ↦ by subst h; exact absurd hw4 (top4V_ins_true_ne4_s4 j)) hlt
          have hmj : missCoord (Fin.insertNth j true u : Vertex 5) ≠ j := by
            rw [eq_lagW3_of_wt3_s4 u h3, lagW3_missCoord_ins_s4]; exact Fin.succAbove_ne j _
          exact hconst_zPS _ hmj
        · rw [ite_eq_right hw4, ite_eq_right hw4, map_zero, map_zero]
  have hC1_zero : eval₂ φF upX0_F (pderiv (lagW3 q) (killVarBT top4V P)) * eval₂ φF upXj_F (pderiv top4V P) -
      eval₂ φF upX0_F (pderiv (lagW3 q) (pderiv top4V P)) * eval₂ φF upXj_F (killVarBT top4V P) = 0 := by
    by_contra hne
    have hunit : IsUnit (b1PS * A_Uj - a1PS * B_Uj) := by
      dsimp only [b1PS, a1PS, A_Uj, B_Uj]
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_mul, map_mul,
        hconst_upX0, hconst_upX0, hconst_upXj, hconst_upXj, ← map_mul, ← map_mul, ← map_sub]
      exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
    refine multiaffine_polarity_lemma (splitSing4_degreeOf_le j hA_ma) (splitSing4_degreeOf_le j hB_ma)
      hA4_ne hA4_0 hAB4_cop ⟨-(b0PS * A_Uj - a0PS * B_Uj) * ↑hunit.unit⁻¹, ?_⟩
    have h1 := congrArg (fun x ↦ -x * (↑hunit.unit⁻¹ : PowerSeries (MvPolynomial (Fin 4) F))) hrel_PS
    simp only [zero_mul, neg_zero] at h1
    calc scalePS (splitSing4 j (killVarBT top4V P)) +
          scalePS (splitSing4 j (pderiv top4V P)) * (-(b0PS * A_Uj - a0PS * B_Uj) * ↑hunit.unit⁻¹)
        = (b1PS * A_Uj - a1PS * B_Uj) * ↑hunit.unit⁻¹ * scalePS (splitSing4 j (killVarBT top4V P)) +
          scalePS (splitSing4 j (pderiv top4V P)) * (-(b0PS * A_Uj - a0PS * B_Uj) * ↑hunit.unit⁻¹) := by
          rw [hunit.mul_val_inv, one_mul]
      _ = -((b0PS * A_Uj - a0PS * B_Uj) * scalePS (splitSing4 j (pderiv top4V P)) -
            (b1PS * A_Uj - a1PS * B_Uj) * scalePS (splitSing4 j (killVarBT top4V P))) * ↑hunit.unit⁻¹ := by ring
      _ = 0 := h1
  have hC0_zero : eval₂ φF upX0_F (killVarBT (lagW3 q) (killVarBT top4V P)) * eval₂ φF upXj_F (pderiv top4V P) -
      eval₂ φF upX0_F (killVarBT (lagW3 q) (pderiv top4V P)) * eval₂ φF upXj_F (killVarBT top4V P) = 0 := by
    by_contra hne
    have hunit : IsUnit (b0PS * A_Uj - a0PS * B_Uj) := by
      dsimp only [b0PS, a0PS, A_Uj, B_Uj]
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_mul, map_mul,
        hconst_upX0, hconst_upX0, hconst_upXj, hconst_upXj, ← map_mul, ← map_mul, ← map_sub]
      exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
    refine multiaffine_polarity_lemma (splitSing4_degreeOf_le j hB_ma) (splitSing4_degreeOf_le j hA_ma)
      hB4_ne hB4_0 (fun r hB hA ↦ hAB4_cop r hA hB) ⟨-(b1PS * A_Uj - a1PS * B_Uj) * ↑hunit.unit⁻¹, ?_⟩
    have h1 := congrArg (fun x ↦ x * (↑hunit.unit⁻¹ : PowerSeries (MvPolynomial (Fin 4) F))) hrel_PS
    simp only [zero_mul] at h1
    calc scalePS (splitSing4 j (pderiv top4V P)) +
          scalePS (splitSing4 j (killVarBT top4V P)) * (-(b1PS * A_Uj - a1PS * B_Uj) * ↑hunit.unit⁻¹)
        = (b0PS * A_Uj - a0PS * B_Uj) * ↑hunit.unit⁻¹ * scalePS (splitSing4 j (pderiv top4V P)) +
          scalePS (splitSing4 j (killVarBT top4V P)) * (-(b1PS * A_Uj - a1PS * B_Uj) * ↑hunit.unit⁻¹) := by
          rw [hunit.mul_val_inv, one_mul]
      _ = ((b0PS * A_Uj - a0PS * B_Uj) * scalePS (splitSing4 j (pderiv top4V P)) -
            (b1PS * A_Uj - a1PS * B_Uj) * scalePS (splitSing4 j (killVarBT top4V P))) * ↑hunit.unit⁻¹ := by ring
      _ = 0 := h1
  -- Show `eval₂ φF upXj_F A ≠ 0 ∨ eval₂ φF upXj_F B ≠ 0` from `hUj_ne`!
  have hUj_F_ne : eval₂ φF upXj_F (pderiv top4V P) ≠ 0 ∨ eval₂ φF upXj_F (killVarBT top4V P) ≠ 0 := by
    obtain ⟨b₁, hb₁_z, hb₁_reg, hb₁_AB⟩ := hUj_ne
    have hcl_F (Q : MvPolynomial (Vertex 4) K) (hQma : IsMultiAffine Q) (hQtop : Q.degreeOf top4V = 0)
        (hQ_b1 : eval (upLimB b₁ (lowVal P b₁) j) Q ≠ 0) : eval₂ φF upXj_F Q ≠ 0 := by
      intro h0
      have hcl := eval₂_clFullS4 φF P j hQma hQtop b0F zF (fun m hm ↦ by
        dsimp only [zF]; rw [ite_eq_right hm]
        exact (mul_comm _ _).trans (div_mul_cancel₀ _ (hAm_F_ne m hm)))
      rw [h0, mul_zero, hev_b0F] at hcl
      have hR0 : eval₂ MvPolynomial.C b0R (clFullS4 P j Q) = 0 := hι_inj (hcl.trans (map_zero ι).symm)
      have he := congrArg (MvPolynomial.eval (fun x : NonSing5 j ↦ b₁ x.1)) hR0
      rw [map_zero, hev_b0R b₁ hb₁_z] at he
      have hlowX_eq (m : Fin 5) :
          (fun u ↦ if hu : u = top4V then (0 : K) else b₁ ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩) =
            lower4 b₁ m := by
        funext u; unfold lower4 ext0
        by_cases hu : u = top4V
        · subst hu; rw [dite_eq_left rfl, dite_eq_right (not_wt_ins_false_top4V_lt4_s4 m)]
        · rw [dite_eq_right hu, dite_eq_left (wt_ins_false_lt4_s4 m u hu)]
      have hcl1 := eval₂_clFullS4 (RingHom.id K) P j hQma hQtop b₁ (lowVal P b₁) (fun m hm ↦ by
        rw [hlowX_eq m]; unfold lowVal
        change eval (lower4 b₁ m) (pderiv top4V P) * (-eval (lower4 b₁ m) (killVarBT top4V P) / eval (lower4 b₁ m) (pderiv top4V P)) =
          -eval (lower4 b₁ m) (killVarBT top4V P)
        exact (mul_comm _ _).trans (div_mul_cancel₀ _ (hb₁_reg m hm)))
      have hprod : (∏ m ∈ Finset.univ.erase j,
          eval₂ (RingHom.id K) (fun u ↦ if hu : u = top4V then 0 else b₁ ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
            (pderiv top4V P)) =
          ∏ m ∈ Finset.univ.erase j, eval (lower4 b₁ m) (pderiv top4V P) :=
        Finset.prod_congr rfl fun m _ ↦ by rw [hlowX_eq m]; rfl
      rw [hprod] at hcl1
      change eval b₁ (clFullS4 P j Q) = _ at hcl1
      rw [hcl1] at he
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm ↦ hb₁_reg m (Finset.mem_erase.mp hm).1) hQ_b1 he
    exact hb₁_AB.elim (fun hA ↦ Or.inl (hcl_F _ hA_ma hA_top hA)) (fun hB ↦ Or.inr (hcl_F _ hB_ma hB_top hB))
  -- Cancel `A_Uj` or `B_Uj` to get `eval₂ φF upX0_F (mobiusDisc P (lagW3 q)) = 0` in `F`!
  have hW_F : eval₂ φF upX0_F (mobiusDisc P (lagW3 q)) = 0 := by
    have hW_eq : eval₂ φF upX0_F (mobiusDisc P (lagW3 q)) =
        eval₂ φF upX0_F (pderiv (lagW3 q) (killVarBT top4V P)) * eval₂ φF upX0_F (killVarBT (lagW3 q) (pderiv top4V P)) -
        eval₂ φF upX0_F (killVarBT (lagW3 q) (killVarBT top4V P)) * eval₂ φF upX0_F (pderiv (lagW3 q) (pderiv top4V P)) := by
      unfold mobiusDisc; rw [eval₂_sub, eval₂_mul, eval₂_mul]
      have hA_ev : eval₂ φF upX0_F (pderiv top4V P) = eval₂ φF upX0_F (killVarBT (lagW3 q) (pderiv top4V P)) := by
        conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (hA_ma (lagW3 q))]
        rw [eval₂_add, eval₂_mul, eval₂_X]; dsimp only [upX0_F]; rw [ite_eq_left rfl, zero_mul, add_zero]
      have hB_ev : eval₂ φF upX0_F (killVarBT top4V P) = eval₂ φF upX0_F (killVarBT (lagW3 q) (killVarBT top4V P)) := by
        conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (hB_ma (lagW3 q))]
        rw [eval₂_add, eval₂_mul, eval₂_X]; dsimp only [upX0_F]; rw [ite_eq_left rfl, zero_mul, add_zero]
      rw [hA_ev, hB_ev]
    rw [hW_eq]
    rcases hUj_F_ne with hA_ne' | hB_ne'
    · have hmul : eval₂ φF upXj_F (pderiv top4V P) *
          (eval₂ φF upX0_F (pderiv (lagW3 q) (killVarBT top4V P)) * eval₂ φF upX0_F (killVarBT (lagW3 q) (pderiv top4V P)) -
           eval₂ φF upX0_F (killVarBT (lagW3 q) (killVarBT top4V P)) * eval₂ φF upX0_F (pderiv (lagW3 q) (pderiv top4V P))) = 0 := by
        linear_combination
          eval₂ φF upX0_F (killVarBT (lagW3 q) (pderiv top4V P)) * hC1_zero -
          eval₂ φF upX0_F (pderiv (lagW3 q) (pderiv top4V P)) * hC0_zero
      exact (mul_eq_zero.mp hmul).resolve_left hA_ne'
    · have hmul : eval₂ φF upXj_F (killVarBT top4V P) *
          (eval₂ φF upX0_F (pderiv (lagW3 q) (killVarBT top4V P)) * eval₂ φF upX0_F (killVarBT (lagW3 q) (pderiv top4V P)) -
           eval₂ φF upX0_F (killVarBT (lagW3 q) (killVarBT top4V P)) * eval₂ φF upX0_F (pderiv (lagW3 q) (pderiv top4V P))) = 0 := by
        linear_combination
          eval₂ φF upX0_F (killVarBT (lagW3 q) (killVarBT top4V P)) * hC1_zero -
          eval₂ φF upX0_F (pderiv (lagW3 q) (killVarBT top4V P)) * hC0_zero
      exact (mul_eq_zero.mp hmul).resolve_left hB_ne'
  -- Clear denominators of `eval₂ φF upX0_F (mobiusDisc P (lagW3 q)) = 0` via `clW0` and specialize to ANY `b` on `Z_j`!
  -- `W := mobiusDisc P (lagW3 q)` has `W.degreeOf (lagW3 q) = 0`, `W.degreeOf top4V = 0`, and `∀ u, W.degreeOf u ≤ 2`!
  set W := mobiusDisc P (lagW3 q)
  have hW_degq : W.degreeOf (lagW3 q) = 0 := by
    have hWeq : W = pderiv (lagW3 q) (killVarBT top4V P) * killVarBT (lagW3 q) (pderiv top4V P) -
        killVarBT (lagW3 q) (killVarBT top4V P) * pderiv (lagW3 q) (pderiv top4V P) := by
      unfold W mobiusDisc
      have hAd := eq_killVarBT_add_X_mul_pderiv (hA_ma (lagW3 q))
      have hBd := eq_killVarBT_add_X_mul_pderiv (hB_ma (lagW3 q))
      linear_combination pderiv (lagW3 q) (killVarBT top4V P) * hAd - pderiv (lagW3 q) (pderiv top4V P) * hBd
    rw [hWeq]
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (lagW3 q) _ _).trans (max_le ?_ ?_))
    · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_pderiv_self_eq_zero_bt (hB_ma _), degreeOf_killVarBT_self])
    · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_killVarBT_self, degreeOf_pderiv_self_eq_zero_bt (hA_ma _)])
  have hW_top : W.degreeOf top4V = 0 := by
    unfold W mobiusDisc
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
    · exact (degreeOf_mul_le _ _ _).trans (by rw [hA_top, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hB_top))
    · exact (degreeOf_mul_le _ _ _).trans (by rw [hB_top, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hA_top))
  have hW_deg2 (u : Vertex 4) : W.degreeOf u ≤ 2 := by
    unfold W mobiusDisc
    refine (degreeOf_sub_le u _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le u _ _).trans (Nat.add_le_add ((pderiv_degreeOf_le_bt _ _ _).trans (hB_ma u)) (hA_ma u))
    · exact (degreeOf_mul_le u _ _).trans (Nat.add_le_add (hB_ma u) ((pderiv_degreeOf_le_bt _ _ _).trans (hA_ma u)))
  -- Cleared polynomial `clW ∈ MvPolynomial (InitialVertex 4) K` with denominator `(∏ m ∈ (univ.erase 0).erase j, A(L_m)) ^ 2`!
  let clW : MvPolynomial (InitialVertex 4) K :=
    ∑ d ∈ W.support, C (W.coeff d) *
      ∏ u : Vertex 4,
        if u = lagW3 q then 1
        else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 then
          (X ⟨Fin.insertNth 0 true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
        else if Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4 then
          let m := missCoord (Fin.insertNth (0 : Fin 5) true u : Vertex 5)
          (-aeval (lowSubS4 (K := K) m) (killVarBT top4V P)) ^ d u *
            (aeval (lowSubS4 (K := K) m) (pderiv top4V P)) ^ (2 - d u)
        else 1
  have hev_clW {S : Type u_K} [CommRing S] (φ : K →+* S) (x : InitialVertex 4 → S) (z : Fin 5 → S)
      (hz : ∀ m : Fin 5, m ≠ 0 → m ≠ j →
        eval₂ φ (fun u ↦ if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
            (pderiv top4V P) * z m =
          -eval₂ φ (fun u ↦ if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
            (killVarBT top4V P)) :
      eval₂ φ x clW =
        (∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase j,
          (eval₂ φ (fun u ↦ if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
            (pderiv top4V P)) ^ 2) *
        eval₂ φ (fun u ↦
          if u = lagW3 q then 0
          else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 then x ⟨Fin.insertNth 0 true u, hw⟩
          else if Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4 then z (missCoord (Fin.insertNth 0 true u : Vertex 5))
          else 0) W := by
    let lowX (m : Fin 5) (u : Vertex 4) : S :=
      if hu : u = top4V then 0 else x ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩
    let upX (u : Vertex 4) : S :=
      if u = lagW3 q then 0
      else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 then x ⟨Fin.insertNth 0 true u, hw⟩
      else if Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4 then z (missCoord (Fin.insertNth 0 true u : Vertex 5))
      else 0
    have hev_low (m : Fin 5) (Q : MvPolynomial (Vertex 4) K) :
        eval₂ φ x (aeval (lowSubS4 (K := K) m) Q) = eval₂ φ (lowX m) Q := by
      induction Q using MvPolynomial.induction_on with
      | C c => simp [MvPolynomial.algebraMap_eq]
      | add p₁ p₂ h1 h2 => simp only [map_add, eval₂_add, h1, h2]
      | mul_X p₁ u h1 =>
        simp only [map_mul, eval₂_mul, aeval_X, h1, eval₂_X]; congr 1
        dsimp only [lowSubS4, lowX]
        by_cases hu : u = top4V
        · rw [dite_eq_left hu, dite_eq_left hu, eval₂_zero]
        · rw [dite_eq_right hu, dite_eq_right hu, eval₂_X]
    have hsum : eval₂ φ upX W = ∑ d ∈ W.support, φ (W.coeff d) * ∏ u : Vertex 4, (upX u) ^ d u := by
      conv_lhs => rw [W.as_sum, eval₂_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [eval₂_monomial, Finsupp.prod]
      congr 1; rw [← Finset.prod_subset (Finset.subset_univ d.support)]
      · intro u _ hu; simp [Finsupp.notMem_support_iff.mp hu]
    rw [hsum, Finset.mul_sum]; dsimp only [clW]; rw [eval₂_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval₂_mul, eval₂_C, eval₂_prod]
    have hden : (∏ u : Vertex 4,
        if u = lagW3 q then (1 : S)
        else if Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4
        then (eval₂ φ (lowX (missCoord (Fin.insertNth (0 : Fin 5) true u : Vertex 5))) (pderiv top4V P)) ^ 2 else 1) =
        ∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase j, (eval₂ φ (lowX m) (pderiv top4V P)) ^ 2 := by
      have hsub : ((Finset.univ.erase q).image (lagW3 : Fin 4 → Vertex 4)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_image (fun q₁ _ q₂ _ he ↦ lagW3_inj_s4 he)]
        have hbij : (Finset.univ.erase (0 : Fin 5)).erase j = (Finset.univ.erase q).image (0 : Fin 5).succAbove := by
          ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
          constructor
          · rintro ⟨hmj, hm0⟩
            obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hm0
            exact ⟨r, fun h ↦ hmj (congrArg (0 : Fin 5).succAbove h), rfl⟩
          · rintro ⟨r, hrq, rfl⟩
            exact ⟨fun h ↦ hrq (Fin.succAbove_right_injective h), Fin.succAbove_ne 0 r⟩
        rw [hbij, Finset.prod_image (fun q₁ _ q₂ _ he ↦ Fin.succAbove_right_injective he)]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
        rw [ite_eq_right (fun h ↦ hrq (lagW3_inj_s4 h)),
          ite_eq_left (lagW3_wt4_ins_s4 0 r), lagW3_missCoord_ins_s4]
      · intro u _ hnot
        by_cases huq : u = lagW3 q
        · rw [ite_eq_left huq]
        · rw [ite_eq_right huq]
          have hne3 : Cube.weight u ≠ 3 := fun h3 ↦ hnot (Finset.mem_image.mpr
            ⟨lagW3Idx u, Finset.mem_erase.mpr ⟨fun h ↦ huq (by rw [eq_lagW3_of_wt3_s4 u h3, h]), Finset.mem_univ _⟩,
              (eq_lagW3_of_wt3_s4 u h3).symm⟩)
          rw [ite_eq_right (wt_ins_true_ne4_of_ne3_s4 0 u hne3)]
    have hpart : (∏ u : Vertex 4,
        eval₂ φ x (if u = lagW3 q then 1
          else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 then
            (X ⟨Fin.insertNth 0 true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
          else if Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4 then
            let m := missCoord (Fin.insertNth (0 : Fin 5) true u : Vertex 5)
            (-aeval (lowSubS4 (K := K) m) (killVarBT top4V P)) ^ d u *
              (aeval (lowSubS4 (K := K) m) (pderiv top4V P)) ^ (2 - d u)
          else 1)) =
        (∏ u : Vertex 4,
          if u = lagW3 q then (1 : S)
          else if Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4
          then (eval₂ φ (lowX (missCoord (Fin.insertNth (0 : Fin 5) true u : Vertex 5))) (pderiv top4V P)) ^ 2 else 1) *
        (∏ u : Vertex 4, (upX u) ^ d u) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      by_cases huq : u = lagW3 q
      · subst huq
        have hdq : d (lagW3 q) = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hd).trans (le_of_eq hW_degq))
        rw [ite_eq_left rfl, ite_eq_left rfl, eval₂_one, hdq, pow_zero, mul_one]
      · rw [ite_eq_right huq, ite_eq_right huq]
        by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4
        · rw [dite_eq_left hlt, ite_eq_right (by omega : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) ≠ 4), one_mul]
          dsimp only [upX]; rw [ite_eq_right huq, dite_eq_left hlt, eval₂_pow, eval₂_X]
        · rw [dite_eq_right hlt]
          by_cases hw4 : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4
          · rw [ite_eq_left hw4, ite_eq_left hw4]
            have hle2 : d u ≤ 2 := (monomial_le_degreeOf u hd).trans (hW_deg2 u)
            dsimp only [upX]; rw [ite_eq_right huq, dite_eq_right hlt, ite_eq_left hw4]
            have h3 : Cube.weight u = 3 := wt_eq3_of_ins_true_nlt4_ne_top4V_s4 0 u
              (fun h ↦ by subst h; exact absurd hw4 (by decide)) hlt
            have hrq : lagW3Idx u ≠ q := fun heq ↦ huq (by rw [eq_lagW3_of_wt3_s4 u h3, heq])
            have hm0 : missCoord (Fin.insertNth (0 : Fin 5) true u : Vertex 5) ≠ 0 := by
              rw [eq_lagW3_of_wt3_s4 u h3, lagW3_missCoord_ins_s4]; exact Fin.succAbove_ne 0 _
            have hmj : missCoord (Fin.insertNth (0 : Fin 5) true u : Vertex 5) ≠ j := by
              rw [eq_lagW3_of_wt3_s4 u h3, lagW3_missCoord_ins_s4]
              exact fun heq ↦ hrq (Fin.succAbove_right_injective heq)
            rw [eval₂_mul, eval₂_pow, eval₂_neg, eval₂_pow,
              hev_low _ (killVarBT top4V P), hev_low _ (pderiv top4V P), ← hz _ hm0 hmj, mul_pow]
            have hpow : d u + (2 - d u) = 2 := Nat.add_sub_of_le hle2
            calc (eval₂ φ (lowX (missCoord (Fin.insertNth 0 true u))) (pderiv top4V P) ^ d u *
                    z (missCoord (Fin.insertNth 0 true u)) ^ d u) *
                  eval₂ φ (lowX (missCoord (Fin.insertNth 0 true u))) (pderiv top4V P) ^ (2 - d u)
                = (eval₂ φ (lowX (missCoord (Fin.insertNth 0 true u))) (pderiv top4V P) ^ d u *
                    eval₂ φ (lowX (missCoord (Fin.insertNth 0 true u))) (pderiv top4V P) ^ (2 - d u)) *
                  z (missCoord (Fin.insertNth 0 true u)) ^ d u := by ring
              _ = eval₂ φ (lowX (missCoord (Fin.insertNth 0 true u))) (pderiv top4V P) ^ 2 *
                  z (missCoord (Fin.insertNth 0 true u)) ^ d u := by rw [← pow_add, hpow]
          · rw [ite_eq_right hw4, ite_eq_right hw4, one_mul, eval₂_one]
            have hu_top : u = top4V := eq_top4V_of_ins_true_ge5_s4 0 u hlt hw4
            subst hu_top
            have hdu0 : d top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hd).trans (le_of_eq hW_top))
            rw [hdu0, pow_zero]
    rw [hpart, hden]; ring
  -- Since `eval₂ φF upX0_F W = 0`, we get `eval₂ C b0R clW = 0` in `R`!
  have hclW_R0 : eval₂ MvPolynomial.C b0R clW = 0 := by
    apply hι_inj; rw [map_zero, ← hev_b0F]
    rw [hev_clW φF b0F zF (fun m _ hmj ↦ by
      dsimp only [zF]; rw [ite_eq_right hmj]
      exact (mul_comm _ _).trans (div_mul_cancel₀ _ (hAm_F_ne m hmj)))]
    change _ * eval₂ φF upX0_F W = 0
    rw [hW_F, mul_zero]
  -- Specialize to ANY `b : InitialData 4 K` on `Z_j` with `∀ m ≠ j, A(L_m) ≠ 0`!
  intro b hb_z hb_reg
  have he := congrArg (MvPolynomial.eval (fun x : NonSing5 j ↦ b x.1)) hclW_R0
  rw [map_zero, hev_b0R b hb_z] at he
  have hlowX_eq (m : Fin 5) :
      (fun u ↦ if hu : u = top4V then (0 : K) else b ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩) =
        lower4 b m := by
    funext u; unfold lower4 ext0
    by_cases hu : u = top4V
    · subst hu; rw [dite_eq_left rfl, dite_eq_right (not_wt_ins_false_top4V_lt4_s4 m)]
    · rw [dite_eq_right hu, dite_eq_left (wt_ins_false_lt4_s4 m u hu)]
  have hcl_b := hev_clW (RingHom.id K) b (lowVal P b) (fun m _ hmj ↦ by
    rw [hlowX_eq m]; unfold lowVal
    change eval (lower4 b m) (pderiv top4V P) * (-eval (lower4 b m) (killVarBT top4V P) / eval (lower4 b m) (pderiv top4V P)) =
      -eval (lower4 b m) (killVarBT top4V P)
    exact (mul_comm _ _).trans (div_mul_cancel₀ _ (hb_reg m hmj)))
  have hup_eq : (fun u ↦
      if u = lagW3 q then (0 : K)
      else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 then b ⟨Fin.insertNth 0 true u, hw⟩
      else if Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4 then lowVal P b (missCoord (Fin.insertNth 0 true u : Vertex 5))
      else 0) = update (upLimB b (lowVal P b) 0) (lagW3 q) 0 := by
    funext u
    by_cases huq : u = lagW3 q
    · subst huq; simp
    · rw [ite_eq_right huq, update_of_ne huq]; rfl
  have hprod : (∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase j,
      (eval₂ (RingHom.id K) (fun u ↦ if hu : u = top4V then 0 else b ⟨Fin.insertNth m false u, wt_ins_false_lt4_s4 m u hu⟩)
        (pderiv top4V P)) ^ 2) =
      ∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase j, (eval (lower4 b m) (pderiv top4V P)) ^ 2 :=
    Finset.prod_congr rfl fun m _ ↦ by rw [hlowX_eq m]; rfl
  rw [hup_eq, hprod] at hcl_b
  change eval b clW = _ at hcl_b
  rw [hcl_b] at he
  exact (mul_eq_zero.mp he).resolve_left (Finset.prod_ne_zero_iff.mpr fun m hm ↦
    pow_ne_zero 2 (hb_reg m (Finset.mem_erase.mp hm).1))

/-! ### 5. 3-Slot Möbius Sweep (`step1_indep_lagW3_of_s4`) & Step 3 Wronskian Factorization -/

/-- **Step 3 Structural Factorization:** whenever `X bot4V ∣ topAt c₀ P` (i.e. `eval w (topAt c₀ P) = 0`
for all `w` with `w bot4V = 0`), the bottom Möbius discriminant factors EXACTLY as:
`mobiusDisc P bot4V = pderiv bot4V (topAt c₀ P) * killVarBT bot4V (pderiv top4V P)`.
Hence `W_{bot4V}|_{singV 0 = 0} = 0` iff EITHER `X (singV 0) ∣ pderiv bot4V (topAt c₀ P)`
(so `X bot4V * X (singV 0) ∣ topAt c₀ P`) OR `(killVarBT bot4V A)|_{singV 0 = 0} = 0`
(so `P` vanishes on the codimension-2 subspace `{bot4V = 0, singV 0 = 0}`)! -/
theorem mobiusDisc_bot4V_factor_of_div_bot4V [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {c₀ : K}
    (hbot : ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0) :
    mobiusDisc P bot4V = pderiv bot4V (topAt c₀ P) * killVarBT bot4V (pderiv top4V P) := by
  have htop_ma : IsMultiAffine (topAt c₀ P) := fun v ↦ by
    unfold topAt
    exact (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v P).trans (hMA v))
      ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v P).trans (hMA v))))
  have hkill0 : killVarBT bot4V (topAt c₀ P) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun w _ ↦ ?_
    rw [eval_killVarBT]; exact hbot _ (update_self _ _ _)
  have htop_fac : topAt c₀ P = X bot4V * pderiv bot4V (topAt c₀ P) := by
    have hdec := eq_killVarBT_add_X_mul_pderiv (htop_ma bot4V)
    rwa [hkill0, zero_add] at hdec
  have hB_eq : killVarBT top4V P = X bot4V * pderiv bot4V (topAt c₀ P) - C c₀ * pderiv top4V P := by
    conv_lhs at htop_fac => unfold topAt
    linear_combination htop_fac
  have hpdH_zero : pderiv bot4V (pderiv bot4V (topAt c₀ P)) = 0 := by
    have hdeg0 : (pderiv bot4V (topAt c₀ P)).degreeOf bot4V = 0 := degreeOf_pderiv_self_eq_zero_bt (htop_ma bot4V)
    ext d; rw [coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases h0 : (pderiv bot4V (topAt c₀ P)).coeff (d + Finsupp.single bot4V 1) = 0
    · simp [h0]
    · exfalso
      have hle := monomial_le_degreeOf bot4V (mem_support_iff.mpr h0)
      rw [hdeg0, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  have hpdB : pderiv bot4V (killVarBT top4V P) =
      pderiv bot4V (topAt c₀ P) - C c₀ * pderiv bot4V (pderiv top4V P) := by
    rw [hB_eq, map_sub, Derivation.leibniz, Derivation.leibniz, pderiv_X_self, pderiv_C,
      hpdH_zero]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hA_dec := eq_killVarBT_add_X_mul_pderiv ((pderiv_degreeOf_le_bt top4V bot4V P).trans (hMA bot4V))
  unfold mobiusDisc
  rw [hpdB, hB_eq]
  linear_combination pderiv bot4V (topAt c₀ P) * hA_dec

/-- Corollary of `mobiusDisc_bot4V_factor_of_div_bot4V`: under `X bot4V ∣ topAt c₀ P`,
`W_{bot4V}|_{singV 0 = 0} = 0` forces EITHER `X bot4V * X (singV 0) ∣ topAt c₀ P` OR
`∀ w, w bot4V = 0 → w (singV 0) = 0 → eval w P = 0`! -/
theorem bot4V_Wbot_sing0_dichotomy [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {c₀ : K}
    (hbot : ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0)
    (hWbot0 : ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P bot4V) = 0) :
    (∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (topAt c₀ P) = 0) ∨
    (∀ w : Vertex 4 → K, w bot4V = 0 → w (singV 0) = 0 → eval w P = 0) := by
  have hfac := mobiusDisc_bot4V_factor_of_div_bot4V hMA hbot
  have hprod0 : killVarBT (singV 0) (pderiv bot4V (topAt c₀ P)) *
      killVarBT (singV 0) (killVarBT bot4V (pderiv top4V P)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun w _ ↦ ?_
    rw [map_mul, eval_killVarBT, eval_killVarBT, ← map_mul, ← hfac]
    exact hWbot0 _ (update_self _ _ _)
  rcases mul_eq_zero.mp hprod0 with hH0 | hA0
  · left
    have htop_ma : IsMultiAffine (topAt c₀ P) := fun v ↦ by
      unfold topAt
      exact (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v P).trans (hMA v))
        ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v P).trans (hMA v))))
    have hkill0 : killVarBT bot4V (topAt c₀ P) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun w _ ↦ ?_
      rw [eval_killVarBT]; exact hbot _ (update_self _ _ _)
    have htop_fac : topAt c₀ P = X bot4V * pderiv bot4V (topAt c₀ P) := by
      have hdec := eq_killVarBT_add_X_mul_pderiv (htop_ma bot4V)
      rwa [hkill0, zero_add] at hdec
    intro w hws
    rw [htop_fac, map_mul]
    have h1 := congrArg (MvPolynomial.eval w) hH0
    have hupd : update w (singV 0) 0 = w := by rw [← hws, update_eq_self]
    rw [map_zero, eval_killVarBT, hupd] at h1
    rw [h1, mul_zero]
  · right
    intro w hwb hws
    have h1 := congrArg (MvPolynomial.eval w) hA0
    have hupd1 : update w (singV 0) 0 = w := by rw [← hws, update_eq_self]
    have hupd2 : update w bot4V 0 = w := by rw [← hwb, update_eq_self]
    rw [map_zero, eval_killVarBT, eval_killVarBT, hupd1, hupd2] at h1
    have h2 := hbot w hwb
    unfold topAt at h2
    simp only [map_add, map_mul, eval_C, h1, mul_zero, add_zero] at h2
    have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
    rw [hdec, map_add, map_mul, h1, h2, mul_zero, add_zero]

end Step3S4

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
