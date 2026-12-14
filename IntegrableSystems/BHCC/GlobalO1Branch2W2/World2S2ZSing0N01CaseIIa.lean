module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0N01CaseIIBase

/-!
# Sing {0} Theorem N01 — Case (ii-a): Nonzero Rank of `Λ*` (`Λ*_b ≠ 0` or `det2_D ≠ 0`)

This module formalizes the two rank-`> 0` subcases of Case (ii) (`F_b = 0`) in Theorem N01:
1. **Section 1 (`Lam9AndDet2`):** 9-variable projection `(R9, S9)` of `Λ*` (dropping the 5 killed
   slots `{3, 4, 5, 8, 9}`), preserving `deg_{s₁} ≤ 1`, layered value `x 3`, and diagonal identity
   `Λ*|_{s₁ = s₀} = l₁`, together with the `2×2` Jacobian determinant `det2_D`.
2. **Section 2 (`ParamV14AndZPP`):** The 14-variable parameterization `paramV14` (whose kernel
   equals `ker(Ψ₁|Z₁₂)`) and the **unified 25-dimensional chart `Z''_full` (`Fin 25`)** that works
   simultaneously for both Subcases A & B with zero scalar specialization inside `Z''_full`,
   contains `baseInit x` (giving `A₁₅(Ψ₁|Z''_full) = B₁₅(Ψ₁|Z''_full) = 0`), and specializes
   at `σ = y₀` literally to `Z₁₂` (giving `ker(Ψ₁|Z''_full) ≤ ker(Ψ₁|Z₁₂) = ker(paramV14)`).
3. **Section 3 (`SubcaseA`):** Unconditional exclusion of `Λ*_b ≠ 0` via generic scalar `σ₀ : K`
   (`paramV13A`), Astra's algebraic-preimage repair (`univariate_sub_mul_ne_zero_of_algIndep`),
   coordinate intersection `F3` (`algebraic_coordinate_intersection`), and `(F1)` at slot 5 (`y₃₄`).
4. **Section 4 (`SubcaseB`):** Unconditional exclusion of `Λ*_b = 0 ∧ det2_D ≠ 0` via 8-variable
   `(R8, S8)`, `paramV13B`, `isAlgebraic_of_algIndep_fin` on the `8×8` Jacobian, `F3`, and `(F1)`.
5. **Section 5 (`Rank0Summary`):** Combined wrapper `caseII_rank0_reduction` exporting `(RF3, SF3)`
   and `(R9, S9)` with `fracDeriv 0 lam9 = 0`, `det2_D = 0`, `deg_{s₁} ≤ 1`, and diagonal `l₁`.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01

open MvPolynomial Matrix Function
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap

variable {K : Type*} [Field K]

/-! ## Section 0: Small Linear-Algebra Helpers for Block-Lower-Triangular Determinants -/

section DetHelpers

/-- If the first `n` rows of an `(n + 2) × (n + 2)` matrix are `[I_n | 0]`, then its determinant
equals the determinant of the lower-right `2 × 2` block. -/
theorem det_id_block2 {E : Type*} [CommRing E] : ∀ {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) E),
    (∀ (i : Fin n) (j : Fin (n + 2)),
      M ⟨i.1, by omega⟩ j = if j.1 = i.1 then 1 else 0) →
    M.det =
      M ⟨n, by omega⟩ ⟨n, by omega⟩ * M ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ -
      M ⟨n, by omega⟩ ⟨n + 1, by omega⟩ * M ⟨n + 1, by omega⟩ ⟨n, by omega⟩
  | 0, M, _ => by
      rw [Matrix.det_fin_two]; rfl
  | n + 1, M, hI => by
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single (0 : Fin (n + 3))]
      · simp only [Fin.val_zero, pow_zero, one_mul]
        have h00 : M 0 0 = 1 := by
          have := hI ⟨0, by omega⟩ 0; simpa using this
        rw [h00, one_mul]
        have hsub := det_id_block2 (n := n) (M.submatrix Fin.succ Fin.succ) fun i j ↦ by
          simp only [Matrix.submatrix_apply]
          have := hI ⟨i.1 + 1, by omega⟩ j.succ
          simpa [Fin.val_succ] using this
        simpa [Matrix.submatrix_apply, Fin.succ] using hsub
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        have h0j : M 0 j = 0 := by
          have := hI ⟨0, by omega⟩ j; simpa [hj0] using this
        simp [h0j]
      · intro h; exact (h (Finset.mem_univ 0)).elim

/-- If the last column of an `(n + 1) × (n + 1)` matrix vanishes outside the bottom-right corner,
then its determinant factors through the leading `n × n` principal minor. -/
theorem det_last_col_single {E : Type*} [CommRing E] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (hcol : ∀ i : Fin n, M i.castSucc (Fin.last n) = 0) :
    M.det = M (Fin.last n) (Fin.last n) * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column M (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · have hsign : ((-1 : E) ^ ((Fin.last n : Fin (n + 1)).1 + (Fin.last n : Fin (n + 1)).1)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsign, one_mul]
    congr 1
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
      simp [Matrix.submatrix_apply, Fin.succAbove_last])
  · intro i _ hi
    have hlt : i.1 < n := by
      have := i.isLt
      have hne : i.1 ≠ n := fun h ↦ hi (Fin.ext h)
      omega
    have hi_eq : i = (⟨i.1, hlt⟩ : Fin n).castSucc := by ext; rfl
    rw [hi_eq, hcol ⟨i.1, hlt⟩, mul_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every nonzero multivariate polynomial over an infinite field has an evaluation point where it
is nonzero. -/
theorem exists_eval_ne_zero_of_ne_zero [Infinite K] {n : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P ≠ 0) : ∃ p : Fin n → K, MvPolynomial.eval p P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (MvPolynomial.funext h)

/-- An injective `AlgHom` transfers `degreeOf` for a single matched variable. -/
theorem degreeOf_rename_of_injective {k n : ℕ} {f : Fin k → Fin n} (hf : Function.Injective f)
    (i : Fin k) (P : MvPolynomial (Fin k) K) :
    (rename f P).degreeOf (f i) = P.degreeOf i := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup, support_rename_of_injective hf, Finset.sup_image]
  refine Finset.sup_congr rfl fun d _ ↦ ?_
  change (Finsupp.mapDomain f d) (f i) = d i
  exact Finsupp.mapDomain_apply_of_injective hf d i

/-- Lifting an injective `f : Fin k → Fin n` to `FractionRing` preserves nonzero `fracDeriv` at
matched slots. -/
theorem fracDeriv_rename_frac_eq {k n : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    (R S : MvPolynomial (Fin k) K) (hS : S ≠ 0) (i : Fin k) :
    let emb : FractionRing (MvPolynomial (Fin k) K) →ₐ[K] FractionRing (MvPolynomial (Fin n) K) :=
      liftAlgHomOfAlgIndep (fun j ↦ Xfrac (K := K) (f j)) (fun F hF ↦ by
        rw [← algebraMap_rename_eq_aeval] at hF
        exact rename_injective f hf (by
          rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm)))
    fracDeriv (f i)
      (algebraMap (MvPolynomial (Fin n) K) _ (rename f R) /
       algebraMap (MvPolynomial (Fin n) K) _ (rename f S)) =
      emb (fracDeriv i
        (algebraMap (MvPolynomial (Fin k) K) _ R /
         algebraMap (MvPolynomial (Fin k) K) _ S)) := by
  intro emb
  have hmem : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (rename f R) /
      algebraMap (MvPolynomial (Fin n) K) _ (rename f S) =
      emb (algebraMap (MvPolynomial (Fin k) K) _ R / algebraMap (MvPolynomial (Fin k) K) _ S) := by
    rw [map_div₀, liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap,
      ← algebraMap_rename_eq_aeval, ← algebraMap_rename_eq_aeval]
  rw [hmem]
  have hu_indep : ∀ F : MvPolynomial (Fin k) K, aeval (fun j ↦ Xfrac (K := K) (f j)) F = 0 → F = 0 := fun F hF ↦ by
    rw [← algebraMap_rename_eq_aeval] at hF
    exact rename_injective f hf (by
      rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm))
  have _ := hS
  exact fracDeriv_lift_eq_of_exclusive (fun j ↦ Xfrac (K := K) (f j)) hu_indep i (f i)
    rfl
    (fun j hj ↦ by
      simp only [Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (hf.ne hj), map_zero])
    (algebraMap (MvPolynomial (Fin k) K) _ R / algebraMap (MvPolynomial (Fin k) K) _ S)

end DetHelpers

/-! ## Section 1: 9-Variable Projection `(R9, S9)` of `Λ*` and `det2_D` -/

section Lam9AndDet2

/-- The 9 surviving slots of `Λ*` inside `Fin 14`:
`0=b, 1=s0, 2=s1, 3=w13, 4=w12, 5=w01, 6=l1, 7=l2, 8=l3`. -/
def surv9Idx : Fin 9 → Fin 14 := ![0, 1, 2, 6, 7, 10, 11, 12, 13]

theorem surv9Idx_injective : Function.Injective surv9Idx := by decide

/-- Partial inverse of `surv9Idx : Fin 9 → Fin 14`. -/
def invSurv9 (j : Fin 14) : Option (Fin 9) :=
  match j.1 with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 6 => some 3
  | 7 => some 4
  | 10 => some 5
  | 11 => some 6
  | 12 => some 7
  | 13 => some 8
  | _ => none

theorem invSurv9_spec : ∀ j : Fin 14,
    (j ∈ keep9Set ∧ ∃ i : Fin 9, invSurv9 j = some i ∧ surv9Idx i = j) ∨
    (j ∉ keep9Set ∧ invSurv9 j = none) := by decide

/-- Layered 9-tuple corresponding to `x : Fin 4 → K`. -/
def lam9Pt (x : Fin 4 → K) : Fin 9 → K :=
  ![x 0, x 1, x 1, x 2, x 2, x 2, x 3, x 3, x 3]

omit [Field K] in
theorem lam9Pt_eq_comp (x : Fin 4 → K) : layered14 x ∘ surv9Idx = lam9Pt x := by
  funext i; fin_cases i <;> rfl

/-- Evaluate a 9-variable rational function `R9 / S9` at `v : Fin 9 → E`. -/
def evalLam9 {E : Type*} [Field E] [Algebra K E]
    (R9 S9 : MvPolynomial (Fin 9) K) (v : Fin 9 → E) : E :=
  aeval v R9 / aeval v S9

/-- The 9-variable rational function `R9 / S9` in `FractionRing (MvPolynomial (Fin 9) K)`. -/
def lam9Frac (R9 S9 : MvPolynomial (Fin 9) K) : FractionRing (MvPolynomial (Fin 9) K) :=
  algebraMap (MvPolynomial (Fin 9) K) _ R9 / algebraMap (MvPolynomial (Fin 9) K) _ S9

/-- Embedding of the 3 arguments `(s0, w01, l1)` of `F3` into `Fin 9`. -/
def f3In9 : Fin 3 → Fin 9 := ![1, 5, 6]

theorem f3In9_injective : Function.Injective f3In9 := by decide

/-- `F3(s0, w01, l1)` inside `FractionRing (MvPolynomial (Fin 9) K)`. -/
def f3_9Frac (RF3 SF3 : MvPolynomial (Fin 3) K) : FractionRing (MvPolynomial (Fin 9) K) :=
  algebraMap (MvPolynomial (Fin 9) K) _ (rename f3In9 RF3) /
  algebraMap (MvPolynomial (Fin 9) K) _ (rename f3In9 SF3)

/-- The `2 × 2` Jacobian determinant `∂(Λ*, F3)/∂(s0, l1)` inside `K(9)` (without dividing by `F3_{l0}`):
- `det2_D ≠ 0` drives Subcase B (`Λ*_b = 0`),
- `det2_D = 0` IS the exact algebraic PDE `(3.3)` driving Case (ii-b)! -/
def det2_D (R9 S9 : MvPolynomial (Fin 9) K) (RF3 SF3 : MvPolynomial (Fin 3) K) :
    FractionRing (MvPolynomial (Fin 9) K) :=
  fracDeriv 1 (lam9Frac R9 S9) * fracDeriv 6 (f3_9Frac RF3 SF3) -
  fracDeriv 6 (lam9Frac R9 S9) * fracDeriv 1 (f3_9Frac RF3 SF3)

/-- Project `lamStarNum14 / lamStarDen14` to 9 variables `(R9, S9)`, keeping:
1. `eval (lam9Pt x) S9 ≠ 0` and `eval (lam9Pt x) R9 / eval (lam9Pt x) S9 = x 3`,
2. `R9.degreeOf 2 ≤ 1 ∧ S9.degreeOf 2 ≤ 1`,
3. diagonal identity `rename (update id 2 1) R9 = X 6 * rename (update id 2 1) S9`,
4. on `Z₁₂`, `z12Coord (f0Private q.succ) = evalLam9 R9 S9 (fun i ↦ Xfrac (z12Low14 m (surv9Idx i)))`! -/
theorem exists_lam9_of_caseII [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hvan : deltaMap 0 N = 0 ∧ deltaMap 0 D = 0)
    {RF SF : MvPolynomial (Fin 4) K}
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3_ne : SF3 ≠ 0)
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hcross3 : RF * rename Fin.succ SF3 = rename Fin.succ RF3 * SF)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0) :
    ∃ R9 S9 : MvPolynomial (Fin 9) K,
      eval (lam9Pt x) S9 ≠ 0 ∧
      eval (lam9Pt x) R9 / eval (lam9Pt x) S9 = x 3 ∧
      R9.degreeOf 2 ≤ 1 ∧ S9.degreeOf 2 ≤ 1 ∧
      rename (update (id : Fin 9 → Fin 9) 2 1) R9 =
        X 6 * rename (update (id : Fin 9 → Fin 9) 2 1) S9 ∧
      lamStarNum14 Q RF3 SF3 * rename surv9Idx S9 =
        rename surv9Idx R9 * lamStarDen14 Q RF3 SF3 ∧
      (∀ q : Fin 3,
        let m := (0 : Fin 5).succAbove q.succ
        z12Coord Q RF3 SF3 (f0Private q.succ) =
          evalLam9 R9 S9 (fun i : Fin 9 ↦ Xfrac (K := K) (z12Low14 m (surv9Idx i)))) ∧
      aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01A15 Q) = 0 ∧
      aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01B15 Q) = 0 ∧
      (∀ q : Fin 4,
        upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨q.1 + 11, by omega⟩ =
          z12LagDef RF3 SF3 q) ∧
      fracDeriv 11 (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11) ≠ 0 ∧
      (∀ q : Fin 4,
        let uq : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) :=
          update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))
            11 (z12LagDef RF3 SF3 q)
        aeval uq (revRootDen Q 11) ≠ 0) := by
  obtain ⟨hSF23, hden23, hpsi0_lag, hlam_eq, hA1, hB1, hdz0⟩ :=
    caseII_Z12_core hMA hI hFull hΔ hα hA hg0 hfacA hfacB hvan hcross hSF_eval hSF3_eval hcross3
  have hF4_eval := eval_F4_layered hMA hΔ hα hA hcross hSF_eval
  have hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x := by
    have he := congrArg (MvPolynomial.eval x) hcross3
    have hx_comp : x ∘ Fin.succ = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    simp only [map_mul, eval_rename, hx_comp] at he
    rw [← hF4_eval, div_eq_div_iff hSF3_eval hSF_eval]; linear_combination -he
  obtain ⟨hden_eval, hlam_eval⟩ := eval_lamStar_layered hMA hΔ hα hA hg0 hSF3_eval hF3_eval
  have hden14 : lamStarDen14 Q RF3 SF3 ≠ 0 := fun h0 ↦ hden_eval (by rw [h0, map_zero])
  have hkill5 := caseII_lamStar_five_kills hMA hI hFull hSF3_ne hFl3 hSF23 hpsi0_lag hlam_eq
    hA1 hB1 hdz0 hden14
  have hdiag14 := caseII_lamStar_diag_eq_l1 hMA hΔ hα hA hg0 hcross hSF_eval hSF3_ne hSF3_eval
    hcross3 hkill5
  let R9 := projectPoly surv9Idx invSurv9 (layered14 x) (lamStarNum14 Q RF3 SF3)
  let S9 := projectPoly surv9Idx invSurv9 (layered14 x) (lamStarDen14 Q RF3 SF3)
  have hR9_ren : rename surv9Idx R9 = evalKeep keep9Set (layered14 x) (lamStarNum14 Q RF3 SF3) :=
    rename_projectPoly_eq_evalKeep keep9Set surv9Idx invSurv9 invSurv9_spec _ _
  have hS9_ren : rename surv9Idx S9 = evalKeep keep9Set (layered14 x) (lamStarDen14 Q RF3 SF3) :=
    rename_projectPoly_eq_evalKeep keep9Set surv9Idx invSurv9 invSurv9_spec _ _
  have hcross9 : lamStarNum14 Q RF3 SF3 * rename surv9Idx S9 =
      rename surv9Idx R9 * lamStarDen14 Q RF3 SF3 := by
    rw [hR9_ren, hS9_ren]
    refine evalKeep_cross_eq keep9Set (layered14 x) _ _ hden14 fun j hj ↦ ?_
    have hcases : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 9 := by
      revert j hj; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact hkill5.2.1
    · exact hkill5.2.2.1
    · exact hkill5.1
    · exact hkill5.2.2.2.2
    · exact hkill5.2.2.2.1
  have hS9_eval : eval (lam9Pt x) S9 ≠ 0 := by
    rw [← lam9Pt_eq_comp, ← eval_rename, hS9_ren, eval_evalKeep_self]; exact hden_eval
  have hR9_eval : eval (lam9Pt x) R9 / eval (lam9Pt x) S9 = x 3 := by
    rw [← lam9Pt_eq_comp, ← eval_rename, ← eval_rename, hR9_ren, hS9_ren,
      eval_evalKeep_self, eval_evalKeep_self]
    exact hlam_eval
  have hdeg2 : R9.degreeOf 2 ≤ 1 ∧ S9.degreeOf 2 ≤ 1 := by
    obtain ⟨hdR, hdS⟩ := lamStar_deg_s1_le_one hMA RF3 SF3
    have hs2 : surv9Idx 2 = 2 := rfl
    refine ⟨?_, ?_⟩
    · rw [← degreeOf_rename_of_injective surv9Idx_injective 2 R9, hs2, hR9_ren]
      exact (evalKeep_degreeOf_le keep9Set (layered14 x) _ 2).trans hdR
    · rw [← degreeOf_rename_of_injective surv9Idx_injective 2 S9, hs2, hS9_ren]
      exact (evalKeep_degreeOf_le keep9Set (layered14 x) _ 2).trans hdS
  have hdiag9 : rename (update (id : Fin 9 → Fin 9) 2 1) R9 =
      X 6 * rename (update (id : Fin 9 → Fin 9) 2 1) S9 := by
    have hcomp : update (id : Fin 14 → Fin 14) 2 1 ∘ surv9Idx =
        surv9Idx ∘ update (id : Fin 9 → Fin 9) 2 1 := by funext i; fin_cases i <;> decide
    have h1 := congrArg (rename (update (id : Fin 14 → Fin 14) 2 1)) hcross9
    rw [map_mul, map_mul, hdiag14, rename_rename, rename_rename, hcomp, ← rename_rename,
      ← rename_rename] at h1
    have hden_diag_ne : rename (update (id : Fin 14 → Fin 14) 2 1) (lamStarDen14 Q RF3 SF3) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (layered14 x)) h0
      rw [eval_rename, map_zero, show layered14 x ∘ update (id : Fin 14 → Fin 14) 2 1 = layered14 x by
        funext i; fin_cases i <;> rfl] at hev
      exact hden_eval hev
    have hmul : rename surv9Idx (rename (update (id : Fin 9 → Fin 9) 2 1) R9) =
        rename surv9Idx (X 6 * rename (update (id : Fin 9 → Fin 9) 2 1) S9) := by
      rw [map_mul, rename_X, show surv9Idx 6 = 11 by rfl]
      exact mul_right_cancel₀ hden_diag_ne (by linear_combination -h1)
    exact rename_injective surv9Idx surv9Idx_injective hmul
  have hlam9_z12 : ∀ q : Fin 3,
      let m := (0 : Fin 5).succAbove q.succ
      z12Coord Q RF3 SF3 (f0Private q.succ) =
        evalLam9 R9 S9 (fun i : Fin 9 ↦ Xfrac (K := K) (z12Low14 m (surv9Idx i))) := by
    intro q m
    rw [hlam_eq q, evalLam9, ← algebraMap_rename_eq_aeval, ← algebraMap_rename_eq_aeval]
    have hS9_ne : S9 ≠ 0 := fun h0 ↦ hS9_eval (by rw [h0, map_zero])
    have hinj9 : Function.Injective (z12Low14 m ∘ surv9Idx) :=
      (z12Low14_inj q).comp surv9Idx_injective
    have hm1 : algebraMap (MvPolynomial (Fin 23) K) (FractionRing (MvPolynomial (Fin 23) K))
        (rename (z12Low14 m) (lamStarDen14 Q RF3 SF3)) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
        fun hz ↦ hden14 (rename_injective _ (z12Low14_inj q) (by rw [map_zero]; exact hz)))
    have hm2 : algebraMap (MvPolynomial (Fin 23) K) (FractionRing (MvPolynomial (Fin 23) K))
        (rename (z12Low14 m ∘ surv9Idx) S9) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
        fun hz ↦ hS9_ne (rename_injective _ hinj9 (by rw [map_zero]; exact hz)))
    change algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarNum14 Q RF3 SF3)) /
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarDen14 Q RF3 SF3)) =
      algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m ∘ surv9Idx) R9) /
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m ∘ surv9Idx) S9)
    rw [div_eq_div_iff hm1 hm2, ← map_mul, ← map_mul]
    have hren := congrArg (rename (z12Low14 m)) hcross9
    exact congrArg (algebraMap (MvPolynomial (Fin 23) K) (FractionRing (MvPolynomial (Fin 23) K)))
      (by simpa only [map_mul, rename_rename] using hren)
  exact ⟨R9, S9, hS9_eval, hR9_eval, hdeg2.1, hdeg2.2, hdiag9, hcross9, hlam9_z12, hA1, hB1,
    hpsi0_lag, hdz0, hden23⟩

end Lam9AndDet2

/-! ## Section 2: `paramV14` (`Fin 14`) and Unified `Z''_full` (`Fin 25`) -/

section ParamV14AndZPP

/-- The 9 arguments of `lam9` inside `Fin 14` (`paramV14`) for `m = 2, 3, 4` (`q = 0, 1, 2`):
`0..7 = 8 free direct, 8 = z0, 9 = β, 10 = σ, 11..13 = ℓ₂, ℓ₃, ℓ₄`. -/
def lam9V14Args : Fin 3 → Fin 9 → Fin 14
  | 0 => ![9, 10, 0, 4, 3, 1, 11, 5, 6]
  | 1 => ![9, 10, 0, 4, 2, 1, 12, 5, 7]
  | 2 => ![9, 10, 0, 3, 2, 1, 13, 6, 7]

theorem lam9V14Args_injective : ∀ q : Fin 3, Function.Injective (lam9V14Args q) := by decide

/-- The 15 coordinates of `paramV14 : K[15] →ₐ[K] K(14)`. -/
def paramV14Coord (R9 S9 : MvPolynomial (Fin 9) K) (RF3 SF3 : MvPolynomial (Fin 3) K)
    (r : Fin 15) : FractionRing (MvPolynomial (Fin 14) K) :=
  match r.1 with
  | 0 => Xfrac 0
  | 1 => Xfrac 1
  | 2 => Xfrac 2
  | 3 => Xfrac 3
  | 4 => Xfrac 4
  | 5 => evalLam9 R9 S9 (fun i ↦ Xfrac (lam9V14Args 0 i))
  | 6 => evalLam9 R9 S9 (fun i ↦ Xfrac (lam9V14Args 1 i))
  | 7 => evalLam9 R9 S9 (fun i ↦ Xfrac (lam9V14Args 2 i))
  | 8 => Xfrac 5
  | 9 => Xfrac 6
  | 10 => Xfrac 7
  | 11 => Xfrac 8
  | 12 => evalF3 RF3 SF3 (Xfrac 10) (Xfrac 1) (Xfrac 11)
  | 13 => evalF3 RF3 SF3 (Xfrac 10) (Xfrac 1) (Xfrac 12)
  | _ => evalF3 RF3 SF3 (Xfrac 10) (Xfrac 1) (Xfrac 13)

def paramV14 (R9 S9 : MvPolynomial (Fin 9) K) (RF3 SF3 : MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 15) K →ₐ[K] FractionRing (MvPolynomial (Fin 14) K) :=
  aeval (paramV14Coord R9 S9 RF3 SF3)

/-- Exact matching of `paramV14` with `Ψ₁|Z₁₂` via an injective lift `K(14) →ₐ[K] K(23)`. -/
theorem ker_paramV14_eq_psi1_Z12 [CharZero K]
    {Q : MvPolynomial (Vertex 4) K}
    {RF3 SF3 : MvPolynomial (Fin 3) K} {R9 S9 : MvPolynomial (Fin 9) K}
    (hlam9_z12 : ∀ q : Fin 3,
      let m := (0 : Fin 5).succAbove q.succ
      z12Coord Q RF3 SF3 (f0Private q.succ) =
        evalLam9 R9 S9 (fun i : Fin 9 ↦ Xfrac (K := K) (z12Low14 m (surv9Idx i))))
    (hpsi0_lag : ∀ q : Fin 4,
      upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨q.1 + 11, by omega⟩ =
        z12LagDef RF3 SF3 q)
    (hA1 : aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01A15 Q) = 0)
    (hB1 : aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01B15 Q) = 0)
    (hdz0 : fracDeriv 11 (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11) ≠ 0) :
    RingHom.ker (paramV14 R9 S9 RF3 SF3).toRingHom =
      RingHom.ker (aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1)).toRingHom ∧
    paramV14 R9 S9 RF3 SF3 (n01A15 Q) = 0 ∧
    paramV14 R9 S9 RF3 SF3 (n01B15 Q) = 0 := by
  let yZ12 := z12Coord Q RF3 SF3
  let psi1 := upperFaceCoord (K := K) Q yZ12 1
  let z0 := psi1 11
  let colMap : Fin 14 → Fin 23 := ![13, 1, 17, 18, 19, 8, 9, 10, 11, 12, 0, 5, 6, 7]
  have hcolMap_inj : Function.Injective colMap := by decide
  let u14 : Fin 14 → FractionRing (MvPolynomial (Fin 23) K) := fun j ↦
    if j = 8 then z0 else Xfrac (K := K) (colMap j)
  -- Reorder so `j = 8` is last (`perm : Fin 14 ≃ Fin 14`): strictly lower-triangular `14×14`!
  let perm : Fin 14 → Fin 14 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 8]
  have hperm_inj : Function.Injective perm := by decide
  have hu14_indep : ∀ F : MvPolynomial (Fin 14) K, aeval u14 F = 0 → F = 0 := by
    intro F hF
    let J : Matrix (Fin 14) (Fin 14) (FractionRing (MvPolynomial (Fin 23) K)) :=
      Matrix.of fun i j ↦ fracDeriv (colMap (perm j)) (u14 (perm i))
    have htri : J.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      have hi13 : i.1 < 13 := by have := j.isLt; omega
      have hne8 : perm i ≠ 8 := by fin_cases i <;> first | decide | (simp at hi13)
      simp only [J, Matrix.of_apply, u14, hne8, ↓reduceIte, Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (hcolMap_inj.ne (hperm_inj.ne (ne_of_lt hlt))), map_zero]
    have hdet : J.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular J htri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hi13 : i.1 < 13
      · have hne8 : perm i ≠ 8 := by fin_cases i <;> first | decide | (simp at hi13)
        simp [J, u14, hne8, Xfrac, fracDeriv_algebraMap, pderiv_X]
      · have hi : i = 13 := by ext; omega
        subst hi
        simpa [J, u14, perm, colMap] using hdz0
    have hF' : aeval (u14 ∘ perm) (rename (Equiv.ofBijective perm
        ((Finite.injective_iff_bijective).mp hperm_inj)).symm F) = 0 := by
      rw [aeval_rename]
      have hcomp : (u14 ∘ perm) ∘ (Equiv.ofBijective perm
          ((Finite.injective_iff_bijective).mp hperm_inj)).symm = u14 := by
        funext i
        exact congrArg u14 ((Equiv.ofBijective perm
          ((Finite.injective_iff_bijective).mp hperm_inj)).apply_symm_apply i)
      rw [hcomp]; exact hF
    have h0 := algIndep_of_jacobian_det_ne_zero (u14 ∘ perm) (colMap ∘ perm) hdet _ hF'
    exact rename_injective _ (Equiv.ofBijective perm
      ((Finite.injective_iff_bijective).mp hperm_inj)).symm.injective (h0.trans (map_zero _).symm)
  let emb14 := liftAlgHomOfAlgIndep u14 hu14_indep
  have hX14 (j : Fin 14) : emb14 (Xfrac (K := K) j) = u14 j := by
    rw [Xfrac, liftAlgHomOfAlgIndep_algebraMap, aeval_X]
  have hcomp_eq : emb14.comp (paramV14 R9 S9 RF3 SF3) = aeval psi1 := by
    apply MvPolynomial.algHom_ext; intro r
    simp only [AlgHom.comp_apply, paramV14, aeval_X]
    have hlam_match (q : Fin 3) :
        emb14 (evalLam9 R9 S9 (fun i ↦ Xfrac (K := K) (lam9V14Args q i))) =
          evalLam9 R9 S9 (fun i ↦ Xfrac (K := K) (z12Low14 ((0 : Fin 5).succAbove q.succ) (surv9Idx i))) := by
      have ha (P : MvPolynomial (Fin 9) K) :
          emb14 (aeval (fun i : Fin 9 ↦ Xfrac (K := K) (lam9V14Args q i)) P) =
            aeval (fun i : Fin 9 ↦ Xfrac (K := K) (z12Low14 ((0 : Fin 5).succAbove q.succ) (surv9Idx i))) P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        congr 2; funext i; simp only [hX14]
        have hne8 : lam9V14Args q i ≠ 8 := by fin_cases q <;> fin_cases i <;> decide
        have hcol : colMap (lam9V14Args q i) = z12Low14 ((0 : Fin 5).succAbove q.succ) (surv9Idx i) := by
          fin_cases q <;> fin_cases i <;> decide
        simp [u14, hne8, hcol]
      rw [evalLam9, map_div₀, ha R9, ha S9, evalLam9]
    have hF3_match (q : Fin 3) :
        emb14 (evalF3 RF3 SF3 (Xfrac (K := K) (10 : Fin 14)) (Xfrac (K := K) (1 : Fin 14))
          (Xfrac (K := K) (⟨q.1 + 11, by omega⟩ : Fin 14))) =
          psi1 ⟨q.1 + 12, by omega⟩ := by
      have ha (P : MvPolynomial (Fin 3) K) :
          emb14 (aeval ![Xfrac (K := K) (10 : Fin 14), Xfrac (K := K) (1 : Fin 14),
            Xfrac (K := K) (⟨q.1 + 11, by omega⟩ : Fin 14)] P) =
            aeval ![Xfrac (K := K) (0 : Fin 23), Xfrac (K := K) (1 : Fin 23),
              Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 23)] P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        congr 2; funext i; fin_cases q <;> fin_cases i <;> simp [hX14, u14, colMap]
      have h0 := hpsi0_lag q.succ
      have hm1 : (1 : Fin 5).succAbove q.succ = (0 : Fin 5).succAbove q.succ := by fin_cases q <;> decide
      have hpsi1_eq : psi1 ⟨q.1 + 12, by omega⟩ = upperFaceCoord (K := K) Q yZ12 0 ⟨q.1 + 12, by omega⟩ := by
        simp only [psi1, upperFaceCoord, show ¬ (q.1 + 12 < 11) by omega, ↓reduceDIte]
        have hidx : (⟨q.1 + 12 - 11, by omega⟩ : Fin 4) = q.succ := by ext; simp
        rw [hidx, hm1]
      rw [hpsi1_eq, show (⟨q.1 + 12, by omega⟩ : Fin 15) = ⟨q.succ.1 + 11, by omega⟩ by ext; simp, h0]
      simp only [z12LagDef, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
      rw [evalF3, map_div₀, ha RF3, ha SF3, evalF3]
    have hdir (r : Fin 11) (j : Fin 14) (hj : j ≠ 8) (hc : (f0PartIdx (upper26Direct 1 r)).1 < 22)
        (hcol : colMap j = z12FreeIdx (upper26Direct 1 r)) :
        emb14 (Xfrac (K := K) j) = psi1 ⟨r.1, by omega⟩ := by
      simp only [hX14, u14, hj, ↓reduceIte, hcol, psi1, upperFaceCoord, r.isLt, ↓reduceDIte, yZ12]
      exact (z12Coord_free Q RF3 SF3 hc).symm
    fin_cases r
    · exact hdir 0 0 (by decide) (by decide) (by decide)
    · exact hdir 1 1 (by decide) (by decide) (by decide)
    · exact hdir 2 2 (by decide) (by decide) (by decide)
    · exact hdir 3 3 (by decide) (by decide) (by decide)
    · exact hdir 4 4 (by decide) (by decide) (by decide)
    · simp only [paramV14Coord, psi1, upperFaceCoord, show (5 : ℕ) < 11 by omega, ↓reduceDIte, yZ12]
      rw [hlam_match 0, show upper26Direct 1 ⟨5, by omega⟩ = f0Private 1 by rfl]; exact (hlam9_z12 0).symm
    · simp only [paramV14Coord, psi1, upperFaceCoord, show (6 : ℕ) < 11 by omega, ↓reduceDIte, yZ12]
      rw [hlam_match 1, show upper26Direct 1 ⟨6, by omega⟩ = f0Private 2 by rfl]; exact (hlam9_z12 1).symm
    · simp only [paramV14Coord, psi1, upperFaceCoord, show (7 : ℕ) < 11 by omega, ↓reduceDIte, yZ12]
      rw [hlam_match 2, show upper26Direct 1 ⟨7, by omega⟩ = f0Private 3 by rfl]; exact (hlam9_z12 2).symm
    · exact hdir 8 5 (by decide) (by decide) (by decide)
    · exact hdir 9 6 (by decide) (by decide) (by decide)
    · exact hdir 10 7 (by decide) (by decide) (by decide)
    · simp [paramV14Coord, hX14, u14, z0]
    · exact hF3_match 0
    · exact hF3_match 1
    · exact hF3_match 2
  have hker : RingHom.ker (paramV14 R9 S9 RF3 SF3).toRingHom = RingHom.ker (aeval psi1).toRingHom := by
    ext P
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    constructor
    · intro hP; rw [← hcomp_eq, AlgHom.comp_apply, hP, map_zero]
    · intro hP; rw [← hcomp_eq, AlgHom.comp_apply] at hP
      exact emb14.toRingHom.injective (hP.trans (map_zero _).symm)
  have hAV : paramV14 R9 S9 RF3 SF3 (n01A15 Q) = 0 := by
    change n01A15 Q ∈ RingHom.ker (paramV14 R9 S9 RF3 SF3).toRingHom
    rw [hker]; exact hA1
  have hBV : paramV14 R9 S9 RF3 SF3 (n01B15 Q) = 0 := by
    change n01B15 Q ∈ RingHom.ker (paramV14 R9 S9 RF3 SF3).toRingHom
    rw [hker]; exact hB1
  exact ⟨hker, hAV, hBV⟩

/-! ### Unified `Z''_full` (`Fin 25`) -/

/-- Classification of each column `c : Fin 26` in `Z''_full` (`Fin 25`):
- `0..4`: `f0Direct 0..4` (`y0..y04`)
- `5..7`: `f0Direct 8..10` (`y014..y012`)
- `14..24`: `f0Fibre 0..10` (`ye, y1..y34`)
- `none`: solved (`f0Direct 5..7` = `21, 20, 19`, and `f0Private 0..3` = `25, 24, 23, 22`). -/
def zppFreeIdx (c : Fin 26) : Option (Fin 25) :=
  let k := (f0PartIdx c).1
  if hk5 : k < 5 then some ⟨k, by omega⟩
  else if hk8 : k < 8 then none
  else if hk11 : k < 11 then some ⟨k - 3, by omega⟩
  else if hk22 : k < 22 then some ⟨k + 3, by omega⟩
  else none

/-- The 4 lower lag targets `(z₁, z₂, z₃, z₄)` on `Z''_full` (`Fin 25`). -/
def zppLagDef (RF3 SF3 : MvPolynomial (Fin 3) K) (q : Fin 4) :
    FractionRing (MvPolynomial (Fin 25) K) :=
  if hq : q.1 = 0 then Xfrac (K := K) (8 : Fin 25)
  else evalF3 RF3 SF3 (Xfrac (K := K) (10 : Fin 25)) (Xfrac (K := K) (1 : Fin 25))
         (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 25))

/-- The non-private coordinate of `Z''_full` (`Fin 25`), solving `f0Direct 5, 6, 7` via `evalLam9`. -/
def zppNonPriv (R9 S9 : MvPolynomial (Fin 9) K) (c : Fin 26) :
    FractionRing (MvPolynomial (Fin 25) K) :=
  match zppFreeIdx c with
  | some j => Xfrac (K := K) j
  | none =>
    if hc : (f0PartIdx c).1 < 8 then
      let q : Fin 3 := ⟨(f0PartIdx c).1 - 5, by omega⟩
      evalLam9 R9 S9 (fun i ↦ Xfrac (K := K) (Fin.castLE (by omega) (lam9V14Args q i)))
    else 0

/-- Full 26-tuple of coordinates of `Z''_full` inside `K(25)`. -/
def zppCoord (Q : MvPolynomial (Vertex 4) K) (R9 S9 : MvPolynomial (Fin 9) K)
    (RF3 SF3 : MvPolynomial (Fin 3) K) (c : Fin 26) :
    FractionRing (MvPolynomial (Fin 25) K) :=
  if hc : (f0PartIdx c).1 < 22 then zppNonPriv R9 S9 c
  else
    let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
    let uq : Fin 15 → FractionRing (MvPolynomial (Fin 25) K) :=
      update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col ((0 : Fin 5).succAbove q) r))
        11 (zppLagDef RF3 SF3 q)
    aeval uq (revRootNum Q 11) / aeval uq (revRootDen Q 11)

theorem zppNonPriv_low_lt22 : ∀ (q : Fin 4) (r : Fin 15), r ≠ 11 →
    (f0PartIdx (low26Col ((0 : Fin 5).succAbove q) r)).1 < 22 := by decide

/-- Non-private local coordinates of `Z''_full` (`Fin 25`) over a specialization `σ : K[25] →ₐ[K] E`. -/
private def buildZPPNonPriv {E : Type*} [Field E] [Algebra K E]
    (R9 S9 : MvPolynomial (Fin 9) K)
    (σ : MvPolynomial (Fin 25) K →ₐ[K] E)
    (hS9 : ∀ q : Fin 3, σ (rename (Fin.castLE (by omega) ∘ lam9V14Args q) S9) ≠ 0)
    (c : Fin 26) : LocalHom σ :=
  match zppFreeIdx c with
  | some j => algebraMap (MvPolynomial (Fin 25) K) _ (X j)
  | none =>
    if hc : (f0PartIdx c).1 < 8 then
      let q3 : Fin 3 := ⟨(f0PartIdx c).1 - 5, by omega⟩
      mkLocal σ (rename (Fin.castLE (by omega) ∘ lam9V14Args q3) R9)
        (rename (Fin.castLE (by omega) ∘ lam9V14Args q3) S9) (hS9 q3)
    else 0

/-- Lower lag local targets `(z₁, z₂, z₃, z₄)` of `Z''_full` (`Fin 25`) over `σ`. -/
private def buildZPPLag {E : Type*} [Field E] [Algebra K E]
    (RF3 SF3 : MvPolynomial (Fin 3) K)
    (σ : MvPolynomial (Fin 25) K →ₐ[K] E)
    (hSF3 : ∀ q : Fin 3, σ (rename ![10, 1, ⟨q.1 + 11, by omega⟩] SF3) ≠ 0)
    (q : Fin 4) : LocalHom σ :=
  if hq : q.1 = 0 then algebraMap (MvPolynomial (Fin 25) K) _ (X 8)
  else mkLocal σ (rename ![10, 1, ⟨q.1 + 10, by omega⟩] RF3)
         (rename ![10, 1, ⟨q.1 + 10, by omega⟩] SF3) (by
           have heq : (⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 11, by omega⟩ : Fin 25) =
             ⟨q.1 + 10, by omega⟩ := by ext; simp; omega
           rw [← heq]; exact hSF3 ⟨q.1 - 1, by omega⟩)

private theorem toFracHom_buildZPPNonPriv {E : Type*} [Field E] [Algebra K E]
    (R9 S9 : MvPolynomial (Fin 9) K) (σ : MvPolynomial (Fin 25) K →ₐ[K] E)
    (hS9 : ∀ q : Fin 3, σ (rename (Fin.castLE (by omega) ∘ lam9V14Args q) S9) ≠ 0) (c : Fin 26) :
    toFracHom σ (buildZPPNonPriv R9 S9 σ hS9 c) = zppNonPriv R9 S9 c := by
  simp only [buildZPPNonPriv, zppNonPriv]
  cases zppFreeIdx c with
  | some j => simp [Xfrac]
  | none =>
    by_cases h8 : (f0PartIdx c).1 < 8
    · simp only [h8, ↓reduceDIte, toFracHom_mkLocal, evalLam9]
      rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]; rfl
    · simp [h8]

private theorem toFracHom_buildZPPLag {E : Type*} [Field E] [Algebra K E]
    (RF3 SF3 : MvPolynomial (Fin 3) K) (σ : MvPolynomial (Fin 25) K →ₐ[K] E)
    (hSF3 : ∀ q : Fin 3, σ (rename ![10, 1, ⟨q.1 + 11, by omega⟩] SF3) ≠ 0) (q : Fin 4) :
    toFracHom σ (buildZPPLag RF3 SF3 σ hSF3 q) = zppLagDef RF3 SF3 q := by
  simp only [buildZPPLag, zppLagDef]
  by_cases hq0 : q.1 = 0
  · simp [hq0, Xfrac]
  · simp only [hq0, ↓reduceDIte, toFracHom_mkLocal, evalF3]
    rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
    congr 1 <;> (congr 2; funext i; fin_cases i <;> rfl)

/-- Build the `LocalHom σ` coordinates of `Z''_full` given any specialization `σ : K[25] →ₐ[K] E`
where the 3 `S9` denominators, 3 `SF3` denominators, and 4 `revRootDen` denominators are nonzero. -/
private def buildZPPLocal {E : Type*} [Field E] [Algebra K E]
    (Q : MvPolynomial (Vertex 4) K) (R9 S9 : MvPolynomial (Fin 9) K)
    (RF3 SF3 : MvPolynomial (Fin 3) K)
    (σ : MvPolynomial (Fin 25) K →ₐ[K] E)
    (hS9 : ∀ q : Fin 3, σ (rename (Fin.castLE (by omega) ∘ lam9V14Args q) S9) ≠ 0)
    (hSF3 : ∀ q : Fin 3, σ (rename ![10, 1, ⟨q.1 + 11, by omega⟩] SF3) ≠ 0)
    (hden : ∀ q : Fin 4,
      specHom σ (aeval
        (update (fun r : Fin 15 ↦ buildZPPNonPriv R9 S9 σ hS9 (low26Col ((0 : Fin 5).succAbove q) r))
          11 (buildZPPLag RF3 SF3 σ hSF3 q))
        (revRootDen Q 11)) ≠ 0) :
    Fin 26 → LocalHom σ :=
  fun c ↦
    if hc : (f0PartIdx c).1 < 22 then buildZPPNonPriv R9 S9 σ hS9 c
    else
      let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
      let uL : Fin 15 → LocalHom σ :=
        update (fun r : Fin 15 ↦ buildZPPNonPriv R9 S9 σ hS9 (low26Col ((0 : Fin 5).succAbove q) r))
          11 (buildZPPLag RF3 SF3 σ hSF3 q)
      divLocal σ (aeval uL (revRootNum Q 11)) (aeval uL (revRootDen Q 11)) (hden q)

private theorem toFracHom_buildZPPLocal {E : Type*} [Field E] [Algebra K E]
    (Q : MvPolynomial (Vertex 4) K) (R9 S9 : MvPolynomial (Fin 9) K)
    (RF3 SF3 : MvPolynomial (Fin 3) K)
    (σ : MvPolynomial (Fin 25) K →ₐ[K] E)
    (hS9 : ∀ q : Fin 3, σ (rename (Fin.castLE (by omega) ∘ lam9V14Args q) S9) ≠ 0)
    (hSF3 : ∀ q : Fin 3, σ (rename ![10, 1, ⟨q.1 + 11, by omega⟩] SF3) ≠ 0)
    (hden) :
    (fun c ↦ toFracHom σ (buildZPPLocal Q R9 S9 RF3 SF3 σ hS9 hSF3 hden c)) =
      zppCoord Q R9 S9 RF3 SF3 := by
  funext c
  by_cases hc : (f0PartIdx c).1 < 22
  · simp only [buildZPPLocal, zppCoord, hc, ↓reduceDIte]
    exact toFracHom_buildZPPNonPriv R9 S9 σ hS9 c
  · simp only [buildZPPLocal, zppCoord, hc, ↓reduceDIte, toFracHom_divLocal]
    have haev (P : MvPolynomial (Fin 15) K) :
        toFracHom σ (aeval
          (update (fun r : Fin 15 ↦ buildZPPNonPriv R9 S9 σ hS9
              (low26Col ((0 : Fin 5).succAbove ⟨(f0PartIdx c).1 - 22, by omega⟩) r))
            11 (buildZPPLag RF3 SF3 σ hSF3 ⟨(f0PartIdx c).1 - 22, by omega⟩)) P) =
        aeval (update (fun r : Fin 15 ↦ zppNonPriv R9 S9
            (low26Col ((0 : Fin 5).succAbove ⟨(f0PartIdx c).1 - 22, by omega⟩) r))
          11 (zppLagDef RF3 SF3 ⟨(f0PartIdx c).1 - 22, by omega⟩)) P := by
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2; funext r
      by_cases hr : r = 11
      · subst hr; simp only [update_self]; exact toFracHom_buildZPPLag RF3 SF3 σ hSF3 _
      · simp only [Function.update_of_ne hr]; exact toFracHom_buildZPPNonPriv R9 S9 σ hS9 _
    rw [haev (revRootNum Q 11), haev (revRootDen Q 11)]

private theorem zpp_lt22_cases : ∀ c : Fin 26, (f0PartIdx c).1 < 22 →
    (∃ r : Fin 5, c = f0Direct (Fin.castLE (by omega) r) ∧ zppFreeIdx c = some (Fin.castLE (by omega) r)) ∨
    (∃ q : Fin 3, c = f0Direct ⟨q.1 + 5, Nat.lt_of_lt_of_le (Nat.add_lt_add_right q.isLt 5) (by decide)⟩ ∧
      zppFreeIdx c = none ∧ (f0PartIdx c).1 = q.1 + 5) ∨
    (∃ r : Fin 3, c = f0Direct ⟨r.1 + 8, Nat.lt_of_lt_of_le (Nat.add_lt_add_right r.isLt 8) (by decide)⟩ ∧
      zppFreeIdx c = some ⟨r.1 + 5, Nat.lt_of_lt_of_le (Nat.add_lt_add_right r.isLt 5) (by decide)⟩) ∨
    (∃ r : Fin 11, c = f0Fibre r ∧
      zppFreeIdx c = some ⟨r.1 + 14, Nat.lt_of_lt_of_le (Nat.add_lt_add_right r.isLt 14) (by decide)⟩) := by
  decide

/-- Part 1 of `Z''_full`: contains `baseInit x`, so `face0_param_vanish` gives `A₁₅(Ψ₁) = B₁₅(Ψ₁) = 0`. -/
private theorem caseIIa_ZPP_vanish [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    {RF3 SF3 : MvPolynomial (Fin 3) K}
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x)
    {R9 S9 : MvPolynomial (Fin 9) K}
    (hS9_eval : eval (lam9Pt x) S9 ≠ 0)
    (hR9_eval : eval (lam9Pt x) R9 / eval (lam9Pt x) S9 = x 3)
    (hAV : paramV14 R9 S9 RF3 SF3 (n01A15 Q) = 0)
    (hBV : paramV14 R9 S9 RF3 SF3 (n01B15 Q) = 0) :
    let yZPP := zppCoord Q R9 S9 RF3 SF3
    (∀ m : Fin 5, initPull (K := K) yZPP (lowerA4 (polyFn Q) m) ≠ 0) ∧
    (∀ q : Fin 4, upperFaceCoord (K := K) Q yZPP 0 ⟨q.1 + 11, by omega⟩ = zppLagDef RF3 SF3 q) ∧
    aeval (upperFaceCoord (K := K) Q yZPP 1) (n01A15 Q) = 0 ∧
    aeval (upperFaceCoord (K := K) Q yZPP 1) (n01B15 Q) = 0 := by
  intro yZPP
  let ptZPP : Fin 25 → K := fun j ↦
    if hj5 : j.1 < 5 then baseInit26 x (f0Direct ⟨j.1, by omega⟩)
    else if hj8 : j.1 < 8 then baseInit26 x (f0Direct ⟨j.1 + 3, by omega⟩)
    else if j.1 = 8 then x4Val Q x
    else if j.1 = 9 then x 0
    else if j.1 = 10 then x 1
    else if j.1 < 14 then x 3
    else baseInit26 x (f0Fibre ⟨j.1 - 14, by omega⟩)
  let σpt : MvPolynomial (Fin 25) K →ₐ[K] K := aeval (R := K) ptZPP
  have hpt_lam : ∀ q : Fin 3, ptZPP ∘ (Fin.castLE (by omega) ∘ lam9V14Args q) = lam9Pt x := by
    intro q; funext i; fin_cases q <;> fin_cases i <;>
      simp [ptZPP, lam9V14Args, lam9Pt, baseInit26_eq_wt] <;> rfl
  have hpt_S9 : ∀ q : Fin 3, σpt (rename (Fin.castLE (by omega) ∘ lam9V14Args q) S9) ≠ 0 := by
    intro q; change MvPolynomial.eval ptZPP _ ≠ 0; rw [eval_rename, hpt_lam q]; exact hS9_eval
  have hpt_F3 : ∀ q : Fin 3, ptZPP ∘ ![10, 1, ⟨q.1 + 11, by omega⟩] = ![x 1, x 2, x 3] := by
    intro q; funext i; fin_cases q <;> fin_cases i <;>
      simp [ptZPP, baseInit26_eq_wt] <;> rfl
  have hpt_SF3 : ∀ q : Fin 3, σpt (rename ![10, 1, ⟨q.1 + 11, by omega⟩] SF3) ≠ 0 := by
    intro q; change MvPolynomial.eval ptZPP _ ≠ 0; rw [eval_rename, hpt_F3 q]; exact hSF3_eval
  have hpt_np : ∀ c : Fin 26, (f0PartIdx c).1 < 22 →
      specHom σpt (buildZPPNonPriv R9 S9 σpt hpt_S9 c) = baseInit26 x c := by
    intro c hc
    rcases zpp_lt22_cases c hc with ⟨r, rfl, hz⟩ | ⟨q, rfl, hz, hp⟩ | ⟨r, rfl, hz⟩ | ⟨r, rfl, hz⟩
    · simp only [buildZPPNonPriv, hz]; simp [σpt, ptZPP, r.isLt]; rfl
    · simp only [buildZPPNonPriv, hz, hp, show q.1 + 5 < 8 by omega, ↓reduceDIte, specHom_mkLocal]
      have hqsub : (⟨q.1 + 5 - 5, by omega⟩ : Fin 3) = q := by ext; simp
      rw [hqsub]
      change MvPolynomial.eval ptZPP (rename _ R9) / MvPolynomial.eval ptZPP (rename _ S9) = _
      rw [eval_rename, eval_rename, hpt_lam q, hR9_eval, baseInit26_eq_wt]
      fin_cases q <;> rfl
    · simp only [buildZPPNonPriv, hz]
      simp [σpt, ptZPP, show ¬ (r.1 + 5 < 5) by omega, show r.1 + 5 < 8 by omega,
        show r.1 + 5 + 3 = r.1 + 8 by omega]
    · simp only [buildZPPNonPriv, hz]
      simp [σpt, ptZPP, show ¬ (r.1 + 14 < 5) by omega, show ¬ (r.1 + 14 < 8) by omega,
        show r.1 + 14 ≠ 8 by omega, show r.1 + 14 ≠ 9 by omega, show r.1 + 14 ≠ 10 by omega,
        show ¬ (r.1 + 14 < 14) by omega]
  have hpt_zL : ∀ q : Fin 4, specHom σpt (buildZPPLag RF3 SF3 σpt hpt_SF3 q) = x4Val Q x := by
    intro q
    simp only [buildZPPLag]
    by_cases hq0 : q.1 = 0
    · simp [hq0, σpt, ptZPP]
    · simp only [hq0, ↓reduceDIte, specHom_mkLocal]
      have heq : (⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 11, by omega⟩ : Fin 25) =
        ⟨q.1 + 10, by omega⟩ := by ext; simp; omega
      change MvPolynomial.eval ptZPP (rename _ RF3) / MvPolynomial.eval ptZPP (rename _ SF3) = x4Val Q x
      rw [← heq, eval_rename, eval_rename, hpt_F3 ⟨q.1 - 1, by omega⟩]; exact hF3_eval
  have hpt_den : ∀ q : Fin 4,
      specHom σpt (aeval
        (update (fun r : Fin 15 ↦ buildZPPNonPriv R9 S9 σpt hpt_S9 (low26Col ((0 : Fin 5).succAbove q) r))
          11 (buildZPPLag RF3 SF3 σpt hpt_SF3 q))
        (revRootDen Q 11)) ≠ 0 := by
    intro q
    rw [← AlgHom.comp_apply, comp_aeval]
    have hu : (fun r : Fin 15 ↦ specHom σpt (update
        (fun r : Fin 15 ↦ buildZPPNonPriv R9 S9 σpt hpt_S9 (low26Col ((0 : Fin 5).succAbove q) r))
        11 (buildZPPLag RF3 SF3 σpt hpt_SF3 q) r)) =
        update (fun r : Fin 15 ↦ baseInit26 x (low26Col ((0 : Fin 5).succAbove q) r)) 11 (x4Val Q x) := by
      funext r
      by_cases hr : r = 11
      · subst hr; simpa [update_self] using hpt_zL q
      · rw [Function.update_of_ne hr, Function.update_of_ne hr]
        exact hpt_np _ (zppNonPriv_low_lt22 q r hr)
    change MvPolynomial.eval _ (revRootDen Q 11) ≠ 0
    rw [hu, eval_revRootDen11_layered hMA hA ((0 : Fin 5).succAbove q)]
    exact mul_ne_zero (neg_ne_zero.mpr hA) hg0
  let yL_pt := buildZPPLocal Q R9 S9 RF3 SF3 σpt hpt_S9 hpt_SF3 hpt_den
  have hyL_spec : ∀ c : Fin 26, specHom σpt (yL_pt c) = baseInit26 x c := by
    intro c
    by_cases hc : (f0PartIdx c).1 < 22
    · simp only [yL_pt, buildZPPLocal, hc, ↓reduceDIte]; exact hpt_np c hc
    · simp only [yL_pt, buildZPPLocal, hc, ↓reduceDIte, specHom_divLocal]
      have haev (P : MvPolynomial (Fin 15) K) :
          specHom σpt (aeval (update (fun r : Fin 15 ↦
              buildZPPNonPriv R9 S9 σpt hpt_S9 (low26Col ((0 : Fin 5).succAbove ⟨(f0PartIdx c).1 - 22, by omega⟩) r))
            11 (buildZPPLag RF3 SF3 σpt hpt_SF3 ⟨(f0PartIdx c).1 - 22, by omega⟩)) P) =
            eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col ((0 : Fin 5).succAbove ⟨(f0PartIdx c).1 - 22, by omega⟩) r))
              11 (x4Val Q x)) P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        change eval _ P = eval _ P; congr 2; funext r
        by_cases hr : r = 11
        · subst hr; simpa [AlgHom.comp_apply, update_self] using hpt_zL ⟨(f0PartIdx c).1 - 22, by omega⟩
        · simp only [Function.update_of_ne hr]
          exact hpt_np _ (zppNonPriv_low_lt22 ⟨(f0PartIdx c).1 - 22, by omega⟩ r hr)
      rw [haev (revRootNum Q 11), haev (revRootDen Q 11),
        eval_revRoot_layered_eq hMA hΔ hα hA hg0 ((0 : Fin 5).succAbove ⟨(f0PartIdx c).1 - 22, by omega⟩)]
      have h11 : ∀ q : Fin 4, low26Col ((0 : Fin 5).succAbove q) 11 = f0Private q := fun q ↦ by
        fin_cases q <;> rfl
      rw [h11, ← f0Part_ge22_eq_private c hc]
  have hy_toFrac : (fun c ↦ toFracHom σpt (yL_pt c)) = yZPP :=
    toFracHom_buildZPPLocal Q R9 S9 RF3 SF3 σpt hpt_S9 hpt_SF3 hpt_den
  have hAm_zpp : ∀ m : Fin 5, initPull (K := K) yZPP (lowerA4 (polyFn Q) m) ≠ 0 := by
    intro m; rw [← hy_toFrac]
    have hpull : initPull (K := K) (fun c ↦ toFracHom σpt (yL_pt c)) (lowerA4 (polyFn Q) m) =
        toFracHom σpt (initPull (K := K) yL_pt (lowerA4 (polyFn Q) m)) := by
      change _ = ((toFracHom σpt).comp (initPull (K := K) yL_pt)) _
      congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull]
    rw [hpull]; apply toFracHom_ne_zero_of_specHom_ne_zero
    have hps : specHom σpt (initPull (K := K) yL_pt (lowerA4 (polyFn Q) m)) =
        eval (baseInit x) (lowerA4 (polyFn Q) m) := by
      rw [eval_baseInit_eq_initPull]; change ((specHom σpt).comp (initPull (K := K) yL_pt)) _ = _
      congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, hyL_spec]
    rw [hps, eval_baseInit_lowerA4 hMA x m]; exact hA
  have hpsi0_lag : ∀ q : Fin 4, upperFaceCoord (K := K) Q yZPP 0 ⟨q.1 + 11, by omega⟩ = zppLagDef RF3 SF3 q := by
    intro q
    simp only [upperFaceCoord, show ¬ (q.1 + 11 < 11) by omega, ↓reduceDIte]
    have hidx : (⟨q.1 + 11 - 11, by omega⟩ : Fin 4) = q := by ext; simp
    rw [hidx, initPull_lowerA4 hMA, initPull_lowerB4 hMA]
    have hm_ne : aeval (fun r : Fin 15 ↦ yZPP (low26Col ((0 : Fin 5).succAbove q) r)) (n01A15 Q) ≠ 0 := by
      rw [← initPull_lowerA4 hMA]; exact hAm_zpp _
    have hlin : aeval (fun r : Fin 15 ↦ yZPP (low26Col ((0 : Fin 5).succAbove q) r)) (n01A15 Q) *
        zppLagDef RF3 SF3 q +
        aeval (fun r : Fin 15 ↦ yZPP (low26Col ((0 : Fin 5).succAbove q) r)) (n01B15 Q) = 0 := by
      have hu : (fun r : Fin 15 ↦ yZPP (low26Col ((0 : Fin 5).succAbove q) r)) =
          update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col ((0 : Fin 5).succAbove q) r)) 11
            (yZPP (f0Private q)) := by
        funext r
        by_cases hr : r = 11
        · subst hr
          have h11 : low26Col ((0 : Fin 5).succAbove q) 11 = f0Private q := by fin_cases q <;> rfl
          rw [update_self, h11]
        · rw [Function.update_of_ne hr]
          simp only [yZPP, zppCoord, zppNonPriv_low_lt22 q r hr, ↓reduceDIte]
      rw [hu]
      have hpriv : yZPP (f0Private q) =
          aeval (update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col ((0 : Fin 5).succAbove q) r)) 11
            (zppLagDef RF3 SF3 q)) (revRootNum Q 11) /
          aeval (update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col ((0 : Fin 5).succAbove q) r)) 11
            (zppLagDef RF3 SF3 q)) (revRootDen Q 11) := by
        simp [yZPP, zppCoord, f0Part_private_not_lt q, f0Part_private_sub q]
      have hden_ne : aeval (update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col ((0 : Fin 5).succAbove q) r)) 11
          (zppLagDef RF3 SF3 q)) (revRootDen Q 11) ≠ 0 := by
        have hspec := hpt_den q
        have hto : toFracHom σpt (aeval
            (update (fun r : Fin 15 ↦ buildZPPNonPriv R9 S9 σpt hpt_S9 (low26Col ((0 : Fin 5).succAbove q) r))
              11 (buildZPPLag RF3 SF3 σpt hpt_SF3 q)) (revRootDen Q 11)) =
            aeval (update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col ((0 : Fin 5).succAbove q) r))
              11 (zppLagDef RF3 SF3 q)) (revRootDen Q 11) := by
          rw [← AlgHom.comp_apply, comp_aeval]; congr 2; funext r
          by_cases hr : r = 11
          · subst hr; simp only [update_self]; exact toFracHom_buildZPPLag RF3 SF3 σpt hpt_SF3 q
          · simp only [Function.update_of_ne hr]; exact toFracHom_buildZPPNonPriv R9 S9 σpt hpt_S9 _
        rw [← hto]; exact toFracHom_ne_zero_of_specHom_ne_zero σpt hspec
      rw [hpriv]
      exact revRoot_linear_eq hMA 11 _ (zppLagDef RF3 SF3 q) hden_ne
    exact div_eq_of_eq_mul hm_ne (by linear_combination -hlin)
  -- `Ψ₀(Z''_full) = emb14To25 ∘ paramV14` ⇒ `A₁₅(Ψ₀|Z''_full) = B₁₅(Ψ₀|Z''_full) = 0`!
  let emb14To25 := liftAlgHomOfAlgIndep
    (fun j : Fin 14 ↦ Xfrac (K := K) (Fin.castLE (by omega : 14 ≤ 25) j))
    (fun F hF ↦ by
      rw [← algebraMap_rename_eq_aeval] at hF
      exact rename_injective _ (Fin.castLE_injective _)
        (by rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm)))
  have hvan0 : aeval (upperFaceCoord (K := K) Q (fun c ↦ toFracHom σpt (yL_pt c)) 0) (n01A15 Q) = 0 ∧
      aeval (upperFaceCoord (K := K) Q (fun c ↦ toFracHom σpt (yL_pt c)) 0) (n01B15 Q) = 0 := by
    rw [hy_toFrac]
    have hX14 (j : Fin 14) : emb14To25 (Xfrac (K := K) j) = Xfrac (K := K) (Fin.castLE (by omega) j) := by
      rw [Xfrac, liftAlgHomOfAlgIndep_algebraMap, aeval_X]
    have hcomp0 : aeval (upperFaceCoord (K := K) Q yZPP 0) = emb14To25.comp (paramV14 R9 S9 RF3 SF3) := by
      apply MvPolynomial.algHom_ext; intro r
      simp only [AlgHom.comp_apply, paramV14, aeval_X]
      have hlam_m (q : Fin 3) :
          emb14To25 (evalLam9 R9 S9 (fun i ↦ Xfrac (K := K) (lam9V14Args q i))) =
            evalLam9 R9 S9 (fun i ↦ Xfrac (K := K) (Fin.castLE (by omega) (lam9V14Args q i))) := by
        have ha (P : MvPolynomial (Fin 9) K) :
            emb14To25 (aeval (fun i ↦ Xfrac (K := K) (lam9V14Args q i)) P) =
              aeval (fun i ↦ Xfrac (K := K) (Fin.castLE (by omega) (lam9V14Args q i))) P := by
          rw [← AlgHom.comp_apply, comp_aeval]; congr 2; funext i; exact hX14 _
        rw [evalLam9, map_div₀, ha R9, ha S9, evalLam9]
      have hF3_m (q : Fin 3) :
          emb14To25 (evalF3 RF3 SF3 (Xfrac (K := K) (10 : Fin 14)) (Xfrac (K := K) (1 : Fin 14))
            (Xfrac (K := K) (⟨q.1 + 11, by omega⟩ : Fin 14))) = zppLagDef RF3 SF3 q.succ := by
        have ha (P : MvPolynomial (Fin 3) K) :
            emb14To25 (aeval ![Xfrac (K := K) (10 : Fin 14), Xfrac (K := K) (1 : Fin 14),
              Xfrac (K := K) (⟨q.1 + 11, by omega⟩ : Fin 14)] P) =
              aeval ![Xfrac (K := K) (10 : Fin 25), Xfrac (K := K) (1 : Fin 25),
                Xfrac (K := K) (⟨q.1 + 11, by omega⟩ : Fin 25)] P := by
          rw [← AlgHom.comp_apply, comp_aeval]; congr 2; funext i; fin_cases i <;> simp [hX14]
        simp only [zppLagDef, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        rw [evalF3, map_div₀, ha RF3, ha SF3, evalF3]
      fin_cases r
      · simp [upperFaceCoord, paramV14Coord, hX14, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · simp [upperFaceCoord, paramV14Coord, hX14, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · simp [upperFaceCoord, paramV14Coord, hX14, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · simp [upperFaceCoord, paramV14Coord, hX14, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · simp [upperFaceCoord, paramV14Coord, hX14, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · change upperFaceCoord (K := K) Q yZPP 0 5 =
            emb14To25 (evalLam9 R9 S9 (fun i ↦ Xfrac (K := K) (lam9V14Args 0 i)))
        rw [hlam_m 0]; simp [upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · change upperFaceCoord (K := K) Q yZPP 0 6 =
            emb14To25 (evalLam9 R9 S9 (fun i ↦ Xfrac (K := K) (lam9V14Args 1 i)))
        rw [hlam_m 1]; simp [upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · change upperFaceCoord (K := K) Q yZPP 0 7 =
            emb14To25 (evalLam9 R9 S9 (fun i ↦ Xfrac (K := K) (lam9V14Args 2 i)))
        rw [hlam_m 2]; simp [upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · simp [upperFaceCoord, paramV14Coord, hX14, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · simp [upperFaceCoord, paramV14Coord, hX14, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · simp [upperFaceCoord, paramV14Coord, hX14, yZPP, zppCoord, zppNonPriv, zppFreeIdx,
          f0PartIdx, upper26Direct]
      · dsimp only; rw [show (⟨11, by decide⟩ : Fin 15) = ⟨(0 : Fin 4).1 + 11, by omega⟩ from rfl, hpsi0_lag 0]
        simp [paramV14Coord, zppLagDef, hX14]
      · dsimp only; rw [show (⟨12, by decide⟩ : Fin 15) = ⟨(1 : Fin 4).1 + 11, by omega⟩ from rfl, hpsi0_lag 1]
        exact (hF3_m 0).symm
      · dsimp only; rw [show (⟨13, by decide⟩ : Fin 15) = ⟨(2 : Fin 4).1 + 11, by omega⟩ from rfl, hpsi0_lag 2]
        exact (hF3_m 1).symm
      · dsimp only; rw [show (⟨14, by decide⟩ : Fin 15) = ⟨(3 : Fin 4).1 + 11, by omega⟩ from rfl, hpsi0_lag 3]
        exact (hF3_m 2).symm
    rw [hcomp0, AlgHom.comp_apply, AlgHom.comp_apply, hAV, hBV, map_zero]
    exact ⟨rfl, rfl⟩
  have hface0 := face0_param_vanish hMA hI hΔ hα hA hg0 hfacA hfacB ptZPP yL_pt hyL_spec hvan0
  rw [hy_toFrac] at hface0
  exact ⟨hAm_zpp, hpsi0_lag, (hface0.2.2.2 1).1, (hface0.2.2.2 1).2⟩

/-- Part 2 of `Z''_full`: specializes at `σ = y₀` literally to `Z₁₂`, giving `ker(Ψ₁|Z''_full) ≤ ker(Ψ₁|Z₁₂)`. -/
private theorem caseIIa_ZPP_ker_le [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    {R9 S9 : MvPolynomial (Fin 9) K} (hS9_eval : eval (lam9Pt x) S9 ≠ 0)
    (hdiag9 : rename (update (id : Fin 9 → Fin 9) 2 1) R9 =
      X 6 * rename (update (id : Fin 9 → Fin 9) 2 1) S9)
    (hpsi0_lag_z12 : ∀ q : Fin 4,
      upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨q.1 + 11, by omega⟩ = z12LagDef RF3 SF3 q)
    (hdz0_z12 : fracDeriv 11 (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11) ≠ 0)
    (hSF3_ne : SF3 ≠ 0)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    (hden23 : ∀ q : Fin 4,
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) :=
        update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))
          11 (z12LagDef RF3 SF3 q)
      aeval uq (revRootDen Q 11) ≠ 0) :
    RingHom.ker (aeval (R := K) (upperFaceCoord (K := K) Q (zppCoord Q R9 S9 RF3 SF3) 1)).toRingHom ≤
      RingHom.ker (aeval (R := K) (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1)).toRingHom := by
  let yZPP := zppCoord Q R9 S9 RF3 SF3
  let spIdx : Fin 25 → Fin 23 :=
    ![0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 0, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
  let σZ12 : MvPolynomial (Fin 25) K →ₐ[K] FractionRing (MvPolynomial (Fin 23) K) :=
    aeval (fun j : Fin 25 ↦ Xfrac (K := K) (spIdx j))
  have hsp_S9 : ∀ q : Fin 3, σZ12 (rename (Fin.castLE (by omega) ∘ lam9V14Args q) S9) ≠ 0 := by
    intro q
    let ptZ12 : Fin 23 → K := fun j ↦
      if hj : j.1 < 11 then baseInit26 x (f0Direct ⟨j.1, hj⟩)
      else if j.1 = 11 then x 3
      else baseInit26 x (f0Fibre ⟨j.1 - 12, by omega⟩)
    have hcomp_pt : ptZ12 ∘ (spIdx ∘ (Fin.castLE (by omega) ∘ lam9V14Args q)) = lam9Pt x := by
      funext i; fin_cases q <;> fin_cases i <;> simp [ptZ12, spIdx, lam9V14Args, lam9Pt, baseInit26_eq_wt] <;> rfl
    rw [aeval_rename]
    change aeval (fun i ↦ Xfrac (K := K) ((spIdx ∘ (Fin.castLE (by omega) ∘ lam9V14Args q)) i)) S9 ≠ 0
    rw [← algebraMap_rename_eq_aeval]
    intro hz
    have h0 : rename (spIdx ∘ (Fin.castLE (by omega) ∘ lam9V14Args q)) S9 = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 23) K) _ (hz.trans (map_zero _).symm)
    have hev := congrArg (MvPolynomial.eval ptZ12) h0
    rw [eval_rename, hcomp_pt, map_zero] at hev
    exact hS9_eval hev
  have hsp_SF3 : ∀ q : Fin 3, σZ12 (rename ![10, 1, ⟨q.1 + 11, by omega⟩] SF3) ≠ 0 := by
    intro q
    let ptZ12 : Fin 23 → K := fun j ↦
      if hj : j.1 < 11 then baseInit26 x (f0Direct ⟨j.1, hj⟩)
      else if j.1 = 11 then x 3
      else baseInit26 x (f0Fibre ⟨j.1 - 12, by omega⟩)
    have hcomp_pt : ptZ12 ∘ (spIdx ∘ ![10, 1, ⟨q.1 + 11, by omega⟩]) = ![x 1, x 2, x 3] := by
      funext i; fin_cases q <;> fin_cases i <;> simp [ptZ12, spIdx, baseInit26_eq_wt] <;> rfl
    rw [aeval_rename]
    change aeval (fun i ↦ Xfrac (K := K) ((spIdx ∘ ![10, 1, ⟨q.1 + 11, by omega⟩]) i)) SF3 ≠ 0
    rw [← algebraMap_rename_eq_aeval]
    intro hz
    have h0 := IsFractionRing.injective (MvPolynomial (Fin 23) K) _ (hz.trans (map_zero _).symm)
    have hev := congrArg (MvPolynomial.eval ptZ12) h0
    rw [eval_rename, hcomp_pt, map_zero] at hev
    exact hSF3_eval hev
  have hsp_np : ∀ c : Fin 26, (f0PartIdx c).1 < 22 →
      specHom σZ12 (buildZPPNonPriv R9 S9 σZ12 hsp_S9 c) = Xfrac (K := K) (z12FreeIdx c) := by
    intro c hc
    rcases zpp_lt22_cases c hc with ⟨r, rfl, hz⟩ | ⟨q, rfl, hz, hp⟩ | ⟨r, rfl, hz⟩ | ⟨r, rfl, hz⟩
    · simp only [buildZPPNonPriv, hz, z12FreeIdx_f0Direct, specHom_algebraMap, σZ12, aeval_X]
      congr 1; fin_cases r <;> rfl
    · simp only [buildZPPNonPriv, hz, z12FreeIdx_f0Direct, hp, show q.1 + 5 < 8 by omega,
        ↓reduceDIte, specHom_mkLocal]
      have hqsub : (⟨q.1 + 5 - 5, by omega⟩ : Fin 3) = q := by ext; simp
      rw [hqsub]
      have hfact : spIdx ∘ (Fin.castLE (by omega) ∘ lam9V14Args q) =
          (spIdx ∘ (Fin.castLE (by omega) ∘ lam9V14Args q)) ∘ update (id : Fin 9 → Fin 9) 2 1 := by
        funext i; fin_cases q <;> fin_cases i <;> rfl
      have hS_ne := hsp_S9 q
      apply div_eq_of_eq_mul hS_ne
      have ha (P : MvPolynomial (Fin 9) K) :
          σZ12 (rename (Fin.castLE (by omega) ∘ lam9V14Args q) P) =
            aeval (fun i ↦ Xfrac (K := K) ((spIdx ∘ (Fin.castLE (by omega) ∘ lam9V14Args q)) i))
              (rename (update (id : Fin 9 → Fin 9) 2 1) P) := by
        rw [aeval_rename, aeval_rename]
        have hfn : ((fun j ↦ Xfrac (K := K) (spIdx j)) ∘ (Fin.castLE (by omega) ∘ lam9V14Args q)) =
            ((fun i ↦ Xfrac (K := K) ((spIdx ∘ (Fin.castLE (by omega) ∘ lam9V14Args q)) i)) ∘
              update (id : Fin 9 → Fin 9) 2 1) := by
          funext i; exact congrArg (fun j ↦ Xfrac (K := K) j) (congrFun hfact i)
        rw [hfn]
      rw [ha R9, ha S9, hdiag9, map_mul, aeval_X]
      congr 2; fin_cases q <;> rfl
    · simp only [buildZPPNonPriv, hz, z12FreeIdx_f0Direct, specHom_algebraMap, σZ12, aeval_X]
      congr 1; fin_cases r <;> rfl
    · simp only [buildZPPNonPriv, hz, z12FreeIdx_f0Fibre, specHom_algebraMap, σZ12, aeval_X]
      congr 1; fin_cases r <;> rfl
  have hsp_zL : ∀ q : Fin 4, specHom σZ12 (buildZPPLag RF3 SF3 σZ12 hsp_SF3 q) = z12LagDef RF3 SF3 q := by
    intro q
    simp only [buildZPPLag]
    by_cases hq0 : q.1 = 0
    · simp [hq0, σZ12, spIdx, z12LagDef]
    · simp only [hq0, ↓reduceDIte, specHom_mkLocal, z12LagDef, evalF3]
      have ha (P : MvPolynomial (Fin 3) K) :
          σZ12 (rename ![10, 1, ⟨q.1 + 10, by omega⟩] P) =
            aeval ![Xfrac (K := K) (0 : Fin 23), Xfrac (K := K) (1 : Fin 23),
              Xfrac (K := K) (⟨q.1 + 4, by omega⟩ : Fin 23)] P := by
        rw [aeval_rename]; congr 2; funext i
        fin_cases q <;> first | exact (hq0 rfl).elim | (fin_cases i <;> rfl)
      rw [ha RF3, ha SF3]
  have hsp_den : ∀ q : Fin 4,
      specHom σZ12 (aeval
        (update (fun r : Fin 15 ↦ buildZPPNonPriv R9 S9 σZ12 hsp_S9 (low26Col ((0 : Fin 5).succAbove q) r))
          11 (buildZPPLag RF3 SF3 σZ12 hsp_SF3 q))
        (revRootDen Q 11)) ≠ 0 := by
    intro q
    rw [← AlgHom.comp_apply, comp_aeval]
    have harg : (fun r : Fin 15 ↦ specHom σZ12 (update
        (fun r : Fin 15 ↦ buildZPPNonPriv R9 S9 σZ12 hsp_S9 (low26Col ((0 : Fin 5).succAbove q) r))
        11 (buildZPPLag RF3 SF3 σZ12 hsp_SF3 q) r)) =
        update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))
          11 (z12LagDef RF3 SF3 q) := by
      funext r
      by_cases hr : r = 11
      · subst hr; simpa [update_self] using hsp_zL q
      · rw [Function.update_of_ne hr, Function.update_of_ne hr]
        exact hsp_np _ (zppNonPriv_low_lt22 q r hr)
    rw [harg]
    exact hden23 q
  let yL_12 := buildZPPLocal Q R9 S9 RF3 SF3 σZ12 hsp_S9 hsp_SF3 hsp_den
  have hyL12_spec : ∀ c : Fin 26, specHom σZ12 (yL_12 c) = z12Coord Q RF3 SF3 c := by
    intro c
    by_cases hc : (f0PartIdx c).1 < 22
    · simp only [yL_12, buildZPPLocal, hc, ↓reduceDIte]
      rw [hsp_np c hc, z12Coord_free Q RF3 SF3 hc]
    · simp only [yL_12, buildZPPLocal, z12Coord, hc, ↓reduceDIte, specHom_divLocal]
      have haev (P : MvPolynomial (Fin 15) K) :
          specHom σZ12 (aeval (update (fun r : Fin 15 ↦
              buildZPPNonPriv R9 S9 σZ12 hsp_S9 (low26Col ((0 : Fin 5).succAbove ⟨(f0PartIdx c).1 - 22, by omega⟩) r))
            11 (buildZPPLag RF3 SF3 σZ12 hsp_SF3 ⟨(f0PartIdx c).1 - 22, by omega⟩)) P) =
            aeval (update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove ⟨(f0PartIdx c).1 - 22, by omega⟩) r)))
              11 (z12LagDef RF3 SF3 ⟨(f0PartIdx c).1 - 22, by omega⟩)) P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        congr 2; funext r
        by_cases hr : r = 11
        · subst hr; simpa [update_self] using hsp_zL ⟨(f0PartIdx c).1 - 22, by omega⟩
        · simp only [Function.update_of_ne hr]
          exact hsp_np _ (zppNonPriv_low_lt22 ⟨(f0PartIdx c).1 - 22, by omega⟩ r hr)
      rw [haev (revRootNum Q 11), haev (revRootDen Q 11)]
  have hyL12_toFrac : (fun c ↦ toFracHom σZ12 (yL_12 c)) = yZPP :=
    toFracHom_buildZPPLocal Q R9 S9 RF3 SF3 σZ12 hsp_S9 hsp_SF3 hsp_den
  have hA_spec : ∀ m : Fin 5, specHom σZ12 (initPull (K := K) yL_12 (lowerA4 (polyFn Q) m)) ≠ 0 := by
    intro m
    have hps : specHom σZ12 (initPull (K := K) yL_12 (lowerA4 (polyFn Q) m)) =
        initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) m) := by
      change ((specHom σZ12).comp (initPull (K := K) yL_12)) _ = _
      congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, hyL12_spec]
    rw [hps]
    intro h0
    have hfd0 : ∀ v : Fin 23, fracDeriv v (0 : FractionRing (MvPolynomial (Fin 23) K)) = 0 := fun v ↦ by
      rw [← map_zero (algebraMap (MvPolynomial (Fin 23) K) (FractionRing (MvPolynomial (Fin 23) K))),
        fracDeriv_algebraMap, map_zero, map_zero]
    fin_cases m
    · change initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) 0) = 0 at h0
      have hz : upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11 = 0 := by
        simp only [upperFaceCoord, show ¬ ((11 : Fin 15).1 < 11) by omega, ↓reduceDIte]
        have hm0 : (1 : Fin 5).succAbove ⟨(11 : Fin 15).1 - 11, by omega⟩ = 0 := by decide
        rw [hm0, h0, div_zero]
      exact hdz0_z12 (by rw [hz, hfd0 11])
    · change initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) 1) = 0 at h0
      have hz := hpsi0_lag_z12 0
      have h11 : upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨(0 : Fin 4).1 + 11, by omega⟩ =
          -(initPull (K := K) (z12Coord Q RF3 SF3) (lowerB4 (polyFn Q) 1)) /
            (initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) 1)) := rfl
      rw [h11, h0, div_zero] at hz
      have hXne : (Xfrac (K := K) (11 : Fin 23) : FractionRing (MvPolynomial (Fin 23) K)) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (X_ne_zero 11))
      exact hXne hz.symm
    · change initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) 2) = 0 at h0
      have hz := hpsi0_lag_z12 1
      have h12 : upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨(1 : Fin 4).1 + 11, by omega⟩ =
          -(initPull (K := K) (z12Coord Q RF3 SF3) (lowerB4 (polyFn Q) 2)) /
            (initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) 2)) := rfl
      rw [h12, h0, div_zero] at hz
      have hren : z12LagDef RF3 SF3 1 =
          algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 5] RF3) /
            algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 5] SF3) := by
        change evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 23)) (Xfrac (K := K) (1 : Fin 23))
            (Xfrac (K := K) (5 : Fin 23)) = _
        rw [evalF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
        have hfn : (fun i : Fin 3 ↦ Xfrac (K := K) ((![0, 1, 5] : Fin 3 → Fin 23) i)) =
            ![Xfrac (K := K) (0 : Fin 23), Xfrac (K := K) (1 : Fin 23), Xfrac (K := K) (5 : Fin 23)] := by
          funext i; fin_cases i <;> rfl
        rw [hfn]
      rw [hren] at hz
      have hne : fracDeriv (5 : Fin 23) (algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 5] RF3) /
          algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 5] SF3)) ≠ 0 := fun hd ↦
        hFl3 ((fracDeriv_rename_frac_eq_zero_iff _ (by decide : Function.Injective (![0, 1, 5] : Fin 3 → Fin 23)) hSF3_ne 2).mp hd)
      exact hne (by rw [← hz, hfd0 5])
    · change initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) 3) = 0 at h0
      have hz := hpsi0_lag_z12 2
      have h13 : upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨(2 : Fin 4).1 + 11, by omega⟩ =
          -(initPull (K := K) (z12Coord Q RF3 SF3) (lowerB4 (polyFn Q) 3)) /
            (initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) 3)) := rfl
      rw [h13, h0, div_zero] at hz
      have hren : z12LagDef RF3 SF3 2 =
          algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 6] RF3) /
            algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 6] SF3) := by
        change evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 23)) (Xfrac (K := K) (1 : Fin 23))
            (Xfrac (K := K) (6 : Fin 23)) = _
        rw [evalF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
        have hfn : (fun i : Fin 3 ↦ Xfrac (K := K) ((![0, 1, 6] : Fin 3 → Fin 23) i)) =
            ![Xfrac (K := K) (0 : Fin 23), Xfrac (K := K) (1 : Fin 23), Xfrac (K := K) (6 : Fin 23)] := by
          funext i; fin_cases i <;> rfl
        rw [hfn]
      rw [hren] at hz
      have hne : fracDeriv (6 : Fin 23) (algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 6] RF3) /
          algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 6] SF3)) ≠ 0 := fun hd ↦
        hFl3 ((fracDeriv_rename_frac_eq_zero_iff _ (by decide : Function.Injective (![0, 1, 6] : Fin 3 → Fin 23)) hSF3_ne 2).mp hd)
      exact hne (by rw [← hz, hfd0 6])
    · change initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) 4) = 0 at h0
      have hz := hpsi0_lag_z12 3
      have h14 : upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨(3 : Fin 4).1 + 11, by omega⟩ =
          -(initPull (K := K) (z12Coord Q RF3 SF3) (lowerB4 (polyFn Q) 4)) /
            (initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) 4)) := rfl
      rw [h14, h0, div_zero] at hz
      have hren : z12LagDef RF3 SF3 3 =
          algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 7] RF3) /
            algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 7] SF3) := by
        change evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 23)) (Xfrac (K := K) (1 : Fin 23))
            (Xfrac (K := K) (7 : Fin 23)) = _
        rw [evalF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
        have hfn : (fun i : Fin 3 ↦ Xfrac (K := K) ((![0, 1, 7] : Fin 3 → Fin 23) i)) =
            ![Xfrac (K := K) (0 : Fin 23), Xfrac (K := K) (1 : Fin 23), Xfrac (K := K) (7 : Fin 23)] := by
          funext i; fin_cases i <;> rfl
        rw [hfn]
      rw [hren] at hz
      have hne : fracDeriv (7 : Fin 23) (algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 7] RF3) /
          algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, 7] SF3)) ≠ 0 := fun hd ↦
        hFl3 ((fracDeriv_rename_frac_eq_zero_iff _ (by decide : Function.Injective (![0, 1, 7] : Fin 3 → Fin 23)) hSF3_ne 2).mp hd)
      exact hne (by rw [← hz, hfd0 7])
  let psi1L : Fin 15 → LocalHom σZ12 := fun r ↦
    if hr : r.1 < 11 then yL_12 (upper26Direct 1 ⟨r.1, hr⟩)
    else
      let m := (1 : Fin 5).succAbove ⟨r.1 - 11, by omega⟩
      divLocal σZ12 (-initPull (K := K) yL_12 (lowerB4 (polyFn Q) m))
        (initPull (K := K) yL_12 (lowerA4 (polyFn Q) m)) (hA_spec m)
  have hpsi1L_toFrac : (fun r ↦ toFracHom σZ12 (psi1L r)) = upperFaceCoord (K := K) Q yZPP 1 := by
    funext r
    by_cases hr : r.1 < 11
    · simp only [psi1L, upperFaceCoord, hr, ↓reduceDIte]
      exact congrFun hyL12_toFrac _
    · simp only [psi1L, upperFaceCoord, hr, ↓reduceDIte, toFracHom_divLocal, map_neg]
      have hp (P : InitRing K) : toFracHom σZ12 (initPull (K := K) yL_12 P) = initPull (K := K) yZPP P := by
        change ((toFracHom σZ12).comp (initPull (K := K) yL_12)) P = _
        congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, ← hyL12_toFrac]
      rw [hp, hp]
  have hpsi1L_spec : (fun r ↦ specHom σZ12 (psi1L r)) = upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 := by
    funext r
    by_cases hr : r.1 < 11
    · simp only [psi1L, upperFaceCoord, hr, ↓reduceDIte]; exact hyL12_spec _
    · simp only [psi1L, upperFaceCoord, hr, ↓reduceDIte, specHom_divLocal, map_neg]
      have hp (P : InitRing K) : specHom σZ12 (initPull (K := K) yL_12 P) =
          initPull (K := K) (z12Coord Q RF3 SF3) P := by
        change ((specHom σZ12).comp (initPull (K := K) yL_12)) P = _
        congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, hyL12_spec]
      rw [hp, hp]
  have hle := ker_le_of_specHom σZ12 (aeval psi1L)
  rw [comp_aeval, comp_aeval] at hle
  simpa only [Function.comp_def, hpsi1L_toFrac, hpsi1L_spec] using hle

/-- **Core properties of `Z''_full` (`Fin 25`, combined wrapper).** -/
theorem caseIIa_ZPP_core [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    {RF3 SF3 : MvPolynomial (Fin 3) K}
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x)
    {R9 S9 : MvPolynomial (Fin 9) K}
    (hS9_eval : eval (lam9Pt x) S9 ≠ 0)
    (hR9_eval : eval (lam9Pt x) R9 / eval (lam9Pt x) S9 = x 3)
    (hdiag9 : rename (update (id : Fin 9 → Fin 9) 2 1) R9 =
      X 6 * rename (update (id : Fin 9 → Fin 9) 2 1) S9)
    (hAV : paramV14 R9 S9 RF3 SF3 (n01A15 Q) = 0)
    (hBV : paramV14 R9 S9 RF3 SF3 (n01B15 Q) = 0)
    (hpsi0_lag_z12 : ∀ q : Fin 4,
      upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨q.1 + 11, by omega⟩ =
        z12LagDef RF3 SF3 q)
    (hdz0_z12 : fracDeriv 11 (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11) ≠ 0)
    (hSF3_ne : SF3 ≠ 0)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    (hden23 : ∀ q : Fin 4,
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) :=
        update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))
          11 (z12LagDef RF3 SF3 q)
      aeval uq (revRootDen Q 11) ≠ 0) :
    let yZPP := zppCoord Q R9 S9 RF3 SF3
    (∀ m : Fin 5, initPull (K := K) yZPP (lowerA4 (polyFn Q) m) ≠ 0) ∧
    (∀ q : Fin 4, upperFaceCoord (K := K) Q yZPP 0 ⟨q.1 + 11, by omega⟩ = zppLagDef RF3 SF3 q) ∧
    aeval (upperFaceCoord (K := K) Q yZPP 1) (n01A15 Q) = 0 ∧
    aeval (upperFaceCoord (K := K) Q yZPP 1) (n01B15 Q) = 0 ∧
    RingHom.ker (aeval (R := K) (upperFaceCoord (K := K) Q yZPP 1)).toRingHom ≤
      RingHom.ker (aeval (R := K) (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1)).toRingHom := by
  obtain ⟨hAm, hpsi0, hA1, hB1⟩ :=
    caseIIa_ZPP_vanish hMA hI hΔ hα hA hg0 hfacA hfacB hSF3_eval hF3_eval hS9_eval hR9_eval hAV hBV
  have hker := caseIIa_ZPP_ker_le hSF3_eval hS9_eval hdiag9 hpsi0_lag_z12 hdz0_z12 hSF3_ne hFl3 hden23
  exact ⟨hAm, hpsi0, hA1, hB1, hker⟩

end ParamV14AndZPP

/-! ## Section 3: Shared F3 Coordinate Sets & `(F1)` Contradiction on `Z''_full` (`Fin 25`) -/

section ZPPF3Engine

/-- The 16-element coordinate sets `S_2, S_3, S_4 ⊆ Fin 25` on `Z''_full`. -/
def zppSset : Fin 3 → Finset (Fin 25)
  | 0 => {0, 1, 3, 4, 5, 6, 9, 10, 11, 14, 15, 17, 18, 20, 21, 24}
  | 1 => {0, 1, 2, 4, 5, 7, 9, 10, 12, 14, 15, 16, 18, 19, 21, 23}
  | 2 => {0, 1, 2, 3, 6, 7, 9, 10, 13, 14, 15, 16, 17, 19, 20, 22}

/-- Triple intersection `S_2 ∩ S_3 ∩ S_4 = {y₀, y₀₁, β, σ, y_e, y₁}`. -/
def zppSinter : Finset (Fin 25) := {0, 1, 9, 10, 14, 15}

/-- Final coordinate set for `λ₂ = y₁₃₄` (`f0Private 1 = 24`), omitting `24` (`y₃₄ = slot 5 of X^(2)'`). -/
def zppSfin2 : Finset (Fin 25) := {0, 1, 5, 6, 9, 10, 11, 14, 15, 20, 21}

theorem zppSinter_eq : (⋂ q : Fin 3, (zppSset q : Set (Fin 25))) = (zppSinter : Set (Fin 25)) := by
  ext j; simp only [Set.mem_iInter, Finset.mem_coe]; revert j; decide
theorem zppSinter_subset_Sfin2 : zppSinter ⊆ zppSfin2 := by decide
theorem zpp_24_not_mem_Sfin2 : (24 : Fin 25) ∉ zppSfin2 := by decide

private theorem lam9V14Args_mem_zppSset : ∀ (q : Fin 3) (i : Fin 9),
    Fin.castLE (by omega : 14 ≤ 25) (lam9V14Args q i) ∈ zppSset q := by decide

theorem isAlgebraic_of_le {E : Type*} [Field E] [Algebra K E]
    {H₁ H₂ : IntermediateField K E} (hle : H₁ ≤ H₂) {y : E} (hy : IsAlgebraic H₁ y) :
    IsAlgebraic H₂ y := by
  obtain ⟨P, hP0, hPy⟩ := hy
  refine ⟨P.map (IntermediateField.inclusion hle).toRingHom, Polynomial.map_ne_zero hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hPy

/-- Helper: every `aeval` of a polynomial on elements of an `IntermediateField K E` stays in it. -/
theorem aeval_mem_intermediateField {d : ℕ} {E : Type*} [Field E] [Algebra K E]
    (H : IntermediateField K E) (u : Fin d → E) (hu : ∀ i, u i ∈ H) (P : MvPolynomial (Fin d) K) :
    aeval u P ∈ H := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]; exact H.algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]; exact H.add_mem hp hq
  | mul_X p i ih =>
    rw [map_mul, aeval_X]; exact H.mul_mem ih (hu i)

/-- Helper: `zppLagDef RF3 SF3 q.succ` lies in `coordinateField (zppSset q)`. -/
theorem zppLagDef_mem_coordField (RF3 SF3 : MvPolynomial (Fin 3) K) (q : Fin 3) :
    zppLagDef RF3 SF3 q.succ ∈ coordinateField (K := K) (zppSset q : Set (Fin 25)) := by
  simp only [zppLagDef, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, evalF3]
  have hmem : ∀ i : Fin 3,
      (![Xfrac (K := K) (10 : Fin 25), Xfrac (K := K) (1 : Fin 25),
        Xfrac (K := K) (⟨q.1 + 11, by omega⟩ : Fin 25)] i) ∈
      coordinateField (K := K) (zppSset q : Set (Fin 25)) := fun i ↦ by
    have hsub : (![10, 1, ⟨q.1 + 11, by omega⟩] : Fin 3 → Fin 25) i ∈ zppSset q := by
      fin_cases q <;> fin_cases i <;> decide
    have hX : (![Xfrac (K := K) (10 : Fin 25), Xfrac (K := K) (1 : Fin 25),
        Xfrac (K := K) (⟨q.1 + 11, by omega⟩ : Fin 25)] i) =
        Xfrac (K := K) ((![10, 1, ⟨q.1 + 11, by omega⟩] : Fin 3 → Fin 25) i) := by
      fin_cases i <;> rfl
    rw [hX]
    exact IntermediateField.subset_adjoin K _ ⟨⟨_, Finset.mem_coe.mpr hsub⟩, rfl⟩
  exact (coordinateField (K := K) (zppSset q : Set (Fin 25))).div_mem
    (aeval_mem_intermediateField _ _ hmem RF3)
    (aeval_mem_intermediateField _ _ hmem SF3)

/-- Helper: `zppCoord Q R9 S9 RF3 SF3 (f0Private q.succ)` lies in `coordinateField (zppSset q)`. -/
theorem zppPrivate_mem_coordField (Q : MvPolynomial (Vertex 4) K)
    (R9 S9 : MvPolynomial (Fin 9) K) (RF3 SF3 : MvPolynomial (Fin 3) K) (q : Fin 3) :
    zppCoord Q R9 S9 RF3 SF3 (f0Private q.succ) ∈
      coordinateField (K := K) (zppSset q : Set (Fin 25)) := by
  simp only [zppCoord, f0Part_private_not_lt q.succ, ↓reduceDIte, f0Part_private_sub q.succ]
  have hu : ∀ r : Fin 15,
      update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col ((0 : Fin 5).succAbove q.succ) r))
        11 (zppLagDef RF3 SF3 q.succ) r ∈
      coordinateField (K := K) (zppSset q : Set (Fin 25)) := by
    intro r
    by_cases hr : r = 11
    · subst hr; rw [update_self]; exact zppLagDef_mem_coordField RF3 SF3 q
    · rw [Function.update_of_ne hr]
      by_cases h12 : r = 12
      · subst h12
        have hcol : low26Col ((0 : Fin 5).succAbove q.succ) 12 = f0Direct ⟨q.1 + 5, by omega⟩ := by
          fin_cases q <;> decide
        rw [hcol]
        have hz : zppFreeIdx (f0Direct ⟨q.1 + 5, by omega⟩) = none := by fin_cases q <;> decide
        have hp : (f0PartIdx (f0Direct ⟨q.1 + 5, by omega⟩)).1 = q.1 + 5 := by fin_cases q <;> decide
        simp only [zppNonPriv, hz, hp, show q.1 + 5 < 8 by omega, ↓reduceDIte, evalLam9]
        have hqsub : (⟨q.1 + 5 - 5, by omega⟩ : Fin 3) = q := by ext; simp
        rw [hqsub]
        have harg : ∀ i : Fin 9,
            Xfrac (K := K) (Fin.castLE (by omega) (lam9V14Args q i)) ∈
              coordinateField (K := K) (zppSset q : Set (Fin 25)) := fun i ↦
          IntermediateField.subset_adjoin K _ ⟨⟨_, Finset.mem_coe.mpr (lam9V14Args_mem_zppSset q i)⟩, rfl⟩
        exact (coordinateField (K := K) (zppSset q : Set (Fin 25))).div_mem
          (aeval_mem_intermediateField _ _ harg R9)
          (aeval_mem_intermediateField _ _ harg S9)
      · have hex : ∃ j : Fin 25, zppFreeIdx (low26Col ((0 : Fin 5).succAbove q.succ) r) = some j ∧
            j ∈ zppSset q := by
          revert q r hr h12; decide
        obtain ⟨j, hj, hmem⟩ := hex
        simp only [zppNonPriv, hj]
        exact IntermediateField.subset_adjoin K _ ⟨⟨j, by simpa using hmem⟩, rfl⟩
  exact (coordinateField (K := K) (zppSset q : Set (Fin 25))).div_mem
    (aeval_mem_intermediateField _ _ hu (revRootNum Q 11))
    (aeval_mem_intermediateField _ _ hu (revRootDen Q 11))

/-- Transport algebraicity over `IntermediateField.adjoin K (Set.range w)` along an injective
`K`-algebra homomorphism `ψ : F →ₐ[K] E` into any `IntermediateField K E` containing `ψ ∘ w`. -/
theorem isAlgebraic_map_of_isAlgebraic_adjoin {F E : Type*} [Field F] [Field E]
    [Algebra K F] [Algebra K E] {ι : Type*} (w : ι → F) (y : F)
    (hy : IsAlgebraic (IntermediateField.adjoin K (Set.range w)) y)
    (ψ : F →ₐ[K] E) (H : IntermediateField K E) (hwH : ∀ i : ι, ψ (w i) ∈ H) :
    IsAlgebraic H (ψ y) := by
  let A := IntermediateField.adjoin K (Set.range w)
  have hA_mem : ∀ z : A, ψ z.1 ∈ H := by
    intro ⟨z, hz⟩
    refine IntermediateField.adjoin_induction (F := K) (motive := fun u _ ↦ ψ u ∈ H)
      ?_ ?_ ?_ ?_ ?_ hz
    · rintro u ⟨i, rfl⟩; exact hwH i
    · intro c; rw [ψ.commutes]; exact H.algebraMap_mem c
    · intro u v _ _ hu hv; rw [map_add]; exact H.add_mem hu hv
    · intro u _ hu; rw [map_inv₀]; exact H.inv_mem hu
    · intro u v _ _ hu hv; rw [map_mul]; exact H.mul_mem hu hv
  let liftH : A →+* H :=
    { toFun := fun z ↦ ⟨ψ z.1, hA_mem z⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ψ a.1 b.1)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun a b ↦ Subtype.ext (map_add ψ a.1 b.1) }
  obtain ⟨P, hP0, hPy⟩ := hy
  refine ⟨P.map liftH, Polynomial.map_ne_zero hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap H E).comp liftH = RingHom.comp ψ.toRingHom (algebraMap A F) := by
    ext z; rfl
  rw [hcomp]
  change Polynomial.eval₂ (RingHom.comp ψ.toRingHom (algebraMap A F)) (ψ.toRingHom y) P = 0
  rw [← Polynomial.hom_eval₂ P (algebraMap A F) ψ.toRingHom y,
    show Polynomial.eval₂ (algebraMap A F) y P = 0 from hPy, map_zero]

/-- Transfer `IsAlgebraic H u` from `H = coordinateField (S : Set (Fin 25))` to
`AlgebraicClosure (RF)` via `algebraMap`. -/
theorem isAlgebraic_coordField_map_of_isAlgebraic {n : ℕ} (S : Set (Fin n))
    (u : AlgebraicClosure (RF (K := K) (σ := Fin n)))
    (h : IsAlgebraic ((coordinateField (K := K) S).map
      (IsScalarTower.toAlgHom K (RF (K := K) (σ := Fin n))
        (AlgebraicClosure (RF (K := K) (σ := Fin n))))) u) :
    IsAlgebraic (coordinateField (K := K) S) u := by
  let emb := IsScalarTower.toAlgHom K (RF (K := K) (σ := Fin n))
    (AlgebraicClosure (RF (K := K) (σ := Fin n)))
  let H := coordinateField (K := K) S
  let fwd : H →+* H.map emb :=
    { toFun := fun x ↦ ⟨emb x.1, x.1, x.2, rfl⟩
      map_one' := Subtype.ext (map_one emb)
      map_mul' := fun a b ↦ Subtype.ext (map_mul emb a.1 b.1)
      map_zero' := Subtype.ext (map_zero emb)
      map_add' := fun a b ↦ Subtype.ext (map_add emb a.1 b.1) }
  have hbij : Function.Bijective fwd :=
    ⟨fun a b hab ↦ Subtype.ext (emb.toRingHom.injective (congrArg Subtype.val hab)),
     fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  let e : H ≃+* H.map emb := RingEquiv.ofBijective fwd hbij
  obtain ⟨P, hP0, hPu⟩ := h
  refine ⟨P.map e.symm.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).mpr hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap H (AlgebraicClosure (RF (K := K) (σ := Fin n)))).comp e.symm.toRingHom =
      algebraMap (H.map emb) (AlgebraicClosure (RF (K := K) (σ := Fin n))) := by
    ext ⟨y, hy⟩
    change emb (e.symm ⟨y, hy⟩).1 = y
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  rw [hcomp]; exact hPu

/-- **Shared `(F1)` slot-5 contradiction on `Z''_full` (`Fin 25`):**
if `yZPP 24` (`f0Private 1 = y₁₃₄`) is algebraic over `coordinateField zppSfin2` (which omits `24`),
and the 15-tuple `u2 = update (zppNonPriv ∘ low26Col 2) 11 (zppLagDef 1)` has a nonsingular `15×15`
Jacobian (so `u2` is algebraically independent over `K`), then we contradict `(F1)` at slot `5`! -/
theorem zpp_false_of_y24_alg_Sfin2 [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1)
    {R9 S9 : MvPolynomial (Fin 9) K} {RF3 SF3 : MvPolynomial (Fin 3) K}
    (halg : IsAlgebraic (coordinateField (K := K) (zppSfin2 : Set (Fin 25)))
      (algebraMap (RF (K := K) (σ := Fin 25)) (AlgebraicClosure (RF (K := K) (σ := Fin 25)))
        (zppCoord Q R9 S9 RF3 SF3 24)))
    (hu2_indep : ∀ F : MvPolynomial (Fin 15) K,
      aeval (update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col 2 r)) 11 (zppLagDef RF3 SF3 1)) F = 0 →
      F = 0) :
    False := by
  have hd0 : fracDeriv (24 : Fin 25) (zppCoord Q R9 S9 RF3 SF3 24) = 0 :=
    fracDeriv_eq_zero_of_isAlgebraic_coordinateField (zppSfin2 : Set (Fin 25))
      (by simpa using zpp_24_not_mem_Sfin2) _ halg
  let u2 : Fin 15 → FractionRing (MvPolynomial (Fin 25) K) :=
    update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col 2 r)) 11 (zppLagDef RF3 SF3 1)
  let emb2 := liftAlgHomOfAlgIndep u2 hu2_indep
  have hy24_eq : zppCoord Q R9 S9 RF3 SF3 24 = emb2 (revRootFrac Q 11) := by
    have h24 : (24 : Fin 26) = f0Private 1 := rfl
    rw [h24]
    simp only [zppCoord, f0Part_private_not_lt 1, ↓reduceDIte, f0Part_private_sub 1]
    rw [revRootFrac, map_div₀, liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap]
    rfl
  have hu2_5 : u2 5 = algebraMap (MvPolynomial (Fin 25) K) _ (X 24) := by
    simp [u2, zppNonPriv, zppFreeIdx, f0PartIdx, low26Col, Xfrac]
  have hu2_excl : ∀ r : Fin 15, r ≠ 5 → fracDeriv (24 : Fin 25) (u2 r) = 0 := by
    intro r hr5
    by_cases hr11 : r = 11
    · subst hr11
      simp only [u2, update_self, zppLagDef, Fin.val_one, one_ne_zero, ↓reduceDIte, evalF3]
      have hren : aeval ![Xfrac (K := K) (10 : Fin 25), Xfrac (K := K) (1 : Fin 25),
            Xfrac (K := K) (11 : Fin 25)] RF3 /
          aeval ![Xfrac (K := K) (10 : Fin 25), Xfrac (K := K) (1 : Fin 25),
            Xfrac (K := K) (11 : Fin 25)] SF3 ∈
          coordinateField (K := K) (({10, 1, 11} : Finset (Fin 25)) : Set (Fin 25)) := by
        have hm : ∀ i : Fin 3, (![Xfrac (K := K) (10 : Fin 25), Xfrac (K := K) (1 : Fin 25),
            Xfrac (K := K) (11 : Fin 25)] i) ∈
            coordinateField (K := K) (({10, 1, 11} : Finset (Fin 25)) : Set (Fin 25)) := fun i ↦ by
          fin_cases i <;> exact IntermediateField.subset_adjoin K _ ⟨⟨_, by decide⟩, rfl⟩
        exact (coordinateField _).div_mem
          (aeval_mem_intermediateField _ _ hm RF3) (aeval_mem_intermediateField _ _ hm SF3)
      have hnot24 : (24 : Fin 25) ∉ (({10, 1, 11} : Finset (Fin 25)) : Set (Fin 25)) := by simp
      exact fracDeriv_eq_zero_of_mem_coordinateField _ hnot24 hren
    · rw [show u2 r = zppNonPriv R9 S9 (low26Col 2 r) by simp [u2, Function.update_of_ne hr11]]
      by_cases hr12 : r = 12
      · subst hr12
        have hcol : low26Col 2 12 = f0Direct 5 := by decide
        rw [hcol]
        simp only [zppNonPriv, show zppFreeIdx (f0Direct 5) = none by decide,
          show (f0PartIdx (f0Direct 5)).1 = 5 by decide, show (5 : ℕ) < 8 by omega, ↓reduceDIte, evalLam9]
        let S_lam0 : Finset (Fin 25) := Finset.univ.image (Fin.castLE (by omega) ∘ lam9V14Args 0)
        have hm : ∀ i : Fin 9, Xfrac (K := K) (Fin.castLE (by omega) (lam9V14Args 0 i)) ∈
            coordinateField (K := K) (S_lam0 : Set (Fin 25)) := fun i ↦
          IntermediateField.subset_adjoin K _ ⟨⟨_, by
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩, rfl⟩
        have hmem := (coordinateField (K := K) (S_lam0 : Set (Fin 25))).div_mem
          (aeval_mem_intermediateField _ _ hm R9) (aeval_mem_intermediateField _ _ hm S9)
        have hnot24 : (24 : Fin 25) ∉ (S_lam0 : Set (Fin 25)) := by
          rw [Finset.mem_coe]; decide
        exact fracDeriv_eq_zero_of_mem_coordinateField _ hnot24 hmem
      · have hex : ∃ j : Fin 25, zppFreeIdx (low26Col 2 r) = some j ∧ j ≠ 24 := by
          revert r hr5 hr11 hr12; decide
        obtain ⟨j, hj, hj24⟩ := hex
        simp only [zppNonPriv, hj, Xfrac, fracDeriv_algebraMap, pderiv_X]
        rw [Pi.single_eq_of_ne hj24, map_zero]
  rw [hy24_eq, fracDeriv_lift_eq_of_exclusive u2 hu2_indep 5 24 hu2_5 hu2_excl] at hd0
  exact fracDeriv_revRootFrac_ne_zero hMA hI hFull 11 5
    (emb2.toRingHom.injective (hd0.trans (map_zero _).symm))

end ZPPF3Engine

/-! ## Section 4: Subcase A (`fracDeriv 0 (lam9Frac R9 S9) ≠ 0`) — Unconditional Exclusion -/

section SubcaseA

/-- Specialize slot `1` (`s₀`) of `MvPolynomial (Fin 9) K` to a scalar `σ₀ : K`. -/
def specS0In9 (σ₀ : K) : MvPolynomial (Fin 9) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (fun i : Fin 9 ↦
    if i.1 = 0 then (X 0 : MvPolynomial (Fin 8) K)
    else if i.1 = 1 then C σ₀
    else X ⟨i.1 - 1, by omega⟩)

/-- Specialize slot `0` (`s₀`) of `MvPolynomial (Fin 3) K` to a scalar `σ₀ : K`. -/
def specS0In3 (σ₀ : K) : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval (fun i : Fin 3 ↦ if i.1 = 0 then (C σ₀ : MvPolynomial (Fin 2) K) else X ⟨i.1 - 1, by omega⟩)

theorem pderiv0_specS0In9 (σ₀ : K) (P : MvPolynomial (Fin 9) K) :
    pderiv 0 (specS0In9 σ₀ P) = specS0In9 σ₀ (pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specS0In9]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, Derivation.leibniz, ih, pderiv_X]
    fin_cases i <;> simp [specS0In9, Pi.single_eq_same, Pi.single_eq_of_ne]

theorem pderiv1_specS0In3 (σ₀ : K) (P : MvPolynomial (Fin 3) K) :
    pderiv 1 (specS0In3 σ₀ P) = specS0In3 σ₀ (pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specS0In3]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, Derivation.leibniz, ih, pderiv_X]
    fin_cases i <;> simp [specS0In3, Pi.single_eq_same, Pi.single_eq_of_ne]

/-- The 8-variable argument maps for `paramV13A` (and `paramV13B`!) inside `Fin 13`:
`0..7 = 8 free direct`, `8 = z0`, `9 = β` (or `σ`), `10..12 = ℓ₂, ℓ₃, ℓ₄`. -/
def lam8V13Args : Fin 3 → Fin 8 → Fin 13
  | 0 => ![9, 0, 4, 3, 1, 10, 5, 6]
  | 1 => ![9, 0, 4, 2, 1, 11, 5, 7]
  | 2 => ![9, 0, 3, 2, 1, 12, 6, 7]

theorem lam8V13Args_injective : ∀ q : Fin 3, Function.Injective (lam8V13Args q) := by decide

/-- Coordinates of `paramV13A : K[15] →ₐ[K] K(13)` (fixing `σ = σ₀`). -/
def paramV13ACoord (R8A S8A : MvPolynomial (Fin 8) K) (RF2A SF2A : MvPolynomial (Fin 2) K)
    (r : Fin 15) : FractionRing (MvPolynomial (Fin 13) K) :=
  match r.1 with
  | 0 => Xfrac 0
  | 1 => Xfrac 1
  | 2 => Xfrac 2
  | 3 => Xfrac 3
  | 4 => Xfrac 4
  | 5 => aeval (fun i ↦ Xfrac (lam8V13Args 0 i)) R8A / aeval (fun i ↦ Xfrac (lam8V13Args 0 i)) S8A
  | 6 => aeval (fun i ↦ Xfrac (lam8V13Args 1 i)) R8A / aeval (fun i ↦ Xfrac (lam8V13Args 1 i)) S8A
  | 7 => aeval (fun i ↦ Xfrac (lam8V13Args 2 i)) R8A / aeval (fun i ↦ Xfrac (lam8V13Args 2 i)) S8A
  | 8 => Xfrac 5
  | 9 => Xfrac 6
  | 10 => Xfrac 7
  | 11 => Xfrac 8
  | 12 => aeval ![Xfrac 1, Xfrac 10] RF2A / aeval ![Xfrac 1, Xfrac 10] SF2A
  | 13 => aeval ![Xfrac 1, Xfrac 11] RF2A / aeval ![Xfrac 1, Xfrac 11] SF2A
  | _ => aeval ![Xfrac 1, Xfrac 12] RF2A / aeval ![Xfrac 1, Xfrac 12] SF2A

def paramV13A (R8A S8A : MvPolynomial (Fin 8) K) (RF2A SF2A : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 15) K →ₐ[K] FractionRing (MvPolynomial (Fin 13) K) :=
  aeval (paramV13ACoord R8A S8A RF2A SF2A)

/-- Choose a generic scalar `σ₀ : K` preserving nonvanishing of `S9`, `SF3`, `∂_b Λ*`, and `∂_{l₀} F3`. -/
private theorem exists_generic_sigma0 [Infinite K]
    {R9 S9 : MvPolynomial (Fin 9) K} (hS9 : S9 ≠ 0)
    (hlam9_b : fracDeriv 0 (lam9Frac R9 S9) ≠ 0)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3 : SF3 ≠ 0)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0) :
    ∃ σ₀ : K,
      specS0In9 σ₀ S9 ≠ 0 ∧
      specS0In3 σ₀ SF3 ≠ 0 ∧
      fracDeriv 0
        (algebraMap (MvPolynomial (Fin 8) K) (FractionRing (MvPolynomial (Fin 8) K)) (specS0In9 σ₀ R9) /
         algebraMap (MvPolynomial (Fin 8) K) _ (specS0In9 σ₀ S9)) ≠ 0 ∧
      fracDeriv 1
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (specS0In3 σ₀ RF3) /
         algebraMap (MvPolynomial (Fin 2) K) _ (specS0In3 σ₀ SF3)) ≠ 0 := by
  let Db : MvPolynomial (Fin 9) K := pderiv 0 R9 * S9 - R9 * pderiv 0 S9
  have hDb : Db ≠ 0 := fun h0 ↦ hlam9_b (by
    rw [lam9Frac, fracDeriv_div 0 R9 S9 hS9, show pderiv 0 R9 * S9 - R9 * pderiv 0 S9 = Db from rfl,
      h0, map_zero, zero_div])
  let Dl : MvPolynomial (Fin 3) K := pderiv 2 RF3 * SF3 - RF3 * pderiv 2 SF3
  have hDl : Dl ≠ 0 := fun h0 ↦ hFl3 (by
    rw [fracDeriv_div 2 RF3 SF3 hSF3, show pderiv 2 RF3 * SF3 - RF3 * pderiv 2 SF3 = Dl from rfl,
      h0, map_zero, zero_div])
  have hrenSF3 : rename f3In9 SF3 ≠ 0 := fun h0 ↦
    hSF3 (rename_injective f3In9 f3In9_injective (h0.trans (map_zero _).symm))
  have hrenDl : rename f3In9 Dl ≠ 0 := fun h0 ↦
    hDl (rename_injective f3In9 f3In9_injective (h0.trans (map_zero _).symm))
  let P : MvPolynomial (Fin 9) K := S9 * Db * rename f3In9 SF3 * rename f3In9 Dl
  have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hS9 hDb) hrenSF3) hrenDl
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_of_ne_zero hP
  simp only [P, map_mul, ne_eq, mul_eq_zero, not_or] at hp
  obtain ⟨⟨⟨hpS9, hpDb⟩, hpSF3⟩, hpDl⟩ := hp
  refine ⟨p 1, ?_, ?_, ?_, ?_⟩
  · let p8 : Fin 8 → K := fun j ↦ if j.1 = 0 then p 0 else p ⟨j.1 + 1, by omega⟩
    have hcomp9 : ∀ G : MvPolynomial (Fin 9) K, MvPolynomial.eval p8 (specS0In9 (p 1) G) = MvPolynomial.eval p G := by
      intro G; change ((aeval (R := K) p8).comp (specS0In9 (p 1))) G = aeval p G
      rw [specS0In9, comp_aeval]; congr 2; funext i; fin_cases i <;> simp [p8]
    intro h0; exact hpS9 (by rw [← hcomp9 S9, h0, map_zero])
  · let p2 : Fin 2 → K := ![p 5, p 6]
    have hcomp3 : ∀ G : MvPolynomial (Fin 3) K,
        MvPolynomial.eval p2 (specS0In3 (p 1) G) = MvPolynomial.eval p (rename f3In9 G) := by
      intro G; rw [eval_rename]; change ((aeval (R := K) p2).comp (specS0In3 (p 1))) G = aeval (p ∘ f3In9) G
      rw [specS0In3, comp_aeval]; congr 2; funext i; fin_cases i <;> simp [p2, f3In9]
    intro h0; exact hpSF3 (by rw [← hcomp3 SF3, h0, map_zero])
  · let p8 : Fin 8 → K := fun j ↦ if j.1 = 0 then p 0 else p ⟨j.1 + 1, by omega⟩
    have hcomp9 : ∀ G : MvPolynomial (Fin 9) K, MvPolynomial.eval p8 (specS0In9 (p 1) G) = MvPolynomial.eval p G := by
      intro G; change ((aeval (R := K) p8).comp (specS0In9 (p 1))) G = aeval p G
      rw [specS0In9, comp_aeval]; congr 2; funext i; fin_cases i <;> simp [p8]
    have hS8 : specS0In9 (p 1) S9 ≠ 0 := fun h0 ↦ hpS9 (by rw [← hcomp9 S9, h0, map_zero])
    rw [fracDeriv_div 0 _ _ hS8, pderiv0_specS0In9, pderiv0_specS0In9, ← map_mul, ← map_mul, ← map_sub]
    intro hz
    have hD0 : specS0In9 (p 1) Db = 0 := by
      have hmS : algebraMap (MvPolynomial (Fin 8) K) (FractionRing (MvPolynomial (Fin 8) K)) (specS0In9 (p 1) S9) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hS8)
      have hnum := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 hmS)
      exact IsFractionRing.injective (MvPolynomial (Fin 8) K) _ (hnum.trans (map_zero _).symm)
    exact hpDb (by rw [← hcomp9 Db, hD0, map_zero])
  · let p2 : Fin 2 → K := ![p 5, p 6]
    have hcomp3 : ∀ G : MvPolynomial (Fin 3) K,
        MvPolynomial.eval p2 (specS0In3 (p 1) G) = MvPolynomial.eval p (rename f3In9 G) := by
      intro G; rw [eval_rename]; change ((aeval (R := K) p2).comp (specS0In3 (p 1))) G = aeval (p ∘ f3In9) G
      rw [specS0In3, comp_aeval]; congr 2; funext i; fin_cases i <;> simp [p2, f3In9]
    have hSF2 : specS0In3 (p 1) SF3 ≠ 0 := fun h0 ↦ hpSF3 (by rw [← hcomp3 SF3, h0, map_zero])
    rw [fracDeriv_div 1 _ _ hSF2, pderiv1_specS0In3, pderiv1_specS0In3, ← map_mul, ← map_mul, ← map_sub]
    intro hz
    have hD0 : specS0In3 (p 1) Dl = 0 := by
      have hmS : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (specS0In3 (p 1) SF3) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSF2)
      have hnum := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 hmS)
      exact IsFractionRing.injective (MvPolynomial (Fin 2) K) _ (hnum.trans (map_zero _).symm)
    exact hpDl (by rw [← hcomp3 Dl, hD0, map_zero])

/-- `paramV13A` has a nonsingular `13×13` strictly lower-triangular Jacobian, hence
`ker(paramV13A)` has height `≤ 2` and every generator `Xfrac j` (`j : Fin 13`) is algebraic over
`im(paramV13A)`! -/
private theorem paramV13A_rank13 [CharZero K]
    {R8A S8A : MvPolynomial (Fin 8) K} (hS8A : S8A ≠ 0)
    (hdbA : fracDeriv 0
      (algebraMap (MvPolynomial (Fin 8) K) (FractionRing (MvPolynomial (Fin 8) K)) R8A /
       algebraMap (MvPolynomial (Fin 8) K) _ S8A) ≠ 0)
    {RF2A SF2A : MvPolynomial (Fin 2) K} (hSF2A : SF2A ≠ 0)
    (hdlA : fracDeriv 1
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) RF2A /
       algebraMap (MvPolynomial (Fin 2) K) _ SF2A) ≠ 0) :
    (RingHom.ker (paramV13A R8A S8A RF2A SF2A).toRingHom).height ≤ 2 ∧
    (∀ j : Fin 13,
      IsAlgebraic (IntermediateField.adjoin K (Set.range fun r : Fin 15 ↦ paramV13A R8A S8A RF2A SF2A (X r)))
        (Xfrac (K := K) j)) := by
  let rows13 : Fin 13 → Fin 15 := ![0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 5]
  let cols13 : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 9]
  have hrows_inj : Function.Injective rows13 := by decide
  have hcols_inj : Function.Injective cols13 := by decide
  let u13 : Fin 13 → FractionRing (MvPolynomial (Fin 13) K) :=
    fun i ↦ paramV13ACoord R8A S8A RF2A SF2A (rows13 i)
  have hF2_ren (k : Fin 3) :
      u13 ⟨k.1 + 9, by omega⟩ =
        algebraMap (MvPolynomial (Fin 13) K) _ (rename ![1, ⟨k.1 + 10, by omega⟩] RF2A) /
        algebraMap (MvPolynomial (Fin 13) K) _ (rename ![1, ⟨k.1 + 10, by omega⟩] SF2A) := by
    fin_cases k
    · change aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] RF2A /
          aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] SF2A =
        algebraMap (MvPolynomial (Fin 13) K) _ (rename ![1, 10] RF2A) /
          algebraMap (MvPolynomial (Fin 13) K) _ (rename ![1, 10] SF2A)
      rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
      have hfn : (fun i : Fin 2 ↦ Xfrac (K := K) ((![1, 10] : Fin 2 → Fin 13) i)) =
          ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] := by funext i; fin_cases i <;> rfl
      rw [hfn]
    · change aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (11 : Fin 13)] RF2A /
          aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (11 : Fin 13)] SF2A =
        algebraMap (MvPolynomial (Fin 13) K) _ (rename ![1, 11] RF2A) /
          algebraMap (MvPolynomial (Fin 13) K) _ (rename ![1, 11] SF2A)
      rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
      have hfn : (fun i : Fin 2 ↦ Xfrac (K := K) ((![1, 11] : Fin 2 → Fin 13) i)) =
          ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (11 : Fin 13)] := by funext i; fin_cases i <;> rfl
      rw [hfn]
    · change aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (12 : Fin 13)] RF2A /
          aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (12 : Fin 13)] SF2A =
        algebraMap (MvPolynomial (Fin 13) K) _ (rename ![1, 12] RF2A) /
          algebraMap (MvPolynomial (Fin 13) K) _ (rename ![1, 12] SF2A)
      rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
      have hfn : (fun i : Fin 2 ↦ Xfrac (K := K) ((![1, 12] : Fin 2 → Fin 13) i)) =
          ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (12 : Fin 13)] := by funext i; fin_cases i <;> rfl
      rw [hfn]
  have hlam_ren : u13 12 =
      algebraMap (MvPolynomial (Fin 13) K) _ (rename (lam8V13Args 0) R8A) /
      algebraMap (MvPolynomial (Fin 13) K) _ (rename (lam8V13Args 0) S8A) := by
    simp only [u13, rows13, paramV13ACoord]
    rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]; rfl
  let J : Matrix (Fin 13) (Fin 13) (FractionRing (MvPolynomial (Fin 13) K)) :=
    Matrix.of fun i j ↦ fracDeriv (cols13 j) (u13 i)
  have htri : J.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    by_cases hi9 : i.1 < 9
    · have hu : u13 i = Xfrac (K := K) (cols13 i) := by fin_cases i <;> first | rfl | (simp at hi9)
      simp only [J, Matrix.of_apply, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (hcols_inj.ne (ne_of_lt hlt)), map_zero]
    · have hic : i = 9 ∨ i = 10 ∨ i = 11 := by have := j.isLt; omega
      rcases hic with rfl | rfl | rfl
      · rw [show J 9 j = fracDeriv (cols13 j) (u13 ⟨(0 : Fin 3).1 + 9, by omega⟩) from rfl, hF2_ren 0]
        have hSF : rename (![1, 10] : Fin 2 → Fin 13) SF2A ≠ 0 := fun h0 ↦
          hSF2A (rename_injective _ (by decide) (h0.trans (map_zero _).symm))
        exact fracDeriv_rename_frac_eq_zero_of_notMem _ hSF (cols13 j) fun t ↦ by
          have hjc : j = 10 ∨ j = 11 ∨ j = 12 := by omega
          rcases hjc with rfl | rfl | rfl <;> fin_cases t <;> decide
      · rw [show J 10 j = fracDeriv (cols13 j) (u13 ⟨(1 : Fin 3).1 + 9, by omega⟩) from rfl, hF2_ren 1]
        have hSF : rename (![1, 11] : Fin 2 → Fin 13) SF2A ≠ 0 := fun h0 ↦
          hSF2A (rename_injective _ (by decide) (h0.trans (map_zero _).symm))
        exact fracDeriv_rename_frac_eq_zero_of_notMem _ hSF (cols13 j) fun t ↦ by
          have hjc : j = 11 ∨ j = 12 := by omega
          rcases hjc with rfl | rfl <;> fin_cases t <;> decide
      · have hj : j = 12 := by ext; omega
        subst hj
        rw [show J 11 12 = fracDeriv (cols13 12) (u13 ⟨(2 : Fin 3).1 + 9, by omega⟩) from rfl, hF2_ren 2]
        have hSF : rename (![1, 12] : Fin 2 → Fin 13) SF2A ≠ 0 := fun h0 ↦
          hSF2A (rename_injective _ (by decide) (h0.trans (map_zero _).symm))
        exact fracDeriv_rename_frac_eq_zero_of_notMem _ hSF (cols13 12) fun t ↦ by fin_cases t <;> decide
  have hdet : J.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular J htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hi9 : i.1 < 9
    · have hu : u13 i = Xfrac (K := K) (cols13 i) := by fin_cases i <;> first | rfl | (simp at hi9)
      simp [J, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
    · have hic : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
      rcases hic with rfl | rfl | rfl | rfl
      · rw [show J 9 9 = fracDeriv 10 (u13 ⟨(0 : Fin 3).1 + 9, by omega⟩) from rfl, hF2_ren 0]
        intro hd; exact hdlA ((fracDeriv_rename_frac_eq_zero_iff (![1, 10] : Fin 2 → Fin 13) (by decide) hSF2A 1).mp hd)
      · rw [show J 10 10 = fracDeriv 11 (u13 ⟨(1 : Fin 3).1 + 9, by omega⟩) from rfl, hF2_ren 1]
        intro hd; exact hdlA ((fracDeriv_rename_frac_eq_zero_iff (![1, 11] : Fin 2 → Fin 13) (by decide) hSF2A 1).mp hd)
      · rw [show J 11 11 = fracDeriv 12 (u13 ⟨(2 : Fin 3).1 + 9, by omega⟩) from rfl, hF2_ren 2]
        intro hd; exact hdlA ((fracDeriv_rename_frac_eq_zero_iff (![1, 12] : Fin 2 → Fin 13) (by decide) hSF2A 1).mp hd)
      · rw [show J 12 12 = fracDeriv 9 (u13 12) from rfl, hlam_ren]
        intro hd; exact hdbA ((fracDeriv_rename_frac_eq_zero_iff (lam8V13Args 0) (lam8V13Args_injective 0) hS8A 0).mp hd)
  have hindep : ∀ F : MvPolynomial (Fin 13) K, aeval u13 F = 0 → F = 0 :=
    algIndep_of_jacobian_det_ne_zero u13 cols13 hdet
  refine ⟨?_, ?_⟩
  · let p : Ideal (MvPolynomial (Fin 15) K) := RingHom.ker (paramV13A R8A S8A RF2A SF2A).toRingHom
    have : p.IsPrime := RingHom.ker_isPrime _
    let S13 : Finset (Fin 15) := Finset.univ.image rows13
    have hS13 : S13.card = 13 := by rw [Finset.card_image_of_injective _ hrows_inj, Finset.card_fin]
    have hle := height_le_card_compl_of_disjoint_subring S13 p (fun F hFp ↦ by
      let e13 : Fin 13 ≃ S13 := Equiv.ofBijective
        (fun i ↦ ⟨rows13 i, Finset.mem_image_of_mem rows13 (Finset.mem_univ i)⟩)
        ⟨fun i j h ↦ hrows_inj (congrArg Subtype.val h), fun ⟨r, hr⟩ ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr; exact ⟨i, Subtype.ext hi⟩⟩
      let F13 : MvPolynomial (Fin 13) K := rename e13.symm F
      have hcomp : rows13 ∘ e13.symm = Subtype.val :=
        funext fun r ↦ congrArg Subtype.val (e13.apply_symm_apply r)
      have h0 : aeval u13 F13 = 0 := by
        have h1 : rename rows13 F13 = rename Subtype.val F := by dsimp only [F13]; rw [rename_rename, hcomp]
        have h2 : paramV13A R8A S8A RF2A SF2A (rename rows13 F13) = 0 := by rw [h1]; exact hFp
        rw [paramV13A, aeval_rename] at h2; exact h2
      exact rename_injective e13.symm e13.symm.injective ((hindep F13 h0).trans (map_zero _).symm))
    rw [Fintype.card_fin, hS13] at hle; exact hle
  · intro j
    have halg13 := isAlgebraic_of_algIndep_fin u13 hindep (Xfrac (K := K) j)
    have hsub : IntermediateField.adjoin K (Set.range u13) ≤
        IntermediateField.adjoin K (Set.range fun r : Fin 15 ↦ paramV13A R8A S8A RF2A SF2A (X r)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin K _ ⟨rows13 i, by simp [paramV13A, u13]⟩
    exact isAlgebraic_of_le hsub halg13

/-- **Subcase A (`Λ*_b ≠ 0`) exclusion:** derives `False` unconditionally! -/
theorem false_of_caseII_lam9_b_ne_zero [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3_ne : SF3 ≠ 0)
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    {R9 S9 : MvPolynomial (Fin 9) K}
    (hS9_eval : eval (lam9Pt x) S9 ≠ 0)
    (hR9_eval : eval (lam9Pt x) R9 / eval (lam9Pt x) S9 = x 3)
    (hdiag9 : rename (update (id : Fin 9 → Fin 9) 2 1) R9 =
      X 6 * rename (update (id : Fin 9 → Fin 9) 2 1) S9)
    (hlam9_z12 : ∀ q : Fin 3,
      let m := (0 : Fin 5).succAbove q.succ
      z12Coord Q RF3 SF3 (f0Private q.succ) =
        evalLam9 R9 S9 (fun i : Fin 9 ↦ Xfrac (K := K) (z12Low14 m (surv9Idx i))))
    (hA1_z12 : aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01A15 Q) = 0)
    (hB1_z12 : aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01B15 Q) = 0)
    (hpsi0_lag_z12 : ∀ q : Fin 4,
      upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨q.1 + 11, by omega⟩ = z12LagDef RF3 SF3 q)
    (hdz0_z12 : fracDeriv 11 (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11) ≠ 0)
    (hden23 : ∀ q : Fin 4,
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) :=
        update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))
          11 (z12LagDef RF3 SF3 q)
      aeval uq (revRootDen Q 11) ≠ 0)
    (hlam9_b : fracDeriv 0 (lam9Frac R9 S9) ≠ 0) :
    False := by
  have hS9_ne : S9 ≠ 0 := fun h0 ↦ hS9_eval (by rw [h0, map_zero])
  -- 1. Match `paramV14`, build `Z''_full`, and specialize `paramV14` at generic `σ₀` to `paramV13A`!
  obtain ⟨hker14, hAV14, hBV14⟩ :=
    ker_paramV14_eq_psi1_Z12 hlam9_z12 hpsi0_lag_z12 hA1_z12 hB1_z12 hdz0_z12
  obtain ⟨_, hpsi0_zpp, hA1_zpp, hB1_zpp, hker_zpp_le⟩ :=
    caseIIa_ZPP_core hMA hI hΔ hα hA hg0 hfacA hfacB hSF3_eval hF3_eval hS9_eval hR9_eval hdiag9
      hAV14 hBV14 hpsi0_lag_z12 hdz0_z12 hSF3_ne hFl3 hden23
  obtain ⟨σ₀, hS8A, hSF2A, hdbA, hdlA⟩ := exists_generic_sigma0 hS9_ne hlam9_b hSF3_ne hFl3
  let R8A := specS0In9 σ₀ R9
  let S8A := specS0In9 σ₀ S9
  let RF2A := specS0In3 σ₀ RF3
  let SF2A := specS0In3 σ₀ SF3
  -- Prove `ker(paramV14) ≤ ker(paramV13A)` via `ker_le_of_specHom` at `σ = σ₀`:
  have hker14_le_13A : RingHom.ker (paramV14 R9 S9 RF3 SF3).toRingHom ≤
      RingHom.ker (paramV13A R8A S8A RF2A SF2A).toRingHom := by
    let σA : MvPolynomial (Fin 14) K →ₐ[K] FractionRing (MvPolynomial (Fin 13) K) :=
      aeval (fun j : Fin 14 ↦
        if hj : j.1 < 10 then Xfrac (K := K) ⟨j.1, by omega⟩
        else if j.1 = 10 then algebraMap K _ σ₀
        else Xfrac (K := K) ⟨j.1 - 1, by omega⟩)
    have hcomp_lam (q : Fin 3) (P : MvPolynomial (Fin 9) K) :
        σA (rename (lam9V14Args q) P) =
          algebraMap (MvPolynomial (Fin 13) K) _ (rename (lam8V13Args q) (specS0In9 σ₀ P)) := by
      rw [aeval_rename, algebraMap_rename_eq_aeval, specS0In9, ← AlgHom.comp_apply, comp_aeval]
      congr 2; funext i; fin_cases q <;> fin_cases i <;>
        simp [lam9V14Args, lam8V13Args, Xfrac]
    have hcomp_F3 (q : Fin 3) (P : MvPolynomial (Fin 3) K) :
        σA (rename ![10, 1, ⟨q.1 + 11, by omega⟩] P) =
          algebraMap (MvPolynomial (Fin 13) K) _ (rename ![1, ⟨q.1 + 10, by omega⟩] (specS0In3 σ₀ P)) := by
      rw [aeval_rename, algebraMap_rename_eq_aeval, specS0In3, ← AlgHom.comp_apply, comp_aeval]
      congr 2; funext i; fin_cases q <;> fin_cases i <;> simp [Xfrac]
    have hS9_A (q : Fin 3) : σA (rename (lam9V14Args q) S9) ≠ 0 := by
      rw [hcomp_lam q S9]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
        fun h0 ↦ hS8A (rename_injective _ (lam8V13Args_injective q) (h0.trans (map_zero _).symm)))
    have hSF3_A (q : Fin 3) : σA (rename ![10, 1, ⟨q.1 + 11, by omega⟩] SF3) ≠ 0 := by
      rw [hcomp_F3 q SF3]
      have hinj : Function.Injective (![1, ⟨q.1 + 10, by omega⟩] : Fin 2 → Fin 13) := by
        fin_cases q
        · exact (by decide : Function.Injective (![1, 10] : Fin 2 → Fin 13))
        · exact (by decide : Function.Injective (![1, 11] : Fin 2 → Fin 13))
        · exact (by decide : Function.Injective (![1, 12] : Fin 2 → Fin 13))
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
        fun h0 ↦ hSF2A (rename_injective _ hinj (h0.trans (map_zero _).symm)))
    let vL : Fin 15 → LocalHom σA := fun r ↦
      match r.1 with
      | 0 => algebraMap (MvPolynomial (Fin 14) K) (LocalHom σA) (X 0)
      | 1 => algebraMap (MvPolynomial (Fin 14) K) (LocalHom σA) (X 1)
      | 2 => algebraMap (MvPolynomial (Fin 14) K) (LocalHom σA) (X 2)
      | 3 => algebraMap (MvPolynomial (Fin 14) K) (LocalHom σA) (X 3)
      | 4 => algebraMap (MvPolynomial (Fin 14) K) (LocalHom σA) (X 4)
      | 5 => mkLocal σA (rename (lam9V14Args 0) R9) (rename (lam9V14Args 0) S9) (hS9_A 0)
      | 6 => mkLocal σA (rename (lam9V14Args 1) R9) (rename (lam9V14Args 1) S9) (hS9_A 1)
      | 7 => mkLocal σA (rename (lam9V14Args 2) R9) (rename (lam9V14Args 2) S9) (hS9_A 2)
      | 8 => algebraMap (MvPolynomial (Fin 14) K) (LocalHom σA) (X 5)
      | 9 => algebraMap (MvPolynomial (Fin 14) K) (LocalHom σA) (X 6)
      | 10 => algebraMap (MvPolynomial (Fin 14) K) (LocalHom σA) (X 7)
      | 11 => algebraMap (MvPolynomial (Fin 14) K) (LocalHom σA) (X 8)
      | 12 => mkLocal σA (rename ![10, 1, 11] RF3) (rename ![10, 1, 11] SF3) (hSF3_A 0)
      | 13 => mkLocal σA (rename ![10, 1, 12] RF3) (rename ![10, 1, 12] SF3) (hSF3_A 1)
      | _ => mkLocal σA (rename ![10, 1, 13] RF3) (rename ![10, 1, 13] SF3) (hSF3_A 2)
    have hto : (fun r ↦ toFracHom σA (vL r)) = paramV14Coord R9 S9 RF3 SF3 := by
      funext r; fin_cases r <;>
        simp [vL, paramV14Coord, evalLam9, evalF3, Xfrac, toFracHom_mkLocal, algebraMap_rename_eq_aeval]
      · have hfn : (fun i : Fin 3 ↦ (algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K)))
            (X ((![10, 1, 11] : Fin 3 → Fin 14) i))) =
            ![(algebraMap (MvPolynomial (Fin 14) K) _) (X 10), (algebraMap (MvPolynomial (Fin 14) K) _) (X 1),
              (algebraMap (MvPolynomial (Fin 14) K) _) (X 11)] := by funext i; fin_cases i <;> rfl
        rw [hfn]
      · have hfn : (fun i : Fin 3 ↦ (algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K)))
            (X ((![10, 1, 12] : Fin 3 → Fin 14) i))) =
            ![(algebraMap (MvPolynomial (Fin 14) K) _) (X 10), (algebraMap (MvPolynomial (Fin 14) K) _) (X 1),
              (algebraMap (MvPolynomial (Fin 14) K) _) (X 12)] := by funext i; fin_cases i <;> rfl
        rw [hfn]
      · have hfn : (fun i : Fin 3 ↦ (algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K)))
            (X ((![10, 1, 13] : Fin 3 → Fin 14) i))) =
            ![(algebraMap (MvPolynomial (Fin 14) K) _) (X 10), (algebraMap (MvPolynomial (Fin 14) K) _) (X 1),
              (algebraMap (MvPolynomial (Fin 14) K) _) (X 13)] := by funext i; fin_cases i <;> rfl
        rw [hfn]
    have hsp : (fun r ↦ specHom σA (vL r)) = paramV13ACoord R8A S8A RF2A SF2A := by
      funext r; fin_cases r
      · simp only [vL, paramV13ACoord, specHom_algebraMap]; simp [σA, Xfrac]
      · simp only [vL, paramV13ACoord, specHom_algebraMap]; simp [σA, Xfrac]
      · simp only [vL, paramV13ACoord, specHom_algebraMap]; simp [σA, Xfrac]
      · simp only [vL, paramV13ACoord, specHom_algebraMap]; simp [σA, Xfrac]
      · simp only [vL, paramV13ACoord, specHom_algebraMap]; simp [σA, Xfrac]
      · simp only [vL, paramV13ACoord, specHom_mkLocal, hcomp_lam 0, algebraMap_rename_eq_aeval]; rfl
      · simp only [vL, paramV13ACoord, specHom_mkLocal, hcomp_lam 1, algebraMap_rename_eq_aeval]; rfl
      · simp only [vL, paramV13ACoord, specHom_mkLocal, hcomp_lam 2, algebraMap_rename_eq_aeval]; rfl
      · simp only [vL, paramV13ACoord, specHom_algebraMap]; simp [σA, Xfrac]
      · simp only [vL, paramV13ACoord, specHom_algebraMap]; simp [σA, Xfrac]
      · simp only [vL, paramV13ACoord, specHom_algebraMap]; simp [σA, Xfrac]
      · simp only [vL, paramV13ACoord, specHom_algebraMap]; simp [σA, Xfrac]
      · change specHom σA (mkLocal σA (rename ![10, 1, 11] RF3) (rename ![10, 1, 11] SF3) (hSF3_A 0)) =
            aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] RF2A /
              aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] SF2A
        rw [specHom_mkLocal, show (![10, 1, 11] : Fin 3 → Fin 14) = ![10, 1, ⟨(0 : Fin 3).1 + 11, by omega⟩] from rfl,
          hcomp_F3 0 RF3, hcomp_F3 0 SF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
        have hfn : (fun i : Fin 2 ↦ Xfrac (K := K) ((![1, 10] : Fin 2 → Fin 13) i)) =
            ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] := by funext i; fin_cases i <;> rfl
        rw [show (![1, ⟨(0 : Fin 3).1 + 10, by omega⟩] : Fin 2 → Fin 13) = ![1, 10] from rfl, hfn]
      · change specHom σA (mkLocal σA (rename ![10, 1, 12] RF3) (rename ![10, 1, 12] SF3) (hSF3_A 1)) =
            aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (11 : Fin 13)] RF2A /
              aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (11 : Fin 13)] SF2A
        rw [specHom_mkLocal, show (![10, 1, 12] : Fin 3 → Fin 14) = ![10, 1, ⟨(1 : Fin 3).1 + 11, by omega⟩] from rfl,
          hcomp_F3 1 RF3, hcomp_F3 1 SF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
        have hfn : (fun i : Fin 2 ↦ Xfrac (K := K) ((![1, 11] : Fin 2 → Fin 13) i)) =
            ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (11 : Fin 13)] := by funext i; fin_cases i <;> rfl
        rw [show (![1, ⟨(1 : Fin 3).1 + 10, by omega⟩] : Fin 2 → Fin 13) = ![1, 11] from rfl, hfn]
      · change specHom σA (mkLocal σA (rename ![10, 1, 13] RF3) (rename ![10, 1, 13] SF3) (hSF3_A 2)) =
            aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (12 : Fin 13)] RF2A /
              aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (12 : Fin 13)] SF2A
        rw [specHom_mkLocal, show (![10, 1, 13] : Fin 3 → Fin 14) = ![10, 1, ⟨(2 : Fin 3).1 + 11, by omega⟩] from rfl,
          hcomp_F3 2 RF3, hcomp_F3 2 SF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
        have hfn : (fun i : Fin 2 ↦ Xfrac (K := K) ((![1, 12] : Fin 2 → Fin 13) i)) =
            ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (12 : Fin 13)] := by funext i; fin_cases i <;> rfl
        rw [show (![1, ⟨(2 : Fin 3).1 + 10, by omega⟩] : Fin 2 → Fin 13) = ![1, 12] from rfl, hfn]
    have hle := ker_le_of_specHom σA (aeval vL)
    rw [comp_aeval, comp_aeval] at hle
    simpa only [paramV14, paramV13A, Function.comp_def, hto, hsp] using hle
  -- 2. Kernel equality `ker(paramV13A) = ker(Ψ₁|Z''_full)` via height 2!
  obtain ⟨hht13A, halg13A⟩ := paramV13A_rank13 hS8A hdbA hSF2A hdlA
  have hker_eq : RingHom.ker (paramV13A R8A S8A RF2A SF2A).toRingHom =
      RingHom.ker (aeval (upperFaceCoord (K := K) Q (zppCoord Q R9 S9 RF3 SF3) 1)).toRingHom := by
    let p13 := RingHom.ker (paramV13A R8A S8A RF2A SF2A).toRingHom
    let pz := RingHom.ker (aeval (R := K) (upperFaceCoord (K := K) Q (zppCoord Q R9 S9 RF3 SF3) 1)).toRingHom
    have : p13.IsPrime := RingHom.ker_isPrime _
    have : pz.IsPrime := RingHom.ker_isPrime _
    have hle : pz ≤ p13 := hker_zpp_le.trans (hker14.symm.le.trans hker14_le_13A)
    have ht : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
    have hp13_ge2 : (2 : ℕ∞) ≤ p13.height :=
      two_le_height_of_coprime_mem (n01A15_ne_zero hMA ht) (isRelPrime_n01A15_n01B15 hMA hI ht)
        p13 (hle hA1_zpp) (hle hB1_zpp)
    have hp13_eq2 : p13.height = 2 := le_antisymm hht13A hp13_ge2
    exact (same_prime_of_coprime_of_height_two (n01A15_ne_zero hMA ht)
      (isRelPrime_n01A15_n01B15 hMA hI ht) p13 pz hp13_eq2 hle hA1_zpp hB1_zpp).symm
  -- 3. Lift `paramV13A` into `E := AlgebraicClosure (K(25))`!
  let yZPP := zppCoord Q R9 S9 RF3 SF3
  let psi1 := upperFaceCoord (K := K) Q yZPP 1
  obtain ⟨ι, hι⟩ := exists_algClosure_lift (paramV13A R8A S8A RF2A SF2A) (aeval psi1) hker_eq halg13A
  let E := AlgebraicClosure (FractionRing (MvPolynomial (Fin 25) K))
  let emb25 := IsScalarTower.toAlgHom K (FractionRing (MvPolynomial (Fin 25) K)) E
  have hι_coord (r : Fin 15) : ι (paramV13ACoord R8A S8A RF2A SF2A r) = emb25 (psi1 r) := by
    simpa [paramV13A, emb25] using hι (X r)
  have hι_indep {d : ℕ} (f : Fin d → Fin 13) (hf : Function.Injective f) :
      ∀ F : MvPolynomial (Fin d) K, aeval (fun i ↦ ι (Xfrac (K := K) (f i))) F = 0 → F = 0 := by
    intro F hF
    rw [show aeval (fun i ↦ ι (Xfrac (K := K) (f i))) F =
      ι (algebraMap (MvPolynomial (Fin 13) K) _ (rename f F)) by
        rw [algebraMap_rename_eq_aeval, ← AlgHom.comp_apply, comp_aeval]] at hF
    have h0 := IsFractionRing.injective (MvPolynomial (Fin 13) K) _
      ((ι.toRingHom.injective (hF.trans (map_zero _).symm)).trans (map_zero _).symm)
    exact rename_injective f hf (h0.trans (map_zero _).symm)
  -- Helper: `psi1` lags `12+q` equal `zppLagDef RF3 SF3 q.succ`!
  have hpsi1_lag (q : Fin 3) : psi1 ⟨q.1 + 12, by omega⟩ = zppLagDef RF3 SF3 q.succ := by
    have hm1 : (1 : Fin 5).succAbove q.succ = (0 : Fin 5).succAbove q.succ := by fin_cases q <;> decide
    have h0 := hpsi0_zpp q.succ
    have h1 : psi1 ⟨q.1 + 12, by omega⟩ = upperFaceCoord (K := K) Q yZPP 0 ⟨q.1 + 12, by omega⟩ := by
      simp only [psi1, upperFaceCoord, show ¬ (q.1 + 12 < 11) by omega, ↓reduceDIte]
      have hidx : (⟨q.1 + 12 - 11, by omega⟩ : Fin 4) = q.succ := by ext; simp
      rw [hidx, hm1]
    rw [h1, show (⟨q.1 + 12, by omega⟩ : Fin 15) = ⟨q.succ.1 + 11, by omega⟩ by ext; simp]; exact h0
  -- 4. Prove `β' = ι (Xfrac 9)` is algebraic over `coordinateField (zppSset q)` for all `q : Fin 3`!
  have hβ_alg (q : Fin 3) :
      IsAlgebraic (coordinateField (K := K) (zppSset q : Set (Fin 25))) (ι (Xfrac (K := K) (9 : Fin 13))) := by
    let Hq := (coordinateField (K := K) (zppSset q : Set (Fin 25))).map emb25
    have hmemHq {z : FractionRing (MvPolynomial (Fin 25) K)}
        (hz : z ∈ coordinateField (K := K) (zppSset q : Set (Fin 25))) : emb25 z ∈ Hq :=
      ⟨z, hz, rfl⟩
    have hdir_mem (i : Fin 8) (hi : i ≠ 0) (hi5 : i ≠ 5) :
        ι (Xfrac (K := K) (lam8V13Args q i)) ∈ Hq := by
      -- Each of the 6 direct slots of `lam8V13Args q` matches a free direct slot of `Ψ₁` in `zppSset q`!
      have hmatch : ∃ (r15 : Fin 15) (j25 : Fin 25),
          paramV13ACoord R8A S8A RF2A SF2A r15 = Xfrac (K := K) (lam8V13Args q i) ∧
          psi1 r15 = Xfrac (K := K) j25 ∧ j25 ∈ zppSset q := by
        fin_cases q <;> fin_cases i <;> first
          | exact (hi rfl).elim
          | exact (hi5 rfl).elim
          | (refine ⟨0, 15, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨1, 1, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨2, 19, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨3, 20, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨4, 21, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨8, 5, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨9, 6, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨10, 7, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
      obtain ⟨r15, j25, hr, hp, hj⟩ := hmatch
      rw [← hr, hι_coord r15, hp]
      exact hmemHq (IntermediateField.subset_adjoin K _ ⟨⟨j25, by simpa using hj⟩, rfl⟩)
    -- Step 4a: `ℓ'_q = ι (Xfrac (10 + q))` is algebraic over `Hq` via `(RF2A, SF2A)`!
    have hℓ_alg : IsAlgebraic Hq (ι (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13))) := by
      have heq_z : aeval ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13))] RF2A =
          emb25 (psi1 ⟨q.1 + 12, by omega⟩) *
            aeval ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13))] SF2A := by
        have h1 := hι_coord ⟨q.1 + 12, by omega⟩
        have hp : paramV13ACoord R8A S8A RF2A SF2A ⟨q.1 + 12, by omega⟩ =
            aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13)] RF2A /
            aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13)] SF2A := by
          fin_cases q <;> rfl
        rw [hp, map_div₀] at h1
        have ha (P : MvPolynomial (Fin 2) K) :
            ι (aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13)] P) =
              aeval ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13))] P := by
          rw [← AlgHom.comp_apply, comp_aeval]; congr 2; funext i; fin_cases i <;> rfl
        rw [ha RF2A, ha SF2A] at h1
        have hS0 : aeval ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13))] SF2A ≠ 0 := by
          have hinj : Function.Injective (![1, ⟨q.1 + 10, by omega⟩] : Fin 2 → Fin 13) := by
            fin_cases q
            · exact (by decide : Function.Injective (![1, 10] : Fin 2 → Fin 13))
            · exact (by decide : Function.Injective (![1, 11] : Fin 2 → Fin 13))
            · exact (by decide : Function.Injective (![1, 12] : Fin 2 → Fin 13))
          intro hz; exact hSF2A (hι_indep (![1, ⟨q.1 + 10, by omega⟩] : Fin 2 → Fin 13) hinj SF2A (by
            simpa [show (fun i : Fin 2 ↦ ι (Xfrac (K := K) ((![1, ⟨q.1 + 10, by omega⟩] : Fin 2 → Fin 13) i))) =
              ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13))] by
                funext i; fin_cases i <;> rfl] using hz))
        exact (div_eq_iff hS0).mp h1
      have h1_mem : ι (Xfrac (K := K) (1 : Fin 13)) ∈ Hq := by
        have h := hdir_mem 4 (by decide) (by decide)
        simpa [show lam8V13Args q 4 = 1 by fin_cases q <;> decide] using h
      have hz_mem : emb25 (psi1 ⟨q.1 + 12, by omega⟩) ∈ Hq := by
        rw [hpsi1_lag q]; exact hmemHq (zppLagDef_mem_coordField RF3 SF3 q)
      refine isAlgebraic_slot_of_rational_eq Hq RF2A SF2A hSF2A 1 hdlA
        ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13))]
        (emb25 (psi1 ⟨q.1 + 12, by omega⟩))
        (fun j hj ↦ by fin_cases j; exact h1_mem; exact (hj rfl).elim) hz_mem heq_z ?_
      intro F hF
      let e1 : {j : Fin 2 // j ≠ 1} ≃ Fin 1 :=
        { toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨0, by decide⟩
          left_inv := fun ⟨j, hj⟩ ↦ by ext; fin_cases j; rfl; exact (hj rfl).elim
          right_inv := fun i ↦ by fin_cases i; rfl }
      have h0 : aeval (fun _ : Fin 1 ↦ ι (Xfrac (K := K) (1 : Fin 13))) (rename e1 F) = 0 := by
        rw [aeval_rename]
        have heq_fn : (fun _ : Fin 1 ↦ ι (Xfrac (K := K) (1 : Fin 13))) ∘ e1 =
            fun v : {j : Fin 2 // j ≠ 1} ↦ (![ι (Xfrac (K := K) (1 : Fin 13)),
              ι (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13))] v.1) := by
          funext ⟨j, hj⟩; fin_cases j; rfl; exact (hj rfl).elim
        rw [heq_fn]; exact hF
      exact rename_injective e1 e1.injective
        ((hι_indep (fun _ : Fin 1 ↦ (1 : Fin 13)) (fun a b _ ↦ Subsingleton.elim a b) _ h0).trans (map_zero _).symm)
    -- Step 4b: `β' = ι (Xfrac 9)` is algebraic over `Hq(ℓ'_q)` via `(R8A, S8A)` (Astra's repair!), hence over `Hq`!
    let Hq' : IntermediateField Hq E :=
      IntermediateField.adjoin Hq ({ι (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13))} : Set E)
    let Hq'K : IntermediateField K E := Hq'.restrictScalars K
    have hβ_Hq' : IsAlgebraic Hq' (ι (Xfrac (K := K) (9 : Fin 13))) := by
      have harg0 : ι (Xfrac (K := K) (lam8V13Args q 0)) = ι (Xfrac (K := K) (9 : Fin 13)) := by
        fin_cases q <;> rfl
      rw [← harg0]
      have heq_lam : aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args q i))) R8A =
          emb25 (psi1 ⟨q.1 + 5, by omega⟩) *
            aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args q i))) S8A := by
        have h1 := hι_coord ⟨q.1 + 5, by omega⟩
        have hp : paramV13ACoord R8A S8A RF2A SF2A ⟨q.1 + 5, by omega⟩ =
            aeval (fun i ↦ Xfrac (K := K) (lam8V13Args q i)) R8A /
            aeval (fun i ↦ Xfrac (K := K) (lam8V13Args q i)) S8A := by
          fin_cases q <;> rfl
        rw [hp, map_div₀] at h1
        have ha (P : MvPolynomial (Fin 8) K) :
            ι (aeval (fun i ↦ Xfrac (K := K) (lam8V13Args q i)) P) =
              aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args q i))) P := by
          rw [← AlgHom.comp_apply, comp_aeval]
        rw [ha R8A, ha S8A] at h1
        have hS0 : aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args q i))) S8A ≠ 0 :=
          fun hz ↦ hS8A (hι_indep (lam8V13Args q) (lam8V13Args_injective q) S8A hz)
        exact (div_eq_iff hS0).mp h1
      have hlam_mem : emb25 (psi1 ⟨q.1 + 5, by omega⟩) ∈ Hq'K := by
        have hp : psi1 ⟨q.1 + 5, by omega⟩ = yZPP (f0Private q.succ) := by
          have hu : upper26Direct 1 ⟨q.1 + 5, by omega⟩ = f0Private q.succ := by fin_cases q <;> rfl
          simp only [psi1, upperFaceCoord, show (⟨q.1 + 5, by omega⟩ : Fin 15).1 < 11 by dsimp; omega, ↓reduceDIte, hu]
        rw [hp]
        exact Hq'.algebraMap_mem ⟨_, hmemHq (zppPrivate_mem_coordField Q R9 S9 RF3 SF3 q)⟩
      refine isAlgebraic_slot_of_rational_eq Hq'K R8A S8A hS8A 0 hdbA
        (fun i ↦ ι (Xfrac (K := K) (lam8V13Args q i)))
        (emb25 (psi1 ⟨q.1 + 5, by omega⟩))
        (fun i hi ↦ ?_) hlam_mem heq_lam ?_
      · by_cases hi5 : i = 5
        · subst hi5
          have h5 : lam8V13Args q 5 = ⟨q.1 + 10, by omega⟩ := by fin_cases q <;> rfl
          rw [h5]; exact IntermediateField.subset_adjoin Hq _ (Set.mem_singleton _)
        · exact Hq'.algebraMap_mem ⟨_, hdir_mem i hi hi5⟩
      · intro F hF
        let e7 : {j : Fin 8 // j ≠ 0} ≃ Fin 7 :=
          { toFun := fun ⟨j, hj⟩ ↦ ⟨j.1 - 1, by have := j.isLt; have := Fin.val_ne_of_ne hj; omega⟩
            invFun := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
            left_inv := fun ⟨j, hj⟩ ↦ by ext; simp; have := Fin.val_ne_of_ne hj; omega
            right_inv := fun k ↦ by ext; simp }
        have h0 : aeval (fun k : Fin 7 ↦ ι (Xfrac (K := K) (lam8V13Args q k.succ))) (rename e7 F) = 0 := by
          rw [aeval_rename]
          have heq_fn : (fun k : Fin 7 ↦ ι (Xfrac (K := K) (lam8V13Args q k.succ))) ∘ e7 =
              fun v : {j : Fin 8 // j ≠ 0} ↦ ι (Xfrac (K := K) (lam8V13Args q v.1)) := by
            funext ⟨j, hj⟩
            exact congrArg (fun v : Fin 8 ↦ ι (Xfrac (K := K) (lam8V13Args q v)))
              (congrArg Subtype.val (e7.left_inv ⟨j, hj⟩))
          rw [heq_fn]; exact hF
        have hinj7 : Function.Injective (fun k : Fin 7 ↦ lam8V13Args q k.succ) :=
          (lam8V13Args_injective q).comp (Fin.succ_injective 7)
        exact rename_injective e7 e7.injective ((hι_indep _ hinj7 _ h0).trans (map_zero _).symm)
    -- Combine `Hq ⊆ Hq'` (finite-dimensional by `hℓ_alg`) and `β'` algebraic over `Hq'`!
    have : FiniteDimensional Hq Hq' := IntermediateField.adjoin.finiteDimensional hℓ_alg.isIntegral
    have : Algebra.IsIntegral Hq Hq' := Algebra.IsIntegral.of_finite Hq Hq'
    have hβ_Hq : IsAlgebraic Hq (ι (Xfrac (K := K) (9 : Fin 13))) :=
      (isIntegral_trans (R := Hq) (A := Hq') (ι (Xfrac (K := K) (9 : Fin 13))) hβ_Hq'.isIntegral).isAlgebraic
    exact isAlgebraic_coordField_map_of_isAlgebraic (zppSset q : Set (Fin 25)) _ hβ_Hq
  -- 5. Apply F3 (`algebraic_coordinate_intersection`) to get `β'` algebraic over `zppSinter`!
  have hβ_inter : IsAlgebraic (coordinateField (K := K) (zppSinter : Set (Fin 25)))
      (ι (Xfrac (K := K) (9 : Fin 13))) := by
    rw [← zppSinter_eq]
    exact algebraic_coordinate_intersection (fun q : Fin 3 ↦ (zppSset q : Set (Fin 25))) _ hβ_alg
  -- 6. Deduce `yZPP 24 = psi1 5 = ι (paramV13ACoord 5)` is algebraic over `coordinateField zppSfin2`!
  have hy24_alg : IsAlgebraic (coordinateField (K := K) (zppSfin2 : Set (Fin 25))) (emb25 (yZPP 24)) := by
    let Hfin := (coordinateField (K := K) (zppSfin2 : Set (Fin 25))).map emb25
    have hmemHfin {z : FractionRing (MvPolynomial (Fin 25) K)}
        (hz : z ∈ coordinateField (K := K) (zppSfin2 : Set (Fin 25))) : emb25 z ∈ Hfin :=
      ⟨z, hz, rfl⟩
    have hβ_Hfin : IsAlgebraic Hfin (ι (Xfrac (K := K) (9 : Fin 13))) := by
      have hle : coordinateField (K := K) (zppSinter : Set (Fin 25)) ≤
          coordinateField (K := K) (zppSfin2 : Set (Fin 25)) := by
        apply IntermediateField.adjoin_le_iff.mpr
        rintro _ ⟨⟨j, hj⟩, rfl⟩
        exact IntermediateField.subset_adjoin K _ ⟨⟨j, Finset.mem_coe.mpr (zppSinter_subset_Sfin2 (Finset.mem_coe.mp hj))⟩, rfl⟩
      have h1 : IsAlgebraic (coordinateField (K := K) (zppSfin2 : Set (Fin 25)))
          (ι (Xfrac (K := K) (9 : Fin 13))) :=
        hβ_inter.ringHom_of_comp_eq (IntermediateField.inclusion hle).toRingHom (RingHom.id E)
          (IntermediateField.inclusion_injective hle) (by ext a; rfl)
      obtain ⟨P, hP0, hPr⟩ := h1
      let fwd : coordinateField (K := K) (zppSfin2 : Set (Fin 25)) →+* Hfin :=
        { toFun := fun z ↦ ⟨emb25 z.1, z.1, z.2, rfl⟩
          map_one' := Subtype.ext (map_one emb25)
          map_mul' := fun a b ↦ Subtype.ext (map_mul emb25 a.1 b.1)
          map_zero' := Subtype.ext (map_zero emb25)
          map_add' := fun a b ↦ Subtype.ext (map_add emb25 a.1 b.1) }
      refine ⟨P.map fwd, Polynomial.map_ne_zero hP0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hPr
    have hℓ2_Hfin : IsAlgebraic Hfin (ι (Xfrac (K := K) (10 : Fin 13))) := by
      -- Same `(RF2A, SF2A)` equation for `q = 0`, using `1, 10, 11 ∈ zppSfin2`!
      have heq_z : aeval ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (10 : Fin 13))] RF2A =
          emb25 (psi1 12) * aeval ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (10 : Fin 13))] SF2A := by
        have h1 : ι (aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] RF2A /
            aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] SF2A) = emb25 (psi1 12) :=
          hι_coord 12
        rw [map_div₀] at h1
        have ha (P : MvPolynomial (Fin 2) K) :
            ι (aeval ![Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] P) =
              aeval ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (10 : Fin 13))] P := by
          rw [← AlgHom.comp_apply, comp_aeval]; congr 2; funext i; fin_cases i <;> rfl
        rw [ha RF2A, ha SF2A] at h1
        have hS0 : aeval ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (10 : Fin 13))] SF2A ≠ 0 := by
          intro hz; exact hSF2A (hι_indep (![1, 10] : Fin 2 → Fin 13) (by decide) SF2A (by
            simpa [show (fun i : Fin 2 ↦ ι (Xfrac (K := K) ((![1, 10] : Fin 2 → Fin 13) i))) =
              ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (10 : Fin 13))] by
                funext i; fin_cases i <;> rfl] using hz))
        exact (div_eq_iff hS0).mp h1
      have h1_mem : ι (Xfrac (K := K) (1 : Fin 13)) ∈ Hfin := by
        have h : ι (Xfrac (K := K) (1 : Fin 13)) = emb25 (psi1 1) := hι_coord 1
        have hp : psi1 1 = Xfrac (K := K) (1 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        rw [h, hp]
        exact hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨1, by decide⟩, rfl⟩)
      have hz2_mem : emb25 (psi1 12) ∈ Hfin := by
        rw [show (12 : Fin 15) = ⟨(0 : Fin 3).1 + 12, by omega⟩ from rfl, hpsi1_lag 0]
        simp only [zppLagDef, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, evalF3]
        have hm : ∀ i : Fin 3, (![Xfrac (K := K) (10 : Fin 25), Xfrac (K := K) (1 : Fin 25),
            Xfrac (K := K) (11 : Fin 25)] i) ∈ coordinateField (K := K) (zppSfin2 : Set (Fin 25)) := fun i ↦ by
          fin_cases i <;> exact IntermediateField.subset_adjoin K _ ⟨⟨_, by decide⟩, rfl⟩
        exact hmemHfin ((coordinateField _).div_mem
          (aeval_mem_intermediateField _ _ hm RF3) (aeval_mem_intermediateField _ _ hm SF3))
      refine isAlgebraic_slot_of_rational_eq Hfin RF2A SF2A hSF2A 1 hdlA
        ![ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (10 : Fin 13))] (emb25 (psi1 12))
        (fun j hj ↦ by fin_cases j; exact h1_mem; exact (hj rfl).elim) hz2_mem heq_z ?_
      intro F hF
      let e1 : {j : Fin 2 // j ≠ 1} ≃ Fin 1 :=
        { toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨0, by decide⟩
          left_inv := fun ⟨j, hj⟩ ↦ by ext; fin_cases j; rfl; exact (hj rfl).elim
          right_inv := fun i ↦ by fin_cases i; rfl }
      have h0 : aeval (fun _ : Fin 1 ↦ ι (Xfrac (K := K) (1 : Fin 13))) (rename e1 F) = 0 := by
        rw [aeval_rename]
        have heq_fn : (fun _ : Fin 1 ↦ ι (Xfrac (K := K) (1 : Fin 13))) ∘ e1 =
            fun v : {j : Fin 2 // j ≠ 1} ↦ (![ι (Xfrac (K := K) (1 : Fin 13)),
              ι (Xfrac (K := K) (10 : Fin 13))] v.1) := by
          funext ⟨j, hj⟩; fin_cases j; rfl; exact (hj rfl).elim
        rw [heq_fn]; exact hF
      exact rename_injective e1 e1.injective
        ((hι_indep (fun _ : Fin 1 ↦ (1 : Fin 13)) (fun a b _ ↦ Subsingleton.elim a b) _ h0).trans (map_zero _).symm)
    -- Every argument of `lam8V13Args 0` is integral over `Hfin`!
    have harg_int : ∀ i : Fin 8, IsIntegral Hfin (ι (Xfrac (K := K) (lam8V13Args 0 i))) := by
      intro i
      fin_cases i
      · exact hβ_Hfin.isIntegral
      · have h : ι (Xfrac (K := K) (0 : Fin 13)) = emb25 (psi1 0) := hι_coord 0
        have hp : psi1 0 = Xfrac (K := K) (15 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (0 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨15, by decide⟩, rfl⟩)⟩ : Hfin))
      · have h : ι (Xfrac (K := K) (4 : Fin 13)) = emb25 (psi1 4) := hι_coord 4
        have hp : psi1 4 = Xfrac (K := K) (21 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (4 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨21, by decide⟩, rfl⟩)⟩ : Hfin))
      · have h : ι (Xfrac (K := K) (3 : Fin 13)) = emb25 (psi1 3) := hι_coord 3
        have hp : psi1 3 = Xfrac (K := K) (20 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (3 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨20, by decide⟩, rfl⟩)⟩ : Hfin))
      · have h : ι (Xfrac (K := K) (1 : Fin 13)) = emb25 (psi1 1) := hι_coord 1
        have hp : psi1 1 = Xfrac (K := K) (1 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (1 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨1, by decide⟩, rfl⟩)⟩ : Hfin))
      · exact hℓ2_Hfin.isIntegral
      · have h : ι (Xfrac (K := K) (5 : Fin 13)) = emb25 (psi1 8) := hι_coord 8
        have hp : psi1 8 = Xfrac (K := K) (5 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (5 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨5, by decide⟩, rfl⟩)⟩ : Hfin))
      · have h : ι (Xfrac (K := K) (6 : Fin 13)) = emb25 (psi1 9) := hι_coord 9
        have hp : psi1 9 = Xfrac (K := K) (6 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (6 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨6, by decide⟩, rfl⟩)⟩ : Hfin))
    have hpoly_int (P : MvPolynomial (Fin 8) K) :
        IsIntegral Hfin (aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args 0 i))) P) := by
      induction P using MvPolynomial.induction_on with
      | C a =>
        rw [aeval_C]; exact isIntegral_algebraMap (x := (⟨algebraMap K E a, Hfin.algebraMap_mem a⟩ : Hfin))
      | add p q hp hq => rw [map_add]; exact hp.add hq
      | mul_X p i ih => rw [map_mul, aeval_X]; exact ih.mul (harg_int i)
    have h24_eq : emb25 (yZPP 24) =
        aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args 0 i))) R8A /
        aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args 0 i))) S8A := by
      have hp5 : psi1 5 = yZPP 24 := by simp [psi1, upperFaceCoord, upper26Direct]
      have h5 : ι (aeval (fun i ↦ Xfrac (K := K) (lam8V13Args 0 i)) R8A /
          aeval (fun i ↦ Xfrac (K := K) (lam8V13Args 0 i)) S8A) = emb25 (psi1 5) := hι_coord 5
      rw [← hp5, ← h5, map_div₀]
      have ha (P : MvPolynomial (Fin 8) K) :
          ι (aeval (fun i ↦ Xfrac (K := K) (lam8V13Args 0 i)) P) =
            aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args 0 i))) P := by
        rw [← AlgHom.comp_apply, comp_aeval]
      rw [ha R8A, ha S8A]
    have h24_Hfin : IsAlgebraic Hfin (emb25 (yZPP 24)) := by
      rw [h24_eq, div_eq_mul_inv]
      exact ((hpoly_int R8A).mul (isAlgebraic_iff_isIntegral.mp (hpoly_int S8A).isAlgebraic.inv)).isAlgebraic
    exact isAlgebraic_coordField_map_of_isAlgebraic (zppSfin2 : Set (Fin 25)) _ h24_Hfin
  -- 7. Contradict `(F1)` at slot `5` (`24 = y₃₄`) via strictly lower-triangular `15×15` Jacobian of `u2`!
  refine zpp_false_of_y24_alg_Sfin2 hMA hI hFull hy24_alg ?_
  let u2 : Fin 15 → FractionRing (MvPolynomial (Fin 25) K) :=
    update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col 2 r)) 11 (zppLagDef RF3 SF3 1)
  let perm15 : Fin 15 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 11, 12]
  let cols15 : Fin 15 → Fin 25 := ![14, 0, 15, 17, 18, 24, 21, 20, 4, 3, 1, 5, 6, 11, 9]
  have hperm_inj : Function.Injective perm15 := by decide
  have hcols_inj : Function.Injective cols15 := by decide
  let J : Matrix (Fin 15) (Fin 15) (FractionRing (MvPolynomial (Fin 25) K)) :=
    Matrix.of fun i j ↦ fracDeriv (cols15 j) (u2 (perm15 i))
  have hfree13 : ∀ i : Fin 15, i.1 < 13 → u2 (perm15 i) = Xfrac (K := K) (cols15 i) := by
    intro i hi
    fin_cases i <;> first
      | (simp at hi; done)
      | (simp [u2, perm15, cols15, Function.update_of_ne, zppNonPriv, zppFreeIdx, f0PartIdx, low26Col])
  have hz2_ren : u2 11 =
      algebraMap (MvPolynomial (Fin 25) K) _ (rename ![10, 1, 11] RF3) /
      algebraMap (MvPolynomial (Fin 25) K) _ (rename ![10, 1, 11] SF3) := by
    simp only [u2, update_self, zppLagDef, Fin.val_one, one_ne_zero, ↓reduceDIte, evalF3]
    rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
    congr 1 <;> (congr 2; funext i; fin_cases i <;> rfl)
  have hlam2_ren : u2 12 =
      algebraMap (MvPolynomial (Fin 25) K) _ (rename (Fin.castLE (by omega) ∘ lam9V14Args 0) R9) /
      algebraMap (MvPolynomial (Fin 25) K) _ (rename (Fin.castLE (by omega) ∘ lam9V14Args 0) S9) := by
    simp only [u2, Function.update_of_ne (by decide : (12 : Fin 15) ≠ 11),
      show low26Col 2 12 = f0Direct 5 by decide, zppNonPriv,
      show zppFreeIdx (f0Direct 5) = none by decide,
      show (f0PartIdx (f0Direct 5)).1 = 5 by decide, show (5 : ℕ) < 8 by omega, ↓reduceDIte, evalLam9]
    rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]; rfl
  have htri : J.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    by_cases hi13 : i.1 < 13
    · simp only [J, Matrix.of_apply, hfree13 i hi13, Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (hcols_inj.ne (ne_of_lt hlt)), map_zero]
    · have hi : i = 13 := by have := j.isLt; omega
      have hj : j = 14 := by ext; omega
      subst hi; subst hj
      rw [show J 13 14 = fracDeriv 9 (u2 11) from rfl, hz2_ren]
      have hSF : rename (![10, 1, 11] : Fin 3 → Fin 25) SF3 ≠ 0 := fun h0 ↦
        hSF3_ne (rename_injective _ (by decide) (h0.trans (map_zero _).symm))
      exact fracDeriv_rename_frac_eq_zero_of_notMem _ hSF 9 fun t ↦ by fin_cases t <;> decide
  have hdet : J.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular J htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hi13 : i.1 < 13
    · simp [J, hfree13 i hi13, Xfrac, fracDeriv_algebraMap, pderiv_X]
    · have hic : i = 13 ∨ i = 14 := by omega
      rcases hic with rfl | rfl
      · rw [show J 13 13 = fracDeriv 11 (u2 11) from rfl, hz2_ren]
        intro hd; exact hFl3 ((fracDeriv_rename_frac_eq_zero_iff (![10, 1, 11] : Fin 3 → Fin 25) (by decide) hSF3_ne 2).mp hd)
      · rw [show J 14 14 = fracDeriv 9 (u2 12) from rfl, hlam2_ren]
        have hinj : Function.Injective (Fin.castLE (by omega : 14 ≤ 25) ∘ lam9V14Args 0) :=
          (Fin.castLE_injective _).comp (lam9V14Args_injective 0)
        intro hd; exact hlam9_b ((fracDeriv_rename_frac_eq_zero_iff _ hinj hS9_ne 0).mp hd)
  intro F hF
  let e15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective perm15 ((Finite.injective_iff_bijective).mp hperm_inj)
  have hF' : aeval (u2 ∘ perm15) (rename e15.symm F) = 0 := by
    rw [aeval_rename]
    have hcomp : (u2 ∘ perm15) ∘ e15.symm = u2 := funext fun r ↦ congrArg u2 (e15.apply_symm_apply r)
    rw [hcomp]; exact hF
  have h0 := algIndep_of_jacobian_det_ne_zero (u2 ∘ perm15) cols15 hdet _ hF'
  exact rename_injective e15.symm e15.symm.injective (h0.trans (map_zero _).symm)

end SubcaseA

/-! ## Section 5: Subcase B (`Λ*_b = 0 ∧ det2_D ≠ 0`) — Unconditional Exclusion -/

section SubcaseB

/-- Embedding of `(s₀, w₀₁, l₁)` into 8-variable `Λ*_B` (`0=s₀, 1=s₁, 2=w₁₃, 3=w₁₂, 4=w₀₁, 5=l₁, 6=l₂, 7=l₃`). -/
def f3In8B : Fin 3 → Fin 8 := ![0, 4, 5]

theorem f3In8B_injective : Function.Injective f3In8B := by decide

/-- `2×2` Jacobian determinant in 8 variables `K(8)` (after dropping `b`). -/
def det2_8B (R8B S8B : MvPolynomial (Fin 8) K) (RF3 SF3 : MvPolynomial (Fin 3) K) :
    FractionRing (MvPolynomial (Fin 8) K) :=
  let lam8 := algebraMap (MvPolynomial (Fin 8) K) _ R8B / algebraMap (MvPolynomial (Fin 8) K) _ S8B
  let f3_8 := algebraMap (MvPolynomial (Fin 8) K) _ (rename f3In8B RF3) /
    algebraMap (MvPolynomial (Fin 8) K) _ (rename f3In8B SF3)
  fracDeriv 0 lam8 * fracDeriv 5 f3_8 - fracDeriv 5 lam8 * fracDeriv 0 f3_8

/-- Coordinates of `paramV13B : K[15] →ₐ[K] K(13)` (dropping unused `β`, keeping `9 = σ`, `10..12 = ℓ₂..ℓ₄`). -/
def paramV13BCoord (R8B S8B : MvPolynomial (Fin 8) K) (RF3 SF3 : MvPolynomial (Fin 3) K)
    (r : Fin 15) : FractionRing (MvPolynomial (Fin 13) K) :=
  match r.1 with
  | 0 => Xfrac 0
  | 1 => Xfrac 1
  | 2 => Xfrac 2
  | 3 => Xfrac 3
  | 4 => Xfrac 4
  | 5 => aeval (fun i ↦ Xfrac (lam8V13Args 0 i)) R8B / aeval (fun i ↦ Xfrac (lam8V13Args 0 i)) S8B
  | 6 => aeval (fun i ↦ Xfrac (lam8V13Args 1 i)) R8B / aeval (fun i ↦ Xfrac (lam8V13Args 1 i)) S8B
  | 7 => aeval (fun i ↦ Xfrac (lam8V13Args 2 i)) R8B / aeval (fun i ↦ Xfrac (lam8V13Args 2 i)) S8B
  | 8 => Xfrac 5
  | 9 => Xfrac 6
  | 10 => Xfrac 7
  | 11 => Xfrac 8
  | 12 => evalF3 RF3 SF3 (Xfrac 9) (Xfrac 1) (Xfrac 10)
  | 13 => evalF3 RF3 SF3 (Xfrac 9) (Xfrac 1) (Xfrac 11)
  | _ => evalF3 RF3 SF3 (Xfrac 9) (Xfrac 1) (Xfrac 12)

def paramV13B (R8B S8B : MvPolynomial (Fin 8) K) (RF3 SF3 : MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 15) K →ₐ[K] FractionRing (MvPolynomial (Fin 13) K) :=
  aeval (paramV13BCoord R8B S8B RF3 SF3)

/-- **One-shot `8×8` algebraicity lemma in `K(8)` (independent of `q`!):**
if `det2_8B ≠ 0`, then `Xfrac 0` (`s₀`) is algebraic over
`adjoin K {X 1, X 2, X 3, X 4, X 6, X 7, lam8B, f3_8B}`! -/
private theorem isAlgebraic_s0_of_det2_8B [CharZero K]
    {R8B S8B : MvPolynomial (Fin 8) K} (hS8B : S8B ≠ 0)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3 : SF3 ≠ 0)
    (hdet2 : det2_8B R8B S8B RF3 SF3 ≠ 0) :
    let lam8 : FractionRing (MvPolynomial (Fin 8) K) :=
      algebraMap (MvPolynomial (Fin 8) K) _ R8B / algebraMap (MvPolynomial (Fin 8) K) _ S8B
    let f3_8 : FractionRing (MvPolynomial (Fin 8) K) :=
      algebraMap (MvPolynomial (Fin 8) K) _ (rename f3In8B RF3) /
      algebraMap (MvPolynomial (Fin 8) K) _ (rename f3In8B SF3)
    let w8 : Fin 8 → FractionRing (MvPolynomial (Fin 8) K) :=
      ![Xfrac 1, Xfrac 2, Xfrac 3, Xfrac 4, Xfrac 6, Xfrac 7, lam8, f3_8]
    IsAlgebraic (IntermediateField.adjoin K (Set.range w8)) (Xfrac (K := K) (0 : Fin 8)) := by
  intro lam8 f3_8 w8
  let cols8 : Fin 8 → Fin 8 := ![1, 2, 3, 4, 6, 7, 0, 5]
  have hcols_inj : Function.Injective cols8 := by decide
  let J : Matrix (Fin 8) (Fin 8) (FractionRing (MvPolynomial (Fin 8) K)) :=
    Matrix.of fun i j ↦ fracDeriv (cols8 j) (w8 i)
  have hdet : J.det ≠ 0 := by
    have hI : ∀ (i : Fin 6) (j : Fin 8), J ⟨i.1, by omega⟩ j = if j.1 = i.1 then 1 else 0 := by
      intro i j
      have hw : w8 ⟨i.1, by omega⟩ = Xfrac (K := K) (cols8 ⟨i.1, by omega⟩) := by fin_cases i <;> rfl
      simp only [J, Matrix.of_apply, hw, Xfrac, fracDeriv_algebraMap, pderiv_X]
      by_cases hij : j.1 = i.1
      · rw [show j = ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩ from Fin.ext hij]; simp
      · have hne : cols8 ⟨i.1, by omega⟩ ≠ cols8 j := hcols_inj.ne (fun h ↦ hij (congrArg Fin.val h).symm)
        rw [Pi.single_eq_of_ne hne, map_zero]; simp [hij]
    rw [det_id_block2 J hI]
    exact hdet2
  have _ := hS8B; have _ := hSF3
  exact isAlgebraic_of_algIndep_fin w8 (algIndep_of_jacobian_det_ne_zero w8 cols8 hdet) (Xfrac 0)

/-- `paramV13B` has a nonsingular `13×13` block-lower-triangular Jacobian (`det = (F3_{l0})² * det2_8B ≠ 0`),
hence `ker(paramV13B)` has height `≤ 2` and every `Xfrac j` is algebraic over `im(paramV13B)`! -/
private theorem paramV13B_rank13 [CharZero K]
    {R8B S8B : MvPolynomial (Fin 8) K} (hS8B : S8B ≠ 0)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3 : SF3 ≠ 0)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    (hdet2 : det2_8B R8B S8B RF3 SF3 ≠ 0) :
    (RingHom.ker (paramV13B R8B S8B RF3 SF3).toRingHom).height ≤ 2 ∧
    (∀ j : Fin 13,
      IsAlgebraic (IntermediateField.adjoin K (Set.range fun r : Fin 15 ↦ paramV13B R8B S8B RF3 SF3 (X r)))
        (Xfrac (K := K) j)) := by
  let rows13 : Fin 13 → Fin 15 := ![0, 1, 2, 3, 4, 8, 9, 10, 11, 5, 12, 13, 14]
  let cols13 : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  have hrows_inj : Function.Injective rows13 := by decide
  let u13 : Fin 13 → FractionRing (MvPolynomial (Fin 13) K) :=
    fun i ↦ paramV13BCoord R8B S8B RF3 SF3 (rows13 i)
  have hlam2_ren : u13 9 =
      algebraMap (MvPolynomial (Fin 13) K) _ (rename (lam8V13Args 0) R8B) /
      algebraMap (MvPolynomial (Fin 13) K) _ (rename (lam8V13Args 0) S8B) := by
    simp only [u13, rows13, paramV13BCoord]; rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]; rfl
  have hF3_ren (k : Fin 3) : u13 ⟨k.1 + 10, by omega⟩ =
      algebraMap (MvPolynomial (Fin 13) K) _ (rename ![9, 1, ⟨k.1 + 10, by omega⟩] RF3) /
      algebraMap (MvPolynomial (Fin 13) K) _ (rename ![9, 1, ⟨k.1 + 10, by omega⟩] SF3) := by
    fin_cases k
    · change aeval ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] RF3 /
          aeval ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] SF3 =
        algebraMap (MvPolynomial (Fin 13) K) _ (rename ![9, 1, 10] RF3) /
          algebraMap (MvPolynomial (Fin 13) K) _ (rename ![9, 1, 10] SF3)
      rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
      have hfn : (fun i : Fin 3 ↦ Xfrac (K := K) ((![9, 1, 10] : Fin 3 → Fin 13) i)) =
          ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] := by
        funext i; fin_cases i <;> rfl
      rw [hfn]
    · change aeval ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (11 : Fin 13)] RF3 /
          aeval ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (11 : Fin 13)] SF3 =
        algebraMap (MvPolynomial (Fin 13) K) _ (rename ![9, 1, 11] RF3) /
          algebraMap (MvPolynomial (Fin 13) K) _ (rename ![9, 1, 11] SF3)
      rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
      have hfn : (fun i : Fin 3 ↦ Xfrac (K := K) ((![9, 1, 11] : Fin 3 → Fin 13) i)) =
          ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (11 : Fin 13)] := by
        funext i; fin_cases i <;> rfl
      rw [hfn]
    · change aeval ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (12 : Fin 13)] RF3 /
          aeval ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (12 : Fin 13)] SF3 =
        algebraMap (MvPolynomial (Fin 13) K) _ (rename ![9, 1, 12] RF3) /
          algebraMap (MvPolynomial (Fin 13) K) _ (rename ![9, 1, 12] SF3)
      rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
      have hfn : (fun i : Fin 3 ↦ Xfrac (K := K) ((![9, 1, 12] : Fin 3 → Fin 13) i)) =
          ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (12 : Fin 13)] := by
        funext i; fin_cases i <;> rfl
      rw [hfn]
  let J : Matrix (Fin 13) (Fin 13) (FractionRing (MvPolynomial (Fin 13) K)) :=
    Matrix.of fun i j ↦ fracDeriv (cols13 j) (u13 i)
  -- Peel off cols 12 (`ℓ₄`) and 11 (`ℓ₃`), then apply `det_id_block2` on `Fin 11` (`n = 9`)!
  have hcol12 : ∀ i : Fin 12, J i.castSucc (Fin.last 12) = 0 := by
    intro i
    by_cases hi9 : i.1 < 9
    · have hu : u13 i.castSucc = Xfrac (K := K) i.castSucc := by fin_cases i <;> first | rfl | (simp at hi9)
      simp only [J, Matrix.of_apply, cols13, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega), map_zero]
    · have hic : i = 9 ∨ i = 10 ∨ i = 11 := by omega
      rcases hic with rfl | rfl | rfl
      · rw [show J (9 : Fin 12).castSucc (Fin.last 12) = fracDeriv 12 (u13 9) from rfl, hlam2_ren]
        have hS : rename (lam8V13Args 0) S8B ≠ 0 := fun h0 ↦
          hS8B (rename_injective _ (lam8V13Args_injective 0) (h0.trans (map_zero _).symm))
        exact fracDeriv_rename_frac_eq_zero_of_notMem _ hS 12 fun t ↦ by fin_cases t <;> decide
      · rw [show J (10 : Fin 12).castSucc (Fin.last 12) = fracDeriv 12 (u13 ⟨(0 : Fin 3).1 + 10, by omega⟩) from rfl, hF3_ren 0]
        have hS : rename (![9, 1, 10] : Fin 3 → Fin 13) SF3 ≠ 0 := fun h0 ↦
          hSF3 (rename_injective _ (by decide) (h0.trans (map_zero _).symm))
        exact fracDeriv_rename_frac_eq_zero_of_notMem _ hS 12 fun t ↦ by fin_cases t <;> decide
      · rw [show J (11 : Fin 12).castSucc (Fin.last 12) = fracDeriv 12 (u13 ⟨(1 : Fin 3).1 + 10, by omega⟩) from rfl, hF3_ren 1]
        have hS : rename (![9, 1, 11] : Fin 3 → Fin 13) SF3 ≠ 0 := fun h0 ↦
          hSF3 (rename_injective _ (by decide) (h0.trans (map_zero _).symm))
        exact fracDeriv_rename_frac_eq_zero_of_notMem _ hS 12 fun t ↦ by fin_cases t <;> decide
  let J12 := J.submatrix Fin.castSucc Fin.castSucc
  have hcol11 : ∀ i : Fin 11, J12 i.castSucc (Fin.last 11) = 0 := by
    intro i
    by_cases hi9 : i.1 < 9
    · have hu : u13 i.castSucc.castSucc = Xfrac (K := K) i.castSucc.castSucc := by
        fin_cases i <;> first | rfl | (simp at hi9)
      simp only [J12, J, Matrix.submatrix_apply, Matrix.of_apply, cols13, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega), map_zero]
    · have hic : i = 9 ∨ i = 10 := by omega
      rcases hic with rfl | rfl
      · rw [show J12 (9 : Fin 11).castSucc (Fin.last 11) = fracDeriv 11 (u13 9) from rfl, hlam2_ren]
        have hS : rename (lam8V13Args 0) S8B ≠ 0 := fun h0 ↦
          hS8B (rename_injective _ (lam8V13Args_injective 0) (h0.trans (map_zero _).symm))
        exact fracDeriv_rename_frac_eq_zero_of_notMem _ hS 11 fun t ↦ by fin_cases t <;> decide
      · rw [show J12 (10 : Fin 11).castSucc (Fin.last 11) = fracDeriv 11 (u13 ⟨(0 : Fin 3).1 + 10, by omega⟩) from rfl, hF3_ren 0]
        have hS : rename (![9, 1, 10] : Fin 3 → Fin 13) SF3 ≠ 0 := fun h0 ↦
          hSF3 (rename_injective _ (by decide) (h0.trans (map_zero _).symm))
        exact fracDeriv_rename_frac_eq_zero_of_notMem _ hS 11 fun t ↦ by fin_cases t <;> decide
  let J11 := J12.submatrix Fin.castSucc Fin.castSucc
  have hI9 : ∀ (i : Fin 9) (j : Fin 11), J11 ⟨i.1, by omega⟩ j = if j.1 = i.1 then 1 else 0 := by
    intro i j
    have hu : u13 ⟨i.1, by omega⟩ = Xfrac (K := K) ⟨i.1, by omega⟩ := by fin_cases i <;> rfl
    simp only [J11, J12, J, Matrix.submatrix_apply, Matrix.of_apply]
    have hc : cols13 j.castSucc.castSucc = ⟨j.1, by omega⟩ := by fin_cases j <;> rfl
    have hi_eq : (⟨i.1, by omega⟩ : Fin 11).castSucc.castSucc = ⟨i.1, by omega⟩ := rfl
    rw [hc, hi_eq, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
    by_cases hij : j.1 = i.1
    · rw [show (⟨j.1, by omega⟩ : Fin 13) = ⟨i.1, by omega⟩ by ext; exact hij]; simp [hij]
    · rw [Pi.single_eq_of_ne (fun h ↦ hij (congrArg Fin.val h).symm), map_zero]; simp [hij]
  -- Compute the `2×2` block determinant as `emb8 (det2_8B)`!
  let emb8 := liftAlgHomOfAlgIndep (fun i : Fin 8 ↦ Xfrac (K := K) (lam8V13Args 0 i)) (fun F hF ↦ by
    rw [← algebraMap_rename_eq_aeval] at hF
    exact rename_injective _ (lam8V13Args_injective 0)
      (by rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm)))
  have hdet11 : J11.det = emb8 (det2_8B R8B S8B RF3 SF3) := by
    rw [det_id_block2 J11 hI9]
    have hcompF : lam8V13Args 0 ∘ f3In8B = ![9, 1, 10] := by funext i; fin_cases i <;> rfl
    have hF3_eq : u13 10 =
        algebraMap (MvPolynomial (Fin 13) K) _ (rename (lam8V13Args 0) (rename f3In8B RF3)) /
        algebraMap (MvPolynomial (Fin 13) K) _ (rename (lam8V13Args 0) (rename f3In8B SF3)) := by
      rw [show (10 : Fin 13) = ⟨(0 : Fin 3).1 + 10, by omega⟩ from rfl, hF3_ren 0, rename_rename, rename_rename, hcompF]
      rw [show (![9, 1, ⟨(0 : Fin 3).1 + 10, by omega⟩] : Fin 3 → Fin 13) = ![9, 1, 10] by funext i; fin_cases i <;> rfl]
    have hS_f3 : rename f3In8B SF3 ≠ 0 := fun h0 ↦
      hSF3 (rename_injective f3In8B f3In8B_injective (h0.trans (map_zero _).symm))
    have h99 := fracDeriv_rename_frac_eq (lam8V13Args 0) (lam8V13Args_injective 0) R8B S8B hS8B 0
    have h910 := fracDeriv_rename_frac_eq (lam8V13Args 0) (lam8V13Args_injective 0) R8B S8B hS8B 5
    have h109 := fracDeriv_rename_frac_eq (lam8V13Args 0) (lam8V13Args_injective 0)
      (rename f3In8B RF3) (rename f3In8B SF3) hS_f3 0
    have h1010 := fracDeriv_rename_frac_eq (lam8V13Args 0) (lam8V13Args_injective 0)
      (rename f3In8B RF3) (rename f3In8B SF3) hS_f3 5
    change fracDeriv 9 (u13 9) * fracDeriv 10 (u13 10) - fracDeriv 10 (u13 9) * fracDeriv 9 (u13 10) = _
    rw [hlam2_ren, hF3_eq]
    rw [show (9 : Fin 13) = lam8V13Args 0 0 from rfl, show (10 : Fin 13) = lam8V13Args 0 5 from rfl]
    rw [h99, h910, h109, h1010, det2_8B, map_sub, map_mul, map_mul]
  have hdet : J.det ≠ 0 := by
    rw [det_last_col_single J hcol12, det_last_col_single J12 hcol11, hdet11]
    have h12 : J (Fin.last 12) (Fin.last 12) ≠ 0 := by
      rw [show J (Fin.last 12) (Fin.last 12) = fracDeriv 12 (u13 ⟨(2 : Fin 3).1 + 10, by omega⟩) from rfl, hF3_ren 2]
      intro hd; exact hFl3 ((fracDeriv_rename_frac_eq_zero_iff (![9, 1, 12] : Fin 3 → Fin 13) (by decide) hSF3 2).mp hd)
    have h11 : J12 (Fin.last 11) (Fin.last 11) ≠ 0 := by
      rw [show J12 (Fin.last 11) (Fin.last 11) = fracDeriv 11 (u13 ⟨(1 : Fin 3).1 + 10, by omega⟩) from rfl, hF3_ren 1]
      intro hd; exact hFl3 ((fracDeriv_rename_frac_eq_zero_iff (![9, 1, 11] : Fin 3 → Fin 13) (by decide) hSF3 2).mp hd)
    have h2 : emb8 (det2_8B R8B S8B RF3 SF3) ≠ 0 :=
      fun h0 ↦ hdet2 (emb8.toRingHom.injective (h0.trans (map_zero _).symm))
    exact mul_ne_zero h12 (mul_ne_zero h11 h2)
  have hindep := algIndep_of_jacobian_det_ne_zero u13 cols13 hdet
  refine ⟨?_, ?_⟩
  · let p : Ideal (MvPolynomial (Fin 15) K) := RingHom.ker (paramV13B R8B S8B RF3 SF3).toRingHom
    have : p.IsPrime := RingHom.ker_isPrime _
    let S13 : Finset (Fin 15) := Finset.univ.image rows13
    have hS13 : S13.card = 13 := by rw [Finset.card_image_of_injective _ hrows_inj, Finset.card_fin]
    have hle := height_le_card_compl_of_disjoint_subring S13 p (fun F hFp ↦ by
      let e13 : Fin 13 ≃ S13 := Equiv.ofBijective
        (fun i ↦ ⟨rows13 i, Finset.mem_image_of_mem rows13 (Finset.mem_univ i)⟩)
        ⟨fun i j h ↦ hrows_inj (congrArg Subtype.val h), fun ⟨r, hr⟩ ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr; exact ⟨i, Subtype.ext hi⟩⟩
      let F13 : MvPolynomial (Fin 13) K := rename e13.symm F
      have hcomp : rows13 ∘ e13.symm = Subtype.val :=
        funext fun r ↦ congrArg Subtype.val (e13.apply_symm_apply r)
      have h0 : aeval u13 F13 = 0 := by
        have h1 : rename rows13 F13 = rename Subtype.val F := by dsimp only [F13]; rw [rename_rename, hcomp]
        have h2 : paramV13B R8B S8B RF3 SF3 (rename rows13 F13) = 0 := by rw [h1]; exact hFp
        rw [paramV13B, aeval_rename] at h2; exact h2
      exact rename_injective e13.symm e13.symm.injective ((hindep F13 h0).trans (map_zero _).symm))
    rw [Fintype.card_fin, hS13] at hle; exact hle
  · intro j
    have halg13 := isAlgebraic_of_algIndep_fin u13 hindep (Xfrac (K := K) j)
    have hsub : IntermediateField.adjoin K (Set.range u13) ≤
        IntermediateField.adjoin K (Set.range fun r : Fin 15 ↦ paramV13B R8B S8B RF3 SF3 (X r)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin K _ ⟨rows13 i, by simp [paramV13B, u13]⟩
    exact isAlgebraic_of_le hsub halg13

/-- **Subcase B (`Λ*_b = 0 ∧ det2_D ≠ 0`) exclusion:** derives `False` unconditionally! -/
theorem false_of_caseII_det2_ne_zero [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3_ne : SF3 ≠ 0)
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    {R9 S9 : MvPolynomial (Fin 9) K}
    (hS9_eval : eval (lam9Pt x) S9 ≠ 0)
    (hR9_eval : eval (lam9Pt x) R9 / eval (lam9Pt x) S9 = x 3)
    (hdiag9 : rename (update (id : Fin 9 → Fin 9) 2 1) R9 =
      X 6 * rename (update (id : Fin 9 → Fin 9) 2 1) S9)
    (hlam9_z12 : ∀ q : Fin 3,
      let m := (0 : Fin 5).succAbove q.succ
      z12Coord Q RF3 SF3 (f0Private q.succ) =
        evalLam9 R9 S9 (fun i : Fin 9 ↦ Xfrac (K := K) (z12Low14 m (surv9Idx i))))
    (hA1_z12 : aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01A15 Q) = 0)
    (hB1_z12 : aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01B15 Q) = 0)
    (hpsi0_lag_z12 : ∀ q : Fin 4,
      upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨q.1 + 11, by omega⟩ = z12LagDef RF3 SF3 q)
    (hdz0_z12 : fracDeriv 11 (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11) ≠ 0)
    (hden23 : ∀ q : Fin 4,
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) :=
        update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))
          11 (z12LagDef RF3 SF3 q)
      aeval uq (revRootDen Q 11) ≠ 0)
    (hlam9_b0 : fracDeriv 0 (lam9Frac R9 S9) = 0)
    (hdet2 : det2_D R9 S9 RF3 SF3 ≠ 0) :
    False := by
  have hS9_ne : S9 ≠ 0 := fun h0 ↦ hS9_eval (by rw [h0, map_zero])
  -- 1. Drop slot `0` (`b`) from `(R9, S9)` → 8-variable `(R8B, S8B)`!
  let Keep8 : Finset (Fin 9) := {1, 2, 3, 4, 5, 6, 7, 8}
  let inv8 : Fin 9 → Option (Fin 8) := fun j ↦ if hj : j.1 = 0 then none else some ⟨j.1 - 1, by omega⟩
  have hspec8 : ∀ j : Fin 9, (j ∈ Keep8 ∧ ∃ i : Fin 8, inv8 j = some i ∧ Fin.succ i = j) ∨
      (j ∉ Keep8 ∧ inv8 j = none) := by decide
  let R8B := projectPoly Fin.succ inv8 (lam9Pt x) R9
  let S8B := projectPoly Fin.succ inv8 (lam9Pt x) S9
  have hR8_ren : rename Fin.succ R8B = evalKeep Keep8 (lam9Pt x) R9 :=
    rename_projectPoly_eq_evalKeep Keep8 Fin.succ inv8 hspec8 _ _
  have hS8_ren : rename Fin.succ S8B = evalKeep Keep8 (lam9Pt x) S9 :=
    rename_projectPoly_eq_evalKeep Keep8 Fin.succ inv8 hspec8 _ _
  have hcross8 : R9 * rename Fin.succ S8B = rename Fin.succ R8B * S9 := by
    rw [hR8_ren, hS8_ren]
    refine evalKeep_cross_eq Keep8 (lam9Pt x) R9 S9 hS9_ne fun j hj ↦ ?_
    have hj0 : j = 0 := by fin_cases j <;> first | rfl | exact (hj (by decide)).elim
    subst hj0; exact hlam9_b0
  have hS8B_ne : S8B ≠ 0 := by
    intro h0
    have hev : eval (lam9Pt x) (rename Fin.succ S8B) = 0 := by rw [h0, map_zero, map_zero]
    rw [hS8_ren, eval_evalKeep_self] at hev; exact hS9_eval hev
  -- Check `lam9Frac R9 S9 = emb8To9 (lam8B)` and `det2_8B ≠ 0`!
  let emb8To9 := liftAlgHomOfAlgIndep (fun i : Fin 8 ↦ Xfrac (K := K) i.succ) (fun F hF ↦ by
    rw [← algebraMap_rename_eq_aeval] at hF
    exact rename_injective Fin.succ (Fin.succ_injective 8)
      (by rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm)))
  have hlam9_eq8 : lam9Frac R9 S9 =
      algebraMap (MvPolynomial (Fin 9) K) _ (rename Fin.succ R8B) /
      algebraMap (MvPolynomial (Fin 9) K) _ (rename Fin.succ S8B) := by
    have hm1 : algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) S9 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hS9_ne)
    have hm2 : algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) (rename Fin.succ S8B) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
        fun h0 ↦ hS8B_ne (rename_injective Fin.succ (Fin.succ_injective 8) (h0.trans (map_zero _).symm)))
    rw [lam9Frac, div_eq_div_iff hm1 hm2, ← map_mul, ← map_mul, hcross8]
  have hdet2_8B : det2_8B R8B S8B RF3 SF3 ≠ 0 := by
    have hcomp : Fin.succ ∘ f3In8B = f3In9 := by funext i; fin_cases i <;> rfl
    have hS_f3 : rename f3In8B SF3 ≠ 0 := fun h0 ↦
      hSF3_ne (rename_injective f3In8B f3In8B_injective (h0.trans (map_zero _).symm))
    have h1 := fracDeriv_rename_frac_eq Fin.succ (Fin.succ_injective 8) R8B S8B hS8B_ne 0
    have h6 := fracDeriv_rename_frac_eq Fin.succ (Fin.succ_injective 8) R8B S8B hS8B_ne 5
    have hf1 := fracDeriv_rename_frac_eq Fin.succ (Fin.succ_injective 8)
      (rename f3In8B RF3) (rename f3In8B SF3) hS_f3 0
    have hf6 := fracDeriv_rename_frac_eq Fin.succ (Fin.succ_injective 8)
      (rename f3In8B RF3) (rename f3In8B SF3) hS_f3 5
    have hf3_eq : f3_9Frac RF3 SF3 =
        algebraMap (MvPolynomial (Fin 9) K) _ (rename Fin.succ (rename f3In8B RF3)) /
        algebraMap (MvPolynomial (Fin 9) K) _ (rename Fin.succ (rename f3In8B SF3)) := by
      rw [f3_9Frac, rename_rename, rename_rename, hcomp]
    have hdet_eq : det2_D R9 S9 RF3 SF3 = emb8To9 (det2_8B R8B S8B RF3 SF3) := by
      rw [det2_D, hlam9_eq8, hf3_eq, show (1 : Fin 9) = Fin.succ 0 from rfl,
        show (6 : Fin 9) = Fin.succ 5 from rfl, h1, h6, hf1, hf6, det2_8B, map_sub, map_mul, map_mul]
    intro h0; exact hdet2 (by rw [hdet_eq, h0, map_zero])
  -- 2. Match `paramV14`, `Z''_full`, and `paramV13B`!
  obtain ⟨hker14, hAV14, hBV14⟩ :=
    ker_paramV14_eq_psi1_Z12 hlam9_z12 hpsi0_lag_z12 hA1_z12 hB1_z12 hdz0_z12
  obtain ⟨_, hpsi0_zpp, hA1_zpp, hB1_zpp, hker_zpp_le⟩ :=
    caseIIa_ZPP_core hMA hI hΔ hα hA hg0 hfacA hfacB hSF3_eval hF3_eval hS9_eval hR9_eval hdiag9
      hAV14 hBV14 hpsi0_lag_z12 hdz0_z12 hSF3_ne hFl3 hden23
  -- `emb13BTo14.comp paramV13B = paramV14` ⇒ `ker(paramV14) = ker(paramV13B)`!
  have hker14_eq_13B : RingHom.ker (paramV14 R9 S9 RF3 SF3).toRingHom =
      RingHom.ker (paramV13B R8B S8B RF3 SF3).toRingHom := by
    let idx13To14 : Fin 13 → Fin 14 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13]
    have hidx_inj : Function.Injective idx13To14 := by decide
    let emb13B := liftAlgHomOfAlgIndep (fun j : Fin 13 ↦ Xfrac (K := K) (idx13To14 j)) (fun F hF ↦ by
      rw [← algebraMap_rename_eq_aeval] at hF
      exact rename_injective idx13To14 hidx_inj
        (by rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm)))
    have hX13 (j : Fin 13) : emb13B (Xfrac (K := K) j) = Xfrac (K := K) (idx13To14 j) := by
      rw [Xfrac, liftAlgHomOfAlgIndep_algebraMap, aeval_X]
    have hcomp_eq : emb13B.comp (paramV13B R8B S8B RF3 SF3) = paramV14 R9 S9 RF3 SF3 := by
      apply MvPolynomial.algHom_ext; intro r
      simp only [AlgHom.comp_apply, paramV13B, paramV14, aeval_X]
      have hlam_m (q : Fin 3) :
          emb13B (aeval (fun i ↦ Xfrac (K := K) (lam8V13Args q i)) R8B /
            aeval (fun i ↦ Xfrac (K := K) (lam8V13Args q i)) S8B) =
          evalLam9 R9 S9 (fun i ↦ Xfrac (K := K) (lam9V14Args q i)) := by
        have hcomp9 : lam9V14Args q ∘ Fin.succ = idx13To14 ∘ lam8V13Args q := by
          funext i; fin_cases q <;> fin_cases i <;> rfl
        have ha (P : MvPolynomial (Fin 8) K) :
            emb13B (aeval (fun i ↦ Xfrac (K := K) (lam8V13Args q i)) P) =
              algebraMap (MvPolynomial (Fin 14) K) _ (rename (lam9V14Args q) (rename Fin.succ P)) := by
          rw [← AlgHom.comp_apply, comp_aeval, rename_rename, hcomp9, algebraMap_rename_eq_aeval]
          congr 2; funext i; exact hX13 _
        rw [map_div₀, ha R8B, ha S8B, evalLam9, ← algebraMap_rename_eq_aeval, ← algebraMap_rename_eq_aeval]
        have hm1 : algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K))
            (rename (lam9V14Args q) (rename Fin.succ S8B)) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero fun h0 ↦
            hS8B_ne (rename_injective _ ((lam9V14Args_injective q).comp (Fin.succ_injective 8))
              (by rw [← rename_rename]; exact h0.trans (map_zero _).symm)))
        have hm2 : algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K))
            (rename (lam9V14Args q) S9) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero fun h0 ↦
            hS9_ne (rename_injective _ (lam9V14Args_injective q) (h0.trans (map_zero _).symm)))
        rw [div_eq_div_iff hm1 hm2]
        have hr := congrArg (algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K)) ∘
            rename (lam9V14Args q)) hcross8
        simpa only [Function.comp_apply, map_mul] using hr.symm
      have hF3_m (q : Fin 3) :
          emb13B (evalF3 RF3 SF3 (Xfrac (K := K) (9 : Fin 13)) (Xfrac (K := K) (1 : Fin 13))
            (Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13))) =
          evalF3 RF3 SF3 (Xfrac (K := K) (10 : Fin 14)) (Xfrac (K := K) (1 : Fin 14))
            (Xfrac (K := K) (⟨q.1 + 11, by omega⟩ : Fin 14)) := by
        have ha (P : MvPolynomial (Fin 3) K) :
            emb13B (aeval ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13),
              Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13)] P) =
              aeval ![Xfrac (K := K) (10 : Fin 14), Xfrac (K := K) (1 : Fin 14),
                Xfrac (K := K) (⟨q.1 + 11, by omega⟩ : Fin 14)] P := by
          rw [← AlgHom.comp_apply, comp_aeval]
          congr 2; funext i; fin_cases q <;> fin_cases i <;> simp [hX13, idx13To14]
        rw [evalF3, map_div₀, ha RF3, ha SF3, evalF3]
      fin_cases r
      · simp [paramV13BCoord, paramV14Coord, hX13, idx13To14]
      · simp [paramV13BCoord, paramV14Coord, hX13, idx13To14]
      · simp [paramV13BCoord, paramV14Coord, hX13, idx13To14]
      · simp [paramV13BCoord, paramV14Coord, hX13, idx13To14]
      · simp [paramV13BCoord, paramV14Coord, hX13, idx13To14]
      · exact hlam_m 0
      · exact hlam_m 1
      · exact hlam_m 2
      · simp [paramV13BCoord, paramV14Coord, hX13, idx13To14]
      · simp [paramV13BCoord, paramV14Coord, hX13, idx13To14]
      · simp [paramV13BCoord, paramV14Coord, hX13, idx13To14]
      · simp [paramV13BCoord, paramV14Coord, hX13, idx13To14]
      · exact hF3_m 0
      · exact hF3_m 1
      · exact hF3_m 2
    ext P
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    constructor
    · intro hP; rw [← hcomp_eq, AlgHom.comp_apply] at hP
      exact emb13B.toRingHom.injective (hP.trans (map_zero _).symm)
    · intro hP; rw [← hcomp_eq, AlgHom.comp_apply, hP, map_zero]
  -- 3. Kernel equality `ker(paramV13B) = ker(Ψ₁|Z''_full)` and lift into `AlgebraicClosure (K(25))`!
  obtain ⟨hht13B, halg13B⟩ := paramV13B_rank13 hS8B_ne hSF3_ne hFl3 hdet2_8B
  let yZPP := zppCoord Q R9 S9 RF3 SF3
  let psi1 := upperFaceCoord (K := K) Q yZPP 1
  have hker_eq : RingHom.ker (paramV13B R8B S8B RF3 SF3).toRingHom =
      RingHom.ker (aeval psi1).toRingHom := by
    let p13 := RingHom.ker (paramV13B R8B S8B RF3 SF3).toRingHom
    let pz := RingHom.ker (aeval (R := K) psi1).toRingHom
    have : p13.IsPrime := RingHom.ker_isPrime _
    have : pz.IsPrime := RingHom.ker_isPrime _
    have hle : pz ≤ p13 := hker_zpp_le.trans (hker14.symm.trans hker14_eq_13B).le
    have ht : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
    have hp13_ge2 : (2 : ℕ∞) ≤ p13.height :=
      two_le_height_of_coprime_mem (n01A15_ne_zero hMA ht) (isRelPrime_n01A15_n01B15 hMA hI ht)
        p13 (hle hA1_zpp) (hle hB1_zpp)
    have hp13_eq2 : p13.height = 2 := le_antisymm hht13B hp13_ge2
    exact (same_prime_of_coprime_of_height_two (n01A15_ne_zero hMA ht)
      (isRelPrime_n01A15_n01B15 hMA hI ht) p13 pz hp13_eq2 hle hA1_zpp hB1_zpp).symm
  obtain ⟨ι, hι⟩ := exists_algClosure_lift (paramV13B R8B S8B RF3 SF3) (aeval psi1) hker_eq halg13B
  let E := AlgebraicClosure (FractionRing (MvPolynomial (Fin 25) K))
  let emb25 := IsScalarTower.toAlgHom K (FractionRing (MvPolynomial (Fin 25) K)) E
  have hι_coord (r : Fin 15) : ι (paramV13BCoord R8B S8B RF3 SF3 r) = emb25 (psi1 r) := by
    simpa [paramV13B, emb25] using hι (X r)
  have hι_indep {d : ℕ} (f : Fin d → Fin 13) (hf : Function.Injective f) :
      ∀ F : MvPolynomial (Fin d) K, aeval (fun i ↦ ι (Xfrac (K := K) (f i))) F = 0 → F = 0 := by
    intro F hF
    rw [show aeval (fun i ↦ ι (Xfrac (K := K) (f i))) F =
      ι (algebraMap (MvPolynomial (Fin 13) K) _ (rename f F)) by
        rw [algebraMap_rename_eq_aeval, ← AlgHom.comp_apply, comp_aeval]] at hF
    have h0 := IsFractionRing.injective (MvPolynomial (Fin 13) K) _
      ((ι.toRingHom.injective (hF.trans (map_zero _).symm)).trans (map_zero _).symm)
    exact rename_injective f hf (h0.trans (map_zero _).symm)
  have hpsi1_lag (q : Fin 3) : psi1 ⟨q.1 + 12, by omega⟩ = zppLagDef RF3 SF3 q.succ := by
    have hm1 : (1 : Fin 5).succAbove q.succ = (0 : Fin 5).succAbove q.succ := by fin_cases q <;> decide
    have h0 := hpsi0_zpp q.succ
    have h1 : psi1 ⟨q.1 + 12, by omega⟩ = upperFaceCoord (K := K) Q yZPP 0 ⟨q.1 + 12, by omega⟩ := by
      simp only [psi1, upperFaceCoord, show ¬ (q.1 + 12 < 11) by omega, ↓reduceDIte]
      have hidx : (⟨q.1 + 12 - 11, by omega⟩ : Fin 4) = q.succ := by ext; simp
      rw [hidx, hm1]
    rw [h1, show (⟨q.1 + 12, by omega⟩ : Fin 15) = ⟨q.succ.1 + 11, by omega⟩ by ext; simp]; exact h0
  -- 4. Prove `σ' = ι (Xfrac 9)` is algebraic over `coordinateField (zppSset q)` for all `q : Fin 3`!
  have hs0_alg8 := isAlgebraic_s0_of_det2_8B hS8B_ne hSF3_ne hdet2_8B
  have hσ_alg (q : Fin 3) :
      IsAlgebraic (coordinateField (K := K) (zppSset q : Set (Fin 25))) (ι (Xfrac (K := K) (9 : Fin 13))) := by
    let Hq := (coordinateField (K := K) (zppSset q : Set (Fin 25))).map emb25
    have hmemHq {z : FractionRing (MvPolynomial (Fin 25) K)}
        (hz : z ∈ coordinateField (K := K) (zppSset q : Set (Fin 25))) : emb25 z ∈ Hq :=
      ⟨z, hz, rfl⟩
    let emb8q := liftAlgHomOfAlgIndep (fun i : Fin 8 ↦ Xfrac (K := K) (lam8V13Args q i)) (fun F hF ↦ by
      rw [← algebraMap_rename_eq_aeval] at hF
      exact rename_injective _ (lam8V13Args_injective q)
        (by rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm)))
    let ψq : FractionRing (MvPolynomial (Fin 8) K) →ₐ[K] E := ι.comp emb8q
    have hψ_X (i : Fin 8) : ψq (Xfrac (K := K) i) = ι (Xfrac (K := K) (lam8V13Args q i)) := by
      simp only [ψq, AlgHom.comp_apply, Xfrac]
      rw [liftAlgHomOfAlgIndep_algebraMap, aeval_X]; rfl
    have hdir_mem (i : Fin 8) (hi0 : i ≠ 0) (hi5 : i ≠ 5) :
        ι (Xfrac (K := K) (lam8V13Args q i)) ∈ Hq := by
      have hmatch : ∃ (r15 : Fin 15) (j25 : Fin 25),
          paramV13BCoord R8B S8B RF3 SF3 r15 = Xfrac (K := K) (lam8V13Args q i) ∧
          psi1 r15 = Xfrac (K := K) j25 ∧ j25 ∈ zppSset q := by
        fin_cases q <;> fin_cases i <;> first
          | exact (hi0 rfl).elim
          | exact (hi5 rfl).elim
          | (refine ⟨0, 15, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨1, 1, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨2, 19, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨3, 20, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨4, 21, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨8, 5, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨9, 6, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
          | (refine ⟨10, 7, rfl, ?_, by decide⟩; simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct])
      obtain ⟨r15, j25, hr, hp, hj⟩ := hmatch
      rw [← hr, hι_coord r15, hp]
      exact hmemHq (IntermediateField.subset_adjoin K _ ⟨⟨j25, by simpa using hj⟩, rfl⟩)
    have hψ_lam : ψq (algebraMap (MvPolynomial (Fin 8) K) _ R8B / algebraMap (MvPolynomial (Fin 8) K) _ S8B) ∈ Hq := by
      have heq : emb8q (algebraMap (MvPolynomial (Fin 8) K) _ R8B / algebraMap (MvPolynomial (Fin 8) K) _ S8B) =
          paramV13BCoord R8B S8B RF3 SF3 ⟨q.1 + 5, by omega⟩ := by
        rw [map_div₀, liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap]
        fin_cases q <;> rfl
      rw [show ψq _ = ι (emb8q _) from rfl, heq, hι_coord ⟨q.1 + 5, by omega⟩]
      have hp : psi1 ⟨q.1 + 5, by omega⟩ = yZPP (f0Private q.succ) := by
        have hu : upper26Direct 1 ⟨q.1 + 5, by omega⟩ = f0Private q.succ := by fin_cases q <;> rfl
        simp only [psi1, upperFaceCoord, show (⟨q.1 + 5, by omega⟩ : Fin 15).1 < 11 by dsimp; omega, ↓reduceDIte, hu]
      rw [hp]; exact hmemHq (zppPrivate_mem_coordField Q R9 S9 RF3 SF3 q)
    have hψ_f3 : ψq (algebraMap (MvPolynomial (Fin 8) K) _ (rename f3In8B RF3) /
        algebraMap (MvPolynomial (Fin 8) K) _ (rename f3In8B SF3)) ∈ Hq := by
      have heq : emb8q (algebraMap (MvPolynomial (Fin 8) K) _ (rename f3In8B RF3) /
          algebraMap (MvPolynomial (Fin 8) K) _ (rename f3In8B SF3)) =
          paramV13BCoord R8B S8B RF3 SF3 ⟨q.1 + 12, by omega⟩ := by
        rw [map_div₀, liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap, aeval_rename, aeval_rename]
        have hcomp : ((fun i : Fin 8 ↦ Xfrac (K := K) (lam8V13Args q i)) ∘ f3In8B) =
            ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13),
              Xfrac (K := K) (⟨q.1 + 10, by omega⟩ : Fin 13)] := by
          funext i; fin_cases q <;> fin_cases i <;> rfl
        rw [hcomp]; fin_cases q <;> rfl
      rw [show ψq _ = ι (emb8q _) from rfl, heq, hι_coord ⟨q.1 + 12, by omega⟩, hpsi1_lag q]
      exact hmemHq (zppLagDef_mem_coordField RF3 SF3 q)
    have htr := isAlgebraic_map_of_isAlgebraic_adjoin _ (Xfrac (K := K) (0 : Fin 8)) hs0_alg8 ψq Hq fun k ↦ by
      fin_cases k
      · change ψq (Xfrac (K := K) (1 : Fin 8)) ∈ Hq; rw [hψ_X 1]; exact hdir_mem 1 (by decide) (by decide)
      · change ψq (Xfrac (K := K) (2 : Fin 8)) ∈ Hq; rw [hψ_X 2]; exact hdir_mem 2 (by decide) (by decide)
      · change ψq (Xfrac (K := K) (3 : Fin 8)) ∈ Hq; rw [hψ_X 3]; exact hdir_mem 3 (by decide) (by decide)
      · change ψq (Xfrac (K := K) (4 : Fin 8)) ∈ Hq; rw [hψ_X 4]; exact hdir_mem 4 (by decide) (by decide)
      · change ψq (Xfrac (K := K) (6 : Fin 8)) ∈ Hq; rw [hψ_X 6]; exact hdir_mem 6 (by decide) (by decide)
      · change ψq (Xfrac (K := K) (7 : Fin 8)) ∈ Hq; rw [hψ_X 7]; exact hdir_mem 7 (by decide) (by decide)
      · exact hψ_lam
      · exact hψ_f3
    rw [hψ_X 0, show lam8V13Args q 0 = 9 by fin_cases q <;> rfl] at htr
    exact isAlgebraic_coordField_map_of_isAlgebraic (zppSset q : Set (Fin 25)) _ htr
  -- 5. Apply F3: `σ' = ι (Xfrac 9)` is algebraic over `zppSinter`!
  have hσ_inter : IsAlgebraic (coordinateField (K := K) (zppSinter : Set (Fin 25)))
      (ι (Xfrac (K := K) (9 : Fin 13))) := by
    rw [← zppSinter_eq]
    exact algebraic_coordinate_intersection (fun q : Fin 3 ↦ (zppSset q : Set (Fin 25))) _ hσ_alg
  -- 6. Deduce `yZPP 24 = psi1 5 = ι (paramV13BCoord 5)` is algebraic over `coordinateField zppSfin2`!
  have hy24_alg : IsAlgebraic (coordinateField (K := K) (zppSfin2 : Set (Fin 25))) (emb25 (yZPP 24)) := by
    let Hfin := (coordinateField (K := K) (zppSfin2 : Set (Fin 25))).map emb25
    have hmemHfin {z : FractionRing (MvPolynomial (Fin 25) K)}
        (hz : z ∈ coordinateField (K := K) (zppSfin2 : Set (Fin 25))) : emb25 z ∈ Hfin :=
      ⟨z, hz, rfl⟩
    have hσ_Hfin : IsAlgebraic Hfin (ι (Xfrac (K := K) (9 : Fin 13))) := by
      have hle : coordinateField (K := K) (zppSinter : Set (Fin 25)) ≤
          coordinateField (K := K) (zppSfin2 : Set (Fin 25)) := by
        apply IntermediateField.adjoin_le_iff.mpr
        rintro _ ⟨⟨j, hj⟩, rfl⟩
        exact IntermediateField.subset_adjoin K _ ⟨⟨j, Finset.mem_coe.mpr (zppSinter_subset_Sfin2 (Finset.mem_coe.mp hj))⟩, rfl⟩
      obtain ⟨P, hP0, hPr⟩ := hσ_inter.ringHom_of_comp_eq (IntermediateField.inclusion hle).toRingHom
        (RingHom.id E) (IntermediateField.inclusion_injective hle) (by ext a; rfl)
      let fwd : coordinateField (K := K) (zppSfin2 : Set (Fin 25)) →+* Hfin :=
        { toFun := fun z ↦ ⟨emb25 z.1, z.1, z.2, rfl⟩
          map_one' := Subtype.ext (map_one emb25)
          map_mul' := fun a b ↦ Subtype.ext (map_mul emb25 a.1 b.1)
          map_zero' := Subtype.ext (map_zero emb25)
          map_add' := fun a b ↦ Subtype.ext (map_add emb25 a.1 b.1) }
      refine ⟨P.map fwd, Polynomial.map_ne_zero hP0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hPr
    let Hfin' : IntermediateField Hfin E :=
      IntermediateField.adjoin Hfin ({ι (Xfrac (K := K) (9 : Fin 13))} : Set E)
    let Hfin'K : IntermediateField K E := Hfin'.restrictScalars K
    have hℓ2_Hfin' : IsAlgebraic Hfin' (ι (Xfrac (K := K) (10 : Fin 13))) := by
      have heq_z : aeval ![ι (Xfrac (K := K) (9 : Fin 13)), ι (Xfrac (K := K) (1 : Fin 13)),
            ι (Xfrac (K := K) (10 : Fin 13))] RF3 =
          emb25 (psi1 12) * aeval ![ι (Xfrac (K := K) (9 : Fin 13)), ι (Xfrac (K := K) (1 : Fin 13)),
            ι (Xfrac (K := K) (10 : Fin 13))] SF3 := by
        have h1 : ι (aeval ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] RF3 /
            aeval ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] SF3) =
            emb25 (psi1 12) := hι_coord 12
        rw [map_div₀] at h1
        have ha (P : MvPolynomial (Fin 3) K) :
            ι (aeval ![Xfrac (K := K) (9 : Fin 13), Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (10 : Fin 13)] P) =
              aeval ![ι (Xfrac (K := K) (9 : Fin 13)), ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (10 : Fin 13))] P := by
          rw [← AlgHom.comp_apply, comp_aeval]; congr 2; funext i; fin_cases i <;> rfl
        rw [ha RF3, ha SF3] at h1
        have hS0 : aeval ![ι (Xfrac (K := K) (9 : Fin 13)), ι (Xfrac (K := K) (1 : Fin 13)),
            ι (Xfrac (K := K) (10 : Fin 13))] SF3 ≠ 0 := by
          intro hz; exact hSF3_ne (hι_indep (![9, 1, 10] : Fin 3 → Fin 13) (by decide) SF3 (by
            simpa [show (fun i : Fin 3 ↦ ι (Xfrac (K := K) ((![9, 1, 10] : Fin 3 → Fin 13) i))) =
              ![ι (Xfrac (K := K) (9 : Fin 13)), ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (10 : Fin 13))] by
                funext i; fin_cases i <;> rfl] using hz))
        exact (div_eq_iff hS0).mp h1
      have h1_mem : ι (Xfrac (K := K) (1 : Fin 13)) ∈ Hfin'K := by
        have h : ι (Xfrac (K := K) (1 : Fin 13)) = emb25 (psi1 1) := hι_coord 1
        have hp : psi1 1 = Xfrac (K := K) (1 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        rw [h, hp]
        exact Hfin'.algebraMap_mem ⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨1, by decide⟩, rfl⟩)⟩
      have hz2_mem : emb25 (psi1 12) ∈ Hfin'K := by
        have hz_in : emb25 (psi1 12) ∈ Hfin := by
          rw [show (12 : Fin 15) = ⟨(0 : Fin 3).1 + 12, by omega⟩ from rfl, hpsi1_lag 0]
          simp only [zppLagDef, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, evalF3]
          have hm : ∀ i : Fin 3, (![Xfrac (K := K) (10 : Fin 25), Xfrac (K := K) (1 : Fin 25),
              Xfrac (K := K) (11 : Fin 25)] i) ∈ coordinateField (K := K) (zppSfin2 : Set (Fin 25)) := fun i ↦ by
            fin_cases i <;> exact IntermediateField.subset_adjoin K _ ⟨⟨_, by decide⟩, rfl⟩
          exact hmemHfin ((coordinateField _).div_mem
            (aeval_mem_intermediateField _ _ hm RF3) (aeval_mem_intermediateField _ _ hm SF3))
        exact Hfin'.algebraMap_mem ⟨_, hz_in⟩
      refine isAlgebraic_slot_of_rational_eq Hfin'K RF3 SF3 hSF3_ne 2 hFl3
        ![ι (Xfrac (K := K) (9 : Fin 13)), ι (Xfrac (K := K) (1 : Fin 13)), ι (Xfrac (K := K) (10 : Fin 13))]
        (emb25 (psi1 12)) (fun j hj ↦ by
          fin_cases j
          · exact IntermediateField.subset_adjoin Hfin _ (Set.mem_singleton _)
          · exact h1_mem
          · exact (hj rfl).elim) hz2_mem heq_z ?_
      intro F hF
      let e2 : {j : Fin 3 // j ≠ 2} ≃ Fin 2 :=
        { toFun := fun ⟨j, hj⟩ ↦ ⟨j.1, by have := j.isLt; have := Fin.val_ne_of_ne hj; omega⟩
          invFun := fun k ↦ ⟨⟨k.1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩
          left_inv := fun ⟨j, hj⟩ ↦ by ext; rfl
          right_inv := fun k ↦ by ext; rfl }
      have h0 : aeval (fun k : Fin 2 ↦ ι (Xfrac (K := K) ((![9, 1] : Fin 2 → Fin 13) k))) (rename e2 F) = 0 := by
        rw [aeval_rename]
        have heq_fn : (fun k : Fin 2 ↦ ι (Xfrac (K := K) ((![9, 1] : Fin 2 → Fin 13) k))) ∘ e2 =
            fun v : {j : Fin 3 // j ≠ 2} ↦ (![ι (Xfrac (K := K) (9 : Fin 13)), ι (Xfrac (K := K) (1 : Fin 13)),
              ι (Xfrac (K := K) (10 : Fin 13))] v.1) := by
          funext ⟨j, hj⟩; fin_cases j <;> first | rfl | exact (hj rfl).elim
        rw [heq_fn]; exact hF
      exact rename_injective e2 e2.injective
        ((hι_indep (![9, 1] : Fin 2 → Fin 13) (by decide) _ h0).trans (map_zero _).symm)
    have : FiniteDimensional Hfin Hfin' := IntermediateField.adjoin.finiteDimensional hσ_Hfin.isIntegral
    have : Algebra.IsIntegral Hfin Hfin' := Algebra.IsIntegral.of_finite Hfin Hfin'
    have hℓ2_Hfin : IsAlgebraic Hfin (ι (Xfrac (K := K) (10 : Fin 13))) :=
      (isIntegral_trans (R := Hfin) (A := Hfin') (ι (Xfrac (K := K) (10 : Fin 13)))
        hℓ2_Hfin'.isIntegral).isAlgebraic
    have harg_int : ∀ i : Fin 8, IsIntegral Hfin (ι (Xfrac (K := K) (lam8V13Args 0 i))) := by
      intro i
      fin_cases i
      · exact hσ_Hfin.isIntegral
      · have h : ι (Xfrac (K := K) (0 : Fin 13)) = emb25 (psi1 0) := hι_coord 0
        have hp : psi1 0 = Xfrac (K := K) (15 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (0 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨15, by decide⟩, rfl⟩)⟩ : Hfin))
      · have h : ι (Xfrac (K := K) (4 : Fin 13)) = emb25 (psi1 4) := hι_coord 4
        have hp : psi1 4 = Xfrac (K := K) (21 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (4 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨21, by decide⟩, rfl⟩)⟩ : Hfin))
      · have h : ι (Xfrac (K := K) (3 : Fin 13)) = emb25 (psi1 3) := hι_coord 3
        have hp : psi1 3 = Xfrac (K := K) (20 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (3 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨20, by decide⟩, rfl⟩)⟩ : Hfin))
      · have h : ι (Xfrac (K := K) (1 : Fin 13)) = emb25 (psi1 1) := hι_coord 1
        have hp : psi1 1 = Xfrac (K := K) (1 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (1 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨1, by decide⟩, rfl⟩)⟩ : Hfin))
      · exact hℓ2_Hfin.isIntegral
      · have h : ι (Xfrac (K := K) (5 : Fin 13)) = emb25 (psi1 8) := hι_coord 8
        have hp : psi1 8 = Xfrac (K := K) (5 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (5 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨5, by decide⟩, rfl⟩)⟩ : Hfin))
      · have h : ι (Xfrac (K := K) (6 : Fin 13)) = emb25 (psi1 9) := hι_coord 9
        have hp : psi1 9 = Xfrac (K := K) (6 : Fin 25) := by
          simp [psi1, upperFaceCoord, yZPP, zppCoord, zppNonPriv, zppFreeIdx, f0PartIdx, upper26Direct]
        change IsIntegral Hfin (ι (Xfrac (K := K) (6 : Fin 13)))
        rw [h, hp]
        exact isIntegral_algebraMap (x := (⟨_, hmemHfin (IntermediateField.subset_adjoin K _ ⟨⟨6, by decide⟩, rfl⟩)⟩ : Hfin))
    have hpoly_int (P : MvPolynomial (Fin 8) K) :
        IsIntegral Hfin (aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args 0 i))) P) := by
      induction P using MvPolynomial.induction_on with
      | C a =>
        rw [aeval_C]; exact isIntegral_algebraMap (x := (⟨algebraMap K E a, Hfin.algebraMap_mem a⟩ : Hfin))
      | add p q hp hq => rw [map_add]; exact hp.add hq
      | mul_X p i ih => rw [map_mul, aeval_X]; exact ih.mul (harg_int i)
    have h24_eq : emb25 (yZPP 24) =
        aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args 0 i))) R8B /
        aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args 0 i))) S8B := by
      have hp5 : psi1 5 = yZPP 24 := by simp [psi1, upperFaceCoord, upper26Direct]
      have h5 : ι (aeval (fun i ↦ Xfrac (K := K) (lam8V13Args 0 i)) R8B /
          aeval (fun i ↦ Xfrac (K := K) (lam8V13Args 0 i)) S8B) = emb25 (psi1 5) := hι_coord 5
      rw [← hp5, ← h5, map_div₀]
      have ha (P : MvPolynomial (Fin 8) K) :
          ι (aeval (fun i ↦ Xfrac (K := K) (lam8V13Args 0 i)) P) =
            aeval (fun i ↦ ι (Xfrac (K := K) (lam8V13Args 0 i))) P := by
        rw [← AlgHom.comp_apply, comp_aeval]
      rw [ha R8B, ha S8B]
    have h24_Hfin : IsAlgebraic Hfin (emb25 (yZPP 24)) := by
      rw [h24_eq, div_eq_mul_inv]
      exact ((hpoly_int R8B).mul (isAlgebraic_iff_isIntegral.mp (hpoly_int S8B).isAlgebraic.inv)).isAlgebraic
    exact isAlgebraic_coordField_map_of_isAlgebraic (zppSfin2 : Set (Fin 25)) _ h24_Hfin
  -- 7. Contradict `(F1)` at slot `5` (`24 = y₃₄`) via block-lower-triangular `15×15` Jacobian of `u2`!
  refine zpp_false_of_y24_alg_Sfin2 hMA hI hFull hy24_alg ?_
  let u2 : Fin 15 → FractionRing (MvPolynomial (Fin 25) K) :=
    update (fun r : Fin 15 ↦ zppNonPriv R9 S9 (low26Col 2 r)) 11 (zppLagDef RF3 SF3 1)
  let perm15 : Fin 15 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 12, 11]
  let cols15 : Fin 15 → Fin 25 := ![14, 0, 15, 17, 18, 24, 21, 20, 4, 3, 1, 5, 6, 10, 11]
  have hperm_inj : Function.Injective perm15 := by decide
  have hcols_inj : Function.Injective cols15 := by decide
  let J : Matrix (Fin 15) (Fin 15) (FractionRing (MvPolynomial (Fin 25) K)) :=
    Matrix.of fun i j ↦ fracDeriv (cols15 j) (u2 (perm15 i))
  have hI13 : ∀ (i : Fin 13) (j : Fin 15), J ⟨i.1, by omega⟩ j = if j.1 = i.1 then 1 else 0 := by
    intro i j
    have hu : u2 (perm15 ⟨i.1, by omega⟩) = Xfrac (K := K) (cols15 ⟨i.1, by omega⟩) := by
      fin_cases i <;> simp [u2, perm15, cols15, Function.update_of_ne, zppNonPriv, zppFreeIdx, f0PartIdx, low26Col]
    simp only [J, Matrix.of_apply, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
    by_cases hij : j.1 = i.1
    · rw [show j = ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩ from Fin.ext hij]; simp
    · rw [Pi.single_eq_of_ne (hcols_inj.ne (fun h ↦ hij (congrArg Fin.val h))).symm, map_zero]; simp [hij]
  let f9 : Fin 9 → Fin 25 := Fin.castLE (by omega) ∘ lam9V14Args 0
  have hf9_inj : Function.Injective f9 := (Fin.castLE_injective _).comp (lam9V14Args_injective 0)
  let emb9 := liftAlgHomOfAlgIndep (fun i : Fin 9 ↦ Xfrac (K := K) (f9 i)) (fun F hF ↦ by
    rw [← algebraMap_rename_eq_aeval] at hF
    exact rename_injective f9 hf9_inj
      (by rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm)))
  have hdet : J.det ≠ 0 := by
    rw [det_id_block2 J hI13]
    have hlam2_ren : u2 12 =
        algebraMap (MvPolynomial (Fin 25) K) _ (rename f9 R9) /
        algebraMap (MvPolynomial (Fin 25) K) _ (rename f9 S9) := by
      simp only [u2, Function.update_of_ne (by decide : (12 : Fin 15) ≠ 11),
        show low26Col 2 12 = f0Direct 5 by decide, zppNonPriv,
        show zppFreeIdx (f0Direct 5) = none by decide,
        show (f0PartIdx (f0Direct 5)).1 = 5 by decide, show (5 : ℕ) < 8 by omega, ↓reduceDIte, evalLam9]
      rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]; rfl
    have hz2_ren : u2 11 =
        algebraMap (MvPolynomial (Fin 25) K) _ (rename f9 (rename f3In9 RF3)) /
        algebraMap (MvPolynomial (Fin 25) K) _ (rename f9 (rename f3In9 SF3)) := by
      have hcomp : f9 ∘ f3In9 = ![10, 1, 11] := by funext i; fin_cases i <;> rfl
      simp only [u2, update_self, zppLagDef, Fin.val_one, one_ne_zero, ↓reduceDIte, evalF3]
      rw [rename_rename, rename_rename, hcomp, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
      congr 1 <;> (congr 2; funext i; fin_cases i <;> rfl)
    have hS_f3 : rename f3In9 SF3 ≠ 0 := fun h0 ↦
      hSF3_ne (rename_injective f3In9 f3In9_injective (h0.trans (map_zero _).symm))
    have h1 := fracDeriv_rename_frac_eq f9 hf9_inj R9 S9 hS9_ne 1
    have h6 := fracDeriv_rename_frac_eq f9 hf9_inj R9 S9 hS9_ne 6
    have hf1 := fracDeriv_rename_frac_eq f9 hf9_inj (rename f3In9 RF3) (rename f3In9 SF3) hS_f3 1
    have hf6 := fracDeriv_rename_frac_eq f9 hf9_inj (rename f3In9 RF3) (rename f3In9 SF3) hS_f3 6
    change fracDeriv 10 (u2 12) * fracDeriv 11 (u2 11) - fracDeriv 11 (u2 12) * fracDeriv 10 (u2 11) ≠ 0
    rw [hlam2_ren, hz2_ren, show (10 : Fin 25) = f9 1 from rfl, show (11 : Fin 25) = f9 6 from rfl,
      h1, h6, hf1, hf6, ← map_mul, ← map_mul, ← map_sub]
    exact fun h0 ↦ hdet2 (emb9.toRingHom.injective (h0.trans (map_zero _).symm))
  intro F hF
  let e15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective perm15 ((Finite.injective_iff_bijective).mp hperm_inj)
  have hF' : aeval (u2 ∘ perm15) (rename e15.symm F) = 0 := by
    rw [aeval_rename]
    have hcomp : (u2 ∘ perm15) ∘ e15.symm = u2 := funext fun r ↦ congrArg u2 (e15.apply_symm_apply r)
    rw [hcomp]; exact hF
  have h0 := algIndep_of_jacobian_det_ne_zero (u2 ∘ perm15) cols15 hdet _ hF'
  exact rename_injective e15.symm e15.symm.injective (h0.trans (map_zero _).symm)

end SubcaseB

/-! ## Section 6: Combined Rank-0 Reduction Wrapper for Case (ii-b) -/

section Rank0Summary

/-- **Master Case (ii-a) reduction:** assuming `F_b = 0`, both rank-`> 0` subcases (`Λ*_b ≠ 0` and
`Λ*_b = 0 ∧ det2_D ≠ 0`) are unconditionally excluded, leaving 3-variable `(RF3, SF3)` and
9-variable `(R9, S9)` satisfying `fracDeriv 0 (lam9Frac R9 S9) = 0`, `det2_D R9 S9 RF3 SF3 = 0`,
`deg_{s₁} ≤ 1`, diagonal identity `Λ*|_{s₁ = s₀} = l₁`, and layered nonvanishing! -/
theorem caseII_rank0_reduction [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hvan : deltaMap 0 N = 0 ∧ deltaMap 0 D = 0)
    {RF SF : MvPolynomial (Fin 4) K}
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0)
    (hFl4 : fracDeriv 3
      (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
       algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) ≠ 0)
    (hFb0 : fracDeriv 0
      (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
       algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) = 0) :
    ∃ (RF3 SF3 : MvPolynomial (Fin 3) K) (R9 S9 : MvPolynomial (Fin 9) K),
      eval ![x 1, x 2, x 3] SF3 ≠ 0 ∧
      eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x ∧
      RF * rename Fin.succ SF3 = rename Fin.succ RF3 * SF ∧
      fracDeriv 2
        (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
         algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0 ∧
      eval (lam9Pt x) S9 ≠ 0 ∧
      eval (lam9Pt x) R9 / eval (lam9Pt x) S9 = x 3 ∧
      R9.degreeOf 2 ≤ 1 ∧ S9.degreeOf 2 ≤ 1 ∧
      rename (update (id : Fin 9 → Fin 9) 2 1) R9 =
        X 6 * rename (update (id : Fin 9 → Fin 9) 2 1) S9 ∧
      lamStarNum14 Q RF3 SF3 * rename surv9Idx S9 =
        rename surv9Idx R9 * lamStarDen14 Q RF3 SF3 ∧
      fracDeriv 0 (lam9Frac R9 S9) = 0 ∧
      det2_D R9 S9 RF3 SF3 = 0 := by
  have hSF4_ne : SF ≠ 0 := fun hz ↦ hSF_eval (by rw [hz, map_zero])
  obtain ⟨RF3, SF3, hSF3_ne, hSF3_eval, hcross3, hF3_eq, hFl3⟩ :=
    exists_F3_of_fracDeriv0_eq_zero hSF4_ne hSF_eval hFl4 hFb0
  have hF4_eval := eval_F4_layered hMA hΔ hα hA hcross hSF_eval
  have hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x :=
    hF3_eq.trans hF4_eval
  obtain ⟨R9, S9, hS9_eval, hR9_eval, hdegR, hdegS, hdiag9, hcross9, hlam9_z12, hA1_z12, hB1_z12,
      hpsi0_lag_z12, hdz0_z12, hden23⟩ :=
    exists_lam9_of_caseII hMA hI hFull hΔ hα hA hg0 hfacA hfacB hvan hcross hSF_eval
      hSF3_ne hSF3_eval hcross3 hFl3
  by_cases hb : fracDeriv 0 (lam9Frac R9 S9) = 0
  · by_cases hd : det2_D R9 S9 RF3 SF3 = 0
    · exact ⟨RF3, SF3, R9, S9, hSF3_eval, hF3_eval, hcross3, hFl3, hS9_eval, hR9_eval,
        hdegR, hdegS, hdiag9, hcross9, hb, hd⟩
    · exact (false_of_caseII_det2_ne_zero hMA hI hFull hΔ hα hA hg0 hfacA hfacB hSF3_ne hSF3_eval
        hF3_eval hFl3 hS9_eval hR9_eval hdiag9 hlam9_z12 hA1_z12 hB1_z12 hpsi0_lag_z12
        hdz0_z12 hden23 hb hd).elim
  · exact (false_of_caseII_lam9_b_ne_zero hMA hI hFull hΔ hα hA hg0 hfacA hfacB hSF3_ne hSF3_eval
      hF3_eval hFl3 hS9_eval hR9_eval hdiag9 hlam9_z12 hA1_z12 hB1_z12 hpsi0_lag_z12
      hdz0_z12 hden23 hb).elim

end Rank0Summary

#print axioms exists_lam9_of_caseII
#print axioms ker_paramV14_eq_psi1_Z12
#print axioms caseIIa_ZPP_core
#print axioms false_of_caseII_lam9_b_ne_zero
#print axioms false_of_caseII_det2_ne_zero
#print axioms caseII_rank0_reduction

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01
