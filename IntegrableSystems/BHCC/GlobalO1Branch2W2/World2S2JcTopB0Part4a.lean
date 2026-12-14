module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part3b

/-!
# World II Subcase S2 (`G ≡ 0`, `Q ∈ J_c`) with `topB(Q) = 0`: Part 4a (Case 4C Setup, Steps 4.1–4.3)

Pure-kernel formalization of Section 5.4 (Case 4C: `A₁₁ ≠ 0` and `Bhat|_{w₁₂=0} ≠ 0`),
Case 4C-const, and Steps 4.1–4.3 (`(4.6')`, `(4.7)`, `(4.8)`, `(4.10)`) of
`docs/conjectures/o1-s2-jc-topb0-proof.md` (accepted in `20261202-O1-s2-jc-topb0-r3`)
over **every infinite field `K` of arbitrary characteristic**:

- **Section 0:** `Case4CNormData Q` (with `.rev`), elimination of **Case 4C-const**
  (`false_of_case4C_const` via `zeroMobiusPoly (c₀⁻¹) Q` → `false_of_case4A`),
  `isRelPrime_rename_of_injective`, 5-cube tuple coincidences `(4.7)`, and shared `U₁'` sweeper.
- **Section 1 (Step 4.1):** Subcase (iii) (`case4C_A_w23_y0_ne_zero`: `w₂₃ ∤ Bhat → A|_{w₂₃=0, y₀=0} ≠ 0`)
  and unconditional vanishing `(4.6')` (`step_4_1_A_y3_U0_zero`: `A|_{y₃=0}(U₀'|_{u=0}) = 0`).
- **Section 2 (Step 4.2):** Restriction of `R₀ = -Bhat|_{w₁₂=0} / A₁₁` to `tupleM = (w₀₃, y₂, y₁)`
  (`step_4_2_R0_tupleM`: coprime multiaffine `αt, βt : MvPolynomial (Fin 3) K`, non-constant ratio).
- **Section 3 (Step 4.3):** Exact factorizations `(4.8)` and `(4.10)` packaged as `Case4CFacData Q`
  (with `.rev`), ready for `World2S2JcTopB0Part4b.lean` (Step 4.4 + `false_of_topB_eq_zero`).

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO imports of `BranchIIb`/`LevelInfStratum5c`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
open IntegrableSystems.BHCC.GlobalO1LevelInf

noncomputable section

section TopB0Part4a

variable {K : Type*} [Field K]

/-- For any `u : NonTop4` of weight `≤ 2`, the `r`-th bit of `upperInitMap r u` is `true`. -/
theorem upperInitMap_012_bit_self (r : Fin 5) (u : NonTop4) (hw : Cube.weight u.1 ≤ 2) :
    (upperInitMap r u).1 r = true := by
  rw [upperInitMap_val_of_le2 r u hw]
  exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) r true u.1

/-! ## Section 0. `Case4CNormData`, Case 4C-const, and Shared Helpers -/

/-- Bundled data for **Case 4C** (`A₁₁ ≠ 0`, `Bhat|_{w₁₂=0} ≠ 0`) under the `(4.0)` normalization
(`y₁, y₂, w₂₃, w₀₁ ∤ A`). Reversal-invariant via `Case4CNormData.rev`. -/
structure Case4CNormData (Q : MvPolynomial (Vertex 4) K) where
  d : TopB0Data Q
  hA_y1_ne : evalZeroVar (w3Sub 1) (topASub Q) ≠ 0
  hA_y2_ne : evalZeroVar (w3Sub 2) (topASub Q) ≠ 0
  hA_w23_ne : evalZeroVar (w2Sub 2 3 (by decide)) (topASub Q) ≠ 0
  hA_w01_ne : evalZeroVar (w2Sub 0 1 (by decide)) (topASub Q) ≠ 0
  A11 : MvPolynomial NonTop4 K
  hA_w12 : evalZeroVar w12Sub (topASub Q) = X (w3Sub 0) * X (w3Sub 3) * A11
  hA11_ne : A11 ≠ 0
  hA11_not12 : w12Sub ∉ A11.vars
  hA11_not0 : w3Sub 0 ∉ A11.vars
  hA11_not3 : w3Sub 3 ∉ A11.vars
  hA11_deg : ∀ u : NonTop4, A11.degreeOf u ≤ 1
  hB12_ne : evalZeroVar w12Sub d.Bhat ≠ 0

/-- Direction-reversal involution on `Case4CNormData`. -/
def Case4CNormData.rev [Infinite K] {Q : MvPolynomial (Vertex 4) K} (c : Case4CNormData Q) :
    Case4CNormData (revDirPoly Q) where
  d := c.d.rev
  hA_y1_ne := by
    rw [topASub_revDirPoly' c.d.hyp.cand.multiAffine, evalZeroVar_rename_revNonTop,
      show revNonTop (w3Sub 1) = w3Sub 2 by decide]
    exact fun h0 ↦ c.hA_y2_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  hA_y2_ne := by
    rw [topASub_revDirPoly' c.d.hyp.cand.multiAffine, evalZeroVar_rename_revNonTop,
      show revNonTop (w3Sub 2) = w3Sub 1 by decide]
    exact fun h0 ↦ c.hA_y1_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  hA_w23_ne := by
    rw [topASub_revDirPoly' c.d.hyp.cand.multiAffine, evalZeroVar_rename_revNonTop,
      show revNonTop (w2Sub 2 3 (by decide)) = w2Sub 0 1 (by decide) by decide]
    exact fun h0 ↦ c.hA_w01_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  hA_w01_ne := by
    rw [topASub_revDirPoly' c.d.hyp.cand.multiAffine, evalZeroVar_rename_revNonTop,
      show revNonTop (w2Sub 0 1 (by decide)) = w2Sub 2 3 (by decide) by decide]
    exact fun h0 ↦ c.hA_w23_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  A11 := rename revNonTop c.A11
  hA_w12 := by
    rw [topASub_revDirPoly' c.d.hyp.cand.multiAffine, evalZeroVar_rename_revNonTop,
      revNonTop_w12Sub, c.hA_w12, map_mul, map_mul, rename_X, rename_X,
      revNonTop_w3Sub_0, revNonTop_w3Sub_3]
    ring
  hA11_ne := fun h0 ↦ c.hA11_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  hA11_not12 := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop c.A11 hm)
    exact c.hA11_not12 ((revNonTop_injective (heq.trans revNonTop_w12Sub.symm)) ▸ hu)
  hA11_not0 := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop c.A11 hm)
    exact c.hA11_not3 ((revNonTop_injective (heq.trans revNonTop_w3Sub_3.symm)) ▸ hu)
  hA11_not3 := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop c.A11 hm)
    exact c.hA11_not0 ((revNonTop_injective (heq.trans revNonTop_w3Sub_0.symm)) ▸ hu)
  hA11_deg := fun u ↦ by
    rw [← revNonTop_involutive u, degreeOf_rename_of_injective revNonTop_injective]
    exact c.hA11_deg _
  hB12_ne := by
    dsimp only [TopB0Data.rev]
    rw [evalZeroVar_rename_revNonTop, revNonTop_w12Sub]
    exact fun h0 ↦ c.hB12_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))

/-- **Elimination of Case 4C-const:** if `evalZeroVar w12Sub c.d.Bhat = C (-c₀) * c.A11`,
then `zeroMobiusPoly (c₀⁻¹) Q` lies in Case 4A (`false_of_case4A`), contradiction! -/
theorem false_of_case4C_const [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4CNormData Q) {c₀ : K}
    (hconst : evalZeroVar w12Sub c.d.Bhat = C (-c₀) * c.A11) : False := by
  have hc0_ne : c₀ ≠ 0 := fun h0 ↦ c.hB12_ne (by rw [hconst, h0, neg_zero, map_zero, zero_mul])
  let lam : K := c₀⁻¹
  let Q' := zeroMobiusPoly lam Q
  let d' : TopB0Data Q' := topB0Data_of_topB0Hyp (topB0Hyp_zeroMobiusPoly c.d.hyp lam)
  have hMA := c.d.hyp.cand.multiAffine
  have hA12' : evalZeroVar w12Sub (topASub Q') = 0 := by
    let nz : MvPolynomial NonTop4 K := ∏ u : NonTop4, (1 + C lam * X u)
    have hnz_ne : nz ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ h1 ↦ by
      have := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) h1; simp at this
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz_ne fun g hg ↦ ?_
    have hg1 : ∀ u : NonTop4, 1 + lam * g u ≠ 0 := fun u ↦ by
      dsimp only [nz] at hg; rw [map_prod] at hg
      simpa [map_add, map_one, map_mul, eval_C, eval_X] using
        Finset.prod_ne_zero_iff.mp hg u (Finset.mem_univ u)
    let g0 : NonTop4 → K := update g w12Sub 0
    have hg01 : ∀ u : NonTop4, 1 + lam * g0 u ≠ 0 := fun u ↦ by
      dsimp only [g0]; by_cases hu : u = w12Sub
      · subst hu; simp
      · rw [update_of_ne hu]; exact hg1 u
    rw [eval_evalZeroVar]
    change eval g0 (topASub Q') = 0
    rw [eval_topASub_zeroMobiusPoly lam hMA hg01]
    let y : NonTop4 → K := fun u ↦ g0 u / (1 + lam * g0 u)
    have hy12 : y w12Sub = 0 := by dsimp only [y, g0]; rw [update_self, zero_div]
    have hy_upd : update y w12Sub 0 = y := by rw [← hy12, update_eq_self]
    have hAy : eval y (topASub Q) = y (w3Sub 0) * y (w3Sub 3) * eval y c.A11 := by
      have h1 := congrArg (MvPolynomial.eval y) c.hA_w12
      rw [eval_evalZeroVar, hy_upd, map_mul, map_mul, eval_X, eval_X] at h1
      exact h1
    have hBy : eval y (topBSub Q) = y (w3Sub 0) * y (w3Sub 3) * (-c₀ * eval y c.A11) := by
      rw [c.d.hBeq, map_mul, map_mul, eval_X, eval_X]
      have h1 := congrArg (MvPolynomial.eval y) hconst
      rw [eval_evalZeroVar, hy_upd, map_mul, eval_C] at h1
      rw [h1]
    have hsum : eval y (topASub Q) + lam * eval y (topBSub Q) = 0 := by
      rw [hAy, hBy]; dsimp only [lam]
      have hmul : c₀⁻¹ * c₀ = 1 := inv_mul_cancel₀ hc0_ne
      calc y (w3Sub 0) * y (w3Sub 3) * eval y c.A11 +
            c₀⁻¹ * (y (w3Sub 0) * y (w3Sub 3) * (-c₀ * eval y c.A11))
          = y (w3Sub 0) * y (w3Sub 3) * eval y c.A11 * (1 - c₀⁻¹ * c₀) := by ring
        _ = 0 := by rw [hmul, sub_self, mul_zero]
    change (∏ u : NonTop4, (1 + lam * g0 u)) * (eval y (topASub Q) + lam * eval y (topBSub Q)) = 0
    rw [hsum, mul_zero]
  have hB12' : evalZeroVar w12Sub d'.Bhat ≠ 0 := by
    intro h0
    have hB12_Q' : evalZeroVar w12Sub (topBSub Q') = 0 := by
      rw [d'.hBeq, evalZeroVar_mul, evalZeroVar_mul, h0, mul_zero]
    apply c.hB12_ne
    let nz : MvPolynomial NonTop4 K :=
      X (w3Sub 0) * X (w3Sub 3) * ∏ u : NonTop4, (1 - C lam * X u)
    have hnz_ne : nz ≠ 0 := mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr fun u _ h1 ↦ by
        have := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) h1; simp at this)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz_ne fun y hy ↦ ?_
    dsimp only [nz] at hy; rw [map_mul, map_mul, eval_X, eval_X, map_prod] at hy
    have hy1m : ∀ u : NonTop4, 1 - lam * y u ≠ 0 := fun u ↦ by
      simpa [map_sub, map_one, map_mul, eval_C, eval_X] using
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) u (Finset.mem_univ u)
    have hy0 : y (w3Sub 0) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hy)
    have hy3 : y (w3Sub 3) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
    let y0 : NonTop4 → K := update y w12Sub 0
    have hy01m : ∀ u : NonTop4, 1 - lam * y0 u ≠ 0 := fun u ↦ by
      dsimp only [y0]; by_cases hu : u = w12Sub
      · subst hu; simp
      · rw [update_of_ne hu]; exact hy1m u
    let g : NonTop4 → K := fun u ↦ y0 u / (1 - lam * y0 u)
    have hg12 : g w12Sub = 0 := by dsimp only [g, y0]; rw [update_self, zero_div]
    have hg1 : ∀ u : NonTop4, 1 + lam * g u ≠ 0 := fun u ↦ by
      have heq : 1 + lam * g u = (1 - lam * y0 u)⁻¹ := by dsimp only [g]; field_simp [hy01m u]; ring
      rw [heq]; exact inv_ne_zero (hy01m u)
    have hg_map : (fun u ↦ g u / (1 + lam * g u)) = y0 := funext fun u ↦ by
      have heq : 1 + lam * g u = (1 - lam * y0 u)⁻¹ := by dsimp only [g]; field_simp [hy01m u]; ring
      rw [heq, div_inv_eq_mul]; dsimp only [g]; exact div_mul_cancel₀ (y0 u) (hy01m u)
    have hQ'0 := congrArg (MvPolynomial.eval g) hB12_Q'
    have hg_upd : update g w12Sub 0 = g := by rw [← hg12, update_eq_self]
    rw [map_zero, eval_evalZeroVar, hg_upd, eval_topBSub_zeroMobiusPoly lam hMA hg1, hg_map] at hQ'0
    have hprod_ne : (∏ u : NonTop4, (1 + lam * g u)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ hg1 u
    have hBy0 : eval y0 (topBSub Q) = 0 := (mul_eq_zero.mp hQ'0).resolve_left hprod_ne
    rw [c.d.hBeq, map_mul, map_mul, eval_X, eval_X] at hBy0
    have hy0_0 : y0 (w3Sub 0) = y (w3Sub 0) := update_of_ne (by decide : w3Sub 0 ≠ w12Sub) _ _
    have hy0_3 : y0 (w3Sub 3) = y (w3Sub 3) := update_of_ne (by decide : w3Sub 3 ≠ w12Sub) _ _
    rw [hy0_0, hy0_3] at hBy0
    rw [eval_evalZeroVar]
    exact (mul_eq_zero.mp hBy0).resolve_left (mul_ne_zero hy0 hy3)
  exact false_of_case4A d' hA12' hB12'

/-- If `f : α → β` is injective and `p, q : MvPolynomial α K` satisfy `IsRelPrime p q`
with `p ≠ 0 ∨ q ≠ 0`, then `IsRelPrime (rename f p) (rename f q)`! -/
theorem isRelPrime_rename_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Injective f) {p q : MvPolynomial α K} (hpq : p ≠ 0 ∨ q ≠ 0)
    (hrel : IsRelPrime p q) :
    IsRelPrime (rename f p) (rename f q) := by
  classical
  have hvars_dvd : ∀ {D P : MvPolynomial β K}, P ≠ 0 → D ∣ P → D.vars ⊆ P.vars := by
    intro D P hP ⟨E, hPE⟩ v hv
    have hD0 : D ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, zero_mul])
    have hE0 : E ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, mul_zero])
    by_contra hnv
    have hdegP : P.degreeOf v = 0 := notMem_vars_iff_degreeOf_eq_zero.mp hnv
    have hdegD : D.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
    rw [hPE, MvPolynomial.degreeOf_mul_eq hD0 hE0] at hdegP
    omega
  intro D hDp hDq
  have hD_sub : ∀ u ∈ D.vars, u ∈ Set.range f := fun u hu ↦ by
    rcases hpq with hp | hq
    · have hp' : rename f p ≠ 0 := fun h0 ↦ hp (rename_injective f hf (h0.trans (map_zero _).symm))
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename f p (hvars_dvd hp' hDp hu))
      exact ⟨a, rfl⟩
    · have hq' : rename f q ≠ 0 := fun h0 ↦ hq (rename_injective f hf (h0.trans (map_zero _).symm))
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename f q (hvars_dvd hq' hDq hu))
      exact ⟨a, rfl⟩
  obtain ⟨D', hD'⟩ := exists_rename_eq_of_vars_subset (K := K) hf hD_sub
  have hdvd_pull : ∀ {P : MvPolynomial α K}, rename f D' ∣ rename f P → D' ∣ P := by
    intro P ⟨E, hE⟩
    by_cases hP : P = 0
    · subst hP; exact dvd_zero D'
    · have hP' : rename f P ≠ 0 := fun h0 ↦ hP (rename_injective f hf (h0.trans (map_zero _).symm))
      have hE_sub : ∀ u ∈ E.vars, u ∈ Set.range f := fun u hu ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename f P (hvars_dvd hP' ⟨rename f D', by rw [mul_comm]; exact hE⟩ hu))
        exact ⟨a, rfl⟩
      obtain ⟨E', hE'⟩ := exists_rename_eq_of_vars_subset (K := K) hf hE_sub
      rw [← hE', ← map_mul] at hE
      exact ⟨E', rename_injective f hf hE⟩
  rw [← hD'] at hDp hDq ⊢
  exact (hrel (hdvd_pull hDp) (hdvd_pull hDq)).map (rename f)

/-- Additional `(4.7)` 5-cube tuple coincidence: `T₃(L₀') = T₃(L₁')`! -/
theorem lower0_tuple3_eq_lower1_tuple3 :
    ∀ i : Fin 3, lowerInitSub 0 (tuple3 i) = lowerInitSub 1 (tuple3 i) := by decide

/-- Helpful non-membership of `w12Sub`, `w3Sub 0`, `w3Sub 3` in renamed tuples. -/
theorem tuple_notMem_excluded (b : Fin 4) (R : MvPolynomial (Fin 3) K) :
    w12Sub ∉ (rename (v12Tuple b) R).vars ∧
    w3Sub 0 ∉ (rename (v12Tuple b) R).vars ∧
    w3Sub 3 ∉ (rename (v12Tuple b) R).vars := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro hm; obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (vars_rename (v12Tuple b) R hm)
    first
    | exact (v12Tuple_ne_excluded b i).1 heq
    | exact (v12Tuple_ne_excluded b i).2.1 heq
    | exact (v12Tuple_ne_excluded b i).2.2 heq

/-- Disjointness of any two distinct triples `v12Tuple b₁`, `v12Tuple b₂` gives `IsRelPrime`! -/
theorem isRelPrime_rename_v12Tuple_of_ne {b₁ b₂ : Fin 4} (hb : b₁ ≠ b₂)
    {P₁ P₂ : MvPolynomial (Fin 3) K} (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) :
    IsRelPrime (rename (v12Tuple b₁) P₁) (rename (v12Tuple b₂) P₂) := by
  classical
  have hvars_dvd : ∀ {D P : MvPolynomial NonTop4 K}, P ≠ 0 → D ∣ P → D.vars ⊆ P.vars := by
    intro D P hP ⟨E, hPE⟩ v hv
    have hD0 : D ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, zero_mul])
    have hE0 : E ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, mul_zero])
    by_contra hnv
    have hdegP : P.degreeOf v = 0 := notMem_vars_iff_degreeOf_eq_zero.mp hnv
    have hdegD : D.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
    rw [hPE, MvPolynomial.degreeOf_mul_eq hD0 hE0] at hdegP
    omega
  intro D hD1 hD2
  have hP1' : rename (v12Tuple b₁) P₁ ≠ 0 := fun h0 ↦
    hP₁ (rename_injective _ (fun i j hij ↦ congrArg Prod.snd (v12Tuple_injective (a₁ := (b₁, i)) (a₂ := (b₁, j)) hij))
      (h0.trans (map_zero _).symm))
  have hP2' : rename (v12Tuple b₂) P₂ ≠ 0 := fun h0 ↦
    hP₂ (rename_injective _ (fun i j hij ↦ congrArg Prod.snd (v12Tuple_injective (a₁ := (b₂, i)) (a₂ := (b₂, j)) hij))
      (h0.trans (map_zero _).symm))
  have hD0 : D ≠ 0 := fun h0 ↦ hP1' (by rcases hD1 with ⟨E, hE⟩; rw [hE, h0, zero_mul])
  have hD_empty : D.vars = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
    obtain ⟨i₁, _, he1⟩ := Finset.mem_image.mp (vars_rename _ P₁ (hvars_dvd hP1' hD1 hv))
    obtain ⟨i₂, _, he2⟩ := Finset.mem_image.mp (vars_rename _ P₂ (hvars_dvd hP2' hD2 hv))
    exact hb (congrArg Prod.fst (v12Tuple_injective (a₁ := (b₁, i₁)) (a₂ := (b₂, i₂)) (he1.trans he2.symm)))
  have hD_eq : D = C (D.coeff 0) := by
    ext m; by_cases hm : m = 0
    · subst hm; simp
    · rw [coeff_C, if_neg (Ne.symm hm)]
      by_contra hmc
      obtain ⟨v, hv⟩ : ∃ v, m v ≠ 0 := by
        by_contra hall; push Not at hall; exact hm (Finsupp.ext hall)
      have : v ∈ D.vars := (mem_vars_iff_mem_support v).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hmc, Finsupp.mem_support_iff.mpr hv⟩
      rw [hD_empty] at this; exact Finset.notMem_empty v this
  rw [hD_eq]
  have hc0 : D.coeff 0 ≠ 0 := fun h0 ↦ hD0 (by rw [hD_eq, h0, map_zero])
  exact (IsUnit.mk0 _ hc0).map C

/-- **Sweeper on `U₁'` for polynomials independent of `{y₀, y₁}` (on `{a w = 0 | w ∈ S₀}`):**
Given `S₀ ⊆ {a01V, a12V, a02V}` and `R` independent of `{w3Sub 0, w3Sub 1}` (plus `w23V` if `a02V ∈ S₀`),
if `eval (upperProf Q a 1) R = 0` on a dense open subset of `{∀ w ∈ S₀, a w = 0}`, then `R = 0`! -/
theorem eq_zero_of_eval_upperProf_zero_U1_no01 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {R : MvPolynomial NonTop4 K}
    (hR0 : w3Sub 0 ∉ R.vars) (hR1 : w3Sub 1 ∉ R.vars)
    {S₀ : Finset (InitialVertex 4)}
    (hS₀ : ∀ w ∈ S₀, w = a01V ∨ w = lowerInitSub 1 (w3Sub 1) ∨ w = lowerInitSub 2 (w3Sub 0))
    (hR23 : lowerInitSub 2 (w3Sub 0) ∈ S₀ → w2Sub 2 3 (by decide) ∉ R.vars)
    {G : MvPolynomial (InitialVertex 4) K}
    (hG_ex : ∃ a : InitialData 4 K, (∀ w ∈ S₀, a w = 0) ∧ eval a G ≠ 0)
    (hvan : ∀ a : InitialData 4 K, (∀ w ∈ S₀, a w = 0) → eval a G ≠ 0 → eval (upperProf Q a 1) R = 0) :
    R = 0 := by
  classical
  have hMA := d.hyp.cand.multiAffine
  let a12V : InitialVertex 4 := lowerInitSub 1 (w3Sub 1)
  let a02V : InitialVertex 4 := lowerInitSub 2 (w3Sub 0)
  let e13 : InitialVertex 4 := edgeY5 1 3 (by decide)
  let e14 : InitialVertex 4 := edgeY5 1 4 (by decide)
  have hnot_S0_L34 (m : Fin 5) (hm : m = 3 ∨ m = 4) (w : InitialVertex 4) (hw : w ∈ S₀)
      (P : MvPolynomial NonTop4 K) : w ∉ (rename (lowerInitSub m) P).vars := fun hmem ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hmem)
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2 : w.1 m = true := by
      rcases hS₀ w hw with rfl | rfl | rfl <;> rcases hm with rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
    rw [h1, h2] at this; exact Bool.false_ne_true this
  -- Build augmented guard `G' := G * A(L₃') * A(L₄') * W_{y₂}(L₃') * W_{y₂}(L₄')` nonzero on `S₀`!
  have hren_ne (m : Fin 5) (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub m) P ≠ 0 :=
    fun h0 ↦ hP (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let Aux : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 3) (topASub Q) * rename (lowerInitSub 4) (topASub Q) *
    rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 1)) *
    rename (lowerInitSub 4) (wronskianSub Q (upSlot 4 1))
  have hAux_ne : Aux ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hren_ne 3 _ (coprime_topABSub_of_topB0 d.hyp).1)
      (hren_ne 4 _ (coprime_topABSub_of_topB0 d.hyp).1))
      (hren_ne 3 _ (wronskianSub_ne_zero_of_topB0 d.hyp _)))
      (hren_ne 4 _ (wronskianSub_ne_zero_of_topB0 d.hyp _))
  have hAux_notS0 (w : InitialVertex 4) (hw : w ∈ S₀) : w ∉ Aux.vars := fun hm ↦ by
    dsimp only [Aux] at hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h123 | h4
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h123) with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
        · exact hnot_S0_L34 3 (Or.inl rfl) w hw _ h1
        · exact hnot_S0_L34 4 (Or.inr rfl) w hw _ h2
      · exact hnot_S0_L34 3 (Or.inl rfl) w hw _ h3
    · exact hnot_S0_L34 4 (Or.inr rfl) w hw _ h4
  -- Project `G` and `Aux` to `InitialVertex 4 \ S₀` (by evaluating `w ∈ S₀` at `0`):
  let zeroS0 (a : InitialData 4 K) : InitialData 4 K := fun w ↦ if w ∈ S₀ then 0 else a w
  let killS0 (P : MvPolynomial (InitialVertex 4) K) : MvPolynomial (InitialVertex 4) K :=
    MvPolynomial.aeval (fun w ↦ if w ∈ S₀ then 0 else X w) P
  have hkillS0_ev (P : MvPolynomial (InitialVertex 4) K) (a : InitialData 4 K) :
      eval a (killS0 P) = eval (zeroS0 a) P := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [killS0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [killS0, map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p w hp =>
      simp only [killS0, map_mul, MvPolynomial.aeval_X, eval_X] at hp ⊢
      rw [hp]; congr 1; dsimp only [zeroS0]; split_ifs <;> simp
  have hG_kill_ne : killS0 G ≠ 0 := by
    obtain ⟨a₀, ha₀, hne⟩ := hG_ex
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    rw [hkillS0_ev, map_zero] at this
    have hz : zeroS0 a₀ = a₀ := funext fun w ↦ by dsimp only [zeroS0]; split_ifs with hw; exact (ha₀ w hw).symm; rfl
    rw [hz] at this; exact hne this
  have hAux_kill_eq : killS0 Aux = Aux := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_)
    rw [map_sub, hkillS0_ev]
    refine sub_eq_zero.mpr (eval_eq_of_eq_on_vars fun w hw ↦ ?_)
    dsimp only [zeroS0]; rw [if_neg (fun hm ↦ hAux_notS0 w hm hw)]
  -- Show `eval (update (update (a ∘ upperInitMap 1) (w3Sub 2) z₂) (w3Sub 3) z₃) R = 0` for all `z₂, z₃ : K`!
  have hpeel (z₂ z₃ : K) : evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 3) z₃ R) = 0 := by
    -- Helper: `vars` of `evalOneVar v z P` are `⊆ P.vars \ {v}`:
    have hev1_vars (v : NonTop4) (z : K) (P : MvPolynomial NonTop4 K) :
        v ∉ (evalOneVar v z P).vars ∧ (evalOneVar v z P).vars ⊆ P.vars := by
      refine ⟨?_, ?_⟩
      · unfold evalOneVar; induction P using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add]; exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hp hq
        | mul_X p w ih =>
          rw [map_mul, aeval_X]
          refine fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim ih fun hw ↦ ?_
          by_cases h2 : w = v
          · subst h2; simp at hw
          · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton] at hw; exact h2 hw.symm
      · intro w hw; by_contra hnw; unfold evalOneVar at hw
        have hind : ∀ T : MvPolynomial NonTop4 K, (∀ x ∈ T.vars, x ≠ w) →
            w ∉ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) v (C z)) T).vars := by
          intro T hT; rw [T.as_sum, map_sum]; intro hmem
          obtain ⟨d', hd', hwd'⟩ := (mem_vars_iff_mem_support w).mp hmem
          have hne : (∑ m ∈ T.support, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) v (C z))
              (monomial m (T.coeff m))).coeff d' ≠ 0 := MvPolynomial.mem_support_iff.mp hd'
          rw [coeff_sum] at hne; obtain ⟨m, hmT, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have hwm' : w ∈ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) v (C z))
              (monomial m (T.coeff m))).vars :=
            (mem_vars_iff_mem_support w).mpr ⟨d', MvPolynomial.mem_support_iff.mpr hterm, hwd'⟩
          rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod] at hwm'
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hwm') with hC | hpr
          · simp only [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at hC; exact Finset.notMem_empty w hC
          · have hpr_sub : ∀ s : Finset NonTop4, (∀ x ∈ s, x ≠ w) →
                w ∉ (∏ x ∈ s, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) v (C z))
                  ((X x : MvPolynomial NonTop4 K) ^ m x)).vars := by
              intro s hs; induction s using Finset.induction_on with
              | empty => simp
              | @insert a s' has ihs =>
                rw [Finset.prod_insert has]; intro hm'
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm') with ha' | hs'
                · rw [map_pow, aeval_X] at ha'
                  have hpow : ∀ n : ℕ, ∀ p : MvPolynomial NonTop4 K, w ∉ p.vars → w ∉ (p ^ n).vars := by
                    intro n p hp; induction n with
                    | zero => simp
                    | succ k ihk => rw [pow_succ]; exact fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim ihk hp
                  apply hpow (m a) _ _ ha'
                  by_cases h2 : a = v
                  · subst h2; simp
                  · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton]
                    exact (hs a (Finset.mem_insert_self a s')).symm
                · exact ihs (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)) hs'
            exact hpr_sub m.support (fun x hx ↦ hT x ((mem_vars_iff_mem_support x).mpr ⟨m, hmT, hx⟩)) hpr
        exact hind P (fun x hx he ↦ hnw (he ▸ hx)) hw
    set Rzz := evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 3) z₃ R)
    have hRzz_le2 : ∀ u ∈ Rzz.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
      have hu1 := (hev1_vars (w3Sub 2) z₂ _).2 hu
      have hu0 := (hev1_vars (w3Sub 3) z₃ R).2 hu1
      by_contra hgt
      have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hR0 hu0
      · exact hR1 hu0
      · exact (hev1_vars (w3Sub 2) z₂ _).1 hu
      · exact (hev1_vars (w3Sub 3) z₃ R).1 hu1
    have hRzz_notS0 (u : NonTop4) (hu : u ∈ Rzz.vars) : upperInitMap 1 u ∉ S₀ := fun hm ↦ by
      have hw := hRzz_le2 u hu
      rcases hS₀ _ hm with heq | heq | heq
      · have h1 := upperInitMap_012_bit_self 1 u hw
        have h2 : a01V.1 1 = false := by decide
        rw [heq, h2] at h1; exact Bool.false_ne_true h1
      · have h1 := upperInitMap_012_bit_self 1 u hw
        have h2 : a12V.1 1 = false := by decide
        rw [heq, h2] at h1; exact Bool.false_ne_true h1
      · have h23 : u = w2Sub 2 3 (by decide) :=
          upperInitMap_inj_on_le2 1 u (w2Sub 2 3 (by decide)) hw (by decide) (heq.trans (by decide : a02V = upperInitMap 1 (w2Sub 2 3 (by decide))))
        exact hR23 (heq ▸ hm) (h23 ▸ (hev1_vars (w3Sub 3) z₃ R).2 ((hev1_vars (w3Sub 2) z₂ _).2 hu))
    -- Prove `rename (upperInitMap 1) Rzz = 0` on `killS0 G * Aux ≠ 0`!
    have hren0 : rename (upperInitMap 1) Rzz = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hG_kill_ne hAux_ne) fun a ha ↦ ?_
      rw [map_mul, hkillS0_ev] at ha
      have haG := left_ne_zero_of_mul ha
      have haAux := right_ne_zero_of_mul ha
      let a₀ : InitialData 4 K := zeroS0 a
      have ha₀_S0 : ∀ w ∈ S₀, a₀ w = 0 := fun w hw ↦ if_pos hw
      have ha₀_Aux : eval a₀ Aux ≠ 0 := by
        rwa [← hAux_kill_eq, hkillS0_ev] at haAux
      -- `e13` and `e14` are NOT in `S₀`, NOT in `U₁'^{\le 2}`, and `e13 ∉ L₄'`, `e14 ∉ L₃'`!
      have he13_notS0 : e13 ∉ S₀ := fun hm ↦ by rcases hS₀ _ hm with h | h | h <;> (revert h; decide)
      have he14_notS0 : e14 ∉ S₀ := fun hm ↦ by rcases hS₀ _ hm with h | h | h <;> (revert h; decide)
      have hupd_S0 (t₃ t₄ : K) : ∀ w ∈ S₀, update (update a₀ e13 t₃) e14 t₄ w = 0 := fun w hw ↦ by
        rw [update_of_ne (fun (h : w = e14) ↦ by subst h; exact he14_notS0 hw),
          update_of_ne (fun (h : w = e13) ↦ by subst h; exact he13_notS0 hw)]
        exact ha₀_S0 w hw
      have hupd_U1_le2 (t₃ t₄ : K) (u : NonTop4) (hu : Cube.weight u.1 ≤ 2) :
          upperProf Q (update (update a₀ e13 t₃) e14 t₄) 1 u = a₀ (upperInitMap 1 u) := by
        have hlt := upperInitMap_weight_lt4 1 u hu
        rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hu]
        rw [update_of_ne, update_of_ne]
        · intro heq; have h1 := upperInitMap_012_bit_self 1 u hu
          have h2 : e13.1 1 = false := by decide
          rw [heq, h2] at h1; exact Bool.false_ne_true h1
        · intro heq; have h1 := upperInitMap_012_bit_self 1 u hu
          have h2 : e14.1 1 = false := by decide
          rw [heq, h2] at h1; exact Bool.false_ne_true h1
      -- Fix any `t₄ : K` such that `polyInVar e13 (update a₀ e14 t₄) (G * rename (lowerInitSub 3) (topASub Q)) ≠ 0`,
      -- and first peel `z₂ = lowerZ Q id (update (update a₀ e13 t₃) e14 t₄) 3` via `t₃`!
      have hnot_e13_L4 (P : MvPolynomial NonTop4 K) : e13 ∉ (rename (lowerInitSub 4) P).vars := fun hm ↦ by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) P hm)
        have h1 : (lowerInitSub 4 u).1 4 = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2 : e13.1 4 = true := by decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 4) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
      have hnot_e14_L3 (P : MvPolynomial NonTop4 K) : e14 ∉ (rename (lowerInitSub 3) P).vars := fun hm ↦ by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) P hm)
        have h1 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2 : e14.1 3 = true := by decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
      dsimp only [Aux] at ha₀_Aux; simp only [map_mul, eval_rename] at ha₀_Aux
      have hW4_a0 := right_ne_zero_of_mul ha₀_Aux
      have hW3_a0 := right_ne_zero_of_mul (left_ne_zero_of_mul ha₀_Aux)
      have hA4_a0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha₀_Aux))
      have hA3_a0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha₀_Aux))
      -- Helper: for any `b : InitialData 4 K` with `eval (b ∘ lowerInitSub m) (wronskianSub Q (upSlot m 1)) ≠ 0`,
      -- `t ↦ lowerZ Q id (update b (edgeY5 1 m) t) m` is injective on `{t | A(L_m')(t) ≠ 0}`!
      have hlin_L (m : Fin 5) (hm : m = 3 ∨ m = 4) (b : InitialData 4 K)
          (hW : eval (b ∘ lowerInitSub m) (wronskianSub Q (upSlot m 1)) ≠ 0) :
          ∃ pA pB : Polynomial K,
            (∀ t, pA.eval t = eval (update b (edgeY5 1 m (by rcases hm with rfl | rfl <;> decide)) t ∘ lowerInitSub m) (topASub Q)) ∧
            (∀ t, pB.eval t = eval (update b (edgeY5 1 m (by rcases hm with rfl | rfl <;> decide)) t ∘ lowerInitSub m) (topBSub Q)) ∧
            ∀ t₁ t₂, pA.eval t₁ ≠ 0 → pA.eval t₂ ≠ 0 →
              -pB.eval t₁ / pA.eval t₁ = -pB.eval t₂ / pA.eval t₂ → t₁ = t₂ := by
        let em := edgeY5 1 m (by rcases hm with rfl | rfl <;> decide)
        let vm := upSlot m 1
        have hem_eq : lowerInitSub m vm = em := by
          rcases hm with rfl | rfl
          · exact (by decide : lowerInitSub 3 (upSlot 3 1) = edgeY5 1 3 (by decide))
          · exact (by decide : lowerInitSub 4 (upSlot 4 1) = edgeY5 1 4 (by decide))
        have hcomp (t : K) : update b em t ∘ lowerInitSub m = update (b ∘ lowerInitSub m) vm t := funext fun u ↦ by
          dsimp only [Function.comp_apply]
          by_cases hu : u = vm
          · subst hu; rw [hem_eq, update_self, update_self]
          · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective m (he.trans hem_eq.symm))), update_of_ne hu]; rfl
        let pA : Polynomial K := Polynomial.C (MvPolynomial.eval (b ∘ lowerInitSub m) (evalZeroVar vm (topASub Q))) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval (b ∘ lowerInitSub m) (pderiv vm (topASub Q)))
        let pB : Polynomial K := Polynomial.C (MvPolynomial.eval (b ∘ lowerInitSub m) (evalZeroVar vm (topBSub Q))) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval (b ∘ lowerInitSub m) (pderiv vm (topBSub Q)))
        refine ⟨pA, pB, fun t ↦ ?_, fun t ↦ ?_, fun t₁ t₂ hA1 hA2 hrat ↦ ?_⟩
        · rw [hcomp t, eval_update_linear (degreeOf_topASub_le_one hMA vm)]; simp [pA]; ring
        · rw [hcomp t, eval_update_linear (degreeOf_topBSub_le_one hMA vm)]; simp [pB]; ring
        · have hcross : pB.eval t₁ * pA.eval t₂ - pB.eval t₂ * pA.eval t₁ = 0 := by
            have h1 := (div_eq_div_iff hA1 hA2).mp hrat; linear_combination -h1
          have hW_eq : eval (b ∘ lowerInitSub m) (wronskianSub Q vm) =
              eval (b ∘ lowerInitSub m) (pderiv vm (topASub Q)) * eval (b ∘ lowerInitSub m) (evalZeroVar vm (topBSub Q)) -
              eval (b ∘ lowerInitSub m) (evalZeroVar vm (topASub Q)) * eval (b ∘ lowerInitSub m) (pderiv vm (topBSub Q)) := by
            rw [wronskianSub]
            set pa := pderiv vm (topASub Q); set ea := evalZeroVar vm (topASub Q)
            set pb := pderiv vm (topBSub Q); set eb := evalZeroVar vm (topBSub Q)
            have halg : pa * topBSub Q - topASub Q * pb = pa * eb - ea * pb := by
              conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA vm),
                eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA vm)]
              dsimp only [pa, ea, pb, eb]; ring
            rw [halg, map_sub, map_mul, map_mul]
          have hfac : (t₁ - t₂) * eval (b ∘ lowerInitSub m) (wronskianSub Q vm) = 0 := by
            rw [hW_eq]; simp only [pA, pB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hcross
            linear_combination -hcross
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hW)
      -- Step 1: For all `t₄` outside finitely many bad values, `eval (update (update (a₀ ∘ upperInitMap 1) (w3Sub 2) z₂) (w3Sub 3) (lowerZ Q id (update a₀ e14 t₄) 4)) R = 0`!
      have hG_t4_ne : polyInVar e14 a₀ (G * rename (lowerInitSub 4) (topASub Q)) ≠ 0 := fun h0 ↦ by
        have := congrArg (Polynomial.eval (a₀ e14)) h0
        rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero, map_mul, eval_rename] at this
        exact mul_ne_zero haG hA4_a0 this
      have hpeel3 (t₄ : K) (ht4 : (polyInVar e14 a₀ (G * rename (lowerInitSub 4) (topASub Q))).eval t₄ ≠ 0) :
          eval (update (update (a₀ ∘ upperInitMap 1) (w3Sub 2) z₂) (w3Sub 3) (lowerZ Q id (update a₀ e14 t₄) 4)) R = 0 := by
        rw [eval_polyInVar, map_mul, eval_rename] at ht4
        have hG4 := left_ne_zero_of_mul ht4
        have hA4_t := right_ne_zero_of_mul ht4
        let b4 : InitialData 4 K := update a₀ e14 t₄
        have hb4_L3 : b4 ∘ lowerInitSub 3 = a₀ ∘ lowerInitSub 3 := funext fun u ↦ by
          dsimp only [Function.comp_apply, b4]; rw [update_of_ne]; intro heq
          have h1 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
          have h2 : e14.1 3 = true := by decide
          have := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
        obtain ⟨pA3, pB3, hpA3, hpB3, hinj3⟩ := hlin_L 3 (Or.inl rfl) b4 (by rw [hb4_L3]; exact hW3_a0)
        let pG3 := polyInVar e13 b4 (G * rename (lowerInitSub 3) (topASub Q))
        have hpG3_ne : pG3 ≠ 0 := fun h0 ↦ by
          have := congrArg (Polynomial.eval (b4 e13)) h0
          rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero, map_mul, eval_rename, hb4_L3] at this
          exact mul_ne_zero hG4 hA3_a0 this
        let pR2 : Polynomial K := polyInVar (w3Sub 2) (update (a₀ ∘ upperInitMap 1) (w3Sub 3) (lowerZ Q id b4 4)) R
        have hpR2_ev (w : K) : pR2.eval w =
            eval (update (update (a₀ ∘ upperInitMap 1) (w3Sub 2) w) (w3Sub 3) (lowerZ Q id b4 4)) R := by
          dsimp only [pR2]; rw [eval_polyInVar, Function.update_comm (by decide : w3Sub 3 ≠ w3Sub 2)]
        have hpR2_0 : pR2 = 0 := by
          by_contra hpR2_ne
          have hfin : (pG3.roots.toFinset : Set K).Finite := Finset.finite_toSet _
          let good : Set K := {t | pG3.eval t ≠ 0}
          have hgood_inf : good.Infinite := by
            have hsub : (pG3.roots.toFinset : Set K)ᶜ ⊆ good := fun t ht h0 ↦
              (Set.mem_compl_iff _ _).mp ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpG3_ne).mpr h0)))
            exact (Set.Finite.infinite_compl hfin).mono hsub
          let φ : K → K := fun t ↦ -pB3.eval t / pA3.eval t
          have hφ_inj : Set.InjOn φ good := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
            rw [Set.mem_setOf_eq, eval_polyInVar, map_mul, eval_rename] at ht₁ ht₂
            exact hinj3 t₁ t₂ (by rw [hpA3]; exact right_ne_zero_of_mul ht₁)
              (by rw [hpA3]; exact right_ne_zero_of_mul ht₂) hEq
          have himg_inf : (φ '' good).Infinite := hgood_inf.image hφ_inj
          have himg_sub : φ '' good ⊆ (pR2.roots.toFinset : Set K) := by
            rintro _ ⟨t₃, ht₃, rfl⟩
            rw [Set.mem_setOf_eq, eval_polyInVar, map_mul, eval_rename] at ht₃
            have hGt := left_ne_zero_of_mul ht₃
            have hv := hvan (update b4 e13 t₃) (by
              have hcomm : update b4 e13 t₃ = update (update a₀ e13 t₃) e14 t₄ :=
                Function.update_comm (by decide : e14 ≠ e13) t₄ t₃ a₀
              rw [hcomm]; exact hupd_S0 t₃ t₄) hGt
            have hprof : eval (upperProf Q (update b4 e13 t₃) 1) R =
                eval (update (update (a₀ ∘ upperInitMap 1) (w3Sub 2) (φ t₃)) (w3Sub 3) (lowerZ Q id b4 4)) R := by
              refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
              by_cases hw : Cube.weight u.1 ≤ 2
              · have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw; decide
                have hne3 : u ≠ w3Sub 3 := fun h ↦ by subst h; revert hw; decide
                rw [update_of_ne hne3, update_of_ne hne2, Function.comp_apply]
                have hcomm : update b4 e13 t₃ = update (update a₀ e13 t₃) e14 t₄ :=
                  Function.update_comm (by decide : e14 ≠ e13) t₄ t₃ a₀
                rw [hcomm, hupd_U1_le2 t₃ t₄ u hw]
              · have hw3 : Cube.weight u.1 = 3 := by
                  have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
                have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
                  x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
                rcases hmem with rfl | rfl | rfl | rfl
                · exact absurd hu hR0
                · exact absurd hu hR1
                · rw [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), update_self,
                    show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), lowerZ_id_eq hMA]
                  dsimp only [φ]; rw [hpA3 t₃, hpB3 t₃]
                · rw [update_self, show w3Sub 3 = upSlot 1 4 by decide, upperProf_upSlot Q _ (by decide),
                    lowerZ_id_eq hMA, lowerZ_id_eq hMA]
                  have hL4 : update b4 e13 t₃ ∘ lowerInitSub 4 = b4 ∘ lowerInitSub 4 := funext fun x ↦ by
                    dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
                    have h1 : (lowerInitSub 4 x).1 4 = false := by simp [lowerInitSub, lowerInit_val_self]
                    have h2 : e13.1 4 = true := by decide
                    have := congrArg (fun y : InitialVertex 4 ↦ y.1 4) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
                  rw [hL4]
            rw [hprof, ← hpR2_ev] at hv
            exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpR2_ne).mpr hv))
          exact (Finset.finite_toSet _).not_infinite (himg_inf.mono himg_sub)
        have := congrArg (Polynomial.eval z₂) hpR2_0
        rwa [hpR2_ev, Polynomial.eval_zero] at this
      -- Step 2: Peel `z₃` via `t₄`!
      obtain ⟨pA4, pB4, hpA4, hpB4, hinj4⟩ := hlin_L 4 (Or.inr rfl) a₀ hW4_a0
      let pR3 : Polynomial K := polyInVar (w3Sub 3) (update (a₀ ∘ upperInitMap 1) (w3Sub 2) z₂) R
      have hpR3_ev (w : K) : pR3.eval w =
          eval (update (update (a₀ ∘ upperInitMap 1) (w3Sub 2) z₂) (w3Sub 3) w) R :=
        eval_polyInVar (w3Sub 3) (update (a₀ ∘ upperInitMap 1) (w3Sub 2) z₂) R w
      have hpR3_0 : pR3 = 0 := by
        by_contra hpR3_ne
        let pG4 := polyInVar e14 a₀ (G * rename (lowerInitSub 4) (topASub Q))
        let good : Set K := {t | pG4.eval t ≠ 0}
        have hgood_inf : good.Infinite := by
          have hsub : (pG4.roots.toFinset : Set K)ᶜ ⊆ good := fun t ht h0 ↦
            (Set.mem_compl_iff _ _).mp ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_t4_ne).mpr h0)))
          exact (Set.Finite.infinite_compl (Finset.finite_toSet _)).mono hsub
        let φ : K → K := fun t ↦ -pB4.eval t / pA4.eval t
        have hφ_inj : Set.InjOn φ good := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
          rw [Set.mem_setOf_eq, eval_polyInVar, map_mul, eval_rename] at ht₁ ht₂
          exact hinj4 t₁ t₂ (by rw [hpA4]; exact right_ne_zero_of_mul ht₁)
            (by rw [hpA4]; exact right_ne_zero_of_mul ht₂) hEq
        have himg_sub : φ '' good ⊆ (pR3.roots.toFinset : Set K) := by
          rintro _ ⟨t₄, ht₄, rfl⟩
          have hv := hpeel3 t₄ ht₄
          rw [lowerZ_id_eq hMA, ← hpA4 t₄, ← hpB4 t₄] at hv
          change eval (update (update (a₀ ∘ upperInitMap 1) (w3Sub 2) z₂) (w3Sub 3) (φ t₄)) R = 0 at hv
          rw [← hpR3_ev] at hv
          exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpR3_ne).mpr hv))
        exact (Finset.finite_toSet _).not_infinite ((hgood_inf.image hφ_inj).mono himg_sub)
      have hfinal := congrArg (Polynomial.eval z₃) hpR3_0
      rw [hpR3_ev, Polynomial.eval_zero] at hfinal
      rw [eval_rename, eval_evalOneVar, eval_evalOneVar]
      have heq_arg : eval (update (update (a ∘ upperInitMap 1) (w3Sub 2) z₂) (w3Sub 3) z₃) R =
          eval (update (update (a₀ ∘ upperInitMap 1) (w3Sub 2) z₂) (w3Sub 3) z₃) R := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        by_cases h3 : u = w3Sub 3
        · subst h3; simp
        · by_cases h2 : u = w3Sub 2
          · subst h2; simp [h3]
          · rw [update_of_ne h3, update_of_ne h2, update_of_ne h3, update_of_ne h2, Function.comp_apply, Function.comp_apply]
            have hnotS : upperInitMap 1 u ∉ S₀ := by
              have hw : Cube.weight u.1 ≤ 2 := by
                by_contra hgt
                have hw3 : Cube.weight u.1 = 3 := by
                  have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
                have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
                  x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
                rcases hmem with rfl | rfl | rfl | rfl
                · exact hR0 hu
                · exact hR1 hu
                · exact h2 rfl
                · exact h3 rfl
              intro hm; rcases hS₀ _ hm with heq | heq | heq
              · have h1 := upperInitMap_012_bit_self 1 u hw
                have h2' : a01V.1 1 = false := by decide
                rw [heq, h2'] at h1; exact Bool.false_ne_true h1
              · have h1 := upperInitMap_012_bit_self 1 u hw
                have h2' : a12V.1 1 = false := by decide
                rw [heq, h2'] at h1; exact Bool.false_ne_true h1
              · have h23 : u = w2Sub 2 3 (by decide) :=
                  upperInitMap_inj_on_le2 1 u (w2Sub 2 3 (by decide)) hw (by decide)
                    (heq.trans (by decide : a02V = upperInitMap 1 (w2Sub 2 3 (by decide))))
                exact hR23 (heq ▸ hm) (h23 ▸ hu)
            dsimp only [a₀, zeroS0]; rw [if_neg hnotS]
      rw [heq_arg, hfinal]
    -- Pull `rename (upperInitMap 1) Rzz = 0` back via injectivity on `Rzz.vars`:
    let S := {u : NonTop4 // u ∈ Rzz.vars}
    obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := Rzz)
      (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjS : Injective (upperInitMap 1 ∘ Subtype.val : S → InitialVertex 4) := fun x y hxy ↦
      Subtype.ext (upperInitMap_inj_on_le2 1 x.1 y.1 (hRzz_le2 x.1 x.2) (hRzz_le2 y.1 y.2) hxy)
    rw [← hR', rename_rename] at hren0
    rw [← hR', rename_injective _ hinjS (hren0.trans (map_zero _).symm), map_zero]
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
  have h1 := congrArg (MvPolynomial.eval g) (hpeel (g (w3Sub 2)) (g (w3Sub 3)))
  rw [map_zero, eval_evalOneVar, eval_evalOneVar, update_eq_self, update_eq_self] at h1
  exact h1

/-! ## Section 1. Step 4.1: Subcase (iii) and Unconditional Vanishing `(4.6')` -/

/-- Cleared numerator of `eval (upperProf Q a 1) F` for multiaffine `F` with `w3Sub 0 ∉ F.vars`:
equals `A(L₂') * A(L₃') * A(L₄') * eval (upperProf Q a 1) F` whenever `A(L₂'), A(L₃'), A(L₄') ≠ 0`. -/
private def opBool (v : NonTop4) (b : Bool) (P : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
  if b then pderiv v P else evalZeroVar v P

private def numU1_no0 {Q : MvPolynomial (Vertex 4) K} (F : MvPolynomial NonTop4 K) :
    MvPolynomial (InitialVertex 4) K :=
  ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
    (if b1 then -lowerB4 (polyFn Q) 2 else lowerA4 (polyFn Q) 2) *
    (if b2 then -lowerB4 (polyFn Q) 3 else lowerA4 (polyFn Q) 3) *
    (if b3 then -lowerB4 (polyFn Q) 4 else lowerA4 (polyFn Q) 4) *
    rename (upperInitMap 1) (opBool (w3Sub 3) b3 (opBool (w3Sub 2) b2 (opBool (w3Sub 1) b1 F)))

private theorem eval_numU1_no0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {F : MvPolynomial NonTop4 K}
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1) (hF0 : w3Sub 0 ∉ F.vars)
    (a : InitialData 4 K)
    (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0)
    (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0)
    (hA4 : eval (a ∘ lowerInitSub 4) (topASub Q) ≠ 0) :
    eval a (numU1_no0 (Q := Q) F) =
      eval (a ∘ lowerInitSub 2) (topASub Q) * eval (a ∘ lowerInitSub 3) (topASub Q) *
        eval (a ∘ lowerInitSub 4) (topASub Q) * eval (upperProf Q a 1) F := by
  have hMA := d.hyp.cand.multiAffine
  have hd (v u : NonTop4) (b : Bool) (P : MvPolynomial NonTop4 K) :
      (opBool v b P).degreeOf u ≤ P.degreeOf u := by
    cases b <;> [exact degreeOf_evalZeroVar_le v u P; exact degreeOf_pderiv_le v u P]
  have hsub (v : NonTop4) (b : Bool) (P : MvPolynomial NonTop4 K) :
      (opBool v b P).vars ⊆ P.vars := by
    cases b <;> [exact vars_evalZeroVar_subset v P; exact vars_pderiv_sub v P]
  have hnot (v : NonTop4) (b : Bool) (P : MvPolynomial NonTop4 K) (hP : P.degreeOf v ≤ 1) :
      v ∉ (opBool v b P).vars := by
    cases b <;> [exact notMem_vars_evalZeroVar v P; exact notMem_vars_pderiv_of_degreeOf_le_one hP]
  have hstep (v : NonTop4) (P : MvPolynomial NonTop4 K) (hP : P.degreeOf v ≤ 1) :
      P = ∑ b : Bool, (if b then X v else 1) * opBool v b P := by
    simp only [Fintype.sum_bool, opBool, ↓reduceIte, Bool.false_eq_true, one_mul]
    exact eq_X_mul_pderiv_add_evalZeroVar hP
  have hF_exp : F = ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
      (if b1 then X (w3Sub 1) else 1) * (if b2 then X (w3Sub 2) else 1) * (if b3 then X (w3Sub 3) else 1) *
      opBool (w3Sub 3) b3 (opBool (w3Sub 2) b2 (opBool (w3Sub 1) b1 F)) := by
    conv_lhs => rw [hstep (w3Sub 1) F (hFdeg (w3Sub 1))]
    refine Finset.sum_congr rfl fun b1 _ ↦ ?_
    let F1 := opBool (w3Sub 1) b1 F
    conv_lhs => rw [show opBool (w3Sub 1) b1 F = F1 from rfl,
      hstep (w3Sub 2) F1 ((hd _ _ b1 F).trans (hFdeg _)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ ↦ ?_
    let F2 := opBool (w3Sub 2) b2 F1
    conv_lhs => rw [show opBool (w3Sub 2) b2 F1 = F2 from rfl,
      hstep (w3Sub 3) F2 ((hd _ _ b2 F1).trans ((hd _ _ b1 F).trans (hFdeg _))), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b3 _ ↦ ?_; dsimp only [F2, F1]; ring
  have hy1 : upperProf Q a 1 (w3Sub 1) = lowerZ Q id a 2 := by
    rw [show w3Sub 1 = upSlot 1 2 by decide]; exact upperProf_upSlot Q a (by decide)
  have hy2 : upperProf Q a 1 (w3Sub 2) = lowerZ Q id a 3 := by
    rw [show w3Sub 2 = upSlot 1 3 by decide]; exact upperProf_upSlot Q a (by decide)
  have hy3 : upperProf Q a 1 (w3Sub 3) = lowerZ Q id a 4 := by
    rw [show w3Sub 3 = upSlot 1 4 by decide]; exact upperProf_upSlot Q a (by decide)
  conv_rhs => rw [hF_exp]
  simp only [numU1_no0, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦ Finset.sum_congr rfl fun b3 _ ↦ ?_
  have hle2 : ∀ u ∈ (opBool (w3Sub 3) b3 (opBool (w3Sub 2) b2 (opBool (w3Sub 1) b1 F))).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
    by_contra hgt
    have hw3 : Cube.weight u.1 = 3 := by
      have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
    have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
      x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hF0 (hsub _ _ _ (hsub _ _ _ (hsub _ _ _ hu)))
    · exact hnot (w3Sub 1) b1 F (hFdeg _) (hsub _ _ _ (hsub _ _ _ hu))
    · exact hnot (w3Sub 2) b2 _ ((hd _ _ b1 F).trans (hFdeg _)) (hsub _ _ _ hu)
    · exact hnot (w3Sub 3) b3 _ ((hd _ _ b2 _).trans ((hd _ _ b1 F).trans (hFdeg _))) hu
  rw [map_mul, map_mul, map_mul, eval_rename_upperInitMap Q a 1 hle2]
  rw [map_mul, map_mul, map_mul]
  cases b1 <;> cases b2 <;> cases b3 <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, map_neg, map_one, eval_X, hy1, hy2, hy3,
      lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, lowerZ_id_eq hMA];
     field_simp [hA2, hA3, hA4]; try ring)

private theorem numU1_no0_notMem_a01 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {F : MvPolynomial NonTop4 K}
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1) (hF0 : w3Sub 0 ∉ F.vars) :
    a01V ∉ (numU1_no0 (Q := Q) F).vars := by
  classical
  have hnot_L (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (P : MvPolynomial NonTop4 K) :
      a01V ∉ (rename (lowerInitSub m) P).vars := fun hm' ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hm')
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2 : a01V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
  intro hm
  have hmem_bool : ∀ {f : Bool → MvPolynomial (InitialVertex 4) K},
      a01V ∈ (∑ b : Bool, f b).vars → ∃ b : Bool, a01V ∈ (f b).vars := by
    intro f h
    rw [Fintype.sum_bool] at h
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h) with h1 | h2
    · exact ⟨true, h1⟩
    · exact ⟨false, h2⟩
  dsimp only [numU1_no0] at hm
  obtain ⟨b1, hm1⟩ := hmem_bool hm
  obtain ⟨b2, hm2⟩ := hmem_bool hm1
  obtain ⟨b3, hm3⟩ := hmem_bool hm2
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm3) with h123 | hren
  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h123) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
      · cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.vars_neg,
          lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA] at h1 <;>
          exact hnot_L 2 (Or.inl rfl) _ h1
      · cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.vars_neg,
          lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA] at h2 <;>
          exact hnot_L 3 (Or.inr (Or.inl rfl)) _ h2
    · cases b3 <;> simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.vars_neg,
        lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA] at h3 <;>
        exact hnot_L 4 (Or.inr (Or.inr rfl)) _ h3
  · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) _ hren)
    have hsub (v : NonTop4) (b : Bool) (P : MvPolynomial NonTop4 K) :
        (opBool v b P).vars ⊆ P.vars := by
      cases b <;> [exact vars_evalZeroVar_subset v P; exact vars_pderiv_sub v P]
    have hd (v x : NonTop4) (b : Bool) (P : MvPolynomial NonTop4 K) :
        (opBool v b P).degreeOf x ≤ P.degreeOf x := by
      cases b <;> [exact degreeOf_evalZeroVar_le v x P; exact degreeOf_pderiv_le v x P]
    have hnot (v : NonTop4) (b : Bool) (P : MvPolynomial NonTop4 K) (hP : P.degreeOf v ≤ 1) :
        v ∉ (opBool v b P).vars := by
      cases b <;> [exact notMem_vars_evalZeroVar v P; exact notMem_vars_pderiv_of_degreeOf_le_one hP]
    have hw : Cube.weight u.1 ≤ 2 := by
      by_contra hgt
      have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hF0 (hsub _ _ _ (hsub _ _ _ (hsub _ _ _ hu)))
      · exact hnot (w3Sub 1) b1 F (hFdeg _) (hsub _ _ _ (hsub _ _ _ hu))
      · exact hnot (w3Sub 2) b2 _ ((hd _ _ b1 F).trans (hFdeg _)) (hsub _ _ _ hu)
      · exact hnot (w3Sub 3) b3 _ ((hd _ _ b2 _).trans ((hd _ _ b1 F).trans (hFdeg _))) hu
    have h1 := upperInitMap_012_bit_self 1 u hw
    have h2 : a01V.1 1 = false := by decide
    rw [heq, h2] at h1; exact Bool.false_ne_true h1

private theorem numU1_no0_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {F : MvPolynomial NonTop4 K} (hFne : F ≠ 0)
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1) (hF0 : w3Sub 0 ∉ F.vars) :
    numU1_no0 (Q := Q) F ≠ 0 := by
  classical
  intro h0
  have hMA := d.hyp.cand.multiAffine
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 d.hyp).1
  have hren_ne (m : Fin 5) (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub m) P ≠ 0 :=
    fun h ↦ hP (rename_injective _ (lowerInitSub_injective m) (h.trans (map_zero _).symm))
  -- Expand `F = F0 + X (w3Sub 1) * F1`, prove `F0 = 0` and `F1 = 0` by sweeping `y₁ = z₂` via `edgeY5 1 2`!
  let F0 := evalZeroVar (w3Sub 1) F
  let F1 := pderiv (w3Sub 1) F
  have hF_dec : F = F0 + X (w3Sub 1) * F1 := by
    have := eq_X_mul_pderiv_add_evalZeroVar (hFdeg (w3Sub 1)); dsimp only [F0, F1]; linear_combination this
  have hF0_not : w3Sub 0 ∉ F0.vars ∧ w3Sub 1 ∉ F0.vars :=
    ⟨fun hm ↦ hF0 (vars_evalZeroVar_subset _ _ hm), notMem_vars_evalZeroVar _ _⟩
  have hF1_not : w3Sub 0 ∉ F1.vars ∧ w3Sub 1 ∉ F1.vars :=
    ⟨fun hm ↦ hF0 (vars_pderiv_sub _ _ hm), notMem_vars_pderiv_of_degreeOf_le_one (hFdeg _)⟩
  let G : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    rename (lowerInitSub 4) (topASub Q) * rename (lowerInitSub 2) (wronskianSub Q (upSlot 2 1))
  have hG_ne : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hren_ne 2 _ hA_ne) (hren_ne 3 _ hA_ne))
      (hren_ne 4 _ hA_ne)) (hren_ne 2 _ (wronskianSub_ne_zero_of_topB0 d.hyp _))
  have hboth (a : InitialData 4 K) (haG : eval a G ≠ 0) :
      eval (upperProf Q a 1) F0 = 0 ∧ eval (upperProf Q a 1) F1 = 0 := by
    dsimp only [G] at haG; simp only [map_mul, eval_rename] at haG
    have hW2 := right_ne_zero_of_mul haG
    have hA4 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have hA3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
    have hA2 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
    let e12 := edgeY5 1 2 (by decide)
    let v12 := upSlot 2 1
    have he12 : lowerInitSub 2 v12 = e12 := by decide
    have hcomp (t : K) : update a e12 t ∘ lowerInitSub 2 = update (a ∘ lowerInitSub 2) v12 t := funext fun u ↦ by
      dsimp only [Function.comp_apply]
      by_cases hu : u = v12
      · subst hu; rw [he12, update_self, update_self]
      · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 2 (he.trans he12.symm))), update_of_ne hu]; rfl
    have hL34 (m : Fin 5) (hm : m = 3 ∨ m = 4) (t : K) : update a e12 t ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
      dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : e12.1 m = true := by rcases hm with rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
    have hU1_indep (R : MvPolynomial NonTop4 K) (hR0 : w3Sub 0 ∉ R.vars) (hR1 : w3Sub 1 ∉ R.vars) (t : K) :
        eval (upperProf Q (update a e12 t) 1) R = eval (upperProf Q a 1) R := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 1 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hw, update_of_ne]
        intro heq; have h1 := upperInitMap_012_bit_self 1 u hw
        have h2 : e12.1 1 = false := by decide
        rw [heq, h2] at h1; exact Bool.false_ne_true h1
      · have hw3 : Cube.weight u.1 = 3 := by
          have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
          x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu hR0
        · exact absurd hu hR1
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL34 3 (Or.inl rfl) t]
        · rw [show w3Sub 3 = upSlot 1 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL34 4 (Or.inr rfl) t]
    let pA := polyInVar v12 (a ∘ lowerInitSub 2) (topASub Q)
    let pB := polyInVar v12 (a ∘ lowerInitSub 2) (topBSub Q)
    have hpA_ne : pA ≠ 0 := fun hp ↦ by
      have := congrArg (Polynomial.eval (a e12)) hp
      rw [eval_polyInVar, ← hcomp, update_eq_self, Polynomial.eval_zero] at this; exact hA2 this
    obtain ⟨t₁, ht1_nm⟩ := Infinite.exists_notMem_finset pA.roots.toFinset
    obtain ⟨t₂, ht2_nm⟩ := Infinite.exists_notMem_finset (insert t₁ pA.roots.toFinset)
    have ht12 : t₁ ≠ t₂ := fun h ↦ ht2_nm (h ▸ Finset.mem_insert_self _ _)
    have hpA1 : pA.eval t₁ ≠ 0 := fun h ↦ ht1_nm (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpA_ne).mpr h))
    have hpA2 : pA.eval t₂ ≠ 0 := fun h ↦ ht2_nm (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpA_ne).mpr h)))
    have heq_t (t : K) (hAt : pA.eval t ≠ 0) :
        eval (upperProf Q a 1) F0 + lowerZ Q id (update a e12 t) 2 * eval (upperProf Q a 1) F1 = 0 := by
      have hA2t : eval (update a e12 t ∘ lowerInitSub 2) (topASub Q) ≠ 0 := by
        rwa [eval_polyInVar, ← hcomp] at hAt
      have hev := congrArg (MvPolynomial.eval (update a e12 t)) h0
      rw [map_zero, eval_numU1_no0 d hFdeg hF0 _ hA2t (by rw [hL34 3 (Or.inl rfl) t]; exact hA3)
        (by rw [hL34 4 (Or.inr rfl) t]; exact hA4)] at hev
      have hF_t := (mul_eq_zero.mp hev).resolve_left (mul_ne_zero (mul_ne_zero hA2t
        (by rw [hL34 3 (Or.inl rfl) t]; exact hA3)) (by rw [hL34 4 (Or.inr rfl) t]; exact hA4))
      rw [hF_dec, map_add, map_mul, eval_X, show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide),
        hU1_indep F0 hF0_not.1 hF0_not.2 t, hU1_indep F1 hF1_not.1 hF1_not.2 t] at hF_t
      exact hF_t
    have hz12 : lowerZ Q id (update a e12 t₁) 2 ≠ lowerZ Q id (update a e12 t₂) 2 := by
      intro hzeq
      rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, hcomp, hcomp] at hzeq
      have hA1' : eval (update (a ∘ lowerInitSub 2) v12 t₁) (topASub Q) ≠ 0 := by rwa [eval_polyInVar] at hpA1
      have hA2' : eval (update (a ∘ lowerInitSub 2) v12 t₂) (topASub Q) ≠ 0 := by rwa [eval_polyInVar] at hpA2
      have hcross := (div_eq_div_iff hA1' hA2').mp hzeq
      rw [eval_update_linear (degreeOf_topASub_le_one hMA v12), eval_update_linear (degreeOf_topASub_le_one hMA v12),
        eval_update_linear (degreeOf_topBSub_le_one hMA v12), eval_update_linear (degreeOf_topBSub_le_one hMA v12)] at hcross
      have hW_eq : eval (a ∘ lowerInitSub 2) (wronskianSub Q v12) =
          eval (a ∘ lowerInitSub 2) (pderiv v12 (topASub Q)) * eval (a ∘ lowerInitSub 2) (evalZeroVar v12 (topBSub Q)) -
          eval (a ∘ lowerInitSub 2) (evalZeroVar v12 (topASub Q)) * eval (a ∘ lowerInitSub 2) (pderiv v12 (topBSub Q)) := by
        rw [wronskianSub]
        set pa := pderiv v12 (topASub Q); set ea := evalZeroVar v12 (topASub Q)
        set pb := pderiv v12 (topBSub Q); set eb := evalZeroVar v12 (topBSub Q)
        have halg : pa * topBSub Q - topASub Q * pb = pa * eb - ea * pb := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA v12),
            eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA v12)]
          dsimp only [pa, ea, pb, eb]; ring
        rw [halg, map_sub, map_mul, map_mul]
      have hfac : (t₁ - t₂) * eval (a ∘ lowerInitSub 2) (wronskianSub Q v12) = 0 := by
        rw [hW_eq]; linear_combination hcross
      exact ht12 (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hW2))
    have h1 := heq_t t₁ hpA1
    have h2 := heq_t t₂ hpA2
    have hF1_0 : eval (upperProf Q a 1) F1 = 0 :=
      (mul_eq_zero.mp (show (lowerZ Q id (update a e12 t₁) 2 - lowerZ Q id (update a e12 t₂) 2) *
        eval (upperProf Q a 1) F1 = 0 by linear_combination h1 - h2)).resolve_left (sub_ne_zero.mpr hz12)
    rw [hF1_0, mul_zero, add_zero] at h1
    exact ⟨h1, hF1_0⟩
  have hG_ex : ∃ a : InitialData 4 K, (∀ w ∈ (∅ : Finset (InitialVertex 4)), a w = 0) ∧ eval a G ≠ 0 := by
    obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
    exact ⟨a, fun _ hw ↦ absurd hw (Finset.notMem_empty _), ha⟩
  have hF0_0 : F0 = 0 := eq_zero_of_eval_upperProf_zero_U1_no01 d hF0_not.1 hF0_not.2
    (S₀ := ∅) (fun _ hw ↦ absurd hw (Finset.notMem_empty _)) (fun hw ↦ absurd hw (Finset.notMem_empty _))
    hG_ex fun a _ haG ↦ (hboth a haG).1
  have hF1_0 : F1 = 0 := eq_zero_of_eval_upperProf_zero_U1_no01 d hF1_not.1 hF1_not.2
    (S₀ := ∅) (fun _ hw ↦ absurd hw (Finset.notMem_empty _)) (fun hw ↦ absurd hw (Finset.notMem_empty _))
    hG_ex fun a _ haG ↦ (hboth a haG).2
  exact hFne (by rw [hF_dec, hF0_0, hF1_0, mul_zero, add_zero])

set_option maxHeartbeats 1600000 in
/-- **Subcase (iii), Step 1:** If `A|_{w₂₃=0, y₀=0} = 0`, then `Bhat|_{w₂₃=0, y₁=0} = 0`. -/
private theorem case4C_subcase_iii_step1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4CNormData Q)
    (hA23_0 : evalZeroVar (w3Sub 0) (evalZeroVar (w2Sub 2 3 (by decide)) (topASub Q)) = 0) :
    evalZeroVar (w3Sub 1) (evalZeroVar (w2Sub 2 3 (by decide)) c.d.Bhat) = 0 := by
  classical
  let w23V : NonTop4 := w2Sub 2 3 (by decide)
  have hMA := c.d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  set R := evalZeroVar (w3Sub 1) (evalZeroVar w23V c.d.Bhat)
  have hR_le2_or_y2 : ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
    by_contra h
    push Not at h
    have hw3 : Cube.weight u.1 = 3 := by
      have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
    have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
      x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
    rcases hmem with rfl | rfl | rfl | rfl
    · exact c.d.hnot0 (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hu))
    · exact notMem_vars_evalZeroVar (w3Sub 1) _ hu
    · exact h.2 rfl
    · exact c.d.hnot3 (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hu))
  have hR_not23 : w23V ∉ R.vars := fun hm ↦ notMem_vars_evalZeroVar w23V c.d.Bhat (vars_evalZeroVar_subset _ _ hm)
  have hren_ne (m : Fin 5) (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub m) P ≠ 0 :=
    fun h ↦ hP (rename_injective _ (lowerInitSub_injective m) (h.trans (map_zero _).symm))
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 c.d.hyp).1
  let A_y0 := evalZeroVar (w3Sub 0) (topASub Q)
  have hA_y0_ne : A_y0 ≠ 0 := c.d.hA_y0_ne
  have hA_y0_deg : ∀ u : NonTop4, A_y0.degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalZeroVar_le _ u _).trans (hA_deg u)
  let G : MvPolynomial (InitialVertex 4) K :=
    X a04V * X a34V *
    rename (lowerInitSub 0) A_y0 * rename (lowerInitSub 1) A_y0 *
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) * rename (lowerInitSub 4) (topASub Q) *
    rename (lowerInitSub 0) c.d.Bhat * rename (lowerInitSub 4) c.d.Bhat *
    numU1_no0 (Q := Q) A_y0
  have hG_ne : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (X_ne_zero a04V) (X_ne_zero a34V)) (hren_ne 0 _ hA_y0_ne)) (hren_ne 1 _ hA_y0_ne))
      (hren_ne 2 _ hA_ne)) (hren_ne 3 _ hA_ne)) (hren_ne 4 _ hA_ne))
      (hren_ne 0 _ c.d.hBhat_ne)) (hren_ne 4 _ c.d.hBhat_ne))
      (numU1_no0_ne_zero c.d hA_y0_ne hA_y0_deg (notMem_vars_evalZeroVar _ _))
  have hnot_a01_G : a01V ∉ G.vars := by
    have hnot_L01 (m : Fin 5) (hm : m = 0 ∨ m = 1) (P : MvPolynomial NonTop4 K) (hP : w3Sub 0 ∉ P.vars) :
        a01V ∉ (rename (lowerInitSub m) P).vars := fun hm' ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hm')
      rcases hm with rfl | rfl
      · exact hP ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
      · exact hP ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
    have hnot_L234 (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (P : MvPolynomial NonTop4 K) :
        a01V ∉ (rename (lowerInitSub m) P).vars := fun hm' ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hm')
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : a01V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
    have hX (w : InitialVertex 4) (hw : w ≠ a01V) : a01V ∉ (X w : MvPolynomial (InitialVertex 4) K).vars := by
      simp [MvPolynomial.vars_X, hw.symm]
    have hmul : ∀ {P1 P2 : MvPolynomial (InitialVertex 4) K}, a01V ∉ P1.vars → a01V ∉ P2.vars → a01V ∉ (P1 * P2).vars :=
      fun h1 h2 hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
    exact hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
      (hX a04V (by decide)) (hX a34V (by decide)))
      (hnot_L01 0 (Or.inl rfl) A_y0 (notMem_vars_evalZeroVar _ _)))
      (hnot_L01 1 (Or.inr rfl) A_y0 (notMem_vars_evalZeroVar _ _)))
      (hnot_L234 2 (Or.inl rfl) _))
      (hnot_L234 3 (Or.inr (Or.inl rfl)) _))
      (hnot_L234 4 (Or.inr (Or.inr rfl)) _))
      (hnot_L01 0 (Or.inl rfl) c.d.Bhat c.d.hnot0))
      (hnot_L234 4 (Or.inr (Or.inr rfl)) _))
      (numU1_no0_notMem_a01 hMA hA_y0_deg (notMem_vars_evalZeroVar _ _))
  refine eq_zero_of_eval_upperProf_zero_S8_U2 c.d hR_le2_or_y2 hG_ne fun a haG ↦ ?_
  let a₀ : InitialData 4 K := update a a01V 0
  have ha₀_G : eval a₀ G ≠ 0 := by rwa [eval_update_of_notMem hnot_a01_G]
  have hR_eq : eval (upperProf Q a 2) R = eval (upperProf Q a₀ 2) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    rcases hR_le2_or_y2 u hu with hw | rfl
    · have hlt := upperInitMap_weight_lt4 2 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw]
      dsimp only [a₀]; rw [update_of_ne]; intro heq
      have h23 : u = w23V := upperInitMap_inj_on_le2 2 u w23V hw (by decide)
        (heq.trans (by decide : a01V = upperInitMap 2 w23V))
      exact hR_not23 (h23 ▸ hu)
    · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        lowerZ_id_eq hMA, lowerZ_id_eq hMA]
      have hL3 : a₀ ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 := funext fun x ↦ by
        dsimp only [Function.comp_apply, a₀]; rw [update_of_ne]; intro heq
        have h1 : (lowerInitSub 3 x).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2 : a01V.1 3 = true := by decide
        have := congrArg (fun y : InitialVertex 4 ↦ y.1 3) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
      rw [hL3]
  rw [hR_eq]
  dsimp only [G] at ha₀_G; simp only [map_mul, eval_X, eval_rename] at ha₀_G
  have hnumA1 := right_ne_zero_of_mul ha₀_G; have h9 := left_ne_zero_of_mul ha₀_G
  have hB4 := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
  have hB0 := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
  have hA4 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
  have hA3 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
  have hA2 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
  have hA1_0 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
  have hA0_0 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
  have ha34 := right_ne_zero_of_mul h2
  have ha04 := left_ne_zero_of_mul h2
  -- Vary `t := a01V` around `0`: clear `A(L₀')(t) * A(L₁')(t)` in `(4.2)` and set `t = 0`!
  let at_ (t : K) : InitialData 4 K := update a₀ a01V t
  have hat_L234 (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (t : K) : at_ t ∘ lowerInitSub m = a₀ ∘ lowerInitSub m := funext fun u ↦ by
    dsimp only [Function.comp_apply, at_]; rw [update_of_ne]; intro heq
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2 : a01V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
  let pA0 := polyInVar a01V a₀ (rename (lowerInitSub 0) (topASub Q))
  let pA1 := polyInVar a01V a₀ (rename (lowerInitSub 1) (topASub Q))
  have hpA0_0 : pA0.eval 0 = eval (a₀ ∘ lowerInitSub 0) A_y0 := by
    rw [eval_polyInVar, eval_rename, eval_evalZeroVar]
    refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
    dsimp only [Function.comp_apply]
    by_cases hu : u = w3Sub 0
    · subst hu; rw [show lowerInitSub 0 (w3Sub 0) = a01V by decide, update_self, update_self]
    · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 0 (he.trans (by decide)))), update_of_ne hu]; rfl
  have hpA1_0 : pA1.eval 0 = eval (a₀ ∘ lowerInitSub 1) A_y0 := by
    rw [eval_polyInVar, eval_rename, eval_evalZeroVar]
    refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
    dsimp only [Function.comp_apply]
    by_cases hu : u = w3Sub 0
    · subst hu; rw [show lowerInitSub 1 (w3Sub 0) = a01V by decide, update_self, update_self]
    · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 1 (he.trans (by decide)))), update_of_ne hu]; rfl
  have hpA0_ne : pA0 ≠ 0 := fun h ↦ hA0_0 (by rw [← hpA0_0, h, Polynomial.eval_zero])
  have hpA1_ne : pA1 ≠ 0 := fun h ↦ hA1_0 (by rw [← hpA1_0, h, Polynomial.eval_zero])
  -- Build univariate polynomials in `t` for cleared `A(U₁')`, `A(U₂')`, `Bhat(U₂')`!
  have hU1_indep (P : MvPolynomial NonTop4 K) (hP0 : w3Sub 0 ∉ P.vars) (t : K) :
      eval (upperProf Q (at_ t) 1) P = eval (upperProf Q a₀ 1) P := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 1 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hw]
      dsimp only [at_]; rw [update_of_ne]; intro heq
      have h1 := upperInitMap_012_bit_self 1 u hw
      have h2 : a01V.1 1 = false := by decide
      rw [heq, h2] at h1; exact Bool.false_ne_true h1
    · have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu hP0
      · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 2 (Or.inl rfl) t]
      · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 3 (Or.inr (Or.inl rfl)) t]
      · rw [show w3Sub 3 = upSlot 1 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 4 (Or.inr (Or.inr rfl)) t]
  have hU2_indep (P : MvPolynomial NonTop4 K) (hPw : w23V ∉ P.vars) (hP0 : w3Sub 0 ∉ P.vars) (hP1 : w3Sub 1 ∉ P.vars) (t : K) :
      eval (upperProf Q (at_ t) 2) P = eval (upperProf Q a₀ 2) P := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 2 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw]
      dsimp only [at_]; rw [update_of_ne]; intro heq
      exact hPw ((upperInitMap_inj_on_le2 2 u w23V hw (by decide) (heq.trans (by decide : a01V = upperInitMap 2 w23V))) ▸ hu)
    · have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu hP0
      · exact absurd hu hP1
      · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 3 (Or.inr (Or.inl rfl)) t]
      · rw [show w3Sub 3 = upSlot 2 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 4 (Or.inr (Or.inr rfl)) t]
  -- Expand `topASub Q` in `(w23V, w3Sub 0, w3Sub 1)` and `c.d.Bhat` in `(w23V, w3Sub 1)`!
  let cN0 : K := -(a₀ a04V * eval (a₀ ∘ lowerInitSub 0) c.d.Bhat)
  let cN1 : K := -(a₀ a14V * eval (a₀ ∘ lowerInitSub 1) c.d.Bhat)
  let pAU1 : Polynomial K := pA0 * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 1) A_y0) +
    Polynomial.X * Polynomial.C (cN0 * MvPolynomial.eval (upperProf Q a₀ 1) (pderiv (w3Sub 0) (topASub Q)))
  let pBU2 : Polynomial K :=
    pA1 * (Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 2) R) +
      Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 2) (evalZeroVar (w3Sub 1) (pderiv w23V c.d.Bhat)))) +
    Polynomial.X * Polynomial.C cN1 *
      (Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 2) (pderiv (w3Sub 1) (evalZeroVar w23V c.d.Bhat))) +
        Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 2) (pderiv (w3Sub 1) (pderiv w23V c.d.Bhat))))
  -- Notice `pAU2(0) = 0` because `evalZeroVar (w3Sub 0) (evalZeroVar w23V (topASub Q)) = 0`!
  let A_00 := evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (evalZeroVar w23V (topASub Q)))
  let A_01 := pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (evalZeroVar w23V (topASub Q)))
  let A_10 := evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (evalZeroVar w23V (topASub Q)))
  let A_11 := pderiv (w3Sub 1) (pderiv (w3Sub 0) (evalZeroVar w23V (topASub Q)))
  let A_w00 := evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (pderiv w23V (topASub Q)))
  let A_w01 := pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (pderiv w23V (topASub Q)))
  let A_w10 := evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (pderiv w23V (topASub Q)))
  let A_w11 := pderiv (w3Sub 1) (pderiv (w3Sub 0) (pderiv w23V (topASub Q)))
  have hA00_0 : A_00 = 0 := by dsimp only [A_00]; rw [hA23_0, map_zero]
  have hA01_0 : A_01 = 0 := by dsimp only [A_01]; rw [hA23_0, map_zero]
  let pAU2 : Polynomial K :=
    Polynomial.X * (Polynomial.C cN0 * pA1 * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 2) A_10) +
      Polynomial.X * Polynomial.C (cN0 * cN1 * MvPolynomial.eval (upperProf Q a₀ 2) A_11) +
      pA0 * pA1 * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 2) A_w00) +
      Polynomial.X * (Polynomial.C cN1 * pA0 * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 2) A_w01) +
        Polynomial.C cN0 * pA1 * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 2) A_w10) +
        Polynomial.X * Polynomial.C (cN0 * cN1 * MvPolynomial.eval (upperProf Q a₀ 2) A_w11)))
  let pDiff : Polynomial K :=
    Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 1) c.d.Bhat) * pA0 * pAU2 - pBU2 * pAU1 * pA0
  have hpDiff_0 : pDiff = 0 := by
    refine poly_eq_zero_of_eval_zero_outside pDiff (Polynomial.X * pA0 * pA1)
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hpA0_ne) hpA1_ne) fun t ht ↦ ?_
    dsimp only [pA0, pA1] at ht
    simp only [Polynomial.eval_mul, Polynomial.eval_X, eval_polyInVar, eval_rename] at ht
    have ht_ne := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hA0_t : eval (at_ t ∘ lowerInitSub 0) (topASub Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hA1_t : eval (at_ t ∘ lowerInitSub 1) (topASub Q) ≠ 0 := right_ne_zero_of_mul ht
    have hA_all : ∀ m : Fin 5, eval (at_ t ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact hA0_t
      · exact hA1_t
      · rw [hat_L234 2 (Or.inl rfl) t]; exact hA2
      · rw [hat_L234 3 (Or.inr (Or.inl rfl)) t]; exact hA3
      · rw [hat_L234 4 (Or.inr (Or.inr rfl)) t]; exact hA4
    have hB0_t : eval (at_ t ∘ lowerInitSub 0) c.d.Bhat = eval (a₀ ∘ lowerInitSub 0) c.d.Bhat := by
      rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) c.d.Bhat hm)
      exact c.d.hnot0 ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
    have hB1_t : eval (at_ t ∘ lowerInitSub 1) c.d.Bhat = eval (a₀ ∘ lowerInitSub 1) c.d.Bhat := by
      rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) c.d.Bhat hm)
      exact c.d.hnot0 ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
    have hz0_t : lowerZ Q id (at_ t) 0 = t * cN0 / eval (at_ t ∘ lowerInitSub 0) (topASub Q) := by
      rw [(lowerZ_eq_4_0 c.d (at_ t)).1, hB0_t]; dsimp only [at_, cN0]
      rw [update_self, update_of_ne (by decide : a04V ≠ a01V)]; ring
    have hz1_t : lowerZ Q id (at_ t) 1 = t * cN1 / eval (at_ t ∘ lowerInitSub 1) (topASub Q) := by
      rw [(lowerZ_eq_4_0 c.d (at_ t)).2.1, hB1_t]; dsimp only [at_, cN1]
      rw [update_self, update_of_ne (by decide : a14V ≠ a01V)]; ring
    have hz0_ne : lowerZ Q id (at_ t) 0 ≠ 0 := by
      rw [hz0_t]; exact div_ne_zero (mul_ne_zero ht_ne (neg_ne_zero.mpr (mul_ne_zero ha04 hB0))) hA0_t
    have hz4_ne : lowerZ Q id (at_ t) 4 ≠ 0 := by
      rw [(lowerZ_eq_4_0 c.d (at_ t)).2.2.2.2, hat_L234 4 (Or.inr (Or.inr rfl)) t]
      dsimp only [at_]; rw [update_of_ne (by decide : a04V ≠ a01V), update_of_ne (by decide : a34V ≠ a01V)]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha04 ha34) hB4)) hA4
    have hcr := cross_U1_U2_4_2 c.d (at_ t) hA_all hz0_ne hz4_ne
    have hAU1_eq : eval (at_ t ∘ lowerInitSub 0) (topASub Q) * eval (upperProf Q (at_ t) 1) (topASub Q) = pAU1.eval t := by
      have hy0 : upperProf Q (at_ t) 1 (w3Sub 0) = lowerZ Q id (at_ t) 0 := by
        rw [show w3Sub 0 = upSlot 1 0 by decide]; exact upperProf_upSlot Q _ (by decide)
      conv_lhs => arg 2; rw [eq_X_mul_pderiv_add_evalZeroVar (hA_deg (w3Sub 0))]
      rw [map_add, map_mul, eval_X, hy0, hz0_t,
        hU1_indep A_y0 (notMem_vars_evalZeroVar _ _) t,
        hU1_indep (pderiv (w3Sub 0) (topASub Q)) (notMem_vars_pderiv_of_degreeOf_le_one (hA_deg _)) t]
      dsimp only [pAU1, pA0]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_polyInVar, eval_rename]
      change eval (at_ t ∘ lowerInitSub 0) (topASub Q) * _ = _
      field_simp [hA0_t]; try ring
    have hBU2_eq : eval (at_ t ∘ lowerInitSub 1) (topASub Q) * eval (upperProf Q (at_ t) 2) c.d.Bhat = pBU2.eval t := by
      have hB_dec : c.d.Bhat = R + X w23V * evalZeroVar (w3Sub 1) (pderiv w23V c.d.Bhat) +
          X (w3Sub 1) * (pderiv (w3Sub 1) (evalZeroVar w23V c.d.Bhat) +
            X w23V * pderiv (w3Sub 1) (pderiv w23V c.d.Bhat)) := by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (c.d.hBhat_deg w23V)
        have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w23V (w3Sub 1) _).trans (c.d.hBhat_deg _))
        have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le w23V (w3Sub 1) _).trans (c.d.hBhat_deg _))
        dsimp only [R]; linear_combination h1 + X w23V * h3 + h2
      have hy1 : upperProf Q (at_ t) 2 (w3Sub 1) = lowerZ Q id (at_ t) 1 := by
        rw [show w3Sub 1 = upSlot 2 1 by decide]; exact upperProf_upSlot Q _ (by decide)
      conv_lhs => arg 2; rw [hB_dec]
      rw [map_add, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X]
      have hlt2 := upperInitMap_weight_lt4 2 w23V (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt2, ← upperInitMap_val_of_le2 2 w23V (by decide),
        show upperInitMap 2 w23V = a01V by decide, hy1, hz1_t,
        hU2_indep R hR_not23 (fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hm))) (notMem_vars_evalZeroVar _ _) t,
        hU2_indep (evalZeroVar (w3Sub 1) (pderiv w23V c.d.Bhat))
          (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (c.d.hBhat_deg w23V) (vars_evalZeroVar_subset _ _ hm))
          (fun hm ↦ c.d.hnot0 (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm))) (notMem_vars_evalZeroVar _ _) t,
        hU2_indep (pderiv (w3Sub 1) (evalZeroVar w23V c.d.Bhat))
          (fun hm ↦ notMem_vars_evalZeroVar w23V _ (vars_pderiv_sub _ _ hm))
          (fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (c.d.hBhat_deg _))) t,
        hU2_indep (pderiv (w3Sub 1) (pderiv w23V c.d.Bhat))
          (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (c.d.hBhat_deg w23V) (vars_pderiv_sub _ _ hm))
          (fun hm ↦ c.d.hnot0 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hm)))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (c.d.hBhat_deg _))) t]
      dsimp only [pBU2, pA1, at_] at hA1_t ⊢; rw [update_self]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_polyInVar, eval_rename]
      field_simp [hA1_t]; try ring
    have hAU2_eq : eval (at_ t ∘ lowerInitSub 0) (topASub Q) * eval (at_ t ∘ lowerInitSub 1) (topASub Q) *
        eval (upperProf Q (at_ t) 2) (topASub Q) = pAU2.eval t := by
      have hA_dec : topASub Q = X (w3Sub 0) * (A_10 + X (w3Sub 1) * A_11) +
          X w23V * ((A_w00 + X (w3Sub 1) * A_w01) + X (w3Sub 0) * (A_w10 + X (w3Sub 1) * A_w11)) := by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w23V)
        have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w23V (w3Sub 0) _).trans (hA_deg _))
        have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le w23V (w3Sub 0) _).trans (hA_deg _))
        have h2a := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 1) _).trans ((degreeOf_evalZeroVar_le w23V (w3Sub 1) _).trans (hA_deg _)))
        have h3a := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 0) (w3Sub 1) _).trans ((degreeOf_pderiv_le w23V (w3Sub 1) _).trans (hA_deg _)))
        have h3b := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 1) _).trans ((degreeOf_pderiv_le w23V (w3Sub 1) _).trans (hA_deg _)))
        rw [hA23_0, add_zero] at h2
        dsimp only [A_10, A_11, A_w00, A_w01, A_w10, A_w11]
        linear_combination h1 + h2 + X (w3Sub 0) * h2a + X w23V * (h3 + h3a + X (w3Sub 0) * h3b)
      have hy0 : upperProf Q (at_ t) 2 (w3Sub 0) = lowerZ Q id (at_ t) 0 := by
        rw [show w3Sub 0 = upSlot 2 0 by decide]; exact upperProf_upSlot Q _ (by decide)
      have hy1 : upperProf Q (at_ t) 2 (w3Sub 1) = lowerZ Q id (at_ t) 1 := by
        rw [show w3Sub 1 = upSlot 2 1 by decide]; exact upperProf_upSlot Q _ (by decide)
      conv_lhs => arg 2; rw [hA_dec]
      simp only [map_add, map_mul, eval_X]
      have hlt2 := upperInitMap_weight_lt4 2 w23V (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt2, ← upperInitMap_val_of_le2 2 w23V (by decide),
        show upperInitMap 2 w23V = a01V by decide, hy0, hy1, hz0_t, hz1_t]
      have hd1 : ∀ u, (evalZeroVar w23V (topASub Q)).degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalZeroVar_le _ u _).trans (hA_deg u)
      have hd2 : ∀ u, (pderiv w23V (topASub Q)).degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le _ u _).trans (hA_deg u)
      rw [hU2_indep A_10 (fun hm ↦ notMem_vars_evalZeroVar w23V _ (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)))
            (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hd1 _) (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _) t,
        hU2_indep A_11 (fun hm ↦ notMem_vars_evalZeroVar w23V _ (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hm)))
            (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hd1 _) (vars_pderiv_sub _ _ hm))
            (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hd1 _))) t,
        hU2_indep A_w00 (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w23V) (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hm)))
            (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _) t,
        hU2_indep A_w01 (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w23V) (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)))
            (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_pderiv_sub _ _ hm))
            (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hd2 _))) t,
        hU2_indep A_w10 (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w23V) (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)))
            (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hd2 _) (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _) t,
        hU2_indep A_w11 (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w23V) (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hm)))
            (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hd2 _) (vars_pderiv_sub _ _ hm))
            (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hd2 _))) t]
      dsimp only [pAU2, pA0, pA1, at_] at hA0_t hA1_t ⊢; rw [update_self]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_polyInVar, eval_rename]
      field_simp [hA0_t, hA1_t]; try ring
    simp only [pDiff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [← hAU1_eq, ← hBU2_eq, ← hAU2_eq, ← hU1_indep c.d.Bhat c.d.hnot0 t]
    dsimp only [pA0]; simp only [eval_polyInVar, eval_rename]
    change eval (upperProf Q (at_ t) 1) c.d.Bhat * eval (at_ t ∘ lowerInitSub 0) (topASub Q) * _ - _ = 0
    linear_combination eval (at_ t ∘ lowerInitSub 0) (topASub Q) * eval (at_ t ∘ lowerInitSub 0) (topASub Q) *
      eval (at_ t ∘ lowerInitSub 1) (topASub Q) * hcr
  have h0 := congrArg (Polynomial.eval 0) hpDiff_0
  simp only [pDiff, pAU2, pBU2, pAU1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, zero_mul, mul_zero, add_zero, zero_sub, neg_eq_zero,
    Polynomial.eval_zero, hpA0_0, hpA1_0] at h0
  have hA1_U1_ne : eval (upperProf Q a₀ 1) A_y0 ≠ 0 := fun hzero ↦ hnumA1 (by
    rw [eval_numU1_no0 c.d hA_y0_deg (notMem_vars_evalZeroVar _ _) a₀ hA2 hA3 hA4, hzero, mul_zero])
  have hfac : (eval (a₀ ∘ lowerInitSub 1) A_y0 * eval (a₀ ∘ lowerInitSub 0) A_y0 *
      eval (upperProf Q a₀ 1) A_y0 * eval (a₀ ∘ lowerInitSub 0) A_y0) * eval (upperProf Q a₀ 2) R = 0 := by
    linear_combination h0
  exact (mul_eq_zero.mp hfac).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hA1_0 hA0_0) hA1_U1_ne) hA0_0)

set_option maxHeartbeats 1600000 in
/-- **Subcase (iii), Step 2:** If `A|_{w₂₃=0, y₀=0} = 0` and `w₂₃ ∤ Bhat`, then `A|_{w₂₃=0, y₁=0} = 0`. -/
private theorem case4C_subcase_iii_step2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4CNormData Q)
    (hB23_ne : evalZeroVar (w2Sub 2 3 (by decide)) c.d.Bhat ≠ 0)
    (hA23_0 : evalZeroVar (w3Sub 0) (evalZeroVar (w2Sub 2 3 (by decide)) (topASub Q)) = 0)
    (hB23_1 : evalZeroVar (w3Sub 1) (evalZeroVar (w2Sub 2 3 (by decide)) c.d.Bhat) = 0) :
    evalZeroVar (w3Sub 1) (evalZeroVar (w2Sub 2 3 (by decide)) (topASub Q)) = 0 := by
  classical
  by_contra hA23_1_ne
  let w23V : NonTop4 := w2Sub 2 3 (by decide)
  have hMA := c.d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  -- Factor `evalZeroVar w23V (topASub Q) = X (w3Sub 0) * A0` and `evalZeroVar w23V Bhat = X (w3Sub 1) * Bstar`!
  let A0 := pderiv (w3Sub 0) (evalZeroVar w23V (topASub Q))
  have hA23_fac : evalZeroVar w23V (topASub Q) = X (w3Sub 0) * A0 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w23V (w3Sub 0) _).trans (hA_deg _))
    rwa [hA23_0, add_zero] at h1
  have hA0_y1_ne : evalZeroVar (w3Sub 1) A0 ≠ 0 := fun h0 ↦ hA23_1_ne (by
    rw [hA23_fac, evalZeroVar_mul, h0, mul_zero])
  have hA0_ne : A0 ≠ 0 := fun h0 ↦ hA0_y1_ne (by rw [h0, map_zero])
  have hA0_deg : ∀ u : NonTop4, A0.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_pderiv_le _ u _).trans ((degreeOf_evalZeroVar_le _ u _).trans (hA_deg u))
  have hA0_not0 : w3Sub 0 ∉ A0.vars :=
    notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _))
  have hA0_not23 : w23V ∉ A0.vars := fun hm ↦ notMem_vars_evalZeroVar w23V _ (vars_pderiv_sub _ _ hm)
  let Bstar := pderiv (w3Sub 1) (evalZeroVar w23V c.d.Bhat)
  have hB23_fac : evalZeroVar w23V c.d.Bhat = X (w3Sub 1) * Bstar := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w23V (w3Sub 1) _).trans (c.d.hBhat_deg _))
    rwa [hB23_1, add_zero] at h1
  have hBstar_ne : Bstar ≠ 0 := fun h0 ↦ hB23_ne (by rw [hB23_fac, h0, mul_zero])
  have hBstar_not0 : w3Sub 0 ∉ Bstar.vars := fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm))
  have hBstar_not1 : w3Sub 1 ∉ Bstar.vars :=
    notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (c.d.hBhat_deg _))
  have hBstar_not23 : w23V ∉ Bstar.vars := fun hm ↦ notMem_vars_evalZeroVar w23V _ (vars_pderiv_sub _ _ hm)
  -- Vertex `v := lowerInitSub 1 w23V = (0,0,0,1,1)` sits at `w23V` of `L₀', L₁', L₂'` and is absent from `L₃', L₄', U₁'^{\le 2}, U₂'^{\le 2}`!
  let v : InitialVertex 4 := lowerInitSub 1 w23V
  have hv_L0 : lowerInitSub 0 w23V = v := by decide
  have hv_L1 : lowerInitSub 1 w23V = v := rfl
  have hv_L2 : lowerInitSub 2 w23V = v := by decide
  have hv_bits : v.1 0 = false ∧ v.1 1 = false ∧ v.1 2 = false ∧ v.1 3 = true ∧ v.1 4 = true := by decide
  have hren_ne (m : Fin 5) (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub m) P ≠ 0 :=
    fun h ↦ hP (rename_injective _ (lowerInitSub_injective m) (h.trans (map_zero _).symm))
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 c.d.hyp).1
  -- On `{a v = 0}`, `z₀, z₁` are independent of `a01V` (`a01V` cancels!), and differentiating `(4.2)` in `a01V` gives `W_{w23}(U₂'|_{v=0}) = 0`!
  let W := wronskianSub Q w23V
  have hW_van : ∀ a : InitialData 4 K, a v = 0 →
      a a01V ≠ 0 → a a04V ≠ 0 → a a14V ≠ 0 → a a34V ≠ 0 →
      eval (a ∘ lowerInitSub 0) A0 ≠ 0 → eval (a ∘ lowerInitSub 1) A0 ≠ 0 →
      eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 → eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 →
      eval (a ∘ lowerInitSub 4) (topASub Q) ≠ 0 →
      eval (a ∘ lowerInitSub 0) (evalZeroVar w23V c.d.Bhat) ≠ 0 →
      eval (a ∘ lowerInitSub 4) c.d.Bhat ≠ 0 →
      eval (upperProf Q a 1) c.d.Bhat ≠ 0 →
      eval (upperProf Q a 2) W = 0 := by
    intro a hav ha01 ha04 ha14 ha34 hA0_L0 hA0_L1 hA2 hA3 hA4 hB23_L0 hB4 hBU1_ne
    let at_ (t : K) : InitialData 4 K := update a a01V t
    have hat_v (t : K) : at_ t v = 0 := by dsimp only [at_]; rw [update_of_ne (by decide : v ≠ a01V), hav]
    have hat_L234 (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (t : K) : at_ t ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
      dsimp only [Function.comp_apply, at_]; rw [update_of_ne]; intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : a01V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
    have hat_L01_not0 (m : Fin 5) (hm : m = 0 ∨ m = 1) (P : MvPolynomial NonTop4 K) (hP0 : w3Sub 0 ∉ P.vars) (t : K) :
        eval (at_ t ∘ lowerInitSub m) P = eval (a ∘ lowerInitSub m) P := by
      rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm' ↦ ?_) _ _
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hm')
      rcases hm with rfl | rfl
      · exact hP0 ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
      · exact hP0 ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
    have hL01_eval23 (m : Fin 5) (hm : m = 0 ∨ m = 1) (P : MvPolynomial NonTop4 K) (b : InitialData 4 K) (hbv : b v = 0) :
        eval (b ∘ lowerInitSub m) (evalZeroVar w23V P) = eval (b ∘ lowerInitSub m) P := by
      rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
      by_cases hu : u = w23V
      · subst hu; rw [update_self, Function.comp_apply]; rcases hm with rfl | rfl <;> [rw [hv_L0, hbv]; rw [hv_L1, hbv]]
      · rw [update_of_ne hu]
    have hA_L0_t (t : K) : eval (at_ t ∘ lowerInitSub 0) (topASub Q) = t * eval (a ∘ lowerInitSub 0) A0 := by
      rw [← hL01_eval23 0 (Or.inl rfl) (topASub Q) (at_ t) (hat_v t), hA23_fac, map_mul, eval_X, Function.comp_apply,
        show lowerInitSub 0 (w3Sub 0) = a01V by decide, hat_L01_not0 0 (Or.inl rfl) A0 hA0_not0 t]
      dsimp only [at_]; rw [update_self]
    have hA_L1_t (t : K) : eval (at_ t ∘ lowerInitSub 1) (topASub Q) = t * eval (a ∘ lowerInitSub 1) A0 := by
      rw [← hL01_eval23 1 (Or.inr rfl) (topASub Q) (at_ t) (hat_v t), hA23_fac, map_mul, eval_X, Function.comp_apply,
        show lowerInitSub 1 (w3Sub 0) = a01V by decide, hat_L01_not0 1 (Or.inr rfl) A0 hA0_not0 t]
      dsimp only [at_]; rw [update_self]
    have hz0_t (t : K) (ht : t ≠ 0) :
        lowerZ Q id (at_ t) 0 = -(a a04V * eval (a ∘ lowerInitSub 0) (evalZeroVar w23V c.d.Bhat)) / eval (a ∘ lowerInitSub 0) A0 := by
      rw [(lowerZ_eq_4_0 c.d (at_ t)).1, hA_L0_t t, ← hL01_eval23 0 (Or.inl rfl) c.d.Bhat (at_ t) (hat_v t),
        hat_L01_not0 0 (Or.inl rfl) _ (fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ hm)) t]
      dsimp only [at_]; rw [update_self, update_of_ne (by decide : a04V ≠ a01V)]
      field_simp [ht, hA0_L0]
    have hz1_t (t : K) (ht : t ≠ 0) :
        lowerZ Q id (at_ t) 1 = -(a a14V * eval (a ∘ lowerInitSub 1) (evalZeroVar w23V c.d.Bhat)) / eval (a ∘ lowerInitSub 1) A0 := by
      rw [(lowerZ_eq_4_0 c.d (at_ t)).2.1, hA_L1_t t, ← hL01_eval23 1 (Or.inr rfl) c.d.Bhat (at_ t) (hat_v t),
        hat_L01_not0 1 (Or.inr rfl) _ (fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ hm)) t]
      dsimp only [at_]; rw [update_self, update_of_ne (by decide : a14V ≠ a01V)]
      field_simp [ht, hA0_L1]
    have hat_self : at_ (a a01V) = a := update_eq_self a01V a
    obtain ⟨t₂, ht2⟩ := Infinite.exists_notMem_finset ({0, a a01V} : Finset K)
    have ht2_ne : t₂ ≠ 0 := fun h ↦ ht2 (by simp [h])
    have ht12 : a a01V ≠ t₂ := fun h ↦ ht2 (by simp [h])
    have hcr_t (t : K) (ht : t ≠ 0) :
        eval (upperProf Q (at_ t) 1) (topBSub Q) * eval (upperProf Q (at_ t) 2) (topASub Q) =
          eval (upperProf Q (at_ t) 2) (topBSub Q) * eval (upperProf Q (at_ t) 1) (topASub Q) := by
      have hA_all : ∀ m : Fin 5, eval (at_ t ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
        · rw [hA_L0_t t]; exact mul_ne_zero ht hA0_L0
        · rw [hA_L1_t t]; exact mul_ne_zero ht hA0_L1
        · rw [hat_L234 2 (Or.inl rfl) t]; exact hA2
        · rw [hat_L234 3 (Or.inr (Or.inl rfl)) t]; exact hA3
        · rw [hat_L234 4 (Or.inr (Or.inr rfl)) t]; exact hA4
      have hz0_ne : lowerZ Q id (at_ t) 0 ≠ 0 := by
        rw [hz0_t t ht]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha04 hB23_L0)) hA0_L0
      have hz4_ne : lowerZ Q id (at_ t) 4 ≠ 0 := by
        rw [(lowerZ_eq_4_0 c.d (at_ t)).2.2.2.2, hat_L234 4 (Or.inr (Or.inr rfl)) t]
        dsimp only [at_]; rw [update_of_ne (by decide : a04V ≠ a01V), update_of_ne (by decide : a34V ≠ a01V)]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha04 ha34) hB4)) hA4
      have hcr := cross_U1_U2_4_2 c.d (at_ t) hA_all hz0_ne hz4_ne
      rw [c.d.hBeq, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X]
      conv_lhs =>
        rw [show w3Sub 0 = upSlot 1 0 by decide, show w3Sub 3 = upSlot 1 4 by decide,
          upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
      conv_rhs =>
        rw [show w3Sub 0 = upSlot 2 0 by decide, show w3Sub 3 = upSlot 2 4 by decide,
          upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
      linear_combination lowerZ Q id (at_ t) 0 * lowerZ Q id (at_ t) 4 * hcr
    have hU1_eq : upperProf Q (at_ t₂) 1 = upperProf Q a 1 := funext fun u ↦ by
      rw [← hat_self]
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 1 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hw]
        have hne : upperInitMap 1 u ≠ a01V := fun heq ↦ by
          have h1 := upperInitMap_012_bit_self 1 u hw; have h2 : a01V.1 1 = false := by decide
          rw [heq, h2] at h1; exact Bool.false_ne_true h1
        dsimp only [at_]; rw [update_of_ne hne, update_of_ne hne]
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
          x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · rw [show w3Sub 0 = upSlot 1 0 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            hz0_t t₂ ht2_ne, hz0_t (a a01V) ha01]
        · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 2 (Or.inl rfl) t₂, hat_L234 2 (Or.inl rfl) (a a01V)]
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 3 (Or.inr (Or.inl rfl)) t₂, hat_L234 3 (Or.inr (Or.inl rfl)) (a a01V)]
        · rw [show w3Sub 3 = upSlot 1 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 4 (Or.inr (Or.inr rfl)) t₂, hat_L234 4 (Or.inr (Or.inr rfl)) (a a01V)]
    have hU2_upd : upperProf Q (at_ t₂) 2 = update (upperProf Q a 2) w23V t₂ := funext fun u ↦ by
      by_cases hu : u = w23V
      · subst hu; have hlt := upperInitMap_weight_lt4 2 w23V (by decide)
        rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 w23V (by decide),
          show upperInitMap 2 w23V = a01V by decide, update_self]; dsimp only [at_]; rw [update_self]
      · rw [update_of_ne hu, ← hat_self]
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hlt := upperInitMap_weight_lt4 2 u hw
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw]
          have hne : upperInitMap 2 u ≠ a01V := fun heq ↦
            hu (upperInitMap_inj_on_le2 2 u w23V hw (by decide) (heq.trans (by decide : a01V = upperInitMap 2 w23V)))
          dsimp only [at_]; rw [update_of_ne hne, update_of_ne hne]
        · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
          have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
            x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
          rcases hmem with rfl | rfl | rfl | rfl
          · rw [show w3Sub 0 = upSlot 2 0 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              hz0_t t₂ ht2_ne, hz0_t (a a01V) ha01]
          · rw [show w3Sub 1 = upSlot 2 1 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              hz1_t t₂ ht2_ne, hz1_t (a a01V) ha01]
          · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 3 (Or.inr (Or.inl rfl)) t₂, hat_L234 3 (Or.inr (Or.inl rfl)) (a a01V)]
          · rw [show w3Sub 3 = upSlot 2 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 4 (Or.inr (Or.inr rfl)) t₂, hat_L234 4 (Or.inr (Or.inr rfl)) (a a01V)]
    have hcr1 := hcr_t (a a01V) ha01
    rw [hat_self] at hcr1
    have hcr2 := hcr_t t₂ ht2_ne
    rw [hU1_eq, hU2_upd, eval_update_linear (hA_deg w23V), eval_update_linear (degreeOf_topBSub_le_one hMA w23V)] at hcr2
    have hlinA : eval (upperProf Q a 2) (topASub Q) =
        eval (upperProf Q a 2) (evalZeroVar w23V (topASub Q)) + a a01V * eval (upperProf Q a 2) (pderiv w23V (topASub Q)) := by
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hA_deg w23V)]
      have hlt := upperInitMap_weight_lt4 2 w23V (by decide)
      rw [map_add, map_mul, eval_X, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 w23V (by decide),
        show upperInitMap 2 w23V = a01V by decide]; ring
    have hlinB : eval (upperProf Q a 2) (topBSub Q) =
        eval (upperProf Q a 2) (evalZeroVar w23V (topBSub Q)) + a a01V * eval (upperProf Q a 2) (pderiv w23V (topBSub Q)) := by
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA w23V)]
      have hlt := upperInitMap_weight_lt4 2 w23V (by decide)
      rw [map_add, map_mul, eval_X, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 w23V (by decide),
        show upperInitMap 2 w23V = a01V by decide]; ring
    have hsub : (a a01V - t₂) * (eval (upperProf Q a 1) (topBSub Q) * eval (upperProf Q a 2) (pderiv w23V (topASub Q)) -
        eval (upperProf Q a 1) (topASub Q) * eval (upperProf Q a 2) (pderiv w23V (topBSub Q))) = 0 := by
      rw [hlinA, hlinB] at hcr1; linear_combination hcr1 - hcr2
    have hpd_rel := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht12)
    have hBU1_top : eval (upperProf Q a 1) (topBSub Q) ≠ 0 := by
      rw [c.d.hBeq, map_mul, map_mul, eval_X, eval_X,
        show w3Sub 0 = upSlot 1 0 by decide, show w3Sub 3 = upSlot 1 4 by decide,
        upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
      have hz0_a : lowerZ Q id a 0 ≠ 0 := by
        rw [← hat_self, hz0_t (a a01V) ha01]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha04 hB23_L0)) hA0_L0
      have hz4_a : lowerZ Q id a 4 ≠ 0 := by
        rw [(lowerZ_eq_4_0 c.d a).2.2.2.2]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha04 ha34) hB4)) hA4
      exact mul_ne_zero (mul_ne_zero hz0_a hz4_a) hBU1_ne
    have hW_mul : eval (upperProf Q a 1) (topBSub Q) * eval (upperProf Q a 2) W = 0 := by
      dsimp only [W]; rw [wronskianSub, map_sub, map_mul, map_mul]
      linear_combination eval (upperProf Q a 2) (topBSub Q) * hpd_rel -
        eval (upperProf Q a 2) (pderiv w23V (topBSub Q)) * hcr1
    exact (mul_eq_zero.mp hW_mul).resolve_left hBU1_top
  -- Now prove `W = 0` by peeling the 4 weight-3 variables `(y₀, y₁, y₂, y₃)` via `(e0, e1, e3, e4)` on `{a v = 0}`!
  -- First build a nonzero guard `G_v` independent of `v` whose nonvanishing on `{a v = 0}` gives ALL hypotheses of `hW_van` + injectivity of all 4 edges!
  let e0 : InitialVertex 4 := lowerInitSub 0 (w3Sub 1)
  let e1 : InitialVertex 4 := lowerInitSub 1 (w3Sub 1)
  let e3 : InitialVertex 4 := edgeY5 2 3 (by decide)
  let e4 : InitialVertex 4 := edgeY5 2 4 (by decide)
  -- Check `evalZeroVar v (numU01 (Q := Q) 1 c.d.Bhat) ≠ 0`!
  have hnumB_v_ne : evalZeroVar v (numU01 (Q := Q) 1 c.d.Bhat) ≠ 0 := by
    intro h0
    -- On `{a v = 0}`, `eval (upperProf Q a 1) c.d.Bhat = 0` for all `a` with `A(L₂') ≠ 0, A(L₃') ≠ 0`!
    -- Wait: `A(L₂'|_{v=0}) = a02V * A0(L₂')`, `z₂|_{v=0}` is swept by `e1 = lowerInitSub 2 (w3Sub 1)`, and `z₃` is swept by `edgeY5 1 3`!
    -- Expand `c.d.Bhat = B0 + X (w3Sub 1) * B1` (`B0, B1` independent of `w3Sub 0, w3Sub 1, w3Sub 3`!).
    let B0 := evalZeroVar (w3Sub 1) c.d.Bhat
    let B1 := pderiv (w3Sub 1) c.d.Bhat
    have hB_dec : c.d.Bhat = B0 + X (w3Sub 1) * B1 := by
      have := eq_X_mul_pderiv_add_evalZeroVar (c.d.hBhat_deg (w3Sub 1)); dsimp only [B0, B1]; linear_combination this
    let a02V : InitialVertex 4 := lowerInitSub 2 (w3Sub 0)
    let a24V : InitialVertex 4 := lowerInitSub 2 (w3Sub 3)
    have hnot_v_L2 (P : MvPolynomial NonTop4 K) (hP : w23V ∉ P.vars) : v ∉ (rename (lowerInitSub 2) P).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 2) P hm)
      exact hP ((lowerInitSub_injective 2 (heq.trans hv_L2.symm)) ▸ hu)
    have hnot_v_L3 (P : MvPolynomial NonTop4 K) : v ∉ (rename (lowerInitSub 3) P).vars := fun hm ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) P hm)
      have h1 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq; rw [h1, hv_bits.2.2.2.1] at this; exact Bool.false_ne_true this
    let G2 : MvPolynomial (InitialVertex 4) K :=
      X a02V * X a24V * rename (lowerInitSub 2) (evalZeroVar (w3Sub 1) A0) *
      rename (lowerInitSub 2) Bstar * rename (lowerInitSub 3) (topASub Q)
    have hG2_ne : G2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero a02V) (X_ne_zero a24V))
        (hren_ne 2 _ hA0_y1_ne)) (hren_ne 2 _ hBstar_ne)) (hren_ne 3 _ hA_ne)
    have hnot_v_G2 : v ∉ G2.vars := by
      have hmul : ∀ {P1 P2 : MvPolynomial (InitialVertex 4) K}, v ∉ P1.vars → v ∉ P2.vars → v ∉ (P1 * P2).vars :=
        fun h1 h2 hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
      exact hmul (hmul (hmul (hmul
        (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide)
        (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide))
        (hnot_v_L2 _ (fun hm ↦ hA0_not23 (vars_evalZeroVar_subset _ _ hm))))
        (hnot_v_L2 _ hBstar_not23))
        (hnot_v_L3 _)
    have hG2_ex : ∃ a : InitialData 4 K, a v = 0 ∧ eval a G2 ≠ 0 := by
      obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG2_ne
      exact ⟨update a₀ v 0, update_self _ _ _, by rwa [eval_update_of_notMem hnot_v_G2]⟩
    -- On `{a v = 0}` with `eval a G2 ≠ 0`, varying `e1 = lowerInitSub 2 (w3Sub 1)` sweeps `z₂|_{v=0}` injectively while holding `U₁'`'s `(≤2, z₃)` fixed, forcing `B0(U₁') = 0 ∧ B1(U₁') = 0`!
    have hB01_van (a : InitialData 4 K) (hav : a v = 0) (haG : eval a G2 ≠ 0) :
        eval (upperProf Q a 1) B0 = 0 ∧ eval (upperProf Q a 1) B1 = 0 := by
      dsimp only [G2] at haG; simp only [map_mul, eval_X, eval_rename] at haG
      have hA3_a := right_ne_zero_of_mul haG
      have hBs_a := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
      have hA0y1_a := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
      have ha24_a := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
      have ha02_a := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
      have he1_L2 : lowerInitSub 2 (w3Sub 1) = e1 := by decide
      have hcomp (t : K) : update a e1 t ∘ lowerInitSub 2 = update (a ∘ lowerInitSub 2) (w3Sub 1) t := funext fun u ↦ by
        dsimp only [Function.comp_apply]; by_cases hu : u = w3Sub 1
        · subst hu; rw [he1_L2, update_self, update_self]
        · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 2 (he.trans he1_L2.symm))), update_of_ne hu]; rfl
      have hL3 (t : K) : update a e1 t ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 := funext fun u ↦ by
        dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
        have h1 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2 : e1.1 3 = true := by decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
      have hU1_eq (R : MvPolynomial NonTop4 K) (hR0 : w3Sub 0 ∉ R.vars) (hR1 : w3Sub 1 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (t : K) :
          eval (upperProf Q (update a e1 t) 1) R = eval (upperProf Q a 1) R := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hlt := upperInitMap_weight_lt4 1 u hw
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hw, update_of_ne]
          intro heq; have h1 := upperInitMap_012_bit_self 1 u hw; have h2 : e1.1 1 = false := by decide
          rw [heq, h2] at h1; exact Bool.false_ne_true h1
        · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
          have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
            x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
          rcases hmem with rfl | rfl | rfl | rfl
          · exact absurd hu hR0
          · exact absurd hu hR1
          · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL3 t]
          · exact absurd hu hR3
      let pA0_2 : Polynomial K := Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) A0)) +
        Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 2) (pderiv (w3Sub 1) A0))
      have hpA0_2_0 : pA0_2.eval 0 ≠ 0 := by simpa [pA0_2] using hA0y1_a
      have hpA0_2_ne : pA0_2 ≠ 0 := fun h ↦ hpA0_2_0 (by rw [h, Polynomial.eval_zero])
      have hA_L2_t (t : K) : eval (update a e1 t ∘ lowerInitSub 2) (topASub Q) = a a02V * pA0_2.eval t := by
        have hv_t : update a e1 t v = 0 := by rw [update_of_ne (by decide : v ≠ e1), hav]
        have hev23 : eval (update a e1 t ∘ lowerInitSub 2) (evalZeroVar w23V (topASub Q)) =
            eval (update a e1 t ∘ lowerInitSub 2) (topASub Q) := by
          rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
          by_cases hu : u = w23V
          · subst hu; rw [update_self, Function.comp_apply, hv_L2, hv_t]
          · rw [update_of_ne hu]
        rw [← hev23, hA23_fac, map_mul, eval_X, Function.comp_apply,
          show lowerInitSub 2 (w3Sub 0) = a02V by decide, update_of_ne (by decide : a02V ≠ e1),
          hcomp t, eval_update_linear (hA0_deg (w3Sub 1))]
        dsimp only [pA0_2]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hz2_t (t : K) (ht : pA0_2.eval t ≠ 0) :
          lowerZ Q id (update a e1 t) 2 = -(a a24V * t * eval (a ∘ lowerInitSub 2) Bstar) / pA0_2.eval t := by
        have hv_t : update a e1 t v = 0 := by rw [update_of_ne (by decide : v ≠ e1), hav]
        have hev23 : eval (update a e1 t ∘ lowerInitSub 2) (evalZeroVar w23V c.d.Bhat) =
            eval (update a e1 t ∘ lowerInitSub 2) c.d.Bhat := by
          rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f c.d.Bhat) (funext fun u ↦ ?_)
          by_cases hu : u = w23V
          · subst hu; rw [update_self, Function.comp_apply, hv_L2, hv_t]
          · rw [update_of_ne hu]
        rw [lowerZ_id_eq hMA, c.d.hBeq, map_mul, map_mul, eval_X, eval_X, Function.comp_apply, Function.comp_apply,
          show lowerInitSub 2 (w3Sub 0) = a02V by decide, show lowerInitSub 2 (w3Sub 3) = a24V by decide,
          update_of_ne (by decide : a02V ≠ e1), update_of_ne (by decide : a24V ≠ e1),
          ← hev23, hB23_fac, map_mul, eval_X, Function.comp_apply, he1_L2, update_self,
          hA_L2_t t, hcomp t, eval_update_of_notMem hBstar_not1]
        field_simp [ha02_a, ht]; try ring
      obtain ⟨t₁, ht1⟩ := Infinite.exists_notMem_finset (insert 0 pA0_2.roots.toFinset)
      have ht1_ne : t₁ ≠ 0 := fun h ↦ ht1 (by simp [h])
      have hp1 : pA0_2.eval t₁ ≠ 0 := fun h ↦ ht1 (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpA0_2_ne).mpr h)))
      have hev_t (t : K) (ht : pA0_2.eval t ≠ 0) :
          eval (upperProf Q a 1) B0 + lowerZ Q id (update a e1 t) 2 * eval (upperProf Q a 1) B1 = 0 := by
        have hA2t : eval (update a e1 t ∘ lowerInitSub 2) (topASub Q) ≠ 0 := by rw [hA_L2_t t]; exact mul_ne_zero ha02_a ht
        have hv_t : update (update a e1 t) v 0 = update a e1 t := by
          rw [← (by rw [update_of_ne (by decide : v ≠ e1), hav] : update a e1 t v = 0), update_eq_self]
        have h1 := congrArg (MvPolynomial.eval (update a e1 t)) h0
        rw [map_zero, eval_evalZeroVar, hv_t,
          eval_numU01 c.d (Or.inr rfl) c.d.hBhat_deg c.d.hnot0 c.d.hnot3 _ hA2t (by rw [hL3 t]; exact hA3_a)] at h1
        have hB_t := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hA2t (by rw [hL3 t]; exact hA3_a))
        rw [hB_dec, map_add, map_mul, eval_X, show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide),
          hU1_eq B0 (fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _)
            (fun hm ↦ c.d.hnot3 (vars_evalZeroVar_subset _ _ hm)) t,
          hU1_eq B1 (fun hm ↦ c.d.hnot0 (vars_pderiv_sub _ _ hm)) (notMem_vars_pderiv_of_degreeOf_le_one (c.d.hBhat_deg _))
            (fun hm ↦ c.d.hnot3 (vars_pderiv_sub _ _ hm)) t] at hB_t
        exact hB_t
      have h0_eq := hev_t 0 hpA0_2_0
      rw [hz2_t 0 hpA0_2_0, mul_zero, zero_mul, neg_zero, zero_div, zero_mul, add_zero] at h0_eq
      have h1_eq := hev_t t₁ hp1
      rw [h0_eq, zero_add, hz2_t t₁ hp1] at h1_eq
      have hz1_ne : -(a a24V * t₁ * eval (a ∘ lowerInitSub 2) Bstar) / pA0_2.eval t₁ ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha24_a ht1_ne) hBs_a)) hp1
      exact ⟨h0_eq, (mul_eq_zero.mp h1_eq).resolve_left hz1_ne⟩
    -- Notice `v ∉ range (upperInitMap 1)` and `v ∉ L₃'`, so `eval (upperProf Q (update a v 0) 1) R = eval (upperProf Q a 1) R` for `R ∈ {B0, B1}`!
    have hB01_zero (R : MvPolynomial NonTop4 K) (hR0 : w3Sub 0 ∉ R.vars) (hR1 : w3Sub 1 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars)
        (hRvan : ∀ a : InitialData 4 K, a v = 0 → eval a G2 ≠ 0 → eval (upperProf Q a 1) R = 0) : R = 0 := by
      refine eq_zero_of_eval_upperProf_zero_U1_no01 c.d hR0 hR1 (S₀ := ∅)
        (fun _ hw ↦ absurd hw (Finset.notMem_empty _)) (fun hw ↦ absurd hw (Finset.notMem_empty _))
        (G := G2) (by obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG2_ne; exact ⟨a, fun _ hw ↦ absurd hw (Finset.notMem_empty _), ha⟩)
        fun a _ haG ↦ ?_
      have heq : eval (upperProf Q a 1) R = eval (upperProf Q (update a v 0) 1) R := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hlt := upperInitMap_weight_lt4 1 u hw
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hw, update_of_ne]
          intro heq; have h1 := upperInitMap_012_bit_self 1 u hw; rw [heq, hv_bits.2.1] at h1; exact Bool.false_ne_true h1
        · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
          have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
            x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
          rcases hmem with rfl | rfl | rfl | rfl
          · exact absurd hu hR0
          · exact absurd hu hR1
          · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA]
            have hL3 : update a v 0 ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 := funext fun x ↦ by
              dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
              have h1 : (lowerInitSub 3 x).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
              have := congrArg (fun y : InitialVertex 4 ↦ y.1 3) heq; rw [h1, hv_bits.2.2.2.1] at this; exact Bool.false_ne_true this
            rw [hL3]
          · exact absurd hu hR3
      rw [heq]; exact hRvan (update a v 0) (update_self _ _ _) (by rwa [eval_update_of_notMem hnot_v_G2])
    have hB0_0 := hB01_zero B0 (fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _)
      (fun hm ↦ c.d.hnot3 (vars_evalZeroVar_subset _ _ hm)) (fun a hav haG ↦ (hB01_van a hav haG).1)
    have hB1_0 := hB01_zero B1 (fun hm ↦ c.d.hnot0 (vars_pderiv_sub _ _ hm)) (notMem_vars_pderiv_of_degreeOf_le_one (c.d.hBhat_deg _))
      (fun hm ↦ c.d.hnot3 (vars_pderiv_sub _ _ hm)) (fun a hav haG ↦ (hB01_van a hav haG).2)
    exact c.d.hBhat_ne (by rw [hB_dec, hB0_0, hB1_0, mul_zero, add_zero])
  -- Now build the master guard `Gv` (independent of `v`!) and peel `(y₀, y₁, y₂, y₃)` from `W = wronskianSub Q w23V`!
  let Gv : MvPolynomial (InitialVertex 4) K :=
    X a01V * X a04V * X a14V * X a34V * X e0 *
    rename (lowerInitSub 0) (evalZeroVar (w3Sub 1) A0) * rename (lowerInitSub 1) (evalZeroVar (w3Sub 1) A0) *
    rename (lowerInitSub 0) Bstar * rename (lowerInitSub 1) Bstar *
    rename (lowerInitSub 0) A0 * rename (lowerInitSub 1) A0 *
    evalZeroVar v (rename (lowerInitSub 2) (topASub Q)) *
    rename (lowerInitSub 3) (topASub Q) * rename (lowerInitSub 4) (topASub Q) *
    rename (lowerInitSub 4) c.d.Bhat *
    evalZeroVar v (numU01 (Q := Q) 1 c.d.Bhat) *
    rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2)) *
    rename (lowerInitSub 4) (wronskianSub Q (upSlot 4 2))
  have hA2_v_ne : evalZeroVar v (rename (lowerInitSub 2) (topASub Q)) ≠ 0 := by
    have heq : evalZeroVar v (rename (lowerInitSub 2) (topASub Q)) = rename (lowerInitSub 2) (evalZeroVar w23V (topASub Q)) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
      have harg : update a v 0 ∘ lowerInitSub 2 = update (a ∘ lowerInitSub 2) w23V 0 := funext fun u ↦ by
        dsimp only [Function.comp_apply]; by_cases hu : u = w23V
        · subst hu; rw [hv_L2, update_self, update_self]
        · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 2 (he.trans hv_L2.symm))), update_of_ne hu]; rfl
      rw [harg, sub_self]
    rw [heq]; exact hren_ne 2 _ c.hA_w23_ne
  have hGv_ne : Gv ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (X_ne_zero a01V) (X_ne_zero a04V)) (X_ne_zero a14V)) (X_ne_zero a34V)) (X_ne_zero e0))
      (hren_ne 0 _ hA0_y1_ne)) (hren_ne 1 _ hA0_y1_ne))
      (hren_ne 0 _ hBstar_ne)) (hren_ne 1 _ hBstar_ne))
      (hren_ne 0 _ hA0_ne)) (hren_ne 1 _ hA0_ne))
      hA2_v_ne) (hren_ne 3 _ hA_ne)) (hren_ne 4 _ hA_ne)) (hren_ne 4 _ c.d.hBhat_ne))
      hnumB_v_ne) (hren_ne 3 _ (wronskianSub_ne_zero_of_topB0 c.d.hyp _))) (hren_ne 4 _ (wronskianSub_ne_zero_of_topB0 c.d.hyp _))
  have hnot_v_Gv : v ∉ Gv.vars := by
    have hmul : ∀ {P1 P2 : MvPolynomial (InitialVertex 4) K}, v ∉ P1.vars → v ∉ P2.vars → v ∉ (P1 * P2).vars :=
      fun h1 h2 hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
    have hL01 (m : Fin 5) (hm : m = 0 ∨ m = 1) (P : MvPolynomial NonTop4 K) (hP : w23V ∉ P.vars) :
        v ∉ (rename (lowerInitSub m) P).vars := fun hmem ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hmem)
      rcases hm with rfl | rfl
      · exact hP ((lowerInitSub_injective 0 (heq.trans hv_L0.symm)) ▸ hu)
      · exact hP ((lowerInitSub_injective 1 (heq.trans hv_L1.symm)) ▸ hu)
    have hL34 (m : Fin 5) (hm : m = 3 ∨ m = 4) (P : MvPolynomial NonTop4 K) :
        v ∉ (rename (lowerInitSub m) P).vars := fun hmem ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hmem)
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : v.1 m = true := by rcases hm with rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
    have hX (w : InitialVertex 4) (hw : w ≠ v) : v ∉ (X w : MvPolynomial (InitialVertex 4) K).vars := by
      simp [MvPolynomial.vars_X, hw.symm]
    exact hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
      (hX a01V (by decide)) (hX a04V (by decide))) (hX a14V (by decide))) (hX a34V (by decide))) (hX e0 (by decide)))
      (hL01 0 (Or.inl rfl) _ (fun hm ↦ hA0_not23 (vars_evalZeroVar_subset _ _ hm))))
      (hL01 1 (Or.inr rfl) _ (fun hm ↦ hA0_not23 (vars_evalZeroVar_subset _ _ hm))))
      (hL01 0 (Or.inl rfl) _ hBstar_not23)) (hL01 1 (Or.inr rfl) _ hBstar_not23))
      (hL01 0 (Or.inl rfl) _ hA0_not23)) (hL01 1 (Or.inr rfl) _ hA0_not23))
      (notMem_vars_evalZeroVar v _)) (hL34 3 (Or.inl rfl) _)) (hL34 4 (Or.inr rfl) _)) (hL34 4 (Or.inr rfl) _))
      (notMem_vars_evalZeroVar v _)) (hL34 3 (Or.inl rfl) _)) (hL34 4 (Or.inr rfl) _)
  -- Helper: from `eval a Gv ≠ 0` and `a v = 0`, we get `eval (upperProf Q a 2) W = 0`!
  have hW_of_Gv (a : InitialData 4 K) (hav : a v = 0) (haG : eval a Gv ≠ 0) :
      eval (upperProf Q a 2) W = 0 := by
    have hupd_v : update a v 0 = a := by rw [← hav, update_eq_self]
    dsimp only [Gv] at haG; simp only [map_mul, eval_X, eval_evalZeroVar, hupd_v, eval_rename] at haG
    have h17 := left_ne_zero_of_mul haG; have h16 := left_ne_zero_of_mul h17
    have hnumB := right_ne_zero_of_mul h16; have h15 := left_ne_zero_of_mul h16
    have hB4 := right_ne_zero_of_mul h15; have h14 := left_ne_zero_of_mul h15
    have hA4 := right_ne_zero_of_mul h14; have h13 := left_ne_zero_of_mul h14
    have hA3 := right_ne_zero_of_mul h13; have h12 := left_ne_zero_of_mul h13
    have hA2 := right_ne_zero_of_mul h12; have h11 := left_ne_zero_of_mul h12
    have hA0_L1 := right_ne_zero_of_mul h11; have h10 := left_ne_zero_of_mul h11
    have hA0_L0 := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
    have h8 := left_ne_zero_of_mul h9
    have hBs_L0 := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
    have h6 := left_ne_zero_of_mul h7; have h5 := left_ne_zero_of_mul h6
    have he0_a := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
    have ha34 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
    have ha14 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
    have ha04 := right_ne_zero_of_mul h2; have ha01 := left_ne_zero_of_mul h2
    have hB23_L0 : eval (a ∘ lowerInitSub 0) (evalZeroVar w23V c.d.Bhat) ≠ 0 := by
      rw [hB23_fac, map_mul, eval_X, Function.comp_apply, show lowerInitSub 0 (w3Sub 1) = e0 by decide]
      exact mul_ne_zero he0_a hBs_L0
    have hBU1_ne : eval (upperProf Q a 1) c.d.Bhat ≠ 0 := fun h0 ↦ hnumB (by
      rw [eval_numU01 c.d (Or.inr rfl) c.d.hBhat_deg c.d.hnot0 c.d.hnot3 a hA2 hA3, h0, mul_zero])
    exact hW_van a hav ha01 ha04 ha14 ha34 hA0_L0 hA0_L1 hA2 hA3 hA4 hB23_L0 hB4 hBU1_ne
  -- Now peel `y₀, y₁, y₂, y₃` one by one for EVERY `z₀, z₁, z₂, z₃ : K`!
  -- Generic univariate peeling lemma: given `f : K → K` injective on `{t | pG.eval t ≠ 0}` with `pG ≠ 0`,
  -- if `eval (update g y (f t)) W = 0` for all `t` with `pG.eval t ≠ 0`, then `eval (update g y z) W = 0` for all `z : K`!
  have hpeel_gen (g : NonTop4 → K) (y : NonTop4) (pG : Polynomial K) (hpG : pG ≠ 0) (φ : K → K)
      (hφ_inj : Set.InjOn φ {t | pG.eval t ≠ 0})
      (hvan_t : ∀ t, pG.eval t ≠ 0 → eval (update g y (φ t)) W = 0) (z : K) :
      eval (update g y z) W = 0 := by
    let pW := polyInVar y g W
    have hpW_0 : pW = 0 := by
      by_contra hpW_ne
      let good : Set K := {t | pG.eval t ≠ 0}
      have hgood_inf : good.Infinite :=
        (Set.Finite.infinite_compl (Finset.finite_toSet pG.roots.toFinset)).mono
          fun t ht h0 ↦ (Set.mem_compl_iff _ _).mp ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpG).mpr h0)))
      have himg_sub : φ '' good ⊆ (pW.roots.toFinset : Set K) := by
        rintro _ ⟨t, ht, rfl⟩
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpW_ne).mpr
          (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact hvan_t t ht)))
      exact (Finset.finite_toSet _).not_infinite ((hgood_inf.image hφ_inj).mono himg_sub)
    have := congrArg (Polynomial.eval z) hpW_0
    rwa [eval_polyInVar, Polynomial.eval_zero] at this
  -- Step 1..4: Peel `y₀, y₁, y₂, y₃` from `W`!
  have hW_peel (z₀ z₁ z₂ z₃ : K) :
      evalOneVar (w3Sub 0) z₀ (evalOneVar (w3Sub 1) z₁ (evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 3) z₃ W))) = 0 := by
    -- Helper: `vars` of `evalOneVar u z P` are `⊆ P.vars \ {u}`:
    have hev1_vars (u : NonTop4) (z : K) (P : MvPolynomial NonTop4 K) :
        u ∉ (evalOneVar u z P).vars ∧ (evalOneVar u z P).vars ⊆ P.vars := by
      refine ⟨?_, ?_⟩
      · unfold evalOneVar; induction P using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add]; exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hp hq
        | mul_X p w ih =>
          rw [map_mul, aeval_X]
          refine fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim ih fun hw ↦ ?_
          by_cases h2 : w = u
          · subst h2; simp at hw
          · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton] at hw; exact h2 hw.symm
      · intro w hw; by_contra hnw; unfold evalOneVar at hw
        have hind : ∀ T : MvPolynomial NonTop4 K, (∀ x ∈ T.vars, x ≠ w) →
            w ∉ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) u (C z)) T).vars := by
          intro T hT; rw [T.as_sum, map_sum]; intro hmem
          obtain ⟨d', hd', hwd'⟩ := (mem_vars_iff_mem_support w).mp hmem
          have hne : (∑ m ∈ T.support, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) u (C z))
              (monomial m (T.coeff m))).coeff d' ≠ 0 := MvPolynomial.mem_support_iff.mp hd'
          rw [coeff_sum] at hne; obtain ⟨m, hmT, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have hwm' : w ∈ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) u (C z))
              (monomial m (T.coeff m))).vars :=
            (mem_vars_iff_mem_support w).mpr ⟨d', MvPolynomial.mem_support_iff.mpr hterm, hwd'⟩
          rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod] at hwm'
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hwm') with hC | hpr
          · simp only [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at hC; exact Finset.notMem_empty w hC
          · have hpr_sub : ∀ s : Finset NonTop4, (∀ x ∈ s, x ≠ w) →
                w ∉ (∏ x ∈ s, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) u (C z))
                  ((X x : MvPolynomial NonTop4 K) ^ m x)).vars := by
              intro s hs; induction s using Finset.induction_on with
              | empty => simp
              | @insert a s' has ihs =>
                rw [Finset.prod_insert has]; intro hm'
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm') with ha' | hs'
                · rw [map_pow, aeval_X] at ha'
                  have hpow : ∀ n : ℕ, ∀ p : MvPolynomial NonTop4 K, w ∉ p.vars → w ∉ (p ^ n).vars := by
                    intro n p hp; induction n with
                    | zero => simp
                    | succ k ihk => rw [pow_succ]; exact fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim ihk hp
                  apply hpow (m a) _ _ ha'
                  by_cases h2 : a = u
                  · subst h2; simp
                  · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton]
                    exact (hs a (Finset.mem_insert_self a s')).symm
                · exact ihs (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)) hs'
            exact hpr_sub m.support (fun x hx ↦ hT x ((mem_vars_iff_mem_support x).mpr ⟨m, hmT, hx⟩)) hpr
        exact hind P (fun x hx he ↦ hnw (he ▸ hx)) hw
    set Wz := evalOneVar (w3Sub 0) z₀ (evalOneVar (w3Sub 1) z₁ (evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 3) z₃ W)))
    have hWz_le2 : ∀ u ∈ Wz.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
      have h1 := (hev1_vars (w3Sub 0) z₀ _).2 hu
      have h2 := (hev1_vars (w3Sub 1) z₁ _).2 h1
      have h3 := (hev1_vars (w3Sub 2) z₂ _).2 h2
      by_contra hgt
      have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact (hev1_vars (w3Sub 0) z₀ _).1 hu
      · exact (hev1_vars (w3Sub 1) z₁ _).1 h1
      · exact (hev1_vars (w3Sub 2) z₂ _).1 h2
      · exact (hev1_vars (w3Sub 3) z₃ _).1 h3
    -- Show `rename (upperInitMap 2) Wz = 0` on `Gv ≠ 0`!
    have hren0 : rename (upperInitMap 2) Wz = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGv_ne fun a haG ↦ ?_
      let a₀ : InitialData 4 K := update a v 0
      have ha₀_v : a₀ v = 0 := update_self _ _ _
      have ha₀_G : eval a₀ Gv ≠ 0 := by rwa [eval_update_of_notMem hnot_v_Gv]
      -- Helper: any edge `e ∈ {e0, e1, e3, e4}` has `e.1 2 = false`, so absent from `upperInitMap 2`!
      have hedge_notU2 (e : InitialVertex 4) (he : e = e0 ∨ e = e1 ∨ e = e3 ∨ e = e4) (u : NonTop4) (hw : Cube.weight u.1 ≤ 2) :
          upperInitMap 2 u ≠ e := fun heq ↦ by
        have h1 := upperInitMap_012_bit_self 2 u hw
        have h2 : e.1 2 = false := by rcases he with rfl | rfl | rfl | rfl <;> decide
        rw [heq, h2] at h1; exact Bool.false_ne_true h1
      -- Helper: injectivity of `lowerZ` on `L₀'` (via `e0`) and `L₁'` (via `e1`) at `v = 0`!
      have hinj_L01 (m : Fin 5) (hm : m = 0 ∨ m = 1) (b : InitialData 4 K) (hbv : b v = 0)
          (hba01 : b a01V ≠ 0) (hb_a : (if m = 0 then b a04V else b a14V) ≠ 0)
          (hb_A0y1 : eval (b ∘ lowerInitSub m) (evalZeroVar (w3Sub 1) A0) ≠ 0)
          (hb_Bs : eval (b ∘ lowerInitSub m) Bstar ≠ 0) :
          let em := if m = 0 then e0 else e1
          Set.InjOn (fun t ↦ lowerZ Q id (update b em t) m) {t | (polyInVar em b Gv).eval t ≠ 0} := by
        intro em t₁ ht₁ t₂ ht₂ hzeq
        have hem : lowerInitSub m (w3Sub 1) = em := by rcases hm with rfl | rfl <;> decide
        have hv_em : v ≠ em := by rcases hm with rfl | rfl <;> decide
        have hcomp (t : K) : update b em t ∘ lowerInitSub m = update (b ∘ lowerInitSub m) (w3Sub 1) t := funext fun u ↦ by
          dsimp only [Function.comp_apply]; by_cases hu : u = w3Sub 1
          · subst hu; rw [hem, update_self, update_self]
          · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective m (he.trans hem.symm))), update_of_ne hu]; rfl
        have hA0_t (t : K) : eval (update b em t ∘ lowerInitSub m) A0 =
            eval (b ∘ lowerInitSub m) (evalZeroVar (w3Sub 1) A0) + t * eval (b ∘ lowerInitSub m) (pderiv (w3Sub 1) A0) := by
          rw [hcomp t, eval_update_linear (hA0_deg (w3Sub 1))]
        have hAt_ne (t : K) (ht : (polyInVar em b Gv).eval t ≠ 0) : eval (update b em t ∘ lowerInitSub m) A0 ≠ 0 := by
          rw [eval_polyInVar] at ht; dsimp only [Gv] at ht; simp only [map_mul, eval_rename] at ht
          have h11 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
            (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht))))))
          rcases hm with rfl | rfl
          · exact right_ne_zero_of_mul (left_ne_zero_of_mul h11)
          · exact right_ne_zero_of_mul h11
        have hz_eq (t : K) (ht : (polyInVar em b Gv).eval t ≠ 0) :
            lowerZ Q id (update b em t) m =
              -((if m = 0 then b a04V else b a14V) * t * eval (b ∘ lowerInitSub m) Bstar) /
                eval (update b em t ∘ lowerInitSub m) A0 := by
          have hv_t : update b em t v = 0 := by rw [update_of_ne hv_em, hbv]
          have hev23 (P : MvPolynomial NonTop4 K) :
              eval (update b em t ∘ lowerInitSub m) (evalZeroVar w23V P) = eval (update b em t ∘ lowerInitSub m) P := by
            rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
            by_cases hu : u = w23V
            · subst hu; rw [update_self, Function.comp_apply]; rcases hm with rfl | rfl <;> [rw [hv_L0, hv_t]; rw [hv_L1, hv_t]]
            · rw [update_of_ne hu]
          have hB_t : eval (update b em t ∘ lowerInitSub m) c.d.Bhat = t * eval (b ∘ lowerInitSub m) Bstar := by
            rw [← hev23, hB23_fac, map_mul, eval_X, Function.comp_apply, hem, update_self, hcomp t, eval_update_of_notMem hBstar_not1]
          have hA_t : eval (update b em t ∘ lowerInitSub m) (topASub Q) = b a01V * eval (update b em t ∘ lowerInitSub m) A0 := by
            rw [← hev23, hA23_fac, map_mul, eval_X, Function.comp_apply]
            rcases hm with rfl | rfl
            · rw [show lowerInitSub 0 (w3Sub 0) = a01V by decide, update_of_ne (by decide : a01V ≠ em)]
            · rw [show lowerInitSub 1 (w3Sub 0) = a01V by decide, update_of_ne (by decide : a01V ≠ em)]
          rcases hm with rfl | rfl
          · rw [(lowerZ_eq_4_0 c.d (update b em t)).1, hB_t, hA_t]
            rw [update_of_ne (by decide : a01V ≠ em), update_of_ne (by decide : a04V ≠ em)]
            simp only [↓reduceIte]; field_simp [hba01, hAt_ne t ht]
          · rw [(lowerZ_eq_4_0 c.d (update b em t)).2.1, hB_t, hA_t]
            rw [update_of_ne (by decide : a01V ≠ em), update_of_ne (by decide : a14V ≠ em)]
            simp only [one_ne_zero, ↓reduceIte]; field_simp [hba01, hAt_ne t ht]
        dsimp only at hzeq; rw [hz_eq t₁ ht₁, hz_eq t₂ ht₂] at hzeq
        have hcr := (div_eq_div_iff (hAt_ne t₁ ht₁) (hAt_ne t₂ ht₂)).mp hzeq
        rw [hA0_t t₁, hA0_t t₂] at hcr
        have hfac : (t₁ - t₂) * ((if m = 0 then b a04V else b a14V) * eval (b ∘ lowerInitSub m) Bstar *
            eval (b ∘ lowerInitSub m) (evalZeroVar (w3Sub 1) A0)) = 0 := by linear_combination -hcr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero (mul_ne_zero hb_a hb_Bs) hb_A0y1))
      -- Helper: injectivity of `lowerZ` on `L₃'` (via `e3`) and `L₄'` (via `e4`)!
      have hinj_L34 (m : Fin 5) (hm : m = 3 ∨ m = 4) (b : InitialData 4 K)
          (hW : eval (b ∘ lowerInitSub m) (wronskianSub Q (upSlot m 2)) ≠ 0) :
          let em := if m = 3 then e3 else e4
          Set.InjOn (fun t ↦ lowerZ Q id (update b em t) m) {t | (polyInVar em b Gv).eval t ≠ 0} := by
        intro em t₁ ht₁ t₂ ht₂ hzeq
        let vm := upSlot m 2
        have hem : lowerInitSub m vm = em := by rcases hm with rfl | rfl <;> decide
        have hcomp (t : K) : update b em t ∘ lowerInitSub m = update (b ∘ lowerInitSub m) vm t := funext fun u ↦ by
          dsimp only [Function.comp_apply]; by_cases hu : u = vm
          · subst hu; rw [hem, update_self, update_self]
          · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective m (he.trans hem.symm))), update_of_ne hu]; rfl
        have hAt_ne (t : K) (ht : (polyInVar em b Gv).eval t ≠ 0) : eval (update b em t ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
          rw [eval_polyInVar] at ht; dsimp only [Gv] at ht; simp only [map_mul, eval_rename] at ht
          have h14 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht)))
          rcases hm with rfl | rfl
          · exact right_ne_zero_of_mul (left_ne_zero_of_mul h14)
          · exact right_ne_zero_of_mul h14
        dsimp only at hzeq; rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA] at hzeq
        have hcr := (div_eq_div_iff (hAt_ne t₁ ht₁) (hAt_ne t₂ ht₂)).mp hzeq
        rw [hcomp t₁, hcomp t₂, eval_update_linear (degreeOf_topASub_le_one hMA vm),
          eval_update_linear (degreeOf_topASub_le_one hMA vm),
          eval_update_linear (degreeOf_topBSub_le_one hMA vm),
          eval_update_linear (degreeOf_topBSub_le_one hMA vm)] at hcr
        have hW_eq : eval (b ∘ lowerInitSub m) (wronskianSub Q vm) =
            eval (b ∘ lowerInitSub m) (pderiv vm (topASub Q)) * eval (b ∘ lowerInitSub m) (evalZeroVar vm (topBSub Q)) -
            eval (b ∘ lowerInitSub m) (evalZeroVar vm (topASub Q)) * eval (b ∘ lowerInitSub m) (pderiv vm (topBSub Q)) := by
          rw [wronskianSub]
          set pa := pderiv vm (topASub Q); set ea := evalZeroVar vm (topASub Q)
          set pb := pderiv vm (topBSub Q); set eb := evalZeroVar vm (topBSub Q)
          have halg : pa * topBSub Q - topASub Q * pb = pa * eb - ea * pb := by
            conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA vm),
              eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA vm)]
            dsimp only [pa, ea, pb, eb]; ring
          rw [halg, map_sub, map_mul, map_mul]
        have hfac : (t₁ - t₂) * eval (b ∘ lowerInitSub m) (wronskianSub Q vm) = 0 := by
          rw [hW_eq]; linear_combination hcr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hW)
      -- Helper: changing edge `e ∈ {e0, e1, e3, e4}` does not change `lowerZ` of any OTHER face `m'`!
      have hL_indep (e : InitialVertex 4) (m : Fin 5) (hbit : e.1 m = true) (b : InitialData 4 K) (t : K) :
          update b e t ∘ lowerInitSub m = b ∘ lowerInitSub m := funext fun u ↦ by
        dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
        have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, hbit] at this; exact Bool.false_ne_true this
      -- Helper: for any `b` with `b v = 0` and `eval b Gv ≠ 0`, `polyInVar e b Gv ≠ 0`:
      have hpG_ne (e : InitialVertex 4) (b : InitialData 4 K) (hb : eval b Gv ≠ 0) : polyInVar e b Gv ≠ 0 := fun h0 ↦ by
        have := congrArg (Polynomial.eval (b e)) h0
        rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero] at this; exact hb this
      -- Now peel `y₀` (via `e0`), then `y₁` (via `e1`), then `y₂` (via `e3`), then `y₃` (via `e4`)!
      have h1 (b : InitialData 4 K) (hbv : b v = 0) (hbG : eval b Gv ≠ 0) :
          eval (update (upperProf Q b 2) (w3Sub 0) z₀) W = 0 := by
        have hbG' := hbG; dsimp only [Gv] at hbG'; simp only [map_mul, eval_X, eval_rename] at hbG'
        have h11 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG'))))))
        have h10 := left_ne_zero_of_mul h11
        have h9 := left_ne_zero_of_mul h10
        have h8 := left_ne_zero_of_mul h9
        have hBs0 := right_ne_zero_of_mul h8
        have h7 := left_ne_zero_of_mul h8
        have h6 := left_ne_zero_of_mul h7
        have hA0y1_0 := right_ne_zero_of_mul h6
        have h5 := left_ne_zero_of_mul h6
        have h4 := left_ne_zero_of_mul h5
        have h2' := left_ne_zero_of_mul (left_ne_zero_of_mul h4)
        have ha04 := right_ne_zero_of_mul h2'
        have ha01 := left_ne_zero_of_mul h2'
        refine hpeel_gen (upperProf Q b 2) (w3Sub 0) (polyInVar e0 b Gv) (hpG_ne e0 b hbG)
          (fun t ↦ lowerZ Q id (update b e0 t) 0)
          (hinj_L01 0 (Or.inl rfl) b hbv ha01 (by simpa using ha04) hA0y1_0 hBs0) (fun t ht ↦ ?_) z₀
        have heq_p : update (upperProf Q b 2) (w3Sub 0) (lowerZ Q id (update b e0 t) 0) = upperProf Q (update b e0 t) 2 := funext fun u ↦ by
          by_cases hu : u = w3Sub 0
          · subst hu; rw [update_self, show w3Sub 0 = upSlot 2 0 by decide, upperProf_upSlot Q _ (by decide)]
          · rw [update_of_ne hu]
            by_cases hw : Cube.weight u.1 ≤ 2
            · have hlt := upperInitMap_weight_lt4 2 u hw
              rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw,
                update_of_ne (hedge_notU2 e0 (Or.inl rfl) u hw)]
            · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
              have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
                x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
              rcases hmem with rfl | rfl | rfl | rfl
              · exact absurd rfl hu
              · rw [show w3Sub 1 = upSlot 2 1 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                  lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL_indep e0 1 (by decide) b t]
              · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                  lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL_indep e0 3 (by decide) b t]
              · rw [show w3Sub 3 = upSlot 2 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                  lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL_indep e0 4 (by decide) b t]
        rw [heq_p]; exact hW_of_Gv (update b e0 t) (by rw [update_of_ne (by decide : v ≠ e0), hbv]) (by rwa [eval_polyInVar] at ht)
      have h2 (b : InitialData 4 K) (hbv : b v = 0) (hbG : eval b Gv ≠ 0) :
          eval (update (update (upperProf Q b 2) (w3Sub 0) z₀) (w3Sub 1) z₁) W = 0 := by
        have hbG' := hbG; dsimp only [Gv] at hbG'; simp only [map_mul, eval_X, eval_rename] at hbG'
        have h11 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG'))))))
        have h10 := left_ne_zero_of_mul h11
        have h9 := left_ne_zero_of_mul h10
        have hBs1 := right_ne_zero_of_mul h9
        have h8 := left_ne_zero_of_mul h9
        have h7 := left_ne_zero_of_mul h8
        have hA0y1_1 := right_ne_zero_of_mul h7
        have h6 := left_ne_zero_of_mul h7
        have h5 := left_ne_zero_of_mul h6
        have h4 := left_ne_zero_of_mul h5
        have h3' := left_ne_zero_of_mul h4
        have ha14 := right_ne_zero_of_mul h3'
        have ha01 := left_ne_zero_of_mul (left_ne_zero_of_mul h3')
        refine hpeel_gen (update (upperProf Q b 2) (w3Sub 0) z₀) (w3Sub 1) (polyInVar e1 b Gv) (hpG_ne e1 b hbG)
          (fun t ↦ lowerZ Q id (update b e1 t) 1)
          (hinj_L01 1 (Or.inr rfl) b hbv ha01 (by simpa using ha14) hA0y1_1 hBs1) (fun t ht ↦ ?_) z₁
        have heq_p : update (update (upperProf Q b 2) (w3Sub 0) z₀) (w3Sub 1) (lowerZ Q id (update b e1 t) 1) =
            update (upperProf Q (update b e1 t) 2) (w3Sub 0) z₀ := funext fun u ↦ by
          by_cases h0 : u = w3Sub 0
          · subst h0; rw [update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), update_self, update_self]
          · rw [update_of_ne h0]
            by_cases h1' : u = w3Sub 1
            · subst h1'; rw [update_self, show w3Sub 1 = upSlot 2 1 by decide, upperProf_upSlot Q _ (by decide)]
            · rw [update_of_ne h1', update_of_ne h0]
              by_cases hw : Cube.weight u.1 ≤ 2
              · have hlt := upperInitMap_weight_lt4 2 u hw
                rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw,
                  update_of_ne (hedge_notU2 e1 (Or.inr (Or.inl rfl)) u hw)]
              · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
                have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
                  x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
                rcases hmem with rfl | rfl | rfl | rfl
                · exact absurd rfl h0
                · exact absurd rfl h1'
                · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                    lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL_indep e1 3 (by decide) b t]
                · rw [show w3Sub 3 = upSlot 2 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                    lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL_indep e1 4 (by decide) b t]
        rw [heq_p]; exact h1 (update b e1 t) (by rw [update_of_ne (by decide : v ≠ e1), hbv]) (by rwa [eval_polyInVar] at ht)
      have h3 (b : InitialData 4 K) (hbv : b v = 0) (hbG : eval b Gv ≠ 0) :
          eval (update (update (update (upperProf Q b 2) (w3Sub 0) z₀) (w3Sub 1) z₁) (w3Sub 2) z₂) W = 0 := by
        have hbG' := hbG; dsimp only [Gv] at hbG'; simp only [map_mul, eval_rename] at hbG'
        have hW3 := right_ne_zero_of_mul (left_ne_zero_of_mul hbG')
        refine hpeel_gen (update (update (upperProf Q b 2) (w3Sub 0) z₀) (w3Sub 1) z₁) (w3Sub 2)
          (polyInVar e3 b Gv) (hpG_ne e3 b hbG) (fun t ↦ lowerZ Q id (update b e3 t) 3)
          (hinj_L34 3 (Or.inl rfl) b hW3) (fun t ht ↦ ?_) z₂
        have heq_p : update (update (update (upperProf Q b 2) (w3Sub 0) z₀) (w3Sub 1) z₁) (w3Sub 2) (lowerZ Q id (update b e3 t) 3) =
            update (update (upperProf Q (update b e3 t) 2) (w3Sub 0) z₀) (w3Sub 1) z₁ := funext fun u ↦ by
          by_cases h1' : u = w3Sub 1
          · subst h1'; rw [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), update_self, update_self]
          · by_cases h0 : u = w3Sub 0
            · subst h0; rw [update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), update_of_ne h1', update_self, update_of_ne h1', update_self]
            · by_cases h2' : u = w3Sub 2
              · subst h2'; rw [update_self, update_of_ne h1', update_of_ne h0,
                  show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide)]
              · rw [update_of_ne h2', update_of_ne h1', update_of_ne h0, update_of_ne h1', update_of_ne h0]
                by_cases hw : Cube.weight u.1 ≤ 2
                · have hlt := upperInitMap_weight_lt4 2 u hw
                  rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw,
                    update_of_ne (hedge_notU2 e3 (Or.inr (Or.inr (Or.inl rfl))) u hw)]
                · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
                  have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
                    x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
                  rcases hmem with rfl | rfl | rfl | rfl
                  · exact absurd rfl h0
                  · exact absurd rfl h1'
                  · exact absurd rfl h2'
                  · rw [show w3Sub 3 = upSlot 2 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                      lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL_indep e3 4 (by decide) b t]
        rw [heq_p]; exact h2 (update b e3 t) (by rw [update_of_ne (by decide : v ≠ e3), hbv]) (by rwa [eval_polyInVar] at ht)
      have h4 : eval (update (update (update (update (upperProf Q a₀ 2) (w3Sub 0) z₀) (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3) z₃) W = 0 := by
        have hbG' := ha₀_G; dsimp only [Gv] at hbG'; simp only [map_mul, eval_rename] at hbG'
        have hW4 := right_ne_zero_of_mul hbG'
        refine hpeel_gen (update (update (update (upperProf Q a₀ 2) (w3Sub 0) z₀) (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3)
          (polyInVar e4 a₀ Gv) (hpG_ne e4 a₀ ha₀_G) (fun t ↦ lowerZ Q id (update a₀ e4 t) 4)
          (hinj_L34 4 (Or.inr rfl) a₀ hW4) (fun t ht ↦ ?_) z₃
        have heq_p : update (update (update (update (upperProf Q a₀ 2) (w3Sub 0) z₀) (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3) (lowerZ Q id (update a₀ e4 t) 4) =
            update (update (update (upperProf Q (update a₀ e4 t) 2) (w3Sub 0) z₀) (w3Sub 1) z₁) (w3Sub 2) z₂ := funext fun u ↦ by
          by_cases h2' : u = w3Sub 2
          · subst h2'; rw [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), update_self, update_self]
          · by_cases h1' : u = w3Sub 1
            · subst h1'; rw [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), update_of_ne h2', update_self, update_of_ne h2', update_self]
            · by_cases h0 : u = w3Sub 0
              · subst h0; rw [update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3), update_of_ne h2', update_of_ne h1', update_self,
                  update_of_ne h2', update_of_ne h1', update_self]
              · by_cases h3' : u = w3Sub 3
                · subst h3'; rw [update_self, update_of_ne h2', update_of_ne h1', update_of_ne h0,
                    show w3Sub 3 = upSlot 2 4 by decide, upperProf_upSlot Q _ (by decide)]
                · rw [update_of_ne h3', update_of_ne h2', update_of_ne h1', update_of_ne h0,
                    update_of_ne h2', update_of_ne h1', update_of_ne h0]
                  have hw : Cube.weight u.1 ≤ 2 := by
                    by_contra hgt
                    have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
                    have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
                      x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
                    rcases hmem with rfl | rfl | rfl | rfl
                    · exact absurd rfl h0
                    · exact absurd rfl h1'
                    · exact absurd rfl h2'
                    · exact absurd rfl h3'
                  have hlt := upperInitMap_weight_lt4 2 u hw
                  rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw,
                    update_of_ne (hedge_notU2 e4 (Or.inr (Or.inr (Or.inr rfl))) u hw)]
        rw [heq_p]; exact h3 (update a₀ e4 t) (by rw [update_of_ne (by decide : v ≠ e4), ha₀_v]) (by rwa [eval_polyInVar] at ht)
      rw [eval_rename, eval_evalOneVar, eval_evalOneVar, eval_evalOneVar, eval_evalOneVar]
      have harg : update (update (update (update (a ∘ upperInitMap 2) (w3Sub 0) z₀) (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3) z₃ =
          update (update (update (update (upperProf Q a₀ 2) (w3Sub 0) z₀) (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3) z₃ := funext fun u ↦ by
        by_cases h3' : u = w3Sub 3
        · subst h3'; simp
        · by_cases h2' : u = w3Sub 2
          · subst h2'; simp [h3']
          · by_cases h1' : u = w3Sub 1
            · subst h1'; simp [h2', h3']
            · by_cases h0 : u = w3Sub 0
              · subst h0; simp [h1', h2', h3']
              · rw [update_of_ne h3', update_of_ne h2', update_of_ne h1', update_of_ne h0,
                  update_of_ne h3', update_of_ne h2', update_of_ne h1', update_of_ne h0, Function.comp_apply]
                have hw : Cube.weight u.1 ≤ 2 := by
                  by_contra hgt
                  have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
                  have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
                    x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
                  rcases hmem with rfl | rfl | rfl | rfl
                  · exact absurd rfl h0
                  · exact absurd rfl h1'
                  · exact absurd rfl h2'
                  · exact absurd rfl h3'
                have hlt := upperInitMap_weight_lt4 2 u hw
                rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw]
                have hne : upperInitMap 2 u ≠ v := fun heq ↦ by
                  have h1 := upperInitMap_012_bit_self 2 u hw; rw [heq, hv_bits.2.2.1] at h1; exact Bool.false_ne_true h1
                dsimp only [a₀]; rw [update_of_ne hne]
      rw [harg]; exact h4
    let S := {u : NonTop4 // u ∈ Wz.vars}
    obtain ⟨W', hW'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := Wz) (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjS : Injective (upperInitMap 2 ∘ Subtype.val : S → InitialVertex 4) := fun x y hxy ↦
      Subtype.ext (upperInitMap_inj_on_le2 2 x.1 y.1 (hWz_le2 x.1 x.2) (hWz_le2 y.1 y.2) hxy)
    rw [← hW', rename_rename] at hren0
    rw [← hW', rename_injective _ hinjS (hren0.trans (map_zero _).symm), map_zero]
  apply wronskianSub_ne_zero_of_topB0 c.d.hyp w23V
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
  have h1 := congrArg (MvPolynomial.eval g) (hW_peel (g (w3Sub 0)) (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3)))
  rw [map_zero, eval_evalOneVar, eval_evalOneVar, eval_evalOneVar, eval_evalOneVar,
    update_eq_self, update_eq_self, update_eq_self, update_eq_self] at h1
  exact h1


set_option maxHeartbeats 1600000 in
/-- **Subcase (iii) Complete:** Under `Case4CNormData Q`, if `w₂₃ ∤ Bhat`, then `A|_{w₂₃=0, y₀=0} ≠ 0`! -/
private theorem case4C_A_w23_y0_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4CNormData Q)
    (hB23_ne : evalZeroVar (w2Sub 2 3 (by decide)) c.d.Bhat ≠ 0) :
    evalZeroVar (w3Sub 0) (evalZeroVar (w2Sub 2 3 (by decide)) (topASub Q)) ≠ 0 := by
  classical
  intro hA23_0
  let w23V : NonTop4 := w2Sub 2 3 (by decide)
  have hMA := c.d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  have hB23_1 : evalZeroVar (w3Sub 1) (evalZeroVar w23V c.d.Bhat) = 0 :=
    case4C_subcase_iii_step1 c hA23_0
  have hA23_1 : evalZeroVar (w3Sub 1) (evalZeroVar w23V (topASub Q)) = 0 :=
    case4C_subcase_iii_step2 c hB23_ne hA23_0 hB23_1
  -- Write `evalZeroVar w23V A = y₀ y₁ A*` and `evalZeroVar w23V Bhat = y₁ B*` (`A*, B* ≠ 0`)!
  let Astar := pderiv (w3Sub 1) (pderiv (w3Sub 0) (evalZeroVar w23V (topASub Q)))
  let Bstar := pderiv (w3Sub 1) (evalZeroVar w23V c.d.Bhat)
  have hB23_fac : evalZeroVar w23V c.d.Bhat = X (w3Sub 1) * Bstar := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w23V (w3Sub 1) _).trans (c.d.hBhat_deg _))
    rwa [hB23_1, add_zero] at h1
  have hBstar_ne : Bstar ≠ 0 := fun h0 ↦ hB23_ne (by rw [hB23_fac, h0, mul_zero])
  have hA23_fac : evalZeroVar w23V (topASub Q) = X (w3Sub 0) * X (w3Sub 1) * Astar := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w23V (w3Sub 0) _).trans (hA_deg _))
    rw [hA23_0, add_zero] at h1
    have h1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (evalZeroVar w23V (topASub Q))) = 0 := by
      rw [evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w3Sub 0) ((degreeOf_evalZeroVar_le w23V (w3Sub 0) _).trans (hA_deg _)),
        hA23_1, map_zero]
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 1) _).trans ((degreeOf_evalZeroVar_le w23V (w3Sub 1) _).trans (hA_deg _)))
    rw [h1_y1, add_zero] at h2
    calc evalZeroVar w23V (topASub Q) = X (w3Sub 0) * pderiv (w3Sub 0) (evalZeroVar w23V (topASub Q)) := h1
      _ = X (w3Sub 0) * (X (w3Sub 1) * Astar) := by rw [h2]
      _ = X (w3Sub 0) * X (w3Sub 1) * Astar := by ring
  have hBstar_not : w23V ∉ Bstar.vars ∧ w3Sub 0 ∉ Bstar.vars ∧ w3Sub 1 ∉ Bstar.vars ∧ w3Sub 3 ∉ Bstar.vars :=
    ⟨fun hm ↦ notMem_vars_evalZeroVar w23V _ (vars_pderiv_sub _ _ hm),
     fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (c.d.hBhat_deg _)),
     fun hm ↦ c.d.hnot3 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm))⟩
  have hBstar_deg : ∀ u : NonTop4, Bstar.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_pderiv_le _ u _).trans ((degreeOf_evalZeroVar_le _ u _).trans (c.d.hBhat_deg u))
  -- Vertices `a12V = (1,0,0,1,1)` (`w23V` of `U₀'`, `y₁` of `L₁', L₂'`), `a01V = (0,0,1,1,1)`, `a02V = (0,1,0,1,1)` (`w23V` of `U₁'`, `y₀` of `L₂'`)!
  let a12V : InitialVertex 4 := lowerInitSub 1 (w3Sub 1)
  let a02V : InitialVertex 4 := lowerInitSub 2 (w3Sub 0)
  let a24V : InitialVertex 4 := lowerInitSub 2 (w3Sub 3)
  have ha12_U0 : upperInitMap 0 w23V = a12V := by decide
  have ha12_L1 : lowerInitSub 1 (w3Sub 1) = a12V := rfl
  have ha12_L2 : lowerInitSub 2 (w3Sub 1) = a12V := by decide
  -- Build cleared numerator `numBstar_U0` for `Bstar(U₀')` (uses ONLY `≤ 2` slots `≠ w23V` and `y₂ = z₃`)!
  let numBstar_U0 : MvPolynomial (InitialVertex 4) K :=
    lowerA4 (polyFn Q) 3 * rename (upperInitMap 0) (evalZeroVar (w3Sub 2) Bstar) -
    lowerB4 (polyFn Q) 3 * rename (upperInitMap 0) (pderiv (w3Sub 2) Bstar)
  have hnumBstar_ev (a : InitialData 4 K) (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0) :
      eval a numBstar_U0 = eval (a ∘ lowerInitSub 3) (topASub Q) * eval (upperProf Q a 0) Bstar := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (hBstar_deg (w3Sub 2))
    have hle2_0 : ∀ u ∈ (evalZeroVar (w3Sub 2) Bstar).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
      by_contra hgt
      have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hBstar_not.2.1 (vars_evalZeroVar_subset _ _ hu)
      · exact hBstar_not.2.2.1 (vars_evalZeroVar_subset _ _ hu)
      · exact notMem_vars_evalZeroVar _ _ hu
      · exact hBstar_not.2.2.2 (vars_evalZeroVar_subset _ _ hu)
    have hle2_1 : ∀ u ∈ (pderiv (w3Sub 2) Bstar).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
      by_contra hgt
      have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hBstar_not.2.1 (vars_pderiv_sub _ _ hu)
      · exact hBstar_not.2.2.1 (vars_pderiv_sub _ _ hu)
      · exact notMem_vars_pderiv_of_degreeOf_le_one (hBstar_deg _) hu
      · exact hBstar_not.2.2.2 (vars_pderiv_sub _ _ hu)
    have hy2 : upperProf Q a 0 (w3Sub 2) = lowerZ Q id a 3 := by
      rw [show w3Sub 2 = upSlot 0 3 by decide]; exact upperProf_upSlot Q a (by decide)
    conv_rhs => arg 2; rw [hdec]
    simp only [numBstar_U0, map_sub, map_add, map_mul, eval_X, hy2,
      lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
      eval_rename_upperInitMap Q a 0 hle2_0, eval_rename_upperInitMap Q a 0 hle2_1,
      eval_rename, lowerZ_id_eq hMA]
    field_simp [hA3]; try ring
  have hnumBstar_ne : numBstar_U0 ≠ 0 := by
    -- `numBstar_U0` is independent of `a01V, a12V, a02V`! Wait: check `numBstar_U0 = 0` → `Bstar = 0` via `edgeY5 0 3`!
    intro h0
    apply hBstar_ne
    -- Peel `w3Sub 2 = z₃` via `e03 := edgeY5 0 3`:
    let e03 := edgeY5 0 3 (by decide)
    have hren_ne (m : Fin 5) (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub m) P ≠ 0 :=
      fun h ↦ hP (rename_injective _ (lowerInitSub_injective m) (h.trans (map_zero _).symm))
    have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 c.d.hyp).1
    let G3 := rename (lowerInitSub 3) (topASub Q) * rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 0))
    have hG3_ne : G3 ≠ 0 := mul_ne_zero (hren_ne 3 _ hA_ne) (hren_ne 3 _ (wronskianSub_ne_zero_of_topB0 c.d.hyp _))
    have h01 : evalZeroVar (w3Sub 2) Bstar = 0 ∧ pderiv (w3Sub 2) Bstar = 0 := by
      have hren0 : rename (upperInitMap 0) (evalZeroVar (w3Sub 2) Bstar) = 0 ∧
          rename (upperInitMap 0) (pderiv (w3Sub 2) Bstar) = 0 := by
        have hboth (a : InitialData 4 K) (haG : eval a G3 ≠ 0) :
            eval (a ∘ upperInitMap 0) (evalZeroVar (w3Sub 2) Bstar) = 0 ∧
            eval (a ∘ upperInitMap 0) (pderiv (w3Sub 2) Bstar) = 0 := by
          dsimp only [G3] at haG; simp only [map_mul, eval_rename] at haG
          have hA3 := left_ne_zero_of_mul haG; have hW3 := right_ne_zero_of_mul haG
          let v30 := upSlot 3 0
          have he03 : lowerInitSub 3 v30 = e03 := by decide
          have hcomp (t : K) : update a e03 t ∘ lowerInitSub 3 = update (a ∘ lowerInitSub 3) v30 t := funext fun u ↦ by
            dsimp only [Function.comp_apply]; by_cases hu : u = v30
            · subst hu; rw [he03, update_self, update_self]
            · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 3 (he.trans he03.symm))), update_of_ne hu]; rfl
          let pA3 := polyInVar v30 (a ∘ lowerInitSub 3) (topASub Q)
          have hpA3_ne : pA3 ≠ 0 := fun hp ↦ by
            have := congrArg (Polynomial.eval (a e03)) hp
            rw [eval_polyInVar, ← hcomp, update_eq_self, Polynomial.eval_zero] at this; exact hA3 this
          obtain ⟨t₁, ht1⟩ := Infinite.exists_notMem_finset pA3.roots.toFinset
          obtain ⟨t₂, ht2⟩ := Infinite.exists_notMem_finset (insert t₁ pA3.roots.toFinset)
          have ht12 : t₁ ≠ t₂ := fun h ↦ ht2 (h ▸ Finset.mem_insert_self _ _)
          have hpA1 : pA3.eval t₁ ≠ 0 := fun h ↦ ht1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpA3_ne).mpr h))
          have hpA2 : pA3.eval t₂ ≠ 0 := fun h ↦ ht2 (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpA3_ne).mpr h)))
          have heq_t (t : K) (hAt : pA3.eval t ≠ 0) :
              eval (a ∘ upperInitMap 0) (evalZeroVar (w3Sub 2) Bstar) +
                lowerZ Q id (update a e03 t) 3 * eval (a ∘ upperInitMap 0) (pderiv (w3Sub 2) Bstar) = 0 := by
            have hA3t : eval (update a e03 t ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by rwa [eval_polyInVar, ← hcomp] at hAt
            have h1 := congrArg (MvPolynomial.eval (update a e03 t)) h0
            rw [map_zero, hnumBstar_ev _ hA3t] at h1
            have hB_t := (mul_eq_zero.mp h1).resolve_left hA3t
            have hy2 : upperProf Q (update a e03 t) 0 (w3Sub 2) = lowerZ Q id (update a e03 t) 3 := by
              rw [show w3Sub 2 = upSlot 0 3 by decide]; exact upperProf_upSlot Q _ (by decide)
            rw [eq_X_mul_pderiv_add_evalZeroVar (hBstar_deg (w3Sub 2)), map_add, map_mul, eval_X, hy2] at hB_t
            have hU0_le2 (P : MvPolynomial NonTop4 K) (hP : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2) :
                eval (upperProf Q (update a e03 t) 0) P = eval (a ∘ upperInitMap 0) P := by
              rw [← eval_rename_upperInitMap Q _ 0 hP, eval_rename]
              refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
              dsimp only [Function.comp_apply]; rw [update_of_ne]
              intro heq; have h1 := upperInitMap_012_bit_self 0 u (hP u hu); have h2 : e03.1 0 = false := by decide
              rw [heq, h2] at h1; exact Bool.false_ne_true h1
            have hle2_0 : ∀ u ∈ (evalZeroVar (w3Sub 2) Bstar).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
              by_contra hgt; have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
              have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
              rcases hmem with rfl | rfl | rfl | rfl
              · exact hBstar_not.2.1 (vars_evalZeroVar_subset _ _ hu)
              · exact hBstar_not.2.2.1 (vars_evalZeroVar_subset _ _ hu)
              · exact notMem_vars_evalZeroVar _ _ hu
              · exact hBstar_not.2.2.2 (vars_evalZeroVar_subset _ _ hu)
            have hle2_1 : ∀ u ∈ (pderiv (w3Sub 2) Bstar).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
              by_contra hgt; have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
              have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
              rcases hmem with rfl | rfl | rfl | rfl
              · exact hBstar_not.2.1 (vars_pderiv_sub _ _ hu)
              · exact hBstar_not.2.2.1 (vars_pderiv_sub _ _ hu)
              · exact notMem_vars_pderiv_of_degreeOf_le_one (hBstar_deg _) hu
              · exact hBstar_not.2.2.2 (vars_pderiv_sub _ _ hu)
            rw [hU0_le2 _ hle2_0, hU0_le2 _ hle2_1] at hB_t; linear_combination hB_t
          have hz12 : lowerZ Q id (update a e03 t₁) 3 ≠ lowerZ Q id (update a e03 t₂) 3 := by
            intro hzeq; rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, hcomp, hcomp] at hzeq
            have hA1' : eval (update (a ∘ lowerInitSub 3) v30 t₁) (topASub Q) ≠ 0 := by rwa [eval_polyInVar] at hpA1
            have hA2' : eval (update (a ∘ lowerInitSub 3) v30 t₂) (topASub Q) ≠ 0 := by rwa [eval_polyInVar] at hpA2
            have hcr := (div_eq_div_iff hA1' hA2').mp hzeq
            rw [eval_update_linear (hA_deg v30), eval_update_linear (hA_deg v30),
              eval_update_linear (degreeOf_topBSub_le_one hMA v30), eval_update_linear (degreeOf_topBSub_le_one hMA v30)] at hcr
            have hW_eq : eval (a ∘ lowerInitSub 3) (wronskianSub Q v30) =
                eval (a ∘ lowerInitSub 3) (pderiv v30 (topASub Q)) * eval (a ∘ lowerInitSub 3) (evalZeroVar v30 (topBSub Q)) -
                eval (a ∘ lowerInitSub 3) (evalZeroVar v30 (topASub Q)) * eval (a ∘ lowerInitSub 3) (pderiv v30 (topBSub Q)) := by
              rw [wronskianSub]
              set pa := pderiv v30 (topASub Q); set ea := evalZeroVar v30 (topASub Q)
              set pb := pderiv v30 (topBSub Q); set eb := evalZeroVar v30 (topBSub Q)
              have halg : pa * topBSub Q - topASub Q * pb = pa * eb - ea * pb := by
                conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hA_deg v30), eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA v30)]
                dsimp only [pa, ea, pb, eb]; ring
              rw [halg, map_sub, map_mul, map_mul]
            have hfac : (t₁ - t₂) * eval (a ∘ lowerInitSub 3) (wronskianSub Q v30) = 0 := by
              rw [hW_eq]; linear_combination hcr
            exact ht12 (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hW3))
          have h1 := heq_t t₁ hpA1; have h2 := heq_t t₂ hpA2
          have hp1 : eval (a ∘ upperInitMap 0) (pderiv (w3Sub 2) Bstar) = 0 :=
            (mul_eq_zero.mp (show (lowerZ Q id (update a e03 t₁) 3 - lowerZ Q id (update a e03 t₂) 3) *
              eval (a ∘ upperInitMap 0) (pderiv (w3Sub 2) Bstar) = 0 by linear_combination h1 - h2)).resolve_left (sub_ne_zero.mpr hz12)
          rw [hp1, mul_zero, add_zero] at h1; exact ⟨h1, hp1⟩
        exact ⟨CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG3_ne fun a haG ↦ by rw [eval_rename]; exact (hboth a haG).1,
          CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG3_ne fun a haG ↦ by rw [eval_rename]; exact (hboth a haG).2⟩
      have hpull (P : MvPolynomial NonTop4 K) (hP : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2) (hr : rename (upperInitMap 0) P = 0) : P = 0 := by
        let S := {u : NonTop4 // u ∈ P.vars}
        obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := P) (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
        have hinjS : Injective (upperInitMap 0 ∘ Subtype.val : S → InitialVertex 4) := fun x y hxy ↦
          Subtype.ext (upperInitMap_inj_on_le2 0 x.1 y.1 (hP x.1 x.2) (hP y.1 y.2) hxy)
        rw [← hP', rename_rename] at hr
        rw [← hP', rename_injective _ hinjS (hr.trans (map_zero _).symm), map_zero]
      have hle2_0 : ∀ u ∈ (evalZeroVar (w3Sub 2) Bstar).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        by_contra hgt; have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hBstar_not.2.1 (vars_evalZeroVar_subset _ _ hu)
        · exact hBstar_not.2.2.1 (vars_evalZeroVar_subset _ _ hu)
        · exact notMem_vars_evalZeroVar _ _ hu
        · exact hBstar_not.2.2.2 (vars_evalZeroVar_subset _ _ hu)
      have hle2_1 : ∀ u ∈ (pderiv (w3Sub 2) Bstar).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        by_contra hgt; have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hBstar_not.2.1 (vars_pderiv_sub _ _ hu)
        · exact hBstar_not.2.2.1 (vars_pderiv_sub _ _ hu)
        · exact notMem_vars_pderiv_of_degreeOf_le_one (hBstar_deg _) hu
        · exact hBstar_not.2.2.2 (vars_pderiv_sub _ _ hu)
      exact ⟨hpull _ hle2_0 hren0.1, hpull _ hle2_1 hren0.2⟩
    rw [eq_X_mul_pderiv_add_evalZeroVar (hBstar_deg (w3Sub 2)), h01.1, h01.2, mul_zero, add_zero]
  -- Non-membership of `{a12V, a01V, a02V}` in `numBstar_U0`:
  have hnumBstar_not (w : InitialVertex 4) (hw : w = a12V ∨ w = a01V ∨ w = a02V) : w ∉ numBstar_U0.vars := by
    have hnotL3 (P : MvPolynomial NonTop4 K) : w ∉ (rename (lowerInitSub 3) P).vars := fun hm ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) P hm)
      have h1 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : w.1 3 = true := by rcases hw with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
    have hnotU0 (P : MvPolynomial NonTop4 K) (hP : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2 ∧ u ≠ w23V) :
        w ∉ (rename (upperInitMap 0) P).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 0) P hm)
      rcases hw with rfl | rfl | rfl
      · exact (hP u hu).2 (upperInitMap_inj_on_le2 0 u w23V (hP u hu).1 (by decide) (heq.trans ha12_U0.symm))
      · have h1 := upperInitMap_012_bit_self 0 u (hP u hu).1; have h2 : a01V.1 0 = false := by decide
        rw [heq, h2] at h1; exact Bool.false_ne_true h1
      · have h1 := upperInitMap_012_bit_self 0 u (hP u hu).1; have h2 : a02V.1 0 = false := by decide
        rw [heq, h2] at h1; exact Bool.false_ne_true h1
    have hle2_0 : ∀ u ∈ (evalZeroVar (w3Sub 2) Bstar).vars, Cube.weight u.1 ≤ 2 ∧ u ≠ w23V := fun u hu ↦ by
      refine ⟨?_, fun he ↦ hBstar_not.1 (vars_evalZeroVar_subset _ _ (he ▸ hu))⟩
      by_contra hgt; have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hBstar_not.2.1 (vars_evalZeroVar_subset _ _ hu)
      · exact hBstar_not.2.2.1 (vars_evalZeroVar_subset _ _ hu)
      · exact notMem_vars_evalZeroVar _ _ hu
      · exact hBstar_not.2.2.2 (vars_evalZeroVar_subset _ _ hu)
    have hle2_1 : ∀ u ∈ (pderiv (w3Sub 2) Bstar).vars, Cube.weight u.1 ≤ 2 ∧ u ≠ w23V := fun u hu ↦ by
      refine ⟨?_, fun he ↦ hBstar_not.1 (vars_pderiv_sub _ _ (he ▸ hu))⟩
      by_contra hgt; have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hBstar_not.2.1 (vars_pderiv_sub _ _ hu)
      · exact hBstar_not.2.2.1 (vars_pderiv_sub _ _ hu)
      · exact notMem_vars_pderiv_of_degreeOf_le_one (hBstar_deg _) hu
      · exact hBstar_not.2.2.2 (vars_pderiv_sub _ _ hu)
    intro hm; dsimp only [numBstar_U0] at hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
      · rw [lowerA4_eq_rename_topASub hMA] at h1a; exact hnotL3 _ h1a
      · exact hnotU0 _ hle2_0 h1b
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
      · rw [lowerB4_eq_rename_topBSub hMA] at h2a; exact hnotL3 _ h2a
      · exact hnotU0 _ hle2_1 h2b
  -- Step 3A: On `{a a12V = 0, a a01V = 0}`, prove `eval (upperProf Q a 1) (evalZeroVar (w3Sub 0) (topASub Q)) = 0`!
  have hren_ne (m : Fin 5) (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub m) P ≠ 0 :=
    fun h ↦ hP (rename_injective _ (lowerInitSub_injective m) (h.trans (map_zero _).symm))
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 c.d.hyp).1
  let nzA1 := nzVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub Q))
  have hnzA1_ne : nzA1 ≠ 0 := nzVar_ne_zero c.hA_y1_ne ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _))
  have hnzA1_not0 : w3Sub 0 ∉ nzA1.vars := nzVar_notMem_vars ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _))
  have hnzA1_not1 : w3Sub 1 ∉ nzA1.vars := fun hm ↦ notMem_vars_evalZeroVar (w3Sub 1) _ (nzVar_vars_subset _ _ hm)
  have hA_y01_U1_van : ∀ a : InitialData 4 K, a a12V = 0 → a a01V = 0 →
      a a04V ≠ 0 → a a14V ≠ 0 → a a24V ≠ 0 → a a34V ≠ 0 → a a02V ≠ 0 →
      eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q)) ≠ 0 →
      eval (a ∘ lowerInitSub 1) nzA1 ≠ 0 →
      eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) (topASub Q)) ≠ 0 →
      eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 → eval (a ∘ lowerInitSub 4) (topASub Q) ≠ 0 →
      eval (a ∘ lowerInitSub 1) (evalZeroVar (w3Sub 1) c.d.Bhat) ≠ 0 →
      eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) c.d.Bhat) ≠ 0 →
      eval (a ∘ lowerInitSub 4) c.d.Bhat ≠ 0 →
      eval a numBstar_U0 ≠ 0 →
      eval (upperProf Q a 1) (evalZeroVar (w3Sub 0) (topASub Q)) = 0 := by
    intro a ha12 ha01 ha04 ha14 ha24 ha34 ha02 hA0_0 hnzA1_a hA2_1 hA3 hA4 hB1_1 hB2_1 hB4 hnumBs
    let at_ (t : K) : InitialData 4 K := update a a01V t
    have hat_L234 (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (t : K) : at_ t ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
      dsimp only [Function.comp_apply, at_]; rw [update_of_ne]; intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : a01V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
    have hz2_ne : lowerZ Q id a 2 ≠ 0 := by
      have hL2_y1 (P : MvPolynomial NonTop4 K) : eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) P) = eval (a ∘ lowerInitSub 2) P := by
        rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
        by_cases hu : u = w3Sub 1
        · subst hu; rw [update_self, Function.comp_apply, ha12_L2, ha12]
        · rw [update_of_ne hu]
      rw [lowerZ_id_eq hMA, c.d.hBeq, map_mul, map_mul, eval_X, eval_X, Function.comp_apply, Function.comp_apply,
        show lowerInitSub 2 (w3Sub 0) = a02V by decide, show lowerInitSub 2 (w3Sub 3) = a24V by decide,
        ← hL2_y1 c.d.Bhat, ← hL2_y1 (topASub Q)]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha02 ha24) hB2_1)) hA2_1
    have hA2_ne : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 := by
      have hL2_y1 : eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) (topASub Q)) = eval (a ∘ lowerInitSub 2) (topASub Q) := by
        rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
        by_cases hu : u = w3Sub 1
        · subst hu; rw [update_self, Function.comp_apply, ha12_L2, ha12]
        · rw [update_of_ne hu]
      rwa [← hL2_y1]
    have hBs_U0_ne : eval (upperProf Q a 0) Bstar ≠ 0 := fun h0 ↦ hnumBs (by rw [hnumBstar_ev a hA3, h0, mul_zero])
    let pA0 := polyInVar a01V a (rename (lowerInitSub 0) (topASub Q))
    let pA1 := polyInVar a01V a (rename (lowerInitSub 1) (topASub Q))
    have hpA0_0 : pA0.eval 0 = eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q)) := by
      rw [eval_polyInVar, eval_rename, eval_evalZeroVar]
      refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
      dsimp only [Function.comp_apply]; by_cases hu : u = w3Sub 0
      · subst hu; rw [show lowerInitSub 0 (w3Sub 0) = a01V by decide, update_self, update_self]
      · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 0 (he.trans (by decide)))), update_of_ne hu]; rfl
    have hpA0_ne : pA0 ≠ 0 := fun h ↦ hA0_0 (by rw [← hpA0_0, h, Polynomial.eval_zero])
    have hpA1_ne : pA1 ≠ 0 := by
      have hpA1_eq : pA1 = Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub Q)))) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (pderiv (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub Q)))) := by
        refine Polynomial.funext fun t ↦ ?_
        rw [eval_polyInVar, eval_rename]
        have hcomp : at_ t ∘ lowerInitSub 1 = update (update (a ∘ lowerInitSub 1) (w3Sub 1) 0) (w3Sub 0) t := funext fun u ↦ by
          dsimp only [Function.comp_apply, at_]; by_cases h0 : u = w3Sub 0
          · subst h0; rw [show lowerInitSub 1 (w3Sub 0) = a01V by decide, update_self, update_self]
          · by_cases h1 : u = w3Sub 1
            · subst h1; rw [update_of_ne (by decide : lowerInitSub 1 (w3Sub 1) ≠ a01V), ha12_L1, ha12, update_of_ne h0, update_self]
            · rw [update_of_ne (fun he ↦ h0 (lowerInitSub_injective 1 (he.trans (by decide)))), update_of_ne h0, update_of_ne h1]; rfl
        have hev1 : eval (at_ t ∘ lowerInitSub 1) (topASub Q) =
            eval (update (a ∘ lowerInitSub 1) (w3Sub 0) t) (evalZeroVar (w3Sub 1) (topASub Q)) := by
          rw [eval_evalZeroVar, hcomp, Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 0)]
        rw [hev1, eval_update_linear ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _))]
        simp; ring
      rw [hpA1_eq]; exact nzVar_linear_poly_ne_zero ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)) hnzA1_a
    have hU0_indep (P : MvPolynomial NonTop4 K) (hP0 : w3Sub 0 ∉ P.vars) (t : K) :
        eval (upperProf Q (at_ t) 0) P = eval (upperProf Q a 0) P := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 0 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 0 u hw]
        dsimp only [at_]; rw [update_of_ne]; intro heq
        have h1 := upperInitMap_012_bit_self 0 u hw; have h2 : a01V.1 0 = false := by decide
        rw [heq, h2] at h1; exact Bool.false_ne_true h1
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
          x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu hP0
        · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 2 (Or.inl rfl) t]
        · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 3 (Or.inr (Or.inl rfl)) t]
        · rw [show w3Sub 3 = upSlot 0 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 4 (Or.inr (Or.inr rfl)) t]
    have hU1_indep (P : MvPolynomial NonTop4 K) (hP0 : w3Sub 0 ∉ P.vars) (t : K) :
        eval (upperProf Q (at_ t) 1) P = eval (upperProf Q a 1) P := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 1 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hw]
        dsimp only [at_]; rw [update_of_ne]; intro heq
        have h1 := upperInitMap_012_bit_self 1 u hw; have h2 : a01V.1 1 = false := by decide
        rw [heq, h2] at h1; exact Bool.false_ne_true h1
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
          x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu hP0
        · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 2 (Or.inl rfl) t]
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 3 (Or.inr (Or.inl rfl)) t]
        · rw [show w3Sub 3 = upSlot 1 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 4 (Or.inr (Or.inr rfl)) t]
    let cN0 : K := -(a a04V * eval (a ∘ lowerInitSub 0) c.d.Bhat)
    let pAU1 : Polynomial K := pA0 * Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (evalZeroVar (w3Sub 0) (topASub Q))) +
      Polynomial.X * Polynomial.C (cN0 * MvPolynomial.eval (upperProf Q a 1) (pderiv (w3Sub 0) (topASub Q)))
    let pRel : Polynomial K :=
      Polynomial.C (MvPolynomial.eval (upperProf Q a 0) Bstar) * pAU1 -
        Polynomial.X * Polynomial.C (cN0 * MvPolynomial.eval (upperProf Q a 1) c.d.Bhat * MvPolynomial.eval (upperProf Q a 0) Astar)
    have hpRel_0 : pRel = 0 := by
      refine poly_eq_zero_of_eval_zero_outside pRel (Polynomial.X * pA0 * pA1)
        (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hpA0_ne) hpA1_ne) fun t ht ↦ ?_
      dsimp only [pA0, pA1] at ht
      simp only [Polynomial.eval_mul, Polynomial.eval_X, eval_polyInVar, eval_rename] at ht
      have ht_ne := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
      have hA0_t : eval (at_ t ∘ lowerInitSub 0) (topASub Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
      have hA1_t : eval (at_ t ∘ lowerInitSub 1) (topASub Q) ≠ 0 := right_ne_zero_of_mul ht
      have hA_all : ∀ m : Fin 5, eval (at_ t ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
        · exact hA0_t
        · exact hA1_t
        · rw [hat_L234 2 (Or.inl rfl) t]; exact hA2_ne
        · rw [hat_L234 3 (Or.inr (Or.inl rfl)) t]; exact hA3
        · rw [hat_L234 4 (Or.inr (Or.inr rfl)) t]; exact hA4
      have hB0_t : eval (at_ t ∘ lowerInitSub 0) c.d.Bhat = eval (a ∘ lowerInitSub 0) c.d.Bhat := by
        rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) c.d.Bhat hm)
        exact c.d.hnot0 ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
      have hB1_t : eval (at_ t ∘ lowerInitSub 1) c.d.Bhat = eval (a ∘ lowerInitSub 1) (evalZeroVar (w3Sub 1) c.d.Bhat) := by
        rw [eval_evalZeroVar]; refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        dsimp only [Function.comp_apply, at_]
        by_cases h1 : u = w3Sub 1
        · subst h1; rw [update_self, ha12_L1, update_of_ne (by decide : a12V ≠ a01V), ha12]
        · rw [update_of_ne h1, update_of_ne]
          · rfl
          · intro heq
            exact c.d.hnot0 ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
      have hz0_t : lowerZ Q id (at_ t) 0 = t * cN0 / eval (at_ t ∘ lowerInitSub 0) (topASub Q) := by
        rw [(lowerZ_eq_4_0 c.d (at_ t)).1, hB0_t]; dsimp only [at_, cN0]
        rw [update_self, update_of_ne (by decide : a04V ≠ a01V)]; ring
      have hz4_ne : lowerZ Q id (at_ t) 4 ≠ 0 := by
        rw [(lowerZ_eq_4_0 c.d (at_ t)).2.2.2.2, hat_L234 4 (Or.inr (Or.inr rfl)) t]
        dsimp only [at_]; rw [update_of_ne (by decide : a04V ≠ a01V), update_of_ne (by decide : a34V ≠ a01V)]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha04 ha34) hB4)) hA4
      have hcr := cross_U0_U1_4_1 c.d (at_ t) hA_all (by dsimp only [at_]; rw [update_self]; exact ht_ne) hz4_ne
      have hU0_w23 : upperProf Q (at_ t) 0 w23V = 0 := by
        have hlt := upperInitMap_weight_lt4 0 w23V (by decide)
        rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 0 w23V (by decide), ha12_U0]
        dsimp only [at_]; rw [update_of_ne (by decide : a12V ≠ a01V), ha12]
      have hU0_ev23 (P : MvPolynomial NonTop4 K) : eval (upperProf Q (at_ t) 0) P = eval (upperProf Q (at_ t) 0) (evalZeroVar w23V P) := by
        rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
        by_cases hu : u = w23V
        · subst hu; rw [update_self, hU0_w23]
        · rw [update_of_ne hu]
      have hBU0_fac : eval (upperProf Q (at_ t) 0) c.d.Bhat = lowerZ Q id a 2 * eval (upperProf Q a 0) Bstar := by
        rw [hU0_ev23, hB23_fac, map_mul, eval_X, show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 2 (Or.inl rfl) t, hU0_indep Bstar hBstar_not.2.1 t]
      have hAU0_fac : eval (upperProf Q (at_ t) 0) (topASub Q) =
          lowerZ Q id (at_ t) 1 * lowerZ Q id a 2 * eval (upperProf Q a 0) Astar := by
        have hAstar_not0 : w3Sub 0 ∉ Astar.vars := fun hm ↦
          notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le w23V (w3Sub 0) _).trans (hA_deg _)) (vars_pderiv_sub _ _ hm)
        have hz2 : lowerZ Q id (at_ t) 2 = lowerZ Q id a 2 := by
          rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 2 (Or.inl rfl) t]
        rw [hU0_ev23, hA23_fac, map_mul, map_mul, eval_X, eval_X,
          show w3Sub 0 = upSlot 0 1 by decide, show w3Sub 1 = upSlot 0 2 by decide,
          upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          hz2, hU0_indep Astar hAstar_not0 t]
      have hAU1_eq : eval (at_ t ∘ lowerInitSub 0) (topASub Q) * eval (upperProf Q (at_ t) 1) (topASub Q) = pAU1.eval t := by
        have hy0 : upperProf Q (at_ t) 1 (w3Sub 0) = lowerZ Q id (at_ t) 0 := by
          rw [show w3Sub 0 = upSlot 1 0 by decide]; exact upperProf_upSlot Q _ (by decide)
        conv_lhs => arg 2; rw [eq_X_mul_pderiv_add_evalZeroVar (hA_deg (w3Sub 0))]
        rw [map_add, map_mul, eval_X, hy0, hz0_t,
          hU1_indep _ (notMem_vars_evalZeroVar _ _) t, hU1_indep _ (notMem_vars_pderiv_of_degreeOf_le_one (hA_deg _)) t]
        dsimp only [pAU1, pA0]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          eval_polyInVar, eval_rename]
        change eval (at_ t ∘ lowerInitSub 0) (topASub Q) * _ = _
        field_simp [hA0_t]; try ring
      rw [hAU0_fac, hBU0_fac, (lowerZ_eq_4_0 c.d (at_ t)).2.1, hB0_t, hB1_t, hU1_indep c.d.Bhat c.d.hnot0 t] at hcr
      dsimp only [at_] at hcr
      rw [update_self, update_of_ne (by decide : a04V ≠ a01V), update_of_ne (by decide : a14V ≠ a01V)] at hcr
      simp only [pRel, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← hAU1_eq]; dsimp only [cN0, at_] at hA1_t ⊢
      have h1 := hcr; field_simp [hA1_t] at h1; linear_combination -h1
    have h0 := congrArg (Polynomial.eval 0) hpRel_0
    simp only [pRel, pAU1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, zero_mul, add_zero, sub_zero, Polynomial.eval_zero, hpA0_0] at h0
    exact (mul_eq_zero.mp (mul_eq_zero.mp h0 |>.resolve_left hBs_U0_ne)).resolve_left hA0_0
  -- Step 3B: Split on `A00 := evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub Q)) = 0` vs `≠ 0`!
  let A00 := evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub Q))
  let A01 := pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub Q))
  -- Build a guard `G_3` independent of `{a12V, a01V}` (and `a02V` for Case B)!
  have hnot_w_L (w : InitialVertex 4) (m : Fin 5) (hbit : w.1 m = true) (P : MvPolynomial NonTop4 K) :
      w ∉ (rename (lowerInitSub m) P).vars := fun hm ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hm)
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, hbit] at this; exact Bool.false_ne_true this
  by_cases hA00 : A00 = 0
  · -- **Case A (`A00 = 0`):** `evalZeroVar (w3Sub 0) A = X (w3Sub 1) * A01`, cancel `z₂ ≠ 0`, sweep `U₁'` → `A01 = 0` → contradicts `y₀ ∤ A`!
    have hAy0_fac : evalZeroVar (w3Sub 0) (topASub Q) = X (w3Sub 1) * A01 := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 0) (w3Sub 1) _).trans (hA_deg _))
      rwa [show evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub Q)) = 0 from hA00, add_zero] at h1
    let G_A : MvPolynomial (InitialVertex 4) K :=
      X a04V * X a14V * X a24V * X a34V * X a02V *
      rename (lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q)) *
      rename (lowerInitSub 1) nzA1 *
      rename (lowerInitSub 2) (evalZeroVar (w3Sub 1) (topASub Q)) *
      rename (lowerInitSub 3) (topASub Q) * rename (lowerInitSub 4) (topASub Q) *
      rename (lowerInitSub 1) (evalZeroVar (w3Sub 1) c.d.Bhat) *
      rename (lowerInitSub 2) (evalZeroVar (w3Sub 1) c.d.Bhat) *
      rename (lowerInitSub 4) c.d.Bhat * numBstar_U0
    have hGA_ne : G_A ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (X_ne_zero a04V) (X_ne_zero a14V)) (X_ne_zero a24V)) (X_ne_zero a34V)) (X_ne_zero a02V))
        (hren_ne 0 _ c.d.hA_y0_ne)) (hren_ne 1 _ hnzA1_ne)) (hren_ne 2 _ c.hA_y1_ne))
        (hren_ne 3 _ hA_ne)) (hren_ne 4 _ hA_ne))
        (hren_ne 1 _ c.d.hBhat_y1_ne)) (hren_ne 2 _ c.d.hBhat_y1_ne))
        (hren_ne 4 _ c.d.hBhat_ne)) hnumBstar_ne
    have hnot_GA (w : InitialVertex 4) (hw : w = a12V ∨ w = a01V) : w ∉ G_A.vars := by
      have hmul : ∀ {P1 P2 : MvPolynomial (InitialVertex 4) K}, w ∉ P1.vars → w ∉ P2.vars → w ∉ (P1 * P2).vars :=
        fun h1 h2 hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
      have hX (x : InitialVertex 4) (hx : x ≠ a12V ∧ x ≠ a01V) : w ∉ (X x : MvPolynomial (InitialVertex 4) K).vars := by
        simp [MvPolynomial.vars_X]; rcases hw with rfl | rfl <;> [exact hx.1.symm; exact hx.2.symm]
      have hL0 : w ∉ (rename (lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q))).vars := by
        rcases hw with rfl | rfl
        · exact hnot_w_L a12V 0 (by decide) _
        · intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) _ hm)
          exact notMem_vars_evalZeroVar (w3Sub 0) _ ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
      have hL1 (P : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ P.vars) (h1 : w3Sub 1 ∉ P.vars) : w ∉ (rename (lowerInitSub 1) P).vars := by
        intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) P hm)
        rcases hw with rfl | rfl
        · exact h1 ((lowerInitSub_injective 1 (heq.trans ha12_L1.symm)) ▸ hu)
        · exact h0 ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
      have hL2 (P : MvPolynomial NonTop4 K) (h1 : w3Sub 1 ∉ P.vars) : w ∉ (rename (lowerInitSub 2) P).vars := by
        rcases hw with rfl | rfl
        · intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 2) P hm)
          exact h1 ((lowerInitSub_injective 2 (heq.trans ha12_L2.symm)) ▸ hu)
        · exact hnot_w_L a01V 2 (by decide) _
      exact hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
        (hX a04V (by decide)) (hX a14V (by decide))) (hX a24V (by decide))) (hX a34V (by decide))) (hX a02V (by decide)))
        hL0) (hL1 nzA1 hnzA1_not0 hnzA1_not1)) (hL2 _ (notMem_vars_evalZeroVar _ _)))
        (hnot_w_L w 3 (by rcases hw with rfl | rfl <;> decide) _))
        (hnot_w_L w 4 (by rcases hw with rfl | rfl <;> decide) _))
        (hL1 _ (fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _)))
        (hL2 _ (notMem_vars_evalZeroVar _ _)))
        (hnot_w_L w 4 (by rcases hw with rfl | rfl <;> decide) _))
        (hnumBstar_not w (hw.imp id Or.inl))
    have hGA_ex : ∃ a : InitialData 4 K, (∀ w ∈ ({a12V, a01V} : Finset (InitialVertex 4)), a w = 0) ∧ eval a G_A ≠ 0 := by
      obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hGA_ne
      refine ⟨update (update a₀ a12V 0) a01V 0, fun w hw ↦ ?_, by
        rw [eval_update_of_notMem (hnot_GA a01V (Or.inr rfl)), eval_update_of_notMem (hnot_GA a12V (Or.inl rfl))]; exact ha₀⟩
      rcases (by simpa using hw : w = a12V ∨ w = a01V) with rfl | rfl
      · rw [update_of_ne (by decide : a12V ≠ a01V), update_self]
      · exact update_self _ _ _
    have hA01_0 : A01 = 0 := by
      refine eq_zero_of_eval_upperProf_zero_U1_no01 c.d
        (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_pderiv_sub _ _ hm))
        (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)))
        (S₀ := {a12V, a01V}) (fun w hw ↦ by rcases Finset.mem_insert.mp hw with rfl | h; exact Or.inr (Or.inl rfl); exact Or.inl (Finset.mem_singleton.mp h))
        (fun hm ↦ absurd hm (by decide)) hGA_ex fun a haS0 haG ↦ ?_
      have ha12 : a a12V = 0 := haS0 a12V (by simp)
      have ha01 : a a01V = 0 := haS0 a01V (by simp)
      dsimp only [G_A] at haG; simp only [map_mul, eval_X, eval_rename] at haG
      have hnumBs := right_ne_zero_of_mul haG; have h13 := left_ne_zero_of_mul haG
      have hB4 := right_ne_zero_of_mul h13; have h12 := left_ne_zero_of_mul h13
      have hB2_1 := right_ne_zero_of_mul h12; have h11 := left_ne_zero_of_mul h12
      have hB1_1 := right_ne_zero_of_mul h11; have h10 := left_ne_zero_of_mul h11
      have hA4 := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
      have hA3 := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
      have hA2_1 := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
      have hnz1 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
      have hA0_0 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
      have ha02 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
      have ha34 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
      have ha24 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
      have ha14 := right_ne_zero_of_mul h2; have ha04 := left_ne_zero_of_mul h2
      have hvan := hA_y01_U1_van a ha12 ha01 ha04 ha14 ha24 ha34 ha02 hA0_0 hnz1 hA2_1 hA3 hA4 hB1_1 hB2_1 hB4 hnumBs
      rw [hAy0_fac, map_mul, eval_X, show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide)] at hvan
      have hz2_ne : lowerZ Q id a 2 ≠ 0 := by
        have hL2_y1 (P : MvPolynomial NonTop4 K) : eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) P) = eval (a ∘ lowerInitSub 2) P := by
          rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
          by_cases hu : u = w3Sub 1; subst hu; rw [update_self, Function.comp_apply, ha12_L2, ha12]; rw [update_of_ne hu]
        rw [lowerZ_id_eq hMA, c.d.hBeq, map_mul, map_mul, eval_X, eval_X, Function.comp_apply, Function.comp_apply,
          show lowerInitSub 2 (w3Sub 0) = a02V by decide, show lowerInitSub 2 (w3Sub 3) = a24V by decide,
          ← hL2_y1 c.d.Bhat, ← hL2_y1 (topASub Q)]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha02 ha24) hB2_1)) hA2_1
      exact (mul_eq_zero.mp hvan).resolve_left hz2_ne
    exact c.d.hA_y0_ne (by rw [hAy0_fac, hA01_0, mul_zero])
  · -- **Case B (`A00 ≠ 0`):** `evalZeroVar (w3Sub 0) A = X w23V * P`, cancel `w23V = a02V` and set `a02V = 0` → `pderiv w23V A00 = 0` → `A00 = 0`, contradiction!
    let P := pderiv w23V (evalZeroVar (w3Sub 0) (topASub Q))
    have hAy0_fac : evalZeroVar (w3Sub 0) (topASub Q) = X w23V * P := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 0) w23V _).trans (hA_deg _))
      have h2 : evalZeroVar w23V (evalZeroVar (w3Sub 0) (topASub Q)) = 0 := by rw [evalZeroVar_comm, hA23_0]
      rwa [h2, add_zero] at h1
    let P0 := evalZeroVar (w3Sub 1) P
    have hP0_eq : P0 = pderiv w23V A00 := by
      dsimp only [P0, P, A00]
      rw [evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23V) ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _))]
    have hA00_fac : A00 = X w23V * P0 := by
      rw [hP0_eq]
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23V _).trans ((degreeOf_evalZeroVar_le (w3Sub 0) w23V _).trans (hA_deg _)))
      have h2 : evalZeroVar w23V A00 = 0 := by dsimp only [A00]; rw [evalZeroVar_comm w23V (w3Sub 1), evalZeroVar_comm w23V (w3Sub 0), hA23_0, map_zero]
      rwa [h2, add_zero] at h1
    let G_B : MvPolynomial (InitialVertex 4) K :=
      X a04V * X a14V * X a24V * X a34V *
      nzVar a02V (rename (lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q))) *
      rename (lowerInitSub 1) nzA1 *
      rename (lowerInitSub 2) A00 *
      rename (lowerInitSub 3) (topASub Q) * rename (lowerInitSub 4) (topASub Q) *
      rename (lowerInitSub 1) (evalZeroVar (w3Sub 1) c.d.Bhat) *
      rename (lowerInitSub 2) (evalZeroVar (w3Sub 1) c.d.Bhat) *
      rename (lowerInitSub 4) c.d.Bhat * numBstar_U0
    have hdeg_a02_L0 : (rename (lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q))).degreeOf a02V ≤ 1 := by
      rw [show a02V = lowerInitSub 0 (w3Sub 1) by decide, degreeOf_rename_of_injective (lowerInitSub_injective 0)]
      exact (degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)
    have hGB_ne : G_B ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (X_ne_zero a04V) (X_ne_zero a14V)) (X_ne_zero a24V)) (X_ne_zero a34V))
        (nzVar_ne_zero (hren_ne 0 _ c.d.hA_y0_ne) hdeg_a02_L0))
        (hren_ne 1 _ hnzA1_ne)) (hren_ne 2 _ hA00))
        (hren_ne 3 _ hA_ne)) (hren_ne 4 _ hA_ne))
        (hren_ne 1 _ c.d.hBhat_y1_ne)) (hren_ne 2 _ c.d.hBhat_y1_ne))
        (hren_ne 4 _ c.d.hBhat_ne)) hnumBstar_ne
    have hnot_GB (w : InitialVertex 4) (hw : w = a12V ∨ w = a01V ∨ w = a02V) : w ∉ G_B.vars := by
      have hmul : ∀ {P1 P2 : MvPolynomial (InitialVertex 4) K}, w ∉ P1.vars → w ∉ P2.vars → w ∉ (P1 * P2).vars :=
        fun h1 h2 hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
      have hX (x : InitialVertex 4) (hx : x ≠ a12V ∧ x ≠ a01V ∧ x ≠ a02V) : w ∉ (X x : MvPolynomial (InitialVertex 4) K).vars := by
        simp [MvPolynomial.vars_X]; rcases hw with rfl | rfl | rfl; exact hx.1.symm; exact hx.2.1.symm; exact hx.2.2.symm
      have hnz0 : w ∉ (nzVar a02V (rename (lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q)))).vars := by
        rcases hw with rfl | rfl | rfl
        · exact fun hm ↦ hnot_w_L a12V 0 (by decide) _ (nzVar_vars_subset _ _ hm)
        · exact fun hm ↦ by
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) _ (nzVar_vars_subset _ _ hm))
            exact notMem_vars_evalZeroVar (w3Sub 0) _ ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
        · exact nzVar_notMem_vars hdeg_a02_L0
      have hL1 (R : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ R.vars) (h1 : w3Sub 1 ∉ R.vars) : w ∉ (rename (lowerInitSub 1) R).vars := by
        rcases hw with rfl | rfl | rfl
        · intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) R hm)
          exact h1 ((lowerInitSub_injective 1 (heq.trans ha12_L1.symm)) ▸ hu)
        · intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) R hm)
          exact h0 ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
        · exact hnot_w_L a02V 1 (by decide) _
      have hL2 (R : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ R.vars) (h1 : w3Sub 1 ∉ R.vars) : w ∉ (rename (lowerInitSub 2) R).vars := by
        rcases hw with rfl | rfl | rfl
        · intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 2) R hm)
          exact h1 ((lowerInitSub_injective 2 (heq.trans ha12_L2.symm)) ▸ hu)
        · exact hnot_w_L a01V 2 (by decide) _
        · intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 2) R hm)
          exact h0 ((lowerInitSub_injective 2 (heq.trans (by decide : a02V = lowerInitSub 2 (w3Sub 0)))) ▸ hu)
      exact hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
        (hX a04V (by decide)) (hX a14V (by decide))) (hX a24V (by decide))) (hX a34V (by decide)))
        hnz0) (hL1 nzA1 hnzA1_not0 hnzA1_not1))
        (hL2 A00 (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _)))
        (hnot_w_L w 3 (by rcases hw with rfl | rfl | rfl <;> decide) _))
        (hnot_w_L w 4 (by rcases hw with rfl | rfl | rfl <;> decide) _))
        (hL1 _ (fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _)))
        (hL2 _ (fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _)))
        (hnot_w_L w 4 (by rcases hw with rfl | rfl | rfl <;> decide) _))
        (hnumBstar_not w hw)
    have hGB_ex : ∃ a : InitialData 4 K, (∀ w ∈ ({a12V, a01V, a02V} : Finset (InitialVertex 4)), a w = 0) ∧ eval a G_B ≠ 0 := by
      obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hGB_ne
      refine ⟨update (update (update a₀ a12V 0) a01V 0) a02V 0, fun w hw ↦ ?_, by
        rw [eval_update_of_notMem (hnot_GB a02V (Or.inr (Or.inr rfl))),
          eval_update_of_notMem (hnot_GB a01V (Or.inr (Or.inl rfl))),
          eval_update_of_notMem (hnot_GB a12V (Or.inl rfl))]; exact ha₀⟩
      rcases (by simpa using hw : w = a12V ∨ w = a01V ∨ w = a02V) with rfl | rfl | rfl
      · rw [update_of_ne (by decide : a12V ≠ a02V), update_of_ne (by decide : a12V ≠ a01V), update_self]
      · rw [update_of_ne (by decide : a01V ≠ a02V), update_self]
      · exact update_self _ _ _
    have hP0_0 : P0 = 0 := by
      refine eq_zero_of_eval_upperProf_zero_U1_no01 c.d
        (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)))
        (notMem_vars_evalZeroVar _ _)
        (S₀ := {a12V, a01V, a02V}) (fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | h
          · exact Or.inr (Or.inl rfl)
          · rcases Finset.mem_insert.mp h with rfl | h'
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Finset.mem_singleton.mp h')))
        (fun _ hm ↦ notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)) (vars_evalZeroVar_subset _ _ hm))
        hGB_ex fun a haS0 haG ↦ ?_
      have ha12 : a a12V = 0 := haS0 a12V (by simp)
      have ha01 : a a01V = 0 := haS0 a01V (by simp)
      have ha02 : a a02V = 0 := haS0 a02V (by simp)
      dsimp only [G_B] at haG; simp only [map_mul, eval_X, eval_rename] at haG
      have hnumBs := right_ne_zero_of_mul haG; have h12 := left_ne_zero_of_mul haG
      have hB4 := right_ne_zero_of_mul h12; have h11 := left_ne_zero_of_mul h12
      have hB2_1 := right_ne_zero_of_mul h11; have h10 := left_ne_zero_of_mul h11
      have hB1_1 := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
      have hA4 := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
      have hA3 := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
      have hA00_2 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
      have hnz1 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
      have hnz0 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
      have ha34 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
      have ha24 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
      have ha14 := right_ne_zero_of_mul h2; have ha04 := left_ne_zero_of_mul h2
      -- Vary `t := a02V → 0` in `P(U₁') = 0`!
      let at_ (t : K) : InitialData 4 K := update a a02V t
      let pA0_t := polyInVar a02V a (rename (lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q)))
      have hpA0_t_ne : pA0_t ≠ 0 := by
        have heq : pA0_t = Polynomial.C (MvPolynomial.eval a (evalZeroVar a02V (rename (lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q))))) +
            Polynomial.X * Polynomial.C (MvPolynomial.eval a (pderiv a02V (rename (lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q))))) := by
          refine Polynomial.funext fun t ↦ ?_
          rw [eval_polyInVar, eval_update_linear hdeg_a02_L0]; simp; ring
        rw [heq]; exact nzVar_linear_poly_ne_zero hdeg_a02_L0 hnz0
      let pA2_t := polyInVar a02V a (rename (lowerInitSub 2) (evalZeroVar (w3Sub 1) (topASub Q)))
      have hpA2_t_0 : pA2_t.eval 0 = eval (a ∘ lowerInitSub 2) A00 := by
        dsimp only [A00]
        rw [eval_polyInVar, eval_rename, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar]
        refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
        by_cases h1 : u = w3Sub 1
        · subst h1; rw [update_self, update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), update_self]
        · by_cases h0 : u = w3Sub 0
          · subst h0; rw [update_of_ne h1, Function.comp_apply, show lowerInitSub 2 (w3Sub 0) = a02V by decide, update_self, update_self]
          · rw [update_of_ne h1, Function.comp_apply,
              update_of_ne (fun he ↦ h0 (lowerInitSub_injective 2 (he.trans (by decide : a02V = lowerInitSub 2 (w3Sub 0))))),
              update_of_ne h0, update_of_ne h1]; rfl
      have hpA2_t_ne : pA2_t ≠ 0 := fun h ↦ hA00_2 (by rw [← hpA2_t_0, h, Polynomial.eval_zero])
      have hU1_indep (R : MvPolynomial NonTop4 K) (hRw : w23V ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR1 : w3Sub 1 ∉ R.vars) (t : K) :
          eval (upperProf Q (at_ t) 1) R = eval (upperProf Q a 1) R := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hlt := upperInitMap_weight_lt4 1 u hw
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hw]
          dsimp only [at_]; rw [update_of_ne]; intro heq
          exact hRw ((upperInitMap_inj_on_le2 1 u w23V hw (by decide) (heq.trans (by decide : a02V = upperInitMap 1 w23V))) ▸ hu)
        · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
          have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
          rcases hmem with rfl | rfl | rfl | rfl
          · exact absurd hu hR0
          · exact absurd hu hR1
          · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA]
            have hL3 : at_ t ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 := funext fun x ↦ by
              dsimp only [Function.comp_apply, at_]; rw [update_of_ne]; intro heq
              have h1 : (lowerInitSub 3 x).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
              have h2 : a02V.1 3 = true := by decide
              have := congrArg (fun y : InitialVertex 4 ↦ y.1 3) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
            rw [hL3]
          · rw [show w3Sub 3 = upSlot 1 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA]
            have hL4 : at_ t ∘ lowerInitSub 4 = a ∘ lowerInitSub 4 := funext fun x ↦ by
              dsimp only [Function.comp_apply, at_]; rw [update_of_ne]; intro heq
              have h1 : (lowerInitSub 4 x).1 4 = false := by simp [lowerInitSub, lowerInit_val_self]
              have h2 : a02V.1 4 = true := by decide
              have := congrArg (fun y : InitialVertex 4 ↦ y.1 4) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
            rw [hL4]
      let cN2 : K := -(a a24V * eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) c.d.Bhat))
      let pP_clr : Polynomial K := pA2_t * Polynomial.C (MvPolynomial.eval (upperProf Q a 1) P0) +
        Polynomial.X * Polynomial.C (cN2 * MvPolynomial.eval (upperProf Q a 1) (pderiv (w3Sub 1) P))
      have hpP_0 : pP_clr = 0 := by
        refine poly_eq_zero_of_eval_zero_outside pP_clr (Polynomial.X * pA0_t * pA2_t)
          (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hpA0_t_ne) hpA2_t_ne) fun t ht ↦ ?_
        dsimp only [pA0_t, pA2_t] at ht
        simp only [Polynomial.eval_mul, Polynomial.eval_X, eval_polyInVar, eval_rename] at ht
        have ht_ne := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
        have hA0_t : eval (at_ t ∘ lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
        have hA2_t : eval (at_ t ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) (topASub Q)) ≠ 0 := right_ne_zero_of_mul ht
        have hL134 (m : Fin 5) (hm : m = 1 ∨ m = 3 ∨ m = 4) : at_ t ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun x ↦ by
          dsimp only [Function.comp_apply, at_]; rw [update_of_ne]; intro heq
          have h1 : (lowerInitSub m x).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
          have h2 : a02V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
          have := congrArg (fun y : InitialVertex 4 ↦ y.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
        have hB2_t : eval (at_ t ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) c.d.Bhat) = eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) c.d.Bhat) := by
          rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 2) _ hm)
          exact c.d.hnot0 (vars_evalZeroVar_subset _ _ ((lowerInitSub_injective 2 (heq.trans (by decide : a02V = lowerInitSub 2 (w3Sub 0)))) ▸ hu))
        have hvan := hA_y01_U1_van (at_ t)
          (by dsimp only [at_]; rw [update_of_ne (by decide : a12V ≠ a02V), ha12])
          (by dsimp only [at_]; rw [update_of_ne (by decide : a01V ≠ a02V), ha01])
          (by dsimp only [at_]; rw [update_of_ne (by decide : a04V ≠ a02V)]; exact ha04)
          (by dsimp only [at_]; rw [update_of_ne (by decide : a14V ≠ a02V)]; exact ha14)
          (by dsimp only [at_]; rw [update_of_ne (by decide : a24V ≠ a02V)]; exact ha24)
          (by dsimp only [at_]; rw [update_of_ne (by decide : a34V ≠ a02V)]; exact ha34)
          (by dsimp only [at_]; rw [update_self]; exact ht_ne)
          hA0_t (by rw [hL134 1 (Or.inl rfl)]; exact hnz1) hA2_t
          (by rw [hL134 3 (Or.inr (Or.inl rfl))]; exact hA3) (by rw [hL134 4 (Or.inr (Or.inr rfl))]; exact hA4)
          (by rw [hL134 1 (Or.inl rfl)]; exact hB1_1) (by rw [hB2_t]; exact hB2_1)
          (by rw [hL134 4 (Or.inr (Or.inr rfl))]; exact hB4)
          (by rw [eval_update_of_notMem (hnumBstar_not a02V (Or.inr (Or.inr rfl)))]; exact hnumBs)
        rw [hAy0_fac, map_mul, eval_X] at hvan
        have hlt1 := upperInitMap_weight_lt4 1 w23V (by decide)
        rw [upperProf_of_lt _ _ _ _ hlt1, ← upperInitMap_val_of_le2 1 w23V (by decide),
          show upperInitMap 1 w23V = a02V by decide] at hvan
        have hPt0 : eval (upperProf Q (at_ t) 1) P = 0 :=
          (mul_eq_zero.mp hvan).resolve_left (by dsimp only [at_]; rw [update_self]; exact ht_ne)
        have hP_deg : ∀ u, P.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le _ u _).trans ((degreeOf_evalZeroVar_le _ u _).trans (hA_deg u))
        have hy1 : upperProf Q (at_ t) 1 (w3Sub 1) = lowerZ Q id (at_ t) 2 := by
          rw [show w3Sub 1 = upSlot 1 2 by decide]; exact upperProf_upSlot Q _ (by decide)
        rw [eq_X_mul_pderiv_add_evalZeroVar (hP_deg (w3Sub 1)), map_add, map_mul, eval_X, hy1] at hPt0
        have hz2_t : lowerZ Q id (at_ t) 2 = t * cN2 / eval (at_ t ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) (topASub Q)) := by
          have hL2_y1 (R : MvPolynomial NonTop4 K) : eval (at_ t ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) R) = eval (at_ t ∘ lowerInitSub 2) R := by
            rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f R) (funext fun u ↦ ?_)
            by_cases hu : u = w3Sub 1
            · subst hu; rw [update_self, Function.comp_apply, ha12_L2]; dsimp only [at_]; rw [update_of_ne (by decide : a12V ≠ a02V), ha12]
            · rw [update_of_ne hu]
          rw [lowerZ_id_eq hMA, c.d.hBeq, map_mul, map_mul, eval_X, eval_X, Function.comp_apply, Function.comp_apply,
            show lowerInitSub 2 (w3Sub 0) = a02V by decide, show lowerInitSub 2 (w3Sub 3) = a24V by decide,
            ← hL2_y1 c.d.Bhat, ← hL2_y1 (topASub Q), hB2_t]
          dsimp only [at_, cN2]; rw [update_self, update_of_ne (by decide : a24V ≠ a02V)]; ring
        rw [hz2_t,
          hU1_indep P0 (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)) (vars_evalZeroVar_subset _ _ hm))
            (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm))) (notMem_vars_evalZeroVar _ _) t,
          hU1_indep (pderiv (w3Sub 1) P) (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)) (vars_pderiv_sub _ _ hm))
            (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hm)))
            (notMem_vars_pderiv_of_degreeOf_le_one (hP_deg _)) t] at hPt0
        dsimp only [pP_clr, pA2_t]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          eval_polyInVar, eval_rename]
        change eval (at_ t ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) (topASub Q)) * _ + _ = 0
        have hmul := congrArg (fun x ↦ eval (at_ t ∘ lowerInitSub 2) (evalZeroVar (w3Sub 1) (topASub Q)) * x) hPt0
        rw [mul_zero] at hmul; field_simp [hA2_t] at hmul; linear_combination hmul
      have h0 := congrArg (Polynomial.eval 0) hpP_0
      simp only [pP_clr, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        zero_mul, add_zero, Polynomial.eval_zero, hpA2_t_0] at h0
      exact (mul_eq_zero.mp h0).resolve_left hA00_2
    exact hA00 (by rw [hA00_fac, hP0_0, mul_zero])


set_option maxHeartbeats 1600000 in
/-- **Step 4.1 (`(4.6')`, peeled in `(y₁, y₂)`):**
Under `Case4CNormData Q`, there exists a nonzero polynomial guard `Gu` (independent of `u5V`)
such that for EVERY `a` with `a u5V = 0` and `eval a Gu ≠ 0`, and EVERY `z₂ z₃ : K`:
`eval (update (update (update (a ∘ upperInitMap 0) (w3Sub 0) (-eval (a ∘ lowerInitSub 1) (evalZeroVar w12Sub c.d.Bhat) / eval (a ∘ lowerInitSub 1) c.A11)) (w3Sub 1) z₂) (w3Sub 2) z₃) (evalZeroVar (w3Sub 3) (topASub Q)) = 0`! -/
theorem step_4_1_A_y3_U0_peeled [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4CNormData Q) :
    ∃ Gu : MvPolynomial (InitialVertex 4) K,
      Gu ≠ 0 ∧ u5V ∉ Gu.vars ∧
      ∀ (a : InitialData 4 K), a u5V = 0 → eval a Gu ≠ 0 →
        eval (a ∘ lowerInitSub 1) c.A11 ≠ 0 ∧
        ∀ (z₂ z₃ : K),
          eval (update (update (update (a ∘ upperInitMap 0)
            (w3Sub 0) (-eval (a ∘ lowerInitSub 1) (evalZeroVar w12Sub c.d.Bhat) / eval (a ∘ lowerInitSub 1) c.A11))
            (w3Sub 1) z₂) (w3Sub 2) z₃) (evalZeroVar (w3Sub 3) (topASub Q)) = 0 := by
  classical
  have hMA := c.d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  let w23V : NonTop4 := w2Sub 2 3 (by decide)
  let B0 := evalZeroVar w12Sub c.d.Bhat
  have hB0_ne : B0 ≠ 0 := c.hB12_ne
  have hB0_deg : ∀ u : NonTop4, B0.degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalZeroVar_le w12Sub u _).trans (c.d.hBhat_deg u)
  have hB0_not : w12Sub ∉ B0.vars ∧ w3Sub 0 ∉ B0.vars ∧ w3Sub 3 ∉ B0.vars :=
    ⟨notMem_vars_evalZeroVar w12Sub _, fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ hm),
      fun hm ↦ c.d.hnot3 (vars_evalZeroVar_subset _ _ hm)⟩
  have hren_ne (m : Fin 5) (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub m) P ≠ 0 :=
    fun h ↦ hP (rename_injective _ (lowerInitSub_injective m) (h.trans (map_zero _).symm))
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 c.d.hyp).1
  have hu5_L0 : lowerInitSub 0 w12Sub = u5V := by decide
  have hu5_L1 : lowerInitSub 1 w12Sub = u5V := by decide
  have hu5_L4 : lowerInitSub 4 w23V = u5V := by decide
  have ha04_L4 : lowerInitSub 4 (w3Sub 0) = a04V := by decide
  -- **Step 1:** Establish the `u5V = 0` cancelled `(4.1')` identity:
  -- For any `b` with `b u5V = 0`, `b a01V ≠ 0`, `b a04V ≠ 0`, `b a14V ≠ 0`, `b a34V ≠ 0`,
  -- `A11(L₀') ≠ 0`, `A11(L₁') ≠ 0`, `A(L₂') ≠ 0`, `A(L₃') ≠ 0`, `A|_{w23=0}(L₄') ≠ 0`, `nzVar u5V (Bhat(L₄')) ≠ 0`:
  -- `A(U₀') * B0(L₀') * Bhat(U₁') * A11(L₁') = A(U₁') * B0(L₁') * Bhat(U₀') * A11(L₀')`!
  have hL4_B_deg : (rename (lowerInitSub 4) c.d.Bhat).degreeOf u5V ≤ 1 := by
    rw [← hu5_L4, degreeOf_rename_of_injective (lowerInitSub_injective 4)]; exact c.d.hBhat_deg _
  have h41_at_u0 : ∀ b : InitialData 4 K, b u5V = 0 →
      b a01V ≠ 0 → b a04V ≠ 0 → b a14V ≠ 0 → b a34V ≠ 0 →
      eval (b ∘ lowerInitSub 0) c.A11 ≠ 0 → eval (b ∘ lowerInitSub 1) c.A11 ≠ 0 →
      eval (b ∘ lowerInitSub 2) (topASub Q) ≠ 0 → eval (b ∘ lowerInitSub 3) (topASub Q) ≠ 0 →
      eval (b ∘ lowerInitSub 4) (evalZeroVar w23V (topASub Q)) ≠ 0 →
      eval b (nzVar u5V (rename (lowerInitSub 4) c.d.Bhat)) ≠ 0 →
      eval (upperProf Q b 0) (topASub Q) * eval (b ∘ lowerInitSub 0) B0 *
        eval (upperProf Q b 1) c.d.Bhat * eval (b ∘ lowerInitSub 1) c.A11 =
      eval (upperProf Q b 1) (topASub Q) * eval (b ∘ lowerInitSub 1) B0 *
        eval (upperProf Q b 0) c.d.Bhat * eval (b ∘ lowerInitSub 0) c.A11 := by
    intro b hbu5 ha01 ha04 ha14 ha34 hA11_0 hA11_1 hA2 hA3 hA4_23 hnzB4
    -- Vary `t := u5V → 0` in `cross_U0_U1_4_1`!
    let bt (t : K) : InitialData 4 K := update b u5V t
    have hbt_self : update b u5V 0 = b := by rw [← hbu5, update_eq_self]
    have hbt_L23 (m : Fin 5) (hm : m = 2 ∨ m = 3) (t : K) : bt t ∘ lowerInitSub m = b ∘ lowerInitSub m := funext fun u ↦ by
      dsimp only [Function.comp_apply, bt]; rw [update_of_ne]; intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : u5V.1 m = true := by rcases hm with rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
    have hbt_U01_not03 (r : Fin 5) (hr : r = 0 ∨ r = 1) (P : MvPolynomial NonTop4 K)
        (h0 : w3Sub 0 ∉ P.vars) (h3 : w3Sub 3 ∉ P.vars) (t : K) :
        eval (upperProf Q (bt t) r) P = eval (upperProf Q b r) P := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 r u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 r u hw]
        dsimp only [bt]; rw [update_of_ne]; intro heq
        have h1 := upperInitMap_012_bit_self r u hw
        have h2 : u5V.1 r = false := by rcases hr with rfl | rfl <;> decide
        rw [heq, h2] at h1; exact Bool.false_ne_true h1
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu h0
        · rcases hr with rfl | rfl
          · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hbt_L23 2 (Or.inl rfl) t]
          · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hbt_L23 2 (Or.inl rfl) t]
        · rcases hr with rfl | rfl
          · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hbt_L23 3 (Or.inr rfl) t]
          · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hbt_L23 3 (Or.inr rfl) t]
        · exact absurd hu h3
    let pA0 := polyInVar u5V b (rename (lowerInitSub 0) (topASub Q))
    let pA1 := polyInVar u5V b (rename (lowerInitSub 1) (topASub Q))
    let pA4 := polyInVar u5V b (rename (lowerInitSub 4) (topASub Q))
    let pB0 := polyInVar u5V b (rename (lowerInitSub 0) c.d.Bhat)
    let pB1 := polyInVar u5V b (rename (lowerInitSub 1) c.d.Bhat)
    let pB4 := polyInVar u5V b (rename (lowerInitSub 4) c.d.Bhat)
    have hL01_w12 (m : Fin 5) (hm : m = 0 ∨ m = 1) (P : MvPolynomial NonTop4 K) :
        eval (b ∘ lowerInitSub m) (evalZeroVar w12Sub P) = eval (b ∘ lowerInitSub m) P := by
      rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
      by_cases hu : u = w12Sub
      · subst hu; rw [update_self, Function.comp_apply]; rcases hm with rfl | rfl <;> [rw [hu5_L0, hbu5]; rw [hu5_L1, hbu5]]
      · rw [update_of_ne hu]
    have hpA0_0 : pA0.eval 0 = b a01V * b a04V * eval (b ∘ lowerInitSub 0) c.A11 := by
      rw [eval_polyInVar, hbt_self, eval_rename, ← hL01_w12 0 (Or.inl rfl), c.hA_w12, map_mul, map_mul,
        eval_X, eval_X, Function.comp_apply, Function.comp_apply,
        show lowerInitSub 0 (w3Sub 0) = a01V by decide, show lowerInitSub 0 (w3Sub 3) = a04V by decide]
    have hpA1_0 : pA1.eval 0 = b a01V * b a14V * eval (b ∘ lowerInitSub 1) c.A11 := by
      rw [eval_polyInVar, hbt_self, eval_rename, ← hL01_w12 1 (Or.inr rfl), c.hA_w12, map_mul, map_mul,
        eval_X, eval_X, Function.comp_apply, Function.comp_apply,
        show lowerInitSub 1 (w3Sub 0) = a01V by decide, show lowerInitSub 1 (w3Sub 3) = a14V by decide]
    have hpA4_0 : pA4.eval 0 = eval (b ∘ lowerInitSub 4) (evalZeroVar w23V (topASub Q)) := by
      rw [eval_polyInVar, hbt_self, eval_rename, eval_evalZeroVar]
      refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
      by_cases hu : u = w23V
      · subst hu; rw [update_self, Function.comp_apply, hu5_L4, hbu5]
      · rw [update_of_ne hu]
    have hpA0_ne : pA0 ≠ 0 := fun h ↦ mul_ne_zero (mul_ne_zero ha01 ha04) hA11_0 (by rw [← hpA0_0, h, Polynomial.eval_zero])
    have hpA1_ne : pA1 ≠ 0 := fun h ↦ mul_ne_zero (mul_ne_zero ha01 ha14) hA11_1 (by rw [← hpA1_0, h, Polynomial.eval_zero])
    have hpA4_ne : pA4 ≠ 0 := fun h ↦ hA4_23 (by rw [← hpA4_0, h, Polynomial.eval_zero])
    have hpB4_ne : pB4 ≠ 0 := by
      have heq : pB4 = Polynomial.C (MvPolynomial.eval b (evalZeroVar u5V (rename (lowerInitSub 4) c.d.Bhat))) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval b (pderiv u5V (rename (lowerInitSub 4) c.d.Bhat))) := by
        refine Polynomial.funext fun t ↦ ?_; rw [eval_polyInVar, eval_update_linear hL4_B_deg]; simp; ring
      rw [heq]; exact nzVar_linear_poly_ne_zero hL4_B_deg hnzB4
    -- Expand `topASub Q` in `(w3Sub 0, w3Sub 3)` for cleared `pAU0` (denom `pA1 * pA4`) and `pAU1` (denom `pA0 * pA4`)!
    let A00 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q))
    let A10 := pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q))
    let A01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) (topASub Q))
    let A11' := pderiv (w3Sub 0) (pderiv (w3Sub 3) (topASub Q))
    have hA_dec : topASub Q = A00 + X (w3Sub 0) * A10 + X (w3Sub 3) * A01 + X (w3Sub 0) * X (w3Sub 3) * A11' := by
      have h3 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg (w3Sub 3))
      have h0e := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 0) _).trans (hA_deg _))
      have h0p := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 0) _).trans (hA_deg _))
      dsimp only [A00, A10, A01, A11']; linear_combination h3 + h0e + X (w3Sub 3) * h0p
    let pN0 : Polynomial K := Polynomial.C (-(b a01V * b a04V)) * pB0
    let pN1 : Polynomial K := Polynomial.C (-(b a01V * b a14V)) * pB1
    let pN4 : Polynomial K := Polynomial.C (-(b a04V * b a34V)) * pB4
    let pAU0 : Polynomial K := pA1 * pA4 * Polynomial.C (MvPolynomial.eval (upperProf Q b 0) A00) +
      pN1 * pA4 * Polynomial.C (MvPolynomial.eval (upperProf Q b 0) A10) +
      pA1 * pN4 * Polynomial.C (MvPolynomial.eval (upperProf Q b 0) A01) +
      pN1 * pN4 * Polynomial.C (MvPolynomial.eval (upperProf Q b 0) A11')
    let pAU1 : Polynomial K := pA0 * pA4 * Polynomial.C (MvPolynomial.eval (upperProf Q b 1) A00) +
      pN0 * pA4 * Polynomial.C (MvPolynomial.eval (upperProf Q b 1) A10) +
      pA0 * pN4 * Polynomial.C (MvPolynomial.eval (upperProf Q b 1) A01) +
      pN0 * pN4 * Polynomial.C (MvPolynomial.eval (upperProf Q b 1) A11')
    let pDiff : Polynomial K :=
      Polynomial.C (b a04V) * pAU0 * pB0 * Polynomial.C (MvPolynomial.eval (upperProf Q b 1) c.d.Bhat) -
      Polynomial.C (b a14V) * pAU1 * pB1 * Polynomial.C (MvPolynomial.eval (upperProf Q b 0) c.d.Bhat)
    have hpDiff_0 : pDiff = 0 := by
      refine poly_eq_zero_of_eval_zero_outside pDiff (pA0 * pA1 * pA4 * pB4)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hpA0_ne hpA1_ne) hpA4_ne) hpB4_ne) fun t ht ↦ ?_
      dsimp only [pA0, pA1, pA4, pB4] at ht
      simp only [Polynomial.eval_mul, eval_polyInVar, eval_rename] at ht
      have hB4_t : eval (bt t ∘ lowerInitSub 4) c.d.Bhat ≠ 0 := right_ne_zero_of_mul ht
      have hA4_t : eval (bt t ∘ lowerInitSub 4) (topASub Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
      have hA1_t : eval (bt t ∘ lowerInitSub 1) (topASub Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht))
      have hA0_t : eval (bt t ∘ lowerInitSub 0) (topASub Q) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht))
      have hA_all : ∀ m : Fin 5, eval (bt t ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
        · exact hA0_t
        · exact hA1_t
        · rw [hbt_L23 2 (Or.inl rfl) t]; exact hA2
        · rw [hbt_L23 3 (Or.inr rfl) t]; exact hA3
        · exact hA4_t
      have hz4_ne : lowerZ Q id (bt t) 4 ≠ 0 := by
        rw [(lowerZ_eq_4_0 c.d (bt t)).2.2.2.2]; dsimp only [bt]
        rw [update_of_ne (by decide : a04V ≠ u5V), update_of_ne (by decide : a34V ≠ u5V)]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha04 ha34) hB4_t)) hA4_t
      have hcr := cross_U0_U1_4_1 c.d (bt t) hA_all (by dsimp only [bt]; rw [update_of_ne (by decide : a01V ≠ u5V)]; exact ha01) hz4_ne
      have hAU0_ev : eval (bt t ∘ lowerInitSub 1) (topASub Q) * eval (bt t ∘ lowerInitSub 4) (topASub Q) *
          eval (upperProf Q (bt t) 0) (topASub Q) = pAU0.eval t := by
        have hy0 : upperProf Q (bt t) 0 (w3Sub 0) = lowerZ Q id (bt t) 1 := by
          rw [show w3Sub 0 = upSlot 0 1 by decide]; exact upperProf_upSlot Q _ (by decide)
        have hy3 : upperProf Q (bt t) 0 (w3Sub 3) = lowerZ Q id (bt t) 4 := by
          rw [show w3Sub 3 = upSlot 0 4 by decide]; exact upperProf_upSlot Q _ (by decide)
        conv_lhs => arg 2; rw [hA_dec]
        rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X, hy0, hy3,
          (lowerZ_eq_4_0 c.d (bt t)).2.1, (lowerZ_eq_4_0 c.d (bt t)).2.2.2.2,
          hbt_U01_not03 0 (Or.inl rfl) A00 (notMem_vars_evalZeroVar _ _) (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) _ (vars_evalZeroVar_subset _ _ hm)) t,
          hbt_U01_not03 0 (Or.inl rfl) A10 (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)))
            (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) _ (vars_pderiv_sub _ _ hm)) t,
          hbt_U01_not03 0 (Or.inl rfl) A01 (notMem_vars_evalZeroVar _ _)
            (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg _) (vars_evalZeroVar_subset _ _ hm)) t,
          hbt_U01_not03 0 (Or.inl rfl) A11' (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA_deg _)))
            (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg _) (vars_pderiv_sub _ _ hm)) t]
        dsimp only [pAU0, pN1, pN4, pA1, pA4, pB1, pB4]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_polyInVar, eval_rename]
        dsimp only [bt] at hA1_t hA4_t ⊢
        rw [update_of_ne (by decide : a01V ≠ u5V), update_of_ne (by decide : a14V ≠ u5V),
          update_of_ne (by decide : a04V ≠ u5V), update_of_ne (by decide : a34V ≠ u5V)]
        field_simp [hA1_t, hA4_t]; try ring
      have hAU1_ev : eval (bt t ∘ lowerInitSub 0) (topASub Q) * eval (bt t ∘ lowerInitSub 4) (topASub Q) *
          eval (upperProf Q (bt t) 1) (topASub Q) = pAU1.eval t := by
        have hy0 : upperProf Q (bt t) 1 (w3Sub 0) = lowerZ Q id (bt t) 0 := by
          rw [show w3Sub 0 = upSlot 1 0 by decide]; exact upperProf_upSlot Q _ (by decide)
        have hy3 : upperProf Q (bt t) 1 (w3Sub 3) = lowerZ Q id (bt t) 4 := by
          rw [show w3Sub 3 = upSlot 1 4 by decide]; exact upperProf_upSlot Q _ (by decide)
        conv_lhs => arg 2; rw [hA_dec]
        rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X, hy0, hy3,
          (lowerZ_eq_4_0 c.d (bt t)).1, (lowerZ_eq_4_0 c.d (bt t)).2.2.2.2,
          hbt_U01_not03 1 (Or.inr rfl) A00 (notMem_vars_evalZeroVar _ _) (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) _ (vars_evalZeroVar_subset _ _ hm)) t,
          hbt_U01_not03 1 (Or.inr rfl) A10 (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)))
            (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) _ (vars_pderiv_sub _ _ hm)) t,
          hbt_U01_not03 1 (Or.inr rfl) A01 (notMem_vars_evalZeroVar _ _)
            (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg _) (vars_evalZeroVar_subset _ _ hm)) t,
          hbt_U01_not03 1 (Or.inr rfl) A11' (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA_deg _)))
            (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg _) (vars_pderiv_sub _ _ hm)) t]
        dsimp only [pAU1, pN0, pN4, pA0, pA4, pB0, pB4]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_polyInVar, eval_rename]
        dsimp only [bt] at hA0_t hA4_t ⊢
        rw [update_of_ne (by decide : a01V ≠ u5V), update_of_ne (by decide : a04V ≠ u5V),
          update_of_ne (by decide : a34V ≠ u5V)]
        field_simp [hA0_t, hA4_t]; try ring
      simp only [pDiff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← hAU0_ev, ← hAU1_ev, ← hbt_U01_not03 0 (Or.inl rfl) c.d.Bhat c.d.hnot0 c.d.hnot3 t,
        ← hbt_U01_not03 1 (Or.inr rfl) c.d.Bhat c.d.hnot0 c.d.hnot3 t]
      dsimp only [pB0, pB1]; simp only [eval_polyInVar, eval_rename]
      dsimp only [bt] at hcr ⊢
      rw [update_of_ne (by decide : a04V ≠ u5V), update_of_ne (by decide : a14V ≠ u5V)] at hcr
      linear_combination eval (update b u5V t ∘ lowerInitSub 4) (topASub Q) * hcr
    -- Evaluate `pDiff = 0` at `t = 0`!
    have h0 := congrArg (Polynomial.eval 0) hpDiff_0
    have hAU0_0 : pAU0.eval 0 = pA1.eval 0 * pA4.eval 0 * eval (upperProf Q b 0) (topASub Q) := by
      have hA1_0 : eval (b ∘ lowerInitSub 1) (topASub Q) ≠ 0 := by
        rw [eval_polyInVar, hbt_self, eval_rename] at hpA1_0; rw [hpA1_0]; exact mul_ne_zero (mul_ne_zero ha01 ha14) hA11_1
      have hA4_0 : eval (b ∘ lowerInitSub 4) (topASub Q) ≠ 0 := by
        rw [← hpA4_0, eval_polyInVar, hbt_self, eval_rename] at hA4_23; exact hA4_23
      have hy0 : upperProf Q b 0 (w3Sub 0) = lowerZ Q id b 1 := by
        rw [show w3Sub 0 = upSlot 0 1 by decide]; exact upperProf_upSlot Q _ (by decide)
      have hy3 : upperProf Q b 0 (w3Sub 3) = lowerZ Q id b 4 := by
        rw [show w3Sub 3 = upSlot 0 4 by decide]; exact upperProf_upSlot Q _ (by decide)
      conv_rhs => arg 2; rw [hA_dec]
      rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X, hy0, hy3,
        (lowerZ_eq_4_0 c.d b).2.1, (lowerZ_eq_4_0 c.d b).2.2.2.2]
      dsimp only [pAU0, pN1, pN4, pA1, pA4, pB1, pB4]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_polyInVar, hbt_self, eval_rename]
      field_simp [hA1_0, hA4_0]; try ring
    have hAU1_0 : pAU1.eval 0 = pA0.eval 0 * pA4.eval 0 * eval (upperProf Q b 1) (topASub Q) := by
      have hA0_0 : eval (b ∘ lowerInitSub 0) (topASub Q) ≠ 0 := by
        rw [eval_polyInVar, hbt_self, eval_rename] at hpA0_0; rw [hpA0_0]; exact mul_ne_zero (mul_ne_zero ha01 ha04) hA11_0
      have hA4_0 : eval (b ∘ lowerInitSub 4) (topASub Q) ≠ 0 := by
        rw [← hpA4_0, eval_polyInVar, hbt_self, eval_rename] at hA4_23; exact hA4_23
      have hy0 : upperProf Q b 1 (w3Sub 0) = lowerZ Q id b 0 := by
        rw [show w3Sub 0 = upSlot 1 0 by decide]; exact upperProf_upSlot Q _ (by decide)
      have hy3 : upperProf Q b 1 (w3Sub 3) = lowerZ Q id b 4 := by
        rw [show w3Sub 3 = upSlot 1 4 by decide]; exact upperProf_upSlot Q _ (by decide)
      conv_rhs => arg 2; rw [hA_dec]
      rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X, hy0, hy3,
        (lowerZ_eq_4_0 c.d b).1, (lowerZ_eq_4_0 c.d b).2.2.2.2]
      dsimp only [pAU1, pN0, pN4, pA0, pA4, pB0, pB4]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_polyInVar, hbt_self, eval_rename]
      field_simp [hA0_0, hA4_0]; try ring
    simp only [pDiff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero, hAU0_0, hAU1_0] at h0
    have hpB0_0 : pB0.eval 0 = eval (b ∘ lowerInitSub 0) B0 := by
      rw [eval_polyInVar, hbt_self, eval_rename, hL01_w12 0 (Or.inl rfl)]
    have hpB1_0 : pB1.eval 0 = eval (b ∘ lowerInitSub 1) B0 := by
      rw [eval_polyInVar, hbt_self, eval_rename, hL01_w12 1 (Or.inr rfl)]
    rw [hpA0_0, hpA1_0, hpA4_0, hpB0_0, hpB1_0] at h0
    have hfac : (b a01V * b a04V * b a14V * eval (b ∘ lowerInitSub 4) (evalZeroVar w23V (topASub Q))) *
        (eval (upperProf Q b 0) (topASub Q) * eval (b ∘ lowerInitSub 0) B0 *
          eval (upperProf Q b 1) c.d.Bhat * eval (b ∘ lowerInitSub 1) c.A11 -
         eval (upperProf Q b 1) (topASub Q) * eval (b ∘ lowerInitSub 1) B0 *
          eval (upperProf Q b 0) c.d.Bhat * eval (b ∘ lowerInitSub 0) c.A11) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ha01 ha04) ha14) hA4_23))
  -- **Step 2:** Send `ε := a04V → 0` in `h41_at_u0` to get `eval (upperProf Q a 0) (evalZeroVar (w3Sub 3) (topASub Q)) = 0`!
  -- Notice `eval (b ∘ lowerInitSub 4) (evalZeroVar w23V (topASub Q))` at `a04V = 0` is nonzero if `w23V ∤ Bhat` (Subcase (iii)!)
  -- and if `w23V ∣ Bhat`, `z₄ = 0` already for all `ε` and `nzVar a04V (A|_{w23=0}(L₄')) ≠ 0`!
  let A4_23 := rename (lowerInitSub 4) (evalZeroVar w23V (topASub Q))
  have hA4_23_deg : A4_23.degreeOf a04V ≤ 1 := by
    rw [← ha04_L4, degreeOf_rename_of_injective (lowerInitSub_injective 4)]
    exact (degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)
  have hnzB4_deg : (nzVar u5V (rename (lowerInitSub 4) c.d.Bhat)).degreeOf a04V ≤ 1 := by
    have hd : (rename (lowerInitSub 4) c.d.Bhat).degreeOf a04V ≤ 1 := by
      rw [← ha04_L4, degreeOf_rename_of_injective (lowerInitSub_injective 4)]; exact c.d.hBhat_deg _
    unfold nzVar; split_ifs
    · exact (degreeOf_evalZeroVar_le _ _ _).trans hd
    · exact (degreeOf_pderiv_le _ _ _).trans hd
  -- Pick the `a04V`-free guard for `L₄'`:
  -- If `evalZeroVar w23V Bhat ≠ 0`, `evalZeroVar a04V A4_23 ≠ 0` (by `case4C_A_w23_y0_ne_zero`!);
  -- If `evalZeroVar w23V Bhat = 0`, `nzVar a04V A4_23 ≠ 0` (and `z₄ = 0` identically for all `ε`!).
  let G4_guard : MvPolynomial (InitialVertex 4) K :=
    if evalZeroVar w23V c.d.Bhat = 0 then nzVar a04V A4_23 else evalZeroVar a04V A4_23
  have hG4_ne : G4_guard ≠ 0 := by
    dsimp only [G4_guard]; split_ifs with hB23
    · exact nzVar_ne_zero (hren_ne 4 _ c.hA_w23_ne) hA4_23_deg
    · have heq : evalZeroVar a04V A4_23 = rename (lowerInitSub 4) (evalZeroVar (w3Sub 0) (evalZeroVar w23V (topASub Q))) := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_)
        rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar]
        have harg : update a a04V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 0) 0 := funext fun u ↦ by
          dsimp only [Function.comp_apply]; by_cases hu : u = w3Sub 0
          · subst hu; rw [ha04_L4, update_self, update_self]
          · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans ha04_L4.symm))), update_of_ne hu]; rfl
        rw [harg, sub_self]
      rw [heq]; exact hren_ne 4 _ (case4C_A_w23_y0_ne_zero c hB23)
  have hG4_not : u5V ∉ G4_guard.vars ∧ a04V ∉ G4_guard.vars := by
    have hnot_u5_A4 : u5V ∉ A4_23.vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) _ hm)
      exact notMem_vars_evalZeroVar w23V _ ((lowerInitSub_injective 4 (heq.trans hu5_L4.symm)) ▸ hu)
    dsimp only [G4_guard]; split_ifs
    · exact ⟨fun hm ↦ hnot_u5_A4 (nzVar_vars_subset _ _ hm), nzVar_notMem_vars hA4_23_deg⟩
    · exact ⟨fun hm ↦ hnot_u5_A4 (vars_evalZeroVar_subset _ _ hm), notMem_vars_evalZeroVar _ _⟩
  have hnumB0_ne : evalZeroVar a04V (evalZeroVar u5V (numU01 (Q := Q) 1 B0)) ≠ 0 := by
    have hS0 : ∀ w ∈ ({a04V, u5V} : Finset (InitialVertex 4)), w = a04V ∨ w = a14V ∨ w = u5V := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inr (Finset.mem_singleton.mp h))
    obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 c.d (Or.inr rfl) hB0_ne hB0_deg hB0_not.1 hB0_not.2.1 hB0_not.2.2 hS0
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have h1 : update a₀ a04V 0 = a₀ := by rw [← ha₀ a04V (by simp), update_eq_self]
    have h2 : update a₀ u5V 0 = a₀ := by rw [← ha₀ u5V (by simp), update_eq_self]
    rw [map_zero, eval_evalZeroVar, h1, eval_evalZeroVar, h2] at this; exact hne this
  -- Master guard `G_u0` (independent of `u5V` and `a04V`!):
  let G_u0 : MvPolynomial (InitialVertex 4) K :=
    X a01V * X a14V * X a34V *
    rename (lowerInitSub 0) c.A11 * rename (lowerInitSub 1) c.A11 *
    rename (lowerInitSub 0) B0 *
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    G4_guard * nzVar a04V (nzVar u5V (rename (lowerInitSub 4) c.d.Bhat)) *
    evalZeroVar a04V (evalZeroVar u5V (numU01 (Q := Q) 1 B0))
  have hGu0_ne : G_u0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (X_ne_zero a01V) (X_ne_zero a14V)) (X_ne_zero a34V))
      (hren_ne 0 _ c.hA11_ne)) (hren_ne 1 _ c.hA11_ne))
      (hren_ne 0 _ hB0_ne))
      (hren_ne 2 _ hA_ne)) (hren_ne 3 _ hA_ne))
      hG4_ne) (nzVar_ne_zero (nzVar_ne_zero (hren_ne 4 _ c.d.hBhat_ne) hL4_B_deg) hnzB4_deg)) hnumB0_ne
  have hGu0_not : u5V ∉ G_u0.vars ∧ a04V ∉ G_u0.vars := by
    have hmul (w : InitialVertex 4) : ∀ {P1 P2 : MvPolynomial (InitialVertex 4) K}, w ∉ P1.vars → w ∉ P2.vars → w ∉ (P1 * P2).vars :=
      fun h1 h2 hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
    have hL01_u5 (m : Fin 5) (hm : m = 0 ∨ m = 1) (P : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ P.vars) :
        u5V ∉ (rename (lowerInitSub m) P).vars := fun hmem ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hmem)
      rcases hm with rfl | rfl
      · exact h12 ((lowerInitSub_injective 0 (heq.trans hu5_L0.symm)) ▸ hu)
      · exact h12 ((lowerInitSub_injective 1 (heq.trans hu5_L1.symm)) ▸ hu)
    have hL23_w (w : InitialVertex 4) (m : Fin 5) (hbit : w.1 m = true) (P : MvPolynomial NonTop4 K) :
        w ∉ (rename (lowerInitSub m) P).vars := fun hmem ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hmem)
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, hbit] at this; exact Bool.false_ne_true this
    have hL0_a04 (P : MvPolynomial NonTop4 K) (h3 : w3Sub 3 ∉ P.vars) : a04V ∉ (rename (lowerInitSub 0) P).vars := fun hmem ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) P hmem)
      exact h3 ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
    refine ⟨?_, ?_⟩
    · exact hmul u5V (hmul u5V (hmul u5V (hmul u5V (hmul u5V (hmul u5V (hmul u5V (hmul u5V (hmul u5V (hmul u5V
        (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide)
        (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide))
        (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide))
        (hL01_u5 0 (Or.inl rfl) c.A11 c.hA11_not12))
        (hL01_u5 1 (Or.inr rfl) c.A11 c.hA11_not12))
        (hL01_u5 0 (Or.inl rfl) B0 hB0_not.1))
        (hL23_w u5V 2 (by decide) _)) (hL23_w u5V 3 (by decide) _))
        hG4_not.1) (fun hm ↦ nzVar_notMem_vars hL4_B_deg (nzVar_vars_subset _ _ hm)))
        (fun hm ↦ notMem_vars_evalZeroVar u5V _ (vars_evalZeroVar_subset _ _ hm))
    · exact hmul a04V (hmul a04V (hmul a04V (hmul a04V (hmul a04V (hmul a04V (hmul a04V (hmul a04V (hmul a04V (hmul a04V
        (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide)
        (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide))
        (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide))
        (hL0_a04 c.A11 c.hA11_not3))
        (hL23_w a04V 1 (by decide) _))
        (hL0_a04 B0 hB0_not.2.2))
        (hL23_w a04V 2 (by decide) _)) (hL23_w a04V 3 (by decide) _))
        hG4_not.2) (nzVar_notMem_vars hnzB4_deg)) (notMem_vars_evalZeroVar _ _)
  -- Prove `(4.6')`: on `{a u5V = 0}` with `eval a G_u0 ≠ 0`, `eval (upperProf Q a 0) (evalZeroVar (w3Sub 3) (topASub Q)) = 0`!
  have h46'_van (a : InitialData 4 K) (hau5 : a u5V = 0) (haG : eval a G_u0 ≠ 0) :
      eval (upperProf Q a 0) (evalZeroVar (w3Sub 3) (topASub Q)) = 0 := by
    -- Replace `a` by `a₀ := update a a04V 0` (note `eval (upperProf Q a 0) (evalZeroVar (w3Sub 3) A)` is INDEPENDENT of `a04V`!)
    let a₀ : InitialData 4 K := update a a04V 0
    have ha₀_u5 : a₀ u5V = 0 := by dsimp only [a₀]; rw [update_of_ne (by decide : u5V ≠ a04V), hau5]
    have ha₀_G : eval a₀ G_u0 ≠ 0 := by rwa [eval_update_of_notMem hGu0_not.2]
    have hL_not_a04 (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) :
        update a₀ a04V ε ∘ lowerInitSub m = a₀ ∘ lowerInitSub m := funext fun u ↦ by
      dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
    have hU0_not_a04 (P : MvPolynomial NonTop4 K) (h3 : w3Sub 3 ∉ P.vars) (b : InitialData 4 K) (ε : K) :
        eval (upperProf Q (update b a04V ε) 0) P = eval (upperProf Q b 0) P := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 0 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 0 u hw, update_of_ne]
        intro heq; have h1 := upperInitMap_012_bit_self 0 u hw; have h2 : a04V.1 0 = false := by decide
        rw [heq, h2] at h1; exact Bool.false_ne_true h1
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · rw [show w3Sub 0 = upSlot 0 1 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have hL1 : update b a04V ε ∘ lowerInitSub 1 = b ∘ lowerInitSub 1 := funext fun x ↦ by
            dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
            have h1 : (lowerInitSub 1 x).1 1 = false := by simp [lowerInitSub, lowerInit_val_self]
            have h2 : a04V.1 1 = true := by decide
            have := congrArg (fun y : InitialVertex 4 ↦ y.1 1) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
          rw [hL1]
        · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have hL2 : update b a04V ε ∘ lowerInitSub 2 = b ∘ lowerInitSub 2 := funext fun x ↦ by
            dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
            have h1 : (lowerInitSub 2 x).1 2 = false := by simp [lowerInitSub, lowerInit_val_self]
            have h2 : a04V.1 2 = true := by decide
            have := congrArg (fun y : InitialVertex 4 ↦ y.1 2) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
          rw [hL2]
        · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have hL3 : update b a04V ε ∘ lowerInitSub 3 = b ∘ lowerInitSub 3 := funext fun x ↦ by
            dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
            have h1 : (lowerInitSub 3 x).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
            have h2 : a04V.1 3 = true := by decide
            have := congrArg (fun y : InitialVertex 4 ↦ y.1 3) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
          rw [hL3]
        · exact absurd hu h3
    rw [← hU0_not_a04 (evalZeroVar (w3Sub 3) (topASub Q)) (notMem_vars_evalZeroVar _ _) a 0]
    change eval (upperProf Q a₀ 0) (evalZeroVar (w3Sub 3) (topASub Q)) = 0
    -- Unpack `ha₀_G`:
    dsimp only [G_u0] at ha₀_G; simp only [map_mul, eval_X, eval_rename] at ha₀_G
    have hnumB0_a := right_ne_zero_of_mul ha₀_G; have h10 := left_ne_zero_of_mul ha₀_G
    have hnzB4_a := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
    have hG4_a := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
    have hA3_a := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
    have hA2_a := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
    have hB0_L0 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
    have hA11_L1 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
    have hA11_L0 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
    have ha34 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
    have ha14 := right_ne_zero_of_mul h2; have ha01 := left_ne_zero_of_mul h2
    have hB0_U1_ne : eval (upperProf Q a₀ 1) B0 ≠ 0 := by
      have h1 : update a₀ a04V 0 = a₀ := by dsimp only [a₀]; rw [update_idem]
      have h2 : update a₀ u5V 0 = a₀ := by rw [← ha₀_u5, update_eq_self]
      rw [eval_evalZeroVar, h1, eval_evalZeroVar, h2,
        eval_numU01 c.d (Or.inr rfl) hB0_deg hB0_not.2.1 hB0_not.2.2 a₀ hA2_a hA3_a] at hnumB0_a
      exact right_ne_zero_of_mul hnumB0_a
    -- Vary `ε := a04V` in `h41_at_u0`!
    let aε (ε : K) : InitialData 4 K := update a₀ a04V ε
    have hU1_not_a04 (P : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ P.vars) (h0 : w3Sub 0 ∉ P.vars) (h3 : w3Sub 3 ∉ P.vars) (ε : K) :
        eval (upperProf Q (aε ε) 1) P = eval (upperProf Q a₀ 1) P := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 1 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hw]
        dsimp only [aε]; rw [update_of_ne]; intro heq
        exact h12 ((upperInitMap_inj_on_le2 1 u w12Sub hw (by decide) (heq.trans (by decide : a04V = upperInitMap 1 w12Sub))) ▸ hu)
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu h0
        · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL_not_a04 2 (Or.inr (Or.inl rfl)) ε]
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL_not_a04 3 (Or.inr (Or.inr rfl)) ε]
        · exact absurd hu h3
    have hL0_not3 (P : MvPolynomial NonTop4 K) (h3 : w3Sub 3 ∉ P.vars) (ε : K) :
        eval (aε ε ∘ lowerInitSub 0) P = eval (a₀ ∘ lowerInitSub 0) P := by
      rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) P hm)
      exact h3 ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
    let pA4 := polyInVar a04V a₀ A4_23
    let pnzB4 := polyInVar a04V a₀ (nzVar u5V (rename (lowerInitSub 4) c.d.Bhat))
    have hpnzB4_ne : pnzB4 ≠ 0 := by
      have heq : pnzB4 = Polynomial.C (MvPolynomial.eval a₀ (evalZeroVar a04V (nzVar u5V (rename (lowerInitSub 4) c.d.Bhat)))) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval a₀ (pderiv a04V (nzVar u5V (rename (lowerInitSub 4) c.d.Bhat)))) := by
        refine Polynomial.funext fun ε ↦ ?_; rw [eval_polyInVar, eval_update_linear hnzB4_deg]; simp; ring
      rw [heq]; exact nzVar_linear_poly_ne_zero hnzB4_deg hnzB4_a
    have hL4_B0_ev (ε : K) : eval (aε ε ∘ lowerInitSub 4) c.d.Bhat = eval (a₀ ∘ lowerInitSub 4) (evalZeroVar w23V c.d.Bhat) := by
      rw [eval_evalZeroVar]; refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      dsimp only [Function.comp_apply, aε]
      by_cases hu23 : u = w23V
      · subst hu23; rw [update_self, hu5_L4, update_of_ne (by decide : u5V ≠ a04V), ha₀_u5]
      · rw [update_of_ne hu23, update_of_ne]
        · rfl
        · intro heq
          exact c.d.hnot0 ((lowerInitSub_injective 4 (heq.trans ha04_L4.symm)) ▸ hu)
    have hL4_A_ev (ε : K) : eval (aε ε ∘ lowerInitSub 4) (topASub Q) = pA4.eval ε := by
      rw [eval_polyInVar]; dsimp only [A4_23]; rw [eval_rename, eval_evalZeroVar]
      refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
      dsimp only [Function.comp_apply, aε]
      by_cases hu23 : u = w23V
      · subst hu23; rw [update_self, hu5_L4, update_of_ne (by decide : u5V ≠ a04V), ha₀_u5]
      · rw [update_of_ne hu23]; rfl
    have hpA4_ne : pA4 ≠ 0 := by
      dsimp only [G4_guard] at hG4_a; split_ifs at hG4_a with hB23
      · have heq : pA4 = Polynomial.C (MvPolynomial.eval a₀ (evalZeroVar a04V A4_23)) +
            Polynomial.X * Polynomial.C (MvPolynomial.eval a₀ (pderiv a04V A4_23)) := by
          refine Polynomial.funext fun ε ↦ ?_; rw [eval_polyInVar, eval_update_linear hA4_23_deg]; simp; ring
        rw [heq]; exact nzVar_linear_poly_ne_zero hA4_23_deg hG4_a
      · intro h0; have := congrArg (Polynomial.eval 0) h0
        rw [eval_polyInVar, Polynomial.eval_zero] at this
        have h1 : update a₀ a04V 0 = a₀ := by dsimp only [a₀]; rw [update_idem]
        rw [eval_evalZeroVar, h1] at hG4_a; rw [h1] at this; exact hG4_a this
    -- Notice: in BOTH cases (`evalZeroVar w23V Bhat = 0` or `≠ 0`), `z₄(ε) = ε * cN4 / pA4(ε)` where `cN4 := -(a₀ a34V * eval (a₀ ∘ lowerInitSub 4) (evalZeroVar w23V c.d.Bhat))`!
    -- When `evalZeroVar w23V Bhat = 0`, `cN4 = 0`, so `z₄(ε) = 0` for all `ε` (and `pA4` cancels completely!).
    -- When `evalZeroVar w23V Bhat ≠ 0`, `pA4.eval 0 ≠ 0` (from `hG4_a`!)!
    let cN4 : K := -(a₀ a34V * eval (a₀ ∘ lowerInitSub 4) (evalZeroVar w23V c.d.Bhat))
    let z0_0 : K := -eval (a₀ ∘ lowerInitSub 0) B0 / eval (a₀ ∘ lowerInitSub 0) c.A11
    have hz0_ev (ε : K) (hε : ε ≠ 0) : lowerZ Q id (aε ε) 0 = z0_0 := by
      have hA0_ev : eval (aε ε ∘ lowerInitSub 0) (topASub Q) = a₀ a01V * ε * eval (a₀ ∘ lowerInitSub 0) c.A11 := by
        have hw12 : eval (aε ε ∘ lowerInitSub 0) (evalZeroVar w12Sub (topASub Q)) = eval (aε ε ∘ lowerInitSub 0) (topASub Q) := by
          rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
          by_cases hu : u = w12Sub
          · subst hu; rw [update_self, Function.comp_apply, hu5_L0]; dsimp only [aε]; rw [update_of_ne (by decide : u5V ≠ a04V), ha₀_u5]
          · rw [update_of_ne hu]
        rw [← hw12, c.hA_w12, map_mul, map_mul, eval_X, eval_X, Function.comp_apply, Function.comp_apply,
          show lowerInitSub 0 (w3Sub 0) = a01V by decide, show lowerInitSub 0 (w3Sub 3) = a04V by decide,
          hL0_not3 c.A11 c.hA11_not3 ε]
        dsimp only [aε]; rw [update_of_ne (by decide : a01V ≠ a04V), update_self]
      have hB0_ev : eval (aε ε ∘ lowerInitSub 0) c.d.Bhat = eval (a₀ ∘ lowerInitSub 0) B0 := by
        rw [← hL0_not3 B0 hB0_not.2.2 ε, eval_evalZeroVar]
        refine congrArg (fun f ↦ eval f c.d.Bhat) (funext fun u ↦ ?_)
        by_cases hu : u = w12Sub
        · subst hu; rw [update_self, Function.comp_apply, hu5_L0]; dsimp only [aε]; rw [update_of_ne (by decide : u5V ≠ a04V), ha₀_u5]
        · rw [update_of_ne hu]
      rw [(lowerZ_eq_4_0 c.d (aε ε)).1, hA0_ev, hB0_ev]; dsimp only [aε, z0_0]
      rw [update_of_ne (by decide : a01V ≠ a04V), update_self]
      field_simp [ha01, hε, hA11_L0]; try ring
    have hz4_ev (ε : K) : lowerZ Q id (aε ε) 4 = ε * cN4 / pA4.eval ε := by
      rw [(lowerZ_eq_4_0 c.d (aε ε)).2.2.2.2, hL4_B0_ev ε, hL4_A_ev ε]; dsimp only [aε, cN4]
      rw [update_self, update_of_ne (by decide : a34V ≠ a04V)]; ring
    -- Build univariate polynomial `pAU0_ε`, `pAU1_ε`, `pBU1_ε` in `ε`!
    let pAU0_ε : Polynomial K := pA4 * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 0) (evalZeroVar (w3Sub 3) (topASub Q))) +
      Polynomial.X * Polynomial.C (cN4 * MvPolynomial.eval (upperProf Q a₀ 0) (pderiv (w3Sub 3) (topASub Q)))
    let pBU1_ε : Polynomial K := Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 1) B0) +
      Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 1) (pderiv w12Sub c.d.Bhat))
    -- Note `A(U₁')` has `w12Sub = ε`, `y₀ = z0_0` (constant in `ε`!), `y₃ = ε * cN4 / pA4` (`O(ε)`!):
    -- By `c.hA_w12`, `A|_{w12=0} = y₀ y₃ A11`, so `pA4 * A(U₁')` is DIVISIBLE BY `Polynomial.X` (`ε`)!!
    let pAU1_ε : Polynomial K := Polynomial.X *
      (Polynomial.C (z0_0 * cN4 * MvPolynomial.eval (upperProf Q a₀ 1) c.A11) +
        pA4 * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 1) (evalZeroVar (w3Sub 3) (evalZeroVar (w3Sub 0) (pderiv w12Sub (topASub Q)))) +
          z0_0 * MvPolynomial.eval (upperProf Q a₀ 1) (evalZeroVar (w3Sub 3) (pderiv (w3Sub 0) (pderiv w12Sub (topASub Q))))) +
        Polynomial.X * Polynomial.C (cN4 * (MvPolynomial.eval (upperProf Q a₀ 1) (pderiv (w3Sub 3) (evalZeroVar (w3Sub 0) (pderiv w12Sub (topASub Q)))) +
          z0_0 * MvPolynomial.eval (upperProf Q a₀ 1) (pderiv (w3Sub 3) (pderiv (w3Sub 0) (pderiv w12Sub (topASub Q)))))))
    let pEq : Polynomial K :=
      pAU0_ε * Polynomial.C (MvPolynomial.eval (a₀ ∘ lowerInitSub 0) B0) * pBU1_ε * Polynomial.C (MvPolynomial.eval (a₀ ∘ lowerInitSub 1) c.A11) -
      pAU1_ε * Polynomial.C (MvPolynomial.eval (a₀ ∘ lowerInitSub 1) B0 * MvPolynomial.eval (upperProf Q a₀ 0) c.d.Bhat * MvPolynomial.eval (a₀ ∘ lowerInitSub 0) c.A11)
    have hpEq_0 : pEq = 0 := by
      refine poly_eq_zero_of_eval_zero_outside pEq (Polynomial.X * pA4 * pnzB4)
        (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hpA4_ne) hpnzB4_ne) fun ε hε ↦ ?_
      dsimp only [pA4, pnzB4] at hε
      simp only [Polynomial.eval_mul, Polynomial.eval_X, eval_polyInVar] at hε
      have hε_ne := left_ne_zero_of_mul (left_ne_zero_of_mul hε)
      have hA4_ε : eval (aε ε ∘ lowerInitSub 4) (evalZeroVar w23V (topASub Q)) ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul hε); dsimp only [A4_23] at this; rwa [eval_rename] at this
      have hnzB4_ε : eval (aε ε) (nzVar u5V (rename (lowerInitSub 4) c.d.Bhat)) ≠ 0 := right_ne_zero_of_mul hε
      have h41 := h41_at_u0 (aε ε)
        (by dsimp only [aε]; rw [update_of_ne (by decide : u5V ≠ a04V), ha₀_u5])
        (by dsimp only [aε]; rw [update_of_ne (by decide : a01V ≠ a04V)]; exact ha01)
        (by dsimp only [aε]; rw [update_self]; exact hε_ne)
        (by dsimp only [aε]; rw [update_of_ne (by decide : a14V ≠ a04V)]; exact ha14)
        (by dsimp only [aε]; rw [update_of_ne (by decide : a34V ≠ a04V)]; exact ha34)
        (by rw [hL0_not3 c.A11 c.hA11_not3 ε]; exact hA11_L0)
        (by rw [hL_not_a04 1 (Or.inl rfl) ε]; exact hA11_L1)
        (by rw [hL_not_a04 2 (Or.inr (Or.inl rfl)) ε]; exact hA2_a)
        (by rw [hL_not_a04 3 (Or.inr (Or.inr rfl)) ε]; exact hA3_a)
        hA4_ε hnzB4_ε
      have hpA4_ε_ne : pA4.eval ε ≠ 0 := by rw [eval_polyInVar]; dsimp only [A4_23]; rw [eval_rename]; exact hA4_ε
      have hAU0_ev : pA4.eval ε * eval (upperProf Q (aε ε) 0) (topASub Q) = pAU0_ε.eval ε := by
        have hy3 : upperProf Q (aε ε) 0 (w3Sub 3) = lowerZ Q id (aε ε) 4 := by
          rw [show w3Sub 3 = upSlot 0 4 by decide]; exact upperProf_upSlot Q _ (by decide)
        conv_lhs => arg 2; rw [eq_X_mul_pderiv_add_evalZeroVar (hA_deg (w3Sub 3))]
        rw [map_add, map_mul, eval_X, hy3, hz4_ev ε,
          hU0_not_a04 _ (notMem_vars_evalZeroVar _ _) a₀ ε,
          hU0_not_a04 _ (notMem_vars_pderiv_of_degreeOf_le_one (hA_deg _)) a₀ ε]
        simp only [pAU0_ε, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hpA4_ε_ne]; try ring
      have hBU1_ev : eval (upperProf Q (aε ε) 1) c.d.Bhat = pBU1_ε.eval ε := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (c.d.hBhat_deg w12Sub)]
        have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
        rw [map_add, map_mul, eval_X, upperProf_of_lt _ _ _ _ hlt1, ← upperInitMap_val_of_le2 1 w12Sub (by decide),
          show upperInitMap 1 w12Sub = a04V by decide,
          hU1_not_a04 B0 hB0_not.1 hB0_not.2.1 hB0_not.2.2 ε,
          hU1_not_a04 (pderiv w12Sub c.d.Bhat) (notMem_vars_pderiv_of_degreeOf_le_one (c.d.hBhat_deg _))
            (fun hm ↦ c.d.hnot0 (vars_pderiv_sub _ _ hm)) (fun hm ↦ c.d.hnot3 (vars_pderiv_sub _ _ hm)) ε]
        dsimp only [aε, pBU1_ε]; rw [update_self]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
      have hAU1_ev : pA4.eval ε * eval (upperProf Q (aε ε) 1) (topASub Q) = pAU1_ε.eval ε := by
        have hA_w12_dec : topASub Q = X (w3Sub 0) * X (w3Sub 3) * c.A11 + X w12Sub *
            ((evalZeroVar (w3Sub 3) (evalZeroVar (w3Sub 0) (pderiv w12Sub (topASub Q))) +
              X (w3Sub 0) * evalZeroVar (w3Sub 3) (pderiv (w3Sub 0) (pderiv w12Sub (topASub Q)))) +
             X (w3Sub 3) * (pderiv (w3Sub 3) (evalZeroVar (w3Sub 0) (pderiv w12Sub (topASub Q))) +
              X (w3Sub 0) * pderiv (w3Sub 3) (pderiv (w3Sub 0) (pderiv w12Sub (topASub Q))))) := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub)
          rw [c.hA_w12] at h1
          have hd' : ∀ u, (pderiv w12Sub (topASub Q)).degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le _ u _).trans (hA_deg u)
          have h2 := eq_X_mul_pderiv_add_evalZeroVar (hd' (w3Sub 0))
          have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 0) (w3Sub 3) _).trans (hd' _))
          have h4 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 3) _).trans (hd' _))
          linear_combination h1 + X w12Sub * (h2 + h3 + X (w3Sub 0) * h4)
        conv_lhs => arg 2; rw [hA_w12_dec]
        have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
        have hy0 : upperProf Q (aε ε) 1 (w3Sub 0) = lowerZ Q id (aε ε) 0 := by
          rw [show w3Sub 0 = upSlot 1 0 by decide]; exact upperProf_upSlot Q _ (by decide)
        have hy3 : upperProf Q (aε ε) 1 (w3Sub 3) = lowerZ Q id (aε ε) 4 := by
          rw [show w3Sub 3 = upSlot 1 4 by decide]; exact upperProf_upSlot Q _ (by decide)
        simp only [map_add, map_mul, eval_X]
        rw [upperProf_of_lt _ _ _ _ hlt1, ← upperInitMap_val_of_le2 1 w12Sub (by decide),
          show upperInitMap 1 w12Sub = a04V by decide, hy0, hy3,
          hz0_ev ε hε_ne, hz4_ev ε,
          hU1_not_a04 c.A11 c.hA11_not12 c.hA11_not0 c.hA11_not3 ε]
        have hd' : ∀ u, (pderiv w12Sub (topASub Q)).degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le _ u _).trans (hA_deg u)
        rw [hU1_not_a04 _ (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hm)))
              (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _) ε,
          hU1_not_a04 _ (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)))
              (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hd' _) (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _) ε,
          hU1_not_a04 _ (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)))
              (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_pderiv_sub _ _ hm)) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hd' _))) ε,
          hU1_not_a04 _ (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hm)))
              (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hd' _) (vars_pderiv_sub _ _ hm)) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hd' _))) ε]
        dsimp only [aε, pAU1_ε]; rw [update_self]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hpA4_ε_ne]; ring
      rw [hL0_not3 B0 hB0_not.2.2 ε, hL0_not3 c.A11 c.hA11_not3 ε, hL_not_a04 1 (Or.inl rfl) ε,
        hU0_not_a04 c.d.Bhat c.d.hnot3 a₀ ε, hBU1_ev] at h41
      simp only [pEq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← hAU0_ev, ← hAU1_ev]
      linear_combination pA4.eval ε * h41
    -- Now conclude `eval (upperProf Q a₀ 0) (evalZeroVar (w3Sub 3) (topASub Q)) = 0` in BOTH cases!
    by_cases hB23 : evalZeroVar w23V c.d.Bhat = 0
    · -- `cN4 = 0`, so `pAU0_ε = pA4 * C (A|_{y₃=0}(U₀'))`! Divide out `pA4 ≠ 0` and evaluate at `ε = 0`!
      have hcN4_0 : cN4 = 0 := by dsimp only [cN4]; rw [hB23, map_zero, mul_zero, neg_zero]
      have hpAU0_eq : pAU0_ε = pA4 * Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 0) (evalZeroVar (w3Sub 3) (topASub Q))) := by
        dsimp only [pAU0_ε]; rw [hcN4_0, zero_mul, map_zero, mul_zero, add_zero]
      have hpAU1_eq : pAU1_ε = Polynomial.X * pA4 * Polynomial.C
          (MvPolynomial.eval (upperProf Q a₀ 1) (evalZeroVar (w3Sub 3) (evalZeroVar (w3Sub 0) (pderiv w12Sub (topASub Q)))) +
            z0_0 * MvPolynomial.eval (upperProf Q a₀ 1) (evalZeroVar (w3Sub 3) (pderiv (w3Sub 0) (pderiv w12Sub (topASub Q))))) := by
        dsimp only [pAU1_ε]; rw [hcN4_0]
        simp only [zero_mul, mul_zero, map_zero, zero_add, add_zero]; ring
      have hfac : pA4 * (Polynomial.C (MvPolynomial.eval (upperProf Q a₀ 0) (evalZeroVar (w3Sub 3) (topASub Q))) *
            Polynomial.C (MvPolynomial.eval (a₀ ∘ lowerInitSub 0) B0) * pBU1_ε * Polynomial.C (MvPolynomial.eval (a₀ ∘ lowerInitSub 1) c.A11) -
          Polynomial.X * Polynomial.C
            ((MvPolynomial.eval (upperProf Q a₀ 1) (evalZeroVar (w3Sub 3) (evalZeroVar (w3Sub 0) (pderiv w12Sub (topASub Q)))) +
              z0_0 * MvPolynomial.eval (upperProf Q a₀ 1) (evalZeroVar (w3Sub 3) (pderiv (w3Sub 0) (pderiv w12Sub (topASub Q))))) *
              (MvPolynomial.eval (a₀ ∘ lowerInitSub 1) B0 * MvPolynomial.eval (upperProf Q a₀ 0) c.d.Bhat * MvPolynomial.eval (a₀ ∘ lowerInitSub 0) c.A11))) = 0 := by
        have := hpEq_0; dsimp only [pEq] at this; rw [hpAU0_eq, hpAU1_eq] at this
        simp only [map_mul] at this ⊢; linear_combination this
      have hdiv := (mul_eq_zero.mp hfac).resolve_left hpA4_ne
      have h0 := congrArg (Polynomial.eval 0) hdiv
      simp only [pBU1_ε, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, zero_mul, add_zero, sub_zero, Polynomial.eval_zero] at h0
      exact (mul_eq_zero.mp (mul_eq_zero.mp (mul_eq_zero.mp h0 |>.resolve_right hA11_L1) |>.resolve_right hB0_U1_ne)).resolve_right hB0_L0
    · -- `evalZeroVar w23V c.d.Bhat ≠ 0`, so `pA4.eval 0 ≠ 0` directly from `hG4_a`!
      have hpA4_0_ne : pA4.eval 0 ≠ 0 := by
        dsimp only [G4_guard] at hG4_a; rw [if_neg hB23, eval_evalZeroVar] at hG4_a
        rw [eval_polyInVar]; exact hG4_a
      have h0 := congrArg (Polynomial.eval 0) hpEq_0
      simp only [pEq, pAU0_ε, pAU1_ε, pBU1_ε, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, zero_mul, mul_zero, add_zero, sub_zero, Polynomial.eval_zero] at h0
      exact (mul_eq_zero.mp (mul_eq_zero.mp (mul_eq_zero.mp (mul_eq_zero.mp h0
        |>.resolve_right hA11_L1) |>.resolve_right hB0_U1_ne) |>.resolve_right hB0_L0)).resolve_left hpA4_0_ne
  -- **Step 3:** Augment `G_u0` with `W_{y₀}(L₂') * W_{y₀}(L₃')` (independent of `u5V`) and peel `y₁ = z₂, y₂ = z₃` via `edgeY5 0 2, edgeY5 0 3`!
  let e02 : InitialVertex 4 := edgeY5 0 2 (by decide)
  let e03 : InitialVertex 4 := edgeY5 0 3 (by decide)
  let Gu : MvPolynomial (InitialVertex 4) K :=
    G_u0 * rename (lowerInitSub 2) (wronskianSub Q (upSlot 2 0)) * rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 0))
  have hGu_ne : Gu ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGu0_ne (hren_ne 2 _ (wronskianSub_ne_zero_of_topB0 c.d.hyp _)))
      (hren_ne 3 _ (wronskianSub_ne_zero_of_topB0 c.d.hyp _))
  have hGu_not_u5 : u5V ∉ Gu.vars := by
    have hL23 (m : Fin 5) (hm : m = 2 ∨ m = 3) (P : MvPolynomial NonTop4 K) : u5V ∉ (rename (lowerInitSub m) P).vars := fun hm' ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hm')
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : u5V.1 m = true := by rcases hm with rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
    intro hm; dsimp only [Gu] at hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
      · exact hGu0_not.1 h1
      · exact hL23 2 (Or.inl rfl) _ h2
    · exact hL23 3 (Or.inr rfl) _ h3
  refine ⟨Gu, hGu_ne, hGu_not_u5, fun a hau5 haGu ↦ ?_⟩
  have hGu_unpack := haGu; dsimp only [Gu] at hGu_unpack; rw [map_mul, map_mul, eval_rename, eval_rename] at hGu_unpack
  have hW3 := right_ne_zero_of_mul hGu_unpack
  have hW2 := right_ne_zero_of_mul (left_ne_zero_of_mul hGu_unpack)
  have hGu0_a := left_ne_zero_of_mul (left_ne_zero_of_mul hGu_unpack)
  have hA11_1_a : eval (a ∘ lowerInitSub 1) c.A11 ≠ 0 := by
    have := hGu0_a; dsimp only [G_u0] at this; simp only [map_mul, eval_rename] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))))))
  refine ⟨hA11_1_a, fun z₂ z₃ ↦ ?_⟩
  let A_y3 := evalZeroVar (w3Sub 3) (topASub Q)
  let r1 : K := -eval (a ∘ lowerInitSub 1) B0 / eval (a ∘ lowerInitSub 1) c.A11
  have hz1_eq (b : InitialData 4 K) (hbu5 : b u5V = 0) (hbL1 : b ∘ lowerInitSub 1 = a ∘ lowerInitSub 1)
      (hba01 : b a01V ≠ 0) (hba14 : b a14V ≠ 0) : lowerZ Q id b 1 = r1 := by
    have hL1_w12 (P : MvPolynomial NonTop4 K) : eval (b ∘ lowerInitSub 1) (evalZeroVar w12Sub P) = eval (b ∘ lowerInitSub 1) P := by
      rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
      by_cases hu : u = w12Sub
      · subst hu; rw [update_self, Function.comp_apply, hu5_L1, hbu5]
      · rw [update_of_ne hu]
    rw [(lowerZ_eq_4_0 c.d b).2.1, ← hL1_w12 (topASub Q), c.hA_w12, map_mul, map_mul, eval_X, eval_X,
      Function.comp_apply, Function.comp_apply, show lowerInitSub 1 (w3Sub 0) = a01V by decide,
      show lowerInitSub 1 (w3Sub 3) = a14V by decide, ← hL1_w12 c.d.Bhat, hbL1]
    dsimp only [r1, B0]; field_simp [hba01, hba14, hA11_1_a]; try ring
  have hpeel_0 (g : NonTop4 → K) (y : NonTop4) (pG : Polynomial K) (hpG : pG ≠ 0) (φ : K → K)
      (hφ_inj : Set.InjOn φ {t | pG.eval t ≠ 0})
      (hvan_t : ∀ t, pG.eval t ≠ 0 → eval (update g y (φ t)) A_y3 = 0) (z : K) :
      eval (update g y z) A_y3 = 0 := by
    let pA := polyInVar y g A_y3
    have hpA_0 : pA = 0 := by
      by_contra hpA_ne
      let good : Set K := {t | pG.eval t ≠ 0}
      have hgood_inf : good.Infinite :=
        (Set.Finite.infinite_compl (Finset.finite_toSet pG.roots.toFinset)).mono
          fun t ht h0 ↦ (Set.mem_compl_iff _ _).mp ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpG).mpr h0)))
      have himg_sub : φ '' good ⊆ (pA.roots.toFinset : Set K) := by
        rintro _ ⟨t, ht, rfl⟩
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpA_ne).mpr
          (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact hvan_t t ht)))
      exact (Finset.finite_toSet _).not_infinite ((hgood_inf.image hφ_inj).mono himg_sub)
    have := congrArg (Polynomial.eval z) hpA_0
    rwa [eval_polyInVar, Polynomial.eval_zero] at this
  have hinj_L23 (m : Fin 5) (hm : m = 2 ∨ m = 3) (b : InitialData 4 K)
      (hW : eval (b ∘ lowerInitSub m) (wronskianSub Q (upSlot m 0)) ≠ 0) :
      let em := if m = 2 then e02 else e03
      Set.InjOn (fun t ↦ lowerZ Q id (update b em t) m) {t | (polyInVar em b G_u0).eval t ≠ 0} := by
    intro em t₁ ht₁ t₂ ht₂ hzeq
    let vm := upSlot m 0
    have hem : lowerInitSub m vm = em := by rcases hm with rfl | rfl <;> decide
    have hcomp (t : K) : update b em t ∘ lowerInitSub m = update (b ∘ lowerInitSub m) vm t := funext fun u ↦ by
      dsimp only [Function.comp_apply]; by_cases hu : u = vm
      · subst hu; rw [hem, update_self, update_self]
      · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective m (he.trans hem.symm))), update_of_ne hu]; rfl
    have hAt_ne (t : K) (ht : (polyInVar em b G_u0).eval t ≠ 0) : eval (update b em t ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
      rw [eval_polyInVar] at ht; dsimp only [G_u0] at ht; simp only [map_mul, eval_rename] at ht
      have h8 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht))
      rcases hm with rfl | rfl; exact right_ne_zero_of_mul (left_ne_zero_of_mul h8); exact right_ne_zero_of_mul h8
    dsimp only at hzeq; rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA] at hzeq
    have hcr := (div_eq_div_iff (hAt_ne t₁ ht₁) (hAt_ne t₂ ht₂)).mp hzeq
    rw [hcomp t₁, hcomp t₂, eval_update_linear (hA_deg vm), eval_update_linear (hA_deg vm),
      eval_update_linear (degreeOf_topBSub_le_one hMA vm), eval_update_linear (degreeOf_topBSub_le_one hMA vm)] at hcr
    have hW_eq : eval (b ∘ lowerInitSub m) (wronskianSub Q vm) =
        eval (b ∘ lowerInitSub m) (pderiv vm (topASub Q)) * eval (b ∘ lowerInitSub m) (evalZeroVar vm (topBSub Q)) -
        eval (b ∘ lowerInitSub m) (evalZeroVar vm (topASub Q)) * eval (b ∘ lowerInitSub m) (pderiv vm (topBSub Q)) := by
      rw [wronskianSub]
      set pa := pderiv vm (topASub Q); set ea := evalZeroVar vm (topASub Q)
      set pb := pderiv vm (topBSub Q); set eb := evalZeroVar vm (topBSub Q)
      have halg : pa * topBSub Q - topASub Q * pb = pa * eb - ea * pb := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hA_deg vm), eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA vm)]
        dsimp only [pa, ea, pb, eb]; ring
      rw [halg, map_sub, map_mul, map_mul]
    have hfac : (t₁ - t₂) * eval (b ∘ lowerInitSub m) (wronskianSub Q vm) = 0 := by rw [hW_eq]; linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hW)
  have hL_indep (e : InitialVertex 4) (m : Fin 5) (hbit : e.1 m = true) (b : InitialData 4 K) (t : K) :
      update b e t ∘ lowerInitSub m = b ∘ lowerInitSub m := funext fun u ↦ by
    dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, hbit] at this; exact Bool.false_ne_true this
  -- Peel `w3Sub 1` (via `e02`), then `w3Sub 2` (via `e03`)!
  have hpeel_y1 (b : InitialData 4 K) (hbu5 : b u5V = 0) (hbG : eval b G_u0 ≠ 0)
      (hbW2 : eval (b ∘ lowerInitSub 2) (wronskianSub Q (upSlot 2 0)) ≠ 0)
      (hbL1 : b ∘ lowerInitSub 1 = a ∘ lowerInitSub 1)
      (hbU0 : ∀ u : NonTop4, Cube.weight u.1 ≤ 2 → b (upperInitMap 0 u) = a (upperInitMap 0 u)) :
      eval (update (update (update (a ∘ upperInitMap 0) (w3Sub 0) r1) (w3Sub 1) z₂) (w3Sub 2) (lowerZ Q id b 3)) A_y3 = 0 := by
    have hpG_ne : polyInVar e02 b G_u0 ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval (b e02)) h0; rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero] at this; exact hbG this
    rw [Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 2)]
    refine hpeel_0 (update (update (a ∘ upperInitMap 0) (w3Sub 0) r1) (w3Sub 2) (lowerZ Q id b 3)) (w3Sub 1)
      (polyInVar e02 b G_u0) hpG_ne (fun t ↦ lowerZ Q id (update b e02 t) 2)
      (hinj_L23 2 (Or.inl rfl) b hbW2) (fun t ht ↦ ?_) z₂
    have htG : eval (update b e02 t) G_u0 ≠ 0 := by rwa [eval_polyInVar] at ht
    have hbt_u5 : update b e02 t u5V = 0 := by rw [update_of_ne (by decide : u5V ≠ e02), hbu5]
    have hbt_a01_14 : update b e02 t a01V ≠ 0 ∧ update b e02 t a14V ≠ 0 := by
      have := htG; dsimp only [G_u0] at this; simp only [map_mul, eval_X] at this
      have h2 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))))))))
      exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩
    have harg : eval (update (update (update (a ∘ upperInitMap 0) (w3Sub 0) r1) (w3Sub 2) (lowerZ Q id b 3)) (w3Sub 1) (lowerZ Q id (update b e02 t) 2)) A_y3 =
        eval (upperProf Q (update b e02 t) 0) A_y3 := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hne0 : u ≠ w3Sub 0 := fun h ↦ by subst h; revert hw; decide
        have hne1 : u ≠ w3Sub 1 := fun h ↦ by subst h; revert hw; decide
        have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw; decide
        rw [update_of_ne hne1, update_of_ne hne2, update_of_ne hne0, Function.comp_apply]
        have hlt := upperInitMap_weight_lt4 0 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 0 u hw, update_of_ne]
        · exact (hbU0 u hw).symm
        · intro heq; have h1 := upperInitMap_012_bit_self 0 u hw; have h2 : e02.1 0 = false := by decide
          rw [heq, h2] at h1; exact Bool.false_ne_true h1
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · rw [update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), update_self,
            show w3Sub 0 = upSlot 0 1 by decide, upperProf_upSlot Q _ (by decide),
            hz1_eq (update b e02 t) hbt_u5 ((hL_indep e02 1 (by decide) b t).trans hbL1) hbt_a01_14.1 hbt_a01_14.2]
        · rw [update_self, show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide)]
        · rw [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1), update_self,
            show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL_indep e02 3 (by decide) b t]
        · exact absurd hu (notMem_vars_evalZeroVar _ _)
    rw [harg]; exact h46'_van (update b e02 t) hbt_u5 htG
  -- Note `update (update ... (w3Sub 1) z₂) (w3Sub 2) z₃` — peel `w3Sub 2` via `e03`!
  have hpG3_ne : polyInVar e03 a G_u0 ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval (a e03)) h0; rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero] at this; exact hGu0_a this
  refine hpeel_0 (update (update (a ∘ upperInitMap 0) (w3Sub 0) r1) (w3Sub 1) z₂) (w3Sub 2)
    (polyInVar e03 a G_u0) hpG3_ne (fun t ↦ lowerZ Q id (update a e03 t) 3)
    (hinj_L23 3 (Or.inr rfl) a hW3) (fun t ht ↦ ?_) z₃
  exact hpeel_y1 (update a e03 t) (by rw [update_of_ne (by decide : u5V ≠ e03), hau5]) (by rwa [eval_polyInVar] at ht)
    (by rw [hL_indep e03 2 (by decide) a t]; exact hW2) (hL_indep e03 1 (by decide) a t)
    (fun u hw ↦ by
      rw [update_of_ne]; intro heq; have h1 := upperInitMap_012_bit_self 0 u hw; have h2 : e03.1 0 = false := by decide
      rw [heq, h2] at h1; exact Bool.false_ne_true h1)


/-! ## Section 2. Step 4.2 — Restriction of `R₀ = -Bhat|_{w₁₂=0} / A₁₁` to `tupleM = (w₀₃, y₂, y₁)` -/

/-- Convenience sweeper on `U₀'` for any polynomial `R` independent of `{w3Sub 0, w3Sub 3}`:
if `eval (upperProf Q a 0) R = 0` on a dense open subset `eval a G ≠ 0` (`G ≠ 0`), then `R = 0`. -/
theorem eq_zero_of_eval_upperProf_zero_U0_no03 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {R : MvPolynomial NonTop4 K}
    (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars)
    {G : MvPolynomial (InitialVertex 4) K} (hG_ne : G ≠ 0)
    (hvan : ∀ a : InitialData 4 K, eval a G ≠ 0 → eval (upperProf Q a 0) R = 0) :
    R = 0 := by
  classical
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  have hB_deg := degreeOf_topBSub_le_one hMA
  let e02 : InitialVertex 4 := edgeY5 0 2 (by decide)
  let e03 : InitialVertex 4 := edgeY5 0 3 (by decide)
  have hren_ne (m : Fin 5) (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub m) P ≠ 0 :=
    fun h0 ↦ hP (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let G' : MvPolynomial (InitialVertex 4) K :=
    G * rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    rename (lowerInitSub 2) (wronskianSub Q (upSlot 2 0)) *
    rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 0))
  have hG'_ne : G' ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG_ne
      (hren_ne 2 _ (coprime_topABSub_of_topB0 d.hyp).1))
      (hren_ne 3 _ (coprime_topABSub_of_topB0 d.hyp).1))
      (hren_ne 2 _ (wronskianSub_ne_zero_of_topB0 d.hyp _)))
      (hren_ne 3 _ (wronskianSub_ne_zero_of_topB0 d.hyp _))
  have hL_indep (e : InitialVertex 4) (m : Fin 5) (hbit : e.1 m = true) (b : InitialData 4 K) (t : K) :
      update b e t ∘ lowerInitSub m = b ∘ lowerInitSub m := funext fun u ↦ by
    dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, hbit] at this; exact Bool.false_ne_true this
  have hpeel_0 (g : NonTop4 → K) (y : NonTop4) (pG : Polynomial K) (hpG : pG ≠ 0) (φ : K → K)
      (hφ_inj : Set.InjOn φ {t | pG.eval t ≠ 0})
      (hvan_t : ∀ t, pG.eval t ≠ 0 → eval (update g y (φ t)) R = 0) (z : K) :
      eval (update g y z) R = 0 := by
    let pR := polyInVar y g R
    have hpR_0 : pR = 0 := by
      by_contra hpR_ne
      let good : Set K := {t | pG.eval t ≠ 0}
      have hgood_inf : good.Infinite :=
        (Set.Finite.infinite_compl (Finset.finite_toSet pG.roots.toFinset)).mono
          fun t ht h0 ↦ (Set.mem_compl_iff _ _).mp ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpG).mpr h0)))
      have himg_sub : φ '' good ⊆ (pR.roots.toFinset : Set K) := by
        rintro _ ⟨t, ht, rfl⟩
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpR_ne).mpr
          (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact hvan_t t ht)))
      exact (Finset.finite_toSet _).not_infinite ((hgood_inf.image hφ_inj).mono himg_sub)
    have := congrArg (Polynomial.eval z) hpR_0
    rwa [eval_polyInVar, Polynomial.eval_zero] at this
  have hinj_L23 (m : Fin 5) (hm : m = 2 ∨ m = 3) (b : InitialData 4 K)
      (hW : eval (b ∘ lowerInitSub m) (wronskianSub Q (upSlot m 0)) ≠ 0) :
      let em := if m = 2 then e02 else e03
      Set.InjOn (fun t ↦ lowerZ Q id (update b em t) m)
        {t | (polyInVar em b (G * rename (lowerInitSub m) (topASub Q))).eval t ≠ 0} := by
    intro em t₁ ht₁ t₂ ht₂ hzeq
    let vm := upSlot m 0
    have hem : lowerInitSub m vm = em := by rcases hm with rfl | rfl <;> decide
    have hcomp (t : K) : update b em t ∘ lowerInitSub m = update (b ∘ lowerInitSub m) vm t := funext fun u ↦ by
      dsimp only [Function.comp_apply]; by_cases hu : u = vm
      · subst hu; rw [hem, update_self, update_self]
      · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective m (he.trans hem.symm))), update_of_ne hu]; rfl
    have hAt_ne (t : K) (ht : (polyInVar em b (G * rename (lowerInitSub m) (topASub Q))).eval t ≠ 0) :
        eval (update b em t ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
      rw [eval_polyInVar, map_mul, eval_rename] at ht; exact right_ne_zero_of_mul ht
    dsimp only at hzeq; rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA] at hzeq
    have hcr := (div_eq_div_iff (hAt_ne t₁ ht₁) (hAt_ne t₂ ht₂)).mp hzeq
    rw [hcomp t₁, hcomp t₂, eval_update_linear (hA_deg vm), eval_update_linear (hA_deg vm),
      eval_update_linear (hB_deg vm), eval_update_linear (hB_deg vm)] at hcr
    have hW_eq : eval (b ∘ lowerInitSub m) (wronskianSub Q vm) =
        eval (b ∘ lowerInitSub m) (pderiv vm (topASub Q)) * eval (b ∘ lowerInitSub m) (evalZeroVar vm (topBSub Q)) -
        eval (b ∘ lowerInitSub m) (evalZeroVar vm (topASub Q)) * eval (b ∘ lowerInitSub m) (pderiv vm (topBSub Q)) := by
      rw [wronskianSub]
      set pa := pderiv vm (topASub Q); set ea := evalZeroVar vm (topASub Q)
      set pb := pderiv vm (topBSub Q); set eb := evalZeroVar vm (topBSub Q)
      have halg : pa * topBSub Q - topASub Q * pb = pa * eb - ea * pb := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hA_deg vm), eq_X_mul_pderiv_add_evalZeroVar (hB_deg vm)]
        dsimp only [pa, ea, pb, eb]; ring
      rw [halg, map_sub, map_mul, map_mul]
    have hfac : (t₁ - t₂) * eval (b ∘ lowerInitSub m) (wronskianSub Q vm) = 0 := by rw [hW_eq]; linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hW)
  have hpeel (z₁ z₂ : K) : evalOneVar (w3Sub 1) z₁ (evalOneVar (w3Sub 2) z₂ R) = 0 := by
    have hev1_vars (v : NonTop4) (z : K) (P : MvPolynomial NonTop4 K) :
        v ∉ (evalOneVar v z P).vars ∧ (evalOneVar v z P).vars ⊆ P.vars := by
      refine ⟨?_, ?_⟩
      · unfold evalOneVar; induction P using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add]; exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hp hq
        | mul_X p w ih =>
          rw [map_mul, aeval_X]
          refine fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim ih fun hw ↦ ?_
          by_cases h2 : w = v
          · subst h2; simp at hw
          · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton] at hw; exact h2 hw.symm
      · intro w hw; by_contra hnw; unfold evalOneVar at hw
        have hind : ∀ T : MvPolynomial NonTop4 K, (∀ x ∈ T.vars, x ≠ w) →
            w ∉ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) v (C z)) T).vars := by
          intro T hT; rw [T.as_sum, map_sum]; intro hmem
          obtain ⟨d', hd', hwd'⟩ := (mem_vars_iff_mem_support w).mp hmem
          have hne : (∑ m ∈ T.support, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) v (C z))
              (monomial m (T.coeff m))).coeff d' ≠ 0 := MvPolynomial.mem_support_iff.mp hd'
          rw [coeff_sum] at hne; obtain ⟨m, hmT, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have hwm' : w ∈ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) v (C z))
              (monomial m (T.coeff m))).vars :=
            (mem_vars_iff_mem_support w).mpr ⟨d', MvPolynomial.mem_support_iff.mpr hterm, hwd'⟩
          rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod] at hwm'
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hwm') with hC | hpr
          · simp only [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at hC; exact Finset.notMem_empty w hC
          · have hpr_sub : ∀ s : Finset NonTop4, (∀ x ∈ s, x ≠ w) →
                w ∉ (∏ x ∈ s, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) v (C z))
                  ((X x : MvPolynomial NonTop4 K) ^ m x)).vars := by
              intro s hs; induction s using Finset.induction_on with
              | empty => simp
              | @insert a s' has ihs =>
                rw [Finset.prod_insert has]; intro hm'
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm') with ha' | hs'
                · rw [map_pow, aeval_X] at ha'
                  have hpow : ∀ n : ℕ, ∀ p : MvPolynomial NonTop4 K, w ∉ p.vars → w ∉ (p ^ n).vars := by
                    intro n p hp; induction n with
                    | zero => simp
                    | succ k ihk => rw [pow_succ]; exact fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim ihk hp
                  apply hpow (m a) _ _ ha'
                  by_cases h2 : a = v
                  · subst h2; simp
                  · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton]
                    exact (hs a (Finset.mem_insert_self a s')).symm
                · exact ihs (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)) hs'
            exact hpr_sub m.support (fun x hx ↦ hT x ((mem_vars_iff_mem_support x).mpr ⟨m, hmT, hx⟩)) hpr
        exact hind P (fun x hx he ↦ hnw (he ▸ hx)) hw
    set Rzz := evalOneVar (w3Sub 1) z₁ (evalOneVar (w3Sub 2) z₂ R)
    have hRzz_le2 : ∀ u ∈ Rzz.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
      have hu1 := (hev1_vars (w3Sub 1) z₁ _).2 hu
      have hu0 := (hev1_vars (w3Sub 2) z₂ R).2 hu1
      by_contra hgt
      have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hR0 hu0
      · exact (hev1_vars (w3Sub 1) z₁ _).1 hu
      · exact (hev1_vars (w3Sub 2) z₂ R).1 hu1
      · exact hR3 hu0
    have hren0 : rename (upperInitMap 0) Rzz = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG'_ne fun a ha ↦ ?_
      dsimp only [G'] at ha; simp only [map_mul, eval_rename] at ha
      have hW3 := right_ne_zero_of_mul ha
      have hW2 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      have hA3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have hA2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have hGa := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      rw [eval_rename, eval_evalOneVar, eval_evalOneVar]
      have hpeel_y1 (b : InitialData 4 K) (hbG : eval b G ≠ 0) (hbA2 : eval (b ∘ lowerInitSub 2) (topASub Q) ≠ 0)
          (hbW2 : eval (b ∘ lowerInitSub 2) (wronskianSub Q (upSlot 2 0)) ≠ 0)
          (hbU0 : ∀ u : NonTop4, Cube.weight u.1 ≤ 2 → b (upperInitMap 0 u) = a (upperInitMap 0 u)) :
          eval (update (update (a ∘ upperInitMap 0) (w3Sub 2) (lowerZ Q id b 3)) (w3Sub 1) z₁) R = 0 := by
        have hpG2_ne : polyInVar e02 b (G * rename (lowerInitSub 2) (topASub Q)) ≠ 0 := fun h0 ↦ by
          have := congrArg (Polynomial.eval (b e02)) h0
          rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero, map_mul, eval_rename] at this
          exact mul_ne_zero hbG hbA2 this
        refine hpeel_0 (update (a ∘ upperInitMap 0) (w3Sub 2) (lowerZ Q id b 3)) (w3Sub 1)
          (polyInVar e02 b (G * rename (lowerInitSub 2) (topASub Q))) hpG2_ne
          (fun t ↦ lowerZ Q id (update b e02 t) 2) (hinj_L23 2 (Or.inl rfl) b hbW2) (fun t ht ↦ ?_) z₁
        rw [eval_polyInVar, map_mul, eval_rename] at ht
        have harg : eval (update (update (a ∘ upperInitMap 0) (w3Sub 2) (lowerZ Q id b 3)) (w3Sub 1) (lowerZ Q id (update b e02 t) 2)) R =
            eval (upperProf Q (update b e02 t) 0) R := by
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          by_cases hw : Cube.weight u.1 ≤ 2
          · have hne1 : u ≠ w3Sub 1 := fun h ↦ by subst h; revert hw; decide
            have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw; decide
            rw [update_of_ne hne1, update_of_ne hne2, Function.comp_apply]
            have hlt := upperInitMap_weight_lt4 0 u hw
            rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 0 u hw, update_of_ne]
            · exact (hbU0 u hw).symm
            · intro heq; have h1 := upperInitMap_012_bit_self 0 u hw; have h2 : e02.1 0 = false := by decide
              rw [heq, h2] at h1; exact Bool.false_ne_true h1
          · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
            have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 → x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
            rcases hmem with rfl | rfl | rfl | rfl
            · exact absurd hu hR0
            · rw [update_self, show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide)]
            · rw [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1), update_self,
                show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide),
                lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL_indep e02 3 (by decide) b t]
            · exact absurd hu hR3
        rw [harg]; exact hvan (update b e02 t) (left_ne_zero_of_mul ht)
      have hpG3_ne : polyInVar e03 a (G * rename (lowerInitSub 3) (topASub Q)) ≠ 0 := fun h0 ↦ by
        have := congrArg (Polynomial.eval (a e03)) h0
        rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero, map_mul, eval_rename] at this
        exact mul_ne_zero hGa hA3 this
      refine hpeel_0 (update (a ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2)
        (polyInVar e03 a (G * rename (lowerInitSub 3) (topASub Q))) hpG3_ne
        (fun t ↦ lowerZ Q id (update a e03 t) 3) (hinj_L23 3 (Or.inr rfl) a hW3) (fun t ht ↦ ?_) z₂
      rw [eval_polyInVar, map_mul, eval_rename] at ht
      rw [Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 2)]
      exact hpeel_y1 (update a e03 t) (left_ne_zero_of_mul ht) (by rw [hL_indep e03 2 (by decide) a t]; exact hA2)
        (by rw [hL_indep e03 2 (by decide) a t]; exact hW2) (fun u hw ↦ by
          rw [update_of_ne]; intro heq; have h1 := upperInitMap_012_bit_self 0 u hw; have h2 : e03.1 0 = false := by decide
          rw [heq, h2] at h1; exact Bool.false_ne_true h1)
    let S := {u : NonTop4 // u ∈ Rzz.vars}
    obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := Rzz)
      (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjS : Injective (upperInitMap 0 ∘ Subtype.val : S → InitialVertex 4) := fun x y hxy ↦
      Subtype.ext (upperInitMap_inj_on_le2 0 x.1 y.1 (hRzz_le2 x.1 x.2) (hRzz_le2 y.1 y.2) hxy)
    rw [← hR', rename_rename] at hren0
    rw [← hR', rename_injective _ hinjS (hren0.trans (map_zero _).symm), map_zero]
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
  have h1 := congrArg (MvPolynomial.eval g) (hpeel (g (w3Sub 1)) (g (w3Sub 2)))
  rw [eval_evalOneVar, eval_evalOneVar, map_zero, update_eq_self, update_eq_self] at h1
  exact h1

/-- **Step 4.2 (first half):** For every `v : NonTop4` with `v ≠ w12Sub` and `(lowerInitSub 1 v).1 0 = false`
(i.e. `v ∈ {b, w₁, w₂, w₃, w₁₃, w₂₃}`), the Wronskian of `B0 := Bhat|_{w₁₂=0}` and `A₁₁` in `v` vanishes! -/
theorem case4C_R0_wronskian_L1_free [Infinite K] {Q : MvPolynomial (Vertex 4) K} (c : Case4CNormData Q)
    (v : NonTop4) (hv12 : v ≠ w12Sub) (hbit0 : (lowerInitSub 1 v).1 0 = false) :
    evalZeroVar w12Sub c.d.Bhat * pderiv v c.A11 - c.A11 * pderiv v (evalZeroVar w12Sub c.d.Bhat) = 0 := by
  classical
  let B0 := evalZeroVar w12Sub c.d.Bhat
  let Wv := B0 * pderiv v c.A11 - c.A11 * pderiv v B0
  by_contra hWv_ne
  obtain ⟨Gu, hGu_ne, hGu_not_u5, hstep⟩ := step_4_1_A_y3_U0_peeled c
  have hB0_deg : ∀ u, B0.degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalZeroVar_le _ _ _).trans (c.d.hBhat_deg u)
  have hu5_L1 : lowerInitSub 1 w12Sub = u5V := by decide
  let w : InitialVertex 4 := lowerInitSub 1 v
  have hw_ne_u5 : w ≠ u5V := fun heq ↦ hv12 (lowerInitSub_injective 1 (heq.trans hu5_L1.symm))
  have hWv_not12 : w12Sub ∉ Wv.vars := by
    intro hm
    have h12_B0 : w12Sub ∉ B0.vars := notMem_vars_evalZeroVar _ _
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with ha | hb
      · exact h12_B0 ha
      · exact c.hA11_not12 (vars_pderiv_sub _ _ hb)
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with ha | hb
      · exact c.hA11_not12 ha
      · exact h12_B0 (vars_pderiv_sub _ _ hb)
  have hren_Wv_ne : rename (lowerInitSub 1) Wv ≠ 0 :=
    fun h0 ↦ hWv_ne (rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
  have hren_Wv_not_u5 : u5V ∉ (rename (lowerInitSub 1) Wv).vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) Wv hm)
    exact hWv_not12 ((lowerInitSub_injective 1 (heq.trans hu5_L1.symm)) ▸ hu)
  let G : MvPolynomial (InitialVertex 4) K := Gu * rename (lowerInitSub 1) Wv
  have hG_ne : G ≠ 0 := mul_ne_zero hGu_ne hren_Wv_ne
  have hG_not_u5 : u5V ∉ G.vars := fun hm ↦
    (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim hGu_not_u5 hren_Wv_not_u5
  -- Derive `evalZeroVar (w3Sub 3) (topASub Q) = 0`, contradicting `c.d.hA_y3_ne`!
  let A_y3 := evalZeroVar (w3Sub 3) (topASub Q)
  have hAy3_0 : A_y3 = 0 := by
    have hev1_vars (y : NonTop4) (z : K) (P : MvPolynomial NonTop4 K) :
        y ∉ (evalOneVar y z P).vars ∧ (evalOneVar y z P).vars ⊆ P.vars := by
      refine ⟨?_, ?_⟩
      · unfold evalOneVar; induction P using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add]; exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hp hq
        | mul_X p u ih =>
          rw [map_mul, aeval_X]
          refine fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim ih fun hu ↦ ?_
          by_cases h2 : u = y
          · subst h2; simp at hu
          · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton] at hu; exact h2 hu.symm
      · intro u hu; by_contra hnu; unfold evalOneVar at hu
        have hind : ∀ T : MvPolynomial NonTop4 K, (∀ x ∈ T.vars, x ≠ u) →
            u ∉ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) y (C z)) T).vars := by
          intro T hT; rw [T.as_sum, map_sum]; intro hmem
          obtain ⟨d', hd', hud'⟩ := (mem_vars_iff_mem_support u).mp hmem
          have hne : (∑ m ∈ T.support, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) y (C z))
              (monomial m (T.coeff m))).coeff d' ≠ 0 := MvPolynomial.mem_support_iff.mp hd'
          rw [coeff_sum] at hne; obtain ⟨m, hmT, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have hum' : u ∈ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) y (C z))
              (monomial m (T.coeff m))).vars :=
            (mem_vars_iff_mem_support u).mpr ⟨d', MvPolynomial.mem_support_iff.mpr hterm, hud'⟩
          rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod] at hum'
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hum') with hC | hpr
          · simp only [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at hC; exact Finset.notMem_empty u hC
          · have hpr_sub : ∀ s : Finset NonTop4, (∀ x ∈ s, x ≠ u) →
                u ∉ (∏ x ∈ s, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) y (C z))
                  ((X x : MvPolynomial NonTop4 K) ^ m x)).vars := by
              intro s hs; induction s using Finset.induction_on with
              | empty => simp
              | @insert a s' has ihs =>
                rw [Finset.prod_insert has]; intro hm'
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm') with ha' | hs'
                · rw [map_pow, aeval_X] at ha'
                  have hpow : ∀ n : ℕ, ∀ p : MvPolynomial NonTop4 K, u ∉ p.vars → u ∉ (p ^ n).vars := by
                    intro n p hp; induction n with
                    | zero => simp
                    | succ k ihk => rw [pow_succ]; exact fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim ihk hp
                  apply hpow (m a) _ _ ha'
                  by_cases h2 : a = y
                  · subst h2; simp
                  · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton]
                    exact (hs a (Finset.mem_insert_self a s')).symm
                · exact ihs (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)) hs'
            exact hpr_sub m.support (fun x hx ↦ hT x ((mem_vars_iff_mem_support x).mpr ⟨m, hmT, hx⟩)) hpr
        exact hind P (fun x hx he ↦ hnu (he ▸ hx)) hu
    have hpeel3 (z₀ z₁ z₂ : K) : evalOneVar (w3Sub 0) z₀ (evalOneVar (w3Sub 1) z₁ (evalOneVar (w3Sub 2) z₂ A_y3)) = 0 := by
      set R := evalOneVar (w3Sub 0) z₀ (evalOneVar (w3Sub 1) z₁ (evalOneVar (w3Sub 2) z₂ A_y3))
      have hR_le2 : ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        have hu1 := (hev1_vars (w3Sub 0) z₀ _).2 hu
        have hu2 := (hev1_vars (w3Sub 1) z₁ _).2 hu1
        have hu3 := (hev1_vars (w3Sub 2) z₂ _).2 hu2
        by_contra hgt
        have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
          x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact (hev1_vars (w3Sub 0) z₀ _).1 hu
        · exact (hev1_vars (w3Sub 1) z₁ _).1 hu1
        · exact (hev1_vars (w3Sub 2) z₂ _).1 hu2
        · exact notMem_vars_evalZeroVar (w3Sub 3) _ hu3
      have hren0 : rename (upperInitMap 0) R = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
        let a₀ : InitialData 4 K := update a u5V 0
        have ha₀_G : eval a₀ G ≠ 0 := by
          have : eval a₀ G = eval a G := eval_update_of_notMem hG_not_u5 a 0
          rwa [this]
        rw [map_mul, eval_rename] at ha₀_G
        have ha₀_Gu := left_ne_zero_of_mul ha₀_G
        have ha₀_Wv := right_ne_zero_of_mul ha₀_G
        have hpGu_ne : polyInVar w a₀ Gu ≠ 0 := fun h0 ↦ by
          have := congrArg (Polynomial.eval (a₀ w)) h0
          rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero] at this; exact ha₀_Gu this
        let good : Set K := {t | (polyInVar w a₀ Gu).eval t ≠ 0}
        have hgood_inf : good.Infinite :=
          (Set.Finite.infinite_compl (Finset.finite_toSet (polyInVar w a₀ Gu).roots.toFinset)).mono
            fun t ht h0 ↦ (Set.mem_compl_iff _ _).mp ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpGu_ne).mpr h0)))
        let φ : K → K := fun t ↦
          -eval (update a₀ w t ∘ lowerInitSub 1) B0 / eval (update a₀ w t ∘ lowerInitSub 1) c.A11
        have hcomp_L1 (t : K) : update a₀ w t ∘ lowerInitSub 1 = update (a₀ ∘ lowerInitSub 1) v t := funext fun u ↦ by
          dsimp only [Function.comp_apply]; by_cases hu : u = v
          · subst hu; rw [update_self, update_self]
          · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 1 he)), update_of_ne hu]; rfl
        have hφ_inj : Set.InjOn φ good := fun t₁ ht₁ t₂ ht₂ heq ↦ by
          have h1 := (hstep (update a₀ w t₁) (by rw [update_of_ne hw_ne_u5.symm]; exact update_self u5V 0 a)
            (by rwa [Set.mem_setOf_eq, eval_polyInVar] at ht₁)).1
          have h2 := (hstep (update a₀ w t₂) (by rw [update_of_ne hw_ne_u5.symm]; exact update_self u5V 0 a)
            (by rwa [Set.mem_setOf_eq, eval_polyInVar] at ht₂)).1
          have hcr := (div_eq_div_iff h1 h2).mp heq
          rw [hcomp_L1 t₁, hcomp_L1 t₂, eval_update_linear (hB0_deg v), eval_update_linear (hB0_deg v),
            eval_update_linear (c.hA11_deg v), eval_update_linear (c.hA11_deg v)] at hcr
          have hWv_eq : eval (a₀ ∘ lowerInitSub 1) Wv =
              eval (a₀ ∘ lowerInitSub 1) (evalZeroVar v B0) * eval (a₀ ∘ lowerInitSub 1) (pderiv v c.A11) -
              eval (a₀ ∘ lowerInitSub 1) (evalZeroVar v c.A11) * eval (a₀ ∘ lowerInitSub 1) (pderiv v B0) := by
            dsimp only [Wv]
            have halg : B0 * pderiv v c.A11 - c.A11 * pderiv v B0 =
                evalZeroVar v B0 * pderiv v c.A11 - evalZeroVar v c.A11 * pderiv v B0 := by
              linear_combination pderiv v c.A11 * eq_X_mul_pderiv_add_evalZeroVar (hB0_deg v) -
                pderiv v B0 * eq_X_mul_pderiv_add_evalZeroVar (c.hA11_deg v)
            rw [halg, map_sub, map_mul, map_mul]
          have hfac : (t₁ - t₂) * eval (a₀ ∘ lowerInitSub 1) Wv = 0 := by rw [hWv_eq]; linear_combination hcr
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right ha₀_Wv)
        let gbase : NonTop4 → K := update (update (a₀ ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂
        let pA : Polynomial K := polyInVar (w3Sub 0) gbase A_y3
        have hpA_0 : pA = 0 := by
          by_contra hpA_ne
          have himg_sub : φ '' good ⊆ (pA.roots.toFinset : Set K) := by
            rintro _ ⟨t, ht, rfl⟩
            have hv := (hstep (update a₀ w t) (by rw [update_of_ne hw_ne_u5.symm]; exact update_self u5V 0 a)
              (by rwa [Set.mem_setOf_eq, eval_polyInVar] at ht)).2 z₁ z₂
            have harg : eval (update gbase (w3Sub 0) (φ t)) A_y3 =
                eval (update (update (update (update a₀ w t ∘ upperInitMap 0) (w3Sub 0) (φ t)) (w3Sub 1) z₁) (w3Sub 2) z₂) A_y3 := by
              refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
              by_cases hw' : Cube.weight u.1 ≤ 2
              · have hne0 : u ≠ w3Sub 0 := fun h ↦ by subst h; revert hw'; decide
                have hne1 : u ≠ w3Sub 1 := fun h ↦ by subst h; revert hw'; decide
                have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw'; decide
                dsimp only [gbase]
                rw [update_of_ne hne0, update_of_ne hne2, update_of_ne hne1,
                  update_of_ne hne2, update_of_ne hne1, update_of_ne hne0, Function.comp_apply, Function.comp_apply]
                rw [update_of_ne]; intro heq
                have h1 := upperInitMap_012_bit_self 0 u hw'
                rw [heq, hbit0] at h1; exact Bool.false_ne_true h1
              · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
                have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
                  x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
                rcases hmem with rfl | rfl | rfl | rfl
                · rw [update_self, update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), update_self]
                · dsimp only [gbase]
                  rw [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), update_self,
                    update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), update_self]
                · dsimp only [gbase]
                  rw [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), update_self, update_self]
                · exact absurd hu (notMem_vars_evalZeroVar (w3Sub 3) _)
            exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpA_ne).mpr
              (by rw [Polynomial.IsRoot.def, eval_polyInVar, harg]; exact hv)))
          exact (Finset.finite_toSet _).not_infinite ((hgood_inf.image hφ_inj).mono himg_sub)
        have h0 := congrArg (Polynomial.eval z₀) hpA_0
        rw [eval_polyInVar, Polynomial.eval_zero] at h0
        rw [eval_rename, eval_evalOneVar, eval_evalOneVar, eval_evalOneVar]
        have harg2 : eval (update (update (update (a ∘ upperInitMap 0) (w3Sub 0) z₀) (w3Sub 1) z₁) (w3Sub 2) z₂) A_y3 =
            eval (update gbase (w3Sub 0) z₀) A_y3 := by
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          by_cases hw' : Cube.weight u.1 ≤ 2
          · have hne0 : u ≠ w3Sub 0 := fun h ↦ by subst h; revert hw'; decide
            have hne1 : u ≠ w3Sub 1 := fun h ↦ by subst h; revert hw'; decide
            have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw'; decide
            dsimp only [gbase, a₀]
            rw [update_of_ne hne2, update_of_ne hne1, update_of_ne hne0,
              update_of_ne hne0, update_of_ne hne2, update_of_ne hne1, Function.comp_apply, Function.comp_apply]
            rw [update_of_ne]; intro heq
            have h1 := upperInitMap_012_bit_self 0 u hw'
            have h2 : u5V.1 0 = false := by decide
            rw [heq, h2] at h1; exact Bool.false_ne_true h1
          · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
            have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
              x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
            rcases hmem with rfl | rfl | rfl | rfl
            · rw [update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), update_self, update_self]
            · dsimp only [gbase]
              rw [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), update_self,
                update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), update_self]
            · dsimp only [gbase]
              rw [update_self, update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), update_self]
            · exact absurd hu (notMem_vars_evalZeroVar (w3Sub 3) _)
        rw [harg2, h0]
      let S := {u : NonTop4 // u ∈ R.vars}
      obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := R)
        (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
      have hinjS : Injective (upperInitMap 0 ∘ Subtype.val : S → InitialVertex 4) := fun x y hxy ↦
        Subtype.ext (upperInitMap_inj_on_le2 0 x.1 y.1 (hR_le2 x.1 x.2) (hR_le2 y.1 y.2) hxy)
      rw [← hR', rename_rename] at hren0
      rw [← hR', rename_injective _ hinjS (hren0.trans (map_zero _).symm), map_zero]
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
    have h1 := congrArg (MvPolynomial.eval g) (hpeel3 (g (w3Sub 0)) (g (w3Sub 1)) (g (w3Sub 2)))
    rw [eval_evalOneVar, eval_evalOneVar, eval_evalOneVar, map_zero, update_eq_self, update_eq_self, update_eq_self] at h1
    exact h1
  exact c.d.hA_y3_ne hAy3_0

/-- **Step 4.2 (complete):** `R₀ = -Bhat|_{w₁₂=0} / A₁₁` restricts to a non-constant coprime multiaffine ratio
`-rename tupleM βt / rename tupleM αt` in `tupleM = (w₀₃, y₂, y₁)`! -/
theorem step_4_2_R0_tupleM [Infinite K] {Q : MvPolynomial (Vertex 4) K} (c : Case4CNormData Q) :
    ∃ αt βt : MvPolynomial (Fin 3) K,
      αt ≠ 0 ∧ βt ≠ 0 ∧ IsRelPrime αt βt ∧
      (∀ i : Fin 3, αt.degreeOf i ≤ 1) ∧ (∀ i : Fin 3, βt.degreeOf i ≤ 1) ∧
      (∀ lam : K, βt ≠ C lam * αt) ∧
      rename tupleM αt * evalZeroVar w12Sub c.d.Bhat = rename tupleM βt * c.A11 := by
  classical
  let B0 := evalZeroVar w12Sub c.d.Bhat
  have hB0_deg : ∀ u, B0.degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalZeroVar_le _ _ _).trans (c.d.hBhat_deg u)
  -- Step 1: Wronskian `B0 * ∂_v A11 - A11 * ∂_v B0 = 0` for EVERY `v ∉ Set.range tupleM`!
  have hW_zero (v : NonTop4) (hv : v ∉ Set.range tupleM) :
      B0 * pderiv v c.A11 - c.A11 * pderiv v B0 = 0 := by
    by_cases hv12 : v = w12Sub
    · subst hv12
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars c.hA11_not12, MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar _ _)]
      ring
    · by_cases hb0 : (lowerInitSub 1 v).1 0 = false
      · exact case4C_R0_wronskian_L1_free c v hv12 hb0
      · -- Check `v = w3Sub 3` (excluded from both `B0` and `c.A11`) vs `revNonTop v` has `(lowerInitSub 1 _).1 0 = false`!
        by_cases hv3 : v = w3Sub 3
        · subst hv3
          have h3B : w3Sub 3 ∉ B0.vars := fun hm ↦ c.d.hnot3 (vars_evalZeroVar_subset _ _ hm)
          rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars c.hA11_not3, MvPolynomial.pderiv_eq_zero_of_notMem_vars h3B]; ring
        · have hrev_12 : revNonTop v ≠ w12Sub := fun heq ↦
            hv12 (revNonTop_injective (heq.trans revNonTop_w12Sub.symm))
          have hrev_b0 : (lowerInitSub 1 (revNonTop v)).1 0 = false := by
            have hall : ∀ x : NonTop4,
                x = w12Sub ∨ x = w3Sub 3 ∨ x = tupleM 0 ∨ x = tupleM 1 ∨ x = tupleM 2 ∨
                (lowerInitSub 1 x).1 0 = false ∨ (lowerInitSub 1 (revNonTop x)).1 0 = false := by decide
            rcases hall v with h | h | h | h | h | h | h
            · exact absurd h hv12
            · exact absurd h hv3
            · exact absurd ⟨0, h.symm⟩ hv
            · exact absurd ⟨1, h.symm⟩ hv
            · exact absurd ⟨2, h.symm⟩ hv
            · exact absurd h hb0
            · exact h
          have hW_rev := case4C_R0_wronskian_L1_free c.rev (revNonTop v) hrev_12 hrev_b0
          have hB0_rev : evalZeroVar w12Sub c.rev.d.Bhat = rename revNonTop B0 := by
            change evalZeroVar w12Sub (rename revNonTop c.d.Bhat) = rename revNonTop B0
            rw [evalZeroVar_rename_revNonTop, revNonTop_w12Sub]
          have hA11_rev : c.rev.A11 = rename revNonTop c.A11 := rfl
          rw [hB0_rev, hA11_rev, pderiv_rename_revNonTop, pderiv_rename_revNonTop, revNonTop_involutive,
            ← map_mul, ← map_mul, ← map_sub] at hW_rev
          exact rename_injective _ revNonTop_injective (hW_rev.trans (map_zero _).symm)
  -- Step 2: Factor out `g = gcd(c.A11, B0)` in UFD `MvPolynomial NonTop4 K`!
  obtain ⟨g, A_red, B_red, hA_eq, hB_eq, hB_red_ne, hirr⟩ := exists_coprime_factorization c.A11 B0 c.hB12_ne
  have hA_red_ne : A_red ≠ 0 := right_ne_zero_of_mul (hA_eq ▸ c.hA11_ne)
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hA_eq ▸ c.hA11_ne)
  have hrel : IsRelPrime A_red B_red := by
    intro R hRA hRB
    by_contra hnu
    have hR_ne : R ≠ 0 := fun h0 ↦ hA_red_ne (zero_dvd_iff.mp (h0 ▸ hRA))
    obtain ⟨P, hP_irr, hPR⟩ := WfDvdMonoid.exists_irreducible_factor hnu hR_ne
    exact hirr P hP_irr ⟨hPR.trans hRA, hPR.trans hRB⟩
  have hA_red_deg : ∀ u, A_red.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le c.hA11_ne ⟨g, by rw [hA_eq, mul_comm]⟩ u).trans (c.hA11_deg u)
  have hB_red_deg : ∀ u, B_red.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le c.hB12_ne ⟨g, by rw [show evalZeroVar w12Sub c.d.Bhat = B0 from rfl, hB_eq, mul_comm]⟩ u).trans (hB0_deg u)
  have hvars_sub : (A_red.vars : Set NonTop4) ⊆ Set.range tupleM ∧ (B_red.vars : Set NonTop4) ⊆ Set.range tupleM := by
    have hnot (v : NonTop4) (hv : v ∉ Set.range tupleM) : v ∉ A_red.vars ∧ v ∉ B_red.vars := by
      have hWv := hW_zero v hv
      rw [hA_eq, hB_eq, Derivation.leibniz, Derivation.leibniz] at hWv
      have hfac : g ^ 2 * (B_red * pderiv v A_red - A_red * pderiv v B_red) = 0 := by
        simp only [smul_eq_mul] at hWv; linear_combination hWv
      have hW_red : B_red * pderiv v A_red - A_red * pderiv v B_red = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hg_ne)
      exact notMem_vars_of_isRelPrime_wronskian hrel hA_red_deg hB_red_deg hW_red
    exact ⟨fun v hv ↦ by by_contra hnv; exact (hnot v hnv).1 hv,
           fun v hv ↦ by by_contra hnv; exact (hnot v hnv).2 hv⟩
  obtain ⟨αt, hαt_eq⟩ := exists_rename_eq_of_vars_subset tupleM_injective hvars_sub.1
  obtain ⟨βt, hβt_eq⟩ := exists_rename_eq_of_vars_subset tupleM_injective hvars_sub.2
  have hαt_ne : αt ≠ 0 := fun h0 ↦ hA_red_ne (by rw [← hαt_eq, h0, map_zero])
  have hβt_ne : βt ≠ 0 := fun h0 ↦ hB_red_ne (by rw [← hβt_eq, h0, map_zero])
  have hrel_t : IsRelPrime αt βt := by
    intro D hD1 hD2
    have hDu : IsUnit (rename tupleM D) := hrel (hαt_eq ▸ map_dvd (rename tupleM) hD1) (hβt_eq ▸ map_dvd (rename tupleM) hD2)
    have hDc : rename tupleM D = C ((rename tupleM D).coeff 0) := by
      ext m; by_cases hm : m = 0
      · subst hm; simp
      · simp [coeff_C, Ne.symm hm, isNilpotent_iff_eq_zero.mp ((MvPolynomial.isUnit_iff.mp hDu).2 m hm)]
    have hD_eq : D = C ((rename tupleM D).coeff 0) :=
      rename_injective tupleM tupleM_injective (by rw [rename_C]; exact hDc)
    rw [hD_eq]; exact ((MvPolynomial.isUnit_iff.mp hDu).1).map C
  have hαt_deg : ∀ i : Fin 3, αt.degreeOf i ≤ 1 := fun i ↦ by
    rw [← degreeOf_rename_of_injective tupleM_injective i, hαt_eq]; exact hA_red_deg _
  have hβt_deg : ∀ i : Fin 3, βt.degreeOf i ≤ 1 := fun i ↦ by
    rw [← degreeOf_rename_of_injective tupleM_injective i, hβt_eq]; exact hB_red_deg _
  have hratio : rename tupleM αt * B0 = rename tupleM βt * c.A11 := by
    rw [hαt_eq, hβt_eq, hA_eq, hB_eq]; ring
  have hnonconst : ∀ lam : K, βt ≠ C lam * αt := fun lam heq ↦ by
    have hB0_eq : B0 = C lam * c.A11 := by
      have h1 := hratio
      rw [heq, map_mul, rename_C, mul_assoc] at h1
      have h2 : rename tupleM αt * (B0 - C lam * c.A11) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (hαt_eq ▸ hA_red_ne))
    exact false_of_case4C_const c (c₀ := -lam) (by rw [neg_neg]; exact hB0_eq)
  exact ⟨αt, βt, hαt_ne, hβt_ne, hrel_t, hαt_deg, hβt_deg, hnonconst, hratio⟩


/-! ## Section 3. Step 4.3 — Exact Factorizations `(4.8)` and `(4.10)` and `Case4CFacData` -/

/-- Step 4.3a: `evalZeroVar (w3Sub 3) (topASub Q) = H0 * (rename tuple3 βt + X (w3Sub 0) * rename tuple3 αt)`. -/
private theorem step_4_3_A_y3_fac [Infinite K] {Q : MvPolynomial (Vertex 4) K} (c : Case4CNormData Q)
    {αt βt : MvPolynomial (Fin 3) K} (hαt_ne : αt ≠ 0) (hβt_ne : βt ≠ 0) (hrel : IsRelPrime αt βt)
    (hratio : rename tupleM αt * evalZeroVar w12Sub c.d.Bhat = rename tupleM βt * c.A11) :
    ∃ H0 : MvPolynomial NonTop4 K,
      H0 ≠ 0 ∧ w3Sub 0 ∉ H0.vars ∧ w3Sub 3 ∉ H0.vars ∧ (∀ u : NonTop4, H0.degreeOf u ≤ 1) ∧
      evalZeroVar (w3Sub 3) (topASub Q) = H0 * (rename tuple3 βt + X (w3Sub 0) * rename tuple3 αt) := by
  classical
  have hMA := c.d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  let B0 := evalZeroVar w12Sub c.d.Bhat
  let A_y3 := evalZeroVar (w3Sub 3) (topASub Q)
  let A0 := evalZeroVar (w3Sub 0) A_y3
  let A1 := pderiv (w3Sub 0) A_y3
  have hAy3_dec : A_y3 = A0 + X (w3Sub 0) * A1 := by
    have := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 0) (topASub Q)).trans (hA_deg _))
    dsimp only [A0, A1, A_y3]; linear_combination this
  have hAy3_not3 : w3Sub 3 ∉ A_y3.vars := notMem_vars_evalZeroVar _ _
  have hA0_not : w3Sub 0 ∉ A0.vars ∧ w3Sub 3 ∉ A0.vars :=
    ⟨notMem_vars_evalZeroVar _ _, fun hm ↦ hAy3_not3 (vars_evalZeroVar_subset _ _ hm)⟩
  have hA1_not : w3Sub 0 ∉ A1.vars ∧ w3Sub 3 ∉ A1.vars :=
    ⟨notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)),
     fun hm ↦ hAy3_not3 (vars_pderiv_sub _ _ hm)⟩
  have hT3_not : (w3Sub 0 ∉ (rename tuple3 αt).vars ∧ w3Sub 3 ∉ (rename tuple3 αt).vars) ∧
      (w3Sub 0 ∉ (rename tuple3 βt).vars ∧ w3Sub 3 ∉ (rename tuple3 βt).vars) :=
    ⟨⟨(tuple_notMem_excluded 1 αt).2.1, (tuple_notMem_excluded 1 αt).2.2⟩,
     ⟨(tuple_notMem_excluded 1 βt).2.1, (tuple_notMem_excluded 1 βt).2.2⟩⟩
  let R : MvPolynomial NonTop4 K := A0 * rename tuple3 αt - A1 * rename tuple3 βt
  have hR_not03 : w3Sub 0 ∉ R.vars ∧ w3Sub 3 ∉ R.vars := by
    refine ⟨?_, ?_⟩ <;> (intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2 <;>
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ (by assumption)) with ha | hb)
    · exact hA0_not.1 ha
    · exact hT3_not.1.1 hb
    · exact hA1_not.1 ha
    · exact hT3_not.2.1 hb
    · exact hA0_not.2 ha
    · exact hT3_not.1.2 hb
    · exact hA1_not.2 ha
    · exact hT3_not.2.2 hb
  -- Prove `R = 0` from `step_4_1_A_y3_U0_peeled c` and `upper0_tuple3_eq_lower1_tupleM`!
  have hR_zero : R = 0 := by
    obtain ⟨Gu, hGu_ne, hGu_not_u5, hstep⟩ := step_4_1_A_y3_U0_peeled c
    have hαM_ne : rename tupleM αt ≠ 0 :=
      fun h0 ↦ hαt_ne (rename_injective _ tupleM_injective (h0.trans (map_zero _).symm))
    have hren_αM_ne : rename (lowerInitSub 1) (rename tupleM αt) ≠ 0 :=
      fun h0 ↦ hαM_ne (rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
    have hren_αM_not_u5 : u5V ∉ (rename (lowerInitSub 1) (rename tupleM αt)).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) _ hm)
      exact (tuple_notMem_excluded 3 αt).1
        ((lowerInitSub_injective 1 (heq.trans (by decide : u5V = lowerInitSub 1 w12Sub))) ▸ hu)
    let G : MvPolynomial (InitialVertex 4) K := Gu * rename (lowerInitSub 1) (rename tupleM αt)
    have hG_ne : G ≠ 0 := mul_ne_zero hGu_ne hren_αM_ne
    have hG_not_u5 : u5V ∉ G.vars := fun hm ↦
      (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim hGu_not_u5 hren_αM_not_u5
    have hev1_vars (y : NonTop4) (z : K) (P : MvPolynomial NonTop4 K) :
        y ∉ (evalOneVar y z P).vars ∧ (evalOneVar y z P).vars ⊆ P.vars := by
      refine ⟨?_, ?_⟩
      · unfold evalOneVar; induction P using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add]; exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hp hq
        | mul_X p u ih =>
          rw [map_mul, aeval_X]
          refine fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim ih fun hu ↦ ?_
          by_cases h2 : u = y
          · subst h2; simp at hu
          · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton] at hu; exact h2 hu.symm
      · intro u hu; by_contra hnu; unfold evalOneVar at hu
        have hind : ∀ T : MvPolynomial NonTop4 K, (∀ x ∈ T.vars, x ≠ u) →
            u ∉ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) y (C z)) T).vars := by
          intro T hT; rw [T.as_sum, map_sum]; intro hmem
          obtain ⟨d', hd', hud'⟩ := (mem_vars_iff_mem_support u).mp hmem
          have hne : (∑ m ∈ T.support, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) y (C z))
              (monomial m (T.coeff m))).coeff d' ≠ 0 := MvPolynomial.mem_support_iff.mp hd'
          rw [coeff_sum] at hne; obtain ⟨m, hmT, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have hum' : u ∈ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) y (C z))
              (monomial m (T.coeff m))).vars :=
            (mem_vars_iff_mem_support u).mpr ⟨d', MvPolynomial.mem_support_iff.mpr hterm, hud'⟩
          rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod] at hum'
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hum') with hC | hpr
          · simp only [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at hC; exact Finset.notMem_empty u hC
          · have hpr_sub : ∀ s : Finset NonTop4, (∀ x ∈ s, x ≠ u) →
                u ∉ (∏ x ∈ s, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) y (C z))
                  ((X x : MvPolynomial NonTop4 K) ^ m x)).vars := by
              intro s hs; induction s using Finset.induction_on with
              | empty => simp
              | @insert a s' has ihs =>
                rw [Finset.prod_insert has]; intro hm'
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm') with ha' | hs'
                · rw [map_pow, aeval_X] at ha'
                  have hpow : ∀ n : ℕ, ∀ p : MvPolynomial NonTop4 K, u ∉ p.vars → u ∉ (p ^ n).vars := by
                    intro n p hp; induction n with
                    | zero => simp
                    | succ k ihk => rw [pow_succ]; exact fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim ihk hp
                  apply hpow (m a) _ _ ha'
                  by_cases h2 : a = y
                  · subst h2; simp
                  · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton]
                    exact (hs a (Finset.mem_insert_self a s')).symm
                · exact ihs (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)) hs'
            exact hpr_sub m.support (fun x hx ↦ hT x ((mem_vars_iff_mem_support x).mpr ⟨m, hmT, hx⟩)) hpr
        exact hind P (fun x hx he ↦ hnu (he ▸ hx)) hu
    have hpeel2 (z₁ z₂ : K) : evalOneVar (w3Sub 1) z₁ (evalOneVar (w3Sub 2) z₂ R) = 0 := by
      set Rzz := evalOneVar (w3Sub 1) z₁ (evalOneVar (w3Sub 2) z₂ R)
      have hRzz_le2 : ∀ u ∈ Rzz.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        have hu1 := (hev1_vars (w3Sub 1) z₁ _).2 hu
        have hu2 := (hev1_vars (w3Sub 2) z₂ _).2 hu1
        by_contra hgt
        have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
          x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hR_not03.1 hu2
        · exact (hev1_vars (w3Sub 1) z₁ _).1 hu
        · exact (hev1_vars (w3Sub 2) z₂ _).1 hu1
        · exact hR_not03.2 hu2
      have hren0 : rename (upperInitMap 0) Rzz = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
        let a₀ : InitialData 4 K := update a u5V 0
        have ha₀_G : eval a₀ G ≠ 0 := by
          have : eval a₀ G = eval a G := eval_update_of_notMem hG_not_u5 a 0
          rwa [this]
        rw [map_mul, eval_rename] at ha₀_G
        have ha₀_Gu := left_ne_zero_of_mul ha₀_G
        have ha₀_αM := right_ne_zero_of_mul ha₀_G
        have hst := hstep a₀ (update_self _ _ _) ha₀_Gu
        have hA11_ne := hst.1
        have hvan := hst.2 z₁ z₂
        let r1 : K := -eval (a₀ ∘ lowerInitSub 1) B0 / eval (a₀ ∘ lowerInitSub 1) c.A11
        have hrat_a : eval (a₀ ∘ lowerInitSub 1) (rename tupleM αt) * eval (a₀ ∘ lowerInitSub 1) B0 =
            eval (a₀ ∘ lowerInitSub 1) (rename tupleM βt) * eval (a₀ ∘ lowerInitSub 1) c.A11 := by
          have := congrArg (MvPolynomial.eval (a₀ ∘ lowerInitSub 1)) hratio
          simpa only [map_mul] using this
        have hr1_eq : r1 = -eval (a₀ ∘ lowerInitSub 1) (rename tupleM βt) / eval (a₀ ∘ lowerInitSub 1) (rename tupleM αt) := by
          dsimp only [r1]; rw [div_eq_div_iff hA11_ne ha₀_αM]; linear_combination -hrat_a
        have hT3_M (P : MvPolynomial (Fin 3) K) :
            eval (update (update (a₀ ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) (rename tuple3 P) =
              eval (a₀ ∘ lowerInitSub 1) (rename tupleM P) := by
          rw [eval_rename, eval_rename]; refine congrArg (fun f ↦ eval f P) (funext fun i ↦ ?_)
          dsimp only [Function.comp_apply]
          have hne1 : tuple3 i ≠ w3Sub 1 := by fin_cases i <;> decide
          have hne2 : tuple3 i ≠ w3Sub 2 := by fin_cases i <;> decide
          rw [update_of_ne hne2, update_of_ne hne1, Function.comp_apply, upper0_tuple3_eq_lower1_tupleM i]
        have hA_ev : eval (update (update (a₀ ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) A0 +
            r1 * eval (update (update (a₀ ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) A1 = 0 := by
          change eval _ A_y3 = 0 at hvan
          rw [hAy3_dec, map_add, map_mul, eval_X] at hvan
          have h0 : update (update (update (a₀ ∘ upperInitMap 0) (w3Sub 0) r1) (w3Sub 1) z₁) (w3Sub 2) z₂ (w3Sub 0) = r1 := by
            rw [update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), update_self]
          have hnot (P : MvPolynomial NonTop4 K) (hP0 : w3Sub 0 ∉ P.vars) :
              eval (update (update (update (a₀ ∘ upperInitMap 0) (w3Sub 0) r1) (w3Sub 1) z₁) (w3Sub 2) z₂) P =
                eval (update (update (a₀ ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) P := by
            refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
            by_cases h2 : u = w3Sub 2; subst h2; simp
            rw [update_of_ne h2, update_of_ne h2]
            by_cases h1 : u = w3Sub 1; subst h1; simp
            rw [update_of_ne h1, update_of_ne h1, update_of_ne (fun (he : u = w3Sub 0) ↦ by subst he; exact hP0 hu)]
          rw [h0, hnot A0 hA0_not.1, hnot A1 hA1_not.1] at hvan; exact hvan
        have hR_a0 : eval (update (update (a₀ ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) R = 0 := by
          dsimp only [R]; rw [map_sub, map_mul, map_mul, hT3_M αt, hT3_M βt]
          rw [hr1_eq] at hA_ev
          have h1 := congrArg (fun x ↦ eval (a₀ ∘ lowerInitSub 1) (rename tupleM αt) * x) hA_ev
          rw [mul_zero] at h1; field_simp [ha₀_αM] at h1
          linear_combination h1
        rw [eval_rename, eval_evalOneVar, eval_evalOneVar]
        have harg : eval (update (update (a ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) R =
            eval (update (update (a₀ ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) R := by
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          by_cases hw : Cube.weight u.1 ≤ 2
          · have hne1 : u ≠ w3Sub 1 := fun h ↦ by subst h; revert hw; decide
            have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw; decide
            rw [update_of_ne hne2, update_of_ne hne1, update_of_ne hne2, update_of_ne hne1,
              Function.comp_apply, Function.comp_apply]
            dsimp only [a₀]; rw [update_of_ne]; intro heq
            have h1 := upperInitMap_012_bit_self 0 u hw; have h2 : u5V.1 0 = false := by decide
            rw [heq, h2] at h1; exact Bool.false_ne_true h1
          · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
            have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
              x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
            rcases hmem with rfl | rfl | rfl | rfl
            · exact absurd hu hR_not03.1
            · rw [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), update_self,
                update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), update_self]
            · rw [update_self, update_self]
            · exact absurd hu hR_not03.2
        rw [harg, hR_a0]
      let S := {u : NonTop4 // u ∈ Rzz.vars}
      obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := Rzz)
        (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
      have hinjS : Injective (upperInitMap 0 ∘ Subtype.val : S → InitialVertex 4) := fun x y hxy ↦
        Subtype.ext (upperInitMap_inj_on_le2 0 x.1 y.1 (hRzz_le2 x.1 x.2) (hRzz_le2 y.1 y.2) hxy)
      rw [← hR', rename_rename] at hren0
      rw [← hR', rename_injective _ hinjS (hren0.trans (map_zero _).symm), map_zero]
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
    have h1 := congrArg (MvPolynomial.eval g) (hpeel2 (g (w3Sub 1)) (g (w3Sub 2)))
    rw [eval_evalOneVar, eval_evalOneVar, map_zero, update_eq_self, update_eq_self] at h1; exact h1
  -- By UFD (`IsRelPrime (rename tuple3 αt) (rename tuple3 βt)`), `rename tuple3 βt ∣ A0`!
  have hrel3 : IsRelPrime (rename tuple3 αt) (rename tuple3 βt) :=
    isRelPrime_rename_of_injective tuple3_injective (Or.inl hαt_ne) hrel
  have hA0_eq : A0 * rename tuple3 αt = A1 * rename tuple3 βt := sub_eq_zero.mp hR_zero
  have hdvd_A0 : rename tuple3 βt ∣ A0 :=
    hrel3.symm.dvd_of_dvd_mul_right ⟨A1, by rw [hA0_eq, mul_comm]⟩
  obtain ⟨H0, hH0_eq⟩ := hdvd_A0
  have hβ3_ne : rename tuple3 βt ≠ 0 :=
    fun h0 ↦ hβt_ne (rename_injective _ tuple3_injective (h0.trans (map_zero _).symm))
  have hA1_eq : A1 = H0 * rename tuple3 αt := by
    have h1 : rename tuple3 βt * (A1 - H0 * rename tuple3 αt) = 0 := by
      have := hA0_eq; rw [hH0_eq] at this; linear_combination -this
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hβ3_ne)
  have hfac : A_y3 = H0 * (rename tuple3 βt + X (w3Sub 0) * rename tuple3 αt) := by
    rw [hAy3_dec, hH0_eq, hA1_eq]; ring
  have hH0_ne : H0 ≠ 0 := fun h0 ↦ c.d.hA_y3_ne (by change A_y3 = 0; rw [hfac, h0, zero_mul])
  have hvars_dvd : ∀ {D P : MvPolynomial NonTop4 K}, P ≠ 0 → D ∣ P → D.vars ⊆ P.vars := by
    intro D P hP ⟨E, hPE⟩ v hv
    have hD0 : D ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, zero_mul])
    have hE0 : E ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, mul_zero])
    by_contra hnv
    have hdegP : P.degreeOf v = 0 := notMem_vars_iff_degreeOf_eq_zero.mp hnv
    have hdegD : D.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
    rw [hPE, MvPolynomial.degreeOf_mul_eq hD0 hE0] at hdegP; omega
  have hA0_ne : A0 ≠ 0 := fun h0 ↦ by
    rw [hH0_eq] at h0; exact (mul_eq_zero.mp h0).elim hβ3_ne hH0_ne
  have hH0_sub : H0.vars ⊆ A0.vars := hvars_dvd hA0_ne ⟨rename tuple3 βt, by rw [hH0_eq, mul_comm]⟩
  have hH0_deg : ∀ u : NonTop4, H0.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le hA0_ne ⟨rename tuple3 βt, by rw [hH0_eq, mul_comm]⟩ u).trans
      ((degreeOf_evalZeroVar_le _ _ _).trans ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg u)))
  exact ⟨H0, hH0_ne, fun hm ↦ hA0_not.1 (hH0_sub hm), fun hm ↦ hA0_not.2 (hH0_sub hm), hH0_deg, hfac⟩

/-- Step 4.3b: Exact factorization `(4.8)` of `topASub Q`! -/
private theorem step_4_3_eq_4_8 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (c : Case4CNormData Q)
    {αt βt : MvPolynomial (Fin 3) K} (hαt_ne : αt ≠ 0) (hβt_ne : βt ≠ 0) (hrel : IsRelPrime αt βt)
    (hαt_deg : ∀ i : Fin 3, αt.degreeOf i ≤ 1) (hβt_deg : ∀ i : Fin 3, βt.degreeOf i ≤ 1)
    (hratio : rename tupleM αt * evalZeroVar w12Sub c.d.Bhat = rename tupleM βt * c.A11) :
    ∃ Htilde Δ : MvPolynomial NonTop4 K,
      Htilde ≠ 0 ∧
      w12Sub ∉ Htilde.vars ∧ w3Sub 0 ∉ Htilde.vars ∧ w3Sub 3 ∉ Htilde.vars ∧
      (∀ u : NonTop4, Htilde.degreeOf u ≤ 1) ∧
      w3Sub 0 ∉ Δ.vars ∧ w3Sub 3 ∉ Δ.vars ∧
      (∀ u : NonTop4, Δ.degreeOf u ≤ 1) ∧
      evalZeroVar w12Sub Δ = c.A11 ∧
      topASub Q =
        X w12Sub * Htilde * (rename tuple0 βt + X (w3Sub 3) * rename tuple0 αt) *
          (rename tuple3 βt + X (w3Sub 0) * rename tuple3 αt) +
        X (w3Sub 0) * X (w3Sub 3) * Δ := by
  classical
  have hMA := c.d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  obtain ⟨H0, hH0_ne, hH0_not0, hH0_not3, hH0_deg, hAy3_fac⟩ :=
    step_4_3_A_y3_fac c hαt_ne hβt_ne hrel hratio
  -- Apply `step_4_3_A_y3_fac` to `c.rev` with `(rename sw3 αt, rename sw3 βt)`!
  have hsw3_inj : Injective sw3 := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sw3]
  have hαr_ne : rename sw3 αt ≠ 0 := fun h0 ↦ hαt_ne (rename_injective _ hsw3_inj (h0.trans (map_zero _).symm))
  have hβr_ne : rename sw3 βt ≠ 0 := fun h0 ↦ hβt_ne (rename_injective _ hsw3_inj (h0.trans (map_zero _).symm))
  have hrel_r : IsRelPrime (rename sw3 αt) (rename sw3 βt) := isRelPrime_rename_of_injective hsw3_inj (Or.inl hαt_ne) hrel
  have hrat_r : rename tupleM (rename sw3 αt) * evalZeroVar w12Sub c.rev.d.Bhat =
      rename tupleM (rename sw3 βt) * c.rev.A11 := by
    have h1 := congrArg (rename revNonTop) hratio
    rw [map_mul, map_mul, rename_rename, rename_rename] at h1
    have hM_sw : revNonTop ∘ tupleM = tupleM ∘ sw3 := funext fun i ↦ by fin_cases i <;> decide
    rw [hM_sw, ← rename_rename, ← rename_rename] at h1
    have hB_r : evalZeroVar w12Sub c.rev.d.Bhat = rename revNonTop (evalZeroVar w12Sub c.d.Bhat) := by
      change evalZeroVar w12Sub (rename revNonTop c.d.Bhat) = _
      rw [evalZeroVar_rename_revNonTop, revNonTop_w12Sub]
    rw [hB_r]; exact h1
  obtain ⟨H0', hH0'_ne, hH0'_not0, hH0'_not3, _, hAy3_rev⟩ :=
    step_4_3_A_y3_fac c.rev hαr_ne hβr_ne hrel_r hrat_r
  let H3 : MvPolynomial NonTop4 K := rename revNonTop H0'
  have hAy0_fac : evalZeroVar (w3Sub 0) (topASub Q) = H3 * (rename tuple0 βt + X (w3Sub 3) * rename tuple0 αt) := by
    have h1 := congrArg (rename revNonTop) hAy3_rev
    rw [topASub_revDirPoly' hMA, evalZeroVar_rename_revNonTop, revNonTop_w3Sub_3,
      rename_rename, show revNonTop ∘ revNonTop = id from funext revNonTop_involutive, rename_id] at h1
    rw [map_mul, map_add, map_mul, rename_X, revNonTop_w3Sub_0, rename_rename, rename_rename,
      rename_rename, rename_rename] at h1
    have hT3_sw : (revNonTop ∘ tuple3) ∘ sw3 = tuple0 := funext fun i ↦ by fin_cases i <;> decide
    rw [hT3_sw] at h1; exact h1
  have hH3_not0 : w3Sub 0 ∉ H3.vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop H0' hm)
    exact hH0'_not3 ((revNonTop_injective (heq.trans revNonTop_w3Sub_3.symm)) ▸ hu)
  have hH3_not3 : w3Sub 3 ∉ H3.vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop H0' hm)
    exact hH0'_not0 ((revNonTop_injective (heq.trans revNonTop_w3Sub_0.symm)) ▸ hu)
  -- Compare at `y₀ = y₃ = 0`: `H0 * βT3 = H3 * βT0`!
  have h00_eq : H0 * rename tuple3 βt = H3 * rename tuple0 βt := by
    have hL : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q)) = H0 * rename tuple3 βt := by
      rw [hAy3_fac, evalZeroVar_mul, evalZeroVar_eq_self_of_notMem_vars hH0_not0, evalZeroVar_add,
        evalZeroVar_mul, evalZeroVar_X_self, zero_mul, add_zero,
        evalZeroVar_eq_self_of_notMem_vars (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 βt).2.1)]
    have hR : evalZeroVar (w3Sub 3) (evalZeroVar (w3Sub 0) (topASub Q)) = H3 * rename tuple0 βt := by
      rw [hAy0_fac, evalZeroVar_mul, evalZeroVar_eq_self_of_notMem_vars hH3_not3, evalZeroVar_add,
        evalZeroVar_mul, evalZeroVar_X_self, zero_mul, add_zero,
        evalZeroVar_eq_self_of_notMem_vars (tuple0_eq_v12_fun ▸ (tuple_notMem_excluded 2 βt).2.2)]
    rw [← hL, ← hR, evalZeroVar_comm]
  have hrel03 : IsRelPrime (rename tuple0 βt) (rename tuple3 βt) :=
    isRelPrime_rename_v12Tuple_of_ne (by decide : (2 : Fin 4) ≠ 1) hβt_ne hβt_ne
  obtain ⟨Hhat, hH0_hat⟩ := hrel03.dvd_of_dvd_mul_right ⟨H3, by rw [h00_eq, mul_comm]⟩
  have hβ0_ne : rename tuple0 βt ≠ 0 :=
    fun h0 ↦ hβt_ne (rename_injective _ tuple0_injective (h0.trans (map_zero _).symm))
  have hβ3_ne : rename tuple3 βt ≠ 0 :=
    fun h0 ↦ hβt_ne (rename_injective _ tuple3_injective (h0.trans (map_zero _).symm))
  have hH3_hat : H3 = rename tuple3 βt * Hhat := by
    have h1 : rename tuple0 βt * (H3 - rename tuple3 βt * Hhat) = 0 := by
      have := h00_eq; rw [hH0_hat] at this; linear_combination -this
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hβ0_ne)
  -- Evaluate `A00 = Hhat * βT0 * βT3` at `w12Sub = 0` using `c.hA_w12`: forces `evalZeroVar w12Sub Hhat = 0`!
  have hHhat_w12 : evalZeroVar w12Sub Hhat = 0 := by
    have h1 := congrArg (evalZeroVar (w3Sub 0) ∘ evalZeroVar (w3Sub 3)) c.hA_w12
    dsimp only [Function.comp_apply] at h1
    rw [evalZeroVar_comm (w3Sub 3) w12Sub, evalZeroVar_comm (w3Sub 0) w12Sub, hAy3_fac] at h1
    simp only [evalZeroVar_mul, evalZeroVar_add, evalZeroVar_X_self,
      evalZeroVar_eq_self_of_notMem_vars hH0_not0,
      evalZeroVar_eq_self_of_notMem_vars (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 βt).2.1),
      zero_mul, mul_zero, add_zero, zero_add, evalZeroVar_zero] at h1
    rw [hH0_hat, evalZeroVar_mul,
      evalZeroVar_eq_self_of_notMem_vars (F := rename tuple0 βt) (tuple0_eq_v12_fun ▸ (tuple_notMem_excluded 2 βt).1),
      evalZeroVar_eq_self_of_notMem_vars (F := rename tuple3 βt) (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 βt).1)] at h1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hβ3_ne)).resolve_left hβ0_ne
  have hHhat_ne : Hhat ≠ 0 := fun h0 ↦ hH0_ne (by rw [hH0_hat, h0, mul_zero])
  have hHhat_deg : ∀ u : NonTop4, Hhat.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le hH0_ne ⟨rename tuple0 βt, by rw [hH0_hat, mul_comm]⟩ u).trans (hH0_deg u)
  let Htilde : MvPolynomial NonTop4 K := pderiv w12Sub Hhat
  have hHhat_eq : Hhat = X w12Sub * Htilde := by
    have := eq_X_mul_pderiv_add_evalZeroVar (hHhat_deg w12Sub)
    rw [hHhat_w12, add_zero] at this; exact this
  have hH_ne : Htilde ≠ 0 := fun h0 ↦ hHhat_ne (by rw [hHhat_eq, h0, mul_zero])
  have hvars_dvd : ∀ {D P : MvPolynomial NonTop4 K}, P ≠ 0 → D ∣ P → D.vars ⊆ P.vars := by
    intro D P hP ⟨E, hPE⟩ v hv
    have hD0 : D ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, zero_mul])
    have hE0 : E ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, mul_zero])
    by_contra hnv
    have hdegP : P.degreeOf v = 0 := notMem_vars_iff_degreeOf_eq_zero.mp hnv
    have hdegD : D.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
    rw [hPE, MvPolynomial.degreeOf_mul_eq hD0 hE0] at hdegP; omega
  have hHhat_sub : Hhat.vars ⊆ H0.vars := hvars_dvd hH0_ne ⟨rename tuple0 βt, by rw [hH0_hat, mul_comm]⟩
  have hH_not12 : w12Sub ∉ Htilde.vars := notMem_vars_pderiv_of_degreeOf_le_one (hHhat_deg w12Sub)
  have hH_not0 : w3Sub 0 ∉ Htilde.vars := fun hm ↦ hH0_not0 (hHhat_sub (vars_pderiv_sub _ _ hm))
  have hH_not3 : w3Sub 3 ∉ Htilde.vars := fun hm ↦ hH0_not3 (hHhat_sub (vars_pderiv_sub _ _ hm))
  have hH_deg : ∀ u : NonTop4, Htilde.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le _ _ _).trans (hHhat_deg u)
  -- Expand `topASub Q` in `(w3Sub 0, w3Sub 3)` and define `Δ`!
  let A00 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q))
  let A10 := pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q))
  let A01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) (topASub Q))
  let A11' := pderiv (w3Sub 0) (pderiv (w3Sub 3) (topASub Q))
  have hA_dec : topASub Q = A00 + X (w3Sub 0) * A10 + X (w3Sub 3) * A01 + X (w3Sub 0) * X (w3Sub 3) * A11' := by
    have h3 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg (w3Sub 3))
    have h0e := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 0) _).trans (hA_deg _))
    have h0p := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 0) _).trans (hA_deg _))
    dsimp only [A00, A10, A01, A11']; linear_combination h3 + h0e + X (w3Sub 3) * h0p
  have hA00_eq : A00 = X w12Sub * Htilde * rename tuple0 βt * rename tuple3 βt := by
    dsimp only [A00]; rw [hAy3_fac, evalZeroVar_mul, evalZeroVar_eq_self_of_notMem_vars hH0_not0,
      evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_eq_self_of_notMem_vars (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 βt).2.1), hH0_hat, hHhat_eq]; ring
  have hA10_eq : A10 = X w12Sub * Htilde * rename tuple0 βt * rename tuple3 αt := by
    dsimp only [A10]; rw [hAy3_fac, pderiv_mul', MvPolynomial.pderiv_eq_zero_of_notMem_vars hH0_not0,
      mul_zero, add_zero, map_add, pderiv_mul',
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 βt).2.1),
      pderiv_X_self, mul_one,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 αt).2.1),
      mul_zero, zero_add, zero_add, hH0_hat, hHhat_eq]; ring
  have hA01_eq : A01 = X w12Sub * Htilde * rename tuple3 βt * rename tuple0 αt := by
    have hpd3 : evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) (topASub Q)) = pderiv (w3Sub 3) (evalZeroVar (w3Sub 0) (topASub Q)) :=
      evalZeroVar_pderiv (by decide : w3Sub 0 ≠ w3Sub 3) (hA_deg (w3Sub 3))
    dsimp only [A01]; rw [hpd3, hAy0_fac, pderiv_mul', MvPolynomial.pderiv_eq_zero_of_notMem_vars hH3_not3,
      mul_zero, add_zero, map_add, pderiv_mul',
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (tuple0_eq_v12_fun ▸ (tuple_notMem_excluded 2 βt).2.2),
      pderiv_X_self, mul_one,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (tuple0_eq_v12_fun ▸ (tuple_notMem_excluded 2 αt).2.2),
      mul_zero, zero_add, zero_add, hH3_hat, hHhat_eq]; ring
  let Δ : MvPolynomial NonTop4 K := A11' - X w12Sub * Htilde * rename tuple0 αt * rename tuple3 αt
  have h48 : topASub Q =
      X w12Sub * Htilde * (rename tuple0 βt + X (w3Sub 3) * rename tuple0 αt) *
        (rename tuple3 βt + X (w3Sub 0) * rename tuple3 αt) +
      X (w3Sub 0) * X (w3Sub 3) * Δ := by
    rw [hA_dec, hA00_eq, hA10_eq, hA01_eq]; dsimp only [Δ]; ring
  have hΔ_not : w3Sub 0 ∉ Δ.vars ∧ w3Sub 3 ∉ Δ.vars := by
    have hA11'_not0 : w3Sub 0 ∉ A11'.vars :=
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 0) _).trans (hA_deg _))
    have hA11'_not3 : w3Sub 3 ∉ A11'.vars := fun hm ↦
      notMem_vars_pderiv_of_degreeOf_le_one (hA_deg (w3Sub 3)) (vars_pderiv_sub _ _ hm)
    refine ⟨?_, ?_⟩ <;> (intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2)
    · exact hA11'_not0 h1
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2a) with h2a1 | h2a2
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2a1) with hX | hH
          · simp [MvPolynomial.vars_X] at hX; revert hX; decide
          · exact hH_not0 hH
        · exact (tuple_notMem_excluded 2 αt).2.1 h2a2
      · exact (tuple_notMem_excluded 1 αt).2.1 h2b
    · exact hA11'_not3 h1
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2a) with h2a1 | h2a2
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2a1) with hX | hH
          · simp [MvPolynomial.vars_X] at hX; revert hX; decide
          · exact hH_not3 hH
        · exact (tuple_notMem_excluded 2 αt).2.2 h2a2
      · exact (tuple_notMem_excluded 1 αt).2.2 h2b
  -- Prove `Δ` is multiaffine (`degreeOf u (X w12Sub * Htilde * αT0 * αT3) ≤ 1` for all `u`!)
  have hΔ_deg : ∀ u : NonTop4, Δ.degreeOf u ≤ 1 := fun u ↦ by
    have hA11'_deg : A11'.degreeOf u ≤ 1 :=
      (degreeOf_pderiv_le _ _ _).trans ((degreeOf_pderiv_le _ _ _).trans (hA_deg u))
    have hα0_ne : rename tuple0 αt ≠ 0 := fun h0 ↦ hαt_ne (rename_injective _ tuple0_injective (h0.trans (map_zero _).symm))
    have hα3_ne : rename tuple3 αt ≠ 0 := fun h0 ↦ hαt_ne (rename_injective _ tuple3_injective (h0.trans (map_zero _).symm))
    have hprod_deg : (X w12Sub * Htilde * rename tuple0 αt * rename tuple3 αt).degreeOf u ≤ 1 := by
      have h10_deg : A10.degreeOf u ≤ 1 :=
        (degreeOf_pderiv_le _ _ _).trans ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg u))
      have h01_deg : A01.degreeOf u ≤ 1 :=
        (degreeOf_evalZeroVar_le _ _ _).trans ((degreeOf_pderiv_le _ _ _).trans (hA_deg u))
      rw [hA10_eq, MvPolynomial.degreeOf_mul_eq (mul_ne_zero (mul_ne_zero (X_ne_zero _) hH_ne) hβ0_ne) hα3_ne,
        MvPolynomial.degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) hH_ne) hβ0_ne,
        MvPolynomial.degreeOf_mul_eq (X_ne_zero _) hH_ne] at h10_deg
      rw [hA01_eq, MvPolynomial.degreeOf_mul_eq (mul_ne_zero (mul_ne_zero (X_ne_zero _) hH_ne) hβ3_ne) hα0_ne,
        MvPolynomial.degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) hH_ne) hβ3_ne,
        MvPolynomial.degreeOf_mul_eq (X_ne_zero _) hH_ne] at h01_deg
      rw [MvPolynomial.degreeOf_mul_eq (mul_ne_zero (mul_ne_zero (X_ne_zero _) hH_ne) hα0_ne) hα3_ne,
        MvPolynomial.degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) hH_ne) hα0_ne,
        MvPolynomial.degreeOf_mul_eq (X_ne_zero _) hH_ne]
      by_cases h0 : (rename tuple0 αt).degreeOf u = 0
      · omega
      · have hu0 : u ∈ (rename tuple0 αt).vars := mem_vars_iff_degreeOf_ne_zero.mpr h0
        have h3_zero : (rename tuple3 αt).degreeOf u = 0 := by
          refine notMem_vars_iff_degreeOf_eq_zero.mp fun hu3 ↦ ?_
          obtain ⟨i0, _, he0⟩ := Finset.mem_image.mp (vars_rename tuple0 αt hu0)
          obtain ⟨i3, _, he3⟩ := Finset.mem_image.mp (vars_rename tuple3 αt hu3)
          exact absurd (congrArg Prod.fst (v12Tuple_injective (a₁ := (2, i0)) (a₂ := (1, i3)) (he0.trans he3.symm))) (by decide : (2 : Fin 4) ≠ 1)
        omega
    exact (MvPolynomial.degreeOf_sub_le u _ _).trans (max_le hA11'_deg hprod_deg)
  have hΔ_w12 : evalZeroVar w12Sub Δ = c.A11 := by
    have h1 := congrArg (evalZeroVar w12Sub) h48
    rw [c.hA_w12, evalZeroVar_add, evalZeroVar_mul, evalZeroVar_mul, evalZeroVar_mul, evalZeroVar_mul,
      evalZeroVar_X_self, zero_mul, zero_mul, zero_mul, zero_add,
      evalZeroVar_mul,
      evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w12Sub),
      evalZeroVar_X_of_ne (by decide : w3Sub 3 ≠ w12Sub)] at h1
    have h2 : X (w3Sub 0) * X (w3Sub 3) * (evalZeroVar w12Sub Δ - c.A11) = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero (X_ne_zero _) (X_ne_zero _)))
  exact ⟨Htilde, Δ, hH_ne, hH_not12, hH_not0, hH_not3, hH_deg, hΔ_not.1, hΔ_not.2, hΔ_deg, hΔ_w12, h48⟩

set_option maxHeartbeats 800000 in
/-- Step 4.3c: Expanding `(4.1)` at `a04V = ε → 0` under `(4.8)` yields the exact `a01V`-linear identity! -/
private theorem step_4_3_eps_lim [Infinite K] {Q : MvPolynomial (Vertex 4) K} (c : Case4CNormData Q)
    {αt βt : MvPolynomial (Fin 3) K} {Htilde Δ : MvPolynomial NonTop4 K}
    (hratio : rename tupleM αt * evalZeroVar w12Sub c.d.Bhat = rename tupleM βt * c.A11)
    (hH_not : w12Sub ∉ Htilde.vars ∧ w3Sub 0 ∉ Htilde.vars ∧ w3Sub 3 ∉ Htilde.vars)
    (hΔ_not : w3Sub 0 ∉ Δ.vars ∧ w3Sub 3 ∉ Δ.vars)
    (hΔ_deg : ∀ u : NonTop4, Δ.degreeOf u ≤ 1)
    (hΔ_w12 : evalZeroVar w12Sub Δ = c.A11)
    (h48 : topASub Q =
      X w12Sub * Htilde * (rename tuple0 βt + X (w3Sub 3) * rename tuple0 αt) *
        (rename tuple3 βt + X (w3Sub 0) * rename tuple3 αt) +
      X (w3Sub 0) * X (w3Sub 3) * Δ)
    (a : InitialData 4 K) (ha04 : a a04V = 0)
    (ha01 : a a01V ≠ 0) (ha14 : a a14V ≠ 0) (ha34 : a a34V ≠ 0) (hu5 : a u5V ≠ 0)
    (hA0_0 : eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 3) (topASub Q)) ≠ 0)
    (hA1 : eval (a ∘ lowerInitSub 1) (topASub Q) ≠ 0)
    (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0)
    (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0)
    (hA4_0 : eval (a ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) ≠ 0)
    (hB4 : eval (a ∘ lowerInitSub 4) c.d.Bhat ≠ 0) :
    let E1 := pderiv w12Sub (Δ * rename tupleM βt - c.d.Bhat * rename tupleM αt)
    eval (upperProf Q a 0) Htilde * eval (upperProf Q a 0) (rename tuple0 βt) *
      (eval (a ∘ lowerInitSub 1) Htilde *
        (eval (a ∘ lowerInitSub 1) (rename tuple0 βt) + a a14V * eval (a ∘ lowerInitSub 1) (rename tuple0 αt)) *
        (eval (a ∘ lowerInitSub 1) (rename tuple3 βt) + a a01V * eval (a ∘ lowerInitSub 1) (rename tuple3 αt)) *
        eval (a ∘ lowerInitSub 1) (rename tupleM βt) +
        a a01V * a a14V * eval (a ∘ lowerInitSub 1) E1) *
      eval (a ∘ lowerInitSub 0) c.d.Bhat * eval (upperProf Q a 1) (evalZeroVar w12Sub c.d.Bhat) =
    eval (upperProf Q a 1) Htilde * eval (upperProf Q a 1) (rename tuple0 βt) *
      eval (upperProf Q a 1) (rename tuple3 βt) * eval (a ∘ lowerInitSub 1) c.d.Bhat *
      eval (upperProf Q a 0) c.d.Bhat * eval (a ∘ lowerInitSub 0) Htilde *
      eval (a ∘ lowerInitSub 0) (rename tuple0 βt) *
      (eval (a ∘ lowerInitSub 1) (rename tuple3 βt) + a a01V * eval (a ∘ lowerInitSub 1) (rename tuple3 αt)) := by
  classical
  have hMA := c.d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  let aε (ε : K) : InitialData 4 K := update a a04V ε
  have haε_0 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
  have haε_Lm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) : aε ε ∘ lowerInitSub m = a ∘ lowerInitSub m :=
    funext fun u ↦ by
      dsimp only [Function.comp_apply, aε]; rw [update_of_ne]; intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hzm_indep (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) : lowerZ Q id (aε ε) m = lowerZ Q id a m := by
    rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm m hm ε]
  have haε_L0_not3 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (aε ε ∘ lowerInitSub 0) R = eval (a ∘ lowerInitSub 0) R := by
    rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) R hm)
    exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
  have haε_L4_not0 (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) (ε : K) :
      eval (aε ε ∘ lowerInitSub 4) R = eval (a ∘ lowerInitSub 4) R := by
    rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R hm)
    exact hR ((lowerInitSub_injective 4 (heq.trans (by decide : a04V = lowerInitSub 4 (w3Sub 0)))) ▸ hu)
  have hU0_not03 (R : MvPolynomial NonTop4 K) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (upperProf Q (aε ε) 0) R = eval (upperProf Q a 0) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 0 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [aε]; rw [update_of_ne]; intro heq
      have h1 := upperInitMap_012_bit_self 0 u hw
      have hu0 := (upperInitMap_val_of_le2 0 u hw).trans heq
      have h2' : a04V.1 0 = false := by decide
      rw [hu0, h2'] at h1; exact Bool.false_ne_true h1
    · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu hR0
      · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hzm_indep 2 (Or.inr (Or.inl rfl)) ε]
      · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hzm_indep 3 (Or.inr (Or.inr rfl)) ε]
      · exact absurd hu hR3
  have hU1_V12 (R : MvPolynomial NonTop4 K) (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (upperProf Q (aε ε) 1) R = eval (upperProf Q a 1) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 1 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [aε]; rw [update_of_ne]; intro heq
      have hu1 := (upperInitMap_val_of_le2 1 u hw).trans heq
      exact hR12 ((upperInitMap_inj_on_le2 1 u w12Sub hw (by decide) (hu1.trans (by decide : a04V = upperInitMap 1 w12Sub))) ▸ hu)
    · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu hR0
      · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hzm_indep 2 (Or.inr (Or.inl rfl)) ε]
      · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hzm_indep 3 (Or.inr (Or.inr rfl)) ε]
      · exact absurd hu hR3
  have hU1_lin (R : MvPolynomial NonTop4 K) (hRdeg : R.degreeOf w12Sub ≤ 1) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (upperProf Q (aε ε) 1) R =
        eval (upperProf Q a 1) (evalZeroVar w12Sub R) + ε * eval (upperProf Q a 1) (pderiv w12Sub R) := by
    conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar hRdeg]
    rw [map_add, map_mul, eval_X]
    have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
    rw [upperProf_of_lt _ _ _ _ hlt1,
      show (⟨Fin.insertNth 1 true w12Sub.1, hlt1⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide]
    dsimp only [aε]; rw [update_self,
      hU1_V12 (pderiv w12Sub R) (notMem_vars_pderiv_of_degreeOf_le_one hRdeg) (fun hm ↦ hR0 (vars_pderiv_sub _ _ hm))
        (fun hm ↦ hR3 (vars_pderiv_sub _ _ hm)) ε,
      hU1_V12 (evalZeroVar w12Sub R) (notMem_vars_evalZeroVar _ _) (fun hm ↦ hR0 (vars_evalZeroVar_subset _ _ hm))
        (fun hm ↦ hR3 (vars_evalZeroVar_subset _ _ hm)) ε]
    ring
  let pA0 : Polynomial K := polyInVar a04V a (rename (lowerInitSub 0) (topASub Q))
  let pA4 : Polynomial K := polyInVar a04V a (rename (lowerInitSub 4) (topASub Q))
  have hpA0_0 : pA0.eval 0 = eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 3) (topASub Q)) := by
    rw [eval_polyInVar, haε_0, eval_rename, eval_evalZeroVar]
    refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
    by_cases hu : u = w3Sub 3
    · subst hu; rw [update_self, Function.comp_apply, show lowerInitSub 0 (w3Sub 3) = a04V by decide, ha04]
    · rw [update_of_ne hu]
  have hpA4_0 : pA4.eval 0 = eval (a ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) := by
    rw [eval_polyInVar, haε_0, eval_rename, eval_evalZeroVar]
    refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
    by_cases hu : u = w3Sub 0
    · subst hu; rw [update_self, Function.comp_apply, show lowerInitSub 4 (w3Sub 0) = a04V by decide, ha04]
    · rw [update_of_ne hu]
  have hpA0_ne : pA0 ≠ 0 := fun h0 ↦ hA0_0 (by rw [← hpA0_0, h0, Polynomial.eval_zero])
  have hpA4_ne : pA4 ≠ 0 := fun h0 ↦ hA4_0 (by rw [← hpA4_0, h0, Polynomial.eval_zero])
  let z1 : K := lowerZ Q id a 1
  let cN0 : K := -(a a01V * eval (a ∘ lowerInitSub 0) c.d.Bhat)
  let cN4 : K := -(a a34V * eval (a ∘ lowerInitSub 4) c.d.Bhat)
  let qAU0 : Polynomial K :=
    Polynomial.C (a a14V * MvPolynomial.eval (upperProf Q a 0) Htilde *
        (MvPolynomial.eval (upperProf Q a 0) (rename tuple3 βt) + z1 * MvPolynomial.eval (upperProf Q a 0) (rename tuple3 αt))) *
      (Polynomial.C (MvPolynomial.eval (upperProf Q a 0) (rename tuple0 βt)) * pA4 +
        Polynomial.X * Polynomial.C (cN4 * MvPolynomial.eval (upperProf Q a 0) (rename tuple0 αt))) +
    Polynomial.X * Polynomial.C (z1 * cN4 * MvPolynomial.eval (upperProf Q a 0) Δ)
  let qAU1 : Polynomial K :=
    Polynomial.C (MvPolynomial.eval (upperProf Q a 1) Htilde) *
      (Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (rename tuple0 βt)) * pA4 +
        Polynomial.X * Polynomial.C (cN4 * MvPolynomial.eval (upperProf Q a 1) (rename tuple0 αt))) *
      (Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (rename tuple3 βt)) * pA0 +
        Polynomial.X * Polynomial.C (cN0 * MvPolynomial.eval (upperProf Q a 1) (rename tuple3 αt))) +
    Polynomial.X * Polynomial.C (cN0 * cN4) *
      (Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (evalZeroVar w12Sub Δ)) +
        Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (pderiv w12Sub Δ)))
  let pBU1 : Polynomial K :=
    Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (evalZeroVar w12Sub c.d.Bhat)) +
    Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (pderiv w12Sub c.d.Bhat))
  let pL : Polynomial K :=
    Polynomial.X * qAU0 * pA0 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) c.d.Bhat) *
      pBU1 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))
  let pR : Polynomial K :=
    Polynomial.X * Polynomial.C (a a14V) * qAU1 *
      Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) c.d.Bhat * MvPolynomial.eval (upperProf Q a 0) c.d.Bhat) * pA0
  have hpLR : pL = pR := by
    refine sub_eq_zero.mp (poly_eq_zero_of_eval_zero_outside _ (Polynomial.X * pA0 * pA4)
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hpA0_ne) hpA4_ne) fun ε hε ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, pA0, pA4, eval_polyInVar, eval_rename] at hε
    have hε_ne := left_ne_zero_of_mul (left_ne_zero_of_mul hε)
    have hA0_ε : eval (aε ε ∘ lowerInitSub 0) (topASub Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hε)
    have hA4_ε : eval (aε ε ∘ lowerInitSub 4) (topASub Q) ≠ 0 := right_ne_zero_of_mul hε
    have hA_all : ∀ m : Fin 5, eval (aε ε ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact hA0_ε
      · rw [haε_Lm 1 (Or.inl rfl)]; exact hA1
      · rw [haε_Lm 2 (Or.inr (Or.inl rfl))]; exact hA2
      · rw [haε_Lm 3 (Or.inr (Or.inr rfl))]; exact hA3
      · exact hA4_ε
    have hz0_eq : lowerZ Q id (aε ε) 0 = ε * cN0 / eval (aε ε ∘ lowerInitSub 0) (topASub Q) := by
      rw [(lowerZ_eq_4_0 c.d (aε ε)).1, haε_L0_not3 c.d.Bhat c.d.hnot3 ε]
      dsimp only [aε, cN0]; rw [update_of_ne (by decide : a01V ≠ a04V), update_self]; ring
    have hz4_eq : lowerZ Q id (aε ε) 4 = ε * cN4 / eval (aε ε ∘ lowerInitSub 4) (topASub Q) := by
      rw [(lowerZ_eq_4_0 c.d (aε ε)).2.2.2.2, haε_L4_not0 c.d.Bhat c.d.hnot0 ε]
      dsimp only [aε, cN4]; rw [update_of_ne (by decide : a34V ≠ a04V), update_self]; ring
    have hz4_ne : lowerZ Q id (aε ε) 4 ≠ 0 := by
      rw [hz4_eq]; exact div_ne_zero (mul_ne_zero hε_ne (neg_ne_zero.mpr (mul_ne_zero ha34 hB4))) hA4_ε
    have hcr := cross_U0_U1_4_1 c.d (aε ε) hA_all (by dsimp only [aε]; rw [update_of_ne (by decide)]; exact ha01) hz4_ne
    have hAU0 : eval (aε ε ∘ lowerInitSub 4) (topASub Q) * eval (upperProf Q (aε ε) 0) (topASub Q) = qAU0.eval ε := by
      conv_lhs => arg 2; rw [h48]
      simp only [map_add, map_mul, eval_X]
      have hlt0 := upperInitMap_weight_lt4 0 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt0,
        show (⟨Fin.insertNth 0 true w12Sub.1, hlt0⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide,
        show w3Sub 0 = upSlot 0 1 by decide, show w3Sub 3 = upSlot 0 4 by decide,
        upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        hzm_indep 1 (Or.inl rfl) ε, hz4_eq,
        hU0_not03 Htilde hH_not.2.1 hH_not.2.2 ε,
        hU0_not03 (rename tuple0 βt) (tuple_notMem_excluded 2 βt).2.1 (tuple_notMem_excluded 2 βt).2.2 ε,
        hU0_not03 (rename tuple0 αt) (tuple_notMem_excluded 2 αt).2.1 (tuple_notMem_excluded 2 αt).2.2 ε,
        hU0_not03 (rename tuple3 βt) (tuple_notMem_excluded 1 βt).2.1 (tuple_notMem_excluded 1 βt).2.2 ε,
        hU0_not03 (rename tuple3 αt) (tuple_notMem_excluded 1 αt).2.1 (tuple_notMem_excluded 1 αt).2.2 ε,
        hU0_not03 Δ hΔ_not.1 hΔ_not.2 ε]
      dsimp only [qAU0, pA4, z1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_polyInVar, eval_rename]
      dsimp only [aε] at hA4_ε ⊢
      rw [update_of_ne (by decide : a14V ≠ a04V)]
      field_simp [hA4_ε]
    have hAU1 : eval (aε ε ∘ lowerInitSub 0) (topASub Q) * eval (aε ε ∘ lowerInitSub 4) (topASub Q) *
        eval (upperProf Q (aε ε) 1) (topASub Q) = ε * qAU1.eval ε := by
      conv_lhs => arg 2; rw [h48]
      simp only [map_add, map_mul, eval_X]
      have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt1,
        show (⟨Fin.insertNth 1 true w12Sub.1, hlt1⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide,
        show w3Sub 0 = upSlot 1 0 by decide, show w3Sub 3 = upSlot 1 4 by decide,
        upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        hz0_eq, hz4_eq,
        hU1_V12 Htilde hH_not.1 hH_not.2.1 hH_not.2.2 ε,
        hU1_V12 (rename tuple0 βt) (tuple_notMem_excluded 2 βt).1 (tuple_notMem_excluded 2 βt).2.1 (tuple_notMem_excluded 2 βt).2.2 ε,
        hU1_V12 (rename tuple0 αt) (tuple_notMem_excluded 2 αt).1 (tuple_notMem_excluded 2 αt).2.1 (tuple_notMem_excluded 2 αt).2.2 ε,
        hU1_V12 (rename tuple3 βt) (tuple_notMem_excluded 1 βt).1 (tuple_notMem_excluded 1 βt).2.1 (tuple_notMem_excluded 1 βt).2.2 ε,
        hU1_V12 (rename tuple3 αt) (tuple_notMem_excluded 1 αt).1 (tuple_notMem_excluded 1 αt).2.1 (tuple_notMem_excluded 1 αt).2.2 ε,
        hU1_lin Δ (hΔ_deg w12Sub) hΔ_not.1 hΔ_not.2 ε]
      dsimp only [qAU1, pA0, pA4]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_polyInVar, eval_rename]
      dsimp only [aε] at hA0_ε hA4_ε ⊢
      rw [update_self]; field_simp [hA0_ε, hA4_ε]
    have hBU1 : eval (upperProf Q (aε ε) 1) c.d.Bhat = pBU1.eval ε := by
      rw [hU1_lin c.d.Bhat (c.d.hBhat_deg w12Sub) c.d.hnot0 c.d.hnot3 ε]
      simp only [pBU1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    simp only [Polynomial.eval_sub, pL, pR, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← hAU0, ← hBU1]
    have hA0_ev : pA0.eval ε = eval (aε ε ∘ lowerInitSub 0) (topASub Q) := by
      dsimp only [pA0, aε]; rw [eval_polyInVar, eval_rename]
    rw [hA0_ev]
    rw [haε_L0_not3 c.d.Bhat c.d.hnot3 ε, haε_Lm 1 (Or.inl rfl) ε, hU0_not03 c.d.Bhat c.d.hnot0 c.d.hnot3 ε] at hcr
    dsimp only [aε] at hcr hAU1 ⊢
    rw [update_self, update_of_ne (by decide : a14V ≠ a04V)] at hcr
    have hR_eq : ε * a a14V * qAU1.eval ε * (eval (a ∘ lowerInitSub 1) c.d.Bhat * eval (upperProf Q a 0) c.d.Bhat) *
        eval (update a a04V ε ∘ lowerInitSub 0) (topASub Q) =
        eval (update a a04V ε ∘ lowerInitSub 0) (topASub Q) * eval (update a a04V ε ∘ lowerInitSub 4) (topASub Q) *
        (a a14V * eval (upperProf Q (update a a04V ε) 1) (topASub Q) * eval (a ∘ lowerInitSub 1) c.d.Bhat *
          eval (upperProf Q a 0) c.d.Bhat * eval (update a a04V ε ∘ lowerInitSub 0) (topASub Q)) := by
      linear_combination a a14V * eval (a ∘ lowerInitSub 1) c.d.Bhat * eval (upperProf Q a 0) c.d.Bhat *
        eval (update a a04V ε ∘ lowerInitSub 0) (topASub Q) * hAU1.symm
    rw [hR_eq]
    linear_combination eval (update a a04V ε ∘ lowerInitSub 0) (topASub Q) * eval (update a a04V ε ∘ lowerInitSub 4) (topASub Q) * hcr
  -- Extract `.coeff 1` of `pL = pR`!
  have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpLR
  have hL1 : pL.coeff 1 = qAU0.eval 0 * pA0.eval 0 * eval (a ∘ lowerInitSub 0) c.d.Bhat *
      pBU1.eval 0 * eval (a ∘ lowerInitSub 1) (topASub Q) := by
    have hre : pL = Polynomial.X * (qAU0 * pA0 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) c.d.Bhat) *
        pBU1 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))) := by dsimp only [pL]; ring
    rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have hR1 : pR.coeff 1 = a a14V * qAU1.eval 0 *
      (eval (a ∘ lowerInitSub 1) c.d.Bhat * eval (upperProf Q a 0) c.d.Bhat) * pA0.eval 0 := by
    have hre : pR = Polynomial.X * (Polynomial.C (a a14V) * qAU1 *
        Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) c.d.Bhat * MvPolynomial.eval (upperProf Q a 0) c.d.Bhat) * pA0) := by
      dsimp only [pR]; ring
    rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [hL1, hR1] at hc1
  have hqAU0_0 : qAU0.eval 0 = a a14V * eval (upperProf Q a 0) Htilde *
      (eval (upperProf Q a 0) (rename tuple3 βt) + z1 * eval (upperProf Q a 0) (rename tuple3 αt)) *
      eval (upperProf Q a 0) (rename tuple0 βt) * pA4.eval 0 := by
    simp only [qAU0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, add_zero]; ring
  have hqAU1_0 : qAU1.eval 0 = eval (upperProf Q a 1) Htilde * eval (upperProf Q a 1) (rename tuple0 βt) *
      pA4.eval 0 * eval (upperProf Q a 1) (rename tuple3 βt) * pA0.eval 0 := by
    simp only [qAU1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, add_zero]; ring
  have hpBU1_0 : pBU1.eval 0 = eval (upperProf Q a 1) (evalZeroVar w12Sub c.d.Bhat) := by
    simp only [pBU1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero]
  rw [hqAU0_0, hqAU1_0, hpBU1_0] at hc1
  -- Cancel `a a14V * pA0.eval 0 * pA4.eval 0 ≠ 0`:
  have hclean : eval (upperProf Q a 0) Htilde * eval (upperProf Q a 0) (rename tuple0 βt) *
      ((eval (upperProf Q a 0) (rename tuple3 βt) + z1 * eval (upperProf Q a 0) (rename tuple3 αt)) *
        eval (a ∘ lowerInitSub 1) (topASub Q)) *
      eval (a ∘ lowerInitSub 0) c.d.Bhat * eval (upperProf Q a 1) (evalZeroVar w12Sub c.d.Bhat) =
      eval (upperProf Q a 1) Htilde * eval (upperProf Q a 1) (rename tuple0 βt) *
      eval (upperProf Q a 1) (rename tuple3 βt) * eval (a ∘ lowerInitSub 1) c.d.Bhat *
      eval (upperProf Q a 0) c.d.Bhat * pA0.eval 0 := by
    have hfac : (a a14V * pA0.eval 0 * pA4.eval 0) *
        (eval (upperProf Q a 0) Htilde * eval (upperProf Q a 0) (rename tuple0 βt) *
          ((eval (upperProf Q a 0) (rename tuple3 βt) + z1 * eval (upperProf Q a 0) (rename tuple3 αt)) *
            eval (a ∘ lowerInitSub 1) (topASub Q)) *
          eval (a ∘ lowerInitSub 0) c.d.Bhat * eval (upperProf Q a 1) (evalZeroVar w12Sub c.d.Bhat) -
        eval (upperProf Q a 1) Htilde * eval (upperProf Q a 1) (rename tuple0 βt) *
          eval (upperProf Q a 1) (rename tuple3 βt) * eval (a ∘ lowerInitSub 1) c.d.Bhat *
          eval (upperProf Q a 0) c.d.Bhat * pA0.eval 0) = 0 := by linear_combination hc1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero ha14 (by rw [hpA0_0]; exact hA0_0)) (by rw [hpA4_0]; exact hA4_0)))
  -- Substitute `T₃(U₀') = M(L₁')`, `z₁ = -a01 * a14 * Bhat(L₁') / A(L₁')`, `(4.8)` for `A(L₁')` & `pA0.eval 0`, and `E = X w12Sub * E₁`!
  have hT3U0_ML1 (P : MvPolynomial (Fin 3) K) :
      eval (upperProf Q a 0) (rename tuple3 P) = eval (a ∘ lowerInitSub 1) (rename tupleM P) := by
    rw [eval_rename, eval_rename]; refine congrArg (fun f ↦ eval f P) (funext fun i ↦ ?_)
    have hw : Cube.weight (tuple3 i).1 ≤ 2 := by fin_cases i <;> decide
    have hlt := upperInitMap_weight_lt4 0 (tuple3 i) hw
    dsimp only [Function.comp_apply]
    rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 0 (tuple3 i) hw, upper0_tuple3_eq_lower1_tupleM i]
  let E : MvPolynomial NonTop4 K := Δ * rename tupleM βt - c.d.Bhat * rename tupleM αt
  have hE_deg12 : E.degreeOf w12Sub ≤ 1 := by
    have hMβ : w12Sub ∉ (rename tupleM βt).vars := by rw [tupleM_eq_v12_fun]; exact (tuple_notMem_excluded 3 βt).1
    have hMα : w12Sub ∉ (rename tupleM αt).vars := by rw [tupleM_eq_v12_fun]; exact (tuple_notMem_excluded 3 αt).1
    refine (MvPolynomial.degreeOf_sub_le w12Sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_mul_le w12Sub _ _).trans (by
        rw [notMem_vars_iff_degreeOf_eq_zero.mp hMβ, add_zero]; exact hΔ_deg w12Sub)
    · exact (MvPolynomial.degreeOf_mul_le w12Sub _ _).trans (by
        rw [notMem_vars_iff_degreeOf_eq_zero.mp hMα, add_zero]; exact c.d.hBhat_deg w12Sub)
  have hE_eq : E = X w12Sub * pderiv w12Sub E := by
    have h0 : evalZeroVar w12Sub E = 0 := by
      have hMβ : w12Sub ∉ (rename tupleM βt).vars := by rw [tupleM_eq_v12_fun]; exact (tuple_notMem_excluded 3 βt).1
      have hMα : w12Sub ∉ (rename tupleM αt).vars := by rw [tupleM_eq_v12_fun]; exact (tuple_notMem_excluded 3 αt).1
      dsimp only [E]
      rw [map_sub, evalZeroVar_mul, evalZeroVar_mul, hΔ_w12,
        evalZeroVar_eq_self_of_notMem_vars (F := rename tupleM βt) hMβ,
        evalZeroVar_eq_self_of_notMem_vars (F := rename tupleM αt) hMα]
      linear_combination -hratio
    have := eq_X_mul_pderiv_add_evalZeroVar hE_deg12
    rw [h0, add_zero] at this; exact this
  have hAL1_term : (eval (upperProf Q a 0) (rename tuple3 βt) + z1 * eval (upperProf Q a 0) (rename tuple3 αt)) *
      eval (a ∘ lowerInitSub 1) (topASub Q) =
      a u5V * (eval (a ∘ lowerInitSub 1) Htilde *
        (eval (a ∘ lowerInitSub 1) (rename tuple0 βt) + a a14V * eval (a ∘ lowerInitSub 1) (rename tuple0 αt)) *
        (eval (a ∘ lowerInitSub 1) (rename tuple3 βt) + a a01V * eval (a ∘ lowerInitSub 1) (rename tuple3 αt)) *
        eval (a ∘ lowerInitSub 1) (rename tupleM βt) +
        a a01V * a a14V * eval (a ∘ lowerInitSub 1) (pderiv w12Sub E)) := by
    rw [hT3U0_ML1 βt, hT3U0_ML1 αt]
    have hz1_clr : z1 * eval (a ∘ lowerInitSub 1) (topASub Q) = -(a a01V * a a14V * eval (a ∘ lowerInitSub 1) c.d.Bhat) := by
      dsimp only [z1]; rw [(lowerZ_eq_4_0 c.d a).2.1, div_mul_cancel₀ _ hA1]
    have hAL1_exp : eval (a ∘ lowerInitSub 1) (topASub Q) =
        a u5V * eval (a ∘ lowerInitSub 1) Htilde *
          (eval (a ∘ lowerInitSub 1) (rename tuple0 βt) + a a14V * eval (a ∘ lowerInitSub 1) (rename tuple0 αt)) *
          (eval (a ∘ lowerInitSub 1) (rename tuple3 βt) + a a01V * eval (a ∘ lowerInitSub 1) (rename tuple3 αt)) +
        a a01V * a a14V * eval (a ∘ lowerInitSub 1) Δ := by
      conv_lhs => rw [h48]
      simp only [map_add, map_mul, eval_X, Function.comp_apply,
        show lowerInitSub 1 w12Sub = u5V by decide,
        show lowerInitSub 1 (w3Sub 0) = a01V by decide,
        show lowerInitSub 1 (w3Sub 3) = a14V by decide]
    have hE_ev : eval (a ∘ lowerInitSub 1) Δ * eval (a ∘ lowerInitSub 1) (rename tupleM βt) -
        eval (a ∘ lowerInitSub 1) c.d.Bhat * eval (a ∘ lowerInitSub 1) (rename tupleM αt) =
        a u5V * eval (a ∘ lowerInitSub 1) (pderiv w12Sub E) := by
      have := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hE_eq
      conv_lhs at this => dsimp only [E]
      rw [map_sub, map_mul, map_mul, map_mul, eval_X, Function.comp_apply,
        show lowerInitSub 1 w12Sub = u5V by decide] at this
      exact this
    calc (eval (a ∘ lowerInitSub 1) (rename tupleM βt) + z1 * eval (a ∘ lowerInitSub 1) (rename tupleM αt)) *
          eval (a ∘ lowerInitSub 1) (topASub Q)
        = eval (a ∘ lowerInitSub 1) (rename tupleM βt) * eval (a ∘ lowerInitSub 1) (topASub Q) +
          (z1 * eval (a ∘ lowerInitSub 1) (topASub Q)) * eval (a ∘ lowerInitSub 1) (rename tupleM αt) := by ring
      _ = _ := by rw [hz1_clr, hAL1_exp]; linear_combination a a01V * a a14V * hE_ev
  have hpA0_exp : pA0.eval 0 = a u5V * eval (a ∘ lowerInitSub 0) Htilde *
      eval (a ∘ lowerInitSub 0) (rename tuple0 βt) *
      (eval (a ∘ lowerInitSub 1) (rename tuple3 βt) + a a01V * eval (a ∘ lowerInitSub 1) (rename tuple3 αt)) := by
    rw [hpA0_0, h48]
    simp only [evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self,
      evalZeroVar_X_of_ne (by decide : w12Sub ≠ w3Sub 3),
      evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
      evalZeroVar_eq_self_of_notMem_vars hH_not.2.2,
      evalZeroVar_eq_self_of_notMem_vars (F := rename tuple0 βt) (tuple0_eq_v12_fun ▸ (tuple_notMem_excluded 2 βt).2.2),
      evalZeroVar_eq_self_of_notMem_vars (F := rename tuple3 βt) (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 βt).2.2),
      evalZeroVar_eq_self_of_notMem_vars (F := rename tuple3 αt) (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 αt).2.2),
      zero_mul, mul_zero, add_zero, zero_add]
    simp only [map_add, map_mul, eval_X, Function.comp_apply,
      show lowerInitSub 0 w12Sub = u5V by decide,
      show lowerInitSub 0 (w3Sub 0) = a01V by decide]
    have hL03 (P : MvPolynomial (Fin 3) K) :
        eval (a ∘ lowerInitSub 0) (rename tuple3 P) = eval (a ∘ lowerInitSub 1) (rename tuple3 P) := by
      rw [eval_rename, eval_rename]; refine congrArg (fun f ↦ eval f P) (funext fun i ↦ ?_)
      dsimp only [Function.comp_apply]; rw [lower0_tuple3_eq_lower1_tuple3 i]
    rw [hL03 βt, hL03 αt]
  rw [hAL1_term, hpA0_exp] at hclean
  have hfac : a u5V *
      (eval (upperProf Q a 0) Htilde * eval (upperProf Q a 0) (rename tuple0 βt) *
        (eval (a ∘ lowerInitSub 1) Htilde *
          (eval (a ∘ lowerInitSub 1) (rename tuple0 βt) + a a14V * eval (a ∘ lowerInitSub 1) (rename tuple0 αt)) *
          (eval (a ∘ lowerInitSub 1) (rename tuple3 βt) + a a01V * eval (a ∘ lowerInitSub 1) (rename tuple3 αt)) *
          eval (a ∘ lowerInitSub 1) (rename tupleM βt) +
          a a01V * a a14V * eval (a ∘ lowerInitSub 1) (pderiv w12Sub E)) *
        eval (a ∘ lowerInitSub 0) c.d.Bhat * eval (upperProf Q a 1) (evalZeroVar w12Sub c.d.Bhat) -
      eval (upperProf Q a 1) Htilde * eval (upperProf Q a 1) (rename tuple0 βt) *
        eval (upperProf Q a 1) (rename tuple3 βt) * eval (a ∘ lowerInitSub 1) c.d.Bhat *
        eval (upperProf Q a 0) c.d.Bhat * eval (a ∘ lowerInitSub 0) Htilde *
        eval (a ∘ lowerInitSub 0) (rename tuple0 βt) *
        (eval (a ∘ lowerInitSub 1) (rename tuple3 βt) + a a01V * eval (a ∘ lowerInitSub 1) (rename tuple3 αt))) = 0 := by
    linear_combination hclean
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hu5)

set_option maxHeartbeats 800000 in
/-- Step 4.3d: From `step_4_3_eps_lim`, deduce `Δ * βTM = Bhat * αTM`, `B0 * αTB = B1 * βTB`, and `(4.10)`! -/
private theorem step_4_3_eq_4_10 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (c : Case4CNormData Q)
    {αt βt : MvPolynomial (Fin 3) K} (hαt_ne : αt ≠ 0) (hβt_ne : βt ≠ 0) (hrel : IsRelPrime αt βt)
    (hratio : rename tupleM αt * evalZeroVar w12Sub c.d.Bhat = rename tupleM βt * c.A11)
    {Htilde Δ : MvPolynomial NonTop4 K} (hH_ne : Htilde ≠ 0)
    (hH_not : w12Sub ∉ Htilde.vars ∧ w3Sub 0 ∉ Htilde.vars ∧ w3Sub 3 ∉ Htilde.vars)
    (hH_deg : ∀ u : NonTop4, Htilde.degreeOf u ≤ 1)
    (hΔ_not : w3Sub 0 ∉ Δ.vars ∧ w3Sub 3 ∉ Δ.vars)
    (hΔ_deg : ∀ u : NonTop4, Δ.degreeOf u ≤ 1)
    (hΔ_w12 : evalZeroVar w12Sub Δ = c.A11)
    (h48 : topASub Q =
      X w12Sub * Htilde * (rename tuple0 βt + X (w3Sub 3) * rename tuple0 αt) *
        (rename tuple3 βt + X (w3Sub 0) * rename tuple3 αt) +
      X (w3Sub 0) * X (w3Sub 3) * Δ) :
    ∃ G0 : MvPolynomial NonTop4 K,
      G0 ≠ 0 ∧
      w12Sub ∉ G0.vars ∧ w3Sub 0 ∉ G0.vars ∧ w3Sub 3 ∉ G0.vars ∧
      (∀ u : NonTop4, G0.degreeOf u ≤ 1) ∧
      c.d.Bhat = G0 * (rename tupleBot βt + X w12Sub * rename tupleBot αt) * rename tupleM βt ∧
      Δ = G0 * (rename tupleBot βt + X w12Sub * rename tupleBot αt) * rename tupleM αt := by
  classical
  have hMA := c.d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 c.d.hyp).1
  have hren_ne (m : Fin 5) (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub m) P ≠ 0 :=
    fun h0 ↦ hP (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hβ0_ne : rename tuple0 βt ≠ 0 := fun h0 ↦ hβt_ne (rename_injective _ tuple0_injective (h0.trans (map_zero _).symm))
  have hβ3_ne : rename tuple3 βt ≠ 0 := fun h0 ↦ hβt_ne (rename_injective _ tuple3_injective (h0.trans (map_zero _).symm))
  have hβM_ne : rename tupleM βt ≠ 0 := fun h0 ↦ hβt_ne (rename_injective _ tupleM_injective (h0.trans (map_zero _).symm))
  let B0 := evalZeroVar w12Sub c.d.Bhat
  let B1 := pderiv w12Sub c.d.Bhat
  have hB0_deg : ∀ u, B0.degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalZeroVar_le _ _ _).trans (c.d.hBhat_deg u)
  have hB0_not : w12Sub ∉ B0.vars ∧ w3Sub 0 ∉ B0.vars ∧ w3Sub 3 ∉ B0.vars :=
    ⟨notMem_vars_evalZeroVar _ _, fun hm ↦ c.d.hnot0 (vars_evalZeroVar_subset _ _ hm),
     fun hm ↦ c.d.hnot3 (vars_evalZeroVar_subset _ _ hm)⟩
  let E : MvPolynomial NonTop4 K := Δ * rename tupleM βt - c.d.Bhat * rename tupleM αt
  let E1 : MvPolynomial NonTop4 K := pderiv w12Sub E
  have hE1_not0 : w3Sub 0 ∉ E1.vars := fun hm ↦ by
    have h1 := vars_pderiv_sub w12Sub E hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h1) with ha | hb
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with h1a | h1b
      · exact hΔ_not.1 h1a
      · exact (tuple_notMem_excluded 3 βt).2.1 h1b
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with h2a | h2b
      · exact c.d.hnot0 h2a
      · exact (tuple_notMem_excluded 3 αt).2.1 h2b
  -- Build a master `a04V`-free guard `G_lim`!
  have hA00_deg : ∀ u, (Htilde * rename tuple0 βt * rename tuple3 βt).degreeOf u ≤ 1 := fun u ↦ by
    have hA00 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q)) =
        X w12Sub * (Htilde * rename tuple0 βt * rename tuple3 βt) := by
      rw [h48]
      simp only [evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self,
        evalZeroVar_X_of_ne (by decide : w12Sub ≠ w3Sub 3),
        evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
        evalZeroVar_X_of_ne (by decide : w12Sub ≠ w3Sub 0),
        evalZeroVar_eq_self_of_notMem_vars hH_not.2.2,
        evalZeroVar_eq_self_of_notMem_vars hH_not.2.1,
        evalZeroVar_eq_self_of_notMem_vars (tuple0_eq_v12_fun ▸ (tuple_notMem_excluded 2 βt).2.2),
        evalZeroVar_eq_self_of_notMem_vars (tuple0_eq_v12_fun ▸ (tuple_notMem_excluded 2 βt).2.1),
        evalZeroVar_eq_self_of_notMem_vars (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 βt).2.2),
        evalZeroVar_eq_self_of_notMem_vars (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 βt).2.1),
        evalZeroVar_eq_self_of_notMem_vars (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 αt).2.2),
        zero_mul, mul_zero, add_zero, zero_add]
      ring
    have hd : (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q))).degreeOf u ≤ 1 :=
      (degreeOf_evalZeroVar_le _ _ _).trans ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg u))
    have hne : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q)) ≠ 0 := by
      rw [hA00]; exact mul_ne_zero (X_ne_zero _) (mul_ne_zero (mul_ne_zero hH_ne hβ0_ne) hβ3_ne)
    exact (degreeOf_dvd_le hne ⟨X w12Sub, by rw [hA00, mul_comm]⟩ u).trans hd
  have hHβ0_deg : ∀ u, (Htilde * rename tuple0 βt).degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le (mul_ne_zero (mul_ne_zero hH_ne hβ0_ne) hβ3_ne) ⟨rename tuple3 βt, rfl⟩ u).trans (hA00_deg u)
  have hHβ0_not : w12Sub ∉ (Htilde * rename tuple0 βt).vars ∧ w3Sub 0 ∉ (Htilde * rename tuple0 βt).vars ∧
      w3Sub 3 ∉ (Htilde * rename tuple0 βt).vars := by
    refine ⟨?_, ?_, ?_⟩ <;> intro hm <;> rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
    · exact hH_not.1 h1
    · exact (tuple_notMem_excluded 2 βt).1 h2
    · exact hH_not.2.1 h1
    · exact (tuple_notMem_excluded 2 βt).2.1 h2
    · exact hH_not.2.2 h1
    · exact (tuple_notMem_excluded 2 βt).2.2 h2
  have hA00_not : w12Sub ∉ (Htilde * rename tuple0 βt * rename tuple3 βt).vars ∧
      w3Sub 0 ∉ (Htilde * rename tuple0 βt * rename tuple3 βt).vars ∧
      w3Sub 3 ∉ (Htilde * rename tuple0 βt * rename tuple3 βt).vars := by
    refine ⟨?_, ?_, ?_⟩ <;> intro hm <;> rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
    · exact hHβ0_not.1 h1
    · exact (tuple_notMem_excluded 1 βt).1 h2
    · exact hHβ0_not.2.1 h1
    · exact (tuple_notMem_excluded 1 βt).2.1 h2
    · exact hHβ0_not.2.2 h1
    · exact (tuple_notMem_excluded 1 βt).2.2 h2
  have hS0_a04 : ∀ w ∈ ({a04V} : Finset (InitialVertex 4)), w = a04V ∨ w = a14V ∨ w = u5V :=
    fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw)
  have hnum_B0_ne : evalZeroVar a04V (numU01 (Q := Q) 1 B0) ≠ 0 := by
    obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 c.d (Or.inr rfl) c.hB12_ne hB0_deg hB0_not.1 hB0_not.2.1 hB0_not.2.2 hS0_a04
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have h1 : update a₀ a04V 0 = a₀ := by rw [← ha₀ a04V (by simp), update_eq_self]
    rw [map_zero, eval_evalZeroVar, h1] at this; exact hne this
  have hnum_Hβ0_ne : evalZeroVar a04V (numU01 (Q := Q) 0 (Htilde * rename tuple0 βt)) ≠ 0 := by
    obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 c.d (Or.inl rfl) (mul_ne_zero hH_ne hβ0_ne) hHβ0_deg
      hHβ0_not.1 hHβ0_not.2.1 hHβ0_not.2.2 hS0_a04
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have h1 : update a₀ a04V 0 = a₀ := by rw [← ha₀ a04V (by simp), update_eq_self]
    rw [map_zero, eval_evalZeroVar, h1] at this; exact hne this
  have hnum_A00_ne : evalZeroVar a04V (numU01 (Q := Q) 1 (Htilde * rename tuple0 βt * rename tuple3 βt)) ≠ 0 := by
    obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 c.d (Or.inr rfl) (mul_ne_zero (mul_ne_zero hH_ne hβ0_ne) hβ3_ne)
      hA00_deg hA00_not.1 hA00_not.2.1 hA00_not.2.2 hS0_a04
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have h1 : update a₀ a04V 0 = a₀ := by rw [← ha₀ a04V (by simp), update_eq_self]
    rw [map_zero, eval_evalZeroVar, h1] at this; exact hne this
  let G_lim : MvPolynomial (InitialVertex 4) K :=
    X a01V * X a14V * X a34V * X u5V *
    rename (lowerInitSub 0) (evalZeroVar (w3Sub 3) (topASub Q)) *
    rename (lowerInitSub 1) (topASub Q) *
    rename (lowerInitSub 2) (topASub Q) *
    rename (lowerInitSub 3) (topASub Q) *
    rename (lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) *
    rename (lowerInitSub 0) c.d.Bhat * rename (lowerInitSub 1) c.d.Bhat * rename (lowerInitSub 4) c.d.Bhat *
    rename (lowerInitSub 0) Htilde * rename (lowerInitSub 0) (rename tuple0 βt) *
    rename (lowerInitSub 1) (rename tuple3 βt) *
    evalZeroVar a04V (numU01 (Q := Q) 0 (Htilde * rename tuple0 βt)) *
    evalZeroVar a04V (numU01 (Q := Q) 1 B0) *
    evalZeroVar a04V (numU01 (Q := Q) 1 (Htilde * rename tuple0 βt * rename tuple3 βt))
  have hGlim_ne : G_lim ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (X_ne_zero a01V) (X_ne_zero a14V)) (X_ne_zero a34V)) (X_ne_zero u5V))
      (hren_ne 0 _ c.d.hA_y3_ne)) (hren_ne 1 _ hA_ne)) (hren_ne 2 _ hA_ne)) (hren_ne 3 _ hA_ne))
      (hren_ne 4 _ c.d.hA_y0_ne))
      (hren_ne 0 _ c.d.hBhat_ne)) (hren_ne 1 _ c.d.hBhat_ne)) (hren_ne 4 _ c.d.hBhat_ne))
      (hren_ne 0 _ hH_ne)) (hren_ne 0 _ hβ0_ne)) (hren_ne 1 _ hβ3_ne))
      hnum_Hβ0_ne) hnum_B0_ne) hnum_A00_ne
  have hGlim_not_a04 : a04V ∉ G_lim.vars := by
    have hmul : ∀ {P1 P2 : MvPolynomial (InitialVertex 4) K}, a04V ∉ P1.vars → a04V ∉ P2.vars → a04V ∉ (P1 * P2).vars :=
      fun h1 h2 hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
    have hLm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (P : MvPolynomial NonTop4 K) : a04V ∉ (rename (lowerInitSub m) P).vars := fun hm' ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hm')
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
    have hL0 (P : MvPolynomial NonTop4 K) (h3 : w3Sub 3 ∉ P.vars) : a04V ∉ (rename (lowerInitSub 0) P).vars := fun hm' ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) P hm')
      exact h3 ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
    have hL4 (P : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ P.vars) : a04V ∉ (rename (lowerInitSub 4) P).vars := fun hm' ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) P hm')
      exact h0 ((lowerInitSub_injective 4 (heq.trans (by decide : a04V = lowerInitSub 4 (w3Sub 0)))) ▸ hu)
    exact hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
      (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide)
      (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide))
      (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide))
      (by rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide))
      (hL0 _ (notMem_vars_evalZeroVar _ _))) (hLm 1 (Or.inl rfl) _)) (hLm 2 (Or.inr (Or.inl rfl)) _)) (hLm 3 (Or.inr (Or.inr rfl)) _))
      (hL4 _ (notMem_vars_evalZeroVar _ _)))
      (hL0 _ c.d.hnot3)) (hLm 1 (Or.inl rfl) _)) (hL4 _ c.d.hnot0))
      (hL0 _ hH_not.2.2)) (hL0 _ (tuple_notMem_excluded 2 βt).2.2)) (hLm 1 (Or.inl rfl) _))
      (notMem_vars_evalZeroVar _ _)) (notMem_vars_evalZeroVar _ _)) (notMem_vars_evalZeroVar _ _)
  -- Helper: given `a` with `a a04V = 0` and `eval a G_lim ≠ 0`, extract `E1(L₁') = 0` AND `C_L = C_R` by varying `t := a a01V`!
  have hCL_CR_and_E1 (a : InitialData 4 K) (ha04 : a a04V = 0) (haG : eval a G_lim ≠ 0) :
      eval (a ∘ lowerInitSub 1) E1 = 0 ∧
      eval (upperProf Q a 0) Htilde * eval (upperProf Q a 0) (rename tuple0 βt) *
        eval (a ∘ lowerInitSub 1) Htilde *
        (eval (a ∘ lowerInitSub 1) (rename tuple0 βt) + a a14V * eval (a ∘ lowerInitSub 1) (rename tuple0 αt)) *
        eval (a ∘ lowerInitSub 1) (rename tupleM βt) *
        eval (a ∘ lowerInitSub 0) c.d.Bhat * eval (upperProf Q a 1) B0 =
      eval (upperProf Q a 1) Htilde * eval (upperProf Q a 1) (rename tuple0 βt) *
        eval (upperProf Q a 1) (rename tuple3 βt) * eval (a ∘ lowerInitSub 1) c.d.Bhat *
        eval (upperProf Q a 0) c.d.Bhat * eval (a ∘ lowerInitSub 0) Htilde *
        eval (a ∘ lowerInitSub 0) (rename tuple0 βt) := by
    have hpG_ne : polyInVar a01V a G_lim ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval (a a01V)) h0
      rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero] at this; exact haG this
    -- Notice EVERY polynomial in `step_4_3_eps_lim` is independent of `a01V`!
    have ha01_L23 (m : Fin 5) (hm : m = 2 ∨ m = 3) (t : K) : update a a01V t ∘ lowerInitSub m = a ∘ lowerInitSub m :=
      funext fun u ↦ by
        dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
        have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2' : a01V.1 m = true := by rcases hm with rfl | rfl <;> decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
    have ha01_L01 (m : Fin 5) (hm : m = 0 ∨ m = 1) (P : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ P.vars) (t : K) :
        eval (update a a01V t ∘ lowerInitSub m) P = eval (a ∘ lowerInitSub m) P := by
      rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm' ↦ ?_) _ _
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hm')
      rcases hm with rfl | rfl
      · exact h0 ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
      · exact h0 ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
    have ha01_U01 (r : Fin 5) (hr : r = 0 ∨ r = 1) (P : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ P.vars) (h3 : w3Sub 3 ∉ P.vars) (t : K) :
        eval (upperProf Q (update a a01V t) r) P = eval (upperProf Q a r) P := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 r u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, update_of_ne]
        intro heq
        have h1 := upperInitMap_012_bit_self r u hw
        have hur := (upperInitMap_val_of_le2 r u hw).trans heq
        have h2' : a01V.1 r = false := by rcases hr with rfl | rfl <;> decide
        rw [hur, h2'] at h1; exact Bool.false_ne_true h1
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
          x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu h0
        · rcases hr with rfl | rfl
          · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, ha01_L23 2 (Or.inl rfl) t]
          · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, ha01_L23 2 (Or.inl rfl) t]
        · rcases hr with rfl | rfl
          · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, ha01_L23 3 (Or.inr rfl) t]
          · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, ha01_L23 3 (Or.inr rfl) t]
        · exact absurd hu h3
    set C_L : K := eval (upperProf Q a 0) Htilde * eval (upperProf Q a 0) (rename tuple0 βt) *
      eval (a ∘ lowerInitSub 1) Htilde *
      (eval (a ∘ lowerInitSub 1) (rename tuple0 βt) + a a14V * eval (a ∘ lowerInitSub 1) (rename tuple0 αt)) *
      eval (a ∘ lowerInitSub 1) (rename tupleM βt) *
      eval (a ∘ lowerInitSub 0) c.d.Bhat * eval (upperProf Q a 1) B0
    set C_R : K := eval (upperProf Q a 1) Htilde * eval (upperProf Q a 1) (rename tuple0 βt) *
      eval (upperProf Q a 1) (rename tuple3 βt) * eval (a ∘ lowerInitSub 1) c.d.Bhat *
      eval (upperProf Q a 0) c.d.Bhat * eval (a ∘ lowerInitSub 0) Htilde *
      eval (a ∘ lowerInitSub 0) (rename tuple0 βt)
    set cE : K := eval (upperProf Q a 0) Htilde * eval (upperProf Q a 0) (rename tuple0 βt) *
      a a14V * eval (a ∘ lowerInitSub 1) E1 * eval (a ∘ lowerInitSub 0) c.d.Bhat * eval (upperProf Q a 1) B0
    let pLin : Polynomial K :=
      Polynomial.C ((C_L - C_R) * MvPolynomial.eval (a ∘ lowerInitSub 1) (rename tuple3 βt)) +
      Polynomial.X * Polynomial.C ((C_L - C_R) * MvPolynomial.eval (a ∘ lowerInitSub 1) (rename tuple3 αt) + cE)
    have hpLin_0 : pLin = 0 := by
      refine poly_eq_zero_of_eval_zero_outside pLin (polyInVar a01V a G_lim) hpG_ne fun t ht ↦ ?_
      rw [eval_polyInVar] at ht
      have ht_unp := ht; dsimp only [G_lim] at ht_unp; simp only [map_mul, eval_X, eval_rename] at ht_unp
      have h15 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht_unp))
      have h12 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h15))
      have hB4_t := right_ne_zero_of_mul h12; have h11 := left_ne_zero_of_mul h12
      have h9 := left_ne_zero_of_mul (left_ne_zero_of_mul h11)
      have hA4_0_t := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
      have hA3_t := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
      have hA2_t := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
      have hA1_t := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
      have hA0_0_t := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
      have hu5_t := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
      have ha34_t := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
      have ha14_t := right_ne_zero_of_mul h2; have ha01_t := left_ne_zero_of_mul h2
      have hlim := step_4_3_eps_lim c hratio hH_not hΔ_not hΔ_deg hΔ_w12 h48 (update a a01V t)
        (by rw [update_of_ne (by decide : a04V ≠ a01V), ha04]) ha01_t ha14_t ha34_t hu5_t hA0_0_t hA1_t hA2_t hA3_t hA4_0_t hB4_t
      dsimp only at hlim
      rw [show pderiv w12Sub (Δ * rename tupleM βt - c.d.Bhat * rename tupleM αt) = E1 from rfl] at hlim
      rw [update_self, update_of_ne (by decide : a14V ≠ a01V),
        ha01_U01 0 (Or.inl rfl) Htilde hH_not.2.1 hH_not.2.2 t,
        ha01_U01 0 (Or.inl rfl) (rename tuple0 βt) (tuple_notMem_excluded 2 βt).2.1 (tuple_notMem_excluded 2 βt).2.2 t,
        ha01_U01 0 (Or.inl rfl) c.d.Bhat c.d.hnot0 c.d.hnot3 t,
        ha01_U01 1 (Or.inr rfl) Htilde hH_not.2.1 hH_not.2.2 t,
        ha01_U01 1 (Or.inr rfl) (rename tuple0 βt) (tuple_notMem_excluded 2 βt).2.1 (tuple_notMem_excluded 2 βt).2.2 t,
        ha01_U01 1 (Or.inr rfl) (rename tuple3 βt) (tuple_notMem_excluded 1 βt).2.1 (tuple_notMem_excluded 1 βt).2.2 t,
        ha01_U01 1 (Or.inr rfl) B0 hB0_not.2.1 hB0_not.2.2 t,
        ha01_L01 0 (Or.inl rfl) c.d.Bhat c.d.hnot0 t,
        ha01_L01 0 (Or.inl rfl) Htilde hH_not.2.1 t,
        ha01_L01 0 (Or.inl rfl) (rename tuple0 βt) (tuple_notMem_excluded 2 βt).2.1 t,
        ha01_L01 1 (Or.inr rfl) Htilde hH_not.2.1 t,
        ha01_L01 1 (Or.inr rfl) (rename tuple0 βt) (tuple_notMem_excluded 2 βt).2.1 t,
        ha01_L01 1 (Or.inr rfl) (rename tuple0 αt) (tuple_notMem_excluded 2 αt).2.1 t,
        ha01_L01 1 (Or.inr rfl) (rename tuple3 βt) (tuple_notMem_excluded 1 βt).2.1 t,
        ha01_L01 1 (Or.inr rfl) (rename tuple3 αt) (tuple_notMem_excluded 1 αt).2.1 t,
        ha01_L01 1 (Or.inr rfl) (rename tupleM βt) (tuple_notMem_excluded 3 βt).2.1 t,
        ha01_L01 1 (Or.inr rfl) c.d.Bhat c.d.hnot0 t,
        ha01_L01 1 (Or.inr rfl) E1 hE1_not0 t] at hlim
      simp only [pLin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [C_L, C_R, cE]
      linear_combination hlim
    -- Unpack `haG` for the nonzero pivots:
    have haG_u := haG; dsimp only [G_lim] at haG_u; simp only [map_mul, eval_X, eval_rename] at haG_u
    have hnum_B0_a := right_ne_zero_of_mul (left_ne_zero_of_mul haG_u)
    have hnum_Hβ0_a := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG_u))
    have h15 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG_u))
    have hβ3_L1 := right_ne_zero_of_mul h15
    rw [← eval_rename] at hβ3_L1
    have h12 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h15))
    have h10 := left_ne_zero_of_mul (left_ne_zero_of_mul h12)
    have hB0_L0 := right_ne_zero_of_mul h10
    have h8 := left_ne_zero_of_mul (left_ne_zero_of_mul h10)
    have hA3_a := right_ne_zero_of_mul h8
    have hA2_a := right_ne_zero_of_mul (left_ne_zero_of_mul h8)
    have ha14_a := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h8))))))
    have hupd0 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
    have hHβ0_U0_ne : eval (upperProf Q a 0) Htilde * eval (upperProf Q a 0) (rename tuple0 βt) ≠ 0 := by
      rw [← map_mul]; intro h0; apply hnum_Hβ0_a
      rw [eval_evalZeroVar, hupd0, eval_numU01 c.d (Or.inl rfl) hHβ0_deg hHβ0_not.2.1 hHβ0_not.2.2 a hA2_a hA3_a, h0, mul_zero]
    have hB0_U1_ne : eval (upperProf Q a 1) B0 ≠ 0 := fun h0 ↦ hnum_B0_a (by
      rw [eval_evalZeroVar, hupd0, eval_numU01 c.d (Or.inr rfl) hB0_deg hB0_not.2.1 hB0_not.2.2 a hA2_a hA3_a, h0, mul_zero])
    have hc0 : (C_L - C_R) * eval (a ∘ lowerInitSub 1) (rename tuple3 βt) = 0 := by
      have := congrArg (Polynomial.eval 0) hpLin_0; simpa [pLin] using this
    have hCL_eq : C_L = C_R := sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right hβ3_L1)
    have hc1 : (C_L - C_R) * eval (a ∘ lowerInitSub 1) (rename tuple3 αt) + cE = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpLin_0
      simpa [pLin, Polynomial.coeff_C, Polynomial.coeff_X_mul] using this
    rw [hCL_eq, sub_self, zero_mul, zero_add] at hc1
    have hE1_0 : eval (a ∘ lowerInitSub 1) E1 = 0 := by
      have hfac : (eval (upperProf Q a 0) Htilde * eval (upperProf Q a 0) (rename tuple0 βt) * a a14V *
          eval (a ∘ lowerInitSub 0) c.d.Bhat * eval (upperProf Q a 1) B0) * eval (a ∘ lowerInitSub 1) E1 = 0 := by
        dsimp only [cE] at hc1; linear_combination hc1
      exact (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hHβ0_U0_ne ha14_a) hB0_L0) hB0_U1_ne)
    exact ⟨hE1_0, hCL_eq⟩
  -- Deduce `E1 = 0`, hence `Δ * βTM = c.d.Bhat * αTM`, hence `∃ Gbar, c.d.Bhat = Gbar * βTM ∧ Δ = Gbar * αTM`!
  have hE1_zero : E1 = 0 := by
    refine rename_injective (lowerInitSub 1) (lowerInitSub_injective 1) (by
      rw [map_zero]
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGlim_ne fun a ha ↦ ?_
      have hnot_E1 : a04V ∉ (rename (lowerInitSub 1) E1).vars := fun hm ↦ by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) E1 hm)
        have h1 : (lowerInitSub 1 u).1 1 = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2' : a04V.1 1 = true := by decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
      rw [← eval_update_of_notMem hnot_E1 a 0, eval_rename]
      exact (hCL_CR_and_E1 (update a a04V 0) (update_self _ _ _)
        (by rw [eval_update_of_notMem hGlim_not_a04 a 0]; exact ha)).1)
  have hE_zero : E = 0 := by
    have hMβ : w12Sub ∉ (rename tupleM βt).vars := by rw [tupleM_eq_v12_fun]; exact (tuple_notMem_excluded 3 βt).1
    have hMα : w12Sub ∉ (rename tupleM αt).vars := by rw [tupleM_eq_v12_fun]; exact (tuple_notMem_excluded 3 αt).1
    have hE_deg12 : E.degreeOf w12Sub ≤ 1 := by
      refine (MvPolynomial.degreeOf_sub_le w12Sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.degreeOf_mul_le w12Sub _ _).trans (by
          rw [notMem_vars_iff_degreeOf_eq_zero.mp hMβ, add_zero]; exact hΔ_deg w12Sub)
      · exact (MvPolynomial.degreeOf_mul_le w12Sub _ _).trans (by
          rw [notMem_vars_iff_degreeOf_eq_zero.mp hMα, add_zero]; exact c.d.hBhat_deg w12Sub)
    have h0 : evalZeroVar w12Sub E = 0 := by
      dsimp only [E]
      rw [map_sub, evalZeroVar_mul, evalZeroVar_mul, hΔ_w12,
        evalZeroVar_eq_self_of_notMem_vars (F := rename tupleM βt) hMβ,
        evalZeroVar_eq_self_of_notMem_vars (F := rename tupleM αt) hMα]
      linear_combination -hratio
    have := eq_X_mul_pderiv_add_evalZeroVar hE_deg12
    rw [h0, add_zero] at this; change E = X w12Sub * E1 at this; rw [this, hE1_zero, mul_zero]
  have hrelM : IsRelPrime (rename tupleM αt) (rename tupleM βt) :=
    isRelPrime_rename_of_injective tupleM_injective (Or.inl hαt_ne) hrel
  have hBhat_dvd : rename tupleM βt ∣ c.d.Bhat :=
    hrelM.symm.dvd_of_dvd_mul_right ⟨Δ, by have h := sub_eq_zero.mp hE_zero; linear_combination -h⟩
  obtain ⟨Gbar, hBhat_Gbar⟩ := hBhat_dvd
  have hΔ_Gbar : Δ = rename tupleM αt * Gbar := by
    have h1 : rename tupleM βt * (Δ - rename tupleM αt * Gbar) = 0 := by
      have h2 := sub_eq_zero.mp hE_zero; rw [hBhat_Gbar] at h2; linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hβM_ne)
  -- Now extract `a14V^0` and `a14V^1` from `C_L = C_R` to prove `B0 * rename tupleBot αt - B1 * rename tupleBot βt = 0`!
  let P_bot : MvPolynomial NonTop4 K := B0 * rename tupleBot αt - B1 * rename tupleBot βt
  have hPbot_not03 : w3Sub 0 ∉ P_bot.vars ∧ w3Sub 3 ∉ P_bot.vars := by
    have hB1_not0 : w3Sub 0 ∉ B1.vars := fun hm ↦ c.d.hnot0 (vars_pderiv_sub _ _ hm)
    have hB1_not3 : w3Sub 3 ∉ B1.vars := fun hm ↦ c.d.hnot3 (vars_pderiv_sub _ _ hm)
    refine ⟨?_, ?_⟩ <;> intro hm <;> rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2 <;>
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ (by assumption)) with ha | hb
    · exact hB0_not.2.1 ha
    · exact (tuple_notMem_excluded 0 αt).2.1 hb
    · exact hB1_not0 ha
    · exact (tuple_notMem_excluded 0 βt).2.1 hb
    · exact hB0_not.2.2 ha
    · exact (tuple_notMem_excluded 0 αt).2.2 hb
    · exact hB1_not3 ha
    · exact (tuple_notMem_excluded 0 βt).2.2 hb
  have hPbot_zero : P_bot = 0 := by
    refine eq_zero_of_eval_upperProf_zero_U0_no03 c.d hPbot_not03.1 hPbot_not03.2 hGlim_ne fun a ha ↦ ?_
    let a0 : InitialData 4 K := update a a04V 0
    have ha0_G : eval a0 G_lim ≠ 0 := by rwa [eval_update_of_notMem hGlim_not_a04 a 0]
    have ha0_U0_eq : eval (upperProf Q a 0) P_bot = eval (upperProf Q a0 0) P_bot := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 0 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
        dsimp only [a0]; rw [update_of_ne]; intro heq
        have h1 := upperInitMap_012_bit_self 0 u hw
        have hu0 := (upperInitMap_val_of_le2 0 u hw).trans heq
        have h2' : a04V.1 0 = false := by decide
        rw [hu0, h2'] at h1; exact Bool.false_ne_true h1
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
          x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        have ha0_L23 (m : Fin 5) (hm : m = 2 ∨ m = 3) : a0 ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun x ↦ by
          dsimp only [Function.comp_apply, a0]; rw [update_of_ne]; intro heq
          have h1 : (lowerInitSub m x).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
          have h2' : a04V.1 m = true := by rcases hm with rfl | rfl <;> decide
          have := congrArg (fun y : InitialVertex 4 ↦ y.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu hPbot_not03.1
        · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, ha0_L23 2 (Or.inl rfl)]
        · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, ha0_L23 3 (Or.inr rfl)]
        · exact absurd hu hPbot_not03.2
    rw [ha0_U0_eq]
    -- Vary `t := a0 a14V` in `(hCL_CR_and_E1 _ _ _).2`!
    have hpG_ne : polyInVar a14V a0 G_lim ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval (a0 a14V)) h0
      rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero] at this; exact ha0_G this
    have ha14_Lm (m : Fin 5) (hm : m = 0 ∨ m = 2 ∨ m = 3) (t : K) : update a0 a14V t ∘ lowerInitSub m = a0 ∘ lowerInitSub m :=
      funext fun u ↦ by
        dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
        have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2' : a14V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
    have ha14_L1 (P : MvPolynomial NonTop4 K) (h3 : w3Sub 3 ∉ P.vars) (t : K) :
        eval (update a0 a14V t ∘ lowerInitSub 1) P = eval (a0 ∘ lowerInitSub 1) P := by
      rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm' ↦ ?_) _ _
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) P hm')
      exact h3 ((lowerInitSub_injective 1 (heq.trans (by decide : a14V = lowerInitSub 1 (w3Sub 3)))) ▸ hu)
    have ha14_U1 (P : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ P.vars) (h3 : w3Sub 3 ∉ P.vars) (t : K) :
        eval (upperProf Q (update a0 a14V t) 1) P = eval (upperProf Q a0 1) P := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 1 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, update_of_ne]
        intro heq
        have h1 := upperInitMap_012_bit_self 1 u hw
        have hu1 := (upperInitMap_val_of_le2 1 u hw).trans heq
        have h2' : a14V.1 1 = false := by decide
        rw [hu1, h2'] at h1; exact Bool.false_ne_true h1
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
          x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu h0
        · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, ha14_Lm 2 (Or.inr (Or.inl rfl)) t]
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, ha14_Lm 3 (Or.inr (Or.inr rfl)) t]
        · exact absurd hu h3
    have ha14_U0_V12 (P : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ P.vars) (h0 : w3Sub 0 ∉ P.vars) (h3 : w3Sub 3 ∉ P.vars) (t : K) :
        eval (upperProf Q (update a0 a14V t) 0) P = eval (upperProf Q a0 0) P := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 0 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, update_of_ne]
        intro heq
        have hu0 := (upperInitMap_val_of_le2 0 u hw).trans heq
        exact h12 ((upperInitMap_inj_on_le2 0 u w12Sub hw (by decide) (hu0.trans (by decide : a14V = upperInitMap 0 w12Sub))) ▸ hu)
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
        have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
          x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu h0
        · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, ha14_Lm 2 (Or.inr (Or.inl rfl)) t]
        · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, ha14_Lm 3 (Or.inr (Or.inr rfl)) t]
        · exact absurd hu h3
    have ha14_BU0 (t : K) : eval (upperProf Q (update a0 a14V t) 0) c.d.Bhat =
        eval (upperProf Q a0 0) B0 + t * eval (upperProf Q a0 0) B1 := by
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (c.d.hBhat_deg w12Sub)]
      rw [map_add, map_mul, eval_X]
      have hlt0 := upperInitMap_weight_lt4 0 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt0,
        show (⟨Fin.insertNth 0 true w12Sub.1, hlt0⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide,
        update_self,
        ha14_U0_V12 B1 (notMem_vars_pderiv_of_degreeOf_le_one (c.d.hBhat_deg w12Sub))
          (fun hm ↦ c.d.hnot0 (vars_pderiv_sub _ _ hm)) (fun hm ↦ c.d.hnot3 (vars_pderiv_sub _ _ hm)) t,
        ha14_U0_V12 B0 hB0_not.1 hB0_not.2.1 hB0_not.2.2 t]
      ring
    set KL : K := eval (upperProf Q a0 0) Htilde * eval (upperProf Q a0 0) (rename tuple0 βt) *
      eval (a0 ∘ lowerInitSub 1) Htilde * eval (a0 ∘ lowerInitSub 1) (rename tupleM βt) *
      eval (a0 ∘ lowerInitSub 0) c.d.Bhat * eval (upperProf Q a0 1) B0
    set KR : K := eval (upperProf Q a0 1) Htilde * eval (upperProf Q a0 1) (rename tuple0 βt) *
      eval (upperProf Q a0 1) (rename tuple3 βt) * eval (a0 ∘ lowerInitSub 1) c.d.Bhat *
      eval (a0 ∘ lowerInitSub 0) Htilde * eval (a0 ∘ lowerInitSub 0) (rename tuple0 βt)
    let pLin2 : Polynomial K :=
      Polynomial.C (KL * MvPolynomial.eval (a0 ∘ lowerInitSub 1) (rename tuple0 βt) - KR * MvPolynomial.eval (upperProf Q a0 0) B0) +
      Polynomial.X * Polynomial.C (KL * MvPolynomial.eval (a0 ∘ lowerInitSub 1) (rename tuple0 αt) - KR * MvPolynomial.eval (upperProf Q a0 0) B1)
    have hpLin2_0 : pLin2 = 0 := by
      refine poly_eq_zero_of_eval_zero_outside pLin2 (polyInVar a14V a0 G_lim) hpG_ne fun t ht ↦ ?_
      rw [eval_polyInVar] at ht
      have hcr := (hCL_CR_and_E1 (update a0 a14V t)
        (by rw [update_of_ne (by decide : a04V ≠ a14V)]; exact update_self _ _ _) ht).2
      rw [update_self, ha14_U0_V12 Htilde hH_not.1 hH_not.2.1 hH_not.2.2 t,
        ha14_U0_V12 (rename tuple0 βt) (tuple_notMem_excluded 2 βt).1 (tuple_notMem_excluded 2 βt).2.1 (tuple_notMem_excluded 2 βt).2.2 t,
        ha14_L1 Htilde hH_not.2.2 t,
        ha14_L1 (rename tuple0 βt) (tuple_notMem_excluded 2 βt).2.2 t,
        ha14_L1 (rename tuple0 αt) (tuple_notMem_excluded 2 αt).2.2 t,
        ha14_L1 (rename tupleM βt) (tuple_notMem_excluded 3 βt).2.2 t,
        ha14_L1 c.d.Bhat c.d.hnot3 t,
        ha14_Lm 0 (Or.inl rfl) t,
        ha14_U1 B0 hB0_not.2.1 hB0_not.2.2 t,
        ha14_U1 Htilde hH_not.2.1 hH_not.2.2 t,
        ha14_U1 (rename tuple0 βt) (tuple_notMem_excluded 2 βt).2.1 (tuple_notMem_excluded 2 βt).2.2 t,
        ha14_U1 (rename tuple3 βt) (tuple_notMem_excluded 1 βt).2.1 (tuple_notMem_excluded 1 βt).2.2 t,
        ha14_BU0 t] at hcr
      simp only [pLin2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [KL, KR]; linear_combination hcr
    have hc0 : KL * eval (a0 ∘ lowerInitSub 1) (rename tuple0 βt) - KR * eval (upperProf Q a0 0) B0 = 0 := by
      have := congrArg (Polynomial.eval 0) hpLin2_0; simpa [pLin2] using this
    have hc1 : KL * eval (a0 ∘ lowerInitSub 1) (rename tuple0 αt) - KR * eval (upperProf Q a0 0) B1 = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpLin2_0
      simpa [pLin2, Polynomial.coeff_C, Polynomial.coeff_X_mul] using this
    have hKR_ne : KR ≠ 0 := by
      have h := ha0_G; dsimp only [G_lim] at h; simp only [map_mul, eval_X, eval_rename] at h
      have hnum_A00 := right_ne_zero_of_mul h
      have h15 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
      have hβ0_L0 := right_ne_zero_of_mul (left_ne_zero_of_mul h15)
      rw [← eval_rename] at hβ0_L0
      have hH_L0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h15))
      have h12 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h15))
      have hB1_L1 := right_ne_zero_of_mul (left_ne_zero_of_mul h12)
      have h8 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h12)))
      have hA3_a := right_ne_zero_of_mul h8
      have hA2_a := right_ne_zero_of_mul (left_ne_zero_of_mul h8)
      have hupd0 : update a0 a04V 0 = a0 := by dsimp only [a0]; rw [update_idem]
      have hA00_U1 : eval (upperProf Q a0 1) Htilde * eval (upperProf Q a0 1) (rename tuple0 βt) *
          eval (upperProf Q a0 1) (rename tuple3 βt) ≠ 0 := by
        rw [← map_mul, ← map_mul]; intro h0; apply hnum_A00
        rw [eval_evalZeroVar, hupd0, eval_numU01 c.d (Or.inr rfl) hA00_deg hA00_not.2.1 hA00_not.2.2 a0 hA2_a hA3_a, h0, mul_zero]
      dsimp only [KR]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA00_U1 hB1_L1) hH_L0) hβ0_L0
    have hTB_T0 (P : MvPolynomial (Fin 3) K) :
        eval (upperProf Q a0 0) (rename tupleBot P) = eval (a0 ∘ lowerInitSub 1) (rename tuple0 P) := by
      rw [eval_rename, eval_rename]; refine congrArg (fun f ↦ eval f P) (funext fun i ↦ ?_)
      have hw : Cube.weight (tupleBot i).1 ≤ 2 := by fin_cases i <;> decide
      have hlt := upperInitMap_weight_lt4 0 (tupleBot i) hw
      dsimp only [Function.comp_apply]
      rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 0 (tupleBot i) hw, upper0_tupleBot_eq_lower1_tuple0 i]
    dsimp only [P_bot]; rw [map_sub, map_mul, map_mul, hTB_T0 αt, hTB_T0 βt]
    have hfac : KR * (eval (upperProf Q a0 0) B0 * eval (a0 ∘ lowerInitSub 1) (rename tuple0 αt) -
        eval (upperProf Q a0 0) B1 * eval (a0 ∘ lowerInitSub 1) (rename tuple0 βt)) = 0 := by
      linear_combination eval (a0 ∘ lowerInitSub 1) (rename tuple0 βt) * hc1 -
        eval (a0 ∘ lowerInitSub 1) (rename tuple0 αt) * hc0
    exact (mul_eq_zero.mp hfac).resolve_left hKR_ne
  -- Cancel `rename tupleM βt` from `B0 * αTB = B1 * βTB`, then UFD gives `Gbar = G0 * (βTB + X w12Sub * αTB)`!
  have hGbar_ne : Gbar ≠ 0 := fun h0 ↦ c.d.hBhat_ne (by rw [hBhat_Gbar, h0, mul_zero])
  have hGbar_deg : ∀ u, Gbar.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le c.d.hBhat_ne ⟨rename tupleM βt, by rw [hBhat_Gbar, mul_comm]⟩ u).trans (c.d.hBhat_deg u)
  have hB0_G : B0 = rename tupleM βt * evalZeroVar w12Sub Gbar := by
    dsimp only [B0]; rw [hBhat_Gbar, evalZeroVar_mul,
      evalZeroVar_eq_self_of_notMem_vars (tupleM_eq_v12_fun ▸ (tuple_notMem_excluded 3 βt).1)]
  have hB1_G : B1 = rename tupleM βt * pderiv w12Sub Gbar := by
    have hMβ : w12Sub ∉ (rename tupleM βt).vars := by rw [tupleM_eq_v12_fun]; exact (tuple_notMem_excluded 3 βt).1
    dsimp only [B1]; rw [hBhat_Gbar, pderiv_mul', MvPolynomial.pderiv_eq_zero_of_notMem_vars hMβ, mul_zero, add_zero]
  have hGbar_rel : evalZeroVar w12Sub Gbar * rename tupleBot αt = pderiv w12Sub Gbar * rename tupleBot βt := by
    have h1 := sub_eq_zero.mp hPbot_zero
    rw [hB0_G, hB1_G] at h1
    have h2 : rename tupleM βt * (evalZeroVar w12Sub Gbar * rename tupleBot αt - pderiv w12Sub Gbar * rename tupleBot βt) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hβM_ne)
  have hrelB : IsRelPrime (rename tupleBot αt) (rename tupleBot βt) :=
    isRelPrime_rename_of_injective tupleBot_injective (Or.inl hαt_ne) hrel
  obtain ⟨G0, hGbar0_eq⟩ := hrelB.symm.dvd_of_dvd_mul_right ⟨pderiv w12Sub Gbar, by rw [hGbar_rel, mul_comm]⟩
  have hβB_ne : rename tupleBot βt ≠ 0 := fun h0 ↦ hβt_ne (rename_injective _ tupleBot_injective (h0.trans (map_zero _).symm))
  have hGbar1_eq : pderiv w12Sub Gbar = G0 * rename tupleBot αt := by
    have h1 : rename tupleBot βt * (pderiv w12Sub Gbar - G0 * rename tupleBot αt) = 0 := by
      have := hGbar_rel; rw [hGbar0_eq] at this; linear_combination -this
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hβB_ne)
  have hGbar_fac : Gbar = G0 * (rename tupleBot βt + X w12Sub * rename tupleBot αt) := by
    have := eq_X_mul_pderiv_add_evalZeroVar (hGbar_deg w12Sub)
    rw [hGbar0_eq, hGbar1_eq] at this; linear_combination this
  have hG0_ne : G0 ≠ 0 := fun h0 ↦ hGbar_ne (by rw [hGbar_fac, h0, zero_mul])
  have hvars_dvd : ∀ {D P : MvPolynomial NonTop4 K}, P ≠ 0 → D ∣ P → D.vars ⊆ P.vars := by
    intro D P hP ⟨E, hPE⟩ v hv
    have hD0 : D ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, zero_mul])
    have hE0 : E ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, mul_zero])
    by_contra hnv
    have hdegP : P.degreeOf v = 0 := notMem_vars_iff_degreeOf_eq_zero.mp hnv
    have hdegD : D.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
    rw [hPE, MvPolynomial.degreeOf_mul_eq hD0 hE0] at hdegP; omega
  have hG0_sub : G0.vars ⊆ B0.vars := hvars_dvd c.hB12_ne ⟨rename tupleM βt * rename tupleBot βt, by
    rw [hB0_G, hGbar0_eq]; ring⟩
  have hG0_deg : ∀ u, G0.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le c.hB12_ne ⟨rename tupleM βt * rename tupleBot βt, by
      rw [show evalZeroVar w12Sub c.d.Bhat = B0 from rfl, hB0_G, hGbar0_eq]; ring⟩ u).trans (hB0_deg u)
  refine ⟨G0, hG0_ne, fun hm ↦ hB0_not.1 (hG0_sub hm), fun hm ↦ hB0_not.2.1 (hG0_sub hm),
    fun hm ↦ hB0_not.2.2 (hG0_sub hm), hG0_deg, ?_, ?_⟩
  · rw [hBhat_Gbar, hGbar_fac]; ring
  · rw [hΔ_Gbar, hGbar_fac]; ring

/-- Bundled exact `(4.8)` & `(4.10)` factorization data for **Case 4C-nonconst**!
Closed under direction reversal (`Case4CFacData.rev`), ready for `World2S2JcTopB0Part4b.lean`. -/
structure Case4CFacData (Q : MvPolynomial (Vertex 4) K) where
  c : Case4CNormData Q
  αt : MvPolynomial (Fin 3) K
  βt : MvPolynomial (Fin 3) K
  Htilde : MvPolynomial NonTop4 K
  G0 : MvPolynomial NonTop4 K
  hαt_ne : αt ≠ 0
  hβt_ne : βt ≠ 0
  hrel : IsRelPrime αt βt
  hαt_deg : ∀ i : Fin 3, αt.degreeOf i ≤ 1
  hβt_deg : ∀ i : Fin 3, βt.degreeOf i ≤ 1
  hnonconst : ∀ lam : K, βt ≠ C lam * αt
  hH_ne : Htilde ≠ 0
  hG0_ne : G0 ≠ 0
  hH_not : w12Sub ∉ Htilde.vars ∧ w3Sub 0 ∉ Htilde.vars ∧ w3Sub 3 ∉ Htilde.vars
  hG0_not : w12Sub ∉ G0.vars ∧ w3Sub 0 ∉ G0.vars ∧ w3Sub 3 ∉ G0.vars
  hH_deg : ∀ u : NonTop4, Htilde.degreeOf u ≤ 1
  hG0_deg : ∀ u : NonTop4, G0.degreeOf u ≤ 1
  hBhat_fac : c.d.Bhat = G0 * (rename tupleBot βt + X w12Sub * rename tupleBot αt) * rename tupleM βt
  hA_fac : topASub Q =
    X w12Sub * Htilde * (rename tuple0 βt + X (w3Sub 3) * rename tuple0 αt) *
      (rename tuple3 βt + X (w3Sub 0) * rename tuple3 αt) +
    X (w3Sub 0) * X (w3Sub 3) * G0 * (rename tupleBot βt + X w12Sub * rename tupleBot αt) * rename tupleM αt

/-- Direction-reversal involution on `Case4CFacData`. -/
def Case4CFacData.rev [Infinite K] {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q) :
    Case4CFacData (revDirPoly Q) where
  c := fac.c.rev
  αt := rename sw3 fac.αt
  βt := rename sw3 fac.βt
  Htilde := rename revNonTop fac.Htilde
  G0 := rename revNonTop fac.G0
  hαt_ne := fun h0 ↦ fac.hαt_ne (rename_injective _ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sw3]) (h0.trans (map_zero _).symm))
  hβt_ne := fun h0 ↦ fac.hβt_ne (rename_injective _ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sw3]) (h0.trans (map_zero _).symm))
  hrel := isRelPrime_rename_of_injective (fun (i j : Fin 3) hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sw3]) (Or.inl fac.hαt_ne) fac.hrel
  hαt_deg := fun i ↦ by
    have hsw : sw3 (sw3 i) = i := by fin_cases i <;> decide
    rw [← hsw, degreeOf_rename_of_injective (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [sw3])]
    exact fac.hαt_deg _
  hβt_deg := fun i ↦ by
    have hsw : sw3 (sw3 i) = i := by fin_cases i <;> decide
    rw [← hsw, degreeOf_rename_of_injective (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [sw3])]
    exact fac.hβt_deg _
  hnonconst := fun lam heq ↦ fac.hnonconst lam (rename_injective sw3
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [sw3]) (by rw [map_mul, rename_C]; exact heq))
  hH_ne := fun h0 ↦ fac.hH_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  hG0_ne := fun h0 ↦ fac.hG0_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  hH_not := ⟨
    fun hm ↦ by obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop _ hm)
                exact fac.hH_not.1 ((revNonTop_injective (heq.trans revNonTop_w12Sub.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop _ hm)
                exact fac.hH_not.2.2 ((revNonTop_injective (heq.trans revNonTop_w3Sub_3.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop _ hm)
                exact fac.hH_not.2.1 ((revNonTop_injective (heq.trans revNonTop_w3Sub_0.symm)) ▸ hu)⟩
  hG0_not := ⟨
    fun hm ↦ by obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop _ hm)
                exact fac.hG0_not.1 ((revNonTop_injective (heq.trans revNonTop_w12Sub.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop _ hm)
                exact fac.hG0_not.2.2 ((revNonTop_injective (heq.trans revNonTop_w3Sub_3.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop _ hm)
                exact fac.hG0_not.2.1 ((revNonTop_injective (heq.trans revNonTop_w3Sub_0.symm)) ▸ hu)⟩
  hH_deg := fun u ↦ by rw [← revNonTop_involutive u, degreeOf_rename_of_injective revNonTop_injective]; exact fac.hH_deg _
  hG0_deg := fun u ↦ by rw [← revNonTop_involutive u, degreeOf_rename_of_injective revNonTop_injective]; exact fac.hG0_deg _
  hBhat_fac := by
    change rename revNonTop fac.c.d.Bhat = _
    rw [fac.hBhat_fac]
    simp only [map_mul, map_add, rename_X, revNonTop_w12Sub, rename_rename]
    have hB_sw : revNonTop ∘ tupleBot = tupleBot ∘ sw3 := funext fun i ↦ by fin_cases i <;> decide
    have hM_sw : revNonTop ∘ tupleM = tupleM ∘ sw3 := funext fun i ↦ by fin_cases i <;> decide
    rw [hB_sw, hM_sw, ← rename_rename, ← rename_rename, ← rename_rename]
  hA_fac := by
    rw [topASub_revDirPoly' fac.c.d.hyp.cand.multiAffine, fac.hA_fac]
    simp only [map_add, map_mul, rename_X, revNonTop_w12Sub, revNonTop_w3Sub_0, revNonTop_w3Sub_3, rename_rename]
    have h0_sw : revNonTop ∘ tuple0 = tuple3 ∘ sw3 := funext fun i ↦ by fin_cases i <;> decide
    have h3_sw : revNonTop ∘ tuple3 = tuple0 ∘ sw3 := funext fun i ↦ by fin_cases i <;> decide
    have hB_sw : revNonTop ∘ tupleBot = tupleBot ∘ sw3 := funext fun i ↦ by fin_cases i <;> decide
    have hM_sw : revNonTop ∘ tupleM = tupleM ∘ sw3 := funext fun i ↦ by fin_cases i <;> decide
    rw [h0_sw, h3_sw, hB_sw, hM_sw]
    simp only [← rename_rename]; ring

/-- **Main deliverable of Part 4a:** Every `Case4CNormData Q` produces exact `(4.8)`–`(4.10)`
factorization data `Case4CFacData Q`! -/
theorem exists_case4CFacData [Infinite K] {Q : MvPolynomial (Vertex 4) K} (c : Case4CNormData Q) :
    Nonempty (Case4CFacData Q) := by
  obtain ⟨αt, βt, hαt_ne, hβt_ne, hrel, hαt_deg, hβt_deg, hnonconst, hratio⟩ := step_4_2_R0_tupleM c
  obtain ⟨Htilde, Δ, hH_ne, hH_not12, hH_not0, hH_not3, hH_deg, hΔ_not0, hΔ_not3, hΔ_deg, hΔ_w12, h48⟩ :=
    step_4_3_eq_4_8 c hαt_ne hβt_ne hrel hαt_deg hβt_deg hratio
  obtain ⟨G0, hG0_ne, hG0_not12, hG0_not0, hG0_not3, hG0_deg, hBhat_fac, hΔ_fac⟩ :=
    step_4_3_eq_4_10 c hαt_ne hβt_ne hrel hratio hH_ne ⟨hH_not12, hH_not0, hH_not3⟩ hH_deg
      ⟨hΔ_not0, hΔ_not3⟩ hΔ_deg hΔ_w12 h48
  exact ⟨{
    c := c
    αt := αt
    βt := βt
    Htilde := Htilde
    G0 := G0
    hαt_ne := hαt_ne
    hβt_ne := hβt_ne
    hrel := hrel
    hαt_deg := hαt_deg
    hβt_deg := hβt_deg
    hnonconst := hnonconst
    hH_ne := hH_ne
    hG0_ne := hG0_ne
    hH_not := ⟨hH_not12, hH_not0, hH_not3⟩
    hG0_not := ⟨hG0_not12, hG0_not0, hG0_not3⟩
    hH_deg := hH_deg
    hG0_deg := hG0_deg
    hBhat_fac := hBhat_fac
    hA_fac := by rw [h48, hΔ_fac]; ring
  }⟩

end TopB0Part4a

end

end IntegrableSystems.BHCC.GlobalO1Branch2W2
