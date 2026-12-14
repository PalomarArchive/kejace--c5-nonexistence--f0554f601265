module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part2

/-!
# Global O1 Branch 2 World 2: `Jc topB = 0` Elimination — Part 2b (Shared Part-4 Helpers & Case 4A)

Pure-kernel formalization of **Section 5.3 (Case 4A: `w₁₂ ∣ A`, `w₁₂ ∤ Bhat`)** from
`docs/conjectures/o1-s2-jc-topb0-proof.md`, together with shared algebraic helpers reused in
Cases 4B and 4C (`World2S2JcTopB0Part3.lean`):

- **Section 0:** `notMem_vars_of_coprime_wronskian_eq_zero`, `evalZeroVar_comm`,
  `pderiv_rename_revNonTop`, `numU01` (cleared numerator of `eval (upperProf Q a r) F` for `F ∈ K[V₁₂]`),
  `eq_zero_of_eval_upperProf_zero_S8_U2` (Zariski-density sweeper on `S₈` in `U₂'`), and
  `expand4_coeff` (16-coefficient multiaffine expansion in 4 distinct variables).
- **Section 1:** `false_of_case4A` — proves unconditionally that under `TopB0Data Q` (with NO
  `(y₁, y₂, w₂₃, w₀₁) ∤ A` gauge assumption!), `evalZeroVar w12Sub (topASub Q) = 0` leads to `False`.

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO imports of `BranchIIb`/`LevelInfStratum5c`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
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

section TopB0Part2b

variable {K : Type*} [Field K]

/-! ## Section 0. Shared Algebraic Helpers for Cases 4A, 4B, 4C -/

/-- If `F, G` are multiaffine and coprime with `F ≠ 0` and `F * ∂_v G = G * ∂_v F`, then
`v ∉ F.vars` and `v ∉ G.vars`. -/
theorem notMem_vars_of_coprime_wronskian_eq_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F G : MvPolynomial σ K} {v : σ}
    (hF_ne : F ≠ 0) (hF_deg : ∀ u, F.degreeOf u ≤ 1) (hG_deg : ∀ u, G.degreeOf u ≤ 1)
    (hcop : ∀ R : MvPolynomial σ K, Irreducible R → ¬ (R ∣ F ∧ R ∣ G))
    (hW : F * pderiv v G = G * pderiv v F) :
    v ∉ F.vars ∧ v ∉ G.vars := by
  have hF_dvd_pdF : F ∣ pderiv v F := by
    refine dvd_of_irred_dvd_of_multiaffine hF_ne hF_deg fun R hR hRF ↦ ?_
    have hRG : R ∣ G * pderiv v F := hW ▸ dvd_mul_of_dvd_left hRF (pderiv v G)
    exact ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hR).dvd_or_dvd hRG).resolve_left
      fun hR_G ↦ hcop R hR ⟨hRF, hR_G⟩
  have hnotF : v ∉ F.vars := by
    intro hvF
    have hpd0 : pderiv v F = 0 :=
      eq_zero_of_dvd_of_mem_vars_notMem hvF (notMem_vars_pderiv_of_degreeOf_le_one (hF_deg v)) hF_dvd_pdF
    have hlin := eq_X_mul_pderiv_add_evalZeroVar (hF_deg v)
    rw [hpd0, mul_zero, zero_add] at hlin
    exact notMem_vars_evalZeroVar v F (hlin ▸ hvF)
  have hpdF0 : pderiv v F = 0 := MvPolynomial.pderiv_eq_zero_of_notMem_vars hnotF
  rw [hpdF0, mul_zero] at hW
  have hpdG0 : pderiv v G = 0 := (mul_eq_zero.mp hW).resolve_left hF_ne
  have hnotG : v ∉ G.vars := by
    have hlin := eq_X_mul_pderiv_add_evalZeroVar (hG_deg v)
    rw [hpdG0, mul_zero, zero_add] at hlin
    rw [hlin]; exact notMem_vars_evalZeroVar v G
  exact ⟨hnotF, hnotG⟩

/-- `IsRelPrime` wrapper around `notMem_vars_of_coprime_wronskian_eq_zero` (handles `F = 0` too). -/
theorem notMem_vars_of_isRelPrime_wronskian [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F G : MvPolynomial σ K} {v : σ}
    (hrel : IsRelPrime F G) (hF_deg : ∀ u, F.degreeOf u ≤ 1) (hG_deg : ∀ u, G.degreeOf u ≤ 1)
    (hW : G * pderiv v F - F * pderiv v G = 0) :
    v ∉ F.vars ∧ v ∉ G.vars := by
  by_cases hF0 : F = 0
  · subst hF0
    have hG_u : IsUnit G := hrel (dvd_zero G) dvd_rfl
    have hG_eq : G = C (G.coeff 0) := by
      ext m; by_cases hm : m = 0
      · subst hm; simp
      · simp [coeff_C, Ne.symm hm, isNilpotent_iff_eq_zero.mp ((MvPolynomial.isUnit_iff.mp hG_u).2 m hm)]
    rw [hG_eq, MvPolynomial.vars_C]; simp
  · exact notMem_vars_of_coprime_wronskian_eq_zero hF0 hF_deg hG_deg
      (fun R hR ⟨hRF, hRG⟩ ↦ hR.not_isUnit (hrel hRF hRG)) (sub_eq_zero.mp hW).symm

/-- `evalZeroVar` commutes for any two variables. -/
theorem evalZeroVar_comm [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (u v : σ) (F : MvPolynomial σ K) :
    evalZeroVar u (evalZeroVar v F) = evalZeroVar v (evalZeroVar u F) := by
  by_cases huv : u = v
  · subst huv; rfl
  · refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial σ K)) one_ne_zero fun g _ ↦ ?_)
    rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar,
      Function.update_comm huv, sub_self]

/-- `pderiv` commutes with `rename revNonTop` via `revNonTop v`. -/
theorem pderiv_rename_revNonTop (v : NonTop4) (F : MvPolynomial NonTop4 K) :
    pderiv v (rename revNonTop F) = rename revNonTop (pderiv (revNonTop v) F) := by
  have hinv : revNonTop (revNonTop v) = v := revNonTop_involutive v
  conv_lhs => rw [← hinv]
  exact pderiv_rename_of_unique_preimage' revNonTop (revNonTop v)
    (fun u ↦ revNonTop_injective.eq_iff) F

private theorem upperInitMap_bit_self :
    ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true := by decide

theorem s8_class_nonTop4 (u : NonTop4)
    (h1 : u ≠ w12Sub) (h2 : u ≠ w3Sub 0) (h3 : u ≠ w3Sub 3)
    (h4 : u ≠ w2Sub 2 3 (by decide)) (h5 : u ≠ w2Sub 0 2 (by decide))
    (h6 : u ≠ w1Sub 2) (h7 : u ≠ w3Sub 1) :
    u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
      u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := by
  have hall : ∀ x : NonTop4, x ∈ ([w12Sub, w3Sub 0, w3Sub 3, w2Sub 2 3 (by decide),
      w2Sub 0 2 (by decide), w1Sub 2, w3Sub 1, bSub, w1Sub 0, w1Sub 3, w2Sub 0 3 (by decide),
      w1Sub 1, w2Sub 0 1 (by decide), w2Sub 1 3 (by decide), w3Sub 2] : List NonTop4) := by decide
  have hu := hall u
  simp only [List.mem_cons, List.not_mem_nil, or_false, h1, h2, h3, h4, h5, h6, h7, false_or] at hu
  exact hu

/-- Cleared numerator of `eval (upperProf Q a r) F` for `r ∈ {0, 1}` and `F ∈ K[V₁₂]` multiaffine:
equals `A(L_2') * A(L_3') * eval (upperProf Q a r) F` whenever `A(L_2'), A(L_3') ≠ 0`. -/
def numU01 {Q : MvPolynomial (Vertex 4) K} (r : Fin 5) (F : MvPolynomial NonTop4 K) :
    MvPolynomial (InitialVertex 4) K :=
  lowerA4 (polyFn Q) 2 * lowerA4 (polyFn Q) 3 *
      rename (upperInitMap r) (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) F)) -
    lowerB4 (polyFn Q) 2 * lowerA4 (polyFn Q) 3 *
      rename (upperInitMap r) (pderiv (w3Sub 1) (evalZeroVar (w3Sub 2) F)) -
    lowerA4 (polyFn Q) 2 * lowerB4 (polyFn Q) 3 *
      rename (upperInitMap r) (evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) F)) +
    lowerB4 (polyFn Q) 2 * lowerB4 (polyFn Q) 3 *
      rename (upperInitMap r) (pderiv (w3Sub 1) (pderiv (w3Sub 2) F))

theorem eval_numU01 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {r : Fin 5} (hr : r = 0 ∨ r = 1)
    {F : MvPolynomial NonTop4 K} (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1)
    (hF_y0 : w3Sub 0 ∉ F.vars) (hF_y3 : w3Sub 3 ∉ F.vars)
    (a : InitialData 4 K)
    (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0)
    (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0) :
    eval a (numU01 (Q := Q) r F) =
      eval (a ∘ lowerInitSub 2) (topASub Q) * eval (a ∘ lowerInitSub 3) (topASub Q) *
        eval (upperProf Q a r) F := by
  have hMA := d.hyp.cand.multiAffine
  have hF_dec : F = evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) F) +
      X (w3Sub 1) * pderiv (w3Sub 1) (evalZeroVar (w3Sub 2) F) +
      X (w3Sub 2) * evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) F) +
      X (w3Sub 1) * X (w3Sub 2) * pderiv (w3Sub 1) (pderiv (w3Sub 2) F) := by
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (hFdeg (w3Sub 2))
    have h1p := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 2) (w3Sub 1) F).trans (hFdeg _))
    have h1e := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 2) (w3Sub 1) F).trans (hFdeg _))
    conv_lhs => rw [h2, h1p, h1e]
    ring
  have hle2_c (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ F.vars)
      (hn1 : w3Sub 1 ∉ R.vars) (hn2 : w3Sub 2 ∉ R.vars) :
      ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
    by_contra hgt
    have hw3 : Cube.weight u.1 = 3 := by
      have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
    have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
      v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hF_y0 (hRs hu)
    · exact hn1 hu
    · exact hn2 hu
    · exact hF_y3 (hRs hu)
  have h00_le2 := hle2_c _ ((vars_evalZeroVar_subset _ _).trans (vars_evalZeroVar_subset _ _))
    (notMem_vars_evalZeroVar _ _) (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 2) F (vars_evalZeroVar_subset _ _ hm))
  have h10_le2 := hle2_c _ ((vars_pderiv_sub _ _).trans (vars_evalZeroVar_subset _ _))
    (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hFdeg _)))
    (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 2) F (vars_pderiv_sub _ _ hm))
  have h01_le2 := hle2_c _ ((vars_evalZeroVar_subset _ _).trans (vars_pderiv_sub _ _))
    (notMem_vars_evalZeroVar _ _)
    (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hFdeg _) (vars_evalZeroVar_subset _ _ hm))
  have h11_le2 := hle2_c _ ((vars_pderiv_sub _ _).trans (vars_pderiv_sub _ _))
    (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hFdeg _)))
    (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hFdeg _) (vars_pderiv_sub _ _ hm))
  have hy1 : upperProf Q a r (w3Sub 1) = lowerZ Q id a 2 := by
    rcases hr with rfl | rfl
    · rw [show w3Sub 1 = upSlot 0 2 by decide]; exact upperProf_upSlot Q a (by decide)
    · rw [show w3Sub 1 = upSlot 1 2 by decide]; exact upperProf_upSlot Q a (by decide)
  have hy2 : upperProf Q a r (w3Sub 2) = lowerZ Q id a 3 := by
    rcases hr with rfl | rfl
    · rw [show w3Sub 2 = upSlot 0 3 by decide]; exact upperProf_upSlot Q a (by decide)
    · rw [show w3Sub 2 = upSlot 1 3 by decide]; exact upperProf_upSlot Q a (by decide)
  conv_rhs => rw [hF_dec]
  simp only [numU01, map_add, map_sub, map_mul, eval_X, hy1, hy2,
    lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
    eval_rename_upperInitMap Q a r h00_le2, eval_rename_upperInitMap Q a r h10_le2,
    eval_rename_upperInitMap Q a r h01_le2, eval_rename_upperInitMap Q a r h11_le2,
    eval_rename, lowerZ_id_eq hMA]
  field_simp [hA2, hA3]; ring

theorem numU01_ne_zero_on_S0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {r : Fin 5} (hr : r = 0 ∨ r = 1)
    {F : MvPolynomial NonTop4 K} (hFne : F ≠ 0)
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1)
    (hF_w12 : w12Sub ∉ F.vars) (hF_y0 : w3Sub 0 ∉ F.vars) (hF_y3 : w3Sub 3 ∉ F.vars)
    {S₀ : Finset (InitialVertex 4)} (hS₀ : ∀ w ∈ S₀, w = a04V ∨ w = a14V ∨ w = u5V) :
    ∃ a : InitialData 4 K, (∀ w ∈ S₀, a w = 0) ∧ eval a (numU01 (Q := Q) r F) ≠ 0 := by
  by_contra hall; push Not at hall
  have hMA := d.hyp.cand.multiAffine
  have hA2_ne : ∀ w ∈ S₀, w ∉ (rename (lowerInitSub 2) (topASub Q)).vars := fun w hw hm ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 2) _ hm)
    have h2 : (lowerInitSub 2 u).1 2 = false := by simp [lowerInitSub, lowerInit_val_self]
    have hw2 : w.1 2 = true := by rcases hS₀ w hw with rfl | rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 2) heq
    rw [h2, hw2] at this; exact Bool.false_ne_true this
  have hA3_ne : ∀ w ∈ S₀, w ∉ (rename (lowerInitSub 3) (topASub Q)).vars := fun w hw hm ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) _ hm)
    have h3 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
    have hw3 : w.1 3 = true := by rcases hS₀ w hw with rfl | rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq
    rw [h3, hw3] at this; exact Bool.false_ne_true this
  let G := lowerA4 (polyFn Q) 2 * lowerA4 (polyFn Q) 3
  have hG_ne : G ≠ 0 := by
    dsimp only [G]; rw [lowerA4_eq_rename_topASub hMA, lowerA4_eq_rename_topASub hMA]
    exact mul_ne_zero
      (fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 2) (h0.trans (map_zero _).symm)))
      (fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm)))
  have hG_ex : ∃ a : InitialData 4 K, (∀ w ∈ S₀, a w = 0) ∧ eval a G ≠ 0 := by
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
    refine ⟨fun w ↦ if w ∈ S₀ then 0 else a₀ w, fun w hw ↦ if_pos hw, ?_⟩
    have heq : eval (fun w ↦ if w ∈ S₀ then 0 else a₀ w) G = eval a₀ G :=
      eval_eq_of_eq_on_vars fun w hw ↦ by
        rw [if_neg]; intro hm
        dsimp only [G] at hw; rw [lowerA4_eq_rename_topASub hMA, lowerA4_eq_rename_topASub hMA] at hw
        exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hw)).elim (hA2_ne w hm) (hA3_ne w hm)
    rwa [heq]
  apply hFne
  refine eq_zero_of_eval_upperProf_zero_V12 d hr hFdeg hF_w12 hF_y0 hF_y3 hS₀ hG_ex fun a ha haG ↦ ?_
  dsimp only [G] at haG
  rw [map_mul, lowerA4_eq_rename_topASub hMA, lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename] at haG
  have h1 := hall a ha
  rw [eval_numU01 d hr hFdeg hF_y0 hF_y3 a (left_ne_zero_of_mul haG) (right_ne_zero_of_mul haG)] at h1
  exact (mul_eq_zero.mp h1).resolve_left haG

/-- Cleared numerator of `eval (upperProf Q a 2) F` for `F ∈ K[S₈]` (`S₈ = {b, w₀, w₃, w₀₃, w₁, w₀₁, w₁₃, y₂}`):
equals `A(L_3') * eval (upperProf Q a 2) F` whenever `A(L_3') ≠ 0`. -/
def numU2_S8 {Q : MvPolynomial (Vertex 4) K} (F : MvPolynomial NonTop4 K) :
    MvPolynomial (InitialVertex 4) K :=
  lowerA4 (polyFn Q) 3 * rename (upperInitMap 2) (evalZeroVar (w3Sub 2) F) -
    lowerB4 (polyFn Q) 3 * rename (upperInitMap 2) (pderiv (w3Sub 2) F)

theorem eval_numU2_S8 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {F : MvPolynomial NonTop4 K}
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1)
    (hF_le2_or_y2 : ∀ u ∈ F.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2)
    (a : InitialData 4 K) (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0) :
    eval a (numU2_S8 (Q := Q) F) =
      eval (a ∘ lowerInitSub 3) (topASub Q) * eval (upperProf Q a 2) F := by
  have hMA := d.hyp.cand.multiAffine
  have hF0_le2 : ∀ u ∈ (evalZeroVar (w3Sub 2) F).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
    (hF_le2_or_y2 u (vars_evalZeroVar_subset _ _ hu)).resolve_right
      fun he ↦ notMem_vars_evalZeroVar (w3Sub 2) F (he ▸ hu)
  have hF1_le2 : ∀ u ∈ (pderiv (w3Sub 2) F).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
    (hF_le2_or_y2 u (vars_pderiv_sub _ _ hu)).resolve_right
      fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one (hFdeg (w3Sub 2)) (he ▸ hu)
  have hF_dec := eq_X_mul_pderiv_add_evalZeroVar (hFdeg (w3Sub 2))
  have hy2 : upperProf Q a 2 (w3Sub 2) = lowerZ Q id a 3 := by
    rw [show w3Sub 2 = upSlot 2 3 by decide]; exact upperProf_upSlot Q a (by decide)
  conv_rhs => rw [hF_dec]
  simp only [numU2_S8, map_add, map_sub, map_mul, eval_X, hy2,
    lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
    eval_rename_upperInitMap Q a 2 hF0_le2, eval_rename_upperInitMap Q a 2 hF1_le2,
    eval_rename, lowerZ_id_eq hMA]
  field_simp [hA3]; ring

/-- **Zariski-Density Sweeper on `S₈` in `U₂'` (arbitrary degree):**
If `F : MvPolynomial NonTop4 K` satisfies `∀ u ∈ F.vars, weight u ≤ 2 ∨ u = w3Sub 2`,
and `eval (upperProf Q a 2) F = 0` for all `a` outside a nonzero polynomial guard `G`, then `F = 0`! -/
theorem eq_zero_of_eval_upperProf_zero_S8_U2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {F : MvPolynomial NonTop4 K}
    (hF_le2_or_y2 : ∀ u ∈ F.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2)
    {G : MvPolynomial (InitialVertex 4) K} (hG_ne : G ≠ 0)
    (hvan : ∀ a : InitialData 4 K, eval a G ≠ 0 → eval (upperProf Q a 2) F = 0) :
    F = 0 := by
  classical
  have hMA := d.hyp.cand.multiAffine
  let e23 := edgeY5 2 3 (by decide)
  have hW_ne : rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2)) ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero_of_topB0 d.hyp (upSlot 3 2)
      (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
  have hA3_ne : lowerA4 (polyFn Q) 3 ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1
      (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
  have hG' : G * lowerA4 (polyFn Q) 3 * rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hG_ne hA3_ne) hW_ne
  have hz_zero (z : K) : evalOneVar (w3Sub 2) z F = 0 := by
    have hFz_le2 : ∀ u ∈ (evalOneVar (w3Sub 2) z F).vars, Cube.weight u.1 ≤ 2 := by
      intro u hu
      have hnot2 : w3Sub 2 ∉ (evalOneVar (w3Sub 2) z F).vars := by
        unfold evalOneVar
        generalize F = R
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add]; exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hp hq
        | mul_X p w ih =>
          rw [map_mul, aeval_X]
          refine fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim ih fun hw ↦ ?_
          by_cases h2 : w = w3Sub 2
          · subst h2; simp at hw
          · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton] at hw; exact h2 hw.symm
      have hsub : (evalOneVar (w3Sub 2) z F).vars ⊆ F.vars := by
        intro w hw; by_contra hnw
        unfold evalOneVar at hw
        have hind : ∀ P : MvPolynomial NonTop4 K, (∀ x ∈ P.vars, x ≠ w) →
            w ∉ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) (w3Sub 2) (C z)) P).vars := by
          intro P hP
          rw [P.as_sum, map_sum]
          intro hmem
          obtain ⟨d, hd, hwd⟩ := (mem_vars_iff_mem_support w).mp hmem
          have hne : (∑ m ∈ P.support, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) (w3Sub 2) (C z))
              (monomial m (P.coeff m))).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
          rw [coeff_sum] at hne
          obtain ⟨m, hmP, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have hwm' : w ∈ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) (w3Sub 2) (C z))
              (monomial m (P.coeff m))).vars :=
            (mem_vars_iff_mem_support w).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hterm, hwd⟩
          rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod] at hwm'
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hwm') with hC | hpr
          · simp only [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at hC
            exact Finset.notMem_empty w hC
          · have hpr_sub : ∀ s : Finset NonTop4, (∀ x ∈ s, x ≠ w) →
                w ∉ (∏ x ∈ s, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) (w3Sub 2) (C z))
                  ((X x : MvPolynomial NonTop4 K) ^ m x)).vars := by
              intro s hs; induction s using Finset.induction_on with
              | empty => simp
              | @insert a s' has ihs =>
                rw [Finset.prod_insert has]
                intro hm'; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm') with ha' | hs'
                · rw [map_pow, aeval_X] at ha'
                  have hpow_sub : ∀ n : ℕ, ∀ p : MvPolynomial NonTop4 K, w ∉ p.vars → w ∉ (p ^ n).vars := by
                    intro n p hp; induction n with
                    | zero => simp
                    | succ k ihk => rw [pow_succ]; exact fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim ihk hp
                  apply hpow_sub (m a) _ _ ha'
                  by_cases h2 : a = w3Sub 2
                  · subst h2; simp
                  · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton]
                    exact (hs a (Finset.mem_insert_self a s')).symm
                · exact ihs (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)) hs'
            exact hpr_sub m.support (fun x hx ↦ hP x ((mem_vars_iff_mem_support x).mpr ⟨m, hmP, hx⟩)) hpr
        exact hind _ (fun x hx he ↦ hnw (he ▸ hx)) hw
      exact (hF_le2_or_y2 u (hsub hu)).resolve_right fun he ↦ hnot2 (he ▸ hu)
    have hren0 : rename (upperInitMap 2) (evalOneVar (w3Sub 2) z F) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG' fun a haG ↦ ?_
      -- Build univariate polynomial `pF(z) = eval (update (a ∘ upperInitMap 2) (w3Sub 2) z) F`!
      let pF : Polynomial K := polyInVar (w3Sub 2) (a ∘ upperInitMap 2) F
      have hpF_ev (w : K) : pF.eval w = eval (update (a ∘ upperInitMap 2) (w3Sub 2) w) F :=
        eval_polyInVar (w3Sub 2) (a ∘ upperInitMap 2) F w
      have hpF_zero : pF = 0 := by
        by_contra hpF_ne
        let pG : Polynomial K := polyInVar e23 a (G * lowerA4 (polyFn Q) 3)
        have hpG_ev (t : K) : pG.eval t = eval (update a e23 t) (G * lowerA4 (polyFn Q) 3) :=
          eval_polyInVar e23 a (G * lowerA4 (polyFn Q) 3) t
        have hpG_ne : pG ≠ 0 := fun h0 ↦ by
          have := congrArg (Polynomial.eval (a e23)) h0
          rw [hpG_ev, update_eq_self, Polynomial.eval_zero] at this
          exact left_ne_zero_of_mul (by rwa [map_mul] at haG) this
        set a₀ := eval (a ∘ lowerInitSub 3) (evalZeroVar (upSlot 3 2) (topASub Q))
        set a₁ := eval (a ∘ lowerInitSub 3) (pderiv (upSlot 3 2) (topASub Q))
        set b₀ := eval (a ∘ lowerInitSub 3) (evalZeroVar (upSlot 3 2) (topBSub Q))
        set b₁ := eval (a ∘ lowerInitSub 3) (pderiv (upSlot 3 2) (topBSub Q))
        have hW_ev : a₁ * b₀ - a₀ * b₁ ≠ 0 := by
          have hW0 := right_ne_zero_of_mul (by rwa [map_mul] at haG)
          rw [eval_rename] at hW0
          have hw_eq : wronskianSub Q (upSlot 3 2) =
              pderiv (upSlot 3 2) (topASub Q) * evalZeroVar (upSlot 3 2) (topBSub Q) -
              evalZeroVar (upSlot 3 2) (topASub Q) * pderiv (upSlot 3 2) (topBSub Q) := by
            rw [wronskianSub]
            set pa := pderiv (upSlot 3 2) (topASub Q); set ea := evalZeroVar (upSlot 3 2) (topASub Q)
            set pb := pderiv (upSlot 3 2) (topBSub Q); set eb := evalZeroVar (upSlot 3 2) (topBSub Q)
            change pa * topBSub Q - topASub Q * pb = pa * eb - ea * pb
            rw [eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (upSlot 3 2)),
              eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (upSlot 3 2))]
            ring
          rw [hw_eq, map_sub, map_mul, map_mul] at hW0; exact hW0
        let qz (w : K) : Polynomial K := Polynomial.C (b₀ + w * a₀) + Polynomial.X * Polynomial.C (b₁ + w * a₁)
        have hqz_ne (w : K) : qz w ≠ 0 := fun h0 ↦ by
          have hc0 : b₀ + w * a₀ = 0 := by
            have := congrArg (Polynomial.eval 0) h0; simpa [qz] using this
          have hc1 : b₁ + w * a₁ = 0 := by
            have := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0; simpa [qz] using this
          exact hW_ev (by linear_combination a₁ * hc0 - a₀ * hc1)
        let bad : Finset K := pG.roots.toFinset ∪ pF.roots.toFinset.biUnion fun w ↦ (qz w).roots.toFinset
        obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset bad
        have htG : eval (update a e23 t) (G * lowerA4 (polyFn Q) 3) ≠ 0 := by
          rw [← hpG_ev]; intro h0
          exact ht_not (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpG_ne).mpr h0)))
        rw [map_mul] at htG
        have hA3_t : eval (update a e23 t ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by
          have := right_ne_zero_of_mul htG
          rwa [lowerA4_eq_rename_topASub hMA, eval_rename] at this
        have hlin (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (upSlot 3 2) ≤ 1) :
            eval (update a e23 t ∘ lowerInitSub 3) R =
              eval (a ∘ lowerInitSub 3) (evalZeroVar (upSlot 3 2) R) +
                t * eval (a ∘ lowerInitSub 3) (pderiv (upSlot 3 2) R) := by
          have hc : update a e23 t ∘ lowerInitSub 3 = update (a ∘ lowerInitSub 3) (upSlot 3 2) t := by
            funext u; dsimp only [Function.comp_apply]
            by_cases hu : u = upSlot 3 2
            · subst hu; rw [show lowerInitSub 3 (upSlot 3 2) = e23 by decide, update_self, update_self]
            · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 3 (he.trans (by decide)))), update_of_ne hu]; rfl
          rw [hc]; exact eval_update_linear hR _ t
        set w0 := lowerZ Q id (update a e23 t) 3
        have hw0_root : pF.eval w0 = 0 := by
          rw [hpF_ev]
          have hcongr : eval (update (a ∘ upperInitMap 2) (w3Sub 2) w0) F =
              eval (upperProf Q (update a e23 t) 2) F := by
            refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
            by_cases h2 : u = w3Sub 2
            · subst h2
              rw [update_self, show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide)]
            · have hw : Cube.weight u.1 ≤ 2 := (hF_le2_or_y2 u hu).resolve_right h2
              have hlt := upperInitMap_weight_lt4 2 u hw
              rw [update_of_ne h2, Function.comp_apply, upperProf_of_lt _ _ _ _ hlt]
              have hu2 : (⟨Fin.insertNth 2 true u.1, hlt⟩ : InitialVertex 4) = upperInitMap 2 u := by
                simp [upperInitMap, hlt]
              rw [hu2, update_of_ne]
              intro heq
              have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 2 x).1 2 = true by decide) u hw
              have h0 : e23.1 2 = false := by decide
              rw [heq, h0] at h1; exact Bool.false_ne_true h1
          rw [hcongr]
          exact hvan (update a e23 t) (left_ne_zero_of_mul htG)
        have hw0_mem : w0 ∈ pF.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpF_ne).mpr hw0_root)
        have hqz_t : (qz w0).eval t = 0 := by
          have hzw : w0 * eval (update a e23 t ∘ lowerInitSub 3) (topASub Q) +
              eval (update a e23 t ∘ lowerInitSub 3) (topBSub Q) = 0 := by
            dsimp only [w0]; rw [lowerZ_id_eq hMA, div_mul_cancel₀ _ hA3_t]; ring
          rw [hlin _ (degreeOf_topASub_le_one hMA _), hlin _ (degreeOf_topBSub_le_one hMA _)] at hzw
          simp only [qz, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination hzw
        have ht_mem : t ∈ (qz w0).roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hqz_ne w0)).mpr hqz_t)
        exact ht_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w0, hw0_mem, ht_mem⟩))
      have := congrArg (Polynomial.eval z) hpF_zero
      rw [Polynomial.eval_zero, hpF_ev] at this
      rw [eval_rename, eval_evalOneVar]; exact this
    let S := {u : NonTop4 // u ∈ (evalOneVar (w3Sub 2) z F).vars}
    obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
      (p := evalOneVar (w3Sub 2) z F) (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjS : Injective (upperInitMap 2 ∘ Subtype.val : S → InitialVertex 4) := fun a b hab ↦
      Subtype.ext (upperInitMap_inj_on_le2 2 a.1 b.1 (hFz_le2 a.1 a.2) (hFz_le2 b.1 b.2) hab)
    rw [← hR', rename_rename] at hren0
    rw [← hR', rename_injective _ hinjS (hren0.trans (map_zero _).symm), map_zero]
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun x _ ↦ ?_
  have h1 := congrArg (MvPolynomial.eval x) (hz_zero (x (w3Sub 2)))
  rwa [map_zero, eval_evalOneVar, update_eq_self] at h1

/-- 16-coefficient extraction for a multiaffine polynomial `F` in 4 distinct variables `(v₀, v₁, v₂, v₃)`. -/
def expand4_coeff {σ : Type*} [DecidableEq σ] (v₀ v₁ v₂ v₃ : σ)
    (b₀ b₁ b₂ b₃ : Bool) (F : MvPolynomial σ K) : MvPolynomial σ K :=
  let op (v : σ) (b : Bool) (P : MvPolynomial σ K) : MvPolynomial σ K :=
    if b then pderiv v P else evalZeroVar v P
  op v₃ b₃ (op v₂ b₂ (op v₁ b₁ (op v₀ b₀ F)))

theorem expand4_coeff_vars_sub {σ : Type*} [DecidableEq σ] (v₀ v₁ v₂ v₃ : σ)
    (b₀ b₁ b₂ b₃ : Bool) (F : MvPolynomial σ K) :
    (expand4_coeff v₀ v₁ v₂ v₃ b₀ b₁ b₂ b₃ F).vars ⊆ F.vars := by
  have hop (v : σ) (b : Bool) (P : MvPolynomial σ K) :
      (if b then pderiv v P else evalZeroVar v P).vars ⊆ P.vars := by
    cases b <;> [exact vars_evalZeroVar_subset v P; exact vars_pderiv_sub v P]
  exact (((hop v₃ b₃ _).trans (hop v₂ b₂ _)).trans (hop v₁ b₁ _)).trans (hop v₀ b₀ F)

theorem expand4_coeff_deg {σ : Type*} [DecidableEq σ] (v₀ v₁ v₂ v₃ : σ)
    (b₀ b₁ b₂ b₃ : Bool) {F : MvPolynomial σ K} (hF : ∀ u : σ, F.degreeOf u ≤ 1) (u : σ) :
    (expand4_coeff v₀ v₁ v₂ v₃ b₀ b₁ b₂ b₃ F).degreeOf u ≤ 1 := by
  have hop (v : σ) (b : Bool) (P : MvPolynomial σ K) :
      (if b then pderiv v P else evalZeroVar v P).degreeOf u ≤ P.degreeOf u := by
    cases b <;> [exact degreeOf_evalZeroVar_le v u P; exact degreeOf_pderiv_le v u P]
  exact ((((hop v₃ b₃ _).trans (hop v₂ b₂ _)).trans (hop v₁ b₁ _)).trans (hop v₀ b₀ F)).trans (hF u)

theorem expand4_coeff_notMem {σ : Type*} [DecidableEq σ] {v₀ v₁ v₂ v₃ : σ}
    (b₀ b₁ b₂ b₃ : Bool) {F : MvPolynomial σ K} (hF : ∀ u : σ, F.degreeOf u ≤ 1) :
    v₀ ∉ (expand4_coeff v₀ v₁ v₂ v₃ b₀ b₁ b₂ b₃ F).vars ∧
    v₁ ∉ (expand4_coeff v₀ v₁ v₂ v₃ b₀ b₁ b₂ b₃ F).vars ∧
    v₂ ∉ (expand4_coeff v₀ v₁ v₂ v₃ b₀ b₁ b₂ b₃ F).vars ∧
    v₃ ∉ (expand4_coeff v₀ v₁ v₂ v₃ b₀ b₁ b₂ b₃ F).vars := by
  have hop_sub (v : σ) (b : Bool) (P : MvPolynomial σ K) :
      (if b then pderiv v P else evalZeroVar v P).vars ⊆ P.vars := by
    cases b <;> [exact vars_evalZeroVar_subset v P; exact vars_pderiv_sub v P]
  have hop_not (v : σ) (b : Bool) (P : MvPolynomial σ K) (hP : P.degreeOf v ≤ 1) :
      v ∉ (if b then pderiv v P else evalZeroVar v P).vars := by
    cases b
    · exact notMem_vars_evalZeroVar v P
    · exact notMem_vars_pderiv_of_degreeOf_le_one hP
  have hop_deg (v u : σ) (b : Bool) (P : MvPolynomial σ K) :
      (if b then pderiv v P else evalZeroVar v P).degreeOf u ≤ P.degreeOf u := by
    cases b <;> [exact degreeOf_evalZeroVar_le v u P; exact degreeOf_pderiv_le v u P]
  refine ⟨fun hm ↦ hop_not v₀ b₀ F (hF v₀) (hop_sub v₁ b₁ _ (hop_sub v₂ b₂ _ (hop_sub v₃ b₃ _ hm))),
    fun hm ↦ hop_not v₁ b₁ _ ((hop_deg v₀ v₁ b₀ F).trans (hF v₁)) (hop_sub v₂ b₂ _ (hop_sub v₃ b₃ _ hm)),
    fun hm ↦ hop_not v₂ b₂ _ (((hop_deg v₁ v₂ b₁ _).trans (hop_deg v₀ v₂ b₀ F)).trans (hF v₂)) (hop_sub v₃ b₃ _ hm),
    hop_not v₃ b₃ _ ((((hop_deg v₂ v₃ b₂ _).trans (hop_deg v₁ v₃ b₁ _)).trans (hop_deg v₀ v₃ b₀ F)).trans (hF v₃))⟩

theorem expand4_coeff_s8_vars {R : MvPolynomial NonTop4 K}
    (hRdeg : ∀ u, R.degreeOf u ≤ 1)
    (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars)
    (b0 b1 b2 b3 : Bool) :
    ∀ u ∈ (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 R).vars,
      Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := by
  intro u hu
  have hsub := expand4_coeff_vars_sub (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 R hu
  have hnm := expand4_coeff_notMem (v₀ := w2Sub 2 3 (by decide)) (v₁ := w2Sub 0 2 (by decide))
    (v₂ := w1Sub 2) (v₃ := w3Sub 1) b0 b1 b2 b3 hRdeg
  have hcl := s8_class_nonTop4 u
    (fun he ↦ by subst he; exact hR12 hsub)
    (fun he ↦ by subst he; exact hR0 hsub)
    (fun he ↦ by subst he; exact hR3 hsub)
    (fun he ↦ by subst he; exact hnm.1 hu)
    (fun he ↦ by subst he; exact hnm.2.1 hu)
    (fun he ↦ by subst he; exact hnm.2.2.1 hu)
    (fun he ↦ by subst he; exact hnm.2.2.2 hu)
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl (by decide) | exact Or.inr rfl

theorem expand4_eq [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ] (v₀ v₁ v₂ v₃ : σ)
    {F : MvPolynomial σ K} (hF : ∀ u : σ, F.degreeOf u ≤ 1) :
    F = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      (if b₀ then X v₀ else 1) * (if b₁ then X v₁ else 1) *
      (if b₂ then X v₂ else 1) * (if b₃ then X v₃ else 1) *
      expand4_coeff v₀ v₁ v₂ v₃ b₀ b₁ b₂ b₃ F := by
  have hd (v u : σ) (b : Bool) (P : MvPolynomial σ K) :
      (if b then pderiv v P else evalZeroVar v P).degreeOf u ≤ P.degreeOf u := by
    cases b <;> [exact degreeOf_evalZeroVar_le v u P; exact degreeOf_pderiv_le v u P]
  have hstep (v : σ) (P : MvPolynomial σ K) (hP : P.degreeOf v ≤ 1) :
      P = ∑ b : Bool, (if b then X v else 1) * (if b then pderiv v P else evalZeroVar v P) := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul]
    exact eq_X_mul_pderiv_add_evalZeroVar hP
  have h0 := hstep v₀ F (hF v₀)
  conv_lhs => rw [h0]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  let F1 := if b₀ then pderiv v₀ F else evalZeroVar v₀ F
  have h1 := hstep v₁ F1 ((hd v₀ v₁ b₀ F).trans (hF v₁))
  conv_lhs => rw [show (if b₀ then pderiv v₀ F else evalZeroVar v₀ F) = F1 from rfl, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  let F2 := if b₁ then pderiv v₁ F1 else evalZeroVar v₁ F1
  have h2 := hstep v₂ F2 ((hd v₁ v₂ b₁ F1).trans ((hd v₀ v₂ b₀ F).trans (hF v₂)))
  conv_lhs => rw [show (if b₁ then pderiv v₁ F1 else evalZeroVar v₁ F1) = F2 from rfl, h2, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  let F3 := if b₂ then pderiv v₂ F2 else evalZeroVar v₂ F2
  have h3 := hstep v₃ F3 ((hd v₂ v₃ b₂ F2).trans ((hd v₁ v₃ b₁ F1).trans ((hd v₀ v₃ b₀ F).trans (hF v₃))))
  conv_lhs => rw [show (if b₂ then pderiv v₂ F2 else evalZeroVar v₂ F2) = F3 from rfl, h3, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₃ _ ↦ ?_
  dsimp only [expand4_coeff, F3, F2, F1]; ring

/-- Nonzero coefficient selector in a variable `v` for a polynomial `P` of degree `≤ 1` in `v`:
picks `evalZeroVar v P` if nonzero, otherwise `pderiv v P`. -/
noncomputable def nzVar {σ : Type*} [DecidableEq σ] (v : σ) (P : MvPolynomial σ K) :
    MvPolynomial σ K := by
  classical exact if evalZeroVar v P ≠ 0 then evalZeroVar v P else pderiv v P

theorem nzVar_eq_or {σ : Type*} [DecidableEq σ] (v : σ) (P : MvPolynomial σ K) :
    nzVar v P = evalZeroVar v P ∨ nzVar v P = pderiv v P := by
  classical unfold nzVar; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

theorem nzVar_ne_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v : σ} {P : MvPolynomial σ K} (hP : P ≠ 0) (hdeg : P.degreeOf v ≤ 1) :
    nzVar v P ≠ 0 := by
  classical
  unfold nzVar
  split_ifs with h0
  · exact h0
  · intro h1; apply hP
    rw [eq_X_mul_pderiv_add_evalZeroVar hdeg, h1, not_not.mp h0, mul_zero, add_zero]

theorem nzVar_notMem_vars [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v : σ} {P : MvPolynomial σ K} (hdeg : P.degreeOf v ≤ 1) :
    v ∉ (nzVar v P).vars := by
  classical
  unfold nzVar
  split_ifs
  · exact notMem_vars_evalZeroVar v P
  · exact notMem_vars_pderiv_of_degreeOf_le_one hdeg

theorem nzVar_vars_subset {σ : Type*} [DecidableEq σ] (v : σ) (P : MvPolynomial σ K) :
    (nzVar v P).vars ⊆ P.vars := by
  classical
  unfold nzVar
  split_ifs
  · exact vars_evalZeroVar_subset v P
  · exact vars_pderiv_sub v P

theorem nzVar_linear_poly_ne_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v : σ} {P : MvPolynomial σ K} (hdeg : P.degreeOf v ≤ 1) {a : σ → K}
    (ha : MvPolynomial.eval a (nzVar v P) ≠ 0) :
    Polynomial.C (MvPolynomial.eval a (evalZeroVar v P)) + Polynomial.X * Polynomial.C (MvPolynomial.eval a (pderiv v P)) ≠ 0 := by
  classical
  intro h0
  have hc0 : MvPolynomial.eval a (evalZeroVar v P) = 0 := by
    have := congrArg (Polynomial.eval 0) h0; simpa using this
  have hc1 : MvPolynomial.eval a (pderiv v P) = 0 := by
    have := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0; simpa using this
  unfold nzVar at ha
  split_ifs at ha
  · exact ha hc0
  · exact ha hc1

/-! ## Section 1. Elimination of Case 4A (`w₁₂ ∣ A`, `w₁₂ ∤ Bhat`) -/

/-- Step 4A.1: Under Case 4A (`topASub Q = X w12Sub * A'`), `α₀₀ := A'|_{y₀=y₃=0} ≠ 0`
(via the `ε¹` vs `O(ε²)` contradiction in `(4.1)` at `a04V = ε → 0`). -/
private theorem case4A_alpha00_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) (hA12 : evalZeroVar w12Sub (topASub Q) = 0)
    (hB12 : evalZeroVar w12Sub d.Bhat ≠ 0) :
    evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (pderiv w12Sub (topASub Q))) ≠ 0 := by
  intro hα00
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  set A' := pderiv w12Sub (topASub Q)
  have hA_eq : topASub Q = X w12Sub * A' := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub)
    rwa [hA12, add_zero] at h1
  have hA'_deg : ∀ u : NonTop4, A'.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (hA_deg u)
  set α10 := pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) A')
  set α01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) A')
  set α11 := pderiv (w3Sub 0) (pderiv (w3Sub 3) A')
  have hA'_dec : A' = X (w3Sub 0) * α10 + X (w3Sub 3) * α01 + X (w3Sub 0) * X (w3Sub 3) * α11 := by
    have h3 := eq_X_mul_pderiv_add_evalZeroVar (hA'_deg (w3Sub 3))
    have h0p := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 0) A').trans (hA'_deg _))
    have h0e := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 0) A').trans (hA'_deg _))
    rw [hα00, add_zero] at h0e
    dsimp only [α10, α01, α11]
    conv_lhs => rw [h3, h0p, h0e]
    ring
  have hα10_ne : α10 ≠ 0 := fun h0 ↦ d.hA_y3_ne (by
    rw [hA_eq, hA'_dec, h0, mul_zero, zero_add]
    simp [evalZeroVar_mul, evalZeroVar_add, evalZeroVar_X_self])
  have hα01_ne : α01 ≠ 0 := fun h0 ↦ d.hA_y0_ne (by
    rw [hA_eq, hA'_dec, h0, mul_zero, add_zero]
    simp [evalZeroVar_mul, evalZeroVar_add, evalZeroVar_X_self])
  have hα10_not : w12Sub ∉ α10.vars ∧ w3Sub 0 ∉ α10.vars ∧ w3Sub 3 ∉ α10.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA'_deg _)),
      fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) A' (vars_pderiv_sub _ _ hm)⟩
  have hα01_not : w12Sub ∉ α01.vars ∧ w3Sub 0 ∉ α01.vars ∧ w3Sub 3 ∉ α01.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)),
      notMem_vars_evalZeroVar _ _,
      fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA'_deg (w3Sub 3)) (vars_evalZeroVar_subset _ _ hm)⟩
  have hα11_not : w12Sub ∉ α11.vars ∧ w3Sub 0 ∉ α11.vars ∧ w3Sub 3 ∉ α11.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hm)),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA'_deg _)),
      fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA'_deg (w3Sub 3)) (vars_pderiv_sub _ _ hm)⟩
  have hα10_deg : ∀ u : NonTop4, α10.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_pderiv_le _ u _).trans ((degreeOf_evalZeroVar_le _ u _).trans (hA'_deg u))
  have hB0_not : w12Sub ∉ (evalZeroVar w12Sub d.Bhat).vars ∧ w3Sub 0 ∉ (evalZeroVar w12Sub d.Bhat).vars ∧
      w3Sub 3 ∉ (evalZeroVar w12Sub d.Bhat).vars :=
    ⟨notMem_vars_evalZeroVar w12Sub _, fun hm ↦ d.hnot0 (vars_evalZeroVar_subset _ _ hm),
      fun hm ↦ d.hnot3 (vars_evalZeroVar_subset _ _ hm)⟩
  have hB0_deg : ∀ u : NonTop4, (evalZeroVar w12Sub d.Bhat).degreeOf u ≤ 1 := fun u ↦
    (degreeOf_evalZeroVar_le w12Sub u _).trans (d.hBhat_deg u)
  -- Pick a single witness `a : InitialData 4 K` with `a a04V = 0` where all 11 guard polynomials are nonzero!
  have hnot_a04_Lm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (R : MvPolynomial NonTop4 K) :
      a04V ∉ (rename (lowerInitSub m) R).vars := fun hm' ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) R hm')
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2 : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
    rw [h1, h2] at this; exact Bool.false_ne_true this
  have hnot_a04_L0 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) :
      a04V ∉ (rename (lowerInitSub 0) R).vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) R hm)
    exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
  have hnot_a04_L4 (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) :
      a04V ∉ (rename (lowerInitSub 4) R).vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R hm)
    exact hR ((lowerInitSub_injective 4 (heq.trans (by decide : a04V = lowerInitSub 4 (w3Sub 0)))) ▸ hu)
  have hnz_on0 (P : MvPolynomial (InitialVertex 4) K) (hP : P ≠ 0) (hnot : a04V ∉ P.vars) :
      evalZeroVar a04V P ≠ 0 := by rw [evalZeroVar_eq_self_of_notMem_vars hnot]; exact hP
  have hnz_num (r : Fin 5) (hr : r = 0 ∨ r = 1) (F : MvPolynomial NonTop4 K) (hFne : F ≠ 0)
      (hFdeg : ∀ u, F.degreeOf u ≤ 1) (hFw : w12Sub ∉ F.vars) (hFy0 : w3Sub 0 ∉ F.vars) (hFy3 : w3Sub 3 ∉ F.vars) :
      evalZeroVar a04V (numU01 (Q := Q) r F) ≠ 0 := by
    obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 d hr hFne hFdeg hFw hFy0 hFy3 (S₀ := {a04V})
      (fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw))
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have hupd : update a₀ a04V 0 = a₀ := by rw [← ha₀ a04V (Finset.mem_singleton_self _), update_eq_self]
    rw [map_zero, eval_evalZeroVar, hupd] at this
    exact hne this
  let w12L4 := lowerInitSub 4 w12Sub
  let G : MvPolynomial (InitialVertex 4) K :=
    evalZeroVar a04V (X u5V * X w12L4 * X a01V * X a14V * X a34V *
      rename (lowerInitSub 0) α10 * rename (lowerInitSub 4) α01 *
      rename (lowerInitSub 1) (topASub Q) * rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
      rename (lowerInitSub 0) d.Bhat * rename (lowerInitSub 1) d.Bhat * rename (lowerInitSub 4) d.Bhat *
      numU01 (Q := Q) 0 α10 * numU01 (Q := Q) 1 (evalZeroVar w12Sub d.Bhat))
  have hG_ne : G ≠ 0 := by
    dsimp only [G]; simp only [evalZeroVar_mul]
    have hX (w : InitialVertex 4) (hw : w ≠ a04V) : evalZeroVar a04V (X w : MvPolynomial (InitialVertex 4) K) ≠ 0 :=
      hnz_on0 _ (X_ne_zero w) (by simp [MvPolynomial.vars_X, hw.symm])
    have hren (m : Fin 5) (R : MvPolynomial NonTop4 K) (hR : R ≠ 0) : rename (lowerInitSub m) R ≠ 0 :=
      fun h0 ↦ hR (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
    have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 d.hyp).1
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hX u5V (by decide)) (hX w12L4 (by decide))) (hX a01V (by decide))) (hX a14V (by decide)))
      (hX a34V (by decide)))
      (hnz_on0 _ (hren 0 α10 hα10_ne) (hnot_a04_L0 _ hα10_not.2.2)))
      (hnz_on0 _ (hren 4 α01 hα01_ne) (hnot_a04_L4 _ hα01_not.2.1)))
      (hnz_on0 _ (hren 1 _ hA_ne) (hnot_a04_Lm 1 (Or.inl rfl) _)))
      (hnz_on0 _ (hren 2 _ hA_ne) (hnot_a04_Lm 2 (Or.inr (Or.inl rfl)) _)))
      (hnz_on0 _ (hren 3 _ hA_ne) (hnot_a04_Lm 3 (Or.inr (Or.inr rfl)) _)))
      (hnz_on0 _ (hren 0 _ d.hBhat_ne) (hnot_a04_L0 _ d.hnot3)))
      (hnz_on0 _ (hren 1 _ d.hBhat_ne) (hnot_a04_Lm 1 (Or.inl rfl) _)))
      (hnz_on0 _ (hren 4 _ d.hBhat_ne) (hnot_a04_L4 _ d.hnot0)))
      (hnz_num 0 (Or.inl rfl) α10 hα10_ne hα10_deg hα10_not.1 hα10_not.2.1 hα10_not.2.2))
      (hnz_num 1 (Or.inr rfl) (evalZeroVar w12Sub d.Bhat) hB12 hB0_deg hB0_not.1 hB0_not.2.1 hB0_not.2.2)
  obtain ⟨a₀, ha₀G⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
  let a : InitialData 4 K := update a₀ a04V 0
  have ha04 : a a04V = 0 := update_self a04V 0 a₀
  have haG : eval a (X u5V * X w12L4 * X a01V * X a14V * X a34V *
      rename (lowerInitSub 0) α10 * rename (lowerInitSub 4) α01 *
      rename (lowerInitSub 1) (topASub Q) * rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
      rename (lowerInitSub 0) d.Bhat * rename (lowerInitSub 1) d.Bhat * rename (lowerInitSub 4) d.Bhat *
      numU01 (Q := Q) 0 α10 * numU01 (Q := Q) 1 (evalZeroVar w12Sub d.Bhat)) ≠ 0 := by
    dsimp only [G] at ha₀G; rwa [eval_evalZeroVar] at ha₀G
  simp only [map_mul, eval_X, eval_rename] at haG
  have hBp1_num := right_ne_zero_of_mul haG; have h14 := left_ne_zero_of_mul haG
  have hα10_U0_num := right_ne_zero_of_mul h14; have h13 := left_ne_zero_of_mul h14
  have hBL4 := right_ne_zero_of_mul h13; have h12 := left_ne_zero_of_mul h13
  have hBL1 := right_ne_zero_of_mul h12; have h11 := left_ne_zero_of_mul h12
  have hBL0 := right_ne_zero_of_mul h11; have h10 := left_ne_zero_of_mul h11
  have hA3 := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
  have hA2 := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
  have hA1 := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
  have hα01_L4 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
  have hα10_L0 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
  have ha34 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
  have ha14 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
  have ha01 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
  have hw12L4 := right_ne_zero_of_mul h2
  have hu5 := left_ne_zero_of_mul h2
  -- Define `aε ε := update a a04V ε` and build the cleared polynomial equation in `ε`:
  let aε (ε : K) : InitialData 4 K := update a a04V ε
  have haε_Lm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) :
      aε ε ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
    dsimp only [Function.comp_apply, aε]
    rw [update_of_ne]; intro heq
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2' : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
    rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hzm_indep (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) :
      lowerZ Q id (aε ε) m = lowerZ Q id a m := by
    rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm m hm ε]
  have hA0_eq (ε : K) : eval (aε ε ∘ lowerInitSub 0) (topASub Q) =
      a u5V * (a a01V * eval (a ∘ lowerInitSub 0) α10 +
        ε * (eval (a ∘ lowerInitSub 0) α01 + a a01V * eval (a ∘ lowerInitSub 0) α11)) := by
    have hevR (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) :
        eval (aε ε ∘ lowerInitSub 0) R = eval (a ∘ lowerInitSub 0) R := by
      rw [← eval_rename, ← eval_rename]; exact eval_update_of_notMem (hnot_a04_L0 R hR) _ _
    rw [hA_eq, hA'_dec, map_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      eval_X, eval_X, eval_X, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      show lowerInitSub 0 w12Sub = u5V by decide, show lowerInitSub 0 (w3Sub 0) = a01V by decide,
      show lowerInitSub 0 (w3Sub 3) = a04V by decide]
    dsimp only [aε]
    rw [update_of_ne (by decide : u5V ≠ a04V), update_of_ne (by decide : a01V ≠ a04V), update_self,
      hevR α10 hα10_not.2.2, hevR α01 hα01_not.2.2, hevR α11 hα11_not.2.2]
    ring
  have hA4_eq (ε : K) : eval (aε ε ∘ lowerInitSub 4) (topASub Q) =
      a w12L4 * (a a34V * eval (a ∘ lowerInitSub 4) α01 +
        ε * (eval (a ∘ lowerInitSub 4) α10 + a a34V * eval (a ∘ lowerInitSub 4) α11)) := by
    have hevR (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) :
        eval (aε ε ∘ lowerInitSub 4) R = eval (a ∘ lowerInitSub 4) R := by
      rw [← eval_rename, ← eval_rename]; exact eval_update_of_notMem (hnot_a04_L4 R hR) _ _
    rw [hA_eq, hA'_dec, map_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      eval_X, eval_X, eval_X, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      show lowerInitSub 4 w12Sub = w12L4 by rfl, show lowerInitSub 4 (w3Sub 0) = a04V by decide,
      show lowerInitSub 4 (w3Sub 3) = a34V by decide]
    dsimp only [aε]
    rw [update_of_ne (by decide : w12L4 ≠ a04V), update_of_ne (by decide : a34V ≠ a04V), update_self,
      hevR α10 hα10_not.2.1, hevR α01 hα01_not.2.1, hevR α11 hα11_not.2.1]
    ring
  -- On `V₁₂`, `upperProf Q (aε ε) r` (`r = 0, 1`) equals `upperProf Q a r`!
  have hV12_eq (r : Fin 5) (hr : r = 0 ∨ r = 1) (R : MvPolynomial NonTop4 K)
      (hRw : w12Sub ∉ R.vars) (hRy0 : w3Sub 0 ∉ R.vars) (hRy3 : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (upperProf Q (aε ε) r) R = eval (upperProf Q a r) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 r u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [aε]; rw [update_of_ne]; intro heq
      have hne : u ≠ w12Sub := fun h ↦ hRw (h ▸ hu)
      rcases hr with rfl | rfl
      · have h1 := upperInitMap_bit_self 0 u hw
        have h2' : a04V.1 0 = false := by decide
        have heq' : upperInitMap 0 u = a04V := (upperInitMap_val_of_le2 0 u hw).trans heq
        rw [← heq', h1] at h2'; exact Bool.false_ne_true h2'.symm
      · have heq' : upperInitMap 1 u = a04V := (upperInitMap_val_of_le2 1 u hw).trans heq
        exact hne (upperInitMap_inj_on_le2 1 u w12Sub hw (by decide) (heq'.trans (by decide : a04V = upperInitMap 1 w12Sub)))
    · have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
      have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
        v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu hRy0
      · rcases hr with rfl | rfl
        · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hzm_indep 2 (Or.inr (Or.inl rfl)) ε
        · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hzm_indep 2 (Or.inr (Or.inl rfl)) ε
      · rcases hr with rfl | rfl
        · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hzm_indep 3 (Or.inr (Or.inr rfl)) ε
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hzm_indep 3 (Or.inr (Or.inr rfl)) ε
      · exact absurd hu hRy3
  -- Build univariate polynomials in `ε` for `A0(ε)`, `A4(ε)`, `LHS_poly(ε)`, `RHS_poly(ε)`!
  let pA0 : Polynomial K := Polynomial.C (a u5V * a a01V * MvPolynomial.eval (a ∘ lowerInitSub 0) α10) +
    Polynomial.X * Polynomial.C (a u5V * (MvPolynomial.eval (a ∘ lowerInitSub 0) α01 + a a01V * MvPolynomial.eval (a ∘ lowerInitSub 0) α11))
  let pA4 : Polynomial K := Polynomial.C (a w12L4 * a a34V * MvPolynomial.eval (a ∘ lowerInitSub 4) α01) +
    Polynomial.X * Polynomial.C (a w12L4 * (MvPolynomial.eval (a ∘ lowerInitSub 4) α10 + a a34V * MvPolynomial.eval (a ∘ lowerInitSub 4) α11))
  have hpA0_ev (ε : K) : pA0.eval ε = eval (aε ε ∘ lowerInitSub 0) (topASub Q) := by
    rw [hA0_eq ε]; simp [pA0]; ring
  have hpA4_ev (ε : K) : pA4.eval ε = eval (aε ε ∘ lowerInitSub 4) (topASub Q) := by
    rw [hA4_eq ε]; simp [pA4]; ring
  have hpA0_0 : pA0.eval 0 ≠ 0 := by
    simp only [pA0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero hu5 ha01) hα10_L0
  have hpA4_0 : pA4.eval 0 ≠ 0 := by
    simp only [pA4, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero hw12L4 ha34) hα01_L4
  let pB1_U1 : Polynomial K := Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (evalZeroVar w12Sub d.Bhat)) +
    Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (pderiv w12Sub d.Bhat))
  have hpB1_ev (ε : K) : pB1_U1.eval ε = eval (upperProf Q (aε ε) 1) d.Bhat := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub)
    conv_rhs => rw [hdec]
    rw [map_add, map_mul, eval_X]
    have hlt := upperInitMap_weight_lt4 1 w12Sub (by decide)
    rw [upperProf_of_lt _ _ _ _ hlt, show (⟨Fin.insertNth 1 true w12Sub.1, hlt⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide]
    dsimp only [aε]; rw [update_self,
      hV12_eq 1 (Or.inr rfl) (evalZeroVar w12Sub d.Bhat) hB0_not.1 hB0_not.2.1 hB0_not.2.2 ε,
      hV12_eq 1 (Or.inr rfl) (pderiv w12Sub d.Bhat)
        (notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg w12Sub))
        (fun hm ↦ d.hnot0 (vars_pderiv_sub _ _ hm)) (fun hm ↦ d.hnot3 (vars_pderiv_sub _ _ hm)) ε]
    simp [pB1_U1]; ring
  let z1 := lowerZ Q id a 1
  have hz1_ne : z1 ≠ 0 := by
    dsimp only [z1]; rw [(lowerZ_eq_4_0 d a).2.1]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha01 ha14) hBL1)) hA1
  let cN0 : K := -(a a01V * eval (a ∘ lowerInitSub 0) d.Bhat)
  let cN4 : K := -(a a34V * eval (a ∘ lowerInitSub 4) d.Bhat)
  let pAU0_clr : Polynomial K := Polynomial.C (a a14V) *
    (pA4 * Polynomial.C (z1 * MvPolynomial.eval (upperProf Q a 0) α10) +
      Polynomial.X * Polynomial.C (cN4 * (MvPolynomial.eval (upperProf Q a 0) α01 + z1 * MvPolynomial.eval (upperProf Q a 0) α11)))
  let pAU1_clr : Polynomial K := Polynomial.X ^ 2 *
    (Polynomial.C (cN0 * MvPolynomial.eval (upperProf Q a 1) α10) * pA4 +
      Polynomial.C (cN4 * MvPolynomial.eval (upperProf Q a 1) α01) * pA0 +
      Polynomial.X * Polynomial.C (cN0 * cN4 * MvPolynomial.eval (upperProf Q a 1) α11))
  let pLHS : Polynomial K := Polynomial.X * pAU0_clr * pA0 *
    Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat) * pB1_U1 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))
  let pRHS : Polynomial K := Polynomial.C (a a14V) * pAU1_clr *
    Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) d.Bhat) * pA0
  have hp_eq : pLHS = pRHS := by
    refine sub_eq_zero.mp (poly_eq_zero_of_eval_zero_outside _ (Polynomial.X * pA0 * pA4)
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (fun h0 ↦ hpA0_0 (by rw [h0, Polynomial.eval_zero])))
        (fun h0 ↦ hpA4_0 (by rw [h0, Polynomial.eval_zero]))) fun ε hε ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, hpA0_ev, hpA4_ev] at hε
    have hε_ne : ε ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hε)
    have hA0_ne : eval (aε ε ∘ lowerInitSub 0) (topASub Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hε)
    have hA4_ne : eval (aε ε ∘ lowerInitSub 4) (topASub Q) ≠ 0 := right_ne_zero_of_mul hε
    have hA_all : ∀ m : Fin 5, eval (aε ε ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact hA0_ne
      · rw [haε_Lm 1 (Or.inl rfl)]; exact hA1
      · rw [haε_Lm 2 (Or.inr (Or.inl rfl))]; exact hA2
      · rw [haε_Lm 3 (Or.inr (Or.inr rfl))]; exact hA3
      · exact hA4_ne
    have hB0_ev : eval (aε ε ∘ lowerInitSub 0) d.Bhat = eval (a ∘ lowerInitSub 0) d.Bhat := by
      rw [← eval_rename, ← eval_rename]; exact eval_update_of_notMem (hnot_a04_L0 _ d.hnot3) _ _
    have hB4_ev : eval (aε ε ∘ lowerInitSub 4) d.Bhat = eval (a ∘ lowerInitSub 4) d.Bhat := by
      rw [← eval_rename, ← eval_rename]; exact eval_update_of_notMem (hnot_a04_L4 _ d.hnot0) _ _
    have hz0_eq : lowerZ Q id (aε ε) 0 = ε * cN0 / eval (aε ε ∘ lowerInitSub 0) (topASub Q) := by
      rw [(lowerZ_eq_4_0 d (aε ε)).1, hB0_ev]; dsimp only [aε, cN0]
      rw [update_of_ne (by decide : a01V ≠ a04V), update_self]; ring
    have hz4_eq : lowerZ Q id (aε ε) 4 = ε * cN4 / eval (aε ε ∘ lowerInitSub 4) (topASub Q) := by
      rw [(lowerZ_eq_4_0 d (aε ε)).2.2.2.2, hB4_ev]; dsimp only [aε, cN4]
      rw [update_of_ne (by decide : a34V ≠ a04V), update_self]; ring
    have hz4_ne : lowerZ Q id (aε ε) 4 ≠ 0 := by
      rw [hz4_eq]; exact div_ne_zero (mul_ne_zero hε_ne (neg_ne_zero.mpr (mul_ne_zero ha34 hBL4))) hA4_ne
    have hcross := cross_U0_U1_4_1 d (aε ε) hA_all (by dsimp only [aε]; rw [update_of_ne (by decide)]; exact ha01) hz4_ne
    have hAU0 : eval (aε ε ∘ lowerInitSub 4) (topASub Q) * eval (upperProf Q (aε ε) 0) (topASub Q) =
        pAU0_clr.eval ε := by
      conv_lhs => arg 2; rw [hA_eq, hA'_dec]
      rw [map_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
        eval_X, eval_X, eval_X]
      have hlt0 := upperInitMap_weight_lt4 0 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt0, show (⟨Fin.insertNth 0 true w12Sub.1, hlt0⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide,
        show w3Sub 0 = upSlot 0 1 by decide, show w3Sub 3 = upSlot 0 4 by decide,
        upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        hzm_indep 1 (Or.inl rfl) ε, hz4_eq,
        hV12_eq 0 (Or.inl rfl) α10 hα10_not.1 hα10_not.2.1 hα10_not.2.2 ε,
        hV12_eq 0 (Or.inl rfl) α01 hα01_not.1 hα01_not.2.1 hα01_not.2.2 ε,
        hV12_eq 0 (Or.inl rfl) α11 hα11_not.1 hα11_not.2.1 hα11_not.2.2 ε]
      dsimp only [pAU0_clr, z1]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hpA4_ev]
      dsimp only [aε] at hA4_ne ⊢
      rw [update_of_ne (by decide : a14V ≠ a04V)]
      field_simp [hA4_ne]; ring
    have hAU1 : eval (aε ε ∘ lowerInitSub 0) (topASub Q) * eval (aε ε ∘ lowerInitSub 4) (topASub Q) *
        eval (upperProf Q (aε ε) 1) (topASub Q) = pAU1_clr.eval ε := by
      conv_lhs => arg 2; rw [hA_eq, hA'_dec]
      rw [map_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
        eval_X, eval_X, eval_X]
      have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt1, show (⟨Fin.insertNth 1 true w12Sub.1, hlt1⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide,
        show w3Sub 0 = upSlot 1 0 by decide, show w3Sub 3 = upSlot 1 4 by decide,
        upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        hz0_eq, hz4_eq,
        hV12_eq 1 (Or.inr rfl) α10 hα10_not.1 hα10_not.2.1 hα10_not.2.2 ε,
        hV12_eq 1 (Or.inr rfl) α01 hα01_not.1 hα01_not.2.1 hα01_not.2.2 ε,
        hV12_eq 1 (Or.inr rfl) α11 hα11_not.1 hα11_not.2.1 hα11_not.2.2 ε]
      dsimp only [pAU1_clr]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, hpA0_ev, hpA4_ev]
      dsimp only [aε] at hA0_ne hA4_ne ⊢
      rw [update_self]
      field_simp [hA0_ne, hA4_ne]
    have hBU0_ev : eval (upperProf Q (aε ε) 0) d.Bhat = eval (upperProf Q a 0) d.Bhat := by
      have hdec := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub)
      rw [hdec, map_add, map_mul, eval_X, map_add, map_mul, eval_X]
      have hlt0 := upperInitMap_weight_lt4 0 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt0, upperProf_of_lt _ _ _ _ hlt0,
        show (⟨Fin.insertNth 0 true w12Sub.1, hlt0⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide]
      dsimp only [aε]
      rw [update_of_ne (by decide : a14V ≠ a04V),
        hV12_eq 0 (Or.inl rfl) (evalZeroVar w12Sub d.Bhat) hB0_not.1 hB0_not.2.1 hB0_not.2.2 ε,
        hV12_eq 0 (Or.inl rfl) (pderiv w12Sub d.Bhat)
          (notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg w12Sub))
          (fun hm ↦ d.hnot0 (vars_pderiv_sub _ _ hm)) (fun hm ↦ d.hnot3 (vars_pderiv_sub _ _ hm)) ε]
    have hmul := congrArg (· * (eval (aε ε ∘ lowerInitSub 0) (topASub Q) * eval (aε ε ∘ lowerInitSub 4) (topASub Q))) hcross
    simp only [Polynomial.eval_sub, pLHS, pRHS, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      hpA0_ev, hpB1_ev]
    rw [← hAU0, ← hAU1]
    rw [haε_Lm 1 (Or.inl rfl), hB0_ev, hBU0_ev] at hmul
    dsimp only [aε] at hmul
    rw [update_self, update_of_ne (by decide : a14V ≠ a04V)] at hmul
    linear_combination hmul
  -- Compare coefficient of `ε¹` in `pLHS = pRHS`: RHS has `X^2 ∣ pRHS`, so `pRHS.coeff 1 = 0`, while `pLHS.coeff 1 ≠ 0`!
  have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hp_eq
  have hRHS1 : pRHS.coeff 1 = 0 := by
    have hfac : pRHS = Polynomial.X ^ 2 * (Polynomial.C (a a14V) *
        (Polynomial.C (cN0 * MvPolynomial.eval (upperProf Q a 1) α10) * pA4 +
          Polynomial.C (cN4 * MvPolynomial.eval (upperProf Q a 1) α01) * pA0 +
          Polynomial.X * Polynomial.C (cN0 * cN4 * MvPolynomial.eval (upperProf Q a 1) α11)) *
        Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) d.Bhat) * pA0) := by
      dsimp only [pRHS, pAU1_clr]; ring
    rw [hfac, Polynomial.coeff_X_pow_mul']
    simp
  have hLHS1 : pLHS.coeff 1 = (pAU0_clr * pA0 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat) *
      pB1_U1 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))).eval 0 := by
    have hfac : pLHS = Polynomial.X * (pAU0_clr * pA0 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat) *
        pB1_U1 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))) := by
      dsimp only [pLHS]; ring
    rw [hfac, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  rw [hLHS1, hRHS1] at hc1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, pAU0_clr, Polynomial.eval_add, Polynomial.eval_X,
    zero_mul, add_zero, pB1_U1] at hc1
  have hα10_U0_ne : eval (upperProf Q a 0) α10 ≠ 0 := fun h0 ↦ hα10_U0_num (by
    rw [eval_numU01 d (Or.inl rfl) hα10_deg hα10_not.2.1 hα10_not.2.2 a hA2 hA3, h0, mul_zero])
  have hBp1_ne : eval (upperProf Q a 1) (evalZeroVar w12Sub d.Bhat) ≠ 0 := fun h0 ↦ hBp1_num (by
    rw [eval_numU01 d (Or.inr rfl) hB0_deg hB0_not.2.1 hB0_not.2.2 a hA2 hA3, h0, mul_zero])
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero ha14 (mul_ne_zero hpA4_0 (mul_ne_zero hz1_ne hα10_U0_ne)))
    hpA0_0) hBL0) hBp1_ne) hA1 hc1

/-- `ε¹` limit of `(4.1)` at `a a04V = 0` under Case 4A (`topASub Q = X w12Sub * A'`). -/
private theorem case4A_eps1_eq [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) (hA12 : evalZeroVar w12Sub (topASub Q) = 0)
    (a : InitialData 4 K) (ha04 : a a04V = 0)
    (hA0 : eval (a ∘ lowerInitSub 0) (topASub Q) ≠ 0)
    (hA1 : eval (a ∘ lowerInitSub 1) (topASub Q) ≠ 0)
    (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0)
    (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0)
    (hA4 : eval (a ∘ lowerInitSub 4) (topASub Q) ≠ 0)
    (ha01 : a a01V ≠ 0) (ha14 : a a14V ≠ 0) (ha34 : a a34V ≠ 0)
    (hBL4 : eval (a ∘ lowerInitSub 4) d.Bhat ≠ 0) :
    (eval (upperProf Q a 0) (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (pderiv w12Sub (topASub Q)))) *
        eval (a ∘ lowerInitSub 1) (topASub Q) -
      a a01V * a a14V * eval (a ∘ lowerInitSub 1) d.Bhat *
        eval (upperProf Q a 0) (pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) (pderiv w12Sub (topASub Q))))) *
      eval (a ∘ lowerInitSub 0) d.Bhat * eval (upperProf Q a 1) (evalZeroVar w12Sub d.Bhat) =
    eval (upperProf Q a 1) (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (pderiv w12Sub (topASub Q)))) *
      eval (a ∘ lowerInitSub 1) d.Bhat *
      eval (upperProf Q a 0) d.Bhat * eval (a ∘ lowerInitSub 0) (topASub Q) := by
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  set A' := pderiv w12Sub (topASub Q)
  have hA_eq : topASub Q = X w12Sub * A' := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub)
    rwa [hA12, add_zero] at h1
  have hA'_deg : ∀ u : NonTop4, A'.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (hA_deg u)
  set α00 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) A')
  set α10 := pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) A')
  set α01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) A')
  set α11 := pderiv (w3Sub 0) (pderiv (w3Sub 3) A')
  have hA'_dec : A' = α00 + X (w3Sub 0) * α10 + X (w3Sub 3) * α01 + X (w3Sub 0) * X (w3Sub 3) * α11 := by
    have h3 := eq_X_mul_pderiv_add_evalZeroVar (hA'_deg (w3Sub 3))
    have h0p := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 0) A').trans (hA'_deg _))
    have h0e := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 0) A').trans (hA'_deg _))
    dsimp only [α00, α10, α01, α11]
    conv_lhs => rw [h3, h0p, h0e]
    ring
  have hα00_not : w12Sub ∉ α00.vars ∧ w3Sub 0 ∉ α00.vars ∧ w3Sub 3 ∉ α00.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hm)),
      notMem_vars_evalZeroVar _ _,
      fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) A' (vars_evalZeroVar_subset _ _ hm)⟩
  have hα10_not : w12Sub ∉ α10.vars ∧ w3Sub 0 ∉ α10.vars ∧ w3Sub 3 ∉ α10.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA'_deg _)),
      fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) A' (vars_pderiv_sub _ _ hm)⟩
  have hα01_not : w12Sub ∉ α01.vars ∧ w3Sub 0 ∉ α01.vars ∧ w3Sub 3 ∉ α01.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)),
      notMem_vars_evalZeroVar _ _,
      fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA'_deg (w3Sub 3)) (vars_evalZeroVar_subset _ _ hm)⟩
  have hα11_not : w12Sub ∉ α11.vars ∧ w3Sub 0 ∉ α11.vars ∧ w3Sub 3 ∉ α11.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hm)),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA'_deg _)),
      fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA'_deg (w3Sub 3)) (vars_pderiv_sub _ _ hm)⟩
  have hB0_not : w12Sub ∉ (evalZeroVar w12Sub d.Bhat).vars ∧ w3Sub 0 ∉ (evalZeroVar w12Sub d.Bhat).vars ∧
      w3Sub 3 ∉ (evalZeroVar w12Sub d.Bhat).vars :=
    ⟨notMem_vars_evalZeroVar w12Sub _, fun hm ↦ d.hnot0 (vars_evalZeroVar_subset _ _ hm),
      fun hm ↦ d.hnot3 (vars_evalZeroVar_subset _ _ hm)⟩
  have hnot_a04_L0 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) :
      a04V ∉ (rename (lowerInitSub 0) R).vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) R hm)
    exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
  have hnot_a04_L4 (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) :
      a04V ∉ (rename (lowerInitSub 4) R).vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R hm)
    exact hR ((lowerInitSub_injective 4 (heq.trans (by decide : a04V = lowerInitSub 4 (w3Sub 0)))) ▸ hu)
  let aε (ε : K) : InitialData 4 K := update a a04V ε
  have haε_Lm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) :
      aε ε ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
    dsimp only [Function.comp_apply, aε]
    rw [update_of_ne]; intro heq
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2' : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
    rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hzm_indep (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) :
      lowerZ Q id (aε ε) m = lowerZ Q id a m := by
    rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm m hm ε]
  have hV12_eq (r : Fin 5) (hr : r = 0 ∨ r = 1) (R : MvPolynomial NonTop4 K)
      (hRw : w12Sub ∉ R.vars) (hRy0 : w3Sub 0 ∉ R.vars) (hRy3 : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (upperProf Q (aε ε) r) R = eval (upperProf Q a r) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 r u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [aε]; rw [update_of_ne]; intro heq
      have hne : u ≠ w12Sub := fun h ↦ hRw (h ▸ hu)
      rcases hr with rfl | rfl
      · have heq' : upperInitMap 0 u = a04V := (upperInitMap_val_of_le2 0 u hw).trans heq
        have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 0 x).1 0 = true by decide) u hw
        have h2' : a04V.1 0 = false := by decide
        rw [← heq', h1] at h2'; exact Bool.false_ne_true h2'.symm
      · have heq' : upperInitMap 1 u = a04V := (upperInitMap_val_of_le2 1 u hw).trans heq
        exact hne (upperInitMap_inj_on_le2 1 u w12Sub hw (by decide) (heq'.trans (by decide : a04V = upperInitMap 1 w12Sub)))
    · have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
      have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
        v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu hRy0
      · rcases hr with rfl | rfl
        · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hzm_indep 2 (Or.inr (Or.inl rfl)) ε
        · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hzm_indep 2 (Or.inr (Or.inl rfl)) ε
      · rcases hr with rfl | rfl
        · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hzm_indep 3 (Or.inr (Or.inr rfl)) ε
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hzm_indep 3 (Or.inr (Or.inr rfl)) ε
      · exact absurd hu hRy3
  let pA0 : Polynomial K := Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q)) +
    Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) (pderiv (w3Sub 3) (topASub Q)))
  let pA4 : Polynomial K := Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) (topASub Q)) +
    Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) (pderiv (w3Sub 0) (topASub Q)))
  have hpA0_ev (ε : K) : pA0.eval ε = eval (aε ε ∘ lowerInitSub 0) (topASub Q) := by
    have hc : aε ε ∘ lowerInitSub 0 = update (a ∘ lowerInitSub 0) (w3Sub 3) ε := by
      funext u; dsimp only [Function.comp_apply, aε]
      by_cases hu : u = w3Sub 3
      · subst hu; rw [show lowerInitSub 0 (w3Sub 3) = a04V by decide, update_self, update_self]
      · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 0 (he.trans (by decide)))), update_of_ne hu]; rfl
    rw [hc, eval_update_linear (hA_deg (w3Sub 3))]
    have h0 : eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 3) (topASub Q)) =
        eval (a ∘ lowerInitSub 0) (topASub Q) := by
      rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
      by_cases hu : u = w3Sub 3
      · subst hu; rw [update_self, Function.comp_apply, show lowerInitSub 0 (w3Sub 3) = a04V by decide, ha04]
      · rw [update_of_ne hu]
    rw [h0]; simp [pA0]; ring
  have hpA4_ev (ε : K) : pA4.eval ε = eval (aε ε ∘ lowerInitSub 4) (topASub Q) := by
    have hc : aε ε ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 0) ε := by
      funext u; dsimp only [Function.comp_apply, aε]
      by_cases hu : u = w3Sub 0
      · subst hu; rw [show lowerInitSub 4 (w3Sub 0) = a04V by decide, update_self, update_self]
      · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne hu]; rfl
    rw [hc, eval_update_linear (hA_deg (w3Sub 0))]
    have h0 : eval (a ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) =
        eval (a ∘ lowerInitSub 4) (topASub Q) := by
      rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
      by_cases hu : u = w3Sub 0
      · subst hu; rw [update_self, Function.comp_apply, show lowerInitSub 4 (w3Sub 0) = a04V by decide, ha04]
      · rw [update_of_ne hu]
    rw [h0]; simp [pA4]; ring
  let pB1_U1 : Polynomial K := Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (evalZeroVar w12Sub d.Bhat)) +
    Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a 1) (pderiv w12Sub d.Bhat))
  have hpB1_ev (ε : K) : pB1_U1.eval ε = eval (upperProf Q (aε ε) 1) d.Bhat := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub)
    conv_rhs => rw [hdec]
    rw [map_add, map_mul, eval_X]
    have hlt := upperInitMap_weight_lt4 1 w12Sub (by decide)
    rw [upperProf_of_lt _ _ _ _ hlt, show (⟨Fin.insertNth 1 true w12Sub.1, hlt⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide]
    dsimp only [aε]; rw [update_self,
      hV12_eq 1 (Or.inr rfl) (evalZeroVar w12Sub d.Bhat) hB0_not.1 hB0_not.2.1 hB0_not.2.2 ε,
      hV12_eq 1 (Or.inr rfl) (pderiv w12Sub d.Bhat)
        (notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg w12Sub))
        (fun hm ↦ d.hnot0 (vars_pderiv_sub _ _ hm)) (fun hm ↦ d.hnot3 (vars_pderiv_sub _ _ hm)) ε]
    simp [pB1_U1]; ring
  let z1 := lowerZ Q id a 1
  let cN0 : K := -(a a01V * eval (a ∘ lowerInitSub 0) d.Bhat)
  let cN4 : K := -(a a34V * eval (a ∘ lowerInitSub 4) d.Bhat)
  let pAU0_clr : Polynomial K := Polynomial.C (a a14V) *
    (pA4 * Polynomial.C (MvPolynomial.eval (upperProf Q a 0) α00 + z1 * MvPolynomial.eval (upperProf Q a 0) α10) +
      Polynomial.X * Polynomial.C (cN4 * (MvPolynomial.eval (upperProf Q a 0) α01 + z1 * MvPolynomial.eval (upperProf Q a 0) α11)))
  let pAU1_clr : Polynomial K := Polynomial.X *
    (Polynomial.C (MvPolynomial.eval (upperProf Q a 1) α00) * pA0 * pA4 +
      Polynomial.X * (Polynomial.C (cN0 * MvPolynomial.eval (upperProf Q a 1) α10) * pA4 +
        Polynomial.C (cN4 * MvPolynomial.eval (upperProf Q a 1) α01) * pA0 +
        Polynomial.X * Polynomial.C (cN0 * cN4 * MvPolynomial.eval (upperProf Q a 1) α11)))
  let pLHS : Polynomial K := Polynomial.X * pAU0_clr * pA0 *
    Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat) * pB1_U1 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))
  let pRHS : Polynomial K := Polynomial.C (a a14V) * pAU1_clr *
    Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) d.Bhat) * pA0
  have hp_eq : pLHS = pRHS := by
    refine sub_eq_zero.mp (poly_eq_zero_of_eval_zero_outside _ (Polynomial.X * pA0 * pA4)
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero
        (fun h0 ↦ hA0 (by have := congrArg (Polynomial.eval 0) h0; simpa [pA0] using this)))
        (fun h0 ↦ hA4 (by have := congrArg (Polynomial.eval 0) h0; simpa [pA4] using this))) fun ε hε ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, hpA0_ev, hpA4_ev] at hε
    have hε_ne := left_ne_zero_of_mul (left_ne_zero_of_mul hε)
    have hA0_ne := right_ne_zero_of_mul (left_ne_zero_of_mul hε)
    have hA4_ne := right_ne_zero_of_mul hε
    have hA_all : ∀ m : Fin 5, eval (aε ε ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact hA0_ne
      · rw [haε_Lm 1 (Or.inl rfl)]; exact hA1
      · rw [haε_Lm 2 (Or.inr (Or.inl rfl))]; exact hA2
      · rw [haε_Lm 3 (Or.inr (Or.inr rfl))]; exact hA3
      · exact hA4_ne
    have hB0_ev : eval (aε ε ∘ lowerInitSub 0) d.Bhat = eval (a ∘ lowerInitSub 0) d.Bhat := by
      rw [← eval_rename, ← eval_rename]; exact eval_update_of_notMem (hnot_a04_L0 _ d.hnot3) _ _
    have hB4_ev : eval (aε ε ∘ lowerInitSub 4) d.Bhat = eval (a ∘ lowerInitSub 4) d.Bhat := by
      rw [← eval_rename, ← eval_rename]; exact eval_update_of_notMem (hnot_a04_L4 _ d.hnot0) _ _
    have hz0_eq : lowerZ Q id (aε ε) 0 = ε * cN0 / eval (aε ε ∘ lowerInitSub 0) (topASub Q) := by
      rw [(lowerZ_eq_4_0 d (aε ε)).1, hB0_ev]; dsimp only [aε, cN0]
      rw [update_of_ne (by decide : a01V ≠ a04V), update_self]; ring
    have hz4_eq : lowerZ Q id (aε ε) 4 = ε * cN4 / eval (aε ε ∘ lowerInitSub 4) (topASub Q) := by
      rw [(lowerZ_eq_4_0 d (aε ε)).2.2.2.2, hB4_ev]; dsimp only [aε, cN4]
      rw [update_of_ne (by decide : a34V ≠ a04V), update_self]; ring
    have hz4_ne : lowerZ Q id (aε ε) 4 ≠ 0 := by
      rw [hz4_eq]; exact div_ne_zero (mul_ne_zero hε_ne (neg_ne_zero.mpr (mul_ne_zero ha34 hBL4))) hA4_ne
    have hcross := cross_U0_U1_4_1 d (aε ε) hA_all (by dsimp only [aε]; rw [update_of_ne (by decide)]; exact ha01) hz4_ne
    have hAU0 : eval (aε ε ∘ lowerInitSub 4) (topASub Q) * eval (upperProf Q (aε ε) 0) (topASub Q) =
        pAU0_clr.eval ε := by
      conv_lhs => arg 2; rw [hA_eq, hA'_dec]
      rw [map_mul, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
        eval_X, eval_X, eval_X]
      have hlt0 := upperInitMap_weight_lt4 0 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt0, show (⟨Fin.insertNth 0 true w12Sub.1, hlt0⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide,
        show w3Sub 0 = upSlot 0 1 by decide, show w3Sub 3 = upSlot 0 4 by decide,
        upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        hzm_indep 1 (Or.inl rfl) ε, hz4_eq,
        hV12_eq 0 (Or.inl rfl) α00 hα00_not.1 hα00_not.2.1 hα00_not.2.2 ε,
        hV12_eq 0 (Or.inl rfl) α10 hα10_not.1 hα10_not.2.1 hα10_not.2.2 ε,
        hV12_eq 0 (Or.inl rfl) α01 hα01_not.1 hα01_not.2.1 hα01_not.2.2 ε,
        hV12_eq 0 (Or.inl rfl) α11 hα11_not.1 hα11_not.2.1 hα11_not.2.2 ε]
      dsimp only [pAU0_clr, z1]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hpA4_ev]
      dsimp only [aε] at hA4_ne ⊢
      rw [update_of_ne (by decide : a14V ≠ a04V)]
      field_simp [hA4_ne]; ring
    have hAU1 : eval (aε ε ∘ lowerInitSub 0) (topASub Q) * eval (aε ε ∘ lowerInitSub 4) (topASub Q) *
        eval (upperProf Q (aε ε) 1) (topASub Q) = pAU1_clr.eval ε := by
      conv_lhs => arg 2; rw [hA_eq, hA'_dec]
      rw [map_mul, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
        eval_X, eval_X, eval_X]
      have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt1, show (⟨Fin.insertNth 1 true w12Sub.1, hlt1⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide,
        show w3Sub 0 = upSlot 1 0 by decide, show w3Sub 3 = upSlot 1 4 by decide,
        upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        hz0_eq, hz4_eq,
        hV12_eq 1 (Or.inr rfl) α00 hα00_not.1 hα00_not.2.1 hα00_not.2.2 ε,
        hV12_eq 1 (Or.inr rfl) α10 hα10_not.1 hα10_not.2.1 hα10_not.2.2 ε,
        hV12_eq 1 (Or.inr rfl) α01 hα01_not.1 hα01_not.2.1 hα01_not.2.2 ε,
        hV12_eq 1 (Or.inr rfl) α11 hα11_not.1 hα11_not.2.1 hα11_not.2.2 ε]
      dsimp only [pAU1_clr]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hpA0_ev, hpA4_ev]
      dsimp only [aε] at hA0_ne hA4_ne ⊢
      rw [update_self]
      field_simp [hA0_ne, hA4_ne]; ring
    have hBU0_ev : eval (upperProf Q (aε ε) 0) d.Bhat = eval (upperProf Q a 0) d.Bhat := by
      have hdec := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub)
      rw [hdec, map_add, map_mul, eval_X, map_add, map_mul, eval_X]
      have hlt0 := upperInitMap_weight_lt4 0 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt0, upperProf_of_lt _ _ _ _ hlt0,
        show (⟨Fin.insertNth 0 true w12Sub.1, hlt0⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide]
      dsimp only [aε]
      rw [update_of_ne (by decide : a14V ≠ a04V),
        hV12_eq 0 (Or.inl rfl) (evalZeroVar w12Sub d.Bhat) hB0_not.1 hB0_not.2.1 hB0_not.2.2 ε,
        hV12_eq 0 (Or.inl rfl) (pderiv w12Sub d.Bhat)
          (notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg w12Sub))
          (fun hm ↦ d.hnot0 (vars_pderiv_sub _ _ hm)) (fun hm ↦ d.hnot3 (vars_pderiv_sub _ _ hm)) ε]
    have hmul := congrArg (· * (eval (aε ε ∘ lowerInitSub 0) (topASub Q) * eval (aε ε ∘ lowerInitSub 4) (topASub Q))) hcross
    simp only [Polynomial.eval_sub, pLHS, pRHS, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      hpA0_ev, hpB1_ev]
    rw [← hAU0, ← hAU1]
    rw [haε_Lm 1 (Or.inl rfl), hB0_ev, hBU0_ev] at hmul
    dsimp only [aε] at hmul
    rw [update_self, update_of_ne (by decide : a14V ≠ a04V)] at hmul
    linear_combination hmul
  have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hp_eq
  have hL1 : pLHS.coeff 1 = (pAU0_clr * pA0 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat) *
      pB1_U1 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))).eval 0 := by
    have hfac : pLHS = Polynomial.X * (pAU0_clr * pA0 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat) *
        pB1_U1 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))) := by dsimp only [pLHS]; ring
    rw [hfac, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  have hR1 : pRHS.coeff 1 = (Polynomial.C (a a14V) *
      (Polynomial.C (MvPolynomial.eval (upperProf Q a 1) α00) * pA0 * pA4 +
        Polynomial.X * (Polynomial.C (cN0 * MvPolynomial.eval (upperProf Q a 1) α10) * pA4 +
          Polynomial.C (cN4 * MvPolynomial.eval (upperProf Q a 1) α01) * pA0 +
          Polynomial.X * Polynomial.C (cN0 * cN4 * MvPolynomial.eval (upperProf Q a 1) α11))) *
      Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) d.Bhat) * pA0).eval 0 := by
    have hfac : pRHS = Polynomial.X * (Polynomial.C (a a14V) *
        (Polynomial.C (MvPolynomial.eval (upperProf Q a 1) α00) * pA0 * pA4 +
          Polynomial.X * (Polynomial.C (cN0 * MvPolynomial.eval (upperProf Q a 1) α10) * pA4 +
            Polynomial.C (cN4 * MvPolynomial.eval (upperProf Q a 1) α01) * pA0 +
            Polynomial.X * Polynomial.C (cN0 * cN4 * MvPolynomial.eval (upperProf Q a 1) α11))) *
        Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) d.Bhat) * pA0) := by
      dsimp only [pRHS, pAU1_clr]; ring
    rw [hfac, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  rw [hL1, hR1] at hc1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    pAU0_clr, pA0, pA4, pB1_U1, zero_mul, add_zero] at hc1
  have hcan := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha14 hA0) hA4) (show
    (a a14V * eval (a ∘ lowerInitSub 0) (topASub Q) * eval (a ∘ lowerInitSub 4) (topASub Q)) *
      ((eval (upperProf Q a 0) α00 + z1 * eval (upperProf Q a 0) α10) *
        eval (a ∘ lowerInitSub 0) d.Bhat * eval (upperProf Q a 1) (evalZeroVar w12Sub d.Bhat) *
        eval (a ∘ lowerInitSub 1) (topASub Q)) =
    (a a14V * eval (a ∘ lowerInitSub 0) (topASub Q) * eval (a ∘ lowerInitSub 4) (topASub Q)) *
      (eval (upperProf Q a 1) α00 * eval (a ∘ lowerInitSub 1) d.Bhat *
        eval (upperProf Q a 0) d.Bhat * eval (a ∘ lowerInitSub 0) (topASub Q)) by linear_combination hc1)
  dsimp only [z1] at hcan
  rw [(lowerZ_eq_4_0 d a).2.1] at hcan
  have hsub : (eval (upperProf Q a 0) α00 + -(a a01V * a a14V * eval (a ∘ lowerInitSub 1) d.Bhat) /
        eval (a ∘ lowerInitSub 1) (topASub Q) * eval (upperProf Q a 0) α10) *
        eval (a ∘ lowerInitSub 0) d.Bhat * eval (upperProf Q a 1) (evalZeroVar w12Sub d.Bhat) *
        eval (a ∘ lowerInitSub 1) (topASub Q) =
      (eval (upperProf Q a 0) α00 * eval (a ∘ lowerInitSub 1) (topASub Q) -
        a a01V * a a14V * eval (a ∘ lowerInitSub 1) d.Bhat * eval (upperProf Q a 0) α10) *
        eval (a ∘ lowerInitSub 0) d.Bhat * eval (upperProf Q a 1) (evalZeroVar w12Sub d.Bhat) := by
    field_simp [hA1]; ring
  rwa [hsub] at hcan

set_option maxHeartbeats 1600000 in
/-- Step 4A.2: Under Case 4A (`topASub Q = X w12Sub * A'`), `α₁₀ = 0` (via `case4A_eps1_eq` and `t = u5V → 0`). -/
private theorem case4A_alpha10_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) (hA12 : evalZeroVar w12Sub (topASub Q) = 0)
    (hB12 : evalZeroVar w12Sub d.Bhat ≠ 0) :
    pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) (pderiv w12Sub (topASub Q))) = 0 := by
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  set A' := pderiv w12Sub (topASub Q)
  have hA_eq : topASub Q = X w12Sub * A' := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub)
    rwa [hA12, add_zero] at h1
  have hA'_deg : ∀ u : NonTop4, A'.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (hA_deg u)
  set α00 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) A')
  set α10 := pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) A')
  have hα00_ne : α00 ≠ 0 := case4A_alpha00_ne_zero d hA12 hB12
  have hA'_ne : A' ≠ 0 := fun h0 ↦ hα00_ne (by simp [α00, h0])
  have hA'_not12 : w12Sub ∉ A'.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub)
  have hα10_deg : ∀ u : NonTop4, α10.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_pderiv_le _ u _).trans ((degreeOf_evalZeroVar_le _ u _).trans (hA'_deg u))
  have hα10_not : w12Sub ∉ α10.vars ∧ w3Sub 0 ∉ α10.vars ∧ w3Sub 3 ∉ α10.vars :=
    ⟨fun hm ↦ hA'_not12 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA'_deg _)),
      fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) A' (vars_pderiv_sub _ _ hm)⟩
  set B0 := evalZeroVar w12Sub d.Bhat
  have hB0_deg : ∀ u : NonTop4, B0.degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalZeroVar_le w12Sub u _).trans (d.hBhat_deg u)
  have hB0_not : w12Sub ∉ B0.vars ∧ w3Sub 0 ∉ B0.vars ∧ w3Sub 3 ∉ B0.vars :=
    ⟨notMem_vars_evalZeroVar w12Sub _, fun hm ↦ d.hnot0 (vars_evalZeroVar_subset _ _ hm),
      fun hm ↦ d.hnot3 (vars_evalZeroVar_subset _ _ hm)⟩
  -- Non-membership of `a04V` and `u5V`:
  have hnot_a04_Lm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (R : MvPolynomial NonTop4 K) :
      a04V ∉ (rename (lowerInitSub m) R).vars := fun hm' ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) R hm')
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2' : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
    rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hnot_u5_Lm (m : Fin 5) (hm : m = 2 ∨ m = 3) (R : MvPolynomial NonTop4 K) :
      u5V ∉ (rename (lowerInitSub m) R).vars := fun hm' ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) R hm')
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2' : u5V.1 m = true := by rcases hm with rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
    rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hnot_u5_L01 (m : Fin 5) (hm : m = 0 ∨ m = 1) (R : MvPolynomial NonTop4 K) (hR : w12Sub ∉ R.vars) :
      u5V ∉ (rename (lowerInitSub m) R).vars := fun hm' ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) R hm')
    rcases hm with rfl | rfl
    · exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : u5V = lowerInitSub 0 w12Sub))) ▸ hu)
    · exact hR ((lowerInitSub_injective 1 (heq.trans (by decide : u5V = lowerInitSub 1 w12Sub))) ▸ hu)
  -- Guard factors on `S₀ = {a04V, u5V}`:
  let P4A := evalZeroVar a04V (rename (lowerInitSub 4) (topASub Q))
  let P4B := evalZeroVar a04V (rename (lowerInitSub 4) d.Bhat)
  have hP4A_ne : P4A ≠ 0 := by
    have heq : P4A = rename (lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
      have harg : update a a04V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 0) 0 := by
        funext u; dsimp only [Function.comp_apply]
        by_cases hu : u = w3Sub 0
        · subst hu; rw [show lowerInitSub 4 (w3Sub 0) = a04V by decide, update_self, update_self]
        · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne hu]; rfl
      rw [harg, sub_self]
    rw [heq]; exact fun h0 ↦ d.hA_y0_ne (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
  have hP4B_ne : P4B ≠ 0 := by
    have hnot : a04V ∉ (rename (lowerInitSub 4) d.Bhat).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) d.Bhat hm)
      exact d.hnot0 ((lowerInitSub_injective 4 (heq.trans (by decide : a04V = lowerInitSub 4 (w3Sub 0)))) ▸ hu)
    dsimp only [P4B]; rw [evalZeroVar_eq_self_of_notMem_vars hnot]
    exact fun h0 ↦ d.hBhat_ne (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
  have hP4A_deg : P4A.degreeOf u5V ≤ 1 := by
    refine (degreeOf_evalZeroVar_le a04V u5V _).trans ?_
    rw [show u5V = lowerInitSub 4 (w2Sub 2 3 (by decide)) by decide,
      degreeOf_rename_of_injective (lowerInitSub_injective 4)]
    exact hA_deg _
  have hP4B_deg : P4B.degreeOf u5V ≤ 1 := by
    refine (degreeOf_evalZeroVar_le a04V u5V _).trans ?_
    rw [show u5V = lowerInitSub 4 (w2Sub 2 3 (by decide)) by decide,
      degreeOf_rename_of_injective (lowerInitSub_injective 4)]
    exact d.hBhat_deg _
  have hA'0_ne : evalZeroVar (w3Sub 3) A' ≠ 0 := fun h0 ↦ hα00_ne (by simp [α00, h0])
  let G4A : MvPolynomial (InitialVertex 4) K :=
    X a01V * X a14V * X a34V *
    rename (lowerInitSub 0) (evalZeroVar (w3Sub 3) A') *
    rename (lowerInitSub 1) A' *
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    nzVar u5V P4A * nzVar u5V P4B *
    rename (lowerInitSub 0) B0 * rename (lowerInitSub 1) B0 *
    numU01 (Q := Q) 1 B0
  have hS0_sub : ∀ w ∈ ({a04V, u5V} : Finset (InitialVertex 4)), w = a04V ∨ w = a14V ∨ w = u5V := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Finset.mem_singleton.mp h))
  have hG4A_ex : ∃ a : InitialData 4 K, (∀ w ∈ ({a04V, u5V} : Finset (InitialVertex 4)), a w = 0) ∧ eval a G4A ≠ 0 := by
    have hnum_ne : evalZeroVar a04V (evalZeroVar u5V (numU01 (Q := Q) 1 B0)) ≠ 0 := by
      obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 d (Or.inr rfl) hB12 hB0_deg hB0_not.1 hB0_not.2.1 hB0_not.2.2 hS0_sub
      intro h0; have := congrArg (MvPolynomial.eval a₀) h0
      have hupd04 : update a₀ a04V 0 = a₀ := by rw [← ha₀ a04V (by simp), update_eq_self]
      have hupdu5 : update a₀ u5V 0 = a₀ := by rw [← ha₀ u5V (by simp), update_eq_self]
      rw [map_zero, eval_evalZeroVar, hupd04, eval_evalZeroVar, hupdu5] at this
      exact hne this
    have hnot_both (P : MvPolynomial (InitialVertex 4) K) (hP : P ≠ 0)
        (h1 : a04V ∉ P.vars) (h2 : u5V ∉ P.vars) : evalZeroVar a04V (evalZeroVar u5V P) ≠ 0 := by
      rw [evalZeroVar_eq_self_of_notMem_vars h2, evalZeroVar_eq_self_of_notMem_vars h1]; exact hP
    have hren (m : Fin 5) (R : MvPolynomial NonTop4 K) (hR : R ≠ 0) : rename (lowerInitSub m) R ≠ 0 :=
      fun h0 ↦ hR (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
    have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 d.hyp).1
    have hnot_a04_L0 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) :
        a04V ∉ (rename (lowerInitSub 0) R).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) R hm)
      exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
    have hG0_ne : evalZeroVar a04V (evalZeroVar u5V G4A) ≠ 0 := by
      dsimp only [G4A]; simp only [evalZeroVar_mul]
      have hX (w : InitialVertex 4) (h1 : w ≠ a04V) (h2 : w ≠ u5V) :
          evalZeroVar a04V (evalZeroVar u5V (X w : MvPolynomial (InitialVertex 4) K)) ≠ 0 :=
        hnot_both _ (X_ne_zero w) (by simp [MvPolynomial.vars_X, h1.symm]) (by simp [MvPolynomial.vars_X, h2.symm])
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hX a01V (by decide) (by decide)) (hX a14V (by decide) (by decide))) (hX a34V (by decide) (by decide)))
        (hnot_both _ (hren 0 _ hA'0_ne) (hnot_a04_L0 _ (notMem_vars_evalZeroVar _ _))
          (hnot_u5_L01 0 (Or.inl rfl) _ (fun hm ↦ hA'_not12 (vars_evalZeroVar_subset _ _ hm)))))
        (hnot_both _ (hren 1 _ hA'_ne) (hnot_a04_Lm 1 (Or.inl rfl) _) (hnot_u5_L01 1 (Or.inr rfl) _ hA'_not12)))
        (hnot_both _ (hren 2 _ hA_ne) (hnot_a04_Lm 2 (Or.inr (Or.inl rfl)) _) (hnot_u5_Lm 2 (Or.inl rfl) _)))
        (hnot_both _ (hren 3 _ hA_ne) (hnot_a04_Lm 3 (Or.inr (Or.inr rfl)) _) (hnot_u5_Lm 3 (Or.inr rfl) _)))
        (hnot_both _ (nzVar_ne_zero hP4A_ne hP4A_deg)
          (fun hm ↦ notMem_vars_evalZeroVar a04V _ (nzVar_vars_subset u5V P4A hm)) (nzVar_notMem_vars hP4A_deg)))
        (hnot_both _ (nzVar_ne_zero hP4B_ne hP4B_deg)
          (fun hm ↦ notMem_vars_evalZeroVar a04V _ (nzVar_vars_subset u5V P4B hm)) (nzVar_notMem_vars hP4B_deg)))
        (hnot_both _ (hren 0 _ hB12) (hnot_a04_L0 _ hB0_not.2.2) (hnot_u5_L01 0 (Or.inl rfl) _ hB0_not.1)))
        (hnot_both _ (hren 1 _ hB12) (hnot_a04_Lm 1 (Or.inl rfl) _) (hnot_u5_L01 1 (Or.inr rfl) _ hB0_not.1)))
        hnum_ne
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG0_ne
    refine ⟨update (update a₀ a04V 0) u5V 0, fun w hw ↦ ?_, by rwa [eval_evalZeroVar, eval_evalZeroVar] at ha₀⟩
    rcases (by simpa using hw : w = a04V ∨ w = u5V) with rfl | rfl
    · rw [update_of_ne (by decide : a04V ≠ u5V), update_self]
    · exact update_self _ _ _
  -- Sweep `U₀'` on `S₀ = {a04V, u5V}`!
  refine eq_zero_of_eval_upperProf_zero_V12 d (Or.inl rfl) hα10_deg hα10_not.1 hα10_not.2.1 hα10_not.2.2
    (S₀ := {a04V, u5V}) hS0_sub hG4A_ex fun a haS0 haG ↦ ?_
  have ha04 : a a04V = 0 := haS0 a04V (by simp)
  have hau5 : a u5V = 0 := haS0 u5V (by simp)
  dsimp only [G4A] at haG; simp only [map_mul, eval_X, eval_rename] at haG
  have hB1_num := right_ne_zero_of_mul haG; have h11 := left_ne_zero_of_mul haG
  have hB0_L1 := right_ne_zero_of_mul h11; have h10 := left_ne_zero_of_mul h11
  have hB0_L0 := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
  have hnz4B := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
  have hnz4A := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
  have hA3 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
  have hA2 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
  have hA'_L1 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
  have hA'0_L0 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
  have ha34 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
  have ha14 := right_ne_zero_of_mul h2
  have ha01 := left_ne_zero_of_mul h2
  -- Vary `t := a u5V` in `case4A_eps1_eq`!
  let at_ (t : K) : InitialData 4 K := update a u5V t
  have hat_L23 (m : Fin 5) (hm : m = 2 ∨ m = 3) (t : K) : at_ t ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
    dsimp only [Function.comp_apply, at_]; rw [update_of_ne]; intro heq
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2' : u5V.1 m = true := by rcases hm with rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
    rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hat_U01 (r : Fin 5) (hr : r = 0 ∨ r = 1) (R : MvPolynomial NonTop4 K)
      (hRy0 : w3Sub 0 ∉ R.vars) (hRy3 : w3Sub 3 ∉ R.vars) (t : K) :
      eval (upperProf Q (at_ t) r) R = eval (upperProf Q a r) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 r u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [at_]; rw [update_of_ne]; intro heq
      have hu' : upperInitMap r u = u5V := (upperInitMap_val_of_le2 r u hw).trans heq
      have h1 := upperInitMap_bit_self r u hw
      have h2' : u5V.1 r = false := by rcases hr with rfl | rfl <;> decide
      rw [hu', h2'] at h1; exact Bool.false_ne_true h1
    · have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
      have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
        v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu hRy0
      · rcases hr with rfl | rfl
        · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L23 2 (Or.inl rfl) t]
        · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L23 2 (Or.inl rfl) t]
      · rcases hr with rfl | rfl
        · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L23 3 (Or.inr rfl) t]
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L23 3 (Or.inr rfl) t]
      · exact absurd hu hRy3
  let p4A : Polynomial K := Polynomial.C (MvPolynomial.eval a (evalZeroVar u5V P4A)) + Polynomial.X * Polynomial.C (MvPolynomial.eval a (pderiv u5V P4A))
  let p4B : Polynomial K := Polynomial.C (MvPolynomial.eval a (evalZeroVar u5V P4B)) + Polynomial.X * Polynomial.C (MvPolynomial.eval a (pderiv u5V P4B))
  have hp4A_ev (t : K) : p4A.eval t = eval (at_ t ∘ lowerInitSub 4) (topASub Q) := by
    have h1 : eval (at_ t) P4A = eval (at_ t ∘ lowerInitSub 4) (topASub Q) := by
      dsimp only [P4A]; rw [eval_evalZeroVar, eval_rename]
      refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
      dsimp only [Function.comp_apply, at_]
      rw [← (by rw [update_of_ne (by decide : a04V ≠ u5V)]; exact ha04 : update a u5V t a04V = 0), update_eq_self]
    rw [← h1]; dsimp only [at_, p4A]; rw [eval_update_linear hP4A_deg]; simp; ring
  have hp4B_ev (t : K) : p4B.eval t = eval (at_ t ∘ lowerInitSub 4) d.Bhat := by
    have h1 : eval (at_ t) P4B = eval (at_ t ∘ lowerInitSub 4) d.Bhat := by
      dsimp only [P4B]; rw [eval_evalZeroVar, eval_rename]
      refine congrArg (fun f ↦ eval f d.Bhat) (funext fun u ↦ ?_)
      dsimp only [Function.comp_apply, at_]
      rw [← (by rw [update_of_ne (by decide : a04V ≠ u5V)]; exact ha04 : update a u5V t a04V = 0), update_eq_self]
    rw [← h1]; dsimp only [at_, p4B]; rw [eval_update_linear hP4B_deg]; simp; ring
  have hp4A_ne : p4A ≠ 0 := nzVar_linear_poly_ne_zero hP4A_deg hnz4A
  have hp4B_ne : p4B ≠ 0 := nzVar_linear_poly_ne_zero hP4B_deg hnz4B
  have hA0_t (t : K) : eval (at_ t ∘ lowerInitSub 0) (topASub Q) = t * eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 3) A') := by
    rw [hA_eq, map_mul, eval_X, Function.comp_apply, show lowerInitSub 0 w12Sub = u5V by decide]
    dsimp only [at_]; rw [update_self]; congr 1
    rw [← eval_rename, eval_update_of_notMem (hnot_u5_L01 0 (Or.inl rfl) A' hA'_not12), eval_rename, eval_evalZeroVar]
    refine congrArg (fun f ↦ eval f A') (funext fun u ↦ ?_)
    by_cases hu : u = w3Sub 3
    · subst hu; rw [update_self, Function.comp_apply, show lowerInitSub 0 (w3Sub 3) = a04V by decide, ha04]
    · rw [update_of_ne hu]
  have hA1_t (t : K) : eval (at_ t ∘ lowerInitSub 1) (topASub Q) = t * eval (a ∘ lowerInitSub 1) A' := by
    rw [hA_eq, map_mul, eval_X, Function.comp_apply, show lowerInitSub 1 w12Sub = u5V by decide]
    dsimp only [at_]; rw [update_self]; congr 1
    rw [← eval_rename, eval_update_of_notMem (hnot_u5_L01 1 (Or.inr rfl) A' hA'_not12), eval_rename]
  let pB0 : Polynomial K := Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) B0) +
    Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) (pderiv w12Sub d.Bhat))
  let pB1 : Polynomial K := Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) B0) +
    Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (pderiv w12Sub d.Bhat))
  have hpB_ev (m : Fin 5) (hm : m = 0 ∨ m = 1) (t : K) :
      eval (at_ t ∘ lowerInitSub m) d.Bhat =
        eval (a ∘ lowerInitSub m) B0 + t * eval (a ∘ lowerInitSub m) (pderiv w12Sub d.Bhat) := by
    have hc : at_ t ∘ lowerInitSub m = update (a ∘ lowerInitSub m) w12Sub t := by
      funext u; dsimp only [Function.comp_apply, at_]
      by_cases hu : u = w12Sub
      · subst hu; rcases hm with rfl | rfl <;>
          (rw [show lowerInitSub _ w12Sub = u5V by decide, update_self, update_self])
      · rcases hm with rfl | rfl <;>
          (rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective _ (he.trans (by decide)))), update_of_ne hu]; rfl)
    rw [hc, eval_update_linear (d.hBhat_deg w12Sub)]
  let pL : Polynomial K :=
    (Polynomial.C (MvPolynomial.eval (upperProf Q a 0) α00) * (Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) A')) -
      Polynomial.C (a a01V * a a14V) * pB1 * Polynomial.C (MvPolynomial.eval (upperProf Q a 0) α10)) *
    pB0 * Polynomial.C (MvPolynomial.eval (upperProf Q a 1) B0)
  let pR : Polynomial K :=
    Polynomial.C (MvPolynomial.eval (upperProf Q a 1) α00) * pB1 * Polynomial.C (MvPolynomial.eval (upperProf Q a 0) d.Bhat) *
    (Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 3) A')))
  have hpLR : pL = pR := by
    refine sub_eq_zero.mp (poly_eq_zero_of_eval_zero_outside _ (Polynomial.X * p4A * p4B)
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hp4A_ne) hp4B_ne) fun t ht ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, hp4A_ev, hp4B_ev] at ht
    have ht_ne := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have h4A_t := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have h4B_t := right_ne_zero_of_mul ht
    have heq := case4A_eps1_eq d hA12 (at_ t)
      (by dsimp only [at_]; rw [update_of_ne (by decide : a04V ≠ u5V)]; exact ha04)
      (by rw [hA0_t]; exact mul_ne_zero ht_ne hA'0_L0)
      (by rw [hA1_t]; exact mul_ne_zero ht_ne hA'_L1)
      (by rw [hat_L23 2 (Or.inl rfl) t]; exact hA2)
      (by rw [hat_L23 3 (Or.inr rfl) t]; exact hA3)
      h4A_t
      (by dsimp only [at_]; rw [update_of_ne (by decide : a01V ≠ u5V)]; exact ha01)
      (by dsimp only [at_]; rw [update_of_ne (by decide : a14V ≠ u5V)]; exact ha14)
      (by dsimp only [at_]; rw [update_of_ne (by decide : a34V ≠ u5V)]; exact ha34)
      h4B_t
    have hα00_not03 : w3Sub 0 ∉ α00.vars ∧ w3Sub 3 ∉ α00.vars :=
      ⟨notMem_vars_evalZeroVar _ _, fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) A' (vars_evalZeroVar_subset _ _ hm)⟩
    rw [hat_U01 0 (Or.inl rfl) α00 hα00_not03.1 hα00_not03.2 t,
      hat_U01 0 (Or.inl rfl) α10 hα10_not.2.1 hα10_not.2.2 t,
      hat_U01 1 (Or.inr rfl) α00 hα00_not03.1 hα00_not03.2 t,
      hat_U01 1 (Or.inr rfl) B0 hB0_not.2.1 hB0_not.2.2 t,
      hat_U01 0 (Or.inl rfl) d.Bhat d.hnot0 d.hnot3 t,
      hA0_t t, hA1_t t, hpB_ev 0 (Or.inl rfl) t, hpB_ev 1 (Or.inr rfl) t] at heq
    dsimp only [at_] at heq
    rw [update_of_ne (by decide : a01V ≠ u5V), update_of_ne (by decide : a14V ≠ u5V)] at heq
    simp only [Polynomial.eval_sub, pL, pR, pB0, pB1, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination heq
  have hc0 := congrArg (Polynomial.eval 0) hpLR
  simp only [pL, pR, pB0, pB1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, zero_mul, mul_zero, add_zero, zero_sub] at hc0
  have hB1_U1_ne : eval (upperProf Q a 1) B0 ≠ 0 := fun h0 ↦ hB1_num (by
    rw [eval_numU01 d (Or.inr rfl) hB0_deg hB0_not.2.1 hB0_not.2.2 a hA2 hA3, h0, mul_zero])
  have hfac : (-(a a01V * a a14V * eval (a ∘ lowerInitSub 1) B0 * eval (a ∘ lowerInitSub 0) B0 *
      eval (upperProf Q a 1) B0)) * eval (upperProf Q a 0) α10 = 0 := by linear_combination hc0
  exact (mul_eq_zero.mp hfac).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha01 ha14) hB0_L1) hB0_L0) hB1_U1_ne))

set_option maxHeartbeats 1600000 in
/-- Step 4A.3: Under Case 4A (`topASub Q = X w12Sub * A'`, `w12Sub ∤ Bhat`),
we have `topASub Q = X w12Sub * α₀` with `α₀ ≠ 0` and `α₀, Bhat ∈ K[V₁₂]` (independent of `w₁₂, y₀, y₃`). -/
private theorem case4A_alpha11_and_Bhat12_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) (hA12 : evalZeroVar w12Sub (topASub Q) = 0)
    (hB12 : evalZeroVar w12Sub d.Bhat ≠ 0) :
    let α0 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (pderiv w12Sub (topASub Q)))
    topASub Q = X w12Sub * α0 ∧ α0 ≠ 0 ∧ pderiv w12Sub d.Bhat = 0 := by
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  set A' := pderiv w12Sub (topASub Q)
  have hA_eq : topASub Q = X w12Sub * A' := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub)
    rwa [hA12, add_zero] at h1
  have hA'_deg : ∀ u : NonTop4, A'.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (hA_deg u)
  set α00 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) A')
  set α10 := pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) A')
  set α01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) A')
  set α11 := pderiv (w3Sub 0) (pderiv (w3Sub 3) A')
  have hα00_ne : α00 ≠ 0 := case4A_alpha00_ne_zero d hA12 hB12
  have hα10 : α10 = 0 := case4A_alpha10_eq_zero d hA12 hB12
  have hα01 : α01 = 0 := by
    have hrev_w12 : revNonTop w12Sub = w12Sub := by decide
    have hA12_rev : evalZeroVar w12Sub (topASub (revDirPoly Q)) = 0 := by
      rw [topASub_revDirPoly' hMA, evalZeroVar_rename_revNonTop, hrev_w12, hA12, map_zero]
    have hB12_rev : evalZeroVar w12Sub d.rev.Bhat ≠ 0 := by
      dsimp only [TopB0Data.rev]; rw [evalZeroVar_rename_revNonTop, hrev_w12]
      exact fun h0 ↦ hB12 (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
    have h1 := case4A_alpha10_eq_zero d.rev hA12_rev hB12_rev
    rw [topASub_revDirPoly' hMA, pderiv_rename_revNonTop, hrev_w12, evalZeroVar_rename_revNonTop,
      revNonTop_w3Sub_3, pderiv_rename_revNonTop, revNonTop_w3Sub_0] at h1
    have h2 := rename_injective revNonTop revNonTop_injective (h1.trans (map_zero _).symm)
    dsimp only [α01]
    rw [evalZeroVar_pderiv (by decide : w3Sub 0 ≠ w3Sub 3) (hA'_deg (w3Sub 3))]
    exact h2
  have hA'_dec : A' = α00 + X (w3Sub 0) * X (w3Sub 3) * α11 := by
    have h3 := eq_X_mul_pderiv_add_evalZeroVar (hA'_deg (w3Sub 3))
    have h0p := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 0) A').trans (hA'_deg _))
    have h0e := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 0) A').trans (hA'_deg _))
    change evalZeroVar (w3Sub 3) A' = X (w3Sub 0) * α10 + α00 at h0e
    change pderiv (w3Sub 3) A' = X (w3Sub 0) * α11 + α01 at h0p
    rw [hα10, mul_zero, zero_add] at h0e
    rw [hα01, add_zero] at h0p
    conv_lhs => rw [h3, h0p, h0e]
    ring
  have hα00_deg : ∀ u : NonTop4, α00.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_evalZeroVar_le _ u _).trans ((degreeOf_evalZeroVar_le _ u _).trans (hA'_deg u))
  have hα00_not : w12Sub ∉ α00.vars ∧ w3Sub 0 ∉ α00.vars ∧ w3Sub 3 ∉ α00.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hm)),
      notMem_vars_evalZeroVar _ _,
      fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) A' (vars_evalZeroVar_subset _ _ hm)⟩
  have hα11_not : w12Sub ∉ α11.vars ∧ w3Sub 0 ∉ α11.vars ∧ w3Sub 3 ∉ α11.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hm)),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA'_deg _)),
      fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA'_deg (w3Sub 3)) (vars_pderiv_sub _ _ hm)⟩
  set B0 := evalZeroVar w12Sub d.Bhat
  have hB0_deg : ∀ u : NonTop4, B0.degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalZeroVar_le w12Sub u _).trans (d.hBhat_deg u)
  have hB0_not : w12Sub ∉ B0.vars ∧ w3Sub 0 ∉ B0.vars ∧ w3Sub 3 ∉ B0.vars :=
    ⟨notMem_vars_evalZeroVar w12Sub _, fun hm ↦ d.hnot0 (vars_evalZeroVar_subset _ _ hm),
      fun hm ↦ d.hnot3 (vars_evalZeroVar_subset _ _ hm)⟩
  have hnot_a04_Lm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (R : MvPolynomial NonTop4 K) :
      a04V ∉ (rename (lowerInitSub m) R).vars := fun hm' ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) R hm')
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2' : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
    rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hnot_a04_L0 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) :
      a04V ∉ (rename (lowerInitSub 0) R).vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) R hm)
    exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
  have hnot_a04_L4 (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) :
      a04V ∉ (rename (lowerInitSub 4) R).vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R hm)
    exact hR ((lowerInitSub_injective 4 (heq.trans (by decide : a04V = lowerInitSub 4 (w3Sub 0)))) ▸ hu)
  let P4A := evalZeroVar a04V (rename (lowerInitSub 4) (topASub Q))
  let P4B := evalZeroVar a04V (rename (lowerInitSub 4) d.Bhat)
  have hP4A_ne : P4A ≠ 0 := by
    have heq : P4A = rename (lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
      have harg : update a a04V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 0) 0 := by
        funext u; dsimp only [Function.comp_apply]
        by_cases hu : u = w3Sub 0
        · subst hu; rw [show lowerInitSub 4 (w3Sub 0) = a04V by decide, update_self, update_self]
        · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne hu]; rfl
      rw [harg, sub_self]
    rw [heq]; exact fun h0 ↦ d.hA_y0_ne (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
  have hP4B_ne : P4B ≠ 0 := by
    dsimp only [P4B]; rw [evalZeroVar_eq_self_of_notMem_vars (hnot_a04_L4 _ d.hnot0)]
    exact fun h0 ↦ d.hBhat_ne (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
  have hren (m : Fin 5) (R : MvPolynomial NonTop4 K) (hR : R ≠ 0) : rename (lowerInitSub m) R ≠ 0 :=
    fun h0 ↦ hR (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 d.hyp).1
  have hnz0 (P : MvPolynomial (InitialVertex 4) K) (hP : P ≠ 0) (hnot : a04V ∉ P.vars) :
      evalZeroVar a04V P ≠ 0 := by rw [evalZeroVar_eq_self_of_notMem_vars hnot]; exact hP
  have hnz_num (r : Fin 5) (hr : r = 0 ∨ r = 1) (F : MvPolynomial NonTop4 K) (hFne : F ≠ 0)
      (hFdeg : ∀ u, F.degreeOf u ≤ 1) (hFw : w12Sub ∉ F.vars) (hFy0 : w3Sub 0 ∉ F.vars) (hFy3 : w3Sub 3 ∉ F.vars) :
      evalZeroVar a04V (numU01 (Q := Q) r F) ≠ 0 := by
    obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 d hr hFne hFdeg hFw hFy0 hFy3 (S₀ := {a04V})
      (fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw))
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have hupd : update a₀ a04V 0 = a₀ := by rw [← ha₀ a04V (Finset.mem_singleton_self _), update_eq_self]
    rw [map_zero, eval_evalZeroVar, hupd] at this
    exact hne this
  -- **Part 1:** Prove `α11 = 0` by varying `t := a a01V` in `case4A_eps1_eq` on `{a a04V = 0}`!
  have hα11 : α11 = 0 := by
    let G11 : MvPolynomial (InitialVertex 4) K :=
      X u5V * X a14V * X a34V *
      rename (lowerInitSub 0) α00 * rename (lowerInitSub 1) α00 *
      rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
      P4A * P4B * rename (lowerInitSub 0) d.Bhat *
      numU01 (Q := Q) 0 α00 * numU01 (Q := Q) 1 B0
    have hG11_ne : evalZeroVar a04V G11 ≠ 0 := by
      dsimp only [G11]; simp only [evalZeroVar_mul]
      have hX (w : InitialVertex 4) (hw : w ≠ a04V) : evalZeroVar a04V (X w : MvPolynomial (InitialVertex 4) K) ≠ 0 :=
        hnz0 _ (X_ne_zero w) (by simp [MvPolynomial.vars_X, hw.symm])
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hX u5V (by decide)) (hX a14V (by decide))) (hX a34V (by decide)))
        (hnz0 _ (hren 0 _ hα00_ne) (hnot_a04_L0 _ hα00_not.2.2)))
        (hnz0 _ (hren 1 _ hα00_ne) (hnot_a04_Lm 1 (Or.inl rfl) _)))
        (hnz0 _ (hren 2 _ hA_ne) (hnot_a04_Lm 2 (Or.inr (Or.inl rfl)) _)))
        (hnz0 _ (hren 3 _ hA_ne) (hnot_a04_Lm 3 (Or.inr (Or.inr rfl)) _)))
        (hnz0 _ hP4A_ne (notMem_vars_evalZeroVar _ _)))
        (hnz0 _ hP4B_ne (notMem_vars_evalZeroVar _ _)))
        (hnz0 _ (hren 0 _ d.hBhat_ne) (hnot_a04_L0 _ d.hnot3)))
        (hnz_num 0 (Or.inl rfl) α00 hα00_ne hα00_deg hα00_not.1 hα00_not.2.1 hα00_not.2.2))
        (hnz_num 1 (Or.inr rfl) B0 hB12 hB0_deg hB0_not.1 hB0_not.2.1 hB0_not.2.2)
    have hren0 : evalZeroVar a04V (rename (lowerInitSub 1) α11) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG11_ne fun a₀ ha₀G ↦ ?_
      let a : InitialData 4 K := update a₀ a04V 0
      have ha04 : a a04V = 0 := update_self _ _ _
      have haG : eval a G11 ≠ 0 := by rwa [eval_evalZeroVar] at ha₀G
      dsimp only [G11] at haG; simp only [map_mul, eval_X, eval_rename] at haG
      have hB0_U1_num := right_ne_zero_of_mul haG; have h11 := left_ne_zero_of_mul haG
      have hα00_U0_num := right_ne_zero_of_mul h11; have h10 := left_ne_zero_of_mul h11
      have hBL0 := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
      have hBL4' := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
      have hA4' := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
      have hA3 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
      have hA2 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
      have hα00_L1 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
      have hα00_L0 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
      have ha34 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
      have ha14 := right_ne_zero_of_mul h2
      have hu5 := left_ne_zero_of_mul h2
      have hupd04 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
      have hA4 : eval (a ∘ lowerInitSub 4) (topASub Q) ≠ 0 := by
        dsimp only [P4A] at hA4'; rwa [eval_evalZeroVar, hupd04, eval_rename] at hA4'
      have hBL4 : eval (a ∘ lowerInitSub 4) d.Bhat ≠ 0 := by
        dsimp only [P4B] at hBL4'; rwa [eval_evalZeroVar, hupd04, eval_rename] at hBL4'
      -- Vary `t := a a01V`!
      let at_ (t : K) : InitialData 4 K := update a a01V t
      have hat_Lm (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (t : K) : at_ t ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
        dsimp only [Function.comp_apply, at_]; rw [update_of_ne]; intro heq
        have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2' : a01V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
        rw [h1, h2'] at this; exact Bool.false_ne_true this
      have hat_L01_not0 (m : Fin 5) (hm : m = 0 ∨ m = 1) (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) (t : K) :
          eval (at_ t ∘ lowerInitSub m) R = eval (a ∘ lowerInitSub m) R := by
        rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hmem ↦ ?_) _ _
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) R hmem)
        rcases hm with rfl | rfl
        · exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
        · exact hR ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
      have hat_U01 (r : Fin 5) (hr : r = 0 ∨ r = 1) (R : MvPolynomial NonTop4 K)
          (hRy0 : w3Sub 0 ∉ R.vars) (hRy3 : w3Sub 3 ∉ R.vars) (t : K) :
          eval (upperProf Q (at_ t) r) R = eval (upperProf Q a r) R := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hlt := upperInitMap_weight_lt4 r u hw
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
          dsimp only [at_]; rw [update_of_ne]; intro heq
          have hu' : upperInitMap r u = a01V := (upperInitMap_val_of_le2 r u hw).trans heq
          have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide) r u hw
          have h2' : a01V.1 r = false := by rcases hr with rfl | rfl <;> decide
          rw [hu', h2'] at h1; exact Bool.false_ne_true h1
        · have hw3 : Cube.weight u.1 = 3 := by
            have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
          have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
            v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
          rcases hmem with rfl | rfl | rfl | rfl
          · exact absurd hu hRy0
          · rcases hr with rfl | rfl
            · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_Lm 2 (Or.inl rfl) t]
            · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_Lm 2 (Or.inl rfl) t]
          · rcases hr with rfl | rfl
            · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_Lm 3 (Or.inr (Or.inl rfl)) t]
            · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_Lm 3 (Or.inr (Or.inl rfl)) t]
          · exact absurd hu hRy3
      have hA0_t (t : K) : eval (at_ t ∘ lowerInitSub 0) (topASub Q) = a u5V * eval (a ∘ lowerInitSub 0) α00 := by
        rw [hA_eq, hA'_dec, map_mul, map_add, map_mul, map_mul, eval_X, eval_X, eval_X,
          Function.comp_apply, Function.comp_apply, Function.comp_apply,
          show lowerInitSub 0 w12Sub = u5V by decide, show lowerInitSub 0 (w3Sub 3) = a04V by decide]
        dsimp only [at_]
        rw [update_of_ne (by decide : u5V ≠ a01V), update_of_ne (by decide : a04V ≠ a01V), ha04,
          hat_L01_not0 0 (Or.inl rfl) α00 hα00_not.2.1 t]; ring
      let pA1 : Polynomial K := Polynomial.C (a u5V * MvPolynomial.eval (a ∘ lowerInitSub 1) α00) +
        Polynomial.X * Polynomial.C (a u5V * a a14V * MvPolynomial.eval (a ∘ lowerInitSub 1) α11)
      have hpA1_ev (t : K) : pA1.eval t = eval (at_ t ∘ lowerInitSub 1) (topASub Q) := by
        rw [hA_eq, hA'_dec, map_mul, map_add, map_mul, map_mul, eval_X, eval_X, eval_X,
          Function.comp_apply, Function.comp_apply, Function.comp_apply,
          show lowerInitSub 1 w12Sub = u5V by decide, show lowerInitSub 1 (w3Sub 0) = a01V by decide,
          show lowerInitSub 1 (w3Sub 3) = a14V by decide]
        dsimp only [at_, pA1]
        rw [update_of_ne (by decide : u5V ≠ a01V), update_self, update_of_ne (by decide : a14V ≠ a01V),
          hat_L01_not0 1 (Or.inr rfl) α00 hα00_not.2.1 t, hat_L01_not0 1 (Or.inr rfl) α11 hα11_not.2.1 t]
        simp; ring
      have hpA1_ne : pA1 ≠ 0 := fun h0 ↦ by
        have := congrArg (Polynomial.eval 0) h0
        simp only [pA1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          zero_mul, add_zero, Polynomial.eval_zero] at this
        exact mul_ne_zero hu5 hα00_L1 this
      let pL : Polynomial K := Polynomial.C (MvPolynomial.eval (upperProf Q a 0) α00) * pA1 *
        Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat * MvPolynomial.eval (upperProf Q a 1) B0)
      let pR : Polynomial K := Polynomial.C (MvPolynomial.eval (upperProf Q a 1) α00 * MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat *
        MvPolynomial.eval (upperProf Q a 0) d.Bhat * (a u5V * MvPolynomial.eval (a ∘ lowerInitSub 0) α00))
      have hpLR : pL = pR := by
        refine sub_eq_zero.mp (poly_eq_zero_of_eval_zero_outside _ (Polynomial.X * pA1)
          (mul_ne_zero Polynomial.X_ne_zero hpA1_ne) fun t ht ↦ ?_)
        simp only [Polynomial.eval_mul, Polynomial.eval_X, hpA1_ev] at ht
        have heq := case4A_eps1_eq d hA12 (at_ t)
          (by dsimp only [at_]; rw [update_of_ne (by decide : a04V ≠ a01V)]; exact ha04)
          (by rw [hA0_t]; exact mul_ne_zero hu5 hα00_L0) (right_ne_zero_of_mul ht)
          (by rw [hat_Lm 2 (Or.inl rfl) t]; exact hA2) (by rw [hat_Lm 3 (Or.inr (Or.inl rfl)) t]; exact hA3)
          (by rw [hat_Lm 4 (Or.inr (Or.inr rfl)) t]; exact hA4)
          (by dsimp only [at_]; rw [update_self]; exact left_ne_zero_of_mul ht)
          (by dsimp only [at_]; rw [update_of_ne (by decide : a14V ≠ a01V)]; exact ha14)
          (by dsimp only [at_]; rw [update_of_ne (by decide : a34V ≠ a01V)]; exact ha34)
          (by rw [hat_Lm 4 (Or.inr (Or.inr rfl)) t]; exact hBL4)
        change (eval (upperProf Q (at_ t) 0) α00 * eval (at_ t ∘ lowerInitSub 1) (topASub Q) -
            at_ t a01V * at_ t a14V * eval (at_ t ∘ lowerInitSub 1) d.Bhat * eval (upperProf Q (at_ t) 0) α10) *
            eval (at_ t ∘ lowerInitSub 0) d.Bhat * eval (upperProf Q (at_ t) 1) B0 =
          eval (upperProf Q (at_ t) 1) α00 * eval (at_ t ∘ lowerInitSub 1) d.Bhat *
            eval (upperProf Q (at_ t) 0) d.Bhat * eval (at_ t ∘ lowerInitSub 0) (topASub Q) at heq
        rw [hα10, map_zero, mul_zero, sub_zero,
          hat_U01 0 (Or.inl rfl) α00 hα00_not.2.1 hα00_not.2.2 t,
          hat_U01 1 (Or.inr rfl) α00 hα00_not.2.1 hα00_not.2.2 t,
          hat_U01 1 (Or.inr rfl) B0 hB0_not.2.1 hB0_not.2.2 t,
          hat_U01 0 (Or.inl rfl) d.Bhat d.hnot0 d.hnot3 t,
          hat_L01_not0 0 (Or.inl rfl) d.Bhat d.hnot0 t,
          hat_L01_not0 1 (Or.inr rfl) d.Bhat d.hnot0 t,
          hA0_t t, ← hpA1_ev t] at heq
        simp only [Polynomial.eval_sub, pL, pR, Polynomial.eval_mul, Polynomial.eval_C]
        linear_combination heq
      have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpLR
      have hL1 : pL.coeff 1 = eval (upperProf Q a 0) α00 * (a u5V * a a14V * eval (a ∘ lowerInitSub 1) α11) *
          (eval (a ∘ lowerInitSub 0) d.Bhat * eval (upperProf Q a 1) B0) := by
        have hre : pL = Polynomial.C (MvPolynomial.eval (upperProf Q a 0) α00 * (a u5V * MvPolynomial.eval (a ∘ lowerInitSub 1) α00) *
              (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat * MvPolynomial.eval (upperProf Q a 1) B0)) +
            Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a 0) α00 * (a u5V * a a14V * MvPolynomial.eval (a ∘ lowerInitSub 1) α11) *
              (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat * MvPolynomial.eval (upperProf Q a 1) B0)) := by
          dsimp only [pL, pA1]; simp only [map_mul]; ring
        rw [hre, Polynomial.coeff_add, Polynomial.coeff_C, if_neg one_ne_zero, zero_add,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
      have hR1 : pR.coeff 1 = 0 := by dsimp only [pR]; rw [Polynomial.coeff_C, if_neg one_ne_zero]
      rw [hL1, hR1] at hc1
      have hα00_U0_ne : eval (upperProf Q a 0) α00 ≠ 0 := fun h0 ↦ hα00_U0_num (by
        rw [eval_numU01 d (Or.inl rfl) hα00_deg hα00_not.2.1 hα00_not.2.2 a hA2 hA3, h0, mul_zero])
      have hB0_U1_ne : eval (upperProf Q a 1) B0 ≠ 0 := fun h0 ↦ hB0_U1_num (by
        rw [eval_numU01 d (Or.inr rfl) hB0_deg hB0_not.2.1 hB0_not.2.2 a hA2 hA3, h0, mul_zero])
      have hfac : (eval (upperProf Q a 0) α00 * a u5V * a a14V * eval (a ∘ lowerInitSub 0) d.Bhat *
          eval (upperProf Q a 1) B0) * eval (a ∘ lowerInitSub 1) α11 = 0 := by linear_combination hc1
      have h11_0 := (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα00_U0_ne hu5) ha14) hBL0) hB0_U1_ne)
      rw [eval_evalZeroVar, eval_rename]; exact h11_0
    rw [evalZeroVar_eq_self_of_notMem_vars (hnot_a04_Lm 1 (Or.inl rfl) α11)] at hren0
    exact rename_injective _ (lowerInitSub_injective 1) (hren0.trans (map_zero _).symm)
  have hA_clean : topASub Q = X w12Sub * α00 := by
    rw [hA_eq, hA'_dec, hα11, mul_zero, add_zero]
  -- **Part 2:** Prove `pderiv w12Sub d.Bhat = 0` by varying `t := a a14V` in `case4A_eps1_eq` on `{a a04V = 0}`!
  set B1 := pderiv w12Sub d.Bhat
  have hB1_deg : ∀ u : NonTop4, B1.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (d.hBhat_deg u)
  have hB1_not : w12Sub ∉ B1.vars ∧ w3Sub 0 ∉ B1.vars ∧ w3Sub 3 ∉ B1.vars :=
    ⟨notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg w12Sub),
      fun hm ↦ d.hnot0 (vars_pderiv_sub _ _ hm), fun hm ↦ d.hnot3 (vars_pderiv_sub _ _ hm)⟩
  have hP4A_deg14 : P4A.degreeOf a14V ≤ 1 := by
    refine (degreeOf_evalZeroVar_le a04V a14V _).trans ?_
    rw [show a14V = lowerInitSub 4 (w3Sub 1) by decide,
      degreeOf_rename_of_injective (lowerInitSub_injective 4)]
    exact hA_deg _
  have hP4B_deg14 : P4B.degreeOf a14V ≤ 1 := by
    refine (degreeOf_evalZeroVar_le a04V a14V _).trans ?_
    rw [show a14V = lowerInitSub 4 (w3Sub 1) by decide,
      degreeOf_rename_of_injective (lowerInitSub_injective 4)]
    exact d.hBhat_deg _
  let G14 : MvPolynomial (InitialVertex 4) K :=
    X u5V * X a01V * X a34V *
    rename (lowerInitSub 0) α00 * rename (lowerInitSub 1) α00 *
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    nzVar a14V P4A * nzVar a14V P4B *
    rename (lowerInitSub 1) d.Bhat * numU01 (Q := Q) 1 α00
  have hG14_ex : ∃ a : InitialData 4 K, (∀ w ∈ ({a04V} : Finset (InitialVertex 4)), a w = 0) ∧ eval a G14 ≠ 0 := by
    have hG0_ne : evalZeroVar a04V G14 ≠ 0 := by
      dsimp only [G14]; simp only [evalZeroVar_mul]
      have hX (w : InitialVertex 4) (hw : w ≠ a04V) : evalZeroVar a04V (X w : MvPolynomial (InitialVertex 4) K) ≠ 0 :=
        hnz0 _ (X_ne_zero w) (by simp [MvPolynomial.vars_X, hw.symm])
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hX u5V (by decide)) (hX a01V (by decide))) (hX a34V (by decide)))
        (hnz0 _ (hren 0 _ hα00_ne) (hnot_a04_L0 _ hα00_not.2.2)))
        (hnz0 _ (hren 1 _ hα00_ne) (hnot_a04_Lm 1 (Or.inl rfl) _)))
        (hnz0 _ (hren 2 _ hA_ne) (hnot_a04_Lm 2 (Or.inr (Or.inl rfl)) _)))
        (hnz0 _ (hren 3 _ hA_ne) (hnot_a04_Lm 3 (Or.inr (Or.inr rfl)) _)))
        (hnz0 _ (nzVar_ne_zero hP4A_ne hP4A_deg14) (fun hm ↦ notMem_vars_evalZeroVar a04V _ (nzVar_vars_subset a14V P4A hm))))
        (hnz0 _ (nzVar_ne_zero hP4B_ne hP4B_deg14) (fun hm ↦ notMem_vars_evalZeroVar a04V _ (nzVar_vars_subset a14V P4B hm))))
        (hnz0 _ (hren 1 _ d.hBhat_ne) (hnot_a04_Lm 1 (Or.inl rfl) _)))
        (hnz_num 1 (Or.inr rfl) α00 hα00_ne hα00_deg hα00_not.1 hα00_not.2.1 hα00_not.2.2)
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG0_ne
    exact ⟨update a₀ a04V 0, fun w hw ↦ by rw [Finset.mem_singleton.mp hw, update_self], by rwa [eval_evalZeroVar] at ha₀⟩
  have hB1_zero : B1 = 0 := by
    refine eq_zero_of_eval_upperProf_zero_V12 d (Or.inl rfl) hB1_deg hB1_not.1 hB1_not.2.1 hB1_not.2.2
      (S₀ := {a04V}) (fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw)) hG14_ex fun a haS0 haG ↦ ?_
    have ha04 : a a04V = 0 := haS0 a04V (Finset.mem_singleton_self _)
    dsimp only [G14] at haG; simp only [map_mul, eval_X, eval_rename] at haG
    have hα00_U1_num := right_ne_zero_of_mul haG; have h10 := left_ne_zero_of_mul haG
    have hBL1 := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
    have hnz4B := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
    have hnz4A := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
    have hA3 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
    have hA2 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
    have hα00_L1 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
    have hα00_L0 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
    have ha34 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
    have ha01 := right_ne_zero_of_mul h2
    have hu5 := left_ne_zero_of_mul h2
    let at_ (t : K) : InitialData 4 K := update a a14V t
    have hat_Lm (m : Fin 5) (hm : m = 0 ∨ m = 2 ∨ m = 3) (t : K) : at_ t ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
      dsimp only [Function.comp_apply, at_]; rw [update_of_ne]; intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a14V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
      rw [h1, h2'] at this; exact Bool.false_ne_true this
    have hat_L1_not3 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) (t : K) :
        eval (at_ t ∘ lowerInitSub 1) R = eval (a ∘ lowerInitSub 1) R := by
      rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hmem ↦ ?_) _ _
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) R hmem)
      exact hR ((lowerInitSub_injective 1 (heq.trans (by decide : a14V = lowerInitSub 1 (w3Sub 3)))) ▸ hu)
    have hat_U01 (r : Fin 5) (hr : r = 0 ∨ r = 1) (R : MvPolynomial NonTop4 K)
        (hRw : w12Sub ∉ R.vars) (hRy0 : w3Sub 0 ∉ R.vars) (hRy3 : w3Sub 3 ∉ R.vars) (t : K) :
        eval (upperProf Q (at_ t) r) R = eval (upperProf Q a r) R := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 r u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
        dsimp only [at_]; rw [update_of_ne]; intro heq
        have hu' : upperInitMap r u = a14V := (upperInitMap_val_of_le2 r u hw).trans heq
        rcases hr with rfl | rfl
        · exact hRw ((upperInitMap_inj_on_le2 0 u w12Sub hw (by decide) (hu'.trans (by decide : a14V = upperInitMap 0 w12Sub))) ▸ hu)
        · have h1 := upperInitMap_bit_self 1 u hw
          have h2' : a14V.1 1 = false := by decide
          rw [hu', h2'] at h1; exact Bool.false_ne_true h1
      · have hw3 : Cube.weight u.1 = 3 := by
          have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
        have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu hRy0
        · rcases hr with rfl | rfl
          · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_Lm 2 (Or.inr (Or.inl rfl)) t]
          · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_Lm 2 (Or.inr (Or.inl rfl)) t]
        · rcases hr with rfl | rfl
          · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_Lm 3 (Or.inr (Or.inr rfl)) t]
          · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_Lm 3 (Or.inr (Or.inr rfl)) t]
        · exact absurd hu hRy3
    let p4A : Polynomial K := Polynomial.C (MvPolynomial.eval a (evalZeroVar a14V P4A)) + Polynomial.X * Polynomial.C (MvPolynomial.eval a (pderiv a14V P4A))
    let p4B : Polynomial K := Polynomial.C (MvPolynomial.eval a (evalZeroVar a14V P4B)) + Polynomial.X * Polynomial.C (MvPolynomial.eval a (pderiv a14V P4B))
    have hp4A_ev (t : K) : p4A.eval t = eval (at_ t ∘ lowerInitSub 4) (topASub Q) := by
      have h1 : eval (at_ t) P4A = eval (at_ t ∘ lowerInitSub 4) (topASub Q) := by
        dsimp only [P4A]; rw [eval_evalZeroVar, eval_rename]
        refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
        dsimp only [Function.comp_apply, at_]
        rw [← (by rw [update_of_ne (by decide : a04V ≠ a14V)]; exact ha04 : update a a14V t a04V = 0), update_eq_self]
      rw [← h1]; dsimp only [at_, p4A]; rw [eval_update_linear hP4A_deg14]; simp; ring
    have hp4B_ev (t : K) : p4B.eval t = eval (at_ t ∘ lowerInitSub 4) d.Bhat := by
      have h1 : eval (at_ t) P4B = eval (at_ t ∘ lowerInitSub 4) d.Bhat := by
        dsimp only [P4B]; rw [eval_evalZeroVar, eval_rename]
        refine congrArg (fun f ↦ eval f d.Bhat) (funext fun u ↦ ?_)
        dsimp only [Function.comp_apply, at_]
        rw [← (by rw [update_of_ne (by decide : a04V ≠ a14V)]; exact ha04 : update a a14V t a04V = 0), update_eq_self]
      rw [← h1]; dsimp only [at_, p4B]; rw [eval_update_linear hP4B_deg14]; simp; ring
    have hA0_eq : eval (a ∘ lowerInitSub 0) (topASub Q) = a u5V * eval (a ∘ lowerInitSub 0) α00 := by
      rw [hA_clean, map_mul, eval_X, Function.comp_apply, show lowerInitSub 0 w12Sub = u5V by decide]
    have hA1_t (t : K) : eval (at_ t ∘ lowerInitSub 1) (topASub Q) = a u5V * eval (a ∘ lowerInitSub 1) α00 := by
      rw [hA_clean, map_mul, eval_X, Function.comp_apply, show lowerInitSub 1 w12Sub = u5V by decide]
      dsimp only [at_]; rw [update_of_ne (by decide : u5V ≠ a14V), hat_L1_not3 α00 hα00_not.2.2 t]
    let pBU0 : Polynomial K := Polynomial.C (MvPolynomial.eval (upperProf Q a 0) B0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a 0) B1)
    have hpBU0_ev (t : K) : pBU0.eval t = eval (upperProf Q (at_ t) 0) d.Bhat := by
      have hdec := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub)
      conv_rhs => rw [hdec]
      rw [map_add, map_mul, eval_X]
      have hlt := upperInitMap_weight_lt4 0 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt, show (⟨Fin.insertNth 0 true w12Sub.1, hlt⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide]
      dsimp only [at_, pBU0]; rw [update_self,
        hat_U01 0 (Or.inl rfl) B0 hB0_not.1 hB0_not.2.1 hB0_not.2.2 t,
        hat_U01 0 (Or.inl rfl) B1 hB1_not.1 hB1_not.2.1 hB1_not.2.2 t]
      simp; ring
    let pL : Polynomial K := Polynomial.C (MvPolynomial.eval (upperProf Q a 0) α00 * (a u5V * MvPolynomial.eval (a ∘ lowerInitSub 1) α00) *
      MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat * MvPolynomial.eval (upperProf Q a 1) B0)
    let pR : Polynomial K := Polynomial.C (MvPolynomial.eval (upperProf Q a 1) α00 * MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat *
      MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q)) * pBU0
    have hpLR : pL = pR := by
      refine sub_eq_zero.mp (poly_eq_zero_of_eval_zero_outside _ (Polynomial.X * p4A * p4B)
        (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (nzVar_linear_poly_ne_zero hP4A_deg14 hnz4A))
          (nzVar_linear_poly_ne_zero hP4B_deg14 hnz4B)) fun t ht ↦ ?_)
      simp only [Polynomial.eval_mul, Polynomial.eval_X, hp4A_ev, hp4B_ev] at ht
      have heq := case4A_eps1_eq d hA12 (at_ t)
        (by dsimp only [at_]; rw [update_of_ne (by decide : a04V ≠ a14V)]; exact ha04)
        (by rw [hat_Lm 0 (Or.inl rfl) t, hA0_eq]; exact mul_ne_zero hu5 hα00_L0)
        (by rw [hA1_t]; exact mul_ne_zero hu5 hα00_L1)
        (by rw [hat_Lm 2 (Or.inr (Or.inl rfl)) t]; exact hA2)
        (by rw [hat_Lm 3 (Or.inr (Or.inr rfl)) t]; exact hA3)
        (right_ne_zero_of_mul (left_ne_zero_of_mul ht))
        (by dsimp only [at_]; rw [update_of_ne (by decide : a01V ≠ a14V)]; exact ha01)
        (by dsimp only [at_]; rw [update_self]; exact left_ne_zero_of_mul (left_ne_zero_of_mul ht))
        (by dsimp only [at_]; rw [update_of_ne (by decide : a34V ≠ a14V)]; exact ha34)
        (right_ne_zero_of_mul ht)
      change (eval (upperProf Q (at_ t) 0) α00 * eval (at_ t ∘ lowerInitSub 1) (topASub Q) -
          at_ t a01V * at_ t a14V * eval (at_ t ∘ lowerInitSub 1) d.Bhat * eval (upperProf Q (at_ t) 0) α10) *
          eval (at_ t ∘ lowerInitSub 0) d.Bhat * eval (upperProf Q (at_ t) 1) B0 =
        eval (upperProf Q (at_ t) 1) α00 * eval (at_ t ∘ lowerInitSub 1) d.Bhat *
          eval (upperProf Q (at_ t) 0) d.Bhat * eval (at_ t ∘ lowerInitSub 0) (topASub Q) at heq
      rw [hα10, map_zero, mul_zero, sub_zero,
        hat_U01 0 (Or.inl rfl) α00 hα00_not.1 hα00_not.2.1 hα00_not.2.2 t,
        hat_U01 1 (Or.inr rfl) α00 hα00_not.1 hα00_not.2.1 hα00_not.2.2 t,
        hat_U01 1 (Or.inr rfl) B0 hB0_not.1 hB0_not.2.1 hB0_not.2.2 t,
        hat_Lm 0 (Or.inl rfl) t, hat_L1_not3 d.Bhat d.hnot3 t, hA1_t t, ← hpBU0_ev t] at heq
      simp only [Polynomial.eval_sub, pL, pR, Polynomial.eval_mul, Polynomial.eval_C]
      linear_combination heq
    have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpLR
    have hL1 : pL.coeff 1 = 0 := by dsimp only [pL]; rw [Polynomial.coeff_C, if_neg one_ne_zero]
    have hR1 : pR.coeff 1 = eval (upperProf Q a 1) α00 * eval (a ∘ lowerInitSub 1) d.Bhat *
        eval (a ∘ lowerInitSub 0) (topASub Q) * eval (upperProf Q a 0) B1 := by
      have hre : pR = Polynomial.C (MvPolynomial.eval (upperProf Q a 1) α00 * MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat *
            MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q) * MvPolynomial.eval (upperProf Q a 0) B0) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a 1) α00 * MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat *
            MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q) * MvPolynomial.eval (upperProf Q a 0) B1) := by
        dsimp only [pR, pBU0]; simp only [map_mul]; ring
      rw [hre, Polynomial.coeff_add, Polynomial.coeff_C, if_neg one_ne_zero, zero_add,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
    rw [hL1, hR1] at hc1
    have hα00_U1_ne : eval (upperProf Q a 1) α00 ≠ 0 := fun h0 ↦ hα00_U1_num (by
      rw [eval_numU01 d (Or.inr rfl) hα00_deg hα00_not.2.1 hα00_not.2.2 a hA2 hA3, h0, mul_zero])
    exact (mul_eq_zero.mp hc1.symm).resolve_left
      (mul_ne_zero (mul_ne_zero hα00_U1_ne hBL1) (by rw [hA0_eq]; exact mul_ne_zero hu5 hα00_L0))
  exact ⟨hA_clean, hα00_ne, hB1_zero⟩

/-- Helper (Step 4A.4a): cross identity `(4.6)` when `topASub Q = X w12Sub * α0`. -/
private theorem case4A_h46 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {α0 : MvPolynomial NonTop4 K}
    (hA_eq : topASub Q = X w12Sub * α0)
    (a : InitialData 4 K) (ha04 : a a04V ≠ 0) (ha01 : a a01V ≠ 0) (ha34 : a a34V ≠ 0)
    (hA : ∀ m : Fin 5, eval (a ∘ lowerInitSub m) (topASub Q) ≠ 0)
    (hB0 : eval (a ∘ lowerInitSub 0) d.Bhat ≠ 0) (hB4 : eval (a ∘ lowerInitSub 4) d.Bhat ≠ 0) :
    eval (upperProf Q a 2) d.Bhat * eval (upperProf Q a 1) α0 -
      eval (upperProf Q a 2) α0 * eval (upperProf Q a 1) d.Bhat = 0 := by
  have hz0 : lowerZ Q id a 0 ≠ 0 := by
    rw [(lowerZ_eq_4_0 d a).1]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha01 ha04) hB0)) (hA 0)
  have hz4 : lowerZ Q id a 4 ≠ 0 := by
    rw [(lowerZ_eq_4_0 d a).2.2.2.2]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha04 ha34) hB4)) (hA 4)
  have hcr := cross_U1_U2_4_2 d a hA hz0 hz4
  have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
  have hlt2 := upperInitMap_weight_lt4 2 w12Sub (by decide)
  have hA1 : eval (upperProf Q a 1) (topASub Q) = a a04V * eval (upperProf Q a 1) α0 := by
    rw [hA_eq, map_mul, eval_X, upperProf_of_lt _ _ _ _ hlt1,
      show (⟨Fin.insertNth 1 true w12Sub.1, hlt1⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide]
  have hA2 : eval (upperProf Q a 2) (topASub Q) = a a04V * eval (upperProf Q a 2) α0 := by
    rw [hA_eq, map_mul, eval_X, upperProf_of_lt _ _ _ _ hlt2,
      show (⟨Fin.insertNth 2 true w12Sub.1, hlt2⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide]
  rw [hA1, hA2] at hcr
  exact (mul_eq_zero.mp (show
    a a04V * (eval (upperProf Q a 2) d.Bhat * eval (upperProf Q a 1) α0 -
      eval (upperProf Q a 2) α0 * eval (upperProf Q a 1) d.Bhat) = 0 by linear_combination -hcr)).resolve_left ha04

set_option maxHeartbeats 800000 in
/-- Helper (Step 4A.4b): pure trivariate monomial extraction for the 14 + 1 Case 4A relations. -/
private theorem case4A_P3_coeffs {Dval : Bool → Bool → Bool → Bool → K} {A1 B1 : K}
    (hA1 : A1 ≠ 0) (hB1 : B1 ≠ 0)
    (hP3_zero : (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
      C (Dval b0 b1 b2 b3) *
        (if b3 then C (-B1) * X 0 * X 1 else C A1 * X 2) *
        (if b0 then X 0 else 1) * (if b1 then X 1 else 1) * (if b2 then X 2 else 1) :
      MvPolynomial (Fin 3) K) = 0) :
    (∀ b0 b1 b2 b3 : Bool, (b0, b1, b2, b3) ≠ (true, true, false, false) →
      (b0, b1, b2, b3) ≠ (false, false, true, true) → Dval b0 b1 b2 b3 = 0) ∧
    A1 * Dval true true false false = B1 * Dval false false true true := by
  let P3 : MvPolynomial (Fin 3) K :=
    ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
      C (Dval b0 b1 b2 b3) *
        (if b3 then C (-B1) * X 0 * X 1 else C A1 * X 2) *
        (if b0 then X 0 else 1) * (if b1 then X 1 else 1) * (if b2 then X 2 else 1)
  let mono3 (b0 b1 b2 b3 : Bool) : Fin 3 →₀ ℕ :=
    Finsupp.single 0 ((if b0 then 1 else 0) + (if b3 then 1 else 0)) +
    Finsupp.single 1 ((if b1 then 1 else 0) + (if b3 then 1 else 0)) +
    Finsupp.single 2 ((if b2 then 1 else 0) + (if b3 then 0 else 1))
  have hcoeff_P3 (m : Fin 3 →₀ ℕ) :
      P3.coeff m = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        if mono3 b0 b1 b2 b3 = m then Dval b0 b1 b2 b3 * (if b3 then -B1 else A1) else 0 := by
    simp only [P3, coeff_sum]
    refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦
      Finset.sum_congr rfl fun b2 _ ↦ Finset.sum_congr rfl fun b3 _ ↦ ?_
    have hmon : C (Dval b0 b1 b2 b3) *
          (if b3 then C (-B1) * X 0 * X 1 else C A1 * X 2) *
          (if b0 then X 0 else 1) * (if b1 then X 1 else 1) * (if b2 then X 2 else 1) =
        MvPolynomial.monomial (mono3 b0 b1 b2 b3) (Dval b0 b1 b2 b3 * (if b3 then -B1 else A1)) := by
      have hX0 : (X 0 : MvPolynomial (Fin 3) K) = MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
      have hX1 : (X 1 : MvPolynomial (Fin 3) K) = MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
      have hX2 : (X 2 : MvPolynomial (Fin 3) K) = MvPolynomial.monomial (Finsupp.single 2 1) 1 := rfl
      have h1 : (1 : MvPolynomial (Fin 3) K) = MvPolynomial.monomial 0 1 :=
        (MvPolynomial.C_1 (R := K)).symm.trans (congrFun MvPolynomial.monomial_zero' 1)
      have hfac (i : Fin 3) (b : Bool) : (if b then (X i : MvPolynomial (Fin 3) K) else 1) =
          MvPolynomial.monomial (Finsupp.single i (if b then 1 else 0)) 1 := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Finsupp.single_zero, h1]
        · simp only [↓reduceIte]; rfl
      have hfac3 : (if b3 then (C (-B1) * X 0 * X 1 : MvPolynomial (Fin 3) K) else C A1 * X 2) =
          MvPolynomial.monomial (Finsupp.single 0 (if b3 then 1 else 0) +
            Finsupp.single 1 (if b3 then 1 else 0) + Finsupp.single 2 (if b3 then 0 else 1))
            (if b3 then -B1 else A1) := by
        cases b3
        · simp only [Bool.false_eq_true, ↓reduceIte, Finsupp.single_zero, add_zero, zero_add]
          rw [MvPolynomial.C_apply, hX2, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
        · simp only [↓reduceIte, Finsupp.single_zero, add_zero]
          rw [MvPolynomial.C_apply, hX0, hX1, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            zero_add, mul_one, mul_one]
      rw [hfac3, hfac 0 b0, hfac 1 b1, hfac 2 b2, MvPolynomial.C_apply]
      simp only [MvPolynomial.monomial_mul_monomial, mul_one, zero_add]
      refine congrArg (fun e ↦ MvPolynomial.monomial e (Dval b0 b1 b2 b3 * (if b3 then -B1 else A1))) (Finsupp.ext fun i ↦ ?_)
      dsimp only [mono3]
      fin_cases i <;> (simp [mono3, Finsupp.single_apply, Fin.ext_iff]; omega)
    rw [hmon, coeff_monomial]
  have hbool_eq : ∀ a b : Bool, (if a then (1 : ℕ) else 0) = (if b then 1 else 0) → a = b := by decide
  have hbool_gt : ∀ a b : Bool, (if a then (1 : ℕ) else 0) + 1 = (if b then 1 else 0) → a = false ∧ b = true := by decide
  have hmono3_eq (b0 b1 b2 b3 c0 c1 c2 c3 : Bool) (h : mono3 c0 c1 c2 c3 = mono3 b0 b1 b2 b3) :
      (c0 = b0 ∧ c1 = b1 ∧ c2 = b2 ∧ c3 = b3) ∨
      ((c0 = true ∧ c1 = true ∧ c2 = false ∧ c3 = false) ∧ (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = true)) ∨
      ((c0 = false ∧ c1 = false ∧ c2 = true ∧ c3 = true) ∧ (b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = false)) := by
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
    clear h
    simp [mono3, Finsupp.single_apply, Fin.ext_iff] at h0 h1 h2
    by_cases h3 : c3 = b3
    · subst h3; left
      exact ⟨hbool_eq c0 b0 (by omega), hbool_eq c1 b1 (by omega), hbool_eq c2 b2 (by omega), rfl⟩
    · right
      cases c3 <;> cases b3
      · exact absurd rfl h3
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0 h1 h2
        have ⟨hb0, hc0⟩ := hbool_gt b0 c0 h0.symm
        have ⟨hb1, hc1⟩ := hbool_gt b1 c1 h1.symm
        have ⟨hc2, hb2⟩ := hbool_gt c2 b2 h2
        exact Or.inl ⟨⟨hc0, hc1, hc2, rfl⟩, ⟨hb0, hb1, hb2, rfl⟩⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0 h1 h2
        have ⟨hc0, hb0⟩ := hbool_gt c0 b0 h0
        have ⟨hc1, hb1⟩ := hbool_gt c1 b1 h1
        have ⟨hb2, hc2⟩ := hbool_gt b2 c2 h2.symm
        exact Or.inr ⟨⟨hc0, hc1, hc2, rfl⟩, ⟨hb0, hb1, hb2, rfl⟩⟩
      · exact absurd rfl h3
  refine ⟨fun b0 b1 b2 b3 hne1 hne2 ↦ ?_, ?_⟩
  · have h0 := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (mono3 b0 b1 b2 b3)) hP3_zero
    change P3.coeff (mono3 b0 b1 b2 b3) = (0 : MvPolynomial (Fin 3) K).coeff (mono3 b0 b1 b2 b3) at h0
    rw [MvPolynomial.coeff_zero, hcoeff_P3] at h0
    have hsum : (∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool, ∑ c3 : Bool,
          if mono3 c0 c1 c2 c3 = mono3 b0 b1 b2 b3 then Dval c0 c1 c2 c3 * (if c3 then -B1 else A1) else 0) =
        Dval b0 b1 b2 b3 * (if b3 then -B1 else A1) := by
      have hiff (c0 c1 c2 c3 : Bool) : mono3 c0 c1 c2 c3 = mono3 b0 b1 b2 b3 ↔
          (c0 = b0 ∧ c1 = b1 ∧ c2 = b2 ∧ c3 = b3) := by
        constructor
        · intro heq
          rcases hmono3_eq b0 b1 b2 b3 c0 c1 c2 c3 heq with h' | ⟨_, ⟨rfl, rfl, rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl, rfl, rfl⟩⟩
          · exact h'
          · exact absurd rfl hne2
          · exact absurd rfl hne1
        · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
      simp_rw [hiff]
      rw [Finset.sum_eq_single b0 (fun c0 _ hc0 ↦ by simp [hc0]) (by simp),
          Finset.sum_eq_single b1 (fun c1 _ hc1 ↦ by simp [hc1]) (by simp),
          Finset.sum_eq_single b2 (fun c2 _ hc2 ↦ by simp [hc2]) (by simp),
          Finset.sum_eq_single b3 (fun c3 _ hc3 ↦ by simp [hc3]) (by simp)]
      simp only [and_self, ↓reduceIte]
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right (by cases b3 <;> simp [hA1, neg_ne_zero.mpr hB1])
  · have h0 := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (mono3 true true false false)) hP3_zero
    change P3.coeff (mono3 true true false false) = (0 : MvPolynomial (Fin 3) K).coeff (mono3 true true false false) at h0
    rw [MvPolynomial.coeff_zero, hcoeff_P3] at h0
    have hiff (c0 c1 c2 c3 : Bool) : mono3 c0 c1 c2 c3 = mono3 true true false false ↔
        (c0 = true ∧ c1 = true ∧ c2 = false ∧ c3 = false) ∨ (c0 = false ∧ c1 = false ∧ c2 = true ∧ c3 = true) := by
      constructor
      · intro heq
        rcases hmono3_eq true true false false c0 c1 c2 c3 heq with h' | ⟨_, hbad⟩ | ⟨h', _⟩
        · exact Or.inl h'
        · exact absurd hbad.1 Bool.false_ne_true.symm
        · exact Or.inr h'
      · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
        · rfl
        · refine Finsupp.ext fun i ↦ ?_
          fin_cases i <;> simp [mono3, Finsupp.single_apply, Fin.ext_iff]
    simp_rw [hiff] at h0
    simp [Fintype.sum_bool] at h0
    linear_combination h0

set_option maxHeartbeats 800000 in
/-- Helper (Step 4A.4c): build `G_base ≠ 0` and extract the 14 + 1 trivariate relations on `eval a G_base ≠ 0`. -/
private theorem case4A_triv_rel [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {α0 : MvPolynomial NonTop4 K}
    (hA_eq : topASub Q = X w12Sub * α0) (hα0_ne : α0 ≠ 0)
    (hα0_deg : ∀ u : NonTop4, α0.degreeOf u ≤ 1)
    (hα0_not : w12Sub ∉ α0.vars ∧ w3Sub 0 ∉ α0.vars ∧ w3Sub 3 ∉ α0.vars)
    (hBhat_not12 : w12Sub ∉ d.Bhat.vars) :
    ∃ G_base : MvPolynomial (InitialVertex 4) K, G_base ≠ 0 ∧
      ∀ a : InitialData 4 K, eval a G_base ≠ 0 →
        eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 ∧
        eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 ∧
        eval (a ∘ lowerInitSub 1) α0 ≠ 0 ∧
        (∀ b0 b1 b2 b3 : Bool, (b0, b1, b2, b3) ≠ (true, true, false, false) →
          (b0, b1, b2, b3) ≠ (false, false, true, true) →
          eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 d.Bhat) * eval (upperProf Q a 1) α0 -
            eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 α0) * eval (upperProf Q a 1) d.Bhat = 0) ∧
        eval (a ∘ lowerInitSub 1) α0 *
          (eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) true true false false d.Bhat) * eval (upperProf Q a 1) α0 -
            eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) true true false false α0) * eval (upperProf Q a 1) d.Bhat) =
        eval (a ∘ lowerInitSub 1) d.Bhat *
          (eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true d.Bhat) * eval (upperProf Q a 1) α0 -
            eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true α0) * eval (upperProf Q a 1) d.Bhat) := by
  letI : DecidableEq K := Classical.decEq K
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  let f (b0 b1 b2 b3 : Bool) : MvPolynomial NonTop4 K := expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat
  let g (b0 b1 b2 b3 : Bool) : MvPolynomial NonTop4 K := expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 α0
  have hfg_le2_or_y2 (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars)
      (b0 b1 b2 b3 : Bool) :
      ∀ u ∈ (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 :=
    expand4_coeff_s8_vars hRdeg hR12 hR0 hR3 b0 b1 b2 b3
  have hren (m : Fin 5) (R : MvPolynomial NonTop4 K) (hR : R ≠ 0) : rename (lowerInitSub m) R ≠ 0 :=
    fun h0 ↦ hR (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 d.hyp).1
  let Q4A := rename (lowerInitSub 4) (topASub Q)
  let Q4B := rename (lowerInitSub 4) d.Bhat
  have hQ4A_deg14 : Q4A.degreeOf a14V ≤ 1 := by
    rw [show a14V = lowerInitSub 4 (w3Sub 1) by decide, degreeOf_rename_of_injective (lowerInitSub_injective 4)]
    exact hA_deg _
  have hQ4B_deg14 : Q4B.degreeOf a14V ≤ 1 := by
    rw [show a14V = lowerInitSub 4 (w3Sub 1) by decide, degreeOf_rename_of_injective (lowerInitSub_injective 4)]
    exact d.hBhat_deg _
  have hQ4A_deg_u5 : (nzVar a14V Q4A).degreeOf u5V ≤ 1 := by
    have hd : Q4A.degreeOf u5V ≤ 1 := by
      rw [show u5V = lowerInitSub 4 (w2Sub 2 3 (by decide)) by decide, degreeOf_rename_of_injective (lowerInitSub_injective 4)]
      exact hA_deg _
    unfold nzVar; split_ifs
    · exact (degreeOf_evalZeroVar_le _ _ _).trans hd
    · exact (degreeOf_pderiv_le _ _ _).trans hd
  have hQ4B_deg_u5 : (nzVar a14V Q4B).degreeOf u5V ≤ 1 := by
    have hd : Q4B.degreeOf u5V ≤ 1 := by
      rw [show u5V = lowerInitSub 4 (w2Sub 2 3 (by decide)) by decide, degreeOf_rename_of_injective (lowerInitSub_injective 4)]
      exact d.hBhat_deg _
    unfold nzVar; split_ifs
    · exact (degreeOf_evalZeroVar_le _ _ _).trans hd
    · exact (degreeOf_pderiv_le _ _ _).trans hd
  let G_base : MvPolynomial (InitialVertex 4) K :=
    X a04V * X a34V *
    rename (lowerInitSub 0) α0 * rename (lowerInitSub 1) α0 *
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    rename (lowerInitSub 0) d.Bhat * rename (lowerInitSub 1) d.Bhat *
    nzVar u5V (nzVar a14V Q4A) * nzVar u5V (nzVar a14V Q4B)
  have hG_base_ne : G_base ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (X_ne_zero a04V) (X_ne_zero a34V)) (hren 0 α0 hα0_ne)) (hren 1 α0 hα0_ne))
      (hren 2 _ hA_ne)) (hren 3 _ hA_ne)) (hren 0 _ d.hBhat_ne)) (hren 1 _ d.hBhat_ne))
      (nzVar_ne_zero (nzVar_ne_zero (hren 4 _ hA_ne) hQ4A_deg14) hQ4A_deg_u5))
      (nzVar_ne_zero (nzVar_ne_zero (hren 4 _ d.hBhat_ne) hQ4B_deg14) hQ4B_deg_u5)
  refine ⟨G_base, hG_base_ne, fun a haG ↦ ?_⟩
  let D (b0 b1 b2 b3 : Bool) : K :=
    eval (upperProf Q a 2) (f b0 b1 b2 b3) * eval (upperProf Q a 1) α0 -
      eval (upperProf Q a 2) (g b0 b1 b2 b3) * eval (upperProf Q a 1) d.Bhat
  dsimp only [G_base] at haG; simp only [map_mul, eval_X, eval_rename] at haG
  have hnz4B := right_ne_zero_of_mul haG; have h9 := left_ne_zero_of_mul haG
  have hnz4A := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
  have hB1 := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
  have hB0 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
  have hA3 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
  have hA2 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
  have hα0_L1 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
  have hα0_L0 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
  have ha34 := right_ne_zero_of_mul h2
  have ha04 := left_ne_zero_of_mul h2
  let upd3 (v : Fin 3 → K) : InitialData 4 K := update (update (update a a01V (v 0)) a14V (v 1)) u5V (v 2)
  have hupd3_0 (v : Fin 3 → K) : upd3 v a01V = v 0 := by
    dsimp only [upd3]; rw [update_of_ne (by decide : a01V ≠ u5V), update_of_ne (by decide : a01V ≠ a14V), update_self]
  have hupd3_1 (v : Fin 3 → K) : upd3 v a14V = v 1 := by
    dsimp only [upd3]; rw [update_of_ne (by decide : a14V ≠ u5V), update_self]
  have hupd3_2 (v : Fin 3 → K) : upd3 v u5V = v 2 := update_self _ _ _
  have hupd3_ne (v : Fin 3 → K) (w : InitialVertex 4) (h0 : w ≠ a01V) (h1 : w ≠ a14V) (h2 : w ≠ u5V) :
      upd3 v w = a w := by dsimp only [upd3]; rw [update_of_ne h2, update_of_ne h1, update_of_ne h0]
  have hupd3_L23 (m : Fin 5) (hm : m = 2 ∨ m = 3) (v : Fin 3 → K) :
      upd3 v ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
    dsimp only [Function.comp_apply]
    refine hupd3_ne v _ ?_ ?_ ?_
    · intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a01V.1 m = true := by rcases hm with rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
      rw [h1, h2'] at this; exact Bool.false_ne_true this
    · intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a14V.1 m = true := by rcases hm with rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
      rw [h1, h2'] at this; exact Bool.false_ne_true this
    · intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : u5V.1 m = true := by rcases hm with rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
      rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hupd3_L01_V12 (m : Fin 5) (hm : m = 0 ∨ m = 1) (R : MvPolynomial NonTop4 K)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (v : Fin 3 → K) :
      eval (upd3 v ∘ lowerInitSub m) R = eval (a ∘ lowerInitSub m) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    dsimp only [Function.comp_apply]
    refine hupd3_ne v _ ?_ ?_ ?_
    · intro heq; rcases hm with rfl | rfl
      · exact hR0 ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
      · exact hR0 ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
    · intro heq; rcases hm with rfl | rfl
      · have h1 : (lowerInitSub 0 u).1 0 = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2' : a14V.1 0 = true := by decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
      · exact hR3 ((lowerInitSub_injective 1 (heq.trans (by decide : a14V = lowerInitSub 1 (w3Sub 3)))) ▸ hu)
    · intro heq; rcases hm with rfl | rfl
      · exact hR12 ((lowerInitSub_injective 0 (heq.trans (by decide : u5V = lowerInitSub 0 w12Sub))) ▸ hu)
      · exact hR12 ((lowerInitSub_injective 1 (heq.trans (by decide : u5V = lowerInitSub 1 w12Sub))) ▸ hu)
  have hupd3_U1_V12 (R : MvPolynomial NonTop4 K) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (v : Fin 3 → K) :
      eval (upperProf Q (upd3 v) 1) R = eval (upperProf Q a 1) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 1 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      have hu1 : (⟨Fin.insertNth 1 true u.1, hlt⟩ : InitialVertex 4) = upperInitMap 1 u := by simp [upperInitMap, hlt]
      rw [hu1]
      refine hupd3_ne v _ ?_ ?_ ?_
      · intro heq
        have h1 := upperInitMap_bit_self 1 u hw
        have h2' : a01V.1 1 = false := by decide
        rw [heq, h2'] at h1; exact Bool.false_ne_true h1
      · intro heq
        have h1 := upperInitMap_bit_self 1 u hw
        have h2' : a14V.1 1 = false := by decide
        rw [heq, h2'] at h1; exact Bool.false_ne_true h1
      · intro heq
        have h1 := upperInitMap_bit_self 1 u hw
        have h2' : u5V.1 1 = false := by decide
        rw [heq, h2'] at h1; exact Bool.false_ne_true h1
    · have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu hR0
      · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hupd3_L23 2 (Or.inl rfl) v]
      · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hupd3_L23 3 (Or.inr rfl) v]
      · exact absurd hu hR3
  have hupd3_U2_S8 (R : MvPolynomial NonTop4 K) (hR : ∀ u ∈ R.vars, (Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2) ∧
      u ≠ v0 ∧ u ≠ v1 ∧ u ≠ v2) (v : Fin 3 → K) :
      eval (upperProf Q (upd3 v) 2) R = eval (upperProf Q a 2) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    rcases (hR u hu).1 with hw | rfl
    · have hlt := upperInitMap_weight_lt4 2 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      have hu2 : (⟨Fin.insertNth 2 true u.1, hlt⟩ : InitialVertex 4) = upperInitMap 2 u := by simp [upperInitMap, hlt]
      rw [hu2]
      refine hupd3_ne v _ ?_ ?_ ?_
      · intro heq; exact (hR u hu).2.1 (upperInitMap_inj_on_le2 2 u v0 hw (by decide) (heq.trans (by decide)))
      · intro heq; exact (hR u hu).2.2.1 (upperInitMap_inj_on_le2 2 u v1 hw (by decide) (heq.trans (by decide)))
      · intro heq; exact (hR u hu).2.2.2 (upperInitMap_inj_on_le2 2 u v2 hw (by decide) (heq.trans (by decide)))
    · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        lowerZ_id_eq hMA, lowerZ_id_eq hMA, hupd3_L23 3 (Or.inr rfl) v]
  let mk3 (P : MvPolynomial (InitialVertex 4) K) : MvPolynomial (Fin 3) K :=
    MvPolynomial.aeval
      (fun w ↦ if w = a01V then X 0 else if w = a14V then X 1 else if w = u5V then X 2 else C (a w)) P
  have hmk3_ev (P : MvPolynomial (InitialVertex 4) K) (v : Fin 3 → K) :
      eval v (mk3 P) = eval (upd3 v) P := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [mk3, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [mk3, map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p w hp =>
      simp only [mk3, map_mul, MvPolynomial.aeval_X, eval_X] at hp ⊢
      rw [hp]; congr 1
      by_cases h0 : w = a01V
      · subst h0; simp [hupd3_0]
      · by_cases h1 : w = a14V
        · subst h1; simp [h0, hupd3_1]
        · by_cases h2 : w = u5V
          · subst h2; simp [h0, h1, hupd3_2]
          · simp [h0, h1, h2, hupd3_ne v w h0 h1 h2]
  have hmk3_ne (P : MvPolynomial (InitialVertex 4) K)
      (hd14 : P.degreeOf a14V ≤ 1) (hdu5 : (nzVar a14V P).degreeOf u5V ≤ 1)
      (h0 : a01V ∉ P.vars) (hval : eval a (nzVar u5V (nzVar a14V P)) ≠ 0) :
      mk3 P ≠ 0 := by
    intro hzero
    have hvan_yz (y z : K) : eval (update (update a a14V y) u5V z) P = 0 := by
      have h1 := congrArg (MvPolynomial.eval ![0, y, z]) hzero
      rw [hmk3_ev, map_zero] at h1
      have harg : eval (upd3 ![0, y, z]) P = eval (update (update a a14V y) u5V z) P := by
        refine eval_eq_of_eq_on_vars fun w hw ↦ ?_
        dsimp only [upd3]
        by_cases hz : w = u5V
        · subst hz; simp
        · rw [update_of_ne hz, update_of_ne hz]
          by_cases hy : w = a14V
          · subst hy; simp
          · have hne0 : w ≠ a01V := fun he ↦ h0 (he ▸ hw)
            rw [update_of_ne hy, update_of_ne hy, update_of_ne hne0]
      rwa [← harg]
    have hvan_z (z : K) : eval (update a u5V z) (nzVar a14V P) = 0 := by
      have hlin (y : K) : eval (update a u5V z) (evalZeroVar a14V P) +
          y * eval (update a u5V z) (pderiv a14V P) = 0 := by
        rw [← eval_update_linear hd14 (update a u5V z) y, Function.update_comm (by decide : u5V ≠ a14V)]
        exact hvan_yz y z
      have hc0 : eval (update a u5V z) (evalZeroVar a14V P) = 0 := by simpa using hlin 0
      have hc1 : eval (update a u5V z) (pderiv a14V P) = 0 := by
        have := hlin 1; rw [hc0, zero_add, one_mul] at this; exact this
      rcases nzVar_eq_or a14V P with h | h <;> rw [h] <;> assumption
    have hlin2 (z : K) : eval a (evalZeroVar u5V (nzVar a14V P)) +
        z * eval a (pderiv u5V (nzVar a14V P)) = 0 := by
      rw [← eval_update_linear hdu5 a z]; exact hvan_z z
    have hc0 : eval a (evalZeroVar u5V (nzVar a14V P)) = 0 := by simpa using hlin2 0
    have hc1 : eval a (pderiv u5V (nzVar a14V P)) = 0 := by
      have := hlin2 1; rw [hc0, zero_add, one_mul] at this; exact this
    apply hval
    rcases nzVar_eq_or u5V (nzVar a14V P) with h | h <;> rw [h] <;> assumption
  have hnot_a01_L4 (R : MvPolynomial NonTop4 K) : a01V ∉ (rename (lowerInitSub 4) R).vars := fun hm ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R hm)
    have h1 : (lowerInitSub 4 u).1 4 = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2' : a01V.1 4 = true := by decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 4) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hq4A_ne : mk3 Q4A ≠ 0 := hmk3_ne Q4A hQ4A_deg14 hQ4A_deg_u5 (hnot_a01_L4 _) hnz4A
  have hq4B_ne : mk3 Q4B ≠ 0 := hmk3_ne Q4B hQ4B_deg14 hQ4B_deg_u5 (hnot_a01_L4 _) hnz4B
  set A1 := eval (a ∘ lowerInitSub 1) α0
  set B1 := eval (a ∘ lowerInitSub 1) d.Bhat
  let P3 : MvPolynomial (Fin 3) K :=
    ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
      C (D b0 b1 b2 b3) *
        (if b3 then C (-B1) * X 0 * X 1 else C A1 * X 2) *
        (if b0 then X 0 else 1) * (if b1 then X 1 else 1) * (if b2 then X 2 else 1)
  have hP3_zero : P3 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := X 0 * X 1 * X 2 * mk3 Q4A * mk3 Q4B)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) hq4A_ne) hq4B_ne)
      fun v hv ↦ ?_
    simp only [map_mul, eval_X, hmk3_ev] at hv
    have h4B_v := right_ne_zero_of_mul hv; have h4 := left_ne_zero_of_mul hv
    have h4A_v := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
    have hv2 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
    have hv1 := right_ne_zero_of_mul h2
    have hv0 := left_ne_zero_of_mul h2
    have hA_v : ∀ m : Fin 5, eval (upd3 v ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · rw [hA_eq, map_mul, eval_X, Function.comp_apply, show lowerInitSub 0 w12Sub = u5V by decide,
          hupd3_2, hupd3_L01_V12 0 (Or.inl rfl) α0 hα0_not.1 hα0_not.2.1 hα0_not.2.2 v]
        exact mul_ne_zero hv2 hα0_L0
      · rw [hA_eq, map_mul, eval_X, Function.comp_apply, show lowerInitSub 1 w12Sub = u5V by decide,
          hupd3_2, hupd3_L01_V12 1 (Or.inr rfl) α0 hα0_not.1 hα0_not.2.1 hα0_not.2.2 v]
        exact mul_ne_zero hv2 hα0_L1
      · rw [hupd3_L23 2 (Or.inl rfl) v]; exact hA2
      · rw [hupd3_L23 3 (Or.inr rfl) v]; exact hA3
      · rwa [eval_rename] at h4A_v
    have hcr := case4A_h46 d hA_eq (upd3 v)
      (by rw [hupd3_ne v a04V (by decide) (by decide) (by decide)]; exact ha04)
      (by rw [hupd3_0]; exact hv0)
      (by rw [hupd3_ne v a34V (by decide) (by decide) (by decide)]; exact ha34)
      hA_v
      (by rw [hupd3_L01_V12 0 (Or.inl rfl) d.Bhat hBhat_not12 d.hnot0 d.hnot3 v]; exact hB0)
      (by rwa [eval_rename] at h4B_v)
    have hU2_coords :
        upperProf Q (upd3 v) 2 v0 = v 0 ∧ upperProf Q (upd3 v) 2 v1 = v 1 ∧
        upperProf Q (upd3 v) 2 v2 = v 2 ∧ upperProf Q (upd3 v) 2 v3 = -(v 0 * v 1 * B1) / (v 2 * A1) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hlt := upperInitMap_weight_lt4 2 v0 (by decide)
        rw [upperProf_of_lt _ _ _ _ hlt, show (⟨Fin.insertNth 2 true v0.1, hlt⟩ : InitialVertex 4) = a01V by apply Subtype.ext; dsimp only; decide, hupd3_0]
      · have hlt := upperInitMap_weight_lt4 2 v1 (by decide)
        rw [upperProf_of_lt _ _ _ _ hlt, show (⟨Fin.insertNth 2 true v1.1, hlt⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide, hupd3_1]
      · have hlt := upperInitMap_weight_lt4 2 v2 (by decide)
        rw [upperProf_of_lt _ _ _ _ hlt, show (⟨Fin.insertNth 2 true v2.1, hlt⟩ : InitialVertex 4) = u5V by apply Subtype.ext; dsimp only; decide, hupd3_2]
      · rw [show v3 = upSlot 2 1 by decide, upperProf_upSlot Q _ (by decide), (lowerZ_eq_4_0 d (upd3 v)).2.1,
          hupd3_0, hupd3_1, hupd3_L01_V12 1 (Or.inr rfl) d.Bhat hBhat_not12 d.hnot0 d.hnot3 v,
          hA_eq, map_mul, eval_X, Function.comp_apply, show lowerInitSub 1 w12Sub = u5V by decide, hupd3_2,
          hupd3_L01_V12 1 (Or.inr rfl) α0 hα0_not.1 hα0_not.2.1 hα0_not.2.2 v]
    have hden_ne : v 2 * A1 ≠ 0 := mul_ne_zero hv2 hα0_L1
    have hterm (b0 b1 b2 b3 : Bool) :
        (v 2 * A1) * ((if b0 then upperProf Q (upd3 v) 2 v0 else 1) *
          (if b1 then upperProf Q (upd3 v) 2 v1 else 1) *
          (if b2 then upperProf Q (upd3 v) 2 v2 else 1) *
          (if b3 then upperProf Q (upd3 v) 2 v3 else 1)) =
        (if b3 then -B1 * v 0 * v 1 else A1 * v 2) *
          (if b0 then v 0 else 1) * (if b1 then v 1 else 1) * (if b2 then v 2 else 1) := by
      rw [hU2_coords.1, hU2_coords.2.1, hU2_coords.2.2.1, hU2_coords.2.2.2]
      cases b3
      · simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · simp only [↓reduceIte]; field_simp [hden_ne]
    have hmul0 : (v 2 * A1) * (eval (upperProf Q (upd3 v) 2) d.Bhat * eval (upperProf Q a 1) α0 -
        eval (upperProf Q (upd3 v) 2) α0 * eval (upperProf Q a 1) d.Bhat) = 0 := by
      rw [← hupd3_U1_V12 α0 hα0_not.2.1 hα0_not.2.2 v, ← hupd3_U1_V12 d.Bhat d.hnot0 d.hnot3 v, hcr, mul_zero]
    have hexp (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
        (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) :
        eval (upperProf Q (upd3 v) 2) R =
          ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
            (if b0 then upperProf Q (upd3 v) 2 v0 else 1) *
            (if b1 then upperProf Q (upd3 v) 2 v1 else 1) *
            (if b2 then upperProf Q (upd3 v) 2 v2 else 1) *
            (if b3 then upperProf Q (upd3 v) 2 v3 else 1) *
            eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R) := by
      conv_lhs => rw [expand4_eq v0 v1 v2 v3 hRdeg]
      simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦
        Finset.sum_congr rfl fun b2 _ ↦ Finset.sum_congr rfl fun b3 _ ↦ ?_
      have hnm := expand4_coeff_notMem (v₀ := v0) (v₁ := v1) (v₂ := v2) (v₃ := v3) b0 b1 b2 b3 hRdeg
      have hU2_eq := hupd3_U2_S8 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R)
        (fun u hu ↦ ⟨hfg_le2_or_y2 R hRdeg hR12 hR0 hR3 b0 b1 b2 b3 u hu,
          fun he ↦ by subst he; exact hnm.1 hu,
          fun he ↦ by subst he; exact hnm.2.1 hu,
          fun he ↦ by subst he; exact hnm.2.2.1 hu⟩) v
      rw [hU2_eq]
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp
    rw [hexp d.Bhat d.hBhat_deg hBhat_not12 d.hnot0 d.hnot3,
      hexp α0 hα0_deg hα0_not.1 hα0_not.2.1 hα0_not.2.2] at hmul0
    have hsum_eq : eval v P3 = (v 2 * A1) *
        ((∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
            (if b0 then upperProf Q (upd3 v) 2 v0 else 1) * (if b1 then upperProf Q (upd3 v) 2 v1 else 1) *
            (if b2 then upperProf Q (upd3 v) 2 v2 else 1) * (if b3 then upperProf Q (upd3 v) 2 v3 else 1) *
            eval (upperProf Q a 2) (f b0 b1 b2 b3)) * eval (upperProf Q a 1) α0 -
         (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
            (if b0 then upperProf Q (upd3 v) 2 v0 else 1) * (if b1 then upperProf Q (upd3 v) 2 v1 else 1) *
            (if b2 then upperProf Q (upd3 v) 2 v2 else 1) * (if b3 then upperProf Q (upd3 v) 2 v3 else 1) *
            eval (upperProf Q a 2) (g b0 b1 b2 b3)) * eval (upperProf Q a 1) d.Bhat) := by
      simp only [P3, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦
        Finset.sum_congr rfl fun b2 _ ↦ Finset.sum_congr rfl fun b3 _ ↦ ?_
      have ht := hterm b0 b1 b2 b3
      have hev_term : eval v (C (D b0 b1 b2 b3) *
            (if b3 then C (-B1) * X 0 * X 1 else C A1 * X 2) *
            (if b0 then X 0 else 1) * (if b1 then X 1 else 1) * (if b2 then X 2 else 1)) =
          D b0 b1 b2 b3 * ((if b3 then -B1 * v 0 * v 1 else A1 * v 2) *
            (if b0 then v 0 else 1) * (if b1 then v 1 else 1) * (if b2 then v 2 else 1)) := by
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp <;> ring
      rw [hev_term, ← ht]; dsimp only [D]; ring
    rw [hsum_eq, hmul0]
  have hres := case4A_P3_coeffs hα0_L1 hB1 hP3_zero
  exact ⟨hA2, hA3, hα0_L1, hres.1, hres.2⟩

set_option maxHeartbeats 800000 in
/-- Helper (Step 4A.4d): eliminate Branch 1 (`M_Zy1 = 0` with `g b0 b1 b2 b3 ≠ 0`). -/
private theorem case4A_branch1_false [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {α0 : MvPolynomial NonTop4 K}
    (hA_eq : topASub Q = X w12Sub * α0) (hα0_ne : α0 ≠ 0)
    (hα0_deg : ∀ u : NonTop4, α0.degreeOf u ≤ 1)
    (hα0_not : w12Sub ∉ α0.vars ∧ w3Sub 0 ∉ α0.vars ∧ w3Sub 3 ∉ α0.vars)
    (hBhat_not12 : w12Sub ∉ d.Bhat.vars)
    (hcop : ∀ R : MvPolynomial NonTop4 K, R ∣ d.Bhat → R ∣ α0 → IsUnit R)
    {G_base : MvPolynomial (InitialVertex 4) K} (hG_base_ne : G_base ≠ 0)
    (hnum_α0_ne : numU01 (Q := Q) 1 α0 ≠ 0)
    (htriv : ∀ a : InitialData 4 K, eval a G_base ≠ 0 →
      eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 ∧
      eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 ∧
      eval (a ∘ lowerInitSub 1) α0 ≠ 0 ∧
      (∀ b0 b1 b2 b3 : Bool, (b0, b1, b2, b3) ≠ (true, true, false, false) →
        (b0, b1, b2, b3) ≠ (false, false, true, true) →
        eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 d.Bhat) * eval (upperProf Q a 1) α0 -
          eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 α0) * eval (upperProf Q a 1) d.Bhat = 0) ∧
      eval (a ∘ lowerInitSub 1) α0 *
        (eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) true true false false d.Bhat) * eval (upperProf Q a 1) α0 -
          eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) true true false false α0) * eval (upperProf Q a 1) d.Bhat) =
      eval (a ∘ lowerInitSub 1) d.Bhat *
        (eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true d.Bhat) * eval (upperProf Q a 1) α0 -
          eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true α0) * eval (upperProf Q a 1) d.Bhat))
    {b0 b1 b2 b3 : Bool}
    (hne1 : (b0, b1, b2, b3) ≠ (true, true, false, false))
    (hne2 : (b0, b1, b2, b3) ≠ (false, false, true, true))
    (hg_ne : expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 α0 ≠ 0)
    (hM : expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 α0 *
            expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true d.Bhat -
          expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true α0 *
            expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 d.Bhat = 0) :
    False := by
  letI : DecidableEq K := Classical.decEq K
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 d.hyp).1
  have hren (m : Fin 5) (R : MvPolynomial NonTop4 K) (hR : R ≠ 0) : rename (lowerInitSub m) R ≠ 0 :=
    fun h0 ↦ hR (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  let f (c0 c1 c2 c3 : Bool) : MvPolynomial NonTop4 K := expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 d.Bhat
  let g (c0 c1 c2 c3 : Bool) : MvPolynomial NonTop4 K := expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 α0
  let D (a : InitialData 4 K) (c0 c1 c2 c3 : Bool) : K :=
    eval (upperProf Q a 2) (f c0 c1 c2 c3) * eval (upperProf Q a 1) α0 -
      eval (upperProf Q a 2) (g c0 c1 c2 c3) * eval (upperProf Q a 1) d.Bhat
  have hfg_le2_or_y2 (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars)
      (c0 c1 c2 c3 : Bool) :
      ∀ u ∈ (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 R).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 :=
    expand4_coeff_s8_vars hRdeg hR12 hR0 hR3 c0 c1 c2 c3
  have hgD_eq (a : InitialData 4 K) (haG : eval a G_base ≠ 0) (b0' b1' b2' b3' : Bool) :
      eval (upperProf Q a 2) (g b0 b1 b2 b3) * D a b0' b1' b2' b3' =
        eval (upperProf Q a 1) α0 *
          eval (upperProf Q a 2) (g b0 b1 b2 b3 * f b0' b1' b2' b3' - g b0' b1' b2' b3' * f b0 b1 b2 b3) := by
    have hD0 : eval (upperProf Q a 2) (f b0 b1 b2 b3) * eval (upperProf Q a 1) α0 -
        eval (upperProf Q a 2) (g b0 b1 b2 b3) * eval (upperProf Q a 1) d.Bhat = 0 :=
      (htriv a haG).2.2.2.1 b0 b1 b2 b3 hne1 hne2
    simp only [map_sub, map_mul, D]
    linear_combination eval (upperProf Q a 2) (g b0' b1' b2' b3') * hD0
  have hnum_gb_ne : numU2_S8 (Q := Q) (g b0 b1 b2 b3) ≠ 0 := fun h0 ↦ hg_ne (by
    refine eq_zero_of_eval_upperProf_zero_S8_U2 d
      (hfg_le2_or_y2 α0 hα0_deg hα0_not.1 hα0_not.2.1 hα0_not.2.2 b0 b1 b2 b3)
      (hren 3 _ hA_ne) fun a haA3 ↦ ?_
    have h1 := congrArg (MvPolynomial.eval a) h0
    rw [eval_numU2_S8 d (expand4_coeff_deg _ _ _ _ _ _ _ _ hα0_deg)
      (hfg_le2_or_y2 α0 hα0_deg hα0_not.1 hα0_not.2.1 hα0_not.2.2 b0 b1 b2 b3) a (by rwa [eval_rename] at haA3),
      map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by rwa [eval_rename] at haA3))
  have hG1_ne : G_base * numU01 (Q := Q) 1 α0 * numU2_S8 (Q := Q) (g b0 b1 b2 b3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hG_base_ne hnum_α0_ne) hnum_gb_ne
  have hD_all (a : InitialData 4 K) (haG : eval a (G_base * numU01 (Q := Q) 1 α0 * numU2_S8 (Q := Q) (g b0 b1 b2 b3)) ≠ 0) :
      ∀ c0 c1 c2 c3 : Bool, D a c0 c1 c2 c3 = 0 := by
    rw [map_mul, map_mul] at haG
    have hgb_num := right_ne_zero_of_mul haG
    have hGb := left_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have htr := htriv a hGb
    have hgb_ne : eval (upperProf Q a 2) (g b0 b1 b2 b3) ≠ 0 := fun h0 ↦ hgb_num (by
      rw [eval_numU2_S8 d (expand4_coeff_deg _ _ _ _ _ _ _ _ hα0_deg)
        (hfg_le2_or_y2 α0 hα0_deg hα0_not.1 hα0_not.2.1 hα0_not.2.2 b0 b1 b2 b3) a htr.2.1, h0, mul_zero])
    have hDZ : D a false false true true = 0 := by
      have h1 := hgD_eq a hGb false false true true
      rw [hM, map_zero, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hgb_ne
    have hDX : D a true true false false = 0 := by
      have h1 := htr.2.2.2.2; change eval (a ∘ lowerInitSub 1) α0 * D a true true false false =
        eval (a ∘ lowerInitSub 1) d.Bhat * D a false false true true at h1
      rw [hDZ, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left htr.2.2.1
    intro c0 c1 c2 c3
    by_cases h1 : (c0, c1, c2, c3) = (true, true, false, false)
    · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; exact hDX
    · by_cases h2 : (c0, c1, c2, c3) = (false, false, true, true)
      · simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl, rfl, rfl⟩; exact hDZ
      · exact htr.2.2.2.1 c0 c1 c2 c3 h1 h2
  have hfg_cross (c0 c1 c2 c3 d0 d1 d2 d3 : Bool) :
      f c0 c1 c2 c3 * g d0 d1 d2 d3 = g c0 c1 c2 c3 * f d0 d1 d2 d3 := by
    refine sub_eq_zero.mp (eq_zero_of_eval_upperProf_zero_S8_U2 d (fun u hu ↦ ?_) hG1_ne fun a haG ↦ ?_)
    · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hu) with h1 | h2
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
        · exact hfg_le2_or_y2 d.Bhat d.hBhat_deg hBhat_not12 d.hnot0 d.hnot3 c0 c1 c2 c3 u h1a
        · exact hfg_le2_or_y2 α0 hα0_deg hα0_not.1 hα0_not.2.1 hα0_not.2.2 d0 d1 d2 d3 u h1b
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
        · exact hfg_le2_or_y2 α0 hα0_deg hα0_not.1 hα0_not.2.1 hα0_not.2.2 c0 c1 c2 c3 u h2a
        · exact hfg_le2_or_y2 d.Bhat d.hBhat_deg hBhat_not12 d.hnot0 d.hnot3 d0 d1 d2 d3 u h2b
    · have hc := hD_all a haG c0 c1 c2 c3
      have hd := hD_all a haG d0 d1 d2 d3
      rw [map_mul, map_mul] at haG
      have hα1_num := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
      have htr := htriv a (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
      have hα1_ne : eval (upperProf Q a 1) α0 ≠ 0 := fun h0 ↦ hα1_num (by
        rw [eval_numU01 d (Or.inr rfl) hα0_deg hα0_not.2.1 hα0_not.2.2 a htr.1 htr.2.1, h0, mul_zero])
      simp only [map_sub, map_mul]
      dsimp only [D] at hc hd
      exact (mul_eq_zero.mp (show
        eval (upperProf Q a 1) α0 * (eval (upperProf Q a 2) (f c0 c1 c2 c3) * eval (upperProf Q a 2) (g d0 d1 d2 d3) -
          eval (upperProf Q a 2) (g c0 c1 c2 c3) * eval (upperProf Q a 2) (f d0 d1 d2 d3)) = 0 by
        linear_combination eval (upperProf Q a 2) (g d0 d1 d2 d3) * hc -
          eval (upperProf Q a 2) (g c0 c1 c2 c3) * hd)).resolve_left hα1_ne
  have hindep4 (v : NonTop4) (hv : v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3) :
      v ∉ d.Bhat.vars ∧ v ∉ α0.vars := by
    refine notMem_vars_of_coprime_wronskian_eq_zero d.hBhat_ne d.hBhat_deg hα0_deg
      (fun R hR ⟨h1, h2⟩ ↦ hR.not_isUnit (hcop R h1 h2)) ?_
    have hpd_exp (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1) :
        pderiv v R = ∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool, ∑ c3 : Bool,
          (if v = v0 then (if c0 then 1 else 0) else (if c0 then X v0 else 1)) *
          (if v = v1 then (if c1 then 1 else 0) else (if c1 then X v1 else 1)) *
          (if v = v2 then (if c2 then 1 else 0) else (if c2 then X v2 else 1)) *
          (if v = v3 then (if c3 then 1 else 0) else (if c3 then X v3 else 1)) *
          expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 R := by
      conv_lhs => rw [expand4_eq v0 v1 v2 v3 hR]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun c0 _ ↦ Finset.sum_congr rfl fun c1 _ ↦
        Finset.sum_congr rfl fun c2 _ ↦ Finset.sum_congr rfl fun c3 _ ↦ ?_
      have hnm := expand4_coeff_notMem (v₀ := v0) (v₁ := v1) (v₂ := v2) (v₃ := v3) c0 c1 c2 c3 hR
      have hnotv : v ∉ (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 R).vars := by
        rcases hv with rfl | rfl | rfl | rfl; exact hnm.1; exact hnm.2.1; exact hnm.2.2.1; exact hnm.2.2.2
      have hpd_f (w : NonTop4) (b : Bool) :
          pderiv v (if b then (X w : MvPolynomial NonTop4 K) else 1) =
            if v = w then (if b then 1 else 0) else 0 := by
        cases b
        · simp
        · by_cases hvw : v = w
          · subst hvw; simp [pderiv_X_self]
          · simp [hvw, pderiv_X_of_ne hvw]
      simp only [pderiv_mul', hpd_f, MvPolynomial.pderiv_eq_zero_of_notMem_vars hnotv,
        mul_zero, zero_mul, add_zero, zero_add]
      rcases hv with rfl | rfl | rfl | rfl <;>
        (simp only [ite_true,
          ite_eq_right (fun h ↦ absurd h (by decide : v0 ≠ v1)),
          ite_eq_right (fun h ↦ absurd h (by decide : v0 ≠ v2)),
          ite_eq_right (fun h ↦ absurd h (by decide : v0 ≠ v3)),
          ite_eq_right (fun h ↦ absurd h (by decide : v1 ≠ v0)),
          ite_eq_right (fun h ↦ absurd h (by decide : v1 ≠ v2)),
          ite_eq_right (fun h ↦ absurd h (by decide : v1 ≠ v3)),
          ite_eq_right (fun h ↦ absurd h (by decide : v2 ≠ v0)),
          ite_eq_right (fun h ↦ absurd h (by decide : v2 ≠ v1)),
          ite_eq_right (fun h ↦ absurd h (by decide : v2 ≠ v3)),
          ite_eq_right (fun h ↦ absurd h (by decide : v3 ≠ v0)),
          ite_eq_right (fun h ↦ absurd h (by decide : v3 ≠ v1)),
          ite_eq_right (fun h ↦ absurd h (by decide : v3 ≠ v2)),
          mul_zero, zero_mul, add_zero, zero_add]; ring)
    conv_lhs => rw [expand4_eq v0 v1 v2 v3 d.hBhat_deg, hpd_exp α0 hα0_deg]
    conv_rhs => rw [expand4_eq v0 v1 v2 v3 hα0_deg, hpd_exp d.Bhat d.hBhat_deg]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c0 _ ↦ Finset.sum_congr rfl fun c1 _ ↦
      Finset.sum_congr rfl fun c2 _ ↦ Finset.sum_congr rfl fun c3 _ ↦
      Finset.sum_congr rfl fun d0 _ ↦ Finset.sum_congr rfl fun d1 _ ↦
      Finset.sum_congr rfl fun d2 _ ↦ Finset.sum_congr rfl fun d3 _ ↦ ?_
    have hcr := hfg_cross d0 d1 d2 d3 c0 c1 c2 c3
    dsimp only [f, g] at hcr
    calc _ = (if d0 then X v0 else 1) * (if d1 then X v1 else 1) * (if d2 then X v2 else 1) * (if d3 then X v3 else 1) *
          ((if v = v0 then (if c0 then 1 else 0) else (if c0 then X v0 else 1)) *
           (if v = v1 then (if c1 then 1 else 0) else (if c1 then X v1 else 1)) *
           (if v = v2 then (if c2 then 1 else 0) else (if c2 then X v2 else 1)) *
           (if v = v3 then (if c3 then 1 else 0) else (if c3 then X v3 else 1))) *
          (expand4_coeff v0 v1 v2 v3 d0 d1 d2 d3 d.Bhat * expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 α0) := by ring
      _ = _ := by rw [hcr]; ring
  have hB_S8 : ∀ u ∈ d.Bhat.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
      u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := fun u hu ↦
    s8_class_nonTop4 u (fun he ↦ hBhat_not12 (he ▸ hu)) (fun he ↦ d.hnot0 (he ▸ hu)) (fun he ↦ d.hnot3 (he ▸ hu))
      (fun he ↦ by subst he; exact (hindep4 v0 (Or.inl rfl)).1 hu)
      (fun he ↦ by subst he; exact (hindep4 v1 (Or.inr (Or.inl rfl))).1 hu)
      (fun he ↦ by subst he; exact (hindep4 v2 (Or.inr (Or.inr (Or.inl rfl)))).1 hu)
      (fun he ↦ by subst he; exact (hindep4 v3 (Or.inr (Or.inr (Or.inr rfl)))).1 hu)
  have hα_S8 : ∀ u ∈ α0.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
      u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := fun u hu ↦
    s8_class_nonTop4 u (fun he ↦ hα0_not.1 (he ▸ hu)) (fun he ↦ hα0_not.2.1 (he ▸ hu)) (fun he ↦ hα0_not.2.2 (he ▸ hu))
      (fun he ↦ by subst he; exact (hindep4 v0 (Or.inl rfl)).2 hu)
      (fun he ↦ by subst he; exact (hindep4 v1 (Or.inr (Or.inl rfl))).2 hu)
      (fun he ↦ by subst he; exact (hindep4 v2 (Or.inr (Or.inr (Or.inl rfl)))).2 hu)
      (fun he ↦ by subst he; exact (hindep4 v3 (Or.inr (Or.inr (Or.inr rfl)))).2 hu)
  let H0 : MvPolynomial (InitialVertex 4) K :=
    X a01V * X a34V * X u5V *
    rename (lowerInitSub 0) α0 * rename (lowerInitSub 1) α0 *
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    rename (lowerInitSub 0) d.Bhat * rename (lowerInitSub 4) d.Bhat *
    evalZeroVar a04V (rename (lowerInitSub 4) (topASub Q))
  have hH0_ex : ∃ a : InitialData 4 K, a a04V = 0 ∧ eval a H0 ≠ 0 := by
    have hnot0_Lm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (R : MvPolynomial NonTop4 K) :
        a04V ∉ (rename (lowerInitSub m) R).vars := fun hm' ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) R hm')
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
    have hnot0_L0 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) : a04V ∉ (rename (lowerInitSub 0) R).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) R hm)
      exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
    have hnot0_L4 (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) : a04V ∉ (rename (lowerInitSub 4) R).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R hm)
      exact hR ((lowerInitSub_injective 4 (heq.trans (by decide : a04V = lowerInitSub 4 (w3Sub 0)))) ▸ hu)
    have hP4A_ne : evalZeroVar a04V (rename (lowerInitSub 4) (topASub Q)) ≠ 0 := by
      have heq : evalZeroVar a04V (rename (lowerInitSub 4) (topASub Q)) =
          rename (lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_)
        rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
        have harg : update a a04V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 0) 0 := by
          funext u; dsimp only [Function.comp_apply]
          by_cases hu : u = w3Sub 0
          · subst hu; rw [show lowerInitSub 4 (w3Sub 0) = a04V by decide, update_self, update_self]
          · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne hu]; rfl
        rw [harg, sub_self]
      rw [heq]; exact hren 4 _ d.hA_y0_ne
    have hnz (P : MvPolynomial (InitialVertex 4) K) (hP : P ≠ 0) (hn : a04V ∉ P.vars) : evalZeroVar a04V P ≠ 0 := by
      rw [evalZeroVar_eq_self_of_notMem_vars hn]; exact hP
    have hH0_ne : evalZeroVar a04V H0 ≠ 0 := by
      dsimp only [H0]; simp only [evalZeroVar_mul]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hnz _ (X_ne_zero a01V) (by simp [MvPolynomial.vars_X, (by decide : a04V ≠ a01V)]))
        (hnz _ (X_ne_zero a34V) (by simp [MvPolynomial.vars_X, (by decide : a04V ≠ a34V)])))
        (hnz _ (X_ne_zero u5V) (by simp [MvPolynomial.vars_X, (by decide : a04V ≠ u5V)])))
        (hnz _ (hren 0 α0 hα0_ne) (hnot0_L0 α0 hα0_not.2.2)))
        (hnz _ (hren 1 α0 hα0_ne) (hnot0_Lm 1 (Or.inl rfl) α0)))
        (hnz _ (hren 2 _ hA_ne) (hnot0_Lm 2 (Or.inr (Or.inl rfl)) _)))
        (hnz _ (hren 3 _ hA_ne) (hnot0_Lm 3 (Or.inr (Or.inr rfl)) _)))
        (hnz _ (hren 0 _ d.hBhat_ne) (hnot0_L0 _ d.hnot3)))
        (hnz _ (hren 4 _ d.hBhat_ne) (hnot0_L4 _ d.hnot0)))
        (hnz _ hP4A_ne (notMem_vars_evalZeroVar _ _))
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hH0_ne
    exact ⟨update a₀ a04V 0, update_self _ _ _, by rwa [eval_evalZeroVar] at ha₀⟩
  have hWb_eq := indep_b_w0_w3_w03_of_U1_U2_ratio_eq d d.hBhat_deg hα0_deg hB_S8 hα_S8 hH0_ex (fun a ha04 haH ↦ by
    dsimp only [H0] at haH; simp only [map_mul, eval_X, eval_rename] at haH
    have hA4_0 := right_ne_zero_of_mul haH; have h9 := left_ne_zero_of_mul haH
    have hB4 := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
    have hB0 := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
    have hA3 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
    have hA2 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
    have hα1 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
    have hα0 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
    have hu5 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
    have ha34 := right_ne_zero_of_mul h2
    have ha01 := left_ne_zero_of_mul h2
    let p4 : Polynomial K := Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) (topASub Q)) +
      Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) (pderiv (w3Sub 0) (topASub Q)))
    have hp4_ne : p4 ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval 0) h0
      simp only [p4, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        zero_mul, add_zero, Polynomial.eval_zero] at this
      have hupd04 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
      rw [eval_evalZeroVar, hupd04, eval_rename] at hA4_0
      exact hA4_0 this
    obtain ⟨ε, hε_nm⟩ := Infinite.exists_notMem_finset ((Polynomial.X * p4).roots.toFinset)
    have hε : (Polynomial.X * p4).eval ε ≠ 0 := fun h0 ↦
      hε_nm (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero Polynomial.X_ne_zero hp4_ne)).mpr h0))
    rw [Polynomial.eval_mul, Polynomial.eval_X] at hε
    let aε : InitialData 4 K := update a a04V ε
    have haε_Lm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) : aε ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
      dsimp only [Function.comp_apply, aε]; rw [update_of_ne]; intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
    have haε_L0_not3 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) :
        eval (aε ∘ lowerInitSub 0) R = eval (a ∘ lowerInitSub 0) R := by
      rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) R hm)
      exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
    have haε_L4_not0 (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) :
        eval (aε ∘ lowerInitSub 4) R = eval (a ∘ lowerInitSub 4) R := by
      rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R hm)
      exact hR ((lowerInitSub_injective 4 (heq.trans (by decide : a04V = lowerInitSub 4 (w3Sub 0)))) ▸ hu)
    have hA4_ε : eval (aε ∘ lowerInitSub 4) (topASub Q) ≠ 0 := by
      have hc : aε ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 0) ε := by
        funext u; dsimp only [Function.comp_apply, aε]
        by_cases hu : u = w3Sub 0
        · subst hu; rw [show lowerInitSub 4 (w3Sub 0) = a04V by decide, update_self, update_self]
        · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne hu]; rfl
      have hev : p4.eval ε = eval (aε ∘ lowerInitSub 4) (topASub Q) := by
        rw [hc, eval_update_linear (hA_deg (w3Sub 0))]
        have h0 : eval (a ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) =
            eval (a ∘ lowerInitSub 4) (topASub Q) := by
          rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
          by_cases hu : u = w3Sub 0
          · subst hu; rw [update_self, Function.comp_apply, show lowerInitSub 4 (w3Sub 0) = a04V by decide, ha04]
          · rw [update_of_ne hu]
        rw [h0]; simp [p4]; ring
      rw [← hev]; exact right_ne_zero_of_mul hε
    have hcr := case4A_h46 d hA_eq aε (by dsimp only [aε]; rw [update_self]; exact left_ne_zero_of_mul hε)
      (by dsimp only [aε]; rw [update_of_ne (by decide)]; exact ha01)
      (by dsimp only [aε]; rw [update_of_ne (by decide)]; exact ha34)
      (fun m ↦ by
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
        · rw [hA_eq, map_mul, eval_X, Function.comp_apply, show lowerInitSub 0 w12Sub = u5V by decide,
            haε_L0_not3 α0 hα0_not.2.2]
          dsimp only [aε]; rw [update_of_ne (by decide)]; exact mul_ne_zero hu5 hα0
        · rw [haε_Lm 1 (Or.inl rfl), hA_eq, map_mul, eval_X, Function.comp_apply,
            show lowerInitSub 1 w12Sub = u5V by decide]; exact mul_ne_zero hu5 hα1
        · rw [haε_Lm 2 (Or.inr (Or.inl rfl))]; exact hA2
        · rw [haε_Lm 3 (Or.inr (Or.inr rfl))]; exact hA3
        · exact hA4_ε)
      (by rw [haε_L0_not3 d.Bhat d.hnot3]; exact hB0)
      (by rw [haε_L4_not0 d.Bhat d.hnot0]; exact hB4)
    have hU12_eq (r : Fin 5) (hr : r = 1 ∨ r = 2) (R : MvPolynomial NonTop4 K)
        (hR : ∀ u ∈ R.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
          u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2) :
        eval (upperProf Q aε r) R = eval (upperProf Q a r) R := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hu2 : u = w3Sub 2
      · subst hu2
        rcases hr with rfl | rfl
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm 3 (Or.inr (Or.inr rfl))]
        · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm 3 (Or.inr (Or.inr rfl))]
      · have hw : Cube.weight u.1 ≤ 2 := by
          rcases hR u hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · decide
          · decide
          · decide
          · decide
          · exact absurd rfl hu2
        have hlt := upperInitMap_weight_lt4 r u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
        dsimp only [aε]; rw [update_of_ne]
        intro heq
        have hu' : upperInitMap r u = a04V := (upperInitMap_val_of_le2 r u hw).trans heq
        have hne12 : u ≠ w12Sub := by
          rcases hR u hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rcases hr with rfl | rfl
        · exact hne12 (upperInitMap_inj_on_le2 1 u w12Sub hw (by decide) (hu'.trans (by decide : a04V = upperInitMap 1 w12Sub)))
        · exact hne12 (upperInitMap_inj_on_le2 2 u w12Sub hw (by decide) (hu'.trans (by decide : a04V = upperInitMap 2 w12Sub)))
    rw [hU12_eq 1 (Or.inl rfl) d.Bhat hB_S8, hU12_eq 1 (Or.inl rfl) α0 hα_S8,
      hU12_eq 2 (Or.inr rfl) d.Bhat hB_S8, hU12_eq 2 (Or.inr rfl) α0 hα_S8] at hcr
    linear_combination -hcr) (Or.inl rfl)
  have hb_not := notMem_vars_of_coprime_wronskian_eq_zero d.hBhat_ne d.hBhat_deg hα0_deg
    (fun R hR ⟨h1, h2⟩ ↦ hR.not_isUnit (hcop R h1 h2)) hWb_eq
  apply wronskianSub_ne_zero_of_topB0 d.hyp bSub
  have hnbA : bSub ∉ (topASub Q).vars := fun hm ↦ by
    rw [hA_eq] at hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
    · simp [MvPolynomial.vars_X] at h1; revert h1; decide
    · exact hb_not.2 h2
  have hnbB : bSub ∉ (topBSub Q).vars := fun hm ↦ by
    rw [d.hBeq] at hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
      · simp [MvPolynomial.vars_X] at h1a; revert h1a; decide
      · simp [MvPolynomial.vars_X] at h1b; revert h1b; decide
    · exact hb_not.1 h2
  rw [wronskianSub, MvPolynomial.pderiv_eq_zero_of_notMem_vars hnbA,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars hnbB]; ring

set_option maxHeartbeats 800000 in
/-- Helper (Step 4A.4e): eliminate Branch 2 (`M_Zy1 ≠ 0`). -/
private theorem case4A_branch2_false [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {α0 : MvPolynomial NonTop4 K}
    (hα0_deg : ∀ u : NonTop4, α0.degreeOf u ≤ 1)
    (hα0_not : w12Sub ∉ α0.vars ∧ w3Sub 0 ∉ α0.vars ∧ w3Sub 3 ∉ α0.vars)
    (hBhat_not12 : w12Sub ∉ d.Bhat.vars)
    (hcop : ∀ R : MvPolynomial NonTop4 K, R ∣ d.Bhat → R ∣ α0 → IsUnit R)
    {G_base : MvPolynomial (InitialVertex 4) K} (hG_base_ne : G_base ≠ 0)
    (hnum_α0_ne : numU01 (Q := Q) 1 α0 ≠ 0)
    (htriv : ∀ a : InitialData 4 K, eval a G_base ≠ 0 →
      eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 ∧
      eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 ∧
      eval (a ∘ lowerInitSub 1) α0 ≠ 0 ∧
      (∀ b0 b1 b2 b3 : Bool, (b0, b1, b2, b3) ≠ (true, true, false, false) →
        (b0, b1, b2, b3) ≠ (false, false, true, true) →
        eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 d.Bhat) * eval (upperProf Q a 1) α0 -
          eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 α0) * eval (upperProf Q a 1) d.Bhat = 0) ∧
      eval (a ∘ lowerInitSub 1) α0 *
        (eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) true true false false d.Bhat) * eval (upperProf Q a 1) α0 -
          eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) true true false false α0) * eval (upperProf Q a 1) d.Bhat) =
      eval (a ∘ lowerInitSub 1) d.Bhat *
        (eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true d.Bhat) * eval (upperProf Q a 1) α0 -
          eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true α0) * eval (upperProf Q a 1) d.Bhat))
    {b0 b1 b2 b3 : Bool}
    (hne1 : (b0, b1, b2, b3) ≠ (true, true, false, false))
    (hne2 : (b0, b1, b2, b3) ≠ (false, false, true, true))
    (hM : expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 α0 *
            expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true d.Bhat -
          expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true α0 *
            expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 d.Bhat ≠ 0) :
    False := by
  letI : DecidableEq K := Classical.decEq K
  have hMA := d.hyp.cand.multiAffine
  have hren (m : Fin 5) (R : MvPolynomial NonTop4 K) (hR : R ≠ 0) : rename (lowerInitSub m) R ≠ 0 :=
    fun h0 ↦ hR (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  let f (c0 c1 c2 c3 : Bool) : MvPolynomial NonTop4 K := expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 d.Bhat
  let g (c0 c1 c2 c3 : Bool) : MvPolynomial NonTop4 K := expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 α0
  let D (a : InitialData 4 K) (c0 c1 c2 c3 : Bool) : K :=
    eval (upperProf Q a 2) (f c0 c1 c2 c3) * eval (upperProf Q a 1) α0 -
      eval (upperProf Q a 2) (g c0 c1 c2 c3) * eval (upperProf Q a 1) d.Bhat
  let M_XY : MvPolynomial NonTop4 K := g b0 b1 b2 b3 * f true true false false - g true true false false * f b0 b1 b2 b3
  let M_Zy1 : MvPolynomial NonTop4 K := g b0 b1 b2 b3 * f false false true true - g false false true true * f b0 b1 b2 b3
  have hfg_le2_or_y2 (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars)
      (c0 c1 c2 c3 : Bool) :
      ∀ u ∈ (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 R).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 :=
    expand4_coeff_s8_vars hRdeg hR12 hR0 hR3 c0 c1 c2 c3
  have hM_le2 (M : MvPolynomial NonTop4 K)
      (b0' b1' b2' b3' : Bool) (hMeq : M = g b0 b1 b2 b3 * f b0' b1' b2' b3' - g b0' b1' b2' b3' * f b0 b1 b2 b3) :
      ∀ u ∈ M.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
    rw [hMeq] at hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hu) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
      · exact hfg_le2_or_y2 α0 hα0_deg hα0_not.1 hα0_not.2.1 hα0_not.2.2 b0 b1 b2 b3 u h1a
      · exact hfg_le2_or_y2 d.Bhat d.hBhat_deg hBhat_not12 d.hnot0 d.hnot3 b0' b1' b2' b3' u h1b
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
      · exact hfg_le2_or_y2 α0 hα0_deg hα0_not.1 hα0_not.2.1 hα0_not.2.2 b0' b1' b2' b3' u h2a
      · exact hfg_le2_or_y2 d.Bhat d.hBhat_deg hBhat_not12 d.hnot0 d.hnot3 b0 b1 b2 b3 u h2b
  have hgD_eq (a : InitialData 4 K) (haG : eval a G_base ≠ 0) (b0' b1' b2' b3' : Bool) :
      eval (upperProf Q a 2) (g b0 b1 b2 b3) * D a b0' b1' b2' b3' =
        eval (upperProf Q a 1) α0 *
          eval (upperProf Q a 2) (g b0 b1 b2 b3 * f b0' b1' b2' b3' - g b0' b1' b2' b3' * f b0 b1 b2 b3) := by
    have hD0 : eval (upperProf Q a 2) (f b0 b1 b2 b3) * eval (upperProf Q a 1) α0 -
        eval (upperProf Q a 2) (g b0 b1 b2 b3) * eval (upperProf Q a 1) d.Bhat = 0 :=
      (htriv a haG).2.2.2.1 b0 b1 b2 b3 hne1 hne2
    simp only [map_sub, map_mul, D]
    linear_combination eval (upperProf Q a 2) (g b0' b1' b2' b3') * hD0
  have hindep4 (v : NonTop4) (hv : v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3) :
      v ∉ d.Bhat.vars ∧ v ∉ α0.vars := by
    refine notMem_vars_of_coprime_wronskian_eq_zero d.hBhat_ne d.hBhat_deg hα0_deg
      (fun R hR ⟨h1, h2⟩ ↦ hR.not_isUnit (hcop R h1 h2)) ?_
    by_contra hW_ne
    let Wv := d.Bhat * pderiv v α0 - α0 * pderiv v d.Bhat
    have hWv_ne : Wv ≠ 0 := sub_ne_zero.mpr hW_ne
    let w : InitialVertex 4 := lowerInitSub 1 v
    have hw_bits : w.1 2 = false ∧ w.1 3 = true := by
      rcases hv with rfl | rfl | rfl | rfl <;> decide
    apply hM
    refine eq_zero_of_eval_upperProf_zero_S8_U2 d (hM_le2 M_Zy1 false false true true rfl)
      (mul_ne_zero (mul_ne_zero hG_base_ne hnum_α0_ne) (hren 1 Wv hWv_ne)) fun a haG ↦ ?_
    rw [map_mul, map_mul, eval_rename] at haG
    have hWv_a := right_ne_zero_of_mul haG
    have hα1_num := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have hGb := left_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have hw_not_U2 (M : MvPolynomial NonTop4 K) (hM_vars : ∀ u ∈ M.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2) (t : K) :
        eval (upperProf Q (update a w t) 2) M = eval (upperProf Q a 2) M := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      rcases hM_vars u hu with hwt | rfl
      · have hlt := upperInitMap_weight_lt4 2 u hwt
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, update_of_ne]
        intro heq
        have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 2 x).1 2 = true by decide) u hwt
        have hu2 : upperInitMap 2 u = w := (upperInitMap_val_of_le2 2 u hwt).trans heq
        rw [hu2, hw_bits.1] at h1; exact Bool.false_ne_true h1
      · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA]
        have hL3 : update a w t ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 := funext fun u ↦ by
          dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
          have h1 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
          have := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq
          rw [h1, hw_bits.2] at this; exact Bool.false_ne_true this
        rw [hL3]
    let pG : Polynomial K := polyInVar w a (G_base * numU01 (Q := Q) 1 α0)
    have hpG_ev (t : K) : pG.eval t = eval (update a w t) (G_base * numU01 (Q := Q) 1 α0) :=
      eval_polyInVar w a (G_base * numU01 (Q := Q) 1 α0) t
    have hpG_ne : pG ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval (a w)) h0
      rw [hpG_ev, update_eq_self, Polynomial.eval_zero, map_mul] at this
      exact mul_ne_zero hGb hα1_num this
    set cXY := eval (upperProf Q a 2) M_XY
    set cZy1 := eval (upperProf Q a 2) M_Zy1
    let pLin : Polynomial K :=
      (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (evalZeroVar v α0)) +
        Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (pderiv v α0))) * Polynomial.C cXY -
      (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (evalZeroVar v d.Bhat)) +
        Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (pderiv v d.Bhat))) * Polynomial.C cZy1
    have hpLin_0 : pLin = 0 := by
      refine poly_eq_zero_of_eval_zero_outside pLin pG hpG_ne fun t ht ↦ ?_
      rw [hpG_ev, map_mul] at ht
      have hGb_t := left_ne_zero_of_mul ht
      have hα1_num_t := right_ne_zero_of_mul ht
      have htr_t := htriv (update a w t) hGb_t
      have hα1_ne_t : eval (upperProf Q (update a w t) 1) α0 ≠ 0 := fun h0 ↦ hα1_num_t (by
        rw [eval_numU01 d (Or.inr rfl) hα0_deg hα0_not.2.1 hα0_not.2.2 _ htr_t.1 htr_t.2.1, h0, mul_zero])
      have htr := htr_t.2.2.2.2
      have h1 := hgD_eq (update a w t) hGb_t true true false false
      have h2 := hgD_eq (update a w t) hGb_t false false true true
      have hrel_t : eval (update a w t ∘ lowerInitSub 1) α0 * eval (upperProf Q (update a w t) 2) M_XY =
          eval (update a w t ∘ lowerInitSub 1) d.Bhat * eval (upperProf Q (update a w t) 2) M_Zy1 := by
        refine mul_left_cancel₀ hα1_ne_t ?_
        linear_combination eval (upperProf Q (update a w t) 2) (g b0 b1 b2 b3) * htr -
          eval (update a w t ∘ lowerInitSub 1) α0 * h1 +
          eval (update a w t ∘ lowerInitSub 1) d.Bhat * h2
      rw [hw_not_U2 M_XY (hM_le2 M_XY true true false false rfl) t,
        hw_not_U2 M_Zy1 (hM_le2 M_Zy1 false false true true rfl) t] at hrel_t
      have hL1_lin (R : MvPolynomial NonTop4 K) (hR : R.degreeOf v ≤ 1) :
          eval (update a w t ∘ lowerInitSub 1) R =
            eval (a ∘ lowerInitSub 1) (evalZeroVar v R) + t * eval (a ∘ lowerInitSub 1) (pderiv v R) := by
        have hc : update a w t ∘ lowerInitSub 1 = update (a ∘ lowerInitSub 1) v t := by
          funext u; dsimp only [Function.comp_apply]
          by_cases hu : u = v
          · subst hu; rw [update_self, update_self]
          · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 1 he)), update_of_ne hu]; rfl
        rw [hc, eval_update_linear hR]
      rw [hL1_lin α0 (hα0_deg v), hL1_lin d.Bhat (d.hBhat_deg v)] at hrel_t
      simp only [pLin, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      linear_combination hrel_t
    have hc0 : eval (a ∘ lowerInitSub 1) (evalZeroVar v α0) * cXY -
        eval (a ∘ lowerInitSub 1) (evalZeroVar v d.Bhat) * cZy1 = 0 := by
      have := congrArg (Polynomial.eval 0) hpLin_0; simpa [pLin] using this
    have hc1 : eval (a ∘ lowerInitSub 1) (pderiv v α0) * cXY -
        eval (a ∘ lowerInitSub 1) (pderiv v d.Bhat) * cZy1 = 0 := by
      have hre : pLin = Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (evalZeroVar v α0) * cXY -
            MvPolynomial.eval (a ∘ lowerInitSub 1) (evalZeroVar v d.Bhat) * cZy1) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) (pderiv v α0) * cXY -
            MvPolynomial.eval (a ∘ lowerInitSub 1) (pderiv v d.Bhat) * cZy1) := by
        dsimp only [pLin]; simp only [map_sub, map_mul]; ring
      have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpLin_0
      rw [hre, Polynomial.coeff_add, Polynomial.coeff_C, if_neg one_ne_zero, zero_add,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
      exact this
    have hWv_eq : eval (a ∘ lowerInitSub 1) Wv =
        eval (a ∘ lowerInitSub 1) (evalZeroVar v d.Bhat) * eval (a ∘ lowerInitSub 1) (pderiv v α0) -
        eval (a ∘ lowerInitSub 1) (evalZeroVar v α0) * eval (a ∘ lowerInitSub 1) (pderiv v d.Bhat) := by
      dsimp only [Wv]
      set pb := pderiv v d.Bhat; set eb := evalZeroVar v d.Bhat
      set pa := pderiv v α0; set ea := evalZeroVar v α0
      have halg : d.Bhat * pa - α0 * pb = eb * pa - ea * pb := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg v), eq_X_mul_pderiv_add_evalZeroVar (hα0_deg v)]
        dsimp only [pb, eb, pa, ea]; ring
      rw [halg, map_sub, map_mul, map_mul]
    have hprod0 : eval (a ∘ lowerInitSub 1) Wv * cZy1 = 0 := by
      rw [hWv_eq]
      linear_combination -eval (a ∘ lowerInitSub 1) (pderiv v α0) * hc0 +
        eval (a ∘ lowerInitSub 1) (evalZeroVar v α0) * hc1
    exact (mul_eq_zero.mp hprod0).resolve_left hWv_a
  have hfZ : f false false true true = 0 := by
    dsimp only [f, expand4_coeff]
    exact MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hm ↦
      (hindep4 v3 (Or.inr (Or.inr (Or.inr rfl)))).1
        (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)))
  have hgZ : g false false true true = 0 := by
    dsimp only [g, expand4_coeff]
    exact MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hm ↦
      (hindep4 v3 (Or.inr (Or.inr (Or.inr rfl)))).2
        (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)))
  exact hM (by
    change g b0 b1 b2 b3 * f false false true true - g false false true true * f b0 b1 b2 b3 = 0
    rw [hfZ, hgZ]; ring)

set_option maxHeartbeats 800000 in
/-- Step 4A.4 (Exhaustive Branch 3): Under Case 4A, all 14 coefficients of `d.Bhat` in
`(w₂₃, w₀₂, w₂, y₁)` outside `{(true, true, false, false), (false, false, true, true)}` vanish! -/
private theorem case4A_branch3_coeffs [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) (hA12 : evalZeroVar w12Sub (topASub Q) = 0)
    (hB12 : evalZeroVar w12Sub d.Bhat ≠ 0) :
    ∀ b0 b1 b2 b3 : Bool,
      (b0, b1, b2, b3) ≠ (true, true, false, false) →
      (b0, b1, b2, b3) ≠ (false, false, true, true) →
      expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1)
        b0 b1 b2 b3 d.Bhat = 0 := by
  letI : DecidableEq K := Classical.decEq K
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  obtain ⟨hA_eq, hα0_ne, hBhat_pd12⟩ := case4A_alpha11_and_Bhat12_eq_zero d hA12 hB12
  set α0 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (pderiv w12Sub (topASub Q)))
  have hα0_deg : ∀ u : NonTop4, α0.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_evalZeroVar_le _ u _).trans ((degreeOf_evalZeroVar_le _ u _).trans
      ((degreeOf_pderiv_le w12Sub u _).trans (hA_deg u)))
  have hα0_not : w12Sub ∉ α0.vars ∧ w3Sub 0 ∉ α0.vars ∧ w3Sub 3 ∉ α0.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub)
        (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hm)),
      notMem_vars_evalZeroVar _ _,
      fun hm ↦ notMem_vars_evalZeroVar (w3Sub 3) _ (vars_evalZeroVar_subset _ _ hm)⟩
  have hBhat_not12 : w12Sub ∉ d.Bhat.vars := fun hm ↦ by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub)
    rw [hBhat_pd12, mul_zero, zero_add] at h1
    exact notMem_vars_evalZeroVar w12Sub d.Bhat (h1 ▸ hm)
  have hcop : ∀ R : MvPolynomial NonTop4 K, R ∣ d.Bhat → R ∣ α0 → IsUnit R := fun R hRB hRα ↦
    (coprime_topABSub_of_topB0 d.hyp).2.2 R
      (by rw [hA_eq]; exact dvd_mul_of_dvd_right hRα _)
      (by rw [d.hBeq]; exact dvd_mul_of_dvd_right hRB _)
  obtain ⟨G_base, hG_base_ne, htriv⟩ := case4A_triv_rel d hA_eq hα0_ne hα0_deg hα0_not hBhat_not12
  have hnum_α0_ne : numU01 (Q := Q) 1 α0 ≠ 0 := by
    obtain ⟨a₀, _, hne⟩ := numU01_ne_zero_on_S0 d (Or.inr rfl) hα0_ne hα0_deg hα0_not.1 hα0_not.2.1 hα0_not.2.2
      (S₀ := ∅) (fun _ hw ↦ absurd hw (Finset.notMem_empty _))
    exact fun h0 ↦ hne (by rw [h0, map_zero])
  have hg_zero_all : ∀ b0 b1 b2 b3 : Bool,
      (b0, b1, b2, b3) ≠ (true, true, false, false) →
      (b0, b1, b2, b3) ≠ (false, false, true, true) →
      expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 α0 = 0 := by
    intro b0 b1 b2 b3 hne1 hne2
    by_contra hg_ne
    by_cases hM : expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 α0 *
        expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true d.Bhat -
      expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) false false true true α0 *
        expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 d.Bhat = 0
    · exact case4A_branch1_false d hA_eq hα0_ne hα0_deg hα0_not hBhat_not12 hcop hG_base_ne hnum_α0_ne htriv hne1 hne2 hg_ne hM
    · exact case4A_branch2_false d hα0_deg hα0_not hBhat_not12 hcop hG_base_ne hnum_α0_ne htriv hne1 hne2 hM
  intro b0 b1 b2 b3 hne1 hne2
  refine eq_zero_of_eval_upperProf_zero_S8_U2 d
    (expand4_coeff_s8_vars d.hBhat_deg hBhat_not12 d.hnot0 d.hnot3 b0 b1 b2 b3)
    (mul_ne_zero hG_base_ne hnum_α0_ne) fun a haG ↦ ?_
  rw [map_mul] at haG
  have htr := htriv a (left_ne_zero_of_mul haG)
  have hD0 := htr.2.2.2.1 b0 b1 b2 b3 hne1 hne2
  rw [hg_zero_all b0 b1 b2 b3 hne1 hne2, map_zero, zero_mul, sub_zero] at hD0
  have hα1_ne : eval (upperProf Q a 1) α0 ≠ 0 := fun h0 ↦ right_ne_zero_of_mul haG (by
    rw [eval_numU01 d (Or.inr rfl) hα0_deg hα0_not.2.1 hα0_not.2.2 a htr.1 htr.2.1, h0, mul_zero])
  exact (mul_eq_zero.mp hD0).resolve_right hα1_ne

/-- **Elimination of Case 4A (`w₁₂ ∣ A`, `w₁₂ ∤ Bhat`):**
Uses ONLY `TopB0Data Q` (Theorems 2–3, NO `(4.0)` gauge!) so it also applies directly to Case 4C-const. -/
theorem false_of_case4A [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) (hA12 : evalZeroVar w12Sub (topASub Q) = 0)
    (hB12 : evalZeroVar w12Sub d.Bhat ≠ 0) : False := by
  classical
  have h1 := case4A_branch3_coeffs d hA12 hB12
  have hrev_w12 : revNonTop w12Sub = w12Sub := by decide
  have hA12_rev : evalZeroVar w12Sub (topASub (revDirPoly Q)) = 0 := by
    rw [topASub_revDirPoly' d.hyp.cand.multiAffine, evalZeroVar_rename_revNonTop, hrev_w12, hA12, map_zero]
  have hB12_rev : evalZeroVar w12Sub d.rev.Bhat ≠ 0 := by
    dsimp only [TopB0Data.rev]; rw [evalZeroVar_rename_revNonTop, hrev_w12]
    exact fun h0 ↦ hB12 (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  have h2_rev := case4A_branch3_coeffs d.rev hA12_rev hB12_rev
  -- Translate `h2_rev` back via `revNonTop` to `(w01, w13, w1, y2)`!
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  let u0 : NonTop4 := w2Sub 0 1 (by decide)
  let u1 : NonTop4 := w2Sub 1 3 (by decide)
  let u2 : NonTop4 := w1Sub 1
  let u3 : NonTop4 := w3Sub 2
  have hrev_uv : revNonTop v0 = u0 ∧ revNonTop v1 = u1 ∧ revNonTop v2 = u2 ∧ revNonTop v3 = u3 := by decide
  have h2 : ∀ c0 c1 c2 c3 : Bool,
      (c0, c1, c2, c3) ≠ (true, true, false, false) →
      (c0, c1, c2, c3) ≠ (false, false, true, true) →
      expand4_coeff u0 u1 u2 u3 c0 c1 c2 c3 d.Bhat = 0 := by
    intro c0 c1 c2 c3 hc1 hc2
    have hstep := h2_rev c0 c1 c2 c3 hc1 hc2
    dsimp only [TopB0Data.rev, expand4_coeff] at hstep ⊢
    have hop (v : NonTop4) (b : Bool) (P : MvPolynomial NonTop4 K) :
        (if b then pderiv v (rename revNonTop P) else evalZeroVar v (rename revNonTop P)) =
        rename revNonTop (if b then pderiv (revNonTop v) P else evalZeroVar (revNonTop v) P) := by
      cases b
      · exact evalZeroVar_rename_revNonTop v P
      · exact pderiv_rename_revNonTop v P
    change (if c3 then pderiv v3 _ else evalZeroVar v3 _) = 0 at hstep
    rw [hop v0 c0, hop v1 c1, hop v2 c2, hop v3 c3,
      hrev_uv.1, hrev_uv.2.1, hrev_uv.2.2.1, hrev_uv.2.2.2] at hstep
    exact rename_injective revNonTop revNonTop_injective (hstep.trans (map_zero _).symm)
  -- Expand `d.Bhat` in `(v0, v1, v2, v3)` and then each of the 2 remaining coefficients in `(u0, u1, u2, u3)`!
  set P1 := expand4_coeff v0 v1 v2 v3 true true false false d.Bhat
  set P2 := expand4_coeff v0 v1 v2 v3 false false true true d.Bhat
  have hBhat_v : d.Bhat = X v0 * X v1 * P1 + X v2 * X v3 * P2 := by
    conv_lhs => rw [expand4_eq v0 v1 v2 v3 d.hBhat_deg]
    have h1' (b0 b1 b2 b3 : Bool) (h1a : (b0, b1, b2, b3) ≠ (true, true, false, false))
        (h2a : (b0, b1, b2, b3) ≠ (false, false, true, true)) :
        expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat = 0 := h1 b0 b1 b2 b3 h1a h2a
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, one_mul]
    rw [h1' false false false false (by decide) (by decide),
      h1' false false false true (by decide) (by decide),
      h1' false false true false (by decide) (by decide),
      h1' false true false false (by decide) (by decide),
      h1' false true false true (by decide) (by decide),
      h1' false true true false (by decide) (by decide),
      h1' false true true true (by decide) (by decide),
      h1' true false false false (by decide) (by decide),
      h1' true false false true (by decide) (by decide),
      h1' true false true false (by decide) (by decide),
      h1' true false true true (by decide) (by decide),
      h1' true true false true (by decide) (by decide),
      h1' true true true false (by decide) (by decide),
      h1' true true true true (by decide) (by decide)]
    simp only [mul_zero, add_zero, zero_add]
    dsimp only [P1, P2]
  -- Commute `expand4_coeff u0 u1 u2 u3` with `expand4_coeff v0 v1 v2 v3` (disjoint variables!) to kill 14 coeffs of `P1, P2`!
  have hcomm_op (a b : NonTop4) (hab : a ≠ b) (ba bb : Bool) (R : MvPolynomial NonTop4 K) (hR : ∀ x, R.degreeOf x ≤ 1) :
      (if ba then pderiv a (if bb then pderiv b R else evalZeroVar b R)
       else evalZeroVar a (if bb then pderiv b R else evalZeroVar b R)) =
      (if bb then pderiv b (if ba then pderiv a R else evalZeroVar a R)
       else evalZeroVar b (if ba then pderiv a R else evalZeroVar a R)) := by
    cases ba <;> cases bb <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact evalZeroVar_comm a b R
    · exact evalZeroVar_pderiv hab (hR b)
    · exact (evalZeroVar_pderiv hab.symm (hR a)).symm
    · ext m
      simp only [MvPolynomial.coeff_pderiv, add_right_comm m (Finsupp.single a 1) (Finsupp.single b 1)]
      have h1m : (m + Finsupp.single a (1 : ℕ)) b = m b := by simp [hab.symm]
      have h2m : (m + Finsupp.single b (1 : ℕ)) a = m a := by simp [hab]
      rw [h1m, h2m]; ring
  have hP_u0 (b0 b1 b2 b3 c0 c1 c2 c3 : Bool)
      (hc1 : (c0, c1, c2, c3) ≠ (true, true, false, false))
      (hc2 : (c0, c1, c2, c3) ≠ (false, false, true, true)) :
      expand4_coeff u0 u1 u2 u3 c0 c1 c2 c3 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat) = 0 := by
    -- Push each `u`-op through all four `v`-ops one by one!
    have hdeg_op (x : NonTop4) (bx : Bool) (T : MvPolynomial NonTop4 K) (hT : ∀ y, T.degreeOf y ≤ 1) :
        ∀ y, (if bx then pderiv x T else evalZeroVar x T).degreeOf y ≤ 1 := fun y ↦ by
      cases bx <;> [exact (degreeOf_evalZeroVar_le x y T).trans (hT y); exact (degreeOf_pderiv_le x y T).trans (hT y)]
    have hpush (u : NonTop4) (hu : u ≠ v0 ∧ u ≠ v1 ∧ u ≠ v2 ∧ u ≠ v3) (bu : Bool)
        (R : MvPolynomial NonTop4 K) (hR : ∀ x, R.degreeOf x ≤ 1) :
        (if bu then pderiv u (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R)
         else evalZeroVar u (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R)) =
        expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 (if bu then pderiv u R else evalZeroVar u R) := by
      dsimp only [expand4_coeff]
      rw [hcomm_op u v3 hu.2.2.2 bu b3 _ (hdeg_op v2 b2 _ (hdeg_op v1 b1 _ (hdeg_op v0 b0 R hR))),
        hcomm_op u v2 hu.2.2.1 bu b2 _ (hdeg_op v1 b1 _ (hdeg_op v0 b0 R hR)),
        hcomm_op u v1 hu.2.1 bu b1 _ (hdeg_op v0 b0 R hR),
        hcomm_op u v0 hu.1 bu b0 R hR]
    let opU (u : NonTop4) (bu : Bool) (P : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
      if bu then pderiv u P else evalZeroVar u P
    let E0 := opU u0 c0 d.Bhat
    let E1 := opU u1 c1 E0
    let E2 := opU u2 c2 E1
    let E3 := opU u3 c3 E2
    have hstep0 : opU u0 c0 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat) =
        expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E0 := hpush u0 (by decide) c0 d.Bhat d.hBhat_deg
    have hstep1 : opU u1 c1 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E0) =
        expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E1 := hpush u1 (by decide) c1 E0 (hdeg_op u0 c0 d.Bhat d.hBhat_deg)
    have hstep2 : opU u2 c2 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E1) =
        expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E2 := hpush u2 (by decide) c2 E1 (hdeg_op u1 c1 E0 (hdeg_op u0 c0 d.Bhat d.hBhat_deg))
    have hstep3 : opU u3 c3 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E2) =
        expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E3 := hpush u3 (by decide) c3 E2 (hdeg_op u2 c2 E1 (hdeg_op u1 c1 E0 (hdeg_op u0 c0 d.Bhat d.hBhat_deg)))
    have htot : expand4_coeff u0 u1 u2 u3 c0 c1 c2 c3 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat) =
        expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E3 :=
      calc expand4_coeff u0 u1 u2 u3 c0 c1 c2 c3 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat)
          = opU u3 c3 (opU u2 c2 (opU u1 c1 (opU u0 c0 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat)))) := rfl
        _ = opU u3 c3 (opU u2 c2 (opU u1 c1 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E0))) := by rw [hstep0]
        _ = opU u3 c3 (opU u2 c2 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E1)) := by rw [hstep1]
        _ = opU u3 c3 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E2) := by rw [hstep2]
        _ = expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 E3 := hstep3
    have hE3 : E3 = 0 := h2 c0 c1 c2 c3 hc1 hc2
    rw [htot, hE3]
    dsimp only [expand4_coeff]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp
  set b11 := expand4_coeff u0 u1 u2 u3 true true false false P1
  set b21 := expand4_coeff u0 u1 u2 u3 false false true true P1
  set b12 := expand4_coeff u0 u1 u2 u3 true true false false P2
  set b22 := expand4_coeff u0 u1 u2 u3 false false true true P2
  have hP_exp (b0 b1 b2 b3 : Bool) :
      expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat =
        X u0 * X u1 * expand4_coeff u0 u1 u2 u3 true true false false (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat) +
        X u2 * X u3 * expand4_coeff u0 u1 u2 u3 false false true true (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat) := by
    conv_lhs => rw [expand4_eq u0 u1 u2 u3 (expand4_coeff_deg _ _ _ _ b0 b1 b2 b3 d.hBhat_deg)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, one_mul]
    rw [hP_u0 b0 b1 b2 b3 false false false false (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 false false false true (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 false false true false (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 false true false false (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 false true false true (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 false true true false (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 false true true true (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 true false false false (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 true false false true (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 true false true false (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 true false true true (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 true true false true (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 true true true false (by decide) (by decide),
      hP_u0 b0 b1 b2 b3 true true true true (by decide) (by decide)]
    simp only [mul_zero, add_zero, zero_add]
  have hBhat_4 : d.Bhat =
      X v0 * X v1 * X u0 * X u1 * b11 + X v0 * X v1 * X u2 * X u3 * b21 +
      X v2 * X v3 * X u0 * X u1 * b12 + X v2 * X v3 * X u2 * X u3 * b22 := by
    conv_lhs =>
      rw [hBhat_v]
      dsimp only [P1, P2]
      rw [hP_exp true true false false, hP_exp false false true true]
    dsimp only [b11, b21, b12, b22, P1, P2]; ring
  -- Each `b_{ij}` only depends on `{bSub, w1Sub 0, w1Sub 3, w2Sub 0 3}`!
  have hBhat_not12 : w12Sub ∉ d.Bhat.vars := fun hm ↦ by
    obtain ⟨_, _, hpd12⟩ := case4A_alpha11_and_Bhat12_eq_zero d hA12 hB12
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub)
    rw [hpd12, mul_zero, zero_add] at h1
    exact notMem_vars_evalZeroVar w12Sub d.Bhat (h1 ▸ hm)
  have hbij_vars (b0 b1 b2 b3 c0 c1 c2 c3 : Bool) :
      ∀ w ∈ (expand4_coeff u0 u1 u2 u3 c0 c1 c2 c3 (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat)).vars,
        w = bSub ∨ w = w1Sub 0 ∨ w = w1Sub 3 ∨ w = w2Sub 0 3 (by decide) := fun w hw ↦ by
    have hu_sub := expand4_coeff_vars_sub u0 u1 u2 u3 c0 c1 c2 c3 _ hw
    have hv_sub := expand4_coeff_vars_sub v0 v1 v2 v3 b0 b1 b2 b3 d.Bhat hu_sub
    have hnm_u := expand4_coeff_notMem (v₀ := u0) (v₁ := u1) (v₂ := u2) (v₃ := u3) c0 c1 c2 c3 (expand4_coeff_deg v0 v1 v2 v3 b0 b1 b2 b3 d.hBhat_deg)
    have hnm_v := expand4_coeff_notMem (v₀ := v0) (v₁ := v1) (v₂ := v2) (v₃ := v3) b0 b1 b2 b3 d.hBhat_deg
    have hall : ∀ x : NonTop4, x ∈ ([w12Sub, w3Sub 0, w3Sub 3, v0, v1, v2, v3, u0, u1, u2, u3,
        bSub, w1Sub 0, w1Sub 3, w2Sub 0 3 (by decide)] : List NonTop4) := by decide
    have hmem := hall w
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
    · exact absurd hv_sub hBhat_not12
    · exact absurd hv_sub d.hnot0
    · exact absurd hv_sub d.hnot3
    · exact absurd hu_sub hnm_v.1
    · exact absurd hu_sub hnm_v.2.1
    · exact absurd hu_sub hnm_v.2.2.1
    · exact absurd hu_sub hnm_v.2.2.2
    · exact absurd hw hnm_u.1
    · exact absurd hw hnm_u.2.1
    · exact absurd hw hnm_u.2.2.1
    · exact absurd hw hnm_u.2.2.2
    · exact hrest
  -- Apply `rename s1Collapse4` to `hBhat_4` using `d.hBhat_s1 : rename s1Collapse4 d.Bhat = 0`!
  have hs1 := d.hBhat_s1
  rw [hBhat_4] at hs1
  simp only [map_add, map_mul, rename_X,
    show s1Collapse4 v0 = w12Sub by decide, show s1Collapse4 v1 = v1 by decide,
    show s1Collapse4 v2 = u2 by decide, show s1Collapse4 v3 = v3 by decide,
    show s1Collapse4 u0 = u0 by decide, show s1Collapse4 u1 = w12Sub by decide,
    show s1Collapse4 u2 = u2 by decide, show s1Collapse4 u3 = u3 by decide] at hs1
  have hnot_s1 (R : MvPolynomial NonTop4 K)
      (hR : ∀ w ∈ R.vars, w = bSub ∨ w = w1Sub 0 ∨ w = w1Sub 3 ∨ w = w2Sub 0 3 (by decide))
      (x : NonTop4) (hx : x = u0 ∨ x = v1 ∨ x = v3 ∨ x = u3) :
      x ∉ (rename s1Collapse4 R).vars := fun hm ↦ by
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 R hm)
    rcases hR w hw with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl <;> (revert heq; decide)
  have hkill_s1 (R : MvPolynomial NonTop4 K)
      (hR : ∀ w ∈ R.vars, w = bSub ∨ w = w1Sub 0 ∨ w = w1Sub 3 ∨ w = w2Sub 0 3 (by decide))
      (h0 : rename s1Collapse4 R = 0) : R = 0 := by
    let S := {w : NonTop4 // w ∈ R.vars}
    obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := R)
      (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
    have hinjS : Injective (s1Collapse4 ∘ Subtype.val : S → NonTop4) := fun a b hab ↦ Subtype.ext (by
      dsimp only [Function.comp_apply] at hab
      rcases hR a.1 a.2 with ha | ha | ha | ha <;> rcases hR b.1 b.2 with hb | hb | hb | hb <;>
        (rw [ha, hb] at hab ⊢; try (revert hab; decide)))
    rw [← hR', rename_rename] at h0
    rw [← hR', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
  have hpd_kill (x y : NonTop4) (hx : x = u0 ∨ x = v1 ∨ x = v3 ∨ x = u3)
      (hy : y = u0 ∨ y = v1 ∨ y = v3 ∨ y = u3) :
      pderiv x (pderiv y (rename s1Collapse4 b11)) = 0 ∧ pderiv x (pderiv y (rename s1Collapse4 b21)) = 0 ∧
      pderiv x (pderiv y (rename s1Collapse4 b12)) = 0 ∧ pderiv x (pderiv y (rename s1Collapse4 b22)) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars (hnot_s1 _ (hbij_vars _ _ _ _ _ _ _ _) y hy), map_zero]
  have hX_s1_ne (z : NonTop4) : (X z : MvPolynomial NonTop4 K) ≠ 0 := X_ne_zero z
  -- Differentiate `hs1` in `(u0, v1)`, `(v1, u3)`, `(u0, v3)`, `(v3, u3)`!
  have hb11_0 : b11 = 0 := by
    have hpd := congrArg (fun P ↦ pderiv u0 (pderiv v1 P)) hs1
    rw [map_zero, map_zero] at hpd
    have hns11 := hnot_s1 b11 (hbij_vars true true false false true true false false)
    have hns21 := hnot_s1 b21 (hbij_vars true true false false false false true true)
    have hns12 := hnot_s1 b12 (hbij_vars false false true true true true false false)
    have hns22 := hnot_s1 b22 (hbij_vars false false true true false false true true)
    simp only [map_add, pderiv_mul', pderiv_X_self,
      pderiv_X_of_ne (by decide : v1 ≠ w12Sub), pderiv_X_of_ne (by decide : v1 ≠ u0),
      pderiv_X_of_ne (by decide : v1 ≠ u2), pderiv_X_of_ne (by decide : v1 ≠ u3),
      pderiv_X_of_ne (by decide : v1 ≠ v3),
      pderiv_X_of_ne (by decide : u0 ≠ w12Sub), pderiv_X_of_ne (by decide : u0 ≠ v1),
      pderiv_X_of_ne (by decide : u0 ≠ u2), pderiv_X_of_ne (by decide : u0 ≠ u3),
      pderiv_X_of_ne (by decide : u0 ≠ v3),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns11 v1 (Or.inr (Or.inl rfl))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns21 v1 (Or.inr (Or.inl rfl))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns12 v1 (Or.inr (Or.inl rfl))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns22 v1 (Or.inr (Or.inl rfl))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns11 u0 (Or.inl rfl)),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns21 u0 (Or.inl rfl)),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns12 u0 (Or.inl rfl)),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns22 u0 (Or.inl rfl)),
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at hpd
    have hfac : (X w12Sub * X w12Sub : MvPolynomial NonTop4 K) * rename s1Collapse4 b11 = 0 := by linear_combination hpd
    exact hkill_s1 b11 (hbij_vars true true false false true true false false)
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hX_s1_ne _) (hX_s1_ne _)))
  have hb21_0 : b21 = 0 := by
    have hpd := congrArg (fun P ↦ pderiv u3 (pderiv v1 P)) hs1
    rw [map_zero, map_zero] at hpd
    have hns11 := hnot_s1 b11 (hbij_vars true true false false true true false false)
    have hns21 := hnot_s1 b21 (hbij_vars true true false false false false true true)
    have hns12 := hnot_s1 b12 (hbij_vars false false true true true true false false)
    have hns22 := hnot_s1 b22 (hbij_vars false false true true false false true true)
    simp only [map_add, pderiv_mul', pderiv_X_self,
      pderiv_X_of_ne (by decide : v1 ≠ w12Sub), pderiv_X_of_ne (by decide : v1 ≠ u0),
      pderiv_X_of_ne (by decide : v1 ≠ u2), pderiv_X_of_ne (by decide : v1 ≠ u3),
      pderiv_X_of_ne (by decide : v1 ≠ v3),
      pderiv_X_of_ne (by decide : u3 ≠ w12Sub), pderiv_X_of_ne (by decide : u3 ≠ v1),
      pderiv_X_of_ne (by decide : u3 ≠ u2), pderiv_X_of_ne (by decide : u3 ≠ u0),
      pderiv_X_of_ne (by decide : u3 ≠ v3),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns11 v1 (Or.inr (Or.inl rfl))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns21 v1 (Or.inr (Or.inl rfl))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns12 v1 (Or.inr (Or.inl rfl))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns22 v1 (Or.inr (Or.inl rfl))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns11 u3 (Or.inr (Or.inr (Or.inr rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns21 u3 (Or.inr (Or.inr (Or.inr rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns12 u3 (Or.inr (Or.inr (Or.inr rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns22 u3 (Or.inr (Or.inr (Or.inr rfl)))),
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at hpd
    have hfac : (X w12Sub * X u2 : MvPolynomial NonTop4 K) * rename s1Collapse4 b21 = 0 := by linear_combination hpd
    exact hkill_s1 b21 (hbij_vars true true false false false false true true)
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hX_s1_ne _) (hX_s1_ne _)))
  have hb12_0 : b12 = 0 := by
    have hpd := congrArg (fun P ↦ pderiv u0 (pderiv v3 P)) hs1
    rw [map_zero, map_zero] at hpd
    have hns11 := hnot_s1 b11 (hbij_vars true true false false true true false false)
    have hns21 := hnot_s1 b21 (hbij_vars true true false false false false true true)
    have hns12 := hnot_s1 b12 (hbij_vars false false true true true true false false)
    have hns22 := hnot_s1 b22 (hbij_vars false false true true false false true true)
    simp only [map_add, pderiv_mul', pderiv_X_self,
      pderiv_X_of_ne (by decide : v3 ≠ w12Sub), pderiv_X_of_ne (by decide : v3 ≠ u0),
      pderiv_X_of_ne (by decide : v3 ≠ u2), pderiv_X_of_ne (by decide : v3 ≠ u3),
      pderiv_X_of_ne (by decide : v3 ≠ v1),
      pderiv_X_of_ne (by decide : u0 ≠ w12Sub), pderiv_X_of_ne (by decide : u0 ≠ v1),
      pderiv_X_of_ne (by decide : u0 ≠ u2), pderiv_X_of_ne (by decide : u0 ≠ u3),
      pderiv_X_of_ne (by decide : u0 ≠ v3),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns11 v3 (Or.inr (Or.inr (Or.inl rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns21 v3 (Or.inr (Or.inr (Or.inl rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns12 v3 (Or.inr (Or.inr (Or.inl rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns22 v3 (Or.inr (Or.inr (Or.inl rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns11 u0 (Or.inl rfl)),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns21 u0 (Or.inl rfl)),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns12 u0 (Or.inl rfl)),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns22 u0 (Or.inl rfl)),
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at hpd
    have hfac : (X u2 * X w12Sub : MvPolynomial NonTop4 K) * rename s1Collapse4 b12 = 0 := by linear_combination hpd
    exact hkill_s1 b12 (hbij_vars false false true true true true false false)
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hX_s1_ne _) (hX_s1_ne _)))
  have hb22_0 : b22 = 0 := by
    have hpd := congrArg (fun P ↦ pderiv u3 (pderiv v3 P)) hs1
    rw [map_zero, map_zero] at hpd
    have hns11 := hnot_s1 b11 (hbij_vars true true false false true true false false)
    have hns21 := hnot_s1 b21 (hbij_vars true true false false false false true true)
    have hns12 := hnot_s1 b12 (hbij_vars false false true true true true false false)
    have hns22 := hnot_s1 b22 (hbij_vars false false true true false false true true)
    simp only [map_add, pderiv_mul', pderiv_X_self,
      pderiv_X_of_ne (by decide : v3 ≠ w12Sub), pderiv_X_of_ne (by decide : v3 ≠ u0),
      pderiv_X_of_ne (by decide : v3 ≠ u2), pderiv_X_of_ne (by decide : v3 ≠ u3),
      pderiv_X_of_ne (by decide : v3 ≠ v1),
      pderiv_X_of_ne (by decide : u3 ≠ w12Sub), pderiv_X_of_ne (by decide : u3 ≠ v1),
      pderiv_X_of_ne (by decide : u3 ≠ u2), pderiv_X_of_ne (by decide : u3 ≠ u0),
      pderiv_X_of_ne (by decide : u3 ≠ v3),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns11 v3 (Or.inr (Or.inr (Or.inl rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns21 v3 (Or.inr (Or.inr (Or.inl rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns12 v3 (Or.inr (Or.inr (Or.inl rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns22 v3 (Or.inr (Or.inr (Or.inl rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns11 u3 (Or.inr (Or.inr (Or.inr rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns21 u3 (Or.inr (Or.inr (Or.inr rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns12 u3 (Or.inr (Or.inr (Or.inr rfl)))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hns22 u3 (Or.inr (Or.inr (Or.inr rfl)))),
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at hpd
    have hfac : (X u2 * X u2 : MvPolynomial NonTop4 K) * rename s1Collapse4 b22 = 0 := by linear_combination hpd
    exact hkill_s1 b22 (hbij_vars false false true true false false true true)
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hX_s1_ne _) (hX_s1_ne _)))
  exact d.hBhat_ne (by rw [hBhat_4, hb11_0, hb21_0, hb12_0, hb22_0]; ring)

end TopB0Part2b
end
end IntegrableSystems.BHCC.GlobalO1Branch2W2
