module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part3a

/-!
# World II Subcase S2 (`G ≡ 0`, `Q ∈ J_c`) with `topB(Q) = 0`: Part 3b (Case 4B `f` Constant & Full `false_of_case4B`)

Pure-kernel formalization of the remaining half of Section 5.2 (Case 4B-2, `f` constant) of
`docs/conjectures/o1-s2-jc-topb0-proof.md` (accepted in `20261202-O1-s2-jc-topb0-r3`) over
**every infinite field `K` of arbitrary characteristic**:

- **Section 0:** `Case4BConstData d` + reversal `Case4BConstData.rev`, coprimality
  `IsRelPrime At11 Bstar`, global cleared `(U₁', U₂')` ratio identity
  `At11(U₁') * Bstar(U₂') = Bstar(U₁') * At11(U₂')`, and the 10-monomial coefficient lemma
  for `f(X, Y, Z, -N/D) = 0` (`N = k k' X Y Z`, `D = k' X Z + k Y Z + X Y + k k' r₁ X Y Z`).
- **Section 1:** Elimination of `λ(Q) = 0` and Branch A **without reversal** (`case4B_const_branchB`),
  giving `B* = q₁ E + q₂ (y₁ w₂₃ w₀₂ w₂)` for EVERY `Case4BConstData d`!
- **Section 2:** Exhaustive Branch B for both `Q` and `rev Q`, exact 4-term tensor expansion
  of `B*` over `{E, y₁ w₂₃ w₀₂ w₂} × {E_rev, y₂ w₀₁ w₁₃ w₁}`, triangular elimination on `S₁⁽⁰⁾`
  with pivots `(k'² x₁² x₂², k' x₁² x₂², k' x₁² x₂², x₁² x₂²)` forcing `B* = 0`
  (`false_of_case4B_const`), and the combined Case 4B elimination theorem **`false_of_case4B`**.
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

section TopB0Part3b

variable {K : Type*} [Field K]

theorem evalZeroVar_X_of_ne {σ : Type*} [DecidableEq σ] {v u : σ} (h : u ≠ v) :
    evalZeroVar v (X u : MvPolynomial σ K) = X u := by
  simp [evalZeroVar, h]

theorem evalZeroVar_C {σ : Type*} [DecidableEq σ] (v : σ) (r : K) :
    evalZeroVar v (C r : MvPolynomial σ K) = C r := by
  simp [evalZeroVar]

theorem evalZeroVar_zero {σ : Type*} [DecidableEq σ] (v : σ) :
    evalZeroVar v (0 : MvPolynomial σ K) = 0 := map_zero _

/-! ## Section 0. `Case4BConstData`, Global `R₁₁(U₁') = R₁₁(U₂')`, and the 3-Variable Coefficient Lemma -/

/-- Normal form for Subcase 4B-2 with constant `f`:
`Bhat = w₁₂ * B*`, `A = w₁₂ y₀ (k⁻¹ B*) + w₁₂ y₃ (k'⁻¹ B*) + y₀ y₃ ((k k')⁻¹ B* + w₁₂ Ã₁₁)`. -/
structure Case4BConstData {Q : MvPolynomial (Vertex 4) K} (d : TopB0Data Q) where
  Bstar : MvPolynomial NonTop4 K
  At11  : MvPolynomial NonTop4 K
  k     : K
  k'    : K
  hk_ne : k ≠ 0
  hk'_ne : k' ≠ 0
  hBhat : d.Bhat = X w12Sub * Bstar
  hA    : topASub Q =
    X w12Sub * X (w3Sub 0) * (C k⁻¹ * Bstar) +
    X w12Sub * X (w3Sub 3) * (C k'⁻¹ * Bstar) +
    X (w3Sub 0) * X (w3Sub 3) * (C (k * k')⁻¹ * Bstar + X w12Sub * At11)
  hBstar_ne  : Bstar ≠ 0
  hBstar_not : w12Sub ∉ Bstar.vars ∧ w3Sub 0 ∉ Bstar.vars ∧ w3Sub 3 ∉ Bstar.vars
  hAt11_not  : w12Sub ∉ At11.vars ∧ w3Sub 0 ∉ At11.vars ∧ w3Sub 3 ∉ At11.vars
  hBstar_deg : ∀ u : NonTop4, Bstar.degreeOf u ≤ 1
  hAt11_deg  : ∀ u : NonTop4, At11.degreeOf u ≤ 1

/-- Reversal of `Case4BConstData d`: swaps `k ↔ k'` and renames `Bstar, At11` via `revNonTop`. -/
def Case4BConstData.rev [Infinite K] {Q : MvPolynomial (Vertex 4) K} {d : TopB0Data Q}
    (c : Case4BConstData d) : Case4BConstData d.rev where
  Bstar := rename revNonTop c.Bstar
  At11  := rename revNonTop c.At11
  k     := c.k'
  k'    := c.k
  hk_ne := c.hk'_ne
  hk'_ne := c.hk_ne
  hBhat := by
    change rename revNonTop d.Bhat = X w12Sub * rename revNonTop c.Bstar
    rw [c.hBhat, map_mul, rename_X, revNonTop_w12Sub]
  hA := by
    rw [topASub_revDirPoly' d.hyp.cand.multiAffine, c.hA]
    simp only [map_add, map_mul, rename_X, rename_C, revNonTop_w12Sub, revNonTop_w3Sub_0, revNonTop_w3Sub_3]
    have hm : c.k' * c.k = c.k * c.k' := mul_comm _ _
    rw [hm]; ring
  hBstar_ne := fun h0 ↦ c.hBstar_ne (rename_injective _ revNonTop_involutive.injective (h0.trans (map_zero _).symm))
  hBstar_not := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
      have h' := congrArg revNonTop heq; rw [revNonTop_involutive] at h'
      subst h'
      first
      | exact c.hBstar_not.1 (by rwa [revNonTop_w12Sub] at hu)
      | exact c.hBstar_not.2.2 (by rwa [revNonTop_w3Sub_0] at hu)
      | exact c.hBstar_not.2.1 (by rwa [revNonTop_w3Sub_3] at hu)
  hAt11_not := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
      have h' := congrArg revNonTop heq; rw [revNonTop_involutive] at h'
      subst h'
      first
      | exact c.hAt11_not.1 (by rwa [revNonTop_w12Sub] at hu)
      | exact c.hAt11_not.2.2 (by rwa [revNonTop_w3Sub_0] at hu)
      | exact c.hAt11_not.2.1 (by rwa [revNonTop_w3Sub_3] at hu)
  hBstar_deg := fun u ↦ by
    have h1 : u = revNonTop (revNonTop u) := (revNonTop_involutive u).symm
    conv_lhs => rw [h1]
    rw [degreeOf_rename_of_injective revNonTop_involutive.injective]; exact c.hBstar_deg _
  hAt11_deg := fun u ↦ by
    have h1 : u = revNonTop (revNonTop u) := (revNonTop_involutive u).symm
    conv_lhs => rw [h1]
    rw [degreeOf_rename_of_injective revNonTop_involutive.injective]; exact c.hAt11_deg _

/-- Construct `Case4BConstData c.toTopB0Data` from `Case4BData Q` and `c.p = C lam * c.q`. -/
def case4BConstData_of_const {Q : MvPolynomial (Vertex 4) K}
    (c : Case4BData Q) {lam : K} (hlam : c.p = C lam * c.q) : Case4BConstData c.toTopB0Data := by
  have hlam_ne : lam ≠ 0 := fun h0 ↦ c.hp_ne (by rw [hlam, h0, map_zero, zero_mul])
  have hq0_ne : rename tuple0 c.q ≠ 0 := fun h0 ↦ c.hq_ne (rename_injective _ tuple0_injective (h0.trans (map_zero _).symm))
  have hq3_ne : rename tuple3 c.q ≠ 0 := fun h0 ↦ c.hq_ne (rename_injective _ tuple3_injective (h0.trans (map_zero _).symm))
  have hqB_ne : rename tupleBot c.q ≠ 0 := fun h0 ↦ c.hq_ne (rename_injective _ tupleBot_injective (h0.trans (map_zero _).symm))
  have hqM_ne : rename tupleM c.q ≠ 0 := fun h0 ↦ c.hq_ne (rename_injective _ tupleM_injective (h0.trans (map_zero _).symm))
  have hAt10_eq : c.At10 = C c.k⁻¹ * c.Bstar := by
    have h1 := c.hAt10_rat
    rw [hlam, map_mul, map_mul, rename_C, rename_C] at h1
    have h2 : (C lam * rename tuple0 c.q * rename tupleM c.q) * (C c.k * c.At10 - c.Bstar) = 0 := by
      linear_combination h1
    have h3 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (mul_ne_zero (by rwa [Ne, C_eq_zero]) hq0_ne) hqM_ne))
    calc c.At10 = C c.k⁻¹ * (C c.k * c.At10) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ c.hk_ne, map_one, one_mul]
      _ = C c.k⁻¹ * c.Bstar := by rw [h3]
  have hAt01_eq : c.At01 = C c.k'⁻¹ * c.Bstar := by
    have h1 := c.hAt01_rat
    rw [hlam, map_mul, map_mul, rename_C, rename_C] at h1
    have h2 : (C lam * rename tuple3 c.q * rename tupleM c.q) * (C c.k' * c.At01 - c.Bstar) = 0 := by
      linear_combination h1
    have h3 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (mul_ne_zero (by rwa [Ne, C_eq_zero]) hq3_ne) hqM_ne))
    calc c.At01 = C c.k'⁻¹ * (C c.k' * c.At01) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ c.hk'_ne, map_one, one_mul]
      _ = C c.k'⁻¹ * c.Bstar := by rw [h3]
  have hA11_eq : c.A11 = C (c.k * c.k')⁻¹ * c.Bstar := by
    have h1 := c.hA11_rat
    simp only [hlam, map_mul, rename_C] at h1
    have h2 : (C lam * rename tupleBot c.q * rename tupleM c.q) * (C (c.k * c.k') * c.A11 - c.Bstar) = 0 := by
      rw [map_mul]; linear_combination h1
    have h3 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (mul_ne_zero (by rwa [Ne, C_eq_zero]) hqB_ne) hqM_ne))
    calc c.A11 = C (c.k * c.k')⁻¹ * (C (c.k * c.k') * c.A11) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero c.hk_ne c.hk'_ne), map_one, one_mul]
      _ = C (c.k * c.k')⁻¹ * c.Bstar := by rw [h3]
  exact {
    Bstar := c.Bstar, At11 := c.At11, k := c.k, k' := c.k',
    hk_ne := c.hk_ne, hk'_ne := c.hk'_ne, hBhat := c.hBhat_eq,
    hA := by rw [c.hA_nf, hAt10_eq, hAt01_eq, hA11_eq],
    hBstar_ne := c.hBstar_ne, hBstar_not := c.hBstar_not, hAt11_not := c.hAt11_not,
    hBstar_deg := c.hBstar_deg, hAt11_deg := c.hAt11_deg }

/-- Coprimality `IsRelPrime c.At11 c.Bstar` from `coprime_topABSub_of_topB0 d.hyp`. -/
theorem case4BConst_isRelPrime [Infinite K] {Q : MvPolynomial (Vertex 4) K} {d : TopB0Data Q}
    (c : Case4BConstData d) : IsRelPrime c.At11 c.Bstar := by
  intro g hgA hgB
  have hA : g ∣ topASub Q := by
    rw [c.hA]
    refine dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hgB _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hgB _) _))
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hgB _) (dvd_mul_of_dvd_right hgA _)) _)
  have hB : g ∣ topBSub Q := by
    rw [d.hBeq, c.hBhat]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hgB _) _
  exact (coprime_topABSub_of_topB0 d.hyp).2.2 g hA hB

/-- `bSub` cannot be absent from BOTH `c.At11` and `c.Bstar` (contradicts `wronskianSub_ne_zero_of_topB0 d.hyp bSub`). -/
theorem case4BConst_not_both_indep_b [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {d : TopB0Data Q} (c : Case4BConstData d)
    (hA : bSub ∉ c.At11.vars) (hB : bSub ∉ c.Bstar.vars) : False := by
  have h1 : bSub ∉ (topASub Q).vars := by
    rw [c.hA]
    have hnot_add (P R : MvPolynomial NonTop4 K) (h1 : bSub ∉ P.vars) (h2 : bSub ∉ R.vars) :
        bSub ∉ (P + R).vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h)).elim h1 h2
    have hnot_mul (P R : MvPolynomial NonTop4 K) (h1 : bSub ∉ P.vars) (h2 : bSub ∉ R.vars) :
        bSub ∉ (P * R).vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim h1 h2
    have hX (v : NonTop4) (hv : v ≠ bSub) : bSub ∉ (X v : MvPolynomial NonTop4 K).vars := by
      rw [MvPolynomial.vars_X, Finset.mem_singleton]; exact hv.symm
    have hC (r : K) : bSub ∉ (C r : MvPolynomial NonTop4 K).vars := by simp [MvPolynomial.vars_C]
    exact hnot_add _ _
      (hnot_add _ _ (hnot_mul _ _ (hnot_mul _ _ (hX _ (by decide)) (hX _ (by decide))) (hnot_mul _ _ (hC _) hB))
        (hnot_mul _ _ (hnot_mul _ _ (hX _ (by decide)) (hX _ (by decide))) (hnot_mul _ _ (hC _) hB)))
      (hnot_mul _ _ (hnot_mul _ _ (hX _ (by decide)) (hX _ (by decide)))
        (hnot_add _ _ (hnot_mul _ _ (hC _) hB) (hnot_mul _ _ (hX _ (by decide)) hA)))
  have h2 : bSub ∉ (topBSub Q).vars := by
    rw [d.hBeq, c.hBhat]
    have hnot_mul (P R : MvPolynomial NonTop4 K) (h1 : bSub ∉ P.vars) (h2 : bSub ∉ R.vars) :
        bSub ∉ (P * R).vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim h1 h2
    have hX (v : NonTop4) (hv : v ≠ bSub) : bSub ∉ (X v : MvPolynomial NonTop4 K).vars := by
      rw [MvPolynomial.vars_X, Finset.mem_singleton]; exact hv.symm
    exact hnot_mul _ _ (hnot_mul _ _ (hX _ (by decide)) (hX _ (by decide))) (hnot_mul _ _ (hX _ (by decide)) hB)
  apply wronskianSub_ne_zero_of_topB0 d.hyp bSub
  rw [wronskianSub, MvPolynomial.pderiv_eq_zero_of_notMem_vars h1, MvPolynomial.pderiv_eq_zero_of_notMem_vars h2,
    zero_mul, mul_zero, sub_self]

/-- **Global `U₁'`–`U₂'` Ratio Identity:** For EVERY `a : InitialData 4 K` with
`A(L₁'), A(L₂'), A(L₃') ≠ 0`, `At11(U₁') * Bstar(U₂') = Bstar(U₁') * At11(U₂')`! -/
theorem case4BConst_R11_U1_eq_U2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {d : TopB0Data Q} (c : Case4BConstData d) :
    ∀ a : InitialData 4 K,
      eval (a ∘ lowerInitSub 1) (topASub Q) ≠ 0 →
      eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 →
      eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 →
      eval (upperProf Q a 1) c.At11 * eval (upperProf Q a 2) c.Bstar =
        eval (upperProf Q a 1) c.Bstar * eval (upperProf Q a 2) c.At11 := by
  have hMA := d.hyp.cand.multiAffine
  let Diff : MvPolynomial (InitialVertex 4) K :=
    numU01 (Q := Q) 1 c.At11 * numU2_V12 (Q := Q) c.Bstar -
    numU01 (Q := Q) 1 c.Bstar * numU2_V12 (Q := Q) c.At11
  -- Build a nonzero guard `G` where `∀ m, A(L_m') ≠ 0`, `z_0 ≠ 0`, `z_4 ≠ 0`, and `a04V ≠ 0`!
  let G : MvPolynomial (InitialVertex 4) K :=
    X a04V * X a01V * X a34V *
    rename (lowerInitSub 0) (topASub Q) *
    rename (lowerInitSub 1) (topASub Q) *
    rename (lowerInitSub 2) (topASub Q) *
    rename (lowerInitSub 3) (topASub Q) *
    rename (lowerInitSub 4) (topASub Q) *
    rename (lowerInitSub 0) d.Bhat *
    rename (lowerInitSub 4) d.Bhat
  have hG_ne : G ≠ 0 := by
    have hA (m : Fin 5) : rename (lowerInitSub m) (topASub Q) ≠ 0 := fun h ↦
      (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective m) (h.trans (map_zero _).symm))
    have hB (m : Fin 5) : rename (lowerInitSub m) d.Bhat ≠ 0 := fun h ↦
      d.hBhat_ne (rename_injective _ (lowerInitSub_injective m) (h.trans (map_zero _).symm))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero a04V) (X_ne_zero a01V)) (X_ne_zero a34V))
        (hA 0)) (hA 1)) (hA 2)) (hA 3)) (hA 4)) (hB 0)) (hB 4)
  have hDiff0 : Diff = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
    dsimp only [G] at ha
    simp only [map_mul, eval_X, eval_rename] at ha
    have hB4 := right_ne_zero_of_mul ha; have r9 := left_ne_zero_of_mul ha
    have hB0 := right_ne_zero_of_mul r9; have r8 := left_ne_zero_of_mul r9
    have hA4 := right_ne_zero_of_mul r8; have r7 := left_ne_zero_of_mul r8
    have hA3 := right_ne_zero_of_mul r7; have r6 := left_ne_zero_of_mul r7
    have hA2 := right_ne_zero_of_mul r6; have r5 := left_ne_zero_of_mul r6
    have hA1 := right_ne_zero_of_mul r5; have r4 := left_ne_zero_of_mul r5
    have hA0 := right_ne_zero_of_mul r4; have r3 := left_ne_zero_of_mul r4
    have ha34 := right_ne_zero_of_mul r3; have r2 := left_ne_zero_of_mul r3
    have ha01 := right_ne_zero_of_mul r2; have ha04 := left_ne_zero_of_mul r2
    have hA_all (m : Fin 5) : eval (a ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact hA0
      · exact hA1
      · exact hA2
      · exact hA3
      · exact hA4
    have hz := lowerZ_eq_4_0 d a
    have hz0 : lowerZ Q id a 0 ≠ 0 := by
      rw [hz.1]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha01 ha04) hB0)) hA0
    have hz4 : lowerZ Q id a 4 ≠ 0 := by
      rw [hz.2.2.2.2]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha04 ha34) hB4)) hA4
    have hcr := cross_U1_U2_4_2 d a hA_all hz0 hz4
    have hw12 (r : Fin 5) (hr : r = 1 ∨ r = 2) : upperProf Q a r w12Sub = a a04V := by
      have hlt := upperInitMap_weight_lt4 r w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt,
        show (⟨Fin.insertNth r true w12Sub.1, hlt⟩ : InitialVertex 4) = a04V by
          rcases hr with rfl | rfl <;> (apply Subtype.ext; dsimp only; decide)]
    have hy0 (r : Fin 5) (hr : r = 1 ∨ r = 2) : upperProf Q a r (w3Sub 0) = lowerZ Q id a 0 := by
      rw [show w3Sub 0 = upSlot r 0 by rcases hr with rfl | rfl <;> decide]
      exact upperProf_upSlot Q a (by rcases hr with rfl | rfl <;> decide)
    have hy3 (r : Fin 5) (hr : r = 1 ∨ r = 2) : upperProf Q a r (w3Sub 3) = lowerZ Q id a 4 := by
      rw [show w3Sub 3 = upSlot r 4 by rcases hr with rfl | rfl <;> decide]
      exact upperProf_upSlot Q a (by rcases hr with rfl | rfl <;> decide)
    rw [c.hBhat, c.hA] at hcr
    simp only [map_add, map_mul, eval_X, eval_C, hw12 1 (Or.inl rfl), hw12 2 (Or.inr rfl),
      hy0 1 (Or.inl rfl), hy0 2 (Or.inr rfl), hy3 1 (Or.inl rfl), hy3 2 (Or.inr rfl)] at hcr
    have hfac : (a a04V ^ 2 * lowerZ Q id a 0 * lowerZ Q id a 4) *
        (eval (upperProf Q a 1) c.At11 * eval (upperProf Q a 2) c.Bstar -
          eval (upperProf Q a 1) c.Bstar * eval (upperProf Q a 2) c.At11) = 0 := by
      linear_combination -hcr
    have hrat := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha04) hz0) hz4)
    dsimp only [Diff]
    rw [map_sub, map_mul, map_mul,
      eval_numU01 d (Or.inr rfl) c.hAt11_deg c.hAt11_not.2.1 c.hAt11_not.2.2 a hA2 hA3,
      eval_numU01 d (Or.inr rfl) c.hBstar_deg c.hBstar_not.2.1 c.hBstar_not.2.2 a hA2 hA3,
      eval_numU2_V12 d c.hBstar_deg c.hBstar_not.2.1 c.hBstar_not.2.2 a hA1 hA3,
      eval_numU2_V12 d c.hAt11_deg c.hAt11_not.2.1 c.hAt11_not.2.2 a hA1 hA3]
    linear_combination (eval (a ∘ lowerInitSub 2) (topASub Q) * eval (a ∘ lowerInitSub 3) (topASub Q) *
      (eval (a ∘ lowerInitSub 1) (topASub Q) * eval (a ∘ lowerInitSub 3) (topASub Q))) * hrat
  intro a hA1 hA2 hA3
  have hev := congrArg (MvPolynomial.eval a) hDiff0
  dsimp only [Diff] at hev
  rw [map_zero, map_sub, map_mul, map_mul,
    eval_numU01 d (Or.inr rfl) c.hAt11_deg c.hAt11_not.2.1 c.hAt11_not.2.2 a hA2 hA3,
    eval_numU01 d (Or.inr rfl) c.hBstar_deg c.hBstar_not.2.1 c.hBstar_not.2.2 a hA2 hA3,
    eval_numU2_V12 d c.hBstar_deg c.hBstar_not.2.1 c.hBstar_not.2.2 a hA1 hA3,
    eval_numU2_V12 d c.hAt11_deg c.hAt11_not.2.1 c.hAt11_not.2.2 a hA1 hA3] at hev
  have hfac : (eval (a ∘ lowerInitSub 2) (topASub Q) * eval (a ∘ lowerInitSub 3) (topASub Q) *
      (eval (a ∘ lowerInitSub 1) (topASub Q) * eval (a ∘ lowerInitSub 3) (topASub Q))) *
      (eval (upperProf Q a 1) c.At11 * eval (upperProf Q a 2) c.Bstar -
        eval (upperProf Q a 1) c.Bstar * eval (upperProf Q a 2) c.At11) = 0 := by
    linear_combination hev
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
    (mul_ne_zero (mul_ne_zero hA2 hA3) (mul_ne_zero hA1 hA3)))

/-- **Pure 3-Variable Coefficient Lemma (No UFD needed!):**
Let `f₀, f₁ : MvPolynomial (Fin 3) K` be multiaffine (`degreeOf i ≤ 1`), `k, k' ∈ Kˣ`, `r₁ : K`,
`D := X 0 * X 1 + C k' * X 0 * X 2 + C k * X 1 * X 2 + C (k * k' * r₁) * X 0 * X 1 * X 2`,
`N := C (k * k') * X 0 * X 1 * X 2`.
If `f₀ * D - f₁ * N = 0`, then:
- all 7 non-top coefficients of `f₀` vanish,
- all 4 low coefficients (`000, 100, 010, 001`) of `f₁` vanish, and
- with `λ := f₁.coeff (1,1,0)`:
  `f₀.coeff (1,1,1) = k * k' * λ`,
  `f₁.coeff (1,0,1) = k' * λ`,
  `f₁.coeff (0,1,1) = k * λ`,
  `f₁.coeff (1,1,1) = k * k' * r₁ * λ`! -/
theorem coeff_identities_of_E_vanish {k k' r₁ : K} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (p q : Bool → Bool → Bool → K)
    (heq :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        C (p a b c) * (if a then X (0 : Fin 3) else 1) * (if b then X 1 else 1) * (if c then X 2 else 1)) *
      (X 0 * X 1 + C k' * X 0 * X 2 + C k * X 1 * X 2 + C (k * k' * r₁) * X 0 * X 1 * X 2) -
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        C (q a b c) * (if a then X (0 : Fin 3) else 1) * (if b then X 1 else 1) * (if c then X 2 else 1)) *
      (C (k * k') * X 0 * X 1 * X 2) = 0) :
    p false false false = 0 ∧ p true false false = 0 ∧ p false true false = 0 ∧
    p false false true = 0 ∧ p true true false = 0 ∧ p true false true = 0 ∧ p false true true = 0 ∧
    q false false false = 0 ∧ q true false false = 0 ∧ q false true false = 0 ∧ q false false true = 0 ∧
    p true true true = k * k' * q true true false ∧
    q true false true = k' * q true true false ∧
    q false true true = k * q true true false ∧
    q true true true = k * k' * r₁ * q true true false := by
  -- Extract monomial coefficients directly via `Finsupp.equivFunOnFinite.symm ![i, j, l]`!
  let m (i j l : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i, j, l]
  -- Evaluate `coeff (m i j l)` on each elementary monomial `C c * X 0 ^ a * X 1 ^ b * X 2 ^ c`!
  have hsum_eq :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        C (p a b c) * (if a then X (0 : Fin 3) else 1) * (if b then X 1 else 1) * (if c then X 2 else 1)) *
      (X 0 * X 1 + C k' * X 0 * X 2 + C k * X 1 * X 2 + C (k * k' * r₁) * X 0 * X 1 * X 2) -
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        C (q a b c) * (if a then X (0 : Fin 3) else 1) * (if b then X 1 else 1) * (if c then X 2 else 1)) *
      (C (k * k') * X 0 * X 1 * X 2) =
      monomial (m 1 1 0) (p false false false) +
      monomial (m 1 0 1) (k' * p false false false) +
      monomial (m 0 1 1) (k * p false false false) +
      monomial (m 2 1 0) (p true false false) +
      monomial (m 1 2 0) (p false true false) +
      monomial (m 2 0 1) (k' * p true false false) +
      monomial (m 1 0 2) (k' * p false false true) +
      monomial (m 0 2 1) (k * p false true false) +
      monomial (m 0 1 2) (k * p false false true) +
      monomial (m 2 2 0) (p true true false) +
      monomial (m 2 0 2) (k' * p true false true) +
      monomial (m 0 2 2) (k * p false true true) +
      monomial (m 1 1 1) (p false false true + k' * p false true false + k * p true false false +
        k * k' * r₁ * p false false false - k * k' * q false false false) +
      monomial (m 2 1 1) (p true false true + k' * p true true false +
        k * k' * r₁ * p true false false - k * k' * q true false false) +
      monomial (m 1 2 1) (p false true true + k * p true true false +
        k * k' * r₁ * p false true false - k * k' * q false true false) +
      monomial (m 1 1 2) (k' * p false true true + k * p true false true +
        k * k' * r₁ * p false false true - k * k' * q false false true) +
      monomial (m 2 2 1) (p true true true + k * k' * r₁ * p true true false - k * k' * q true true false) +
      monomial (m 2 1 2) (k' * p true true true + k * k' * r₁ * p true false true - k * k' * q true false true) +
      monomial (m 1 2 2) (k * p true true true + k * k' * r₁ * p false true true - k * k' * q false true true) +
      monomial (m 2 2 2) (k * k' * r₁ * p true true true - k * k' * q true true true) := by
    have hmon (a b c : ℕ) (v : K) :
        monomial (m a b c) v = C v * (X (0 : Fin 3)) ^ a * (X 1) ^ b * (X 2) ^ c := by
      rw [monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      rw [Fin.prod_univ_three]
      simp [m, mul_assoc]
    simp only [hmon, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, map_mul, map_add, map_sub]
    ring
  rw [hsum_eq] at heq
  have hc (i j l : ℕ) := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (m i j l)) heq
  simp only [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial] at hc
  have hm_eq (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) : m a₁ b₁ c₁ = m a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
      have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
      simp [m] at h0 h1 h2; exact ⟨h0, h1, h2⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  have hp000 : p false false false = 0 := by simpa [hm_eq] using hc 1 1 0
  have hp100 : p true false false = 0 := by simpa [hm_eq] using hc 2 1 0
  have hp010 : p false true false = 0 := by simpa [hm_eq] using hc 1 2 0
  have hp001 : p false false true = 0 := by
    have h1 : k' * p false false true = 0 := by simpa [hm_eq] using hc 1 0 2
    exact (mul_eq_zero.mp h1).resolve_left hk'
  have hp110 : p true true false = 0 := by simpa [hm_eq] using hc 2 2 0
  have hp101 : p true false true = 0 := by
    have h1 : k' * p true false true = 0 := by simpa [hm_eq] using hc 2 0 2
    exact (mul_eq_zero.mp h1).resolve_left hk'
  have hp011 : p false true true = 0 := by
    have h1 : k * p false true true = 0 := by simpa [hm_eq] using hc 0 2 2
    exact (mul_eq_zero.mp h1).resolve_left hk
  have hq000 : q false false false = 0 := by simpa [hm_eq, hp000, hp100, hp010, hp001, hk, hk'] using hc 1 1 1
  have hq100 : q true false false = 0 := by simpa [hm_eq, hp101, hp110, hp100, hk, hk'] using hc 2 1 1
  have hq010 : q false true false = 0 := by simpa [hm_eq, hp011, hp110, hp010, hk, hk'] using hc 1 2 1
  have hq001 : q false false true = 0 := by simpa [hm_eq, hp011, hp101, hp001, hk, hk'] using hc 1 1 2
  have hp111 : p true true true = k * k' * q true true false := by
    have h1 := hc 2 2 1
    simp [hm_eq, hp110] at h1
    linear_combination h1
  have hq101 : q true false true = k' * q true true false := by
    have h1 := hc 2 1 2
    simp [hm_eq, hp101, hp111] at h1
    have h2 : k * k' * (q true false true - k' * q true true false) = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero hk hk'))
  have hq011 : q false true true = k * q true true false := by
    have h1 := hc 1 2 2
    simp [hm_eq, hp011, hp111] at h1
    have h2 : k * k' * (q false true true - k * q true true false) = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero hk hk'))
  have hq111 : q true true true = k * k' * r₁ * q true true false := by
    have h1 := hc 2 2 2
    simp [hm_eq, hp111] at h1
    have h2 : k * k' * (q true true true - k * k' * r₁ * q true true false) = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero hk hk'))
  exact ⟨hp000, hp100, hp010, hp001, hp110, hp101, hp011, hq000, hq100, hq010, hq001,
    hp111, hq101, hq011, hq111⟩

/-! ## Section 1. Elimination of `λ(Q) = 0` and Branch A (NO Reversal!) -/

/-- The 4-variable polynomial `E(w₂₃, w₀₂, w₂, y₁) := k k' w₂₃ w₀₂ w₂ + y₁ (k' w₂₃ w₂ + k w₀₂ w₂ + w₂₃ w₀₂)`. -/
def E_poly4B (k k' : K) : MvPolynomial NonTop4 K :=
  C (k * k') * X (w2Sub 2 3 (by decide)) * X (w2Sub 0 2 (by decide)) * X (w1Sub 2) +
  X (w3Sub 1) * (C k' * X (w2Sub 2 3 (by decide)) * X (w1Sub 2) +
    C k * X (w2Sub 0 2 (by decide)) * X (w1Sub 2) +
    X (w2Sub 2 3 (by decide)) * X (w2Sub 0 2 (by decide)))

private theorem u2_XYZ_coords :
    upperInitMap 2 (w2Sub 2 3 (by decide)) = a01V ∧
    upperInitMap 2 (w2Sub 0 2 (by decide)) = a14V ∧
    upperInitMap 2 (w1Sub 2) = u5V ∧
    lowerInitSub 1 (w3Sub 0) = a01V ∧
    lowerInitSub 1 (w3Sub 3) = a14V ∧
    lowerInitSub 1 w12Sub = u5V ∧
    (∀ u : NonTop4, Cube.weight u.1 ≤ 2 →
      u ≠ w2Sub 2 3 (by decide) → u ≠ w2Sub 0 2 (by decide) → u ≠ w1Sub 2 →
      upperInitMap 2 u ≠ a01V ∧ upperInitMap 2 u ≠ a14V ∧ upperInitMap 2 u ≠ u5V) ∧
    (∀ u : NonTop4, Cube.weight u.1 ≤ 2 →
      upperInitMap 1 u ≠ a01V ∧ upperInitMap 1 u ≠ a14V ∧ upperInitMap 1 u ≠ u5V) ∧
    (∀ u : NonTop4,
      lowerInitSub 2 u ≠ a01V ∧ lowerInitSub 2 u ≠ a14V ∧ lowerInitSub 2 u ≠ u5V ∧
      lowerInitSub 3 u ≠ a01V ∧ lowerInitSub 3 u ≠ a14V ∧ lowerInitSub 3 u ≠ u5V) ∧
    (∀ u : NonTop4, u ≠ w12Sub → u ≠ w3Sub 0 → u ≠ w3Sub 3 →
      lowerInitSub 1 u ≠ a01V ∧ lowerInitSub 1 u ≠ a14V ∧ lowerInitSub 1 u ≠ u5V) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro u h1 h2 h3 h4
    exact ⟨by revert u h1 h2 h3 h4; decide, by revert u h1 h2 h3 h4; decide, by revert u h1 h2 h3 h4; decide⟩
  · intro u h1
    exact ⟨by revert u h1; decide, by revert u h1; decide, by revert u h1; decide⟩
  · intro u
    exact ⟨by revert u; decide, by revert u; decide, by revert u; decide,
      by revert u; decide, by revert u; decide, by revert u; decide⟩
  · intro u h1 h2 h3
    exact ⟨by revert u h1 h2 h3; decide, by revert u h1 h2 h3; decide, by revert u h1 h2 h3; decide⟩

/-- The 4 special initial vertices `(0,0,0,1,0), (0,0,0,1,1), (1,0,0,1,0), (1,0,0,1,1)` occupying
`(w₂, w₂₃, w₀₂, y₁)` of `L₁'`, ALL absent from `U₂'^{\le 2}` and `L₃'`! -/
private def brA_verts : Fin 4 → NonTop4 := ![w1Sub 2, w2Sub 2 3 (by decide), w2Sub 0 2 (by decide), w3Sub 1]

private theorem brA_verts_disjoint :
    ∀ j : Fin 4,
      (∀ u : NonTop4, Cube.weight u.1 ≤ 2 → upperInitMap 2 u ≠ lowerInitSub 1 (brA_verts j)) ∧
      (∀ u : NonTop4, lowerInitSub 3 u ≠ lowerInitSub 1 (brA_verts j)) ∧
      lowerInitSub 1 (brA_verts j) ≠ a01V ∧
      lowerInitSub 1 (brA_verts j) ≠ a14V ∧
      lowerInitSub 1 (brA_verts j) ≠ u5V := by
  intro j
  exact ⟨fun u hu ↦ by revert j u hu; decide, fun u ↦ by revert j u; decide,
    by revert j; decide, by revert j; decide, by revert j; decide⟩

/-- Helper: every `expand4_coeff` in `(w₂₃, w₀₂, w₂, y₁)` of `F ∈ K[V₁₂]` lies in `K[S₈]`! -/
private theorem expand4_V12_in_S8 {F : MvPolynomial NonTop4 K}
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1)
    (hFnot : w12Sub ∉ F.vars ∧ w3Sub 0 ∉ F.vars ∧ w3Sub 3 ∉ F.vars)
    (b₀ b₁ b₂ b₃ : Bool) :
    ∀ u ∈ (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b₀ b₁ b₂ b₃ F).vars,
      u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
      u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := by
  intro u hu
  have hsub := expand4_coeff_vars_sub (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b₀ b₁ b₂ b₃ F hu
  have hnot4 := expand4_coeff_notMem (v₀ := w2Sub 2 3 (by decide)) (v₁ := w2Sub 0 2 (by decide))
    (v₂ := w1Sub 2) (v₃ := w3Sub 1) b₀ b₁ b₂ b₃ hFdeg
  exact s8_class_nonTop4 u
    (fun h ↦ by subst h; exact hFnot.1 hsub)
    (fun h ↦ by subst h; exact hFnot.2.1 hsub)
    (fun h ↦ by subst h; exact hFnot.2.2 hsub)
    (fun h ↦ by subst h; exact hnot4.1 hu)
    (fun h ↦ by subst h; exact hnot4.2.1 hu)
    (fun h ↦ by subst h; exact hnot4.2.2.1 hu)
    (fun h ↦ by subst h; exact hnot4.2.2.2 hu)

set_option maxHeartbeats 800000 in
/-- **Main Branch B Reduction (WITHOUT Reversal!):**
For EVERY `c : Case4BConstData d`, BOTH `λ(Q) = 0` and Branch A are impossible!
Hence EVERY `c : Case4BConstData d` satisfies Branch B:
`c.Bstar = q₁ * E_poly4B c.k c.k' + q₂ * (X w₂₃ * X w₀₂ * X w₂ * X y₁)` where
`q₁ := expand4_coeff w₂₃ w₀₂ w₂ y₁ true true false true c.Bstar` and
`q₂ := expand4_coeff w₂₃ w₀₂ w₂ y₁ true true true true c.Bstar` (both in `K[S₈]`)! -/
theorem case4B_const_branchB [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {d : TopB0Data Q} (c : Case4BConstData d) :
    c.Bstar =
      expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) true true false true c.Bstar *
        E_poly4B c.k c.k' +
      expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) true true true true c.Bstar *
        (X (w2Sub 2 3 (by decide)) * X (w2Sub 0 2 (by decide)) * X (w1Sub 2) * X (w3Sub 1)) := by
  classical
  have hMA := d.hyp.cand.multiAffine
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  let P_c (b0 b1 b2 b3 : Bool) : MvPolynomial NonTop4 K := expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 c.At11
  let Q_c (b0 b1 b2 b3 : Bool) : MvPolynomial NonTop4 K := expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 c.Bstar
  have hP_S8 (b0 b1 b2 b3 : Bool) := expand4_V12_in_S8 c.hAt11_deg c.hAt11_not b0 b1 b2 b3
  have hQ_S8 (b0 b1 b2 b3 : Bool) := expand4_V12_in_S8 c.hBstar_deg c.hBstar_not b0 b1 b2 b3
  have hS8_le2_or_y2 {R : MvPolynomial NonTop4 K}
      (hR : ∀ u ∈ R.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
        u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2) :
      ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
    rcases hR u hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inr rfl | (left; decide)
  -- For ANY `a : InitialData 4 K` with `A(L₂'), A(L₃'), Bstar(L₁'), Bstar(U₁') ≠ 0`,
  -- varying `(X, Y, Z) = (a01V, a14V, u5V)` gives ALL 15 coefficient identities at `a`!
  have h15_at (a : InitialData 4 K)
      (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0)
      (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0)
      (hBL1 : eval (a ∘ lowerInitSub 1) c.Bstar ≠ 0)
      (hBU1 : eval (upperProf Q a 1) c.Bstar ≠ 0) :
      let cc : K := eval (upperProf Q a 1) c.At11 / eval (upperProf Q a 1) c.Bstar
      let r1 : K := eval (a ∘ lowerInitSub 1) c.At11 / eval (a ∘ lowerInitSub 1) c.Bstar
      let fp (b0 b1 b2 b3 : Bool) : K :=
        eval (upperProf Q a 2) (P_c b0 b1 b2 b3) - cc * eval (upperProf Q a 2) (Q_c b0 b1 b2 b3)
      fp false false false false = 0 ∧ fp true false false false = 0 ∧ fp false true false false = 0 ∧
      fp false false true false = 0 ∧ fp true true false false = 0 ∧ fp true false true false = 0 ∧
      fp false true true false = 0 ∧
      fp false false false true = 0 ∧ fp true false false true = 0 ∧ fp false true false true = 0 ∧
      fp false false true true = 0 ∧
      fp true true true false = c.k * c.k' * fp true true false true ∧
      fp true false true true = c.k' * fp true true false true ∧
      fp false true true true = c.k * fp true true false true ∧
      fp true true true true = c.k * c.k' * r1 * fp true true false true := by
    intro cc r1 fp
    refine coeff_identities_of_E_vanish c.hk_ne c.hk'_ne (fun b0 b1 b2 ↦ fp b0 b1 b2 false)
      (fun b0 b1 b2 ↦ fp b0 b1 b2 true) ?_
    let Dpoly : MvPolynomial (Fin 3) K :=
      X 0 * X 1 + C c.k' * X 0 * X 2 + C c.k * X 1 * X 2 + C (c.k * c.k' * r1) * X 0 * X 1 * X 2
    have hD_ne : Dpoly ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by
      have := congrArg (MvPolynomial.eval ![1, 1, 0]) h0
      simp [Dpoly] at this)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD_ne fun xyz hxyz ↦ ?_
    let a' : InitialData 4 K := update (update (update a a01V (xyz 0)) a14V (xyz 1)) u5V (xyz 2)
    have hL23_fix (m : Fin 5) (hm : m = 2 ∨ m = 3) : a' ∘ lowerInitSub m = a ∘ lowerInitSub m := by
      funext u; dsimp only [Function.comp_apply, a']
      rcases hm with rfl | rfl
      · rw [update_of_ne (u2_XYZ_coords.2.2.2.2.2.2.2.2.1 u).2.2.1,
          update_of_ne (u2_XYZ_coords.2.2.2.2.2.2.2.2.1 u).2.1,
          update_of_ne (u2_XYZ_coords.2.2.2.2.2.2.2.2.1 u).1]
      · rw [update_of_ne (u2_XYZ_coords.2.2.2.2.2.2.2.2.1 u).2.2.2.2.2,
          update_of_ne (u2_XYZ_coords.2.2.2.2.2.2.2.2.1 u).2.2.2.2.1,
          update_of_ne (u2_XYZ_coords.2.2.2.2.2.2.2.2.1 u).2.2.2.1]
    have hL1_V12_fix (R : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
        eval (a' ∘ lowerInitSub 1) R = eval (a ∘ lowerInitSub 1) R :=
      eval_eq_of_eq_on_vars fun u hu ↦ by
        dsimp only [Function.comp_apply, a']
        have hne := u2_XYZ_coords.2.2.2.2.2.2.2.2.2 u (fun e ↦ h12 (e ▸ hu)) (fun e ↦ h0 (e ▸ hu)) (fun e ↦ h3 (e ▸ hu))
        rw [update_of_ne hne.2.2, update_of_ne hne.2.1, update_of_ne hne.1]
    have hU1_V12_fix (R : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
        eval (upperProf Q a' 1) R = eval (upperProf Q a 1) R :=
      eval_eq_of_eq_on_vars fun u hu ↦ by
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hlt := upperInitMap_weight_lt4 1 u hw
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hw]
          dsimp only [a']
          have hne := u2_XYZ_coords.2.2.2.2.2.2.2.1 u hw
          rw [update_of_ne hne.2.2, update_of_ne hne.2.1, update_of_ne hne.1]
        · have hw3 : Cube.weight u.1 = 3 := by
            have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
          rcases (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
            x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3 with rfl | rfl | rfl | rfl
          · exact absurd hu h0
          · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL23_fix 2 (Or.inl rfl)]
          · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL23_fix 3 (Or.inr rfl)]
          · exact absurd hu h3
    have hU2_S8_fix (R : MvPolynomial NonTop4 K)
        (hR : ∀ u ∈ R.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
          u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2) :
        eval (upperProf Q a' 2) R = eval (upperProf Q a 2) R :=
      eval_eq_of_eq_on_vars fun u hu ↦ by
        rcases hR u hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hlt := upperInitMap_weight_lt4 2 bSub (by decide)
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 bSub (by decide)]
          have hne := u2_XYZ_coords.2.2.2.2.2.2.1 bSub (by decide) (by decide) (by decide) (by decide)
          dsimp only [a']; rw [update_of_ne hne.2.2, update_of_ne hne.2.1, update_of_ne hne.1]
        · have hlt := upperInitMap_weight_lt4 2 (w1Sub 0) (by decide)
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 (w1Sub 0) (by decide)]
          have hne := u2_XYZ_coords.2.2.2.2.2.2.1 (w1Sub 0) (by decide) (by decide) (by decide) (by decide)
          dsimp only [a']; rw [update_of_ne hne.2.2, update_of_ne hne.2.1, update_of_ne hne.1]
        · have hlt := upperInitMap_weight_lt4 2 (w1Sub 3) (by decide)
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 (w1Sub 3) (by decide)]
          have hne := u2_XYZ_coords.2.2.2.2.2.2.1 (w1Sub 3) (by decide) (by decide) (by decide) (by decide)
          dsimp only [a']; rw [update_of_ne hne.2.2, update_of_ne hne.2.1, update_of_ne hne.1]
        · have hlt := upperInitMap_weight_lt4 2 (w2Sub 0 3 (by decide)) (by decide)
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 (w2Sub 0 3 (by decide)) (by decide)]
          have hne := u2_XYZ_coords.2.2.2.2.2.2.1 (w2Sub 0 3 (by decide)) (by decide) (by decide) (by decide) (by decide)
          dsimp only [a']; rw [update_of_ne hne.2.2, update_of_ne hne.2.1, update_of_ne hne.1]
        · have hlt := upperInitMap_weight_lt4 2 (w1Sub 1) (by decide)
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 (w1Sub 1) (by decide)]
          have hne := u2_XYZ_coords.2.2.2.2.2.2.1 (w1Sub 1) (by decide) (by decide) (by decide) (by decide)
          dsimp only [a']; rw [update_of_ne hne.2.2, update_of_ne hne.2.1, update_of_ne hne.1]
        · have hlt := upperInitMap_weight_lt4 2 (w2Sub 0 1 (by decide)) (by decide)
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 (w2Sub 0 1 (by decide)) (by decide)]
          have hne := u2_XYZ_coords.2.2.2.2.2.2.1 (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide) (by decide)
          dsimp only [a']; rw [update_of_ne hne.2.2, update_of_ne hne.2.1, update_of_ne hne.1]
        · have hlt := upperInitMap_weight_lt4 2 (w2Sub 1 3 (by decide)) (by decide)
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 (w2Sub 1 3 (by decide)) (by decide)]
          have hne := u2_XYZ_coords.2.2.2.2.2.2.1 (w2Sub 1 3 (by decide)) (by decide) (by decide) (by decide) (by decide)
          dsimp only [a']; rw [update_of_ne hne.2.2, update_of_ne hne.2.1, update_of_ne hne.1]
        · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL23_fix 3 (Or.inr rfl)]
    -- Compute `A(L₁'(a'))` and `B(L₁'(a'))` in terms of `Dpoly(xyz)` and `N(xyz)`!
    have hAL1' : eval (a' ∘ lowerInitSub 1) (topASub Q) =
        eval (a ∘ lowerInitSub 1) c.Bstar / (c.k * c.k') * eval xyz Dpoly := by
      rw [c.hA]
      simp only [map_add, map_mul, eval_C, eval_X,
        hL1_V12_fix c.Bstar c.hBstar_not.1 c.hBstar_not.2.1 c.hBstar_not.2.2,
        hL1_V12_fix c.At11 c.hAt11_not.1 c.hAt11_not.2.1 c.hAt11_not.2.2]
      dsimp only [Function.comp_apply, a', Dpoly, r1]
      rw [u2_XYZ_coords.2.2.2.1, u2_XYZ_coords.2.2.2.2.1, u2_XYZ_coords.2.2.2.2.2.1,
        update_self, update_of_ne (by decide : a14V ≠ u5V), update_self,
        update_of_ne (by decide : a01V ≠ u5V), update_of_ne (by decide : a01V ≠ a14V), update_self]
      simp only [map_add, map_mul, eval_C, eval_X]
      field_simp [c.hk_ne, c.hk'_ne, hBL1]; ring
    have hBL1' : eval (a' ∘ lowerInitSub 1) (topBSub Q) =
        eval (a ∘ lowerInitSub 1) c.Bstar * (xyz 0 * xyz 1 * xyz 2) := by
      rw [d.hBeq, c.hBhat, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X,
        hL1_V12_fix c.Bstar c.hBstar_not.1 c.hBstar_not.2.1 c.hBstar_not.2.2]
      dsimp only [Function.comp_apply, a']
      rw [u2_XYZ_coords.2.2.2.1, u2_XYZ_coords.2.2.2.2.1, u2_XYZ_coords.2.2.2.2.2.1,
        update_self, update_of_ne (by decide : a14V ≠ u5V), update_self,
        update_of_ne (by decide : a01V ≠ u5V), update_of_ne (by decide : a01V ≠ a14V), update_self]; ring
    have hA1' : eval (a' ∘ lowerInitSub 1) (topASub Q) ≠ 0 := by
      rw [hAL1']; exact mul_ne_zero (div_ne_zero hBL1 (mul_ne_zero c.hk_ne c.hk'_ne)) hxyz
    have hz1' : lowerZ Q id a' 1 = -(c.k * c.k' * xyz 0 * xyz 1 * xyz 2) / eval xyz Dpoly := by
      rw [lowerZ_id_eq hMA, hBL1', hAL1']; field_simp [c.hk_ne, c.hk'_ne, hBL1, hxyz]
    have hrat := case4BConst_R11_U1_eq_U2 c a' hA1' (by rwa [hL23_fix 2 (Or.inl rfl)]) (by rwa [hL23_fix 3 (Or.inr rfl)])
    rw [hU1_V12_fix c.At11 c.hAt11_not.2.1 c.hAt11_not.2.2,
      hU1_V12_fix c.Bstar c.hBstar_not.2.1 c.hBstar_not.2.2] at hrat
    have hU2_0 : eval (upperProf Q a' 2) c.At11 - cc * eval (upperProf Q a' 2) c.Bstar = 0 := by
      dsimp only [cc]; field_simp [hBU1]; linear_combination -hrat
    -- Expand `c.At11` and `c.Bstar` in `(v0, v1, v2, v3)` at `upperProf Q a' 2`!
    have hv0_ev : upperProf Q a' 2 v0 = xyz 0 := by
      have hlt := upperInitMap_weight_lt4 2 v0 (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 v0 (by decide), u2_XYZ_coords.1]
      dsimp only [a']; rw [update_of_ne (by decide : a01V ≠ u5V), update_of_ne (by decide : a01V ≠ a14V), update_self]
    have hv1_ev : upperProf Q a' 2 v1 = xyz 1 := by
      have hlt := upperInitMap_weight_lt4 2 v1 (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 v1 (by decide), u2_XYZ_coords.2.1]
      dsimp only [a']; rw [update_of_ne (by decide : a14V ≠ u5V), update_self]
    have hv2_ev : upperProf Q a' 2 v2 = xyz 2 := by
      have hlt := upperInitMap_weight_lt4 2 v2 (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 v2 (by decide), u2_XYZ_coords.2.2.1]
      dsimp only [a']; rw [update_self]
    have hv3_ev : upperProf Q a' 2 v3 = lowerZ Q id a' 1 := by
      rw [show v3 = upSlot 2 1 by decide]; exact upperProf_upSlot Q a' (by decide)
    have hexp (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
        (hRnot : w12Sub ∉ R.vars ∧ w3Sub 0 ∉ R.vars ∧ w3Sub 3 ∉ R.vars) :
        eval (upperProf Q a' 2) R =
          (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
            eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 false R) *
              (if b0 then xyz 0 else 1) * (if b1 then xyz 1 else 1) * (if b2 then xyz 2 else 1)) +
          lowerZ Q id a' 1 * (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
            eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 true R) *
              (if b0 then xyz 0 else 1) * (if b1 then xyz 1 else 1) * (if b2 then xyz 2 else 1)) := by
      conv_lhs => rw [expand4_eq v0 v1 v2 v3 hRdeg]
      simp only [map_sum, map_mul, eval_X, map_one, apply_ite (MvPolynomial.eval (upperProf Q a' 2)),
        hv0_ev, hv1_ev, hv2_ev, hv3_ev]
      have hS8_ev (b0 b1 b2 b3 : Bool) :
          eval (upperProf Q a' 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R) =
            eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R) :=
        hU2_S8_fix _ (expand4_V12_in_S8 hRdeg hRnot b0 b1 b2 b3)
      simp only [hS8_ev, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one]
      ring
    rw [hexp c.At11 c.hAt11_deg c.hAt11_not, hexp c.Bstar c.hBstar_deg c.hBstar_not, hz1'] at hU2_0
    have hmul : (eval (upperProf Q a' 2) c.At11 - cc * eval (upperProf Q a' 2) c.Bstar) * eval xyz Dpoly = 0 := by
      rw [hexp c.At11 c.hAt11_deg c.hAt11_not, hexp c.Bstar c.hBstar_deg c.hBstar_not, hz1', hU2_0, zero_mul]
    set Dval := eval xyz Dpoly
    set numZ := -(c.k * c.k' * xyz 0 * xyz 1 * xyz 2)
    have hDval_ne : Dval ≠ 0 := hxyz
    have hclr (a0 a1 b0 b1 : K) (h : (a0 + numZ / Dval * a1) - cc * (b0 + numZ / Dval * b1) = 0) :
        (a0 - cc * b0) * Dval + numZ * (a1 - cc * b1) = 0 := by
      have hm := congrArg (· * Dval) h
      rw [zero_mul] at hm
      calc (a0 - cc * b0) * Dval + numZ * (a1 - cc * b1)
          = (a0 - cc * b0) * Dval + (numZ / Dval * Dval) * (a1 - cc * b1) := by rw [div_mul_cancel₀ _ hDval_ne]
        _ = ((a0 + numZ / Dval * a1) - cc * (b0 + numZ / Dval * b1)) * Dval := by ring
        _ = 0 := hm
    have hclr0 := hclr _ _ _ _ hU2_0
    simp only [map_sub, map_mul, map_sum, map_add, eval_C, eval_X, map_one,
      apply_ite (MvPolynomial.eval xyz)]
    dsimp only [Dval, numZ, Dpoly] at hclr0 ⊢
    simp only [map_add, map_mul, eval_C, eval_X, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      mul_one, fp, P_c, Q_c] at hclr0 ⊢
    linear_combination hclr0
  -- Build a single nonzero guard `G_base` on `K^{26}` for `h15_at`:
  let G_base : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    rename (lowerInitSub 1) c.Bstar * numU01 (Q := Q) 1 c.Bstar
  have hGbase_ne : G_base ≠ 0 := by
    have hU1B_ne : numU01 (Q := Q) 1 c.Bstar ≠ 0 := by
      obtain ⟨a, _, ha⟩ := numU01_ne_zero_on_S0 d (Or.inr rfl) c.hBstar_ne c.hBstar_deg
        c.hBstar_not.1 c.hBstar_not.2.1 c.hBstar_not.2.2 (S₀ := ∅) (fun _ h ↦ absurd h (Finset.notMem_empty _))
      exact fun h0 ↦ ha (by rw [h0, map_zero])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (fun h ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 2) (h.trans (map_zero _).symm)))
      (fun h ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h.trans (map_zero _).symm))))
      (fun h ↦ c.hBstar_ne (rename_injective _ (lowerInitSub_injective 1) (h.trans (map_zero _).symm)))) hU1B_ne
  have hGbase_ok (a : InitialData 4 K) (ha : eval a G_base ≠ 0) :
      eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 ∧ eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 ∧
      eval (a ∘ lowerInitSub 1) c.Bstar ≠ 0 ∧ eval (upperProf Q a 1) c.Bstar ≠ 0 := by
    dsimp only [G_base] at ha
    rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename] at ha
    have hU1 := right_ne_zero_of_mul ha; have r3 := left_ne_zero_of_mul ha
    have hB1 := right_ne_zero_of_mul r3; have r2 := left_ne_zero_of_mul r3
    have hA2 := left_ne_zero_of_mul r2; have hA3 := right_ne_zero_of_mul r2
    rw [eval_numU01 d (Or.inr rfl) c.hBstar_deg c.hBstar_not.2.1 c.hBstar_not.2.2 a hA2 hA3] at hU1
    exact ⟨hA2, hA3, hB1, right_ne_zero_of_mul hU1⟩
  -- **Step 1.1: Eliminate `λ(Q) = 0` (i.e., `P_{1101}(U₂') * B*(U₁') = Q_{1101}(U₂') * At11(U₁')` everywhere)!**
  have hlam_ne : ∃ a : InitialData 4 K, eval a G_base ≠ 0 ∧
      eval (upperProf Q a 2) (P_c true true false true) * eval (upperProf Q a 1) c.Bstar ≠
        eval (upperProf Q a 1) c.At11 * eval (upperProf Q a 2) (Q_c true true false true) := by
    by_contra hlam0; push Not at hlam0
    -- Then ALL 16 coefficients satisfy `P_β(U₂') * B*(U₁') = At11(U₁') * Q_β(U₂')`, hence
    -- `c.At11 * pderiv v c.Bstar = c.Bstar * pderiv v c.At11` for all `v ∈ {v0, v1, v2, v3}`!
    have hall16 (a : InitialData 4 K) (ha : eval a G_base ≠ 0) (b0 b1 b2 b3 : Bool) :
        eval (upperProf Q a 2) (P_c b0 b1 b2 b3) * eval (upperProf Q a 1) c.Bstar =
          eval (upperProf Q a 1) c.At11 * eval (upperProf Q a 2) (Q_c b0 b1 b2 b3) := by
      obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha
      have h15 := h15_at a hA2 hA3 hB1 hBU1
      dsimp only at h15
      have hfp1101 : eval (upperProf Q a 2) (P_c true true false true) -
          eval (upperProf Q a 1) c.At11 / eval (upperProf Q a 1) c.Bstar *
            eval (upperProf Q a 2) (Q_c true true false true) = 0 := by
        field_simp [hBU1]; linear_combination hlam0 a ha
      have hfp0 : eval (upperProf Q a 2) (P_c b0 b1 b2 b3) -
          eval (upperProf Q a 1) c.At11 / eval (upperProf Q a 1) c.Bstar *
            eval (upperProf Q a 2) (Q_c b0 b1 b2 b3) = 0 := by
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3
        · exact h15.1
        · exact h15.2.2.2.2.2.2.2.1
        · exact h15.2.2.2.1
        · exact h15.2.2.2.2.2.2.2.2.2.2.1
        · exact h15.2.2.1
        · exact h15.2.2.2.2.2.2.2.2.2.1
        · exact h15.2.2.2.2.2.2.1
        · rw [h15.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfp1101, mul_zero]
        · exact h15.2.1
        · exact h15.2.2.2.2.2.2.2.2.1
        · exact h15.2.2.2.2.2.1
        · rw [h15.2.2.2.2.2.2.2.2.2.2.2.2.1, hfp1101, mul_zero]
        · exact h15.2.2.2.2.1
        · exact hfp1101
        · rw [h15.2.2.2.2.2.2.2.2.2.2.2.1, hfp1101, mul_zero]
        · rw [h15.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hfp1101, mul_zero]
      have hmul := congrArg (· * eval (upperProf Q a 1) c.Bstar) hfp0
      field_simp [hBU1] at hmul; linear_combination hmul
    -- Hence `P_β * Q_γ = Q_β * P_γ` in `K[S₈]` for ALL pairs `(β, γ)`!
    have hcross_PQ (b0 b1 b2 b3 c0 c1 c2 c3 : Bool) :
        P_c b0 b1 b2 b3 * Q_c c0 c1 c2 c3 - Q_c b0 b1 b2 b3 * P_c c0 c1 c2 c3 = 0 := by
      have hle2 : ∀ u ∈ (P_c b0 b1 b2 b3 * Q_c c0 c1 c2 c3 - Q_c b0 b1 b2 b3 * P_c c0 c1 c2 c3).vars,
          Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hu) with h1 | h2
        · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim
            (fun h ↦ hS8_le2_or_y2 (hP_S8 _ _ _ _) u h) (fun h ↦ hS8_le2_or_y2 (hQ_S8 _ _ _ _) u h)
        · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim
            (fun h ↦ hS8_le2_or_y2 (hQ_S8 _ _ _ _) u h) (fun h ↦ hS8_le2_or_y2 (hP_S8 _ _ _ _) u h)
      refine eq_zero_of_eval_upperProf_zero_S8_U2 d hle2 hGbase_ne fun a ha ↦ ?_
      obtain ⟨_, _, _, hBU1⟩ := hGbase_ok a ha
      have h1 := hall16 a ha b0 b1 b2 b3
      have h2 := hall16 a ha c0 c1 c2 c3
      rw [map_sub, map_mul, map_mul]
      refine mul_left_cancel₀ hBU1 ?_
      rw [mul_zero]
      linear_combination eval (upperProf Q a 2) (Q_c c0 c1 c2 c3) * h1 -
        eval (upperProf Q a 2) (Q_c b0 b1 b2 b3) * h2
    -- Consequently, `c.At11 * pderiv v c.Bstar = c.Bstar * pderiv v c.At11` for all `v ∈ {v0, v1, v2, v3}`!
    have hindep4 : ∀ v ∈ ({v0, v1, v2, v3} : Finset NonTop4), v ∉ c.At11.vars ∧ v ∉ c.Bstar.vars := by
      intro v hv
      have hW0 : c.Bstar * pderiv v c.At11 - c.At11 * pderiv v c.Bstar = 0 := by
        -- Show `c.Bstar * pderiv v c.At11 = c.At11 * pderiv v c.Bstar` by expanding in `(v0, v1, v2, v3)`!
        have heq_At := expand4_eq v0 v1 v2 v3 c.hAt11_deg
        have heq_Bs := expand4_eq v0 v1 v2 v3 c.hBstar_deg
        have hsum_rel (g : Bool → Bool → Bool → Bool → MvPolynomial NonTop4 K) :
            (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, g b0 b1 b2 b3 * Q_c b0 b1 b2 b3) *
            (∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool, ∑ c3 : Bool,
              (if c0 then X v0 else 1) * (if c1 then X v1 else 1) * (if c2 then X v2 else 1) * (if c3 then X v3 else 1) * P_c c0 c1 c2 c3) =
            (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, g b0 b1 b2 b3 * P_c b0 b1 b2 b3) *
            (∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool, ∑ c3 : Bool,
              (if c0 then X v0 else 1) * (if c1 then X v1 else 1) * (if c2 then X v2 else 1) * (if c3 then X v3 else 1) * Q_c c0 c1 c2 c3) := by
          simp only [Finset.sum_mul]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦
            Finset.sum_congr rfl fun b2 _ ↦ Finset.sum_congr rfl fun b3 _ ↦
            Finset.sum_congr rfl fun c0 _ ↦ Finset.sum_congr rfl fun c1 _ ↦
            Finset.sum_congr rfl fun c2 _ ↦ Finset.sum_congr rfl fun c3 _ ↦ ?_
          have hc := hcross_PQ c0 c1 c2 c3 b0 b1 b2 b3
          linear_combination (g b0 b1 b2 b3 * ((if c0 then X v0 else 1) * (if c1 then X v1 else 1) *
            (if c2 then X v2 else 1) * (if c3 then X v3 else 1))) * hc
        have hi : ∃ i : Fin 4, ![v0, v1, v2, v3] i = v := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        obtain ⟨i, rfl⟩ := hi
        let g_i (b0 b1 b2 b3 : Bool) : MvPolynomial NonTop4 K :=
          if i = 0 then (if b0 then 1 else 0) * (if b1 then X v1 else 1) * (if b2 then X v2 else 1) * (if b3 then X v3 else 1)
          else if i = 1 then (if b0 then X v0 else 1) * (if b1 then 1 else 0) * (if b2 then X v2 else 1) * (if b3 then X v3 else 1)
          else if i = 2 then (if b0 then X v0 else 1) * (if b1 then X v1 else 1) * (if b2 then 1 else 0) * (if b3 then X v3 else 1)
          else (if b0 then X v0 else 1) * (if b1 then X v1 else 1) * (if b2 then X v2 else 1) * (if b3 then 1 else 0)
        have hpd_self (x : NonTop4) (b : Bool) :
            pderiv x (if b then X x else (1 : MvPolynomial NonTop4 K)) = if b then 1 else 0 := by
          cases b <;> simp [pderiv_X]
        have hpd_ne {x y : NonTop4} (hxy : x ≠ y) (b : Bool) :
            pderiv x (if b then X y else (1 : MvPolynomial NonTop4 K)) = 0 := by
          cases b <;> simp [pderiv_X, hxy]
        have hpd_exp (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1) :
            pderiv (![v0, v1, v2, v3] i) R =
              ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
                g_i b0 b1 b2 b3 * expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R := by
          conv_lhs => rw [expand4_eq v0 v1 v2 v3 hRdeg]
          simp only [map_sum]
          refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦
            Finset.sum_congr rfl fun b2 _ ↦ Finset.sum_congr rfl fun b3 _ ↦ ?_
          have hnot4 := expand4_coeff_notMem (v₀ := v0) (v₁ := v1) (v₂ := v2) (v₃ := v3) b0 b1 b2 b3 hRdeg
          have hv01 : v0 ≠ v1 := by decide
          have hv02 : v0 ≠ v2 := by decide
          have hv03 : v0 ≠ v3 := by decide
          have hv12 : v1 ≠ v2 := by decide
          have hv13 : v1 ≠ v3 := by decide
          have hv23 : v2 ≠ v3 := by decide
          dsimp only [g_i]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
          · simp only [Matrix.cons_val_zero, ↓reduceIte, Derivation.leibniz, smul_eq_mul,
              MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot4.1,
              hpd_self v0, hpd_ne hv01, hpd_ne hv02, hpd_ne hv03,
              mul_zero, zero_mul, add_zero, zero_add]; ring
          · simp only [show (![v0, v1, v2, v3] 1) = v1 from rfl, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte,
              Derivation.leibniz, smul_eq_mul,
              MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot4.2.1,
              hpd_self v1, hpd_ne hv01.symm, hpd_ne hv12, hpd_ne hv13,
              mul_zero, zero_mul, add_zero, zero_add]; ring
          · simp only [show (![v0, v1, v2, v3] 2) = v2 from rfl,
              show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte,
              Derivation.leibniz, smul_eq_mul,
              MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot4.2.2.1,
              hpd_self v2, hpd_ne hv02.symm, hpd_ne hv12.symm, hpd_ne hv23,
              mul_zero, zero_mul, add_zero, zero_add]; ring
          · simp only [show (![v0, v1, v2, v3] 3) = v3 from rfl,
              show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte,
              Derivation.leibniz, smul_eq_mul,
              MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot4.2.2.2,
              hpd_self v3, hpd_ne hv03.symm, hpd_ne hv13.symm, hpd_ne hv23.symm,
              mul_zero, zero_mul, add_zero, zero_add]; ring
        rw [hpd_exp c.At11 c.hAt11_deg, hpd_exp c.Bstar c.hBstar_deg]
        conv_lhs => arg 1; arg 1; rw [heq_Bs]
        conv_lhs => arg 2; arg 1; rw [heq_At]
        refine sub_eq_zero.mpr ?_
        rw [mul_comm, ← hsum_rel g_i, mul_comm]
      exact notMem_vars_of_isRelPrime_wronskian (case4BConst_isRelPrime c) c.hAt11_deg c.hBstar_deg hW0
    -- So `c.At11, c.Bstar ∈ K[S₈]`, and `indep_b_w0_w3_w03_of_U1_U2_ratio_eq` kills `bSub`!
    have hInS8 (R : MvPolynomial NonTop4 K) (hnot : w12Sub ∉ R.vars ∧ w3Sub 0 ∉ R.vars ∧ w3Sub 3 ∉ R.vars)
        (h4 : ∀ v ∈ ({v0, v1, v2, v3} : Finset NonTop4), v ∉ R.vars) :
        ∀ u ∈ R.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
          u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := fun u hu ↦
      s8_class_nonTop4 u (fun h ↦ by subst h; exact hnot.1 hu) (fun h ↦ by subst h; exact hnot.2.1 hu)
        (fun h ↦ by subst h; exact hnot.2.2 hu)
        (fun h ↦ by subst h; exact h4 v0 (by simp) hu) (fun h ↦ by subst h; exact h4 v1 (by simp) hu)
        (fun h ↦ by subst h; exact h4 v2 (by simp) hu) (fun h ↦ by subst h; exact h4 v3 (by simp) hu)
    let H123 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 1) (topASub Q) * rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q)
    have hH123_ex : ∃ a : InitialData 4 K, a a04V = 0 ∧ eval a H123 ≠ 0 := by
      have ha04_L (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (u : NonTop4) : lowerInitSub m u ≠ a04V := by
        rcases hm with rfl | rfl | rfl <;> (revert u; decide)
      have hne : H123 ≠ 0 := mul_ne_zero (mul_ne_zero
        (fun h ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 1) (h.trans (map_zero _).symm)))
        (fun h ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 2) (h.trans (map_zero _).symm))))
        (fun h ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h.trans (map_zero _).symm)))
      obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
      refine ⟨update a a04V 0, update_self a04V 0 a, ?_⟩
      have hnot : a04V ∉ H123.vars := fun hm ↦ by
        dsimp only [H123] at hm
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h12 | h3
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
          · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h1); exact ha04_L 1 (Or.inl rfl) u hu
          · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h2); exact ha04_L 2 (Or.inr (Or.inl rfl)) u hu
        · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h3); exact ha04_L 3 (Or.inr (Or.inr rfl)) u hu
      rwa [eval_update_of_notMem hnot]
    have hWb := indep_b_w0_w3_w03_of_U1_U2_ratio_eq d c.hAt11_deg c.hBstar_deg
      (hInS8 c.At11 c.hAt11_not (fun v hv ↦ (hindep4 v hv).1))
      (hInS8 c.Bstar c.hBstar_not (fun v hv ↦ (hindep4 v hv).2))
      hH123_ex
      (fun a _ haH ↦ by
        dsimp only [H123] at haH; rw [map_mul, map_mul, eval_rename, eval_rename, eval_rename] at haH
        exact (case4BConst_R11_U1_eq_U2 c a (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
          (right_ne_zero_of_mul (left_ne_zero_of_mul haH)) (right_ne_zero_of_mul haH)).trans (mul_comm _ _))
      (v := bSub) (Or.inl rfl)
    have hb_not := notMem_vars_of_isRelPrime_wronskian (case4BConst_isRelPrime c)
      c.hAt11_deg c.hBstar_deg (by linear_combination -hWb)
    exact case4BConst_not_both_indep_b c hb_not.1 hb_not.2
  -- **Step 1.2: Eliminate Branch A — show EVERY linear relation `L_Q ∈ K[S₈]` vanishes!**
  have hkill_LQ (LP LQ : MvPolynomial NonTop4 K)
      (hLP_S8 : ∀ u ∈ LP.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
        u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2)
      (hLQ_S8 : ∀ u ∈ LQ.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
        u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2)
      (hLQ_deg : ∀ u : NonTop4, LQ.degreeOf u ≤ 1)
      (hrel_L : ∀ a : InitialData 4 K, eval a G_base ≠ 0 →
        eval (upperProf Q a 2) LP * eval (upperProf Q a 1) c.Bstar =
          eval (upperProf Q a 1) c.At11 * eval (upperProf Q a 2) LQ) :
      LQ = 0 := by
    by_contra hLQ_ne
    -- Build a nonzero polynomial `numLam` representing `P_{1101}(U₂') * B*(U₁') - At11(U₁') * Q_{1101}(U₂')`:
    let numLam : MvPolynomial (InitialVertex 4) K :=
      numU2_S8 (Q := Q) (P_c true true false true) * numU01 (Q := Q) 1 c.Bstar -
      numU01 (Q := Q) 1 c.At11 * numU2_S8 (Q := Q) (Q_c true true false true)
    have hnumLam_ne : numLam ≠ 0 := by
      obtain ⟨a0, ha0G, ha0_lam⟩ := hlam_ne
      obtain ⟨hA2, hA3, _, _⟩ := hGbase_ok a0 ha0G
      intro h0; apply ha0_lam
      have hev := congrArg (MvPolynomial.eval a0) h0
      dsimp only [numLam] at hev
      rw [map_zero, map_sub, map_mul, map_mul,
        eval_numU2_S8 d (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hAt11_deg) (hS8_le2_or_y2 (hP_S8 _ _ _ _)) a0 hA3,
        eval_numU2_S8 d (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hBstar_deg) (hS8_le2_or_y2 (hQ_S8 _ _ _ _)) a0 hA3,
        eval_numU01 d (Or.inr rfl) c.hBstar_deg c.hBstar_not.2.1 c.hBstar_not.2.2 a0 hA2 hA3,
        eval_numU01 d (Or.inr rfl) c.hAt11_deg c.hAt11_not.2.1 c.hAt11_not.2.2 a0 hA2 hA3] at hev
      have hfac : (eval (a0 ∘ lowerInitSub 3) (topASub Q) *
          (eval (a0 ∘ lowerInitSub 2) (topASub Q) * eval (a0 ∘ lowerInitSub 3) (topASub Q))) *
          (eval (upperProf Q a0 2) (P_c true true false true) * eval (upperProf Q a0 1) c.Bstar -
            eval (upperProf Q a0 1) c.At11 * eval (upperProf Q a0 2) (Q_c true true false true)) = 0 := by
        linear_combination hev
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hA3 (mul_ne_zero hA2 hA3)))
    have hnumLQ_ne : numU2_S8 (Q := Q) LQ ≠ 0 := by
      intro h0; apply hLQ_ne
      have hA3_ne : rename (lowerInitSub 3) (topASub Q) ≠ 0 := fun h ↦
        (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h.trans (map_zero _).symm))
      refine eq_zero_of_eval_upperProf_zero_S8_U2 d (hS8_le2_or_y2 hLQ_S8) hA3_ne fun a ha ↦ ?_
      rw [eval_rename] at ha
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_numU2_S8 d hLQ_deg (hS8_le2_or_y2 hLQ_S8) a ha] at hev
      exact (mul_eq_zero.mp hev).resolve_left ha
    -- Combined nonzero guard `G_A := G_base * numLam * numU2_S8 LQ`!
    let G_A : MvPolynomial (InitialVertex 4) K := G_base * numLam * numU2_S8 (Q := Q) LQ
    have hGA_ne : G_A ≠ 0 := mul_ne_zero (mul_ne_zero hGbase_ne hnumLam_ne) hnumLQ_ne
    -- For EVERY `j : Fin 4`, show `c.At11 * pderiv (brA_verts j) c.Bstar = c.Bstar * pderiv (brA_verts j) c.At11`!
    -- That forces `y₁ = brA_verts 3 ∉ c.At11.vars ∧ y₁ ∉ c.Bstar.vars`, contradicting `hlam_ne`!
    have hW_y1 : c.Bstar * pderiv v3 c.At11 - c.At11 * pderiv v3 c.Bstar = 0 := by
      -- Prove `rename (lowerInitSub 1) (c.Bstar * pderiv v3 c.At11 - c.At11 * pderiv v3 c.Bstar) = 0`!
      have hren0 : rename (lowerInitSub 1) (c.Bstar * pderiv v3 c.At11 - c.At11 * pderiv v3 c.Bstar) = 0 := by
        let e3 : InitialVertex 4 := lowerInitSub 1 (brA_verts 3)
        obtain ⟨G_sl, hGsl_ne, _, _, hGsl⟩ := exists_slice_guard_ne_zero e3 hGA_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGsl_ne fun a ha ↦ ?_
        have hpoly_ne : polyInVar e3 a G_A ≠ 0 := hGsl a ha
        -- Pick TWO values `t₁ ≠ t₂` where `eval (update a e3 t) G_A ≠ 0`!
        let bad : Finset K := (polyInVar e3 a G_A).roots.toFinset
        obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset bad
        obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ bad)
        have ht_ne : t₁ ≠ t₂ := fun h ↦ ht₂ (Finset.mem_insert.mpr (Or.inl h.symm))
        have ht₂' : t₂ ∉ bad := fun h ↦ ht₂ (Finset.mem_insert.mpr (Or.inr h))
        -- For ANY `t ∉ bad`, `At11(L₁'(a[e3:=t])) / B*(L₁'(a[e3:=t]))` equals a constant independent of `t`!
        have hval_t (t : K) (ht : t ∉ bad) :
            eval (update a e3 t ∘ lowerInitSub 1) c.At11 / eval (update a e3 t ∘ lowerInitSub 1) c.Bstar =
              (eval (upperProf Q a 2) (P_c true true true true) * eval (upperProf Q a 2) LQ -
                eval (upperProf Q a 2) LP * eval (upperProf Q a 2) (Q_c true true true true)) /
              (c.k * c.k' * (eval (upperProf Q a 2) (P_c true true false true) * eval (upperProf Q a 2) LQ -
                eval (upperProf Q a 2) LP * eval (upperProf Q a 2) (Q_c true true false true))) ∧
            eval (update a e3 t ∘ lowerInitSub 1) c.Bstar ≠ 0 := by
          have htG : eval (update a e3 t) G_A ≠ 0 := fun h ↦ ht (Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hpoly_ne).mpr (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h)))
          dsimp only [G_A] at htG; rw [map_mul, map_mul] at htG
          have htLQ := right_ne_zero_of_mul htG; have r2 := left_ne_zero_of_mul htG
          have htLam := right_ne_zero_of_mul r2; have htGb := left_ne_zero_of_mul r2
          obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok (update a e3 t) htGb
          rw [eval_numU2_S8 d hLQ_deg (hS8_le2_or_y2 hLQ_S8) (update a e3 t) hA3] at htLQ
          have hLQ_ne' : eval (upperProf Q (update a e3 t) 2) LQ ≠ 0 := right_ne_zero_of_mul htLQ
          dsimp only [numLam] at htLam
          rw [map_sub, map_mul, map_mul,
            eval_numU2_S8 d (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hAt11_deg) (hS8_le2_or_y2 (hP_S8 _ _ _ _)) (update a e3 t) hA3,
            eval_numU2_S8 d (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hBstar_deg) (hS8_le2_or_y2 (hQ_S8 _ _ _ _)) (update a e3 t) hA3,
            eval_numU01 d (Or.inr rfl) c.hBstar_deg c.hBstar_not.2.1 c.hBstar_not.2.2 (update a e3 t) hA2 hA3,
            eval_numU01 d (Or.inr rfl) c.hAt11_deg c.hAt11_not.2.1 c.hAt11_not.2.2 (update a e3 t) hA2 hA3] at htLam
          have hLam_ne' : eval (upperProf Q (update a e3 t) 2) (P_c true true false true) * eval (upperProf Q (update a e3 t) 1) c.Bstar -
              eval (upperProf Q (update a e3 t) 1) c.At11 * eval (upperProf Q (update a e3 t) 2) (Q_c true true false true) ≠ 0 := by
            intro h0; apply htLam; linear_combination
              (eval (update a e3 t ∘ lowerInitSub 3) (topASub Q) *
                (eval (update a e3 t ∘ lowerInitSub 2) (topASub Q) * eval (update a e3 t ∘ lowerInitSub 3) (topASub Q))) * h0
          -- Show `upperProf Q (update a e3 t) 2` agrees with `upperProf Q a 2` on ALL `S₈` polynomials!
          have hS8_fix (R : MvPolynomial NonTop4 K)
              (hR : ∀ u ∈ R.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
                u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2) :
              eval (upperProf Q (update a e3 t) 2) R = eval (upperProf Q a 2) R :=
            eval_eq_of_eq_on_vars fun u hu ↦ by
              rcases hS8_le2_or_y2 hR u hu with hw | rfl
              · have hlt := upperInitMap_weight_lt4 2 u hw
                rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw]
                rw [update_of_ne ((brA_verts_disjoint 3).1 u hw)]
              · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                  lowerZ_id_eq hMA, lowerZ_id_eq hMA,
                  show update a e3 t ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 by
                    funext w; dsimp only [Function.comp_apply]; rw [update_of_ne ((brA_verts_disjoint 3).2.1 w)]]
          have h15 := (h15_at (update a e3 t) hA2 hA3 hB1 hBU1).2.2.2.2.2.2.2.2.2.2.2.2.2.2
          dsimp only at h15
          have hL := hrel_L (update a e3 t) htGb
          have hcc : eval (upperProf Q (update a e3 t) 1) c.At11 / eval (upperProf Q (update a e3 t) 1) c.Bstar =
              eval (upperProf Q (update a e3 t) 2) LP / eval (upperProf Q (update a e3 t) 2) LQ := by
            field_simp [hBU1, hLQ_ne']; linear_combination hL.symm
          rw [hcc] at h15
          have hden_ne : eval (upperProf Q (update a e3 t) 2) (P_c true true false true) * eval (upperProf Q (update a e3 t) 2) LQ -
              eval (upperProf Q (update a e3 t) 2) LP * eval (upperProf Q (update a e3 t) 2) (Q_c true true false true) ≠ 0 := by
            intro h0; apply hLam_ne'
            have h1 := congrArg (· * eval (upperProf Q (update a e3 t) 1) c.Bstar) h0
            rw [zero_mul] at h1
            have h2 : eval (upperProf Q (update a e3 t) 2) LQ *
                (eval (upperProf Q (update a e3 t) 2) (P_c true true false true) * eval (upperProf Q (update a e3 t) 1) c.Bstar -
                  eval (upperProf Q (update a e3 t) 1) c.At11 * eval (upperProf Q (update a e3 t) 2) (Q_c true true false true)) = 0 := by
              linear_combination h1 + eval (upperProf Q (update a e3 t) 2) (Q_c true true false true) * hL
            exact (mul_eq_zero.mp h2).resolve_left hLQ_ne'
          refine ⟨?_, hB1⟩
          rw [← hS8_fix _ (hP_S8 true true true true), ← hS8_fix _ (hQ_S8 true true true true),
            ← hS8_fix _ (hP_S8 true true false true), ← hS8_fix _ (hQ_S8 true true false true),
            ← hS8_fix LP hLP_S8, ← hS8_fix LQ hLQ_S8]
          have h15_mul : (eval (upperProf Q (update a e3 t) 2) (P_c true true true true) * eval (upperProf Q (update a e3 t) 2) LQ -
              eval (upperProf Q (update a e3 t) 2) LP * eval (upperProf Q (update a e3 t) 2) (Q_c true true true true)) *
              eval (update a e3 t ∘ lowerInitSub 1) c.Bstar =
              c.k * c.k' * eval (update a e3 t ∘ lowerInitSub 1) c.At11 *
              (eval (upperProf Q (update a e3 t) 2) (P_c true true false true) * eval (upperProf Q (update a e3 t) 2) LQ -
              eval (upperProf Q (update a e3 t) 2) LP * eval (upperProf Q (update a e3 t) 2) (Q_c true true false true)) := by
            have hm := congrArg (· * (eval (upperProf Q (update a e3 t) 2) LQ * eval (update a e3 t ∘ lowerInitSub 1) c.Bstar)) h15
            set p1 := eval (upperProf Q (update a e3 t) 2) (P_c true true true true)
            set q1 := eval (upperProf Q (update a e3 t) 2) (Q_c true true true true)
            set p0 := eval (upperProf Q (update a e3 t) 2) (P_c true true false true)
            set q0 := eval (upperProf Q (update a e3 t) 2) (Q_c true true false true)
            set lp := eval (upperProf Q (update a e3 t) 2) LP
            set lq := eval (upperProf Q (update a e3 t) 2) LQ
            set at1 := eval (update a e3 t ∘ lowerInitSub 1) c.At11
            set bs1 := eval (update a e3 t ∘ lowerInitSub 1) c.Bstar
            have h1 : (p1 - lp / lq * q1) * (lq * bs1) = (p1 * lq - lp * q1) * bs1 := by
              calc (p1 - lp / lq * q1) * (lq * bs1) = (p1 * lq - (lp / lq * lq) * q1) * bs1 := by ring
                _ = (p1 * lq - lp * q1) * bs1 := by rw [div_mul_cancel₀ _ hLQ_ne']
            have h2 : c.k * c.k' * (at1 / bs1) * (p0 - lp / lq * q0) * (lq * bs1) = c.k * c.k' * at1 * (p0 * lq - lp * q0) := by
              calc c.k * c.k' * (at1 / bs1) * (p0 - lp / lq * q0) * (lq * bs1)
                  = c.k * c.k' * (at1 / bs1 * bs1) * (p0 * lq - (lp / lq * lq) * q0) := by ring
                _ = c.k * c.k' * at1 * (p0 * lq - lp * q0) := by rw [div_mul_cancel₀ _ hB1, div_mul_cancel₀ _ hLQ_ne']
            rw [← h1, ← h2]; exact hm
          rw [div_eq_div_iff hB1 (mul_ne_zero (mul_ne_zero c.hk_ne c.hk'_ne) hden_ne)]
          linear_combination -h15_mul
        obtain ⟨hv1, hB1⟩ := hval_t t₁ ht₁
        obtain ⟨hv2, hB2⟩ := hval_t t₂ ht₂'
        have heq_r : eval (update a e3 t₁ ∘ lowerInitSub 1) c.At11 / eval (update a e3 t₁ ∘ lowerInitSub 1) c.Bstar =
            eval (update a e3 t₂ ∘ lowerInitSub 1) c.At11 / eval (update a e3 t₂ ∘ lowerInitSub 1) c.Bstar :=
          hv1.trans hv2.symm
        have hcomp (t : K) : update a e3 t ∘ lowerInitSub 1 = update (a ∘ lowerInitSub 1) v3 t := by
          funext u; dsimp only [Function.comp_apply, e3]
          rw [show brA_verts 3 = v3 from rfl]
          by_cases hu : u = v3
          · subst hu; rw [update_self, update_self]
          · rw [update_of_ne (fun h ↦ hu (lowerInitSub_injective 1 h)), update_of_ne hu]; rfl
        rw [hcomp t₁] at heq_r hB1
        rw [hcomp t₂] at heq_r hB2
        have hcross : eval (update (a ∘ lowerInitSub 1) v3 t₁) c.At11 * eval (update (a ∘ lowerInitSub 1) v3 t₂) c.Bstar =
            eval (update (a ∘ lowerInitSub 1) v3 t₂) c.At11 * eval (update (a ∘ lowerInitSub 1) v3 t₁) c.Bstar := by
          have h1 := congrArg (· * (eval (update (a ∘ lowerInitSub 1) v3 t₁) c.Bstar *
            eval (update (a ∘ lowerInitSub 1) v3 t₂) c.Bstar)) heq_r
          field_simp [hB1, hB2] at h1; exact h1.trans (mul_comm _ _)
        rw [eval_update_linear (c.hAt11_deg v3), eval_update_linear (c.hAt11_deg v3),
          eval_update_linear (c.hBstar_deg v3), eval_update_linear (c.hBstar_deg v3)] at hcross
        have hdet : eval (a ∘ lowerInitSub 1) (evalZeroVar v3 c.Bstar) * eval (a ∘ lowerInitSub 1) (pderiv v3 c.At11) -
            eval (a ∘ lowerInitSub 1) (evalZeroVar v3 c.At11) * eval (a ∘ lowerInitSub 1) (pderiv v3 c.Bstar) = 0 := by
          have hfac : (t₁ - t₂) * (eval (a ∘ lowerInitSub 1) (evalZeroVar v3 c.Bstar) * eval (a ∘ lowerInitSub 1) (pderiv v3 c.At11) -
              eval (a ∘ lowerInitSub 1) (evalZeroVar v3 c.At11) * eval (a ∘ lowerInitSub 1) (pderiv v3 c.Bstar)) = 0 := by
            linear_combination hcross
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ht_ne)
        rw [eval_rename]
        have hW_eq : c.Bstar * pderiv v3 c.At11 - c.At11 * pderiv v3 c.Bstar =
            evalZeroVar v3 c.Bstar * pderiv v3 c.At11 - evalZeroVar v3 c.At11 * pderiv v3 c.Bstar := by
          linear_combination pderiv v3 c.At11 * eq_X_mul_pderiv_add_evalZeroVar (c.hBstar_deg v3) -
            pderiv v3 c.Bstar * eq_X_mul_pderiv_add_evalZeroVar (c.hAt11_deg v3)
        rw [hW_eq, map_sub, map_mul, map_mul]; exact hdet
      exact rename_injective _ (lowerInitSub_injective 1) (hren0.trans (map_zero _).symm)
    have hy1_not := notMem_vars_of_isRelPrime_wronskian (case4BConst_isRelPrime c)
      c.hAt11_deg c.hBstar_deg hW_y1
    -- Contradiction with `hlam_ne`, because `P_c true true false true = 0` and `Q_c true true false true = 0`!
    have hP0 : P_c true true false true = 0 := by
      dsimp only [P_c, expand4_coeff]
      simp only [↓reduceIte, Bool.false_eq_true]
      exact MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hm ↦
        hy1_not.1 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)))
    have hQ0 : Q_c true true false true = 0 := by
      dsimp only [Q_c, expand4_coeff]
      simp only [↓reduceIte, Bool.false_eq_true]
      exact MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hm ↦
        hy1_not.2 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)))
    obtain ⟨a0, _, hne⟩ := hlam_ne
    rw [hP0, hQ0, map_zero, zero_mul, mul_zero] at hne
    exact hne rfl
  -- **Step 1.3: Apply `hkill_LQ` to all 14 relations for `c.Bstar`!**
  have hQ_zero_11 (b0 b1 b2 b3 : Bool)
      (h11 : ∀ a : InitialData 4 K, eval a G_base ≠ 0 →
        eval (upperProf Q a 2) (P_c b0 b1 b2 b3) * eval (upperProf Q a 1) c.Bstar =
          eval (upperProf Q a 1) c.At11 * eval (upperProf Q a 2) (Q_c b0 b1 b2 b3)) :
      Q_c b0 b1 b2 b3 = 0 :=
    hkill_LQ _ _ (hP_S8 _ _ _ _) (hQ_S8 _ _ _ _) (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hBstar_deg) h11
  have hfrom_fp (a : InitialData 4 K) (ha : eval a G_base ≠ 0) (P R : MvPolynomial NonTop4 K)
      (h0 : eval (upperProf Q a 2) P -
        eval (upperProf Q a 1) c.At11 / eval (upperProf Q a 1) c.Bstar * eval (upperProf Q a 2) R = 0) :
      eval (upperProf Q a 2) P * eval (upperProf Q a 1) c.Bstar =
        eval (upperProf Q a 1) c.At11 * eval (upperProf Q a 2) R := by
    obtain ⟨_, _, _, hBU1⟩ := hGbase_ok a ha
    have hm := congrArg (· * eval (upperProf Q a 1) c.Bstar) h0
    field_simp [hBU1] at hm; linear_combination hm
  have hQ0000 : Q_c false false false false = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).1
  have hQ1000 : Q_c true false false false = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).2.1
  have hQ0100 : Q_c false true false false = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).2.2.1
  have hQ0010 : Q_c false false true false = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).2.2.2.1
  have hQ1100 : Q_c true true false false = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).2.2.2.2.1
  have hQ1010 : Q_c true false true false = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).2.2.2.2.2.1
  have hQ0110 : Q_c false true true false = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).2.2.2.2.2.2.1
  have hQ0001 : Q_c false false false true = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).2.2.2.2.2.2.2.1
  have hQ1001 : Q_c true false false true = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).2.2.2.2.2.2.2.2.1
  have hQ0101 : Q_c false true false true = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).2.2.2.2.2.2.2.2.2.1
  have hQ0011 : Q_c false false true true = 0 := hQ_zero_11 _ _ _ _ fun a ha ↦ by
    obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha; exact hfrom_fp a ha _ _ (h15_at a hA2 hA3 hB1 hBU1).2.2.2.2.2.2.2.2.2.2.1
  have hcomb_S8 (R₁ R₂ : MvPolynomial NonTop4 K) (s : K)
      (h1 : ∀ u ∈ R₁.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
        u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2)
      (h2 : ∀ u ∈ R₂.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
        u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2) :
      ∀ u ∈ (R₁ - C s * R₂).vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
        u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := fun u hu ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hu) with ha | hb
    · exact h1 u ha
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with hC | hR
      · simp [MvPolynomial.vars_C] at hC
      · exact h2 u hR
  have hcomb_deg (R₁ R₂ : MvPolynomial NonTop4 K) (s : K)
      (h1 : ∀ u, R₁.degreeOf u ≤ 1) (h2 : ∀ u, R₂.degreeOf u ≤ 1) (u : NonTop4) :
      (R₁ - C s * R₂).degreeOf u ≤ 1 := by
    refine (MvPolynomial.degreeOf_sub_le u R₁ (C s * R₂)).trans (max_le (h1 u) ?_)
    exact (MvPolynomial.degreeOf_mul_le u (C s) R₂).trans (by simp [h2 u])
  have hQ1110 : Q_c true true true false = C (c.k * c.k') * Q_c true true false true :=
    sub_eq_zero.mp (hkill_LQ (P_c true true true false - C (c.k * c.k') * P_c true true false true)
      (Q_c true true true false - C (c.k * c.k') * Q_c true true false true)
      (hcomb_S8 _ _ _ (hP_S8 _ _ _ _) (hP_S8 _ _ _ _))
      (hcomb_S8 _ _ _ (hQ_S8 _ _ _ _) (hQ_S8 _ _ _ _))
      (hcomb_deg _ _ _ (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hBstar_deg) (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hBstar_deg))
      fun a ha ↦ by
        obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha
        have h := (h15_at a hA2 hA3 hB1 hBU1).2.2.2.2.2.2.2.2.2.2.2.1
        refine hfrom_fp a ha _ _ ?_
        simp only [map_sub, map_mul, eval_C]; linear_combination h)
  have hQ1011 : Q_c true false true true = C c.k' * Q_c true true false true :=
    sub_eq_zero.mp (hkill_LQ (P_c true false true true - C c.k' * P_c true true false true)
      (Q_c true false true true - C c.k' * Q_c true true false true)
      (hcomb_S8 _ _ _ (hP_S8 _ _ _ _) (hP_S8 _ _ _ _))
      (hcomb_S8 _ _ _ (hQ_S8 _ _ _ _) (hQ_S8 _ _ _ _))
      (hcomb_deg _ _ _ (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hBstar_deg) (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hBstar_deg))
      fun a ha ↦ by
        obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha
        have h := (h15_at a hA2 hA3 hB1 hBU1).2.2.2.2.2.2.2.2.2.2.2.2.1
        refine hfrom_fp a ha _ _ ?_
        simp only [map_sub, map_mul, eval_C]; linear_combination h)
  have hQ0111 : Q_c false true true true = C c.k * Q_c true true false true :=
    sub_eq_zero.mp (hkill_LQ (P_c false true true true - C c.k * P_c true true false true)
      (Q_c false true true true - C c.k * Q_c true true false true)
      (hcomb_S8 _ _ _ (hP_S8 _ _ _ _) (hP_S8 _ _ _ _))
      (hcomb_S8 _ _ _ (hQ_S8 _ _ _ _) (hQ_S8 _ _ _ _))
      (hcomb_deg _ _ _ (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hBstar_deg) (expand4_coeff_deg _ _ _ _ _ _ _ _ c.hBstar_deg))
      fun a ha ↦ by
        obtain ⟨hA2, hA3, hB1, hBU1⟩ := hGbase_ok a ha
        have h := (h15_at a hA2 hA3 hB1 hBU1).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        refine hfrom_fp a ha _ _ ?_
        simp only [map_sub, map_mul, eval_C]; linear_combination h)
  -- Assemble the exact Branch B identity for `c.Bstar`!
  conv_lhs => rw [expand4_eq v0 v1 v2 v3 c.hBstar_deg]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one]
  change _ = Q_c true true false true * E_poly4B c.k c.k' +
    Q_c true true true true * (X v0 * X v1 * X v2 * X v3)
  simp only [show expand4_coeff v0 v1 v2 v3 false false false false c.Bstar = 0 from hQ0000,
    show expand4_coeff v0 v1 v2 v3 true false false false c.Bstar = 0 from hQ1000,
    show expand4_coeff v0 v1 v2 v3 false true false false c.Bstar = 0 from hQ0100,
    show expand4_coeff v0 v1 v2 v3 false false true false c.Bstar = 0 from hQ0010,
    show expand4_coeff v0 v1 v2 v3 true true false false c.Bstar = 0 from hQ1100,
    show expand4_coeff v0 v1 v2 v3 true false true false c.Bstar = 0 from hQ1010,
    show expand4_coeff v0 v1 v2 v3 false true true false c.Bstar = 0 from hQ0110,
    show expand4_coeff v0 v1 v2 v3 false false false true c.Bstar = 0 from hQ0001,
    show expand4_coeff v0 v1 v2 v3 true false false true c.Bstar = 0 from hQ1001,
    show expand4_coeff v0 v1 v2 v3 false true false true c.Bstar = 0 from hQ0101,
    show expand4_coeff v0 v1 v2 v3 false false true true c.Bstar = 0 from hQ0011,
    show expand4_coeff v0 v1 v2 v3 true true true false c.Bstar = C (c.k * c.k') * Q_c true true false true from hQ1110,
    show expand4_coeff v0 v1 v2 v3 true false true true c.Bstar = C c.k' * Q_c true true false true from hQ1011,
    show expand4_coeff v0 v1 v2 v3 false true true true c.Bstar = C c.k * Q_c true true false true from hQ0111]
  dsimp only [E_poly4B, Q_c, v0, v1, v2, v3]; ring

/-! ## Section 2. Exhaustive Branch B + `S₁⁽⁰⁾` Triangular Kill & Combined `false_of_case4B` -/

set_option maxHeartbeats 800000 in
/-- **Elimination of Subcase 4B-2, `f` Constant (`false_of_case4B_const`):**
Applying `case4B_const_branchB` to BOTH `c` and `c.rev` gives a 4-term tensor expansion
`B* = b₁₁ E E_rev + b₁₂ E M_rev + b₂₁ M E_rev + b₂₂ M M_rev` with `b_{ij} ∈ K[b, w₀, w₃, w₀₃]`.
Restricting to `S₁⁽⁰⁾` (`s1Collapse4`) yields triangular elimination with pivots
`k'² x₁² x₂², k' x₁² x₂², k' x₁² x₂², x₁² x₂²`, forcing `B* = 0`, contradiction! -/
theorem false_of_case4B_const [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {d : TopB0Data Q} (c : Case4BConstData d) : False := by
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  let u0 : NonTop4 := w2Sub 0 1 (by decide)
  let u1 : NonTop4 := w2Sub 1 3 (by decide)
  let u2 : NonTop4 := w1Sub 1
  let u3 : NonTop4 := w3Sub 2
  let E : MvPolynomial NonTop4 K := E_poly4B c.k c.k'
  let M : MvPolynomial NonTop4 K := X v0 * X v1 * X v2 * X v3
  let E_rev : MvPolynomial NonTop4 K :=
    C (c.k * c.k') * X u0 * X u1 * X u2 +
    X u3 * (C c.k * X u0 * X u2 + C c.k' * X u1 * X u2 + X u0 * X u1)
  let M_rev : MvPolynomial NonTop4 K := X u0 * X u1 * X u2 * X u3
  -- Branch B for `c`:
  have hB1 := case4B_const_branchB c
  let q1 := expand4_coeff v0 v1 v2 v3 true true false true c.Bstar
  let q2 := expand4_coeff v0 v1 v2 v3 true true true true c.Bstar
  change c.Bstar = q1 * E + q2 * M at hB1
  -- Branch B for `c.rev`, pulled back by `rename revNonTop`:
  have hB2_raw := congrArg (rename revNonTop) (case4B_const_branchB c.rev)
  have hrev_E : rename revNonTop (E_poly4B c.k' c.k) = E_rev := by
    dsimp only [E_poly4B, E_rev, u0, u1, u2, u3]
    simp only [map_add, map_mul, rename_C, rename_X]
    rw [show revNonTop (w2Sub 2 3 (by decide)) = w2Sub 0 1 (by decide) by decide,
      show revNonTop (w2Sub 0 2 (by decide)) = w2Sub 1 3 (by decide) by decide,
      show revNonTop (w1Sub 2) = w1Sub 1 by decide,
      show revNonTop (w3Sub 1) = w3Sub 2 by decide]; ring
  have hrev_M : rename revNonTop (X v0 * X v1 * X v2 * X v3 : MvPolynomial NonTop4 K) = M_rev := by
    dsimp only [M_rev, v0, v1, v2, v3, u0, u1, u2, u3]
    simp only [map_mul, rename_X]
    rw [show revNonTop (w2Sub 2 3 (by decide)) = w2Sub 0 1 (by decide) by decide,
      show revNonTop (w2Sub 0 2 (by decide)) = w2Sub 1 3 (by decide) by decide,
      show revNonTop (w1Sub 2) = w1Sub 1 by decide,
      show revNonTop (w3Sub 1) = w3Sub 2 by decide]
  have hB2 : ∃ r1 r2 : MvPolynomial NonTop4 K,
      (∀ w ∈ r1.vars, w ∉ ({u0, u1, u2, u3} : Finset NonTop4) ∧ w ≠ w12Sub ∧ w ≠ w3Sub 0 ∧ w ≠ w3Sub 3) ∧
      (∀ w ∈ r2.vars, w ∉ ({u0, u1, u2, u3} : Finset NonTop4) ∧ w ≠ w12Sub ∧ w ≠ w3Sub 0 ∧ w ≠ w3Sub 3) ∧
      c.Bstar = r1 * E_rev + r2 * M_rev := by
    change rename revNonTop (rename revNonTop c.Bstar) =
      rename revNonTop (expand4_coeff v0 v1 v2 v3 true true false true c.rev.Bstar * E_poly4B c.k' c.k +
        expand4_coeff v0 v1 v2 v3 true true true true c.rev.Bstar * (X v0 * X v1 * X v2 * X v3)) at hB2_raw
    rw [rename_rename, show revNonTop ∘ revNonTop = id from funext revNonTop_involutive, rename_id,
      map_add, map_mul, map_mul, hrev_E, hrev_M] at hB2_raw
    have hnot_u (b0 b1 b2 b3 : Bool) :
        ∀ w ∈ (rename revNonTop (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 c.rev.Bstar)).vars,
          w ∉ ({u0, u1, u2, u3} : Finset NonTop4) ∧ w ≠ w12Sub ∧ w ≠ w3Sub 0 ∧ w ≠ w3Sub 3 := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hw)
      have hnot4 := expand4_coeff_notMem (v₀ := v0) (v₁ := v1) (v₂ := v2) (v₃ := v3) b0 b1 b2 b3 c.rev.hBstar_deg
      have hsub := expand4_coeff_vars_sub v0 v1 v2 v3 b0 b1 b2 b3 c.rev.Bstar hx
      refine ⟨fun hm ↦ ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · have hx0 : x = v0 := by have := congrArg revNonTop h; rw [revNonTop_involutive] at this; rw [this]; decide
          subst hx0; exact hnot4.1 hx
        · have hx1 : x = v1 := by have := congrArg revNonTop h; rw [revNonTop_involutive] at this; rw [this]; decide
          subst hx1; exact hnot4.2.1 hx
        · have hx2 : x = v2 := by have := congrArg revNonTop h; rw [revNonTop_involutive] at this; rw [this]; decide
          subst hx2; exact hnot4.2.2.1 hx
        · have hx3 : x = v3 := by have := congrArg revNonTop h; rw [revNonTop_involutive] at this; rw [this]; decide
          subst hx3; exact hnot4.2.2.2 hx
      · intro h; have : x = w12Sub := by have := congrArg revNonTop h; rw [revNonTop_involutive, revNonTop_w12Sub] at this; exact this
        exact c.rev.hBstar_not.1 (this ▸ hsub)
      · intro h; have : x = w3Sub 3 := by have := congrArg revNonTop h; rw [revNonTop_involutive, revNonTop_w3Sub_0] at this; exact this
        exact c.rev.hBstar_not.2.2 (this ▸ hsub)
      · intro h; have : x = w3Sub 0 := by have := congrArg revNonTop h; rw [revNonTop_involutive, revNonTop_w3Sub_3] at this; exact this
        exact c.rev.hBstar_not.2.1 (this ▸ hsub)
    exact ⟨_, _, hnot_u true true false true, hnot_u true true true true, hB2_raw⟩
  obtain ⟨r1, r2, hr1_not, hr2_not, hB2_eq⟩ := hB2
  have hcomm_op (v : NonTop4) (b : Bool) (R F : MvPolynomial NonTop4 K) (hF : v ∉ F.vars) :
      (if b then pderiv v (R * F) else evalZeroVar v (R * F)) =
        (if b then pderiv v R else evalZeroVar v R) * F := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_mul, evalZeroVar_eq_self_of_notMem_vars hF]
    · simp only [↓reduceIte, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_eq_zero_of_notMem_vars hF, mul_zero, zero_add]; ring
  have hnot_v_Erev : ∀ v ∈ ({v0, v1, v2, v3} : Finset NonTop4), v ∉ E_rev.vars ∧ v ∉ M_rev.vars := by
    intro v hv
    have hX (w : NonTop4) (h : w ≠ v) : v ∉ (X w : MvPolynomial NonTop4 K).vars := by
      rw [MvPolynomial.vars_X, Finset.mem_singleton]; exact h.symm
    have hdisj : ∀ a ∈ ({v0, v1, v2, v3} : Finset NonTop4),
        u0 ≠ a ∧ u1 ≠ a ∧ u2 ≠ a ∧ u3 ≠ a := by decide
    obtain ⟨h0, h1, h2, h3⟩ := hdisj v hv
    have hnot_mul (P R : MvPolynomial NonTop4 K) (hp : v ∉ P.vars) (hr : v ∉ R.vars) :
        v ∉ (P * R).vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim hp hr
    have hnot_add (P R : MvPolynomial NonTop4 K) (hp : v ∉ P.vars) (hr : v ∉ R.vars) :
        v ∉ (P + R).vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h)).elim hp hr
    have hC (s : K) : v ∉ (C s : MvPolynomial NonTop4 K).vars := by simp [MvPolynomial.vars_C]
    exact ⟨hnot_add _ _ (hnot_mul _ _ (hnot_mul _ _ (hnot_mul _ _ (hC _) (hX _ h0)) (hX _ h1)) (hX _ h2))
      (hnot_mul _ _ (hX _ h3) (hnot_add _ _ (hnot_add _ _ (hnot_mul _ _ (hnot_mul _ _ (hC _) (hX _ h0)) (hX _ h2))
        (hnot_mul _ _ (hnot_mul _ _ (hC _) (hX _ h1)) (hX _ h2))) (hnot_mul _ _ (hX _ h0) (hX _ h1)))),
      hnot_mul _ _ (hnot_mul _ _ (hnot_mul _ _ (hX _ h0) (hX _ h1)) (hX _ h2)) (hX _ h3)⟩
  have hcomm_exp (b0 b1 b2 b3 : Bool) (R F : MvPolynomial NonTop4 K)
      (hF : ∀ v ∈ ({v0, v1, v2, v3} : Finset NonTop4), v ∉ F.vars) :
      expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 (R * F) = expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R * F := by
    dsimp only [expand4_coeff]
    rw [hcomm_op v0 b0 R F (hF v0 (by simp)), hcomm_op v1 b1 _ F (hF v1 (by simp)),
      hcomm_op v2 b2 _ F (hF v2 (by simp)), hcomm_op v3 b3 _ F (hF v3 (by simp))]
  have hadd_exp (b0 b1 b2 b3 : Bool) (R₁ R₂ : MvPolynomial NonTop4 K) :
      expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 (R₁ + R₂) =
        expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R₁ + expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R₂ := by
    have hop (v : NonTop4) (b : Bool) (P₁ P₂ : MvPolynomial NonTop4 K) :
        (if b then pderiv v (P₁ + P₂) else evalZeroVar v (P₁ + P₂)) =
          (if b then pderiv v P₁ else evalZeroVar v P₁) + (if b then pderiv v P₂ else evalZeroVar v P₂) := by
      cases b <;> simp [map_add]
    dsimp only [expand4_coeff]; rw [hop, hop, hop, hop]
  let b11 := expand4_coeff v0 v1 v2 v3 true true false true r1
  let b12 := expand4_coeff v0 v1 v2 v3 true true false true r2
  let b21 := expand4_coeff v0 v1 v2 v3 true true true true r1
  let b22 := expand4_coeff v0 v1 v2 v3 true true true true r2
  have hq1_eq : q1 = b11 * E_rev + b12 * M_rev := by
    dsimp only [q1, b11, b12]; rw [hB2_eq, hadd_exp,
      hcomm_exp _ _ _ _ r1 E_rev (fun v hv ↦ (hnot_v_Erev v hv).1),
      hcomm_exp _ _ _ _ r2 M_rev (fun v hv ↦ (hnot_v_Erev v hv).2)]
  have hq2_eq : q2 = b21 * E_rev + b22 * M_rev := by
    dsimp only [q2, b21, b22]; rw [hB2_eq, hadd_exp,
      hcomm_exp _ _ _ _ r1 E_rev (fun v hv ↦ (hnot_v_Erev v hv).1),
      hcomm_exp _ _ _ _ r2 M_rev (fun v hv ↦ (hnot_v_Erev v hv).2)]
  have hBstar_4 : c.Bstar = b11 * E * E_rev + b12 * E * M_rev + b21 * M * E_rev + b22 * M * M_rev := by
    rw [hB1, hq1_eq, hq2_eq]; ring
  -- Check that `b11, b12, b21, b22 ∈ K[b, w₀, w₃, w₀₃]`!
  have hb_vars_of (R : MvPolynomial NonTop4 K)
      (hR_deg : ∀ u, R.degreeOf u ≤ 1)
      (hR_not : ∀ w ∈ R.vars, w ∉ ({u0, u1, u2, u3} : Finset NonTop4) ∧ w ≠ w12Sub ∧ w ≠ w3Sub 0 ∧ w ≠ w3Sub 3)
      (b2 : Bool) :
      ∀ w ∈ (expand4_coeff v0 v1 v2 v3 true true b2 true R).vars,
        w = bSub ∨ w = w1Sub 0 ∨ w = w1Sub 3 ∨ w = w2Sub 0 3 (by decide) := by
    intro w hw
    have hsub := expand4_coeff_vars_sub v0 v1 v2 v3 true true b2 true R hw
    have hnotv := expand4_coeff_notMem (v₀ := v0) (v₁ := v1) (v₂ := v2) (v₃ := v3) true true b2 true hR_deg
    have hnotu := hR_not w hsub
    have hall : ∀ x : NonTop4, x ∈ ([w12Sub, w3Sub 0, w3Sub 3, v0, v1, v2, v3, u0, u1, u2, u3,
        bSub, w1Sub 0, w1Sub 3, w2Sub 0 3 (by decide)] : List NonTop4) := by decide
    have hw_in := hall w
    have hnu0 : w ≠ u0 := fun h ↦ hnotu.1 (by simp [h])
    have hnu1 : w ≠ u1 := fun h ↦ hnotu.1 (by simp [h])
    have hnu2 : w ≠ u2 := fun h ↦ hnotu.1 (by simp [h])
    have hnu3 : w ≠ u3 := fun h ↦ hnotu.1 (by simp [h])
    have hnv0 : w ≠ v0 := fun h ↦ by subst h; exact hnotv.1 hw
    have hnv1 : w ≠ v1 := fun h ↦ by subst h; exact hnotv.2.1 hw
    have hnv2 : w ≠ v2 := fun h ↦ by subst h; exact hnotv.2.2.1 hw
    have hnv3 : w ≠ v3 := fun h ↦ by subst h; exact hnotv.2.2.2 hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false, hnotu.2.1, hnotu.2.2.1, hnotu.2.2.2,
      hnv0, hnv1, hnv2, hnv3, hnu0, hnu1, hnu2, hnu3, false_or] at hw_in
    exact hw_in
  -- Note `r1, r2` have degree `≤ 1` (since `c.Bstar = r1 * E_rev + r2 * M_rev`, or simply from their construction —
  -- wait: `r1, r2` came from `hB2` existentially, so let's show `degreeOf u ≤ 1` directly from `hB2_eq`?
  -- Even simpler: prove `r1, r2` have `degreeOf ≤ 1` right inside `hB2`! Actually, look: we can just use
  -- `b11 := expand4_coeff u0 u1 u2 u3 true true false true q1`? NO, just add `degreeOf ≤ 1` to `hB2`!).
  -- Let's check: from `hB2_eq`, `r1, r2` are multiaffine because `c.Bstar` is multiaffine and `E_rev, M_rev` don't share variables with `r1, r2`!
  have hr_deg (R : MvPolynomial NonTop4 K) (b2 : Bool)
      (hR_not : ∀ w ∈ R.vars, w ∉ ({u0, u1, u2, u3} : Finset NonTop4) ∧ w ≠ w12Sub ∧ w ≠ w3Sub 0 ∧ w ≠ w3Sub 3)
      (hR_eq : R = expand4_coeff u0 u1 u2 u3 true true b2 true c.Bstar) :
      ∀ u, R.degreeOf u ≤ 1 := by
    rw [hR_eq]; exact expand4_coeff_deg u0 u1 u2 u3 true true b2 true c.hBstar_deg
  have hr1_eq : r1 = expand4_coeff u0 u1 u2 u3 true true false true c.Bstar := by
    have h1 : expand4_coeff u0 u1 u2 u3 true true false true (r1 * E_rev + r2 * M_rev) = r1 := by
      have hcomm_u (v : NonTop4) (b : Bool) (R F : MvPolynomial NonTop4 K) (hR : v ∉ R.vars) :
          (if b then pderiv v (R * F) else evalZeroVar v (R * F)) =
            R * (if b then pderiv v F else evalZeroVar v F) := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, map_mul, evalZeroVar_eq_self_of_notMem_vars hR]
        · simp only [↓reduceIte, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_eq_zero_of_notMem_vars hR, mul_zero, add_zero]
      have hexp_u (R F : MvPolynomial NonTop4 K) (hR : ∀ w ∈ R.vars, w ∉ ({u0, u1, u2, u3} : Finset NonTop4)) :
          expand4_coeff u0 u1 u2 u3 true true false true (R * F) =
            R * expand4_coeff u0 u1 u2 u3 true true false true F := by
        dsimp only [expand4_coeff]
        rw [hcomm_u u0 true R F (fun h ↦ hR u0 h (by simp)),
          hcomm_u u1 true R _ (fun h ↦ hR u1 h (by simp)),
          hcomm_u u2 false R _ (fun h ↦ hR u2 h (by simp)),
          hcomm_u u3 true R _ (fun h ↦ hR u3 h (by simp))]
      have hadd_u (P₁ P₂ : MvPolynomial NonTop4 K) :
          expand4_coeff u0 u1 u2 u3 true true false true (P₁ + P₂) =
            expand4_coeff u0 u1 u2 u3 true true false true P₁ + expand4_coeff u0 u1 u2 u3 true true false true P₂ := by
        have hop (v : NonTop4) (b : Bool) (A B : MvPolynomial NonTop4 K) :
            (if b then pderiv v (A + B) else evalZeroVar v (A + B)) =
              (if b then pderiv v A else evalZeroVar v A) + (if b then pderiv v B else evalZeroVar v B) := by
          cases b <;> simp [map_add]
        dsimp only [expand4_coeff]; rw [hop, hop, hop, hop]
      have hu01 : u0 ≠ u1 := by decide
      have hu02 : u0 ≠ u2 := by decide
      have hu03 : u0 ≠ u3 := by decide
      have hu12 : u1 ≠ u2 := by decide
      have hu13 : u1 ≠ u3 := by decide
      have hu23 : u2 ≠ u3 := by decide
      have hE_c : expand4_coeff u0 u1 u2 u3 true true false true E_rev = 1 := by
        dsimp only [expand4_coeff, E_rev]; simp only [Bool.false_eq_true, ↓reduceIte]
        simp [map_add, map_mul, Derivation.leibniz, pderiv_X, pderiv_C, evalZeroVar_X_self,
          evalZeroVar_X_of_ne, hu01, hu02, hu03, hu01.symm, hu12, hu13,
          hu02.symm, hu12.symm, hu23, hu03.symm, hu13.symm, hu23.symm]
      have hM_c : expand4_coeff u0 u1 u2 u3 true true false true M_rev = 0 := by
        dsimp only [expand4_coeff, M_rev]; simp only [Bool.false_eq_true, ↓reduceIte]
        simp [map_mul, Derivation.leibniz, pderiv_X, evalZeroVar_X_self, evalZeroVar_X_of_ne,
          hu01, hu02, hu03, hu01.symm, hu12, hu13,
          hu02.symm, hu12.symm, hu23, hu03.symm, hu13.symm, hu23.symm]
      rw [hadd_u, hexp_u r1 E_rev (fun w hw ↦ (hr1_not w hw).1),
        hexp_u r2 M_rev (fun w hw ↦ (hr2_not w hw).1), hE_c, hM_c, mul_one, mul_zero, add_zero]
    rw [hB2_eq, h1]
  have hr2_eq : r2 = expand4_coeff u0 u1 u2 u3 true true true true c.Bstar := by
    have h1 : expand4_coeff u0 u1 u2 u3 true true true true (r1 * E_rev + r2 * M_rev) = r2 := by
      have hcomm_u (v : NonTop4) (R F : MvPolynomial NonTop4 K) (hR : v ∉ R.vars) :
          pderiv v (R * F) = R * pderiv v F := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_eq_zero_of_notMem_vars hR, mul_zero, add_zero]
      have hexp_u (R F : MvPolynomial NonTop4 K) (hR : ∀ w ∈ R.vars, w ∉ ({u0, u1, u2, u3} : Finset NonTop4)) :
          expand4_coeff u0 u1 u2 u3 true true true true (R * F) =
            R * expand4_coeff u0 u1 u2 u3 true true true true F := by
        dsimp only [expand4_coeff]; simp only [↓reduceIte]
        rw [hcomm_u u0 R F (fun h ↦ hR u0 h (by simp)),
          hcomm_u u1 R _ (fun h ↦ hR u1 h (by simp)),
          hcomm_u u2 R _ (fun h ↦ hR u2 h (by simp)),
          hcomm_u u3 R _ (fun h ↦ hR u3 h (by simp))]
      have hadd_u (P₁ P₂ : MvPolynomial NonTop4 K) :
          expand4_coeff u0 u1 u2 u3 true true true true (P₁ + P₂) =
            expand4_coeff u0 u1 u2 u3 true true true true P₁ + expand4_coeff u0 u1 u2 u3 true true true true P₂ := by
        dsimp only [expand4_coeff]; simp only [↓reduceIte, map_add]
      have hu01 : u0 ≠ u1 := by decide
      have hu02 : u0 ≠ u2 := by decide
      have hu03 : u0 ≠ u3 := by decide
      have hu12 : u1 ≠ u2 := by decide
      have hu13 : u1 ≠ u3 := by decide
      have hu23 : u2 ≠ u3 := by decide
      have hE_c : expand4_coeff u0 u1 u2 u3 true true true true E_rev = 0 := by
        dsimp only [expand4_coeff, E_rev]; simp only [↓reduceIte]
        simp [map_add, map_mul, Derivation.leibniz, pderiv_X, pderiv_C,
          hu01, hu02, hu03, hu01.symm, hu12, hu13,
          hu02.symm, hu12.symm, hu23, hu03.symm, hu13.symm, hu23.symm]
      have hM_c : expand4_coeff u0 u1 u2 u3 true true true true M_rev = 1 := by
        dsimp only [expand4_coeff, M_rev]; simp only [↓reduceIte]
        simp [map_mul, Derivation.leibniz, pderiv_X,
          hu01, hu02, hu03, hu01.symm, hu12, hu13,
          hu02.symm, hu12.symm, hu23, hu03.symm, hu13.symm, hu23.symm]
      rw [hadd_u, hexp_u r1 E_rev (fun w hw ↦ (hr1_not w hw).1),
        hexp_u r2 M_rev (fun w hw ↦ (hr2_not w hw).1), hE_c, hM_c, mul_zero, mul_one, zero_add]
    rw [hB2_eq, h1]
  have hb11_v := hb_vars_of r1 (hr_deg r1 false hr1_not hr1_eq) hr1_not false
  have hb12_v := hb_vars_of r2 (hr_deg r2 true hr2_not hr2_eq) hr2_not false
  have hb21_v := hb_vars_of r1 (hr_deg r1 false hr1_not hr1_eq) hr1_not true
  have hb22_v := hb_vars_of r2 (hr_deg r2 true hr2_not hr2_eq) hr2_not true
  -- **Restrict `hBstar_4` to `S₁⁽⁰⁾` (`rename s1Collapse4`) and run triangular elimination!**
  have hBstar_s1 : rename s1Collapse4 c.Bstar = 0 := by
    have h1 := d.hBhat_s1
    rw [c.hBhat, map_mul, rename_X, show s1Collapse4 w12Sub = w12Sub by decide] at h1
    exact (mul_eq_zero.mp h1).resolve_left (X_ne_zero w12Sub)
  have hs1 := congrArg (rename s1Collapse4) hBstar_4
  rw [hBstar_s1] at hs1
  -- Helpers for `b_{ij}` under `s1Collapse4`:
  have hb_s1_not (R : MvPolynomial NonTop4 K)
      (hR : ∀ w ∈ R.vars, w = bSub ∨ w = w1Sub 0 ∨ w = w1Sub 3 ∨ w = w2Sub 0 3 (by decide))
      (x : NonTop4) (hx : x = u0 ∨ x = v1 ∨ x = v3 ∨ x = u3) :
      x ∉ (rename s1Collapse4 R).vars := fun hm ↦ by
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
    rcases hR w hw with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl <;>
      (revert heq; decide)
  have hb_eq_zero_of_s1 (R : MvPolynomial NonTop4 K)
      (hR : ∀ w ∈ R.vars, w = bSub ∨ w = w1Sub 0 ∨ w = w1Sub 3 ∨ w = w2Sub 0 3 (by decide))
      (h0 : rename s1Collapse4 R = 0) : R = 0 := by
    let S := {w : NonTop4 // w ∈ R.vars}
    obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := R)
      (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
    have hinjS : Injective (s1Collapse4 ∘ Subtype.val : S → NonTop4) := fun a b hab ↦ Subtype.ext (by
      dsimp only [Function.comp_apply] at hab
      rcases hR a.1 a.2 with ha | ha | ha | ha <;> rcases hR b.1 b.2 with hb | hb | hb | hb <;>
        (rw [ha, hb] at hab ⊢; try exact absurd hab (by decide)))
    rw [← hR', rename_rename] at h0
    rw [← hR', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
  -- Evaluate `rename s1Collapse4` on `E, M, E_rev, M_rev`!
  let Es1 : MvPolynomial NonTop4 K :=
    C (c.k * c.k') * X w12Sub * X v1 * X u2 +
    X v3 * (C c.k' * X w12Sub * X u2 + C c.k * X v1 * X u2 + X w12Sub * X v1)
  let Ms1 : MvPolynomial NonTop4 K := X w12Sub * X v1 * X u2 * X v3
  let Erevs1 : MvPolynomial NonTop4 K :=
    C (c.k * c.k') * X u0 * X w12Sub * X u2 +
    X u3 * (C c.k * X u0 * X u2 + C c.k' * X w12Sub * X u2 + X u0 * X w12Sub)
  let Mrevs1 : MvPolynomial NonTop4 K := X u0 * X w12Sub * X u2 * X u3
  have hs1_eq : 0 = rename s1Collapse4 b11 * Es1 * Erevs1 + rename s1Collapse4 b12 * Es1 * Mrevs1 +
      rename s1Collapse4 b21 * Ms1 * Erevs1 + rename s1Collapse4 b22 * Ms1 * Mrevs1 := by
    have hE_s : rename s1Collapse4 E = Es1 := by
      dsimp only [E, E_poly4B, Es1, v0, v1, v2, v3, u2]
      simp only [map_add, map_mul, rename_C, rename_X,
        show s1Collapse4 (w2Sub 2 3 (by decide)) = w12Sub by decide,
        show s1Collapse4 (w2Sub 0 2 (by decide)) = w2Sub 0 2 (by decide) by decide,
        show s1Collapse4 (w1Sub 2) = w1Sub 1 by decide,
        show s1Collapse4 (w3Sub 1) = w3Sub 1 by decide]
    have hM_s : rename s1Collapse4 M = Ms1 := by
      dsimp only [M, Ms1, v0, v1, v2, v3, u2]
      simp only [map_mul, rename_X,
        show s1Collapse4 (w2Sub 2 3 (by decide)) = w12Sub by decide,
        show s1Collapse4 (w2Sub 0 2 (by decide)) = w2Sub 0 2 (by decide) by decide,
        show s1Collapse4 (w1Sub 2) = w1Sub 1 by decide,
        show s1Collapse4 (w3Sub 1) = w3Sub 1 by decide]
    have hEr_s : rename s1Collapse4 E_rev = Erevs1 := by
      dsimp only [E_rev, Erevs1, u0, u1, u2, u3]
      simp only [map_add, map_mul, rename_C, rename_X,
        show s1Collapse4 (w2Sub 0 1 (by decide)) = w2Sub 0 1 (by decide) by decide,
        show s1Collapse4 (w2Sub 1 3 (by decide)) = w12Sub by decide,
        show s1Collapse4 (w1Sub 1) = w1Sub 1 by decide,
        show s1Collapse4 (w3Sub 2) = w3Sub 2 by decide]
    have hMr_s : rename s1Collapse4 M_rev = Mrevs1 := by
      dsimp only [M_rev, Mrevs1, u0, u1, u2, u3]
      simp only [map_mul, rename_X,
        show s1Collapse4 (w2Sub 0 1 (by decide)) = w2Sub 0 1 (by decide) by decide,
        show s1Collapse4 (w2Sub 1 3 (by decide)) = w12Sub by decide,
        show s1Collapse4 (w1Sub 1) = w1Sub 1 by decide,
        show s1Collapse4 (w3Sub 2) = w3Sub 2 by decide]
    simpa only [map_add, map_mul, hE_s, hM_s, hEr_s, hMr_s] using hs1
  -- Operator helper: `op_apply` on `rename s1Collapse4 R * F * G` for `x ∈ {u0, v1, v3, u3}`!
  have hw_u0 : w12Sub ≠ u0 := by decide
  have hw_v1 : w12Sub ≠ v1 := by decide
  have hw_v3 : w12Sub ≠ v3 := by decide
  have hw_u3 : w12Sub ≠ u3 := by decide
  have hu2_u0 : u2 ≠ u0 := by decide
  have hu2_v1 : u2 ≠ v1 := by decide
  have hu2_v3 : u2 ≠ v3 := by decide
  have hu2_u3 : u2 ≠ u3 := by decide
  have hu0_v1 : u0 ≠ v1 := by decide
  have hu0_v3 : u0 ≠ v3 := by decide
  have hu0_u3 : u0 ≠ u3 := by decide
  have hv1_v3 : v1 ≠ v3 := by decide
  have hv1_u3 : v1 ≠ u3 := by decide
  have hv3_u3 : v3 ≠ u3 := by decide
  have hpd_const (R F : MvPolynomial NonTop4 K) (x : NonTop4) (hx : x ∉ R.vars) :
      pderiv x (R * F) = R * pderiv x F := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_eq_zero_of_notMem_vars hx, mul_zero, add_zero]
  have hez_const (R F : MvPolynomial NonTop4 K) (x : NonTop4) (hx : x ∉ R.vars) :
      evalZeroVar x (R * F) = R * evalZeroVar x F := by
    rw [map_mul, evalZeroVar_eq_self_of_notMem_vars hx]
  have hx1x2_ne : (X w12Sub * X u2 * (X w12Sub * X u2) : MvPolynomial NonTop4 K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  -- Pre-compute `evalZeroVar` on the 4 collapsed factors `Es1, Ms1, Erevs1, Mrevs1`!
  have hEs1_v1 : evalZeroVar v1 Es1 = X v3 * (C c.k' * X w12Sub * X u2) := by
    dsimp only [Es1]
    simp only [map_add, map_mul, evalZeroVar_C, evalZeroVar_X_self,
      evalZeroVar_X_of_ne hw_v1, evalZeroVar_X_of_ne hu2_v1, evalZeroVar_X_of_ne hv1_v3.symm,
      mul_zero, zero_mul, add_zero, zero_add]
  have hMs1_v1 : evalZeroVar v1 Ms1 = 0 := by
    dsimp only [Ms1]; simp only [map_mul, evalZeroVar_X_self, mul_zero, zero_mul]
  have hEs1_u0 : evalZeroVar u0 Es1 = Es1 := by
    dsimp only [Es1]
    simp only [map_add, map_mul, evalZeroVar_C,
      evalZeroVar_X_of_ne hw_u0, evalZeroVar_X_of_ne hu2_u0, evalZeroVar_X_of_ne hu0_v1.symm,
      evalZeroVar_X_of_ne hu0_v3.symm]
  have hMs1_u0 : evalZeroVar u0 Ms1 = Ms1 := by
    dsimp only [Ms1]
    simp only [map_mul, evalZeroVar_X_of_ne hw_u0, evalZeroVar_X_of_ne hu2_u0,
      evalZeroVar_X_of_ne hu0_v1.symm, evalZeroVar_X_of_ne hu0_v3.symm]
  have hErevs1_u0 : evalZeroVar u0 Erevs1 = X u3 * (C c.k' * X w12Sub * X u2) := by
    dsimp only [Erevs1]
    simp only [map_add, map_mul, evalZeroVar_C, evalZeroVar_X_self,
      evalZeroVar_X_of_ne hw_u0, evalZeroVar_X_of_ne hu2_u0, evalZeroVar_X_of_ne hu0_u3.symm,
      mul_zero, zero_mul, add_zero, zero_add]
  have hMrevs1_u0 : evalZeroVar u0 Mrevs1 = 0 := by
    dsimp only [Mrevs1]; simp only [map_mul, evalZeroVar_X_self, mul_zero, zero_mul]
  have hErevs1_v1 : evalZeroVar v1 Erevs1 = Erevs1 := by
    dsimp only [Erevs1]
    simp only [map_add, map_mul, evalZeroVar_C,
      evalZeroVar_X_of_ne hw_v1, evalZeroVar_X_of_ne hu2_v1, evalZeroVar_X_of_ne hu0_v1,
      evalZeroVar_X_of_ne hv1_u3.symm]
  have hMrevs1_v1 : evalZeroVar v1 Mrevs1 = Mrevs1 := by
    dsimp only [Mrevs1]
    simp only [map_mul, evalZeroVar_X_of_ne hw_v1, evalZeroVar_X_of_ne hu2_v1,
      evalZeroVar_X_of_ne hu0_v1, evalZeroVar_X_of_ne hv1_u3.symm]
  -- Pre-compute `pderiv` on the surviving factors (all 1–2 lines, instant!):
  have hpd_X_self (x : NonTop4) : pderiv x (X x : MvPolynomial NonTop4 K) = 1 := by simp [pderiv_X]
  have hpd_X_ne {x y : NonTop4} (h : x ≠ y) : pderiv x (X y : MvPolynomial NonTop4 K) = 0 := by
    simp [pderiv_X, h]
  -- Step 1: Pivot `y₁ y₂` at `u0 = v1 = 0` ⇒ `b11 = 0`!
  have hb11_0 : b11 = 0 := by
    have h1 := congrArg (fun P ↦ pderiv v3 (pderiv u3 (evalZeroVar u0 (evalZeroVar v1 P)))) hs1_eq
    simp only [map_zero, map_add, map_mul,
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b11 hb11_v v1 (Or.inr (Or.inl rfl))),
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b12 hb12_v v1 (Or.inr (Or.inl rfl))),
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b21 hb21_v v1 (Or.inr (Or.inl rfl))),
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b22 hb22_v v1 (Or.inr (Or.inl rfl))),
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b11 hb11_v u0 (Or.inl rfl)),
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b12 hb12_v u0 (Or.inl rfl)),
      hEs1_v1, hMs1_v1, hErevs1_v1, hMrevs1_v1, hErevs1_u0, hMrevs1_u0,
      evalZeroVar_C, evalZeroVar_X_of_ne hw_u0, evalZeroVar_X_of_ne hu2_u0, evalZeroVar_X_of_ne hu0_v3.symm,
      mul_zero, zero_mul, add_zero, zero_add] at h1
    rw [mul_assoc, hpd_const _ _ u3 (hb_s1_not b11 hb11_v u3 (Or.inr (Or.inr (Or.inr rfl)))),
      hpd_const _ _ v3 (hb_s1_not b11 hb11_v v3 (Or.inr (Or.inr (Or.inl rfl))))] at h1
    have hD1 : pderiv v3 (pderiv u3 (X v3 * (C c.k' * X w12Sub * X u2) * (X u3 * (C c.k' * X w12Sub * X u2)))) =
        C (c.k' * c.k') * (X w12Sub * X u2 * (X w12Sub * X u2)) := by
      have hre : X v3 * (C c.k' * X w12Sub * X u2) * (X u3 * (C c.k' * X w12Sub * X u2)) =
          X v3 * (X u3 * (C (c.k' * c.k') * (X w12Sub * X u2 * (X w12Sub * X u2)))) := by
        rw [map_mul]; ring
      rw [hre]
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, hpd_X_self,
        hpd_X_ne hw_u3.symm, hpd_X_ne hu2_u3.symm, hpd_X_ne hv3_u3.symm,
        hpd_X_ne hw_v3.symm, hpd_X_ne hu2_v3.symm, hpd_X_ne hv3_u3,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    rw [hD1] at h1
    exact hb_eq_zero_of_s1 b11 hb11_v ((mul_eq_zero.mp h1.symm).resolve_right
      (mul_ne_zero (by rw [Ne, C_eq_zero]; exact mul_ne_zero c.hk'_ne c.hk'_ne) hx1x2_ne))
  rw [hb11_0, map_zero, zero_mul, zero_mul, zero_add] at hs1_eq
  -- Step 2: Pivot `u0 y₁ y₂` at `v1 = 0` ⇒ `b12 = 0`!
  have hb12_0 : b12 = 0 := by
    have h1 := congrArg (fun P ↦ pderiv v3 (pderiv u3 (pderiv u0 (evalZeroVar v1 P)))) hs1_eq
    simp only [map_zero, map_add, map_mul,
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b12 hb12_v v1 (Or.inr (Or.inl rfl))),
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b21 hb21_v v1 (Or.inr (Or.inl rfl))),
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b22 hb22_v v1 (Or.inr (Or.inl rfl))),
      hEs1_v1, hMs1_v1, hErevs1_v1, hMrevs1_v1,
      mul_zero, zero_mul, add_zero, zero_add] at h1
    rw [mul_assoc, hpd_const _ _ u0 (hb_s1_not b12 hb12_v u0 (Or.inl rfl)),
      hpd_const _ _ u3 (hb_s1_not b12 hb12_v u3 (Or.inr (Or.inr (Or.inr rfl)))),
      hpd_const _ _ v3 (hb_s1_not b12 hb12_v v3 (Or.inr (Or.inr (Or.inl rfl))))] at h1
    have hD2 : pderiv v3 (pderiv u3 (pderiv u0 (X v3 * (C c.k' * X w12Sub * X u2) * Mrevs1))) =
        C c.k' * (X w12Sub * X u2 * (X w12Sub * X u2)) := by
      have hre : X v3 * (C c.k' * X w12Sub * X u2) * Mrevs1 =
          X v3 * (X u3 * (X u0 * (C c.k' * (X w12Sub * X u2 * (X w12Sub * X u2))))) := by
        dsimp only [Mrevs1]; ring
      rw [hre]
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, hpd_X_self,
        hpd_X_ne hw_u0.symm, hpd_X_ne hu2_u0.symm, hpd_X_ne hu0_v3, hpd_X_ne hu0_u3,
        hpd_X_ne hw_u3.symm, hpd_X_ne hu2_u3.symm, hpd_X_ne hv3_u3.symm,
        hpd_X_ne hw_v3.symm, hpd_X_ne hu2_v3.symm, hpd_X_ne hv3_u3,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    rw [hD2] at h1
    exact hb_eq_zero_of_s1 b12 hb12_v ((mul_eq_zero.mp h1.symm).resolve_right
      (mul_ne_zero (by rw [Ne, C_eq_zero]; exact c.hk'_ne) hx1x2_ne))
  rw [hb12_0, map_zero, zero_mul, zero_mul, zero_add] at hs1_eq
  -- Step 3: Pivot `v1 y₁ y₂` at `u0 = 0` ⇒ `b21 = 0`!
  have hb21_0 : b21 = 0 := by
    have h1 := congrArg (fun P ↦ pderiv v3 (pderiv u3 (pderiv v1 (evalZeroVar u0 P)))) hs1_eq
    simp only [map_zero, map_add, map_mul,
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b21 hb21_v u0 (Or.inl rfl)),
      evalZeroVar_eq_self_of_notMem_vars (hb_s1_not b22 hb22_v u0 (Or.inl rfl)),
      hMs1_u0, hErevs1_u0, hMrevs1_u0,
      mul_zero, zero_mul, add_zero, zero_add] at h1
    rw [mul_assoc, hpd_const _ _ v1 (hb_s1_not b21 hb21_v v1 (Or.inr (Or.inl rfl))),
      hpd_const _ _ u3 (hb_s1_not b21 hb21_v u3 (Or.inr (Or.inr (Or.inr rfl)))),
      hpd_const _ _ v3 (hb_s1_not b21 hb21_v v3 (Or.inr (Or.inr (Or.inl rfl))))] at h1
    have hD3 : pderiv v3 (pderiv u3 (pderiv v1 (Ms1 * (X u3 * (C c.k' * X w12Sub * X u2))))) =
        C c.k' * (X w12Sub * X u2 * (X w12Sub * X u2)) := by
      have hre : Ms1 * (X u3 * (C c.k' * X w12Sub * X u2)) =
          X v3 * (X u3 * (X v1 * (C c.k' * (X w12Sub * X u2 * (X w12Sub * X u2))))) := by
        dsimp only [Ms1]; ring
      rw [hre]
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, hpd_X_self,
        hpd_X_ne hw_v1.symm, hpd_X_ne hu2_v1.symm, hpd_X_ne hv1_v3, hpd_X_ne hv1_u3,
        hpd_X_ne hw_u3.symm, hpd_X_ne hu2_u3.symm, hpd_X_ne hv3_u3.symm,
        hpd_X_ne hw_v3.symm, hpd_X_ne hu2_v3.symm, hpd_X_ne hv3_u3,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    rw [hD3] at h1
    exact hb_eq_zero_of_s1 b21 hb21_v ((mul_eq_zero.mp h1.symm).resolve_right
      (mul_ne_zero (by rw [Ne, C_eq_zero]; exact c.hk'_ne) hx1x2_ne))
  rw [hb21_0, map_zero, zero_mul, zero_mul, zero_add] at hs1_eq
  -- Step 4: `rename s1Collapse4 b22 * Ms1 * Mrevs1 = 0` ⇒ `b22 = 0`!
  have hb22_0 : b22 = 0 := by
    have hM_ne : Ms1 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)) (X_ne_zero _)
    have hMr_ne : Mrevs1 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)) (X_ne_zero _)
    exact hb_eq_zero_of_s1 b22 hb22_v ((mul_eq_zero.mp ((mul_eq_zero.mp hs1_eq.symm).resolve_right hMr_ne)).resolve_right hM_ne)
  -- Contradiction with `c.hBstar_ne`!
  apply c.hBstar_ne
  rw [hBstar_4, hb11_0, hb12_0, hb21_0, hb22_0]; ring

/-- **Complete Elimination of Case 4B (`w₁₂ ∣ Bhat`):**
Under `TopB0Data Q`, `evalZeroVar w12Sub d.Bhat = 0`, and `y₁, y₂ ∤ A` (from `(4.0)`), `False`! -/
theorem false_of_case4B [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) (h4B : evalZeroVar w12Sub d.Bhat = 0)
    (hA_y1_ne : evalZeroVar (w3Sub 1) (topASub Q) ≠ 0)
    (hA_y2_ne : evalZeroVar (w3Sub 2) (topASub Q) ≠ 0) : False := by
  obtain ⟨c⟩ := exists_case4BData d h4B hA_y1_ne hA_y2_ne
  by_cases hconst : ∃ lam : K, c.p = C lam * c.q
  · obtain ⟨lam, hlam⟩ := hconst
    exact false_of_case4B_const (case4BConstData_of_const c hlam)
  · exact false_of_case4B_nonconst c hconst

end TopB0Part3b

end
end IntegrableSystems.BHCC.GlobalO1Branch2W2
