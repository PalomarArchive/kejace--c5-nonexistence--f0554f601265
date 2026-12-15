module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbStep1B4b

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Phase 3A (`Step23`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of **Steps 2 and 3** of the accepted paper proof
`docs/conjectures/o1-leaf-beta-branch-iib-2b2.md`:

1. **Section 1 — `BranchIIbHyp` Setup & Shared-`y` / Direct-Only Upper-Profile Helpers:**
   - `BranchIIbHyp P`, decompositions of `A₀, B₁, A₁` in `(w₂₃, y₁)`, and `Delta1 P`.
   - `directEvalWithY` and `pairWronskian_eq_zero_of_upper_eq_shared_y` (sweeping `b5V = L_m.b`
     via `wronskianSub P bSubB ≠ 0` to freeze a shared solved coordinate `Z_m` and kill direct
     coordinates absent from the partner face).
   - `pairWronskian_eq_zero_of_direct_upper_eq` (direct-only `Q(U_r) = Q(U_s)` variable kill).
2. **Section 2 — Step 2 (`BranchIIbHyp.Delta1_ne_zero`):**
   - Case 2.1 (`A₀,₁₀ = A₀,₀₁ = 0 → False`, using `AllZeroHyp.not_all_zero` + `(M2)`).
   - Case 2.2 (`A₀,₁₀ ≠ 0 ∧ Δ₁ = 0 → False`): rules out `B₁,₁₀ = 0`, factors `A₀,₁₀(U_r) · (M2)`,
     rules out `(E₂)`, `(E₃)`, and `(E₄)` directly, and closes `(R₂) ∧ (R₃) ∧ (R₄)` via `(K2)` + `(K0)`.
   - Case 2.3 (`A₀,₁₀ = 0 ∧ A₀,₀₁ ≠ 0 ∧ Δ₁ = 0 → False`): closes via `(K2)` + `(K0)`.
3. **Section 3 — Step 3 (`BranchIIbHyp.monomial_cases`):**
   - Universal 3-variable cleared `(M1')` identity `clearedM1'_xyz_eq_zero` in `(e₀₂, e₁₂, w₀)`.
   - Eliminates Case 3a (`A₀,₁₀ = 0`), Case 3b (`B₁,₁₀ = 0`), and Cases 3c–3e (`A₀,₁₀, B₁,₁₀ ≠ 0`),
     leaving ONLY the two monomial cases `mA` (`B₁,₁₀ = A₀,₀₁ = 0`) and `mB` (`B₁,₀₁ = A₀,₁₀ = 0`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section BranchIIbStep23

variable {K : Type*} [Field K]

/-! ## 1. `BranchIIbHyp` Setup & Shared-`y` / Direct-Only Upper-Profile Helpers -/

/-- Two `eval₂` evaluations of `p` agree whenever the ring homs agree and the variable maps
agree on `p.vars`. -/
theorem eval₂_congr_vars {σ : Type*} [DecidableEq σ] {R S : Type*} [CommSemiring R] [CommSemiring S]
    {p : MvPolynomial σ R} {f₁ f₂ : R →+* S} {g₁ g₂ : σ → S}
    (hf : f₁ = f₂) (hg : ∀ w ∈ p.vars, g₁ w = g₂ w) : eval₂ f₁ g₁ p = eval₂ f₂ g₂ p := by
  classical
  subst hf
  rw [p.as_sum, eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]
  congr 1
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  dsimp only
  rw [hg w ((mem_vars_iff_mem_support w).mpr ⟨d, hd, hw⟩)]

/-- Two `aeval` evaluations of `p` agree whenever the variable maps agree on `p.vars`. -/
theorem aeval_congr_vars {σ : Type*} [DecidableEq σ] {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {p : MvPolynomial σ R} {g₁ g₂ : σ → S}
    (hg : ∀ w ∈ p.vars, g₁ w = g₂ w) : aeval g₁ p = aeval g₂ p := by
  rw [aeval_def, aeval_def]
  exact eval₂_congr_vars rfl hg

/-- Bundled hypotheses of `GapLeafBetaClassAconstBranchIIbNarrow` used in Steps 2–4. -/
structure BranchIIbHyp (P : MvPolynomial (Vertex 4) K) : Prop where
  cand : AllDegCandidate P
  hAs1 : rename s1Collapse4 (topASub P) ≠ 0
  hBs1 : rename s1Collapse4 (topBSub P) = 0
  hA0ne : evalZeroVar (w3Sub 0) (topASub P) ≠ 0
  hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0
  hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0
  hB100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))) = 0
  hA100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) = 0

abbrev A010 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K :=
  evalZeroVar (w3Sub 1) (pderiv w23SubB (AllZeroHyp.A0 P))
abbrev A001 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K :=
  evalZeroVar w23SubB (pderiv (w3Sub 1) (AllZeroHyp.A0 P))
abbrev B110 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K :=
  evalZeroVar (w3Sub 1) (pderiv w23SubB (AllZeroHyp.B1 P))
abbrev B101 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K :=
  evalZeroVar w23SubB (pderiv (w3Sub 1) (AllZeroHyp.B1 P))

abbrev Delta1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K :=
  B110 P * A001 P - B101 P * A010 P

/-- The all-false 5-cube initial vertex `b₅ = (0,0,0,0,0) = L_m.b` for every `m : Fin 5`. -/
abbrev b5V : InitialVertex 4 := ⟨fun _ ↦ false, by decide⟩

/-- Pure-polynomial evaluation of a `{y_{j'} : j' ≠ j}`-free polynomial `Q` on `U_k` with
`w3Sub j` replaced by the constant `z : K`. -/
def directEvalWithY (k : Fin 5) (j : Fin 4) (z : K) (Q : MvPolynomial NonTop4 K) :
    MvPolynomial (InitialVertex 4) K :=
  eval₂ C (fun u : NonTop4 ↦
    if hw : Cube.weight (Fin.insertNth k true u.1) < 4 then X ⟨Fin.insertNth k true u.1, hw⟩
    else if u = w3Sub j then C z else 0) Q

theorem eval_directEvalWithY {P : MvPolynomial (Vertex 4) K} {k : Fin 5} {j : Fin 4}
    {Q : MvPolynomial NonTop4 K}
    (hQ : ∀ j' : Fin 4, j' ≠ j → w3Sub j' ∉ Q.vars)
    (a : InitialData 4 K) (z : K) :
    eval a (directEvalWithY k j z Q) = eval (update (upperProf P a k) (w3Sub j) z) Q := by
  unfold directEvalWithY
  rw [eval_eval₂]; change eval₂ _ _ _ = eval₂ (RingHom.id K) _ _
  refine eval₂_congr_vars (by ext; simp) fun u hu ↦ ?_
  by_cases hw : Cube.weight (Fin.insertNth k true u.1) < 4
  · have hu_ne : u ≠ w3Sub j := fun h' ↦ by
      subst h'; fin_cases k <;> fin_cases j <;> exact absurd hw (by decide)
    simp [hw, hu_ne, upperProf_of_lt P a k u hw]
  · simp only [hw, ↓reduceDIte]
    have hu_w3 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 := by
      have hv : ∀ (r : Fin 5) (b0 b1 b2 b3 : Bool),
          let v : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
          v ≠ top4V → ¬Cube.weight (Fin.insertNth r true v) < 4 →
          v = (w3Sub 0).1 ∨ v = (w3Sub 1).1 ∨ v = (w3Sub 2).1 ∨ v = (w3Sub 3).1 := by
        intro r b0 b1 b2 b3; fin_cases r <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
      have hu_eq : u.1 = fun i ↦ if i = 0 then u.1 0 else if i = 1 then u.1 1 else if i = 2 then u.1 2 else u.1 3 := by
        ext i; fin_cases i <;> rfl
      rcases hv k (u.1 0) (u.1 1) (u.1 2) (u.1 3) (hu_eq ▸ u.2) (hu_eq ▸ hw) with h | h | h | h
      · exact Or.inl (Subtype.ext (hu_eq.trans h))
      · exact Or.inr (Or.inl (Subtype.ext (hu_eq.trans h)))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext (hu_eq.trans h))))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext (hu_eq.trans h))))
    have huj : u = w3Sub j := by
      rcases hu_w3 with rfl | rfl | rfl | rfl
      · by_cases h : (0 : Fin 4) = j
        · subst h; rfl
        · exact absurd hu (hQ 0 h)
      · by_cases h : (1 : Fin 4) = j
        · subst h; rfl
        · exact absurd hu (hQ 1 h)
      · by_cases h : (2 : Fin 4) = j
        · subst h; rfl
        · exact absurd hu (hQ 2 h)
      · by_cases h : (3 : Fin 4) = j
        · subst h; rfl
        · exact absurd hu (hQ 3 h)
    subst huj; simp

/-- Pure-polynomial direct evaluation of a `{y₀, y₁, y₂, y₃}`-free polynomial `Q` on `U_k`. -/
def directEvalNoY (k : Fin 5) (Q : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  directEvalWithY k 0 0 Q

theorem eval_directEvalNoY {P : MvPolynomial (Vertex 4) K} {k : Fin 5}
    {Q : MvPolynomial NonTop4 K} (hQ : ∀ j : Fin 4, w3Sub j ∉ Q.vars) (a : InitialData 4 K) :
    eval a (directEvalNoY k Q) = eval (upperProf P a k) Q := by
  unfold directEvalNoY
  rw [eval_directEvalWithY (P := P) (fun j' _ ↦ hQ j') a 0]
  exact eval_update_of_notMem (hQ 0) _ _

theorem eval_directEvalWithY_update_of_bit_false {k : Fin 5} {j : Fin 4} {w : InitialVertex 4}
    (hwk : w.1 k = false) (Q : MvPolynomial NonTop4 K) (a : InitialData 4 K) (z t : K) :
    eval (update a w t) (directEvalWithY k j z Q) = eval a (directEvalWithY k j z Q) := by
  unfold directEvalWithY
  rw [eval_eval₂, eval_eval₂]
  refine eval₂_congr_vars (by ext; simp) fun u _ ↦ ?_
  by_cases hw : Cube.weight (Fin.insertNth k true u.1) < 4
  · simp only [hw, ↓reduceDIte, eval_X]
    exact update_of_ne (upper_dir_ne_of_bit_false hwk u hw) t a
  · simp only [hw, ↓reduceDIte]; split_ifs <;> simp

theorem directEvalWithY_ne_zero [Infinite K] {k : Fin 5} {j : Fin 4}
    {Q : MvPolynomial NonTop4 K} (hQd : ∀ v, Q.degreeOf v ≤ 1)
    (hQ : ∀ j' : Fin 4, j' ≠ j → w3Sub j' ∉ Q.vars)
    {z : K} (hQz : evalZeroVar (w3Sub j) Q + C z * pderiv (w3Sub j) Q ≠ 0) :
    directEvalWithY k j z Q ≠ 0 := by
  intro h0; apply hQz
  refine funext_zero_of_eval_zero fun x ↦ ?_
  let a : InitialData 4 K := fun w ↦
    if hw : w.1 k = true then
      x ⟨fun i ↦ w.1 (k.succAbove i), by
        have hlt : Cube.weight (fun i : Fin 4 ↦ w.1 (k.succAbove i)) < 4 := by
          have hw4 := w.2
          have hwt : Cube.weight w.1 = Cube.weight (fun i : Fin 4 ↦ w.1 (k.succAbove i)) + 1 := by
            have heq : w.1 = Fin.insertNth (α := fun _ ↦ Bool) k true (fun i ↦ w.1 (k.succAbove i)) := by
              ext m
              by_cases hm : m = k
              · subst hm; simp [hw]
              · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hm
                simp [Fin.insertNth_apply_succAbove]
            conv_lhs => rw [heq]
            have hstep : ∀ (r : Fin 5) (b0 b1 b2 b3 : Bool),
                let v : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
                Cube.weight (Fin.insertNth r true v) = Cube.weight v + 1 := by
              intro r b0 b1 b2 b3; fin_cases r <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
            set v : Vertex 4 := fun i ↦ w.1 (k.succAbove i)
            have hv_eq : v = fun i ↦ if i = 0 then v 0 else if i = 1 then v 1 else if i = 2 then v 2 else v 3 := by
              ext i; fin_cases i <;> rfl
            rw [hv_eq]; exact hstep k (v 0) (v 1) (v 2) (v 3)
          omega
        intro heq; rw [heq] at hlt; exact absurd hlt (by decide)⟩
    else 0
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_directEvalWithY (P := 0) hQ a z] at hev
  have hcongr : eval (update (upperProf (0 : MvPolynomial (Vertex 4) K) a k) (w3Sub j) z) Q =
      eval (update x (w3Sub j) z) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases huj : u = w3Sub j
    · subst huj; simp
    · rw [update_of_ne huj, update_of_ne huj]
      have hw : Cube.weight (Fin.insertNth k true u.1) < 4 :=
        weight_insertNth_lt_four_of_ne_w3 k u
          (fun h ↦ by subst h; exact hQ 0 (fun h0' ↦ huj (by rw [h0'])) hu)
          (fun h ↦ by subst h; exact hQ 1 (fun h1' ↦ huj (by rw [h1'])) hu)
          (fun h ↦ by subst h; exact hQ 2 (fun h2' ↦ huj (by rw [h2'])) hu)
          (fun h ↦ by subst h; exact hQ 3 (fun h3' ↦ huj (by rw [h3'])) hu)
      rw [upperProf_of_lt _ a k u hw]
      dsimp only [a]
      have hbit : (Fin.insertNth (α := fun _ ↦ Bool) k true u.1) k = true :=
        Fin.insertNth_apply_same (α := fun _ ↦ Bool) k true u.1
      simp only [hbit, ↓reduceDIte]
      congr 1; apply Subtype.ext; ext i; simp [Fin.insertNth_apply_succAbove]
  rw [hcongr] at hev
  have hdec := eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub j))
  have hev' := congrArg (MvPolynomial.eval (update x (w3Sub j) z)) hdec
  simp only [map_add, map_mul, eval_X, update_self,
    eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub j))),
    eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub j) Q)] at hev'
  rw [hev] at hev'
  simp only [map_add, map_mul, eval_C]
  linear_combination -hev'

set_option maxHeartbeats 2400000 in
/-- **Shared-`y` Direct-Variable Kill (`pairWronskian_eq_zero_of_upper_eq_shared_y`):**
Suppose multiaffine `F, G` (`G ≠ 0`) depend only on direct coords plus a SINGLE solved slot `w3Sub j`,
which equals `Z_m` on BOTH `U_r` and `U_s` (`r ≠ s`, `m ≠ r`, `m ≠ s`). If `F(U_r) G(U_s) = F(U_s) G(U_r)`
on an open locus, then for every direct coordinate `v` of `U_r` absent from `U_s` (`insertNth r true v` has
bit `s = false`), `pairWronskian F G v = 0`! -/
theorem pairWronskian_eq_zero_of_upper_eq_shared_y [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {r s m : Fin 5} (hrs : r ≠ s) (hmr : m ≠ r) (hms : m ≠ s)
    {j : Fin 4} (hup_r : upSlot r m = w3Sub j) (hup_s : upSlot s m = w3Sub j)
    {F G : MvPolynomial NonTop4 K} (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hGne : G ≠ 0)
    (hFy : ∀ j' : Fin 4, j' ≠ j → w3Sub j' ∉ F.vars)
    (hGy : ∀ j' : Fin 4, j' ≠ j → w3Sub j' ∉ G.vars)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) →
      eval (upperProf P a r) F * eval (upperProf P a s) G =
        eval (upperProf P a s) F * eval (upperProf P a r) G)
    {v : NonTop4} (hv_lt : Cube.weight (Fin.insertNth r true v.1) < 4)
    (hv_s : (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) s = false) :
    pairWronskian F G v = 0 := by
  have hMA := h.multiAffine
  have hA_ne : ∀ k : Fin 5, lowerA4 (polyFn P) k ≠ 0 := fun k ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero k (topASub_ne_zero_of_allDeg h)
  have hWb_ne : rename (lowerInitSub m) (wronskianSub P bSubB) ≠ 0 :=
    rename_lowerInitSub_ne_zero m (wronskianSub_ne_zero h.irreducible h.fullSupport hMA bSubB)
  have hb5_eq : b5V = lowerInitSub m bSubB := by fin_cases m <;> decide
  -- Step 1: Sweeping `b5V = L_m.b` turns `Z_m` into an arbitrary `z : K`!
  have hall_z (z : K) :
      directEvalWithY r j z F * directEvalWithY s j z G =
        directEvalWithY s j z F * directEvalWithY r j z G := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := Gopen * (∏ k : Fin 5, lowerA4 (polyFn P) k) * rename (lowerInitSub m) (wronskianSub P bSubB))
      (mul_ne_zero (mul_ne_zero hGopen (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k)) hWb_ne)
      fun a ha ↦ ?_)
    simp only [map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha
    obtain ⟨⟨haG, haAprod⟩, haW⟩ := ha
    have haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
      (Finset.prod_ne_zero_iff.mp haAprod) k (Finset.mem_univ k)
    -- Express `lowerZ P id (update a b5V t) m = (b0 + b1 * t) / (a0 + a1 * t)`
    let a0 := eval (a ∘ lowerInitSub m) (evalZeroVar bSubB (topASub P))
    let a1 := eval (a ∘ lowerInitSub m) (pderiv bSubB (topASub P))
    let b0 := -eval (a ∘ lowerInitSub m) (evalZeroVar bSubB (topBSub P))
    let b1 := -eval (a ∘ lowerInitSub m) (pderiv bSubB (topBSub P))
    have hdet : a0 * b1 - a1 * b0 ≠ 0 := by
      have hW0 : wronskianSub P bSubB = pderiv bSubB (topASub P) * evalZeroVar bSubB (topBSub P) -
          evalZeroVar bSubB (topASub P) * pderiv bSubB (topBSub P) := by
        rw [show wronskianSub P bSubB = pairWronskian (topASub P) (topBSub P) bSubB by unfold wronskianSub pairWronskian; ring]
        exact pairWronskian_eq_pderiv_evalZeroVar (degreeOf_topASub_le_one hMA bSubB) (degreeOf_topBSub_le_one hMA bSubB)
      intro h0; apply haW; rw [hW0]; simp only [map_sub, map_mul]
      dsimp only [a0, a1, b0, b1] at h0; linear_combination h0
    have hLmA (t : K) : eval (update a b5V t) (lowerA4 (polyFn P) m) = a0 + a1 * t := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq m b5V bSubB hb5_eq a t]
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA bSubB)]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA bSubB)),
        eval_update_of_notMem (notMem_vars_evalZeroVar bSubB (topASub P))]
      dsimp only [a0, a1]; ring
    have hLmB (t : K) : -eval (update a b5V t) (lowerB4 (polyFn P) m) = b0 + b1 * t := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, comp_update_lowerInitSub_eq m b5V bSubB hb5_eq a t]
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA bSubB)]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA bSubB)),
        eval_update_of_notMem (notMem_vars_evalZeroVar bSubB (topBSub P))]
      dsimp only [b0, b1]; ring
    have hFr (w : K) : eval a (directEvalWithY r j w F) =
        eval a (directEvalWithY r j 0 (evalZeroVar (w3Sub j) F)) +
          w * eval a (directEvalWithY r j 0 (pderiv (w3Sub j) F)) := by
      rw [eval_directEvalWithY (P := P) hFy a w,
        eval_directEvalWithY (P := P) (fun j' hj' ↦ notMem_vars_ez_of_notMem _ _ _ (hFy j' hj')) a 0,
        eval_directEvalWithY (P := P) (fun j' hj' ↦ notMem_vars_pd_of_notMem _ _ _ (hFy j' hj')) a 0]
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hF (w3Sub j))]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hF (w3Sub j))),
        eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub j) F)]; ring
    have hGr (w : K) : eval a (directEvalWithY r j w G) =
        eval a (directEvalWithY r j 0 (evalZeroVar (w3Sub j) G)) +
          w * eval a (directEvalWithY r j 0 (pderiv (w3Sub j) G)) := by
      rw [eval_directEvalWithY (P := P) hGy a w,
        eval_directEvalWithY (P := P) (fun j' hj' ↦ notMem_vars_ez_of_notMem _ _ _ (hGy j' hj')) a 0,
        eval_directEvalWithY (P := P) (fun j' hj' ↦ notMem_vars_pd_of_notMem _ _ _ (hGy j' hj')) a 0]
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hG (w3Sub j))]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hG (w3Sub j))),
        eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub j) G)]; ring
    have hFs (w : K) : eval a (directEvalWithY s j w F) =
        eval a (directEvalWithY s j 0 (evalZeroVar (w3Sub j) F)) +
          w * eval a (directEvalWithY s j 0 (pderiv (w3Sub j) F)) := by
      rw [eval_directEvalWithY (P := P) hFy a w,
        eval_directEvalWithY (P := P) (fun j' hj' ↦ notMem_vars_ez_of_notMem _ _ _ (hFy j' hj')) a 0,
        eval_directEvalWithY (P := P) (fun j' hj' ↦ notMem_vars_pd_of_notMem _ _ _ (hFy j' hj')) a 0]
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hF (w3Sub j))]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hF (w3Sub j))),
        eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub j) F)]; ring
    have hGs (w : K) : eval a (directEvalWithY s j w G) =
        eval a (directEvalWithY s j 0 (evalZeroVar (w3Sub j) G)) +
          w * eval a (directEvalWithY s j 0 (pderiv (w3Sub j) G)) := by
      rw [eval_directEvalWithY (P := P) hGy a w,
        eval_directEvalWithY (P := P) (fun j' hj' ↦ notMem_vars_ez_of_notMem _ _ _ (hGy j' hj')) a 0,
        eval_directEvalWithY (P := P) (fun j' hj' ↦ notMem_vars_pd_of_notMem _ _ _ (hGy j' hj')) a 0]
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hG (w3Sub j))]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hG (w3Sub j))),
        eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub j) G)]; ring
    set fr0 := eval a (directEvalWithY r j 0 (evalZeroVar (w3Sub j) F))
    set fr1 := eval a (directEvalWithY r j 0 (pderiv (w3Sub j) F))
    set gr0 := eval a (directEvalWithY r j 0 (evalZeroVar (w3Sub j) G))
    set gr1 := eval a (directEvalWithY r j 0 (pderiv (w3Sub j) G))
    set fs0 := eval a (directEvalWithY s j 0 (evalZeroVar (w3Sub j) F))
    set fs1 := eval a (directEvalWithY s j 0 (pderiv (w3Sub j) F))
    set gs0 := eval a (directEvalWithY s j 0 (evalZeroVar (w3Sub j) G))
    set gs1 := eval a (directEvalWithY s j 0 (pderiv (w3Sub j) G))
    let ap : Polynomial K := Polynomial.C a0 + Polynomial.C a1 * Polynomial.X
    let bp : Polynomial K := Polynomial.C b0 + Polynomial.C b1 * Polynomial.X
    let Pt : Polynomial K :=
      (Polynomial.C fr0 * ap + Polynomial.C fr1 * bp) * (Polynomial.C gs0 * ap + Polynomial.C gs1 * bp) -
      (Polynomial.C fs0 * ap + Polynomial.C fs1 * bp) * (Polynomial.C gr0 * ap + Polynomial.C gr1 * bp)
    let qBad : Polynomial K :=
      MvPolynomial.aeval (fun w ↦ if w = b5V then Polynomial.X else Polynomial.C (a w))
        (Gopen * ∏ k : Fin 5, lowerA4 (polyFn P) k)
    have hqBad_ne : qBad ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun p : Polynomial K ↦ p.eval (a b5V)) h0
      rw [Polynomial.eval_zero, eval_aeval_update a b5V (a b5V) _, Function.update_eq_self,
        map_mul, map_prod] at hev
      exact mul_ne_zero haG haAprod hev
    have hPt0 : Pt = 0 := poly_eq_zero_of_eval_zero_outside Pt qBad hqBad_ne fun t ht ↦ by
      rw [eval_aeval_update a b5V t _] at ht
      simp only [map_mul, map_prod, mul_ne_zero_iff] at ht
      have htA : ∀ k : Fin 5, eval (update a b5V t) (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
        (Finset.prod_ne_zero_iff.mp ht.2) k (Finset.mem_univ k)
      have h0 := heq (update a b5V t) ht.1 htA
      set zt := lowerZ P id (update a b5V t) m
      have hzt_eq : (a0 + a1 * t) * zt = b0 + b1 * t := by
        have hAm : a0 + a1 * t ≠ 0 := by rw [← hLmA t]; exact htA m
        have hZdef : zt = (b0 + b1 * t) / (a0 + a1 * t) := by
          dsimp only [zt]; unfold lowerZ; simp only [Function.comp_id]
          rw [← hLmA t, ← hLmB t]
        rw [hZdef, mul_div_cancel₀ _ hAm]
      have hUr_ev (Q : MvPolynomial NonTop4 K) (hQy : ∀ j' : Fin 4, j' ≠ j → w3Sub j' ∉ Q.vars) :
          eval (upperProf P (update a b5V t) r) Q = eval a (directEvalWithY r j zt Q) := by
        rw [← eval_directEvalWithY_update_of_bit_false (by rfl : b5V.1 r = false) Q a zt t,
          eval_directEvalWithY (P := P) hQy (update a b5V t) zt]
        have hslot : upperProf P (update a b5V t) r (w3Sub j) = zt := by
          rw [← hup_r, upperProf_upSlot P _ hmr]
        rw [show update (upperProf P (update a b5V t) r) (w3Sub j) zt = upperProf P (update a b5V t) r from by
          rw [← hslot, Function.update_eq_self]]
      have hUs_ev (Q : MvPolynomial NonTop4 K) (hQy : ∀ j' : Fin 4, j' ≠ j → w3Sub j' ∉ Q.vars) :
          eval (upperProf P (update a b5V t) s) Q = eval a (directEvalWithY s j zt Q) := by
        rw [← eval_directEvalWithY_update_of_bit_false (by rfl : b5V.1 s = false) Q a zt t,
          eval_directEvalWithY (P := P) hQy (update a b5V t) zt]
        have hslot : upperProf P (update a b5V t) s (w3Sub j) = zt := by
          rw [← hup_s, upperProf_upSlot P _ hms]
        rw [show update (upperProf P (update a b5V t) s) (w3Sub j) zt = upperProf P (update a b5V t) s from by
          rw [← hslot, Function.update_eq_self]]
      rw [hUr_ev F hFy, hUr_ev G hGy, hUs_ev F hFy, hUs_ev G hGy, hFr, hGr, hFs, hGs] at h0
      simp only [Pt, ap, bp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (a0 + a1 * t) ^ 2 * h0 -
        ((fr0 * (a0 + a1 * t) + fr1 * (b0 + b1 * t)) * gs1 +
         (gs0 + zt * gs1) * (a0 + a1 * t) * fr1 -
         (fs0 * (a0 + a1 * t) + fs1 * (b0 + b1 * t)) * gr1 -
         (gr0 + zt * gr1) * (a0 + a1 * t) * fs1) * hzt_eq
    -- Deduce `Pz = 0` for all `z : K` via the Möbius substitution `t = (b0 - a0 * w) / (a1 * w - b1)`!
    let Pz : Polynomial K :=
      (Polynomial.C fr0 + Polynomial.C fr1 * Polynomial.X) * (Polynomial.C gs0 + Polynomial.C gs1 * Polynomial.X) -
      (Polynomial.C fs0 + Polynomial.C fs1 * Polynomial.X) * (Polynomial.C gr0 + Polynomial.C gr1 * Polynomial.X)
    let qDen : Polynomial K := Polynomial.C (-b1) + Polynomial.C a1 * Polynomial.X
    have hqDen_ne : qDen ≠ 0 := fun h0 ↦ by
      have h00 := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
      have h01 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
      simp only [qDen, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_zero, Polynomial.coeff_X_one, mul_zero, add_zero, zero_add, mul_one,
        Polynomial.coeff_zero, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h00 h01
      have hb1 : b1 = 0 := neg_eq_zero.mp h00
      rw [hb1, h01] at hdet; simp at hdet
    have hPz0 : Pz = 0 := poly_eq_zero_of_eval_zero_outside Pz qDen hqDen_ne fun w hw ↦ by
      simp only [qDen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hw
      have hden : a1 * w - b1 ≠ 0 := by intro h0; apply hw; linear_combination h0
      let t := (b0 - a0 * w) / (a1 * w - b1)
      have hat : a0 + a1 * t = (a1 * b0 - a0 * b1) / (a1 * w - b1) := by
        dsimp only [t]; rw [mul_div_assoc', eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]; ring
      have hbt : b0 + b1 * t = w * (a0 + a1 * t) := by
        rw [hat]; dsimp only [t]; rw [mul_div_assoc', mul_div_assoc', eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]; ring
      have hat_ne : a0 + a1 * t ≠ 0 := by
        rw [hat]; exact div_ne_zero (fun h0 ↦ hdet (by linear_combination -h0)) hden
      have hev := congrArg (fun p : Polynomial K ↦ p.eval t) hPt0
      simp only [Pt, ap, bp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, hbt] at hev
      have hfac : (a0 + a1 * t) ^ 2 * Pz.eval w = 0 := by
        simp only [Pz, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination hev
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hat_ne)
    have hPz_z := congrArg (fun p : Polynomial K ↦ p.eval z) hPz0
    simp only [Pz, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hPz_z
    simp only [map_sub, map_mul, hFr, hGr, hFs, hGs]
    linear_combination hPz_z
  -- Step 2: For cofinite `z : K`, `directEvalWithY s j z G ≠ 0`, and varying `e = U_r.v` (absent from `U_s`)
  -- kills `directEvalWithY r j z (pairWronskian F G v) = 0`!
  let ev : InitialVertex 4 := ⟨Fin.insertNth r true v.1, hv_lt⟩
  have hWz (z : K) (hGz : evalZeroVar (w3Sub j) G + C z * pderiv (w3Sub j) G ≠ 0) :
      ∀ x : NonTop4 → K, eval (update x (w3Sub j) z) (pairWronskian F G v) = 0 := by
    intro x
    -- Build `a` matching `x` on direct coords of `U_r`: wait — we only need `eval (update (U_r a) (w3Sub j) z) W = 0`
    -- for all `a` with `directEvalWithY s j z G (a) ≠ 0`, hence for ALL `a`!
    have hW_all_a : directEvalWithY r j z (pairWronskian F G v) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := directEvalWithY s j z G) (directEvalWithY_ne_zero hG hGy hGz) fun a haG ↦ ?_
      have hWy : ∀ j' : Fin 4, j' ≠ j → w3Sub j' ∉ (pairWronskian F G v).vars := fun j' hj' ↦
        notMem_vars_sub_of_notMem
          (notMem_vars_mul_of_notMem (notMem_vars_pd_of_notMem _ _ _ (hFy j' hj')) (hGy j' hj'))
          (notMem_vars_mul_of_notMem (hFy j' hj') (notMem_vars_pd_of_notMem _ _ _ (hGy j' hj')))
      rw [eval_directEvalWithY (P := P) hWy a z]
      obtain ⟨t₁, t₂, hne⟩ : ∃ t₁ t₂ : K, t₁ ≠ t₂ := ⟨0, 1, zero_ne_one⟩
      have hev_t (t : K) :
          eval (update (update (upperProf P a r) (w3Sub j) z) v t) F * eval a (directEvalWithY s j z G) =
          eval a (directEvalWithY s j z F) * eval (update (update (upperProf P a r) (w3Sub j) z) v t) G := by
        have h0 := congrArg (MvPolynomial.eval (update a ev t)) (hall_z z)
        simp only [map_mul, eval_directEvalWithY_update_of_bit_false (show ev.1 s = false from hv_s) F a z t,
          eval_directEvalWithY_update_of_bit_false (show ev.1 s = false from hv_s) G a z t,
          eval_directEvalWithY (P := P) hFy (update a ev t) z,
          eval_directEvalWithY (P := P) hGy (update a ev t) z] at h0
        have hprof (Q : MvPolynomial NonTop4 K) (hQy : ∀ j' : Fin 4, j' ≠ j → w3Sub j' ∉ Q.vars) :
            eval (update (upperProf P (update a ev t) r) (w3Sub j) z) Q =
            eval (update (update (upperProf P a r) (w3Sub j) z) v t) Q := by
          refine eval_congr_vars fun u hu ↦ ?_
          by_cases huj : u = w3Sub j
          · subst huj
            have hvj : v ≠ w3Sub j := fun h' ↦ by
              subst h'; fin_cases r <;> fin_cases j <;> exact absurd hv_lt (by decide)
            rw [update_self, update_of_ne hvj.symm, update_self]
          · rw [update_of_ne huj]
            have hu_lt : Cube.weight (Fin.insertNth r true u.1) < 4 :=
              weight_insertNth_lt_four_of_ne_w3 r u
                (fun h ↦ by subst h; exact hQy 0 (fun h0' ↦ huj (by rw [h0'])) hu)
                (fun h ↦ by subst h; exact hQy 1 (fun h1' ↦ huj (by rw [h1'])) hu)
                (fun h ↦ by subst h; exact hQy 2 (fun h2' ↦ huj (by rw [h2'])) hu)
                (fun h ↦ by subst h; exact hQy 3 (fun h3' ↦ huj (by rw [h3'])) hu)
            by_cases huv : u = v
            · subst huv; rw [update_self, upperProf_of_lt P _ r u hu_lt]; exact update_self _ _ _
            · rw [update_of_ne huv, update_of_ne huj, upperProf_of_lt P _ r u hu_lt, upperProf_of_lt P _ r u hu_lt]
              have hne' : (⟨Fin.insertNth r true u.1, hu_lt⟩ : InitialVertex 4) ≠ ev := fun heq ↦
                huv (Subtype.ext (insertNth_bool_injective r true (congrArg Subtype.val heq)))
              exact update_of_ne hne' t a
        rwa [hprof F hFy, hprof G hGy] at h0
      have h1 := hev_t t₁; have h2 := hev_t t₂
      have hcross :
          eval (update (update (upperProf P a r) (w3Sub j) z) v t₁) F *
            eval (update (update (upperProf P a r) (w3Sub j) z) v t₂) G =
          eval (update (update (upperProf P a r) (w3Sub j) z) v t₂) F *
            eval (update (update (upperProf P a r) (w3Sub j) z) v t₁) G := by
        have hfac : eval a (directEvalWithY s j z G) *
            (eval (update (update (upperProf P a r) (w3Sub j) z) v t₁) F *
              eval (update (update (upperProf P a r) (w3Sub j) z) v t₂) G -
             eval (update (update (upperProf P a r) (w3Sub j) z) v t₂) F *
              eval (update (update (upperProf P a r) (w3Sub j) z) v t₁) G) = 0 := by
          linear_combination
            eval (update (update (upperProf P a r) (w3Sub j) z) v t₂) G * h1 -
            eval (update (update (upperProf P a r) (w3Sub j) z) v t₁) G * h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haG)
      exact eval_pairWronskian_eq_zero_of_two_points (hF v) (hG v)
        (update (upperProf P a r) (w3Sub j) z) hne hcross
    -- Evaluate `hW_all_a` at `a` matching `x` on direct coordinates of `U_r`:
    let a : InitialData 4 K := fun w ↦
      if hw : w.1 r = true then
        x ⟨fun i ↦ w.1 (r.succAbove i), by
          have hlt : Cube.weight (fun i : Fin 4 ↦ w.1 (r.succAbove i)) < 4 := by
            have hw4 := w.2
            have hwt : Cube.weight w.1 = Cube.weight (fun i : Fin 4 ↦ w.1 (r.succAbove i)) + 1 := by
              have heq : w.1 = Fin.insertNth (α := fun _ ↦ Bool) r true (fun i ↦ w.1 (r.succAbove i)) := by
                ext idx
                by_cases hidx : idx = r
                · subst hidx; simp [hw]
                · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hidx
                  simp [Fin.insertNth_apply_succAbove]
              conv_lhs => rw [heq]
              have hstep : ∀ (k : Fin 5) (b0 b1 b2 b3 : Bool),
                  let v' : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
                  Cube.weight (Fin.insertNth k true v') = Cube.weight v' + 1 := by
                intro k b0 b1 b2 b3; fin_cases k <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
              set v' : Vertex 4 := fun i ↦ w.1 (r.succAbove i)
              have hv_eq : v' = fun i ↦ if i = 0 then v' 0 else if i = 1 then v' 1 else if i = 2 then v' 2 else v' 3 := by
                ext i; fin_cases i <;> rfl
              rw [hv_eq]; exact hstep r (v' 0) (v' 1) (v' 2) (v' 3)
            omega
          intro heq; rw [heq] at hlt; exact absurd hlt (by decide)⟩
      else 0
    have hWy : ∀ j' : Fin 4, j' ≠ j → w3Sub j' ∉ (pairWronskian F G v).vars := fun j' hj' ↦
      notMem_vars_sub_of_notMem
        (notMem_vars_mul_of_notMem (notMem_vars_pd_of_notMem _ _ _ (hFy j' hj')) (hGy j' hj'))
        (notMem_vars_mul_of_notMem (hFy j' hj') (notMem_vars_pd_of_notMem _ _ _ (hGy j' hj')))
    have hev := congrArg (MvPolynomial.eval a) hW_all_a
    rw [map_zero, eval_directEvalWithY (P := P) hWy a z] at hev
    rw [← hev]; refine eval_congr_vars fun u hu ↦ ?_
    by_cases huj : u = w3Sub j
    · subst huj; simp
    · rw [update_of_ne huj, update_of_ne huj]
      have hu_lt : Cube.weight (Fin.insertNth r true u.1) < 4 :=
        weight_insertNth_lt_four_of_ne_w3 r u
          (fun h ↦ by subst h; exact hWy 0 (fun h0' ↦ huj (by rw [h0'])) hu)
          (fun h ↦ by subst h; exact hWy 1 (fun h1' ↦ huj (by rw [h1'])) hu)
          (fun h ↦ by subst h; exact hWy 2 (fun h2' ↦ huj (by rw [h2'])) hu)
          (fun h ↦ by subst h; exact hWy 3 (fun h3' ↦ huj (by rw [h3'])) hu)
      rw [upperProf_of_lt P a r u hu_lt]
      dsimp only [a]
      have hbit : (Fin.insertNth (α := fun _ ↦ Bool) r true u.1) r = true :=
        Fin.insertNth_apply_same (α := fun _ ↦ Bool) r true u.1
      simp only [hbit, ↓reduceDIte]
      congr 1; apply Subtype.ext; ext i; simp [Fin.insertNth_apply_succAbove]
  -- Step 3: `G ≠ 0` gives a cofinite set of `z` with `evalZeroVar (w3Sub j) G + C z * pderiv (w3Sub j) G ≠ 0` →
  -- `pairWronskian F G v = 0` on all of `NonTop4 → K`!
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G) hGne fun x hxG ↦ ?_
  have hGz : evalZeroVar (w3Sub j) G + C (x (w3Sub j)) * pderiv (w3Sub j) G ≠ 0 := fun h0 ↦ by
    apply hxG
    have hev := congrArg (MvPolynomial.eval x) h0
    rw [map_zero, map_add, map_mul, eval_C] at hev
    have hdec := congrArg (MvPolynomial.eval x) (eq_X_mul_pderiv_add_evalZeroVar (hG (w3Sub j)))
    simp only [map_add, map_mul, eval_X] at hdec
    linear_combination hdec + hev
  simpa [Function.update_eq_self] using hWz (x (w3Sub j)) hGz x

/-- **Direct-Only Upper-Profile Variable Kill (`pairWronskian_eq_zero_of_direct_upper_eq`):**
If multiaffine `F, G` (`G ≠ 0`) are dead in ALL four `y`-variables (`w3Sub 0..3`), satisfy
`F(U_r) G(U_s) = F(U_s) G(U_r)` on an open locus, and `v` is a direct coordinate of `U_r`
absent from `U_s`, then `pairWronskian F G v = 0`! -/
theorem pairWronskian_eq_zero_of_direct_upper_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {r s : Fin 5} (hrs : r ≠ s)
    {F G : MvPolynomial NonTop4 K} (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hGne : G ≠ 0)
    (hFy : ∀ j : Fin 4, w3Sub j ∉ F.vars) (hGy : ∀ j : Fin 4, w3Sub j ∉ G.vars)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) →
      eval (upperProf P a r) F * eval (upperProf P a s) G =
        eval (upperProf P a s) F * eval (upperProf P a r) G)
    {v : NonTop4} (hv_lt : Cube.weight (Fin.insertNth r true v.1) < 4)
    (hv_s : (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) s = false) :
    pairWronskian F G v = 0 := by
  let ev : InitialVertex 4 := ⟨Fin.insertNth r true v.1, hv_lt⟩
  refine pairWronskian_eq_zero_of_solo_direct_upper h r ev v hv_lt rfl (hF v) (hG v)
    (fun m _ hmem ↦ by
      exfalso; rcases upSlot_mem_w3Sub r m with h0 | h1 | h2 | h3
      · rw [h0] at hmem; exact hFy 0 hmem
      · rw [h1] at hmem; exact hFy 1 hmem
      · rw [h2] at hmem; exact hFy 2 hmem
      · rw [h3] at hmem; exact hFy 3 hmem)
    (fun m _ hmem ↦ by
      exfalso; rcases upSlot_mem_w3Sub r m with h0 | h1 | h2 | h3
      · rw [h0] at hmem; exact hGy 0 hmem
      · rw [h1] at hmem; exact hGy 1 hmem
      · rw [h2] at hmem; exact hGy 2 hmem
      · rw [h3] at hmem; exact hGy 3 hmem)
    (Gopen * clearedUpperEval P s G) (mul_ne_zero hGopen (clearedUpperEval_ne_zero h s hG hGne))
    (fun a ↦ eval (upperProf P a s) G) (fun a ↦ eval (upperProf P a s) F)
    (fun a haG haA ↦ by
      rw [map_mul] at haG; have hcl := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval s hG a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
    (fun a t ↦ eval_upperProf_update_indep h.multiAffine s ev G
      (fun u _ hw heq' ↦ upper_dir_ne_of_bit_false hv_s u hw heq')
      (fun m _ hmem ↦ by
        exfalso; rcases upSlot_mem_w3Sub s m with h0 | h1 | h2 | h3
        · rw [h0] at hmem; exact hGy 0 hmem
        · rw [h1] at hmem; exact hGy 1 hmem
        · rw [h2] at hmem; exact hGy 2 hmem
        · rw [h3] at hmem; exact hGy 3 hmem) a t)
    (fun a t ↦ eval_upperProf_update_indep h.multiAffine s ev F
      (fun u _ hw heq' ↦ upper_dir_ne_of_bit_false hv_s u hw heq')
      (fun m _ hmem ↦ by
        exfalso; rcases upSlot_mem_w3Sub s m with h0 | h1 | h2 | h3
        · rw [h0] at hmem; exact hFy 0 hmem
        · rw [h1] at hmem; exact hFy 1 hmem
        · rw [h2] at hmem; exact hFy 2 hmem
        · rw [h3] at hmem; exact hFy 3 hmem) a t)
    (fun a haG haA ↦ by
      rw [map_mul] at haG; linear_combination heq a (left_ne_zero_of_mul haG) haA)

namespace BranchIIbHyp

theorem A0_deg {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    ∀ v, (AllZeroHyp.A0 P).degreeOf v ≤ 1 :=
  deg_le_one_ez (degreeOf_topASub_le_one hb.cand.multiAffine) (w3Sub 0)

theorem A1_deg {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    ∀ v, (AllZeroHyp.A1 P).degreeOf v ≤ 1 :=
  deg_le_one_pd (degreeOf_topASub_le_one hb.cand.multiAffine) (w3Sub 0)

theorem B1_deg {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    ∀ v, (AllZeroHyp.B1 P).degreeOf v ≤ 1 :=
  deg_le_one_pd (degreeOf_topBSub_le_one hb.cand.multiAffine) (w3Sub 0)

theorem B1_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    AllZeroHyp.B1 P ≠ 0 := fun h0 ↦ topBSub_ne_zero_of_allDeg hb.cand (by
  have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hb.cand.multiAffine (w3Sub 0))
  rw [hb.hB0, show pderiv (w3Sub 0) (topBSub P) = AllZeroHyp.B1 P from rfl, h0] at hdec
  simpa using hdec)

theorem A_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    topASub P = AllZeroHyp.A0 P + X (w3Sub 0) * AllZeroHyp.A1 P := by
  have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hb.cand.multiAffine (w3Sub 0))
  linear_combination hdec

theorem B_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    topBSub P = X (w3Sub 0) * AllZeroHyp.B1 P := by
  have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hb.cand.multiAffine (w3Sub 0))
  rw [hb.hB0, add_zero] at hdec; exact hdec

theorem A0_decomp [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    AllZeroHyp.A0 P = X w23SubB * A010 P + X (w3Sub 1) * A001 P + X w23SubB * X (w3Sub 1) * AllZeroHyp.A011 P := by
  have h := decomp_w23_y1 (AllZeroHyp.A0 P) hb.A0_deg
  rw [hb.hA000, zero_add] at h; exact h

theorem B1_decomp [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    AllZeroHyp.B1 P = X w23SubB * B110 P + X (w3Sub 1) * B101 P + X w23SubB * X (w3Sub 1) * AllZeroHyp.B111 P := by
  have h := decomp_w23_y1 (AllZeroHyp.B1 P) hb.B1_deg
  rw [hb.hB100, zero_add] at h; exact h

theorem A1_decomp [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    AllZeroHyp.A1 P = X w23SubB * AllZeroHyp.A110 P + X (w3Sub 1) * AllZeroHyp.A101 P +
      X w23SubB * X (w3Sub 1) * AllZeroHyp.A111 P := by
  have h := decomp_w23_y1 (AllZeroHyp.A1 P) hb.A1_deg
  rw [hb.hA100, zero_add] at h; exact h

theorem A010_deg {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) : ∀ v, (A010 P).degreeOf v ≤ 1 :=
  deg_le_one_ez (deg_le_one_pd hb.A0_deg _) _
theorem A001_deg {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) : ∀ v, (A001 P).degreeOf v ≤ 1 :=
  deg_le_one_ez (deg_le_one_pd hb.A0_deg _) _
theorem B110_deg {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) : ∀ v, (B110 P).degreeOf v ≤ 1 :=
  deg_le_one_ez (deg_le_one_pd hb.B1_deg _) _
theorem B101_deg {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) : ∀ v, (B101 P).degreeOf v ≤ 1 :=
  deg_le_one_ez (deg_le_one_pd hb.B1_deg _) _
theorem A011_deg {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) : ∀ v, (AllZeroHyp.A011 P).degreeOf v ≤ 1 :=
  deg_le_one_pd (deg_le_one_pd hb.A0_deg _) _
theorem B111_deg {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) : ∀ v, (AllZeroHyp.B111 P).degreeOf v ≤ 1 :=
  deg_le_one_pd (deg_le_one_pd hb.B1_deg _) _

theorem A010_dead {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    w3Sub 0 ∉ (A010 P).vars ∧ w3Sub 1 ∉ (A010 P).vars ∧ w23SubB ∉ (A010 P).vars :=
  ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)),
   notMem_vars_evalZeroVar _ _,
   notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A0_deg w23SubB))⟩

theorem A001_dead {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    w3Sub 0 ∉ (A001 P).vars ∧ w3Sub 1 ∉ (A001 P).vars ∧ w23SubB ∉ (A001 P).vars :=
  ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)),
   notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A0_deg (w3Sub 1))),
   notMem_vars_evalZeroVar _ _⟩

theorem B110_dead {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    w3Sub 0 ∉ (B110 P).vars ∧ w3Sub 1 ∉ (B110 P).vars ∧ w23SubB ∉ (B110 P).vars :=
  ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _
    (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hb.cand.multiAffine (w3Sub 0)))),
   notMem_vars_evalZeroVar _ _,
   notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.B1_deg w23SubB))⟩

theorem B101_dead {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    w3Sub 0 ∉ (B101 P).vars ∧ w3Sub 1 ∉ (B101 P).vars ∧ w23SubB ∉ (B101 P).vars :=
  ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _
    (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hb.cand.multiAffine (w3Sub 0)))),
   notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.B1_deg (w3Sub 1))),
   notMem_vars_evalZeroVar _ _⟩

theorem A011_dead {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    w3Sub 0 ∉ (AllZeroHyp.A011 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.A011 P).vars ∧ w23SubB ∉ (AllZeroHyp.A011 P).vars :=
  ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)),
   notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A0_deg (w3Sub 1))),
   notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hb.A0_deg w23SubB))⟩

theorem B111_dead {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    w3Sub 0 ∉ (AllZeroHyp.B111 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.B111 P).vars ∧ w23SubB ∉ (AllZeroHyp.B111 P).vars :=
  ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _
    (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hb.cand.multiAffine (w3Sub 0)))),
   notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.B1_deg (w3Sub 1))),
   notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hb.B1_deg w23SubB))⟩

theorem not_B1_prop_A0 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    {c : K} (heq : AllZeroHyp.B1 P = C c * AllZeroHyp.A0 P) : False := by
  have hc : c ≠ 0 := fun h0 ↦ hb.B1_ne (by rw [heq, h0, map_zero, zero_mul])
  exact not_B1_proportional_A0 hb.cand hb.hAs1 hb.hBs1 hb.hB0 hc heq

/-! ## 2. Step 2: Proof that `Δ₁ := B₁,₁₀ A₀,₀₁ - B₁,₀₁ A₀,₁₀ ≠ 0` -/

/-- **Step 2 Case 2.1:** `A₀,₁₀ = A₀,₀₁ = 0 → False` (using `AllZeroHyp.not_all_zero` + `(M2)`). -/
theorem step2_case21 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hA010 : A010 P = 0) (hA001 : A001 P = 0) : False := by
  have hMA := hb.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  have hA0_eq : AllZeroHyp.A0 P = X w23SubB * X (w3Sub 1) * AllZeroHyp.A011 P := by
    have h := hb.A0_decomp; rw [hA010, hA001] at h; simpa using h
  have hA011_ne : AllZeroHyp.A011 P ≠ 0 := fun h0 ↦ hb.hA0ne (by change AllZeroHyp.A0 P = 0; rw [hA0_eq, h0, mul_zero])
  have hne_B : B110 P ≠ 0 ∨ B101 P ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact AllZeroHyp.not_all_zero
      ⟨hb.cand, hb.hAs1, hb.hBs1, hb.hA0ne, hb.hB0, hb.hA000, hb.hB100, hb.hA100,
        hA010, hA001, hnot.1, hnot.2⟩
  -- From `(M2)` (`r = 2`), `A₀(L₁) B₁,₁₀(U₂) = B₁(L₁) B₁,₀₁(U₂)` on the open locus!
  have hrel (a : InitialData 4 K)
      (haA0_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0)
      (haA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0)
      (haB1_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.B1 P) ≠ 0)
      (haU1A0 : eval (upperProf P a 1) (AllZeroHyp.A0 P) ≠ 0)
      (haA234 : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (B110 P) =
        eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (B101 P) := by
    have hM2 := branchIIb_M2 hb.cand hb.hB0 hb.hA000 hb.hB100 hb.hA100 2 (Or.inl rfl) a
      haA0_0 haA0_1 haB1_0 haA234
    change eval (upperProf P a 1) (AllZeroHyp.B1 P) *
        (eval (upperProf P a 2) (A010 P) -
          (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
            eval (upperProf P a 2) (A001 P)) =
      (eval (upperProf P a 2) (B110 P) -
        (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
          eval (upperProf P a 2) (B101 P)) * eval (upperProf P a 1) (AllZeroHyp.A0 P) at hM2
    rw [hA010, hA001, map_zero, mul_zero, sub_self, mul_zero] at hM2
    have h0 := (mul_eq_zero.mp hM2.symm).resolve_right haU1A0
    have hfac : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
        (eval (upperProf P a 2) (B110 P) -
          eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
            eval (upperProf P a 2) (B101 P)) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ haA0_1] at hfac
    exact sub_eq_zero.mp hfac
  by_cases hB101 : B101 P = 0
  · have hB110 : B110 P ≠ 0 := hne_B.resolve_right (not_not.mpr hB101)
    apply hB110
    refine eq_zero_of_eval_upperProf_zero hb.cand 2 (B110 P)
      (rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) (AllZeroHyp.B1 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hb.hA0ne)
        (rename_lowerInitSub_ne_zero 1 hb.hA0ne)) (rename_lowerInitSub_ne_zero 0 hb.B1_ne))
        (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne)) fun a haG haA ↦ ?_
    simp only [map_mul, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨⟨ha0, ha1⟩, hb0⟩, hcl1⟩ := haG
    rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hcl1
    have h0 := hrel a ha0 ha1 hb0 (right_ne_zero_of_mul hcl1) (fun m _ _ ↦ haA m)
    rw [hB101, map_zero, mul_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha1
  · -- `B101 ≠ 0`: clear denominators on `U₂` and extract `[w0V^0 e12V^1]` → `B101(L₁) B101(U₂) = 0`!
    have hpoly : rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval34 P 2 (B110 P) =
        rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval34 P 2 (B101 P) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (∏ m : Fin 5, lowerA4 (polyFn P) m) *
          rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
          rename (lowerInitSub 0) (AllZeroHyp.B1 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
          (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
          (rename_lowerInitSub_ne_zero 0 hb.B1_ne)) (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne))
        fun a haG ↦ ?_)
      simp only [map_mul, map_prod, eval_rename, mul_ne_zero_iff] at haG
      obtain ⟨⟨⟨⟨haAprod, ha0⟩, ha1⟩, hb0⟩, hcl1⟩ := haG
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp haAprod) m (Finset.mem_univ m)
      rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hcl1
      have h0 := hrel a ha0 ha1 hb0 (right_ne_zero_of_mul hcl1) (fun m _ _ ↦ haA m)
      simp only [map_sub, map_mul, eval_rename,
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hb.B110_deg hb.B110_dead.1 hb.B110_dead.2.1 a (haA 3) (haA 4),
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hb.B101_deg hb.B101_dead.1 hb.B101_dead.2.1 a (haA 3) (haA 4)]
      linear_combination eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4) * h0
    -- Set `w0V = 0` in `hpoly` (`w0V = L₁.w₂₃`, absent from `U₂`, `L₃`, `L₄`, and `A0` has factor `w₂₃`):
    have hw0_L1 : lowerInitSub 1 w23SubB = w0V := by decide
    have he12_L1 : lowerInitSub 1 (w3Sub 1) = e12V := by decide
    have hw0_ind (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
        (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) :
        evalZeroVar w0V (clearedUpperEval34 P 2 Q) = clearedUpperEval34 P 2 Q := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4) (mul_ne_zero (hA_ne 3) (hA_ne 4)) fun b hbA ↦ ?_)
      rw [map_mul] at hbA
      have hb3 := left_ne_zero_of_mul hbA; have hb4 := right_ne_zero_of_mul hbA
      have hb3' : eval (update b w0V 0) (lowerA4 (polyFn P) 3) ≠ 0 := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_update_rename_lower_indep 3 w0V (by decide)]
        simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hb3
      have hb4' : eval (update b w0V 0) (lowerA4 (polyFn P) 4) ≠ 0 := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_update_rename_lower_indep 4 w0V (by decide)]
        simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hb4
      rw [map_sub, eval_evalZeroVar,
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4) hQd hQ0 hQ1 _ hb3' hb4',
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4) hQd hQ0 hQ1 _ hb3 hb4]
      have hA3_eq : eval (update b w0V 0) (lowerA4 (polyFn P) 3) = eval b (lowerA4 (polyFn P) 3) := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_update_rename_lower_indep 3 w0V (by decide), eval_rename]
      have hA4_eq : eval (update b w0V 0) (lowerA4 (polyFn P) 4) = eval b (lowerA4 (polyFn P) 4) := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_update_rename_lower_indep 4 w0V (by decide), eval_rename]
      have hU2_eq : eval (upperProf P (update b w0V 0) 2) Q = eval (upperProf P b 2) Q :=
        eval_upperProf_update_indep hMA 2 w0V Q
          (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : w0V.1 2 = false) u hw heq)
          (fun m hm2 hmem ↦ by
            by_cases hm34 : m = 3 ∨ m = 4
            · rcases hm34 with rfl | rfl <;> decide
            · exfalso
              have hm01 : m = 0 ∨ m = 1 := by fin_cases m <;> simp_all
              rcases hm01 with rfl | rfl
              · rw [show upSlot 2 0 = w3Sub 0 by decide] at hmem; exact hQ0 hmem
              · rw [show upSlot 2 1 = w3Sub 1 by decide] at hmem; exact hQ1 hmem) b 0
      rw [hA3_eq, hA4_eq, hU2_eq, sub_self]
    have h0 := congrArg (evalZeroVar w0V) hpoly
    rw [map_mul, map_mul, hA0_eq, hb.B1_decomp] at h0
    simp only [map_add, map_mul, rename_X, hw0_L1, he12_L1, evalZeroVar_X_self,
      evalZeroVar_X_of_ne (by decide : e12V ≠ w0V),
      evalZeroVar_rename_lower_of_notMem hw0_L1 hb.B101_dead.2.2,
      hw0_ind (B101 P) hb.B101_deg hb.B101_dead.1 hb.B101_dead.2.1,
      zero_mul, zero_add, mul_zero, add_zero] at h0
    have hprod : X e12V * rename (lowerInitSub 1) (B101 P) * clearedUpperEval34 P 2 (B101 P) = 0 := by
      linear_combination -h0
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero e12V) (rename_lowerInitSub_ne_zero 1 hB101))
      (clearedUpperEval34_ne_zero hb.cand (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
        hb.B101_deg hB101 hb.B101_dead.1 hb.B101_dead.2.1) hprod

set_option maxHeartbeats 2400000 in
/-- **Step 2 Case 2.2 Sub-step (a):** Under `A₀,₁₀ ≠ 0`, `B₁,₁₀ ≠ 0`, `Δ₁ = 0`, rule out `(E₂)`:
`A₀(L₁) A₀,₁₀(U₂) = B₁(L₁) A₀,₀₁(U₂)` (given `r = 3, 4` alternatives `(E_r) ∨ (R_r)`). -/
private theorem step2_case22_not_E2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hA010 : A010 P ≠ 0) (hB110 : B110 P ≠ 0) (hD1 : Delta1 P = 0)
    (hE2 : rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval34 P 2 (A010 P) =
      rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval34 P 2 (A001 P))
    (hAlt3 :
      (rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval P 3 (A010 P) =
        rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval P 3 (A001 P)) ∨
      (clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P 3 (A010 P) =
        clearedUpperEval P 3 (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P)))
    (hAlt4 :
      (rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval P 4 (A010 P) =
        rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval P 4 (A001 P)) ∨
      (clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P 4 (A010 P) =
        clearedUpperEval P 4 (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P))) :
    False := by
  have hMA := hb.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  have hA001 : A001 P ≠ 0 := fun h0 ↦ by
    have hcl0 : clearedUpperEval34 P 2 (A001 P) = 0 := by
      rw [h0]; unfold clearedUpperEval34; rw [map_zero, map_zero]
      have h4 : clearedUpperEval4 P 2 (0 : MvPolynomial NonTop4 K) = 0 := by
        unfold clearedUpperEval4; rw [MvPolynomial.support_zero, Finset.sum_empty]
      rw [h4, mul_zero, mul_zero, sub_zero]
    rw [hcl0, mul_zero] at hE2
    exact mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.hA0ne)
      (clearedUpperEval34_ne_zero hb.cand (by decide) (by decide) hb.A010_deg hA010
        hb.A010_dead.1 hb.A010_dead.2.1) hE2
  have hE2_ev (a : InitialData 4 K) (haA3 : eval a (lowerA4 (polyFn P) 3) ≠ 0)
      (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0) :
      eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (A010 P) =
        eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A001 P) := by
    have h0 := congrArg (MvPolynomial.eval a) hE2
    simp only [map_mul, eval_rename,
      eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
        hb.A010_deg hb.A010_dead.1 hb.A010_dead.2.1 a haA3 haA4,
      eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
        hb.A001_deg hb.A001_dead.1 hb.A001_dead.2.1 a haA3 haA4] at h0
    have hfac : eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4) *
        (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (A010 P) -
         eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A001 P)) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haA3 haA4))
  -- Helper: `U₂` independence for `w` with bit 2 = false, bit 3 = true, bit 4 = true (`w0V`, `e12V`):
  have hU2_ind (w : InitialVertex 4) (hw2 : w.1 2 = false) (hw3 : w.1 3 = true) (hw4 : w.1 4 = true)
      (Q : MvPolynomial NonTop4 K) (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars)
      (a : InitialData 4 K) (t : K) :
      eval (upperProf P (update a w t) 2) Q = eval (upperProf P a 2) Q :=
    eval_upperProf_update_indep hMA 2 w Q
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false hw2 u hw heq)
      (fun m hm2 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl | rfl
        · exfalso; rw [show upSlot 2 0 = w3Sub 0 by decide] at hmem; exact hQ0 hmem
        · exfalso; rw [show upSlot 2 1 = w3Sub 1 by decide] at hmem; exact hQ1 hmem
        · exact hw3
        · exact hw4) a t
  -- Kill `W_{w23}(B1, A0) = 0` and `W_{y1}(B1, A0) = 0`, giving `B1 * A010 = B110 * A0`!
  have hWw23_BA : pairWronskian (AllZeroHyp.B1 P) (AllZeroHyp.A0 P) w23SubB = 0 :=
    pairWronskian_eq_zero_of_solo_direct_lower 1 w23SubB (hb.B1_deg _) (hb.A0_deg _)
      (lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 * clearedUpperEval34 P 2 (A001 P))
      (mul_ne_zero (mul_ne_zero (hA_ne 3) (hA_ne 4))
        (clearedUpperEval34_ne_zero hb.cand (by decide) (by decide) hb.A001_deg hA001
          hb.A001_dead.1 hb.A001_dead.2.1))
      (fun a ↦ eval (upperProf P a 2) (A001 P)) (fun a ↦ eval (upperProf P a 2) (A010 P))
      (fun a haG ↦ by
        simp only [map_mul, mul_ne_zero_iff] at haG
        obtain ⟨⟨ha3, ha4⟩, hcl⟩ := haG
        rw [eval_clearedUpperEval34 (by decide) (by decide) hb.A001_deg hb.A001_dead.1 hb.A001_dead.2.1 a ha3 ha4] at hcl
        exact right_ne_zero_of_mul hcl)
      (fun a t ↦ by
        rw [show lowerInitSub 1 w23SubB = w0V by decide]
        exact hU2_ind w0V (by decide) (by decide) (by decide) (A001 P) hb.A001_dead.1 hb.A001_dead.2.1 a t)
      (fun a t ↦ by
        rw [show lowerInitSub 1 w23SubB = w0V by decide]
        exact hU2_ind w0V (by decide) (by decide) (by decide) (A010 P) hb.A010_dead.1 hb.A010_dead.2.1 a t)
      (fun a haG ↦ by
        simp only [map_mul, mul_ne_zero_iff] at haG
        linear_combination -(hE2_ev a haG.1.1 haG.1.2))
  have hWy1_BA : pairWronskian (AllZeroHyp.B1 P) (AllZeroHyp.A0 P) (w3Sub 1) = 0 :=
    pairWronskian_eq_zero_of_solo_direct_lower 1 (w3Sub 1) (hb.B1_deg _) (hb.A0_deg _)
      (lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 * clearedUpperEval34 P 2 (A001 P))
      (mul_ne_zero (mul_ne_zero (hA_ne 3) (hA_ne 4))
        (clearedUpperEval34_ne_zero hb.cand (by decide) (by decide) hb.A001_deg hA001
          hb.A001_dead.1 hb.A001_dead.2.1))
      (fun a ↦ eval (upperProf P a 2) (A001 P)) (fun a ↦ eval (upperProf P a 2) (A010 P))
      (fun a haG ↦ by
        simp only [map_mul, mul_ne_zero_iff] at haG
        obtain ⟨⟨ha3, ha4⟩, hcl⟩ := haG
        rw [eval_clearedUpperEval34 (by decide) (by decide) hb.A001_deg hb.A001_dead.1 hb.A001_dead.2.1 a ha3 ha4] at hcl
        exact right_ne_zero_of_mul hcl)
      (fun a t ↦ by
        rw [show lowerInitSub 1 (w3Sub 1) = e12V by decide]
        exact hU2_ind e12V (by decide) (by decide) (by decide) (A001 P) hb.A001_dead.1 hb.A001_dead.2.1 a t)
      (fun a t ↦ by
        rw [show lowerInitSub 1 (w3Sub 1) = e12V by decide]
        exact hU2_ind e12V (by decide) (by decide) (by decide) (A010 P) hb.A010_dead.1 hb.A010_dead.2.1 a t)
      (fun a haG ↦ by
        simp only [map_mul, mul_ne_zero_iff] at haG
        linear_combination -(hE2_ev a haG.1.1 haG.1.2))
  -- From `hWy1_BA = 0` + `hD1 = 0`, deduce `B1 * A010 = B110 * A0`!
  have hBA_eq : AllZeroHyp.B1 P * A010 P = B110 P * AllZeroHyp.A0 P := by
    have hW := pairWronskian_eq_pderiv_evalZeroVar (hb.B1_deg (w3Sub 1)) (hb.A0_deg (w3Sub 1))
    rw [hWy1_BA] at hW
    have hezB : evalZeroVar (w3Sub 1) (AllZeroHyp.B1 P) = X w23SubB * B110 P := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB (AllZeroHyp.B1 P)).trans (hb.B1_deg w23SubB))
      rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hb.B1_deg w23SubB), hb.hB100, add_zero] at h0; exact h0
    have hezA : evalZeroVar (w3Sub 1) (AllZeroHyp.A0 P) = X w23SubB * A010 P := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB (AllZeroHyp.A0 P)).trans (hb.A0_deg w23SubB))
      rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hb.A0_deg w23SubB), hb.hA000, add_zero] at h0; exact h0
    have hpdB : pderiv (w3Sub 1) (AllZeroHyp.B1 P) = B101 P + X w23SubB * AllZeroHyp.B111 P := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB (AllZeroHyp.B1 P)).trans (hb.B1_deg w23SubB))
      linear_combination h0
    have hpdA : pderiv (w3Sub 1) (AllZeroHyp.A0 P) = A001 P + X w23SubB * AllZeroHyp.A011 P := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB (AllZeroHyp.A0 P)).trans (hb.A0_deg w23SubB))
      linear_combination h0
    rw [hezB, hezA, hpdB, hpdA] at hW
    have hfac : X w23SubB ^ 2 * (AllZeroHyp.B111 P * A010 P - B110 P * AllZeroHyp.A011 P) = 0 := by
      linear_combination -hW + X w23SubB * hD1
    have h11 : AllZeroHyp.B111 P * A010 P = B110 P * AllZeroHyp.A011 P :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (MvPolynomial.X_ne_zero w23SubB)))
    rw [hb.B1_decomp, hb.A0_decomp]
    linear_combination -X (w3Sub 1) * hD1 + X w23SubB * X (w3Sub 1) * h11
  -- So `R := B110 / A010` satisfies `R(L₁) = Q(U₂)` (`Q := A010 / A001`)!
  have hRQ_ev (a : InitialData 4 K) (haA3 : eval a (lowerA4 (polyFn P) 3) ≠ 0)
      (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0)
      (haA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0) :
      eval (a ∘ lowerInitSub 1) (A010 P) * eval (upperProf P a 2) (A010 P) =
        eval (a ∘ lowerInitSub 1) (B110 P) * eval (upperProf P a 2) (A001 P) := by
    have h0 := hE2_ev a haA3 haA4
    have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hBA_eq
    simp only [map_mul] at h1
    have hfac : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
        (eval (a ∘ lowerInitSub 1) (A010 P) * eval (upperProf P a 2) (A010 P) -
         eval (a ∘ lowerInitSub 1) (B110 P) * eval (upperProf P a 2) (A001 P)) = 0 := by
      linear_combination eval (a ∘ lowerInitSub 1) (A010 P) * h0 +
        eval (upperProf P a 2) (A001 P) * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haA0_1)
  -- Step 1: Kill `W_{y2}(A010, A001) = 0` via `e23V = L₃.y₂` and `W_{y3}(A010, A001) = 0` via `e24V = L₄.y₂`!
  have hWy2_Q : pairWronskian (A010 P) (A001 P) (w3Sub 2) = 0 := by
    rw [← show upSlot 2 3 = w3Sub 2 by decide]
    refine pairWronskian_eq_zero_of_solo_solved_upper hb.cand 2 3 (by decide) e23V (w3Sub 2) (by decide)
      (hb.A010_deg _) (hb.A001_deg _)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw heq)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw heq)
      (fun m hm2 hm3 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 2 0 = w3Sub 0 by decide] at hmem; exact hb.A010_dead.1 hmem
        · exfalso; rw [show upSlot 2 1 = w3Sub 1 by decide] at hmem; exact hb.A010_dead.2.1 hmem
        · decide)
      (fun m hm2 hm3 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 2 0 = w3Sub 0 by decide] at hmem; exact hb.A001_dead.1 hmem
        · exfalso; rw [show upSlot 2 1 = w3Sub 1 by decide] at hmem; exact hb.A001_dead.2.1 hmem
        · decide)
      (rename (lowerInitSub 1) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (A010 P))
      (mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.hA0ne) (rename_lowerInitSub_ne_zero 1 hA010))
      (fun a ↦ eval (a ∘ lowerInitSub 1) (A010 P)) (fun a ↦ eval (a ∘ lowerInitSub 1) (B110 P))
      (fun a haG _ ↦ by simp only [map_mul, eval_rename] at haG; exact right_ne_zero_of_mul haG)
      (fun a t ↦ eval_update_rename_lower_indep 1 e23V (by decide) a t _)
      (fun a t ↦ eval_update_rename_lower_indep 1 e23V (by decide) a t _)
      (fun a haG haA ↦ by
        simp only [map_mul, eval_rename] at haG
        linear_combination hRQ_ev a (haA 3) (haA 4) (left_ne_zero_of_mul haG))
  have hWy3_Q : pairWronskian (A010 P) (A001 P) (w3Sub 3) = 0 := by
    rw [← show upSlot 2 4 = w3Sub 3 by decide]
    refine pairWronskian_eq_zero_of_solo_solved_upper hb.cand 2 4 (by decide) e24V (w3Sub 2) (by decide)
      (hb.A010_deg _) (hb.A001_deg _)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e24V.1 2 = false) u hw heq)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e24V.1 2 = false) u hw heq)
      (fun m hm2 hm4 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 3 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 2 0 = w3Sub 0 by decide] at hmem; exact hb.A010_dead.1 hmem
        · exfalso; rw [show upSlot 2 1 = w3Sub 1 by decide] at hmem; exact hb.A010_dead.2.1 hmem
        · decide)
      (fun m hm2 hm4 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 3 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 2 0 = w3Sub 0 by decide] at hmem; exact hb.A001_dead.1 hmem
        · exfalso; rw [show upSlot 2 1 = w3Sub 1 by decide] at hmem; exact hb.A001_dead.2.1 hmem
        · decide)
      (rename (lowerInitSub 1) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (A010 P))
      (mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.hA0ne) (rename_lowerInitSub_ne_zero 1 hA010))
      (fun a ↦ eval (a ∘ lowerInitSub 1) (A010 P)) (fun a ↦ eval (a ∘ lowerInitSub 1) (B110 P))
      (fun a haG _ ↦ by simp only [map_mul, eval_rename] at haG; exact right_ne_zero_of_mul haG)
      (fun a t ↦ eval_update_rename_lower_indep 1 e24V (by decide) a t _)
      (fun a t ↦ eval_update_rename_lower_indep 1 e24V (by decide) a t _)
      (fun a haG haA ↦ by
        simp only [map_mul, eval_rename] at haG
        linear_combination hRQ_ev a (haA 3) (haA 4) (left_ne_zero_of_mul haG))
  -- Strip `{y₂, y₃}` from `Q = (A010, A001)` → `(Q1, Q2)` free of ALL `{y₀, y₁, y₂, y₃, w₂₃}`!
  obtain ⟨Q1, Q2, hQ1d, hQ2d, hQ2ne, hQ1sub, hQ2sub, hQdead, hQrel⟩ :=
    exists_reduced_ratio_of_dead_vars hb.A010_deg hb.A001_deg hA001 [w3Sub 2, w3Sub 3]
      (fun v hv ↦ by
        rcases (by simpa using hv : v = w3Sub 2 ∨ v = w3Sub 3) with rfl | rfl
        · exact hWy2_Q
        · exact hWy3_Q)
  have hQ1y : ∀ j : Fin 4, w3Sub j ∉ Q1.vars := fun j ↦ by
    fin_cases j
    · exact fun hm ↦ hb.A010_dead.1 (hQ1sub hm)
    · exact fun hm ↦ hb.A010_dead.2.1 (hQ1sub hm)
    · exact (hQdead (w3Sub 2) (by simp)).1
    · exact (hQdead (w3Sub 3) (by simp)).1
  have hQ2y : ∀ j : Fin 4, w3Sub j ∉ Q2.vars := fun j ↦ by
    fin_cases j
    · exact fun hm ↦ hb.A001_dead.1 (hQ2sub hm)
    · exact fun hm ↦ hb.A001_dead.2.1 (hQ2sub hm)
    · exact (hQdead (w3Sub 2) (by simp)).2
    · exact (hQdead (w3Sub 3) (by simp)).2
  have hQ1ne : Q1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hQrel; exact mul_ne_zero hA010 hQ2ne hQrel
  -- `R(L₁) = Q(U₂)` as a pure polynomial identity on `InitialVertex 4`!
  have hL1_U2_poly :
      rename (lowerInitSub 1) (B110 P) * directEvalNoY 2 Q2 =
        rename (lowerInitSub 1) (A010 P) * directEvalNoY 2 Q1 := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 *
        rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval34 P 2 (A001 P))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 3) (hA_ne 4))
        (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
        (clearedUpperEval34_ne_zero hb.cand (by decide) (by decide) hb.A001_deg hA001
          hb.A001_dead.1 hb.A001_dead.2.1)) fun a haG ↦ ?_)
    simp only [map_mul, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨⟨ha3, ha4⟩, haA0_1⟩, hcl⟩ := haG
    rw [eval_clearedUpperEval34 (by decide) (by decide) hb.A001_deg hb.A001_dead.1 hb.A001_dead.2.1 a ha3 ha4] at hcl
    have hA001_U2 := right_ne_zero_of_mul hcl
    have h0 := hRQ_ev a ha3 ha4 haA0_1
    have hrQ := congrArg (MvPolynomial.eval (upperProf P a 2)) hQrel
    simp only [map_mul] at hrQ
    simp only [map_sub, map_mul, eval_rename, eval_directEvalNoY (P := P) hQ1y a,
      eval_directEvalNoY (P := P) hQ2y a]
    have hfac : eval (upperProf P a 2) (A001 P) *
        (eval (a ∘ lowerInitSub 1) (B110 P) * eval (upperProf P a 2) Q2 -
         eval (a ∘ lowerInitSub 1) (A010 P) * eval (upperProf P a 2) Q1) = 0 := by
      linear_combination -eval (upperProf P a 2) Q2 * h0 + eval (a ∘ lowerInitSub 1) (A010 P) * hrQ
    exact (mul_eq_zero.mp hfac).resolve_left hA001_U2
  -- Step 2: Every `v ∈ {b, u0, u2, u3, w02, w03}` has `(lowerInitSub 1 v).1 2 = false` → kills `W_v(B110, A010) = 0`!
  have hWR_bit2 (v : NonTop4) (hv2 : (lowerInitSub 1 v).1 2 = false) :
      pairWronskian (B110 P) (A010 P) v = 0 :=
    pairWronskian_eq_zero_of_solo_direct_lower 1 v (hb.B110_deg v) (hb.A010_deg v)
      (directEvalNoY 2 Q2)
      (directEvalWithY_ne_zero hQ2d (fun j' _ ↦ hQ2y j') (by
        rw [evalZeroVar_eq_self_of_notMem (hQ2y 0), pderiv_eq_zero_of_notMem_vars (hQ2y 0), mul_zero, add_zero]
        exact hQ2ne))
      (fun a ↦ eval a (directEvalNoY 2 Q2)) (fun a ↦ eval a (directEvalNoY 2 Q1))
      (fun a haG ↦ haG)
      (fun a t ↦ eval_directEvalWithY_update_of_bit_false hv2 Q2 a 0 t)
      (fun a t ↦ eval_directEvalWithY_update_of_bit_false hv2 Q1 a 0 t)
      (fun a _ ↦ by
        have h0 := congrArg (MvPolynomial.eval a) hL1_U2_poly
        simp only [map_mul, eval_rename] at h0; exact h0)
  -- Strip `{b, u0, u2, u3, w02, w03}` from `R = (B110, A010)` → `(R1, R2)` depending ONLY on `{u1, w01, w12, w13, y2, y3}`!
  obtain ⟨R1, R2, hR1d, hR2d, hR2ne, hR1sub, hR2sub, hRdead, hRrel⟩ :=
    exists_reduced_ratio_of_dead_vars hb.B110_deg hb.A010_deg hA010
      [bSubB, u0SubB, u2SubB, u3SubB, w02SubB, w03SubB]
      (fun v hv ↦ by
        rcases (by simpa using hv : v = bSubB ∨ v = u0SubB ∨ v = u2SubB ∨ v = u3SubB ∨ v = w02SubB ∨ v = w03SubB)
          with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hWR_bit2 _ (by decide))
  have hR1_dead_init : ∀ v : NonTop4, v ∉ ([u1SubB, w01SubB, w12SubB, w13SubB, w3Sub 2, w3Sub 3] : List NonTop4) →
      v ∉ R1.vars := fun v hv hm ↦ by
    have hcases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w23SubB ∨
        v = bSubB ∨ v = u0SubB ∨ v = u2SubB ∨ v = u3SubB ∨ v = w02SubB ∨ v = w03SubB := by
      have hdec : ∀ (b0 b1 b2 b3 : Bool),
          let w : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
          w ≠ top4V → w ≠ u1SubB.1 → w ≠ w01SubB.1 → w ≠ w12SubB.1 → w ≠ w13SubB.1 →
          w ≠ (w3Sub 2).1 → w ≠ (w3Sub 3).1 →
          w = (w3Sub 0).1 ∨ w = (w3Sub 1).1 ∨ w = w23SubB.1 ∨
          w = bSubB.1 ∨ w = u0SubB.1 ∨ w = u2SubB.1 ∨ w = u3SubB.1 ∨ w = w02SubB.1 ∨ w = w03SubB.1 := by
        intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
      have hv_eq : v.1 = fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3 := by
        ext i; fin_cases i <;> rfl
      have hne (x : NonTop4) (hx : x ∈ ([u1SubB, w01SubB, w12SubB, w13SubB, w3Sub 2, w3Sub 3] : List NonTop4)) :
          (fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3) ≠ x.1 :=
        fun h' ↦ hv (by rw [Subtype.ext (hv_eq.trans h')]; exact hx)
      rcases hdec (v.1 0) (v.1 1) (v.1 2) (v.1 3) (hv_eq ▸ v.2)
          (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))
          (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))
        with h | h | h | h | h | h | h | h | h
      · exact Or.inl (Subtype.ext (hv_eq.trans h))
      · exact Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (hv_eq.trans h)))))))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb.B110_dead.1 (hR1sub hm)
    · exact hb.B110_dead.2.1 (hR1sub hm)
    · exact hb.B110_dead.2.2 (hR1sub hm)
    · exact (hRdead bSubB (by simp)).1 hm
    · exact (hRdead u0SubB (by simp)).1 hm
    · exact (hRdead u2SubB (by simp)).1 hm
    · exact (hRdead u3SubB (by simp)).1 hm
    · exact (hRdead w02SubB (by simp)).1 hm
    · exact (hRdead w03SubB (by simp)).1 hm
  have hR2_dead_init : ∀ v : NonTop4, v ∉ ([u1SubB, w01SubB, w12SubB, w13SubB, w3Sub 2, w3Sub 3] : List NonTop4) →
      v ∉ R2.vars := fun v hv hm ↦ by
    have hcases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w23SubB ∨
        v = bSubB ∨ v = u0SubB ∨ v = u2SubB ∨ v = u3SubB ∨ v = w02SubB ∨ v = w03SubB := by
      have hdec : ∀ (b0 b1 b2 b3 : Bool),
          let w : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
          w ≠ top4V → w ≠ u1SubB.1 → w ≠ w01SubB.1 → w ≠ w12SubB.1 → w ≠ w13SubB.1 →
          w ≠ (w3Sub 2).1 → w ≠ (w3Sub 3).1 →
          w = (w3Sub 0).1 ∨ w = (w3Sub 1).1 ∨ w = w23SubB.1 ∨
          w = bSubB.1 ∨ w = u0SubB.1 ∨ w = u2SubB.1 ∨ w = u3SubB.1 ∨ w = w02SubB.1 ∨ w = w03SubB.1 := by
        intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
      have hv_eq : v.1 = fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3 := by
        ext i; fin_cases i <;> rfl
      have hne (x : NonTop4) (hx : x ∈ ([u1SubB, w01SubB, w12SubB, w13SubB, w3Sub 2, w3Sub 3] : List NonTop4)) :
          (fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3) ≠ x.1 :=
        fun h' ↦ hv (by rw [Subtype.ext (hv_eq.trans h')]; exact hx)
      rcases hdec (v.1 0) (v.1 1) (v.1 2) (v.1 3) (hv_eq ▸ v.2)
          (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))
          (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))
        with h | h | h | h | h | h | h | h | h
      · exact Or.inl (Subtype.ext (hv_eq.trans h))
      · exact Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (hv_eq.trans h)))))))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb.A010_dead.1 (hR2sub hm)
    · exact hb.A010_dead.2.1 (hR2sub hm)
    · exact hb.A010_dead.2.2 (hR2sub hm)
    · exact (hRdead bSubB (by simp)).2 hm
    · exact (hRdead u0SubB (by simp)).2 hm
    · exact (hRdead u2SubB (by simp)).2 hm
    · exact (hRdead u3SubB (by simp)).2 hm
    · exact (hRdead w02SubB (by simp)).2 hm
    · exact (hRdead w03SubB (by simp)).2 hm
  -- Also `R1(L₁) Q2(U₂) = R2(L₁) Q1(U₂)` on ALL of `InitialVertex 4`:
  have hRQ_red : rename (lowerInitSub 1) R1 * directEvalNoY 2 Q2 =
      rename (lowerInitSub 1) R2 * directEvalNoY 2 Q1 := by
    have hfac : rename (lowerInitSub 1) (A010 P) *
        (rename (lowerInitSub 1) R1 * directEvalNoY 2 Q2 -
         rename (lowerInitSub 1) R2 * directEvalNoY 2 Q1) = 0 := by
      have hr := congrArg (rename (lowerInitSub 1)) hRrel
      simp only [map_mul] at hr
      linear_combination rename (lowerInitSub 1) R2 * hL1_U2_poly - directEvalNoY 2 Q2 * hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (rename_lowerInitSub_ne_zero 1 hA010))
  -- Helper: killing `v` in `Q` (with `U₂.v = L₁.u`) immediately kills `u` in `R` via `hRQ_red`!
  have hQ_to_R_kill (vQ uR : NonTop4) (hvQ_lt : Cube.weight (Fin.insertNth 2 true vQ.1) < 4)
      (hmatch : (⟨Fin.insertNth 2 true vQ.1, hvQ_lt⟩ : InitialVertex 4) = lowerInitSub 1 uR)
      (hWQ : pairWronskian Q1 Q2 vQ = 0) :
      pairWronskian R1 R2 uR = 0 := by
    obtain ⟨Q1', Q2', hQ1'd, hQ2'd, hQ2'ne, hQ1'sub, hQ2'sub, hQd', hQr'⟩ :=
      exists_reduced_ratio_of_dead_vars hQ1d hQ2d hQ2ne [vQ]
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hWQ)
    have hQ1'y : ∀ j : Fin 4, w3Sub j ∉ Q1'.vars := fun j hm ↦ hQ1y j (hQ1'sub hm)
    have hQ2'y : ∀ j : Fin 4, w3Sub j ∉ Q2'.vars := fun j hm ↦ hQ2y j (hQ2'sub hm)
    have hrel' : rename (lowerInitSub 1) R1 * directEvalNoY 2 Q2' =
        rename (lowerInitSub 1) R2 * directEvalNoY 2 Q1' := by
      have hfac : directEvalNoY 2 Q2 *
          (rename (lowerInitSub 1) R1 * directEvalNoY 2 Q2' -
           rename (lowerInitSub 1) R2 * directEvalNoY 2 Q1') = 0 := by
        have hr' : directEvalNoY 2 Q1 * directEvalNoY 2 Q2' = directEvalNoY 2 Q1' * directEvalNoY 2 Q2 := by
          unfold directEvalNoY directEvalWithY
          rw [← eval₂_mul, ← eval₂_mul, show Q1 * Q2' = Q1' * Q2 by linear_combination hQr']
        linear_combination directEvalNoY 2 Q2' * hRQ_red + rename (lowerInitSub 1) R2 * hr'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (directEvalWithY_ne_zero hQ2d (fun j' _ ↦ hQ2y j') (by
          rw [evalZeroVar_eq_self_of_notMem (hQ2y 0), pderiv_eq_zero_of_notMem_vars (hQ2y 0), mul_zero, add_zero]
          exact hQ2ne)))
    have hQ'_ind (Q : MvPolynomial NonTop4 K) (hQy : ∀ j : Fin 4, w3Sub j ∉ Q.vars) (hvQ : vQ ∉ Q.vars)
        (a : InitialData 4 K) (t : K) :
        eval (update a (lowerInitSub 1 uR) t) (directEvalNoY 2 Q) = eval a (directEvalNoY 2 Q) := by
      unfold directEvalNoY directEvalWithY; rw [eval_eval₂, eval_eval₂]
      refine eval₂_congr_vars (by ext; simp) fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth 2 true u.1) < 4
      · simp only [hw, ↓reduceDIte, eval_X]
        have hne' : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ lowerInitSub 1 uR := fun heq ↦
          hvQ (Subtype.ext (insertNth_bool_injective 2 true (congrArg Subtype.val (heq.trans hmatch.symm))) ▸ hu)
        exact update_of_ne hne' t a
      · simp only [hw, ↓reduceDIte]; split_ifs <;> simp
    refine pairWronskian_eq_zero_of_solo_direct_lower 1 uR (hR1d uR) (hR2d uR)
      (directEvalNoY 2 Q2')
      (directEvalWithY_ne_zero hQ2'd (fun j' _ ↦ hQ2'y j') (by
        rw [evalZeroVar_eq_self_of_notMem (hQ2'y 0), pderiv_eq_zero_of_notMem_vars (hQ2'y 0), mul_zero, add_zero]
        exact hQ2'ne))
      (fun a ↦ eval a (directEvalNoY 2 Q2')) (fun a ↦ eval a (directEvalNoY 2 Q1'))
      (fun a haG ↦ haG)
      (hQ'_ind Q2' hQ2'y (hQd' vQ (by simp)).2)
      (hQ'_ind Q1' hQ1'y (hQd' vQ (by simp)).1)
      (fun a _ ↦ by
        have h0 := congrArg (MvPolynomial.eval a) hrel'
        simp only [map_mul, eval_rename] at h0; exact h0)
  -- Helper: killing `u` in `R` (with `L₁.u = U₂.v`) immediately kills `v` in `Q` via `hRQ_red`!
  have hR_to_Q_kill (uR vQ : NonTop4) (hvQ_lt : Cube.weight (Fin.insertNth 2 true vQ.1) < 4)
      (hmatch : (⟨Fin.insertNth 2 true vQ.1, hvQ_lt⟩ : InitialVertex 4) = lowerInitSub 1 uR)
      (hWR : pairWronskian R1 R2 uR = 0) :
      pairWronskian Q1 Q2 vQ = 0 := by
    obtain ⟨R1', R2', hR1'd, hR2'd, hR2'ne, hR1'sub, hR2'sub, hRd', hRr'⟩ :=
      exists_reduced_ratio_of_dead_vars hR1d hR2d hR2ne [uR]
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hWR)
    have hrel' : rename (lowerInitSub 1) R1' * directEvalNoY 2 Q2 =
        rename (lowerInitSub 1) R2' * directEvalNoY 2 Q1 := by
      have hfac : rename (lowerInitSub 1) R2 *
          (rename (lowerInitSub 1) R1' * directEvalNoY 2 Q2 -
           rename (lowerInitSub 1) R2' * directEvalNoY 2 Q1) = 0 := by
        have hr' := congrArg (rename (lowerInitSub 1)) hRr'
        simp only [map_mul] at hr'
        linear_combination rename (lowerInitSub 1) R2' * hRQ_red - directEvalNoY 2 Q2 * hr'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (rename_lowerInitSub_ne_zero 1 hR2ne))
    refine pairWronskian_eq_zero_of_solo_direct_upper hb.cand 2 (lowerInitSub 1 uR) vQ hvQ_lt hmatch
      (hQ1d vQ) (hQ2d vQ)
      (fun m _ hmem ↦ by
        exfalso; rcases upSlot_mem_w3Sub 2 m with h0 | h1 | h2 | h3
        · rw [h0] at hmem; exact hQ1y 0 hmem
        · rw [h1] at hmem; exact hQ1y 1 hmem
        · rw [h2] at hmem; exact hQ1y 2 hmem
        · rw [h3] at hmem; exact hQ1y 3 hmem)
      (fun m _ hmem ↦ by
        exfalso; rcases upSlot_mem_w3Sub 2 m with h0 | h1 | h2 | h3
        · rw [h0] at hmem; exact hQ2y 0 hmem
        · rw [h1] at hmem; exact hQ2y 1 hmem
        · rw [h2] at hmem; exact hQ2y 2 hmem
        · rw [h3] at hmem; exact hQ2y 3 hmem)
      (rename (lowerInitSub 1) R2') (rename_lowerInitSub_ne_zero 1 hR2'ne)
      (fun a ↦ eval (a ∘ lowerInitSub 1) R2') (fun a ↦ eval (a ∘ lowerInitSub 1) R1')
      (fun a haG _ ↦ by simpa [eval_rename] using haG)
      (fun a t ↦ eval_update_lower_indep_of_notMem 1 (lowerInitSub 1 uR) uR rfl R2' (hRd' uR (by simp)).2 a t)
      (fun a t ↦ eval_update_lower_indep_of_notMem 1 (lowerInitSub 1 uR) uR rfl R1' (hRd' uR (by simp)).1 a t)
      (fun a _ _ ↦ by
        have h0 := congrArg (MvPolynomial.eval a) hrel'
        simp only [map_mul, eval_rename, eval_directEvalNoY (P := P) hQ1y a,
          eval_directEvalNoY (P := P) hQ2y a] at h0
        linear_combination -h0)
  -- Step 3: From `hAlt3`, kill `{u1, w01, w13, y2}` in `R` (leaving only `{w12, y3}` in `R`)!
  have hR_step3 : pairWronskian R1 R2 u1SubB = 0 ∧ pairWronskian R1 R2 w01SubB = 0 ∧
      pairWronskian R1 R2 w13SubB = 0 ∧ pairWronskian R1 R2 (w3Sub 2) = 0 := by
    rcases hAlt3 with hE3 | hR3
    · -- `(E₃)` holds → `Q(U₂) = Q(U₃)` (direct-only) kills `{b, u0, u3, w03}` in `Q` → kills `{u1, w01, w13, y2}` in `R`!
      have hQ23 (a : InitialData 4 K) (haG : eval a (rename (lowerInitSub 1) (AllZeroHyp.B1 P) *
          clearedUpperEval P 3 (A001 P) * clearedUpperEval34 P 2 (A001 P)) ≠ 0)
          (haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) :
          eval (upperProf P a 2) Q1 * eval (upperProf P a 3) Q2 =
            eval (upperProf P a 3) Q1 * eval (upperProf P a 2) Q2 := by
        simp only [map_mul, eval_rename, mul_ne_zero_iff] at haG
        obtain ⟨⟨hB1_1, hcl3⟩, hcl2⟩ := haG
        rw [eval_clearedUpperEval 3 hb.A001_deg a (fun k _ ↦ haA k)] at hcl3
        rw [eval_clearedUpperEval34 (by decide) (by decide) hb.A001_deg hb.A001_dead.1 hb.A001_dead.2.1 a (haA 3) (haA 4)] at hcl2
        have h0_2 := hE2_ev a (haA 3) (haA 4)
        have h0_3 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 3) (A010 P) =
            eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 3) (A001 P) := by
          have h0 := congrArg (MvPolynomial.eval a) hE3
          simp only [map_mul, eval_rename,
            eval_clearedUpperEval 3 hb.A010_deg a (fun k _ ↦ haA k),
            eval_clearedUpperEval 3 hb.A001_deg a (fun k _ ↦ haA k)] at h0
          have hpne : (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
          have hfac : (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
              (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 3) (A010 P) -
               eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 3) (A001 P)) = 0 := by
            linear_combination h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpne)
        have hQ23_raw : eval (upperProf P a 2) (A010 P) * eval (upperProf P a 3) (A001 P) =
            eval (upperProf P a 3) (A010 P) * eval (upperProf P a 2) (A001 P) := by
          have hfac : eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) *
              (eval (upperProf P a 2) (A010 P) * eval (upperProf P a 3) (A001 P) -
               eval (upperProf P a 3) (A010 P) * eval (upperProf P a 2) (A001 P)) = 0 := by
            linear_combination eval (upperProf P a 2) (A010 P) * (-h0_3) +
              eval (upperProf P a 3) (A010 P) * h0_2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hB1_1)
        have hr2 := congrArg (MvPolynomial.eval (upperProf P a 2)) hQrel
        have hr3 := congrArg (MvPolynomial.eval (upperProf P a 3)) hQrel
        simp only [map_mul] at hr2 hr3
        have hfac : eval (upperProf P a 2) (A001 P) * eval (upperProf P a 3) (A001 P) *
            (eval (upperProf P a 2) Q1 * eval (upperProf P a 3) Q2 -
             eval (upperProf P a 3) Q1 * eval (upperProf P a 2) Q2) = 0 := by
          linear_combination eval (upperProf P a 2) Q2 * eval (upperProf P a 3) Q2 * hQ23_raw -
            eval (upperProf P a 3) (A001 P) * eval (upperProf P a 3) Q2 * hr2 +
            eval (upperProf P a 2) (A001 P) * eval (upperProf P a 2) Q2 * hr3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (right_ne_zero_of_mul hcl2) (right_ne_zero_of_mul hcl3)))
      have hG23_ne : rename (lowerInitSub 1) (AllZeroHyp.B1 P) *
          clearedUpperEval P 3 (A001 P) * clearedUpperEval34 P 2 (A001 P) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.B1_ne)
          (clearedUpperEval_ne_zero hb.cand 3 hb.A001_deg hA001))
          (clearedUpperEval34_ne_zero hb.cand (by decide) (by decide) hb.A001_deg hA001
            hb.A001_dead.1 hb.A001_dead.2.1)
      have hkillQ (v : NonTop4) (hv_lt : Cube.weight (Fin.insertNth 2 true v.1) < 4)
          (hv3 : (Fin.insertNth (α := fun _ ↦ Bool) 2 true v.1) 3 = false) :
          pairWronskian Q1 Q2 v = 0 :=
        pairWronskian_eq_zero_of_direct_upper_eq hb.cand (by decide : (2 : Fin 5) ≠ 3)
          hQ1d hQ2d hQ2ne hQ1y hQ2y _ hG23_ne hQ23 hv_lt hv3
      exact ⟨hQ_to_R_kill bSubB u1SubB (by decide) (by decide) (hkillQ bSubB (by decide) (by decide)),
             hQ_to_R_kill u0SubB w01SubB (by decide) (by decide) (hkillQ u0SubB (by decide) (by decide)),
             hQ_to_R_kill u3SubB w13SubB (by decide) (by decide) (hkillQ u3SubB (by decide) (by decide)),
             hQ_to_R_kill w03SubB (w3Sub 2) (by decide) (by decide) (hkillQ w03SubB (by decide) (by decide))⟩
    · -- `(R₃)` holds → `R(U₁) = R(U₃)`!
      have hR13_ev (a : InitialData 4 K)
          (haG : eval a (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
            clearedUpperEval P 3 (A010 P)) ≠ 0)
          (haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) :
          eval (upperProf P a 1) R1 * eval (upperProf P a 3) R2 =
            eval (upperProf P a 3) R1 * eval (upperProf P a 1) R2 := by
        simp only [map_mul, mul_ne_zero_iff] at haG
        obtain ⟨⟨hclA0, hcl1⟩, hcl3⟩ := haG
        rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hclA0
        rw [eval_clearedUpperEval 1 hb.A010_deg a (fun k _ ↦ haA k)] at hcl1
        rw [eval_clearedUpperEval 3 hb.A010_deg a (fun k _ ↦ haA k)] at hcl3
        have h0 := congrArg (MvPolynomial.eval a) hR3
        simp only [map_mul,
          eval_clearedUpperEval 1 hb.B1_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 hb.A010_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 hb.B110_deg a (fun k _ ↦ haA k)] at h0
        have hp1 : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
        have hp3 : (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
        have hR3_raw : eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a 3) (A010 P) =
            eval (upperProf P a 3) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P) := by
          have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
              (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
              (eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a 3) (A010 P) -
               eval (upperProf P a 3) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P)) = 0 := by
            linear_combination h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1 hp3))
        have hBA1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hBA_eq
        have hr1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrel
        have hr3 := congrArg (MvPolynomial.eval (upperProf P a 3)) hRrel
        simp only [map_mul] at hBA1 hr1 hr3
        have h13 : eval (upperProf P a 1) (B110 P) * eval (upperProf P a 3) (A010 P) =
            eval (upperProf P a 3) (B110 P) * eval (upperProf P a 1) (A010 P) := by
          have hfac : eval (upperProf P a 1) (AllZeroHyp.A0 P) *
              (eval (upperProf P a 1) (B110 P) * eval (upperProf P a 3) (A010 P) -
               eval (upperProf P a 3) (B110 P) * eval (upperProf P a 1) (A010 P)) = 0 := by
            linear_combination eval (upperProf P a 1) (A010 P) * hR3_raw -
              eval (upperProf P a 3) (A010 P) * hBA1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (right_ne_zero_of_mul hclA0))
        have hfac : eval (upperProf P a 1) (A010 P) * eval (upperProf P a 3) (A010 P) *
            (eval (upperProf P a 1) R1 * eval (upperProf P a 3) R2 -
             eval (upperProf P a 3) R1 * eval (upperProf P a 1) R2) = 0 := by
          linear_combination eval (upperProf P a 1) R2 * eval (upperProf P a 3) R2 * h13 -
            eval (upperProf P a 3) (A010 P) * eval (upperProf P a 3) R2 * hr1 +
            eval (upperProf P a 1) (A010 P) * eval (upperProf P a 1) R2 * hr3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (right_ne_zero_of_mul hcl1) (right_ne_zero_of_mul hcl3)))
      have hG13_ne : clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
          clearedUpperEval P 3 (A010 P) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne)
          (clearedUpperEval_ne_zero hb.cand 1 hb.A010_deg hA010))
          (clearedUpperEval_ne_zero hb.cand 3 hb.A010_deg hA010)
      -- First kill `W_{y2}(R1, R2) = 0` via `w0V = L₂.w₂₃` (moves only `Z₂ = U₃.y₂`)!
      have hWy2_R : pairWronskian R1 R2 (w3Sub 2) = 0 := by
        rw [← show upSlot 3 2 = w3Sub 2 by decide]
        refine pairWronskian_eq_zero_of_solo_solved_upper hb.cand 3 2 (by decide) w0V w23SubB (by decide)
          (hR1d _) (hR2d _)
          (fun u hu hw heq ↦ hR1_dead_init u3SubB (by decide)
            (Subtype.ext (insertNth_bool_injective 3 true (congrArg Subtype.val
              (heq.trans (by decide : (⟨Fin.insertNth 3 true u3SubB.1, by decide⟩ : InitialVertex 4) = w0V).symm))) ▸ hu))
          (fun u hu hw heq ↦ hR2_dead_init u3SubB (by decide)
            (Subtype.ext (insertNth_bool_injective 3 true (congrArg Subtype.val
              (heq.trans (by decide : (⟨Fin.insertNth 3 true u3SubB.1, by decide⟩ : InitialVertex 4) = w0V).symm))) ▸ hu))
          (fun m hm3 hm2 hmem ↦ by
            have hm : m = 0 ∨ m = 1 ∨ m = 4 := by fin_cases m <;> simp_all
            rcases hm with rfl | rfl | rfl
            · exfalso; rw [show upSlot 3 0 = w3Sub 0 by decide] at hmem; exact hR1_dead_init (w3Sub 0) (by decide) hmem
            · exfalso; rw [show upSlot 3 1 = w3Sub 1 by decide] at hmem; exact hR1_dead_init (w3Sub 1) (by decide) hmem
            · decide)
          (fun m hm3 hm2 hmem ↦ by
            have hm : m = 0 ∨ m = 1 ∨ m = 4 := by fin_cases m <;> simp_all
            rcases hm with rfl | rfl | rfl
            · exfalso; rw [show upSlot 3 0 = w3Sub 0 by decide] at hmem; exact hR2_dead_init (w3Sub 0) (by decide) hmem
            · exfalso; rw [show upSlot 3 1 = w3Sub 1 by decide] at hmem; exact hR2_dead_init (w3Sub 1) (by decide) hmem
            · decide)
          (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
            clearedUpperEval P 3 (A010 P) * clearedUpperEval P 1 R2)
          (mul_ne_zero hG13_ne (clearedUpperEval_ne_zero hb.cand 1 hR2d hR2ne))
          (fun a ↦ eval (upperProf P a 1) R2) (fun a ↦ eval (upperProf P a 1) R1)
          (fun a haG haA ↦ by
            rw [map_mul] at haG; have hcl := right_ne_zero_of_mul haG
            rw [eval_clearedUpperEval 1 hR2d a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
          (fun a t ↦ eval_upperProf_update_indep hMA 1 w0V R2
            (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : w0V.1 1 = false) u hw heq)
            (fun m hm1 hmem ↦ by
              have hm : m = 0 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp_all
              rcases hm with rfl | rfl | rfl | rfl
              · exfalso; rw [show upSlot 1 0 = w3Sub 0 by decide] at hmem; exact hR2_dead_init (w3Sub 0) (by decide) hmem
              · exfalso; rw [show upSlot 1 2 = w3Sub 1 by decide] at hmem; exact hR2_dead_init (w3Sub 1) (by decide) hmem
              · decide
              · decide) a t)
          (fun a t ↦ eval_upperProf_update_indep hMA 1 w0V R1
            (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : w0V.1 1 = false) u hw heq)
            (fun m hm1 hmem ↦ by
              have hm : m = 0 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp_all
              rcases hm with rfl | rfl | rfl | rfl
              · exfalso; rw [show upSlot 1 0 = w3Sub 0 by decide] at hmem; exact hR1_dead_init (w3Sub 0) (by decide) hmem
              · exfalso; rw [show upSlot 1 2 = w3Sub 1 by decide] at hmem; exact hR1_dead_init (w3Sub 1) (by decide) hmem
              · decide
              · decide) a t)
          (fun a haG haA ↦ by
            rw [map_mul] at haG; linear_combination -(hR13_ev a (left_ne_zero_of_mul haG) haA))
      -- Strip `y₂` from `(R1, R2)` → `(R1', R2')` dead in `y₀, y₁, y₂`, then sweep `Z₄` via `pairWronskian_eq_zero_of_upper_eq_shared_y`!
      obtain ⟨R1', R2', hR1'd, hR2'd, hR2'ne, hR1'sub, hR2'sub, hRd', hRr'⟩ :=
        exists_reduced_ratio_of_dead_vars hR1d hR2d hR2ne [w3Sub 2]
          (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hWy2_R)
      have hR1'y : ∀ j' : Fin 4, j' ≠ 3 → w3Sub j' ∉ R1'.vars := fun j' hj' ↦ by
        fin_cases j'
        · exact fun hm ↦ hR1_dead_init (w3Sub 0) (by decide) (hR1'sub hm)
        · exact fun hm ↦ hR1_dead_init (w3Sub 1) (by decide) (hR1'sub hm)
        · exact (hRd' (w3Sub 2) (by simp)).1
        · exact absurd rfl hj'
      have hR2'y : ∀ j' : Fin 4, j' ≠ 3 → w3Sub j' ∉ R2'.vars := fun j' hj' ↦ by
        fin_cases j'
        · exact fun hm ↦ hR2_dead_init (w3Sub 0) (by decide) (hR2'sub hm)
        · exact fun hm ↦ hR2_dead_init (w3Sub 1) (by decide) (hR2'sub hm)
        · exact (hRd' (w3Sub 2) (by simp)).2
        · exact absurd rfl hj'
      have hkillR' (v : NonTop4) (hv_lt : Cube.weight (Fin.insertNth 1 true v.1) < 4)
          (hv3 : (Fin.insertNth (α := fun _ ↦ Bool) 1 true v.1) 3 = false) :
          pairWronskian R1 R2 v = 0 := by
        have hW' : pairWronskian R1' R2' v = 0 :=
          pairWronskian_eq_zero_of_upper_eq_shared_y hb.cand (by decide : (1 : Fin 5) ≠ 3)
            (by decide : (4 : Fin 5) ≠ 1) (by decide : (4 : Fin 5) ≠ 3)
            (by decide : upSlot 1 4 = w3Sub 3) (by decide : upSlot 3 4 = w3Sub 3)
            hR1'd hR2'd hR2'ne hR1'y hR2'y
            (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
              clearedUpperEval P 3 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 3 R2)
            (mul_ne_zero (mul_ne_zero hG13_ne (clearedUpperEval_ne_zero hb.cand 1 hR2d hR2ne))
              (clearedUpperEval_ne_zero hb.cand 3 hR2d hR2ne))
            (fun a haG haA ↦ by
              simp only [map_mul, mul_ne_zero_iff] at haG
              obtain ⟨⟨ha13, hclR1⟩, hclR3⟩ := haG
              rw [eval_clearedUpperEval 1 hR2d a (fun k _ ↦ haA k)] at hclR1
              rw [eval_clearedUpperEval 3 hR2d a (fun k _ ↦ haA k)] at hclR3
              have h0 := hR13_ev a (by simp only [map_mul, mul_ne_zero_iff]; exact ha13) haA
              have hr1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRr'
              have hr3 := congrArg (MvPolynomial.eval (upperProf P a 3)) hRr'
              simp only [map_mul] at hr1 hr3
              have hfac : eval (upperProf P a 1) R2 * eval (upperProf P a 3) R2 *
                  (eval (upperProf P a 1) R1' * eval (upperProf P a 3) R2' -
                   eval (upperProf P a 3) R1' * eval (upperProf P a 1) R2') = 0 := by
                linear_combination eval (upperProf P a 1) R2' * eval (upperProf P a 3) R2' * h0 -
                  eval (upperProf P a 3) R2 * eval (upperProf P a 3) R2' * hr1 +
                  eval (upperProf P a 1) R2 * eval (upperProf P a 1) R2' * hr3
              exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
                (mul_ne_zero (right_ne_zero_of_mul hclR1) (right_ne_zero_of_mul hclR3))))
            hv_lt hv3
        -- Transfer `pairWronskian R1' R2' v = 0` back to `pairWronskian R1 R2 v = 0` via `R1 * R2' = R1' * R2`!
        have hpd := congrArg (pderiv v) hRr'
        simp only [Derivation.leibniz, smul_eq_mul] at hpd
        have hfac : R2' ^ 2 * pairWronskian R1 R2 v = 0 := by
          unfold pairWronskian at hW' ⊢
          linear_combination R2 * R2' * hpd - (R2 * pderiv v R2' + R2' * pderiv v R2) * hRr' + R2 ^ 2 * hW'
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hR2'ne)
      exact ⟨hkillR' u1SubB (by decide) (by decide), hkillR' w01SubB (by decide) (by decide),
             hkillR' w13SubB (by decide) (by decide), hWy2_R⟩
  -- Strip `{u1, w01, w13, y2}` from `R` → `(R1s, R2s)` depending ONLY on `{w12, y3}`!
  obtain ⟨R1s, R2s, hR1sd, hR2sd, hR2sne, hR1ssub, hR2ssub, hRds, hRrs⟩ :=
    exists_reduced_ratio_of_dead_vars hR1d hR2d hR2ne [u1SubB, w01SubB, w13SubB, w3Sub 2]
      (fun v hv ↦ by
        rcases (by simpa using hv : v = u1SubB ∨ v = w01SubB ∨ v = w13SubB ∨ v = w3Sub 2)
          with rfl | rfl | rfl | rfl
        · exact hR_step3.1
        · exact hR_step3.2.1
        · exact hR_step3.2.2.1
        · exact hR_step3.2.2.2)
  have hR1s_only : ∀ v : NonTop4, v ≠ w12SubB → v ≠ w3Sub 3 → v ∉ R1s.vars := fun v hv1 hv2 hm ↦ by
    by_cases hmem : v ∈ ([u1SubB, w01SubB, w12SubB, w13SubB, w3Sub 2, w3Sub 3] : List NonTop4)
    · rcases (by simpa using hmem : v = u1SubB ∨ v = w01SubB ∨ v = w12SubB ∨ v = w13SubB ∨ v = w3Sub 2 ∨ v = w3Sub 3)
        with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hRds u1SubB (by simp)).1 hm
      · exact (hRds w01SubB (by simp)).1 hm
      · exact hv1 rfl
      · exact (hRds w13SubB (by simp)).1 hm
      · exact (hRds (w3Sub 2) (by simp)).1 hm
      · exact hv2 rfl
    · exact hR1_dead_init v hmem (hR1ssub hm)
  have hR2s_only : ∀ v : NonTop4, v ≠ w12SubB → v ≠ w3Sub 3 → v ∉ R2s.vars := fun v hv1 hv2 hm ↦ by
    by_cases hmem : v ∈ ([u1SubB, w01SubB, w12SubB, w13SubB, w3Sub 2, w3Sub 3] : List NonTop4)
    · rcases (by simpa using hmem : v = u1SubB ∨ v = w01SubB ∨ v = w12SubB ∨ v = w13SubB ∨ v = w3Sub 2 ∨ v = w3Sub 3)
        with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hRds u1SubB (by simp)).2 hm
      · exact (hRds w01SubB (by simp)).2 hm
      · exact hv1 rfl
      · exact (hRds w13SubB (by simp)).2 hm
      · exact (hRds (w3Sub 2) (by simp)).2 hm
      · exact hv2 rfl
    · exact hR2_dead_init v hmem (hR2ssub hm)
  -- Step 4: Inspect `hAlt4` to kill BOTH `w12` and `y3` in `(R1s, R2s)`!
  have hR_step4 : pairWronskian R1s R2s w12SubB = 0 ∧ pairWronskian R1s R2s (w3Sub 3) = 0 := by
    rcases hAlt4 with hE4 | hR4
    · -- `(E₄)` → `Q(U₂) = Q(U₄)` kills `{u2, w02}` in `Q` → kills `{w12, y3}` in `R` → kills `{w12, y3}` in `(R1s, R2s)`!
      have hQ24 (a : InitialData 4 K) (haG : eval a (rename (lowerInitSub 1) (AllZeroHyp.B1 P) *
          clearedUpperEval P 4 (A001 P) * clearedUpperEval34 P 2 (A001 P)) ≠ 0)
          (haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) :
          eval (upperProf P a 2) Q1 * eval (upperProf P a 4) Q2 =
            eval (upperProf P a 4) Q1 * eval (upperProf P a 2) Q2 := by
        simp only [map_mul, eval_rename, mul_ne_zero_iff] at haG
        obtain ⟨⟨hB1_1, hcl4⟩, hcl2⟩ := haG
        rw [eval_clearedUpperEval 4 hb.A001_deg a (fun k _ ↦ haA k)] at hcl4
        rw [eval_clearedUpperEval34 (by decide) (by decide) hb.A001_deg hb.A001_dead.1 hb.A001_dead.2.1 a (haA 3) (haA 4)] at hcl2
        have h0_2 := hE2_ev a (haA 3) (haA 4)
        have h0_4 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 4) (A010 P) =
            eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 4) (A001 P) := by
          have h0 := congrArg (MvPolynomial.eval a) hE4
          simp only [map_mul, eval_rename,
            eval_clearedUpperEval 4 hb.A010_deg a (fun k _ ↦ haA k),
            eval_clearedUpperEval 4 hb.A001_deg a (fun k _ ↦ haA k)] at h0
          have hpne : (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
          have hfac : (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
              (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 4) (A010 P) -
               eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 4) (A001 P)) = 0 := by
            linear_combination h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpne)
        have hQ24_raw : eval (upperProf P a 2) (A010 P) * eval (upperProf P a 4) (A001 P) =
            eval (upperProf P a 4) (A010 P) * eval (upperProf P a 2) (A001 P) := by
          have hfac : eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) *
              (eval (upperProf P a 2) (A010 P) * eval (upperProf P a 4) (A001 P) -
               eval (upperProf P a 4) (A010 P) * eval (upperProf P a 2) (A001 P)) = 0 := by
            linear_combination eval (upperProf P a 2) (A010 P) * (-h0_4) +
              eval (upperProf P a 4) (A010 P) * h0_2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hB1_1)
        have hr2 := congrArg (MvPolynomial.eval (upperProf P a 2)) hQrel
        have hr4 := congrArg (MvPolynomial.eval (upperProf P a 4)) hQrel
        simp only [map_mul] at hr2 hr4
        have hfac : eval (upperProf P a 2) (A001 P) * eval (upperProf P a 4) (A001 P) *
            (eval (upperProf P a 2) Q1 * eval (upperProf P a 4) Q2 -
             eval (upperProf P a 4) Q1 * eval (upperProf P a 2) Q2) = 0 := by
          linear_combination eval (upperProf P a 2) Q2 * eval (upperProf P a 4) Q2 * hQ24_raw -
            eval (upperProf P a 4) (A001 P) * eval (upperProf P a 4) Q2 * hr2 +
            eval (upperProf P a 2) (A001 P) * eval (upperProf P a 2) Q2 * hr4
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (right_ne_zero_of_mul hcl2) (right_ne_zero_of_mul hcl4)))
      have hG24_ne : rename (lowerInitSub 1) (AllZeroHyp.B1 P) *
          clearedUpperEval P 4 (A001 P) * clearedUpperEval34 P 2 (A001 P) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.B1_ne)
          (clearedUpperEval_ne_zero hb.cand 4 hb.A001_deg hA001))
          (clearedUpperEval34_ne_zero hb.cand (by decide) (by decide) hb.A001_deg hA001
            hb.A001_dead.1 hb.A001_dead.2.1)
      have hkillR_to_s (v : NonTop4) (hW : pairWronskian R1 R2 v = 0) : pairWronskian R1s R2s v = 0 := by
        have hpd := congrArg (pderiv v) hRrs
        simp only [Derivation.leibniz, smul_eq_mul] at hpd
        have hfac : R2 ^ 2 * pairWronskian R1s R2s v = 0 := by
          unfold pairWronskian at hW ⊢
          linear_combination -R2 * R2s * hpd + (R2 * pderiv v R2s + R2s * pderiv v R2) * hRrs + R2s ^ 2 * hW
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hR2ne)
      exact ⟨hkillR_to_s w12SubB (hQ_to_R_kill u2SubB w12SubB (by decide) (by decide)
          (pairWronskian_eq_zero_of_direct_upper_eq hb.cand (by decide : (2 : Fin 5) ≠ 4)
            hQ1d hQ2d hQ2ne hQ1y hQ2y _ hG24_ne hQ24 (by decide) (by decide))),
        hkillR_to_s (w3Sub 3) (hQ_to_R_kill w02SubB (w3Sub 3) (by decide) (by decide)
          (pairWronskian_eq_zero_of_direct_upper_eq hb.cand (by decide : (2 : Fin 5) ≠ 4)
            hQ1d hQ2d hQ2ne hQ1y hQ2y _ hG24_ne hQ24 (by decide) (by decide)))⟩
    · -- `(R₄)` → `R1s(U₁) R2s(U₄) = R1s(U₄) R2s(U₁)` on `{w12, y3}`!
      have hR14_ev (a : InitialData 4 K)
          (haG : eval a (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
            clearedUpperEval P 4 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 4 R2) ≠ 0)
          (haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) :
          eval (upperProf P a 1) R1s * eval (upperProf P a 4) R2s =
            eval (upperProf P a 4) R1s * eval (upperProf P a 1) R2s := by
        simp only [map_mul, mul_ne_zero_iff] at haG
        obtain ⟨⟨⟨⟨hclA0, hcl1⟩, hcl4⟩, hclR1⟩, hclR4⟩ := haG
        rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hclA0
        rw [eval_clearedUpperEval 1 hb.A010_deg a (fun k _ ↦ haA k)] at hcl1
        rw [eval_clearedUpperEval 4 hb.A010_deg a (fun k _ ↦ haA k)] at hcl4
        rw [eval_clearedUpperEval 1 hR2d a (fun k _ ↦ haA k)] at hclR1
        rw [eval_clearedUpperEval 4 hR2d a (fun k _ ↦ haA k)] at hclR4
        have h0 := congrArg (MvPolynomial.eval a) hR4
        simp only [map_mul,
          eval_clearedUpperEval 1 hb.B1_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 4 hb.A010_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 4 hb.B110_deg a (fun k _ ↦ haA k)] at h0
        have hp1 : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
        have hp4 : (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
        have hR4_raw : eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a 4) (A010 P) =
            eval (upperProf P a 4) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P) := by
          have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
              (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
              (eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a 4) (A010 P) -
               eval (upperProf P a 4) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P)) = 0 := by
            linear_combination h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1 hp4))
        have hBA1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hBA_eq
        have hr1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrel
        have hr4 := congrArg (MvPolynomial.eval (upperProf P a 4)) hRrel
        have hrs1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrs
        have hrs4 := congrArg (MvPolynomial.eval (upperProf P a 4)) hRrs
        simp only [map_mul] at hBA1 hr1 hr4 hrs1 hrs4
        have h14 : eval (upperProf P a 1) (B110 P) * eval (upperProf P a 4) (A010 P) =
            eval (upperProf P a 4) (B110 P) * eval (upperProf P a 1) (A010 P) := by
          have hfac : eval (upperProf P a 1) (AllZeroHyp.A0 P) *
              (eval (upperProf P a 1) (B110 P) * eval (upperProf P a 4) (A010 P) -
               eval (upperProf P a 4) (B110 P) * eval (upperProf P a 1) (A010 P)) = 0 := by
            linear_combination eval (upperProf P a 1) (A010 P) * hR4_raw -
              eval (upperProf P a 4) (A010 P) * hBA1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (right_ne_zero_of_mul hclA0))
        have hR14 : eval (upperProf P a 1) R1 * eval (upperProf P a 4) R2 =
            eval (upperProf P a 4) R1 * eval (upperProf P a 1) R2 := by
          have hfac : eval (upperProf P a 1) (A010 P) * eval (upperProf P a 4) (A010 P) *
              (eval (upperProf P a 1) R1 * eval (upperProf P a 4) R2 -
               eval (upperProf P a 4) R1 * eval (upperProf P a 1) R2) = 0 := by
            linear_combination eval (upperProf P a 1) R2 * eval (upperProf P a 4) R2 * h14 -
              eval (upperProf P a 4) (A010 P) * eval (upperProf P a 4) R2 * hr1 +
              eval (upperProf P a 1) (A010 P) * eval (upperProf P a 1) R2 * hr4
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
            (mul_ne_zero (right_ne_zero_of_mul hcl1) (right_ne_zero_of_mul hcl4)))
        have hfac : eval (upperProf P a 1) R2 * eval (upperProf P a 4) R2 *
            (eval (upperProf P a 1) R1s * eval (upperProf P a 4) R2s -
             eval (upperProf P a 4) R1s * eval (upperProf P a 1) R2s) = 0 := by
          linear_combination eval (upperProf P a 1) R2s * eval (upperProf P a 4) R2s * hR14 -
            eval (upperProf P a 4) R2 * eval (upperProf P a 4) R2s * hrs1 +
            eval (upperProf P a 1) R2 * eval (upperProf P a 1) R2s * hrs4
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (right_ne_zero_of_mul hclR1) (right_ne_zero_of_mul hclR4)))
      have hG14_ne : clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
          clearedUpperEval P 4 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 4 R2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne)
          (clearedUpperEval_ne_zero hb.cand 1 hb.A010_deg hA010))
          (clearedUpperEval_ne_zero hb.cand 4 hb.A010_deg hA010))
          (clearedUpperEval_ne_zero hb.cand 1 hR2d hR2ne))
          (clearedUpperEval_ne_zero hb.cand 4 hR2d hR2ne)
      -- Vary `L₄.u₃ = (0,0,0,1,0)` (bit 1 = 0, bit 3 = 1, bit 4 = 0, ≠ e03, e04) → moves ONLY `Z₄ = U₁.y₃`!
      let e4u3 : InitialVertex 4 := lowerInitSub 4 u3SubB
      have hWy3_Rs : pairWronskian R1s R2s (w3Sub 3) = 0 := by
        rw [← show upSlot 1 4 = w3Sub 3 by decide]
        refine pairWronskian_eq_zero_of_solo_solved_upper hb.cand 1 4 (by decide) e4u3 u3SubB rfl
          (hR1sd _) (hR2sd _)
          (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e4u3.1 1 = false) u hw heq)
          (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e4u3.1 1 = false) u hw heq)
          (fun m hm1 hm4 hmem ↦ by
            exfalso; have hm : m = 0 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp_all
            rcases hm with rfl | rfl | rfl
            · rw [show upSlot 1 0 = w3Sub 0 by decide] at hmem; exact hR1s_only (w3Sub 0) (by decide) (by decide) hmem
            · rw [show upSlot 1 2 = w3Sub 1 by decide] at hmem; exact hR1s_only (w3Sub 1) (by decide) (by decide) hmem
            · rw [show upSlot 1 3 = w3Sub 2 by decide] at hmem; exact hR1s_only (w3Sub 2) (by decide) (by decide) hmem)
          (fun m hm1 hm4 hmem ↦ by
            exfalso; have hm : m = 0 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp_all
            rcases hm with rfl | rfl | rfl
            · rw [show upSlot 1 0 = w3Sub 0 by decide] at hmem; exact hR2s_only (w3Sub 0) (by decide) (by decide) hmem
            · rw [show upSlot 1 2 = w3Sub 1 by decide] at hmem; exact hR2s_only (w3Sub 1) (by decide) (by decide) hmem
            · rw [show upSlot 1 3 = w3Sub 2 by decide] at hmem; exact hR2s_only (w3Sub 2) (by decide) (by decide) hmem)
          (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
            clearedUpperEval P 4 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 4 R2 *
            clearedUpperEval P 4 R2s)
          (mul_ne_zero hG14_ne (clearedUpperEval_ne_zero hb.cand 4 hR2sd hR2sne))
          (fun a ↦ eval (upperProf P a 4) R2s) (fun a ↦ eval (upperProf P a 4) R1s)
          (fun a haG haA ↦ by
            rw [map_mul] at haG; have hcl := right_ne_zero_of_mul haG
            rw [eval_clearedUpperEval 4 hR2sd a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
          (fun a t ↦ eval_upperProf_update_indep hMA 4 e4u3 R2s
            (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e4u3.1 4 = false) u hw heq)
            (fun m hm4 hmem ↦ by
              have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp_all
              rcases hm with rfl | rfl | rfl | rfl
              · exfalso; rw [show upSlot 4 0 = w3Sub 0 by decide] at hmem; exact hR2s_only (w3Sub 0) (by decide) (by decide) hmem
              · exfalso; rw [show upSlot 4 1 = w3Sub 1 by decide] at hmem; exact hR2s_only (w3Sub 1) (by decide) (by decide) hmem
              · exfalso; rw [show upSlot 4 2 = w3Sub 2 by decide] at hmem; exact hR2s_only (w3Sub 2) (by decide) (by decide) hmem
              · decide) a t)
          (fun a t ↦ eval_upperProf_update_indep hMA 4 e4u3 R1s
            (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e4u3.1 4 = false) u hw heq)
            (fun m hm4 hmem ↦ by
              have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp_all
              rcases hm with rfl | rfl | rfl | rfl
              · exfalso; rw [show upSlot 4 0 = w3Sub 0 by decide] at hmem; exact hR1s_only (w3Sub 0) (by decide) (by decide) hmem
              · exfalso; rw [show upSlot 4 1 = w3Sub 1 by decide] at hmem; exact hR1s_only (w3Sub 1) (by decide) (by decide) hmem
              · exfalso; rw [show upSlot 4 2 = w3Sub 2 by decide] at hmem; exact hR1s_only (w3Sub 2) (by decide) (by decide) hmem
              · decide) a t)
          (fun a haG haA ↦ by
            rw [map_mul] at haG; linear_combination hR14_ev a (left_ne_zero_of_mul haG) haA)
      -- Strip `y₃` from `(R1s, R2s)` → `(R1t, R2t)` depending ONLY on `w12`, then `U₁.w12 = e04 ≠ U₄.w12 = e03` kills `w12`!
      obtain ⟨R1t, R2t, hR1td, hR2td, hR2tne, hR1tsub, hR2tsub, hRdt, hRrt⟩ :=
        exists_reduced_ratio_of_dead_vars hR1sd hR2sd hR2sne [w3Sub 3]
          (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hWy3_Rs)
      have hR1ty : ∀ j : Fin 4, w3Sub j ∉ R1t.vars := fun j ↦ by
        fin_cases j
        · exact fun hm ↦ hR1s_only (w3Sub 0) (by decide) (by decide) (hR1tsub hm)
        · exact fun hm ↦ hR1s_only (w3Sub 1) (by decide) (by decide) (hR1tsub hm)
        · exact fun hm ↦ hR1s_only (w3Sub 2) (by decide) (by decide) (hR1tsub hm)
        · exact (hRdt (w3Sub 3) (by simp)).1
      have hR2ty : ∀ j : Fin 4, w3Sub j ∉ R2t.vars := fun j ↦ by
        fin_cases j
        · exact fun hm ↦ hR2s_only (w3Sub 0) (by decide) (by decide) (hR2tsub hm)
        · exact fun hm ↦ hR2s_only (w3Sub 1) (by decide) (by decide) (hR2tsub hm)
        · exact fun hm ↦ hR2s_only (w3Sub 2) (by decide) (by decide) (hR2tsub hm)
        · exact (hRdt (w3Sub 3) (by simp)).2
      have hWw12_t : pairWronskian R1t R2t w12SubB = 0 :=
        pairWronskian_eq_zero_of_direct_upper_eq hb.cand (by decide : (1 : Fin 5) ≠ 4)
          hR1td hR2td hR2tne hR1ty hR2ty
          (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
            clearedUpperEval P 4 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 4 R2 *
            clearedUpperEval P 1 R2s * clearedUpperEval P 4 R2s)
          (mul_ne_zero (mul_ne_zero hG14_ne (clearedUpperEval_ne_zero hb.cand 1 hR2sd hR2sne))
            (clearedUpperEval_ne_zero hb.cand 4 hR2sd hR2sne))
          (fun a haG haA ↦ by
            simp only [map_mul, mul_ne_zero_iff] at haG
            obtain ⟨⟨ha14, hcl1⟩, hcl4⟩ := haG
            rw [eval_clearedUpperEval 1 hR2sd a (fun k _ ↦ haA k)] at hcl1
            rw [eval_clearedUpperEval 4 hR2sd a (fun k _ ↦ haA k)] at hcl4
            have h0 := hR14_ev a (by simp only [map_mul, mul_ne_zero_iff]; exact ha14) haA
            have hr1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrt
            have hr4 := congrArg (MvPolynomial.eval (upperProf P a 4)) hRrt
            simp only [map_mul] at hr1 hr4
            have hfac : eval (upperProf P a 1) R2s * eval (upperProf P a 4) R2s *
                (eval (upperProf P a 1) R1t * eval (upperProf P a 4) R2t -
                 eval (upperProf P a 4) R1t * eval (upperProf P a 1) R2t) = 0 := by
              linear_combination eval (upperProf P a 1) R2t * eval (upperProf P a 4) R2t * h0 -
                eval (upperProf P a 4) R2s * eval (upperProf P a 4) R2t * hr1 +
                eval (upperProf P a 1) R2s * eval (upperProf P a 1) R2t * hr4
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
              (mul_ne_zero (right_ne_zero_of_mul hcl1) (right_ne_zero_of_mul hcl4))))
          (by decide) (by decide)
      have hWw12_s : pairWronskian R1s R2s w12SubB = 0 := by
        have hpd := congrArg (pderiv w12SubB) hRrt
        simp only [Derivation.leibniz, smul_eq_mul] at hpd
        have hfac : R2t ^ 2 * pairWronskian R1s R2s w12SubB = 0 := by
          unfold pairWronskian at hWw12_t ⊢
          linear_combination R2s * R2t * hpd - (R2s * pderiv w12SubB R2t + R2t * pderiv w12SubB R2s) * hRrt +
            R2s ^ 2 * hWw12_t
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hR2tne)
      exact ⟨hWw12_s, hWy3_Rs⟩
  -- All Wronskians of `(R1s, R2s)` vanish → `R1s = C c * R2s` → `B1 = C c * A0` → contradiction!
  have hWall : ∀ v : NonTop4, pairWronskian R1s R2s v = 0 := fun v ↦ by
    by_cases hv1 : v = w12SubB
    · subst hv1; exact hR_step4.1
    · by_cases hv2 : v = w3Sub 3
      · subst hv2; exact hR_step4.2
      · exact pairWronskian_eq_zero_of_notMem (hR1s_only v hv1 hv2) (hR2s_only v hv1 hv2)
  obtain ⟨c, hc⟩ := ratio_const_of_all_pairWronskian_zero hR1sd hR2sd hR2sne hWall
  have hB110_eq : B110 P = C c * A010 P := by
    have hfac1 : R2s * (R1 - C c * R2) = 0 := by linear_combination hRrs + R2 * hc
    have hR_eq : R1 = C c * R2 := sub_eq_zero.mp ((mul_eq_zero.mp hfac1).resolve_left hR2sne)
    have hfac2 : R2 * (B110 P - C c * A010 P) = 0 := by linear_combination hRrel + A010 P * hR_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac2).resolve_left hR2ne)
  have hB1_eq : AllZeroHyp.B1 P = C c * AllZeroHyp.A0 P := by
    have hfac : A010 P * (AllZeroHyp.B1 P - C c * AllZeroHyp.A0 P) = 0 := by
      linear_combination hBA_eq + AllZeroHyp.A0 P * hB110_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hA010)
  exact hb.not_B1_prop_A0 hB1_eq

set_option maxHeartbeats 2400000 in
/-- **Step 2 Case 2.2 Sub-step (b), `(E₃)`:** Under `A₀,₁₀, B₁,₁₀ ≠ 0`, `Δ₁ = 0`, `B₁ A₀,₁₀ = B₁,₁₀ A₀`,
and `(R₂)` (`R(U₁) = R(U₂)`), rule out `(E₃)` (`R(L₁) = Q(U₃)`). -/
private theorem step2_case22_not_E3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hA010 : A010 P ≠ 0) (hB110 : B110 P ≠ 0)
    (hBA_eq : AllZeroHyp.B1 P * A010 P = B110 P * AllZeroHyp.A0 P)
    (hR2 : clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P 2 (A010 P) =
      clearedUpperEval P 2 (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P))
    (hE3 : rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval P 3 (A010 P) =
      rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval P 3 (A001 P))
    (hAlt4 :
      (rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval P 4 (A010 P) =
        rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval P 4 (A001 P)) ∨
      (clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P 4 (A010 P) =
        clearedUpperEval P 4 (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P))) :
    False := by
  have hMA := hb.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  have hA001 : A001 P ≠ 0 := fun h0 ↦ by
    have hcl0 : clearedUpperEval P 3 (A001 P) = 0 := by
      rw [h0]; unfold clearedUpperEval; rw [MvPolynomial.support_zero, Finset.sum_empty]
    rw [hcl0, mul_zero] at hE3
    exact mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.hA0ne)
      (clearedUpperEval_ne_zero hb.cand 3 hb.A010_deg hA010) hE3
  have hE3_ev (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 3) (A010 P) =
        eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 3) (A001 P) := by
    have h0 := congrArg (MvPolynomial.eval a) hE3
    simp only [map_mul, eval_rename,
      eval_clearedUpperEval 3 hb.A010_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 3 hb.A001_deg a (fun k _ ↦ haA k)] at h0
    have hpne : (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
    have hfac : (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 3) (A010 P) -
         eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 3) (A001 P)) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpne)
  have hRQ_ev (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
      (haA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0) :
      eval (a ∘ lowerInitSub 1) (A010 P) * eval (upperProf P a 3) (A010 P) =
        eval (a ∘ lowerInitSub 1) (B110 P) * eval (upperProf P a 3) (A001 P) := by
    have h0 := hE3_ev a haA
    have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hBA_eq
    simp only [map_mul] at h1
    have hfac : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
        (eval (a ∘ lowerInitSub 1) (A010 P) * eval (upperProf P a 3) (A010 P) -
         eval (a ∘ lowerInitSub 1) (B110 P) * eval (upperProf P a 3) (A001 P)) = 0 := by
      linear_combination eval (a ∘ lowerInitSub 1) (A010 P) * h0 +
        eval (upperProf P a 3) (A001 P) * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haA0_1)
  -- 1. Kill `W_{y2}(A010, A001) = 0` via `e23V = L₂.y₂` and `W_{y3}(A010, A001) = 0` via `e34V = L₄.y₃`!
  have hWy2_Q : pairWronskian (A010 P) (A001 P) (w3Sub 2) = 0 := by
    rw [← show upSlot 3 2 = w3Sub 2 by decide]
    refine pairWronskian_eq_zero_of_solo_solved_upper hb.cand 3 2 (by decide) e23V (w3Sub 2) (by decide)
      (hb.A010_deg _) (hb.A001_deg _)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw heq)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw heq)
      (fun m hm3 hm2 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 3 0 = w3Sub 0 by decide] at hmem; exact hb.A010_dead.1 hmem
        · exfalso; rw [show upSlot 3 1 = w3Sub 1 by decide] at hmem; exact hb.A010_dead.2.1 hmem
        · decide)
      (fun m hm3 hm2 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 3 0 = w3Sub 0 by decide] at hmem; exact hb.A001_dead.1 hmem
        · exfalso; rw [show upSlot 3 1 = w3Sub 1 by decide] at hmem; exact hb.A001_dead.2.1 hmem
        · decide)
      (rename (lowerInitSub 1) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (A010 P))
      (mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.hA0ne) (rename_lowerInitSub_ne_zero 1 hA010))
      (fun a ↦ eval (a ∘ lowerInitSub 1) (A010 P)) (fun a ↦ eval (a ∘ lowerInitSub 1) (B110 P))
      (fun a haG _ ↦ by simp only [map_mul, eval_rename] at haG; exact right_ne_zero_of_mul haG)
      (fun a t ↦ eval_update_rename_lower_indep 1 e23V (by decide) a t _)
      (fun a t ↦ eval_update_rename_lower_indep 1 e23V (by decide) a t _)
      (fun a haG haA ↦ by
        simp only [map_mul, eval_rename] at haG
        linear_combination hRQ_ev a haA (left_ne_zero_of_mul haG))
  have hWy3_Q : pairWronskian (A010 P) (A001 P) (w3Sub 3) = 0 := by
    rw [← show upSlot 3 4 = w3Sub 3 by decide]
    refine pairWronskian_eq_zero_of_solo_solved_upper hb.cand 3 4 (by decide) e34V (w3Sub 3) (by decide)
      (hb.A010_deg _) (hb.A001_deg _)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e34V.1 3 = false) u hw heq)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e34V.1 3 = false) u hw heq)
      (fun m hm3 hm4 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 3 0 = w3Sub 0 by decide] at hmem; exact hb.A010_dead.1 hmem
        · exfalso; rw [show upSlot 3 1 = w3Sub 1 by decide] at hmem; exact hb.A010_dead.2.1 hmem
        · decide)
      (fun m hm3 hm4 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 3 0 = w3Sub 0 by decide] at hmem; exact hb.A001_dead.1 hmem
        · exfalso; rw [show upSlot 3 1 = w3Sub 1 by decide] at hmem; exact hb.A001_dead.2.1 hmem
        · decide)
      (rename (lowerInitSub 1) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (A010 P))
      (mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.hA0ne) (rename_lowerInitSub_ne_zero 1 hA010))
      (fun a ↦ eval (a ∘ lowerInitSub 1) (A010 P)) (fun a ↦ eval (a ∘ lowerInitSub 1) (B110 P))
      (fun a haG _ ↦ by simp only [map_mul, eval_rename] at haG; exact right_ne_zero_of_mul haG)
      (fun a t ↦ eval_update_rename_lower_indep 1 e34V (by decide) a t _)
      (fun a t ↦ eval_update_rename_lower_indep 1 e34V (by decide) a t _)
      (fun a haG haA ↦ by
        simp only [map_mul, eval_rename] at haG
        linear_combination hRQ_ev a haA (left_ne_zero_of_mul haG))
  obtain ⟨Q1, Q2, hQ1d, hQ2d, hQ2ne, hQ1sub, hQ2sub, hQdead, hQrel⟩ :=
    exists_reduced_ratio_of_dead_vars hb.A010_deg hb.A001_deg hA001 [w3Sub 2, w3Sub 3]
      (fun v hv ↦ by
        rcases (by simpa using hv : v = w3Sub 2 ∨ v = w3Sub 3) with rfl | rfl
        · exact hWy2_Q
        · exact hWy3_Q)
  have hQ1y : ∀ j : Fin 4, w3Sub j ∉ Q1.vars := fun j ↦ by
    fin_cases j
    · exact fun hm ↦ hb.A010_dead.1 (hQ1sub hm)
    · exact fun hm ↦ hb.A010_dead.2.1 (hQ1sub hm)
    · exact (hQdead (w3Sub 2) (by simp)).1
    · exact (hQdead (w3Sub 3) (by simp)).1
  have hQ2y : ∀ j : Fin 4, w3Sub j ∉ Q2.vars := fun j ↦ by
    fin_cases j
    · exact fun hm ↦ hb.A001_dead.1 (hQ2sub hm)
    · exact fun hm ↦ hb.A001_dead.2.1 (hQ2sub hm)
    · exact (hQdead (w3Sub 2) (by simp)).2
    · exact (hQdead (w3Sub 3) (by simp)).2
  have hL1_U3_poly :
      rename (lowerInitSub 1) (B110 P) * directEvalNoY 3 Q2 =
        rename (lowerInitSub 1) (A010 P) * directEvalNoY 3 Q1 := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (∏ m : Fin 5, lowerA4 (polyFn P) m) *
        rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval P 3 (A001 P))
      (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
        (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
        (clearedUpperEval_ne_zero hb.cand 3 hb.A001_deg hA001)) fun a haG ↦ ?_)
    simp only [map_mul, map_prod, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨haAprod, haA0_1⟩, hcl⟩ := haG
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp haAprod) m (Finset.mem_univ m)
    rw [eval_clearedUpperEval 3 hb.A001_deg a (fun k _ ↦ haA k)] at hcl
    have h0 := hRQ_ev a haA haA0_1
    have hrQ := congrArg (MvPolynomial.eval (upperProf P a 3)) hQrel
    simp only [map_mul] at hrQ
    simp only [map_sub, map_mul, eval_rename, eval_directEvalNoY (P := P) hQ1y a,
      eval_directEvalNoY (P := P) hQ2y a]
    have hfac : eval (upperProf P a 3) (A001 P) *
        (eval (a ∘ lowerInitSub 1) (B110 P) * eval (upperProf P a 3) Q2 -
         eval (a ∘ lowerInitSub 1) (A010 P) * eval (upperProf P a 3) Q1) = 0 := by
      linear_combination -eval (upperProf P a 3) Q2 * h0 + eval (a ∘ lowerInitSub 1) (A010 P) * hrQ
    exact (mul_eq_zero.mp hfac).resolve_left (right_ne_zero_of_mul hcl)
  -- 2. Every variable of `L₁` with bit 3 = false is killed in `R`, leaving ONLY `{u2, w02, w12, y3}`!
  have hWR_bit3 (v : NonTop4) (hv3 : (lowerInitSub 1 v).1 3 = false) :
      pairWronskian (B110 P) (A010 P) v = 0 :=
    pairWronskian_eq_zero_of_solo_direct_lower 1 v (hb.B110_deg v) (hb.A010_deg v)
      (directEvalNoY 3 Q2)
      (directEvalWithY_ne_zero hQ2d (fun j' _ ↦ hQ2y j') (by
        rw [evalZeroVar_eq_self_of_notMem (hQ2y 0), pderiv_eq_zero_of_notMem_vars (hQ2y 0), mul_zero, add_zero]
        exact hQ2ne))
      (fun a ↦ eval a (directEvalNoY 3 Q2)) (fun a ↦ eval a (directEvalNoY 3 Q1))
      (fun a haG ↦ haG)
      (fun a t ↦ eval_directEvalWithY_update_of_bit_false hv3 Q2 a 0 t)
      (fun a t ↦ eval_directEvalWithY_update_of_bit_false hv3 Q1 a 0 t)
      (fun a _ ↦ by
        have h0 := congrArg (MvPolynomial.eval a) hL1_U3_poly
        simp only [map_mul, eval_rename] at h0; exact h0)
  obtain ⟨R1, R2, hR1d, hR2d, hR2ne, hR1sub, hR2sub, hRdead, hRrel⟩ :=
    exists_reduced_ratio_of_dead_vars hb.B110_deg hb.A010_deg hA010
      [bSubB, u0SubB, u1SubB, u3SubB, w01SubB, w03SubB, w13SubB, w3Sub 2]
      (fun v hv ↦ by
        rcases (by simpa using hv : v = bSubB ∨ v = u0SubB ∨ v = u1SubB ∨ v = u3SubB ∨
            v = w01SubB ∨ v = w03SubB ∨ v = w13SubB ∨ v = w3Sub 2)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hWR_bit3 _ (by decide))
  have hR1_only4 : ∀ v : NonTop4, v ∉ ([u2SubB, w02SubB, w12SubB, w3Sub 3] : List NonTop4) → v ∉ R1.vars := by
    intro v hv hm
    have hdec : ∀ (b0 b1 b2 b3 : Bool),
        let w : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
        w ≠ top4V → w ≠ u2SubB.1 → w ≠ w02SubB.1 → w ≠ w12SubB.1 → w ≠ (w3Sub 3).1 →
        w = (w3Sub 0).1 ∨ w = (w3Sub 1).1 ∨ w = w23SubB.1 ∨
        w = bSubB.1 ∨ w = u0SubB.1 ∨ w = u1SubB.1 ∨ w = u3SubB.1 ∨
        w = w01SubB.1 ∨ w = w03SubB.1 ∨ w = w13SubB.1 ∨ w = (w3Sub 2).1 := by
      intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hv_eq : v.1 = fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3 := by
      ext i; fin_cases i <;> rfl
    have hne (x : NonTop4) (hx : x ∈ ([u2SubB, w02SubB, w12SubB, w3Sub 3] : List NonTop4)) :
        (fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3) ≠ x.1 :=
      fun h' ↦ hv (by rw [Subtype.ext (hv_eq.trans h')]; exact hx)
    rcases hdec (v.1 0) (v.1 1) (v.1 2) (v.1 3) (hv_eq ▸ v.2)
        (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))
      with h | h | h | h | h | h | h | h | h | h | h <;> (have h' := Subtype.ext (hv_eq.trans h); subst h')
    · exact hb.B110_dead.1 (hR1sub hm)
    · exact hb.B110_dead.2.1 (hR1sub hm)
    · exact hb.B110_dead.2.2 (hR1sub hm)
    · exact (hRdead bSubB (by simp)).1 hm
    · exact (hRdead u0SubB (by simp)).1 hm
    · exact (hRdead u1SubB (by simp)).1 hm
    · exact (hRdead u3SubB (by simp)).1 hm
    · exact (hRdead w01SubB (by simp)).1 hm
    · exact (hRdead w03SubB (by simp)).1 hm
    · exact (hRdead w13SubB (by simp)).1 hm
    · exact (hRdead (w3Sub 2) (by simp)).1 hm
  have hR2_only4 : ∀ v : NonTop4, v ∉ ([u2SubB, w02SubB, w12SubB, w3Sub 3] : List NonTop4) → v ∉ R2.vars := by
    intro v hv hm
    have hdec : ∀ (b0 b1 b2 b3 : Bool),
        let w : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
        w ≠ top4V → w ≠ u2SubB.1 → w ≠ w02SubB.1 → w ≠ w12SubB.1 → w ≠ (w3Sub 3).1 →
        w = (w3Sub 0).1 ∨ w = (w3Sub 1).1 ∨ w = w23SubB.1 ∨
        w = bSubB.1 ∨ w = u0SubB.1 ∨ w = u1SubB.1 ∨ w = u3SubB.1 ∨
        w = w01SubB.1 ∨ w = w03SubB.1 ∨ w = w13SubB.1 ∨ w = (w3Sub 2).1 := by
      intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hv_eq : v.1 = fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3 := by
      ext i; fin_cases i <;> rfl
    have hne (x : NonTop4) (hx : x ∈ ([u2SubB, w02SubB, w12SubB, w3Sub 3] : List NonTop4)) :
        (fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3) ≠ x.1 :=
      fun h' ↦ hv (by rw [Subtype.ext (hv_eq.trans h')]; exact hx)
    rcases hdec (v.1 0) (v.1 1) (v.1 2) (v.1 3) (hv_eq ▸ v.2)
        (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))
      with h | h | h | h | h | h | h | h | h | h | h <;> (have h' := Subtype.ext (hv_eq.trans h); subst h')
    · exact hb.A010_dead.1 (hR2sub hm)
    · exact hb.A010_dead.2.1 (hR2sub hm)
    · exact hb.A010_dead.2.2 (hR2sub hm)
    · exact (hRdead bSubB (by simp)).2 hm
    · exact (hRdead u0SubB (by simp)).2 hm
    · exact (hRdead u1SubB (by simp)).2 hm
    · exact (hRdead u3SubB (by simp)).2 hm
    · exact (hRdead w01SubB (by simp)).2 hm
    · exact (hRdead w03SubB (by simp)).2 hm
    · exact (hRdead w13SubB (by simp)).2 hm
    · exact (hRdead (w3Sub 2) (by simp)).2 hm
  -- 3. Plug `R` into `(R₂)`: `R(U₁) = R(U₂)` with shared `y₃ = Z₄` kills `u2` and `w02`!
  have hR12_ev (a : InitialData 4 K)
      (haG : eval a (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
        clearedUpperEval P 2 (A010 P)) ≠ 0)
      (haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) :
      eval (upperProf P a 1) R1 * eval (upperProf P a 2) R2 =
        eval (upperProf P a 2) R1 * eval (upperProf P a 1) R2 := by
    simp only [map_mul, mul_ne_zero_iff] at haG
    obtain ⟨⟨hclA0, hcl1⟩, hcl2⟩ := haG
    rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hclA0
    rw [eval_clearedUpperEval 1 hb.A010_deg a (fun k _ ↦ haA k)] at hcl1
    rw [eval_clearedUpperEval 2 hb.A010_deg a (fun k _ ↦ haA k)] at hcl2
    have h0 := congrArg (MvPolynomial.eval a) hR2
    simp only [map_mul,
      eval_clearedUpperEval 1 hb.B1_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 2 hb.A010_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 2 hb.B110_deg a (fun k _ ↦ haA k)] at h0
    have hp1 : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
    have hp2 : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
    have hR2_raw : eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A010 P) =
        eval (upperProf P a 2) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P) := by
      have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A010 P) -
           eval (upperProf P a 2) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P)) = 0 := by
        linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1 hp2))
    have hBA1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hBA_eq
    have hr1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrel
    have hr2 := congrArg (MvPolynomial.eval (upperProf P a 2)) hRrel
    simp only [map_mul] at hBA1 hr1 hr2
    have h12 : eval (upperProf P a 1) (B110 P) * eval (upperProf P a 2) (A010 P) =
        eval (upperProf P a 2) (B110 P) * eval (upperProf P a 1) (A010 P) := by
      have hfac : eval (upperProf P a 1) (AllZeroHyp.A0 P) *
          (eval (upperProf P a 1) (B110 P) * eval (upperProf P a 2) (A010 P) -
           eval (upperProf P a 2) (B110 P) * eval (upperProf P a 1) (A010 P)) = 0 := by
        linear_combination eval (upperProf P a 1) (A010 P) * hR2_raw -
          eval (upperProf P a 2) (A010 P) * hBA1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (right_ne_zero_of_mul hclA0))
    have hfac : eval (upperProf P a 1) (A010 P) * eval (upperProf P a 2) (A010 P) *
        (eval (upperProf P a 1) R1 * eval (upperProf P a 2) R2 -
         eval (upperProf P a 2) R1 * eval (upperProf P a 1) R2) = 0 := by
      linear_combination eval (upperProf P a 1) R2 * eval (upperProf P a 2) R2 * h12 -
        eval (upperProf P a 2) (A010 P) * eval (upperProf P a 2) R2 * hr1 +
        eval (upperProf P a 1) (A010 P) * eval (upperProf P a 1) R2 * hr2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (right_ne_zero_of_mul hcl1) (right_ne_zero_of_mul hcl2)))
  have hG12_ne : clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
      clearedUpperEval P 2 (A010 P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne)
      (clearedUpperEval_ne_zero hb.cand 1 hb.A010_deg hA010))
      (clearedUpperEval_ne_zero hb.cand 2 hb.A010_deg hA010)
  have hWu2_R : pairWronskian R1 R2 u2SubB = 0 :=
    pairWronskian_eq_zero_of_upper_eq_shared_y hb.cand (by decide : (1 : Fin 5) ≠ 2)
      (by decide : (4 : Fin 5) ≠ 1) (by decide : (4 : Fin 5) ≠ 2)
      (by decide : upSlot 1 4 = w3Sub 3) (by decide : upSlot 2 4 = w3Sub 3)
      hR1d hR2d hR2ne
      (fun j' hj' ↦ hR1_only4 (w3Sub j') (by fin_cases j' <;> first | exact absurd rfl hj' | decide))
      (fun j' hj' ↦ hR2_only4 (w3Sub j') (by fin_cases j' <;> first | exact absurd rfl hj' | decide))
      _ hG12_ne hR12_ev (by decide) (by decide)
  have hWw02_R : pairWronskian R1 R2 w02SubB = 0 :=
    pairWronskian_eq_zero_of_upper_eq_shared_y hb.cand (by decide : (1 : Fin 5) ≠ 2)
      (by decide : (4 : Fin 5) ≠ 1) (by decide : (4 : Fin 5) ≠ 2)
      (by decide : upSlot 1 4 = w3Sub 3) (by decide : upSlot 2 4 = w3Sub 3)
      hR1d hR2d hR2ne
      (fun j' hj' ↦ hR1_only4 (w3Sub j') (by fin_cases j' <;> first | exact absurd rfl hj' | decide))
      (fun j' hj' ↦ hR2_only4 (w3Sub j') (by fin_cases j' <;> first | exact absurd rfl hj' | decide))
      _ hG12_ne hR12_ev (by decide) (by decide)
  obtain ⟨R1s, R2s, hR1sd, hR2sd, hR2sne, hR1ssub, hR2ssub, hRds, hRrs⟩ :=
    exists_reduced_ratio_of_dead_vars hR1d hR2d hR2ne [u2SubB, w02SubB]
      (fun v hv ↦ by
        rcases (by simpa using hv : v = u2SubB ∨ v = w02SubB) with rfl | rfl
        · exact hWu2_R
        · exact hWw02_R)
  have hR1s_only : ∀ v : NonTop4, v ≠ w12SubB → v ≠ w3Sub 3 → v ∉ R1s.vars := fun v hv1 hv2 hm ↦ by
    by_cases hmem : v ∈ ([u2SubB, w02SubB, w12SubB, w3Sub 3] : List NonTop4)
    · rcases (by simpa using hmem : v = u2SubB ∨ v = w02SubB ∨ v = w12SubB ∨ v = w3Sub 3) with rfl | rfl | rfl | rfl
      · exact (hRds u2SubB (by simp)).1 hm
      · exact (hRds w02SubB (by simp)).1 hm
      · exact hv1 rfl
      · exact hv2 rfl
    · exact hR1_only4 v hmem (hR1ssub hm)
  have hR2s_only : ∀ v : NonTop4, v ≠ w12SubB → v ≠ w3Sub 3 → v ∉ R2s.vars := fun v hv1 hv2 hm ↦ by
    by_cases hmem : v ∈ ([u2SubB, w02SubB, w12SubB, w3Sub 3] : List NonTop4)
    · rcases (by simpa using hmem : v = u2SubB ∨ v = w02SubB ∨ v = w12SubB ∨ v = w3Sub 3) with rfl | rfl | rfl | rfl
      · exact (hRds u2SubB (by simp)).2 hm
      · exact (hRds w02SubB (by simp)).2 hm
      · exact hv1 rfl
      · exact hv2 rfl
    · exact hR2_only4 v hmem (hR2ssub hm)
  have hRQ_red : rename (lowerInitSub 1) R1s * directEvalNoY 3 Q2 =
      rename (lowerInitSub 1) R2s * directEvalNoY 3 Q1 := by
    have h1 : rename (lowerInitSub 1) R1 * directEvalNoY 3 Q2 =
        rename (lowerInitSub 1) R2 * directEvalNoY 3 Q1 := by
      have hfac : rename (lowerInitSub 1) (A010 P) *
          (rename (lowerInitSub 1) R1 * directEvalNoY 3 Q2 -
           rename (lowerInitSub 1) R2 * directEvalNoY 3 Q1) = 0 := by
        have hr := congrArg (rename (lowerInitSub 1)) hRrel; simp only [map_mul] at hr
        linear_combination rename (lowerInitSub 1) R2 * hL1_U3_poly - directEvalNoY 3 Q2 * hr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (rename_lowerInitSub_ne_zero 1 hA010))
    have hfac : rename (lowerInitSub 1) R2 *
        (rename (lowerInitSub 1) R1s * directEvalNoY 3 Q2 -
         rename (lowerInitSub 1) R2s * directEvalNoY 3 Q1) = 0 := by
      have hr := congrArg (rename (lowerInitSub 1)) hRrs; simp only [map_mul] at hr
      linear_combination rename (lowerInitSub 1) R2s * h1 - directEvalNoY 3 Q2 * hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (rename_lowerInitSub_ne_zero 1 hR2ne))
  -- 4. Inspect `hAlt4` to kill `{w12, y3}` in `(R1s, R2s)`!
  have hR_step4 : pairWronskian R1s R2s w12SubB = 0 ∧ pairWronskian R1s R2s (w3Sub 3) = 0 := by
    rcases hAlt4 with hE4 | hR4
    · -- `(E₄)` → `Q(U₃) = Q(U₄)` kills `{u2, w02}` in `Q` → kills `{w12, y3}` in `(R1s, R2s)`!
      have hQ34 (a : InitialData 4 K) (haG : eval a (rename (lowerInitSub 1) (AllZeroHyp.B1 P) *
          clearedUpperEval P 3 (A001 P) * clearedUpperEval P 4 (A001 P)) ≠ 0)
          (haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) :
          eval (upperProf P a 3) Q1 * eval (upperProf P a 4) Q2 =
            eval (upperProf P a 4) Q1 * eval (upperProf P a 3) Q2 := by
        simp only [map_mul, eval_rename, mul_ne_zero_iff] at haG
        obtain ⟨⟨hB1_1, hcl3⟩, hcl4⟩ := haG
        rw [eval_clearedUpperEval 3 hb.A001_deg a (fun k _ ↦ haA k)] at hcl3
        rw [eval_clearedUpperEval 4 hb.A001_deg a (fun k _ ↦ haA k)] at hcl4
        have h0_3 := hE3_ev a haA
        have h0_4 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 4) (A010 P) =
            eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 4) (A001 P) := by
          have h0 := congrArg (MvPolynomial.eval a) hE4
          simp only [map_mul, eval_rename,
            eval_clearedUpperEval 4 hb.A010_deg a (fun k _ ↦ haA k),
            eval_clearedUpperEval 4 hb.A001_deg a (fun k _ ↦ haA k)] at h0
          have hpne : (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
          have hfac : (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
              (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 4) (A010 P) -
               eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 4) (A001 P)) = 0 := by
            linear_combination h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpne)
        have hQ34_raw : eval (upperProf P a 3) (A010 P) * eval (upperProf P a 4) (A001 P) =
            eval (upperProf P a 4) (A010 P) * eval (upperProf P a 3) (A001 P) := by
          have hfac : eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) *
              (eval (upperProf P a 3) (A010 P) * eval (upperProf P a 4) (A001 P) -
               eval (upperProf P a 4) (A010 P) * eval (upperProf P a 3) (A001 P)) = 0 := by
            linear_combination eval (upperProf P a 3) (A010 P) * (-h0_4) +
              eval (upperProf P a 4) (A010 P) * h0_3
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hB1_1)
        have hr3 := congrArg (MvPolynomial.eval (upperProf P a 3)) hQrel
        have hr4 := congrArg (MvPolynomial.eval (upperProf P a 4)) hQrel
        simp only [map_mul] at hr3 hr4
        have hfac : eval (upperProf P a 3) (A001 P) * eval (upperProf P a 4) (A001 P) *
            (eval (upperProf P a 3) Q1 * eval (upperProf P a 4) Q2 -
             eval (upperProf P a 4) Q1 * eval (upperProf P a 3) Q2) = 0 := by
          linear_combination eval (upperProf P a 3) Q2 * eval (upperProf P a 4) Q2 * hQ34_raw -
            eval (upperProf P a 4) (A001 P) * eval (upperProf P a 4) Q2 * hr3 +
            eval (upperProf P a 3) (A001 P) * eval (upperProf P a 3) Q2 * hr4
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (right_ne_zero_of_mul hcl3) (right_ne_zero_of_mul hcl4)))
      have hG34_ne : rename (lowerInitSub 1) (AllZeroHyp.B1 P) *
          clearedUpperEval P 3 (A001 P) * clearedUpperEval P 4 (A001 P) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.B1_ne)
          (clearedUpperEval_ne_zero hb.cand 3 hb.A001_deg hA001))
          (clearedUpperEval_ne_zero hb.cand 4 hb.A001_deg hA001)
      have hQ_to_Rs (vQ uR : NonTop4) (hvQ_lt : Cube.weight (Fin.insertNth 3 true vQ.1) < 4)
          (hmatch : (⟨Fin.insertNth 3 true vQ.1, hvQ_lt⟩ : InitialVertex 4) = lowerInitSub 1 uR)
          (hWQ : pairWronskian Q1 Q2 vQ = 0) :
          pairWronskian R1s R2s uR = 0 := by
        obtain ⟨Q1', Q2', hQ1'd, hQ2'd, hQ2'ne, hQ1'sub, hQ2'sub, hQd', hQr'⟩ :=
          exists_reduced_ratio_of_dead_vars hQ1d hQ2d hQ2ne [vQ]
            (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hWQ)
        have hQ2'y : ∀ j : Fin 4, w3Sub j ∉ Q2'.vars := fun j hm ↦ hQ2y j (hQ2'sub hm)
        have hrel' : rename (lowerInitSub 1) R1s * directEvalNoY 3 Q2' =
            rename (lowerInitSub 1) R2s * directEvalNoY 3 Q1' := by
          have hfac : directEvalNoY 3 Q2 *
              (rename (lowerInitSub 1) R1s * directEvalNoY 3 Q2' -
               rename (lowerInitSub 1) R2s * directEvalNoY 3 Q1') = 0 := by
            have hr' : directEvalNoY 3 Q1 * directEvalNoY 3 Q2' = directEvalNoY 3 Q1' * directEvalNoY 3 Q2 := by
              unfold directEvalNoY directEvalWithY
              rw [← eval₂_mul, ← eval₂_mul, show Q1 * Q2' = Q1' * Q2 by linear_combination hQr']
            linear_combination directEvalNoY 3 Q2' * hRQ_red + rename (lowerInitSub 1) R2s * hr'
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
            (directEvalWithY_ne_zero hQ2d (fun j' _ ↦ hQ2y j') (by
              rw [evalZeroVar_eq_self_of_notMem (hQ2y 0), pderiv_eq_zero_of_notMem_vars (hQ2y 0), mul_zero, add_zero]
              exact hQ2ne)))
        have hQ'_ind (Q : MvPolynomial NonTop4 K) (hvQ : vQ ∉ Q.vars) (a : InitialData 4 K) (t : K) :
            eval (update a (lowerInitSub 1 uR) t) (directEvalNoY 3 Q) = eval a (directEvalNoY 3 Q) := by
          unfold directEvalNoY directEvalWithY; rw [eval_eval₂, eval_eval₂]
          refine eval₂_congr_vars (by ext; simp) fun u hu ↦ ?_
          by_cases hw : Cube.weight (Fin.insertNth 3 true u.1) < 4
          · simp only [hw, ↓reduceDIte, eval_X]
            have hne' : (⟨Fin.insertNth 3 true u.1, hw⟩ : InitialVertex 4) ≠ lowerInitSub 1 uR := fun heq ↦
              hvQ (Subtype.ext (insertNth_bool_injective 3 true (congrArg Subtype.val (heq.trans hmatch.symm))) ▸ hu)
            exact update_of_ne hne' t a
          · simp only [hw, ↓reduceDIte]; split_ifs <;> simp
        refine pairWronskian_eq_zero_of_solo_direct_lower 1 uR (hR1sd uR) (hR2sd uR)
          (directEvalNoY 3 Q2')
          (directEvalWithY_ne_zero hQ2'd (fun j' _ ↦ hQ2'y j') (by
            rw [evalZeroVar_eq_self_of_notMem (hQ2'y 0), pderiv_eq_zero_of_notMem_vars (hQ2'y 0), mul_zero, add_zero]
            exact hQ2'ne))
          (fun a ↦ eval a (directEvalNoY 3 Q2')) (fun a ↦ eval a (directEvalNoY 3 Q1'))
          (fun a haG ↦ haG)
          (hQ'_ind Q2' (hQd' vQ (by simp)).2)
          (hQ'_ind Q1' (hQd' vQ (by simp)).1)
          (fun a _ ↦ by
            have h0 := congrArg (MvPolynomial.eval a) hrel'
            simp only [map_mul, eval_rename] at h0; exact h0)
      exact ⟨hQ_to_Rs u2SubB w12SubB (by decide) (by decide)
          (pairWronskian_eq_zero_of_direct_upper_eq hb.cand (by decide : (3 : Fin 5) ≠ 4)
            hQ1d hQ2d hQ2ne hQ1y hQ2y _ hG34_ne hQ34 (by decide) (by decide)),
        hQ_to_Rs w02SubB (w3Sub 3) (by decide) (by decide)
          (pairWronskian_eq_zero_of_direct_upper_eq hb.cand (by decide : (3 : Fin 5) ≠ 4)
            hQ1d hQ2d hQ2ne hQ1y hQ2y _ hG34_ne hQ34 (by decide) (by decide))⟩
    · -- `(R₄)` → `R1s(U₁) R2s(U₄) = R1s(U₄) R2s(U₁)` on `{w12, y3}`: exact same `e4u3 = L₄.u₃` kill!
      have hR14_ev (a : InitialData 4 K)
          (haG : eval a (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
            clearedUpperEval P 4 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 4 R2) ≠ 0)
          (haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) :
          eval (upperProf P a 1) R1s * eval (upperProf P a 4) R2s =
            eval (upperProf P a 4) R1s * eval (upperProf P a 1) R2s := by
        simp only [map_mul, mul_ne_zero_iff] at haG
        obtain ⟨⟨⟨⟨hclA0, hcl1⟩, hcl4⟩, hclR1⟩, hclR4⟩ := haG
        rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hclA0
        rw [eval_clearedUpperEval 1 hb.A010_deg a (fun k _ ↦ haA k)] at hcl1
        rw [eval_clearedUpperEval 4 hb.A010_deg a (fun k _ ↦ haA k)] at hcl4
        rw [eval_clearedUpperEval 1 hR2d a (fun k _ ↦ haA k)] at hclR1
        rw [eval_clearedUpperEval 4 hR2d a (fun k _ ↦ haA k)] at hclR4
        have h0 := congrArg (MvPolynomial.eval a) hR4
        simp only [map_mul,
          eval_clearedUpperEval 1 hb.B1_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 4 hb.A010_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 4 hb.B110_deg a (fun k _ ↦ haA k)] at h0
        have hp1 : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
        have hp4 : (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
        have hR4_raw : eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a 4) (A010 P) =
            eval (upperProf P a 4) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P) := by
          have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
              (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
              (eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a 4) (A010 P) -
               eval (upperProf P a 4) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P)) = 0 := by
            linear_combination h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1 hp4))
        have hBA1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hBA_eq
        have hr1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrel
        have hr4 := congrArg (MvPolynomial.eval (upperProf P a 4)) hRrel
        have hrs1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrs
        have hrs4 := congrArg (MvPolynomial.eval (upperProf P a 4)) hRrs
        simp only [map_mul] at hBA1 hr1 hr4 hrs1 hrs4
        have h14 : eval (upperProf P a 1) (B110 P) * eval (upperProf P a 4) (A010 P) =
            eval (upperProf P a 4) (B110 P) * eval (upperProf P a 1) (A010 P) := by
          have hfac : eval (upperProf P a 1) (AllZeroHyp.A0 P) *
              (eval (upperProf P a 1) (B110 P) * eval (upperProf P a 4) (A010 P) -
               eval (upperProf P a 4) (B110 P) * eval (upperProf P a 1) (A010 P)) = 0 := by
            linear_combination eval (upperProf P a 1) (A010 P) * hR4_raw -
              eval (upperProf P a 4) (A010 P) * hBA1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (right_ne_zero_of_mul hclA0))
        have hR14 : eval (upperProf P a 1) R1 * eval (upperProf P a 4) R2 =
            eval (upperProf P a 4) R1 * eval (upperProf P a 1) R2 := by
          have hfac : eval (upperProf P a 1) (A010 P) * eval (upperProf P a 4) (A010 P) *
              (eval (upperProf P a 1) R1 * eval (upperProf P a 4) R2 -
               eval (upperProf P a 4) R1 * eval (upperProf P a 1) R2) = 0 := by
            linear_combination eval (upperProf P a 1) R2 * eval (upperProf P a 4) R2 * h14 -
              eval (upperProf P a 4) (A010 P) * eval (upperProf P a 4) R2 * hr1 +
              eval (upperProf P a 1) (A010 P) * eval (upperProf P a 1) R2 * hr4
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
            (mul_ne_zero (right_ne_zero_of_mul hcl1) (right_ne_zero_of_mul hcl4)))
        have hfac : eval (upperProf P a 1) R2 * eval (upperProf P a 4) R2 *
            (eval (upperProf P a 1) R1s * eval (upperProf P a 4) R2s -
             eval (upperProf P a 4) R1s * eval (upperProf P a 1) R2s) = 0 := by
          linear_combination eval (upperProf P a 1) R2s * eval (upperProf P a 4) R2s * hR14 -
            eval (upperProf P a 4) R2 * eval (upperProf P a 4) R2s * hrs1 +
            eval (upperProf P a 1) R2 * eval (upperProf P a 1) R2s * hrs4
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (right_ne_zero_of_mul hclR1) (right_ne_zero_of_mul hclR4)))
      have hG14_ne : clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
          clearedUpperEval P 4 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 4 R2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne)
          (clearedUpperEval_ne_zero hb.cand 1 hb.A010_deg hA010))
          (clearedUpperEval_ne_zero hb.cand 4 hb.A010_deg hA010))
          (clearedUpperEval_ne_zero hb.cand 1 hR2d hR2ne))
          (clearedUpperEval_ne_zero hb.cand 4 hR2d hR2ne)
      let e4u3 : InitialVertex 4 := lowerInitSub 4 u3SubB
      have hWy3_Rs : pairWronskian R1s R2s (w3Sub 3) = 0 := by
        rw [← show upSlot 1 4 = w3Sub 3 by decide]
        refine pairWronskian_eq_zero_of_solo_solved_upper hb.cand 1 4 (by decide) e4u3 u3SubB rfl
          (hR1sd _) (hR2sd _)
          (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e4u3.1 1 = false) u hw heq)
          (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e4u3.1 1 = false) u hw heq)
          (fun m hm1 hm4 hmem ↦ by
            exfalso; have hm : m = 0 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp_all
            rcases hm with rfl | rfl | rfl
            · rw [show upSlot 1 0 = w3Sub 0 by decide] at hmem; exact hR1s_only (w3Sub 0) (by decide) (by decide) hmem
            · rw [show upSlot 1 2 = w3Sub 1 by decide] at hmem; exact hR1s_only (w3Sub 1) (by decide) (by decide) hmem
            · rw [show upSlot 1 3 = w3Sub 2 by decide] at hmem; exact hR1s_only (w3Sub 2) (by decide) (by decide) hmem)
          (fun m hm1 hm4 hmem ↦ by
            exfalso; have hm : m = 0 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp_all
            rcases hm with rfl | rfl | rfl
            · rw [show upSlot 1 0 = w3Sub 0 by decide] at hmem; exact hR2s_only (w3Sub 0) (by decide) (by decide) hmem
            · rw [show upSlot 1 2 = w3Sub 1 by decide] at hmem; exact hR2s_only (w3Sub 1) (by decide) (by decide) hmem
            · rw [show upSlot 1 3 = w3Sub 2 by decide] at hmem; exact hR2s_only (w3Sub 2) (by decide) (by decide) hmem)
          (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
            clearedUpperEval P 4 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 4 R2 *
            clearedUpperEval P 4 R2s)
          (mul_ne_zero hG14_ne (clearedUpperEval_ne_zero hb.cand 4 hR2sd hR2sne))
          (fun a ↦ eval (upperProf P a 4) R2s) (fun a ↦ eval (upperProf P a 4) R1s)
          (fun a haG haA ↦ by
            rw [map_mul] at haG; have hcl := right_ne_zero_of_mul haG
            rw [eval_clearedUpperEval 4 hR2sd a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
          (fun a t ↦ eval_upperProf_update_indep hMA 4 e4u3 R2s
            (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e4u3.1 4 = false) u hw heq)
            (fun m hm4 hmem ↦ by
              have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp_all
              rcases hm with rfl | rfl | rfl | rfl
              · exfalso; rw [show upSlot 4 0 = w3Sub 0 by decide] at hmem; exact hR2s_only (w3Sub 0) (by decide) (by decide) hmem
              · exfalso; rw [show upSlot 4 1 = w3Sub 1 by decide] at hmem; exact hR2s_only (w3Sub 1) (by decide) (by decide) hmem
              · exfalso; rw [show upSlot 4 2 = w3Sub 2 by decide] at hmem; exact hR2s_only (w3Sub 2) (by decide) (by decide) hmem
              · decide) a t)
          (fun a t ↦ eval_upperProf_update_indep hMA 4 e4u3 R1s
            (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e4u3.1 4 = false) u hw heq)
            (fun m hm4 hmem ↦ by
              have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp_all
              rcases hm with rfl | rfl | rfl | rfl
              · exfalso; rw [show upSlot 4 0 = w3Sub 0 by decide] at hmem; exact hR1s_only (w3Sub 0) (by decide) (by decide) hmem
              · exfalso; rw [show upSlot 4 1 = w3Sub 1 by decide] at hmem; exact hR1s_only (w3Sub 1) (by decide) (by decide) hmem
              · exfalso; rw [show upSlot 4 2 = w3Sub 2 by decide] at hmem; exact hR1s_only (w3Sub 2) (by decide) (by decide) hmem
              · decide) a t)
          (fun a haG haA ↦ by
            rw [map_mul] at haG; linear_combination hR14_ev a (left_ne_zero_of_mul haG) haA)
      obtain ⟨R1t, R2t, hR1td, hR2td, hR2tne, hR1tsub, hR2tsub, hRdt, hRrt⟩ :=
        exists_reduced_ratio_of_dead_vars hR1sd hR2sd hR2sne [w3Sub 3]
          (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hWy3_Rs)
      have hR1ty : ∀ j : Fin 4, w3Sub j ∉ R1t.vars := fun j ↦ by
        fin_cases j
        · exact fun hm ↦ hR1s_only (w3Sub 0) (by decide) (by decide) (hR1tsub hm)
        · exact fun hm ↦ hR1s_only (w3Sub 1) (by decide) (by decide) (hR1tsub hm)
        · exact fun hm ↦ hR1s_only (w3Sub 2) (by decide) (by decide) (hR1tsub hm)
        · exact (hRdt (w3Sub 3) (by simp)).1
      have hR2ty : ∀ j : Fin 4, w3Sub j ∉ R2t.vars := fun j ↦ by
        fin_cases j
        · exact fun hm ↦ hR2s_only (w3Sub 0) (by decide) (by decide) (hR2tsub hm)
        · exact fun hm ↦ hR2s_only (w3Sub 1) (by decide) (by decide) (hR2tsub hm)
        · exact fun hm ↦ hR2s_only (w3Sub 2) (by decide) (by decide) (hR2tsub hm)
        · exact (hRdt (w3Sub 3) (by simp)).2
      have hWw12_t : pairWronskian R1t R2t w12SubB = 0 :=
        pairWronskian_eq_zero_of_direct_upper_eq hb.cand (by decide : (1 : Fin 5) ≠ 4)
          hR1td hR2td hR2tne hR1ty hR2ty
          (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
            clearedUpperEval P 4 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 4 R2 *
            clearedUpperEval P 1 R2s * clearedUpperEval P 4 R2s)
          (mul_ne_zero (mul_ne_zero hG14_ne (clearedUpperEval_ne_zero hb.cand 1 hR2sd hR2sne))
            (clearedUpperEval_ne_zero hb.cand 4 hR2sd hR2sne))
          (fun a haG haA ↦ by
            simp only [map_mul, mul_ne_zero_iff] at haG
            obtain ⟨⟨ha14, hcl1⟩, hcl4⟩ := haG
            rw [eval_clearedUpperEval 1 hR2sd a (fun k _ ↦ haA k)] at hcl1
            rw [eval_clearedUpperEval 4 hR2sd a (fun k _ ↦ haA k)] at hcl4
            have h0 := hR14_ev a (by simp only [map_mul, mul_ne_zero_iff]; exact ha14) haA
            have hr1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrt
            have hr4 := congrArg (MvPolynomial.eval (upperProf P a 4)) hRrt
            simp only [map_mul] at hr1 hr4
            have hfac : eval (upperProf P a 1) R2s * eval (upperProf P a 4) R2s *
                (eval (upperProf P a 1) R1t * eval (upperProf P a 4) R2t -
                 eval (upperProf P a 4) R1t * eval (upperProf P a 1) R2t) = 0 := by
              linear_combination eval (upperProf P a 1) R2t * eval (upperProf P a 4) R2t * h0 -
                eval (upperProf P a 4) R2s * eval (upperProf P a 4) R2t * hr1 +
                eval (upperProf P a 1) R2s * eval (upperProf P a 1) R2t * hr4
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
              (mul_ne_zero (right_ne_zero_of_mul hcl1) (right_ne_zero_of_mul hcl4))))
          (by decide) (by decide)
      have hWw12_s : pairWronskian R1s R2s w12SubB = 0 := by
        have hpd := congrArg (pderiv w12SubB) hRrt
        simp only [Derivation.leibniz, smul_eq_mul] at hpd
        have hfac : R2t ^ 2 * pairWronskian R1s R2s w12SubB = 0 := by
          unfold pairWronskian at hWw12_t ⊢
          linear_combination R2s * R2t * hpd - (R2s * pderiv w12SubB R2t + R2t * pderiv w12SubB R2s) * hRrt +
            R2s ^ 2 * hWw12_t
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hR2tne)
      exact ⟨hWw12_s, hWy3_Rs⟩
  have hWall : ∀ v : NonTop4, pairWronskian R1s R2s v = 0 := fun v ↦ by
    by_cases hv1 : v = w12SubB
    · subst hv1; exact hR_step4.1
    · by_cases hv2 : v = w3Sub 3
      · subst hv2; exact hR_step4.2
      · exact pairWronskian_eq_zero_of_notMem (hR1s_only v hv1 hv2) (hR2s_only v hv1 hv2)
  obtain ⟨c, hc⟩ := ratio_const_of_all_pairWronskian_zero hR1sd hR2sd hR2sne hWall
  have hB110_eq : B110 P = C c * A010 P := by
    have hfac1 : R2s * (R1 - C c * R2) = 0 := by linear_combination hRrs + R2 * hc
    have hR_eq : R1 = C c * R2 := sub_eq_zero.mp ((mul_eq_zero.mp hfac1).resolve_left hR2sne)
    have hfac2 : R2 * (B110 P - C c * A010 P) = 0 := by linear_combination hRrel + A010 P * hR_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac2).resolve_left hR2ne)
  have hB1_eq : AllZeroHyp.B1 P = C c * AllZeroHyp.A0 P := by
    have hfac : A010 P * (AllZeroHyp.B1 P - C c * AllZeroHyp.A0 P) = 0 := by
      linear_combination hBA_eq + AllZeroHyp.A0 P * hB110_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hA010)
  exact hb.not_B1_prop_A0 hB1_eq

set_option maxHeartbeats 2400000 in
/-- **Step 2 Case 2.2 Sub-step (b), `(E₄)` (direct proof):** Under `A₀,₁₀, B₁,₁₀ ≠ 0`, `B₁ A₀,₁₀ = B₁,₁₀ A₀`,
`(R₂)` (`R(U₁) = R(U₂)`), and `(R₃)` (`R(U₁) = R(U₃)`), rule out `(E₄)` (`R(L₁) = Q(U₄)`). -/
private theorem step2_case22_not_E4 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hA010 : A010 P ≠ 0) (hB110 : B110 P ≠ 0)
    (hBA_eq : AllZeroHyp.B1 P * A010 P = B110 P * AllZeroHyp.A0 P)
    (hR2 : clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P 2 (A010 P) =
      clearedUpperEval P 2 (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P))
    (hR3 : clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P 3 (A010 P) =
      clearedUpperEval P 3 (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P))
    (hE4 : rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval P 4 (A010 P) =
      rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval P 4 (A001 P)) :
    False := by
  have hMA := hb.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  have hA001 : A001 P ≠ 0 := fun h0 ↦ by
    have hcl0 : clearedUpperEval P 4 (A001 P) = 0 := by
      rw [h0]; unfold clearedUpperEval; rw [MvPolynomial.support_zero, Finset.sum_empty]
    rw [hcl0, mul_zero] at hE4
    exact mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.hA0ne)
      (clearedUpperEval_ne_zero hb.cand 4 hb.A010_deg hA010) hE4
  have hE4_ev (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 4) (A010 P) =
        eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 4) (A001 P) := by
    have h0 := congrArg (MvPolynomial.eval a) hE4
    simp only [map_mul, eval_rename,
      eval_clearedUpperEval 4 hb.A010_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 4 hb.A001_deg a (fun k _ ↦ haA k)] at h0
    have hpne : (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
    have hfac : (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 4) (A010 P) -
         eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 4) (A001 P)) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpne)
  have hRQ_ev (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
      (haA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0) :
      eval (a ∘ lowerInitSub 1) (A010 P) * eval (upperProf P a 4) (A010 P) =
        eval (a ∘ lowerInitSub 1) (B110 P) * eval (upperProf P a 4) (A001 P) := by
    have h0 := hE4_ev a haA
    have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hBA_eq
    simp only [map_mul] at h1
    have hfac : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
        (eval (a ∘ lowerInitSub 1) (A010 P) * eval (upperProf P a 4) (A010 P) -
         eval (a ∘ lowerInitSub 1) (B110 P) * eval (upperProf P a 4) (A001 P)) = 0 := by
      linear_combination eval (a ∘ lowerInitSub 1) (A010 P) * h0 +
        eval (upperProf P a 4) (A001 P) * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haA0_1)
  -- 1. Kill `W_{y2}(A010, A001) = 0` via `e24V = L₂.y₃` and `W_{y3}(A010, A001) = 0` via `e34V = L₃.y₃`!
  have hWy2_Q : pairWronskian (A010 P) (A001 P) (w3Sub 2) = 0 := by
    rw [← show upSlot 4 2 = w3Sub 2 by decide]
    refine pairWronskian_eq_zero_of_solo_solved_upper hb.cand 4 2 (by decide) e24V (w3Sub 3) (by decide)
      (hb.A010_deg _) (hb.A001_deg _)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e24V.1 4 = false) u hw heq)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e24V.1 4 = false) u hw heq)
      (fun m hm4 hm2 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 3 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 4 0 = w3Sub 0 by decide] at hmem; exact hb.A010_dead.1 hmem
        · exfalso; rw [show upSlot 4 1 = w3Sub 1 by decide] at hmem; exact hb.A010_dead.2.1 hmem
        · decide)
      (fun m hm4 hm2 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 3 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 4 0 = w3Sub 0 by decide] at hmem; exact hb.A001_dead.1 hmem
        · exfalso; rw [show upSlot 4 1 = w3Sub 1 by decide] at hmem; exact hb.A001_dead.2.1 hmem
        · decide)
      (rename (lowerInitSub 1) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (A010 P))
      (mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.hA0ne) (rename_lowerInitSub_ne_zero 1 hA010))
      (fun a ↦ eval (a ∘ lowerInitSub 1) (A010 P)) (fun a ↦ eval (a ∘ lowerInitSub 1) (B110 P))
      (fun a haG _ ↦ by simp only [map_mul, eval_rename] at haG; exact right_ne_zero_of_mul haG)
      (fun a t ↦ eval_update_rename_lower_indep 1 e24V (by decide) a t _)
      (fun a t ↦ eval_update_rename_lower_indep 1 e24V (by decide) a t _)
      (fun a haG haA ↦ by
        simp only [map_mul, eval_rename] at haG
        linear_combination hRQ_ev a haA (left_ne_zero_of_mul haG))
  have hWy3_Q : pairWronskian (A010 P) (A001 P) (w3Sub 3) = 0 := by
    rw [← show upSlot 4 3 = w3Sub 3 by decide]
    refine pairWronskian_eq_zero_of_solo_solved_upper hb.cand 4 3 (by decide) e34V (w3Sub 3) (by decide)
      (hb.A010_deg _) (hb.A001_deg _)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e34V.1 4 = false) u hw heq)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e34V.1 4 = false) u hw heq)
      (fun m hm4 hm3 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 4 0 = w3Sub 0 by decide] at hmem; exact hb.A010_dead.1 hmem
        · exfalso; rw [show upSlot 4 1 = w3Sub 1 by decide] at hmem; exact hb.A010_dead.2.1 hmem
        · decide)
      (fun m hm4 hm3 hmem ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [show upSlot 4 0 = w3Sub 0 by decide] at hmem; exact hb.A001_dead.1 hmem
        · exfalso; rw [show upSlot 4 1 = w3Sub 1 by decide] at hmem; exact hb.A001_dead.2.1 hmem
        · decide)
      (rename (lowerInitSub 1) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (A010 P))
      (mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.hA0ne) (rename_lowerInitSub_ne_zero 1 hA010))
      (fun a ↦ eval (a ∘ lowerInitSub 1) (A010 P)) (fun a ↦ eval (a ∘ lowerInitSub 1) (B110 P))
      (fun a haG _ ↦ by simp only [map_mul, eval_rename] at haG; exact right_ne_zero_of_mul haG)
      (fun a t ↦ eval_update_rename_lower_indep 1 e34V (by decide) a t _)
      (fun a t ↦ eval_update_rename_lower_indep 1 e34V (by decide) a t _)
      (fun a haG haA ↦ by
        simp only [map_mul, eval_rename] at haG
        linear_combination hRQ_ev a haA (left_ne_zero_of_mul haG))
  obtain ⟨Q1, Q2, hQ1d, hQ2d, hQ2ne, hQ1sub, hQ2sub, hQdead, hQrel⟩ :=
    exists_reduced_ratio_of_dead_vars hb.A010_deg hb.A001_deg hA001 [w3Sub 2, w3Sub 3]
      (fun v hv ↦ by
        rcases (by simpa using hv : v = w3Sub 2 ∨ v = w3Sub 3) with rfl | rfl
        · exact hWy2_Q
        · exact hWy3_Q)
  have hQ1y : ∀ j : Fin 4, w3Sub j ∉ Q1.vars := fun j ↦ by
    fin_cases j
    · exact fun hm ↦ hb.A010_dead.1 (hQ1sub hm)
    · exact fun hm ↦ hb.A010_dead.2.1 (hQ1sub hm)
    · exact (hQdead (w3Sub 2) (by simp)).1
    · exact (hQdead (w3Sub 3) (by simp)).1
  have hQ2y : ∀ j : Fin 4, w3Sub j ∉ Q2.vars := fun j ↦ by
    fin_cases j
    · exact fun hm ↦ hb.A001_dead.1 (hQ2sub hm)
    · exact fun hm ↦ hb.A001_dead.2.1 (hQ2sub hm)
    · exact (hQdead (w3Sub 2) (by simp)).2
    · exact (hQdead (w3Sub 3) (by simp)).2
  have hL1_U4_poly :
      rename (lowerInitSub 1) (B110 P) * directEvalNoY 4 Q2 =
        rename (lowerInitSub 1) (A010 P) * directEvalNoY 4 Q1 := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (∏ m : Fin 5, lowerA4 (polyFn P) m) *
        rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval P 4 (A001 P))
      (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
        (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
        (clearedUpperEval_ne_zero hb.cand 4 hb.A001_deg hA001)) fun a haG ↦ ?_)
    simp only [map_mul, map_prod, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨haAprod, haA0_1⟩, hcl⟩ := haG
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp haAprod) m (Finset.mem_univ m)
    rw [eval_clearedUpperEval 4 hb.A001_deg a (fun k _ ↦ haA k)] at hcl
    have h0 := hRQ_ev a haA haA0_1
    have hrQ := congrArg (MvPolynomial.eval (upperProf P a 4)) hQrel
    simp only [map_mul] at hrQ
    simp only [map_sub, map_mul, eval_rename, eval_directEvalNoY (P := P) hQ1y a,
      eval_directEvalNoY (P := P) hQ2y a]
    have hfac : eval (upperProf P a 4) (A001 P) *
        (eval (a ∘ lowerInitSub 1) (B110 P) * eval (upperProf P a 4) Q2 -
         eval (a ∘ lowerInitSub 1) (A010 P) * eval (upperProf P a 4) Q1) = 0 := by
      linear_combination -eval (upperProf P a 4) Q2 * h0 + eval (a ∘ lowerInitSub 1) (A010 P) * hrQ
    exact (mul_eq_zero.mp hfac).resolve_left (right_ne_zero_of_mul hcl)
  -- 2. Every variable of `L₁` with bit 4 = false is killed in `R`, leaving ONLY `{u3, w03, w13, y2}`!
  have hWR_bit4 (v : NonTop4) (hv4 : (lowerInitSub 1 v).1 4 = false) :
      pairWronskian (B110 P) (A010 P) v = 0 :=
    pairWronskian_eq_zero_of_solo_direct_lower 1 v (hb.B110_deg v) (hb.A010_deg v)
      (directEvalNoY 4 Q2)
      (directEvalWithY_ne_zero hQ2d (fun j' _ ↦ hQ2y j') (by
        rw [evalZeroVar_eq_self_of_notMem (hQ2y 0), pderiv_eq_zero_of_notMem_vars (hQ2y 0), mul_zero, add_zero]
        exact hQ2ne))
      (fun a ↦ eval a (directEvalNoY 4 Q2)) (fun a ↦ eval a (directEvalNoY 4 Q1))
      (fun a haG ↦ haG)
      (fun a t ↦ eval_directEvalWithY_update_of_bit_false hv4 Q2 a 0 t)
      (fun a t ↦ eval_directEvalWithY_update_of_bit_false hv4 Q1 a 0 t)
      (fun a _ ↦ by
        have h0 := congrArg (MvPolynomial.eval a) hL1_U4_poly
        simp only [map_mul, eval_rename] at h0; exact h0)
  obtain ⟨R1, R2, hR1d, hR2d, hR2ne, hR1sub, hR2sub, hRdead, hRrel⟩ :=
    exists_reduced_ratio_of_dead_vars hb.B110_deg hb.A010_deg hA010
      [bSubB, u0SubB, u1SubB, u2SubB, w01SubB, w02SubB, w12SubB, w3Sub 3]
      (fun v hv ↦ by
        rcases (by simpa using hv : v = bSubB ∨ v = u0SubB ∨ v = u1SubB ∨ v = u2SubB ∨
            v = w01SubB ∨ v = w02SubB ∨ v = w12SubB ∨ v = w3Sub 3)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hWR_bit4 _ (by decide))
  have hR1_only4 : ∀ v : NonTop4, v ∉ ([u3SubB, w03SubB, w13SubB, w3Sub 2] : List NonTop4) → v ∉ R1.vars := by
    intro v hv hm
    have hdec : ∀ (b0 b1 b2 b3 : Bool),
        let w : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
        w ≠ top4V → w ≠ u3SubB.1 → w ≠ w03SubB.1 → w ≠ w13SubB.1 → w ≠ (w3Sub 2).1 →
        w = (w3Sub 0).1 ∨ w = (w3Sub 1).1 ∨ w = w23SubB.1 ∨
        w = bSubB.1 ∨ w = u0SubB.1 ∨ w = u1SubB.1 ∨ w = u2SubB.1 ∨
        w = w01SubB.1 ∨ w = w02SubB.1 ∨ w = w12SubB.1 ∨ w = (w3Sub 3).1 := by
      intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hv_eq : v.1 = fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3 := by
      ext i; fin_cases i <;> rfl
    have hne (x : NonTop4) (hx : x ∈ ([u3SubB, w03SubB, w13SubB, w3Sub 2] : List NonTop4)) :
        (fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3) ≠ x.1 :=
      fun h' ↦ hv (by rw [Subtype.ext (hv_eq.trans h')]; exact hx)
    rcases hdec (v.1 0) (v.1 1) (v.1 2) (v.1 3) (hv_eq ▸ v.2)
        (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))
      with h | h | h | h | h | h | h | h | h | h | h <;> (have h' := Subtype.ext (hv_eq.trans h); subst h')
    · exact hb.B110_dead.1 (hR1sub hm)
    · exact hb.B110_dead.2.1 (hR1sub hm)
    · exact hb.B110_dead.2.2 (hR1sub hm)
    · exact (hRdead bSubB (by simp)).1 hm
    · exact (hRdead u0SubB (by simp)).1 hm
    · exact (hRdead u1SubB (by simp)).1 hm
    · exact (hRdead u2SubB (by simp)).1 hm
    · exact (hRdead w01SubB (by simp)).1 hm
    · exact (hRdead w02SubB (by simp)).1 hm
    · exact (hRdead w12SubB (by simp)).1 hm
    · exact (hRdead (w3Sub 3) (by simp)).1 hm
  have hR2_only4 : ∀ v : NonTop4, v ∉ ([u3SubB, w03SubB, w13SubB, w3Sub 2] : List NonTop4) → v ∉ R2.vars := by
    intro v hv hm
    have hdec : ∀ (b0 b1 b2 b3 : Bool),
        let w : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
        w ≠ top4V → w ≠ u3SubB.1 → w ≠ w03SubB.1 → w ≠ w13SubB.1 → w ≠ (w3Sub 2).1 →
        w = (w3Sub 0).1 ∨ w = (w3Sub 1).1 ∨ w = w23SubB.1 ∨
        w = bSubB.1 ∨ w = u0SubB.1 ∨ w = u1SubB.1 ∨ w = u2SubB.1 ∨
        w = w01SubB.1 ∨ w = w02SubB.1 ∨ w = w12SubB.1 ∨ w = (w3Sub 3).1 := by
      intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hv_eq : v.1 = fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3 := by
      ext i; fin_cases i <;> rfl
    have hne (x : NonTop4) (hx : x ∈ ([u3SubB, w03SubB, w13SubB, w3Sub 2] : List NonTop4)) :
        (fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3) ≠ x.1 :=
      fun h' ↦ hv (by rw [Subtype.ext (hv_eq.trans h')]; exact hx)
    rcases hdec (v.1 0) (v.1 1) (v.1 2) (v.1 3) (hv_eq ▸ v.2)
        (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))
      with h | h | h | h | h | h | h | h | h | h | h <;> (have h' := Subtype.ext (hv_eq.trans h); subst h')
    · exact hb.A010_dead.1 (hR2sub hm)
    · exact hb.A010_dead.2.1 (hR2sub hm)
    · exact hb.A010_dead.2.2 (hR2sub hm)
    · exact (hRdead bSubB (by simp)).2 hm
    · exact (hRdead u0SubB (by simp)).2 hm
    · exact (hRdead u1SubB (by simp)).2 hm
    · exact (hRdead u2SubB (by simp)).2 hm
    · exact (hRdead w01SubB (by simp)).2 hm
    · exact (hRdead w02SubB (by simp)).2 hm
    · exact (hRdead w12SubB (by simp)).2 hm
    · exact (hRdead (w3Sub 3) (by simp)).2 hm
  -- 3. Plug `R` into `(R₂)`: `R(U₁) = R(U₂)` with shared `y₂ = Z₃` kills `u3` and `w03`!
  have hR1r_ev (r : Fin 5) (hRr : clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P r (A010 P) =
      clearedUpperEval P r (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P))
      (a : InitialData 4 K)
      (haG : eval a (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
        clearedUpperEval P r (A010 P)) ≠ 0)
      (haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) :
      eval (upperProf P a 1) R1 * eval (upperProf P a r) R2 =
        eval (upperProf P a r) R1 * eval (upperProf P a 1) R2 := by
    simp only [map_mul, mul_ne_zero_iff] at haG
    obtain ⟨⟨hclA0, hcl1⟩, hclr⟩ := haG
    rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hclA0
    rw [eval_clearedUpperEval 1 hb.A010_deg a (fun k _ ↦ haA k)] at hcl1
    rw [eval_clearedUpperEval r hb.A010_deg a (fun k _ ↦ haA k)] at hclr
    have h0 := congrArg (MvPolynomial.eval a) hRr
    simp only [map_mul,
      eval_clearedUpperEval 1 hb.B1_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hb.A010_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hb.B110_deg a (fun k _ ↦ haA k)] at h0
    have hp1 : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
    have hpr : (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
    have hRr_raw : eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a r) (A010 P) =
        eval (upperProf P a r) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P) := by
      have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) *
          (eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a r) (A010 P) -
           eval (upperProf P a r) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P)) = 0 := by
        linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1 hpr))
    have hBA1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hBA_eq
    have hr1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrel
    have hrr := congrArg (MvPolynomial.eval (upperProf P a r)) hRrel
    simp only [map_mul] at hBA1 hr1 hrr
    have h1r : eval (upperProf P a 1) (B110 P) * eval (upperProf P a r) (A010 P) =
        eval (upperProf P a r) (B110 P) * eval (upperProf P a 1) (A010 P) := by
      have hfac : eval (upperProf P a 1) (AllZeroHyp.A0 P) *
          (eval (upperProf P a 1) (B110 P) * eval (upperProf P a r) (A010 P) -
           eval (upperProf P a r) (B110 P) * eval (upperProf P a 1) (A010 P)) = 0 := by
        linear_combination eval (upperProf P a 1) (A010 P) * hRr_raw -
          eval (upperProf P a r) (A010 P) * hBA1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (right_ne_zero_of_mul hclA0))
    have hfac : eval (upperProf P a 1) (A010 P) * eval (upperProf P a r) (A010 P) *
        (eval (upperProf P a 1) R1 * eval (upperProf P a r) R2 -
         eval (upperProf P a r) R1 * eval (upperProf P a 1) R2) = 0 := by
      linear_combination eval (upperProf P a 1) R2 * eval (upperProf P a r) R2 * h1r -
        eval (upperProf P a r) (A010 P) * eval (upperProf P a r) R2 * hr1 +
        eval (upperProf P a 1) (A010 P) * eval (upperProf P a 1) R2 * hrr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (right_ne_zero_of_mul hcl1) (right_ne_zero_of_mul hclr)))
  have hG12_ne : clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
      clearedUpperEval P 2 (A010 P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne)
      (clearedUpperEval_ne_zero hb.cand 1 hb.A010_deg hA010))
      (clearedUpperEval_ne_zero hb.cand 2 hb.A010_deg hA010)
  have hWu3_R : pairWronskian R1 R2 u3SubB = 0 :=
    pairWronskian_eq_zero_of_upper_eq_shared_y hb.cand (by decide : (1 : Fin 5) ≠ 2)
      (by decide : (3 : Fin 5) ≠ 1) (by decide : (3 : Fin 5) ≠ 2)
      (by decide : upSlot 1 3 = w3Sub 2) (by decide : upSlot 2 3 = w3Sub 2)
      hR1d hR2d hR2ne
      (fun j' hj' ↦ hR1_only4 (w3Sub j') (by fin_cases j' <;> first | exact absurd rfl hj' | decide))
      (fun j' hj' ↦ hR2_only4 (w3Sub j') (by fin_cases j' <;> first | exact absurd rfl hj' | decide))
      _ hG12_ne (hR1r_ev 2 hR2) (by decide) (by decide)
  have hWw03_R : pairWronskian R1 R2 w03SubB = 0 :=
    pairWronskian_eq_zero_of_upper_eq_shared_y hb.cand (by decide : (1 : Fin 5) ≠ 2)
      (by decide : (3 : Fin 5) ≠ 1) (by decide : (3 : Fin 5) ≠ 2)
      (by decide : upSlot 1 3 = w3Sub 2) (by decide : upSlot 2 3 = w3Sub 2)
      hR1d hR2d hR2ne
      (fun j' hj' ↦ hR1_only4 (w3Sub j') (by fin_cases j' <;> first | exact absurd rfl hj' | decide))
      (fun j' hj' ↦ hR2_only4 (w3Sub j') (by fin_cases j' <;> first | exact absurd rfl hj' | decide))
      _ hG12_ne (hR1r_ev 2 hR2) (by decide) (by decide)
  obtain ⟨R1s, R2s, hR1sd, hR2sd, hR2sne, hR1ssub, hR2ssub, hRds, hRrs⟩ :=
    exists_reduced_ratio_of_dead_vars hR1d hR2d hR2ne [u3SubB, w03SubB]
      (fun v hv ↦ by
        rcases (by simpa using hv : v = u3SubB ∨ v = w03SubB) with rfl | rfl
        · exact hWu3_R
        · exact hWw03_R)
  have hR1s_only : ∀ v : NonTop4, v ≠ w13SubB → v ≠ w3Sub 2 → v ∉ R1s.vars := fun v hv1 hv2 hm ↦ by
    by_cases hmem : v ∈ ([u3SubB, w03SubB, w13SubB, w3Sub 2] : List NonTop4)
    · rcases (by simpa using hmem : v = u3SubB ∨ v = w03SubB ∨ v = w13SubB ∨ v = w3Sub 2) with rfl | rfl | rfl | rfl
      · exact (hRds u3SubB (by simp)).1 hm
      · exact (hRds w03SubB (by simp)).1 hm
      · exact hv1 rfl
      · exact hv2 rfl
    · exact hR1_only4 v hmem (hR1ssub hm)
  have hR2s_only : ∀ v : NonTop4, v ≠ w13SubB → v ≠ w3Sub 2 → v ∉ R2s.vars := fun v hv1 hv2 hm ↦ by
    by_cases hmem : v ∈ ([u3SubB, w03SubB, w13SubB, w3Sub 2] : List NonTop4)
    · rcases (by simpa using hmem : v = u3SubB ∨ v = w03SubB ∨ v = w13SubB ∨ v = w3Sub 2) with rfl | rfl | rfl | rfl
      · exact (hRds u3SubB (by simp)).2 hm
      · exact (hRds w03SubB (by simp)).2 hm
      · exact hv1 rfl
      · exact hv2 rfl
    · exact hR2_only4 v hmem (hR2ssub hm)
  -- 4. Plug `R1s, R2s` (depending ONLY on `{w13, y2}`) into `(R₃)` (`R(U₁) = R(U₃)`):
  -- Vary `L₃.u₂ = (0,0,1,0,0)` (bit 1 = 0, bit 2 = 1 → `Z₂` fixed, bit 3 = 0) → moves ONLY `Z₃ = U₁.y₂`, killing `y₂`!
  -- Then `U₁.w13 = e03 ≠ U₃.w13 = e02` kills `w13`!
  have hR13s_ev (a : InitialData 4 K)
      (haG : eval a (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
        clearedUpperEval P 3 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 3 R2) ≠ 0)
      (haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) :
      eval (upperProf P a 1) R1s * eval (upperProf P a 3) R2s =
        eval (upperProf P a 3) R1s * eval (upperProf P a 1) R2s := by
    simp only [map_mul, mul_ne_zero_iff] at haG
    obtain ⟨⟨ha13, hclR1⟩, hclR3⟩ := haG
    rw [eval_clearedUpperEval 1 hR2d a (fun k _ ↦ haA k)] at hclR1
    rw [eval_clearedUpperEval 3 hR2d a (fun k _ ↦ haA k)] at hclR3
    have h0 := hR1r_ev 3 hR3 a (by simp only [map_mul, mul_ne_zero_iff]; exact ha13) haA
    have hrs1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrs
    have hrs3 := congrArg (MvPolynomial.eval (upperProf P a 3)) hRrs
    simp only [map_mul] at hrs1 hrs3
    have hfac : eval (upperProf P a 1) R2 * eval (upperProf P a 3) R2 *
        (eval (upperProf P a 1) R1s * eval (upperProf P a 3) R2s -
         eval (upperProf P a 3) R1s * eval (upperProf P a 1) R2s) = 0 := by
      linear_combination eval (upperProf P a 1) R2s * eval (upperProf P a 3) R2s * h0 -
        eval (upperProf P a 3) R2 * eval (upperProf P a 3) R2s * hrs1 +
        eval (upperProf P a 1) R2 * eval (upperProf P a 1) R2s * hrs3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (right_ne_zero_of_mul hclR1) (right_ne_zero_of_mul hclR3)))
  have hG13_ne : clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
      clearedUpperEval P 3 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 3 R2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne)
      (clearedUpperEval_ne_zero hb.cand 1 hb.A010_deg hA010))
      (clearedUpperEval_ne_zero hb.cand 3 hb.A010_deg hA010))
      (clearedUpperEval_ne_zero hb.cand 1 hR2d hR2ne))
      (clearedUpperEval_ne_zero hb.cand 3 hR2d hR2ne)
  let e3u2 : InitialVertex 4 := lowerInitSub 3 u2SubB
  have hWy2_Rs : pairWronskian R1s R2s (w3Sub 2) = 0 := by
    rw [← show upSlot 1 3 = w3Sub 2 by decide]
    refine pairWronskian_eq_zero_of_solo_solved_upper hb.cand 1 3 (by decide) e3u2 u2SubB rfl
      (hR1sd _) (hR2sd _)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e3u2.1 1 = false) u hw heq)
      (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e3u2.1 1 = false) u hw heq)
      (fun m hm1 hm3 hmem ↦ by
        exfalso; have hm : m = 0 ∨ m = 2 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · rw [show upSlot 1 0 = w3Sub 0 by decide] at hmem; exact hR1s_only (w3Sub 0) (by decide) (by decide) hmem
        · rw [show upSlot 1 2 = w3Sub 1 by decide] at hmem; exact hR1s_only (w3Sub 1) (by decide) (by decide) hmem
        · rw [show upSlot 1 4 = w3Sub 3 by decide] at hmem; exact hR1s_only (w3Sub 3) (by decide) (by decide) hmem)
      (fun m hm1 hm3 hmem ↦ by
        exfalso; have hm : m = 0 ∨ m = 2 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · rw [show upSlot 1 0 = w3Sub 0 by decide] at hmem; exact hR2s_only (w3Sub 0) (by decide) (by decide) hmem
        · rw [show upSlot 1 2 = w3Sub 1 by decide] at hmem; exact hR2s_only (w3Sub 1) (by decide) (by decide) hmem
        · rw [show upSlot 1 4 = w3Sub 3 by decide] at hmem; exact hR2s_only (w3Sub 3) (by decide) (by decide) hmem)
      (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
        clearedUpperEval P 3 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 3 R2 *
        clearedUpperEval P 3 R2s)
      (mul_ne_zero hG13_ne (clearedUpperEval_ne_zero hb.cand 3 hR2sd hR2sne))
      (fun a ↦ eval (upperProf P a 3) R2s) (fun a ↦ eval (upperProf P a 3) R1s)
      (fun a haG haA ↦ by
        rw [map_mul] at haG; have hcl := right_ne_zero_of_mul haG
        rw [eval_clearedUpperEval 3 hR2sd a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
      (fun a t ↦ eval_upperProf_update_indep hMA 3 e3u2 R2s
        (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e3u2.1 3 = false) u hw heq)
        (fun m hm3 hmem ↦ by
          have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 := by fin_cases m <;> simp_all
          rcases hm with rfl | rfl | rfl | rfl
          · exfalso; rw [show upSlot 3 0 = w3Sub 0 by decide] at hmem; exact hR2s_only (w3Sub 0) (by decide) (by decide) hmem
          · exfalso; rw [show upSlot 3 1 = w3Sub 1 by decide] at hmem; exact hR2s_only (w3Sub 1) (by decide) (by decide) hmem
          · decide
          · exfalso; rw [show upSlot 3 4 = w3Sub 3 by decide] at hmem; exact hR2s_only (w3Sub 3) (by decide) (by decide) hmem) a t)
      (fun a t ↦ eval_upperProf_update_indep hMA 3 e3u2 R1s
        (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : e3u2.1 3 = false) u hw heq)
        (fun m hm3 hmem ↦ by
          have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 := by fin_cases m <;> simp_all
          rcases hm with rfl | rfl | rfl | rfl
          · exfalso; rw [show upSlot 3 0 = w3Sub 0 by decide] at hmem; exact hR1s_only (w3Sub 0) (by decide) (by decide) hmem
          · exfalso; rw [show upSlot 3 1 = w3Sub 1 by decide] at hmem; exact hR1s_only (w3Sub 1) (by decide) (by decide) hmem
          · decide
          · exfalso; rw [show upSlot 3 4 = w3Sub 3 by decide] at hmem; exact hR1s_only (w3Sub 3) (by decide) (by decide) hmem) a t)
      (fun a haG haA ↦ by
        rw [map_mul] at haG; linear_combination hR13s_ev a (left_ne_zero_of_mul haG) haA)
  obtain ⟨R1t, R2t, hR1td, hR2td, hR2tne, hR1tsub, hR2tsub, hRdt, hRrt⟩ :=
    exists_reduced_ratio_of_dead_vars hR1sd hR2sd hR2sne [w3Sub 2]
      (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hWy2_Rs)
  have hR1ty : ∀ j : Fin 4, w3Sub j ∉ R1t.vars := fun j ↦ by
    fin_cases j
    · exact fun hm ↦ hR1s_only (w3Sub 0) (by decide) (by decide) (hR1tsub hm)
    · exact fun hm ↦ hR1s_only (w3Sub 1) (by decide) (by decide) (hR1tsub hm)
    · exact (hRdt (w3Sub 2) (by simp)).1
    · exact fun hm ↦ hR1s_only (w3Sub 3) (by decide) (by decide) (hR1tsub hm)
  have hR2ty : ∀ j : Fin 4, w3Sub j ∉ R2t.vars := fun j ↦ by
    fin_cases j
    · exact fun hm ↦ hR2s_only (w3Sub 0) (by decide) (by decide) (hR2tsub hm)
    · exact fun hm ↦ hR2s_only (w3Sub 1) (by decide) (by decide) (hR2tsub hm)
    · exact (hRdt (w3Sub 2) (by simp)).2
    · exact fun hm ↦ hR2s_only (w3Sub 3) (by decide) (by decide) (hR2tsub hm)
  have hWw13_t : pairWronskian R1t R2t w13SubB = 0 :=
    pairWronskian_eq_zero_of_direct_upper_eq hb.cand (by decide : (1 : Fin 5) ≠ 3)
      hR1td hR2td hR2tne hR1ty hR2ty
      (clearedUpperEval P 1 (AllZeroHyp.A0 P) * clearedUpperEval P 1 (A010 P) *
        clearedUpperEval P 3 (A010 P) * clearedUpperEval P 1 R2 * clearedUpperEval P 3 R2 *
        clearedUpperEval P 1 R2s * clearedUpperEval P 3 R2s)
      (mul_ne_zero (mul_ne_zero hG13_ne (clearedUpperEval_ne_zero hb.cand 1 hR2sd hR2sne))
        (clearedUpperEval_ne_zero hb.cand 3 hR2sd hR2sne))
      (fun a haG haA ↦ by
        simp only [map_mul, mul_ne_zero_iff] at haG
        obtain ⟨⟨ha13, hcl1⟩, hcl3⟩ := haG
        rw [eval_clearedUpperEval 1 hR2sd a (fun k _ ↦ haA k)] at hcl1
        rw [eval_clearedUpperEval 3 hR2sd a (fun k _ ↦ haA k)] at hcl3
        have h0 := hR13s_ev a (by simp only [map_mul, mul_ne_zero_iff]; exact ha13) haA
        have hr1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hRrt
        have hr3 := congrArg (MvPolynomial.eval (upperProf P a 3)) hRrt
        simp only [map_mul] at hr1 hr3
        have hfac : eval (upperProf P a 1) R2s * eval (upperProf P a 3) R2s *
            (eval (upperProf P a 1) R1t * eval (upperProf P a 3) R2t -
             eval (upperProf P a 3) R1t * eval (upperProf P a 1) R2t) = 0 := by
          linear_combination eval (upperProf P a 1) R2t * eval (upperProf P a 3) R2t * h0 -
            eval (upperProf P a 3) R2s * eval (upperProf P a 3) R2t * hr1 +
            eval (upperProf P a 1) R2s * eval (upperProf P a 1) R2t * hr3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (right_ne_zero_of_mul hcl1) (right_ne_zero_of_mul hcl3))))
      (by decide) (by decide)
  have hWall : ∀ v : NonTop4, pairWronskian R1t R2t v = 0 := fun v ↦ by
    by_cases hv : v = w13SubB
    · subst hv; exact hWw13_t
    · by_cases hv2 : v = w3Sub 2
      · subst hv2; exact pairWronskian_eq_zero_of_notMem (hR1ty 2) (hR2ty 2)
      · exact pairWronskian_eq_zero_of_notMem
          (fun hm ↦ hR1s_only v hv hv2 (hR1tsub hm))
          (fun hm ↦ hR2s_only v hv hv2 (hR2tsub hm))
  obtain ⟨c, hc⟩ := ratio_const_of_all_pairWronskian_zero hR1td hR2td hR2tne hWall
  have hB110_eq : B110 P = C c * A010 P := by
    have hfac0 : R2t * (R1s - C c * R2s) = 0 := by linear_combination hRrt + R2s * hc
    have hRs_eq : R1s = C c * R2s := sub_eq_zero.mp ((mul_eq_zero.mp hfac0).resolve_left hR2tne)
    have hfac1 : R2s * (R1 - C c * R2) = 0 := by linear_combination hRrs + R2 * hRs_eq
    have hR_eq : R1 = C c * R2 := sub_eq_zero.mp ((mul_eq_zero.mp hfac1).resolve_left hR2sne)
    have hfac2 : R2 * (B110 P - C c * A010 P) = 0 := by linear_combination hRrel + A010 P * hR_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac2).resolve_left hR2ne)
  have hB1_eq : AllZeroHyp.B1 P = C c * AllZeroHyp.A0 P := by
    have hfac : A010 P * (AllZeroHyp.B1 P - C c * AllZeroHyp.A0 P) = 0 := by
      linear_combination hBA_eq + AllZeroHyp.A0 P * hB110_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hA010)
  exact hb.not_B1_prop_A0 hB1_eq

/-- **Step 2 Case 2.2:** `A₀,₁₀ ≠ 0 ∧ Δ₁ = 0 → False`. -/
theorem step2_case22 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hA010 : A010 P ≠ 0) (hD1 : Delta1 P = 0) : False := by
  have hMA := hb.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  -- First show `B110 ≠ 0`: if `B110 = 0`, then `hD1` forces `B101 = 0`, contradicting `(M2)` (`r = 2`)!
  have hB110 : B110 P ≠ 0 := fun hB110_0 ↦ by
    have hB101_0 : B101 P = 0 := by
      have h0 : B101 P * A010 P = 0 := by
        have hd := hD1; unfold Delta1 at hd; rw [hB110_0, zero_mul, zero_sub, neg_eq_zero] at hd; exact hd
      exact (mul_eq_zero.mp h0).resolve_right hA010
    have hB1_eq : AllZeroHyp.B1 P = X w23SubB * X (w3Sub 1) * AllZeroHyp.B111 P := by
      have h := hb.B1_decomp; rw [hB110_0, hB101_0] at h; simpa using h
    -- `(M2)` (`r = 2`) gives `A₀(L₁) A₀,₁₀(U₂) = B₁(L₁) A₀,₀₁(U₂)`!
    have hpoly : rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval34 P 2 (A010 P) =
        rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval34 P 2 (A001 P) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (∏ m : Fin 5, lowerA4 (polyFn P) m) *
          rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
          rename (lowerInitSub 0) (AllZeroHyp.B1 P) * clearedUpperEval P 1 (AllZeroHyp.B1 P))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
          (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
          (rename_lowerInitSub_ne_zero 0 hb.B1_ne)) (clearedUpperEval_ne_zero hb.cand 1 hb.B1_deg hb.B1_ne))
        fun a haG ↦ ?_)
      simp only [map_mul, map_prod, eval_rename, mul_ne_zero_iff] at haG
      obtain ⟨⟨⟨⟨haAprod, ha0⟩, ha1⟩, hb0⟩, hcl1⟩ := haG
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp haAprod) m (Finset.mem_univ m)
      rw [eval_clearedUpperEval 1 hb.B1_deg a (fun k _ ↦ haA k)] at hcl1
      have hM2 := branchIIb_M2 hb.cand hb.hB0 hb.hA000 hb.hB100 hb.hA100 2 (Or.inl rfl) a
        ha0 ha1 hb0 (fun m _ _ ↦ haA m)
      change eval (upperProf P a 1) (AllZeroHyp.B1 P) *
          (eval (upperProf P a 2) (A010 P) -
            (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
              eval (upperProf P a 2) (A001 P)) =
        (eval (upperProf P a 2) (B110 P) -
          (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
            eval (upperProf P a 2) (B101 P)) * eval (upperProf P a 1) (AllZeroHyp.A0 P) at hM2
      rw [hB110_0, hB101_0, map_zero, mul_zero, sub_self, zero_mul] at hM2
      have h0 := (mul_eq_zero.mp hM2).resolve_left (right_ne_zero_of_mul hcl1)
      have hmul : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (A010 P) =
          eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A001 P) := by
        have hf : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
            (eval (upperProf P a 2) (A010 P) -
              eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
                eval (upperProf P a 2) (A001 P)) = 0 := by rw [h0, mul_zero]
        rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ ha1] at hf; exact sub_eq_zero.mp hf
      simp only [map_sub, map_mul, eval_rename,
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hb.A010_deg hb.A010_dead.1 hb.A010_dead.2.1 a (haA 3) (haA 4),
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hb.A001_deg hb.A001_dead.1 hb.A001_dead.2.1 a (haA 3) (haA 4)]
      linear_combination eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4) * hmul
    by_cases hA001_0 : A001 P = 0
    · have hcl0 : clearedUpperEval34 P 2 (A001 P) = 0 := by
        rw [hA001_0]; unfold clearedUpperEval34; rw [map_zero, map_zero]
        have h4 : clearedUpperEval4 P 2 (0 : MvPolynomial NonTop4 K) = 0 := by
          unfold clearedUpperEval4; rw [MvPolynomial.support_zero, Finset.sum_empty]
        rw [h4, mul_zero, mul_zero, sub_zero]
      rw [hcl0, mul_zero] at hpoly
      exact mul_ne_zero (rename_lowerInitSub_ne_zero 1 hb.hA0ne)
        (clearedUpperEval34_ne_zero hb.cand (by decide) (by decide) hb.A010_deg hA010
          hb.A010_dead.1 hb.A010_dead.2.1) hpoly
    · -- Set `w0V = 0` in `hpoly`: `B₁(L₁)|_{w0=0} = 0` while `A₀(L₁)|_{w0=0} = e12V * A001(L₁) ≠ 0`!
      have hw0_L1 : lowerInitSub 1 w23SubB = w0V := by decide
      have he12_L1 : lowerInitSub 1 (w3Sub 1) = e12V := by decide
      have hw0_ind : evalZeroVar w0V (clearedUpperEval34 P 2 (A010 P)) = clearedUpperEval34 P 2 (A010 P) := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4) (mul_ne_zero (hA_ne 3) (hA_ne 4)) fun b hbA ↦ ?_)
        rw [map_mul] at hbA
        have hb3 := left_ne_zero_of_mul hbA; have hb4 := right_ne_zero_of_mul hbA
        have hb3' : eval (update b w0V 0) (lowerA4 (polyFn P) 3) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_update_rename_lower_indep 3 w0V (by decide)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hb3
        have hb4' : eval (update b w0V 0) (lowerA4 (polyFn P) 4) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_update_rename_lower_indep 4 w0V (by decide)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hb4
        rw [map_sub, eval_evalZeroVar,
          eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
            hb.A010_deg hb.A010_dead.1 hb.A010_dead.2.1 _ hb3' hb4',
          eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
            hb.A010_deg hb.A010_dead.1 hb.A010_dead.2.1 _ hb3 hb4]
        have hA3_eq : eval (update b w0V 0) (lowerA4 (polyFn P) 3) = eval b (lowerA4 (polyFn P) 3) := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_update_rename_lower_indep 3 w0V (by decide), eval_rename]
        have hA4_eq : eval (update b w0V 0) (lowerA4 (polyFn P) 4) = eval b (lowerA4 (polyFn P) 4) := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_update_rename_lower_indep 4 w0V (by decide), eval_rename]
        have hU2_eq : eval (upperProf P (update b w0V 0) 2) (A010 P) = eval (upperProf P b 2) (A010 P) :=
          eval_upperProf_update_indep hMA 2 w0V (A010 P)
            (fun u _ hw heq ↦ upper_dir_ne_of_bit_false (by decide : w0V.1 2 = false) u hw heq)
            (fun m hm2 hmem ↦ by
              have hm : m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp_all
              rcases hm with rfl | rfl | rfl | rfl
              · exfalso; rw [show upSlot 2 0 = w3Sub 0 by decide] at hmem; exact hb.A010_dead.1 hmem
              · exfalso; rw [show upSlot 2 1 = w3Sub 1 by decide] at hmem; exact hb.A010_dead.2.1 hmem
              · decide
              · decide) b 0
        rw [hA3_eq, hA4_eq, hU2_eq, sub_self]
      have h0 := congrArg (evalZeroVar w0V) hpoly
      rw [map_mul, map_mul, hb.A0_decomp, hB1_eq] at h0
      simp only [map_add, map_mul, rename_X, hw0_L1, he12_L1, evalZeroVar_X_self,
        evalZeroVar_X_of_ne (by decide : e12V ≠ w0V),
        evalZeroVar_rename_lower_of_notMem hw0_L1 hb.A001_dead.2.2,
        hw0_ind, zero_mul, zero_add, mul_zero, add_zero] at h0
      have hprod : X e12V * rename (lowerInitSub 1) (A001 P) * clearedUpperEval34 P 2 (A010 P) = 0 := by
        linear_combination h0
      exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero e12V) (rename_lowerInitSub_ne_zero 1 hA001_0))
        (clearedUpperEval34_ne_zero hb.cand (by decide) (by decide) hb.A010_deg hA010
          hb.A010_dead.1 hb.A010_dead.2.1) hprod
  -- Master factorization of `A010(U_r) * (M2)` into `(E_r) ∨ (R_r)` for each `r ∈ {2, 3, 4}`!
  have hAlt (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
      (rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval P r (A010 P) =
        rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval P r (A001 P)) ∨
      (clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P r (A010 P) =
        clearedUpperEval P r (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P)) := by
    let Er := rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval P r (A010 P) -
        rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval P r (A001 P)
    let Rr := clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P r (A010 P) -
        clearedUpperEval P r (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P)
    suffices hprod : Rr * Er = 0 from (mul_eq_zero.mp hprod).symm.imp sub_eq_zero.mp sub_eq_zero.mp
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (∏ m : Fin 5, lowerA4 (polyFn P) m) *
        rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) (AllZeroHyp.B1 P))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
        (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
        (rename_lowerInitSub_ne_zero 0 hb.B1_ne)) fun a haG ↦ ?_
    simp only [map_mul, map_prod, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨⟨haAprod, ha0⟩, ha1⟩, hb0⟩ := haG
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp haAprod) m (Finset.mem_univ m)
    have hM2 := branchIIb_M2 hb.cand hb.hB0 hb.hA000 hb.hB100 hb.hA100 r hr a
      ha0 ha1 hb0 (fun m _ _ ↦ haA m)
    change eval (upperProf P a 1) (AllZeroHyp.B1 P) *
        (eval (upperProf P a r) (A010 P) -
          (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
            eval (upperProf P a r) (A001 P)) =
      (eval (upperProf P a r) (B110 P) -
        (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
          eval (upperProf P a r) (B101 P)) * eval (upperProf P a 1) (AllZeroHyp.A0 P) at hM2
    have hD1_r := congrArg (MvPolynomial.eval (upperProf P a r)) hD1
    simp only [Delta1, map_sub, map_mul, map_zero] at hD1_r
    have hmul : (eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a r) (A010 P) -
        eval (upperProf P a r) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P)) *
        (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a r) (A010 P) -
         eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a r) (A001 P)) = 0 := by
      have hcl : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
          (eval (upperProf P a 1) (AllZeroHyp.B1 P) *
            (eval (upperProf P a r) (A010 P) -
              eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
                eval (upperProf P a r) (A001 P)) -
          (eval (upperProf P a r) (B110 P) -
            eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
              eval (upperProf P a r) (B101 P)) * eval (upperProf P a 1) (AllZeroHyp.A0 P)) = 0 := by
        rw [sub_eq_zero.mpr hM2, mul_zero]
      have hcl' : eval (upperProf P a 1) (AllZeroHyp.B1 P) *
          (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a r) (A010 P) -
           eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a r) (A001 P)) =
        (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a r) (B110 P) -
         eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a r) (B101 P)) *
          eval (upperProf P a 1) (AllZeroHyp.A0 P) := by
        have hdiv : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
            (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) =
            eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) := mul_div_cancel₀ _ ha1
        linear_combination hcl +
          (eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a r) (A001 P) -
           eval (upperProf P a 1) (AllZeroHyp.A0 P) * eval (upperProf P a r) (B101 P)) * hdiv
      linear_combination eval (upperProf P a r) (A010 P) * hcl' +
        eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P) * hD1_r
    simp only [Rr, Er, map_mul, map_sub, eval_rename,
      eval_clearedUpperEval 1 hb.B1_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hb.A010_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hb.A001_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hb.B110_deg a (fun k _ ↦ haA k)]
    linear_combination (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
      (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) ^ 2 * hmul
  have hAlt2 := hAlt 2 (Or.inl rfl)
  have hAlt3 := hAlt 3 (Or.inr (Or.inl rfl))
  have hAlt4 := hAlt 4 (Or.inr (Or.inr rfl))
  -- Sub-step (a): Rule out `(E₂)`, so `(R₂)` holds!
  have hR2 : clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P 2 (A010 P) =
      clearedUpperEval P 2 (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) := by
    rcases hAlt2 with hE2 | hR2
    · exfalso
      have hE2_34 : rename (lowerInitSub 1) (AllZeroHyp.A0 P) * clearedUpperEval34 P 2 (A010 P) =
          rename (lowerInitSub 1) (AllZeroHyp.B1 P) * clearedUpperEval34 P 2 (A001 P) := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := ∏ m : Fin 5, lowerA4 (polyFn P) m) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) fun a haAprod ↦ ?_)
        rw [map_prod] at haAprod
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
          (Finset.prod_ne_zero_iff.mp haAprod) m (Finset.mem_univ m)
        have h0 := congrArg (MvPolynomial.eval a) hE2
        simp only [map_mul, eval_rename,
          eval_clearedUpperEval 2 hb.A010_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 2 hb.A001_deg a (fun k _ ↦ haA k)] at h0
        have hpne : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
        have hev : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (A010 P) =
            eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A001 P) := by
          have hfac : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
              (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (A010 P) -
               eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A001 P)) = 0 := by
            linear_combination h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpne)
        simp only [map_sub, map_mul, eval_rename,
          eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
            hb.A010_deg hb.A010_dead.1 hb.A010_dead.2.1 a (haA 3) (haA 4),
          eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
            hb.A001_deg hb.A001_dead.1 hb.A001_dead.2.1 a (haA 3) (haA 4)]
        linear_combination eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4) * hev
      exact hb.step2_case22_not_E2 hA010 hB110 hD1 hE2_34 hAlt3 hAlt4
    · exact hR2
  -- From `(R₂)` + `pairWronskian_upSlot1_eq_zero`, deduce `W_{y1}(B1, A0) = 0` → `B1 * A010 = B110 * A0`!
  have hWy1_BA : pairWronskian (AllZeroHyp.B1 P) (AllZeroHyp.A0 P) (w3Sub 1) = 0 := by
    rw [← show upSlot 1 2 = w3Sub 1 by decide]
    refine pairWronskian_upSlot1_eq_zero hb.cand hb.B1_deg hb.A0_deg hb.A010_deg hA010
      hb.B110_dead.2.1 hb.A010_dead.2.1 (Or.inl rfl) 1 one_ne_zero fun a _ haA ↦ ?_
    have h0 := congrArg (MvPolynomial.eval a) hR2
    simp only [map_mul,
      eval_clearedUpperEval 1 hb.B1_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 2 hb.A010_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 2 hb.B110_deg a (fun k _ ↦ haA k)] at h0
    have hp1 : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
    have hp2 : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
    have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A010 P) -
         eval (upperProf P a 2) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P)) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1 hp2))
  have hBA_eq : AllZeroHyp.B1 P * A010 P = B110 P * AllZeroHyp.A0 P := by
    have hW := pairWronskian_eq_pderiv_evalZeroVar (hb.B1_deg (w3Sub 1)) (hb.A0_deg (w3Sub 1))
    rw [hWy1_BA] at hW
    have hezB : evalZeroVar (w3Sub 1) (AllZeroHyp.B1 P) = X w23SubB * B110 P := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB (AllZeroHyp.B1 P)).trans (hb.B1_deg w23SubB))
      rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hb.B1_deg w23SubB), hb.hB100, add_zero] at h0; exact h0
    have hezA : evalZeroVar (w3Sub 1) (AllZeroHyp.A0 P) = X w23SubB * A010 P := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB (AllZeroHyp.A0 P)).trans (hb.A0_deg w23SubB))
      rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hb.A0_deg w23SubB), hb.hA000, add_zero] at h0; exact h0
    have hpdB : pderiv (w3Sub 1) (AllZeroHyp.B1 P) = B101 P + X w23SubB * AllZeroHyp.B111 P := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB (AllZeroHyp.B1 P)).trans (hb.B1_deg w23SubB))
      linear_combination h0
    have hpdA : pderiv (w3Sub 1) (AllZeroHyp.A0 P) = A001 P + X w23SubB * AllZeroHyp.A011 P := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB (AllZeroHyp.A0 P)).trans (hb.A0_deg w23SubB))
      linear_combination h0
    rw [hezB, hezA, hpdB, hpdA] at hW
    have hfac : X w23SubB ^ 2 * (AllZeroHyp.B111 P * A010 P - B110 P * AllZeroHyp.A011 P) = 0 := by
      linear_combination -hW + X w23SubB * hD1
    have h11 : AllZeroHyp.B111 P * A010 P = B110 P * AllZeroHyp.A011 P :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (MvPolynomial.X_ne_zero w23SubB)))
    rw [hb.B1_decomp, hb.A0_decomp]
    linear_combination -X (w3Sub 1) * hD1 + X w23SubB * X (w3Sub 1) * h11
  -- Sub-step (b): Rule out `(E₃)` and `(E₄)` directly!
  have hR3 : clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P 3 (A010 P) =
      clearedUpperEval P 3 (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) :=
    hAlt3.resolve_left fun hE3 ↦ hb.step2_case22_not_E3 hA010 hB110 hBA_eq hR2 hE3 hAlt4
  have hR4 : clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P 4 (A010 P) =
      clearedUpperEval P 4 (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) :=
    hAlt4.resolve_left fun hE4 ↦ hb.step2_case22_not_E4 hA010 hB110 hBA_eq hR2 hR3 hE4
  -- Sub-step (c): Close `(R₂) ∧ (R₃) ∧ (R₄)` via committed `(K2)` (`ratio_const_of_equal_upper1_234`)!
  obtain ⟨c, hc⟩ := ratio_const_of_equal_upper1_234 hb.cand hb.B1_deg hb.A0_deg hb.B110_deg hb.A010_deg
    (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))
    (notMem_vars_evalZeroVar _ _) hb.B110_dead.2.1 hb.A010_dead.2.1 hb.hA0ne hA010
    (fun hWy j ↦ by
      fin_cases j
      · exact pairWronskian_eq_zero_of_notMem hb.B110_dead.1 hb.A010_dead.1
      · exact pairWronskian_eq_zero_of_notMem hb.B110_dead.2.1 hb.A010_dead.2.1
      · have hW := congrArg (evalZeroVar (w3Sub 1)) (hWy 2)
        have hezB : evalZeroVar (w3Sub 1) (AllZeroHyp.B1 P) = X w23SubB * B110 P := by
          have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB (AllZeroHyp.B1 P)).trans (hb.B1_deg w23SubB))
          rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hb.B1_deg w23SubB), hb.hB100, add_zero] at h0; exact h0
        have hezA : evalZeroVar (w3Sub 1) (AllZeroHyp.A0 P) = X w23SubB * A010 P := by
          have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB (AllZeroHyp.A0 P)).trans (hb.A0_deg w23SubB))
          rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hb.A0_deg w23SubB), hb.hA000, add_zero] at h0; exact h0
        have hpB : evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) (AllZeroHyp.B1 P)) = X w23SubB * pderiv (w3Sub 2) (B110 P) := by
          rw [evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w3Sub 2) (hb.B1_deg (w3Sub 2)), hezB,
            Derivation.leibniz, pderiv_X_of_ne (by decide : w23SubB ≠ w3Sub 2)]; simp [smul_eq_mul]
        have hpA : evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) (AllZeroHyp.A0 P)) = X w23SubB * pderiv (w3Sub 2) (A010 P) := by
          rw [evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w3Sub 2) (hb.A0_deg (w3Sub 2)), hezA,
            Derivation.leibniz, pderiv_X_of_ne (by decide : w23SubB ≠ w3Sub 2)]; simp [smul_eq_mul]
        unfold pairWronskian at hW ⊢
        rw [map_sub, map_mul, map_mul, map_zero, hezB, hezA, hpB, hpA] at hW
        have hfac : X w23SubB ^ 2 * (pderiv (w3Sub 2) (B110 P) * A010 P - B110 P * pderiv (w3Sub 2) (A010 P)) = 0 := by
          linear_combination hW
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (MvPolynomial.X_ne_zero w23SubB))
      · have hW := congrArg (evalZeroVar (w3Sub 1)) (hWy 3)
        have hezB : evalZeroVar (w3Sub 1) (AllZeroHyp.B1 P) = X w23SubB * B110 P := by
          have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB (AllZeroHyp.B1 P)).trans (hb.B1_deg w23SubB))
          rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hb.B1_deg w23SubB), hb.hB100, add_zero] at h0; exact h0
        have hezA : evalZeroVar (w3Sub 1) (AllZeroHyp.A0 P) = X w23SubB * A010 P := by
          have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB (AllZeroHyp.A0 P)).trans (hb.A0_deg w23SubB))
          rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hb.A0_deg w23SubB), hb.hA000, add_zero] at h0; exact h0
        have hpB : evalZeroVar (w3Sub 1) (pderiv (w3Sub 3) (AllZeroHyp.B1 P)) = X w23SubB * pderiv (w3Sub 3) (B110 P) := by
          rw [evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w3Sub 3) (hb.B1_deg (w3Sub 3)), hezB,
            Derivation.leibniz, pderiv_X_of_ne (by decide : w23SubB ≠ w3Sub 3)]; simp [smul_eq_mul]
        have hpA : evalZeroVar (w3Sub 1) (pderiv (w3Sub 3) (AllZeroHyp.A0 P)) = X w23SubB * pderiv (w3Sub 3) (A010 P) := by
          rw [evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w3Sub 3) (hb.A0_deg (w3Sub 3)), hezA,
            Derivation.leibniz, pderiv_X_of_ne (by decide : w23SubB ≠ w3Sub 3)]; simp [smul_eq_mul]
        unfold pairWronskian at hW ⊢
        rw [map_sub, map_mul, map_mul, map_zero, hezB, hezA, hpB, hpA] at hW
        have hfac : X w23SubB ^ 2 * (pderiv (w3Sub 3) (B110 P) * A010 P - B110 P * pderiv (w3Sub 3) (A010 P)) = 0 := by
          linear_combination hW
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (MvPolynomial.X_ne_zero w23SubB)))
    1 one_ne_zero (fun a _ haA r hr ↦ by
      have hRr : clearedUpperEval P 1 (AllZeroHyp.B1 P) * clearedUpperEval P r (A010 P) =
          clearedUpperEval P r (B110 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) := by
        rcases hr with rfl | rfl | rfl
        · exact hR2
        · exact hR3
        · exact hR4
      have h0 := congrArg (MvPolynomial.eval a) hRr
      simp only [map_mul,
        eval_clearedUpperEval 1 hb.B1_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval r hb.A010_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval r hb.B110_deg a (fun k _ ↦ haA k)] at h0
      have hp1 : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
      have hpr : (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
      have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) *
          (eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a r) (A010 P) -
           eval (upperProf P a r) (B110 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P)) = 0 := by
        linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1 hpr)))
  exact hb.not_B1_prop_A0 hc

/-- **Step 2 Case 2.3:** `A₀,₁₀ = 0 ∧ A₀,₀₁ ≠ 0 ∧ Δ₁ = 0 → False` (closes directly via `(K2)`). -/
theorem step2_case23 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hA010 : A010 P = 0) (hA001 : A001 P ≠ 0) (hD1 : Delta1 P = 0) : False := by
  have hMA := hb.cand.multiAffine
  have hB110 : B110 P = 0 := by
    have hd := hD1; unfold Delta1 at hd; rw [hA010, mul_zero, sub_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_right hA001
  have hrel (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) (a : InitialData 4 K)
      (haG : eval a (rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) (AllZeroHyp.B1 P) * rename (lowerInitSub 1) (AllZeroHyp.B1 P)) ≠ 0)
      (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a r) (A001 P) =
        eval (upperProf P a r) (B101 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P) := by
    simp only [map_mul, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨⟨ha0, ha1⟩, hb0⟩, hb1⟩ := haG
    have hM2 := branchIIb_M2 hb.cand hb.hB0 hb.hA000 hb.hB100 hb.hA100 r hr a
      ha0 ha1 hb0 (fun m _ _ ↦ haA m)
    change eval (upperProf P a 1) (AllZeroHyp.B1 P) *
        (eval (upperProf P a r) (A010 P) -
          (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
            eval (upperProf P a r) (A001 P)) =
      (eval (upperProf P a r) (B110 P) -
        (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
          eval (upperProf P a r) (B101 P)) * eval (upperProf P a 1) (AllZeroHyp.A0 P) at hM2
    rw [hA010, hB110, map_zero, zero_sub, zero_sub] at hM2
    have hc1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0 :=
      div_ne_zero hb1 ha1
    have hfac : (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
        (eval (upperProf P a 1) (AllZeroHyp.B1 P) * eval (upperProf P a r) (A001 P) -
         eval (upperProf P a r) (B101 P) * eval (upperProf P a 1) (AllZeroHyp.A0 P)) = 0 := by
      linear_combination -hM2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc1)
  have hGopen_ne : rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (AllZeroHyp.B1 P) * rename (lowerInitSub 1) (AllZeroHyp.B1 P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hb.hA0ne)
      (rename_lowerInitSub_ne_zero 1 hb.hA0ne)) (rename_lowerInitSub_ne_zero 0 hb.B1_ne))
      (rename_lowerInitSub_ne_zero 1 hb.B1_ne)
  have hB101 : B101 P ≠ 0 := fun h0 ↦ by
    apply hA001
    refine eq_zero_of_eval_upperProf_zero hb.cand 2 (A001 P)
      (rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) (AllZeroHyp.B1 P) * rename (lowerInitSub 1) (AllZeroHyp.B1 P) *
        clearedUpperEval P 1 (AllZeroHyp.B1 P))
      (mul_ne_zero hGopen_ne (clearedUpperEval_ne_zero hb.cand 1 hb.B1_deg hb.B1_ne)) fun a haG haA ↦ ?_
    rw [map_mul] at haG
    have hcl := right_ne_zero_of_mul haG
    rw [eval_clearedUpperEval 1 hb.B1_deg a (fun k _ ↦ haA k)] at hcl
    have heq := hrel 2 (Or.inl rfl) a (left_ne_zero_of_mul haG) haA
    rw [h0, map_zero, zero_mul] at heq
    exact (mul_eq_zero.mp heq).resolve_left (right_ne_zero_of_mul hcl)
  obtain ⟨c, hc⟩ := ratio_const_of_equal_upper1_234 hb.cand hb.B1_deg hb.A0_deg hb.B101_deg hb.A001_deg
    (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))
    (notMem_vars_evalZeroVar _ _) hb.B101_dead.2.1 hb.A001_dead.2.1 hb.hA0ne hA001
    (fun hWy j ↦ by
      fin_cases j
      · exact pairWronskian_eq_zero_of_notMem hb.B101_dead.1 hb.A001_dead.1
      · exact pairWronskian_eq_zero_of_notMem hb.B101_dead.2.1 hb.A001_dead.2.1
      · have hW := congrArg (evalZeroVar w23SubB) (hWy 2)
        have hezB : evalZeroVar w23SubB (AllZeroHyp.B1 P) = X (w3Sub 1) * B101 P := by
          have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w23SubB (w3Sub 1) (AllZeroHyp.B1 P)).trans (hb.B1_deg (w3Sub 1)))
          rw [← evalZeroVar_pderiv (by decide : w23SubB ≠ w3Sub 1) (hb.B1_deg (w3Sub 1)), evalZeroVar_comm, hb.hB100, add_zero] at h0; exact h0
        have hezA : evalZeroVar w23SubB (AllZeroHyp.A0 P) = X (w3Sub 1) * A001 P := by
          have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w23SubB (w3Sub 1) (AllZeroHyp.A0 P)).trans (hb.A0_deg (w3Sub 1)))
          rw [← evalZeroVar_pderiv (by decide : w23SubB ≠ w3Sub 1) (hb.A0_deg (w3Sub 1)), evalZeroVar_comm (w3Sub 1) w23SubB (AllZeroHyp.A0 P), hb.hA000, add_zero] at h0; exact h0
        have hpB : evalZeroVar w23SubB (pderiv (w3Sub 2) (AllZeroHyp.B1 P)) = X (w3Sub 1) * pderiv (w3Sub 2) (B101 P) := by
          rw [evalZeroVar_pderiv (by decide : w23SubB ≠ w3Sub 2) (hb.B1_deg (w3Sub 2)), hezB,
            Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2)]; simp [smul_eq_mul]
        have hpA : evalZeroVar w23SubB (pderiv (w3Sub 2) (AllZeroHyp.A0 P)) = X (w3Sub 1) * pderiv (w3Sub 2) (A001 P) := by
          rw [evalZeroVar_pderiv (by decide : w23SubB ≠ w3Sub 2) (hb.A0_deg (w3Sub 2)), hezA,
            Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2)]; simp [smul_eq_mul]
        unfold pairWronskian at hW ⊢
        rw [map_sub, map_mul, map_mul, map_zero, hezB, hezA, hpB, hpA] at hW
        have hfac : X (w3Sub 1) ^ 2 * (pderiv (w3Sub 2) (B101 P) * A001 P - B101 P * pderiv (w3Sub 2) (A001 P)) = 0 := by
          linear_combination hW
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (MvPolynomial.X_ne_zero (w3Sub 1)))
      · have hW := congrArg (evalZeroVar w23SubB) (hWy 3)
        have hezB : evalZeroVar w23SubB (AllZeroHyp.B1 P) = X (w3Sub 1) * B101 P := by
          have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w23SubB (w3Sub 1) (AllZeroHyp.B1 P)).trans (hb.B1_deg (w3Sub 1)))
          rw [← evalZeroVar_pderiv (by decide : w23SubB ≠ w3Sub 1) (hb.B1_deg (w3Sub 1)), evalZeroVar_comm, hb.hB100, add_zero] at h0; exact h0
        have hezA : evalZeroVar w23SubB (AllZeroHyp.A0 P) = X (w3Sub 1) * A001 P := by
          have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w23SubB (w3Sub 1) (AllZeroHyp.A0 P)).trans (hb.A0_deg (w3Sub 1)))
          rw [← evalZeroVar_pderiv (by decide : w23SubB ≠ w3Sub 1) (hb.A0_deg (w3Sub 1)), evalZeroVar_comm (w3Sub 1) w23SubB (AllZeroHyp.A0 P), hb.hA000, add_zero] at h0; exact h0
        have hpB : evalZeroVar w23SubB (pderiv (w3Sub 3) (AllZeroHyp.B1 P)) = X (w3Sub 1) * pderiv (w3Sub 3) (B101 P) := by
          rw [evalZeroVar_pderiv (by decide : w23SubB ≠ w3Sub 3) (hb.B1_deg (w3Sub 3)), hezB,
            Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 3)]; simp [smul_eq_mul]
        have hpA : evalZeroVar w23SubB (pderiv (w3Sub 3) (AllZeroHyp.A0 P)) = X (w3Sub 1) * pderiv (w3Sub 3) (A001 P) := by
          rw [evalZeroVar_pderiv (by decide : w23SubB ≠ w3Sub 3) (hb.A0_deg (w3Sub 3)), hezA,
            Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 3)]; simp [smul_eq_mul]
        unfold pairWronskian at hW ⊢
        rw [map_sub, map_mul, map_mul, map_zero, hezB, hezA, hpB, hpA] at hW
        have hfac : X (w3Sub 1) ^ 2 * (pderiv (w3Sub 3) (B101 P) * A001 P - B101 P * pderiv (w3Sub 3) (A001 P)) = 0 := by
          linear_combination hW
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (MvPolynomial.X_ne_zero (w3Sub 1))))
    _ hGopen_ne (fun a haG haA r hr ↦ hrel r hr a haG haA)
  exact hb.not_B1_prop_A0 hc

/-- **Step 2 Main Theorem (`Delta1_ne_zero`):** Under `BranchIIbHyp P`,
`Δ₁ := B₁,₁₀ A₀,₀₁ - B₁,₀₁ A₀,₁₀ ≠ 0`. -/
theorem Delta1_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    Delta1 P ≠ 0 := fun hD1 ↦ by
  by_cases hA010 : A010 P = 0
  · by_cases hA001 : A001 P = 0
    · exact hb.step2_case21 hA010 hA001
    · exact hb.step2_case23 hA010 hA001 hD1
  · exact hb.step2_case22 hA010 hD1

/-! ## 3. Step 3: Universal 3-Variable Cleared `(M1')` Identity & Elimination of Cases 3a–3e -/

/-- **Universal 3-variable cleared `(M1')` identity (`clearedM1'_xyz_eq_zero`):**
Fix any `a : InitialData 4 K` on the nonempty open locus where `lowerA4 3, lowerA4 4 ≠ 0` and
`A₀(L₀), A₀(L₁), B₁(L₀), lowerA4 2, A₀(U₁) ≠ 0`. Varying `(e02V, e12V, w0V) = (x, y, z)` over ALL
`(x, y, z) ∈ K^3` satisfies the cleared `(M1')` (`r = 2`) polynomial identity `Φ(x, y, z) = 0`!
Used for Step 3 (Cases 3a, 3b, 3c–3e) AND reused in Step 4 (Case `mA`). -/
theorem clearedM1'_xyz_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (a : InitialData 4 K)
    (haA0_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0)
    (haA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0)
    (haB1_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.B1 P) ≠ 0)
    (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
    (haU1A0 : eval (upperProf P a 1) (AllZeroHyp.A0 P) ≠ 0) :
    ∀ x y z : K,
      let A0_L0 := z * eval (a ∘ lowerInitSub 0) (A010 P) + x * eval (a ∘ lowerInitSub 0) (A001 P) +
          z * x * eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P)
      let B1_L0 := z * eval (a ∘ lowerInitSub 0) (B110 P) + x * eval (a ∘ lowerInitSub 0) (B101 P) +
          z * x * eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P)
      let A0_L1 := z * eval (a ∘ lowerInitSub 1) (A010 P) + y * eval (a ∘ lowerInitSub 1) (A001 P) +
          z * y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P)
      let B1_L1 := z * eval (a ∘ lowerInitSub 1) (B110 P) + y * eval (a ∘ lowerInitSub 1) (B101 P) +
          z * y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)
      let A0_L2 := z * eval (a ∘ lowerInitSub 2) (A010 P) + y * eval (a ∘ lowerInitSub 2) (A001 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P)
      let B1_L2 := z * eval (a ∘ lowerInitSub 2) (B110 P) + y * eval (a ∘ lowerInitSub 2) (B101 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P)
      let A1_L2 := z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P)
      let D2 := A0_L2 + x * A1_L2
      let N2 := -x * B1_L2
      let A0_U0_cl := D2 * y * eval (upperProf P a 0) (A010 P) +
          N2 * (eval (upperProf P a 0) (A001 P) + y * eval (upperProf P a 0) (AllZeroHyp.A011 P))
      let B1_U0_cl := D2 * y * eval (upperProf P a 0) (B110 P) +
          N2 * (eval (upperProf P a 0) (B101 P) + y * eval (upperProf P a 0) (AllZeroHyp.B111 P))
      B1_L0 * A0_L1 * A0_U0_cl *
          (A0_L1 * eval (upperProf P a 2) (B110 P) - B1_L1 * eval (upperProf P a 2) (B101 P)) =
        B1_L1 * A0_L0 * B1_U0_cl *
          (A0_L1 * eval (upperProf P a 2) (A010 P) - B1_L1 * eval (upperProf P a 2) (A001 P)) := by
  have hMA := hb.cand.multiAffine
  let upd3 : (Fin 3 → K) → InitialData 4 K := fun v ↦
    update (update (update a e02V (v 0)) e12V (v 1)) w0V (v 2)
  let emb3 : MvPolynomial (InitialVertex 4) K →+* MvPolynomial (Fin 3) K :=
    MvPolynomial.eval₂Hom C (fun w ↦
      if w = w0V then X 2 else if w = e12V then X 1 else if w = e02V then X 0 else C (a w))
  have heval_emb3 (q : MvPolynomial (InitialVertex 4) K) (v : Fin 3 → K) :
      eval v (emb3 q) = eval (upd3 v) q := by
    change eval v (eval₂ C _ q) = _
    rw [eval_eval₂]; change eval₂ _ _ _ = eval₂ (RingHom.id K) _ _
    refine eval₂_congr_vars (by ext; simp) fun w _ ↦ ?_
    dsimp only [upd3]
    by_cases hw0 : w = w0V
    · subst hw0; simp
    · by_cases he12 : w = e12V
      · subst he12; simp [hw0]
      · by_cases he02 : w = e02V
        · subst he02; simp [hw0, he12]
        · simp [hw0, he12, he02]
  let A0_L0p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 0) (A010 P)) +
      X 0 * C (eval (a ∘ lowerInitSub 0) (A001 P)) + X 2 * X 0 * C (eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P))
  let B1_L0p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 0) (B110 P)) +
      X 0 * C (eval (a ∘ lowerInitSub 0) (B101 P)) + X 2 * X 0 * C (eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P))
  let A0_L1p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 1) (A010 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 1) (A001 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P))
  let B1_L1p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 1) (B110 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 1) (B101 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P))
  let A0_L2p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 2) (A010 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 2) (A001 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P))
  let B1_L2p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 2) (B110 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 2) (B101 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P))
  let A1_L2p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P))
  let D2p : MvPolynomial (Fin 3) K := A0_L2p + X 0 * A1_L2p
  let N2p : MvPolynomial (Fin 3) K := -X 0 * B1_L2p
  let A0_U0p : MvPolynomial (Fin 3) K := D2p * X 1 * C (eval (upperProf P a 0) (A010 P)) +
      N2p * (C (eval (upperProf P a 0) (A001 P)) + X 1 * C (eval (upperProf P a 0) (AllZeroHyp.A011 P)))
  let B1_U0p : MvPolynomial (Fin 3) K := D2p * X 1 * C (eval (upperProf P a 0) (B110 P)) +
      N2p * (C (eval (upperProf P a 0) (B101 P)) + X 1 * C (eval (upperProf P a 0) (AllZeroHyp.B111 P)))
  let Phi : MvPolynomial (Fin 3) K :=
    B1_L0p * A0_L1p * A0_U0p *
        (A0_L1p * C (eval (upperProf P a 2) (B110 P)) - B1_L1p * C (eval (upperProf P a 2) (B101 P))) -
    B1_L1p * A0_L0p * B1_U0p *
        (A0_L1p * C (eval (upperProf P a 2) (A010 P)) - B1_L1p * C (eval (upperProf P a 2) (A001 P)))
  let Qbad : MvPolynomial (Fin 3) K := emb3 (
    rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
    rename (lowerInitSub 0) (AllZeroHyp.B1 P) * lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 2 *
    clearedUpperEval P 1 (AllZeroHyp.A0 P))
  have hQbad_ne : Qbad ≠ 0 := fun h0 ↦ by
    let v0 : Fin 3 → K := fun i ↦ if i = 0 then a e02V else if i = 1 then a e12V else a w0V
    have hv0_eq : upd3 v0 = a := by
      ext w; dsimp only [upd3, v0]
      by_cases hw0 : w = w0V
      · subst hw0; simp
      · by_cases he12 : w = e12V
        · subst he12; simp [hw0]
        · by_cases he02 : w = e02V
          · subst he02; simp [hw0, he12]
          · simp [hw0, he12, he02]
    have hev := congrArg (MvPolynomial.eval v0) h0
    rw [map_zero, heval_emb3, hv0_eq] at hev
    simp only [map_mul, eval_rename, eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hev
    have hp1 : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero haA0_0 haA0_1) haB1_0)
      (haA 0)) (haA 2)) (mul_ne_zero hp1 haU1A0) hev
  -- Helpers: `upd3 v` independence for `S₁₂`-polynomials on `L₀, L₁, L₂, U₀, U₂`:
  have hL0_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (hQw23 : w23SubB ∉ Q.vars) (v : Fin 3 → K) :
      eval (upd3 v ∘ lowerInitSub 0) Q = eval (a ∘ lowerInitSub 0) Q := by
    dsimp only [upd3]
    rw [comp_update_lowerInitSub_eq 0 w0V w23SubB (by decide), eval_update_of_notMem hQw23,
      comp_update_lower_of_bit_true 0 (by decide : e12V.1 0 = true),
      comp_update_lowerInitSub_eq 0 e02V (w3Sub 1) (by decide), eval_update_of_notMem hQy1]
  have hL1_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (hQw23 : w23SubB ∉ Q.vars) (v : Fin 3 → K) :
      eval (upd3 v ∘ lowerInitSub 1) Q = eval (a ∘ lowerInitSub 1) Q := by
    dsimp only [upd3]
    rw [comp_update_lowerInitSub_eq 1 w0V w23SubB (by decide), eval_update_of_notMem hQw23,
      comp_update_lowerInitSub_eq 1 e12V (w3Sub 1) (by decide), eval_update_of_notMem hQy1,
      comp_update_lower_of_bit_true 1 (by decide : e02V.1 1 = true)]
  have hL2_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
      (hQw23 : w23SubB ∉ Q.vars) (v : Fin 3 → K) :
      eval (upd3 v ∘ lowerInitSub 2) Q = eval (a ∘ lowerInitSub 2) Q := by
    dsimp only [upd3]
    rw [comp_update_lowerInitSub_eq 2 w0V w23SubB (by decide), eval_update_of_notMem hQw23,
      comp_update_lowerInitSub_eq 2 e12V (w3Sub 1) (by decide), eval_update_of_notMem hQy1,
      comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) (by decide), eval_update_of_notMem hQy0]
  have hU2_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (v : Fin 3 → K) :
      eval (upperProf P (upd3 v) 2) Q = eval (upperProf P a 2) Q := by
    have hstep (w : InitialVertex 4) (hw2 : w.1 2 = false) (hw3 : w.1 3 = true) (hw4 : w.1 4 = true)
        (b : InitialData 4 K) (t : K) :
        eval (upperProf P (update b w t) 2) Q = eval (upperProf P b 2) Q :=
      eval_upperProf_update_indep hMA 2 w Q
        (fun u _ hw heq ↦ upper_dir_ne_of_bit_false hw2 u hw heq)
        (fun m hm2 hmem ↦ by
          have hm : m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp_all
          rcases hm with rfl | rfl | rfl | rfl
          · exfalso; rw [show upSlot 2 0 = w3Sub 0 by decide] at hmem; exact hQy0 hmem
          · exfalso; rw [show upSlot 2 1 = w3Sub 1 by decide] at hmem; exact hQy1 hmem
          · exact hw3
          · exact hw4) b t
    dsimp only [upd3]
    rw [hstep w0V (by decide) (by decide) (by decide),
      hstep e12V (by decide) (by decide) (by decide),
      hstep e02V (by decide) (by decide) (by decide)]
  have hU0_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
      (hQw23 : w23SubB ∉ Q.vars) (v : Fin 3 → K) :
      eval (upperProf P (upd3 v) 0) Q = eval (upperProf P a 0) Q := by
    have hstep_bit0 (w : InitialVertex 4) (hw0 : w.1 0 = false) (hw3 : w.1 3 = true) (hw4 : w.1 4 = true)
        (b : InitialData 4 K) (t : K) :
        eval (upperProf P (update b w t) 0) Q = eval (upperProf P b 0) Q :=
      eval_upperProf_update_indep hMA 0 w Q
        (fun u _ hw heq ↦ upper_dir_ne_of_bit_false hw0 u hw heq)
        (fun m hm0 hmem ↦ by
          have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp_all
          rcases hm with rfl | rfl | rfl | rfl
          · exfalso; rw [show upSlot 0 1 = w3Sub 0 by decide] at hmem; exact hQy0 hmem
          · exfalso; rw [show upSlot 0 2 = w3Sub 1 by decide] at hmem; exact hQy1 hmem
          · exact hw3
          · exact hw4) b t
    dsimp only [upd3]
    rw [hstep_bit0 w0V (by decide) (by decide) (by decide)]
    rw [eval_upperProf_update_indep hMA 0 e12V Q
      (upper_dir_ne_of_notMem (v := w23SubB) (hv_lt := by decide) (by decide) hQw23)
      (fun m hm0 hmem ↦ by
        have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl | rfl
        · exfalso; rw [show upSlot 0 1 = w3Sub 0 by decide] at hmem; exact hQy0 hmem
        · exfalso; rw [show upSlot 0 2 = w3Sub 1 by decide] at hmem; exact hQy1 hmem
        · decide
        · decide)]
    exact hstep_bit0 e02V (by decide) (by decide) (by decide) a (v 0)
  have hPhi0 : Phi = 0 :=
    CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hQbad_ne fun v hv ↦ by
      rw [heval_emb3] at hv
      simp only [map_mul, eval_rename, mul_ne_zero_iff] at hv
      obtain ⟨⟨⟨⟨⟨hvA0_0, hvA0_1⟩, hvB1_0⟩, hvA0⟩, hvA2⟩, hvcl1⟩ := hv
      have hvA3 : eval (upd3 v) (lowerA4 (polyFn P) 3) ≠ 0 := by
        dsimp only [upd3]; rw [lowerA4_eq_rename_topASub hMA, eval_rename,
          comp_update_lower_of_bit_true 3 (by decide : w0V.1 3 = true),
          comp_update_lower_of_bit_true 3 (by decide : e12V.1 3 = true),
          comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true)]
        simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 3
      have hvA4 : eval (upd3 v) (lowerA4 (polyFn P) 4) ≠ 0 := by
        dsimp only [upd3]; rw [lowerA4_eq_rename_topASub hMA, eval_rename,
          comp_update_lower_of_bit_true 4 (by decide : w0V.1 4 = true),
          comp_update_lower_of_bit_true 4 (by decide : e12V.1 4 = true),
          comp_update_lower_of_bit_true 4 (by decide : e02V.1 4 = true)]
        simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 4
      have hvA_not1 : ∀ k ∈ Finset.univ.erase (1 : Fin 5), eval (upd3 v) (lowerA4 (polyFn P) k) ≠ 0 := fun k hk ↦ by
        have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
        have hcases : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp_all
        rcases hcases with rfl | rfl | rfl | rfl
        · exact hvA0
        · exact hvA2
        · exact hvA3
        · exact hvA4
      rw [eval_clearedUpperEval 1 hb.A0_deg (upd3 v) (fun k hk1 ↦ hvA_not1 k (Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩))] at hvcl1
      have hvU1A0 : eval (upperProf P (upd3 v) 1) (AllZeroHyp.A0 P) ≠ 0 := right_ne_zero_of_mul hvcl1
      have hM1' := branchIIb_M1_prime hb.cand hb.hB0 hb.hA000 hb.hB100 hb.hA100 2 (Or.inl rfl) (upd3 v)
        hvA0_0 hvA0_1 hvB1_0 hvU1A0 (fun m hm0 hm1 ↦ by
          have hm : m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp_all
          rcases hm with rfl | rfl | rfl
          · exact hvA2
          · exact hvA3
          · exact hvA4)
      -- Evaluate each piece on `upd3 v` in terms of `v 0, v 1, v 2`:
      have h0_w23 : (upd3 v ∘ lowerInitSub 0) w23SubB = v 2 := by
        change upd3 v (lowerInitSub 0 w23SubB) = v 2
        rw [show lowerInitSub 0 w23SubB = w0V by decide]; dsimp only [upd3]; simp
      have h0_y1 : (upd3 v ∘ lowerInitSub 0) (w3Sub 1) = v 0 := by
        change upd3 v (lowerInitSub 0 (w3Sub 1)) = v 0
        rw [show lowerInitSub 0 (w3Sub 1) = e02V by decide]; dsimp only [upd3]
        rw [update_of_ne (by decide : e02V ≠ w0V), update_of_ne (by decide : e02V ≠ e12V), update_self]
      have h1_w23 : (upd3 v ∘ lowerInitSub 1) w23SubB = v 2 := by
        change upd3 v (lowerInitSub 1 w23SubB) = v 2
        rw [show lowerInitSub 1 w23SubB = w0V by decide]; dsimp only [upd3]; simp
      have h1_y1 : (upd3 v ∘ lowerInitSub 1) (w3Sub 1) = v 1 := by
        change upd3 v (lowerInitSub 1 (w3Sub 1)) = v 1
        rw [show lowerInitSub 1 (w3Sub 1) = e12V by decide]; dsimp only [upd3]
        rw [update_of_ne (by decide : e12V ≠ w0V), update_self]
      have h2_y0 : (upd3 v ∘ lowerInitSub 2) (w3Sub 0) = v 0 := by
        change upd3 v (lowerInitSub 2 (w3Sub 0)) = v 0
        rw [show lowerInitSub 2 (w3Sub 0) = e02V by decide]; dsimp only [upd3]
        rw [update_of_ne (by decide : e02V ≠ w0V), update_of_ne (by decide : e02V ≠ e12V), update_self]
      have h2_w23 : (upd3 v ∘ lowerInitSub 2) w23SubB = v 2 := by
        change upd3 v (lowerInitSub 2 w23SubB) = v 2
        rw [show lowerInitSub 2 w23SubB = w0V by decide]; dsimp only [upd3]; simp
      have h2_y1 : (upd3 v ∘ lowerInitSub 2) (w3Sub 1) = v 1 := by
        change upd3 v (lowerInitSub 2 (w3Sub 1)) = v 1
        rw [show lowerInitSub 2 (w3Sub 1) = e12V by decide]; dsimp only [upd3]
        rw [update_of_ne (by decide : e12V ≠ w0V), update_self]
      have hA0L0 : eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P) = eval v A0_L0p := by
        rw [hb.A0_decomp]; simp only [A0_L0p, map_add, map_mul, eval_X, eval_C, h0_w23, h0_y1,
          hL0_ind (A010 P) hb.A010_dead.2.1 hb.A010_dead.2.2,
          hL0_ind (A001 P) hb.A001_dead.2.1 hb.A001_dead.2.2,
          hL0_ind (AllZeroHyp.A011 P) hb.A011_dead.2.1 hb.A011_dead.2.2]
      have hB1L0 : eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.B1 P) = eval v B1_L0p := by
        rw [hb.B1_decomp]; simp only [B1_L0p, map_add, map_mul, eval_X, eval_C, h0_w23, h0_y1,
          hL0_ind (B110 P) hb.B110_dead.2.1 hb.B110_dead.2.2,
          hL0_ind (B101 P) hb.B101_dead.2.1 hb.B101_dead.2.2,
          hL0_ind (AllZeroHyp.B111 P) hb.B111_dead.2.1 hb.B111_dead.2.2]
      have hA0L1 : eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) = eval v A0_L1p := by
        rw [hb.A0_decomp]; simp only [A0_L1p, map_add, map_mul, eval_X, eval_C, h1_w23, h1_y1,
          hL1_ind (A010 P) hb.A010_dead.2.1 hb.A010_dead.2.2,
          hL1_ind (A001 P) hb.A001_dead.2.1 hb.A001_dead.2.2,
          hL1_ind (AllZeroHyp.A011 P) hb.A011_dead.2.1 hb.A011_dead.2.2]
      have hB1L1 : eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) = eval v B1_L1p := by
        rw [hb.B1_decomp]; simp only [B1_L1p, map_add, map_mul, eval_X, eval_C, h1_w23, h1_y1,
          hL1_ind (B110 P) hb.B110_dead.2.1 hb.B110_dead.2.2,
          hL1_ind (B101 P) hb.B101_dead.2.1 hb.B101_dead.2.2,
          hL1_ind (AllZeroHyp.B111 P) hb.B111_dead.2.1 hb.B111_dead.2.2]
      have hD2_val : eval (upd3 v) (lowerA4 (polyFn P) 2) = eval v D2p := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, hb.A_eq, hb.A0_decomp, hb.A1_decomp]
        simp only [D2p, A0_L2p, A1_L2p, map_add, map_mul, eval_X, eval_C, h2_y0, h2_w23, h2_y1,
          hL2_ind (A010 P) hb.A010_dead.1 hb.A010_dead.2.1 hb.A010_dead.2.2,
          hL2_ind (A001 P) hb.A001_dead.1 hb.A001_dead.2.1 hb.A001_dead.2.2,
          hL2_ind (AllZeroHyp.A011 P) hb.A011_dead.1 hb.A011_dead.2.1 hb.A011_dead.2.2,
          hL2_ind (AllZeroHyp.A110 P)
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))))
            (notMem_vars_evalZeroVar _ _)
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg w23SubB))),
          hL2_ind (AllZeroHyp.A101 P)
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))))
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg (w3Sub 1))))
            (notMem_vars_evalZeroVar _ _),
          hL2_ind (AllZeroHyp.A111 P)
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg (w3Sub 1))))
            (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hb.A1_deg w23SubB)))]
      have hN2_val : -eval (upd3 v) (lowerB4 (polyFn P) 2) = eval v N2p := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hb.B_eq, hb.B1_decomp]
        simp only [N2p, B1_L2p, map_neg, map_add, map_mul, eval_X, eval_C, h2_y0, h2_w23, h2_y1,
          hL2_ind (B110 P) hb.B110_dead.1 hb.B110_dead.2.1 hb.B110_dead.2.2,
          hL2_ind (B101 P) hb.B101_dead.1 hb.B101_dead.2.1 hb.B101_dead.2.2,
          hL2_ind (AllZeroHyp.B111 P) hb.B111_dead.1 hb.B111_dead.2.1 hb.B111_dead.2.2]
        ring
      have hD2_ne : eval v D2p ≠ 0 := by rw [← hD2_val]; exact hvA2
      have hZ2_eq : eval v D2p * upperProf P (upd3 v) 0 (w3Sub 1) = eval v N2p := by
        rw [← show upSlot 0 2 = w3Sub 1 by decide, upperProf_upSlot P _ (by decide)]
        unfold lowerZ; simp only [Function.comp_id, hD2_val, hN2_val]; exact mul_div_cancel₀ _ hD2_ne
      have hU0_w23 : upperProf P (upd3 v) 0 w23SubB = v 1 := by
        rw [upperProf_eq_of_lt_eq P _ 0 w23SubB e12V (by decide) (by decide)]
        dsimp only [upd3]; rw [update_of_ne (by decide : e12V ≠ w0V), update_self]
      have hA0U0 : eval v D2p * eval (upperProf P (upd3 v) 0) (AllZeroHyp.A0 P) = eval v A0_U0p := by
        rw [hb.A0_decomp]; simp only [A0_U0p, map_add, map_mul, eval_X, eval_C, hU0_w23,
          hU0_ind (A010 P) hb.A010_dead.1 hb.A010_dead.2.1 hb.A010_dead.2.2,
          hU0_ind (A001 P) hb.A001_dead.1 hb.A001_dead.2.1 hb.A001_dead.2.2,
          hU0_ind (AllZeroHyp.A011 P) hb.A011_dead.1 hb.A011_dead.2.1 hb.A011_dead.2.2]
        linear_combination (eval (upperProf P a 0) (A001 P) + v 1 * eval (upperProf P a 0) (AllZeroHyp.A011 P)) * hZ2_eq
      have hB1U0 : eval v D2p * eval (upperProf P (upd3 v) 0) (AllZeroHyp.B1 P) = eval v B1_U0p := by
        rw [hb.B1_decomp]; simp only [B1_U0p, map_add, map_mul, eval_X, eval_C, hU0_w23,
          hU0_ind (B110 P) hb.B110_dead.1 hb.B110_dead.2.1 hb.B110_dead.2.2,
          hU0_ind (B101 P) hb.B101_dead.1 hb.B101_dead.2.1 hb.B101_dead.2.2,
          hU0_ind (AllZeroHyp.B111 P) hb.B111_dead.1 hb.B111_dead.2.1 hb.B111_dead.2.2]
        linear_combination (eval (upperProf P a 0) (B101 P) + v 1 * eval (upperProf P a 0) (AllZeroHyp.B111 P)) * hZ2_eq
      -- Clear `A0(L₀) * A0(L₁)^2 * D2` in `hM1'`!
      dsimp only at hM1'
      rw [hU2_ind (B110 P) hb.B110_dead.1 hb.B110_dead.2.1,
        hU2_ind (B101 P) hb.B101_dead.1 hb.B101_dead.2.1,
        hU2_ind (A010 P) hb.A010_dead.1 hb.A010_dead.2.1,
        hU2_ind (A001 P) hb.A001_dead.1 hb.A001_dead.2.1] at hM1'
      have hdiv0 : eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P) *
          (eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P)) =
          eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.B1 P) := mul_div_cancel₀ _ hvA0_0
      have hdiv1 : eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
          (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) =
          eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) := mul_div_cancel₀ _ hvA0_1
      have hcl : eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.B1 P) *
          eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
          (eval v D2p * eval (upperProf P (upd3 v) 0) (AllZeroHyp.A0 P)) *
          (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (B110 P) -
           eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (B101 P)) =
        eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) *
          eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P) *
          (eval v D2p * eval (upperProf P (upd3 v) 0) (AllZeroHyp.B1 P)) *
          (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (A010 P) -
           eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A001 P)) := by
        have hstep : eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P) *
            eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ^ 2 * eval v D2p *
            ((eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P)) *
              eval (upperProf P (upd3 v) 0) (AllZeroHyp.A0 P) *
              (eval (upperProf P a 2) (B110 P) -
                (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
                  eval (upperProf P a 2) (B101 P)) -
             (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
              eval (upperProf P (upd3 v) 0) (AllZeroHyp.B1 P) *
              (eval (upperProf P a 2) (A010 P) -
                (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
                  eval (upperProf P a 2) (A001 P))) = 0 := by rw [sub_eq_zero.mpr hM1', mul_zero]
        set c0 := eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P)
        set c1 := eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P)
        linear_combination hstep -
          eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval v D2p *
            eval (upperProf P (upd3 v) 0) (AllZeroHyp.A0 P) *
            (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (B110 P) -
             eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (B101 P)) * hdiv0 +
          eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P) * eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
            eval v D2p * c0 * eval (upperProf P (upd3 v) 0) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (B101 P) * hdiv1 +
          eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P) * eval v D2p *
            eval (upperProf P (upd3 v) 0) (AllZeroHyp.B1 P) *
            (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * eval (upperProf P a 2) (A010 P) -
             eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A001 P)) * hdiv1 -
          eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P) * eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) *
            eval v D2p * c1 * eval (upperProf P (upd3 v) 0) (AllZeroHyp.B1 P) * eval (upperProf P a 2) (A001 P) * hdiv1
      rw [hA0L0, hB1L0, hA0L1, hB1L1, hA0U0, hB1U0] at hcl
      simp only [Phi, map_sub, map_mul, eval_C]
      exact sub_eq_zero.mpr hcl
  intro x y z
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 3 ↦ if i = 0 then x else if i = 1 then y else z)) hPhi0
  simp only [Phi, A0_L0p, B1_L0p, A0_L1p, B1_L1p, A0_L2p, B1_L2p, A1_L2p, D2p, N2p, A0_U0p, B1_U0p,
    map_sub, map_add, map_mul, map_neg, map_zero, eval_X, eval_C, ↓reduceIte,
    show ((1 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 0) = False by decide,
    show ((2 : Fin 3) = 1) = False by decide] at hev
  exact sub_eq_zero.mp hev

/-- **Step 3 Case 3a:** `A₀,₁₀ = 0 ∧ B₁,₁₀ ≠ 0 ∧ A₀,₀₁ ≠ 0 ∧ B₁,₀₁ ≠ 0 → False`. -/
private theorem step3_case3a [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hA010 : A010 P = 0) (hB110 : B110 P ≠ 0) (hA001 : A001 P ≠ 0) (hB101 : B101 P ≠ 0) : False := by
  have hMA := hb.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  let G : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn P) m) *
      rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (AllZeroHyp.B1 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (A001 P) * rename (lowerInitSub 1) (B110 P) * rename (lowerInitSub 2) (B110 P) *
      clearedUpperEval P 0 (B101 P) * clearedUpperEval P 2 (A001 P)
  have hG : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
        (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
      (rename_lowerInitSub_ne_zero 0 hb.B1_ne)) (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne))
      (rename_lowerInitSub_ne_zero 0 hA001)) (rename_lowerInitSub_ne_zero 1 hB110))
      (rename_lowerInitSub_ne_zero 2 hB110)) (clearedUpperEval_ne_zero hb.cand 0 hb.B101_deg hB101))
      (clearedUpperEval_ne_zero hb.cand 2 hb.A001_deg hA001)
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG
  simp only [G, map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨haAprod, haA0_0⟩, haA0_1⟩, haB1_0⟩, hclU1⟩, haA001_0⟩, haB110_1⟩, haB110_2⟩, hclB101_0⟩, hclA001_2⟩ := ha
  have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
    (Finset.prod_ne_zero_iff.mp haAprod) m (Finset.mem_univ m)
  rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hclU1
  rw [eval_clearedUpperEval 0 hb.B101_deg a (fun k _ ↦ haA k)] at hclB101_0
  rw [eval_clearedUpperEval 2 hb.A001_deg a (fun k _ ↦ haA k)] at hclA001_2
  have hPhi := hb.clearedM1'_xyz_eq_zero a haA0_0 haA0_1 haB1_0 haA (right_ne_zero_of_mul hclU1)
  -- Set `x = 1, y = 0` and vary `z`: `Φ(1, 0, z) = -a001_U2 * b101_U0 * b110_1^2 * b110_2 * z^3 * (a001_0 + z * a011_0) = 0`!
  let p_z : Polynomial K := Polynomial.X * (Polynomial.C (eval (a ∘ lowerInitSub 0) (A001 P)) +
      Polynomial.C (eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P)) * Polynomial.X)
  have hp_z : p_z ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero haA001_0)
  obtain ⟨z, hz⟩ : ∃ z : K, p_z.eval z ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact hp_z (poly_eq_zero_of_eval_zero_outside p_z 1 one_ne_zero fun z _ ↦ hnot z)
  simp only [p_z, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_ne_zero_iff] at hz
  have h0 := hPhi 1 0 z
  dsimp only at h0
  simp only [hA010, map_zero] at h0
  have hfac : eval (upperProf P a 2) (A001 P) * eval (upperProf P a 0) (B101 P) *
      eval (a ∘ lowerInitSub 1) (B110 P) ^ 2 * eval (a ∘ lowerInitSub 2) (B110 P) * z ^ 3 *
      (eval (a ∘ lowerInitSub 0) (A001 P) + eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) * z) = 0 := by
    linear_combination -h0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (right_ne_zero_of_mul hclA001_2) (right_ne_zero_of_mul hclB101_0))
    (pow_ne_zero 2 haB110_1)) haB110_2) (pow_ne_zero 3 hz.1)) hz.2 hfac

/-- **Step 3 Case 3b:** `B₁,₁₀ = 0 ∧ A₀,₁₀ ≠ 0 ∧ A₀,₀₁ ≠ 0 ∧ B₁,₀₁ ≠ 0 → False`. -/
private theorem step3_case3b [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB110 : B110 P = 0) (hA010 : A010 P ≠ 0) (hA001 : A001 P ≠ 0) (hB101 : B101 P ≠ 0) : False := by
  have hMA := hb.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  let G : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn P) m) *
      rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (AllZeroHyp.B1 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) *
      rename (lowerInitSub 1) (A001 P) * rename (lowerInitSub 2) (A001 P) *
      clearedUpperEval P 0 (A010 P) * rename (lowerInitSub 0) (B101 P) *
      rename (lowerInitSub 1) (B101 P) * clearedUpperEval P 2 (B101 P)
  have hG : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
        (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
      (rename_lowerInitSub_ne_zero 0 hb.B1_ne)) (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne))
      (rename_lowerInitSub_ne_zero 1 hA001)) (rename_lowerInitSub_ne_zero 2 hA001))
      (clearedUpperEval_ne_zero hb.cand 0 hb.A010_deg hA010)) (rename_lowerInitSub_ne_zero 0 hB101))
      (rename_lowerInitSub_ne_zero 1 hB101)) (clearedUpperEval_ne_zero hb.cand 2 hb.B101_deg hB101)
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG
  simp only [G, map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haAprod, haA0_0⟩, haA0_1⟩, haB1_0⟩, hclU1⟩, haA001_1⟩, haA001_2⟩, hclA010_0⟩, haB101_0⟩, haB101_1⟩, hclB101_2⟩ := ha
  have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
    (Finset.prod_ne_zero_iff.mp haAprod) m (Finset.mem_univ m)
  rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hclU1
  rw [eval_clearedUpperEval 0 hb.A010_deg a (fun k _ ↦ haA k)] at hclA010_0
  rw [eval_clearedUpperEval 2 hb.B101_deg a (fun k _ ↦ haA k)] at hclB101_2
  have hPhi := hb.clearedM1'_xyz_eq_zero a haA0_0 haA0_1 haB1_0 haA (right_ne_zero_of_mul hclU1)
  -- Set `y = 1, z = 0` and extract `[x¹]` of `Φ(x, 1, 0) = 0`:
  set c1 := -eval (a ∘ lowerInitSub 1) (A001 P) * eval (a ∘ lowerInitSub 2) (A001 P) *
      eval (upperProf P a 0) (A010 P) * eval (a ∘ lowerInitSub 0) (B101 P) *
      eval (a ∘ lowerInitSub 1) (B101 P) * eval (upperProf P a 2) (B101 P)
  set c2 := eval (a ∘ lowerInitSub 1) (B101 P) * eval (a ∘ lowerInitSub 0) (A001 P) *
      (eval (a ∘ lowerInitSub 2) (B101 P) * (eval (upperProf P a 0) (B101 P) + eval (upperProf P a 0) (AllZeroHyp.B111 P))) *
      (eval (a ∘ lowerInitSub 1) (A001 P) * eval (upperProf P a 2) (A010 P) -
        eval (a ∘ lowerInitSub 1) (B101 P) * eval (upperProf P a 2) (A001 P)) -
    eval (a ∘ lowerInitSub 0) (B101 P) * eval (a ∘ lowerInitSub 1) (A001 P) *
      (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) * eval (upperProf P a 0) (A010 P) -
        eval (a ∘ lowerInitSub 2) (B101 P) * (eval (upperProf P a 0) (A001 P) + eval (upperProf P a 0) (AllZeroHyp.A011 P))) *
      eval (a ∘ lowerInitSub 1) (B101 P) * eval (upperProf P a 2) (B101 P)
  have hlin := lin_coeffs_eq_zero_outside c1 c2 Polynomial.X Polynomial.X_ne_zero fun x hx ↦ by
    have hx0 : x ≠ 0 := by simpa using hx
    have h0 := hPhi x 1 0
    dsimp only at h0
    simp only [hB110, map_zero] at h0
    have hfac : x * (c1 + c2 * x) = 0 := by dsimp only [c1, c2]; linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_left hx0
  have hc10 : c1 = 0 := hlin.1
  have hprod0 : eval (a ∘ lowerInitSub 1) (A001 P) * eval (a ∘ lowerInitSub 2) (A001 P) *
      eval (upperProf P a 0) (A010 P) * eval (a ∘ lowerInitSub 0) (B101 P) *
      eval (a ∘ lowerInitSub 1) (B101 P) * eval (upperProf P a 2) (B101 P) = 0 := by
    dsimp only [c1] at hc10; linear_combination -hc10
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    haA001_1 haA001_2) (right_ne_zero_of_mul hclA010_0)) haB101_0) haB101_1)
    (right_ne_zero_of_mul hclB101_2) hprod0

/-- **Step 3 Cases 3c–3e:** `A₀,₁₀ ≠ 0 ∧ B₁,₁₀ ≠ 0 → False` (uses `Delta1_ne_zero` + `e02V = 0` quadratic). -/
private theorem step3_cases3cde [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hA010 : A010 P ≠ 0) (hB110 : B110 P ≠ 0) : False := by
  have hMA := hb.cand.multiAffine
  have hD1 := hb.Delta1_ne_zero
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  let G : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn P) m) *
      rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (AllZeroHyp.B1 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (B110 P) * rename (lowerInitSub 2) (A010 P) *
      clearedUpperEval P 0 (A010 P) * clearedUpperEval P 2 (B110 P) *
      rename (lowerInitSub 1) (Delta1 P)
  have hG : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
        (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
      (rename_lowerInitSub_ne_zero 0 hb.B1_ne)) (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne))
      (rename_lowerInitSub_ne_zero 0 hB110)) (rename_lowerInitSub_ne_zero 2 hA010))
      (clearedUpperEval_ne_zero hb.cand 0 hb.A010_deg hA010))
      (clearedUpperEval_ne_zero hb.cand 2 hb.B110_deg hB110))
      (rename_lowerInitSub_ne_zero 1 hD1)
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG
  simp only [G, map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨haAprod, haA0_0⟩, haA0_1⟩, haB1_0⟩, hclU1⟩, haB110_0⟩, haA010_2⟩, hclA010_0⟩, hclB110_2⟩, haD1⟩ := ha
  have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
    (Finset.prod_ne_zero_iff.mp haAprod) m (Finset.mem_univ m)
  rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hclU1
  rw [eval_clearedUpperEval 0 hb.A010_deg a (fun k _ ↦ haA k)] at hclA010_0
  rw [eval_clearedUpperEval 2 hb.B110_deg a (fun k _ ↦ haA k)] at hclB110_2
  have hPhi := hb.clearedM1'_xyz_eq_zero a haA0_0 haA0_1 haB1_0 haA (right_ne_zero_of_mul hclU1)
  set α := eval (a ∘ lowerInitSub 0) (A010 P) * eval (upperProf P a 0) (B110 P) * eval (upperProf P a 2) (A001 P)
  set β := -(eval (a ∘ lowerInitSub 0) (A010 P) * eval (upperProf P a 0) (B110 P) * eval (upperProf P a 2) (A010 P) +
      eval (a ∘ lowerInitSub 0) (B110 P) * eval (upperProf P a 0) (A010 P) * eval (upperProf P a 2) (B101 P))
  set γ := eval (a ∘ lowerInitSub 0) (B110 P) * eval (upperProf P a 0) (A010 P) * eval (upperProf P a 2) (B110 P)
  have hγ : γ ≠ 0 := mul_ne_zero (mul_ne_zero haB110_0 (right_ne_zero_of_mul hclA010_0)) (right_ne_zero_of_mul hclB110_2)
  set b10 := eval (a ∘ lowerInitSub 1) (B110 P)
  set b01 := eval (a ∘ lowerInitSub 1) (B101 P)
  set a10 := eval (a ∘ lowerInitSub 1) (A010 P)
  set a01 := eval (a ∘ lowerInitSub 1) (A001 P)
  have hΔ : b10 * a01 - b01 * a10 ≠ 0 := by simpa [Delta1, map_sub, map_mul] using haD1
  -- Clean univariate polynomial proof: `R(t) = 0` for all `t` with `t ≠ 0` and `a010_2 + t * a001_2 ≠ 0`!
  let R : Polynomial K :=
    Polynomial.C α * (Polynomial.C b10 + Polynomial.C b01 * Polynomial.X) ^ 2 +
    Polynomial.C β * (Polynomial.C b10 + Polynomial.C b01 * Polynomial.X) *
      (Polynomial.C a10 + Polynomial.C a01 * Polynomial.X) +
    Polynomial.C γ * (Polynomial.C a10 + Polynomial.C a01 * Polynomial.X) ^ 2
  let q_t : Polynomial K := Polynomial.X * (Polynomial.C (eval (a ∘ lowerInitSub 2) (A010 P)) +
      Polynomial.C (eval (a ∘ lowerInitSub 2) (A001 P)) * Polynomial.X)
  have hq_t : q_t ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero haA010_2)
  have hR0 : R = 0 := poly_eq_zero_of_eval_zero_outside R q_t hq_t fun t ht ↦ by
    simp only [q_t, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_ne_zero_iff] at ht
    obtain ⟨ht0, ha2t⟩ := ht
    let p_u : Polynomial K :=
      Polynomial.C α * (Polynomial.C (b10 + t * b01) + Polynomial.C (t * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) * Polynomial.X) ^ 2 +
      Polynomial.C β * (Polynomial.C (b10 + t * b01) + Polynomial.C (t * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) * Polynomial.X) *
        (Polynomial.C (a10 + t * a01) + Polynomial.C (t * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P)) * Polynomial.X) +
      Polynomial.C γ * (Polynomial.C (a10 + t * a01) + Polynomial.C (t * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P)) * Polynomial.X) ^ 2
    let q_u : Polynomial K := Polynomial.X *
      (Polynomial.C (eval (a ∘ lowerInitSub 2) (A010 P) + eval (a ∘ lowerInitSub 2) (A001 P) * t) +
        Polynomial.C (t * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P)) * Polynomial.X)
    have hq_u : q_u ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero ha2t)
    have hpu0 : p_u = 0 := poly_eq_zero_of_eval_zero_outside p_u q_u hq_u fun u hu ↦ by
      simp only [q_u, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_ne_zero_iff] at hu
      obtain ⟨hu0, hd2u⟩ := hu
      have h0 := hPhi 0 (t * u) u
      dsimp only at h0
      have hfac : u ^ 5 * t *
          (eval (a ∘ lowerInitSub 2) (A010 P) + eval (a ∘ lowerInitSub 2) (A001 P) * t +
            t * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P) * u) * p_u.eval u = 0 := by
        simp only [p_u, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [α, β, γ, b10, b01, a10, a01]
        linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hu0) ht0) hd2u)
    have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hpu0
    simp only [p_u, R, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero] at h0 ⊢
    linear_combination h0
  -- From `R = 0` and `Δ = b10 a01 - b01 a10 ≠ 0`, deduce `γ = 0`, contradiction!
  by_cases hb01 : b01 = 0
  · have ha01 : a01 ≠ 0 := fun h0 ↦ hΔ (by rw [hb01, h0]; ring)
    have hc2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hR0
    have hR_exp : R = Polynomial.C (α * b10 ^ 2 + β * b10 * a10 + γ * a10 ^ 2) +
        Polynomial.C (β * b10 * a01 + 2 * γ * a10 * a01) * Polynomial.X +
        Polynomial.C (γ * a01 ^ 2) * Polynomial.X ^ 2 := by
      dsimp only [R]; rw [hb01, map_zero, zero_mul, add_zero]
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hR_exp, Polynomial.coeff_zero] at hc2
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, show (2 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
      ↓reduceIte, mul_zero, mul_one, zero_add] at hc2
    exact hγ ((mul_eq_zero.mp hc2).resolve_right (pow_ne_zero 2 ha01))
  · have hev := congrArg (fun p : Polynomial K ↦ p.eval (-b10 / b01)) hR0
    simp only [R, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at hev
    have hlin0 : b10 + b01 * (-b10 / b01) = 0 := by field_simp [hb01]; ring
    have hlin1 : a10 + a01 * (-b10 / b01) = -(b10 * a01 - b01 * a10) / b01 := by field_simp [hb01]; ring
    rw [hlin0, hlin1] at hev
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add] at hev
    exact hγ ((mul_eq_zero.mp hev).resolve_right (pow_ne_zero 2 (div_ne_zero (neg_ne_zero.mpr hΔ) hb01)))

/-- **Step 3 Main Theorem (`monomial_cases`):** Under `BranchIIbHyp P`, ONLY the two monomial
patterns `mA` (`B₁,₁₀ = A₀,₀₁ = 0`) and `mB` (`B₁,₀₁ = A₀,₁₀ = 0`) survive! -/
theorem monomial_cases [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    (B110 P = 0 ∧ A001 P = 0 ∧ B101 P ≠ 0 ∧ A010 P ≠ 0) ∨
    (B101 P = 0 ∧ A010 P = 0 ∧ B110 P ≠ 0 ∧ A001 P ≠ 0) := by
  have hD1 := hb.Delta1_ne_zero
  by_cases hA010 : A010 P = 0
  · right
    have hB110 : B110 P ≠ 0 := fun h0 ↦ hD1 (by unfold Delta1; rw [hA010, h0]; ring)
    have hA001 : A001 P ≠ 0 := fun h0 ↦ hD1 (by unfold Delta1; rw [hA010, h0]; ring)
    have hB101 : B101 P = 0 := by
      by_contra hne; exact hb.step3_case3a hA010 hB110 hA001 hne
    exact ⟨hB101, hA010, hB110, hA001⟩
  · left
    have hB110 : B110 P = 0 := by
      by_contra hne; exact hb.step3_cases3cde hA010 hne
    have hB101 : B101 P ≠ 0 := fun h0 ↦ hD1 (by unfold Delta1; rw [hB110, h0]; ring)
    have hA001 : A001 P = 0 := by
      by_contra hne; exact hb.step3_case3b hB110 hA010 hne hB101
    exact ⟨hB110, hA001, hB101, hA010⟩

end BranchIIbHyp

end BranchIIbStep23

end
end IntegrableSystems.BHCC.GlobalO1LevelInf
