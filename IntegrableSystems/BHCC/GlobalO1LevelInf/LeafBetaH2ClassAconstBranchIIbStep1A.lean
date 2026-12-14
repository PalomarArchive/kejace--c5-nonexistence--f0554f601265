module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Phase 1 (`Step1A`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of Sections 3–4.3 (through Lemmas 4.1 and 4.2)
of the accepted paper proof `docs/conjectures/o1-leaf-beta-branch-iib-2b2.md`:

1. **Section 1 — Shared Vertices, Multiaffine/Wronskian Tools & Lemma 3.2:**
   - Named 5-cube initial vertices (`e01V..e34V`, `w0V`, `w3V`, `w13_3V`, `w23_3V`, `vAV`, `vBV`).
   - Lemma 3.2 Part A (solo direct/lower/solved-slot Wronskian kill) & Part C (bit-4 `= 1`
     hyperplane dominance on `U_r` for `r ≠ 4`).
   - Direct-coordinate ratio-constancy wrappers (`ratio_const_of_direct_upper2_eq_34`,
     `ratio_const_of_direct_lower_eq_upper34`, `ratio_const_of_4B3_MD`).
2. **Section 2 — Master Identities `(M2)` and `(M1')` (Lemma 3.1):**
   - `branchIIb_M2` and `branchIIb_M1_prime`.
3. **Section 3 — `AllZeroHyp` & Universal Identities `(AZ1)`, `(AZ2)`, `(AZ3)` (§4.1).**
4. **Section 4 — Case A (`g₀₀ ≠ 0 → False`, hence `g₀₀ = f₀₀ = 0`, §4.2).**
5. **Section 5 — Lemma 4.1 (`a₁₀₁,₀ = a₁₁₀,₀ = 0` & `(hEq_r)`) and Lemma 4.2 (`y₂ ∣ A → f₁₀ = 0`).**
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

section BranchIIbStep1A

variable {K : Type*} [Field K]

/-! ## 1. Named 5-Cube Vertices, Multiaffine Helpers & Lemma 3.2 -/

abbrev e01V : InitialVertex 4 := edgeY5 0 1 (by decide)
abbrev e02V : InitialVertex 4 := edgeY5 0 2 (by decide)
abbrev e03V : InitialVertex 4 := edgeY5 0 3 (by decide)
abbrev e04V : InitialVertex 4 := edgeY5 0 4 (by decide)
abbrev e12V : InitialVertex 4 := edgeY5 1 2 (by decide)
abbrev e13V : InitialVertex 4 := edgeY5 1 3 (by decide)
abbrev e14V : InitialVertex 4 := edgeY5 1 4 (by decide)
abbrev e23V : InitialVertex 4 := edgeY5 2 3 (by decide)
abbrev e24V : InitialVertex 4 := edgeY5 2 4 (by decide)
abbrev e34V : InitialVertex 4 := edgeY5 3 4 (by decide)

/-- `(0,0,0,1,1) = L₀.w₂₃ = L₁.w₂₃ = L₂.w₂₃ = U₃.u₃ = U₄.u₃`. -/
abbrev w0V : InitialVertex 4 := ⟨fun i ↦ decide (i = 3 ∨ i = 4), by decide⟩
/-- `(1,0,0,0,1) = L₁.w₀₃ = L₂.w₀₃ = L₃.w₀₃ = U₀.u₃ = U₄.u₀`. -/
abbrev w3V : InitialVertex 4 := ⟨fun i ↦ decide (i = 0 ∨ i = 4), by decide⟩
/-- `(0,1,0,0,1) = L₀.w₀₃ = L₂.w₁₃ = L₃.w₁₃ = U₁.u₃ = U₄.u₁`. -/
abbrev w13_3V : InitialVertex 4 := ⟨fun i ↦ decide (i = 1 ∨ i = 4), by decide⟩
/-- `(0,0,1,0,1) = L₀.w₁₃ = L₁.w₁₃ = L₃.w₂₃ = U₂.u₃ = U₄.u₂`. -/
abbrev w23_3V : InitialVertex 4 := ⟨fun i ↦ decide (i = 2 ∨ i = 4), by decide⟩
/-- `(0,0,1,1,0) = L₀.w₁₂ = L₁.w₁₂ = L₄.w₂₃ = U₂.u₂ = U₃.u₂`. -/
abbrev vAV : InitialVertex 4 := ⟨fun i ↦ decide (i = 2 ∨ i = 3), by decide⟩
/-- `(0,1,0,1,0) = L₀.w₀₂ = L₂.w₁₂ = L₄.w₁₃ = U₁.u₂ = U₃.u₁`. -/
abbrev vBV : InitialVertex 4 := ⟨fun i ↦ decide (i = 1 ∨ i = 3), by decide⟩

/-- Convenience wrapper: `upperProf P a r u = a e` when `insertNth r true u.1 = e`. -/
theorem upperProf_eq_of_lt_eq (P : MvPolynomial (Vertex 4) K) (a : InitialData 4 K)
    (r : Fin 5) (u : NonTop4) (e : InitialVertex 4)
    (hw : Cube.weight (Fin.insertNth r true u.1) < 4)
    (he : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) = e) :
    upperProf P a r u = a e := by
  rw [upperProf_of_lt P a r u hw, he]

/-- Helper: multiaffine degree bound preserved by `evalZeroVar`. -/
theorem deg_le_one_ez {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K}
    (hQ : ∀ v, Q.degreeOf v ≤ 1) (u : σ) : ∀ v, (evalZeroVar u Q).degreeOf v ≤ 1 := fun v ↦
  (degreeOf_evalZeroVar_le u v Q).trans (hQ v)

/-- Helper: multiaffine degree bound preserved by `pderiv`. -/
theorem deg_le_one_pd {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K}
    (hQ : ∀ v, Q.degreeOf v ≤ 1) (u : σ) : ∀ v, (pderiv u Q).degreeOf v ≤ 1 := fun v ↦
  (degreeOf_pderiv_le u v Q).trans (hQ v)

/-- Bilinear decomposition of a multiaffine polynomial in `(w13SubB, w3Sub 2)`. -/
theorem decomp_w13_y2 [Infinite K] (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
    Q = evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q) +
        X w13SubB * evalZeroVar (w3Sub 2) (pderiv w13SubB Q) +
        X (w3Sub 2) * evalZeroVar w13SubB (pderiv (w3Sub 2) Q) +
        X w13SubB * X (w3Sub 2) * pderiv w13SubB (pderiv (w3Sub 2) Q) := by
  have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 2))
  have h2 := eq_X_mul_pderiv_add_evalZeroVar
    ((degreeOf_pderiv_le (w3Sub 2) w13SubB Q).trans (hQd w13SubB))
  have h3 := eq_X_mul_pderiv_add_evalZeroVar
    ((degreeOf_evalZeroVar_le (w3Sub 2) w13SubB Q).trans (hQd w13SubB))
  rw [← evalZeroVar_pderiv (by decide : w3Sub 2 ≠ w13SubB) (hQd w13SubB)] at h3
  rw [h2, h3] at h1; linear_combination h1

/-- If `Q.degreeOf v ≤ 1` and `evalZeroVar v Q = 0`, then `Q = X v * pderiv v Q`. -/
theorem eq_X_mul_pderiv_of_evalZeroVar_eq_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Q : MvPolynomial σ K} {v : σ} (hdeg : Q.degreeOf v ≤ 1) (hz : evalZeroVar v Q = 0) :
    Q = X v * pderiv v Q := by
  have h := eq_X_mul_pderiv_add_evalZeroVar hdeg; rwa [hz, add_zero] at h

/-- `pairWronskian G F v = - pairWronskian F G v`. -/
theorem pairWronskian_symm {σ : Type*} [DecidableEq σ] (F G : MvPolynomial σ K) (v : σ) :
    pairWronskian G F v = -pairWronskian F G v := by
  unfold pairWronskian; ring

/-- If `v ∉ F.vars` and `v ∉ G.vars`, then `pairWronskian F G v = 0`. -/
theorem pairWronskian_eq_zero_of_notMem {σ : Type*} [DecidableEq σ] {F G : MvPolynomial σ K}
    {v : σ} (hF : v ∉ F.vars) (hG : v ∉ G.vars) : pairWronskian F G v = 0 := by
  unfold pairWronskian
  rw [pderiv_eq_zero_of_notMem_vars hF, pderiv_eq_zero_of_notMem_vars hG]; ring

/-- If `F` and `G` have `degreeOf v ≤ 1`, `pairWronskian F G v = 0`, `evalZeroVar v G = 0`,
and `G ≠ 0`, then `evalZeroVar v F = 0`. -/
theorem evalZeroVar_eq_zero_of_pairWronskian_zero_left [Infinite K]
    {F G : MvPolynomial NonTop4 K} {v : NonTop4}
    (hFd : F.degreeOf v ≤ 1) (hGd : G.degreeOf v ≤ 1)
    (hGne : G ≠ 0) (hGz : evalZeroVar v G = 0) (hW : pairWronskian F G v = 0) :
    evalZeroVar v F = 0 := by
  have hW' : pairWronskian G F v = 0 := by rw [pairWronskian_symm, hW, neg_zero]
  have hGeq : G = X v * pderiv v G := eq_X_mul_pderiv_of_evalZeroVar_eq_zero hGd hGz
  have hpGne : pderiv v G ≠ 0 := fun h0 ↦ hGne (by rw [hGeq, h0, mul_zero])
  have hWeq := pairWronskian_eq_pderiv_evalZeroVar hFd hGd
  rw [hW, hGz, mul_zero, zero_sub] at hWeq
  exact (mul_eq_zero.mp (neg_eq_zero.mp hWeq.symm)).resolve_right hpGne

/-- Univariate linear polynomial `C a₀ + C a₁ * X` is nonzero whenever `a₀ ≠ 0`. -/
theorem poly_C_add_C_mul_X_ne_zero {a₀ a₁ : K} (ha₀ : a₀ ≠ 0) :
    (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X : Polynomial K) ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
  simp [ha₀] at hc

/-- Updating a direct coordinate `e = upperInitSub r v` of `U_r` (with `e` absent from all
solved slots and all other direct slots of `Q.vars`) acts linearly in `t`. -/
theorem eval_upperProf_update_direct [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (r : Fin 5) (e : InitialVertex 4) (v : NonTop4)
    (hv_lt : Cube.weight (Fin.insertNth r true v.1) < 4)
    (he_eq : (⟨Fin.insertNth r true v.1, hv_lt⟩ : InitialVertex 4) = e)
    (Q : MvPolynomial NonTop4 K) (hQv : Q.degreeOf v ≤ 1)
    (hslot : ∀ m : Fin 5, m ≠ r → upSlot r m ∈ Q.vars → e.1 m = true)
    (a : InitialData 4 K) (t : K) :
    eval (upperProf P (update a e t) r) Q =
      eval (upperProf P a r) (evalZeroVar v Q) + t * eval (upperProf P a r) (pderiv v Q) := by
  have hQeq := eq_X_mul_pderiv_add_evalZeroVar hQv
  have hdir_not (R : MvPolynomial NonTop4 K) (hRsub : R.vars ⊆ Q.vars) (hRv : v ∉ R.vars) :
      eval (upperProf P (update a e t) r) R = eval (upperProf P a r) R := by
    refine eval_upperProf_update_indep hMA r e R (fun u hu hw heq ↦ ?_)
      (fun m hm hmem ↦ hslot m hm (hRsub hmem)) a t
    have huv : u = v := Subtype.ext (insertNth_bool_injective r true
      (congrArg Subtype.val (heq.trans he_eq.symm)))
    exact hRv (huv ▸ hu)
  have h1 : eval (upperProf P (update a e t) r) (evalZeroVar v Q) =
      eval (upperProf P a r) (evalZeroVar v Q) :=
    hdir_not _ (fun u hu ↦ by
      by_contra hnu; exact notMem_vars_ez_of_notMem Q v u hnu hu) (notMem_vars_evalZeroVar v Q)
  have h2 : eval (upperProf P (update a e t) r) (pderiv v Q) =
      eval (upperProf P a r) (pderiv v Q) :=
    hdir_not _ (fun u hu ↦ vars_pderiv_sub v Q hu) (notMem_vars_pderiv_of_degreeOf_le_one hQv)
  have hXv : upperProf P (update a e t) r v = t := by
    rw [upperProf_of_lt P _ r v hv_lt, he_eq, update_self]
  conv_lhs => rw [hQeq]
  rw [map_add, map_mul, eval_X, hXv, h1, h2]; ring

/-- **Lemma 3.2 Part C1 (Bit-4 `= 1` hyperplane dominance, absent slot):**
Let `r ≠ 4`, `Q` multiaffine free of `{y₀, y₁, y₂}`, and `w` an initial vertex with `w.1 4 = true`
that does not hit any direct coordinate of `U_r` in `Q.vars`. If `Q(U_r) = 0` on a nonempty
Zariski-open locus of `{a : a w = 0}`, then `Q = 0`. -/
theorem eq_zero_of_eval_upperProf_bit4_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {r : Fin 5} (hr4 : r ≠ 4)
    {Q : MvPolynomial NonTop4 K}
    (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (hQy2 : w3Sub 2 ∉ Q.vars)
    {w : InitialVertex 4} (hw4 : w.1 4 = true)
    (hdir : ∀ u ∈ Q.vars, ∀ hw : Cube.weight (Fin.insertNth r true u.1) < 4,
      (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ w)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : evalZeroVar w Gopen ≠ 0)
    (hvan : ∀ a : InitialData 4 K, a w = 0 → eval a Gopen ≠ 0 →
      eval a (lowerA4 (polyFn P) 4) ≠ 0 → eval (upperProf P a r) Q = 0) :
    Q = 0 := by
  have hMA := h.multiAffine
  have hslot : ∀ m : Fin 5, m ≠ r → upSlot r m ∈ Q.vars → w.1 m = true := fun m hm hmem ↦ by
    by_cases hm4 : m = 4
    · exact hm4 ▸ hw4
    · exfalso
      have hup : upSlot r m = w3Sub 0 ∨ upSlot r m = w3Sub 1 ∨ upSlot r m = w3Sub 2 := by
        fin_cases r <;> fin_cases m <;> simp_all <;> decide
      rcases hup with h0 | h1 | h2
      · exact hQy0 (h0 ▸ hmem)
      · exact hQy1 (h1 ▸ hmem)
      · exact hQy2 (h2 ▸ hmem)
  refine eq_zero_of_eval_upperProf_zero h r Q (evalZeroVar w Gopen) hGopen fun a haG haA ↦ ?_
  have hG0 : eval (update a w 0) Gopen ≠ 0 := by rwa [← eval_evalZeroVar w Gopen a]
  have hA4 : eval (update a w 0) (lowerA4 (polyFn P) 4) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_update_rename_lower_indep 4 w hw4 a 0]
    simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 4
  have h0 := hvan (update a w 0) (update_self w 0 a) hG0 hA4
  rwa [eval_upperProf_update_indep hMA r w Q hdir hslot a 0] at h0

/-- **Lemma 3.2 Part C2 (Bit-4 `= 1` hyperplane dominance, direct slot `w = U_r.v`):**
If `w.1 4 = true` is the direct slot `U_r.v` (`r ≠ 4`) and `Q` is multiaffine free of
`{y₀, y₁, y₂}`, and `Q(U_r) = 0` on a nonempty open locus of `{a : a w = 0}`, then
`evalZeroVar v Q = 0`. -/
theorem evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {r : Fin 5} (hr4 : r ≠ 4)
    {Q : MvPolynomial NonTop4 K} (hQd : ∀ u, Q.degreeOf u ≤ 1)
    (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (hQy2 : w3Sub 2 ∉ Q.vars)
    {w : InitialVertex 4} (hw4 : w.1 4 = true)
    (v : NonTop4) (hv_lt : Cube.weight (Fin.insertNth r true v.1) < 4)
    (hw_eq : (⟨Fin.insertNth r true v.1, hv_lt⟩ : InitialVertex 4) = w)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : evalZeroVar w Gopen ≠ 0)
    (hvan : ∀ a : InitialData 4 K, a w = 0 → eval a Gopen ≠ 0 →
      eval a (lowerA4 (polyFn P) 4) ≠ 0 → eval (upperProf P a r) Q = 0) :
    evalZeroVar v Q = 0 := by
  have hMA := h.multiAffine
  have hslot : ∀ m : Fin 5, m ≠ r → upSlot r m ∈ Q.vars → w.1 m = true := fun m hm hmem ↦ by
    by_cases hm4 : m = 4
    · exact hm4 ▸ hw4
    · exfalso
      have hup : upSlot r m = w3Sub 0 ∨ upSlot r m = w3Sub 1 ∨ upSlot r m = w3Sub 2 := by
        fin_cases r <;> fin_cases m <;> simp_all <;> decide
      rcases hup with h0 | h1 | h2
      · exact hQy0 (h0 ▸ hmem)
      · exact hQy1 (h1 ▸ hmem)
      · exact hQy2 (h2 ▸ hmem)
  refine eq_zero_of_eval_upperProf_bit4_zero h hr4
    (notMem_vars_ez_of_notMem Q v _ hQy0)
    (notMem_vars_ez_of_notMem Q v _ hQy1)
    (notMem_vars_ez_of_notMem Q v _ hQy2) hw4
    (fun u hu hwu heq ↦ by
      have huv : u = v := Subtype.ext (insertNth_bool_injective r true
        (congrArg Subtype.val (heq.trans hw_eq.symm)))
      exact notMem_vars_evalZeroVar v Q (huv ▸ hu))
    Gopen hGopen fun a haw haG haA4 ↦ ?_
  have h0 := hvan a haw haG haA4
  have hev := eval_upperProf_update_direct hMA r w v hv_lt hw_eq Q (hQd v) hslot a 0
  rw [zero_mul, add_zero, ← haw, update_eq_self] at hev
  rw [← hev]; exact h0

private theorem eval_aeval_update {K : Type*} [Field K] (a : InitialData 4 K)
    (e : InitialVertex 4) (t : K) (q : MvPolynomial (InitialVertex 4) K) :
    (MvPolynomial.aeval (fun w ↦ if w = e then Polynomial.X else Polynomial.C (a w)) q).eval t =
      eval (update a e t) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p u ih =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]
    by_cases hu : u = e <;> simp [hu]

/-- **Lemma 3.2 Part A (Direct slot on `L_m`):**
If `F(L_m) * C(a) = G(L_m) * D(a)` on an open locus where `C, D` are invariant under updating
`e = lowerInitSub m v`, and `C` is generically nonzero, then `pairWronskian F G v = 0`. -/
theorem pairWronskian_eq_zero_of_solo_direct_lower [Infinite K]
    (m : Fin 5) (v : NonTop4)
    {F G : MvPolynomial NonTop4 K} (hFd : F.degreeOf v ≤ 1) (hGd : G.degreeOf v ≤ 1)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (C D : InitialData 4 K → K)
    (hC_ne : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 → C a ≠ 0)
    (hC_ind : ∀ a t, C (update a (lowerInitSub m v) t) = C a)
    (hD_ind : ∀ a t, D (update a (lowerInitSub m v) t) = D a)
    (heq : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      eval (a ∘ lowerInitSub m) F * C a = eval (a ∘ lowerInitSub m) G * D a) :
    pairWronskian F G v = 0 := by
  suffices hren : rename (lowerInitSub m) (pairWronskian F G v) = 0 from
    MvPolynomial.rename_injective _ (lowerInitSub_injective m) (hren.trans (map_zero _).symm)
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen fun a haG ↦ ?_
  rw [eval_rename]
  let e := lowerInitSub m v
  let q_t : Polynomial K := MvPolynomial.aeval (fun w ↦ if w = e then Polynomial.X else Polynomial.C (a w)) Gopen
  have hq_ev : ∀ t : K, q_t.eval t = eval (update a e t) Gopen := fun t ↦ eval_aeval_update a e t Gopen
  have hq_ne : q_t ≠ 0 := fun h0 ↦ by
    have := hq_ev (a e); rw [h0, Polynomial.eval_zero, update_eq_self] at this; exact haG this.symm
  let p_t : Polynomial K := (Polynomial.X - Polynomial.C (a e)) * q_t
  have hp_ne : p_t ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero (a e)) hq_ne
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : K, p_t.eval t₂ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hp_ne (Polynomial.funext fun t ↦ by rw [Polynomial.eval_zero]; exact hall t)
  simp only [p_t, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht₂
  have hne : a e ≠ t₂ := Ne.symm (sub_ne_zero.mp (left_ne_zero_of_mul ht₂))
  have haG₂ : eval (update a e t₂) Gopen ≠ 0 := by rw [← hq_ev t₂]; exact right_ne_zero_of_mul ht₂
  have h1 := heq a haG
  have h2 := heq (update a e t₂) haG₂
  rw [hC_ind, hD_ind, comp_update_lowerInitSub_eq m e v rfl a t₂] at h2
  have hcross : eval (update (a ∘ lowerInitSub m) v (a e)) F * eval (update (a ∘ lowerInitSub m) v t₂) G =
      eval (update (a ∘ lowerInitSub m) v t₂) F * eval (update (a ∘ lowerInitSub m) v (a e)) G := by
    have hself : update (a ∘ lowerInitSub m) v (a e) = a ∘ lowerInitSub m := by
      change update (a ∘ lowerInitSub m) v ((a ∘ lowerInitSub m) v) = _; exact update_eq_self _ _
    rw [hself]
    have hfac : C a * (eval (a ∘ lowerInitSub m) F * eval (update (a ∘ lowerInitSub m) v t₂) G -
        eval (update (a ∘ lowerInitSub m) v t₂) F * eval (a ∘ lowerInitSub m) G) = 0 := by
      linear_combination eval (update (a ∘ lowerInitSub m) v t₂) G * h1 - eval (a ∘ lowerInitSub m) G * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (hC_ne a haG))
  exact eval_pairWronskian_eq_zero_of_two_points hFd hGd (a ∘ lowerInitSub m) hne hcross

/-- **Lemma 3.2 Part A (Direct slot on `U_r`):**
If `F(U_r) * C(a) = G(U_r) * D(a)` on an open locus where `e = U_r.v` is a direct slot of `U_r`,
and updating `e` leaves `C, D` and all solved slots of `U_r` in `F.vars ∪ G.vars` invariant,
then `pairWronskian F G v = 0`. -/
theorem pairWronskian_eq_zero_of_solo_direct_upper [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (r : Fin 5) (e : InitialVertex 4) (v : NonTop4)
    (hv_lt : Cube.weight (Fin.insertNth r true v.1) < 4)
    (he_eq : (⟨Fin.insertNth r true v.1, hv_lt⟩ : InitialVertex 4) = e)
    {F G : MvPolynomial NonTop4 K} (hFd : F.degreeOf v ≤ 1) (hGd : G.degreeOf v ≤ 1)
    (hslotF : ∀ m : Fin 5, m ≠ r → upSlot r m ∈ F.vars → e.1 m = true)
    (hslotG : ∀ m : Fin 5, m ≠ r → upSlot r m ∈ G.vars → e.1 m = true)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (C D : InitialData 4 K → K)
    (hC_ne : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → C a ≠ 0)
    (hC_ind : ∀ a t, C (update a e t) = C a)
    (hD_ind : ∀ a t, D (update a e t) = D a)
    (heq : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a r) F * C a = eval (upperProf P a r) G * D a) :
    pairWronskian F G v = 0 := by
  have hMA := h.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h)
  let Hall : MvPolynomial (InitialVertex 4) K := Gopen * ∏ m : Fin 5, lowerA4 (polyFn P) m
  have hHall : Hall ≠ 0 := mul_ne_zero hGopen (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
  refine eq_zero_of_eval_upperProf_zero h r (pairWronskian F G v) Hall hHall fun a haH haA ↦ ?_
  let q_t : Polynomial K := MvPolynomial.aeval (fun w ↦ if w = e then Polynomial.X else Polynomial.C (a w)) Hall
  have hq_ev : ∀ t : K, q_t.eval t = eval (update a e t) Hall := fun t ↦ eval_aeval_update a e t Hall
  have hq_ne : q_t ≠ 0 := fun h0 ↦ by
    have := hq_ev (a e); rw [h0, Polynomial.eval_zero, update_eq_self] at this; exact haH this.symm
  let p_t : Polynomial K := (Polynomial.X - Polynomial.C (a e)) * q_t
  have hp_ne : p_t ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero (a e)) hq_ne
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : K, p_t.eval t₂ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hp_ne (Polynomial.funext fun t ↦ by rw [Polynomial.eval_zero]; exact hall t)
  simp only [p_t, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht₂
  have hne : a e ≠ t₂ := Ne.symm (sub_ne_zero.mp (left_ne_zero_of_mul ht₂))
  have haH₂ : eval (update a e t₂) Hall ≠ 0 := by rw [← hq_ev t₂]; exact right_ne_zero_of_mul ht₂
  have haG : eval a Gopen ≠ 0 := by rw [map_mul] at haH; exact left_ne_zero_of_mul haH
  have haG₂ : eval (update a e t₂) Gopen ≠ 0 := by rw [map_mul] at haH₂; exact left_ne_zero_of_mul haH₂
  have haA₂ : ∀ m : Fin 5, eval (update a e t₂) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
    rw [map_mul, map_prod] at haH₂
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul haH₂)) m (Finset.mem_univ m)
  have h1 := heq a haG haA
  have h2 := heq (update a e t₂) haG₂ haA₂
  rw [hC_ind, hD_ind] at h2
  have hF2 : eval (upperProf P (update a e t₂) r) F = eval (update (upperProf P a r) v t₂) F := by
    rw [eval_upperProf_update_direct hMA r e v hv_lt he_eq F hFd hslotF a t₂,
      eval_update_linear hFd (upperProf P a r) t₂]
  have hG2 : eval (upperProf P (update a e t₂) r) G = eval (update (upperProf P a r) v t₂) G := by
    rw [eval_upperProf_update_direct hMA r e v hv_lt he_eq G hGd hslotG a t₂,
      eval_update_linear hGd (upperProf P a r) t₂]
  rw [hF2, hG2] at h2
  have hself : update (upperProf P a r) v (a e) = upperProf P a r := by
    have hve : upperProf P a r v = a e := by rw [upperProf_of_lt P a r v hv_lt, he_eq]
    rw [← hve, update_eq_self]
  have hcross : eval (update (upperProf P a r) v (a e)) F * eval (update (upperProf P a r) v t₂) G =
      eval (update (upperProf P a r) v t₂) F * eval (update (upperProf P a r) v (a e)) G := by
    rw [hself]
    have hfac : C a * (eval (upperProf P a r) F * eval (update (upperProf P a r) v t₂) G -
        eval (update (upperProf P a r) v t₂) F * eval (upperProf P a r) G) = 0 := by
      linear_combination eval (update (upperProf P a r) v t₂) G * h1 - eval (upperProf P a r) G * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (hC_ne a haG haA))
  exact eval_pairWronskian_eq_zero_of_two_points hFd hGd (upperProf P a r) hne hcross

/-- **Lemma 3.2 Part A (Solved slot `upSlot r k` on `U_r`):**
If `F(U_r) * C(a) = G(U_r) * D(a)` on an open locus where `vk = lowerInitSub k sk` (`k ≠ r`)
does not hit any direct slot of `U_r` in `F.vars ∪ G.vars` or any other lower `L_m` (`m ≠ k, r`)
with `upSlot r m ∈ F.vars ∪ G.vars`, and leaves `C, D` invariant, then
`pairWronskian F G (upSlot r k) = 0`. -/
theorem pairWronskian_eq_zero_of_solo_solved_upper [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (r k : Fin 5) (hkr : k ≠ r)
    (vk : InitialVertex 4) (sk : NonTop4) (hvk : vk = lowerInitSub k sk)
    {F G : MvPolynomial NonTop4 K}
    (hFd : F.degreeOf (upSlot r k) ≤ 1) (hGd : G.degreeOf (upSlot r k) ≤ 1)
    (hdirF : ∀ u ∈ F.vars, ∀ hw : Cube.weight (Fin.insertNth r true u.1) < 4,
      (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ vk)
    (hdirG : ∀ u ∈ G.vars, ∀ hw : Cube.weight (Fin.insertNth r true u.1) < 4,
      (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ vk)
    (hslotF : ∀ m : Fin 5, m ≠ r → m ≠ k → upSlot r m ∈ F.vars → vk.1 m = true)
    (hslotG : ∀ m : Fin 5, m ≠ r → m ≠ k → upSlot r m ∈ G.vars → vk.1 m = true)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (C D : InitialData 4 K → K)
    (hC_ne : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → C a ≠ 0)
    (hC_ind : ∀ a t, C (update a vk t) = C a)
    (hD_ind : ∀ a t, D (update a vk t) = D a)
    (heq : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a r) F * C a = eval (upperProf P a r) G * D a) :
    pairWronskian F G (upSlot r k) = 0 := by
  have hMA := h.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h)
  have hW_ne : rename (lowerInitSub k) (wronskianSub P sk) ≠ 0 :=
    rename_lowerInitSub_ne_zero k (wronskianSub_ne_zero h.irreducible h.fullSupport hMA sk)
  let Hall : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ m : Fin 5, lowerA4 (polyFn P) m) * rename (lowerInitSub k) (wronskianSub P sk)
  have hHall : Hall ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)) hW_ne
  refine eq_zero_of_eval_upperProf_zero h r (pairWronskian F G (upSlot r k)) Hall hHall fun a haH haA ↦ ?_
  let q_t : Polynomial K := MvPolynomial.aeval (fun w ↦ if w = vk then Polynomial.X else Polynomial.C (a w)) Hall
  have hq_ev : ∀ t : K, q_t.eval t = eval (update a vk t) Hall := fun t ↦ eval_aeval_update a vk t Hall
  have hq_ne : q_t ≠ 0 := fun h0 ↦ by
    have := hq_ev (a vk); rw [h0, Polynomial.eval_zero, update_eq_self] at this; exact haH this.symm
  let p_t : Polynomial K := (Polynomial.X - Polynomial.C (a vk)) * q_t
  have hp_ne : p_t ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero (a vk)) hq_ne
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : K, p_t.eval t₂ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hp_ne (Polynomial.funext fun t ↦ by rw [Polynomial.eval_zero]; exact hall t)
  simp only [p_t, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht₂
  have hne_t : t₂ ≠ a vk := sub_ne_zero.mp (left_ne_zero_of_mul ht₂)
  have haH₂ : eval (update a vk t₂) Hall ≠ 0 := by rw [← hq_ev t₂]; exact right_ne_zero_of_mul ht₂
  have haG : eval a Gopen ≠ 0 := by
    rw [map_mul, map_mul] at haH; exact left_ne_zero_of_mul (left_ne_zero_of_mul haH)
  have haW : eval (a ∘ lowerInitSub k) (wronskianSub P sk) ≠ 0 := by
    rw [map_mul, eval_rename] at haH; exact right_ne_zero_of_mul haH
  have haG₂ : eval (update a vk t₂) Gopen ≠ 0 := by
    rw [map_mul, map_mul] at haH₂; exact left_ne_zero_of_mul (left_ne_zero_of_mul haH₂)
  have haA₂ : ∀ m : Fin 5, eval (update a vk t₂) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
    rw [map_mul, map_mul, map_prod] at haH₂
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul haH₂))) m (Finset.mem_univ m)
  have hz_ne : lowerZ P id (update a vk t₂) k ≠ lowerZ P id a k := by
    intro hzeq
    have hdiff := eval_wronskianSub_two_point_diff' hMA k vk sk hvk a t₂ (haA k) (haA₂ k)
    rw [hzeq, sub_self, mul_zero] at hdiff
    exact mul_ne_zero (sub_ne_zero.mpr hne_t) haW hdiff.symm
  have h1 := heq a haG haA
  have h2 := heq (update a vk t₂) haG₂ haA₂
  rw [hC_ind, hD_ind] at h2
  have hupd_eq (Q : MvPolynomial NonTop4 K)
      (hdirQ : ∀ u ∈ Q.vars, ∀ hw : Cube.weight (Fin.insertNth r true u.1) < 4,
        (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ vk)
      (hslotQ : ∀ m : Fin 5, m ≠ r → m ≠ k → upSlot r m ∈ Q.vars → vk.1 m = true) :
      eval (upperProf P (update a vk t₂) r) Q =
        eval (update (upperProf P a r) (upSlot r k) (lowerZ P id (update a vk t₂) k)) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases huk : u = upSlot r k
    · subst huk; rw [upperProf_upSlot P _ hkr, update_self]
    · rw [Function.update_of_ne huk]
      by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
      · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
        exact Function.update_of_ne (hdirQ u hu hw) t₂ a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
        set m := missCoord (Fin.insertNth r true u.1)
        have hmk : m ≠ k := fun h' ↦ huk (heq_u.trans (congrArg (upSlot r) h'))
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        have hbit := hslotQ m hne_m hmk (heq_u ▸ hu)
        refine lowerZ_update_of_not_mem hMA id a m vk t₂ fun w hw' ↦ ?_
        have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) hw'
        simp only [lowerInitSub, lowerInit, id_eq, Fin.insertNth_apply_same (α := fun _ ↦ Bool), hbit] at hb
        exact Bool.noConfusion hb
  rw [hupd_eq F hdirF hslotF, hupd_eq G hdirG hslotG] at h2
  have hself : update (upperProf P a r) (upSlot r k) (lowerZ P id a k) = upperProf P a r := by
    rw [← upperProf_upSlot P a hkr, update_eq_self]
  have hcross :
      eval (update (upperProf P a r) (upSlot r k) (lowerZ P id a k)) F *
          eval (update (upperProf P a r) (upSlot r k) (lowerZ P id (update a vk t₂) k)) G =
        eval (update (upperProf P a r) (upSlot r k) (lowerZ P id (update a vk t₂) k)) F *
          eval (update (upperProf P a r) (upSlot r k) (lowerZ P id a k)) G := by
    rw [hself]
    have hfac : C a * (eval (upperProf P a r) F *
        eval (update (upperProf P a r) (upSlot r k) (lowerZ P id (update a vk t₂) k)) G -
        eval (update (upperProf P a r) (upSlot r k) (lowerZ P id (update a vk t₂) k)) F *
        eval (upperProf P a r) G) = 0 := by
      linear_combination
        eval (update (upperProf P a r) (upSlot r k) (lowerZ P id (update a vk t₂) k)) G * h1 -
        eval (upperProf P a r) G * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (hC_ne a haG haA))
  exact eval_pairWronskian_eq_zero_of_two_points hFd hGd (upperProf P a r) hz_ne.symm hcross

/-- **Direct-coordinate constancy (`U₂ = U₃, U₄`):**
If multiaffine `F, G` (`G ≠ 0`, `w23SubB ∉ F.vars ∪ G.vars`) have all four `y`-Wronskians zero
and satisfy `F(U₂) G(U_r) = F(U_r) G(U₂)` for `r ∈ {3, 4}` on an open locus, then `∃ c, F = C c * G`. -/
theorem ratio_const_of_direct_upper2_eq_34 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F G : MvPolynomial NonTop4 K}
    (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1) (hGne : G ≠ 0)
    (hFw23 : w23SubB ∉ F.vars) (hGw23 : w23SubB ∉ G.vars)
    (hWy : ∀ j : Fin 4, pairWronskian F G (w3Sub j) = 0)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = 3 ∨ r = 4 →
        eval (upperProf P a 2) F * eval (upperProf P a r) G =
          eval (upperProf P a r) F * eval (upperProf P a 2) G) :
    ∃ c : K, F = C c * G := by
  refine ratio_const_of_direct_equal h hF hG hGne hWy 2 {3, 4} (fun u hw hu ↦ ?_) Gopen hGopen
    (fun a haG haA r hr ↦ heq a haG haA r (by simpa using hr))
  have hne : u ≠ w23SubB := fun h' ↦ hu.elim (fun hf ↦ hFw23 (h' ▸ hf)) (fun hg ↦ hGw23 (h' ▸ hg))
  have hdec : (Fin.insertNth (α := fun _ ↦ Bool) 2 true u.1) 3 = false ∨
      (Fin.insertNth (α := fun _ ↦ Bool) 2 true u.1) 4 = false := by
    have hclosed : ∀ x : NonTop4, Cube.weight (Fin.insertNth 2 true x.1) < 4 → x ≠ w23SubB →
        (Fin.insertNth (α := fun _ ↦ Bool) 2 true x.1) 3 = false ∨
        (Fin.insertNth (α := fun _ ↦ Bool) 2 true x.1) 4 = false := by decide
    exact hclosed u hw hne
  rcases hdec with h3 | h4
  · exact ⟨3, by simp, h3⟩
  · exact ⟨4, by simp, h4⟩

/-- **Direct-coordinate constancy (`L_m` vs `U₃, U₄`, `m ∈ {1, 2}`):**
Given multiaffine `F, G` (`G ≠ 0`, `w23SubB ∉ F.vars ∪ G.vars`, all `y`-Wronskians zero) and
`F', G'` (`G' ≠ 0`, all `y`-Wronskians zero) satisfying `F(L_m) G'(U_r) = F'(U_r) G(L_m)` for
`r ∈ {3, 4}` on an open locus, we have `∃ c, F = C c * G`. -/
theorem ratio_const_of_direct_lower_eq_upper34 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (m : Fin 5) (hm : m = 1 ∨ m = 2)
    {F G F' G' : MvPolynomial NonTop4 K}
    (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1) (hGne : G ≠ 0)
    (hF' : ∀ v, F'.degreeOf v ≤ 1) (hG' : ∀ v, G'.degreeOf v ≤ 1) (hG'ne : G' ≠ 0)
    (hFw23 : w23SubB ∉ F.vars) (hGw23 : w23SubB ∉ G.vars)
    (hWy : ∀ j : Fin 4, pairWronskian F G (w3Sub j) = 0)
    (hWy' : ∀ j : Fin 4, pairWronskian F' G' (w3Sub j) = 0)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0) →
      ∀ r : Fin 5, r = 3 ∨ r = 4 →
        eval (a ∘ lowerInitSub m) F * eval (upperProf P a r) G' =
          eval (upperProf P a r) F' * eval (a ∘ lowerInitSub m) G) :
    ∃ c : K, F = C c * G := by
  have hMA := h.multiAffine
  have hA_ne : ∀ k : Fin 5, lowerA4 (polyFn P) k ≠ 0 := fun k ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero k (topASub_ne_zero_of_allDeg h)
  obtain ⟨F₁, G₁, hF₁d, hG₁d, hG₁ne, hF₁sub, hG₁sub, hL₁, hrel₁⟩ :=
    exists_reduced_ratio_of_dead_vars hF hG hGne [w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3]
      (fun v hv ↦ by rcases (by simpa using hv : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3)
        with rfl | rfl | rfl | rfl <;> exact hWy _)
  obtain ⟨F'₁, G'₁, hF'₁d, hG'₁d, hG'₁ne, _, _, hL'₁, hrel'₁⟩ :=
    exists_reduced_ratio_of_dead_vars hF' hG' hG'ne [w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3]
      (fun v hv ↦ by rcases (by simpa using hv : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3)
        with rfl | rfl | rfl | rfl <;> exact hWy' _)
  have hF'₁y : ∀ j : Fin 4, w3Sub j ∉ F'₁.vars := fun j ↦ (hL'₁ (w3Sub j) (by fin_cases j <;> simp)).1
  have hG'₁y : ∀ j : Fin 4, w3Sub j ∉ G'₁.vars := fun j ↦ (hL'₁ (w3Sub j) (by fin_cases j <;> simp)).2
  have hF₁y : ∀ j : Fin 4, w3Sub j ∉ F₁.vars := fun j ↦ (hL₁ (w3Sub j) (by fin_cases j <;> simp)).1
  have hG₁y : ∀ j : Fin 4, w3Sub j ∉ G₁.vars := fun j ↦ (hL₁ (w3Sub j) (by fin_cases j <;> simp)).2
  have hclG : ∀ r : Fin 5, clearedUpperEval P r G' ≠ 0 := fun r ↦ clearedUpperEval_ne_zero h r hG' hG'ne
  have hclG₁ : ∀ r : Fin 5, clearedUpperEval P r G'₁ ≠ 0 := fun r ↦ clearedUpperEval_ne_zero h r hG'₁d hG'₁ne
  let Hopen : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ k : Fin 5, lowerA4 (polyFn P) k) * rename (lowerInitSub m) G *
      clearedUpperEval P 3 G' * clearedUpperEval P 4 G' *
      clearedUpperEval P 3 G'₁ * clearedUpperEval P 4 G'₁
  have hHopen : Hopen ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hGopen (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k))
      (rename_lowerInitSub_ne_zero m hGne)) (hclG 3)) (hclG 4)) (hclG₁ 3)) (hclG₁ 4)
  have hW_all : ∀ v : NonTop4, pairWronskian F₁ G₁ v = 0 := fun v ↦ by
    by_cases hv : v ∈ F₁.vars ∨ v ∈ G₁.vars
    · have hv_ne_w23 : v ≠ w23SubB := fun h' ↦ hv.elim
        (fun hf ↦ hFw23 (hF₁sub (h' ▸ hf))) (fun hg ↦ hGw23 (hG₁sub (h' ▸ hg)))
      have hv_ne_y : ∀ j : Fin 4, v ≠ w3Sub j := fun j h' ↦ hv.elim
        (fun hf ↦ hF₁y j (h' ▸ hf)) (fun hg ↦ hG₁y j (h' ▸ hg))
      have hbit : (lowerInitSub m v).1 3 = false ∨ (lowerInitSub m v).1 4 = false := by
        have hclosed : ∀ (k : Fin 5), (k = 1 ∨ k = 2) → ∀ x : NonTop4, x ≠ w23SubB →
            x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
            (lowerInitSub k x).1 3 = false ∨ (lowerInitSub k x).1 4 = false := by decide
        exact hclosed m hm v hv_ne_w23 (hv_ne_y 0) (hv_ne_y 1) (hv_ne_y 2) (hv_ne_y 3)
      have hkill (r : Fin 5) (hr34 : r = 3 ∨ r = 4) (hbitr : (lowerInitSub m v).1 r = false) :
          pairWronskian F₁ G₁ v = 0 := by
        have hUr_ind (Q : MvPolynomial NonTop4 K) (hQy : ∀ j : Fin 4, w3Sub j ∉ Q.vars)
            (a : InitialData 4 K) (t : K) :
            eval (upperProf P (update a (lowerInitSub m v) t) r) Q = eval (upperProf P a r) Q := by
          refine eval_upperProf_update_indep hMA r (lowerInitSub m v) Q
            (fun u _ hw heq_u ↦ ?_) (fun k hk hmem ↦ ?_) a t
          · have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq_u
            simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hbitr] at hb
            exact Bool.noConfusion hb
          · exfalso
            rcases upSlot_mem_w3Sub r k with h0 | h1 | h2 | h3
            · exact hQy 0 (h0 ▸ hmem)
            · exact hQy 1 (h1 ▸ hmem)
            · exact hQy 2 (h2 ▸ hmem)
            · exact hQy 3 (h3 ▸ hmem)
        refine pairWronskian_eq_zero_of_solo_direct_lower m v (hF₁d v) (hG₁d v) Hopen hHopen
          (fun a ↦ eval (upperProf P a r) G'₁) (fun a ↦ eval (upperProf P a r) F'₁)
          (fun a haH ↦ ?_) (hUr_ind G'₁ hG'₁y) (hUr_ind F'₁ hF'₁y) (fun a haH ↦ ?_)
        · simp only [Hopen, map_mul, map_prod] at haH
          have haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
            (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
              (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))) k (Finset.mem_univ k)
          have hcl_ne : eval a (clearedUpperEval P r G'₁) ≠ 0 := by
            rcases hr34 with rfl | rfl
            · exact right_ne_zero_of_mul (left_ne_zero_of_mul haH)
            · exact right_ne_zero_of_mul haH
          rw [eval_clearedUpperEval r hG'₁d a (fun k _ ↦ haA k)] at hcl_ne
          exact right_ne_zero_of_mul hcl_ne
        · simp only [Hopen, map_mul, map_prod] at haH
          have haG0 : eval a Gopen ≠ 0 :=
            left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
              (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
          have haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
            (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
              (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))) k (Finset.mem_univ k)
          have haGm : eval (a ∘ lowerInitSub m) G ≠ 0 := by
            simpa [eval_rename] using right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
              (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))
          have haG'r : eval (upperProf P a r) G' ≠ 0 := by
            have hcl_ne : eval a (clearedUpperEval P r G') ≠ 0 := by
              rcases hr34 with rfl | rfl
              · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
              · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
            rw [eval_clearedUpperEval r hG' a (fun k _ ↦ haA k)] at hcl_ne
            exact right_ne_zero_of_mul hcl_ne
          have h0 := heq a haG0 haA r hr34
          have hr1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub m)) hrel₁
          have hr2 := congrArg (MvPolynomial.eval (upperProf P a r)) hrel'₁
          simp only [map_mul] at hr1 hr2
          have hfac : eval (a ∘ lowerInitSub m) G * eval (upperProf P a r) G' *
              (eval (a ∘ lowerInitSub m) F₁ * eval (upperProf P a r) G'₁ -
                eval (a ∘ lowerInitSub m) G₁ * eval (upperProf P a r) F'₁) = 0 := by
            linear_combination
              eval (upperProf P a r) G'₁ * eval (a ∘ lowerInitSub m) G₁ * h0 -
              eval (upperProf P a r) G' * eval (upperProf P a r) G'₁ * hr1 +
              eval (a ∘ lowerInitSub m) G₁ * eval (a ∘ lowerInitSub m) G * hr2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haGm haG'r))
      rcases hbit with h3 | h4
      · exact hkill 3 (Or.inl rfl) h3
      · exact hkill 4 (Or.inr rfl) h4
    · push Not at hv
      exact pairWronskian_eq_zero_of_notMem hv.1 hv.2
  obtain ⟨c, hc⟩ := ratio_const_of_all_pairWronskian_zero hF₁d hG₁d hG₁ne hW_all
  refine ⟨c, ?_⟩
  have h1 : G₁ * (F - C c * G) = 0 := by linear_combination hrel₁ + G * hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hG₁ne)

/-! ## 2. Master Identities `(M2)` and `(M1')` (Lemma 3.1) -/

set_option maxHeartbeats 1600000 in
/-- **Master Identity `(M2)` (Lemma 3.1a):**
Under `B|_{y₀=0} = 0` and `A₀,₀₀ = B₁,₀₀ = A₁,₀₀ = 0`, expanding `B(U₁) A(U_r) - B(U_r) A(U₁) = 0`
(`r ∈ {2, 3, 4}`) to `O(e₀₁²)` gives `B₁(U₁) (A₀,₁₀ - c₁ A₀,₀₁)(U_r) = (B₁,₁₀ - c₁ B₁,₀₁)(U_r) A₀(U₁)`. -/
theorem branchIIb_M2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))) = 0)
    (hA100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) = 0) :
    let A₀ := evalZeroVar (w3Sub 0) (topASub P)
    let B₁ := pderiv (w3Sub 0) (topBSub P)
    let A₀₁₀ := evalZeroVar (w3Sub 1) (pderiv w23SubB A₀)
    let A₀₀₁ := evalZeroVar w23SubB (pderiv (w3Sub 1) A₀)
    let B₁₁₀ := evalZeroVar (w3Sub 1) (pderiv w23SubB B₁)
    let B₁₀₁ := evalZeroVar w23SubB (pderiv (w3Sub 1) B₁)
    ∀ (r : Fin 5), (r = 2 ∨ r = 3 ∨ r = 4) →
    ∀ (a : InitialData 4 K),
      eval (a ∘ lowerInitSub 0) A₀ ≠ 0 → eval (a ∘ lowerInitSub 1) A₀ ≠ 0 →
      eval (a ∘ lowerInitSub 0) B₁ ≠ 0 →
      (∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0) →
      let c₁ := eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀
      eval (upperProf P a 1) B₁ * (eval (upperProf P a r) A₀₁₀ - c₁ * eval (upperProf P a r) A₀₀₁) =
        (eval (upperProf P a r) B₁₁₀ - c₁ * eval (upperProf P a r) B₁₀₁) * eval (upperProf P a 1) A₀ := by
  intro A₀ B₁ A₀₁₀ A₀₀₁ B₁₁₀ B₁₀₁ r hr a haA0_0 haA0_1 haB1_0 haA234 c₁
  have hMA := h.multiAffine
  set A₁ := pderiv (w3Sub 0) (topASub P)
  have hA₀d : ∀ v, A₀.degreeOf v ≤ 1 := deg_le_one_ez (degreeOf_topASub_le_one hMA) (w3Sub 0)
  have hB₁d : ∀ v, B₁.degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topBSub_le_one hMA) (w3Sub 0)
  have hA₁d : ∀ v, A₁.degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topASub_le_one hMA) (w3Sub 0)
  have hA_eq : topASub P = A₀ + X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)); linear_combination h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ :=
    eq_X_mul_pderiv_of_evalZeroVar_eq_zero (degreeOf_topBSub_le_one hMA (w3Sub 0)) hB0
  have hA₀_y0 : w3Sub 0 ∉ A₀.vars := notMem_vars_evalZeroVar _ _
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  set A₀₁₁ := pderiv w23SubB (pderiv (w3Sub 1) A₀)
  set B₁₁₁ := pderiv w23SubB (pderiv (w3Sub 1) B₁)
  set A₁₁₀ := evalZeroVar (w3Sub 1) (pderiv w23SubB A₁)
  set A₁₀₁ := evalZeroVar w23SubB (pderiv (w3Sub 1) A₁)
  set A₁₁₁ := pderiv w23SubB (pderiv (w3Sub 1) A₁)
  have hA₀_dec : A₀ = X w23SubB * A₀₁₀ + X (w3Sub 1) * A₀₀₁ + X w23SubB * X (w3Sub 1) * A₀₁₁ := by
    have h1 := decomp_w23_y1 A₀ hA₀d; rw [hA000, zero_add] at h1; exact h1
  have hB₁_dec : B₁ = X w23SubB * B₁₁₀ + X (w3Sub 1) * B₁₀₁ + X w23SubB * X (w3Sub 1) * B₁₁₁ := by
    have h1 := decomp_w23_y1 B₁ hB₁d; rw [hB100, zero_add] at h1; exact h1
  have hA₁_dec : A₁ = X w23SubB * A₁₁₀ + X (w3Sub 1) * A₁₀₁ + X w23SubB * X (w3Sub 1) * A₁₁₁ := by
    have h1 := decomp_w23_y1 A₁ hA₁d; rw [hA100, zero_add] at h1; exact h1
  have he01_L0 : e01V = lowerInitSub 0 (w3Sub 0) := by decide
  have he01_L1 : e01V = lowerInitSub 1 (w3Sub 0) := by decide
  have hr0 : r ≠ 0 := by rcases hr with rfl | rfl | rfl <;> decide
  have hr1 : r ≠ 1 := by rcases hr with rfl | rfl | rfl <;> decide
  have hU1_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e01V t) 1) Q = eval (upperProf P a 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e01V Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
      simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e01V, edgeY5_val] at hb
      have hf : decide ((1 : Fin 5) ≠ 0 ∧ (1 : Fin 5) ≠ 1) = false := by simp
      rw [hf] at hb; exact Bool.noConfusion hb
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← h']; exact hmem)
      simp [e01V, edgeY5_val, hm, hm0]
  have hUr_ind (Q : MvPolynomial NonTop4 K)
      (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (hQw23 : w23SubB ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e01V t) r) Q = eval (upperProf P a r) Q := by
    refine eval_upperProf_update_indep hMA r e01V Q (fun u hu hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hu_w23 : u = w23SubB := by
        have hw23_eq : (⟨Fin.insertNth r true w23SubB.1, by rcases hr with rfl | rfl | rfl <;> decide⟩ :
            InitialVertex 4) = e01V := Subtype.ext (by dsimp only; rcases hr with rfl | rfl | rfl <;> decide)
        exact Subtype.ext (insertNth_bool_injective r true (congrArg Subtype.val (heq.trans hw23_eq.symm)))
      exact hQw23 (hu_w23 ▸ hu)
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by
        have hup : upSlot r 0 = w3Sub 0 := by rcases hr with rfl | rfl | rfl <;> decide
        rw [← hup, ← h']; exact hmem)
      have hm1 : m ≠ 1 := fun h' ↦ hQy1 (by rw [← upSlot_one_eq_w3Sub_1 r hr, ← h']; exact hmem)
      simp [e01V, edgeY5_val, hm0, hm1]
  have h_dead_all (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQy0 : w3Sub 0 ∉ Q.vars) :
      (w3Sub 0 ∉ (evalZeroVar (w3Sub 1) (pderiv w23SubB Q)).vars ∧
        w3Sub 1 ∉ (evalZeroVar (w3Sub 1) (pderiv w23SubB Q)).vars ∧
        w23SubB ∉ (evalZeroVar (w3Sub 1) (pderiv w23SubB Q)).vars) ∧
      (w3Sub 0 ∉ (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)).vars ∧
        w3Sub 1 ∉ (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)).vars ∧
        w23SubB ∉ (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)).vars) ∧
      (w3Sub 0 ∉ (pderiv w23SubB (pderiv (w3Sub 1) Q)).vars ∧
        w3Sub 1 ∉ (pderiv w23SubB (pderiv (w3Sub 1) Q)).vars ∧
        w23SubB ∉ (pderiv w23SubB (pderiv (w3Sub 1) Q)).vars) :=
    ⟨⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0),
      notMem_vars_evalZeroVar _ _,
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd w23SubB))⟩,
     ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1))),
      notMem_vars_evalZeroVar _ _⟩,
     ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0),
      notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1))),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hQd w23SubB))⟩⟩
  have hA₀_vars := h_dead_all A₀ hA₀d hA₀_y0
  have hB₁_vars := h_dead_all B₁ hB₁d hB₁_y0
  have hA₁_vars := h_dead_all A₁ hA₁d hA₁_y0
  let a0L0 := eval (a ∘ lowerInitSub 0) A₀; let a1L0 := eval (a ∘ lowerInitSub 0) A₁
  let b1L0 := eval (a ∘ lowerInitSub 0) B₁
  let a0L1 := eval (a ∘ lowerInitSub 1) A₀; let a1L1 := eval (a ∘ lowerInitSub 1) A₁
  let b1L1 := eval (a ∘ lowerInitSub 1) B₁
  let q_t : Polynomial K := Polynomial.X *
    (Polynomial.C a0L0 + Polynomial.C a1L0 * Polynomial.X) *
    (Polynomial.C a0L1 + Polynomial.C a1L1 * Polynomial.X)
  have hq_ne : q_t ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero haA0_0))
      (poly_C_add_C_mul_X_ne_zero haA0_1)
  let d0p : Polynomial K := Polynomial.C a0L0 + Polynomial.C a1L0 * Polynomial.X
  let d1p : Polynomial K := Polynomial.C a0L1 + Polynomial.C a1L1 * Polynomial.X
  let u1B1 := eval (upperProf P a 1) B₁; let u1A0 := eval (upperProf P a 1) A₀
  let u1A1 := eval (upperProf P a 1) A₁
  let urA010 := eval (upperProf P a r) A₀₁₀; let urA001 := eval (upperProf P a r) A₀₀₁
  let urA011 := eval (upperProf P a r) A₀₁₁
  let urB110 := eval (upperProf P a r) B₁₁₀; let urB101 := eval (upperProf P a r) B₁₀₁
  let urB111 := eval (upperProf P a r) B₁₁₁
  let urA110 := eval (upperProf P a r) A₁₁₀; let urA101 := eval (upperProf P a r) A₁₀₁
  let urA111 := eval (upperProf P a r) A₁₁₁
  -- Cleared polynomial after cancelling `-t^2 * b1L0`:
  let P_t : Polynomial K :=
    Polynomial.C u1B1 *
      (d0p * (d1p * Polynomial.C urA010 - Polynomial.C b1L1 * Polynomial.C urA001 -
          Polynomial.X * Polynomial.C b1L1 * Polynomial.C urA011) -
        Polynomial.X * Polynomial.C b1L0 *
          (d1p * Polynomial.C urA110 - Polynomial.C b1L1 * Polynomial.C urA101 -
            Polynomial.X * Polynomial.C b1L1 * Polynomial.C urA111)) -
    (d1p * Polynomial.C urB110 - Polynomial.C b1L1 * Polynomial.C urB101 -
        Polynomial.X * Polynomial.C b1L1 * Polynomial.C urB111) *
      (d0p * Polynomial.C u1A0 - Polynomial.X * Polynomial.C b1L0 * Polynomial.C u1A1)
  have hP_zero : P_t = 0 := poly_eq_zero_of_eval_zero_outside P_t q_t hq_ne fun t ht ↦ by
    simp only [q_t, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd0 : a0L0 + a1L0 * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd1 : a0L1 + a1L1 * t ≠ 0 := right_ne_zero_of_mul ht
    have hAa_t : ∀ m : Fin 5, eval (update a e01V t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      by_cases hm0 : m = 0
      · subst hm0; rw [comp_update_lowerInitSub_eq 0 e01V (w3Sub 0) he01_L0 a t, hA_eq, map_add, map_mul, eval_X,
          update_self, eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]; convert hd0 using 1; ring
      · by_cases hm1 : m = 1
        · subst hm1; rw [comp_update_lowerInitSub_eq 1 e01V (w3Sub 0) he01_L1 a t, hA_eq, map_add, map_mul, eval_X,
            update_self, eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]; convert hd1 using 1; ring
        · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm1 a t]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA234 m hm0 hm1
    have hZ0_t : lowerZ P id (update a e01V t) 0 = -(t * b1L0) / (a0L0 + a1L0 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 0 e01V (w3Sub 0) he01_L0 a t, hB_eq, hA_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]; ring
    have hZ1_t : lowerZ P id (update a e01V t) 1 = -(t * b1L1) / (a0L1 + a1L1 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 1 e01V (w3Sub 0) he01_L1 a t, hB_eq, hA_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]; ring
    have hcr := cross_upperProf h (update a e01V t) 1 r hAa_t
    have h1y0 : upperProf P (update a e01V t) 1 (w3Sub 0) = lowerZ P id (update a e01V t) 0 := by
      simpa [show upSlot 1 0 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 1) (m := 0) (by decide)
    have hry0 : upperProf P (update a e01V t) r (w3Sub 0) = lowerZ P id (update a e01V t) 0 := by
      have hup : upSlot r 0 = w3Sub 0 := by rcases hr with rfl | rfl | rfl <;> decide
      simpa [hup] using upperProf_upSlot P _ (r := r) (m := 0) hr0.symm
    have hry1 : upperProf P (update a e01V t) r (w3Sub 1) = lowerZ P id (update a e01V t) 1 := by
      simpa [upSlot_one_eq_w3Sub_1 r hr] using upperProf_upSlot P _ (r := r) (m := 1) hr1.symm
    have hrw23 : upperProf P (update a e01V t) r w23SubB = t := by
      have hlt : Cube.weight (Fin.insertNth r true w23SubB.1) < 4 := by rcases hr with rfl | rfl | rfl <;> decide
      have heq : (⟨Fin.insertNth r true w23SubB.1, hlt⟩ : InitialVertex 4) = e01V :=
        Subtype.ext (by dsimp only; rcases hr with rfl | rfl | rfl <;> decide)
      rw [upperProf_of_lt P _ r w23SubB hlt, heq, update_self]
    have hBU1 : eval (upperProf P (update a e01V t) 1) (topBSub P) =
        (-(t * b1L0) / (a0L0 + a1L0 * t)) * u1B1 := by
      rw [hB_eq, map_mul, eval_X, h1y0, hZ0_t, hU1_ind B₁ hB₁_y0 t]
    have hAU1 : eval (upperProf P (update a e01V t) 1) (topASub P) =
        u1A0 + (-(t * b1L0) / (a0L0 + a1L0 * t)) * u1A1 := by
      rw [hA_eq, map_add, map_mul, eval_X, h1y0, hZ0_t, hU1_ind A₀ hA₀_y0 t, hU1_ind A₁ hA₁_y0 t]
    set z0 := -(t * b1L0) / (a0L0 + a1L0 * t)
    set z1 := -(t * b1L1) / (a0L1 + a1L1 * t)
    have hBUr : eval (upperProf P (update a e01V t) r) (topBSub P) =
        z0 * (t * urB110 + z1 * urB101 + t * z1 * urB111) := by
      rw [hB_eq, hB₁_dec]
      simp only [map_add, map_mul, eval_X, hry0, hry1, hrw23, hZ0_t, hZ1_t,
        hUr_ind B₁₁₀ hB₁_vars.1.1 hB₁_vars.1.2.1 hB₁_vars.1.2.2 t,
        hUr_ind B₁₀₁ hB₁_vars.2.1.1 hB₁_vars.2.1.2.1 hB₁_vars.2.1.2.2 t,
        hUr_ind B₁₁₁ hB₁_vars.2.2.1 hB₁_vars.2.2.2.1 hB₁_vars.2.2.2.2 t]
      rfl
    have hAUr : eval (upperProf P (update a e01V t) r) (topASub P) =
        (t * urA010 + z1 * urA001 + t * z1 * urA011) +
        z0 * (t * urA110 + z1 * urA101 + t * z1 * urA111) := by
      rw [hA_eq, hA₀_dec, hA₁_dec]
      simp only [map_add, map_mul, eval_X, hry0, hry1, hrw23, hZ0_t, hZ1_t,
        hUr_ind A₀₁₀ hA₀_vars.1.1 hA₀_vars.1.2.1 hA₀_vars.1.2.2 t,
        hUr_ind A₀₀₁ hA₀_vars.2.1.1 hA₀_vars.2.1.2.1 hA₀_vars.2.1.2.2 t,
        hUr_ind A₀₁₁ hA₀_vars.2.2.1 hA₀_vars.2.2.2.1 hA₀_vars.2.2.2.2 t,
        hUr_ind A₁₁₀ hA₁_vars.1.1 hA₁_vars.1.2.1 hA₁_vars.1.2.2 t,
        hUr_ind A₁₀₁ hA₁_vars.2.1.1 hA₁_vars.2.1.2.1 hA₁_vars.2.1.2.2 t,
        hUr_ind A₁₁₁ hA₁_vars.2.2.1 hA₁_vars.2.2.2.1 hA₁_vars.2.2.2.2 t]
      rfl
    rw [hBU1, hAU1, hBUr, hAUr] at hcr
    have hinv0 : (a0L0 + a1L0 * t) * z0 = -(t * b1L0) := mul_div_cancel₀ _ hd0
    have hinv1 : (a0L1 + a1L1 * t) * z1 = -(t * b1L1) := mul_div_cancel₀ _ hd1
    have hcr_clear : -(t * t * b1L0) * P_t.eval t = 0 := by
      simp only [P_t, d0p, d1p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have hfac0 : (a0L0 + a1L0 * t) ^ 2 * (a0L1 + a1L1 * t) *
          (z0 * u1B1 * ((t * urA010 + z1 * urA001 + t * z1 * urA011) +
            z0 * (t * urA110 + z1 * urA101 + t * z1 * urA111)) -
          z0 * (t * urB110 + z1 * urB101 + t * z1 * urB111) * (u1A0 + z0 * u1A1)) = 0 := by
        rw [sub_eq_zero.mpr hcr, mul_zero]
      -- Eliminate `z0` and `z1` using `hinv0`, `hinv1`:
      have hstep : (a0L0 + a1L0 * t) * (a0L1 + a1L1 * t) *
          ((t * urA010 + z1 * urA001 + t * z1 * urA011) +
            z0 * (t * urA110 + z1 * urA101 + t * z1 * urA111)) =
          t * ((a0L0 + a1L0 * t) * ((a0L1 + a1L1 * t) * urA010 - b1L1 * urA001 - t * b1L1 * urA011) -
            t * b1L0 * ((a0L1 + a1L1 * t) * urA110 - b1L1 * urA101 - t * b1L1 * urA111)) := by
        linear_combination (a0L0 + a1L0 * t) * (urA001 + t * urA011) * hinv1 +
          (t * (a0L1 + a1L1 * t) * urA110 + (a0L1 + a1L1 * t) * z1 * urA101 +
            t * (a0L1 + a1L1 * t) * z1 * urA111) * hinv0 -
          t * b1L0 * (urA101 + t * urA111) * hinv1
      have hstep2 : (a0L1 + a1L1 * t) * (t * urB110 + z1 * urB101 + t * z1 * urB111) =
          t * ((a0L1 + a1L1 * t) * urB110 - b1L1 * urB101 - t * b1L1 * urB111) := by
        linear_combination (urB101 + t * urB111) * hinv1
      have hstep3 : (a0L0 + a1L0 * t) * (u1A0 + z0 * u1A1) =
          (a0L0 + a1L0 * t) * u1A0 - t * b1L0 * u1A1 := by
        linear_combination u1A1 * hinv0
      linear_combination hfac0 -
        ((a0L0 + a1L0 * t) * (a0L1 + a1L1 * t) * u1B1 *
          ((t * urA010 + z1 * urA001 + t * z1 * urA011) +
            z0 * (t * urA110 + z1 * urA101 + t * z1 * urA111)) -
         (a0L0 + a1L0 * t) * (a0L1 + a1L1 * t) *
          (t * urB110 + z1 * urB101 + t * z1 * urB111) * (u1A0 + z0 * u1A1)) * hinv0 +
        t * b1L0 * u1B1 * hstep -
        t * b1L0 * ((a0L0 + a1L0 * t) * (u1A0 + z0 * u1A1)) * hstep2 -
        t * t * b1L0 * ((a0L1 + a1L1 * t) * urB110 - b1L1 * urB101 - t * b1L1 * urB111) * hstep3
    exact (mul_eq_zero.mp hcr_clear).resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht0 ht0) haB1_0))
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP_zero
  simp only [P_t, d0p, d1p, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at h0
  dsimp only [c₁]
  field_simp [haA0_1]
  have hfac : a0L0 * (u1B1 * (urA010 * a0L1 - b1L1 * urA001) - (urB110 * a0L1 - b1L1 * urB101) * u1A0) = 0 := by
    linear_combination h0
  have hres := (mul_eq_zero.mp hfac).resolve_left haA0_0
  dsimp only [a0L1, b1L1, u1B1, u1A0, urA010, urA001, urB110, urB101] at hres
  linear_combination hres

/-- **Master Identity `(M1')` (Lemma 3.1b):**
Combining `branchIIb_U01_t0_rel` and `branchIIb_M2` yields `c₀ * A₀(U₀) * (B₁,₁₀ - c₁ B₁,₀₁)(U_r)
= c₁ * B₁(U₀) * (A₀,₁₀ - c₁ A₀,₀₁)(U_r)`. -/
theorem branchIIb_M1_prime [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))) = 0)
    (hA100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) = 0) :
    let A₀ := evalZeroVar (w3Sub 0) (topASub P)
    let B₁ := pderiv (w3Sub 0) (topBSub P)
    let A₀₁₀ := evalZeroVar (w3Sub 1) (pderiv w23SubB A₀)
    let A₀₀₁ := evalZeroVar w23SubB (pderiv (w3Sub 1) A₀)
    let B₁₁₀ := evalZeroVar (w3Sub 1) (pderiv w23SubB B₁)
    let B₁₀₁ := evalZeroVar w23SubB (pderiv (w3Sub 1) B₁)
    ∀ (r : Fin 5), (r = 2 ∨ r = 3 ∨ r = 4) →
    ∀ (a : InitialData 4 K),
      eval (a ∘ lowerInitSub 0) A₀ ≠ 0 → eval (a ∘ lowerInitSub 1) A₀ ≠ 0 →
      eval (a ∘ lowerInitSub 0) B₁ ≠ 0 → eval (upperProf P a 1) A₀ ≠ 0 →
      (∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0) →
      let c₀ := eval (a ∘ lowerInitSub 0) B₁ / eval (a ∘ lowerInitSub 0) A₀
      let c₁ := eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀
      c₀ * eval (upperProf P a 0) A₀ * (eval (upperProf P a r) B₁₁₀ - c₁ * eval (upperProf P a r) B₁₀₁) =
        c₁ * eval (upperProf P a 0) B₁ * (eval (upperProf P a r) A₀₁₀ - c₁ * eval (upperProf P a r) A₀₀₁) := by
  intro A₀ B₁ A₀₁₀ A₀₀₁ B₁₁₀ B₁₀₁ r hr a haA0_0 haA0_1 haB1_0 haU1A0 haA234 c₀ c₁
  have hM1 := branchIIb_U01_t0_rel h hB0 a haA0_0 haA0_1 haA234
  have hM2 := branchIIb_M2 h hB0 hA000 hB100 hA100 r hr a haA0_0 haA0_1 haB1_0 haA234
  have hfac : eval (upperProf P a 1) A₀ *
      (c₀ * eval (upperProf P a 0) A₀ * (eval (upperProf P a r) B₁₁₀ - c₁ * eval (upperProf P a r) B₁₀₁) -
       c₁ * eval (upperProf P a 0) B₁ * (eval (upperProf P a r) A₀₁₀ - c₁ * eval (upperProf P a r) A₀₀₁)) = 0 := by
    dsimp only [A₀, B₁, A₀₁₀, A₀₀₁, B₁₁₀, B₁₀₁, c₀, c₁] at hM1 hM2 ⊢
    linear_combination
      -(eval (a ∘ lowerInitSub 0) (pderiv (w3Sub 0) (topBSub P)) / eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub P))) *
        eval (upperProf P a 0) (evalZeroVar (w3Sub 0) (topASub P)) * hM2 -
      (eval (upperProf P a r) (evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P)))) -
        (eval (a ∘ lowerInitSub 1) (pderiv (w3Sub 0) (topBSub P)) / eval (a ∘ lowerInitSub 1) (evalZeroVar (w3Sub 0) (topASub P))) *
          eval (upperProf P a r) (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))))) * hM1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haU1A0)

/-! ## 3. Step 1 (`all_zero`) Setup & Universal Identities `(AZ1)`, `(AZ2)`, `(AZ3)` (§4.1) -/

/-- Bundled hypotheses for Step 1 (`all_zero`: `A₀,₁₀ = A₀,₀₁ = B₁,₁₀ = B₁,₀₁ = 0`). -/
structure AllZeroHyp (P : MvPolynomial (Vertex 4) K) : Prop where
  cand : AllDegCandidate P
  hAs1 : rename s1Collapse4 (topASub P) ≠ 0
  hBs1 : rename s1Collapse4 (topBSub P) = 0
  hA0ne : evalZeroVar (w3Sub 0) (topASub P) ≠ 0
  hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0
  hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0
  hB100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))) = 0
  hA100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) = 0
  hA010 : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) = 0
  hA001 : evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0
  hB110 : evalZeroVar (w3Sub 1) (pderiv w23SubB (pderiv (w3Sub 0) (topBSub P))) = 0
  hB101 : evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))) = 0

namespace AllZeroHyp

abbrev A0 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar (w3Sub 0) (topASub P)
abbrev A1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := pderiv (w3Sub 0) (topASub P)
abbrev B1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := pderiv (w3Sub 0) (topBSub P)

abbrev A011 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := pderiv w23SubB (pderiv (w3Sub 1) (A0 P))
abbrev B111 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := pderiv w23SubB (pderiv (w3Sub 1) (B1 P))
abbrev A110 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar (w3Sub 1) (pderiv w23SubB (A1 P))
abbrev A101 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar w23SubB (pderiv (w3Sub 1) (A1 P))
abbrev A111 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := pderiv w23SubB (pderiv (w3Sub 1) (A1 P))

abbrev g00 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P))
abbrev g10 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar (w3Sub 2) (pderiv w13SubB (A011 P))
abbrev g01 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar w13SubB (pderiv (w3Sub 2) (A011 P))
abbrev g11 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := pderiv w13SubB (pderiv (w3Sub 2) (A011 P))

abbrev f00 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P))
abbrev f10 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P))
abbrev f01 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar w13SubB (pderiv (w3Sub 2) (B111 P))
abbrev f11 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := pderiv w13SubB (pderiv (w3Sub 2) (B111 P))

abbrev a110_0 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A110 P))
abbrev a101_0 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A101 P))
abbrev a111_0 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K := evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A111 P))

theorem A_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    topASub P = A0 P + X (w3Sub 0) * A1 P := by
  have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hz.cand.multiAffine (w3Sub 0))
  linear_combination h1

theorem B_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    topBSub P = X (w3Sub 0) * B1 P :=
  eq_X_mul_pderiv_of_evalZeroVar_eq_zero (degreeOf_topBSub_le_one hz.cand.multiAffine (w3Sub 0)) hz.hB0

theorem A0_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    A0 P = X w23SubB * X (w3Sub 1) * A011 P := by
  have h1 := decomp_w23_y1 (A0 P) (deg_le_one_ez (degreeOf_topASub_le_one hz.cand.multiAffine) (w3Sub 0))
  rw [hz.hA000, hz.hA010, hz.hA001] at h1; simpa using h1

theorem B1_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    B1 P = X w23SubB * X (w3Sub 1) * B111 P := by
  have h1 := decomp_w23_y1 (B1 P) (deg_le_one_pd (degreeOf_topBSub_le_one hz.cand.multiAffine) (w3Sub 0))
  rw [hz.hB100, hz.hB110, hz.hB101] at h1; simpa using h1

theorem A1_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    A1 P = X w23SubB * A110 P + X (w3Sub 1) * A101 P + X w23SubB * X (w3Sub 1) * A111 P := by
  have h1 := decomp_w23_y1 (A1 P) (deg_le_one_pd (degreeOf_topASub_le_one hz.cand.multiAffine) (w3Sub 0))
  rw [hz.hA100, zero_add] at h1; exact h1

theorem A011_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : A011 P ≠ 0 :=
  fun h0 ↦ hz.hA0ne (by change A0 P = 0; rw [hz.A0_eq, h0, mul_zero])

theorem B111_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : B111 P ≠ 0 :=
  fun h0 ↦ topBSub_ne_zero_of_allDeg hz.cand (by rw [hz.B_eq, hz.B1_eq, h0, mul_zero, mul_zero])

theorem A110_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : A110 P ≠ 0 := by
  intro h0
  refine not_X_dvd_of_allDeg hz.cand (w3Sub 1)
    (Q₁ := X w23SubB * A011 P + X (w3Sub 0) * (A101 P + X w23SubB * A111 P))
    (Q₂ := X (w3Sub 0) * X w23SubB * B111 P) ?_ ?_
  · rw [hz.A_eq, hz.A0_eq, hz.A1_eq, h0]; ring
  · rw [hz.B_eq, hz.B1_eq]; ring

theorem A101_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : A101 P ≠ 0 := by
  intro h0
  refine not_X_dvd_of_allDeg hz.cand w23SubB
    (Q₁ := X (w3Sub 1) * A011 P + X (w3Sub 0) * (A110 P + X (w3Sub 1) * A111 P))
    (Q₂ := X (w3Sub 0) * X (w3Sub 1) * B111 P) ?_ ?_
  · rw [hz.A_eq, hz.A0_eq, hz.A1_eq, h0]; ring
  · rw [hz.B_eq, hz.B1_eq]; ring

theorem A011_deg {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : ∀ v, (A011 P).degreeOf v ≤ 1 :=
  deg_le_one_pd (deg_le_one_pd (deg_le_one_ez (degreeOf_topASub_le_one hz.cand.multiAffine) _) _) _

theorem B111_deg {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : ∀ v, (B111 P).degreeOf v ≤ 1 :=
  deg_le_one_pd (deg_le_one_pd (deg_le_one_pd (degreeOf_topBSub_le_one hz.cand.multiAffine) _) _) _

theorem A110_deg {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : ∀ v, (A110 P).degreeOf v ≤ 1 :=
  deg_le_one_ez (deg_le_one_pd (deg_le_one_pd (degreeOf_topASub_le_one hz.cand.multiAffine) _) _) _

theorem A101_deg {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : ∀ v, (A101 P).degreeOf v ≤ 1 :=
  deg_le_one_ez (deg_le_one_pd (deg_le_one_pd (degreeOf_topASub_le_one hz.cand.multiAffine) _) _) _

theorem A111_deg {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : ∀ v, (A111 P).degreeOf v ≤ 1 :=
  deg_le_one_pd (deg_le_one_pd (deg_le_one_pd (degreeOf_topASub_le_one hz.cand.multiAffine) _) _) _

theorem A011_dead {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    w3Sub 0 ∉ (A011 P).vars ∧ w3Sub 1 ∉ (A011 P).vars ∧ w23SubB ∉ (A011 P).vars := by
  have hMA := hz.cand.multiAffine
  have h0 : ∀ v, (A0 P).degreeOf v ≤ 1 := deg_le_one_ez (degreeOf_topASub_le_one hMA) _
  exact ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)),
    notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (h0 (w3Sub 1))),
    notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (h0 w23SubB))⟩

theorem B111_dead {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    w3Sub 0 ∉ (B111 P).vars ∧ w3Sub 1 ∉ (B111 P).vars ∧ w23SubB ∉ (B111 P).vars := by
  have hMA := hz.cand.multiAffine
  have h0 : ∀ v, (B1 P).degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topBSub_le_one hMA) _
  exact ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _
      (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))),
    notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (h0 (w3Sub 1))),
    notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (h0 w23SubB))⟩

theorem A110_dead {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    w3Sub 0 ∉ (A110 P).vars ∧ w3Sub 1 ∉ (A110 P).vars ∧ w23SubB ∉ (A110 P).vars := by
  have hMA := hz.cand.multiAffine
  have h0 : ∀ v, (A1 P).degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topASub_le_one hMA) _
  exact ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _
      (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))),
    notMem_vars_evalZeroVar _ _,
    notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (h0 w23SubB))⟩

theorem A101_dead {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    w3Sub 0 ∉ (A101 P).vars ∧ w3Sub 1 ∉ (A101 P).vars ∧ w23SubB ∉ (A101 P).vars := by
  have hMA := hz.cand.multiAffine
  have h0 : ∀ v, (A1 P).degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topASub_le_one hMA) _
  exact ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _
      (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))),
    notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (h0 (w3Sub 1))),
    notMem_vars_evalZeroVar _ _⟩

theorem A111_dead {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    w3Sub 0 ∉ (A111 P).vars ∧ w3Sub 1 ∉ (A111 P).vars ∧ w23SubB ∉ (A111 P).vars := by
  have hMA := hz.cand.multiAffine
  have h0 : ∀ v, (A1 P).degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topASub_le_one hMA) _
  exact ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _
      (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))),
    notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (h0 (w3Sub 1))),
    notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (h0 w23SubB))⟩

/-- Contradiction from `B₁,₁₁ = C k * A₀,₁₁` via **(K0)** (`not_B1_proportional_A0`). -/
theorem not_B111_prop_A011 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    {k : K} (hrel : B111 P = C k * A011 P) : False := by
  have hk : k ≠ 0 := fun h0 ↦ hz.B111_ne (by rw [hrel, h0, map_zero, zero_mul])
  refine not_B1_proportional_A0 hz.cand hz.hAs1 hz.hBs1 hz.hB0 hk ?_
  change B1 P = C k * A0 P; rw [hz.B1_eq, hz.A0_eq, hrel]; ring

/-- **(AZ1):** Cancelling `w₂₃ y₁` from `branchIIb_U01_t0_rel`. -/
theorem AZ1 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (a : InitialData 4 K)
    (hL0 : eval (a ∘ lowerInitSub 0) (A011 P) ≠ 0)
    (hL1 : eval (a ∘ lowerInitSub 1) (A011 P) ≠ 0)
    (hw0 : a w0V ≠ 0) (he02 : a e02V ≠ 0) (he12 : a e12V ≠ 0)
    (haA234 : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0)
    (hZ2 : lowerZ P id a 2 ≠ 0) :
    eval (a ∘ lowerInitSub 1) (B111 P) * eval (a ∘ lowerInitSub 0) (A011 P) *
        eval (upperProf P a 0) (B111 P) * eval (upperProf P a 1) (A011 P) =
      eval (a ∘ lowerInitSub 0) (B111 P) * eval (a ∘ lowerInitSub 1) (A011 P) *
        eval (upperProf P a 0) (A011 P) * eval (upperProf P a 1) (B111 P) := by
  have hA0_0 : eval (a ∘ lowerInitSub 0) (A0 P) ≠ 0 := by
    rw [hz.A0_eq, map_mul, map_mul, eval_X, eval_X]
    have hw : (a ∘ lowerInitSub 0) w23SubB = a w0V := congrArg a (by decide)
    have hy : (a ∘ lowerInitSub 0) (w3Sub 1) = a e02V := congrArg a (by decide)
    rw [hw, hy]; exact mul_ne_zero (mul_ne_zero hw0 he02) hL0
  have hA0_1 : eval (a ∘ lowerInitSub 1) (A0 P) ≠ 0 := by
    rw [hz.A0_eq, map_mul, map_mul, eval_X, eval_X]
    have hw : (a ∘ lowerInitSub 1) w23SubB = a w0V := congrArg a (by decide)
    have hy : (a ∘ lowerInitSub 1) (w3Sub 1) = a e12V := congrArg a (by decide)
    rw [hw, hy]; exact mul_ne_zero (mul_ne_zero hw0 he12) hL1
  have hM1 := branchIIb_U01_t0_rel hz.cand hz.hB0 a hA0_0 hA0_1 haA234
  change eval (a ∘ lowerInitSub 1) (B1 P) / eval (a ∘ lowerInitSub 1) (A0 P) *
      eval (upperProf P a 0) (B1 P) * eval (upperProf P a 1) (A0 P) =
    eval (a ∘ lowerInitSub 0) (B1 P) / eval (a ∘ lowerInitSub 0) (A0 P) *
      eval (upperProf P a 0) (A0 P) * eval (upperProf P a 1) (B1 P) at hM1
  rw [hz.A0_eq, hz.B1_eq] at hM1
  simp only [map_mul, eval_X] at hM1
  have hU0_w23 : upperProf P a 0 w23SubB = a e12V :=
    upperProf_eq_of_lt_eq P a 0 w23SubB e12V (by decide) (by decide)
  have hU1_w23 : upperProf P a 1 w23SubB = a e02V :=
    upperProf_eq_of_lt_eq P a 1 w23SubB e02V (by decide) (by decide)
  have hU0_y1 : upperProf P a 0 (w3Sub 1) = lowerZ P id a 2 := by
    simpa [show upSlot 0 2 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 0) (m := 2) (by decide)
  have hU1_y1 : upperProf P a 1 (w3Sub 1) = lowerZ P id a 2 := by
    simpa [show upSlot 1 2 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 1) (m := 2) (by decide)
  have hL0_w23 : (a ∘ lowerInitSub 0) w23SubB = a w0V := congrArg a (by decide)
  have hL0_y1 : (a ∘ lowerInitSub 0) (w3Sub 1) = a e02V := congrArg a (by decide)
  have hL1_w23 : (a ∘ lowerInitSub 1) w23SubB = a w0V := congrArg a (by decide)
  have hL1_y1 : (a ∘ lowerInitSub 1) (w3Sub 1) = a e12V := congrArg a (by decide)
  rw [hU0_w23, hU1_w23, hU0_y1, hU1_y1, hL0_w23, hL0_y1, hL1_w23, hL1_y1] at hM1
  have hne : a w0V * a e02V * (a w0V * a e12V) * (a e12V * a e02V * (lowerZ P id a 2) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hw0 he02) (mul_ne_zero hw0 he12))
      (mul_ne_zero (mul_ne_zero he12 he02) (pow_ne_zero 2 hZ2))
  have hden0 : a w0V * a e02V * eval (a ∘ lowerInitSub 0) (A011 P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hw0 he02) hL0
  have hden1 : a w0V * a e12V * eval (a ∘ lowerInitSub 1) (A011 P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hw0 he12) hL1
  field_simp [hden0, hden1] at hM1
  linear_combination hM1

set_option maxHeartbeats 1600000 in
/-- **(AZ2):** `O(e₀₂¹)` coefficient of `B(U₀) A(U₂) - B(U₂) A(U₀) = 0`. -/
theorem AZ2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (a : InitialData 4 K)
    (he01 : a e01V ≠ 0) (hw0 : a w0V ≠ 0) (he12 : a e12V ≠ 0)
    (hL0_A110 : eval (a ∘ lowerInitSub 0) (A110 P) ≠ 0)
    (hL2_A011 : eval (a ∘ lowerInitSub 2) (A011 P) ≠ 0)
    (haA134 : ∀ m : Fin 5, m ≠ 0 → m ≠ 2 → eval a (lowerA4 (polyFn P) m) ≠ 0)
    (hZ1 : lowerZ P id a 1 ≠ 0) :
    eval (a ∘ lowerInitSub 2) (B111 P) * eval (a ∘ lowerInitSub 0) (A110 P) *
        eval (upperProf P a 0) (B111 P) * eval (upperProf P a 2) (A011 P) =
      eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 0) (B111 P) *
        eval (upperProf P a 0) (A110 P) * eval (upperProf P a 2) (B111 P) := by
  have hMA := hz.cand.multiAffine
  have he02_L0 : e02V = lowerInitSub 0 (w3Sub 1) := by decide
  have he02_L2 : e02V = lowerInitSub 2 (w3Sub 0) := by decide
  have hU0_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e02V t) 0) Q = eval (upperProf P a 0) Q := by
    refine eval_upperProf_update_indep hMA 0 e02V Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
      simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e02V, edgeY5_val] at hb
      have hf : decide ((0 : Fin 5) ≠ 0 ∧ (0 : Fin 5) ≠ 2) = false := by simp
      rw [hf] at hb; exact Bool.noConfusion hb
    · have hm2 : m ≠ 2 := fun h' ↦ hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← h']; exact hmem)
      simp [e02V, edgeY5_val, hm, hm2]
  have hU2_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e02V t) 2) Q = eval (upperProf P a 2) Q := by
    refine eval_upperProf_update_indep hMA 2 e02V Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
      simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e02V, edgeY5_val] at hb
      have hf : decide ((2 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 2) = false := by simp
      rw [hf] at hb; exact Bool.noConfusion hb
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by rw [← show upSlot 2 0 = w3Sub 0 by decide, ← h']; exact hmem)
      simp [e02V, edgeY5_val, hm, hm0]
  let z1 := lowerZ P id a 1
  let bL0 := eval (a ∘ lowerInitSub 0) (B111 P); let a0L0 := eval (a ∘ lowerInitSub 0) (A011 P)
  let a110L0 := eval (a ∘ lowerInitSub 0) (A110 P); let a101L0 := eval (a ∘ lowerInitSub 0) (A101 P)
  let a111L0 := eval (a ∘ lowerInitSub 0) (A111 P)
  let bL2 := eval (a ∘ lowerInitSub 2) (B111 P); let a0L2 := eval (a ∘ lowerInitSub 2) (A011 P)
  let a1L2 := eval (a ∘ lowerInitSub 2) (A1 P)
  let d00 := a e01V * a w0V * a110L0
  let d01 := a w0V * a0L0 + a e01V * a101L0 + a e01V * a w0V * a111L0
  let d20 := a w0V * a e12V * a0L2
  have hd00 : d00 ≠ 0 := mul_ne_zero (mul_ne_zero he01 hw0) hL0_A110
  have hd20 : d20 ≠ 0 := mul_ne_zero (mul_ne_zero hw0 he12) hL2_A011
  let d0p : Polynomial K := Polynomial.C d00 + Polynomial.C d01 * Polynomial.X
  let d2p : Polynomial K := Polynomial.C d20 + Polynomial.C a1L2 * Polynomial.X
  let q_t : Polynomial K := Polynomial.X * d0p * d2p
  have hq_ne : q_t ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero hd00))
      (poly_C_add_C_mul_X_ne_zero hd20)
  let u0B := eval (upperProf P a 0) (B111 P); let u0A0 := eval (upperProf P a 0) (A011 P)
  let u0A110 := eval (upperProf P a 0) (A110 P); let u0A101 := eval (upperProf P a 0) (A101 P)
  let u0A111 := eval (upperProf P a 0) (A111 P)
  let u2B := eval (upperProf P a 2) (B111 P); let u2A0 := eval (upperProf P a 2) (A011 P)
  let u2A1 := eval (upperProf P a 2) (A1 P)
  let n0 := a e01V * a w0V * bL0
  let n2 := a w0V * a e12V * bL2
  let P_t : Polynomial K :=
    Polynomial.C n2 * Polynomial.C (z1 * a e12V * u0B) *
      (d0p * Polynomial.C (a e01V * z1 * u2A0) - Polynomial.X * Polynomial.C n0 * Polynomial.C u2A1) -
    Polynomial.C n0 * Polynomial.C (a e01V * z1 * u2B) *
      (d2p * Polynomial.C (z1 * a e12V * u0A110) -
        Polynomial.X * Polynomial.C n2 *
          Polynomial.C (a e12V * u0A0 + z1 * u0A101 + z1 * a e12V * u0A111))
  have hP_zero : P_t = 0 := poly_eq_zero_of_eval_zero_outside P_t q_t hq_ne fun t ht ↦ by
    simp only [q_t, d0p, d2p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd0 : d00 + d01 * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd2 : d20 + a1L2 * t ≠ 0 := right_ne_zero_of_mul ht
    have hAa_t : ∀ m : Fin 5, eval (update a e02V t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      by_cases hm0 : m = 0
      · subst hm0
        rw [comp_update_lowerInitSub_eq 0 e02V (w3Sub 1) he02_L0 a t, hz.A_eq, hz.A0_eq, hz.A1_eq]
        simp only [map_add, map_mul, eval_X, update_self,
          eval_update_of_notMem hz.A011_dead.2.1, eval_update_of_notMem hz.A110_dead.2.1,
          eval_update_of_notMem hz.A101_dead.2.1, eval_update_of_notMem hz.A111_dead.2.1,
          Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
          Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1)]
        have h0_y0 : (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V := congrArg a (by decide)
        have h0_w23 : (a ∘ lowerInitSub 0) w23SubB = a w0V := congrArg a (by decide)
        rw [h0_y0, h0_w23]; convert hd0 using 1; dsimp only [d00, d01, a0L0, a110L0, a101L0, a111L0]; ring
      · by_cases hm2 : m = 2
        · subst hm2
          rw [comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) he02_L2 a t, hz.A_eq, hz.A0_eq]
          simp only [map_add, map_mul, eval_X, update_self,
            eval_update_of_notMem hz.A011_dead.1,
            eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
            Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
            Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
          have h2_w23 : (a ∘ lowerInitSub 2) w23SubB = a w0V := congrArg a (by decide)
          have h2_y1 : (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V := congrArg a (by decide)
          rw [h2_w23, h2_y1]; convert hd2 using 1; dsimp only [d20, a0L2, a1L2]; ring
        · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm2 a t]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA134 m hm0 hm2
    have hZ0_t : lowerZ P id (update a e02V t) 0 = -(t * n0) / (d00 + d01 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 0 e02V (w3Sub 1) he02_L0 a t,
        hz.B_eq, hz.B1_eq, hz.A_eq, hz.A0_eq, hz.A1_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hz.B111_dead.2.1, eval_update_of_notMem hz.A011_dead.2.1,
        eval_update_of_notMem hz.A110_dead.2.1, eval_update_of_notMem hz.A101_dead.2.1,
        eval_update_of_notMem hz.A111_dead.2.1,
        Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1)]
      have h0_y0 : (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V := congrArg a (by decide)
      have h0_w23 : (a ∘ lowerInitSub 0) w23SubB = a w0V := congrArg a (by decide)
      rw [h0_y0, h0_w23]; dsimp only [n0, d00, d01, bL0, a0L0, a110L0, a101L0, a111L0]; ring_nf
    have hZ2_t : lowerZ P id (update a e02V t) 2 = -(t * n2) / (d20 + a1L2 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) he02_L2 a t,
        hz.B_eq, hz.B1_eq, hz.A_eq, hz.A0_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hz.B111_dead.1, eval_update_of_notMem hz.A011_dead.1,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
        Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
      have h2_w23 : (a ∘ lowerInitSub 2) w23SubB = a w0V := congrArg a (by decide)
      have h2_y1 : (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V := congrArg a (by decide)
      rw [h2_w23, h2_y1]; dsimp only [n2, d20, bL2, a0L2, a1L2]; ring_nf
    have hZ1_t : lowerZ P id (update a e02V t) 1 = z1 := by
      dsimp only [z1]; rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide)]
    have hcr := cross_upperProf hz.cand (update a e02V t) 0 2 hAa_t
    set z0t := -(t * n0) / (d00 + d01 * t)
    set z2t := -(t * n2) / (d20 + a1L2 * t)
    have hU0_y0 : upperProf P (update a e02V t) 0 (w3Sub 0) = z1 := by
      rw [← hZ1_t]; simpa [show upSlot 0 1 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 0) (m := 1) (by decide)
    have hU0_y1 : upperProf P (update a e02V t) 0 (w3Sub 1) = z2t := by
      rw [← hZ2_t]; simpa [show upSlot 0 2 = w3Sub 1 by decide] using upperProf_upSlot P _ (r := 0) (m := 2) (by decide)
    have hU0_w23 : upperProf P (update a e02V t) 0 w23SubB = a e12V := by
      rw [upperProf_eq_of_lt_eq P _ 0 w23SubB e12V (by decide) (by decide)]
      exact Function.update_of_ne (by decide : e12V ≠ e02V) t a
    have hU2_y0 : upperProf P (update a e02V t) 2 (w3Sub 0) = z0t := by
      rw [← hZ0_t]; simpa [show upSlot 2 0 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 2) (m := 0) (by decide)
    have hU2_y1 : upperProf P (update a e02V t) 2 (w3Sub 1) = z1 := by
      rw [← hZ1_t]; simpa [show upSlot 2 1 = w3Sub 1 by decide] using upperProf_upSlot P _ (r := 2) (m := 1) (by decide)
    have hU2_w23 : upperProf P (update a e02V t) 2 w23SubB = a e01V := by
      rw [upperProf_eq_of_lt_eq P _ 2 w23SubB e01V (by decide) (by decide)]
      exact Function.update_of_ne (by decide : e01V ≠ e02V) t a
    have hBU0 : eval (upperProf P (update a e02V t) 0) (topBSub P) = z2t * (z1 * a e12V * u0B) := by
      rw [hz.B_eq, hz.B1_eq]; simp only [map_mul, eval_X, hU0_y0, hU0_y1, hU0_w23,
        hU0_ind (B111 P) hz.B111_dead.2.1 t]; ring
    have hAU0 : eval (upperProf P (update a e02V t) 0) (topASub P) =
        z1 * a e12V * u0A110 + z2t * (a e12V * u0A0 + z1 * u0A101 + z1 * a e12V * u0A111) := by
      rw [hz.A_eq, hz.A0_eq, hz.A1_eq]
      simp only [map_add, map_mul, eval_X, hU0_y0, hU0_y1, hU0_w23,
        hU0_ind (A011 P) hz.A011_dead.2.1 t, hU0_ind (A110 P) hz.A110_dead.2.1 t,
        hU0_ind (A101 P) hz.A101_dead.2.1 t, hU0_ind (A111 P) hz.A111_dead.2.1 t]; ring
    have hBU2 : eval (upperProf P (update a e02V t) 2) (topBSub P) = z0t * (a e01V * z1 * u2B) := by
      rw [hz.B_eq, hz.B1_eq]; simp only [map_mul, eval_X, hU2_y0, hU2_y1, hU2_w23,
        hU2_ind (B111 P) hz.B111_dead.1 t]; ring
    have hAU2 : eval (upperProf P (update a e02V t) 2) (topASub P) = a e01V * z1 * u2A0 + z0t * u2A1 := by
      rw [hz.A_eq, hz.A0_eq]
      simp only [map_add, map_mul, eval_X, hU2_y0, hU2_y1, hU2_w23,
        hU2_ind (A011 P) hz.A011_dead.1 t,
        hU2_ind (A1 P) (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))) t]; ring
    rw [hBU0, hAU0, hBU2, hAU2] at hcr
    have hinv0 : (d00 + d01 * t) * z0t = -(t * n0) := mul_div_cancel₀ _ hd0
    have hinv2 : (d20 + a1L2 * t) * z2t = -(t * n2) := mul_div_cancel₀ _ hd2
    have hfac : -t * P_t.eval t = 0 := by
      simp only [P_t, d0p, d2p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (d00 + d01 * t) * (d20 + a1L2 * t) * hcr -
        (d00 + d01 * t) * (z1 * a e12V * u0B) * (a e01V * z1 * u2A0 + z0t * u2A1) * hinv2 +
        t * n2 * (z1 * a e12V * u0B) * u2A1 * hinv0 +
        (d20 + a1L2 * t) * (a e01V * z1 * u2B) *
          (z1 * a e12V * u0A110 + z2t * (a e12V * u0A0 + z1 * u0A101 + z1 * a e12V * u0A111)) * hinv0 -
        t * n0 * (a e01V * z1 * u2B) * (a e12V * u0A0 + z1 * u0A101 + z1 * a e12V * u0A111) * hinv2
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr ht0)
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP_zero
  simp only [P_t, d0p, d2p, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at h0
  have hne : a e01V ^ 2 * a w0V ^ 2 * a e12V ^ 2 * z1 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he01) (pow_ne_zero 2 hw0)) (pow_ne_zero 2 he12))
      (pow_ne_zero 2 hZ1)
  have hfac : a e01V ^ 2 * a w0V ^ 2 * a e12V ^ 2 * z1 ^ 2 *
      (bL2 * a110L0 * u0B * u2A0 - a0L2 * bL0 * u0A110 * u2B) = 0 := by
    dsimp only [n0, n2, d00, d20] at h0; linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

set_option maxHeartbeats 1600000 in
/-- **(AZ3):** `O(e₀₂¹)` coefficient of `B(U₂) A(U_r) - B(U_r) A(U₂) = 0` (`r ∈ {3, 4}`). -/
theorem AZ3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (r : Fin 5) (hr : r = 3 ∨ r = 4) (a : InitialData 4 K)
    (he01 : a e01V ≠ 0) (hw0 : a w0V ≠ 0) (he12 : a e12V ≠ 0)
    (hL0_B : eval (a ∘ lowerInitSub 0) (B111 P) ≠ 0)
    (hL0_A110 : eval (a ∘ lowerInitSub 0) (A110 P) ≠ 0)
    (hL2_A011 : eval (a ∘ lowerInitSub 2) (A011 P) ≠ 0)
    (haA134 : ∀ m : Fin 5, m ≠ 0 → m ≠ 2 → eval a (lowerA4 (polyFn P) m) ≠ 0)
    (hZ1 : lowerZ P id a 1 ≠ 0) :
    eval (upperProf P a 2) (B111 P) * eval (upperProf P a r) (g00 P) =
      eval (upperProf P a r) (f00 P) * eval (upperProf P a 2) (A011 P) := by
  have hMA := hz.cand.multiAffine
  have he02_L0 : e02V = lowerInitSub 0 (w3Sub 1) := by decide
  have he02_L2 : e02V = lowerInitSub 2 (w3Sub 0) := by decide
  have hU2_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e02V t) 2) Q = eval (upperProf P a 2) Q := by
    refine eval_upperProf_update_indep hMA 2 e02V Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
      simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e02V, edgeY5_val] at hb
      have hf : decide ((2 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 2) = false := by simp
      rw [hf] at hb; exact Bool.noConfusion hb
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by rw [← show upSlot 2 0 = w3Sub 0 by decide, ← h']; exact hmem)
      simp [e02V, edgeY5_val, hm, hm0]
  have hUr_ind (Q : MvPolynomial NonTop4 K)
      (hQy0 : w3Sub 0 ∉ Q.vars) (hQy2 : w3Sub 2 ∉ Q.vars) (hQw13 : w13SubB ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e02V t) r) Q = eval (upperProf P a r) Q := by
    refine eval_upperProf_update_indep hMA r e02V Q (fun u hu hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hu_w13 : u = w13SubB := by
        have hw13_eq : (⟨Fin.insertNth r true w13SubB.1, by rcases hr with rfl | rfl <;> decide⟩ :
            InitialVertex 4) = e02V := Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)
        exact Subtype.ext (insertNth_bool_injective r true (congrArg Subtype.val (heq.trans hw13_eq.symm)))
      exact hQw13 (hu_w13 ▸ hu)
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by
        have hup : upSlot r 0 = w3Sub 0 := by rcases hr with rfl | rfl <;> decide
        rw [← hup, ← h']; exact hmem)
      have hm2 : m ≠ 2 := fun h' ↦ hQy2 (by
        have hup : upSlot r 2 = w3Sub 2 := by rcases hr with rfl | rfl <;> decide
        rw [← hup, ← h']; exact hmem)
      simp [e02V, edgeY5_val, hm0, hm2]
  have h_w13_y2_dead (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQy0 : w3Sub 0 ∉ Q.vars) :
      (w3Sub 0 ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars ∧
        w13SubB ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars) ∧
      (w3Sub 0 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w13SubB ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars) ∧
      (w3Sub 0 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w13SubB ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars) ∧
      (w3Sub 0 ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w3Sub 2 ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w13SubB ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars) :=
    ⟨⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hQy0),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
      notMem_vars_evalZeroVar _ _⟩,
     ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0),
      notMem_vars_evalZeroVar _ _,
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd w13SubB))⟩,
     ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))),
      notMem_vars_evalZeroVar _ _⟩,
     ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0),
      notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hQd w13SubB))⟩⟩
  have hAv := h_w13_y2_dead (A011 P) hz.A011_deg hz.A011_dead.1
  have hBv := h_w13_y2_dead (B111 P) hz.B111_deg hz.B111_dead.1
  have hA1v := h_w13_y2_dead (A1 P) (deg_le_one_pd (degreeOf_topASub_le_one hMA) _)
    (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))
  let z1 := lowerZ P id a 1
  let bL0 := eval (a ∘ lowerInitSub 0) (B111 P); let a0L0 := eval (a ∘ lowerInitSub 0) (A011 P)
  let a110L0 := eval (a ∘ lowerInitSub 0) (A110 P); let a101L0 := eval (a ∘ lowerInitSub 0) (A101 P)
  let a111L0 := eval (a ∘ lowerInitSub 0) (A111 P)
  let bL2 := eval (a ∘ lowerInitSub 2) (B111 P); let a0L2 := eval (a ∘ lowerInitSub 2) (A011 P)
  let a1L2 := eval (a ∘ lowerInitSub 2) (A1 P)
  let d00 := a e01V * a w0V * a110L0
  let d01 := a w0V * a0L0 + a e01V * a101L0 + a e01V * a w0V * a111L0
  let d20 := a w0V * a e12V * a0L2
  let n0 := a e01V * a w0V * bL0; let n2 := a w0V * a e12V * bL2
  have hd00 : d00 ≠ 0 := mul_ne_zero (mul_ne_zero he01 hw0) hL0_A110
  have hd20 : d20 ≠ 0 := mul_ne_zero (mul_ne_zero hw0 he12) hL2_A011
  let d0p : Polynomial K := Polynomial.C d00 + Polynomial.C d01 * Polynomial.X
  let d2p : Polynomial K := Polynomial.C d20 + Polynomial.C a1L2 * Polynomial.X
  let q_t : Polynomial K := Polynomial.X * d0p * d2p
  have hq_ne : q_t ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero hd00))
      (poly_C_add_C_mul_X_ne_zero hd20)
  let u2B := eval (upperProf P a 2) (B111 P); let u2A0 := eval (upperProf P a 2) (A011 P)
  let u2A1 := eval (upperProf P a 2) (A1 P)
  let ug00 := eval (upperProf P a r) (g00 P); let ug10 := eval (upperProf P a r) (g10 P)
  let ug01 := eval (upperProf P a r) (g01 P); let ug11 := eval (upperProf P a r) (g11 P)
  let uf00 := eval (upperProf P a r) (f00 P); let uf10 := eval (upperProf P a r) (f10 P)
  let uf01 := eval (upperProf P a r) (f01 P); let uf11 := eval (upperProf P a r) (f11 P)
  let uA1_00 := eval (upperProf P a r) (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A1 P)))
  let uA1_10 := eval (upperProf P a r) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A1 P)))
  let uA1_01 := eval (upperProf P a r) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A1 P)))
  let uA1_11 := eval (upperProf P a r) (pderiv w13SubB (pderiv (w3Sub 2) (A1 P)))
  let cA0_r : Polynomial K :=
    d2p * Polynomial.C ug00 + Polynomial.X * (d2p * Polynomial.C ug10 - Polynomial.C n2 * Polynomial.C ug01) -
      Polynomial.X ^ 2 * Polynomial.C n2 * Polynomial.C ug11
  let cB1_r : Polynomial K :=
    d2p * Polynomial.C uf00 + Polynomial.X * (d2p * Polynomial.C uf10 - Polynomial.C n2 * Polynomial.C uf01) -
      Polynomial.X ^ 2 * Polynomial.C n2 * Polynomial.C uf11
  let cA1_r : Polynomial K :=
    d2p * Polynomial.C uA1_00 + Polynomial.X * (d2p * Polynomial.C uA1_10 - Polynomial.C n2 * Polynomial.C uA1_01) -
      Polynomial.X ^ 2 * Polynomial.C n2 * Polynomial.C uA1_11
  let P_t : Polynomial K :=
    Polynomial.C (a e01V * z1 * u2B) * (d0p * Polynomial.C (a e01V * z1) * cA0_r - Polynomial.X * Polynomial.C n0 * cA1_r) -
    Polynomial.C (a e01V * z1) * cB1_r * (d0p * Polynomial.C (a e01V * z1 * u2A0) - Polynomial.X * Polynomial.C n0 * Polynomial.C u2A1)
  have hP_zero : P_t = 0 := poly_eq_zero_of_eval_zero_outside P_t q_t hq_ne fun t ht ↦ by
    simp only [q_t, d0p, d2p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd0 : d00 + d01 * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd2 : d20 + a1L2 * t ≠ 0 := right_ne_zero_of_mul ht
    have hAa_t : ∀ m : Fin 5, eval (update a e02V t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      by_cases hm0 : m = 0
      · subst hm0
        rw [comp_update_lowerInitSub_eq 0 e02V (w3Sub 1) he02_L0 a t, hz.A_eq, hz.A0_eq, hz.A1_eq]
        simp only [map_add, map_mul, eval_X, update_self,
          eval_update_of_notMem hz.A011_dead.2.1, eval_update_of_notMem hz.A110_dead.2.1,
          eval_update_of_notMem hz.A101_dead.2.1, eval_update_of_notMem hz.A111_dead.2.1,
          Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
          Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1)]
        have h0_y0 : (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V := congrArg a (by decide)
        have h0_w23 : (a ∘ lowerInitSub 0) w23SubB = a w0V := congrArg a (by decide)
        rw [h0_y0, h0_w23]; convert hd0 using 1; dsimp only [d00, d01, a0L0, a110L0, a101L0, a111L0]; ring
      · by_cases hm2 : m = 2
        · subst hm2
          rw [comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) he02_L2 a t, hz.A_eq, hz.A0_eq]
          simp only [map_add, map_mul, eval_X, update_self,
            eval_update_of_notMem hz.A011_dead.1,
            eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
            Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
            Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
          have h2_w23 : (a ∘ lowerInitSub 2) w23SubB = a w0V := congrArg a (by decide)
          have h2_y1 : (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V := congrArg a (by decide)
          rw [h2_w23, h2_y1]; convert hd2 using 1; dsimp only [d20, a0L2, a1L2]; ring
        · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm2 a t]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA134 m hm0 hm2
    have hZ0_t : lowerZ P id (update a e02V t) 0 = -(t * n0) / (d00 + d01 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 0 e02V (w3Sub 1) he02_L0 a t,
        hz.B_eq, hz.B1_eq, hz.A_eq, hz.A0_eq, hz.A1_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hz.B111_dead.2.1, eval_update_of_notMem hz.A011_dead.2.1,
        eval_update_of_notMem hz.A110_dead.2.1, eval_update_of_notMem hz.A101_dead.2.1,
        eval_update_of_notMem hz.A111_dead.2.1,
        Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1)]
      have h0_y0 : (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V := congrArg a (by decide)
      have h0_w23 : (a ∘ lowerInitSub 0) w23SubB = a w0V := congrArg a (by decide)
      rw [h0_y0, h0_w23]; dsimp only [n0, d00, d01, bL0, a0L0, a110L0, a101L0, a111L0]; ring_nf
    have hZ2_t : lowerZ P id (update a e02V t) 2 = -(t * n2) / (d20 + a1L2 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) he02_L2 a t,
        hz.B_eq, hz.B1_eq, hz.A_eq, hz.A0_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hz.B111_dead.1, eval_update_of_notMem hz.A011_dead.1,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
        Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
      have h2_w23 : (a ∘ lowerInitSub 2) w23SubB = a w0V := congrArg a (by decide)
      have h2_y1 : (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V := congrArg a (by decide)
      rw [h2_w23, h2_y1]; dsimp only [n2, d20, bL2, a0L2, a1L2]; ring_nf
    have hZ1_t : lowerZ P id (update a e02V t) 1 = z1 := by
      dsimp only [z1]; rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide)]
    have hcr := cross_upperProf hz.cand (update a e02V t) 2 r hAa_t
    set z0t := -(t * n0) / (d00 + d01 * t)
    set z2t := -(t * n2) / (d20 + a1L2 * t)
    have hU2_y0 : upperProf P (update a e02V t) 2 (w3Sub 0) = z0t := by
      rw [← hZ0_t]; simpa [show upSlot 2 0 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 2) (m := 0) (by decide)
    have hU2_y1 : upperProf P (update a e02V t) 2 (w3Sub 1) = z1 := by
      rw [← hZ1_t]; simpa [show upSlot 2 1 = w3Sub 1 by decide] using upperProf_upSlot P _ (r := 2) (m := 1) (by decide)
    have hU2_w23 : upperProf P (update a e02V t) 2 w23SubB = a e01V := by
      rw [upperProf_eq_of_lt_eq P _ 2 w23SubB e01V (by decide) (by decide)]
      exact Function.update_of_ne (by decide : e01V ≠ e02V) t a
    have hUr_y0 : upperProf P (update a e02V t) r (w3Sub 0) = z0t := by
      rw [← hZ0_t]
      have hup : upSlot r 0 = w3Sub 0 := by rcases hr with rfl | rfl <;> decide
      have hr0 : (0 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
      simpa [hup] using upperProf_upSlot P _ hr0
    have hUr_y1 : upperProf P (update a e02V t) r (w3Sub 1) = z1 := by
      rw [← hZ1_t]
      have hup : upSlot r 1 = w3Sub 1 := by rcases hr with rfl | rfl <;> decide
      have hr1 : (1 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
      simpa [hup] using upperProf_upSlot P _ hr1
    have hUr_y2 : upperProf P (update a e02V t) r (w3Sub 2) = z2t := by
      rw [← hZ2_t]
      have hup : upSlot r 2 = w3Sub 2 := by rcases hr with rfl | rfl <;> decide
      have hr2 : (2 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
      simpa [hup] using upperProf_upSlot P _ hr2
    have hUr_w23 : upperProf P (update a e02V t) r w23SubB = a e01V := by
      have hlt : Cube.weight (Fin.insertNth r true w23SubB.1) < 4 := by rcases hr with rfl | rfl <;> decide
      have heq : (⟨Fin.insertNth r true w23SubB.1, hlt⟩ : InitialVertex 4) = e01V := Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)
      rw [upperProf_of_lt P _ r w23SubB hlt, heq]
      exact Function.update_of_ne (by decide : e01V ≠ e02V) t a
    have hUr_w13 : upperProf P (update a e02V t) r w13SubB = t := by
      have hlt : Cube.weight (Fin.insertNth r true w13SubB.1) < 4 := by rcases hr with rfl | rfl <;> decide
      have heq : (⟨Fin.insertNth r true w13SubB.1, hlt⟩ : InitialVertex 4) = e02V := Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)
      rw [upperProf_of_lt P _ r w13SubB hlt, heq, update_self]
    have hBU2 : eval (upperProf P (update a e02V t) 2) (topBSub P) = z0t * (a e01V * z1 * u2B) := by
      rw [hz.B_eq, hz.B1_eq]; simp only [map_mul, eval_X, hU2_y0, hU2_y1, hU2_w23,
        hU2_ind (B111 P) hz.B111_dead.1 t]; ring
    have hAU2 : eval (upperProf P (update a e02V t) 2) (topASub P) = a e01V * z1 * u2A0 + z0t * u2A1 := by
      rw [hz.A_eq, hz.A0_eq]
      simp only [map_add, map_mul, eval_X, hU2_y0, hU2_y1, hU2_w23,
        hU2_ind (A011 P) hz.A011_dead.1 t,
        hU2_ind (A1 P) (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))) t]; ring
    have hA0r : eval (upperProf P (update a e02V t) r) (A011 P) =
        ug00 + t * ug10 + z2t * ug01 + t * z2t * ug11 := by
      conv_lhs => rw [decomp_w13_y2 (A011 P) hz.A011_deg]
      simp only [map_add, map_mul, eval_X, hUr_w13, hUr_y2,
        hUr_ind (g00 P) hAv.1.1 hAv.1.2.1 hAv.1.2.2 t,
        hUr_ind (g10 P) hAv.2.1.1 hAv.2.1.2.1 hAv.2.1.2.2 t,
        hUr_ind (g01 P) hAv.2.2.1.1 hAv.2.2.1.2.1 hAv.2.2.1.2.2 t,
        hUr_ind (g11 P) hAv.2.2.2.1 hAv.2.2.2.2.1 hAv.2.2.2.2.2 t]
      rfl
    have hB1r : eval (upperProf P (update a e02V t) r) (B111 P) =
        uf00 + t * uf10 + z2t * uf01 + t * z2t * uf11 := by
      conv_lhs => rw [decomp_w13_y2 (B111 P) hz.B111_deg]
      simp only [map_add, map_mul, eval_X, hUr_w13, hUr_y2,
        hUr_ind (f00 P) hBv.1.1 hBv.1.2.1 hBv.1.2.2 t,
        hUr_ind (f10 P) hBv.2.1.1 hBv.2.1.2.1 hBv.2.1.2.2 t,
        hUr_ind (f01 P) hBv.2.2.1.1 hBv.2.2.1.2.1 hBv.2.2.1.2.2 t,
        hUr_ind (f11 P) hBv.2.2.2.1 hBv.2.2.2.2.1 hBv.2.2.2.2.2 t]
      rfl
    have hA1r : eval (upperProf P (update a e02V t) r) (A1 P) =
        uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11 := by
      conv_lhs => rw [decomp_w13_y2 (A1 P) (deg_le_one_pd (degreeOf_topASub_le_one hMA) _)]
      simp only [map_add, map_mul, eval_X, hUr_w13, hUr_y2,
        hUr_ind _ hA1v.1.1 hA1v.1.2.1 hA1v.1.2.2 t,
        hUr_ind _ hA1v.2.1.1 hA1v.2.1.2.1 hA1v.2.1.2.2 t,
        hUr_ind _ hA1v.2.2.1.1 hA1v.2.2.1.2.1 hA1v.2.2.1.2.2 t,
        hUr_ind _ hA1v.2.2.2.1 hA1v.2.2.2.2.1 hA1v.2.2.2.2.2 t]
      rfl
    have hBUr : eval (upperProf P (update a e02V t) r) (topBSub P) =
        z0t * (a e01V * z1 * (uf00 + t * uf10 + z2t * uf01 + t * z2t * uf11)) := by
      rw [hz.B_eq, hz.B1_eq, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X,
        hUr_y0, hUr_w23, hUr_y1, hB1r]
    have hAUr : eval (upperProf P (update a e02V t) r) (topASub P) =
        a e01V * z1 * (ug00 + t * ug10 + z2t * ug01 + t * z2t * ug11) +
        z0t * (uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11) := by
      rw [hz.A_eq, hz.A0_eq, map_add, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X,
        hUr_y0, hUr_w23, hUr_y1, hA0r, hA1r]
    rw [hBU2, hAU2, hBUr, hAUr] at hcr
    have hinv0 : (d00 + d01 * t) * z0t = -(t * n0) := mul_div_cancel₀ _ hd0
    have hinv2 : (d20 + a1L2 * t) * z2t = -(t * n2) := mul_div_cancel₀ _ hd2
    have hclA0 : (d20 + a1L2 * t) * (ug00 + t * ug10 + z2t * ug01 + t * z2t * ug11) = cA0_r.eval t := by
      simp only [cA0_r, d2p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (ug01 + t * ug11) * hinv2
    have hclB1 : (d20 + a1L2 * t) * (uf00 + t * uf10 + z2t * uf01 + t * z2t * uf11) = cB1_r.eval t := by
      simp only [cB1_r, d2p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (uf01 + t * uf11) * hinv2
    have hclA1 : (d20 + a1L2 * t) * (uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11) = cA1_r.eval t := by
      simp only [cA1_r, d2p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (uA1_01 + t * uA1_11) * hinv2
    have hfac : -(t * n0) * P_t.eval t = 0 := by
      simp only [P_t, d0p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have hcr' : (d00 + d01 * t) ^ 2 * (d20 + a1L2 * t) *
          (z0t * (a e01V * z1 * u2B) *
            (a e01V * z1 * (ug00 + t * ug10 + z2t * ug01 + t * z2t * ug11) +
              z0t * (uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11)) -
           z0t * (a e01V * z1 * (uf00 + t * uf10 + z2t * uf01 + t * z2t * uf11)) *
            (a e01V * z1 * u2A0 + z0t * u2A1)) = 0 := by
        rw [sub_eq_zero.mpr hcr, mul_zero]
      linear_combination hcr' -
        ((d00 + d01 * t) * (d20 + a1L2 * t) * (a e01V * z1 * u2B) *
          (a e01V * z1 * (ug00 + t * ug10 + z2t * ug01 + t * z2t * ug11) +
            z0t * (uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11)) -
         (d00 + d01 * t) * (d20 + a1L2 * t) *
          (a e01V * z1 * (uf00 + t * uf10 + z2t * uf01 + t * z2t * uf11)) *
          (a e01V * z1 * u2A0 + z0t * u2A1)) * hinv0 +
        t * n0 * (a e01V * z1 * u2B) * (d00 + d01 * t) * (a e01V * z1) * hclA0 +
        t * n0 * (a e01V * z1 * u2B) * (d20 + a1L2 * t) *
          (uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11) * hinv0 -
        t * t * n0 ^ 2 * (a e01V * z1 * u2B) * hclA1 -
        t * n0 * (a e01V * z1) * (d00 + d01 * t) * (a e01V * z1 * u2A0 + z0t * u2A1) * hclB1 -
        t * n0 * (a e01V * z1) * cB1_r.eval t * u2A1 * hinv0
    have htn0 : -(t * n0) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ht0 (mul_ne_zero (mul_ne_zero he01 hw0) hL0_B))
    exact (mul_eq_zero.mp hfac).resolve_left htn0
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP_zero
  simp only [P_t, cA0_r, cB1_r, cA1_r, d0p, d2p, Polynomial.eval_zero, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_mul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] at h0
  have hne : a e01V ^ 2 * z1 ^ 2 * d00 * d20 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he01) (pow_ne_zero 2 hZ1)) hd00) hd20
  have hfac : a e01V ^ 2 * z1 ^ 2 * d00 * d20 * (u2B * ug00 - uf00 * u2A0) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

/-! ## 4. Case A: `g₀₀ = 0` and `f₀₀ = 0` (§4.2) -/

set_option maxHeartbeats 1600000 in
/-- **Section 4.2 (`Case A`):** In `AllZeroHyp P`, we must have `g₀₀ = 0`. -/
theorem g00_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    g00 P = 0 := by
  by_contra hg00_ne
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hg00_deg : ∀ v, (g00 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A011_deg _) _
  have hf00_deg : ∀ v, (f00 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.B111_deg _) _
  have hg00_dead : w3Sub 0 ∉ (g00 P).vars ∧ w3Sub 1 ∉ (g00 P).vars ∧ w3Sub 2 ∉ (g00 P).vars ∧
      w23SubB ∉ (g00 P).vars ∧ w13SubB ∉ (g00 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  have hf00_dead : w3Sub 0 ∉ (f00 P).vars ∧ w3Sub 1 ∉ (f00 P).vars ∧ w3Sub 2 ∉ (f00 P).vars ∧
      w23SubB ∉ (f00 P).vars ∧ w13SubB ∉ (f00 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  let Gbase : MvPolynomial (InitialVertex 4) K :=
    X e01V * X w0V * X e12V * rename (lowerInitSub 0) (B111 P) *
      rename (lowerInitSub 0) (A110 P) * rename (lowerInitSub 2) (A011 P) *
      lowerB4 (polyFn P) 1
  have hGbase : Gbase ≠ 0 := by
    have hB1L : lowerB4 (polyFn P) 1 ≠ 0 := by
      rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero 1 (topBSub_ne_zero_of_allDeg hz.cand)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (MvPolynomial.X_ne_zero e01V) (MvPolynomial.X_ne_zero w0V)) (MvPolynomial.X_ne_zero e12V))
      (rename_lowerInitSub_ne_zero 0 hz.B111_ne)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
      (rename_lowerInitSub_ne_zero 2 hz.A011_ne)) hB1L
  have hAZ3_open : ∀ a : InitialData 4 K, eval a Gbase ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = 3 ∨ r = 4 →
        eval (upperProf P a 2) (B111 P) * eval (upperProf P a r) (g00 P) =
          eval (upperProf P a r) (f00 P) * eval (upperProf P a 2) (A011 P) := fun a haG haA r hr ↦ by
    simp only [Gbase, map_mul, eval_X, eval_rename] at haG
    have he01 : a e01V ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
    have hw0 : a w0V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
    have he12 : a e12V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
    have hL0B : eval (a ∘ lowerInitSub 0) (B111 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
    have hL0A110 : eval (a ∘ lowerInitSub 0) (A110 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul haG))
    have hL2A011 : eval (a ∘ lowerInitSub 2) (A011 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have hB1 : eval a (lowerB4 (polyFn P) 1) ≠ 0 := right_ne_zero_of_mul haG
    have hZ1 : lowerZ P id a 1 ≠ 0 := by
      rw [lowerZ_id_eq hMA]; refine div_ne_zero (neg_ne_zero.mpr ?_) ?_
      · simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hB1
      · simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1
    exact hz.AZ3 r hr a he01 hw0 he12 hL0B hL0A110 hL2A011 (fun m _ _ ↦ haA m) hZ1
  -- Step 1: `W_{y₂}(B₁,₁₁, A₀,₁₁) = 0` via `e23 = L₃.y₂` on `r = 3`
  have hWy2 : pairWronskian (B111 P) (A011 P) (w3Sub 2) = 0 := by
    have hup : upSlot 2 3 = w3Sub 2 := by decide
    rw [← hup]
    refine pairWronskian_eq_zero_of_solo_solved_upper hz.cand 2 3 (by decide) e23V (w3Sub 2) (by decide)
      (hz.B111_deg _) (hz.A011_deg _)
      (fun u _ hw heq ↦ by
        have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
        simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e23V, edgeY5_val] at hb
        have hf : decide ((2 : Fin 5) ≠ 2 ∧ (2 : Fin 5) ≠ 3) = false := by simp
        rw [hf] at hb; exact Bool.noConfusion hb)
      (fun u _ hw heq ↦ by
        have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
        simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e23V, edgeY5_val] at hb
        have hf : decide ((2 : Fin 5) ≠ 2 ∧ (2 : Fin 5) ≠ 3) = false := by simp
        rw [hf] at hb; exact Bool.noConfusion hb)
      (fun m hm2 hm3 hmem ↦ by
        have h0 : m = 0 ∨ m = 1 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases h0 with rfl | rfl | rfl
        · exact absurd hmem (by simpa [show upSlot 2 0 = w3Sub 0 by decide] using hz.B111_dead.1)
        · exact absurd hmem (by simpa [show upSlot 2 1 = w3Sub 1 by decide] using hz.B111_dead.2.1)
        · decide)
      (fun m hm2 hm3 hmem ↦ by
        have h0 : m = 0 ∨ m = 1 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases h0 with rfl | rfl | rfl
        · exact absurd hmem (by simpa [show upSlot 2 0 = w3Sub 0 by decide] using hz.A011_dead.1)
        · exact absurd hmem (by simpa [show upSlot 2 1 = w3Sub 1 by decide] using hz.A011_dead.2.1)
        · decide)
      (Gbase * clearedUpperEval P 3 (g00 P)) (mul_ne_zero hGbase (clearedUpperEval_ne_zero hz.cand 3 hg00_deg hg00_ne))
      (fun a ↦ eval (upperProf P a 3) (g00 P)) (fun a ↦ eval (upperProf P a 3) (f00 P))
      (fun a haG haA ↦ by
        rw [map_mul] at haG
        have hcl := right_ne_zero_of_mul haG
        rw [eval_clearedUpperEval 3 hg00_deg a (fun k _ ↦ haA k)] at hcl
        exact right_ne_zero_of_mul hcl)
      (fun a t ↦ eval_upperProf_update_indep hMA 3 e23V (g00 P)
        (fun u _ hw heq ↦ by
          have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e23V, edgeY5_val] at hb
          have hf : decide ((3 : Fin 5) ≠ 2 ∧ (3 : Fin 5) ≠ 3) = false := by simp
          rw [hf] at hb; exact Bool.noConfusion hb)
        (fun m hm3 hmem ↦ by
          by_cases hm4 : m = 4
          · subst hm4; decide
          · exfalso
            have hup' : upSlot 3 m = w3Sub 0 ∨ upSlot 3 m = w3Sub 1 ∨ upSlot 3 m = w3Sub 2 := by
              fin_cases m <;> simp_all <;> decide
            rcases hup' with h0 | h1 | h2
            · exact hg00_dead.1 (h0 ▸ hmem)
            · exact hg00_dead.2.1 (h1 ▸ hmem)
            · exact hg00_dead.2.2.1 (h2 ▸ hmem)) a t)
      (fun a t ↦ eval_upperProf_update_indep hMA 3 e23V (f00 P)
        (fun u _ hw heq ↦ by
          have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e23V, edgeY5_val] at hb
          have hf : decide ((3 : Fin 5) ≠ 2 ∧ (3 : Fin 5) ≠ 3) = false := by simp
          rw [hf] at hb; exact Bool.noConfusion hb)
        (fun m hm3 hmem ↦ by
          by_cases hm4 : m = 4
          · subst hm4; decide
          · exfalso
            have hup' : upSlot 3 m = w3Sub 0 ∨ upSlot 3 m = w3Sub 1 ∨ upSlot 3 m = w3Sub 2 := by
              fin_cases m <;> simp_all <;> decide
            rcases hup' with h0 | h1 | h2
            · exact hf00_dead.1 (h0 ▸ hmem)
            · exact hf00_dead.2.1 (h1 ▸ hmem)
            · exact hf00_dead.2.2.1 (h2 ▸ hmem)) a t)
      (fun a haG haA ↦ by
        rw [map_mul] at haG
        have h0 := hAZ3_open a (left_ne_zero_of_mul haG) haA 3 (Or.inl rfl)
        linear_combination h0)
  -- Step 2: `W_{y₃}(B₁,₁₁, A₀,₁₁) = 0` via `e24 = L₄.y₂` on `r = 4`
  have hWy3 : pairWronskian (B111 P) (A011 P) (w3Sub 3) = 0 := by
    have hup : upSlot 2 4 = w3Sub 3 := by decide
    rw [← hup]
    refine pairWronskian_eq_zero_of_solo_solved_upper hz.cand 2 4 (by decide) e24V (w3Sub 2) (by decide)
      (hz.B111_deg _) (hz.A011_deg _)
      (fun u _ hw heq ↦ by
        have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
        simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e24V, edgeY5_val] at hb
        have hf : decide ((2 : Fin 5) ≠ 2 ∧ (2 : Fin 5) ≠ 4) = false := by simp
        rw [hf] at hb; exact Bool.noConfusion hb)
      (fun u _ hw heq ↦ by
        have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
        simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e24V, edgeY5_val] at hb
        have hf : decide ((2 : Fin 5) ≠ 2 ∧ (2 : Fin 5) ≠ 4) = false := by simp
        rw [hf] at hb; exact Bool.noConfusion hb)
      (fun m hm2 hm4 hmem ↦ by
        have h0 : m = 0 ∨ m = 1 ∨ m = 3 := by fin_cases m <;> simp_all
        rcases h0 with rfl | rfl | rfl
        · exact absurd hmem (by simpa [show upSlot 2 0 = w3Sub 0 by decide] using hz.B111_dead.1)
        · exact absurd hmem (by simpa [show upSlot 2 1 = w3Sub 1 by decide] using hz.B111_dead.2.1)
        · decide)
      (fun m hm2 hm4 hmem ↦ by
        have h0 : m = 0 ∨ m = 1 ∨ m = 3 := by fin_cases m <;> simp_all
        rcases h0 with rfl | rfl | rfl
        · exact absurd hmem (by simpa [show upSlot 2 0 = w3Sub 0 by decide] using hz.A011_dead.1)
        · exact absurd hmem (by simpa [show upSlot 2 1 = w3Sub 1 by decide] using hz.A011_dead.2.1)
        · decide)
      (Gbase * clearedUpperEval P 4 (g00 P)) (mul_ne_zero hGbase (clearedUpperEval_ne_zero hz.cand 4 hg00_deg hg00_ne))
      (fun a ↦ eval (upperProf P a 4) (g00 P)) (fun a ↦ eval (upperProf P a 4) (f00 P))
      (fun a haG haA ↦ by
        rw [map_mul] at haG
        have hcl := right_ne_zero_of_mul haG
        rw [eval_clearedUpperEval 4 hg00_deg a (fun k _ ↦ haA k)] at hcl
        exact right_ne_zero_of_mul hcl)
      (fun a t ↦ eval_upperProf_update_indep hMA 4 e24V (g00 P)
        (fun u _ hw heq ↦ by
          have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 4) heq
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e24V, edgeY5_val] at hb
          have hf : decide ((4 : Fin 5) ≠ 2 ∧ (4 : Fin 5) ≠ 4) = false := by simp
          rw [hf] at hb; exact Bool.noConfusion hb)
        (fun m hm4 hmem ↦ by
          by_cases hm3 : m = 3
          · subst hm3; decide
          · exfalso
            have hup' : upSlot 4 m = w3Sub 0 ∨ upSlot 4 m = w3Sub 1 ∨ upSlot 4 m = w3Sub 2 := by
              fin_cases m <;> simp_all <;> decide
            rcases hup' with h0 | h1 | h2
            · exact hg00_dead.1 (h0 ▸ hmem)
            · exact hg00_dead.2.1 (h1 ▸ hmem)
            · exact hg00_dead.2.2.1 (h2 ▸ hmem)) a t)
      (fun a t ↦ eval_upperProf_update_indep hMA 4 e24V (f00 P)
        (fun u _ hw heq ↦ by
          have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 4) heq
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e24V, edgeY5_val] at hb
          have hf : decide ((4 : Fin 5) ≠ 2 ∧ (4 : Fin 5) ≠ 4) = false := by simp
          rw [hf] at hb; exact Bool.noConfusion hb)
        (fun m hm4 hmem ↦ by
          by_cases hm3 : m = 3
          · subst hm3; decide
          · exfalso
            have hup' : upSlot 4 m = w3Sub 0 ∨ upSlot 4 m = w3Sub 1 ∨ upSlot 4 m = w3Sub 2 := by
              fin_cases m <;> simp_all <;> decide
            rcases hup' with h0 | h1 | h2
            · exact hf00_dead.1 (h0 ▸ hmem)
            · exact hf00_dead.2.1 (h1 ▸ hmem)
            · exact hf00_dead.2.2.1 (h2 ▸ hmem)) a t)
      (fun a haG haA ↦ by
        rw [map_mul] at haG
        have h0 := hAZ3_open a (left_ne_zero_of_mul haG) haA 4 (Or.inr rfl)
        linear_combination h0)
  -- Step 3: Strip `y₂` from `(B111, A011)` via `hWy2` → `B111'`, `A011'` free of `{y₀, y₁, y₂, w₂₃}`;
  -- then `e03 = U₂.w₁₃` kills `W_{w₁₃}(B111', A011') = 0` → `W_{w₁₃}(B111, A011) = 0`!
  obtain ⟨B', A', hB'd, hA'd, hA'ne, hB'sub, hA'sub, hdead', hrel'⟩ :=
    exists_reduced_ratio_of_dead_vars hz.B111_deg hz.A011_deg hz.A011_ne [w3Sub 2]
      (fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact hWy2)
  have hB'y2 : w3Sub 2 ∉ B'.vars := (hdead' (w3Sub 2) (by simp)).1
  have hA'y2 : w3Sub 2 ∉ A'.vars := (hdead' (w3Sub 2) (by simp)).2
  have hWw13' : pairWronskian B' A' w13SubB = 0 := by
    refine pairWronskian_eq_zero_of_solo_direct_upper hz.cand 2 e03V w13SubB (by decide) (by decide)
      (hB'd _) (hA'd _)
      (fun m hm2 hmem ↦ by
        by_cases hm4 : m = 4
        · subst hm4; decide
        · exfalso
          have hup' : upSlot 2 m = w3Sub 0 ∨ upSlot 2 m = w3Sub 1 ∨ upSlot 2 m = w3Sub 2 := by
            fin_cases m <;> simp_all <;> decide
          rcases hup' with h0 | h1 | h2
          · exact hz.B111_dead.1 (hB'sub (h0 ▸ hmem))
          · exact hz.B111_dead.2.1 (hB'sub (h1 ▸ hmem))
          · exact hB'y2 (h2 ▸ hmem))
      (fun m hm2 hmem ↦ by
        by_cases hm4 : m = 4
        · subst hm4; decide
        · exfalso
          have hup' : upSlot 2 m = w3Sub 0 ∨ upSlot 2 m = w3Sub 1 ∨ upSlot 2 m = w3Sub 2 := by
            fin_cases m <;> simp_all <;> decide
          rcases hup' with h0 | h1 | h2
          · exact hz.A011_dead.1 (hA'sub (h0 ▸ hmem))
          · exact hz.A011_dead.2.1 (hA'sub (h1 ▸ hmem))
          · exact hA'y2 (h2 ▸ hmem))
      (Gbase * clearedUpperEval P 2 (A011 P) * clearedUpperEval P 3 (g00 P))
      (mul_ne_zero (mul_ne_zero hGbase (clearedUpperEval_ne_zero hz.cand 2 hz.A011_deg hz.A011_ne))
        (clearedUpperEval_ne_zero hz.cand 3 hg00_deg hg00_ne))
      (fun a ↦ eval (upperProf P a 3) (g00 P)) (fun a ↦ eval (upperProf P a 3) (f00 P))
      (fun a haG haA ↦ by
        rw [map_mul] at haG
        have hcl := right_ne_zero_of_mul haG
        rw [eval_clearedUpperEval 3 hg00_deg a (fun k _ ↦ haA k)] at hcl
        exact right_ne_zero_of_mul hcl)
      (fun a t ↦ eval_upperProf_update_indep hMA 3 e03V (g00 P)
        (fun u _ hw heq ↦ by
          have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e03V, edgeY5_val] at hb
          have hf : decide ((3 : Fin 5) ≠ 0 ∧ (3 : Fin 5) ≠ 3) = false := by simp
          rw [hf] at hb; exact Bool.noConfusion hb)
        (fun m hm3 hmem ↦ by
          by_cases hm4 : m = 4
          · subst hm4; decide
          · exfalso
            have hup' : upSlot 3 m = w3Sub 0 ∨ upSlot 3 m = w3Sub 1 ∨ upSlot 3 m = w3Sub 2 := by
              fin_cases m <;> simp_all <;> decide
            rcases hup' with h0 | h1 | h2
            · exact hg00_dead.1 (h0 ▸ hmem)
            · exact hg00_dead.2.1 (h1 ▸ hmem)
            · exact hg00_dead.2.2.1 (h2 ▸ hmem)) a t)
      (fun a t ↦ eval_upperProf_update_indep hMA 3 e03V (f00 P)
        (fun u _ hw heq ↦ by
          have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e03V, edgeY5_val] at hb
          have hf : decide ((3 : Fin 5) ≠ 0 ∧ (3 : Fin 5) ≠ 3) = false := by simp
          rw [hf] at hb; exact Bool.noConfusion hb)
        (fun m hm3 hmem ↦ by
          by_cases hm4 : m = 4
          · subst hm4; decide
          · exfalso
            have hup' : upSlot 3 m = w3Sub 0 ∨ upSlot 3 m = w3Sub 1 ∨ upSlot 3 m = w3Sub 2 := by
              fin_cases m <;> simp_all <;> decide
            rcases hup' with h0 | h1 | h2
            · exact hf00_dead.1 (h0 ▸ hmem)
            · exact hf00_dead.2.1 (h1 ▸ hmem)
            · exact hf00_dead.2.2.1 (h2 ▸ hmem)) a t)
      (fun a haG haA ↦ by
        rw [map_mul, map_mul] at haG
        have h0 := hAZ3_open a (left_ne_zero_of_mul (left_ne_zero_of_mul haG)) haA 3 (Or.inl rfl)
        have hclA := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
        rw [eval_clearedUpperEval 2 hz.A011_deg a (fun k _ ↦ haA k)] at hclA
        have hA2ne := right_ne_zero_of_mul hclA
        have hrel_ev := congrArg (MvPolynomial.eval (upperProf P a 2)) hrel'
        simp only [map_mul] at hrel_ev
        have hfac : eval (upperProf P a 2) (A011 P) *
            (eval (upperProf P a 2) B' * eval (upperProf P a 3) (g00 P) -
             eval (upperProf P a 2) A' * eval (upperProf P a 3) (f00 P)) = 0 := by
          linear_combination eval (upperProf P a 2) A' * h0 - eval (upperProf P a 3) (g00 P) * hrel_ev
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hA2ne))
  have hWw13 : pairWronskian (B111 P) (A011 P) w13SubB = 0 :=
    pairWronskian_zero_of_cross_eq hA'ne hrel' hWw13'
  -- Step 4: `B111 * g00 = f00 * A011` (evaluating `hWy2` and `hWw13` at `w13 = y2 = 0`!)
  have hB111_g00 : B111 P * g00 P = f00 P * A011 P := by
    have h1 : B111 P * evalZeroVar (w3Sub 2) (A011 P) = evalZeroVar (w3Sub 2) (B111 P) * A011 P := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun x _ ↦ ?_)
      simp only [map_sub, map_mul, eval_evalZeroVar]
      linear_combination -(cross_update_of_pairWronskian_zero (hz.B111_deg _) (hz.A011_deg _) hWy2 x 0)
    have h2 : evalZeroVar (w3Sub 2) (B111 P) * g00 P = f00 P * evalZeroVar (w3Sub 2) (A011 P) := by
      have hWw13_ez : pairWronskian (evalZeroVar (w3Sub 2) (B111 P)) (evalZeroVar (w3Sub 2) (A011 P)) w13SubB = 0 := by
        have h0 := congrArg (evalZeroVar (w3Sub 2)) hWw13
        rw [pairWronskian, map_zero, map_sub, map_mul, map_mul,
          evalZeroVar_pderiv (by decide : w3Sub 2 ≠ w13SubB) (hz.B111_deg _),
          evalZeroVar_pderiv (by decide : w3Sub 2 ≠ w13SubB) (hz.A011_deg _)] at h0
        exact h0
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun x _ ↦ ?_)
      simp only [map_sub, map_mul, eval_evalZeroVar]
      have hcr := cross_update_of_pairWronskian_zero
        (deg_le_one_ez hz.B111_deg _ _) (deg_le_one_ez hz.A011_deg _ _) hWw13_ez x 0
      simp only [eval_evalZeroVar] at hcr
      linear_combination -hcr
    have hezA_ne : evalZeroVar (w3Sub 2) (A011 P) ≠ 0 := fun h0 ↦ hg00_ne (by rw [g00, h0, map_zero])
    have hfac : evalZeroVar (w3Sub 2) (A011 P) * (B111 P * g00 P - f00 P * A011 P) = 0 := by
      linear_combination g00 P * h1 + A011 P * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hezA_ne)
  -- Step 5: `f00(U₂) g00(U_r) = f00(U_r) g00(U₂)` for `r = 3, 4` with all 4 `y`-Wronskians zero!
  have hWy_fg : ∀ j : Fin 4, pairWronskian (f00 P) (g00 P) (w3Sub j) = 0 := fun j ↦ by
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact pairWronskian_eq_zero_of_notMem hf00_dead.1 hg00_dead.1
    · exact pairWronskian_eq_zero_of_notMem hf00_dead.2.1 hg00_dead.2.1
    · exact pairWronskian_eq_zero_of_notMem hf00_dead.2.2.1 hg00_dead.2.2.1
    · exact pairWronskian_zero_of_cross_eq hz.A011_ne (by linear_combination -hB111_g00) hWy3
  obtain ⟨c, hc⟩ := ratio_const_of_direct_upper2_eq_34 hz.cand hf00_deg hg00_deg hg00_ne
    hf00_dead.2.2.2.1 hg00_dead.2.2.2.1 hWy_fg
    (Gbase * clearedUpperEval P 2 (A011 P))
    (mul_ne_zero hGbase (clearedUpperEval_ne_zero hz.cand 2 hz.A011_deg hz.A011_ne))
    (fun a haG haA r hr ↦ by
      rw [map_mul] at haG
      have h0 := hAZ3_open a (left_ne_zero_of_mul haG) haA r hr
      have hcl := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval 2 hz.A011_deg a (fun k _ ↦ haA k)] at hcl
      have hA2ne := right_ne_zero_of_mul hcl
      have hrel := congrArg (MvPolynomial.eval (upperProf P a 2)) hB111_g00
      simp only [map_mul] at hrel
      have hfac : eval (upperProf P a 2) (A011 P) *
          (eval (upperProf P a 2) (f00 P) * eval (upperProf P a r) (g00 P) -
           eval (upperProf P a r) (f00 P) * eval (upperProf P a 2) (g00 P)) = 0 := by
        linear_combination eval (upperProf P a 2) (g00 P) * h0 - eval (upperProf P a r) (g00 P) * hrel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hA2ne))
  have hB111_eq : B111 P = C c * A011 P := by
    have hfac : g00 P * (B111 P - C c * A011 P) = 0 := by linear_combination hB111_g00 + A011 P * hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hg00_ne)
  exact hz.not_B111_prop_A011 hB111_eq

/-- Immediate corollary of `g00_eq_zero` and `(AZ3)`: `f₀₀ = 0`. -/
theorem f00_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    f00 P = 0 := by
  have hMA := hz.cand.multiAffine
  have hB1L : lowerB4 (polyFn P) 1 ≠ 0 := by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero 1 (topBSub_ne_zero_of_allDeg hz.cand)
  let Gbase : MvPolynomial (InitialVertex 4) K :=
    X e01V * X w0V * X e12V * rename (lowerInitSub 0) (B111 P) *
      rename (lowerInitSub 0) (A110 P) * rename (lowerInitSub 2) (A011 P) *
      lowerB4 (polyFn P) 1 * clearedUpperEval P 2 (A011 P)
  have hGbase : Gbase ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (MvPolynomial.X_ne_zero e01V) (MvPolynomial.X_ne_zero w0V)) (MvPolynomial.X_ne_zero e12V))
      (rename_lowerInitSub_ne_zero 0 hz.B111_ne)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
      (rename_lowerInitSub_ne_zero 2 hz.A011_ne)) hB1L)
      (clearedUpperEval_ne_zero hz.cand 2 hz.A011_deg hz.A011_ne)
  refine eq_zero_of_eval_upperProf_zero hz.cand 3 (f00 P) Gbase hGbase fun a haG haA ↦ ?_
  simp only [Gbase, map_mul, eval_X, eval_rename] at haG
  have hcl := right_ne_zero_of_mul haG
  rw [eval_clearedUpperEval 2 hz.A011_deg a (fun k _ ↦ haA k)] at hcl
  have hA2ne := right_ne_zero_of_mul hcl
  have haG' := left_ne_zero_of_mul haG
  have hZ1 : lowerZ P id a 1 ≠ 0 := by
    rw [lowerZ_id_eq hMA]; refine div_ne_zero (neg_ne_zero.mpr ?_) ?_
    · simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using right_ne_zero_of_mul haG'
    · simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1
  have h0 := hz.AZ3 3 (Or.inl rfl) a
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul haG'))))))
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul haG'))))))
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul haG')))))
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG'))))
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG')))
    (right_ne_zero_of_mul (left_ne_zero_of_mul haG'))
    (fun m _ _ ↦ haA m) hZ1
  rw [hz.g00_eq_zero, map_zero, mul_zero] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_right hA2ne

/-! ## 5. Lemma 4.1 (`a₁₀₁,₀ = a₁₁₀,₀ = 0` & `(hEq_r)`) and Lemma 4.2 (`y₂ ∣ A → f₁₀ = 0`) -/

set_option maxHeartbeats 2000000 in
/-- **Lemma 4.1 Step A (`e02^2` raw identity):**
With `g₀₀ = f₀₀ = 0`, the `O(e₀₂²)` coefficient of `B(U₂) A(U_r) - B(U_r) A(U₂) = 0` (`r ∈ {3, 4}`)
gives the exact cleared relation combining `(a₁₁₀,₀, a₁₀₁,₀)` and `(hEq_r)`. -/
private theorem caseB_e02_sq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (r : Fin 5) (hr : r = 3 ∨ r = 4) (a : InitialData 4 K)
    (he01 : a e01V ≠ 0) (hw0 : a w0V ≠ 0) (he12 : a e12V ≠ 0)
    (hL0_B : eval (a ∘ lowerInitSub 0) (B111 P) ≠ 0)
    (hL0_A110 : eval (a ∘ lowerInitSub 0) (A110 P) ≠ 0)
    (hL2_A011 : eval (a ∘ lowerInitSub 2) (A011 P) ≠ 0)
    (haA134 : ∀ m : Fin 5, m ≠ 0 → m ≠ 2 → eval a (lowerA4 (polyFn P) m) ≠ 0)
    (hZ1 : lowerZ P id a 1 ≠ 0) :
    let z1 := lowerZ P id a 1
    eval (upperProf P a 2) (B111 P) *
      (a e01V * z1 * eval (a ∘ lowerInitSub 0) (A110 P) *
        (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a r) (g10 P) -
          eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a r) (g01 P)) -
       eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 0) (B111 P) *
        (a e01V * eval (upperProf P a r) (a110_0 P) + z1 * eval (upperProf P a r) (a101_0 P) +
          a e01V * z1 * eval (upperProf P a r) (a111_0 P))) =
    a e01V * z1 * eval (upperProf P a 2) (A011 P) * eval (a ∘ lowerInitSub 0) (A110 P) *
      (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a r) (f10 P) -
        eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a r) (f01 P)) := by
  have hMA := hz.cand.multiAffine
  have hg00 : g00 P = 0 := hz.g00_eq_zero
  have hf00 : f00 P = 0 := hz.f00_eq_zero
  have he02_L0 : e02V = lowerInitSub 0 (w3Sub 1) := by decide
  have he02_L2 : e02V = lowerInitSub 2 (w3Sub 0) := by decide
  have hU2_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e02V t) 2) Q = eval (upperProf P a 2) Q := by
    refine eval_upperProf_update_indep hMA 2 e02V Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
      simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e02V, edgeY5_val] at hb
      have hf : decide ((2 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 2) = false := by simp
      rw [hf] at hb; exact Bool.noConfusion hb
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by rw [← show upSlot 2 0 = w3Sub 0 by decide, ← h']; exact hmem)
      simp [e02V, edgeY5_val, hm, hm0]
  have hUr_ind (Q : MvPolynomial NonTop4 K)
      (hQy0 : w3Sub 0 ∉ Q.vars) (hQy2 : w3Sub 2 ∉ Q.vars) (hQw13 : w13SubB ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e02V t) r) Q = eval (upperProf P a r) Q := by
    refine eval_upperProf_update_indep hMA r e02V Q (fun u hu hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hu_w13 : u = w13SubB := by
        have hw13_eq : (⟨Fin.insertNth r true w13SubB.1, by rcases hr with rfl | rfl <;> decide⟩ :
            InitialVertex 4) = e02V := Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)
        exact Subtype.ext (insertNth_bool_injective r true (congrArg Subtype.val (heq.trans hw13_eq.symm)))
      exact hQw13 (hu_w13 ▸ hu)
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by
        have hup : upSlot r 0 = w3Sub 0 := by rcases hr with rfl | rfl <;> decide
        rw [← hup, ← h']; exact hmem)
      have hm2 : m ≠ 2 := fun h' ↦ hQy2 (by
        have hup : upSlot r 2 = w3Sub 2 := by rcases hr with rfl | rfl <;> decide
        rw [← hup, ← h']; exact hmem)
      simp [e02V, edgeY5_val, hm0, hm2]
  have h_w13_y2_dead (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQy0 : w3Sub 0 ∉ Q.vars) :
      (w3Sub 0 ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars ∧
        w13SubB ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars) ∧
      (w3Sub 0 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w13SubB ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars) ∧
      (w3Sub 0 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w13SubB ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars) ∧
      (w3Sub 0 ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w3Sub 2 ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w13SubB ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars) :=
    ⟨⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hQy0),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
      notMem_vars_evalZeroVar _ _⟩,
     ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0),
      notMem_vars_evalZeroVar _ _,
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd w13SubB))⟩,
     ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))),
      notMem_vars_evalZeroVar _ _⟩,
     ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0),
      notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hQd w13SubB))⟩⟩
  have hAv := h_w13_y2_dead (A011 P) hz.A011_deg hz.A011_dead.1
  have hBv := h_w13_y2_dead (B111 P) hz.B111_deg hz.B111_dead.1
  have hA1v := h_w13_y2_dead (A1 P) (deg_le_one_pd (degreeOf_topASub_le_one hMA) _)
    (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))
  let z1 := lowerZ P id a 1
  let bL0 := eval (a ∘ lowerInitSub 0) (B111 P); let a0L0 := eval (a ∘ lowerInitSub 0) (A011 P)
  let a110L0 := eval (a ∘ lowerInitSub 0) (A110 P); let a101L0 := eval (a ∘ lowerInitSub 0) (A101 P)
  let a111L0 := eval (a ∘ lowerInitSub 0) (A111 P)
  let bL2 := eval (a ∘ lowerInitSub 2) (B111 P); let a0L2 := eval (a ∘ lowerInitSub 2) (A011 P)
  let a1L2 := eval (a ∘ lowerInitSub 2) (A1 P)
  let d00 := a e01V * a w0V * a110L0
  let d01 := a w0V * a0L0 + a e01V * a101L0 + a e01V * a w0V * a111L0
  let d20 := a w0V * a e12V * a0L2
  let n0 := a e01V * a w0V * bL0; let n2 := a w0V * a e12V * bL2
  have hd00 : d00 ≠ 0 := mul_ne_zero (mul_ne_zero he01 hw0) hL0_A110
  have hd20 : d20 ≠ 0 := mul_ne_zero (mul_ne_zero hw0 he12) hL2_A011
  let d0p : Polynomial K := Polynomial.C d00 + Polynomial.C d01 * Polynomial.X
  let d2p : Polynomial K := Polynomial.C d20 + Polynomial.C a1L2 * Polynomial.X
  let q_t : Polynomial K := Polynomial.X * d0p * d2p
  have hq_ne : q_t ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero hd00))
      (poly_C_add_C_mul_X_ne_zero hd20)
  let u2B := eval (upperProf P a 2) (B111 P); let u2A0 := eval (upperProf P a 2) (A011 P)
  let u2A1 := eval (upperProf P a 2) (A1 P)
  let ug10 := eval (upperProf P a r) (g10 P); let ug01 := eval (upperProf P a r) (g01 P)
  let ug11 := eval (upperProf P a r) (g11 P)
  let uf10 := eval (upperProf P a r) (f10 P); let uf01 := eval (upperProf P a r) (f01 P)
  let uf11 := eval (upperProf P a r) (f11 P)
  let uA1_00 := eval (upperProf P a r) (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A1 P)))
  let uA1_10 := eval (upperProf P a r) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A1 P)))
  let uA1_01 := eval (upperProf P a r) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A1 P)))
  let uA1_11 := eval (upperProf P a r) (pderiv w13SubB (pderiv (w3Sub 2) (A1 P)))
  -- Because `g00 = f00 = 0`, `cA0_r` and `cB1_r` both factor out `Polynomial.X`!
  let cA0_1 : Polynomial K := d2p * Polynomial.C ug10 - Polynomial.C n2 * Polynomial.C ug01 -
      Polynomial.X * Polynomial.C n2 * Polynomial.C ug11
  let cB1_1 : Polynomial K := d2p * Polynomial.C uf10 - Polynomial.C n2 * Polynomial.C uf01 -
      Polynomial.X * Polynomial.C n2 * Polynomial.C uf11
  let cA1_r : Polynomial K := d2p * Polynomial.C uA1_00 +
      Polynomial.X * (d2p * Polynomial.C uA1_10 - Polynomial.C n2 * Polynomial.C uA1_01) -
      Polynomial.X ^ 2 * Polynomial.C n2 * Polynomial.C uA1_11
  let P_t : Polynomial K :=
    Polynomial.C (a e01V * z1 * u2B) * (d0p * Polynomial.C (a e01V * z1) * cA0_1 - Polynomial.C n0 * cA1_r) -
    Polynomial.C (a e01V * z1) * cB1_1 * (d0p * Polynomial.C (a e01V * z1 * u2A0) - Polynomial.X * Polynomial.C n0 * Polynomial.C u2A1)
  have hP_zero : P_t = 0 := poly_eq_zero_of_eval_zero_outside P_t q_t hq_ne fun t ht ↦ by
    simp only [q_t, d0p, d2p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd0 : d00 + d01 * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd2 : d20 + a1L2 * t ≠ 0 := right_ne_zero_of_mul ht
    have hAa_t : ∀ m : Fin 5, eval (update a e02V t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      by_cases hm0 : m = 0
      · subst hm0
        rw [comp_update_lowerInitSub_eq 0 e02V (w3Sub 1) he02_L0 a t, hz.A_eq, hz.A0_eq, hz.A1_eq]
        simp only [map_add, map_mul, eval_X, update_self,
          eval_update_of_notMem hz.A011_dead.2.1, eval_update_of_notMem hz.A110_dead.2.1,
          eval_update_of_notMem hz.A101_dead.2.1, eval_update_of_notMem hz.A111_dead.2.1,
          Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
          Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1)]
        have h0_y0 : (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V := congrArg a (by decide)
        have h0_w23 : (a ∘ lowerInitSub 0) w23SubB = a w0V := congrArg a (by decide)
        rw [h0_y0, h0_w23]; convert hd0 using 1; dsimp only [d00, d01, a0L0, a110L0, a101L0, a111L0]; ring
      · by_cases hm2 : m = 2
        · subst hm2
          rw [comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) he02_L2 a t, hz.A_eq, hz.A0_eq]
          simp only [map_add, map_mul, eval_X, update_self,
            eval_update_of_notMem hz.A011_dead.1,
            eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
            Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
            Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
          have h2_w23 : (a ∘ lowerInitSub 2) w23SubB = a w0V := congrArg a (by decide)
          have h2_y1 : (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V := congrArg a (by decide)
          rw [h2_w23, h2_y1]; convert hd2 using 1; dsimp only [d20, a0L2, a1L2]; ring
        · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm2 a t]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA134 m hm0 hm2
    have hZ0_t : lowerZ P id (update a e02V t) 0 = -(t * n0) / (d00 + d01 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 0 e02V (w3Sub 1) he02_L0 a t,
        hz.B_eq, hz.B1_eq, hz.A_eq, hz.A0_eq, hz.A1_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hz.B111_dead.2.1, eval_update_of_notMem hz.A011_dead.2.1,
        eval_update_of_notMem hz.A110_dead.2.1, eval_update_of_notMem hz.A101_dead.2.1,
        eval_update_of_notMem hz.A111_dead.2.1,
        Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1)]
      have h0_y0 : (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V := congrArg a (by decide)
      have h0_w23 : (a ∘ lowerInitSub 0) w23SubB = a w0V := congrArg a (by decide)
      rw [h0_y0, h0_w23]; dsimp only [n0, d00, d01, bL0, a0L0, a110L0, a101L0, a111L0]; ring_nf
    have hZ2_t : lowerZ P id (update a e02V t) 2 = -(t * n2) / (d20 + a1L2 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) he02_L2 a t,
        hz.B_eq, hz.B1_eq, hz.A_eq, hz.A0_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hz.B111_dead.1, eval_update_of_notMem hz.A011_dead.1,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
        Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
      have h2_w23 : (a ∘ lowerInitSub 2) w23SubB = a w0V := congrArg a (by decide)
      have h2_y1 : (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V := congrArg a (by decide)
      rw [h2_w23, h2_y1]; dsimp only [n2, d20, bL2, a0L2, a1L2]; ring_nf
    have hZ1_t : lowerZ P id (update a e02V t) 1 = z1 := by
      dsimp only [z1]; rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide)]
    have hcr := cross_upperProf hz.cand (update a e02V t) 2 r hAa_t
    set z0t := -(t * n0) / (d00 + d01 * t)
    set z2t := -(t * n2) / (d20 + a1L2 * t)
    have hU2_y0 : upperProf P (update a e02V t) 2 (w3Sub 0) = z0t := by
      rw [← hZ0_t]; simpa [show upSlot 2 0 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 2) (m := 0) (by decide)
    have hU2_y1 : upperProf P (update a e02V t) 2 (w3Sub 1) = z1 := by
      rw [← hZ1_t]; simpa [show upSlot 2 1 = w3Sub 1 by decide] using upperProf_upSlot P _ (r := 2) (m := 1) (by decide)
    have hU2_w23 : upperProf P (update a e02V t) 2 w23SubB = a e01V := by
      rw [upperProf_eq_of_lt_eq P _ 2 w23SubB e01V (by decide) (by decide)]
      exact Function.update_of_ne (by decide : e01V ≠ e02V) t a
    have hUr_y0 : upperProf P (update a e02V t) r (w3Sub 0) = z0t := by
      rw [← hZ0_t]
      have hup : upSlot r 0 = w3Sub 0 := by rcases hr with rfl | rfl <;> decide
      have hr0 : (0 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
      simpa [hup] using upperProf_upSlot P _ hr0
    have hUr_y1 : upperProf P (update a e02V t) r (w3Sub 1) = z1 := by
      rw [← hZ1_t]
      have hup : upSlot r 1 = w3Sub 1 := by rcases hr with rfl | rfl <;> decide
      have hr1 : (1 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
      simpa [hup] using upperProf_upSlot P _ hr1
    have hUr_y2 : upperProf P (update a e02V t) r (w3Sub 2) = z2t := by
      rw [← hZ2_t]
      have hup : upSlot r 2 = w3Sub 2 := by rcases hr with rfl | rfl <;> decide
      have hr2 : (2 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
      simpa [hup] using upperProf_upSlot P _ hr2
    have hUr_w23 : upperProf P (update a e02V t) r w23SubB = a e01V := by
      have hlt : Cube.weight (Fin.insertNth r true w23SubB.1) < 4 := by rcases hr with rfl | rfl <;> decide
      have heq : (⟨Fin.insertNth r true w23SubB.1, hlt⟩ : InitialVertex 4) = e01V := Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)
      rw [upperProf_of_lt P _ r w23SubB hlt, heq]
      exact Function.update_of_ne (by decide : e01V ≠ e02V) t a
    have hUr_w13 : upperProf P (update a e02V t) r w13SubB = t := by
      have hlt : Cube.weight (Fin.insertNth r true w13SubB.1) < 4 := by rcases hr with rfl | rfl <;> decide
      have heq : (⟨Fin.insertNth r true w13SubB.1, hlt⟩ : InitialVertex 4) = e02V := Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)
      rw [upperProf_of_lt P _ r w13SubB hlt, heq, update_self]
    have hBU2 : eval (upperProf P (update a e02V t) 2) (topBSub P) = z0t * (a e01V * z1 * u2B) := by
      rw [hz.B_eq, hz.B1_eq]; simp only [map_mul, eval_X, hU2_y0, hU2_y1, hU2_w23,
        hU2_ind (B111 P) hz.B111_dead.1 t]; ring
    have hAU2 : eval (upperProf P (update a e02V t) 2) (topASub P) = a e01V * z1 * u2A0 + z0t * u2A1 := by
      rw [hz.A_eq, hz.A0_eq]
      simp only [map_add, map_mul, eval_X, hU2_y0, hU2_y1, hU2_w23,
        hU2_ind (A011 P) hz.A011_dead.1 t,
        hU2_ind (A1 P) (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))) t]; ring
    have hA0r : eval (upperProf P (update a e02V t) r) (A011 P) = t * ug10 + z2t * ug01 + t * z2t * ug11 := by
      conv_lhs => rw [decomp_w13_y2 (A011 P) hz.A011_deg, show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hg00, zero_add]
      simp only [map_add, map_mul, eval_X, hUr_w13, hUr_y2,
        hUr_ind (g10 P) hAv.2.1.1 hAv.2.1.2.1 hAv.2.1.2.2 t,
        hUr_ind (g01 P) hAv.2.2.1.1 hAv.2.2.1.2.1 hAv.2.2.1.2.2 t,
        hUr_ind (g11 P) hAv.2.2.2.1 hAv.2.2.2.2.1 hAv.2.2.2.2.2 t]
      rfl
    have hB1r : eval (upperProf P (update a e02V t) r) (B111 P) = t * uf10 + z2t * uf01 + t * z2t * uf11 := by
      conv_lhs => rw [decomp_w13_y2 (B111 P) hz.B111_deg, show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hf00, zero_add]
      simp only [map_add, map_mul, eval_X, hUr_w13, hUr_y2,
        hUr_ind (f10 P) hBv.2.1.1 hBv.2.1.2.1 hBv.2.1.2.2 t,
        hUr_ind (f01 P) hBv.2.2.1.1 hBv.2.2.1.2.1 hBv.2.2.1.2.2 t,
        hUr_ind (f11 P) hBv.2.2.2.1 hBv.2.2.2.2.1 hBv.2.2.2.2.2 t]
      rfl
    have hA1r : eval (upperProf P (update a e02V t) r) (A1 P) =
        uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11 := by
      conv_lhs => rw [decomp_w13_y2 (A1 P) (deg_le_one_pd (degreeOf_topASub_le_one hMA) _)]
      simp only [map_add, map_mul, eval_X, hUr_w13, hUr_y2,
        hUr_ind _ hA1v.1.1 hA1v.1.2.1 hA1v.1.2.2 t,
        hUr_ind _ hA1v.2.1.1 hA1v.2.1.2.1 hA1v.2.1.2.2 t,
        hUr_ind _ hA1v.2.2.1.1 hA1v.2.2.1.2.1 hA1v.2.2.1.2.2 t,
        hUr_ind _ hA1v.2.2.2.1 hA1v.2.2.2.2.1 hA1v.2.2.2.2.2 t]
      rfl
    have hBUr : eval (upperProf P (update a e02V t) r) (topBSub P) =
        z0t * (a e01V * z1 * (t * uf10 + z2t * uf01 + t * z2t * uf11)) := by
      rw [hz.B_eq, hz.B1_eq, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X,
        hUr_y0, hUr_w23, hUr_y1, hB1r]
    have hAUr : eval (upperProf P (update a e02V t) r) (topASub P) =
        a e01V * z1 * (t * ug10 + z2t * ug01 + t * z2t * ug11) +
        z0t * (uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11) := by
      rw [hz.A_eq, hz.A0_eq, map_add, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X,
        hUr_y0, hUr_w23, hUr_y1, hA0r, hA1r]
    rw [hBU2, hAU2, hBUr, hAUr] at hcr
    have hinv0 : (d00 + d01 * t) * z0t = -(t * n0) := mul_div_cancel₀ _ hd0
    have hinv2 : (d20 + a1L2 * t) * z2t = -(t * n2) := mul_div_cancel₀ _ hd2
    have hclA0 : (d20 + a1L2 * t) * (t * ug10 + z2t * ug01 + t * z2t * ug11) = t * cA0_1.eval t := by
      simp only [cA0_1, d2p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (ug01 + t * ug11) * hinv2
    have hclB1 : (d20 + a1L2 * t) * (t * uf10 + z2t * uf01 + t * z2t * uf11) = t * cB1_1.eval t := by
      simp only [cB1_1, d2p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (uf01 + t * uf11) * hinv2
    have hclA1 : (d20 + a1L2 * t) * (uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11) = cA1_r.eval t := by
      simp only [cA1_r, d2p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (uA1_01 + t * uA1_11) * hinv2
    have hfac : -(t * t * n0) * P_t.eval t = 0 := by
      simp only [P_t, d0p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have hcr' : (d00 + d01 * t) ^ 2 * (d20 + a1L2 * t) *
          (z0t * (a e01V * z1 * u2B) *
            (a e01V * z1 * (t * ug10 + z2t * ug01 + t * z2t * ug11) +
              z0t * (uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11)) -
           z0t * (a e01V * z1 * (t * uf10 + z2t * uf01 + t * z2t * uf11)) *
            (a e01V * z1 * u2A0 + z0t * u2A1)) = 0 := by
        rw [sub_eq_zero.mpr hcr, mul_zero]
      linear_combination hcr' -
        ((d00 + d01 * t) * (d20 + a1L2 * t) * (a e01V * z1 * u2B) *
          (a e01V * z1 * (t * ug10 + z2t * ug01 + t * z2t * ug11) +
            z0t * (uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11)) -
         (d00 + d01 * t) * (d20 + a1L2 * t) *
          (a e01V * z1 * (t * uf10 + z2t * uf01 + t * z2t * uf11)) *
          (a e01V * z1 * u2A0 + z0t * u2A1)) * hinv0 +
        t * n0 * (a e01V * z1 * u2B) * (d00 + d01 * t) * (a e01V * z1) * hclA0 +
        t * n0 * (a e01V * z1 * u2B) * (d20 + a1L2 * t) *
          (uA1_00 + t * uA1_10 + z2t * uA1_01 + t * z2t * uA1_11) * hinv0 -
        t * t * n0 ^ 2 * (a e01V * z1 * u2B) * hclA1 -
        t * n0 * (a e01V * z1) * (d00 + d01 * t) * (a e01V * z1 * u2A0 + z0t * u2A1) * hclB1 -
        t * t * n0 * (a e01V * z1) * cB1_1.eval t * u2A1 * hinv0
    have htn0 : -(t * t * n0) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht0 ht0) (mul_ne_zero (mul_ne_zero he01 hw0) hL0_B))
    exact (mul_eq_zero.mp hfac).resolve_left htn0
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP_zero
  simp only [P_t, cA0_1, cB1_1, cA1_r, d0p, d2p, Polynomial.eval_zero, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_mul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] at h0
  -- Expand `uA1_00` in `(w23, y1)` on `U_r`: `uA1_00 = e01 * a110_0(U_r) + z1 * a101_0(U_r) + e01 * z1 * a111_0(U_r)`!
  have huA1_00 : uA1_00 = a e01V * eval (upperProf P a r) (a110_0 P) +
      z1 * eval (upperProf P a r) (a101_0 P) + a e01V * z1 * eval (upperProf P a r) (a111_0 P) := by
    have hdec : evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A1 P)) =
        X w23SubB * a110_0 P + X (w3Sub 1) * a101_0 P + X w23SubB * X (w3Sub 1) * a111_0 P := by
      conv_lhs => rw [hz.A1_eq]
      simp only [map_add, map_mul, evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 2),
        evalZeroVar_X_of_ne (by decide : w23SubB ≠ w13SubB),
        evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
        evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w13SubB)]
    dsimp only [uA1_00]; rw [hdec]
    simp only [map_add, map_mul, eval_X]
    have hrw23 : upperProf P a r w23SubB = a e01V := by
      have hlt : Cube.weight (Fin.insertNth r true w23SubB.1) < 4 := by rcases hr with rfl | rfl <;> decide
      have heq : (⟨Fin.insertNth r true w23SubB.1, hlt⟩ : InitialVertex 4) = e01V := Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)
      rw [upperProf_of_lt P a r w23SubB hlt, heq]
    have hry1 : upperProf P a r (w3Sub 1) = z1 := by
      have hup : upSlot r 1 = w3Sub 1 := by rcases hr with rfl | rfl <;> decide
      have hr1 : (1 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
      simpa [hup] using upperProf_upSlot P a hr1
    rw [hrw23, hry1]
  rw [huA1_00] at h0
  have hne : a e01V ^ 2 * a w0V ^ 2 * a e12V * z1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he01) (pow_ne_zero 2 hw0)) he12) hZ1
  have hfac : a e01V ^ 2 * a w0V ^ 2 * a e12V * z1 *
      (u2B * (a e01V * z1 * a110L0 * (a0L2 * ug10 - bL2 * ug01) -
        a0L2 * bL0 * (a e01V * eval (upperProf P a r) (a110_0 P) +
          z1 * eval (upperProf P a r) (a101_0 P) + a e01V * z1 * eval (upperProf P a r) (a111_0 P))) -
       a e01V * z1 * u2A0 * a110L0 * (a0L2 * uf10 - bL2 * uf01)) = 0 := by
    dsimp only [n0, n2, d00, d20] at h0; linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

private noncomputable def caseBGopen (P : MvPolynomial (Vertex 4) K) : MvPolynomial (InitialVertex 4) K :=
  X w0V * X e12V * rename (lowerInitSub 0) (B111 P) * rename (lowerInitSub 0) (A110 P) *
    rename (lowerInitSub 1) (B111 P) * rename (lowerInitSub 1) (A011 P) *
    rename (lowerInitSub 2) (A011 P) * clearedUpperEval P 2 (B111 P)

private theorem caseBGopen_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    caseBGopen P ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (MvPolynomial.X_ne_zero w0V) (MvPolynomial.X_ne_zero e12V))
    (rename_lowerInitSub_ne_zero 0 hz.B111_ne)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
    (rename_lowerInitSub_ne_zero 1 hz.B111_ne)) (rename_lowerInitSub_ne_zero 1 hz.A011_ne))
    (rename_lowerInitSub_ne_zero 2 hz.A011_ne)) (clearedUpperEval_ne_zero hz.cand 2 hz.B111_deg hz.B111_ne)

private theorem dead5_of_dead3 {Q : MvPolynomial NonTop4 K}
    (hd : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w23SubB ∉ Q.vars) :
    w3Sub 0 ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars ∧
    w3Sub 1 ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars ∧
    w3Sub 2 ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars ∧
    w23SubB ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars ∧
    w13SubB ∉ (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)).vars :=
  ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hd.1),
   notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hd.2.1),
   notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
   notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hd.2.2),
   notMem_vars_evalZeroVar _ _⟩

set_option maxHeartbeats 1200000 in
private theorem caseB_rel_1r [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (a : InitialData 4 K) (haG : eval a (caseBGopen P) ≠ 0)
    (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
    (r : Fin 5) (hr : r = 3 ∨ r = 4) :
    eval (a ∘ lowerInitSub 1) (B111 P) * eval (upperProf P a r) (a101_0 P) =
      eval (upperProf P a r) (a110_0 P) * eval (a ∘ lowerInitSub 1) (A011 P) := by
  have hMA := hz.cand.multiAffine
  have ha101_d := dead5_of_dead3 hz.A101_dead
  have ha110_d := dead5_of_dead3 hz.A110_dead
  have ha111_d := dead5_of_dead3 hz.A111_dead
  have hg10_d : w3Sub 0 ∉ (g10 P).vars ∧ w3Sub 1 ∉ (g10 P).vars ∧ w23SubB ∉ (g10 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2)⟩
  have hg01_d : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2)⟩
  have hf10_d : w3Sub 0 ∉ (f10 P).vars ∧ w3Sub 1 ∉ (f10 P).vars ∧ w23SubB ∉ (f10 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2)⟩
  have hf01_d : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2)⟩
  simp only [caseBGopen, map_mul, eval_X, eval_rename] at haG
  have hw0 : a w0V ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))))
  have he12 : a e12V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))))
  have hL0B : eval (a ∘ lowerInitSub 0) (B111 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
  have hL0A110 : eval (a ∘ lowerInitSub 0) (A110 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
  have hL1B : eval (a ∘ lowerInitSub 1) (B111 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
  have hL1A0 : eval (a ∘ lowerInitSub 1) (A011 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul haG))
  have hL2A0 : eval (a ∘ lowerInitSub 2) (A011 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
  have hclB2 := right_ne_zero_of_mul haG
  rw [eval_clearedUpperEval 2 hz.B111_deg a (fun k _ ↦ haA k)] at hclB2
  have hU2B : eval (upperProf P a 2) (B111 P) ≠ 0 := right_ne_zero_of_mul hclB2
  have he01_L0 : e01V = lowerInitSub 0 (w3Sub 0) := by decide
  have he01_L1 : e01V = lowerInitSub 1 (w3Sub 0) := by decide
  have hU_ind (s : Fin 5) (hs : s = 2 ∨ s = 3 ∨ s = 4) (Q : MvPolynomial NonTop4 K)
      (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (hQw23 : w23SubB ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e01V t) s) Q = eval (upperProf P a s) Q := by
    refine eval_upperProf_update_indep hMA s e01V Q (fun u hu hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hw23 : (⟨Fin.insertNth s true w23SubB.1, by rcases hs with rfl | rfl | rfl <;> decide⟩ :
          InitialVertex 4) = e01V := Subtype.ext (by dsimp only; rcases hs with rfl | rfl | rfl <;> decide)
      have huv : u = w23SubB := Subtype.ext (insertNth_bool_injective s true
        (congrArg Subtype.val (heq.trans hw23.symm)))
      exact hQw23 (huv ▸ hu)
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by
        have hup : upSlot s 0 = w3Sub 0 := by rcases hs with rfl | rfl | rfl <;> decide
        rw [← hup, ← h']; exact hmem)
      have hm1 : m ≠ 1 := fun h' ↦ hQy1 (by rw [← upSlot_one_eq_w3Sub_1 s hs, ← h']; exact hmem)
      simp [e01V, edgeY5_val, hm0, hm1]
  let d10 := a w0V * a e12V * eval (a ∘ lowerInitSub 1) (A011 P)
  let d11 := eval (a ∘ lowerInitSub 1) (A1 P)
  let n1 := a w0V * a e12V * eval (a ∘ lowerInitSub 1) (B111 P)
  have hd10 : d10 ≠ 0 := mul_ne_zero (mul_ne_zero hw0 he12) hL1A0
  let d1p : Polynomial K := Polynomial.C d10 + Polynomial.C d11 * Polynomial.X
  let q_t : Polynomial K := Polynomial.X * d1p
  have hq_ne : q_t ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero hd10)
  let K_lin := eval (upperProf P a 2) (B111 P) * eval (a ∘ lowerInitSub 0) (A110 P) *
    (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a r) (g10 P) -
      eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a r) (g01 P)) -
    eval (upperProf P a 2) (A011 P) * eval (a ∘ lowerInitSub 0) (A110 P) *
    (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a r) (f10 P) -
      eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a r) (f01 P)) -
    eval (upperProf P a 2) (B111 P) * eval (a ∘ lowerInitSub 2) (A011 P) *
      eval (a ∘ lowerInitSub 0) (B111 P) * eval (upperProf P a r) (a111_0 P)
  let C_0 := eval (upperProf P a 2) (B111 P) * eval (a ∘ lowerInitSub 2) (A011 P) *
    eval (a ∘ lowerInitSub 0) (B111 P)
  let P_t : Polynomial K :=
    Polynomial.C C_0 * (d1p * Polynomial.C (eval (upperProf P a r) (a110_0 P)) -
      Polynomial.C n1 * Polynomial.C (eval (upperProf P a r) (a101_0 P))) +
    Polynomial.X * Polynomial.C (n1 * K_lin)
  have hP_zero : P_t = 0 := poly_eq_zero_of_eval_zero_outside P_t q_t hq_ne fun t ht ↦ by
    simp only [q_t, d1p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul ht
    have hd1 : d10 + d11 * t ≠ 0 := right_ne_zero_of_mul ht
    have hAa134 : ∀ m : Fin 5, m ≠ 0 → m ≠ 2 → eval (update a e01V t) (lowerA4 (polyFn P) m) ≠ 0 := fun m hm0 hm2 ↦ by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      by_cases hm1 : m = 1
      · subst hm1
        rw [comp_update_lowerInitSub_eq 1 e01V (w3Sub 0) he01_L1 a t, hz.A_eq, hz.A0_eq]
        simp only [map_add, map_mul, eval_X, update_self,
          eval_update_of_notMem hz.A011_dead.1,
          eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
          Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
          Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
        have h1w : (a ∘ lowerInitSub 1) w23SubB = a w0V := congrArg a (by decide)
        have h1y : (a ∘ lowerInitSub 1) (w3Sub 1) = a e12V := congrArg a (by decide)
        rw [h1w, h1y]; convert hd1 using 1; dsimp only [d10, d11]; ring
      · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm1 a t]
        simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA m
    have hZ1_t : lowerZ P id (update a e01V t) 1 = -(t * n1) / (d10 + d11 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 1 e01V (w3Sub 0) he01_L1 a t,
        hz.B_eq, hz.B1_eq, hz.A_eq, hz.A0_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hz.B111_dead.1, eval_update_of_notMem hz.A011_dead.1,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
        Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
      have h1w : (a ∘ lowerInitSub 1) w23SubB = a w0V := congrArg a (by decide)
      have h1y : (a ∘ lowerInitSub 1) (w3Sub 1) = a e12V := congrArg a (by decide)
      rw [h1w, h1y]; dsimp only [n1, d10, d11]; ring_nf
    have hZ1_ne : lowerZ P id (update a e01V t) 1 ≠ 0 := by
      rw [hZ1_t]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht0 (mul_ne_zero (mul_ne_zero hw0 he12) hL1B))) hd1
    have h0 := hz.caseB_e02_sq r hr (update a e01V t) (by simpa using ht0)
      (by rw [Function.update_of_ne (by decide : w0V ≠ e01V)]; exact hw0)
      (by rw [Function.update_of_ne (by decide : e12V ≠ e01V)]; exact he12)
      (by rw [eval_update_lower_indep_of_notMem 0 e01V (w3Sub 0) he01_L0 _ hz.B111_dead.1]; exact hL0B)
      (by rw [eval_update_lower_indep_of_notMem 0 e01V (w3Sub 0) he01_L0 _ hz.A110_dead.1]; exact hL0A110)
      (by rw [comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide)]; exact hL2A0)
      hAa134 hZ1_ne
    have hr234 : r = 2 ∨ r = 3 ∨ r = 4 := Or.inr hr
    have hL2_ind : update a e01V t ∘ lowerInitSub 2 = a ∘ lowerInitSub 2 :=
      comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a t
    simp only [update_self, hZ1_t, hL2_ind,
      eval_update_lower_indep_of_notMem 0 e01V (w3Sub 0) he01_L0 _ hz.B111_dead.1,
      eval_update_lower_indep_of_notMem 0 e01V (w3Sub 0) he01_L0 _ hz.A110_dead.1,
      hU_ind 2 (Or.inl rfl) (B111 P) hz.B111_dead.1 hz.B111_dead.2.1 hz.B111_dead.2.2 t,
      hU_ind 2 (Or.inl rfl) (A011 P) hz.A011_dead.1 hz.A011_dead.2.1 hz.A011_dead.2.2 t,
      hU_ind r hr234 (g10 P) hg10_d.1 hg10_d.2.1 hg10_d.2.2 t,
      hU_ind r hr234 (g01 P) hg01_d.1 hg01_d.2.1 hg01_d.2.2 t,
      hU_ind r hr234 (f10 P) hf10_d.1 hf10_d.2.1 hf10_d.2.2 t,
      hU_ind r hr234 (f01 P) hf01_d.1 hf01_d.2.1 hf01_d.2.2 t,
      hU_ind r hr234 (a110_0 P) ha110_d.1 ha110_d.2.1 ha110_d.2.2.2.1 t,
      hU_ind r hr234 (a101_0 P) ha101_d.1 ha101_d.2.1 ha101_d.2.2.2.1 t,
      hU_ind r hr234 (a111_0 P) ha111_d.1 ha111_d.2.1 ha111_d.2.2.2.1 t] at h0
    have hinv1 : (d10 + d11 * t) * (-(t * n1) / (d10 + d11 * t)) = -(t * n1) := mul_div_cancel₀ _ hd1
    have hfac : -t * P_t.eval t = 0 := by
      simp only [P_t, d1p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [C_0, K_lin]
      linear_combination (d10 + d11 * t) * h0 -
        (t * K_lin - C_0 * eval (upperProf P a r) (a101_0 P)) * hinv1
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr ht0)
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP_zero
  simp only [P_t, d1p, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero] at h0
  have hC0 : C_0 ≠ 0 := mul_ne_zero (mul_ne_zero hU2B hL2A0) hL0B
  have h1 := (mul_eq_zero.mp h0).resolve_left hC0
  have hne : a w0V * a e12V ≠ 0 := mul_ne_zero hw0 he12
  have hfac : a w0V * a e12V *
      (eval (a ∘ lowerInitSub 1) (B111 P) * eval (upperProf P a r) (a101_0 P) -
       eval (upperProf P a r) (a110_0 P) * eval (a ∘ lowerInitSub 1) (A011 P)) = 0 := by
    dsimp only [d10, n1] at h1; linear_combination -h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

private theorem upSlot_3_ne34 : ∀ k : Fin 5, k ≠ 3 → k ≠ 4 →
    upSlot 3 k = w3Sub 0 ∨ upSlot 3 k = w3Sub 1 ∨ upSlot 3 k = w3Sub 2 := by decide

private theorem upSlot_34_ne : ∀ (s : Fin 5), (s = 3 ∨ s = 4) →
    ∀ k : Fin 5, k ≠ s → k ≠ (if s = 3 then 4 else 3) →
    upSlot s k = w3Sub 0 ∨ upSlot s k = w3Sub 1 ∨ upSlot s k = w3Sub 2 := by decide

set_option maxHeartbeats 800000 in
private theorem caseB_W_L1 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (ha101_ne : a101_0 P ≠ 0) (v : NonTop4) (r : Fin 5) (hr : r = 3 ∨ r = 4)
    (hbitr : (lowerInitSub 1 v).1 r = false)
    (hbit7r : (lowerInitSub 1 v).1 (if r = 3 then 4 else 3) = true) :
    pairWronskian (B111 P) (A011 P) v = 0 := by
  have hMA := hz.cand.multiAffine
  have ha101_deg : ∀ u, (a101_0 P).degreeOf u ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A101_deg _) _
  have ha101_d := dead5_of_dead3 hz.A101_dead
  have ha110_d := dead5_of_dead3 hz.A110_dead
  let H := caseBGopen P * (∏ m : Fin 5, lowerA4 (polyFn P) m) * clearedUpperEval P r (a101_0 P)
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hH : H ≠ 0 := mul_ne_zero (mul_ne_zero (caseBGopen_ne_zero hz) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m))
    (clearedUpperEval_ne_zero hz.cand r ha101_deg ha101_ne)
  have hUr_ind (Q : MvPolynomial NonTop4 K)
      (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (hQy2 : w3Sub 2 ∉ Q.vars)
      (a : InitialData 4 K) (t : K) :
      eval (upperProf P (update a (lowerInitSub 1 v) t) r) Q = eval (upperProf P a r) Q := by
    refine eval_upperProf_update_indep hMA r (lowerInitSub 1 v) Q
      (fun u _ hw heq ↦ by
        have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
        simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hbitr] at hb
        exact Bool.noConfusion hb)
      (fun m hmr hmem ↦ by
        by_cases hm7 : m = (if r = 3 then 4 else 3)
        · exact hm7 ▸ hbit7r
        · exfalso
          rcases upSlot_34_ne r hr m hmr hm7 with h0 | h1 | h2
          · rw [h0] at hmem; exact hQy0 hmem
          · rw [h1] at hmem; exact hQy1 hmem
          · rw [h2] at hmem; exact hQy2 hmem) a t
  refine pairWronskian_eq_zero_of_solo_direct_lower 1 v (hz.B111_deg v) (hz.A011_deg v) H hH
    (fun a ↦ eval (upperProf P a r) (a101_0 P)) (fun a ↦ eval (upperProf P a r) (a110_0 P))
    (fun a haH ↦ by
      simp only [H, map_mul, map_prod] at haH
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul haH))) m (Finset.mem_univ m)
      have hcl := right_ne_zero_of_mul haH
      rw [eval_clearedUpperEval r ha101_deg a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl)
    (hUr_ind (a101_0 P) ha101_d.1 ha101_d.2.1 ha101_d.2.2.1)
    (hUr_ind (a110_0 P) ha110_d.1 ha110_d.2.1 ha110_d.2.2.1)
    (fun a haH ↦ by
      simp only [H, map_mul, map_prod] at haH
      have h1 := caseB_rel_1r hz a (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
        (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul haH))) m (Finset.mem_univ m))
        r hr
      linear_combination h1)

set_option maxHeartbeats 800000 in
private theorem caseB_Wy_a [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    pairWronskian (a110_0 P) (a101_0 P) (w3Sub 3) = 0 := by
  have ha101_deg : ∀ u, (a101_0 P).degreeOf u ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A101_deg _) _
  have ha110_deg : ∀ u, (a110_0 P).degreeOf u ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A110_deg _) _
  have ha101_d := dead5_of_dead3 hz.A101_dead
  have ha110_d := dead5_of_dead3 hz.A110_dead
  have hup : upSlot 3 4 = w3Sub 3 := by decide
  rw [← hup]
  refine pairWronskian_eq_zero_of_solo_solved_upper hz.cand 3 4 (by decide) e34V (w3Sub 3) (by decide)
    (ha110_deg _) (ha101_deg _)
    (fun u _ hw heq ↦ by
      have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
      simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e34V, edgeY5_val] at hb
      have hf : decide ((3 : Fin 5) ≠ 3 ∧ (3 : Fin 5) ≠ 4) = false := by simp
      rw [hf] at hb; exact Bool.noConfusion hb)
    (fun u _ hw heq ↦ by
      have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
      simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e34V, edgeY5_val] at hb
      have hf : decide ((3 : Fin 5) ≠ 3 ∧ (3 : Fin 5) ≠ 4) = false := by simp
      rw [hf] at hb; exact Bool.noConfusion hb)
    (fun m hm3 hm4 hmem ↦ by
      exfalso
      rcases upSlot_3_ne34 m hm3 hm4 with h0 | h1 | h2
      · rw [h0] at hmem; exact ha110_d.1 hmem
      · rw [h1] at hmem; exact ha110_d.2.1 hmem
      · rw [h2] at hmem; exact ha110_d.2.2.1 hmem)
    (fun m hm3 hm4 hmem ↦ by
      exfalso
      rcases upSlot_3_ne34 m hm3 hm4 with h0 | h1 | h2
      · rw [h0] at hmem; exact ha101_d.1 hmem
      · rw [h1] at hmem; exact ha101_d.2.1 hmem
      · rw [h2] at hmem; exact ha101_d.2.2.1 hmem)
    (caseBGopen P) (caseBGopen_ne_zero hz)
    (fun a ↦ eval (a ∘ lowerInitSub 1) (A011 P)) (fun a ↦ eval (a ∘ lowerInitSub 1) (B111 P))
    (fun a haG _ ↦ by
      simp only [caseBGopen, map_mul, eval_rename] at haG
      exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
    (fun a t ↦ eval_update_rename_lower_indep 1 e34V (by decide) a t (A011 P))
    (fun a t ↦ eval_update_rename_lower_indep 1 e34V (by decide) a t (B111 P))
    (fun a haG haA ↦ by linear_combination -(caseB_rel_1r hz a haG haA 3 (Or.inl rfl)))

/-- **Lemma 4.1 (`a101_0 = 0 ∧ a110_0 = 0` and `(hEq_r)`):**
Extracting `O(e₀₁¹)` from `caseB_e02_sq` kills `a₁₀₁,₀` and `a₁₁₀,₀`, leaving `(hEq_r)`. -/
theorem caseB_a101_a110_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    a101_0 P = 0 ∧ a110_0 P = 0 := by
  have ha101_deg : ∀ v, (a101_0 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A101_deg _) _
  have ha110_deg : ∀ v, (a110_0 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A110_deg _) _
  have ha101_d := dead5_of_dead3 hz.A101_dead
  have ha110_d := dead5_of_dead3 hz.A110_dead
  have ha101_zero : a101_0 P = 0 := by
    by_contra ha101_ne
    have hWy2 : pairWronskian (B111 P) (A011 P) (w3Sub 2) = 0 :=
      caseB_W_L1 hz ha101_ne (w3Sub 2) 3 (Or.inl rfl) (by decide) (by decide)
    have hWy3 : pairWronskian (B111 P) (A011 P) (w3Sub 3) = 0 :=
      caseB_W_L1 hz ha101_ne (w3Sub 3) 4 (Or.inr rfl) (by decide) (by decide)
    have hWy_a : pairWronskian (a110_0 P) (a101_0 P) (w3Sub 3) = 0 := caseB_Wy_a hz
    obtain ⟨c, hc⟩ := ratio_const_of_direct_lower_eq_upper34 hz.cand 1 (Or.inl rfl)
      hz.B111_deg hz.A011_deg hz.A011_ne ha110_deg ha101_deg ha101_ne
      hz.B111_dead.2.2 hz.A011_dead.2.2
      (fun j ↦ by rcases fin4_cases j with rfl | rfl | rfl | rfl
                  · exact pairWronskian_eq_zero_of_notMem hz.B111_dead.1 hz.A011_dead.1
                  · exact pairWronskian_eq_zero_of_notMem hz.B111_dead.2.1 hz.A011_dead.2.1
                  · exact hWy2
                  · exact hWy3)
      (fun j ↦ by rcases fin4_cases j with rfl | rfl | rfl | rfl
                  · exact pairWronskian_eq_zero_of_notMem ha110_d.1 ha101_d.1
                  · exact pairWronskian_eq_zero_of_notMem ha110_d.2.1 ha101_d.2.1
                  · exact pairWronskian_eq_zero_of_notMem ha110_d.2.2.1 ha101_d.2.2.1
                  · exact hWy_a)
      (caseBGopen P) (caseBGopen_ne_zero hz) (fun a haG haA r hr ↦ caseB_rel_1r hz a haG haA r hr)
    exact hz.not_B111_prop_A011 hc
  refine ⟨ha101_zero, ?_⟩
  refine eq_zero_of_eval_upperProf_zero hz.cand 3 (a110_0 P) (caseBGopen P) (caseBGopen_ne_zero hz) fun a haG haA ↦ ?_
  have h0 := caseB_rel_1r hz a haG haA 3 (Or.inl rfl)
  rw [ha101_zero, map_zero, mul_zero] at h0
  simp only [caseBGopen, map_mul, eval_rename] at haG
  exact (mul_eq_zero.mp h0.symm).resolve_right (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))

/-- **Lemma 4.1 (`(hEq_r)`):** Substituting `a₁₀₁,₀ = a₁₁₀,₀ = 0` into `caseB_e02_sq` and
cancelling `e₀₁ * Z₁` yields `(hEq_r)` for `r ∈ {3, 4}`. -/
theorem hEq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (r : Fin 5) (hr : r = 3 ∨ r = 4) (a : InitialData 4 K)
    (he01 : a e01V ≠ 0) (hw0 : a w0V ≠ 0) (he12 : a e12V ≠ 0)
    (hL0_B : eval (a ∘ lowerInitSub 0) (B111 P) ≠ 0)
    (hL0_A110 : eval (a ∘ lowerInitSub 0) (A110 P) ≠ 0)
    (hL2_A011 : eval (a ∘ lowerInitSub 2) (A011 P) ≠ 0)
    (haA134 : ∀ m : Fin 5, m ≠ 0 → m ≠ 2 → eval a (lowerA4 (polyFn P) m) ≠ 0)
    (hZ1 : lowerZ P id a 1 ≠ 0) :
    eval (upperProf P a 2) (B111 P) *
      (eval (a ∘ lowerInitSub 0) (A110 P) *
        (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a r) (g10 P) -
          eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a r) (g01 P)) -
       eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 0) (B111 P) *
        eval (upperProf P a r) (a111_0 P)) =
    eval (upperProf P a 2) (A011 P) * eval (a ∘ lowerInitSub 0) (A110 P) *
      (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a r) (f10 P) -
        eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a r) (f01 P)) := by
  have h0 := hz.caseB_e02_sq r hr a he01 hw0 he12 hL0_B hL0_A110 hL2_A011 haA134 hZ1
  obtain ⟨h101, h110⟩ := hz.caseB_a101_a110_zero
  rw [h101, h110] at h0
  simp only [map_zero, mul_zero, add_zero, zero_add] at h0
  have hfac : a e01V * lowerZ P id a 1 *
      (eval (upperProf P a 2) (B111 P) *
        (eval (a ∘ lowerInitSub 0) (A110 P) *
          (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a r) (g10 P) -
            eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a r) (g01 P)) -
         eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 0) (B111 P) *
          eval (upperProf P a r) (a111_0 P)) -
       eval (upperProf P a 2) (A011 P) * eval (a ∘ lowerInitSub 0) (A110 P) *
        (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a r) (f10 P) -
          eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a r) (f01 P))) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero he01 hZ1))

set_option maxHeartbeats 1600000 in
/-- **Lemma 4.2 (`y₂ ∣ A ⇒ f₁₀ = 0`):**
If `evalZeroVar (w3Sub 2) (topASub P) = 0`, then `f₁₀ = 0`. -/
theorem f10_eq_zero_of_y2_dvd_A [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hy2A : evalZeroVar (w3Sub 2) (topASub P) = 0) : f10 P = 0 := by
  by_contra hf10_ne
  have hMA := hz.cand.multiAffine
  have hA_y2 : topASub P = X (w3Sub 2) * pderiv (w3Sub 2) (topASub P) :=
    eq_X_mul_pderiv_of_evalZeroVar_eq_zero (degreeOf_topASub_le_one hMA (w3Sub 2)) hy2A
  set A' := pderiv (w3Sub 2) (topASub P)
  have hA'ne : A' ≠ 0 := fun h0 ↦ topASub_ne_zero_of_allDeg hz.cand (by rw [hA_y2, h0, mul_zero])
  have hA'_y2 : w3Sub 2 ∉ A'.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 2))
  have hA1_ne : A1 P ≠ 0 := fun h0 ↦ hz.A110_ne (by rw [A110, h0, map_zero, map_zero])
  have hA1_deg : ∀ v, (A1 P).degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topASub_le_one hMA) _
  have hf10_deg : ∀ v, (f10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hf10_dead : w3Sub 0 ∉ (f10 P).vars ∧ w3Sub 1 ∉ (f10 P).vars ∧ w3Sub 2 ∉ (f10 P).vars ∧
      w23SubB ∉ (f10 P).vars ∧ w13SubB ∉ (f10 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_evalZeroVar _ _,
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg w13SubB))⟩
  have hB_y2_0 : evalZeroVar (w3Sub 2) (topBSub P) =
      X (w3Sub 0) * X w23SubB * X (w3Sub 1) * X w13SubB * f10 P := by
    rw [hz.B_eq, hz.B1_eq]
    conv_lhs => rw [decomp_w13_y2 (B111 P) hz.B111_deg,
      show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero, zero_add]
    simp only [map_add, map_mul, evalZeroVar_X_self,
      evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
      evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 2),
      evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
      evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
      zero_mul, mul_zero, add_zero, evalZeroVar_eq_self_of_notMem hf10_dead.2.2.1]
    ring
  -- Vary `e03V = L₀.y₂ = L₃.y₀` in `B(U₀) A(U₃) - B(U₃) A(U₀) = 0`: at `t = 0`, `B(U₀)|_{e03=0} * A₁(U₃) = 0`!
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  let Pall : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 1 * lowerB4 (polyFn P) 2 *
      X e01V * X w0V * X e02V * X e12V * X e13V * X w23_3V *
      rename (lowerInitSub 0) A' * rename (lowerInitSub 0) (f10 P) *
      rename (lowerInitSub 3) (A0 P) * clearedUpperEval P 0 (f10 P) * clearedUpperEval P 3 (A1 P)
  have hPall : Pall ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (hB_ne 1)) (hB_ne 2))
        (MvPolynomial.X_ne_zero e01V)) (MvPolynomial.X_ne_zero w0V)) (MvPolynomial.X_ne_zero e02V))
        (MvPolynomial.X_ne_zero e12V)) (MvPolynomial.X_ne_zero e13V)) (MvPolynomial.X_ne_zero w23_3V))
        (rename_lowerInitSub_ne_zero 0 hA'ne)) (rename_lowerInitSub_ne_zero 0 hf10_ne))
        (rename_lowerInitSub_ne_zero 3 hz.hA0ne))
        (clearedUpperEval_ne_zero hz.cand 0 hf10_deg hf10_ne))
        (clearedUpperEval_ne_zero hz.cand 3 hA1_deg hA1_ne)
  obtain ⟨a, haP⟩ := exists_eval_ne_zero_of_ne_zero hPall
  simp only [Pall, map_mul, map_prod, eval_X, eval_rename] at haP
  have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
    (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul haP)))))))))))))) m (Finset.mem_univ m)
  have hB1ne : eval a (lowerB4 (polyFn P) 1) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul haP))))))))))))
  have hB2ne : eval a (lowerB4 (polyFn P) 2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul haP)))))))))))
  have he01 : a e01V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haP))))))))))
  have hw0 : a w0V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul haP)))))))))
  have he02 : a e02V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul haP))))))))
  have he12 : a e12V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haP)))))))
  have he13 : a e13V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haP))))))
  have hw23_3 : a w23_3V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul haP)))))
  have hL0A' : eval (a ∘ lowerInitSub 0) A' ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul haP))))
  have hL0f10 : eval (a ∘ lowerInitSub 0) (f10 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul haP)))
  have hL3A0 : eval (a ∘ lowerInitSub 3) (A0 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul haP))
  have hU0f10 : eval (upperProf P a 0) (f10 P) ≠ 0 := by
    have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul haP)
    rw [eval_clearedUpperEval 0 hf10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
  have hU3A1 : eval (upperProf P a 3) (A1 P) ≠ 0 := by
    have hcl := right_ne_zero_of_mul haP
    rw [eval_clearedUpperEval 3 hA1_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
  have hZ1_ne : lowerZ P id a 1 ≠ 0 := by
    rw [lowerZ_id_eq hMA]; refine div_ne_zero (neg_ne_zero.mpr ?_) ?_
    · simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hB1ne
    · simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1
  have hZ2_ne : lowerZ P id a 2 ≠ 0 := by
    rw [lowerZ_id_eq hMA]; refine div_ne_zero (neg_ne_zero.mpr ?_) ?_
    · simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hB2ne
    · simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 2
  have he03_L0 : e03V = lowerInitSub 0 (w3Sub 2) := by decide
  have he03_L3 : e03V = lowerInitSub 3 (w3Sub 0) := by decide
  have hU0_ind (Q : MvPolynomial NonTop4 K) (hQy2 : w3Sub 2 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e03V t) 0) Q = eval (upperProf P a 0) Q := by
    refine eval_upperProf_update_indep hMA 0 e03V Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
      simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e03V, edgeY5_val] at hb
      have hf : decide ((0 : Fin 5) ≠ 0 ∧ (0 : Fin 5) ≠ 3) = false := by simp
      rw [hf] at hb; exact Bool.noConfusion hb
    · have hm3 : m ≠ 3 := fun h' ↦ hQy2 (by rw [← show upSlot 0 3 = w3Sub 2 by decide, ← h']; exact hmem)
      simp [e03V, edgeY5_val, hm, hm3]
  have hU3_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e03V t) 3) Q = eval (upperProf P a 3) Q := by
    refine eval_upperProf_update_indep hMA 3 e03V Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
      simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e03V, edgeY5_val] at hb
      have hf : decide ((3 : Fin 5) ≠ 0 ∧ (3 : Fin 5) ≠ 3) = false := by simp
      rw [hf] at hb; exact Bool.noConfusion hb
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by rw [← show upSlot 3 0 = w3Sub 0 by decide, ← h']; exact hmem)
      simp [e03V, edgeY5_val, hm, hm0]
  let bL0_0 := a e01V * a w0V * a e02V * a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P)
  let bL0_1 := eval (a ∘ lowerInitSub 0) (pderiv (w3Sub 2) (topBSub P))
  let aL0_1 := eval (a ∘ lowerInitSub 0) A'
  let aL3_0 := eval (a ∘ lowerInitSub 3) (A0 P)
  let aL3_1 := eval (a ∘ lowerInitSub 3) (A1 P)
  let bL3_1 := eval (a ∘ lowerInitSub 3) (B1 P)
  let q_t : Polynomial K := Polynomial.X * (Polynomial.C aL3_0 + Polynomial.C aL3_1 * Polynomial.X)
  have hq_ne : q_t ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero hL3A0)
  let u0B0 := lowerZ P id a 1 * a e12V * lowerZ P id a 2 * a e13V * eval (upperProf P a 0) (f10 P)
  let u0B1 := eval (upperProf P a 0) (pderiv (w3Sub 2) (topBSub P))
  let u0A' := eval (upperProf P a 0) A'
  let u3B1 := eval (upperProf P a 3) (B1 P)
  let u3A0 := eval (upperProf P a 3) (A0 P)
  let u3A1 := eval (upperProf P a 3) (A1 P)
  let d3p : Polynomial K := Polynomial.C aL3_0 + Polynomial.C aL3_1 * Polynomial.X
  let n0p : Polynomial K := Polynomial.C bL0_0 + Polynomial.C bL0_1 * Polynomial.X
  let P_t : Polynomial K :=
    (d3p * Polynomial.C u0B0 - Polynomial.X * Polynomial.C bL3_1 * Polynomial.C u0B1) *
      (Polynomial.X * Polynomial.C aL0_1 * Polynomial.C u3A0 - n0p * Polynomial.C u3A1) -
    Polynomial.X * Polynomial.C bL3_1 * n0p * Polynomial.C u3B1 * Polynomial.C u0A'
  have hP_zero : P_t = 0 := poly_eq_zero_of_eval_zero_outside P_t q_t hq_ne fun t ht ↦ by
    simp only [q_t, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul ht
    have hd3 : aL3_0 + aL3_1 * t ≠ 0 := right_ne_zero_of_mul ht
    have hAa_t : ∀ m : Fin 5, eval (update a e03V t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      by_cases hm0 : m = 0
      · subst hm0
        rw [comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) he03_L0 a t, hA_y2, map_mul, eval_X,
          update_self, eval_update_of_notMem hA'_y2]
        exact mul_ne_zero ht0 hL0A'
      · by_cases hm3 : m = 3
        · subst hm3
          rw [comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) he03_L3 a t, hz.A_eq, map_add, map_mul,
            eval_X, update_self, eval_update_of_notMem (notMem_vars_evalZeroVar _ _),
            eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))]
          convert hd3 using 1; dsimp only [aL3_0, aL3_1]; ring
        · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm3 a t]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA m
    have hZ0_t : lowerZ P id (update a e03V t) 0 = -(bL0_0 + bL0_1 * t) / (t * aL0_1) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) he03_L0 a t,
        eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 2)), hB_y2_0, hA_y2]
      simp only [map_mul, eval_X, update_self, eval_update_of_notMem hA'_y2]
      have h0y0 : (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V := congrArg a (by decide)
      have h0w23 : (a ∘ lowerInitSub 0) w23SubB = a w0V := congrArg a (by decide)
      have h0y1 : (a ∘ lowerInitSub 0) (w3Sub 1) = a e02V := congrArg a (by decide)
      have h0w13 : (a ∘ lowerInitSub 0) w13SubB = a w23_3V := congrArg a (by decide)
      rw [h0y0, h0w23, h0y1, h0w13]; dsimp only [bL0_0, bL0_1, aL0_1]; ring_nf
    have hZ3_t : lowerZ P id (update a e03V t) 3 = -(t * bL3_1) / (aL3_0 + aL3_1 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) he03_L3 a t, hz.B_eq, hz.A_eq]
      simp only [map_add, map_mul, eval_X, update_self, eval_update_of_notMem (notMem_vars_evalZeroVar _ _),
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))]
      dsimp only [bL3_1, aL3_0, aL3_1]; ring_nf
    have hcr := cross_upperProf hz.cand (update a e03V t) 0 3 hAa_t
    set z0t := -(bL0_0 + bL0_1 * t) / (t * aL0_1)
    set z3t := -(t * bL3_1) / (aL3_0 + aL3_1 * t)
    have hU0_y2 : upperProf P (update a e03V t) 0 (w3Sub 2) = z3t := by
      rw [← hZ3_t]; simpa [show upSlot 0 3 = w3Sub 2 by decide] using upperProf_upSlot P _ (r := 0) (m := 3) (by decide)
    have hU3_y0 : upperProf P (update a e03V t) 3 (w3Sub 0) = z0t := by
      rw [← hZ0_t]; simpa [show upSlot 3 0 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 3) (m := 0) (by decide)
    have hBU0 : eval (upperProf P (update a e03V t) 0) (topBSub P) = u0B0 + z3t * u0B1 := by
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 2)), hB_y2_0]
      simp only [map_add, map_mul, eval_X, hU0_y2,
        hU0_ind (pderiv (w3Sub 2) (topBSub P)) (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 2))) t,
        hU0_ind (f10 P) hf10_dead.2.2.1 t]
      have h0y0 : upperProf P (update a e03V t) 0 (w3Sub 0) = lowerZ P id a 1 := by
        simpa [show upSlot 0 1 = w3Sub 0 by decide] using
          (upperProf_upSlot P (update a e03V t) (r := 0) (m := 1) (by decide)).trans
          (by rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide)])
      have h0y1 : upperProf P (update a e03V t) 0 (w3Sub 1) = lowerZ P id a 2 := by
        simpa [show upSlot 0 2 = w3Sub 1 by decide] using
          (upperProf_upSlot P (update a e03V t) (r := 0) (m := 2) (by decide)).trans
          (by rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide)])
      have h0w23 : upperProf P (update a e03V t) 0 w23SubB = a e12V := by
        rw [upperProf_eq_of_lt_eq P _ 0 w23SubB e12V (by decide) (by decide)]; exact Function.update_of_ne (by decide : e12V ≠ e03V) t a
      have h0w13 : upperProf P (update a e03V t) 0 w13SubB = a e13V := by
        rw [upperProf_eq_of_lt_eq P _ 0 w13SubB e13V (by decide) (by decide)]; exact Function.update_of_ne (by decide : e13V ≠ e03V) t a
      rw [h0y0, h0y1, h0w23, h0w13]; dsimp only [u0B0, u0B1]; ring
    have hAU0 : eval (upperProf P (update a e03V t) 0) (topASub P) = z3t * u0A' := by
      rw [hA_y2, map_mul, eval_X, hU0_y2, hU0_ind A' hA'_y2 t]
    have hBU3 : eval (upperProf P (update a e03V t) 3) (topBSub P) = z0t * u3B1 := by
      rw [hz.B_eq, map_mul, eval_X, hU3_y0,
        hU3_ind (B1 P) (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))) t]
    have hAU3 : eval (upperProf P (update a e03V t) 3) (topASub P) = u3A0 + z0t * u3A1 := by
      rw [hz.A_eq, map_add, map_mul, eval_X, hU3_y0,
        hU3_ind (A0 P) (notMem_vars_evalZeroVar _ _) t,
        hU3_ind (A1 P) (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))) t]
    rw [hBU0, hAU0, hBU3, hAU3] at hcr
    have hinv0 : (t * aL0_1) * z0t = -(bL0_0 + bL0_1 * t) := mul_div_cancel₀ _ (mul_ne_zero ht0 hL0A')
    have hinv3 : (aL3_0 + aL3_1 * t) * z3t = -(t * bL3_1) := mul_div_cancel₀ _ hd3
    simp only [P_t, d3p, n0p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination (t * aL0_1) * (aL3_0 + aL3_1 * t) * hcr -
      (t * aL0_1) * u0B1 * (u3A0 + z0t * u3A1) * hinv3 -
      ((aL3_0 + aL3_1 * t) * u0B0 - t * bL3_1 * u0B1) * u3A1 * hinv0 +
      (aL3_0 + aL3_1 * t) * u3B1 * z3t * u0A' * hinv0 -
      (bL0_0 + bL0_1 * t) * u3B1 * u0A' * hinv3
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP_zero
  simp only [P_t, d3p, n0p, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at h0
  have hprod : aL3_0 * u0B0 * bL0_0 * u3A1 = 0 := by linear_combination -h0
  have hu0B0_ne : u0B0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hZ1_ne he12) hZ2_ne) he13) hU0f10
  have hbL0_0_ne : bL0_0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero he01 hw0) he02) hw23_3) hL0f10
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hL3A0 hu0B0_ne) hbL0_0_ne) hU3A1 hprod

end AllZeroHyp

end BranchIIbStep1A

end
end IntegrableSystems.BHCC.GlobalO1LevelInf
