module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N0AllDeg

/-!
# World II `|N| = 0` Final Closure (ALL Degrees `d ≤ 16`)

This module completes the unconditional elimination of the `|N| = 0` branch of World II:
1. **`kill_F0_of_A0_cross_eq_H123`** + **`false_of_H1_H2_H3`** (`H1 + H2 + H3 ⇒ False`):
   uses `edge123Curve 1000 100 1` at `x = ![y 0, y 1, y 2, 0]`, extracting
   `A₀(up_dz(j)) * U(i) = A₀(up_dz(i)) * U(j)` and killing `F₀` unconditionally via
   `multiaffine_star3_ord_le_one` (`ord_ε ≤ 1`) and 4×4 / 3×3 diagonal & triangular Jacobians.
2. **`not_worldII_N0_of_isBHCCPoly`** (full `|N| = 0` closure).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV pairV)
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ## 1. Universal Algebraic Tools (`Fin 3` Jacobian & Star-Order `≤ 1`) -/

section KillH123

variable {K : Type*} [Field K]

/-- 14-variable lower-face `(dx, dy, dz)` type: `(Fin 4 ⊕ Pair4) ⊕ Fin 4`. -/
abbrev Var14P := (Fin 4 ⊕ Pair4) ⊕ Fin 4

/-- 10-variable upper-face base `(star_dy, up_dz)` type: `Fin 4 ⊕ Pair4`. -/
abbrev Var10Base := Fin 4 ⊕ Pair4

/-- 29-variable `(dx, dz, dy, a)` type (adds 4 `ε`-perturbation vars `a : Fin 4` on `starEdge5 j`). -/
abbrev Var29 := Var25H3 ⊕ Fin 4

def _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F (j a : Fin 5) : Fin 4 :=
  if h : a.val < j.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩

private theorem eval₂_C_eval₂_C {σ τ ρ : Type*} (f : σ → MvPolynomial τ K) (g : τ → MvPolynomial ρ K)
    (P : MvPolynomial σ K) :
    eval₂ C g (eval₂ C f P) = eval₂ C (fun u ↦ eval₂ C g (f u)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq]
  | mul_X p u hp => simp only [eval₂_mul, eval₂_X, hp]

private theorem rename_eq_eval₂_C {σ τ : Type*} (f : σ → τ) (P : MvPolynomial σ K) :
    rename f P = eval₂ C (fun u ↦ X (f u)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p u hp => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hp]

/-- **3-variable Jacobian Algebraic Independence Wrapper (`CharZero K`):**
derived from `eq_zero_of_eval₂_eq_zero_of_jacobian_det_ne_zero` by padding with a dummy variable. -/
theorem eq_zero_of_eval₂_eq_zero_of_jacobian3_det_ne_zero [CharZero K]
    {τ σ : Type*} [Fintype τ] [DecidableEq τ] [DecidableEq σ]
    {z : Fin 3 → MvPolynomial (τ ⊕ σ) K}
    {v : Fin 3 → σ}
    (hdet : (Matrix.of fun k q : Fin 3 ↦ pderiv (Sum.inr (v k)) (z q)).det ≠ 0)
    (G : MvPolynomial (τ ⊕ Fin 3) K)
    (hG : eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z) G = 0) :
    G = 0 := by
  classical
  let emb34 : τ ⊕ Fin 3 → τ ⊕ Fin 4 := Sum.map id Fin.castSucc
  have hemb34 : Function.Injective emb34 := Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective 3⟩
  let embS : τ ⊕ σ → τ ⊕ (σ ⊕ Unit) := Sum.map id Sum.inl
  let z4 : Fin 4 → MvPolynomial (τ ⊕ (σ ⊕ Unit)) K := fun q ↦
    if h : q.val < 3 then rename embS (z ⟨q.val, h⟩) else X (Sum.inr (Sum.inr ()))
  let v4 : Fin 4 → σ ⊕ Unit := fun k ↦
    if h : k.val < 3 then Sum.inl (v ⟨k.val, h⟩) else Sum.inr ()
  let G4 : MvPolynomial (τ ⊕ Fin 4) K := rename emb34 G
  have hG4 : eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z4) G4 = 0 := by
    dsimp only [G4]; rw [eval₂_rename]
    have hcomp : eval₂ C ((Sum.elim (fun t ↦ X (Sum.inl t)) z4) ∘ emb34) G =
        rename embS (eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z) G) := by
      rw [rename_eq_eval₂_C, eval₂_C_eval₂_C]; congr 1; funext u
      cases u with
      | inl t => simp [emb34, embS]
      | inr q => simp [emb34, z4, q.isLt, rename_eq_eval₂_C]
    rw [hcomp, hG, map_zero]
  have hdet4 : (Matrix.of fun k q : Fin 4 ↦ pderiv (Sum.inr (v4 k)) (z4 q)).det ≠ 0 := by
    let M4 : Matrix (Fin 4) (Fin 4) (MvPolynomial (τ ⊕ (σ ⊕ Unit)) K) :=
      Matrix.of fun k q ↦ pderiv (Sum.inr (v4 k)) (z4 q)
    change M4.det ≠ 0
    have hpd_ren : ∀ (s : σ) (R : MvPolynomial (τ ⊕ σ) K),
        pderiv (Sum.inr (Sum.inl s) : τ ⊕ (σ ⊕ Unit)) (rename embS R) = rename embS (pderiv (Sum.inr s) R) := by
      intro s R
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p u hp =>
        simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hp]
        cases u with
        | inl t => simp [embS]
        | inr s' =>
          by_cases h : s' = s
          · subst h; simp [embS]
          · have h1 : (Sum.inr (Sum.inl s') : τ ⊕ (σ ⊕ Unit)) ≠ Sum.inr (Sum.inl s) := fun heq ↦
              h (Sum.inl.inj (Sum.inr.inj heq))
            have h2 : (Sum.inr s' : τ ⊕ σ) ≠ Sum.inr s := fun heq ↦ h (Sum.inr.inj heq)
            simp [embS, h1, h2]
    have hpd_unit : ∀ R : MvPolynomial (τ ⊕ σ) K,
        pderiv (Sum.inr (Sum.inr ()) : τ ⊕ (σ ⊕ Unit)) (rename embS R) = 0 := by
      intro R; induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq, add_zero]
      | mul_X p u hp =>
        simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hp, mul_zero, add_zero]
        cases u <;> simp [embS]
    have hrow3 : ∀ q : Fin 4, M4 3 q = if q = 3 then 1 else 0 := by
      intro q; dsimp only [M4, Matrix.of_apply, v4, z4]
      fin_cases q <;> simp [hpd_unit, pderiv_X]
    rw [Matrix.det_succ_row M4 3, Finset.sum_eq_single (3 : Fin 4)]
    · rw [hrow3 3, ite_eq_left rfl, mul_one]
      have hsub : M4.submatrix Fin.castSucc Fin.castSucc =
          (rename embS).toRingHom.mapMatrix (Matrix.of fun k q : Fin 3 ↦ pderiv (Sum.inr (v k)) (z q)) := by
        apply Matrix.ext; intro k q
        simp only [M4, Matrix.submatrix_apply, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, v4, z4, Fin.val_castSucc, k.isLt, q.isLt, ↓reduceDIte]
        exact hpd_ren (v k) (z q)
      have hsucc3 : (3 : Fin 4).succAbove = Fin.castSucc := by funext k; fin_cases k <;> rfl
      rw [hsucc3, hsub, ← RingHom.map_det]
      have hsign : ((-1 : MvPolynomial (τ ⊕ (σ ⊕ Unit)) K) ^ ((3 : Fin 4).val + (3 : Fin 4).val)) = 1 := by norm_num
      rw [hsign, one_mul]
      have hembS : Function.Injective embS := Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩
      intro h0; exact hdet ((MvPolynomial.rename_injective embS hembS) (by rw [map_zero]; exact h0))
    · intro q _ hq3; rw [hrow3 q, ite_eq_right hq3, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hG40 := eq_zero_of_eval₂_eq_zero_of_jacobian_det_ne_zero hdet4 G4 hG4
  exact (MvPolynomial.rename_injective emb34 hemb34) (by rw [map_zero]; exact hG40)

/-- **5-line Star-Order Lemma:**
for ANY nonzero multiaffine polynomial `R` in `Fin 3 ⊕ β`, either `R(c, c, c, g) ≠ 0`
or SOME `∂_k R(c, c, c, g) ≠ 0` (`ord_ε(R(c + ε * a, g)) ≤ 1`)! -/
theorem multiaffine_star3_ord_le_one [Infinite K] {β : Type*} [DecidableEq β]
    {R : MvPolynomial (Fin 3 ⊕ β) K} (hMA : ∀ k : Fin 3, R.degreeOf (Sum.inl k) ≤ 1)
    (h0 : ∀ (c : K) (g : β → K),
      MvPolynomial.eval (Sum.elim (fun _ : Fin 3 ↦ c) g) R = 0)
    (h1 : ∀ (k : Fin 3) (c : K) (g : β → K),
      MvPolynomial.eval (Sum.elim (fun _ : Fin 3 ↦ c) g) (pderiv (Sum.inl k) R) = 0) :
    R = 0 := by
  classical
  have h1var (k : Fin 3) (x c : K) (g : β → K) :
      MvPolynomial.eval (Function.update (Sum.elim (fun _ : Fin 3 ↦ c) g) (Sum.inl k) x) R = 0 := by
    have hsp := eq_killVarBT_add_X_mul_pderiv (hMA k)
    have hupd : ∀ t : K, MvPolynomial.eval (Function.update (Sum.elim (fun _ : Fin 3 ↦ c) g) (Sum.inl k) t) R =
        MvPolynomial.eval (Function.update (Sum.elim (fun _ : Fin 3 ↦ c) g) (Sum.inl k) 0) (killVarBT (Sum.inl k) R) +
        t * MvPolynomial.eval (Sum.elim (fun _ : Fin 3 ↦ c) g) (pderiv (Sum.inl k) R) := by
      intro t
      conv_lhs => rw [hsp]
      rw [map_add, map_mul, eval_X, Function.update_self]
      congr 1
      · rw [eval_killVarBT, eval_killVarBT, Function.update_idem, Function.update_idem]
      · congr 1
        have hd0 : (pderiv (Sum.inl k) R).degreeOf (Sum.inl k) = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA k)
        have hsp2 := eq_killVarBT_add_X_mul_pderiv (show (pderiv (Sum.inl k) R).degreeOf (Sum.inl k) ≤ 1 by omega)
        have hp2 : pderiv (Sum.inl k) (pderiv (Sum.inl k) R) = 0 := by
          ext m; rw [coeff_pderiv]
          have : (pderiv (Sum.inl k) R).coeff (m + Finsupp.single (Sum.inl k) 1) = 0 := by
            by_contra hne
            have hle := (monomial_le_degreeOf (Sum.inl k) (mem_support_iff.mpr hne)).trans hd0.le
            simp at hle
          rw [this, zero_mul]; rfl
        rw [hp2, mul_zero, add_zero] at hsp2
        conv_lhs => rw [hsp2]
        conv_rhs => rw [hsp2]
        rw [eval_killVarBT, eval_killVarBT, Function.update_idem]
    have hc0 := hupd c
    have hupdc : Function.update (Sum.elim (fun _ : Fin 3 ↦ c) g) (Sum.inl k) c = Sum.elim (fun _ ↦ c) g := by
      funext u; cases u with
      | inl j => by_cases hj : j = k <;> simp [hj]
      | inr b => simp
    rw [hupdc, h0 c g, h1 k c g, mul_zero, add_zero] at hc0
    rw [hupd x, ← hc0, h1 k c g, mul_zero, add_zero]
  refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
  let g : β → K := fun b ↦ f (Sum.inr b)
  let ev (x₀ x₁ x₂ : K) : K := MvPolynomial.eval (Sum.elim ![x₀, x₁, x₂] g) R
  let R3 : MvPolynomial (Fin 3) K := eval₂ C (Sum.elim X (fun b ↦ C (g b))) R
  have hR3_ev (x₀ x₁ x₂ : K) : MvPolynomial.eval ![x₀, x₁, x₂] R3 = ev x₀ x₁ x₂ := by
    dsimp only [R3, ev]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval ![x₀, x₁, x₂]).comp C = RingHom.id K := by ext a; simp
    rw [hid]; change MvPolynomial.eval _ R = _
    refine congrArg (fun h ↦ MvPolynomial.eval h R) (funext fun u ↦ ?_)
    cases u with
    | inl k => fin_cases k <;> simp
    | inr b => simp
  have hR3_MA (k : Fin 3) : R3.degreeOf k ≤ 1 := by
    dsimp only [R3]; rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
    have hne := mem_support_iff.mp hm; rw [R.as_sum, eval₂_sum, coeff_sum] at hne
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine (monomial_le_degreeOf k (mem_support_iff.mpr hcs)).trans ?_
    rw [eval₂_monomial]; refine (degreeOf_mul_le k _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    have hle_sum : ∀ t : Finset (Fin 3 ⊕ β),
        (∏ u ∈ t, (Sum.elim (X : Fin 3 → MvPolynomial (Fin 3) K) (fun b ↦ C (g b)) u) ^ s u).degreeOf k ≤
        ∑ u ∈ t, if u = Sum.inl k then s u else 0 := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert a w ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine (degreeOf_mul_le k _ _).trans (add_le_add ?_ ih)
        cases a with
        | inl j =>
          by_cases hj : j = k
          · subst hj; simp only [Sum.elim_inl, ↓reduceIte]
            have hpow : ∀ n : ℕ, ((X j : MvPolynomial (Fin 3) K) ^ n).degreeOf j ≤ n := by
              intro n; induction n with
              | zero => simp
              | succ r ihr => rw [pow_succ]; exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp)
            exact hpow (s (Sum.inl j))
          · simp only [Sum.elim_inl, show (Sum.inl j : Fin 3 ⊕ β) ≠ Sum.inl k from fun h ↦ hj (Sum.inl.inj h), ↓reduceIte]
            have hpow : ∀ n : ℕ, ((X j : MvPolynomial (Fin 3) K) ^ n).degreeOf k = 0 := by
              intro n; induction n with
              | zero => simp
              | succ r ihr =>
                rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by
                  rw [ihr, degreeOf_X, ite_eq_right (Ne.symm hj)]))
            exact (hpow (s (Sum.inl j))).le
        | inr b =>
          have hne_bk : (Sum.inr b : Fin 3 ⊕ β) ≠ Sum.inl k := by intro h; cases h
          simp only [Sum.elim_inr, hne_bk, ↓reduceIte]
          rw [← map_pow, degreeOf_C]
    refine (hle_sum s.support).trans ?_
    by_cases hmem : Sum.inl k ∈ s.support
    · rw [Finset.sum_eq_single (Sum.inl k)]
      · rw [ite_eq_left rfl]; exact (monomial_le_degreeOf (Sum.inl k) hs).trans (hMA k)
      · intro u _ hu; rw [ite_eq_right hu]
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]; · omega
      intro u hu; rw [ite_eq_right (show u ≠ Sum.inl k from fun h ↦ hmem (h ▸ hu))]
  have h1v0 (x c : K) : MvPolynomial.eval ![x, c, c] R3 = 0 := by
    rw [hR3_ev]; dsimp only [ev]
    refine (congrArg (fun h ↦ MvPolynomial.eval h R) (funext fun u ↦ ?_)).trans (h1var 0 x c g)
    cases u with
    | inl j => fin_cases j <;> simp
    | inr b => simp
  have h1v1 (y c : K) : MvPolynomial.eval ![c, y, c] R3 = 0 := by
    rw [hR3_ev]; dsimp only [ev]
    refine (congrArg (fun h ↦ MvPolynomial.eval h R) (funext fun u ↦ ?_)).trans (h1var 1 y c g)
    cases u with
    | inl j => fin_cases j <;> simp
    | inr b => simp
  have h1v2 (z c : K) : MvPolynomial.eval ![c, c, z] R3 = 0 := by
    rw [hR3_ev]; dsimp only [ev]
    refine (congrArg (fun h ↦ MvPolynomial.eval h R) (funext fun u ↦ ?_)).trans (h1var 2 z c g)
    cases u with
    | inl j => fin_cases j <;> simp
    | inr b => simp
  let c000 := R3.coeff 0
  let c100 := R3.coeff (Finsupp.single 0 1)
  let c010 := R3.coeff (Finsupp.single 1 1)
  let c001 := R3.coeff (Finsupp.single 2 1)
  let c110 := R3.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let c101 := R3.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)
  let c011 := R3.coeff (Finsupp.single 1 1 + Finsupp.single 2 1)
  let c111 := R3.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1)
  have hR3_exp (x₀ x₁ x₂ : K) : MvPolynomial.eval ![x₀, x₁, x₂] R3 =
      c000 + c100 * x₀ + c010 * x₁ + c001 * x₂ +
      c110 * (x₀ * x₁) + c101 * (x₀ * x₂) + c011 * (x₁ * x₂) + c111 * (x₀ * x₁ * x₂) := by
    let b000 : Fin 3 →₀ ℕ := 0
    let b100 : Fin 3 →₀ ℕ := Finsupp.single 0 1
    let b010 : Fin 3 →₀ ℕ := Finsupp.single 1 1
    let b001 : Fin 3 →₀ ℕ := Finsupp.single 2 1
    let b110 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let b101 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
    let b011 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
    let b111 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    have hsub : R3.support ⊆ {b000, b100, b010, b001, b110, b101, b011, b111} := by
      intro m hm
      have h0 : m 0 = 0 ∨ m 0 = 1 := by have := (monomial_le_degreeOf 0 hm).trans (hR3_MA 0); omega
      have h1' : m 1 = 0 ∨ m 1 = 1 := by have := (monomial_le_degreeOf 1 hm).trans (hR3_MA 1); omega
      have h2 : m 2 = 0 ∨ m 2 = 1 := by have := (monomial_le_degreeOf 2 hm).trans (hR3_MA 2); omega
      rcases h0 with h0 | h0 <;> rcases h1' with h1' | h1' <;> rcases h2 with h2 | h2 <;>
        simp only [Finset.mem_insert, Finset.mem_singleton]
      · left; ext q; fin_cases q <;> simp [b000, h0, h1', h2]
      · right; right; right; left; ext q; fin_cases q <;> simp [b001, h0, h1', h2]
      · right; right; left; ext q; fin_cases q <;> simp [b010, h0, h1', h2]
      · right; right; right; right; right; right; left; ext q; fin_cases q <;> simp [b011, h0, h1', h2]
      · right; left; ext q; fin_cases q <;> simp [b100, h0, h1', h2]
      · right; right; right; right; right; left; ext q; fin_cases q <;> simp [b101, h0, h1', h2]
      · right; right; right; right; left; ext q; fin_cases q <;> simp [b110, h0, h1', h2]
      · right; right; right; right; right; right; right; ext q; fin_cases q <;> simp [b111, h0, h1', h2]
    have hne_f : ∀ a b : Fin 3 →₀ ℕ, (a 0, a 1, a 2) ≠ (b 0, b 1, b 2) → a ≠ b :=
      fun a b h heq ↦ h (by rw [heq])
    conv_lhs => rw [R3.as_sum]
    rw [map_sum, Finset.sum_subset hsub (fun m _ hm ↦ by simp [notMem_support_iff.mp hm])]
    have h1 : b000 ∉ ({b100, b010, b001, b110, b101, b011, b111} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h | h | h | h) <;>
        exact hne_f _ _ (by simp [b000, b100, b010, b001, b110, b101, b011, b111]) h
    have h2 : b100 ∉ ({b010, b001, b110, b101, b011, b111} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h | h | h) <;>
        exact hne_f _ _ (by simp [b100, b010, b001, b110, b101, b011, b111]) h
    have h3 : b010 ∉ ({b001, b110, b101, b011, b111} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h | h) <;>
        exact hne_f _ _ (by simp [b010, b001, b110, b101, b011, b111]) h
    have h4 : b001 ∉ ({b110, b101, b011, b111} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h) <;>
        exact hne_f _ _ (by simp [b001, b110, b101, b011, b111]) h
    have h5 : b110 ∉ ({b101, b011, b111} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;>
        exact hne_f _ _ (by simp [b110, b101, b011, b111]) h
    have h6 : b101 ∉ ({b011, b111} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;>
        exact hne_f _ _ (by simp [b101, b011, b111]) h
    have h7 : b011 ∉ ({b111} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_singleton]; intro h
      exact hne_f _ _ (by simp [b011, b111]) h
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_insert h4,
      Finset.sum_insert h5, Finset.sum_insert h6, Finset.sum_insert h7, Finset.sum_singleton]
    simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    dsimp only [c000, c100, c010, c001, c110, c101, c011, c111, b000, b100, b010, b001, b110, b101, b011, b111]
    simp; ring
  have e000 := h1v0 0 0; rw [hR3_exp] at e000
  have e100 := h1v0 1 0; rw [hR3_exp] at e100
  have e010 := h1v1 1 0; rw [hR3_exp] at e010
  have e001 := h1v2 1 0; rw [hR3_exp] at e001
  have e011 := h1v0 0 1; rw [hR3_exp] at e011
  have e101 := h1v1 0 1; rw [hR3_exp] at e101
  have e110 := h1v2 0 1; rw [hR3_exp] at e110
  have e111 := h1v0 1 1; rw [hR3_exp] at e111
  have h1_eq : c000 = 0 := by linear_combination e000
  have h2_eq : c100 = 0 := by linear_combination e100 - e000
  have h3_eq : c010 = 0 := by linear_combination e010 - e000
  have h4_eq : c001 = 0 := by linear_combination e001 - e000
  have h5_eq : c011 = 0 := by linear_combination e011 - e010 - e001 + e000
  have h6_eq : c101 = 0 := by linear_combination e101 - e100 - e001 + e000
  have h7_eq : c110 = 0 := by linear_combination e110 - e100 - e010 + e000
  have h8_eq : c111 = 0 := by linear_combination e111 - e011 - e101 - e110 + e100 + e010 + e001 - e000
  have hf_eq : MvPolynomial.eval f R = MvPolynomial.eval ![f (Sum.inl 0), f (Sum.inl 1), f (Sum.inl 2)] R3 := by
    rw [hR3_ev]; dsimp only [ev, g]
    refine congrArg (fun h ↦ MvPolynomial.eval h R) (funext fun u ↦ ?_)
    cases u with
    | inl k => fin_cases k <;> rfl
    | inr b => rfl
  rw [hf_eq, hR3_exp, h1_eq, h2_eq, h3_eq, h4_eq, h5_eq, h6_eq, h7_eq, h8_eq]
  ring

/-! ## 2. Core Algebraic Kill for `H1 + H2 + H3` (`A₀(up_dz(j)) * U(i) = A₀(up_dz(i)) * U(j) ⇒ F₀ = 0`) -/

/-- 25-variable evaluation of `P₀ : MvPolynomial Var14P K` on `lower_j` (uses `upEdge5 j p` directly,
matching `shiftP14` which applies `pair4Comp` to `vertexToPair4 v`). -/
noncomputable def zPoly14 (P₀ : MvPolynomial Var14P K) (j : Fin 5) : MvPolynomial Var25H3 K :=
  eval₂ C (fun u : Var14P ↦ match u with
    | Sum.inl (Sum.inl q) => X (Sum.inl (Sum.inl (j.succAbove q)))
    | Sum.inl (Sum.inr p) => X (Sum.inr (upEdge5 j p))
    | Sum.inr q => X (Sum.inl (Sum.inr (starEdge5 j q)))) P₀

/-- 25-variable evaluation of `F₀ : MvPolynomial (Var10Base ⊕ Fin 4) K` on `upper_i`. -/
noncomputable def upperPoly14 (P₀ : MvPolynomial Var14P K) (F₀ : MvPolynomial (Var10Base ⊕ Fin 4) K) (i : Fin 5) :
    MvPolynomial Var25H3 K :=
  eval₂ C (fun u : Var10Base ⊕ Fin 4 ↦ match u with
    | Sum.inl (Sum.inl q) => X (Sum.inr (starEdge5 i q))
    | Sum.inl (Sum.inr p) => X (Sum.inl (Sum.inr (upEdge5 i p)))
    | Sum.inr q => zPoly14 P₀ (i.succAbove q)) F₀

/-- Whether `Pair4` edge `p` touches vertex `v₀ : Fin 4` in `K_4`. -/
def touchesStar (v₀ : Fin 4) (p : Pair4) : Bool :=
  p.val.1 == v₀ || p.val.2 == v₀

/-- The 3 `Pair4` edges touching vertex `v₀ : Fin 4` in `K_4`, indexed by `Fin 3`. -/
def starPair4 (v₀ : Fin 4) (k : Fin 3) : Pair4 :=
  let other : Fin 4 := v₀.succAbove k
  if h : v₀ < other then ⟨(v₀, other), h⟩
  else ⟨(other, v₀), lt_of_le_of_ne (not_lt.mp h) (Fin.succAbove_ne v₀ k)⟩

/-- Star-collapse map on `Var25H3`: sets all 4 edges of `starEdge5 j` to `c := X (Sum.inr (starEdge5 j 0))`. -/
noncomputable def starCollapseSub (j : Fin 5) : Var25H3 → MvPolynomial Var25H3 K := fun u ↦
  match u with
  | Sum.inl v => X (Sum.inl v)
  | Sum.inr e => if inStar5 j e then X (Sum.inr (starEdge5 j 0)) else X (Sum.inr e)

/-- Collapse the 3 `Pair4` edges touching `v₀` in `P₀ : MvPolynomial Var14P K` to `X (Sum.inl ())` (`c`). -/
noncomputable def collapseStarP14 (v₀ : Fin 4) (P₀ : MvPolynomial Var14P K) : MvPolynomial (Unit ⊕ Var14P) K :=
  eval₂ C (fun u : Var14P ↦ match u with
    | Sum.inl (Sum.inl q) => X (Sum.inr (Sum.inl (Sum.inl q)))
    | Sum.inl (Sum.inr p) => if touchesStar v₀ p then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p)))
    | Sum.inr q => X (Sum.inr (Sum.inr q))) P₀

private theorem inStar5_upEdge5_iff_touchesStar (j m : Fin 5) (hjm : j ≠ m) (p : Pair4) :
    inStar5 j (upEdge5 m p) = touchesStar (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) p := by
  revert j m hjm p; decide

private theorem eval₂_starCollapse_zPoly14 (P₀ : MvPolynomial Var14P K) (j m : Fin 5) :
    eval₂ C (starCollapseSub j) (zPoly14 P₀ m) =
      eval₂ C (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => X (Sum.inl (Sum.inl (m.succAbove q)))
        | Sum.inl (Sum.inr p) =>
            if inStar5 j (upEdge5 m p) then X (Sum.inr (starEdge5 j 0)) else X (Sum.inr (upEdge5 m p))
        | Sum.inr q => X (Sum.inl (Sum.inr (starEdge5 m q)))) P₀ := by
  unfold zPoly14; rw [eval₂_C_eval₂_C]; congr 1; funext u
  rcases u with (q | p) | q <;> simp [starCollapseSub]

private theorem eval₂_starCollapse_zPoly14_eq_collapse (P₀ : MvPolynomial Var14P K) (j m : Fin 5) (hjm : j ≠ m) :
    eval₂ C (starCollapseSub j) (zPoly14 P₀ m) =
      eval₂ C (fun u : Unit ⊕ Var14P ↦ match u with
        | Sum.inl () => X (Sum.inr (starEdge5 j 0))
        | Sum.inr (Sum.inl (Sum.inl q)) => X (Sum.inl (Sum.inl (m.succAbove q)))
        | Sum.inr (Sum.inl (Sum.inr p)) => X (Sum.inr (upEdge5 m p))
        | Sum.inr (Sum.inr q) => X (Sum.inl (Sum.inr (starEdge5 m q))))
        (collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) P₀) := by
  rw [eval₂_starCollapse_zPoly14]; unfold collapseStarP14; rw [eval₂_C_eval₂_C]
  congr 1; funext u; rcases u with (q | p) | q
  · simp
  · simp only [inStar5_upEdge5_iff_touchesStar j m hjm p]; split_ifs <;> simp
  · simp

private theorem eval₂_starCollapse_zPoly14_self (P₀ : MvPolynomial Var14P K) (j : Fin 5) :
    eval₂ C (starCollapseSub j) (zPoly14 P₀ j) = zPoly14 P₀ j := by
  rw [eval₂_starCollapse_zPoly14]; unfold zPoly14; congr 1; funext u
  rcases u with (q | p) | q
  · rfl
  · have hno : inStar5 j (upEdge5 j p) = false := by revert j p; decide
    simp [hno]
  · rfl

/-- Embed `P₀` with `star(v₀)` collapsed to `c := dy(starEdge5 j 0)` into `MvPolynomial Var25H3 K` on face `m ≠ j`. -/
noncomputable def zCollPoly (j m : Fin 5) (R : MvPolynomial (Unit ⊕ Var14P) K) : MvPolynomial Var25H3 K :=
  eval₂ C (fun u : Unit ⊕ Var14P ↦ match u with
    | Sum.inl () => X (Sum.inr (starEdge5 j 0))
    | Sum.inr (Sum.inl (Sum.inl q)) => X (Sum.inl (Sum.inl (m.succAbove q)))
    | Sum.inr (Sum.inl (Sum.inr p)) => X (Sum.inr (upEdge5 m p))
    | Sum.inr (Sum.inr q) => X (Sum.inl (Sum.inr (starEdge5 m q)))) R

/-- `zCollPoly j m` is injective on ANY polynomial `R` that doesn't use `touchesStar (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j)`! -/
private theorem zCollPoly_ne_zero_of_no_touch {j m : Fin 5} (hjm : j ≠ m)
    {R : MvPolynomial (Unit ⊕ Var14P) K}
    (hno_touch : ∀ p : Pair4, touchesStar (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) p = true →
      R.degreeOf (Sum.inr (Sum.inl (Sum.inr p))) = 0)
    (hne : R ≠ 0) :
    zCollPoly j m R ≠ 0 := by
  let v₀ := _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j
  let emb : Unit ⊕ Var14P → Var25H3 := fun u ↦ match u with
    | Sum.inl () => Sum.inr (starEdge5 j 0)
    | Sum.inr (Sum.inl (Sum.inl q)) => Sum.inl (Sum.inl (m.succAbove q))
    | Sum.inr (Sum.inl (Sum.inr p)) => Sum.inr (upEdge5 m p)
    | Sum.inr (Sum.inr q) => Sum.inl (Sum.inr (starEdge5 m q))
  have hinj_good : ∀ u₁ u₂ : Unit ⊕ Var14P,
      (∀ p, u₁ = Sum.inr (Sum.inl (Sum.inr p)) → touchesStar v₀ p = false) →
      (∀ p, u₂ = Sum.inr (Sum.inl (Sum.inr p)) → touchesStar v₀ p = false) →
      emb u₁ = emb u₂ → u₁ = u₂ := by
    intro u₁ u₂ h1 h2 heq
    rcases u₁ with ⟨⟩ | ((q₁ | p₁) | q₁) <;> rcases u₂ with ⟨⟩ | ((q₂ | p₂) | q₂)
    · rfl
    · cases heq
    · have hst := congrArg (inStar5 j) (Sum.inr.inj heq)
      have ht1 : inStar5 j (starEdge5 j 0) = true := (by decide : ∀ j' : Fin 5, inStar5 j' (starEdge5 j' 0) = true) j
      have ht2 : inStar5 j (upEdge5 m p₂) = false := by
        rw [inStar5_upEdge5_iff_touchesStar j m hjm p₂]; exact h2 p₂ rfl
      rw [ht1, ht2] at hst; cases hst
    · cases heq
    · cases heq
    · exact congrArg (fun q ↦ Sum.inr (Sum.inl (Sum.inl q))) (m.succAbove_right_injective (Sum.inl.inj (Sum.inl.inj heq)))
    · cases heq
    · cases heq
    · have hst := congrArg (inStar5 j) (Sum.inr.inj heq)
      have ht1 : inStar5 j (upEdge5 m p₁) = false := by
        rw [inStar5_upEdge5_iff_touchesStar j m hjm p₁]; exact h1 p₁ rfl
      have ht2 : inStar5 j (starEdge5 j 0) = true := (by decide : ∀ j' : Fin 5, inStar5 j' (starEdge5 j' 0) = true) j
      rw [ht1, ht2] at hst; cases hst
    · cases heq
    · exact congrArg (fun p ↦ Sum.inr (Sum.inl (Sum.inr p)))
        ((by decide : ∀ m' : Fin 5, Function.Injective (upEdge5 m')) m (Sum.inr.inj heq))
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · exact congrArg (fun q ↦ Sum.inr (Sum.inr q))
        ((by decide : ∀ m' : Fin 5, Function.Injective (starEdge5 m')) m (Sum.inr.inj (Sum.inl.inj heq)))
  intro h0
  obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.mpr hne
  have hs_good : ∀ s ∈ R.support, ∀ u ∈ s.support,
      ∀ p, u = Sum.inr (Sum.inl (Sum.inr p)) → touchesStar v₀ p = false := by
    intro s hs u hu p hup; subst hup
    cases ht : touchesStar v₀ p with
    | false => rfl
    | true =>
      have hle := (monomial_le_degreeOf _ hs).trans (hno_touch p ht).le
      exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hu)
  have hzc_eq : zCollPoly j m R = rename emb R := by
    unfold zCollPoly; rw [rename_eq_eval₂_C]
    congr 1; funext u; rcases u with ⟨⟩ | ((q | p) | q) <;> rfl
  rw [hzc_eq] at h0
  have hc0 := congrArg (fun Q : MvPolynomial Var25H3 K ↦ Q.coeff (Finsupp.mapDomain emb s₀)) h0
  rw [AddMonoidAlgebra.coeff_zero] at hc0
  conv_lhs at hc0 => rw [R.as_sum]
  rw [map_sum, coeff_sum, Finset.sum_eq_single s₀] at hc0
  · rw [rename_monomial, coeff_monomial, ite_eq_left rfl] at hc0
    exact mem_support_iff.mp hs₀ hc0
  · intro s hs hss0
    rw [rename_monomial, coeff_monomial, ite_eq_right]
    intro heq; apply hss0
    ext u
    by_cases hbad : ∃ p, u = Sum.inr (Sum.inl (Sum.inr p)) ∧ touchesStar v₀ p = true
    · obtain ⟨p, rfl, hp⟩ := hbad
      have h1 : s (Sum.inr (Sum.inl (Sum.inr p))) = 0 :=
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hs).trans (hno_touch p hp).le)
      have h2 : s₀ (Sum.inr (Sum.inl (Sum.inr p))) = 0 :=
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hs₀).trans (hno_touch p hp).le)
      rw [h1, h2]
    · push Not at hbad
      have hu_good : ∀ p, u = Sum.inr (Sum.inl (Sum.inr p)) → touchesStar v₀ p = false := by
        intro p hup; cases ht : touchesStar v₀ p with
        | false => rfl
        | true => exact absurd ht (hbad p hup)
      have happly := congrArg (fun d : Var25H3 →₀ ℕ ↦ d (emb u)) heq
      have hmd (t : (Unit ⊕ Var14P) →₀ ℕ) (ht : t ∈ R.support) :
          Finsupp.mapDomain emb t (emb u) = t u := by
        rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
        simp only [Finsupp.single_apply]
        trans (if emb u = emb u then t u else 0)
        · refine Finset.sum_eq_single u (fun w hw hwu ↦ ?_) (fun hnu ↦ ?_)
          · rw [ite_eq_right (fun heq' ↦ hwu (hinj_good w u (hs_good t ht w hw) hu_good heq'))]
          · rw [Finsupp.notMem_support_iff.mp hnu, ite_self]
        · simp
      rw [hmd s hs, hmd s₀ hs₀] at happly; exact happly
  · intro h; exact absurd hs₀ h

private theorem collapseStarP14_no_touch (v₀ : Fin 4) (P₀ : MvPolynomial Var14P K) (p : Pair4)
    (hp : touchesStar v₀ p = true) :
    (collapseStarP14 v₀ P₀).degreeOf (Sum.inr (Sum.inl (Sum.inr p))) = 0 := by
  unfold collapseStarP14; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
  have hne' := mem_support_iff.mp hs; rw [P₀.as_sum, eval₂_sum, coeff_sum] at hne'
  obtain ⟨t, _, hct⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  refine (monomial_le_degreeOf _ (mem_support_iff.mpr hct)).trans ?_
  rw [eval₂_monomial]; refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  have h0 : ∀ fs : Finset Var14P, (∏ u ∈ fs, (match u with
      | Sum.inl (Sum.inl q) => (X (Sum.inr (Sum.inl (Sum.inl q))) : MvPolynomial (Unit ⊕ Var14P) K)
      | Sum.inl (Sum.inr p') => if touchesStar v₀ p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))
      | Sum.inr q => X (Sum.inr (Sum.inr q))) ^ t u).degreeOf (Sum.inr (Sum.inl (Sum.inr p))) = 0 := by
    intro fs; induction fs using Finset.induction_on with
    | empty => simp
    | insert a w ha ih =>
      rw [Finset.prod_insert ha]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
      have hb : (match a with
          | Sum.inl (Sum.inl q) => (X (Sum.inr (Sum.inl (Sum.inl q))) : MvPolynomial (Unit ⊕ Var14P) K)
          | Sum.inl (Sum.inr p') => if touchesStar v₀ p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))
          | Sum.inr q => X (Sum.inr (Sum.inr q))).degreeOf (Sum.inr (Sum.inl (Sum.inr p))) = 0 := by
        rcases a with (q | p') | q
        · simp [degreeOf_X]
        · by_cases htp : touchesStar v₀ p' = true
          · simp [htp, degreeOf_X]
          · have hne_p : p' ≠ p := fun heq ↦ htp (heq ▸ hp)
            simp [htp, degreeOf_X, hne_p.symm]
        · simp [degreeOf_X]
      have hpow : ∀ n : ℕ, ((match a with
          | Sum.inl (Sum.inl q) => (X (Sum.inr (Sum.inl (Sum.inl q))) : MvPolynomial (Unit ⊕ Var14P) K)
          | Sum.inl (Sum.inr p') => if touchesStar v₀ p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))
          | Sum.inr q => X (Sum.inr (Sum.inr q))) ^ n).degreeOf (Sum.inr (Sum.inl (Sum.inr p))) = 0 := by
        intro n; induction n with
        | zero => simp
        | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, hb]))
      rw [hpow (t a), ih]
  exact (h0 t.support).le

private theorem zCollPoly_ne_zero_of_collapse {j m : Fin 5} (hjm : j ≠ m)
    {P₀ : MvPolynomial Var14P K} (hne : collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) P₀ ≠ 0) :
    zCollPoly j m (collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) P₀) ≠ 0 :=
  zCollPoly_ne_zero_of_no_touch hjm (collapseStarP14_no_touch (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) P₀) hne

/-- **4-face Jacobian Kill Wrapper on `starCollapseSub j` (`Var25H3`):**
given `j ≠ i`, any 4 `Z`-polynomials `z : Fin 4 → MvPolynomial Var25H3 K`, and 4 variables `v : Fin 4 → Var25H3`
that are **DISJOINT** from the 10 collapsed base variables of face `i` (`star_dy_collapsed(i)` and `up_dz(i)`),
if `(Matrix.of fun k q ↦ pderiv (v k) (z q)).det ≠ 0` and `G` vanishes at `(base_i, z)`, then `G = 0`! -/
private theorem kill_G_of_4x4_det_ne_zero [CharZero K] (j i : Fin 5) (hji : j ≠ i)
    {z : Fin 4 → MvPolynomial Var25H3 K} {v : Fin 4 → Var25H3}
    (hv_priv : ∀ (k : Fin 4) (u : Var10Base),
      v k ≠ match u with
        | Sum.inl q => if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then Sum.inr (starEdge5 j 0) else Sum.inr (starEdge5 i q)
        | Sum.inr p => Sum.inl (Sum.inr (upEdge5 i p)))
    (hdet : (Matrix.of fun k q : Fin 4 ↦ pderiv (v k) (z q)).det ≠ 0)
    (G : MvPolynomial (Var10Base ⊕ Fin 4) K)
    (hG : eval₂ C (fun u : Var10Base ⊕ Fin 4 ↦ match u with
      | Sum.inl (Sum.inl q) =>
          if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then X (Sum.inr (starEdge5 j 0)) else X (Sum.inr (starEdge5 i q))
      | Sum.inl (Sum.inr p) => X (Sum.inl (Sum.inr (upEdge5 i p)))
      | Sum.inr q => z q) G = 0) :
    G = 0 := by
  classical
  let baseVar : Var10Base → Var25H3 := fun u ↦ match u with
    | Sum.inl q => if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then Sum.inr (starEdge5 j 0) else Sum.inr (starEdge5 i q)
    | Sum.inr p => Sum.inl (Sum.inr (upEdge5 i p))
  have hbase_inj : Function.Injective baseVar := by
    have hall : ∀ (j' i' : Fin 5), j' ≠ i' →
        Function.Injective (fun u : Var10Base ↦ match u with
          | Sum.inl q => (if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i' j' then Sum.inr (starEdge5 j' 0) else Sum.inr (starEdge5 i' q) : Var25H3)
          | Sum.inr p => Sum.inl (Sum.inr (upEdge5 i' p))) := by decide
    exact hall j i hji
  let Priv := {w : Var25H3 // w ∉ Set.range baseVar}
  let split : Var10Base ⊕ Priv → Var25H3 := Sum.elim baseVar Subtype.val
  have hsplit_bij : Function.Bijective split := by
    refine ⟨?_, ?_⟩
    · rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
      · exact congrArg Sum.inl (hbase_inj h)
      · exact absurd ⟨a, h⟩ hb
      · exact absurd ⟨b, h.symm⟩ ha
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro w
      by_cases hw : w ∈ Set.range baseVar
      · obtain ⟨u, rfl⟩ := hw; exact ⟨Sum.inl u, rfl⟩
      · exact ⟨Sum.inr ⟨w, hw⟩, rfl⟩
  let e : Var10Base ⊕ Priv ≃ Var25H3 := Equiv.ofBijective split hsplit_bij
  let z' : Fin 4 → MvPolynomial (Var10Base ⊕ Priv) K := fun q ↦ rename e.symm (z q)
  let v' : Fin 4 → Priv := fun k ↦ ⟨v k, by rintro ⟨u, hu⟩; exact hv_priv k u hu.symm⟩
  have hev' : ∀ k : Fin 4, e (Sum.inr (v' k)) = v k := fun _ ↦ rfl
  have hpd_e (k q : Fin 4) : pderiv (Sum.inr (v' k)) (z' q) = rename e.symm (pderiv (v k) (z q)) := by
    dsimp only [z']
    have hgen : ∀ R : MvPolynomial Var25H3 K, pderiv (Sum.inr (v' k)) (rename e.symm R) = rename e.symm (pderiv (v k) R) := by
      intro R; induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p w hp =>
        simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hp]
        by_cases hw : w = v k
        · subst hw; rw [← hev' k, e.symm_apply_apply]; simp
        · have hw' : e.symm w ≠ Sum.inr (v' k) := fun h ↦ hw (by rw [← e.apply_symm_apply w, h, hev'])
          simp [hw, hw']
    exact hgen (z q)
  have hdet' : (Matrix.of fun k q : Fin 4 ↦ pderiv (Sum.inr (v' k)) (z' q)).det ≠ 0 := by
    have hM : (Matrix.of fun k q : Fin 4 ↦ pderiv (Sum.inr (v' k)) (z' q)) =
        (rename e.symm).toRingHom.mapMatrix (Matrix.of fun k q : Fin 4 ↦ pderiv (v k) (z q)) := by
      apply Matrix.ext; intro k q; simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; exact hpd_e k q
    rw [hM, ← RingHom.map_det]
    intro h0; exact hdet ((MvPolynomial.rename_injective e.symm e.symm.injective) (by rw [map_zero]; exact h0))
  have hG' : eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z') G = 0 := by
    have hren := congrArg (rename e.symm) hG
    rw [map_zero] at hren
    have hren_eq : rename e.symm (eval₂ C (fun u : Var10Base ⊕ Fin 4 ↦ match u with
        | Sum.inl (Sum.inl q) => if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then X (Sum.inr (starEdge5 j 0)) else X (Sum.inr (starEdge5 i q))
        | Sum.inl (Sum.inr p) => X (Sum.inl (Sum.inr (upEdge5 i p)))
        | Sum.inr q => z q) G) = eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z') G := by
      rw [rename_eq_eval₂_C, eval₂_C_eval₂_C]; congr 1; funext u
      rcases u with (q | p) | q
      · simp only [Sum.elim_inl]
        have hba : e (Sum.inl (Sum.inl q)) =
            (if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then Sum.inr (starEdge5 j 0) else Sum.inr (starEdge5 i q)) := rfl
        split_ifs with hq
        · rw [ite_eq_left hq] at hba; rw [eval₂_X, ← hba, e.symm_apply_apply]
        · rw [ite_eq_right hq] at hba; rw [eval₂_X, ← hba, e.symm_apply_apply]
      · simp only [Sum.elim_inl, eval₂_X]
        have hba : e (Sum.inl (Sum.inr p)) = Sum.inl (Sum.inr (upEdge5 i p)) := rfl
        rw [← hba, e.symm_apply_apply]
      · simp only [Sum.elim_inr, z', rename_eq_eval₂_C]
    rw [← hren_eq]; exact hren
  exact eq_zero_of_eval₂_eq_zero_of_jacobian_det_ne_zero hdet' G hG'

/-- **3-face Jacobian Kill Wrapper on `Var29 = Var25H3 ⊕ Fin 4` (for `δ = 1`):** -/
private theorem kill_G_of_3x3_det_ne_zero [CharZero K] (j i : Fin 5) (hji : j ≠ i)
    {z : Fin 3 → MvPolynomial Var29 K} {v : Fin 3 → Var29}
    (hv_priv : ∀ (k : Fin 3) (u : Var10Base),
      v k ≠ Sum.inl (match u with
        | Sum.inl q => if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then Sum.inr (starEdge5 j 0) else Sum.inr (starEdge5 i q)
        | Sum.inr p => Sum.inl (Sum.inr (upEdge5 i p))))
    (hdet : (Matrix.of fun k q : Fin 3 ↦ pderiv (v k) (z q)).det ≠ 0)
    (G : MvPolynomial (Var10Base ⊕ Fin 3) K)
    (hG : eval₂ C (fun u : Var10Base ⊕ Fin 3 ↦ match u with
      | Sum.inl (Sum.inl q) =>
          if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then X (Sum.inl (Sum.inr (starEdge5 j 0))) else X (Sum.inl (Sum.inr (starEdge5 i q)))
      | Sum.inl (Sum.inr p) => X (Sum.inl (Sum.inl (Sum.inr (upEdge5 i p))))
      | Sum.inr q => z q) G = 0) :
    G = 0 := by
  classical
  let baseVar : Var10Base → Var29 := fun u ↦ Sum.inl (match u with
    | Sum.inl q => if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then Sum.inr (starEdge5 j 0) else Sum.inr (starEdge5 i q)
    | Sum.inr p => Sum.inl (Sum.inr (upEdge5 i p)))
  have hbase_inj : Function.Injective baseVar := by
    have hall : ∀ (j' i' : Fin 5), j' ≠ i' →
        Function.Injective (fun u : Var10Base ↦ match u with
          | Sum.inl q => (if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i' j' then Sum.inr (starEdge5 j' 0) else Sum.inr (starEdge5 i' q) : Var25H3)
          | Sum.inr p => Sum.inl (Sum.inr (upEdge5 i' p))) := by decide
    intro a b h; exact hall j i hji (Sum.inl.inj h)
  let Priv := {w : Var29 // w ∉ Set.range baseVar}
  let split : Var10Base ⊕ Priv → Var29 := Sum.elim baseVar Subtype.val
  have hsplit_bij : Function.Bijective split := by
    refine ⟨?_, ?_⟩
    · rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
      · exact congrArg Sum.inl (hbase_inj h)
      · exact absurd ⟨a, h⟩ hb
      · exact absurd ⟨b, h.symm⟩ ha
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro w
      by_cases hw : w ∈ Set.range baseVar
      · obtain ⟨u, rfl⟩ := hw; exact ⟨Sum.inl u, rfl⟩
      · exact ⟨Sum.inr ⟨w, hw⟩, rfl⟩
  let e : Var10Base ⊕ Priv ≃ Var29 := Equiv.ofBijective split hsplit_bij
  let z' : Fin 3 → MvPolynomial (Var10Base ⊕ Priv) K := fun q ↦ rename e.symm (z q)
  let v' : Fin 3 → Priv := fun k ↦ ⟨v k, by rintro ⟨u, hu⟩; exact hv_priv k u hu.symm⟩
  have hev' : ∀ k : Fin 3, e (Sum.inr (v' k)) = v k := fun _ ↦ rfl
  have hpd_e (k q : Fin 3) : pderiv (Sum.inr (v' k)) (z' q) = rename e.symm (pderiv (v k) (z q)) := by
    dsimp only [z']
    have hgen : ∀ R : MvPolynomial Var29 K, pderiv (Sum.inr (v' k)) (rename e.symm R) = rename e.symm (pderiv (v k) R) := by
      intro R; induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p w hp =>
        simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hp]
        by_cases hw : w = v k
        · subst hw; rw [← hev' k, e.symm_apply_apply]; simp
        · have hw' : e.symm w ≠ Sum.inr (v' k) := fun h ↦ hw (by rw [← e.apply_symm_apply w, h, hev'])
          simp [hw, hw']
    exact hgen (z q)
  have hdet' : (Matrix.of fun k q : Fin 3 ↦ pderiv (Sum.inr (v' k)) (z' q)).det ≠ 0 := by
    have hM : (Matrix.of fun k q : Fin 3 ↦ pderiv (Sum.inr (v' k)) (z' q)) =
        (rename e.symm).toRingHom.mapMatrix (Matrix.of fun k q : Fin 3 ↦ pderiv (v k) (z q)) := by
      apply Matrix.ext; intro k q; simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; exact hpd_e k q
    rw [hM, ← RingHom.map_det]
    intro h0; exact hdet ((MvPolynomial.rename_injective e.symm e.symm.injective) (by rw [map_zero]; exact h0))
  have hG' : eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z') G = 0 := by
    have hren := congrArg (rename e.symm) hG
    rw [map_zero] at hren
    have hren_eq : rename e.symm (eval₂ C (fun u : Var10Base ⊕ Fin 3 ↦ match u with
        | Sum.inl (Sum.inl q) =>
            if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then X (Sum.inl (Sum.inr (starEdge5 j 0))) else X (Sum.inl (Sum.inr (starEdge5 i q)))
        | Sum.inl (Sum.inr p) => X (Sum.inl (Sum.inl (Sum.inr (upEdge5 i p))))
        | Sum.inr q => z q) G) = eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z') G := by
      rw [rename_eq_eval₂_C, eval₂_C_eval₂_C]; congr 1; funext u
      rcases u with (q | p) | q
      · simp only [Sum.elim_inl]
        have hba : e (Sum.inl (Sum.inl q)) =
            Sum.inl (if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then Sum.inr (starEdge5 j 0) else Sum.inr (starEdge5 i q)) := rfl
        split_ifs with hq
        · rw [ite_eq_left hq] at hba; rw [eval₂_X, ← hba, e.symm_apply_apply]
        · rw [ite_eq_right hq] at hba; rw [eval₂_X, ← hba, e.symm_apply_apply]
      · simp only [Sum.elim_inl, eval₂_X]
        have hba : e (Sum.inl (Sum.inr p)) = Sum.inl (Sum.inl (Sum.inr (upEdge5 i p))) := rfl
        rw [← hba, e.symm_apply_apply]
      · simp only [Sum.elim_inr, z', rename_eq_eval₂_C]
    rw [← hren_eq]; exact hren
  exact eq_zero_of_eval₂_eq_zero_of_jacobian3_det_ne_zero hdet' G hG'

/-! ### Determinant & Partial Derivative Helpers for `kill_F0_of_A0_cross_eq_H123` -/

private theorem det3_ne_zero_of_diag {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix (Fin 3) (Fin 3) R)
    (hzero : ∀ k q : Fin 3, k ≠ q → M k q = 0)
    (hdiag : ∀ k : Fin 3, M k k ≠ 0) : M.det ≠ 0 := by
  have hM : M = Matrix.diagonal (fun k ↦ M k k) := by
    apply Matrix.ext; intro k q
    by_cases h : k = q
    · subst h; simp
    · simp [h, hzero k q h]
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hdiag k

private theorem det4_ne_zero_of_diag {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix (Fin 4) (Fin 4) R)
    (hzero : ∀ k q : Fin 4, k ≠ q → M k q = 0)
    (hdiag : ∀ k : Fin 4, M k k ≠ 0) : M.det ≠ 0 := by
  have hM : M = Matrix.diagonal (fun k ↦ M k k) := by
    apply Matrix.ext; intro k q
    by_cases h : k = q
    · subst h; simp
    · simp [h, hzero k q h]
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hdiag k

private theorem det3_ne_zero_of_col2_block {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix (Fin 3) (Fin 3) R)
    (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0)
    (h00 : M 0 0 ≠ 0) (h11 : M 1 1 ≠ 0) (h22 : M 2 2 ≠ 0) : M.det ≠ 0 := by
  rw [Matrix.det_fin_three]; simp [h01, h10, h02, h12]
  exact ⟨⟨h00, h11⟩, h22⟩

private theorem det4_ne_zero_of_col0_upper {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix (Fin 4) (Fin 4) R)
    (hcol0 : ∀ k : Fin 4, k ≠ 0 → M k 0 = 0)
    (hsub : ∀ k q : Fin 3, k ≠ q → M k.succ q.succ = 0)
    (hdiag : ∀ k : Fin 4, M k k ≠ 0) : M.det ≠ 0 := by
  rw [Matrix.det_succ_column M 0, Finset.sum_eq_single (0 : Fin 4)]
  · have hsucc0 : (0 : Fin 4).succAbove = Fin.succ := by funext k; fin_cases k <;> rfl
    rw [hsucc0]; simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
    refine mul_ne_zero (hdiag 0) (det3_ne_zero_of_diag _ (fun k q hkq ↦ ?_) (fun k ↦ ?_))
    · exact hsub k q hkq
    · exact hdiag k.succ
  · intro k _ hk0; rw [hcol0 k hk0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem det4_ne_zero_of_row0_upper {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix (Fin 4) (Fin 4) R)
    (hrow0 : ∀ q : Fin 4, q ≠ 0 → M 0 q = 0)
    (hsub : ∀ k q : Fin 3, k ≠ q → M k.succ q.succ = 0)
    (hdiag : ∀ k : Fin 4, M k k ≠ 0) : M.det ≠ 0 := by
  rw [Matrix.det_succ_row M 0, Finset.sum_eq_single (0 : Fin 4)]
  · have hsucc0 : (0 : Fin 4).succAbove = Fin.succ := by funext k; fin_cases k <;> rfl
    rw [hsucc0]; simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
    refine mul_ne_zero (hdiag 0) (det3_ne_zero_of_diag _ (fun k q hkq ↦ ?_) (fun k ↦ ?_))
    · exact hsub k q hkq
    · exact hdiag k.succ
  · intro q _ hq0; rw [hrow0 q hq0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem det4_ne_zero_of_col3_lower {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix (Fin 4) (Fin 4) R)
    (hcol3 : ∀ k : Fin 4, k ≠ 3 → M k 3 = 0)
    (hsub : ∀ k q : Fin 3, k ≠ q → M k.castSucc q.castSucc = 0)
    (hdiag : ∀ k : Fin 4, M k k ≠ 0) : M.det ≠ 0 := by
  rw [Matrix.det_succ_column M 3, Finset.sum_eq_single (3 : Fin 4)]
  · have hsucc3 : (3 : Fin 4).succAbove = Fin.castSucc := by funext k; fin_cases k <;> rfl
    rw [hsucc3]
    have hsign : ((-1 : R) ^ ((3 : Fin 4).val + (3 : Fin 4).val)) = 1 := by norm_num
    rw [hsign, one_mul]
    refine mul_ne_zero (hdiag 3) (det3_ne_zero_of_diag _ (fun k q hkq ↦ ?_) (fun k ↦ ?_))
    · exact hsub k q hkq
    · exact hdiag k.castSucc
  · intro k _ hk3; rw [hcol3 k hk3, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem zPoly14_ne_zero {P₀ : MvPolynomial Var14P K} (hne : P₀ ≠ 0) (j : Fin 5) :
    zPoly14 P₀ j ≠ 0 := by
  let emb : Var14P → Var25H3 := fun u ↦ match u with
    | Sum.inl (Sum.inl q) => Sum.inl (Sum.inl (j.succAbove q))
    | Sum.inl (Sum.inr p) => Sum.inr (upEdge5 j p)
    | Sum.inr q => Sum.inl (Sum.inr (starEdge5 j q))
  have hinj : Function.Injective emb := by
    intro a b h
    rcases a with (q₁ | p₁) | q₁ <;> rcases b with (q₂ | p₂) | q₂
    · exact congrArg (fun q ↦ Sum.inl (Sum.inl q)) (j.succAbove_right_injective (Sum.inl.inj (Sum.inl.inj h)))
    · cases h
    · cases h
    · cases h
    · exact congrArg (fun p ↦ Sum.inl (Sum.inr p))
        ((by decide : ∀ j' : Fin 5, Function.Injective (upEdge5 j')) j (Sum.inr.inj h))
    · cases h
    · cases h
    · cases h
    · exact congrArg Sum.inr
        ((by decide : ∀ j' : Fin 5, Function.Injective (starEdge5 j')) j (Sum.inr.inj (Sum.inl.inj h)))
  have heq : zPoly14 P₀ j = rename emb P₀ := by
    unfold zPoly14; rw [rename_eq_eval₂_C]; congr 1; funext u; rcases u with (q | p) | q <;> rfl
  rw [heq]; intro h0; exact hne ((MvPolynomial.rename_injective emb hinj) (by rw [map_zero]; exact h0))

private theorem pderiv_zPoly14_dz (P₀ : MvPolynomial Var14P K) (j : Fin 5) (e : Edge5) :
    pderiv (Sum.inl (Sum.inr e) : Var25H3) (zPoly14 P₀ j) =
      if h : ∃ q : Fin 4, starEdge5 j q = e then zPoly14 (pderiv (Sum.inr (Classical.choose h)) P₀) j else 0 := by
  induction P₀ using MvPolynomial.induction_on with
  | C a => simp [zPoly14]
  | add p q hp hq =>
    simp only [zPoly14, eval₂_add, map_add] at hp hq ⊢
    rw [hp, hq]; split_ifs <;> simp
  | mul_X p u hp =>
    simp only [zPoly14, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at hp ⊢
    rw [hp]
    split_ifs with h
    · let q₀ : Fin 4 := Classical.choose h
      have hq₀ : starEdge5 j q₀ = e := Classical.choose_spec h
      have hinj : Function.Injective (starEdge5 j) :=
        (by decide : ∀ j' : Fin 5, Function.Injective (starEdge5 j')) j
      rcases u with (r | r) | r
      · simp [pderiv_X]
      · simp [pderiv_X]
      · by_cases hr : r = q₀
        · subst hr; simp [pderiv_X, Pi.single_apply, q₀, hq₀]
        · have hne_e : starEdge5 j r ≠ e := fun heq ↦ hr (hinj (heq.trans hq₀.symm))
          have hne_q : (Sum.inr r : Var14P) ≠ Sum.inr (Classical.choose h) := fun heq ↦ hr (Sum.inr.inj heq)
          simp [pderiv_X, Pi.single_apply, hne_e, hne_q]
    · push Not at h
      rcases u with (r | r) | r <;> simp [pderiv_X, h]

private theorem pderiv_zPoly14_dz_eq (P₀ : MvPolynomial Var14P K) (j : Fin 5) (q : Fin 4) :
    pderiv (Sum.inl (Sum.inr (starEdge5 j q)) : Var25H3) (zPoly14 P₀ j) =
      zPoly14 (pderiv (Sum.inr q) P₀) j := by
  rw [pderiv_zPoly14_dz]
  have hex : ∃ q' : Fin 4, starEdge5 j q' = starEdge5 j q := ⟨q, rfl⟩
  rw [dite_eq_left hex]
  have hinj : Function.Injective (starEdge5 j) :=
    (by decide : ∀ j' : Fin 5, Function.Injective (starEdge5 j')) j
  rw [hinj (Classical.choose_spec hex)]

private theorem pderiv_zPoly14_dz_zero (P₀ : MvPolynomial Var14P K) (j : Fin 5) (e : Edge5)
    (hno : ∀ q : Fin 4, starEdge5 j q ≠ e) :
    pderiv (Sum.inl (Sum.inr e) : Var25H3) (zPoly14 P₀ j) = 0 := by
  rw [pderiv_zPoly14_dz, dite_eq_right (by push Not; exact hno)]

private theorem pderiv_zPoly14_dx_eq (P₀ : MvPolynomial Var14P K) (j : Fin 5) (r : Fin 4) :
    pderiv (Sum.inl (Sum.inl (j.succAbove r)) : Var25H3) (zPoly14 P₀ j) =
      zPoly14 (pderiv (Sum.inl (Sum.inl r)) P₀) j := by
  induction P₀ using MvPolynomial.induction_on with
  | C a => simp [zPoly14]
  | add p q hp hq => simp only [zPoly14, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p u hp =>
    simp only [zPoly14, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at hp ⊢
    rw [hp]
    rcases u with (q | q) | q
    · by_cases hq : q = r
      · subst hq; simp [pderiv_X]
      · have hne : j.succAbove q ≠ j.succAbove r := fun heq ↦ hq (j.succAbove_right_injective heq)
        simp [pderiv_X, hq, hne]
    · simp [pderiv_X]
    · simp [pderiv_X]

private theorem pderiv_zCollPoly_dz_eq (j m : Fin 5) (q : Fin 4) (R : MvPolynomial (Unit ⊕ Var14P) K) :
    pderiv (Sum.inl (Sum.inr (starEdge5 m q)) : Var25H3) (zCollPoly j m R) =
      zCollPoly j m (pderiv (Sum.inr (Sum.inr q)) R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [zCollPoly]
  | add p q' hp hq => simp only [zCollPoly, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p u hp =>
    simp only [zCollPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at hp ⊢
    rw [hp]
    rcases u with ⟨⟩ | ((r | r) | r)
    · simp [pderiv_X]
    · simp [pderiv_X]
    · simp [pderiv_X]
    · by_cases hr : r = q
      · subst hr; simp [pderiv_X]
      · have hne : starEdge5 m r ≠ starEdge5 m q := fun heq ↦
          hr ((by decide : ∀ m' : Fin 5, Function.Injective (starEdge5 m')) m heq)
        simp [pderiv_X, hr, hne]

private theorem pderiv_zCollPoly_dz_zero (j m : Fin 5) (e : Edge5) (hno : ∀ q : Fin 4, starEdge5 m q ≠ e)
    (R : MvPolynomial (Unit ⊕ Var14P) K) :
    pderiv (Sum.inl (Sum.inr e) : Var25H3) (zCollPoly j m R) = 0 := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [zCollPoly]
  | add p q hp hq => simp only [zCollPoly, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq, add_zero]
  | mul_X p u hp =>
    simp only [zCollPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at hp ⊢
    rw [hp, mul_zero, add_zero]
    rcases u with ⟨⟩ | ((r | r) | r) <;> simp [pderiv_X, hno]

private theorem pderiv_zCollPoly_dx_eq (j m : Fin 5) (r : Fin 4) (R : MvPolynomial (Unit ⊕ Var14P) K) :
    pderiv (Sum.inl (Sum.inl (m.succAbove r)) : Var25H3) (zCollPoly j m R) =
      zCollPoly j m (pderiv (Sum.inr (Sum.inl (Sum.inl r))) R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [zCollPoly]
  | add p q hp hq => simp only [zCollPoly, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p u hp =>
    simp only [zCollPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at hp ⊢
    rw [hp]
    rcases u with ⟨⟩ | ((q | q) | q)
    · simp [pderiv_X]
    · by_cases hq : q = r
      · subst hq; simp [pderiv_X]
      · have hne : m.succAbove q ≠ m.succAbove r := fun heq ↦ hq (m.succAbove_right_injective heq)
        simp [pderiv_X, hq, hne]
    · simp [pderiv_X]
    · simp [pderiv_X]

private theorem pderiv_zCollPoly_dy_eq (j m : Fin 5) (hjm : j ≠ m) (p : Pair4)
    (hp : touchesStar (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) p = false) (R : MvPolynomial (Unit ⊕ Var14P) K) :
    pderiv (Sum.inr (upEdge5 m p) : Var25H3) (zCollPoly j m R) =
      zCollPoly j m (pderiv (Sum.inr (Sum.inl (Sum.inr p))) R) := by
  have hne_st0 : starEdge5 j 0 ≠ upEdge5 m p := by
    intro heq
    have h1 : inStar5 j (starEdge5 j 0) = true := (by decide : ∀ j' : Fin 5, inStar5 j' (starEdge5 j' 0) = true) j
    have h2 : inStar5 j (upEdge5 m p) = false := by rw [inStar5_upEdge5_iff_touchesStar j m hjm p, hp]
    rw [heq, h2] at h1; cases h1
  induction R using MvPolynomial.induction_on with
  | C a => simp [zCollPoly]
  | add p' q' hp' hq' => simp only [zCollPoly, eval₂_add, map_add] at hp' hq' ⊢; rw [hp', hq']
  | mul_X p' u hp' =>
    simp only [zCollPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at hp' ⊢
    rw [hp']
    rcases u with ⟨⟩ | ((q | p2) | q)
    · simp [pderiv_X, hne_st0]
    · simp [pderiv_X]
    · by_cases hpp : p2 = p
      · subst hpp; simp [pderiv_X]
      · have hne : upEdge5 m p2 ≠ upEdge5 m p := fun heq ↦
          hpp ((by decide : ∀ m' : Fin 5, Function.Injective (upEdge5 m')) m heq)
        simp [pderiv_X, hpp, hne]
    · simp [pderiv_X]

private theorem pderiv_zCollPoly_dy_zero (j m : Fin 5) (e : Edge5) (he_nst : inStar5 j e = false)
    (hno : ∀ p : Pair4, upEdge5 m p ≠ e) (R : MvPolynomial (Unit ⊕ Var14P) K) :
    pderiv (Sum.inr e : Var25H3) (zCollPoly j m R) = 0 := by
  have hne_st0 : starEdge5 j 0 ≠ e := by
    intro heq; subst heq
    have h1 : inStar5 j (starEdge5 j 0) = true := (by decide : ∀ j' : Fin 5, inStar5 j' (starEdge5 j' 0) = true) j
    rw [h1] at he_nst; cases he_nst
  induction R using MvPolynomial.induction_on with
  | C a => simp [zCollPoly]
  | add p' q' hp' hq' => simp only [zCollPoly, eval₂_add, map_add] at hp' hq' ⊢; rw [hp', hq', add_zero]
  | mul_X p' u hp' =>
    simp only [zCollPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at hp' ⊢
    rw [hp', mul_zero, add_zero]
    rcases u with ⟨⟩ | ((q | p2) | q) <;> simp [pderiv_X, hne_st0, hno]

private theorem pderiv_collapseStarP14_dz (v₀ : Fin 4) (q : Fin 4) (P₀ : MvPolynomial Var14P K) :
    pderiv (Sum.inr (Sum.inr q)) (collapseStarP14 v₀ P₀) = collapseStarP14 v₀ (pderiv (Sum.inr q) P₀) := by
  induction P₀ using MvPolynomial.induction_on with
  | C a => simp [collapseStarP14]
  | add p q' hp hq => simp only [collapseStarP14, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p u hp =>
    simp only [collapseStarP14, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at hp ⊢
    rw [hp]
    rcases u with (r | r) | r
    · simp [pderiv_X]
    · dsimp only; split_ifs with ht <;> simp [ht, pderiv_X, eval₂_mul, eval₂_X]
    · by_cases hr : r = q
      · subst hr; simp [pderiv_X]
      · simp [pderiv_X, hr]

private theorem pderiv_collapseStarP14_dx (v₀ : Fin 4) (r : Fin 4) (P₀ : MvPolynomial Var14P K) :
    pderiv (Sum.inr (Sum.inl (Sum.inl r))) (collapseStarP14 v₀ P₀) =
      collapseStarP14 v₀ (pderiv (Sum.inl (Sum.inl r)) P₀) := by
  induction P₀ using MvPolynomial.induction_on with
  | C a => simp [collapseStarP14]
  | add p q' hp hq => simp only [collapseStarP14, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p u hp =>
    simp only [collapseStarP14, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at hp ⊢
    rw [hp]
    rcases u with (q | q) | q
    · by_cases hq : q = r
      · subst hq; simp [pderiv_X]
      · simp [pderiv_X, hq]
    · dsimp only; split_ifs with ht <;> simp [ht, pderiv_X, eval₂_mul, eval₂_X]
    · simp [pderiv_X]

private theorem pderiv_collapseStarP14_dy_no_touch (v₀ : Fin 4) (p : Pair4) (hp : touchesStar v₀ p = false)
    (P₀ : MvPolynomial Var14P K) :
    pderiv (Sum.inr (Sum.inl (Sum.inr p))) (collapseStarP14 v₀ P₀) =
      collapseStarP14 v₀ (pderiv (Sum.inl (Sum.inr p)) P₀) := by
  induction P₀ using MvPolynomial.induction_on with
  | C a => simp [collapseStarP14]
  | add p' q' hp' hq' => simp only [collapseStarP14, eval₂_add, map_add] at hp' hq' ⊢; rw [hp', hq']
  | mul_X p' u hp' =>
    simp only [collapseStarP14, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at hp' ⊢
    rw [hp']
    rcases u with (q | p2) | q
    · simp [pderiv_X]
    · by_cases hpp : p2 = p
      · subst hpp; simp [hp, pderiv_X]
      · dsimp only; split_ifs with ht <;> simp [ht, pderiv_X, hpp, eval₂_mul, eval₂_X]
    · simp [pderiv_X]

private theorem exists_pderiv_dx_ne_zero_of_P0 [Infinite K] {P₀ : MvPolynomial Var14P K}
    (hP₀_ne : P₀ ≠ 0) (hP₀_MA : IsMA P₀)
    (hP₀_c1 : ∀ (c : K) (dy : Pair4 → K) (dz : Fin 4 → K),
      MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => dy p | Sum.inr q => dz q) P₀ = 0) :
    ∃ r : Fin 4, pderiv (Sum.inl (Sum.inl r)) P₀ ≠ 0 := by
  by_contra hall; push Not at hall
  have hdeg0 (r : Fin 4) : P₀.degreeOf (Sum.inl (Sum.inl r)) = 0 := by
    have hsp := eq_killVarBT_add_X_mul_pderiv (hP₀_MA (Sum.inl (Sum.inl r)))
    rw [hall r, mul_zero, add_zero] at hsp; rw [hsp, degreeOf_killVarBT_self]
  apply hP₀_ne; refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
  have heq : MvPolynomial.eval f P₀ = MvPolynomial.eval (fun u : Var14P ↦ match u with
      | Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr p) => f (Sum.inl (Sum.inr p))
      | Sum.inr q => f (Sum.inr q)) P₀ := by
    rw [P₀.as_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rcases u with (r | p) | q
    · have hm0 : m (Sum.inl (Sum.inl r)) = 0 :=
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (hdeg0 r).le)
      simp [hm0]
    · rfl
    · rfl
  rw [heq]; exact hP₀_c1 0 _ _

private theorem exists_pderiv_dx_ne_zero_of_collapse [Infinite K] (v₀ : Fin 4)
    {P₀ : MvPolynomial Var14P K} (hP₀_MA : IsMA P₀)
    (hP₀_c1 : ∀ (c : K) (dy : Pair4 → K) (dz : Fin 4 → K),
      MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => dy p | Sum.inr q => dz q) P₀ = 0)
    (hne : collapseStarP14 v₀ P₀ ≠ 0) :
    ∃ r : Fin 4, pderiv (Sum.inr (Sum.inl (Sum.inl r))) (collapseStarP14 v₀ P₀) ≠ 0 := by
  by_contra hall; push Not at hall
  have hMA_c (r : Fin 4) : (collapseStarP14 v₀ P₀).degreeOf (Sum.inr (Sum.inl (Sum.inl r))) ≤ 1 := by
    unfold collapseStarP14; rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
    have hne' := mem_support_iff.mp hs; rw [P₀.as_sum, eval₂_sum, coeff_sum] at hne'
    obtain ⟨t, ht, hct⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    refine (monomial_le_degreeOf _ (mem_support_iff.mpr hct)).trans ?_
    rw [eval₂_monomial]; refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    have hle : ∀ fs : Finset Var14P, (∏ u ∈ fs, (match u with
        | Sum.inl (Sum.inl q) => (X (Sum.inr (Sum.inl (Sum.inl q))) : MvPolynomial (Unit ⊕ Var14P) K)
        | Sum.inl (Sum.inr p') => if touchesStar v₀ p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))
        | Sum.inr q => X (Sum.inr (Sum.inr q))) ^ t u).degreeOf (Sum.inr (Sum.inl (Sum.inl r))) ≤
        ∑ u ∈ fs, if u = Sum.inl (Sum.inl r) then t u else 0 := by
      intro fs; induction fs using Finset.induction_on with
      | empty => simp
      | insert a w ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine (degreeOf_mul_le _ _ _).trans (add_le_add ?_ ih)
        rcases a with (q | p') | q
        · by_cases hq : q = r
          · subst hq; simp only [↓reduceIte]
            have hpow : ∀ n : ℕ, ((X (Sum.inr (Sum.inl (Sum.inl q))) : MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf
                (Sum.inr (Sum.inl (Sum.inl q))) ≤ n := by
              intro n; induction n with
              | zero => simp
              | succ k ihk => rw [pow_succ]; exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp)
            exact hpow (t (Sum.inl (Sum.inl q)))
          · have hne_u : (Sum.inl (Sum.inl q) : Var14P) ≠ Sum.inl (Sum.inl r) := fun h ↦ hq (Sum.inl.inj (Sum.inl.inj h))
            simp only [hne_u, ↓reduceIte]
            have hpow : ∀ n : ℕ, ((X (Sum.inr (Sum.inl (Sum.inl q))) : MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf
                (Sum.inr (Sum.inl (Sum.inl r))) = 0 := by
              intro n; induction n with
              | zero => simp
              | succ k ihk =>
                rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by
                  rw [ihk, degreeOf_X, ite_eq_right (fun h ↦ hq (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))).symm)]))
            exact (hpow (t (Sum.inl (Sum.inl q)))).le
        · have hne_u : (Sum.inl (Sum.inr p') : Var14P) ≠ Sum.inl (Sum.inl r) := by intro h; cases h
          simp only [hne_u, ↓reduceIte]
          have hb : ((if touchesStar v₀ p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))) :
              MvPolynomial (Unit ⊕ Var14P) K).degreeOf (Sum.inr (Sum.inl (Sum.inl r))) = 0 := by
            split_ifs <;> simp [degreeOf_X]
          have hpow : ∀ n : ℕ, (((if touchesStar v₀ p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))) :
              MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf (Sum.inr (Sum.inl (Sum.inl r))) = 0 := by
            intro n; induction n with
            | zero => simp
            | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, hb]))
          exact (hpow (t (Sum.inl (Sum.inr p')))).le
        · have hne_u : (Sum.inr q : Var14P) ≠ Sum.inl (Sum.inl r) := by intro h; cases h
          simp only [hne_u, ↓reduceIte]
          have hpow : ∀ n : ℕ, ((X (Sum.inr (Sum.inr q)) : MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf
              (Sum.inr (Sum.inl (Sum.inl r))) = 0 := by
            intro n; induction n with
            | zero => simp
            | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, degreeOf_X]; simp))
          exact (hpow (t (Sum.inr q))).le
    refine (hle t.support).trans ?_
    by_cases hmem : Sum.inl (Sum.inl r) ∈ t.support
    · rw [Finset.sum_eq_single (Sum.inl (Sum.inl r))]
      · rw [ite_eq_left rfl]; exact (monomial_le_degreeOf _ ht).trans (hP₀_MA _)
      · intro u _ hu; rw [ite_eq_right hu]
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]; · omega
      intro u hu; rw [ite_eq_right (show u ≠ Sum.inl (Sum.inl r) from fun h ↦ hmem (h ▸ hu))]
  have hdeg0 (r : Fin 4) : (collapseStarP14 v₀ P₀).degreeOf (Sum.inr (Sum.inl (Sum.inl r))) = 0 := by
    have hsp := eq_killVarBT_add_X_mul_pderiv (hMA_c r)
    rw [hall r, mul_zero, add_zero] at hsp; rw [hsp, degreeOf_killVarBT_self]
  apply hne; refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
  let f' : Unit ⊕ Var14P → K := fun u ↦ match u with
      | Sum.inl () => f (Sum.inl ())
      | Sum.inr (Sum.inl (Sum.inl _)) => 0
      | Sum.inr (Sum.inl (Sum.inr p)) => f (Sum.inr (Sum.inl (Sum.inr p)))
      | Sum.inr (Sum.inr q) => f (Sum.inr (Sum.inr q))
  have heq : MvPolynomial.eval f (collapseStarP14 v₀ P₀) = MvPolynomial.eval f' (collapseStarP14 v₀ P₀) := by
    rw [(collapseStarP14 v₀ P₀).as_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rcases u with ⟨⟩ | ((r | p) | q)
    · rfl
    · have hm0 : m (Sum.inr (Sum.inl (Sum.inl r))) = 0 :=
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (hdeg0 r).le)
      simp [hm0]
    · rfl
    · rfl
  rw [heq]; unfold collapseStarP14; rw [eval_eval₂]
  have hid : (MvPolynomial.eval f').comp C = RingHom.id K := by ext a; simp
  rw [hid]; change MvPolynomial.eval _ P₀ = 0
  have hfn : (fun u : Var14P ↦ MvPolynomial.eval f' (match u with
      | Sum.inl (Sum.inl q) => X (Sum.inr (Sum.inl (Sum.inl q)))
      | Sum.inl (Sum.inr p) => if touchesStar v₀ p then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p)))
      | Sum.inr q => X (Sum.inr (Sum.inr q)))) =
      (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr p) => if touchesStar v₀ p then f (Sum.inl ()) else f (Sum.inr (Sum.inl (Sum.inr p)))
        | Sum.inr q => f (Sum.inr (Sum.inr q))) := by
    funext u; rcases u with (q | p) | q
    · simp [f']
    · dsimp only; split_ifs <;> simp [f']
    · simp [f']
  rw [hfn]; exact hP₀_c1 0 _ _

private theorem collapseStarP14_pderiv_starPair4_ne_zero [Infinite K] (v₀ : Fin 4)
    {R : MvPolynomial Var14P K} (hMA : IsMA R) (hR_ne : R ≠ 0) (hcoll0 : collapseStarP14 v₀ R = 0) :
    ∃ k : Fin 3, collapseStarP14 v₀ (pderiv (Sum.inl (Sum.inr (starPair4 v₀ k))) R) ≠ 0 := by
  classical
  by_contra hall; push Not at hall
  -- Reindex `Var14P` into `Fin 3 ⊕ Rest` where `Fin 3` are the 3 `starPair4 v₀ k` edges!
  let isStar : Var14P → Bool := fun u ↦ match u with
    | Sum.inl (Sum.inr p) => touchesStar v₀ p
    | _ => false
  let Rest := {u : Var14P // isStar u = false}
  have hstar_inj : Function.Injective (starPair4 v₀) :=
    (by decide : ∀ v₀' : Fin 4, Function.Injective (starPair4 v₀')) v₀
  have hstar_touch : ∀ k : Fin 3, touchesStar v₀ (starPair4 v₀ k) = true :=
    (by decide : ∀ (v₀' : Fin 4) (k : Fin 3), touchesStar v₀' (starPair4 v₀' k) = true) v₀
  have hstar_surj : ∀ p : Pair4, touchesStar v₀ p = true → ∃ k : Fin 3, starPair4 v₀ k = p :=
    (by decide : ∀ (v₀' : Fin 4) (p : Pair4), touchesStar v₀' p = true → ∃ k : Fin 3, starPair4 v₀' k = p) v₀
  let split : Fin 3 ⊕ Rest → Var14P := fun u ↦ match u with
    | Sum.inl k => Sum.inl (Sum.inr (starPair4 v₀ k))
    | Sum.inr ⟨w, _⟩ => w
  have hsplit_bij : Function.Bijective split := by
    refine ⟨?_, ?_⟩
    · rintro (k₁ | ⟨w₁, hw₁⟩) (k₂ | ⟨w₂, hw₂⟩) h
      · exact congrArg Sum.inl (hstar_inj (Sum.inr.inj (Sum.inl.inj h)))
      · dsimp [split] at h; subst h; simp [isStar, hstar_touch] at hw₂
      · dsimp [split] at h; subst h; simp [isStar, hstar_touch] at hw₁
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro w
      cases hst : isStar w with
      | false => exact ⟨Sum.inr ⟨w, hst⟩, rfl⟩
      | true =>
        rcases w with (q | p) | q
        · simp [isStar] at hst
        · obtain ⟨k, hk⟩ := hstar_surj p hst
          exact ⟨Sum.inl k, by simp [split, hk]⟩
        · simp [isStar] at hst
  let e : Fin 3 ⊕ Rest ≃ Var14P := Equiv.ofBijective split hsplit_bij
  let R' : MvPolynomial (Fin 3 ⊕ Rest) K := rename e.symm R
  have hR'_MA (k : Fin 3) : R'.degreeOf (Sum.inl k) ≤ 1 := by
    dsimp only [R']; rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
    have hne' := mem_support_iff.mp hs; rw [R.as_sum, map_sum, coeff_sum] at hne'
    obtain ⟨t, ht, hct⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    rw [rename_monomial, coeff_monomial] at hct
    split_ifs at hct with hts
    · subst hts
      have he_eq : e.symm (e (Sum.inl k)) = Sum.inl k := e.symm_apply_apply _
      have he_val : e (Sum.inl k) = Sum.inl (Sum.inr (starPair4 v₀ k)) := rfl
      have harg : Finsupp.mapDomain e.symm t (Sum.inl k) = t (e (Sum.inl k)) := by
        conv_lhs => rw [← he_eq]
        rw [Finsupp.mapDomain_apply_of_injective e.symm.injective]
      rw [harg, he_val]; exact (monomial_le_degreeOf _ ht).trans (hMA _)
    · exact absurd rfl hct
  have hev_coll (T : MvPolynomial Var14P K) (hT0 : collapseStarP14 v₀ T = 0) (c : K) (g : Rest → K) :
      MvPolynomial.eval (Sum.elim (fun _ : Fin 3 ↦ c) g) (rename e.symm T) = 0 := by
    let f : Unit ⊕ Var14P → K := fun u ↦ match u with
      | Sum.inl () => c
      | Sum.inr w => if hw : isStar w = false then g ⟨w, hw⟩ else 0
    have h0 := congrArg (MvPolynomial.eval f) hT0
    rw [map_zero] at h0; unfold collapseStarP14 at h0; rw [eval_eval₂] at h0
    have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext a; simp
    rw [hid] at h0
    rw [eval_rename]; rw [← h0]
    refine congrArg (fun h ↦ MvPolynomial.eval h T) (funext fun w ↦ ?_)
    cases hst : isStar w with
    | false =>
      have hew : e.symm w = Sum.inr ⟨w, hst⟩ := by
        apply e.injective; rw [e.apply_symm_apply]; rfl
      rw [Function.comp_apply, hew, Sum.elim_inr]
      rcases w with (q | p) | q
      · simp [f, hst]
      · simp [isStar] at hst; simp [f, hst, isStar]
      · simp [f, hst]
    | true =>
      rcases w with (q | p) | q
      · simp [isStar] at hst
      · obtain ⟨k, hk⟩ := hstar_surj p hst
        have hew : e.symm (Sum.inl (Sum.inr p)) = Sum.inl k := by
          apply e.injective; rw [e.apply_symm_apply]; simp [e, split, hk]
        rw [Function.comp_apply, hew, Sum.elim_inl]
        simp [isStar] at hst; simp [f, hst]
      · simp [isStar] at hst
  have hpd_e (k : Fin 3) : pderiv (Sum.inl k) R' = rename e.symm (pderiv (Sum.inl (Sum.inr (starPair4 v₀ k))) R) := by
    dsimp only [R']
    have hgen : ∀ S : MvPolynomial Var14P K,
        pderiv (Sum.inl k) (rename e.symm S) = rename e.symm (pderiv (e (Sum.inl k)) S) := by
      intro S; induction S using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p w hp =>
        simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hp]
        by_cases hw : w = e (Sum.inl k)
        · subst hw; rw [e.symm_apply_apply]; simp
        · have hw' : e.symm w ≠ Sum.inl k := fun h ↦ hw (by rw [← e.apply_symm_apply w, h])
          simp [hw, hw']
    exact hgen R
  have hR'0 : R' = 0 := multiaffine_star3_ord_le_one hR'_MA
    (fun c g ↦ hev_coll R hcoll0 c g)
    (fun k c g ↦ by rw [hpd_e k]; exact hev_coll _ (hall k) c g)
  exact hR_ne ((MvPolynomial.rename_injective e.symm e.symm.injective) (by rw [map_zero]; exact hR'0))

/-! ### `δ = 1` Polynomial `ε`-Expansion Helpers (`starEpsSub` and `linStarZ`) -/

/-- Slot `q : Fin 4` such that `starEdge5 j q = e` (when `inStar5 j e = true`). -/
def starSlot5 (j : Fin 5) (e : Edge5) : Fin 4 :=
  if starEdge5 j 0 == e then 0
  else if starEdge5 j 1 == e then 1
  else if starEdge5 j 2 == e then 2
  else 3

private theorem starEdge5_starSlot5 (j : Fin 5) (e : Edge5) (h : inStar5 j e = true) :
    starEdge5 j (starSlot5 j e) = e := by
  revert j e h; decide

private theorem starSlot5_starEdge5 (j : Fin 5) (q : Fin 4) :
    starSlot5 j (starEdge5 j q) = q := by
  revert j q; decide

private theorem starSlot5_upEdge5_starPair4_injective (j m : Fin 5) (hjm : j ≠ m) :
    Function.Injective (fun k : Fin 3 ↦ starSlot5 j (upEdge5 m (starPair4 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) k))) := by
  revert j m hjm; decide

/-- `ε`-perturbation substitution `dy(starEdge5 j q) = c + a_q * ε` into `Polynomial (MvPolynomial Var29 K)`. -/
noncomputable def starEpsSub (j : Fin 5) : Var25H3 → Polynomial (MvPolynomial Var29 K) := fun u ↦
  match u with
  | Sum.inl v => Polynomial.C (X (Sum.inl (Sum.inl v)))
  | Sum.inr e =>
      if inStar5 j e then
        Polynomial.C (X (Sum.inl (Sum.inr (starEdge5 j 0)))) +
          Polynomial.C (X (Sum.inr (starSlot5 j e))) * Polynomial.X
      else Polynomial.C (X (Sum.inl (Sum.inr e)))

/-- Linear (`[ε^1]`) part of `eval₂ Polynomial.C (starEpsSub j) (zPoly14 P₀ m)` for `m ≠ j`. -/
noncomputable def linStarZ (j m : Fin 5) (P₀ : MvPolynomial Var14P K) : MvPolynomial Var29 K :=
  ∑ k : Fin 3,
    X (Sum.inr (starSlot5 j (upEdge5 m (starPair4 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) k)))) *
      rename Sum.inl (zCollPoly j m (collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j)
        (pderiv (Sum.inl (Sum.inr (starPair4 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) k))) P₀)))

private theorem poly_coeff_zero_mul {R : Type*} [CommRing R] (p q : Polynomial R) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]; simp

private theorem coeff_zero_eval₂_poly {σ R : Type*} [CommRing R]
    (f : σ → Polynomial R) (P : MvPolynomial σ K) (φ : K →+* R) :
    (eval₂ (Polynomial.C.comp φ) f P).coeff 0 = eval₂ φ (fun u ↦ (f u).coeff 0) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, Polynomial.coeff_add, hp, hq]
  | mul_X p u hp => simp only [eval₂_mul, eval₂_X, poly_coeff_zero_mul, hp]

private theorem coeff_one_eval₂_poly {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (f : σ → Polynomial R) (P : MvPolynomial σ K) (φ : K →+* R) :
    (eval₂ (Polynomial.C.comp φ) f P).coeff 1 =
      ∑ u : σ, (f u).coeff 1 * eval₂ φ (fun w ↦ (f w).coeff 0) (pderiv u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [eval₂_add, Polynomial.coeff_add, map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p u hp =>
    rw [eval₂_mul, eval₂_X, Polynomial.coeff_mul]
    have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hanti, Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [coeff_zero_eval₂_poly, hp]
    simp only [Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X, mul_add,
      Finset.sum_add_distrib]
    have h1 : ∑ w : σ, (f w).coeff 1 * ((f u).coeff 0 * eval₂ φ (fun x ↦ (f x).coeff 0) (pderiv w p)) =
        (∑ w : σ, (f w).coeff 1 * eval₂ φ (fun x ↦ (f x).coeff 0) (pderiv w p)) * (f u).coeff 0 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ by ring
    have h2 : ∑ w : σ, (f w).coeff 1 * (eval₂ φ (fun x ↦ (f x).coeff 0) p *
        eval₂ φ (fun x ↦ (f x).coeff 0) (pderiv w (X u))) =
        eval₂ φ (fun x ↦ (f x).coeff 0) p * (f u).coeff 1 := by
      rw [Finset.sum_eq_single u]
      · simp [pderiv_X, mul_comm]
      · intro w _ hwu; simp [pderiv_X, Pi.single_apply, Ne.symm hwu]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]

private theorem coeff_zero_starEpsSub_zPoly14 (j m : Fin 5) (hjm : j ≠ m) (P₀ : MvPolynomial Var14P K) :
    (eval₂ (Polynomial.C.comp (C : K →+* MvPolynomial Var29 K)) (starEpsSub j) (zPoly14 P₀ m)).coeff 0 =
      rename Sum.inl (zCollPoly j m (collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) P₀)) := by
  rw [coeff_zero_eval₂_poly]
  have hst : eval₂ C (fun u ↦ (starEpsSub j u).coeff 0) (zPoly14 P₀ m) =
      rename Sum.inl (eval₂ C (starCollapseSub j) (zPoly14 P₀ m)) := by
    rw [rename_eq_eval₂_C, eval₂_C_eval₂_C]
    congr 1; funext u
    cases u with
    | inl v => simp [starEpsSub, starCollapseSub]
    | inr e =>
      dsimp only [starEpsSub, starCollapseSub]
      split_ifs <;> simp
  rw [hst, eval₂_starCollapse_zPoly14_eq_collapse P₀ j m hjm]; rfl

private theorem coeff_one_starEpsSub_zPoly14 (j m : Fin 5) (hjm : j ≠ m) (P₀ : MvPolynomial Var14P K) :
    (eval₂ (Polynomial.C.comp (C : K →+* MvPolynomial Var29 K)) (starEpsSub j) (zPoly14 P₀ m)).coeff 1 =
      linStarZ j m P₀ := by
  have hev_eq : eval₂ (Polynomial.C.comp (C : K →+* MvPolynomial Var29 K)) (starEpsSub j) (zPoly14 P₀ m) =
      eval₂ (Polynomial.C.comp (C : K →+* MvPolynomial Var29 K)) (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => starEpsSub j (Sum.inl (Sum.inl (m.succAbove q)))
        | Sum.inl (Sum.inr p) => starEpsSub j (Sum.inr (upEdge5 m p))
        | Sum.inr q => starEpsSub j (Sum.inl (Sum.inr (starEdge5 m q)))) P₀ := by
    unfold zPoly14
    induction P₀ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, hp, hq]
    | mul_X p u hp => simp only [eval₂_mul, eval₂_X, hp]; rcases u with (q | p') | q <;> simp only [eval₂_X]
  rw [hev_eq, coeff_one_eval₂_poly]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hdx0 : ∑ q : Fin 4, (starEpsSub j (Sum.inl (Sum.inl (m.succAbove q)))).coeff 1 *
      eval₂ C (fun w : Var14P ↦ (match w with
        | Sum.inl (Sum.inl q') => starEpsSub j (Sum.inl (Sum.inl (m.succAbove q')))
        | Sum.inl (Sum.inr p') => starEpsSub j (Sum.inr (upEdge5 m p'))
        | Sum.inr q' => starEpsSub j (Sum.inl (Sum.inr (starEdge5 m q')))).coeff 0)
        (pderiv (Sum.inl (Sum.inl q)) P₀) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ by simp [starEpsSub]
  have hdz0 : ∑ q : Fin 4, (starEpsSub j (Sum.inl (Sum.inr (starEdge5 m q)))).coeff 1 *
      eval₂ C (fun w : Var14P ↦ (match w with
        | Sum.inl (Sum.inl q') => starEpsSub j (Sum.inl (Sum.inl (m.succAbove q')))
        | Sum.inl (Sum.inr p') => starEpsSub j (Sum.inr (upEdge5 m p'))
        | Sum.inr q' => starEpsSub j (Sum.inl (Sum.inr (starEdge5 m q')))).coeff 0)
        (pderiv (Sum.inr q) P₀) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ by simp [starEpsSub]
  dsimp only
  rw [hdx0, hdz0, zero_add, add_zero]
  have hev0 (R : MvPolynomial Var14P K) :
      eval₂ C (fun w : Var14P ↦ (match w with
        | Sum.inl (Sum.inl q) => starEpsSub j (Sum.inl (Sum.inl (m.succAbove q)))
        | Sum.inl (Sum.inr p) => starEpsSub j (Sum.inr (upEdge5 m p))
        | Sum.inr q => starEpsSub j (Sum.inl (Sum.inr (starEdge5 m q)))).coeff 0) R =
      rename Sum.inl (zCollPoly j m (collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) R)) := by
    have hz : zCollPoly j m (collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) R) =
        eval₂ C (starCollapseSub j) (zPoly14 R m) :=
      (eval₂_starCollapse_zPoly14_eq_collapse R j m hjm).symm
    rw [hz, eval₂_starCollapse_zPoly14,
      rename_eq_eval₂_C, eval₂_C_eval₂_C]
    congr 1; funext u
    rcases u with (q | p) | q
    · simp [starEpsSub]
    · dsimp only [starEpsSub]; split_ifs <;> simp
    · simp [starEpsSub]
  unfold linStarZ
  -- Match the sum over `Pair4` (where only `touchesStar v₀ p = true` has nonzero `coeff 1`) with `Fin 3` (`starPair4 v₀`)!
  let v₀ := _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j
  have hfilt : (∑ p : Pair4, (starEpsSub j (Sum.inr (upEdge5 m p))).coeff 1 *
      eval₂ C (fun w : Var14P ↦ (match w with
        | Sum.inl (Sum.inl q) => starEpsSub j (Sum.inl (Sum.inl (m.succAbove q)))
        | Sum.inl (Sum.inr p) => starEpsSub j (Sum.inr (upEdge5 m p))
        | Sum.inr q => starEpsSub j (Sum.inl (Sum.inr (starEdge5 m q)))).coeff 0)
        (pderiv (Sum.inl (Sum.inr p)) P₀)) =
      ∑ p ∈ Finset.univ.filter (fun p : Pair4 ↦ touchesStar v₀ p = true),
        X (Sum.inr (starSlot5 j (upEdge5 m p))) *
          rename Sum.inl (zCollPoly j m (collapseStarP14 v₀ (pderiv (Sum.inl (Sum.inr p)) P₀))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hev0]
    dsimp only [starEpsSub]
    rw [inStar5_upEdge5_iff_touchesStar j m hjm p]
    cases ht : touchesStar v₀ p with
    | false => simp
    | true => simp [v₀]
  rw [hfilt]
  refine (Finset.sum_bij (fun k _ ↦ starPair4 v₀ k) ?_ ?_ ?_ ?_).symm
  · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (by decide : ∀ (v₀' : Fin 4) (k' : Fin 3), touchesStar v₀' (starPair4 v₀' k') = true) v₀ k
  · intro k₁ _ k₂ _ h
    exact (by decide : ∀ v₀' : Fin 4, Function.Injective (starPair4 v₀')) v₀ h
  · intro p hp
    have htp := (Finset.mem_filter.mp hp).2
    obtain ⟨k, hk⟩ := (by decide : ∀ (v₀' : Fin 4) (p' : Pair4),
      touchesStar v₀' p' = true → ∃ k : Fin 3, starPair4 v₀' k = p') v₀ p htp
    exact ⟨k, Finset.mem_univ k, hk⟩
  · intro k _; rfl

private theorem pderiv_rename_inl (w : Var25H3) (R : MvPolynomial Var25H3 K) :
    pderiv (Sum.inl w : Var29) (rename Sum.inl R) = rename Sum.inl (pderiv w R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hp]
    by_cases h : u = w
    · subst h; simp
    · have h' : (Sum.inl u : Var29) ≠ Sum.inl w := fun heq ↦ h (Sum.inl.inj heq)
      simp [h, h']

private theorem pderiv_linStarZ_dz_eq (j m : Fin 5) (q : Fin 4) (P₀ : MvPolynomial Var14P K) :
    pderiv (Sum.inl (Sum.inl (Sum.inr (starEdge5 m q))) : Var29) (linStarZ j m P₀) =
      linStarZ j m (pderiv (Sum.inr q) P₀) := by
  unfold linStarZ; rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_apply,
    ite_eq_right (by intro h; cases h), mul_zero, add_zero,
    pderiv_rename_inl, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz, pderiv_comm_n0]

private theorem pderiv_linStarZ_dz_zero (j m : Fin 5) (e : Edge5) (hno : ∀ q : Fin 4, starEdge5 m q ≠ e)
    (P₀ : MvPolynomial Var14P K) :
    pderiv (Sum.inl (Sum.inl (Sum.inr e)) : Var29) (linStarZ j m P₀) = 0 := by
  unfold linStarZ; rw [map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_apply,
    ite_eq_right (by intro h; cases h), mul_zero, add_zero,
    pderiv_rename_inl, pderiv_zCollPoly_dz_zero j m e hno, map_zero, mul_zero]

private theorem pderiv_linStarZ_dx_eq (j m : Fin 5) (r : Fin 4) (P₀ : MvPolynomial Var14P K) :
    pderiv (Sum.inl (Sum.inl (Sum.inl (m.succAbove r))) : Var29) (linStarZ j m P₀) =
      linStarZ j m (pderiv (Sum.inl (Sum.inl r)) P₀) := by
  unfold linStarZ; rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_apply,
    ite_eq_right (by intro h; cases h), mul_zero, add_zero,
    pderiv_rename_inl, pderiv_zCollPoly_dx_eq, pderiv_collapseStarP14_dx, pderiv_comm_n0]

private theorem linStarZ_ne_zero [Infinite K] (j m : Fin 5) (hjm : j ≠ m)
    {R : MvPolynomial Var14P K} (hMA : IsMA R) (hR_ne : R ≠ 0)
    (hcoll0 : collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) R = 0) :
    linStarZ j m R ≠ 0 := by
  obtain ⟨k₀, hk₀⟩ := collapseStarP14_pderiv_starPair4_ne_zero (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) hMA hR_ne hcoll0
  intro h0
  let a₀ : Fin 4 := starSlot5 j (upEdge5 m (starPair4 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) k₀))
  have hpd := congrArg (pderiv (Sum.inr a₀ : Var29)) h0
  rw [map_zero] at hpd; unfold linStarZ at hpd; rw [map_sum] at hpd
  have hpd_inl : ∀ S : MvPolynomial Var25H3 K, pderiv (Sum.inr a₀ : Var29) (rename Sum.inl S) = 0 := by
    intro S; induction S using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
    | mul_X p u hp => simp [Derivation.leibniz, pderiv_X, hp]
  rw [Finset.sum_eq_single k₀] at hpd
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpd_inl, mul_zero, zero_add, pderiv_X,
      Pi.single_apply, ite_eq_left rfl, mul_one] at hpd
    have hz0 : zCollPoly j m (collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) (pderiv (Sum.inl (Sum.inr (starPair4 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) k₀))) R)) = 0 :=
      (MvPolynomial.rename_injective Sum.inl Sum.inl_injective) (by rw [map_zero]; exact hpd)
    exact zCollPoly_ne_zero_of_collapse hjm hk₀ hz0
  · intro k _ hkk0
    have hne_a : starSlot5 j (upEdge5 m (starPair4 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) k)) ≠ a₀ := fun heq ↦
      hkk0 (starSlot5_upEdge5_starPair4_injective j m hjm heq)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpd_inl, mul_zero, zero_add, pderiv_X,
      Pi.single_apply, ite_eq_right (fun h ↦ hne_a (Sum.inr.inj h)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Degree-`d` homogeneous polynomial `ε`-coefficient extraction for `δ = 1`. -/
private theorem coeff_eval₂_poly_homog {τ R : Type*} [DecidableEq τ] [CommRing R]
    (f : τ → Polynomial R) (g : Fin 3 → Polynomial R)
    (hg0 : ∀ r : Fin 3, (g r).coeff 0 = 0) (φ : K →+* R)
    (d : ℕ) (G : MvPolynomial (τ ⊕ Fin 3) K)
    (hhom : ∀ m ∈ G.support, ∑ r : Fin 3, m (Sum.inr r) = d) :
    (∀ n < d, (eval₂ (Polynomial.C.comp φ) (Sum.elim f g) G).coeff n = 0) ∧
    (eval₂ (Polynomial.C.comp φ) (Sum.elim f g) G).coeff d =
      eval₂ φ (Sum.elim (fun t ↦ (f t).coeff 0) (fun r ↦ (g r).coeff 1)) G := by
  have hprod_lt : ∀ (p q : Polynomial R) (a b : ℕ),
      (∀ n < a, p.coeff n = 0) → (∀ n < b, q.coeff n = 0) →
      (∀ n < a + b, (p * q).coeff n = 0) ∧ (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
    intro p q a b hp hq
    refine ⟨fun n hn ↦ ?_, ?_⟩
    · rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 < a
      · rw [hp ij.1 h1, zero_mul]
      · rw [hq ij.2 (by omega), mul_zero]
    · rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
      · intro ij hij hne
        have hsum := Finset.mem_antidiagonal.mp hij
        by_cases h1 : ij.1 < a
        · rw [hp ij.1 h1, zero_mul]
        · by_cases h2 : ij.2 < b
          · rw [hq ij.2 h2, mul_zero]
          · exact absurd (Prod.ext (by omega) (by omega)) hne
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) h
  have hpow_g (r : Fin 3) (e : ℕ) :
      (∀ n < e, ((g r) ^ e).coeff n = 0) ∧ ((g r) ^ e).coeff e = ((g r).coeff 1) ^ e := by
    induction e with
    | zero => exact ⟨fun _ hn ↦ absurd hn (Nat.not_lt_zero _), by simp⟩
    | succ k ih =>
      rw [pow_succ, pow_succ]
      have h1 : ∀ n < 1, (g r).coeff n = 0 := fun n hn ↦ by
        have h0 : n = 0 := by omega
        rw [h0]; exact hg0 r
      have hres := hprod_lt ((g r) ^ k) (g r) k 1 ih.1 h1
      exact ⟨hres.1, by rw [hres.2, ih.2]⟩
  have hmon (m : (τ ⊕ Fin 3) →₀ ℕ) (hm : ∑ r : Fin 3, m (Sum.inr r) = d) :
      (∀ n < d, (eval₂ (Polynomial.C.comp φ) (Sum.elim f g) (monomial m (G.coeff m))).coeff n = 0) ∧
      (eval₂ (Polynomial.C.comp φ) (Sum.elim f g) (monomial m (G.coeff m))).coeff d =
        eval₂ φ (Sum.elim (fun t ↦ (f t).coeff 0) (fun r ↦ (g r).coeff 1)) (monomial m (G.coeff m)) := by
    rw [eval₂_monomial, eval₂_monomial]
    let mL : τ →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    let mR : Fin 3 →₀ ℕ := m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
    have hsub : m.support ⊆ mL.support.image Sum.inl ∪ mR.support.image Sum.inr := by
      intro u hu; cases u with
      | inl t =>
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, by
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]; exact Finsupp.mem_support_iff.mp hu, rfl⟩)
      | inr r =>
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, by
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]; exact Finsupp.mem_support_iff.mp hu, rfl⟩)
    have hdisj : Disjoint (mL.support.image (Sum.inl : τ → τ ⊕ Fin 3)) (mR.support.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    have hsplit_p : (m.prod fun u e ↦ Sum.elim f g u ^ e) =
        (mL.prod fun t e ↦ f t ^ e) * (mR.prod fun r e ↦ g r ^ e) := by
      rw [Finsupp.prod, Finset.prod_subset hsub (fun u _ hu ↦ by simp [Finsupp.notMem_support_iff.mp hu]),
        Finset.prod_union hdisj,
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h), Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      rfl
    have hsplit_r : (m.prod fun u e ↦ Sum.elim (fun t ↦ (f t).coeff 0) (fun r ↦ (g r).coeff 1) u ^ e) =
        (mL.prod fun t e ↦ (f t).coeff 0 ^ e) * (mR.prod fun r e ↦ (g r).coeff 1 ^ e) := by
      rw [Finsupp.prod, Finset.prod_subset hsub (fun u _ hu ↦ by simp [Finsupp.notMem_support_iff.mp hu]),
        Finset.prod_union hdisj,
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h), Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      rfl
    have hR : (∀ n < d, (mR.prod fun r e ↦ g r ^ e).coeff n = 0) ∧
        (mR.prod fun r e ↦ g r ^ e).coeff d = (mR.prod fun r e ↦ (g r).coeff 1 ^ e) := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, Fin.prod_univ_three]
      have hd3 : mR 0 + mR 1 + mR 2 = d := by rw [← hm, Fin.sum_univ_three]; rfl
      have h01 := hprod_lt (g 0 ^ mR 0) (g 1 ^ mR 1) (mR 0) (mR 1) (hpow_g 0 (mR 0)).1 (hpow_g 1 (mR 1)).1
      have h012 := hprod_lt (g 0 ^ mR 0 * g 1 ^ mR 1) (g 2 ^ mR 2) (mR 0 + mR 1) (mR 2) h01.1 (hpow_g 2 (mR 2)).1
      rw [hd3] at h012
      exact ⟨h012.1, by rw [h012.2, h01.2, (hpow_g 0 _).2, (hpow_g 1 _).2, (hpow_g 2 _).2]⟩
    have hL0 : (mL.prod fun t e ↦ f t ^ e).coeff 0 = (mL.prod fun t e ↦ (f t).coeff 0 ^ e) := by
      rw [Finsupp.prod, Finsupp.prod]
      induction mL.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, poly_coeff_zero_mul, ih]
        congr 1
        induction mL a with
        | zero => simp
        | succ k ihk => rw [pow_succ, pow_succ, poly_coeff_zero_mul, ihk]
    rw [hsplit_p, hsplit_r, ← mul_assoc]
    simp only [RingHom.comp_apply]
    have hres := hprod_lt (Polynomial.C (φ (G.coeff m)) * (mL.prod fun t e ↦ f t ^ e)) (mR.prod fun r e ↦ g r ^ e) 0 d
      (fun _ hn ↦ absurd hn (Nat.not_lt_zero _)) hR.1
    rw [zero_add] at hres
    refine ⟨hres.1, ?_⟩
    rw [hres.2, Polynomial.coeff_C_mul, hL0, hR.2, mul_assoc]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · conv_lhs => rw [G.as_sum]
    rw [eval₂_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun m hm ↦ (hmon m (hhom m hm)).1 n hn
  · conv_lhs => rw [G.as_sum]
    conv_rhs => rw [G.as_sum]
    rw [eval₂_sum, eval₂_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun m hm ↦ (hmon m (hhom m hm)).2

set_option maxHeartbeats 800000 in
/-- **`δ = 1` Universal Kill Wrapper:** if `collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) P₀ = 0` for all `m ≠ j`,
and the 3 remaining `linStarZ` polynomials on face `i ≠ j` have a nonzero 3×3 private Jacobian, then `F₀ = 0`! -/
private theorem kill_F0_of_delta1_3x3 [CharZero K] (j i : Fin 5) (hji : j ≠ i)
    {P₀ : MvPolynomial Var14P K} (hP₀_ne : P₀ ≠ 0)
    (hcoll0 : ∀ m : Fin 5, m ≠ j → collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m j) P₀ = 0)
    {A₀ : MvPolynomial Pair4 K} (hA₀_ne : A₀ ≠ 0)
    {F₀ : MvPolynomial (Var10Base ⊕ Fin 4) K} (hF₀_MA : IsMA F₀)
    (hF₀_c1 : ∀ (c : K) (up_dz : Pair4 → K) (Z : Fin 4 → K),
      MvPolynomial.eval (fun u : Var10Base ⊕ Fin 4 ↦ match u with
        | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => up_dz p | Sum.inr q => Z q) F₀ = 0)
    {k₀ : ℕ} (hk₀_pos : 1 ≤ k₀) (hF₀_zdeg : ∀ m ∈ F₀.support, ∑ q : Fin 4, m (Sum.inr q) = k₀)
    (hcross : rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 j p))) A₀ * upperPoly14 P₀ F₀ i =
      rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 i p))) A₀ * upperPoly14 P₀ F₀ j)
    {v : Fin 3 → Var29}
    (hv_priv : ∀ (k : Fin 3) (u : Var10Base),
      v k ≠ Sum.inl (match u with
        | Sum.inl q => if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then Sum.inr (starEdge5 j 0) else Sum.inr (starEdge5 i q)
        | Sum.inr p => Sum.inl (Sum.inr (upEdge5 i p))))
    (hdet : (Matrix.of fun k q : Fin 3 ↦
      pderiv (v k) (linStarZ j (i.succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j).succAbove q)) P₀)).det ≠ 0) :
    F₀ = 0 := by
  classical
  let φ : K →+* MvPolynomial Var29 K := C
  let evP (S : MvPolynomial Var25H3 K) : Polynomial (MvPolynomial Var29 K) :=
    eval₂ (Polynomial.C.comp φ) (starEpsSub j) S
  have hevP_cross : evP (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 j p))) A₀) * evP (upperPoly14 P₀ F₀ i) =
      evP (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 i p))) A₀) * evP (upperPoly14 P₀ F₀ j) := by
    dsimp only [evP]; rw [← eval₂_mul, ← eval₂_mul, hcross]
  have hevP_A (a : Fin 5) : evP (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 a p))) A₀) =
      Polynomial.C (rename Sum.inl (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 a p))) A₀)) := by
    dsimp only [evP]; rw [eval₂_rename, rename_eq_eval₂_C, rename_eq_eval₂_C, eval₂_C_eval₂_C]
    simp only [eval₂_X]
    have hmap : ∀ R : MvPolynomial Pair4 K,
        eval₂ (Polynomial.C.comp φ) (starEpsSub j ∘ fun p ↦ Sum.inl (Sum.inr (upEdge5 a p))) R =
        Polynomial.C (eval₂ C (fun p ↦ X (Sum.inl (Sum.inl (Sum.inr (upEdge5 a p))))) R) := by
      intro R; induction R using MvPolynomial.induction_on with
      | C c => simp [φ]
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p r hp => simp only [eval₂_mul, eval₂_X, map_mul, hp]; rfl
    exact hmap A₀
  have hAj_ne : rename (Sum.inl : Var25H3 → Var29) (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 j p))) A₀) ≠ 0 := by
    have hinj : Function.Injective (fun p : Pair4 ↦ (Sum.inl (Sum.inr (upEdge5 j p)) : Var25H3)) := fun p₁ p₂ h ↦
      (by decide : ∀ j' : Fin 5, Function.Injective (upEdge5 j')) j (Sum.inr.inj (Sum.inl.inj h))
    intro h0
    have h1 := (MvPolynomial.rename_injective (Sum.inl : Var25H3 → Var29) Sum.inl_injective) (h0.trans (map_zero _).symm)
    exact hA₀_ne ((MvPolynomial.rename_injective _ hinj) (h1.trans (map_zero _).symm))
  -- Step 1: Show `∀ n ≤ k₀, (evP (upperPoly14 P₀ F₀ j)).coeff n = 0`!
  have hRHS_zero (n : ℕ) (hn : n ≤ k₀) : (evP (upperPoly14 P₀ F₀ j)).coeff n = 0 := by
    -- Group `F₀` by its `Fin 4`-monomial `μ` (each of degree `k₀`)!
    let projR (m : (Var10Base ⊕ Fin 4) →₀ ℕ) : Fin 4 →₀ ℕ :=
      m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
    let projL (m : (Var10Base ⊕ Fin 4) →₀ ℕ) : Var10Base →₀ ℕ :=
      m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    let Mset : Finset (Fin 4 →₀ ℕ) := F₀.support.image projR
    let coeffBase (μ : Fin 4 →₀ ℕ) : MvPolynomial Var10Base K :=
      ∑ m ∈ F₀.support.filter (fun m ↦ projR m = μ), monomial (projL m) (F₀.coeff m)
    have hF0_decomp : F₀ = ∑ μ ∈ Mset,
        rename Sum.inl (coeffBase μ) * monomial (Finsupp.mapDomain Sum.inr μ) 1 := by
      conv_lhs => rw [F₀.as_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := projR) (t := Mset)
        (fun m hm ↦ Finset.mem_image.mpr ⟨m, hm, rfl⟩)]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      dsimp only [coeffBase]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmR : projR m = μ := (Finset.mem_filter.mp hm).2
      rw [rename_monomial, monomial_mul_monomial, mul_one]
      refine congrArg (fun d ↦ monomial d (F₀.coeff m)) ?_
      ext u; cases u with
      | inl v =>
        simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, projL, Finsupp.comapDomain_apply]
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h), add_zero]
      | inr q =>
        simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective, ← hmR, projR, Finsupp.comapDomain_apply]
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h), zero_add]
    have hbase_c1 (μ : Fin 4 →₀ ℕ) (c : K) (up_dz : Pair4 → K) :
        MvPolynomial.eval (fun u : Var10Base ↦ match u with | Sum.inl _ => c | Sum.inr p => up_dz p) (coeffBase μ) = 0 := by
      let Pz : MvPolynomial (Fin 4) K :=
        eval₂ C (fun u : Var10Base ⊕ Fin 4 ↦ match u with
          | Sum.inl (Sum.inl _) => C c
          | Sum.inl (Sum.inr p) => C (up_dz p)
          | Sum.inr q => X q) F₀
      have hPz0 : Pz = 0 := by
        refine MvPolynomial.funext fun Z ↦ ?_; rw [map_zero]; dsimp only [Pz]; rw [eval_eval₂]
        have hid : (MvPolynomial.eval Z).comp C = RingHom.id K := by ext a; simp
        rw [hid]; change MvPolynomial.eval _ F₀ = 0
        have hfn : (fun u : Var10Base ⊕ Fin 4 ↦ MvPolynomial.eval Z (match u with
            | Sum.inl (Sum.inl _) => C c | Sum.inl (Sum.inr p) => C (up_dz p) | Sum.inr q => X q)) =
            (fun u : Var10Base ⊕ Fin 4 ↦ match u with | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => up_dz p | Sum.inr q => Z q) := by
          funext u; rcases u with (q | p) | q <;> simp
        rw [hfn]; exact hF₀_c1 c up_dz Z
      have hc0 := congrArg (fun R : MvPolynomial (Fin 4) K ↦ R.coeff μ) hPz0
      rw [AddMonoidAlgebra.coeff_zero] at hc0
      have hPz_c : Pz.coeff μ = MvPolynomial.eval (fun u : Var10Base ↦ match u with | Sum.inl _ => c | Sum.inr p => up_dz p) (coeffBase μ) := by
        dsimp only [Pz, coeffBase]
        conv_lhs => rw [F₀.as_sum]
        rw [eval₂_sum, coeff_sum, map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [eval₂_monomial]
        have hsp : (m.prod fun u d ↦ (match u with
            | Sum.inl (Sum.inl _) => (C c : MvPolynomial (Fin 4) K)
            | Sum.inl (Sum.inr p) => C (up_dz p)
            | Sum.inr q => X q) ^ d) =
            C ((projL m).prod fun v d ↦ (match v with | Sum.inl _ => c | Sum.inr p => up_dz p) ^ d) * monomial (projR m) 1 := by
          rw [monomial_eq, map_one, one_mul]
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type, map_prod]
          congr 1
          refine Finset.prod_congr rfl fun v _ ↦ ?_; cases v <;> simp [projL]
        rw [hsp, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, coeff_monomial]
        by_cases h : projR m = μ
        · rw [ite_eq_left h, ite_eq_left h, eval_monomial]
        · rw [ite_eq_right h, ite_eq_right h]
      rw [hPz_c] at hc0; exact hc0
    -- Now evaluate `evP (upperPoly14 P₀ F₀ j)` term by term over `μ ∈ Mset`!
    have hup_decomp : evP (upperPoly14 P₀ F₀ j) = ∑ μ ∈ Mset,
        evP (eval₂ C (fun u : Var10Base ↦ match u with
          | Sum.inl q => X (Sum.inr (starEdge5 j q))
          | Sum.inr p => X (Sum.inl (Sum.inr (upEdge5 j p)))) (coeffBase μ)) *
        (∏ q : Fin 4, (evP (zPoly14 P₀ (j.succAbove q))) ^ μ q) := by
      conv_lhs => rw [hF0_decomp]
      unfold upperPoly14; rw [eval₂_sum]; dsimp only [evP]; rw [eval₂_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [eval₂_mul, eval₂_mul]; congr 1
      · congr 1; rw [eval₂_rename]; congr 1; funext u; cases u <;> rfl
      · rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        have hprod : ∀ s : Finset (Fin 4),
            eval₂ (Polynomial.C.comp φ) (starEpsSub j) (∏ q ∈ s, zPoly14 P₀ (j.succAbove q) ^ μ q) =
            ∏ q ∈ s, (eval₂ (Polynomial.C.comp φ) (starEpsSub j) (zPoly14 P₀ (j.succAbove q))) ^ μ q := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a w ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, eval₂_mul, ih]
            congr 1; induction μ a with
            | zero => simp
            | succ r ihr => rw [pow_succ, pow_succ, eval₂_mul, ihr]
        exact hprod Finset.univ
    rw [hup_decomp, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    obtain ⟨m₀, hm₀, hm₀R⟩ := Finset.mem_image.mp hμ
    have hμ_deg : ∑ q : Fin 4, μ q = k₀ := by rw [← hm₀R]; exact hF₀_zdeg m₀ hm₀
    have hbase0 : (evP (eval₂ C (fun u : Var10Base ↦ match u with
        | Sum.inl q => X (Sum.inr (starEdge5 j q))
        | Sum.inr p => X (Sum.inl (Sum.inr (upEdge5 j p)))) (coeffBase μ))).coeff 0 = 0 := by
      dsimp only [evP]; rw [coeff_zero_eval₂_poly, eval₂_C_eval₂_C]
      refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero, eval_eval₂]
      have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext a; simp
      rw [hid]; change MvPolynomial.eval _ (coeffBase μ) = 0
      have hfn : (fun u : Var10Base ↦ MvPolynomial.eval f (eval₂ C (fun w ↦ (starEpsSub j w).coeff 0) (match u with
          | Sum.inl q => X (Sum.inr (starEdge5 j q))
          | Sum.inr p => X (Sum.inl (Sum.inr (upEdge5 j p)))))) =
          (fun u : Var10Base ↦ match u with
            | Sum.inl _ => f (Sum.inl (Sum.inr (starEdge5 j 0)))
            | Sum.inr p => f (Sum.inl (Sum.inl (Sum.inr (upEdge5 j p))))) := by
        funext u; cases u with
        | inl q =>
          have hst : inStar5 j (starEdge5 j q) = true :=
            (by decide : ∀ (j' : Fin 5) (q' : Fin 4), inStar5 j' (starEdge5 j' q') = true) j q
          simp [starEpsSub, hst]
        | inr p => simp [starEpsSub]
      rw [hfn]; exact hbase_c1 μ _ _
    have hZ_lt : ∀ r < k₀, (∏ q : Fin 4, (evP (zPoly14 P₀ (j.succAbove q))) ^ μ q).coeff r = 0 := by
      have hpow0 (q : Fin 4) (e : ℕ) : ∀ r < e, ((evP (zPoly14 P₀ (j.succAbove q))) ^ e).coeff r = 0 := by
        have hc0 : (evP (zPoly14 P₀ (j.succAbove q))).coeff 0 = 0 := by
          dsimp only [evP]; rw [coeff_zero_starEpsSub_zPoly14 j (j.succAbove q) (Fin.succAbove_ne j q).symm P₀]
          rw [hcoll0 _ (Fin.succAbove_ne j q), zCollPoly, eval₂_zero, map_zero]
        induction e with
        | zero => intro _ hr; omega
        | succ k ih =>
          intro r hr; rw [pow_succ, Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases h1 : ab.1 < k
          · rw [ih ab.1 h1, zero_mul]
          · have h2 : ab.2 = 0 := by omega
            rw [h2, hc0, mul_zero]
      have hmul_lt : ∀ (p q : Polynomial (MvPolynomial Var29 K)) (a b : ℕ),
          (∀ r < a, p.coeff r = 0) → (∀ r < b, q.coeff r = 0) → ∀ r < a + b, (p * q).coeff r = 0 := by
        intro p q a b hp hq r hr; rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < a
        · rw [hp ab.1 h1, zero_mul]
        · rw [hq ab.2 (by omega), mul_zero]
      rw [Fin.prod_univ_four]
      have h01 := hmul_lt _ _ (μ 0) (μ 1) (hpow0 0 (μ 0)) (hpow0 1 (μ 1))
      have h012 := hmul_lt _ _ (μ 0 + μ 1) (μ 2) h01 (hpow0 2 (μ 2))
      have h0123 := hmul_lt _ _ (μ 0 + μ 1 + μ 2) (μ 3) h012 (hpow0 3 (μ 3))
      have hsum4 : μ 0 + μ 1 + μ 2 + μ 3 = k₀ := by rw [← hμ_deg, Fin.sum_univ_four]
      rw [hsum4] at h0123; exact h0123
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    by_cases h0 : ab.1 = 0
    · rw [h0, hbase0, zero_mul]
    · rw [hZ_lt ab.2 (by omega), mul_zero]
  -- Step 2: Split `F₀ = F_no + X (Sum.inr p₀) * F_yes` where `p₀ := _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j` (`i.succAbove p₀ = j`)!
  let p₀ : Fin 4 := _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j
  have hp0_eq : i.succAbove p₀ = j :=
    (by decide : ∀ (j' i' : Fin 5), j' ≠ i' → i'.succAbove (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i' j') = j') j i hji
  let emb3 : Var10Base ⊕ Fin 3 → Var10Base ⊕ Fin 4 := Sum.map id p₀.succAbove
  have hemb3_inj : Function.Injective emb3 :=
    Sum.map_injective.mpr ⟨Function.injective_id, p₀.succAbove_right_injective⟩
  let to3 (R : MvPolynomial (Var10Base ⊕ Fin 4) K) : MvPolynomial (Var10Base ⊕ Fin 3) K :=
    ∑ m ∈ R.support, monomial (m.comapDomain emb3 (Set.injOn_of_injective hemb3_inj)) (R.coeff m)
  have hren_to3 (R : MvPolynomial (Var10Base ⊕ Fin 4) K) (h0 : R.degreeOf (Sum.inr p₀) = 0) :
      rename emb3 (to3 R) = R := by
    dsimp only [to3]; rw [map_sum]; conv_rhs => rw [R.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [rename_monomial]
    refine congrArg (fun d ↦ monomial d (R.coeff m)) ?_
    ext u
    by_cases hu : u = Sum.inr p₀
    · subst hu
      have hm0 : m (Sum.inr p₀) = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans h0.le)
      rw [hm0]; exact Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨v, hv⟩; cases v with
        | inl _ => cases hv
        | inr r => exact Fin.succAbove_ne p₀ r (Sum.inr.inj hv))
    · have hex : ∃ v : Var10Base ⊕ Fin 3, emb3 v = u := by
        cases u with
        | inl b => exact ⟨Sum.inl b, rfl⟩
        | inr q =>
          have hqp : q ≠ p₀ := fun h ↦ hu (congrArg Sum.inr h)
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hqp
          exact ⟨Sum.inr r, congrArg Sum.inr hr⟩
      obtain ⟨v, rfl⟩ := hex
      rw [Finsupp.mapDomain_apply_of_injective hemb3_inj, Finsupp.comapDomain_apply]
  let F_no4 : MvPolynomial (Var10Base ⊕ Fin 4) K := killVarBT (Sum.inr p₀) F₀
  let F_yes4 : MvPolynomial (Var10Base ⊕ Fin 4) K := pderiv (Sum.inr p₀) F₀
  let F_no3 : MvPolynomial (Var10Base ⊕ Fin 3) K := to3 F_no4
  let F_yes3 : MvPolynomial (Var10Base ⊕ Fin 3) K := to3 F_yes4
  have hF0_sp : F₀ = rename emb3 F_no3 + X (Sum.inr p₀) * rename emb3 F_yes3 := by
    rw [hren_to3 F_no4 (degreeOf_killVarBT_self _ _), hren_to3 F_yes4 (degreeOf_pderiv_self_eq_zero_bt (hF₀_MA _))]
    exact eq_killVarBT_add_X_mul_pderiv (hF₀_MA (Sum.inr p₀))
  have hFno3_hom (m : (Var10Base ⊕ Fin 3) →₀ ℕ) (hm : m ∈ F_no3.support) : ∑ r : Fin 3, m (Sum.inr r) = k₀ := by
    have hne := mem_support_iff.mp hm; dsimp only [F_no3, to3] at hne; rw [coeff_sum] at hne
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [coeff_monomial] at hcs; split_ifs at hcs with hms
    · subst hms
      have hs_in : s ∈ F₀.support ∧ s (Sum.inr p₀) = 0 := by
        have hcs0 : F_no4.coeff s ≠ 0 := mem_support_iff.mp hs
        have hsp := eq_killVarBT_add_X_mul_pderiv (hF₀_MA (Sum.inr p₀))
        have hsp0 : s (Sum.inr p₀) = 0 :=
          Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hs).trans (degreeOf_killVarBT_self _ _).le)
        have hceq : F₀.coeff s = F_no4.coeff s := by
          conv_lhs => rw [hsp]
          rw [MvPolynomial.coeff_add, coeff_X_mul']
          have hnm : Sum.inr p₀ ∉ s.support := Finsupp.notMem_support_iff.mpr hsp0
          rw [ite_eq_right hnm, add_zero]
        exact ⟨mem_support_iff.mpr (hceq ▸ hcs0), hsp0⟩
      have htot := hF₀_zdeg s hs_in.1
      simp only [Finsupp.comapDomain_apply, emb3, Sum.map_inr]
      rw [← htot, Fin.sum_univ_succAbove (fun q : Fin 4 ↦ s (Sum.inr q)) p₀, hs_in.2, zero_add]
    · exact absurd rfl hcs
  have hFyes3_hom (m : (Var10Base ⊕ Fin 3) →₀ ℕ) (hm : m ∈ F_yes3.support) : ∑ r : Fin 3, m (Sum.inr r) = k₀ - 1 := by
    have hne := mem_support_iff.mp hm; dsimp only [F_yes3, to3] at hne; rw [coeff_sum] at hne
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [coeff_monomial] at hcs; split_ifs at hcs with hms
    · subst hms
      have hs_in : s + Finsupp.single (Sum.inr p₀) 1 ∈ F₀.support ∧ s (Sum.inr p₀) = 0 := by
        have hcs0 : F_yes4.coeff s ≠ 0 := mem_support_iff.mp hs
        have hsp0 : s (Sum.inr p₀) = 0 :=
          Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hs).trans (degreeOf_pderiv_self_eq_zero_bt (hF₀_MA _)).le)
        rw [coeff_pderiv] at hcs0
        exact ⟨mem_support_iff.mpr (left_ne_zero_of_mul hcs0), hsp0⟩
      have htot := hF₀_zdeg _ hs_in.1
      have hsum_add : ∑ q : Fin 4, ((s + Finsupp.single (Sum.inr p₀) 1 : (Var10Base ⊕ Fin 4) →₀ ℕ) (Sum.inr q)) =
          1 + ∑ r : Fin 3, s (Sum.inr (p₀.succAbove r)) := by
        rw [Fin.sum_univ_succAbove _ p₀]; simp [hs_in.2]
      simp only [Finsupp.comapDomain_apply, emb3, Sum.map_inr]
      omega
    · exact absurd rfl hcs
  -- Evaluate `evP (upperPoly14 P₀ F₀ i)` using `hF0_sp`!
  let baseF (u : Var10Base) : Polynomial (MvPolynomial Var29 K) := match u with
    | Sum.inl q => starEpsSub j (Sum.inr (starEdge5 i q))
    | Sum.inr p => starEpsSub j (Sum.inl (Sum.inr (upEdge5 i p)))
  let g3 (r : Fin 3) : Polynomial (MvPolynomial Var29 K) :=
    evP (zPoly14 P₀ (i.succAbove (p₀.succAbove r)))
  have hg3_0 (r : Fin 3) : (g3 r).coeff 0 = 0 := by
    have hne : i.succAbove (p₀.succAbove r) ≠ j := by
      rw [← hp0_eq]; exact fun h ↦ Fin.succAbove_ne p₀ r (i.succAbove_right_injective h)
    dsimp only [g3, evP]; rw [coeff_zero_starEpsSub_zPoly14 j _ hne.symm P₀, hcoll0 _ hne, zCollPoly, eval₂_zero, map_zero]
  have hg3_1 (r : Fin 3) : (g3 r).coeff 1 = linStarZ j (i.succAbove (p₀.succAbove r)) P₀ := by
    have hne : i.succAbove (p₀.succAbove r) ≠ j := by
      rw [← hp0_eq]; exact fun h ↦ Fin.succAbove_ne p₀ r (i.succAbove_right_injective h)
    dsimp only [g3, evP]; exact coeff_one_starEpsSub_zPoly14 j _ hne.symm P₀
  have hbaseF_0 (u : Var10Base) : (baseF u).coeff 0 = match u with
      | Sum.inl q => if q = p₀ then X (Sum.inl (Sum.inr (starEdge5 j 0))) else X (Sum.inl (Sum.inr (starEdge5 i q)))
      | Sum.inr p => X (Sum.inl (Sum.inl (Sum.inr (upEdge5 i p)))) := by
    cases u with
    | inl q =>
      dsimp only [baseF, starEpsSub]
      have hiff : inStar5 j (starEdge5 i q) = (q == p₀) := by
        have hall : ∀ (j' i' : Fin 5), j' ≠ i' → ∀ q' : Fin 4, inStar5 j' (starEdge5 i' q') = (q' == _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i' j') := by decide
        exact hall j i hji q
      rw [hiff]; by_cases hqp : q = p₀
      · subst hqp; simp
      · simp [hqp]
    | inr p => simp [baseF, starEpsSub]
  have hevP_zj : evP (zPoly14 P₀ j) = Polynomial.C (rename Sum.inl (zPoly14 P₀ j)) := by
    dsimp only [evP]
    have hno : ∀ (R : MvPolynomial Var25H3 K), (∀ e : Edge5, inStar5 j e = true → R.degreeOf (Sum.inr e) = 0) →
        eval₂ (Polynomial.C.comp φ) (starEpsSub j) R = Polynomial.C (rename Sum.inl R) := by
      intro R hR
      conv_lhs => rw [R.as_sum]
      conv_rhs => rw [R.as_sum]
      rw [eval₂_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [eval₂_monomial, rename_monomial, monomial_eq, map_mul, Finsupp.prod_mapDomain_index
        (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      congr 1; rw [Finsupp.prod, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      rw [map_pow]; congr 1
      cases u with
      | inl v => simp [starEpsSub]
      | inr e =>
        cases hst : inStar5 j e with
        | false => simp [starEpsSub, hst]
        | true =>
          have hm0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (hR e hst).le)
          exact absurd hm0 (Finsupp.mem_support_iff.mp hu)
    refine hno (zPoly14 P₀ j) fun e he ↦ ?_
    unfold zPoly14; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
    have hne' := mem_support_iff.mp hs; rw [P₀.as_sum, eval₂_sum, coeff_sum] at hne'
    obtain ⟨t, _, hct⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    refine (monomial_le_degreeOf _ (mem_support_iff.mpr hct)).trans ?_
    rw [eval₂_monomial]; refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    have h0 : ∀ fs : Finset Var14P, (∏ u ∈ fs, (match u with
        | Sum.inl (Sum.inl q) => (X (Sum.inl (Sum.inl (j.succAbove q))) : MvPolynomial Var25H3 K)
        | Sum.inl (Sum.inr p) => X (Sum.inr (upEdge5 j p))
        | Sum.inr q => X (Sum.inl (Sum.inr (starEdge5 j q)))) ^ t u).degreeOf (Sum.inr e) = 0 := by
      intro fs; induction fs using Finset.induction_on with
      | empty => simp
      | insert a w ha ih =>
        rw [Finset.prod_insert ha]; refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
        have hb : (match a with
            | Sum.inl (Sum.inl q) => (X (Sum.inl (Sum.inl (j.succAbove q))) : MvPolynomial Var25H3 K)
            | Sum.inl (Sum.inr p) => X (Sum.inr (upEdge5 j p))
            | Sum.inr q => X (Sum.inl (Sum.inr (starEdge5 j q)))).degreeOf (Sum.inr e) = 0 := by
          rcases a with (q | p) | q
          · simp [degreeOf_X]
          · have hne_e : upEdge5 j p ≠ e := by
              intro h; rw [← h] at he
              have hno' : inStar5 j (upEdge5 j p) = false := (by decide : ∀ (j' : Fin 5) (p' : Pair4), inStar5 j' (upEdge5 j' p') = false) j p
              rw [hno'] at he; cases he
            simp [degreeOf_X, hne_e.symm]
          · simp [degreeOf_X]
        have hpow : ∀ n : ℕ, ((match a with
            | Sum.inl (Sum.inl q) => (X (Sum.inl (Sum.inl (j.succAbove q))) : MvPolynomial Var25H3 K)
            | Sum.inl (Sum.inr p) => X (Sum.inr (upEdge5 j p))
            | Sum.inr q => X (Sum.inl (Sum.inr (starEdge5 j q)))) ^ n).degreeOf (Sum.inr e) = 0 := by
          intro n; induction n with
          | zero => simp
          | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, hb]))
        rw [hpow (t a), ih]
    exact (h0 t.support).le
  have hevP_up_i : evP (upperPoly14 P₀ F₀ i) =
      eval₂ (Polynomial.C.comp φ) (Sum.elim baseF g3) F_no3 +
      Polynomial.C (rename Sum.inl (zPoly14 P₀ j)) * eval₂ (Polynomial.C.comp φ) (Sum.elim baseF g3) F_yes3 := by
    have hev3 (G : MvPolynomial (Var10Base ⊕ Fin 3) K) :
        evP (upperPoly14 P₀ (rename emb3 G) i) = eval₂ (Polynomial.C.comp φ) (Sum.elim baseF g3) G := by
      unfold upperPoly14; rw [eval₂_rename]; dsimp only [evP]
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, hp, hq]
      | mul_X p u hp =>
        simp only [eval₂_mul, eval₂_X, hp]; congr 1
        rcases u with (q | p') | r
        · simp [emb3, baseF]
        · simp [emb3, baseF]
        · rfl
    conv_lhs => rw [hF0_sp]
    unfold upperPoly14; rw [eval₂_add, eval₂_mul, eval₂_X]
    dsimp only; rw [hp0_eq]
    dsimp only [evP]; rw [eval₂_add, eval₂_mul]
    change evP (upperPoly14 P₀ (rename emb3 F_no3) i) +
      evP (zPoly14 P₀ j) * evP (upperPoly14 P₀ (rename emb3 F_yes3) i) = _
    rw [hevP_zj, hev3 F_no3, hev3 F_yes3]
  have hFno3_eval := coeff_eval₂_poly_homog baseF g3 hg3_0 φ k₀ F_no3 hFno3_hom
  have hFyes3_eval := coeff_eval₂_poly_homog baseF g3 hg3_0 φ (k₀ - 1) F_yes3 hFyes3_hom
  -- First kill `F_yes3 = 0` via `coeff (k₀ - 1)`!
  have hFyes3_0 : F_yes3 = 0 := by
    have hc := congrArg (fun P : Polynomial (MvPolynomial Var29 K) ↦ P.coeff (k₀ - 1)) hevP_cross
    rw [hevP_A j, hevP_A i, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hRHS_zero (k₀ - 1) (by omega), mul_zero] at hc
    rw [hevP_up_i, Polynomial.coeff_add, hFno3_eval.1 (k₀ - 1) (by omega), zero_add,
      Polynomial.coeff_C_mul, hFyes3_eval.2] at hc
    have hzj_ne : rename Sum.inl (zPoly14 P₀ j) ≠ (0 : MvPolynomial Var29 K) := fun h0 ↦
      zPoly14_ne_zero hP₀_ne j ((MvPolynomial.rename_injective Sum.inl Sum.inl_injective) (by rw [map_zero]; exact h0))
    have hG0 : eval₂ φ (Sum.elim (fun t ↦ (baseF t).coeff 0) (fun r ↦ (g3 r).coeff 1)) F_yes3 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hAj_ne)).resolve_left hzj_ne
    refine kill_G_of_3x3_det_ne_zero j i hji hv_priv hdet F_yes3 ?_
    rw [← hG0]; congr 1; funext u
    rcases u with (q | p) | r
    · simp only [Sum.elim_inl, hbaseF_0]; rfl
    · simp only [Sum.elim_inl, hbaseF_0]
    · simp only [Sum.elim_inr, hg3_1]; rfl
  -- Now kill `F_no3 = 0` via `coeff k₀`!
  have hFno3_0 : F_no3 = 0 := by
    have hc := congrArg (fun P : Polynomial (MvPolynomial Var29 K) ↦ P.coeff k₀) hevP_cross
    rw [hevP_A j, hevP_A i, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hRHS_zero k₀ le_rfl, mul_zero] at hc
    rw [hevP_up_i, hFyes3_0, eval₂_zero, mul_zero, add_zero, hFno3_eval.2] at hc
    have hG0 : eval₂ φ (Sum.elim (fun t ↦ (baseF t).coeff 0) (fun r ↦ (g3 r).coeff 1)) F_no3 = 0 :=
      (mul_eq_zero.mp hc).resolve_left hAj_ne
    refine kill_G_of_3x3_det_ne_zero j i hji hv_priv hdet F_no3 ?_
    rw [← hG0]; congr 1; funext u
    rcases u with (q | p) | r
    · simp only [Sum.elim_inl, hbaseF_0]; rfl
    · simp only [Sum.elim_inl, hbaseF_0]
    · simp only [Sum.elim_inr, hg3_1]; rfl
  rw [hF0_sp, hFno3_0, hFyes3_0, map_zero, mul_zero, add_zero]

/-- **`δ = 0` Reduction:** from `A₀(up_dz(j)) * U(i) = A₀(up_dz(i)) * U(j)` and `hF₀_c1`,
derive `eval_starCollapse_upper_eq_zero` ready for `kill_G_of_4x4_det_ne_zero`! -/
private theorem eval_starCollapse_upper_eq_zero [Infinite K] (j i : Fin 5) (hji : j ≠ i)
    {P₀ : MvPolynomial Var14P K} {A₀ : MvPolynomial Pair4 K} (hA₀_ne : A₀ ≠ 0)
    {F₀ : MvPolynomial (Var10Base ⊕ Fin 4) K}
    (hF₀_c1 : ∀ (c : K) (up_dz : Pair4 → K) (Z : Fin 4 → K),
      MvPolynomial.eval (fun u : Var10Base ⊕ Fin 4 ↦ match u with
        | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => up_dz p | Sum.inr q => Z q) F₀ = 0)
    (hcross : rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 j p))) A₀ * upperPoly14 P₀ F₀ i =
      rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 i p))) A₀ * upperPoly14 P₀ F₀ j) :
    eval₂ C (fun u : Var10Base ⊕ Fin 4 ↦ match u with
      | Sum.inl (Sum.inl q) =>
          if q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j then X (Sum.inr (starEdge5 j 0)) else X (Sum.inr (starEdge5 i q))
      | Sum.inl (Sum.inr p) => X (Sum.inl (Sum.inr (upEdge5 i p)))
      | Sum.inr q =>
          if i.succAbove q = j then zPoly14 P₀ j
          else zCollPoly j (i.succAbove q) (collapseStarP14 (_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F (i.succAbove q) j) P₀)) F₀ = 0 := by
  have hc := congrArg (eval₂ C (starCollapseSub j)) hcross
  rw [eval₂_mul, eval₂_mul] at hc
  have hA_fix (a : Fin 5) : eval₂ C (starCollapseSub j) (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 a p))) A₀) =
      rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 a p))) A₀ := by
    rw [eval₂_rename, rename_eq_eval₂_C]; congr 1
  have hAj_ne : (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 j p))) A₀ : MvPolynomial Var25H3 K) ≠ 0 := by
    have hinj : Function.Injective (fun p : Pair4 ↦ (Sum.inl (Sum.inr (upEdge5 j p)) : Var25H3)) := fun p₁ p₂ h ↦
      (by decide : ∀ j' : Fin 5, Function.Injective (upEdge5 j')) j (Sum.inr.inj (Sum.inl.inj h))
    intro h0; exact hA₀_ne ((MvPolynomial.rename_injective _ hinj) (by rw [map_zero]; exact h0))
  have hUj0 : eval₂ C (starCollapseSub j) (upperPoly14 P₀ F₀ j) = 0 := by
    unfold upperPoly14; rw [eval₂_C_eval₂_C]
    refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero, eval_eval₂]
    have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext a; simp
    rw [hid]; change MvPolynomial.eval _ F₀ = 0
    have hfn : (fun u : Var10Base ⊕ Fin 4 ↦ MvPolynomial.eval f (eval₂ C (starCollapseSub j) (match u with
        | Sum.inl (Sum.inl q) => X (Sum.inr (starEdge5 j q))
        | Sum.inl (Sum.inr p) => X (Sum.inl (Sum.inr (upEdge5 j p)))
        | Sum.inr q => zPoly14 P₀ (j.succAbove q)))) =
        (fun u : Var10Base ⊕ Fin 4 ↦ match u with
          | Sum.inl (Sum.inl _) => f (Sum.inr (starEdge5 j 0))
          | Sum.inl (Sum.inr p) => f (Sum.inl (Sum.inr (upEdge5 j p)))
          | Sum.inr q => MvPolynomial.eval f (eval₂ C (starCollapseSub j) (zPoly14 P₀ (j.succAbove q)))) := by
      funext u; rcases u with (q | p) | q
      · have hst : inStar5 j (starEdge5 j q) = true :=
          (by decide : ∀ (j' : Fin 5) (q' : Fin 4), inStar5 j' (starEdge5 j' q') = true) j q
        simp [starCollapseSub, hst]
      · simp [starCollapseSub]
      · rfl
    rw [hfn]; exact hF₀_c1 _ _ _
  rw [hA_fix j, hA_fix i, hUj0, mul_zero] at hc
  have hUi0 : eval₂ C (starCollapseSub j) (upperPoly14 P₀ F₀ i) = 0 :=
    (mul_eq_zero.mp hc).resolve_left hAj_ne
  rw [← hUi0]; unfold upperPoly14; rw [eval₂_C_eval₂_C]
  congr 1; funext u; rcases u with (q | p) | q
  · simp only [eval₂_X, starCollapseSub]
    have hiff : inStar5 j (starEdge5 i q) = (q == _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j) :=
      (by decide : ∀ (j' i' : Fin 5), j' ≠ i' → ∀ q' : Fin 4, inStar5 j' (starEdge5 i' q') = (q' == _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i' j')) j i hji q
    rw [hiff]; by_cases hq : q = _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F i j
    · subst hq; simp
    · simp [hq]
  · simp [starCollapseSub]
  · dsimp only; by_cases hm : i.succAbove q = j
    · rw [ite_eq_left hm, hm, eval₂_starCollapse_zPoly14_self]
    · rw [ite_eq_right hm, eval₂_starCollapse_zPoly14_eq_collapse P₀ j (i.succAbove q) (Ne.symm hm)]; rfl

private theorem exists_pderiv_dz_ne_zero_of_collapse [Infinite K] (v₀ : Fin 4)
    {P₀ : MvPolynomial Var14P K} (hP₀_MA : IsMA P₀)
    (hP₀_dz0 : ∀ (dx : Fin 4 → K) (dy : Pair4 → K),
      MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr p) => dy p | Sum.inr _ => 0) P₀ = 0)
    (hne : collapseStarP14 v₀ P₀ ≠ 0) :
    ∃ q : Fin 4, pderiv (Sum.inr (Sum.inr q)) (collapseStarP14 v₀ P₀) ≠ 0 := by
  by_contra hall; push Not at hall
  have hMA_c (q : Fin 4) : (collapseStarP14 v₀ P₀).degreeOf (Sum.inr (Sum.inr q)) ≤ 1 := by
    unfold collapseStarP14; rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
    have hne' := mem_support_iff.mp hs; rw [P₀.as_sum, eval₂_sum, coeff_sum] at hne'
    obtain ⟨t, ht, hct⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    refine (monomial_le_degreeOf _ (mem_support_iff.mpr hct)).trans ?_
    rw [eval₂_monomial]; refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    have hle : ∀ fs : Finset Var14P, (∏ u ∈ fs, (match u with
        | Sum.inl (Sum.inl r) => (X (Sum.inr (Sum.inl (Sum.inl r))) : MvPolynomial (Unit ⊕ Var14P) K)
        | Sum.inl (Sum.inr p') => if touchesStar v₀ p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))
        | Sum.inr r => X (Sum.inr (Sum.inr r))) ^ t u).degreeOf (Sum.inr (Sum.inr q)) ≤
        ∑ u ∈ fs, if u = Sum.inr q then t u else 0 := by
      intro fs; induction fs using Finset.induction_on with
      | empty => simp
      | insert a w ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine (degreeOf_mul_le _ _ _).trans (add_le_add ?_ ih)
        rcases a with (r | p') | r
        · have hne_u : (Sum.inl (Sum.inl r) : Var14P) ≠ Sum.inr q := by intro h; cases h
          simp only [hne_u, ↓reduceIte]
          have hpow : ∀ n : ℕ, ((X (Sum.inr (Sum.inl (Sum.inl r))) : MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf
              (Sum.inr (Sum.inr q)) = 0 := by
            intro n; induction n with
            | zero => simp
            | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, degreeOf_X]; simp))
          exact (hpow (t (Sum.inl (Sum.inl r)))).le
        · have hne_u : (Sum.inl (Sum.inr p') : Var14P) ≠ Sum.inr q := by intro h; cases h
          simp only [hne_u, ↓reduceIte]
          have hb : ((if touchesStar v₀ p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))) :
              MvPolynomial (Unit ⊕ Var14P) K).degreeOf (Sum.inr (Sum.inr q)) = 0 := by
            split_ifs <;> simp [degreeOf_X]
          have hpow : ∀ n : ℕ, (((if touchesStar v₀ p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))) :
              MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf (Sum.inr (Sum.inr q)) = 0 := by
            intro n; induction n with
            | zero => simp
            | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, hb]))
          exact (hpow (t (Sum.inl (Sum.inr p')))).le
        · by_cases hr : r = q
          · subst hr; simp only [↓reduceIte]
            have hpow : ∀ n : ℕ, ((X (Sum.inr (Sum.inr r)) : MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf
                (Sum.inr (Sum.inr r)) ≤ n := by
              intro n; induction n with
              | zero => simp
              | succ k ihk => rw [pow_succ]; exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp)
            exact hpow (t (Sum.inr r))
          · have hne_u : (Sum.inr r : Var14P) ≠ Sum.inr q := fun h ↦ hr (Sum.inr.inj h)
            simp only [hne_u, ↓reduceIte]
            have hpow : ∀ n : ℕ, ((X (Sum.inr (Sum.inr r)) : MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf
                (Sum.inr (Sum.inr q)) = 0 := by
              intro n; induction n with
              | zero => simp
              | succ k ihk =>
                rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by
                  rw [ihk, degreeOf_X, ite_eq_right (fun h ↦ hr (Sum.inr.inj (Sum.inr.inj h)).symm)]))
            exact (hpow (t (Sum.inr r))).le
    refine (hle t.support).trans ?_
    by_cases hmem : Sum.inr q ∈ t.support
    · rw [Finset.sum_eq_single (Sum.inr q)]
      · rw [ite_eq_left rfl]; exact (monomial_le_degreeOf _ ht).trans (hP₀_MA _)
      · intro u _ hu; rw [ite_eq_right hu]
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]; · omega
      intro u hu; rw [ite_eq_right (show u ≠ Sum.inr q from fun h ↦ hmem (h ▸ hu))]
  have hdeg0 (q : Fin 4) : (collapseStarP14 v₀ P₀).degreeOf (Sum.inr (Sum.inr q)) = 0 := by
    have hsp := eq_killVarBT_add_X_mul_pderiv (hMA_c q)
    rw [hall q, mul_zero, add_zero] at hsp; rw [hsp, degreeOf_killVarBT_self]
  apply hne; refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
  let f' : Unit ⊕ Var14P → K := fun u ↦ match u with
      | Sum.inl () => f (Sum.inl ())
      | Sum.inr (Sum.inl (Sum.inl r)) => f (Sum.inr (Sum.inl (Sum.inl r)))
      | Sum.inr (Sum.inl (Sum.inr p)) => f (Sum.inr (Sum.inl (Sum.inr p)))
      | Sum.inr (Sum.inr _) => 0
  have heq : MvPolynomial.eval f (collapseStarP14 v₀ P₀) = MvPolynomial.eval f' (collapseStarP14 v₀ P₀) := by
    rw [(collapseStarP14 v₀ P₀).as_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rcases u with ⟨⟩ | ((r | p) | q)
    · rfl
    · rfl
    · rfl
    · have hm0 : m (Sum.inr (Sum.inr q)) = 0 :=
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (hdeg0 q).le)
      simp [hm0]
  rw [heq]; unfold collapseStarP14; rw [eval_eval₂]
  have hid : (MvPolynomial.eval f').comp C = RingHom.id K := by ext a; simp
  rw [hid]; change MvPolynomial.eval _ P₀ = 0
  have hfn : (fun u : Var14P ↦ MvPolynomial.eval f' (match u with
      | Sum.inl (Sum.inl q) => X (Sum.inr (Sum.inl (Sum.inl q)))
      | Sum.inl (Sum.inr p) => if touchesStar v₀ p then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p)))
      | Sum.inr q => X (Sum.inr (Sum.inr q)))) =
      (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl r) => f (Sum.inr (Sum.inl (Sum.inl r)))
        | Sum.inl (Sum.inr p) => if touchesStar v₀ p then f (Sum.inl ()) else f (Sum.inr (Sum.inl (Sum.inr p)))
        | Sum.inr _ => 0) := by
    funext u; rcases u with (q | p) | q
    · simp [f']
    · dsimp only; split_ifs <;> simp [f']
    · simp [f']
  rw [hfn]; exact hP₀_dz0 _ _

set_option maxHeartbeats 800000 in
/-- **Main Algebraic Kill for `H1 + H2 + H3`:**
ALL 6 branches (`δ_0 = 1`, `δ_0 = 0 ∧ q ∈ {1,2,3}`, `δ_0 = 0 ∧ δ_3 = 1`, `δ_0 = δ_3 = 0 ∧ q ∈ {0,1,2}`,
`∂_{y23} P₀_0 ≠ 0`, `∂_{y12} P₀_0 ≠ 0`, and `j = 3, i = 0` residual) proved unconditionally! -/
theorem kill_F0_of_A0_cross_eq_H123 [CharZero K]
    {P₀ : MvPolynomial Var14P K} (hP₀_ne : P₀ ≠ 0) (hP₀_MA : IsMA P₀)
    (hP₀_c1 : ∀ (c : K) (dy : Pair4 → K) (dz : Fin 4 → K),
      MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => dy p | Sum.inr q => dz q) P₀ = 0)
    (hP₀_c2 : ∀ (dx : Fin 4 → K) (c : K) (dz : Fin 4 → K),
      MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr _) => c | Sum.inr q => dz q) P₀ = 0)
    (hP₀_dz0 : ∀ (dx : Fin 4 → K) (dy : Pair4 → K),
      MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr p) => dy p | Sum.inr _ => 0) P₀ = 0)
    (hP₀_rpos : ∃ q : Fin 4, pderiv (Sum.inr q) P₀ ≠ 0)
    {A₀ : MvPolynomial Pair4 K} (hA₀_ne : A₀ ≠ 0)
    {F₀ : MvPolynomial (Var10Base ⊕ Fin 4) K} (hF₀_MA : IsMA F₀)
    (hF₀_c1 : ∀ (c : K) (up_dz : Pair4 → K) (Z : Fin 4 → K),
      MvPolynomial.eval (fun u : Var10Base ⊕ Fin 4 ↦ match u with
        | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => up_dz p | Sum.inr q => Z q) F₀ = 0)
    {k₀ : ℕ} (hk₀_pos : 1 ≤ k₀) (hF₀_zdeg : ∀ m ∈ F₀.support, ∑ q : Fin 4, m (Sum.inr q) = k₀)
    (hcross : ∀ i j : Fin 5,
      rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 j p))) A₀ * upperPoly14 P₀ F₀ i =
      rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 i p))) A₀ * upperPoly14 P₀ F₀ j) :
    F₀ = 0 := by
  classical
  have hP0_dx : ∃ r : Fin 4, pderiv (Sum.inl (Sum.inl r)) P₀ ≠ 0 :=
    exists_pderiv_dx_ne_zero_of_P0 hP₀_ne hP₀_MA hP₀_c1
  have hMA_pd (u : Var14P) : IsMA (pderiv u P₀) := fun w ↦ (pderiv_degreeOf_le_bt u w P₀).trans (hP₀_MA w)
  have hpred_j0 : ∀ m : Fin 5, m ≠ 0 → _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m 0 = 0 := by decide
  have hpred_j4 : ∀ m : Fin 5, m ≠ 4 → _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F m 4 = 3 := by decide
  -- Helper 1: `δ_4 = 1` + `∂_{dz_0} P₀ ≠ 0` kills `F₀ = 0` on `j = 4, i = 0` (3×3 DIAGONAL)!
  have hkill_d3_dz0 (hcoll3 : collapseStarP14 3 P₀ = 0) (hdz0 : pderiv (Sum.inr 0) P₀ ≠ 0) : F₀ = 0 := by
    refine kill_F0_of_delta1_3x3 (j := 4) (i := 0) (by decide) hP₀_ne
      (fun m hm ↦ by rw [hpred_j4 m hm]; exact hcoll3) hA₀_ne hF₀_MA hF₀_c1 hk₀_pos hF₀_zdeg (hcross 0 4)
      (v := fun k : Fin 3 ↦ Sum.inl (Sum.inl (Sum.inr (starEdge5 0 k.castSucc)))) ?_ ?_
    · intro k u; rcases u with q | p
      · dsimp only; split_ifs <;> intro h <;> cases h
      · intro h; have he := Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))
        exact (by decide : ∀ (k' : Fin 3) (p' : Pair4), starEdge5 0 k'.castSucc ≠ upEdge5 0 p') k p he
    · refine det3_ne_zero_of_diag _ (fun k q hkq ↦ ?_) (fun k ↦ ?_)
      · simp only [Matrix.of_apply]
        have hno : ∀ r : Fin 4, starEdge5 ((0 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 0 4).succAbove q)) r ≠ starEdge5 0 k.castSucc :=
          (by decide : ∀ k' q' : Fin 3, k' ≠ q' →
            ∀ r : Fin 4, starEdge5 ((0 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 0 4).succAbove q')) r ≠ starEdge5 0 k'.castSucc) k q hkq
        exact pderiv_linStarZ_dz_zero 4 _ _ hno P₀
      · simp only [Matrix.of_apply]
        have heq : starEdge5 0 k.castSucc = starEdge5 ((0 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 0 4).succAbove k)) 0 :=
          (by decide : ∀ k' : Fin 3, starEdge5 0 k'.castSucc = starEdge5 ((0 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 0 4).succAbove k')) 0) k
        rw [heq, pderiv_linStarZ_dz_eq]
        have hne4 : (4 : Fin 5) ≠ (0 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 0 4).succAbove k) :=
          (by decide : ∀ k' : Fin 3, (4 : Fin 5) ≠ (0 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 0 4).succAbove k')) k
        refine linStarZ_ne_zero 4 _ hne4 (hMA_pd _) hdz0 ?_
        rw [hpred_j4 _ hne4.symm, ← pderiv_collapseStarP14_dz, hcoll3, map_zero]
  -- Helper 2: `∂_{dz_0} (collapseStarP14 3 P₀) ≠ 0` kills `F₀ = 0` on `j = 4, i = 0` (4×4 DIAGONAL)!
  have hkill_j4_dz0 (hdz0_3 : pderiv (Sum.inr (Sum.inr 0)) (collapseStarP14 3 P₀) ≠ 0) : F₀ = 0 := by
    have hdz0_P : pderiv (Sum.inr 0) P₀ ≠ 0 := by
      intro h0; rw [pderiv_collapseStarP14_dz, h0, collapseStarP14, eval₂_zero] at hdz0_3; exact hdz0_3 rfl
    refine kill_G_of_4x4_det_ne_zero 4 0 (by decide)
      (v := fun k : Fin 4 ↦ Sum.inl (Sum.inr (starEdge5 0 k))) ?_ ?_ F₀
      (eval_starCollapse_upper_eq_zero 4 0 (by decide) hA₀_ne hF₀_c1 (hcross 0 4))
    · intro k u; rcases u with q | p
      · dsimp only; split_ifs <;> intro h <;> cases h
      · intro h; exact (by decide : ∀ (k' : Fin 4) (p' : Pair4), starEdge5 0 k' ≠ upEdge5 0 p') k p
          (Sum.inr.inj (Sum.inl.inj h))
    · refine det4_ne_zero_of_diag _ (fun k q hkq ↦ ?_) (fun k ↦ ?_)
      · simp only [Matrix.of_apply]
        have hno : ∀ r : Fin 4, starEdge5 ((0 : Fin 5).succAbove q) r ≠ starEdge5 0 k :=
          (by decide : ∀ k' q' : Fin 4, k' ≠ q' → ∀ r : Fin 4, starEdge5 ((0 : Fin 5).succAbove q') r ≠ starEdge5 0 k') k q hkq
        split_ifs
        · exact pderiv_zPoly14_dz_zero P₀ 4 _ (by
            have hq3 : q = 3 := (by decide : ∀ q' : Fin 4, (0 : Fin 5).succAbove q' = 4 → q' = 3) q ‹_›
            subst hq3; exact hno)
        · exact pderiv_zCollPoly_dz_zero 4 _ _ hno _
      · simp only [Matrix.of_apply]
        have heq : starEdge5 0 k = starEdge5 ((0 : Fin 5).succAbove k) 0 :=
          (by decide : ∀ k' : Fin 4, starEdge5 0 k' = starEdge5 ((0 : Fin 5).succAbove k') 0) k
        rw [heq]; split_ifs with hk4
        · rw [hk4, pderiv_zPoly14_dz_eq]; exact zPoly14_ne_zero hdz0_P 4
        · rw [pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
          refine zCollPoly_ne_zero_of_collapse (Ne.symm hk4) ?_
          rw [hpred_j4 _ hk4, ← pderiv_collapseStarP14_dz]; exact hdz0_3
  -- Branch 1: `δ_0 = 1` (`collapseStarP14 0 P₀ = 0`)!
  by_cases hcoll0 : collapseStarP14 0 P₀ = 0
  · by_cases hdz3 : pderiv (Sum.inr 3) P₀ ≠ 0
    · -- `j = 0, i = 4`, 3×3 DIAGONAL on `dz_{14}, dz_{24}, dz_{34}`!
      refine kill_F0_of_delta1_3x3 (j := 0) (i := 4) (by decide) hP₀_ne
        (fun m hm ↦ by rw [hpred_j0 m hm]; exact hcoll0) hA₀_ne hF₀_MA hF₀_c1 hk₀_pos hF₀_zdeg (hcross 4 0)
        (v := fun k : Fin 3 ↦ Sum.inl (Sum.inl (Sum.inr (starEdge5 4 k.succ)))) ?_ ?_
      · intro k u; rcases u with q | p
        · dsimp only; split_ifs <;> intro h <;> cases h
        · intro h; exact (by decide : ∀ (k' : Fin 3) (p' : Pair4), starEdge5 4 k'.succ ≠ upEdge5 4 p') k p
            (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))
      · refine det3_ne_zero_of_diag _ (fun k q hkq ↦ ?_) (fun k ↦ ?_)
        · simp only [Matrix.of_apply]
          exact pderiv_linStarZ_dz_zero 0 _ _
            ((by decide : ∀ k' q' : Fin 3, k' ≠ q' →
              ∀ r : Fin 4, starEdge5 ((4 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 4 0).succAbove q')) r ≠ starEdge5 4 k'.succ) k q hkq) P₀
        · simp only [Matrix.of_apply]
          have heq : starEdge5 4 k.succ = starEdge5 ((4 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 4 0).succAbove k)) 3 :=
            (by decide : ∀ k' : Fin 3, starEdge5 4 k'.succ = starEdge5 ((4 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 4 0).succAbove k')) 3) k
          rw [heq, pderiv_linStarZ_dz_eq]
          have hne0 : (0 : Fin 5) ≠ (4 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 4 0).succAbove k) :=
            (by decide : ∀ k' : Fin 3, (0 : Fin 5) ≠ (4 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 4 0).succAbove k')) k
          refine linStarZ_ne_zero 0 _ hne0 (hMA_pd _) hdz3 ?_
          rw [hpred_j0 _ hne0.symm, ← pderiv_collapseStarP14_dz, hcoll0, map_zero]
    · by_cases hdz1 : pderiv (Sum.inr 1) P₀ ≠ 0
      · -- `j = 0, i = 1`, 3×3 DIAGONAL on `dz_{12}, dz_{13}, dz_{14}`!
        refine kill_F0_of_delta1_3x3 (j := 0) (i := 1) (by decide) hP₀_ne
          (fun m hm ↦ by rw [hpred_j0 m hm]; exact hcoll0) hA₀_ne hF₀_MA hF₀_c1 hk₀_pos hF₀_zdeg (hcross 1 0)
          (v := fun k : Fin 3 ↦ Sum.inl (Sum.inl (Sum.inr (starEdge5 1 k.succ)))) ?_ ?_
        · intro k u; rcases u with q | p
          · dsimp only; split_ifs <;> intro h <;> cases h
          · intro h; exact (by decide : ∀ (k' : Fin 3) (p' : Pair4), starEdge5 1 k'.succ ≠ upEdge5 1 p') k p
              (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))
        · refine det3_ne_zero_of_diag _ (fun k q hkq ↦ ?_) (fun k ↦ ?_)
          · simp only [Matrix.of_apply]
            exact pderiv_linStarZ_dz_zero 0 _ _
              ((by decide : ∀ k' q' : Fin 3, k' ≠ q' →
                ∀ r : Fin 4, starEdge5 ((1 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 1 0).succAbove q')) r ≠ starEdge5 1 k'.succ) k q hkq) P₀
          · simp only [Matrix.of_apply]
            have heq : starEdge5 1 k.succ = starEdge5 ((1 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 1 0).succAbove k)) 1 :=
              (by decide : ∀ k' : Fin 3, starEdge5 1 k'.succ = starEdge5 ((1 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 1 0).succAbove k')) 1) k
            rw [heq, pderiv_linStarZ_dz_eq]
            have hne0 : (0 : Fin 5) ≠ (1 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 1 0).succAbove k) :=
              (by decide : ∀ k' : Fin 3, (0 : Fin 5) ≠ (1 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 1 0).succAbove k')) k
            refine linStarZ_ne_zero 0 _ hne0 (hMA_pd _) hdz1 ?_
            rw [hpred_j0 _ hne0.symm, ← pderiv_collapseStarP14_dz, hcoll0, map_zero]
      · by_cases hdz2 : pderiv (Sum.inr 2) P₀ ≠ 0
        · -- `j = 0, i = 3`, 3×3 BLOCK-TRIANGULAR on `(dz_{13}, dz_{23}, dx_{4.succAbove r})`!
          obtain ⟨r, hr⟩ := hP0_dx
          refine kill_F0_of_delta1_3x3 (j := 0) (i := 3) (by decide) hP₀_ne
            (fun m hm ↦ by rw [hpred_j0 m hm]; exact hcoll0) hA₀_ne hF₀_MA hF₀_c1 hk₀_pos hF₀_zdeg (hcross 3 0)
            (v := ![Sum.inl (Sum.inl (Sum.inr (starEdge5 3 1))),
                    Sum.inl (Sum.inl (Sum.inr (starEdge5 3 2))),
                    Sum.inl (Sum.inl (Sum.inl ((4 : Fin 5).succAbove r)))]) ?_ ?_
          · intro k u; fin_cases k <;> rcases u with q | p
            · dsimp only; split_ifs <;> intro h <;> cases h
            · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 3 1 ≠ upEdge5 3 p') p (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))
            · dsimp only; split_ifs <;> intro h <;> cases h
            · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 3 2 ≠ upEdge5 3 p') p (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))
            · dsimp only; split_ifs <;> intro h <;> cases h
            · intro h; cases h
          · refine det3_ne_zero_of_col2_block _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · simp only [Matrix.of_apply, Matrix.cons_val_zero]; exact pderiv_linStarZ_dz_zero 0 _ _ (by decide) P₀
            · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.head_cons]; exact pderiv_linStarZ_dz_zero 0 _ _ (by decide) P₀
            · simp only [Matrix.of_apply, Matrix.cons_val_zero]; exact pderiv_linStarZ_dz_zero 0 _ _ (by decide) P₀
            · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.head_cons]; exact pderiv_linStarZ_dz_zero 0 _ _ (by decide) P₀
            · simp only [Matrix.of_apply, Matrix.cons_val_zero]
              have hm : (3 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 3 0).succAbove 0) = 1 := by decide
              have he : starEdge5 3 1 = starEdge5 1 2 := by decide
              rw [hm, he, pderiv_linStarZ_dz_eq]
              refine linStarZ_ne_zero 0 1 (by decide) (hMA_pd _) hdz2 ?_
              rw [hpred_j0 1 (by decide), ← pderiv_collapseStarP14_dz, hcoll0, map_zero]
            · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
              have hm : (3 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 3 0).succAbove 1) = 2 := by decide
              have he : starEdge5 3 2 = starEdge5 2 2 := by decide
              rw [hm, he, pderiv_linStarZ_dz_eq]
              refine linStarZ_ne_zero 0 2 (by decide) (hMA_pd _) hdz2 ?_
              rw [hpred_j0 2 (by decide), ← pderiv_collapseStarP14_dz, hcoll0, map_zero]
            · simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
              have hm : (3 : Fin 5).succAbove ((_p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 3 0).succAbove 2) = 4 := by decide
              rw [hm, pderiv_linStarZ_dx_eq]
              refine linStarZ_ne_zero 0 4 (by decide) (hMA_pd _) hr ?_
              rw [hpred_j0 4 (by decide), ← pderiv_collapseStarP14_dx, hcoll0, map_zero]
        · -- `P₀` uses ONLY `dz_0` (`∂_{dz_0} P₀ ≠ 0`)! Switch to `j = 4, i = 0`!
          push Not at hdz1 hdz2 hdz3
          have hdz0 : pderiv (Sum.inr 0) P₀ ≠ 0 := by
            obtain ⟨q, hq⟩ := hP₀_rpos; fin_cases q
            · exact hq
            · exact absurd hdz1 hq
            · exact absurd hdz2 hq
            · exact absurd hdz3 hq
          by_cases hcoll3 : collapseStarP14 3 P₀ = 0
          · exact hkill_d3_dz0 hcoll3 hdz0
          · -- `collapseStarP14 3 P₀ ≠ 0` and `hdz1 = hdz2 = hdz3 = 0` ⇒ `∂_{dz_0} (collapseStarP14 3 P₀) ≠ 0`!
            obtain ⟨q, hq⟩ := exists_pderiv_dz_ne_zero_of_collapse 3 hP₀_MA hP₀_dz0 hcoll3
            fin_cases q
            · exact hkill_j4_dz0 hq
            · dsimp only at hq; rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, pderiv_collapseStarP14_dz, hdz1, collapseStarP14, eval₂_zero] at hq; exact absurd rfl hq
            · dsimp only at hq; rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, pderiv_collapseStarP14_dz, hdz2, collapseStarP14, eval₂_zero] at hq; exact absurd rfl hq
            · dsimp only at hq; rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, pderiv_collapseStarP14_dz, hdz3, collapseStarP14, eval₂_zero] at hq; exact absurd rfl hq
  · -- Branch 2: `δ_0 = 0` (`collapseStarP14 0 P₀ ≠ 0`)!
    by_cases hdz3_0 : pderiv (Sum.inr (Sum.inr 3)) (collapseStarP14 0 P₀) ≠ 0
    · -- `j = 0, i = 4`, 4×4 DIAGONAL on `dz_{04}, dz_{14}, dz_{24}, dz_{34}`!
      have hdz3_P : pderiv (Sum.inr 3) P₀ ≠ 0 := by
        intro h0; rw [pderiv_collapseStarP14_dz, h0, collapseStarP14, eval₂_zero] at hdz3_0; exact hdz3_0 rfl
      refine kill_G_of_4x4_det_ne_zero 0 4 (by decide)
        (v := fun k : Fin 4 ↦ Sum.inl (Sum.inr (starEdge5 4 k))) ?_ ?_ F₀
        (eval_starCollapse_upper_eq_zero 0 4 (by decide) hA₀_ne hF₀_c1 (hcross 4 0))
      · intro k u; rcases u with q | p
        · dsimp only; split_ifs <;> intro h <;> cases h
        · intro h; exact (by decide : ∀ (k' : Fin 4) (p' : Pair4), starEdge5 4 k' ≠ upEdge5 4 p') k p
            (Sum.inr.inj (Sum.inl.inj h))
      · refine det4_ne_zero_of_diag _ (fun k q hkq ↦ ?_) (fun k ↦ ?_)
        · simp only [Matrix.of_apply]
          have hno : ∀ r : Fin 4, starEdge5 ((4 : Fin 5).succAbove q) r ≠ starEdge5 4 k :=
            (by decide : ∀ k' q' : Fin 4, k' ≠ q' → ∀ r : Fin 4, starEdge5 ((4 : Fin 5).succAbove q') r ≠ starEdge5 4 k') k q hkq
          split_ifs
          · exact pderiv_zPoly14_dz_zero P₀ 0 _ (by
              have hq0 : q = 0 := (by decide : ∀ q' : Fin 4, (4 : Fin 5).succAbove q' = 0 → q' = 0) q ‹_›
              subst hq0; exact hno)
          · exact pderiv_zCollPoly_dz_zero 0 _ _ hno _
        · simp only [Matrix.of_apply]
          have heq : starEdge5 4 k = starEdge5 ((4 : Fin 5).succAbove k) 3 :=
            (by decide : ∀ k' : Fin 4, starEdge5 4 k' = starEdge5 ((4 : Fin 5).succAbove k') 3) k
          rw [heq]; split_ifs with hk0
          · rw [hk0, pderiv_zPoly14_dz_eq]; exact zPoly14_ne_zero hdz3_P 0
          · rw [pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
            refine zCollPoly_ne_zero_of_collapse (Ne.symm hk0) ?_
            rw [hpred_j0 _ hk0, ← pderiv_collapseStarP14_dz]; exact hdz3_0
    · by_cases hdz1_0 : pderiv (Sum.inr (Sum.inr 1)) (collapseStarP14 0 P₀) ≠ 0
      · -- `j = 0, i = 1`, 4×4 COL-0 UPPER-TRIANGULAR on `(dx_{0.succAbove r}, dz_{12}, dz_{13}, dz_{14})`!
        obtain ⟨r, hr⟩ := hP0_dx
        refine kill_G_of_4x4_det_ne_zero 0 1 (by decide)
          (v := ![Sum.inl (Sum.inl ((0 : Fin 5).succAbove r)),
                  Sum.inl (Sum.inr (starEdge5 1 1)),
                  Sum.inl (Sum.inr (starEdge5 1 2)),
                  Sum.inl (Sum.inr (starEdge5 1 3))]) ?_ ?_ F₀
          (eval_starCollapse_upper_eq_zero 0 1 (by decide) hA₀_ne hF₀_c1 (hcross 1 0))
        · intro k u; fin_cases k <;> rcases u with q | p
          · dsimp only; split_ifs <;> intro h <;> cases h
          · intro h; cases h
          · dsimp only; split_ifs <;> intro h <;> cases h
          · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 1 1 ≠ upEdge5 1 p') p (Sum.inr.inj (Sum.inl.inj h))
          · dsimp only; split_ifs <;> intro h <;> cases h
          · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 1 2 ≠ upEdge5 1 p') p (Sum.inr.inj (Sum.inl.inj h))
          · dsimp only; split_ifs <;> intro h <;> cases h
          · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 1 3 ≠ upEdge5 1 p') p (Sum.inr.inj (Sum.inl.inj h))
        · refine det4_ne_zero_of_col0_upper _ (fun k hk0 ↦ ?_) (fun k q hkq ↦ ?_) (fun k ↦ ?_)
          · simp only [Matrix.of_apply, show (1 : Fin 5).succAbove 0 = 0 by decide, ↓reduceIte]
            fin_cases k
            · exact absurd rfl hk0
            · exact pderiv_zPoly14_dz_zero P₀ 0 _ (by decide)
            · exact pderiv_zPoly14_dz_zero P₀ 0 _ (by decide)
            · exact pderiv_zPoly14_dz_zero P₀ 0 _ (by decide)
          · simp only [Matrix.of_apply]
            have hne0 : (1 : Fin 5).succAbove q.succ ≠ 0 :=
              (by decide : ∀ q' : Fin 3, (1 : Fin 5).succAbove q'.succ ≠ 0) q
            rw [ite_eq_right hne0]
            have hv : (![Sum.inl (Sum.inl ((0 : Fin 5).succAbove r)),
                  Sum.inl (Sum.inr (starEdge5 1 1)),
                  Sum.inl (Sum.inr (starEdge5 1 2)),
                  Sum.inl (Sum.inr (starEdge5 1 3))] : Fin 4 → Var25H3) k.succ =
                  Sum.inl (Sum.inr (starEdge5 1 k.succ)) := by fin_cases k <;> rfl
            rw [hv]
            exact pderiv_zCollPoly_dz_zero 0 _ _
              ((by decide : ∀ k' q' : Fin 3, k' ≠ q' →
                ∀ s : Fin 4, starEdge5 ((1 : Fin 5).succAbove q'.succ) s ≠ starEdge5 1 k'.succ) k q hkq) _
          · simp only [Matrix.of_apply]
            fin_cases k
            · simp only [Fin.zero_eta, Matrix.cons_val_zero, show (1 : Fin 5).succAbove 0 = 0 by decide, ↓reduceIte]
              rw [pderiv_zPoly14_dx_eq]; exact zPoly14_ne_zero hr 0
            · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, show (1 : Fin 5).succAbove 1 = 2 by decide,
                show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
              have he : starEdge5 1 1 = starEdge5 2 1 := by decide
              rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
              refine zCollPoly_ne_zero_of_collapse (by decide) ?_
              rw [hpred_j0 2 (by decide), ← pderiv_collapseStarP14_dz]; exact hdz1_0
            · simp only [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, show (1 : Fin 5).succAbove 2 = 3 by decide,
                show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte]
              have he : starEdge5 1 2 = starEdge5 3 1 := by decide
              rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
              refine zCollPoly_ne_zero_of_collapse (by decide) ?_
              rw [hpred_j0 3 (by decide), ← pderiv_collapseStarP14_dz]; exact hdz1_0
            · simp only [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, show (1 : Fin 5).succAbove 3 = 4 by decide,
                show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte]
              have he : starEdge5 1 3 = starEdge5 4 1 := by decide
              rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
              refine zCollPoly_ne_zero_of_collapse (by decide) ?_
              rw [hpred_j0 4 (by decide), ← pderiv_collapseStarP14_dz]; exact hdz1_0
      · by_cases hdz2_0 : pderiv (Sum.inr (Sum.inr 2)) (collapseStarP14 0 P₀) ≠ 0
        · -- `j = 0, i = 3`, 4×4 COL-3 LOWER-TRIANGULAR on `(dz_{03}, dz_{13}, dz_{23}, dx_{4.succAbove r})`!
          have hdz2_P : pderiv (Sum.inr 2) P₀ ≠ 0 := by
            intro h0; rw [pderiv_collapseStarP14_dz, h0, collapseStarP14, eval₂_zero] at hdz2_0; exact hdz2_0 rfl
          obtain ⟨r, hr⟩ := exists_pderiv_dx_ne_zero_of_collapse 0 hP₀_MA hP₀_c1 hcoll0
          refine kill_G_of_4x4_det_ne_zero 0 3 (by decide)
            (v := ![Sum.inl (Sum.inr (starEdge5 3 0)),
                    Sum.inl (Sum.inr (starEdge5 3 1)),
                    Sum.inl (Sum.inr (starEdge5 3 2)),
                    Sum.inl (Sum.inl ((4 : Fin 5).succAbove r))]) ?_ ?_ F₀
            (eval_starCollapse_upper_eq_zero 0 3 (by decide) hA₀_ne hF₀_c1 (hcross 3 0))
          · intro k u; fin_cases k <;> rcases u with q | p
            · dsimp only; split_ifs <;> intro h <;> cases h
            · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 3 0 ≠ upEdge5 3 p') p (Sum.inr.inj (Sum.inl.inj h))
            · dsimp only; split_ifs <;> intro h <;> cases h
            · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 3 1 ≠ upEdge5 3 p') p (Sum.inr.inj (Sum.inl.inj h))
            · dsimp only; split_ifs <;> intro h <;> cases h
            · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 3 2 ≠ upEdge5 3 p') p (Sum.inr.inj (Sum.inl.inj h))
            · dsimp only; split_ifs <;> intro h <;> cases h
            · intro h; cases h
          · refine det4_ne_zero_of_col3_lower _ (fun k hk3 ↦ ?_) (fun k q hkq ↦ ?_) (fun k ↦ ?_)
            · simp only [Matrix.of_apply, show (3 : Fin 5).succAbove 3 = 4 by decide,
                show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte]
              fin_cases k
              · exact pderiv_zCollPoly_dz_zero 0 4 _ (by decide) _
              · exact pderiv_zCollPoly_dz_zero 0 4 _ (by decide) _
              · exact pderiv_zCollPoly_dz_zero 0 4 _ (by decide) _
              · exact absurd rfl hk3
            · simp only [Matrix.of_apply]
              have hv : (![Sum.inl (Sum.inr (starEdge5 3 0)),
                    Sum.inl (Sum.inr (starEdge5 3 1)),
                    Sum.inl (Sum.inr (starEdge5 3 2)),
                    Sum.inl (Sum.inl ((4 : Fin 5).succAbove r))] : Fin 4 → Var25H3) k.castSucc =
                    Sum.inl (Sum.inr (starEdge5 3 k.castSucc)) := by fin_cases k <;> rfl
              rw [hv]
              have hno : ∀ s : Fin 4, starEdge5 ((3 : Fin 5).succAbove q.castSucc) s ≠ starEdge5 3 k.castSucc :=
                (by decide : ∀ k' q' : Fin 3, k' ≠ q' →
                  ∀ s : Fin 4, starEdge5 ((3 : Fin 5).succAbove q'.castSucc) s ≠ starEdge5 3 k'.castSucc) k q hkq
              split_ifs with hq0
              · rw [hq0] at hno; exact pderiv_zPoly14_dz_zero P₀ 0 _ hno
              · exact pderiv_zCollPoly_dz_zero 0 _ _ hno _
            · simp only [Matrix.of_apply]
              fin_cases k
              · simp only [Fin.zero_eta, Matrix.cons_val_zero, show (3 : Fin 5).succAbove 0 = 0 by decide, ↓reduceIte]
                have he : starEdge5 3 0 = starEdge5 0 2 := by decide
                rw [he, pderiv_zPoly14_dz_eq]; exact zPoly14_ne_zero hdz2_P 0
              · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, show (3 : Fin 5).succAbove 1 = 1 by decide,
                  show (1 : Fin 5) ≠ 0 by decide, ↓reduceIte]
                have he : starEdge5 3 1 = starEdge5 1 2 := by decide
                rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
                refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                rw [hpred_j0 1 (by decide), ← pderiv_collapseStarP14_dz]; exact hdz2_0
              · simp only [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, show (3 : Fin 5).succAbove 2 = 2 by decide,
                  show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
                have he : starEdge5 3 2 = starEdge5 2 2 := by decide
                rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
                refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                rw [hpred_j0 2 (by decide), ← pderiv_collapseStarP14_dz]; exact hdz2_0
              · simp only [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, show (3 : Fin 5).succAbove 3 = 4 by decide,
                  show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte]
                rw [pderiv_zCollPoly_dx_eq, pderiv_collapseStarP14_dx]
                refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                rw [hpred_j0 4 (by decide), ← pderiv_collapseStarP14_dx]; exact hr
        · -- `collapseStarP14 0 P₀` uses ONLY `dz_0` (`∂_{dz_0} (collapseStarP14 0 P₀) ≠ 0`, hence `∂_{dz_0} P₀ ≠ 0`)!
          push Not at hdz1_0 hdz2_0 hdz3_0
          have hdz0_0 : pderiv (Sum.inr (Sum.inr 0)) (collapseStarP14 0 P₀) ≠ 0 := by
            obtain ⟨q, hq⟩ := exists_pderiv_dz_ne_zero_of_collapse 0 hP₀_MA hP₀_dz0 hcoll0
            fin_cases q
            · exact hq
            · exact absurd hdz1_0 hq
            · exact absurd hdz2_0 hq
            · exact absurd hdz3_0 hq
          have hdz0_P : pderiv (Sum.inr 0) P₀ ≠ 0 := by
            intro h0; rw [pderiv_collapseStarP14_dz, h0, collapseStarP14, eval₂_zero] at hdz0_0; exact hdz0_0 rfl
          -- Now branch on `δ_3` (`collapseStarP14 3 P₀ = 0` vs `≠ 0`)!
          by_cases hcoll3 : collapseStarP14 3 P₀ = 0
          · exact hkill_d3_dz0 hcoll3 hdz0_P
          · by_cases hdz0_3 : pderiv (Sum.inr (Sum.inr 0)) (collapseStarP14 3 P₀) ≠ 0
            · exact hkill_j4_dz0 hdz0_3
            · by_cases hdz1_3 : pderiv (Sum.inr (Sum.inr 1)) (collapseStarP14 3 P₀) ≠ 0
              · -- `j = 4, i = 1`, 4×4 COL-0 UPPER-TRIANGULAR on `(dx_{0.succAbove r}, dz_{12}, dz_{13}, dz_{14})`!
                have hdz1_P : pderiv (Sum.inr 1) P₀ ≠ 0 := by
                  intro h0; rw [pderiv_collapseStarP14_dz, h0, collapseStarP14, eval₂_zero] at hdz1_3; exact hdz1_3 rfl
                obtain ⟨r, hr⟩ := exists_pderiv_dx_ne_zero_of_collapse 3 hP₀_MA hP₀_c1 hcoll3
                refine kill_G_of_4x4_det_ne_zero 4 1 (by decide)
                  (v := ![Sum.inl (Sum.inl ((0 : Fin 5).succAbove r)),
                          Sum.inl (Sum.inr (starEdge5 1 1)),
                          Sum.inl (Sum.inr (starEdge5 1 2)),
                          Sum.inl (Sum.inr (starEdge5 1 3))]) ?_ ?_ F₀
                  (eval_starCollapse_upper_eq_zero 4 1 (by decide) hA₀_ne hF₀_c1 (hcross 1 4))
                · intro k u; fin_cases k <;> rcases u with q | p
                  · dsimp only; split_ifs <;> intro h <;> cases h
                  · intro h; cases h
                  · dsimp only; split_ifs <;> intro h <;> cases h
                  · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 1 1 ≠ upEdge5 1 p') p (Sum.inr.inj (Sum.inl.inj h))
                  · dsimp only; split_ifs <;> intro h <;> cases h
                  · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 1 2 ≠ upEdge5 1 p') p (Sum.inr.inj (Sum.inl.inj h))
                  · dsimp only; split_ifs <;> intro h <;> cases h
                  · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 1 3 ≠ upEdge5 1 p') p (Sum.inr.inj (Sum.inl.inj h))
                · refine det4_ne_zero_of_col0_upper _ (fun k hk0 ↦ ?_) (fun k q hkq ↦ ?_) (fun k ↦ ?_)
                  · simp only [Matrix.of_apply, show (1 : Fin 5).succAbove 0 = 0 by decide,
                      show (0 : Fin 5) ≠ 4 by decide, ↓reduceIte]
                    fin_cases k
                    · exact absurd rfl hk0
                    · exact pderiv_zCollPoly_dz_zero 4 0 _ (by decide) _
                    · exact pderiv_zCollPoly_dz_zero 4 0 _ (by decide) _
                    · exact pderiv_zCollPoly_dz_zero 4 0 _ (by decide) _
                  · simp only [Matrix.of_apply]
                    have hv : (![Sum.inl (Sum.inl ((0 : Fin 5).succAbove r)),
                          Sum.inl (Sum.inr (starEdge5 1 1)),
                          Sum.inl (Sum.inr (starEdge5 1 2)),
                          Sum.inl (Sum.inr (starEdge5 1 3))] : Fin 4 → Var25H3) k.succ =
                          Sum.inl (Sum.inr (starEdge5 1 k.succ)) := by fin_cases k <;> rfl
                    rw [hv]
                    have hno : ∀ s : Fin 4, starEdge5 ((1 : Fin 5).succAbove q.succ) s ≠ starEdge5 1 k.succ :=
                      (by decide : ∀ k' q' : Fin 3, k' ≠ q' →
                        ∀ s : Fin 4, starEdge5 ((1 : Fin 5).succAbove q'.succ) s ≠ starEdge5 1 k'.succ) k q hkq
                    split_ifs with hq4
                    · rw [hq4] at hno; exact pderiv_zPoly14_dz_zero P₀ 4 _ hno
                    · exact pderiv_zCollPoly_dz_zero 4 _ _ hno _
                  · simp only [Matrix.of_apply]
                    fin_cases k
                    · simp only [Fin.zero_eta, Matrix.cons_val_zero, show (1 : Fin 5).succAbove 0 = 0 by decide,
                        show (0 : Fin 5) ≠ 4 by decide, ↓reduceIte]
                      rw [pderiv_zCollPoly_dx_eq, pderiv_collapseStarP14_dx]
                      refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                      rw [hpred_j4 0 (by decide), ← pderiv_collapseStarP14_dx]; exact hr
                    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, show (1 : Fin 5).succAbove 1 = 2 by decide,
                        show (2 : Fin 5) ≠ 4 by decide, ↓reduceIte]
                      have he : starEdge5 1 1 = starEdge5 2 1 := by decide
                      rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
                      refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                      rw [hpred_j4 2 (by decide), ← pderiv_collapseStarP14_dz]; exact hdz1_3
                    · simp only [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, show (1 : Fin 5).succAbove 2 = 3 by decide,
                        show (3 : Fin 5) ≠ 4 by decide, ↓reduceIte]
                      have he : starEdge5 1 2 = starEdge5 3 1 := by decide
                      rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
                      refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                      rw [hpred_j4 3 (by decide), ← pderiv_collapseStarP14_dz]; exact hdz1_3
                    · simp only [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, show (1 : Fin 5).succAbove 3 = 4 by decide,
                        ↓reduceIte]
                      have he : starEdge5 1 3 = starEdge5 4 1 := by decide
                      rw [he, pderiv_zPoly14_dz_eq]; exact zPoly14_ne_zero hdz1_P 4
              · by_cases hdz2_3 : pderiv (Sum.inr (Sum.inr 2)) (collapseStarP14 3 P₀) ≠ 0
                · -- `j = 4, i = 3`, 4×4 COL-3 LOWER-TRIANGULAR on `(dz_{03}, dz_{13}, dz_{23}, dx_{4.succAbove r})`!
                  obtain ⟨r, hr⟩ := hP0_dx
                  refine kill_G_of_4x4_det_ne_zero 4 3 (by decide)
                    (v := ![Sum.inl (Sum.inr (starEdge5 3 0)),
                            Sum.inl (Sum.inr (starEdge5 3 1)),
                            Sum.inl (Sum.inr (starEdge5 3 2)),
                            Sum.inl (Sum.inl ((4 : Fin 5).succAbove r))]) ?_ ?_ F₀
                    (eval_starCollapse_upper_eq_zero 4 3 (by decide) hA₀_ne hF₀_c1 (hcross 3 4))
                  · intro k u; fin_cases k <;> rcases u with q | p
                    · dsimp only; split_ifs <;> intro h <;> cases h
                    · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 3 0 ≠ upEdge5 3 p') p (Sum.inr.inj (Sum.inl.inj h))
                    · dsimp only; split_ifs <;> intro h <;> cases h
                    · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 3 1 ≠ upEdge5 3 p') p (Sum.inr.inj (Sum.inl.inj h))
                    · dsimp only; split_ifs <;> intro h <;> cases h
                    · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 3 2 ≠ upEdge5 3 p') p (Sum.inr.inj (Sum.inl.inj h))
                    · dsimp only; split_ifs <;> intro h <;> cases h
                    · intro h; cases h
                  · refine det4_ne_zero_of_col3_lower _ (fun k hk3 ↦ ?_) (fun k q hkq ↦ ?_) (fun k ↦ ?_)
                    · simp only [Matrix.of_apply, show (3 : Fin 5).succAbove 3 = 4 by decide, ↓reduceIte]
                      fin_cases k
                      · exact pderiv_zPoly14_dz_zero P₀ 4 _ (by decide)
                      · exact pderiv_zPoly14_dz_zero P₀ 4 _ (by decide)
                      · exact pderiv_zPoly14_dz_zero P₀ 4 _ (by decide)
                      · exact absurd rfl hk3
                    · simp only [Matrix.of_apply]
                      have hne4 : (3 : Fin 5).succAbove q.castSucc ≠ 4 :=
                        (by decide : ∀ q' : Fin 3, (3 : Fin 5).succAbove q'.castSucc ≠ 4) q
                      rw [ite_eq_right hne4]
                      have hv : (![Sum.inl (Sum.inr (starEdge5 3 0)),
                            Sum.inl (Sum.inr (starEdge5 3 1)),
                            Sum.inl (Sum.inr (starEdge5 3 2)),
                            Sum.inl (Sum.inl ((4 : Fin 5).succAbove r))] : Fin 4 → Var25H3) k.castSucc =
                            Sum.inl (Sum.inr (starEdge5 3 k.castSucc)) := by fin_cases k <;> rfl
                      rw [hv]
                      exact pderiv_zCollPoly_dz_zero 4 _ _
                        ((by decide : ∀ k' q' : Fin 3, k' ≠ q' →
                          ∀ s : Fin 4, starEdge5 ((3 : Fin 5).succAbove q'.castSucc) s ≠ starEdge5 3 k'.castSucc) k q hkq) _
                    · simp only [Matrix.of_apply]
                      fin_cases k
                      · simp only [Fin.zero_eta, Matrix.cons_val_zero, show (3 : Fin 5).succAbove 0 = 0 by decide,
                          show (0 : Fin 5) ≠ 4 by decide, ↓reduceIte]
                        have he : starEdge5 3 0 = starEdge5 0 2 := by decide
                        rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
                        refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                        rw [hpred_j4 0 (by decide), ← pderiv_collapseStarP14_dz]; exact hdz2_3
                      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, show (3 : Fin 5).succAbove 1 = 1 by decide,
                          show (1 : Fin 5) ≠ 4 by decide, ↓reduceIte]
                        have he : starEdge5 3 1 = starEdge5 1 2 := by decide
                        rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
                        refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                        rw [hpred_j4 1 (by decide), ← pderiv_collapseStarP14_dz]; exact hdz2_3
                      · simp only [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, show (3 : Fin 5).succAbove 2 = 2 by decide,
                          show (2 : Fin 5) ≠ 4 by decide, ↓reduceIte]
                        have he : starEdge5 3 2 = starEdge5 2 2 := by decide
                        rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
                        refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                        rw [hpred_j4 2 (by decide), ← pderiv_collapseStarP14_dz]; exact hdz2_3
                      · simp only [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, show (3 : Fin 5).succAbove 3 = 4 by decide,
                          ↓reduceIte]
                        rw [pderiv_zPoly14_dx_eq]; exact zPoly14_ne_zero hr 4
                · -- Residual: `P₀_0` uses ONLY `dz_0` AND `P₀_3` uses ONLY `dz_3` (`∂_{dz_3} P₀ ≠ 0`)!
                  push Not at hdz0_3 hdz1_3 hdz2_3
                  have hdz3_3 : pderiv (Sum.inr (Sum.inr 3)) (collapseStarP14 3 P₀) ≠ 0 := by
                    obtain ⟨q, hq⟩ := exists_pderiv_dz_ne_zero_of_collapse 3 hP₀_MA hP₀_dz0 hcoll3
                    fin_cases q
                    · exact absurd hdz0_3 hq
                    · exact absurd hdz1_3 hq
                    · exact absurd hdz2_3 hq
                    · exact hq
                  have hdz3_P : pderiv (Sum.inr 3) P₀ ≠ 0 := by
                    intro h0; rw [pderiv_collapseStarP14_dz, h0, collapseStarP14, eval₂_zero] at hdz3_3; exact hdz3_3 rfl
                  let p23 : Pair4 := ⟨(2, 3), by decide⟩
                  let p12 : Pair4 := ⟨(1, 2), by decide⟩
                  let p13 : Pair4 := ⟨(1, 3), by decide⟩
                  by_cases hy23 : pderiv (Sum.inr (Sum.inl (Sum.inr p23))) (collapseStarP14 0 P₀) ≠ 0
                  · -- Sub-branch A: `j = 0, i = 1`, ROW-0 UPPER-TRIANGULAR on `(dz_{01}, dy_{34}, dy_{24}, dy_{23})`!
                    refine kill_G_of_4x4_det_ne_zero 0 1 (by decide)
                      (v := ![Sum.inl (Sum.inr (starEdge5 1 0)),
                              Sum.inr (upEdge5 2 p23),
                              Sum.inr (upEdge5 3 p23),
                              Sum.inr (upEdge5 4 p23)]) ?_ ?_ F₀
                      (eval_starCollapse_upper_eq_zero 0 1 (by decide) hA₀_ne hF₀_c1 (hcross 1 0))
                    · intro k u; fin_cases k <;> rcases u with q | p
                      · dsimp only; split_ifs <;> intro h <;> cases h
                      · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 1 0 ≠ upEdge5 1 p') p (Sum.inr.inj (Sum.inl.inj h))
                      · dsimp only; split_ifs <;> intro h
                        · exact (by decide : upEdge5 2 p23 ≠ starEdge5 0 0) (Sum.inr.inj h)
                        · exact (by decide : ∀ q' : Fin 4, upEdge5 2 p23 ≠ starEdge5 1 q') q (Sum.inr.inj h)
                      · intro h; cases h
                      · dsimp only; split_ifs <;> intro h
                        · exact (by decide : upEdge5 3 p23 ≠ starEdge5 0 0) (Sum.inr.inj h)
                        · exact (by decide : ∀ q' : Fin 4, upEdge5 3 p23 ≠ starEdge5 1 q') q (Sum.inr.inj h)
                      · intro h; cases h
                      · dsimp only; split_ifs <;> intro h
                        · exact (by decide : upEdge5 4 p23 ≠ starEdge5 0 0) (Sum.inr.inj h)
                        · exact (by decide : ∀ q' : Fin 4, upEdge5 4 p23 ≠ starEdge5 1 q') q (Sum.inr.inj h)
                      · intro h; cases h
                    · refine det4_ne_zero_of_row0_upper _ (fun q hq0 ↦ ?_) (fun k q hkq ↦ ?_) (fun k ↦ ?_)
                      · simp only [Matrix.of_apply, Matrix.cons_val_zero]
                        have hne0 : (1 : Fin 5).succAbove q ≠ 0 :=
                          (by decide : ∀ q' : Fin 4, q' ≠ 0 → (1 : Fin 5).succAbove q' ≠ 0) q hq0
                        rw [ite_eq_right hne0]
                        exact pderiv_zCollPoly_dz_zero 0 _ _
                          ((by decide : ∀ q' : Fin 4, q' ≠ 0 → ∀ s : Fin 4, starEdge5 ((1 : Fin 5).succAbove q') s ≠ starEdge5 1 0) q hq0) _
                      · simp only [Matrix.of_apply]
                        have hne0 : (1 : Fin 5).succAbove q.succ ≠ 0 :=
                          (by decide : ∀ q' : Fin 3, (1 : Fin 5).succAbove q'.succ ≠ 0) q
                        rw [ite_eq_right hne0]
                        fin_cases k <;> fin_cases q
                        · exact absurd rfl hkq
                        · exact pderiv_zCollPoly_dy_zero 0 3 (upEdge5 2 p23) (by decide) (by decide) _
                        · exact pderiv_zCollPoly_dy_zero 0 4 (upEdge5 2 p23) (by decide) (by decide) _
                        · exact pderiv_zCollPoly_dy_zero 0 2 (upEdge5 3 p23) (by decide) (by decide) _
                        · exact absurd rfl hkq
                        · exact pderiv_zCollPoly_dy_zero 0 4 (upEdge5 3 p23) (by decide) (by decide) _
                        · exact pderiv_zCollPoly_dy_zero 0 2 (upEdge5 4 p23) (by decide) (by decide) _
                        · exact pderiv_zCollPoly_dy_zero 0 3 (upEdge5 4 p23) (by decide) (by decide) _
                        · exact absurd rfl hkq
                      · simp only [Matrix.of_apply]
                        fin_cases k
                        · simp only [Fin.zero_eta, Matrix.cons_val_zero, show (1 : Fin 5).succAbove 0 = 0 by decide, ↓reduceIte]
                          have he : starEdge5 1 0 = starEdge5 0 0 := by decide
                          rw [he, pderiv_zPoly14_dz_eq]; exact zPoly14_ne_zero hdz0_P 0
                        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, show (1 : Fin 5).succAbove 1 = 2 by decide,
                            show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
                          rw [pderiv_zCollPoly_dy_eq 0 2 (by decide) p23 (by decide),
                            pderiv_collapseStarP14_dy_no_touch _ p23 (by decide)]
                          refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                          rw [hpred_j0 2 (by decide), ← pderiv_collapseStarP14_dy_no_touch 0 p23 (by decide)]; exact hy23
                        · simp only [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, show (1 : Fin 5).succAbove 2 = 3 by decide,
                            show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte]
                          rw [pderiv_zCollPoly_dy_eq 0 3 (by decide) p23 (by decide),
                            pderiv_collapseStarP14_dy_no_touch _ p23 (by decide)]
                          refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                          rw [hpred_j0 3 (by decide), ← pderiv_collapseStarP14_dy_no_touch 0 p23 (by decide)]; exact hy23
                        · simp only [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, show (1 : Fin 5).succAbove 3 = 4 by decide,
                            show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte]
                          rw [pderiv_zCollPoly_dy_eq 0 4 (by decide) p23 (by decide),
                            pderiv_collapseStarP14_dy_no_touch _ p23 (by decide)]
                          refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                          rw [hpred_j0 4 (by decide), ← pderiv_collapseStarP14_dy_no_touch 0 p23 (by decide)]; exact hy23
                  · by_cases hy12 : pderiv (Sum.inr (Sum.inl (Sum.inr p12))) (collapseStarP14 0 P₀) ≠ 0
                    · -- Sub-branch B: `j = 0, i = 4`, ROW-0 UPPER-TRIANGULAR on `(dz_{04}, dy_{23}, dy_{13}, dy_{12})`!
                      refine kill_G_of_4x4_det_ne_zero 0 4 (by decide)
                        (v := ![Sum.inl (Sum.inr (starEdge5 4 0)),
                                Sum.inr (upEdge5 1 p12),
                                Sum.inr (upEdge5 2 p12),
                                Sum.inr (upEdge5 3 p12)]) ?_ ?_ F₀
                        (eval_starCollapse_upper_eq_zero 0 4 (by decide) hA₀_ne hF₀_c1 (hcross 4 0))
                      · intro k u; fin_cases k <;> rcases u with q | p
                        · dsimp only; split_ifs <;> intro h <;> cases h
                        · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 4 0 ≠ upEdge5 4 p') p (Sum.inr.inj (Sum.inl.inj h))
                        · dsimp only; split_ifs <;> intro h
                          · exact (by decide : upEdge5 1 p12 ≠ starEdge5 0 0) (Sum.inr.inj h)
                          · exact (by decide : ∀ q' : Fin 4, upEdge5 1 p12 ≠ starEdge5 4 q') q (Sum.inr.inj h)
                        · intro h; cases h
                        · dsimp only; split_ifs <;> intro h
                          · exact (by decide : upEdge5 2 p12 ≠ starEdge5 0 0) (Sum.inr.inj h)
                          · exact (by decide : ∀ q' : Fin 4, upEdge5 2 p12 ≠ starEdge5 4 q') q (Sum.inr.inj h)
                        · intro h; cases h
                        · dsimp only; split_ifs <;> intro h
                          · exact (by decide : upEdge5 3 p12 ≠ starEdge5 0 0) (Sum.inr.inj h)
                          · exact (by decide : ∀ q' : Fin 4, upEdge5 3 p12 ≠ starEdge5 4 q') q (Sum.inr.inj h)
                        · intro h; cases h
                      · refine det4_ne_zero_of_row0_upper _ (fun q hq0 ↦ ?_) (fun k q hkq ↦ ?_) (fun k ↦ ?_)
                        · simp only [Matrix.of_apply, Matrix.cons_val_zero]
                          have hne0 : (4 : Fin 5).succAbove q ≠ 0 :=
                            (by decide : ∀ q' : Fin 4, q' ≠ 0 → (4 : Fin 5).succAbove q' ≠ 0) q hq0
                          rw [ite_eq_right hne0]
                          exact pderiv_zCollPoly_dz_zero 0 _ _
                            ((by decide : ∀ q' : Fin 4, q' ≠ 0 → ∀ s : Fin 4, starEdge5 ((4 : Fin 5).succAbove q') s ≠ starEdge5 4 0) q hq0) _
                        · simp only [Matrix.of_apply]
                          have hne0 : (4 : Fin 5).succAbove q.succ ≠ 0 :=
                            (by decide : ∀ q' : Fin 3, (4 : Fin 5).succAbove q'.succ ≠ 0) q
                          rw [ite_eq_right hne0]
                          fin_cases k <;> fin_cases q
                          · exact absurd rfl hkq
                          · exact pderiv_zCollPoly_dy_zero 0 2 (upEdge5 1 p12) (by decide) (by decide) _
                          · exact pderiv_zCollPoly_dy_zero 0 3 (upEdge5 1 p12) (by decide) (by decide) _
                          · exact pderiv_zCollPoly_dy_zero 0 1 (upEdge5 2 p12) (by decide) (by decide) _
                          · exact absurd rfl hkq
                          · exact pderiv_zCollPoly_dy_zero 0 3 (upEdge5 2 p12) (by decide) (by decide) _
                          · exact pderiv_zCollPoly_dy_zero 0 1 (upEdge5 3 p12) (by decide) (by decide) _
                          · exact pderiv_zCollPoly_dy_zero 0 2 (upEdge5 3 p12) (by decide) (by decide) _
                          · exact absurd rfl hkq
                        · simp only [Matrix.of_apply]
                          fin_cases k
                          · simp only [Fin.zero_eta, Matrix.cons_val_zero, show (4 : Fin 5).succAbove 0 = 0 by decide, ↓reduceIte]
                            have he : starEdge5 4 0 = starEdge5 0 3 := by decide
                            rw [he, pderiv_zPoly14_dz_eq]; exact zPoly14_ne_zero hdz3_P 0
                          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, show (4 : Fin 5).succAbove 1 = 1 by decide,
                              show (1 : Fin 5) ≠ 0 by decide, ↓reduceIte]
                            rw [pderiv_zCollPoly_dy_eq 0 1 (by decide) p12 (by decide),
                              pderiv_collapseStarP14_dy_no_touch _ p12 (by decide)]
                            refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                            rw [hpred_j0 1 (by decide), ← pderiv_collapseStarP14_dy_no_touch 0 p12 (by decide)]; exact hy12
                          · simp only [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, show (4 : Fin 5).succAbove 2 = 2 by decide,
                              show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
                            rw [pderiv_zCollPoly_dy_eq 0 2 (by decide) p12 (by decide),
                              pderiv_collapseStarP14_dy_no_touch _ p12 (by decide)]
                            refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                            rw [hpred_j0 2 (by decide), ← pderiv_collapseStarP14_dy_no_touch 0 p12 (by decide)]; exact hy12
                          · simp only [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, show (4 : Fin 5).succAbove 3 = 3 by decide,
                              show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte]
                            rw [pderiv_zCollPoly_dy_eq 0 3 (by decide) p12 (by decide),
                              pderiv_collapseStarP14_dy_no_touch _ p12 (by decide)]
                            refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                            rw [hpred_j0 3 (by decide), ← pderiv_collapseStarP14_dy_no_touch 0 p12 (by decide)]; exact hy12
                    · -- Sub-branch C: `∂_{y12} P₀_0 = ∂_{y23} P₀_0 = 0` ⇒ `∂_{dz_0} (collapseStarP14 2 P₀) ≠ 0`!
                      -- Use `j = 3, i = 0`, 4×4 COL-3 LOWER-TRIANGULAR on `(dz_{01}, dz_{02}, dz_{03}, dx_{4.succAbove r})`!
                      push Not at hy12 hy23
                      have hdz0_2 : pderiv (Sum.inr (Sum.inr 0)) (collapseStarP14 2 P₀) ≠ 0 := by
                        -- Show setting `{y01, y03} ↦ c` in `collapseStarP14 2 (∂_{dz0} P₀)` equals setting `{y12, y23} ↦ c` in `collapseStarP14 0 (∂_{dz0} P₀)`,
                        -- which equals `collapseStarP14 0 (∂_{dz0} P₀) ≠ 0` because `∂_{y12} = ∂_{y23} = 0`!
                        intro h2_zero
                        -- First show `pderiv (Sum.inr (Sum.inl (Sum.inr p))) (collapseStarP14 0 (∂_{dz0} P₀)) = 0` for `p ∈ {p12, p23}`!
                        have hdy0 (p : Pair4) (hp : p = p12 ∨ p = p23) :
                            (collapseStarP14 0 (pderiv (Sum.inr 0) P₀)).degreeOf (Sum.inr (Sum.inl (Sum.inr p))) = 0 := by
                          have hpd0 : pderiv (Sum.inr (Sum.inl (Sum.inr p))) (collapseStarP14 0 (pderiv (Sum.inr 0) P₀)) = 0 := by
                            rw [← pderiv_collapseStarP14_dz, pderiv_comm_n0]
                            rcases hp with rfl | rfl <;> simp [hy12, hy23]
                          have hMA_p : (collapseStarP14 0 (pderiv (Sum.inr 0) P₀)).degreeOf (Sum.inr (Sum.inl (Sum.inr p))) ≤ 1 := by
                            rw [← pderiv_collapseStarP14_dz]
                            refine (pderiv_degreeOf_le_bt _ _ _).trans ?_
                            unfold collapseStarP14; rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
                            have hne' := mem_support_iff.mp hs; rw [P₀.as_sum, eval₂_sum, coeff_sum] at hne'
                            obtain ⟨t, ht, hct⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
                            refine (monomial_le_degreeOf _ (mem_support_iff.mpr hct)).trans ?_
                            rw [eval₂_monomial]; refine (degreeOf_mul_le _ _ _).trans ?_
                            rw [degreeOf_C, zero_add, Finsupp.prod]
                            have hle : ∀ fs : Finset Var14P, (∏ u ∈ fs, (match u with
                                | Sum.inl (Sum.inl r) => (X (Sum.inr (Sum.inl (Sum.inl r))) : MvPolynomial (Unit ⊕ Var14P) K)
                                | Sum.inl (Sum.inr p') => if touchesStar 0 p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))
                                | Sum.inr r => X (Sum.inr (Sum.inr r))) ^ t u).degreeOf (Sum.inr (Sum.inl (Sum.inr p))) ≤
                                ∑ u ∈ fs, if u = Sum.inl (Sum.inr p) then t u else 0 := by
                              intro fs; induction fs using Finset.induction_on with
                              | empty => simp
                              | insert a w ha ih =>
                                rw [Finset.prod_insert ha, Finset.sum_insert ha]
                                refine (degreeOf_mul_le _ _ _).trans (add_le_add ?_ ih)
                                rcases a with (r | p') | r
                                · have hne_u : (Sum.inl (Sum.inl r) : Var14P) ≠ Sum.inl (Sum.inr p) := by intro h; cases h
                                  simp only [hne_u, ↓reduceIte]
                                  have hpow : ∀ n : ℕ, ((X (Sum.inr (Sum.inl (Sum.inl r))) : MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf
                                      (Sum.inr (Sum.inl (Sum.inr p))) = 0 := by
                                    intro n; induction n with
                                    | zero => simp
                                    | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, degreeOf_X]; simp))
                                  exact (hpow (t (Sum.inl (Sum.inl r)))).le
                                · by_cases hpp : p' = p
                                  · subst hpp; simp only [↓reduceIte]
                                    have hnt : touchesStar 0 p' = false := by rcases hp with rfl | rfl <;> decide
                                    simp only [hnt, Bool.false_eq_true, ↓reduceIte]
                                    have hpow : ∀ n : ℕ, ((X (Sum.inr (Sum.inl (Sum.inr p'))) : MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf
                                        (Sum.inr (Sum.inl (Sum.inr p'))) ≤ n := by
                                      intro n; induction n with
                                      | zero => simp
                                      | succ k ihk => rw [pow_succ]; exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp)
                                    exact hpow (t (Sum.inl (Sum.inr p')))
                                  · have hne_u : (Sum.inl (Sum.inr p') : Var14P) ≠ Sum.inl (Sum.inr p) := fun h ↦ hpp (Sum.inr.inj (Sum.inl.inj h))
                                    simp only [hne_u, ↓reduceIte]
                                    have hb : ((if touchesStar 0 p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))) :
                                        MvPolynomial (Unit ⊕ Var14P) K).degreeOf (Sum.inr (Sum.inl (Sum.inr p))) = 0 := by
                                      split_ifs <;> simp [degreeOf_X, hpp, Ne.symm hpp]
                                    have hpow : ∀ n : ℕ, (((if touchesStar 0 p' then X (Sum.inl ()) else X (Sum.inr (Sum.inl (Sum.inr p')))) :
                                        MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf (Sum.inr (Sum.inl (Sum.inr p))) = 0 := by
                                      intro n; induction n with
                                      | zero => simp
                                      | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, hb]))
                                    exact (hpow (t (Sum.inl (Sum.inr p')))).le
                                · have hne_u : (Sum.inr r : Var14P) ≠ Sum.inl (Sum.inr p) := by intro h; cases h
                                  simp only [hne_u, ↓reduceIte]
                                  have hpow : ∀ n : ℕ, ((X (Sum.inr (Sum.inr r)) : MvPolynomial (Unit ⊕ Var14P) K) ^ n).degreeOf
                                      (Sum.inr (Sum.inl (Sum.inr p))) = 0 := by
                                    intro n; induction n with
                                    | zero => simp
                                    | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, degreeOf_X]; simp))
                                  exact (hpow (t (Sum.inr r))).le
                            refine (hle t.support).trans ?_
                            by_cases hmem : Sum.inl (Sum.inr p) ∈ t.support
                            · rw [Finset.sum_eq_single (Sum.inl (Sum.inr p))]
                              · rw [ite_eq_left rfl]; exact (monomial_le_degreeOf _ ht).trans (hP₀_MA _)
                              · intro u _ hu; rw [ite_eq_right hu]
                              · intro h; exact absurd hmem h
                            · rw [Finset.sum_eq_zero]; · omega
                              intro u hu; rw [ite_eq_right (show u ≠ Sum.inl (Sum.inr p) from fun h ↦ hmem (h ▸ hu))]
                          have hsp := eq_killVarBT_add_X_mul_pderiv hMA_p
                          rw [hpd0, mul_zero, add_zero] at hsp; rw [hsp, degreeOf_killVarBT_self]
                        apply hdz0_0; rw [pderiv_collapseStarP14_dz]
                        refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
                        -- Evaluate `collapseStarP14 0 (∂_{dz0} P₀)` at `f` by replacing `p12, p23` with `f (Sum.inl ())` (unchanged by `hdy0`!)
                        -- and notice that equals `collapseStarP14 2 (∂_{dz0} P₀)` evaluated at `f'` (where `y01, y03 ↦ f (Sum.inl ())`) = 0!
                        have heq_f : MvPolynomial.eval f (collapseStarP14 0 (pderiv (Sum.inr 0) P₀)) =
                            MvPolynomial.eval (fun u : Unit ⊕ Var14P ↦ match u with
                              | Sum.inl () => f (Sum.inl ())
                              | Sum.inr (Sum.inl (Sum.inl r)) => f (Sum.inr (Sum.inl (Sum.inl r)))
                              | Sum.inr (Sum.inl (Sum.inr p)) =>
                                  if p = p13 then f (Sum.inr (Sum.inl (Sum.inr p13))) else f (Sum.inl ())
                              | Sum.inr (Sum.inr q) => f (Sum.inr (Sum.inr q))) (collapseStarP14 0 (pderiv (Sum.inr 0) P₀)) := by
                          rw [(collapseStarP14 0 (pderiv (Sum.inr 0) P₀)).as_sum, map_sum, map_sum]
                          refine Finset.sum_congr rfl fun m hm ↦ ?_
                          rw [eval_monomial, eval_monomial]; congr 1
                          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
                          refine Finset.prod_congr rfl fun u _ ↦ ?_
                          rcases u with ⟨⟩ | ((r | p) | q)
                          · rfl
                          · rfl
                          · by_cases hp13 : p = p13
                            · subst hp13; simp
                            · cases htp : touchesStar 0 p with
                              | true =>
                                have hm0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (collapseStarP14_no_touch 0 _ p htp).le)
                                simp [hm0]
                              | false =>
                                have hp1223 : p = p12 ∨ p = p23 :=
                                  (by decide : ∀ p' : Pair4, touchesStar 0 p' = false → p' ≠ ⟨(1, 3), by decide⟩ →
                                    p' = ⟨(1, 2), by decide⟩ ∨ p' = ⟨(2, 3), by decide⟩) p htp hp13
                                have hm0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (hdy0 p hp1223).le)
                                simp [hm0]
                          · rfl
                        rw [heq_f]
                        rw [pderiv_collapseStarP14_dz] at h2_zero
                        have h2_ev := congrArg (MvPolynomial.eval (fun u : Unit ⊕ Var14P ↦ match u with
                          | Sum.inl () => f (Sum.inl ())
                          | Sum.inr (Sum.inl (Sum.inl r)) => f (Sum.inr (Sum.inl (Sum.inl r)))
                          | Sum.inr (Sum.inl (Sum.inr p)) =>
                              if p = p13 then f (Sum.inr (Sum.inl (Sum.inr p13))) else f (Sum.inl ())
                          | Sum.inr (Sum.inr q) => f (Sum.inr (Sum.inr q)))) h2_zero
                        rw [map_zero] at h2_ev; rw [← h2_ev]
                        unfold collapseStarP14; rw [eval_eval₂, eval_eval₂]
                        have hid : ∀ g : Unit ⊕ Var14P → K, (MvPolynomial.eval g).comp C = RingHom.id K := fun _ ↦ by ext a; simp
                        rw [hid]
                        refine congrArg (fun g ↦ MvPolynomial.eval g (pderiv (Sum.inr 0) P₀)) (funext fun u ↦ ?_)
                        rcases u with (r | p) | q
                        · simp
                        · by_cases hp13 : p = p13
                          · subst hp13
                            have ht0 : touchesStar 0 p13 = false := by decide
                            have ht2 : touchesStar 2 p13 = false := by decide
                            simp [ht0, ht2]
                          · dsimp only; split_ifs <;> simp [hp13]
                        · simp
                      obtain ⟨r, hr⟩ := exists_pderiv_dx_ne_zero_of_collapse 3 hP₀_MA hP₀_c1 hcoll3
                      refine kill_G_of_4x4_det_ne_zero 3 0 (by decide)
                        (v := ![Sum.inl (Sum.inr (starEdge5 0 0)),
                                Sum.inl (Sum.inr (starEdge5 0 1)),
                                Sum.inl (Sum.inr (starEdge5 0 2)),
                                Sum.inl (Sum.inl ((4 : Fin 5).succAbove r))]) ?_ ?_ F₀
                        (eval_starCollapse_upper_eq_zero 3 0 (by decide) hA₀_ne hF₀_c1 (hcross 0 3))
                      · intro k u; fin_cases k <;> rcases u with q | p
                        · dsimp only; split_ifs <;> intro h <;> cases h
                        · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 0 0 ≠ upEdge5 0 p') p (Sum.inr.inj (Sum.inl.inj h))
                        · dsimp only; split_ifs <;> intro h <;> cases h
                        · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 0 1 ≠ upEdge5 0 p') p (Sum.inr.inj (Sum.inl.inj h))
                        · dsimp only; split_ifs <;> intro h <;> cases h
                        · intro h; exact (by decide : ∀ p' : Pair4, starEdge5 0 2 ≠ upEdge5 0 p') p (Sum.inr.inj (Sum.inl.inj h))
                        · dsimp only; split_ifs <;> intro h <;> cases h
                        · intro h; cases h
                      · refine det4_ne_zero_of_col3_lower _ (fun k hk3 ↦ ?_) (fun k q hkq ↦ ?_) (fun k ↦ ?_)
                        · simp only [Matrix.of_apply, show (0 : Fin 5).succAbove 3 = 4 by decide,
                            show (4 : Fin 5) ≠ 3 by decide, ↓reduceIte]
                          fin_cases k
                          · exact pderiv_zCollPoly_dz_zero 3 4 _ (by decide) _
                          · exact pderiv_zCollPoly_dz_zero 3 4 _ (by decide) _
                          · exact pderiv_zCollPoly_dz_zero 3 4 _ (by decide) _
                          · exact absurd rfl hk3
                        · simp only [Matrix.of_apply]
                          have hv : (![Sum.inl (Sum.inr (starEdge5 0 0)),
                                Sum.inl (Sum.inr (starEdge5 0 1)),
                                Sum.inl (Sum.inr (starEdge5 0 2)),
                                Sum.inl (Sum.inl ((4 : Fin 5).succAbove r))] : Fin 4 → Var25H3) k.castSucc =
                                Sum.inl (Sum.inr (starEdge5 0 k.castSucc)) := by fin_cases k <;> rfl
                          rw [hv]
                          have hno : ∀ s : Fin 4, starEdge5 ((0 : Fin 5).succAbove q.castSucc) s ≠ starEdge5 0 k.castSucc :=
                            (by decide : ∀ k' q' : Fin 3, k' ≠ q' →
                              ∀ s : Fin 4, starEdge5 ((0 : Fin 5).succAbove q'.castSucc) s ≠ starEdge5 0 k'.castSucc) k q hkq
                          split_ifs with hq3
                          · rw [hq3] at hno; exact pderiv_zPoly14_dz_zero P₀ 3 _ hno
                          · exact pderiv_zCollPoly_dz_zero 3 _ _ hno _
                        · simp only [Matrix.of_apply]
                          fin_cases k
                          · simp only [Fin.zero_eta, Matrix.cons_val_zero, show (0 : Fin 5).succAbove 0 = 1 by decide,
                              show (1 : Fin 5) ≠ 3 by decide, ↓reduceIte]
                            have he : starEdge5 0 0 = starEdge5 1 0 := by decide
                            have hp13 : _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 1 3 = 2 := by decide
                            rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
                            refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                            rw [hp13, ← pderiv_collapseStarP14_dz]; exact hdz0_2
                          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, show (0 : Fin 5).succAbove 1 = 2 by decide,
                              show (2 : Fin 5) ≠ 3 by decide, ↓reduceIte]
                            have he : starEdge5 0 1 = starEdge5 2 0 := by decide
                            have hp23 : _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 2 3 = 2 := by decide
                            rw [he, pderiv_zCollPoly_dz_eq, pderiv_collapseStarP14_dz]
                            refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                            rw [hp23, ← pderiv_collapseStarP14_dz]; exact hdz0_2
                          · simp only [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, show (0 : Fin 5).succAbove 2 = 3 by decide,
                              ↓reduceIte]
                            have he : starEdge5 0 2 = starEdge5 3 0 := by decide
                            rw [he, pderiv_zPoly14_dz_eq]; exact zPoly14_ne_zero hdz0_P 3
                          · simp only [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, show (0 : Fin 5).succAbove 3 = 4 by decide,
                              show (4 : Fin 5) ≠ 3 by decide, ↓reduceIte]
                            have hp43 : _p_GlobalO1Branch2W2_World2N0Finish_predSlot5F 4 3 = 3 := by decide
                            rw [pderiv_zCollPoly_dx_eq, pderiv_collapseStarP14_dx]
                            refine zCollPoly_ne_zero_of_collapse (by decide) ?_
                            rw [hp43, ← pderiv_collapseStarP14_dx]; exact hr

end KillH123

/-! ## 3. Unconditional Closure of `H1 + H2 + H3 ⇒ False` (`false_of_H1_H2_H3`) -/

section CloseH123

variable {K : Type*} [Field K]

private theorem eval₂_PS_eval₂_C_f {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (g : τ → PowerSeries K) (P : MvPolynomial σ K) :
    eval₂ PowerSeries.C g (eval₂ C f P) =
      eval₂ PowerSeries.C (fun u ↦ eval₂ PowerSeries.C g (f u)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq]
  | mul_X p u hp => simp only [eval₂_mul, eval₂_X, hp]

/-- Helper: `IsMA` for `eval₂ C g (killVarBT top4V Q)` when each `g v` is linear in at most one disjoint variable. -/
private theorem isMA_eval₂_disj_f {τ : Type*} [DecidableEq τ]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (g : Vertex 4 → MvPolynomial τ K)
    (hdeg : ∀ (v : Vertex 4) (u : τ), (g v).degreeOf u ≤ 1)
    (hdisj : ∀ (u : τ) (v₁ v₂ : Vertex 4), (g v₁).degreeOf u ≠ 0 → (g v₂).degreeOf u ≠ 0 → v₁ = v₂) :
    IsMA (eval₂ C g (killVarBT top4V Q)) := by
  intro u; rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [(killVarBT top4V Q).as_sum, eval₂_sum, coeff_sum] at hne
  obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine (monomial_le_degreeOf u (mem_support_iff.mpr hcs)).trans ?_
  rw [eval₂_monomial]; refine (degreeOf_mul_le u _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  have hsMA (v : Vertex 4) : s v ≤ 1 :=
    (monomial_le_degreeOf v hs).trans ((degreeOf_killVarBT_le top4V v Q).trans (hMA v))
  have hle : ∀ t : Finset (Vertex 4), (∏ v ∈ t, g v ^ s v).degreeOf u ≤
      ∑ v ∈ t, if (g v).degreeOf u = 0 then 0 else s v := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | insert a w ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine (degreeOf_mul_le u _ _).trans (add_le_add ?_ ih)
      have hpow : ∀ n : ℕ, (g a ^ n).degreeOf u ≤ if (g a).degreeOf u = 0 then 0 else n := by
        intro n; induction n with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ]; refine (degreeOf_mul_le u _ _).trans ?_
          split_ifs at ihk ⊢ with hz
          · rw [hz, add_zero]; exact ihk
          · exact Nat.add_le_add ihk (hdeg a u)
      exact hpow (s a)
  refine (hle s.support).trans ?_
  by_cases hex : ∃ v ∈ s.support, (g v).degreeOf u ≠ 0
  · obtain ⟨v₀, hv₀, hgv₀⟩ := hex
    rw [Finset.sum_eq_single v₀]
    · rw [ite_eq_right hgv₀]; exact hsMA v₀
    · intro v _ hvv₀; split_ifs with hgv
      · rfl
      · exact absurd (hdisj u v v₀ hgv hgv₀) hvv₀
    · intro h; exact absurd hv₀ h
  · push Not at hex
    rw [Finset.sum_eq_zero (fun v hv ↦ by rw [ite_eq_left (hex v hv)])]; omega

/-- 14-variable shifted lower-face polynomial `shiftP14 Q x` (`dx, dy, dz` around `x = ![y 0, y 1, y 2, 0]`). -/
noncomputable def shiftP14 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial Var14P K :=
  eval₂ C (fun v : Vertex 4 ↦
    if weight v = 0 then C (x 0)
    else if weight v = 1 then C (x 1) + X (Sum.inl (Sum.inl (singCoord4 v)))
    else if weight v = 2 then C (x 2) + X (Sum.inl (Sum.inr (pair4Comp (vertexToPair4 v))))
    else if weight v = 3 then C (x 3) + X (Sum.inr (missCoord4 v))
    else 0) (killVarBT top4V Q)

/-- 14-variable shifted upper-face polynomial `shiftF14Up Q x` (NO `dx_0`: `bot4V = x 1`, `singV = x 2 + star_dy`,
`pair4 = x 3 + up_dz`, `lagW3 = Z`). -/
noncomputable def shiftF14Up (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Var10Base ⊕ Fin 4) K :=
  eval₂ C (fun v : Vertex 4 ↦
    if weight v = 0 then C (x 1)
    else if weight v = 1 then C (x 2) + X (Sum.inl (Sum.inl (singCoord4 v)))
    else if weight v = 2 then C (x 3) + X (Sum.inl (Sum.inr (vertexToPair4 v)))
    else if weight v = 3 then X (Sum.inr (missCoord4 v))
    else 0) (killVarBT top4V Q)

private theorem eval_shiftP14 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : Var14P → K) :
    MvPolynomial.eval f (shiftP14 Q x) =
      MvPolynomial.eval (prof0w1w2w3 (x 0) (fun q ↦ x 1 + f (Sum.inl (Sum.inl q)))
        (fun p ↦ x 2 + f (Sum.inl (Sum.inr (pair4Comp p)))) (fun q ↦ x 3 + f (Sum.inr q)))
        (killVarBT top4V Q) := by
  unfold shiftP14; rw [eval_eval₂]
  have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
  rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
  refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
  unfold prof0w1w2w3; split_ifs <;> simp

private theorem eval_shiftF14Up (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : Var10Base ⊕ Fin 4 → K) :
    MvPolynomial.eval f (shiftF14Up Q x) =
      MvPolynomial.eval (prof0w1w2w3 (x 1) (fun q ↦ x 2 + f (Sum.inl (Sum.inl q)))
        (fun p ↦ x 3 + f (Sum.inl (Sum.inr p))) (fun q ↦ f (Sum.inr q)))
        (killVarBT top4V Q) := by
  unfold shiftF14Up; rw [eval_eval₂]
  have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
  rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
  refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
  unfold prof0w1w2w3; split_ifs <;> simp

private theorem isMA_shiftP14 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftP14 Q x) := by
  refine isMA_eval₂_disj_f hMA _ (fun v u ↦ ?_) (fun u v₁ v₂ h1 h2 ↦ ?_)
  · split_ifs
    · simp
    · exact (degreeOf_add_le u _ _).trans (max_le (by simp) (by rw [degreeOf_X]; split_ifs <;> omega))
    · exact (degreeOf_add_le u _ _).trans (max_le (by simp) (by rw [degreeOf_X]; split_ifs <;> omega))
    · exact (degreeOf_add_le u _ _).trans (max_le (by simp) (by rw [degreeOf_X]; split_ifs <;> omega))
    · simp
  · have hv (v : Vertex 4) (h : (if weight v = 0 then C (x 0)
        else if weight v = 1 then C (x 1) + X (Sum.inl (Sum.inl (singCoord4 v)))
        else if weight v = 2 then C (x 2) + X (Sum.inl (Sum.inr (pair4Comp (vertexToPair4 v))))
        else if weight v = 3 then C (x 3) + X (Sum.inr (missCoord4 v))
        else (0 : MvPolynomial Var14P K)).degreeOf u ≠ 0) :
        (weight v = 1 ∧ u = Sum.inl (Sum.inl (singCoord4 v))) ∨
        (weight v = 2 ∧ u = Sum.inl (Sum.inr (pair4Comp (vertexToPair4 v)))) ∨
        (weight v = 3 ∧ u = Sum.inr (missCoord4 v)) := by
      split_ifs at h with hw0 hw1 hw2 hw3
      · simp at h
      · left; refine ⟨hw1, ?_⟩; by_contra hne
        exact h (Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (max_le (by simp) (by rw [degreeOf_X, ite_eq_right hne]))))
      · right; left; refine ⟨hw2, ?_⟩; by_contra hne
        exact h (Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (max_le (by simp) (by rw [degreeOf_X, ite_eq_right hne]))))
      · right; right; refine ⟨hw3, ?_⟩; by_contra hne
        exact h (Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (max_le (by simp) (by rw [degreeOf_X, ite_eq_right hne]))))
      · simp at h
    rcases hv v₁ h1 with ⟨hw1, hu1⟩ | ⟨hw1, hu1⟩ | ⟨hw1, hu1⟩ <;>
    rcases hv v₂ h2 with ⟨hw2, hu2⟩ | ⟨hw2, hu2⟩ | ⟨hw2, hu2⟩
    · rw [← singV_singCoord4 hw1, ← singV_singCoord4 hw2, Sum.inl.inj (Sum.inl.inj (hu1.symm.trans hu2))]
    · rw [hu1] at hu2; cases hu2
    · rw [hu1] at hu2; cases hu2
    · rw [hu1] at hu2; cases hu2
    · have hp := pair4Comp_involutive (vertexToPair4 v₁)
      have hp' := pair4Comp_involutive (vertexToPair4 v₂)
      have hpc : pair4Comp (vertexToPair4 v₁) = pair4Comp (vertexToPair4 v₂) := Sum.inr.inj (Sum.inl.inj (hu1.symm.trans hu2))
      rw [← pair4ToVertex_vertexToPair4 hw1, ← pair4ToVertex_vertexToPair4 hw2, ← hp, ← hp', hpc]
    · rw [hu1] at hu2; cases hu2
    · rw [hu1] at hu2; cases hu2
    · rw [hu1] at hu2; cases hu2
    · rw [← lagW3_missCoord4 hw1, ← lagW3_missCoord4 hw2, Sum.inr.inj (hu1.symm.trans hu2)]

private theorem isMA_shiftF14Up {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftF14Up Q x) := by
  refine isMA_eval₂_disj_f hMA _ (fun v u ↦ ?_) (fun u v₁ v₂ h1 h2 ↦ ?_)
  · split_ifs
    · simp
    · exact (degreeOf_add_le u _ _).trans (max_le (by simp) (by rw [degreeOf_X]; split_ifs <;> omega))
    · exact (degreeOf_add_le u _ _).trans (max_le (by simp) (by rw [degreeOf_X]; split_ifs <;> omega))
    · rw [degreeOf_X]; split_ifs <;> omega
    · simp
  · have hv (v : Vertex 4) (h : (if weight v = 0 then C (x 1)
        else if weight v = 1 then C (x 2) + X (Sum.inl (Sum.inl (singCoord4 v)))
        else if weight v = 2 then C (x 3) + X (Sum.inl (Sum.inr (vertexToPair4 v)))
        else if weight v = 3 then X (Sum.inr (missCoord4 v))
        else (0 : MvPolynomial (Var10Base ⊕ Fin 4) K)).degreeOf u ≠ 0) :
        (weight v = 1 ∧ u = Sum.inl (Sum.inl (singCoord4 v))) ∨
        (weight v = 2 ∧ u = Sum.inl (Sum.inr (vertexToPair4 v))) ∨
        (weight v = 3 ∧ u = Sum.inr (missCoord4 v)) := by
      split_ifs at h with hw0 hw1 hw2 hw3
      · simp at h
      · left; refine ⟨hw1, ?_⟩; by_contra hne
        exact h (Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (max_le (by simp) (by rw [degreeOf_X, ite_eq_right hne]))))
      · right; left; refine ⟨hw2, ?_⟩; by_contra hne
        exact h (Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (max_le (by simp) (by rw [degreeOf_X, ite_eq_right hne]))))
      · right; right; refine ⟨hw3, ?_⟩; by_contra hne
        exact h (by rw [degreeOf_X, ite_eq_right hne])
      · simp at h
    rcases hv v₁ h1 with ⟨hw1, hu1⟩ | ⟨hw1, hu1⟩ | ⟨hw1, hu1⟩ <;>
    rcases hv v₂ h2 with ⟨hw2, hu2⟩ | ⟨hw2, hu2⟩ | ⟨hw2, hu2⟩
    · rw [← singV_singCoord4 hw1, ← singV_singCoord4 hw2, Sum.inl.inj (Sum.inl.inj (hu1.symm.trans hu2))]
    · rw [hu1] at hu2; cases hu2
    · rw [hu1] at hu2; cases hu2
    · rw [hu1] at hu2; cases hu2
    · rw [← pair4ToVertex_vertexToPair4 hw1, ← pair4ToVertex_vertexToPair4 hw2, Sum.inr.inj (Sum.inl.inj (hu1.symm.trans hu2))]
    · rw [hu1] at hu2; cases hu2
    · rw [hu1] at hu2; cases hu2
    · rw [hu1] at hu2; cases hu2
    · rw [← lagW3_missCoord4 hw1, ← lagW3_missCoord4 hw2, Sum.inr.inj (hu1.symm.trans hu2)]

set_option maxHeartbeats 1200000 in
/-- **Unconditional Closure of `H1 + H2 + H3 ⇒ False` (`false_of_H1_H2_H3`):**
uses `edge123Curve 1000 100 1` at a single generic point `x = ![y 0, y 1, y 2, 0]`,
extracts `A₀(up_dz(j)) * U(i) = A₀(up_dz(i)) * U(j)` with `b_x = 0` and fixed `k₀ ≥ 1`,
and kills `F₀ = 0` via `kill_F0_of_A0_cross_eq_H123`! -/
theorem false_of_H1_H2_H3 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hIrr : Irreducible Q) (hFS : FullSupport Q)
    (hc : Consistent5 (polyFn Q))
    (_hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hH1 : ∀ (x₀ x₁ : K) (w₂ : Pair4 → K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof01w2w3 x₀ x₁ w₂ w₃) (killVarBT top4V Q) = 0)
    (hH2 : ∀ (x₀ : K) (w₁ : Fin 4 → K) (w₂ : Pair4 → K),
      MvPolynomial.eval (prof0w1w2w3 x₀ w₁ w₂ (fun _ ↦ 0)) (killVarBT top4V Q) = 0)
    (hH3 : ∀ (x₀ : K) (w₁ : Fin 4 → K) (x₂ : K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof0w1w2w3 x₀ w₁ (fun _ ↦ x₂) w₃) (killVarBT top4V Q) = 0) :
    False := by
  classical
  have hkill_ne : killVarBT top4V Q ≠ 0 := fun h0 ↦ false_of_killVarBT_top4V_eq_zero hMA hIrr hFS h0
  obtain ⟨f₀, hf₀⟩ : ∃ f : Vertex 4 → K, MvPolynomial.eval f (killVarBT top4V Q) ≠ 0 := by
    by_contra hall; push Not at hall; exact hkill_ne (MvPolynomial.funext fun f ↦ by rw [map_zero]; exact hall f)
  -- Step 1: Symbolic `P14_sym(y, dx, dy, dz)` and its generic minimum `wt14`-weight `D_low ∈ [1101, 4604]`!
  let P14_sym : MvPolynomial (Fin 3 ⊕ Var14P) K :=
    eval₂ C (fun v : Vertex 4 ↦
      if weight v = 0 then X (Sum.inl 0)
      else if weight v = 1 then X (Sum.inl 1) + X (Sum.inr (Sum.inl (Sum.inl (singCoord4 v))))
      else if weight v = 2 then X (Sum.inl 2) + X (Sum.inr (Sum.inl (Sum.inr (pair4Comp (vertexToPair4 v)))))
      else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
      else 0) (killVarBT top4V Q)
  have hP14_sym_ev (y : Fin 3 → K) :
      eval₂ C (Sum.elim (fun q ↦ C (y q)) X) P14_sym = shiftP14 Q ![y 0, y 1, y 2, 0] := by
    dsimp only [P14_sym]; unfold shiftP14; rw [eval₂_C_eval₂_C]
    congr 1; funext v; split_ifs <;> simp
  have hP14_sym_ne : P14_sym ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (Sum.elim ![f₀ bot4V, 0, 0] (fun u : Var14P ↦ match u with
      | Sum.inl (Sum.inl q) => f₀ (singV q)
      | Sum.inl (Sum.inr p) => f₀ (pair4ToVertex (pair4Comp p))
      | Sum.inr q => f₀ (lagW3 q)))) h0
    rw [map_zero] at he; dsimp only [P14_sym] at he; rw [eval_eval₂] at he
    have hid : (MvPolynomial.eval (Sum.elim ![f₀ bot4V, 0, 0] (fun u : Var14P ↦ match u with
      | Sum.inl (Sum.inl q) => f₀ (singV q)
      | Sum.inl (Sum.inr p) => f₀ (pair4ToVertex (pair4Comp p))
      | Sum.inr q => f₀ (lagW3 q)))).comp C = RingHom.id K := by ext a; simp
    rw [hid] at he
    change MvPolynomial.eval _ (killVarBT top4V Q) = 0 at he
    have hkill_eq : MvPolynomial.eval (Function.update f₀ top4V 0) (killVarBT top4V Q) =
        MvPolynomial.eval f₀ (killVarBT top4V Q) := by rw [eval_killVarBT, eval_killVarBT]; simp
    apply hf₀; rw [← hkill_eq]
    have hf_eq : Function.update f₀ top4V 0 = (fun v : Vertex 4 ↦
        MvPolynomial.eval (Sum.elim ![f₀ bot4V, 0, 0] (fun u : Var14P ↦ match u with
          | Sum.inl (Sum.inl q) => f₀ (singV q)
          | Sum.inl (Sum.inr p) => f₀ (pair4ToVertex (pair4Comp p))
          | Sum.inr q => f₀ (lagW3 q)))
          (if weight v = 0 then X (Sum.inl 0)
            else if weight v = 1 then X (Sum.inl 1) + X (Sum.inr (Sum.inl (Sum.inl (singCoord4 v))))
            else if weight v = 2 then X (Sum.inl 2) + X (Sum.inr (Sum.inl (Sum.inr (pair4Comp (vertexToPair4 v)))))
            else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
            else 0)) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; have hw4 : weight (top4V : Vertex 4) = 4 := by decide
        simp [hw4, Function.update_self]
      · rw [Function.update_of_ne hv]
        have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
        have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 := by omega
        rcases hc4 with h0' | h1' | h2' | h3'
        · have hvb : v = bot4V := (by decide : ∀ v' : Vertex 4, weight v' = 0 → v' = bot4V) v h0'
          subst hvb; simp [h0']
        · simp [h1', singV_singCoord4 h1']
        · simp [h2', pair4Comp_involutive, pair4ToVertex_vertexToPair4 h2']
        · simp [h3', lagW3_missCoord4 h3']
    rw [hf_eq]; exact he
  let wt14 : Var14P → ℕ := fun u ↦ match u with
    | Sum.inl (Sum.inl _) => 1000
    | Sum.inl (Sum.inr _) => 100
    | Sum.inr _ => 1
  let wP (m : (Fin 3 ⊕ Var14P) →₀ ℕ) : ℕ := ∑ u : Var14P, wt14 u * m (Sum.inr u)
  obtain ⟨mP, hmP_mem, hmP_min⟩ := Finset.exists_min_image P14_sym.support wP (MvPolynomial.support_nonempty.mpr hP14_sym_ne)
  let D_low : ℕ := wP mP
  let mP_R : Var14P →₀ ℕ := mP.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
  let pP_lead : MvPolynomial (Fin 3) K :=
    ∑ m ∈ P14_sym.support.filter (fun m ↦ m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective) = mP_R),
      monomial (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) (P14_sym.coeff m)
  have hpP_lead_ne : pP_lead ≠ 0 := by
    intro h0
    let mP_L : Fin 3 →₀ ℕ := mP.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    have hc0 := congrArg (fun R : MvPolynomial (Fin 3) K ↦ R.coeff mP_L) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_sum, Finset.sum_eq_single mP] at hc0
    · rw [coeff_monomial, ite_eq_left rfl] at hc0; exact mem_support_iff.mp hmP_mem hc0
    · intro s hs hsm
      rw [coeff_monomial, ite_eq_right]; intro heq; apply hsm
      have hsR := (Finset.mem_filter.mp hs).2
      ext u; cases u with
      | inl q => exact congrArg (fun d : Fin 3 →₀ ℕ ↦ d q) heq
      | inr v => exact congrArg (fun d : Var14P →₀ ℕ ↦ d v) hsR
    · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨hmP_mem, rfl⟩))
  have hshiftP14_coeff (y : Fin 3 → K) (μ : Var14P →₀ ℕ) :
      (shiftP14 Q ![y 0, y 1, y 2, 0]).coeff μ =
      MvPolynomial.eval y (∑ m ∈ P14_sym.support.filter (fun m ↦ m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective) = μ),
        monomial (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) (P14_sym.coeff m)) := by
    rw [← hP14_sym_ev y, map_sum, Finset.sum_filter]
    conv_lhs => rw [P14_sym.as_sum]
    rw [eval₂_sum, coeff_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval₂_monomial]
    let mL := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    let mR := m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
    have hsp : (m.prod fun u d ↦ (Sum.elim (fun q ↦ (C (y q) : MvPolynomial Var14P K)) X u) ^ d) =
        C (mL.prod fun q d ↦ y q ^ d) * monomial mR 1 := by
      rw [monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type, map_prod]
      congr 1; refine Finset.prod_congr rfl fun q _ ↦ by simp [mL]
    rw [hsp, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, coeff_monomial]
    by_cases h : mR = μ
    · rw [ite_eq_left h, ite_eq_left h, eval_monomial]
    · rw [ite_eq_right h, ite_eq_right h]
  have hD_bounds : 1101 ≤ D_low ∧ D_low ≤ 4604 := by
    -- Pick a point `y₀` where `eval y₀ pP_lead ≠ 0`, so `mP_R ∈ (shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0]).support`!
    obtain ⟨y₀, hy₀⟩ : ∃ y : Fin 3 → K, MvPolynomial.eval y pP_lead ≠ 0 := by
      by_contra hall; push Not at hall; exact hpP_lead_ne (MvPolynomial.funext fun y ↦ by rw [map_zero]; exact hall y)
    have hmPR_in : mP_R ∈ (shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0]).support := by
      rw [mem_support_iff, hshiftP14_coeff]; exact hy₀
    have hMA0 := isMA_shiftP14 hMA ![y₀ 0, y₀ 1, y₀ 2, 0]
    -- Show `dx`, `dy`, `dz` degrees of `mP_R` are each ≥ 1 (by `hH1`, `hH3`, `hH2`) and ≤ 4, 6, 4!
    have he_pos : 1 ≤ ∑ q : Fin 4, mP_R (Sum.inl (Sum.inl q)) := by
      by_contra hlt
      have h0q (q : Fin 4) : mP_R (Sum.inl (Sum.inl q)) = 0 := by
        have hs0 : ∑ r : Fin 4, mP_R (Sum.inl (Sum.inl r)) = 0 := by omega
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans hs0.le)
      let R : MvPolynomial (Pair4 ⊕ Fin 4) K :=
        eval₂ C (fun u : Var14P ↦ match u with | Sum.inl (Sum.inl _) => 0 | Sum.inl (Sum.inr p) => X (Sum.inl p) | Sum.inr q => X (Sum.inr q))
          (shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0])
      have hR0 : R = 0 := by
        refine MvPolynomial.funext fun g ↦ ?_; rw [map_zero]; dsimp only [R]; rw [eval_eval₂]
        have hid : (MvPolynomial.eval g).comp C = RingHom.id K := by ext a; simp
        rw [hid]; change MvPolynomial.eval _ (shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0]) = 0
        have hfn : (fun u : Var14P ↦ MvPolynomial.eval g (match u with
            | Sum.inl (Sum.inl _) => (0 : MvPolynomial (Pair4 ⊕ Fin 4) K) | Sum.inl (Sum.inr p) => X (Sum.inl p) | Sum.inr q => X (Sum.inr q))) =
            (fun u : Var14P ↦ match u with | Sum.inl (Sum.inl _) => 0 | Sum.inl (Sum.inr p) => g (Sum.inl p) | Sum.inr q => g (Sum.inr q)) := by
          funext u; rcases u with (q | p) | q <;> simp
        rw [hfn, eval_shiftP14]
        have hpr : prof0w1w2w3 (y₀ 0) (fun _ ↦ y₀ 1 + 0) (fun p ↦ y₀ 2 + g (Sum.inl (pair4Comp p))) (fun q ↦ 0 + g (Sum.inr q)) =
            prof01w2w3 (y₀ 0) (y₀ 1) (fun p ↦ y₀ 2 + g (Sum.inl (pair4Comp p))) (fun q ↦ g (Sum.inr q)) := by
          funext v; unfold prof0w1w2w3 prof01w2w3; split_ifs <;> simp
        have hpr' : prof0w1w2w3 ((![y₀ 0, y₀ 1, y₀ 2, 0] : Fin 4 → K) 0)
            (fun _ ↦ (![y₀ 0, y₀ 1, y₀ 2, 0] : Fin 4 → K) 1 + 0)
            (fun p ↦ (![y₀ 0, y₀ 1, y₀ 2, 0] : Fin 4 → K) 2 + g (Sum.inl (pair4Comp p)))
            (fun q ↦ (![y₀ 0, y₀ 1, y₀ 2, 0] : Fin 4 → K) 3 + g (Sum.inr q)) =
            prof01w2w3 (y₀ 0) (y₀ 1) (fun p ↦ y₀ 2 + g (Sum.inl (pair4Comp p))) (fun q ↦ g (Sum.inr q)) := by
          rw [← hpr]; funext v; unfold prof0w1w2w3; split_ifs <;> simp
        rw [hpr']; exact hH1 (y₀ 0) (y₀ 1) (fun p ↦ y₀ 2 + g (Sum.inl (pair4Comp p))) (fun q ↦ g (Sum.inr q))
      let emb : Pair4 ⊕ Fin 4 → Var14P := fun u ↦ match u with | Sum.inl p => Sum.inl (Sum.inr p) | Sum.inr q => Sum.inr q
      have hemb : Function.Injective emb := by
        rintro (p₁ | q₁) (p₂ | q₂) h
        · exact congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj h)
      let mSub : (Pair4 ⊕ Fin 4) →₀ ℕ := mP_R.comapDomain emb (Set.injOn_of_injective hemb)
      have hm_eq : Finsupp.mapDomain emb mSub = mP_R := by
        ext u; rcases u with (q | p) | q
        · rw [h0q q]; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨v, hv⟩; cases v <;> cases hv)
        · exact Finsupp.mapDomain_apply_of_injective hemb mSub (Sum.inl p)
        · exact Finsupp.mapDomain_apply_of_injective hemb mSub (Sum.inr q)
      have hc0 := congrArg (fun S : MvPolynomial (Pair4 ⊕ Fin 4) K ↦ S.coeff mSub) hR0
      rw [AddMonoidAlgebra.coeff_zero] at hc0; dsimp only [R] at hc0
      rw [(shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0]).as_sum, eval₂_sum, coeff_sum, Finset.sum_eq_single mP_R] at hc0
      · rw [eval₂_monomial] at hc0
        have hpr : (mP_R.prod fun u d ↦ (match u with | Sum.inl (Sum.inl _) => (0 : MvPolynomial (Pair4 ⊕ Fin 4) K) | Sum.inl (Sum.inr p) => X (Sum.inl p) | Sum.inr q => X (Sum.inr q)) ^ d) = monomial mSub 1 := by
          rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_eq]
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          refine Finsupp.prod_congr fun u _ ↦ ?_; cases u <;> rfl
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl] at hc0
        exact mem_support_iff.mp hmPR_in hc0
      · intro s _ hsm; rw [eval₂_monomial]
        by_cases hs0 : ∀ q : Fin 4, s (Sum.inl (Sum.inl q)) = 0
        · let sSub := s.comapDomain emb (Set.injOn_of_injective hemb)
          have hs_eq : Finsupp.mapDomain emb sSub = s := by
            ext u; rcases u with (q | p) | q
            · rw [hs0 q]; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨v, hv⟩; cases v <;> cases hv)
            · exact Finsupp.mapDomain_apply_of_injective hemb sSub (Sum.inl p)
            · exact Finsupp.mapDomain_apply_of_injective hemb sSub (Sum.inr q)
          have hpr : (s.prod fun u d ↦ (match u with | Sum.inl (Sum.inl _) => (0 : MvPolynomial (Pair4 ⊕ Fin 4) K) | Sum.inl (Sum.inr p) => X (Sum.inl p) | Sum.inr q => X (Sum.inr q)) ^ d) = monomial sSub 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_eq]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            refine Finsupp.prod_congr fun u _ ↦ ?_; cases u <;> rfl
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro heq; apply hsm; rw [← hs_eq, heq, hm_eq]
        · push Not at hs0; obtain ⟨q, hq⟩ := hs0
          have hzero : (s.prod fun u d ↦ (match u with | Sum.inl (Sum.inl _) => (0 : MvPolynomial (Pair4 ⊕ Fin 4) K) | Sum.inl (Sum.inr p) => X (Sum.inl p) | Sum.inr q' => X (Sum.inr q')) ^ d) = 0 := by
            rw [Finsupp.prod]; refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (zero_pow hq)
          rw [hzero, mul_zero]; rfl
      · intro h; exact absurd hmPR_in h
    have hd_pos : 1 ≤ ∑ p : Pair4, mP_R (Sum.inl (Sum.inr p)) := by
      by_contra hlt
      have h0p (p : Pair4) : mP_R (Sum.inl (Sum.inr p)) = 0 := by
        have hs0 : ∑ p' : Pair4, mP_R (Sum.inl (Sum.inr p')) = 0 := by omega
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)).trans hs0.le)
      let R : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
        eval₂ C (fun u : Var14P ↦ match u with | Sum.inl (Sum.inl q) => X (Sum.inl q) | Sum.inl (Sum.inr _) => 0 | Sum.inr q => X (Sum.inr q))
          (shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0])
      have hR0 : R = 0 := by
        refine MvPolynomial.funext fun g ↦ ?_; rw [map_zero]; dsimp only [R]; rw [eval_eval₂]
        have hid : (MvPolynomial.eval g).comp C = RingHom.id K := by ext a; simp
        rw [hid]; change MvPolynomial.eval _ (shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0]) = 0
        have hfn : (fun u : Var14P ↦ MvPolynomial.eval g (match u with
            | Sum.inl (Sum.inl q) => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K) | Sum.inl (Sum.inr _) => 0 | Sum.inr q => X (Sum.inr q))) =
            (fun u : Var14P ↦ match u with | Sum.inl (Sum.inl q) => g (Sum.inl q) | Sum.inl (Sum.inr _) => 0 | Sum.inr q => g (Sum.inr q)) := by
          funext u; rcases u with (q | p) | q <;> simp
        rw [hfn, eval_shiftP14]
        simpa using hH3 (y₀ 0) (fun q ↦ y₀ 1 + g (Sum.inl q)) (y₀ 2) (fun q ↦ g (Sum.inr q))
      let emb : Fin 4 ⊕ Fin 4 → Var14P := fun u ↦ match u with | Sum.inl q => Sum.inl (Sum.inl q) | Sum.inr q => Sum.inr q
      have hemb : Function.Injective emb := by
        rintro (q₁ | q₁) (q₂ | q₂) h
        · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj h)
      let mSub : (Fin 4 ⊕ Fin 4) →₀ ℕ := mP_R.comapDomain emb (Set.injOn_of_injective hemb)
      have hm_eq : Finsupp.mapDomain emb mSub = mP_R := by
        ext u; rcases u with (q | p) | q
        · exact Finsupp.mapDomain_apply_of_injective hemb mSub (Sum.inl q)
        · rw [h0p p]; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨v, hv⟩; cases v <;> cases hv)
        · exact Finsupp.mapDomain_apply_of_injective hemb mSub (Sum.inr q)
      have hc0 := congrArg (fun S : MvPolynomial (Fin 4 ⊕ Fin 4) K ↦ S.coeff mSub) hR0
      rw [AddMonoidAlgebra.coeff_zero] at hc0; dsimp only [R] at hc0
      rw [(shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0]).as_sum, eval₂_sum, coeff_sum, Finset.sum_eq_single mP_R] at hc0
      · rw [eval₂_monomial] at hc0
        have hpr : (mP_R.prod fun u d ↦ (match u with | Sum.inl (Sum.inl q) => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K) | Sum.inl (Sum.inr _) => 0 | Sum.inr q => X (Sum.inr q)) ^ d) = monomial mSub 1 := by
          rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_eq]
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          refine Finsupp.prod_congr fun u _ ↦ ?_; cases u <;> rfl
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl] at hc0
        exact mem_support_iff.mp hmPR_in hc0
      · intro s _ hsm; rw [eval₂_monomial]
        by_cases hs0 : ∀ p : Pair4, s (Sum.inl (Sum.inr p)) = 0
        · let sSub := s.comapDomain emb (Set.injOn_of_injective hemb)
          have hs_eq : Finsupp.mapDomain emb sSub = s := by
            ext u; rcases u with (q | p) | q
            · exact Finsupp.mapDomain_apply_of_injective hemb sSub (Sum.inl q)
            · rw [hs0 p]; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨v, hv⟩; cases v <;> cases hv)
            · exact Finsupp.mapDomain_apply_of_injective hemb sSub (Sum.inr q)
          have hpr : (s.prod fun u d ↦ (match u with | Sum.inl (Sum.inl q) => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K) | Sum.inl (Sum.inr _) => 0 | Sum.inr q => X (Sum.inr q)) ^ d) = monomial sSub 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_eq]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            refine Finsupp.prod_congr fun u _ ↦ ?_; cases u <;> rfl
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro heq; apply hsm; rw [← hs_eq, heq, hm_eq]
        · push Not at hs0; obtain ⟨p, hp⟩ := hs0
          have hzero : (s.prod fun u d ↦ (match u with | Sum.inl (Sum.inl q) => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K) | Sum.inl (Sum.inr _) => 0 | Sum.inr q => X (Sum.inr q)) ^ d) = 0 := by
            rw [Finsupp.prod]; refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hp) (zero_pow hp)
          rw [hzero, mul_zero]; rfl
      · intro h; exact absurd hmPR_in h
    have hr_pos : 1 ≤ ∑ q : Fin 4, mP_R (Sum.inr q) := by
      by_contra hlt
      have h0q (q : Fin 4) : mP_R (Sum.inr q) = 0 := by
        have hs0 : ∑ r : Fin 4, mP_R (Sum.inr r) = 0 := by omega
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans hs0.le)
      let R : MvPolynomial (Fin 4 ⊕ Pair4) K :=
        eval₂ C (fun u : Var14P ↦ match u with | Sum.inl v => X v | Sum.inr _ => 0) (shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0])
      have hR0 : R = 0 := by
        refine MvPolynomial.funext fun g ↦ ?_; rw [map_zero]; dsimp only [R]; rw [eval_eval₂]
        have hid : (MvPolynomial.eval g).comp C = RingHom.id K := by ext a; simp
        rw [hid]; change MvPolynomial.eval _ (shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0]) = 0
        have hfn : (fun u : Var14P ↦ MvPolynomial.eval g (match u with | Sum.inl v => (X v : MvPolynomial (Fin 4 ⊕ Pair4) K) | Sum.inr _ => 0)) =
            (fun u : Var14P ↦ match u with | Sum.inl v => g v | Sum.inr _ => 0) := by
          funext u; cases u <;> simp
        rw [hfn, eval_shiftP14]
        simpa using hH2 (y₀ 0) (fun q ↦ y₀ 1 + g (Sum.inl q)) (fun p ↦ y₀ 2 + g (Sum.inr (pair4Comp p)))
      let mSub := mP_R.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
      have hm_eq : Finsupp.mapDomain Sum.inl mSub = mP_R := by
        ext u; cases u with
        | inl v => simp [mSub, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        | inr q => rw [h0q q]; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
      have hc0 := congrArg (fun S : MvPolynomial (Fin 4 ⊕ Pair4) K ↦ S.coeff mSub) hR0
      rw [AddMonoidAlgebra.coeff_zero] at hc0; dsimp only [R] at hc0
      rw [(shiftP14 Q ![y₀ 0, y₀ 1, y₀ 2, 0]).as_sum, eval₂_sum, coeff_sum, Finset.sum_eq_single mP_R] at hc0
      · rw [eval₂_monomial] at hc0
        have hpr : (mP_R.prod fun u d ↦ (match u with | Sum.inl v => (X v : MvPolynomial (Fin 4 ⊕ Pair4) K) | Sum.inr _ => 0) ^ d) = monomial mSub 1 := by
          rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_eq]
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl] at hc0
        exact mem_support_iff.mp hmPR_in hc0
      · intro s _ hsm; rw [eval₂_monomial]
        by_cases hs0 : ∀ q : Fin 4, s (Sum.inr q) = 0
        · let sSub := s.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          have hs_eq : Finsupp.mapDomain Sum.inl sSub = s := by
            ext u; cases u with
            | inl v => simp [sSub, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
            | inr q => rw [hs0 q]; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
          have hpr : (s.prod fun u d ↦ (match u with | Sum.inl v => (X v : MvPolynomial (Fin 4 ⊕ Pair4) K) | Sum.inr _ => 0) ^ d) = monomial sSub 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_eq]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro heq; apply hsm; rw [← hs_eq, heq, hm_eq]
        · push Not at hs0; obtain ⟨q, hq⟩ := hs0
          have hzero : (s.prod fun u d ↦ (match u with | Sum.inl v => (X v : MvPolynomial (Fin 4 ⊕ Pair4) K) | Sum.inr _ => 0) ^ d) = 0 := by
            rw [Finsupp.prod]; refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (zero_pow hq)
          rw [hzero, mul_zero]; rfl
      · intro h; exact absurd hmPR_in h
    have hD_eq : D_low = 1000 * (∑ q : Fin 4, mP_R (Sum.inl (Sum.inl q))) +
        100 * (∑ p : Pair4, mP_R (Sum.inl (Sum.inr p))) + (∑ q : Fin 4, mP_R (Sum.inr q)) := by
      dsimp only [D_low, wP, mP_R]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
      simp [wt14]
    have hle1 : ∑ q : Fin 4, mP_R (Sum.inl (Sum.inl q)) ≤ 4 :=
      (Finset.sum_le_sum fun q _ ↦ (monomial_le_degreeOf _ hmPR_in).trans (hMA0 _)).trans (by simp)
    have hle2 : ∑ p : Pair4, mP_R (Sum.inl (Sum.inr p)) ≤ 6 :=
      (Finset.sum_le_sum fun p _ ↦ (monomial_le_degreeOf _ hmPR_in).trans (hMA0 _)).trans (by decide)
    have hle3 : ∑ q : Fin 4, mP_R (Sum.inr q) ≤ 4 :=
      (Finset.sum_le_sum fun q _ ↦ (monomial_le_degreeOf _ hmPR_in).trans (hMA0 _)).trans (by simp)
    omega
  -- Step 2: Symbolic `F14_sym(y, star_dy, up_dz, Z)` (NO `dx_0`!) and its generic minimum `wt14_up`-weight `N₀`!
  let F14_sym : MvPolynomial (Fin 3 ⊕ (Var10Base ⊕ Fin 4)) K :=
    eval₂ C (fun v : Vertex 4 ↦
      if weight v = 0 then X (Sum.inl 1)
      else if weight v = 1 then X (Sum.inl 2) + X (Sum.inr (Sum.inl (Sum.inl (singCoord4 v))))
      else if weight v = 2 then X (Sum.inr (Sum.inl (Sum.inr (vertexToPair4 v))))
      else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
      else 0) (killVarBT top4V Q)
  have hF14_sym_ev (y : Fin 3 → K) :
      eval₂ C (Sum.elim (fun q ↦ C (y q)) X) F14_sym = shiftF14Up Q ![y 0, y 1, y 2, 0] := by
    dsimp only [F14_sym]; unfold shiftF14Up; rw [eval₂_C_eval₂_C]
    congr 1; funext v; split_ifs <;> simp
  have hF14_sym_ne : F14_sym ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (Sum.elim ![0, f₀ bot4V, 0] (fun u : Var10Base ⊕ Fin 4 ↦ match u with
      | Sum.inl (Sum.inl q) => f₀ (singV q)
      | Sum.inl (Sum.inr p) => f₀ (pair4ToVertex p)
      | Sum.inr q => f₀ (lagW3 q)))) h0
    rw [map_zero] at he; dsimp only [F14_sym] at he; rw [eval_eval₂] at he
    have hid : (MvPolynomial.eval (Sum.elim ![0, f₀ bot4V, 0] (fun u : Var10Base ⊕ Fin 4 ↦ match u with
      | Sum.inl (Sum.inl q) => f₀ (singV q)
      | Sum.inl (Sum.inr p) => f₀ (pair4ToVertex p)
      | Sum.inr q => f₀ (lagW3 q)))).comp C = RingHom.id K := by ext a; simp
    rw [hid] at he
    change MvPolynomial.eval _ (killVarBT top4V Q) = 0 at he
    have hkill_eq : MvPolynomial.eval (Function.update f₀ top4V 0) (killVarBT top4V Q) =
        MvPolynomial.eval f₀ (killVarBT top4V Q) := by rw [eval_killVarBT, eval_killVarBT]; simp
    apply hf₀; rw [← hkill_eq]
    have hf_eq : Function.update f₀ top4V 0 = (fun v : Vertex 4 ↦
        MvPolynomial.eval (Sum.elim ![0, f₀ bot4V, 0] (fun u : Var10Base ⊕ Fin 4 ↦ match u with
          | Sum.inl (Sum.inl q) => f₀ (singV q)
          | Sum.inl (Sum.inr p) => f₀ (pair4ToVertex p)
          | Sum.inr q => f₀ (lagW3 q)))
          (if weight v = 0 then X (Sum.inl 1)
            else if weight v = 1 then X (Sum.inl 2) + X (Sum.inr (Sum.inl (Sum.inl (singCoord4 v))))
            else if weight v = 2 then X (Sum.inr (Sum.inl (Sum.inr (vertexToPair4 v))))
            else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
            else 0)) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; have hw4 : weight (top4V : Vertex 4) = 4 := by decide
        simp [hw4, Function.update_self]
      · rw [Function.update_of_ne hv]
        have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
        have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 := by omega
        rcases hc4 with h0' | h1' | h2' | h3'
        · have hvb : v = bot4V := (by decide : ∀ v' : Vertex 4, weight v' = 0 → v' = bot4V) v h0'
          subst hvb; simp [h0']
        · simp [h1', singV_singCoord4 h1']
        · simp [h2', pair4ToVertex_vertexToPair4 h2']
        · simp [h3', lagW3_missCoord4 h3']
    rw [hf_eq]; exact he
  let wt14_up : Var10Base ⊕ Fin 4 → ℕ := fun u ↦ match u with
    | Sum.inl (Sum.inl _) => 100
    | Sum.inl (Sum.inr _) => 1
    | Sum.inr _ => D_low
  let wF (m : (Fin 3 ⊕ (Var10Base ⊕ Fin 4)) →₀ ℕ) : ℕ := ∑ u : Var10Base ⊕ Fin 4, wt14_up u * m (Sum.inr u)
  obtain ⟨mF, hmF_mem, hmF_min⟩ := Finset.exists_min_image F14_sym.support wF (MvPolynomial.support_nonempty.mpr hF14_sym_ne)
  let N₀ : ℕ := wF mF
  let mF_R : (Var10Base ⊕ Fin 4) →₀ ℕ := mF.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
  let pF_lead : MvPolynomial (Fin 3) K :=
    ∑ m ∈ F14_sym.support.filter (fun m ↦ m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective) = mF_R),
      monomial (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) (F14_sym.coeff m)
  have hpF_lead_ne : pF_lead ≠ 0 := by
    intro h0
    let mF_L : Fin 3 →₀ ℕ := mF.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    have hc0 := congrArg (fun R : MvPolynomial (Fin 3) K ↦ R.coeff mF_L) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_sum, Finset.sum_eq_single mF] at hc0
    · rw [coeff_monomial, ite_eq_left rfl] at hc0; exact mem_support_iff.mp hmF_mem hc0
    · intro s hs hsm
      rw [coeff_monomial, ite_eq_right]; intro heq; apply hsm
      have hsR := (Finset.mem_filter.mp hs).2
      ext u; cases u with
      | inl q => exact congrArg (fun d : Fin 3 →₀ ℕ ↦ d q) heq
      | inr v => exact congrArg (fun d : (Var10Base ⊕ Fin 4) →₀ ℕ ↦ d v) hsR
    · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨hmF_mem, rfl⟩))
  -- Step 3: `A_t`, `mA ≤ 6`, `pA_lead ≠ 0`, `pα3 ≠ 0`, `pAb3 ≠ 0` (exact same locus as `layer1_peel_H3`)!
  let A_t : MvPolynomial (Fin 3) K :=
    eval₂ C (fun i : Fin 4 ↦ match i with | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => 0) (allDegA Q)
  have hA_t_ev (y : Fin 3 → K) : MvPolynomial.eval y A_t = MvPolynomial.eval ![y 0, y 1, y 2, 0] (allDegA Q) := by
    dsimp only [A_t]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (allDegA Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (allDegA Q)) (funext fun q ↦ ?_)
    fin_cases q <;> simp
  have hA_t_ne : A_t ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ : ∃ z : Fin 4 → K, MvPolynomial.eval z (splitRegPoly Q) ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg (MvPolynomial.funext fun z ↦ by rw [map_zero]; exact hall z)
    have hsrz := (eval_splitRegPoly_ne_zero_iff Q z).mp hz
    have hx4 : x4Val Q z = 0 := by unfold x4Val; simp [hβ]
    have he := congrArg (MvPolynomial.eval ![z 1, z 2, z 3]) h0
    rw [hA_t_ev, map_zero] at he
    have hs4 : ![(![z 1, z 2, z 3] : Fin 3 → K) 0, (![z 1, z 2, z 3] : Fin 3 → K) 1,
        (![z 1, z 2, z 3] : Fin 3 → K) 2, 0] = shift4Val Q z := by
      funext q; fin_cases q <;> simp [shift4Val, hx4]
    rw [hs4] at he; exact hsrz.2.2.2 he
  have hA_t_deg2 : A_t.degreeOf 2 ≤ 6 := by
    have hA_eq : A_t = eval₂ C (fun v : Vertex 4 ↦
        if weight v = 0 then X 0
        else if weight v = 1 then X 1
        else if weight v = 2 then X 2
        else 0) (pderiv top4V Q) := by
      refine MvPolynomial.funext fun y ↦ ?_
      rw [hA_t_ev, eval_eval₂]
      have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ (allDegA Q) = MvPolynomial.eval _ (pderiv top4V Q)
      rw [← eval_pderiv_top4V_splitProfX hMA]
      refine congrArg (fun g ↦ MvPolynomial.eval g (pderiv top4V Q)) (funext fun v ↦ ?_)
      have hx4 : x4Val Q ![y 0, y 1, y 2, 0] = 0 := by unfold x4Val; simp [hβ]
      have hsp := congrFun (splitProfX_eq_weightFin5 Q ![y 0, y 1, y 2, 0]) v
      rw [hsp]; have hle := Cube.CountingCompletion.weight_le v
      have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
      rcases hc4 with h | h | h | h | h
      · have hw : weightFin5 v = 0 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 1 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 2 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 3 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 4 := Fin.ext h; simp [h, hw, hx4]
    rw [hA_eq, degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
    have hmne := mem_support_iff.mp hm
    rw [(pderiv top4V Q).as_sum, eval₂_sum, coeff_sum] at hmne
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
    refine (monomial_le_degreeOf (2 : Fin 3) (mem_support_iff.mpr hcs)).trans ?_
    rw [eval₂_monomial]; refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    have hdeg_X_pow (q : Fin 3) (n : ℕ) :
        ((X q : MvPolynomial (Fin 3) K) ^ n).degreeOf 2 ≤ if q = 2 then n else 0 := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]; refine (degreeOf_mul_le _ _ _).trans ?_
        have h1 : (X q : MvPolynomial (Fin 3) K).degreeOf 2 ≤ if q = 2 then 1 else 0 := by
          by_cases hq : q = 2
          · subst hq; simp
          · simp [degreeOf_X, hq, Ne.symm hq]
        have h2 := add_le_add ih h1; split_ifs at h2 ⊢ <;> omega
    have hsum_le : ∀ t : Finset (Vertex 4),
        (∏ v ∈ t, (if weight v = 0 then (X 0 : MvPolynomial (Fin 3) K)
          else if weight v = 1 then X 1 else if weight v = 2 then X 2 else 0) ^ s v).degreeOf 2 ≤
        ∑ v ∈ t, if weight v = 2 then s v else 0 := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert a w ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine (degreeOf_mul_le _ _ _).trans (add_le_add ?_ ih)
        by_cases h0 : weight a = 0
        · simp only [h0, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide]; exact (hdeg_X_pow 0 (s a)).trans (by simp)
        by_cases h1 : weight a = 1
        · simp only [h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; exact (hdeg_X_pow 1 (s a)).trans (by simp)
        by_cases h2 : weight a = 2
        · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact (hdeg_X_pow 2 (s a)).trans (by simp)
        · simp only [h0, h1, h2, ↓reduceIte]; cases s a <;> simp
    refine (hsum_le s.support).trans ?_
    have hsMA : ∀ v, s v ≤ 1 := fun v ↦ (monomial_le_degreeOf v hs).trans ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
    calc ∑ v ∈ s.support, (if weight v = 2 then s v else 0)
        ≤ ∑ v ∈ s.support, (if weight v = 2 then (1 : ℕ) else 0) :=
          Finset.sum_le_sum fun v _ ↦ by split_ifs <;> [exact hsMA v; exact le_rfl]
      _ ≤ ∑ v : Vertex 4, (if weight v = 2 then (1 : ℕ) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 6 := by decide
  obtain ⟨mA_m, hmA_mem, hmA_min⟩ := Finset.exists_min_image A_t.support (fun m ↦ m 2) (MvPolynomial.support_nonempty.mpr hA_t_ne)
  let mA : ℕ := mA_m 2
  have hmA_le6 : mA ≤ 6 := (monomial_le_degreeOf (2 : Fin 3) hmA_mem).trans hA_t_deg2
  let pA_lead : MvPolynomial (Fin 3) K :=
    ∑ m ∈ A_t.support.filter (fun m ↦ m 2 = mA),
      monomial (Finsupp.single 1 (m 0) + Finsupp.single 2 (m 1)) (A_t.coeff m)
  have hpA_lead_ne : pA_lead ≠ 0 := by
    intro h0
    let k₀ : Fin 3 →₀ ℕ := Finsupp.single 1 (mA_m 0) + Finsupp.single 2 (mA_m 1)
    have hc0 := congrArg (fun R : MvPolynomial (Fin 3) K ↦ R.coeff k₀) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_sum, Finset.sum_eq_single mA_m] at hc0
    · rw [coeff_monomial, ite_eq_left rfl] at hc0; exact mem_support_iff.mp hmA_mem hc0
    · intro s hs hsm; rw [coeff_monomial, ite_eq_right]; intro heq; apply hsm
      have hs2 : s 2 = mA := (Finset.mem_filter.mp hs).2
      ext q; fin_cases q
      · have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq; simpa [k₀] using this
      · have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq; simpa [k₀] using this
      · exact hs2
    · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨hmA_mem, rfl⟩))
  let pα3 : MvPolynomial (Fin 3) K :=
    eval₂ C (fun q : Fin 3 ↦ match q with | 0 => X 1 | 1 => X 2 | 2 => 0) (allDegAlpha Q)
  let pAb3 : MvPolynomial (Fin 3) K :=
    eval₂ C (fun q : Fin 4 ↦ match q with | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => 0) (allDegA Q)
  have hα_ne : pα3 ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ : ∃ z : Fin 4 → K, MvPolynomial.eval z (splitRegPoly Q) ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg (MvPolynomial.funext fun z ↦ by rw [map_zero]; exact hall z)
    have hsrz := (eval_splitRegPoly_ne_zero_iff Q z).mp hz
    have hx4 : x4Val Q z = 0 := by unfold x4Val; simp [hβ]
    have he := congrArg (MvPolynomial.eval ![0, z 2, z 3]) h0
    rw [map_zero] at he; dsimp only [pα3] at he; rw [eval_eval₂] at he
    have hid : (MvPolynomial.eval ![0, z 2, z 3]).comp C = RingHom.id K := by ext a; simp
    rw [hid] at he
    have hmt : (fun q : Fin 3 ↦ MvPolynomial.eval ![0, z 2, z 3] (match q with | 0 => X 1 | 1 => X 2 | 2 => (0 : MvPolynomial (Fin 3) K))) =
        midTriple (shift4Val Q z) := by funext q; fin_cases q <;> simp [midTriple, shift4Val, hx4]
    rw [hmt] at he; exact hsrz.2.1 he
  have hAb_ne : pAb3 ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ : ∃ z : Fin 4 → K, MvPolynomial.eval z (splitRegPoly Q) ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg (MvPolynomial.funext fun z ↦ by rw [map_zero]; exact hall z)
    have hsrz := (eval_splitRegPoly_ne_zero_iff Q z).mp hz
    have hx4 : x4Val Q z = 0 := by unfold x4Val; simp [hβ]
    have he := congrArg (MvPolynomial.eval ![z 1, z 2, z 3]) h0
    rw [map_zero] at he; dsimp only [pAb3] at he; rw [eval_eval₂] at he
    have hid : (MvPolynomial.eval ![z 1, z 2, z 3]).comp C = RingHom.id K := by ext a; simp
    rw [hid] at he
    have hs4 : (fun q : Fin 4 ↦ MvPolynomial.eval ![z 1, z 2, z 3] (match q with | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => (0 : MvPolynomial (Fin 3) K))) =
        shift4Val Q z := by funext q; fin_cases q <;> simp [shift4Val, hx4]
    rw [hs4] at he; exact hsrz.2.2.2 he
  -- Step 4: Pick ONE generic point `y : Fin 3 → K` where `R3 := pα3 * pAb3 * pA_lead * pP_lead * pF_lead ≠ 0`!
  let R3 : MvPolynomial (Fin 3) K := pα3 * pAb3 * pA_lead * pP_lead * pF_lead
  have hR3_ne : R3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα_ne hAb_ne) hpA_lead_ne) hpP_lead_ne) hpF_lead_ne
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → K, MvPolynomial.eval y R3 ≠ 0 := by
    by_contra hall; push Not at hall; exact hR3_ne (MvPolynomial.funext fun y ↦ by rw [map_zero]; exact hall y)
  dsimp only [R3] at hy; simp only [map_mul] at hy
  let x : Fin 4 → K := ![y 0, y 1, y 2, 0]
  have hαx : MvPolynomial.eval (midTriple x) (allDegAlpha Q) ≠ 0 := by
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))
    dsimp only [pα3] at h1; rw [eval_eval₂] at h1
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext a; simp
    rw [hid] at h1
    have hmt : (fun q : Fin 3 ↦ MvPolynomial.eval y (match q with | 0 => X 1 | 1 => X 2 | 2 => (0 : MvPolynomial (Fin 3) K))) =
        midTriple x := by funext q; fin_cases q <;> simp [midTriple, x]
    rw [hmt] at h1; exact h1
  have hAx : MvPolynomial.eval x (allDegA Q) ≠ 0 := by
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))
    dsimp only [pAb3] at h1; rw [eval_eval₂] at h1
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext a; simp
    rw [hid] at h1
    have hmt : (fun q : Fin 4 ↦ MvPolynomial.eval y (match q with | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => (0 : MvPolynomial (Fin 3) K))) = x := by
      funext q; fin_cases q <;> simp [x]
    rw [hmt] at h1; exact h1
  have hAleady : MvPolynomial.eval y pA_lead ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
  have hPleady : MvPolynomial.eval y pP_lead ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
  have hFleady : MvPolynomial.eval y pF_lead ≠ 0 := right_ne_zero_of_mul hy
  -- Extract `P₀ := C cZ * wHomogPart wt14 D_low (shiftP14 Q x)` and `F₀ := wHomogPart wt14_up N₀ (shiftF14Up Q x)`!
  let cZ : K := -(MvPolynomial.eval x (allDegA Q))⁻¹
  have hcZ_ne : cZ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hAx)
  have hP14_min (μ : Var14P →₀ ℕ) (hμ : μ ∈ (shiftP14 Q x).support) : D_low ≤ μ.sum (fun u d ↦ wt14 u * d) := by
    have hne := mem_support_iff.mp hμ; rw [hshiftP14_coeff y μ, map_sum] at hne
    obtain ⟨m, hm, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hm_supp, hm_eq⟩ := Finset.mem_filter.mp hm
    have hle := hmP_min m hm_supp
    have hsum_eq : μ.sum (fun u d ↦ wt14 u * d) = wP m := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; dsimp only [wP]; rw [← hm_eq]; rfl
    rw [hsum_eq]; exact hle
  let P₀_raw : MvPolynomial Var14P K := wHomogPart wt14 D_low (shiftP14 Q x)
  let P₀ : MvPolynomial Var14P K := C cZ * P₀_raw
  have hP₀_raw_ne : P₀_raw ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun R : MvPolynomial Var14P K ↦ R.coeff mP_R) h0
    have hw : mP_R.sum (fun u d ↦ wt14 u * d) = D_low := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; rfl
    rw [AddMonoidAlgebra.coeff_zero, coeff_wHomogPart_n0, ite_eq_left hw, hshiftP14_coeff] at hc0
    exact hPleady hc0
  have hP₀_ne : P₀ ≠ 0 := mul_ne_zero (C_ne_zero.mpr hcZ_ne) hP₀_raw_ne
  have hP₀_MA : IsMA P₀ := fun u ↦ (degreeOf_mul_le u _ _).trans
    (by rw [degreeOf_C, zero_add]; exact isMA_wHomogPart_n0 wt14 D_low (isMA_shiftP14 hMA x) u)
  -- `P₀` inherits `c1`, `c2`, `dz0`, and `rpos` from `H1`, `H3`, `H2`!
  have hP₀_c1 (c : K) (dy : Pair4 → K) (dz : Fin 4 → K) :
      MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => dy p | Sum.inr q => dz q) P₀ = 0 := by
    dsimp only [P₀]; rw [map_mul, eval_C]
    suffices h : MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => dy p | Sum.inr q => dz q) P₀_raw = 0 by rw [h, mul_zero]
    let qP : Polynomial K := eval₂ Polynomial.C (fun u : Var14P ↦ match u with
      | Sum.inl (Sum.inl _) => Polynomial.C c * Polynomial.X ^ 1000
      | Sum.inl (Sum.inr p) => Polynomial.C (dy p) * Polynomial.X ^ 100
      | Sum.inr q => Polynomial.C (dz q) * Polynomial.X) (shiftP14 Q x)
    have hq0 : qP = 0 := by
      refine Polynomial.funext fun t ↦ ?_; rw [Polynomial.eval_zero]; dsimp only [qP]
      change Polynomial.evalRingHom t _ = 0; rw [MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
      rw [hid]; change MvPolynomial.eval _ (shiftP14 Q x) = 0; rw [eval_shiftP14]
      rw [← hH1 (x 0) (x 1 + c * t ^ 1000) (fun p ↦ x 2 + dy (pair4Comp p) * t ^ 100) (fun q ↦ x 3 + dz q * t)]
      refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
      unfold prof0w1w2w3 prof01w2w3; split_ifs <;> simp
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff D_low) hq0
    rw [Polynomial.coeff_zero] at hc
    suffices h_eq : MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => dy p | Sum.inr q => dz q) P₀_raw = qP.coeff D_low by
      rw [h_eq]; exact hc
    dsimp only [qP, P₀_raw, wHomogPart]; conv_rhs => rw [(shiftP14 Q x).as_sum]
    rw [eval₂_sum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval₂_monomial, eval_monomial]
    have hpr : (m.prod fun u d ↦ (match u with
        | Sum.inl (Sum.inl _) => Polynomial.C c * Polynomial.X ^ 1000
        | Sum.inl (Sum.inr p) => Polynomial.C (dy p) * Polynomial.X ^ 100
        | Sum.inr q => Polynomial.C (dz q) * Polynomial.X) ^ d) =
        Polynomial.C (m.prod fun u d ↦ (match u with | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => dy p | Sum.inr q => dz q) ^ d) *
          Polynomial.X ^ (m.sum fun u d ↦ wt14 u * d) := by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.sum]
      induction m.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
        rcases a with (q | p) | q
        · simp only [wt14, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
        · simp only [wt14, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
        · simp only [wt14, one_mul, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
    rw [hpr, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : m.sum (fun u d ↦ wt14 u * d) = D_low
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  have hP₀_c2 (dx : Fin 4 → K) (c : K) (dz : Fin 4 → K) :
      MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr _) => c | Sum.inr q => dz q) P₀ = 0 := by
    dsimp only [P₀]; rw [map_mul, eval_C]
    suffices h : MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr _) => c | Sum.inr q => dz q) P₀_raw = 0 by rw [h, mul_zero]
    let qP : Polynomial K := eval₂ Polynomial.C (fun u : Var14P ↦ match u with
      | Sum.inl (Sum.inl q) => Polynomial.C (dx q) * Polynomial.X ^ 1000
      | Sum.inl (Sum.inr _) => Polynomial.C c * Polynomial.X ^ 100
      | Sum.inr q => Polynomial.C (dz q) * Polynomial.X) (shiftP14 Q x)
    have hq0 : qP = 0 := by
      refine Polynomial.funext fun t ↦ ?_; rw [Polynomial.eval_zero]; dsimp only [qP]
      change Polynomial.evalRingHom t _ = 0; rw [MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
      rw [hid]; change MvPolynomial.eval _ (shiftP14 Q x) = 0; rw [eval_shiftP14]
      rw [← hH3 (x 0) (fun q ↦ x 1 + dx q * t ^ 1000) (x 2 + c * t ^ 100) (fun q ↦ x 3 + dz q * t)]
      refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
      unfold prof0w1w2w3; split_ifs <;> simp
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff D_low) hq0
    rw [Polynomial.coeff_zero] at hc
    suffices h_eq : MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr _) => c | Sum.inr q => dz q) P₀_raw = qP.coeff D_low by
      rw [h_eq]; exact hc
    dsimp only [qP, P₀_raw, wHomogPart]; conv_rhs => rw [(shiftP14 Q x).as_sum]
    rw [eval₂_sum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval₂_monomial, eval_monomial]
    have hpr : (m.prod fun u d ↦ (match u with
        | Sum.inl (Sum.inl q) => Polynomial.C (dx q) * Polynomial.X ^ 1000
        | Sum.inl (Sum.inr _) => Polynomial.C c * Polynomial.X ^ 100
        | Sum.inr q => Polynomial.C (dz q) * Polynomial.X) ^ d) =
        Polynomial.C (m.prod fun u d ↦ (match u with | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr _) => c | Sum.inr q => dz q) ^ d) *
          Polynomial.X ^ (m.sum fun u d ↦ wt14 u * d) := by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.sum]
      induction m.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
        rcases a with (q | p) | q
        · simp only [wt14, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
        · simp only [wt14, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
        · simp only [wt14, one_mul, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
    rw [hpr, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : m.sum (fun u d ↦ wt14 u * d) = D_low
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  have hP₀_dz0 (dx : Fin 4 → K) (dy : Pair4 → K) :
      MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr p) => dy p | Sum.inr _ => 0) P₀ = 0 := by
    dsimp only [P₀]; rw [map_mul, eval_C]
    suffices h : MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr p) => dy p | Sum.inr _ => 0) P₀_raw = 0 by rw [h, mul_zero]
    let qP : Polynomial K := eval₂ Polynomial.C (fun u : Var14P ↦ match u with
      | Sum.inl (Sum.inl q) => Polynomial.C (dx q) * Polynomial.X ^ 1000
      | Sum.inl (Sum.inr p) => Polynomial.C (dy p) * Polynomial.X ^ 100
      | Sum.inr _ => 0) (shiftP14 Q x)
    have hq0 : qP = 0 := by
      refine Polynomial.funext fun t ↦ ?_; rw [Polynomial.eval_zero]; dsimp only [qP]
      change Polynomial.evalRingHom t _ = 0; rw [MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
      rw [hid]; change MvPolynomial.eval _ (shiftP14 Q x) = 0; rw [eval_shiftP14]
      rw [← hH2 (x 0) (fun q ↦ x 1 + dx q * t ^ 1000) (fun p ↦ x 2 + dy (pair4Comp p) * t ^ 100)]
      refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
      unfold prof0w1w2w3; split_ifs <;> simp [x]
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff D_low) hq0
    rw [Polynomial.coeff_zero] at hc
    suffices h_eq : MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr p) => dy p | Sum.inr _ => 0) P₀_raw = qP.coeff D_low by
      rw [h_eq]; exact hc
    dsimp only [qP, P₀_raw, wHomogPart]; conv_rhs => rw [(shiftP14 Q x).as_sum]
    rw [eval₂_sum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval₂_monomial]
    by_cases hz : ∃ q : Fin 4, m (Sum.inr q) ≠ 0
    · obtain ⟨q, hq⟩ := hz
      have h1 : (m.prod fun u d ↦ (match u with | Sum.inl (Sum.inl q') => dx q' | Sum.inl (Sum.inr p) => dy p | Sum.inr _ => (0 : K)) ^ d) = 0 := by
        rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (zero_pow hq)
      have h2 : (m.prod fun u d ↦ (match u with | Sum.inl (Sum.inl q') => Polynomial.C (dx q') * Polynomial.X ^ 1000 | Sum.inl (Sum.inr p) => Polynomial.C (dy p) * Polynomial.X ^ 100 | Sum.inr _ => (0 : Polynomial K)) ^ d) = 0 := by
        rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (zero_pow hq)
      split_ifs <;> simp [eval_monomial, h1, h2]
    · push Not at hz
      have hpr : (m.prod fun u d ↦ (match u with
          | Sum.inl (Sum.inl q) => Polynomial.C (dx q) * Polynomial.X ^ 1000
          | Sum.inl (Sum.inr p) => Polynomial.C (dy p) * Polynomial.X ^ 100
          | Sum.inr _ => 0) ^ d) =
          Polynomial.C (m.prod fun u d ↦ (match u with | Sum.inl (Sum.inl q) => dx q | Sum.inl (Sum.inr p) => dy p | Sum.inr _ => 0) ^ d) *
            Polynomial.X ^ (m.sum fun u d ↦ wt14 u * d) := by
        rw [Finsupp.prod, Finsupp.prod, Finsupp.sum]
        induction m.support using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
          rcases a with (q | p) | q
          · simp only [wt14, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
          · simp only [wt14, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
          · simp only [hz q, wt14, mul_zero, pow_zero, one_mul, mul_one]
      rw [hpr, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : m.sum (fun u d ↦ wt14 u * d) = D_low
      · simp [eval_monomial, h]
      · simp [eval_monomial, h, Ne.symm h]
  have hP₀_rpos : ∃ q : Fin 4, pderiv (Sum.inr q) P₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hdeg0 (q : Fin 4) : P₀.degreeOf (Sum.inr q) = 0 := by
      have hsp := eq_killVarBT_add_X_mul_pderiv (hP₀_MA (Sum.inr q))
      rw [hall q, mul_zero, add_zero] at hsp; rw [hsp, degreeOf_killVarBT_self]
    apply hP₀_ne; refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
    have heq : MvPolynomial.eval f P₀ = MvPolynomial.eval (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => f (Sum.inl (Sum.inl q)) | Sum.inl (Sum.inr p) => f (Sum.inl (Sum.inr p)) | Sum.inr _ => 0) P₀ := by
      rw [P₀.as_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rcases u with (q | p) | q
      · rfl
      · rfl
      · have hm0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (hdeg0 q).le)
        simp [hm0]
    rw [heq]; exact hP₀_dz0 _ _
  -- Step 5: `F₀ := wHomogPart wt14_up N₀ (shiftF14Up Q x)` (`≠ 0`, `IsMA`, `hF₀_c1`, fixed `Z`-deg `k₀ ≥ 1`)!
  have hshiftF14_coeff (μ : (Var10Base ⊕ Fin 4) →₀ ℕ) :
      (shiftF14Up Q x).coeff μ =
      MvPolynomial.eval y (∑ m ∈ F14_sym.support.filter (fun m ↦ m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective) = μ),
        monomial (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) (F14_sym.coeff m)) := by
    rw [← hF14_sym_ev y, map_sum, Finset.sum_filter]
    conv_lhs => rw [F14_sym.as_sum]
    rw [eval₂_sum, coeff_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval₂_monomial]
    let mL := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    let mR := m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
    have hsp : (m.prod fun u d ↦ (Sum.elim (fun q ↦ (C (y q) : MvPolynomial (Var10Base ⊕ Fin 4) K)) X u) ^ d) =
        C (mL.prod fun q d ↦ y q ^ d) * monomial mR 1 := by
      rw [monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type, map_prod]
      congr 1; refine Finset.prod_congr rfl fun q _ ↦ by simp [mL]
    rw [hsp, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, coeff_monomial]
    by_cases h : mR = μ
    · rw [ite_eq_left h, ite_eq_left h, eval_monomial]
    · rw [ite_eq_right h, ite_eq_right h]
  have hF14_min (μ : (Var10Base ⊕ Fin 4) →₀ ℕ) (hμ : μ ∈ (shiftF14Up Q x).support) :
      N₀ ≤ μ.sum (fun u d ↦ wt14_up u * d) := by
    have hne := mem_support_iff.mp hμ; rw [hshiftF14_coeff μ, map_sum] at hne
    obtain ⟨m, hm, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hm_supp, hm_eq⟩ := Finset.mem_filter.mp hm
    have hle := hmF_min m hm_supp
    have hsum_eq : μ.sum (fun u d ↦ wt14_up u * d) = wF m := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; dsimp only [wF]; rw [← hm_eq]; rfl
    rw [hsum_eq]; exact hle
  let F₀ : MvPolynomial (Var10Base ⊕ Fin 4) K := wHomogPart wt14_up N₀ (shiftF14Up Q x)
  have hF₀_ne : F₀ ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun R : MvPolynomial (Var10Base ⊕ Fin 4) K ↦ R.coeff mF_R) h0
    have hw : mF_R.sum (fun u d ↦ wt14_up u * d) = N₀ := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; rfl
    rw [AddMonoidAlgebra.coeff_zero, coeff_wHomogPart_n0, ite_eq_left hw, hshiftF14_coeff] at hc0
    exact hFleady hc0
  have hF₀_MA : IsMA F₀ := isMA_wHomogPart_n0 wt14_up N₀ (isMA_shiftF14Up hMA x)
  have hF₀_c1 (c : K) (up_dz : Pair4 → K) (Z : Fin 4 → K) :
      MvPolynomial.eval (fun u : Var10Base ⊕ Fin 4 ↦ match u with
        | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => up_dz p | Sum.inr q => Z q) F₀ = 0 := by
    let qF : Polynomial K := eval₂ Polynomial.C (fun u : Var10Base ⊕ Fin 4 ↦ match u with
      | Sum.inl (Sum.inl _) => Polynomial.C c * Polynomial.X ^ 100
      | Sum.inl (Sum.inr p) => Polynomial.C (up_dz p) * Polynomial.X
      | Sum.inr q => Polynomial.C (Z q) * Polynomial.X ^ D_low) (shiftF14Up Q x)
    have hq0 : qF = 0 := by
      refine Polynomial.funext fun t ↦ ?_; rw [Polynomial.eval_zero]; dsimp only [qF]
      change Polynomial.evalRingHom t _ = 0; rw [MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
      rw [hid]; change MvPolynomial.eval _ (shiftF14Up Q x) = 0; rw [eval_shiftF14Up]
      have hpr : prof0w1w2w3 (x 1) (fun _ ↦ x 2 + c * t ^ 100) (fun p ↦ x 3 + up_dz p * t) (fun q ↦ Z q * t ^ D_low) =
          prof01w2w3 (x 1) (x 2 + c * t ^ 100) (fun p ↦ x 3 + up_dz p * t) (fun q ↦ Z q * t ^ D_low) := by
        funext v; unfold prof0w1w2w3 prof01w2w3; split_ifs <;> simp
      rw [← hH1 (x 1) (x 2 + c * t ^ 100) (fun p ↦ x 3 + up_dz p * t) (fun q ↦ Z q * t ^ D_low)]
      refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) ?_
      rw [← hpr]; funext v; unfold prof0w1w2w3; split_ifs <;> simp
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff N₀) hq0
    rw [Polynomial.coeff_zero] at hc; rw [← hc]
    dsimp only [qF, F₀, wHomogPart]; conv_rhs => rw [(shiftF14Up Q x).as_sum]
    rw [eval₂_sum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval₂_monomial, eval_monomial]
    have hpr : (m.prod fun u d ↦ (match u with
        | Sum.inl (Sum.inl _) => Polynomial.C c * Polynomial.X ^ 100
        | Sum.inl (Sum.inr p) => Polynomial.C (up_dz p) * Polynomial.X
        | Sum.inr q => Polynomial.C (Z q) * Polynomial.X ^ D_low) ^ d) =
        Polynomial.C (m.prod fun u d ↦ (match u with | Sum.inl (Sum.inl _) => c | Sum.inl (Sum.inr p) => up_dz p | Sum.inr q => Z q) ^ d) *
          Polynomial.X ^ (m.sum fun u d ↦ wt14_up u * d) := by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.sum]
      induction m.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
        rcases a with (q | p) | q
        · simp only [wt14_up, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
        · simp only [wt14_up, one_mul, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
        · simp only [wt14_up, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
    rw [hpr, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : m.sum (fun u d ↦ wt14_up u * d) = N₀
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  -- Fixed `Z`-degree `k₀ ≥ 1` on `F₀` (since `4*100 + 6 = 406 < 1101 ≤ D_low` and `hH2`)!
  let k₀ : ℕ := ∑ q : Fin 4, mF_R (Sum.inr q)
  have hF₀_zdeg (m : (Var10Base ⊕ Fin 4) →₀ ℕ) (hm : m ∈ F₀.support) : ∑ q : Fin 4, m (Sum.inr q) = k₀ := by
    have hne := mem_support_iff.mp hm; dsimp only [F₀] at hne; rw [coeff_wHomogPart_n0] at hne
    split_ifs at hne with hmw
    · have hsum_m : m.sum (fun u d ↦ wt14_up u * d) =
          100 * (∑ q : Fin 4, m (Sum.inl (Sum.inl q))) + (∑ p : Pair4, m (Sum.inl (Sum.inr p))) +
          D_low * (∑ q : Fin 4, m (Sum.inr q)) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_sum_type, Fintype.sum_sum_type,
          Finset.mul_sum, Finset.mul_sum]
        simp [wt14_up]
      have hsum_mF : mF_R.sum (fun u d ↦ wt14_up u * d) =
          100 * (∑ q : Fin 4, mF_R (Sum.inl (Sum.inl q))) + (∑ p : Pair4, mF_R (Sum.inl (Sum.inr p))) +
          D_low * k₀ := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_sum_type, Fintype.sum_sum_type,
          Finset.mul_sum, Finset.mul_sum]
        simp [wt14_up, k₀]
      have hmF_in : mF_R ∈ F₀.support := by
        rw [mem_support_iff]; dsimp only [F₀]
        have hw : mF_R.sum (fun u d ↦ wt14_up u * d) = N₀ := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; rfl
        rw [coeff_wHomogPart_n0, ite_eq_left hw, hshiftF14_coeff]; exact hFleady
      have hle_m1 : ∑ q : Fin 4, m (Sum.inl (Sum.inl q)) ≤ 4 :=
        (Finset.sum_le_sum fun q _ ↦ (monomial_le_degreeOf _ hm).trans (hF₀_MA _)).trans (by simp)
      have hle_m2 : ∑ p : Pair4, m (Sum.inl (Sum.inr p)) ≤ 6 :=
        (Finset.sum_le_sum fun p _ ↦ (monomial_le_degreeOf _ hm).trans (hF₀_MA _)).trans (by decide)
      have hle_f1 : ∑ q : Fin 4, mF_R (Sum.inl (Sum.inl q)) ≤ 4 :=
        (Finset.sum_le_sum fun q _ ↦ (monomial_le_degreeOf _ hmF_in).trans (hF₀_MA _)).trans (by simp)
      have hle_f2 : ∑ p : Pair4, mF_R (Sum.inl (Sum.inr p)) ≤ 6 :=
        (Finset.sum_le_sum fun p _ ↦ (monomial_le_degreeOf _ hmF_in).trans (hF₀_MA _)).trans (by decide)
      have hw_f : mF_R.sum (fun u d ↦ wt14_up u * d) = N₀ := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; rfl
      rw [hmw] at hsum_m; rw [hw_f] at hsum_mF
      have hD1 := hD_bounds.1
      by_contra hne_k
      rcases lt_or_gt_of_ne hne_k with hlt | hgt
      · have hle : D_low * ((∑ q : Fin 4, m (Sum.inr q)) + 1) ≤ D_low * k₀ := Nat.mul_le_mul_left D_low hlt
        rw [Nat.mul_add, Nat.mul_one] at hle; omega
      · have hle : D_low * (k₀ + 1) ≤ D_low * (∑ q : Fin 4, m (Sum.inr q)) := Nat.mul_le_mul_left D_low hgt
        rw [Nat.mul_add, Nat.mul_one] at hle; omega
    · exact absurd rfl hne
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra hlt
    have h0q (q : Fin 4) : mF_R (Sum.inr q) = 0 := by
      have hs0 : ∑ r : Fin 4, mF_R (Sum.inr r) = 0 := by omega
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans hs0.le)
    have hmF_in : mF_R ∈ (shiftF14Up Q x).support := by rw [mem_support_iff, hshiftF14_coeff]; exact hFleady
    let R : MvPolynomial Var10Base K :=
      eval₂ C (fun u : Var10Base ⊕ Fin 4 ↦ match u with | Sum.inl v => X v | Sum.inr _ => 0) (shiftF14Up Q x)
    have hR0 : R = 0 := by
      refine MvPolynomial.funext fun g ↦ ?_; rw [map_zero]; dsimp only [R]; rw [eval_eval₂]
      have hid : (MvPolynomial.eval g).comp C = RingHom.id K := by ext a; simp
      rw [hid]; change MvPolynomial.eval _ (shiftF14Up Q x) = 0
      have hfn : (fun u : Var10Base ⊕ Fin 4 ↦ MvPolynomial.eval g (match u with | Sum.inl v => (X v : MvPolynomial Var10Base K) | Sum.inr _ => 0)) =
          (fun u : Var10Base ⊕ Fin 4 ↦ match u with | Sum.inl v => g v | Sum.inr _ => 0) := by funext u; cases u <;> simp
      rw [hfn, eval_shiftF14Up]; exact hH2 (x 1) (fun q ↦ x 2 + g (Sum.inl q)) (fun p ↦ x 3 + g (Sum.inr p))
    let mSub := mF_R.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    have hm_eq : Finsupp.mapDomain Sum.inl mSub = mF_R := by
      ext u; cases u with
      | inl v => simp [mSub, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      | inr q => rw [h0q q]; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
    have hc0 := congrArg (fun S : MvPolynomial Var10Base K ↦ S.coeff mSub) hR0
    rw [AddMonoidAlgebra.coeff_zero] at hc0; dsimp only [R] at hc0
    rw [(shiftF14Up Q x).as_sum, eval₂_sum, coeff_sum, Finset.sum_eq_single mF_R] at hc0
    · rw [eval₂_monomial] at hc0
      have hpr : (mF_R.prod fun u d ↦ (match u with | Sum.inl v => (X v : MvPolynomial Var10Base K) | Sum.inr _ => 0) ^ d) = monomial mSub 1 := by
        rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_eq]
        rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl] at hc0
      exact mem_support_iff.mp hmF_in hc0
    · intro s _ hsm; rw [eval₂_monomial]
      by_cases hs0 : ∀ q : Fin 4, s (Sum.inr q) = 0
      · let sSub := s.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
        have hs_eq : Finsupp.mapDomain Sum.inl sSub = s := by
          ext u; cases u with
          | inl v => simp [sSub, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
          | inr q => rw [hs0 q]; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
        have hpr : (s.prod fun u d ↦ (match u with | Sum.inl v => (X v : MvPolynomial Var10Base K) | Sum.inr _ => 0) ^ d) = monomial sSub 1 := by
          rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_eq]
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
        intro heq; apply hsm; rw [← hs_eq, heq, hm_eq]
      · push Not at hs0; obtain ⟨q, hq⟩ := hs0
        have hzero : (s.prod fun u d ↦ (match u with | Sum.inl v => (X v : MvPolynomial Var10Base K) | Sum.inr _ => 0) ^ d) = 0 := by
          rw [Finsupp.prod]; refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (zero_pow hq)
        rw [hzero, mul_zero]; rfl
    · intro h; exact absurd hmF_in h
  -- Step 6: Extract `A₀(up_dz)` (`kA ≤ mA ≤ 6 < 100`) and run `edge123Curve 1000 100 1 e`!
  let A_up : MvPolynomial Pair4 K :=
    eval₂ C (fun v : Vertex 4 ↦
      if weight v = 0 then C (y 1)
      else if weight v = 1 then C (y 2)
      else if weight v = 2 then X (vertexToPair4 v)
      else 0) (pderiv top4V Q)
  have hA_up_ne : A_up ≠ 0 := by
    intro h0
    let qA : Polynomial K := eval₂ Polynomial.C (fun _ : Pair4 ↦ Polynomial.X) A_up
    have hqA0 : qA = 0 := by dsimp only [qA]; rw [h0, eval₂_zero]
    have hqA_eq : qA = eval₂ Polynomial.C (fun q : Fin 3 ↦ match q with
        | 0 => Polynomial.C (y 1) | 1 => Polynomial.C (y 2) | 2 => Polynomial.X) A_t := by
      refine Polynomial.funext fun t ↦ ?_
      change Polynomial.evalRingHom t _ = Polynomial.evalRingHom t _
      rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
      have hc' : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
      rw [hc']
      have hfn2 : (fun q : Fin 3 ↦ Polynomial.evalRingHom t (match q with
          | (0 : Fin 3) => Polynomial.C (y 1) | 1 => Polynomial.C (y 2) | 2 => Polynomial.X)) = ![y 1, y 2, t] := by
        funext q; fin_cases q <;> simp
      change MvPolynomial.eval _ A_up = MvPolynomial.eval _ A_t
      rw [hfn2, hA_t_ev]; dsimp only [A_up]; rw [eval_eval₂]
      have hid : (MvPolynomial.eval (fun _ : Pair4 ↦ Polynomial.evalRingHom t Polynomial.X)).comp C = RingHom.id K := by ext a; simp
      rw [hid, ← eval_pderiv_top4V_splitProfX hMA]
      change MvPolynomial.eval _ (pderiv top4V Q) = MvPolynomial.eval _ (pderiv top4V Q)
      refine congrArg (fun g ↦ MvPolynomial.eval g (pderiv top4V Q)) (funext fun v ↦ ?_)
      have hx4 : x4Val Q ![y 1, y 2, t, 0] = 0 := by unfold x4Val; simp [hβ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hsp := congrFun (splitProfX_eq_weightFin5 Q ![y 1, y 2, t, 0]) v
      rw [hsp]; have hle := Cube.CountingCompletion.weight_le v
      have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
      rcases hc4 with h | h | h | h | h
      · have hw : weightFin5 v = 0 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 1 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 2 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 3 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 4 := Fin.ext h; simp [h, hw, hx4]
    have hcoeff : qA.coeff mA = MvPolynomial.eval y pA_lead := by
      rw [hqA_eq]; dsimp only [pA_lead]; conv_lhs => rw [A_t.as_sum]
      rw [eval₂_sum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eval₂_monomial, eval_monomial]
      have hpr : (m.prod fun q d ↦ (match q with | (0 : Fin 3) => Polynomial.C (y 1) | 1 => Polynomial.C (y 2) | 2 => Polynomial.X) ^ d) =
          Polynomial.C (y 1 ^ m 0 * y 2 ^ m 1) * Polynomial.X ^ m 2 := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
        simp only [← Polynomial.C_pow, ← map_mul]
      rw [hpr, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h2 : m 2 = mA
      · rw [ite_eq_left h2.symm, ite_eq_left h2, mul_one]
        congr 1; rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]; simp
      · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2, mul_zero]
    rw [hqA0, Polynomial.coeff_zero] at hcoeff; exact hAleady hcoeff.symm
  let wtA : Pair4 → ℕ := fun _ ↦ 1
  obtain ⟨mA_p, hmAp_mem, hmAp_min⟩ := Finset.exists_min_image A_up.support (fun m ↦ m.sum fun u d ↦ wtA u * d) (MvPolynomial.support_nonempty.mpr hA_up_ne)
  let kA : ℕ := mA_p.sum fun u d ↦ wtA u * d
  have hkA_le6 : kA ≤ 6 := by
    have hMA_A : IsMA A_up := by
      intro p; rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
      have hne := mem_support_iff.mp hm; dsimp only [A_up] at hne
      rw [(pderiv top4V Q).as_sum, eval₂_sum, coeff_sum] at hne
      obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      refine (monomial_le_degreeOf p (mem_support_iff.mpr hcs)).trans ?_
      rw [eval₂_monomial]; refine (degreeOf_mul_le p _ _).trans ?_
      rw [degreeOf_C, zero_add, Finsupp.prod]
      have hle : ∀ t : Finset (Vertex 4), (∏ v ∈ t, (if weight v = 0 then (C (y 1) : MvPolynomial Pair4 K)
          else if weight v = 1 then C (y 2) else if weight v = 2 then X (vertexToPair4 v) else 0) ^ s v).degreeOf p ≤
          ∑ v ∈ t, if weight v = 2 ∧ vertexToPair4 v = p then s v else 0 := by
        intro t; induction t using Finset.induction_on with
        | empty => simp
        | insert a w ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          refine (degreeOf_mul_le p _ _).trans (add_le_add ?_ ih)
          by_cases h0 : weight a = 0
          · simp only [h0, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, false_and, ← map_pow, degreeOf_C, le_refl]
          by_cases h1 : weight a = 1
          · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (show ¬ (weight a = 2 ∧ vertexToPair4 a = p) by omega),
              ← map_pow, degreeOf_C]
          by_cases h2 : weight a = 2
          · simp only [h0, h1, h2, ↓reduceIte, true_and]
            by_cases hp : vertexToPair4 a = p
            · subst hp; simp only [↓reduceIte]
              have hpow : ∀ n : ℕ, ((X (vertexToPair4 a) : MvPolynomial Pair4 K) ^ n).degreeOf (vertexToPair4 a) ≤ n := by
                intro n; induction n with | zero => simp | succ k ihk => rw [pow_succ]; exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp)
              exact hpow (s a)
            · simp only [hp, ↓reduceIte]
              have hpow : ∀ n : ℕ, ((X (vertexToPair4 a) : MvPolynomial Pair4 K) ^ n).degreeOf p = 0 := by
                intro n; induction n with | zero => simp | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, degreeOf_X, ite_eq_right (Ne.symm hp)]))
              exact (hpow (s a)).le
          · simp only [h0, h1, h2, ↓reduceIte, false_and]; cases s a <;> simp
      refine (hle s.support).trans ?_
      have hsMA (v : Vertex 4) : s v ≤ 1 := (monomial_le_degreeOf v hs).trans ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
      by_cases hmem : pair4ToVertex p ∈ s.support
      · rw [Finset.sum_eq_single (pair4ToVertex p)]
        · have hw2 : weight (pair4ToVertex p) = 2 := (by decide : ∀ p' : Pair4, weight (pair4ToVertex p') = 2) p
          have hvp : vertexToPair4 (pair4ToVertex p) = p := vertexToPair4_pair4ToVertex p
          rw [ite_eq_left ⟨hw2, hvp⟩]; exact hsMA _
        · intro v _ hvp; split_ifs with hcond
          · exact absurd (by rw [← hcond.2, pair4ToVertex_vertexToPair4 hcond.1]) hvp
          · rfl
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]; · omega
        intro v hv; split_ifs with hcond
        · exact absurd (by rw [← hcond.2, pair4ToVertex_vertexToPair4 hcond.1]; exact hv) hmem
        · rfl
    dsimp only [kA]; rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    calc ∑ p : Pair4, wtA p * mA_p p ≤ ∑ _p : Pair4, 1 := Finset.sum_le_sum fun p _ ↦ by
            simp only [wtA, one_mul]; exact (monomial_le_degreeOf p hmAp_mem).trans (hMA_A p)
      _ = 6 := by decide
  let A₀ : MvPolynomial Pair4 K := wHomogPart wtA kA A_up
  have hA₀_ne : A₀ ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun R : MvPolynomial Pair4 K ↦ R.coeff mA_p) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_wHomogPart_n0, ite_eq_left rfl] at hc0
    exact mem_support_iff.mp hmAp_mem hc0
  -- Step 7: Compute leading coeffs of `genLowerZ`, `genUpBSer`, `genUpASer` on `edge123Curve 1000 100 1 e`!
  have hZ_coeff (e : Var25H3 → K) (j : Fin 5) :
      (∀ k < D_low, PowerSeries.coeff k (genLowerZ Q x (edge123Curve 1000 100 1 e) j) = 0) ∧
      PowerSeries.coeff D_low (genLowerZ Q x (edge123Curve 1000 100 1 e) j) =
        MvPolynomial.eval e (zPoly14 P₀ j) := by
    have hu0 := coeff_zero_edge123Curve (a := 1000) (b := 100) (c := 1) (by omega) (by omega) le_rfl e
    have hlowB_eq : eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerB4 (polyFn Q) j) =
        eval₂ PowerSeries.C (fun u : Var14P ↦ match u with
          | Sum.inl (Sum.inl q) => PowerSeries.C (e (Sum.inl (Sum.inl (j.succAbove q)))) * PowerSeries.X ^ 1000
          | Sum.inl (Sum.inr p) => PowerSeries.C (e (Sum.inr (upEdge5 j p))) * PowerSeries.X ^ 100
          | Sum.inr q => PowerSeries.C (e (Sum.inl (Sum.inr (starEdge5 j q)))) * PowerSeries.X) (shiftP14 Q x) := by
      have hlowB : lowerB4 (polyFn Q) j =
          eval₂ C (fun v : Vertex 4 ↦
            if hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 then X ⟨Fin.insertNth j false v, hlt⟩ else 0)
            (killVarBT top4V Q) := by
        refine MvPolynomial.funext fun f ↦ ?_
        rw [eval_lowerB4 (multiAffine4_polyFn hMA), eval_eval₂]
        have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
        rw [hid]; change MvPolynomial.eval (lower4 f j) Q = MvPolynomial.eval _ (killVarBT top4V Q)
        rw [eval_killVarBT]; refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)
        by_cases hv : v = top4V
        · subst hv; have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 :=
            (by decide : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4) j
          simp [lower4, ext0, hw4]
        · rw [Function.update_of_ne hv]
          have hwt : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
            (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
          have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by
            have := Cube.CountingCompletion.weight_lt_of_ne_top v hv; omega
          simp [lower4, ext0, hlt]
      rw [hlowB, eval₂_PS_eval₂_C_f]; unfold shiftP14; rw [eval₂_PS_eval₂_C_f]
      congr 1; funext v
      have hwt : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
        (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
      have hle := Cube.CountingCompletion.weight_le v
      have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
      rcases hc4 with h0 | h1 | h2 | h3 | h4
      · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
        simp [hlt, h0, oneStepBg5, edge123Curve, hwt]
      · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) = singInit5 (j.succAbove (singCoord4 v)) := by
          apply Subtype.ext; rw [← insertNth_false_singV_eq_singInit5, singV_singCoord4 h1]
        simp only [hlt, ↓reduceDIte, eval₂_X, h1, ↓reduceIte, eval₂_add, eval₂_C, show (1 : ℕ) ≠ 0 by decide]
        rw [hM_eq]
        have hw1 : weight (singInit5 (j.succAbove (singCoord4 v))).val = 1 := by
          rw [← insertNth_false_singV_eq_singInit5, singV_singCoord4 h1]; omega
        simp [oneStepBg5, edge123Curve, hw1, init1ToFin5_singInit5]
      · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) =
            edge5ToInit2 (upEdge5 j (pair4Comp (vertexToPair4 v))) := by
          apply Subtype.ext; rw [← insertNth_false_pair4Comp_eq_edge5ToInit2, pair4Comp_involutive, pair4ToVertex_vertexToPair4 h2]
        simp only [hlt, ↓reduceDIte, eval₂_X, h2, ↓reduceIte, eval₂_add, eval₂_C,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
        rw [hM_eq]
        have hw2 : weight (edge5ToInit2 (upEdge5 j (pair4Comp (vertexToPair4 v)))).val = 2 := by
          rw [← insertNth_false_pair4Comp_eq_edge5ToInit2, pair4Comp_involutive, pair4ToVertex_vertexToPair4 h2]; omega
        simp [oneStepBg5, edge123Curve, hw2, init2ToEdge5_edge5ToInit2]
      · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) = edge5ToInit (starEdge5 j (missCoord4 v)) := by
          apply Subtype.ext; rw [← insertNth_false_lagW3_eq_edge5, lagW3_missCoord4 h3]
        simp only [hlt, ↓reduceDIte, eval₂_X, h3, ↓reduceIte, eval₂_add, eval₂_C,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
        rw [hM_eq]
        have hw3 : weight (edge5ToInit (starEdge5 j (missCoord4 v))).val = 3 := by
          rw [← insertNth_false_lagW3_eq_edge5, lagW3_missCoord4 h3]; omega
        simp [oneStepBg5, edge123Curve, hw3, initToEdge5_edge5ToInit]
      · have hlt : ¬ (weight (Fin.insertNth j false v : Vertex 5) < 4) := by omega
        simp [hlt, h4]
    have hB_res := coeff_eval₂_PS_of_min_wdeg_n0 wt14 D_low (shiftP14 Q x) hP14_min
      (fun u : Var14P ↦ match u with
        | Sum.inl (Sum.inl q) => PowerSeries.C (e (Sum.inl (Sum.inl (j.succAbove q)))) * PowerSeries.X ^ 1000
        | Sum.inl (Sum.inr p) => PowerSeries.C (e (Sum.inr (upEdge5 j p))) * PowerSeries.X ^ 100
        | Sum.inr q => PowerSeries.C (e (Sum.inl (Sum.inr (starEdge5 j q)))) * PowerSeries.X)
      (fun u k hk ↦ by
        rcases u with (q | p) | q
        · dsimp [wt14] at hk; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), mul_zero]
        · dsimp [wt14] at hk; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), mul_zero]
        · have hk0 : k = 0 := by dsimp [wt14] at hk; omega
          subst hk0; simp)
    have hB_lt : ∀ k < D_low, PowerSeries.coeff k (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerB4 (polyFn Q) j)) = 0 := by
      intro k hk; rw [hlowB_eq]; exact hB_res.1 k hk
    have hB_eq : PowerSeries.coeff D_low (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerB4 (polyFn Q) j)) =
        MvPolynomial.eval e (zPoly14 P₀_raw j) := by
      rw [hlowB_eq, hB_res.2]; unfold zPoly14; rw [eval_eval₂]
      have hid : (MvPolynomial.eval e).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ P₀_raw = MvPolynomial.eval _ P₀_raw
      refine congrArg (fun g ↦ MvPolynomial.eval g P₀_raw) (funext fun u ↦ ?_)
      rcases u with (q | p) | q <;> simp [wt14, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have hA0 : PowerSeries.coeff 0 (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerA4 (polyFn Q) j)) =
        MvPolynomial.eval x (allDegA Q) := by
      have hf0 : (fun M ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M)) = oneStepBg5 Q x := by
        funext M; rw [map_add, PowerSeries.coeff_zero_C, hu0 M, add_zero]
      have hev0 : ∀ (P : MvPolynomial (Cube.InitialVertex 4) K) (g : Cube.InitialVertex 4 → PowerSeries K),
          PowerSeries.coeff 0 (eval₂ PowerSeries.C g P) = MvPolynomial.eval (fun M ↦ PowerSeries.coeff 0 (g M)) P := by
        intro P g; induction P using MvPolynomial.induction_on with
        | C c => simp | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
        | mul_X p M hp => rw [eval₂_mul, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, hp]; simp
      rw [hev0, hf0]
      have hlow4 : lower4 (oneStepBg5 Q x) j = Function.update (splitProfX Q x) top4V 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 := (by decide : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4) j
          simp [lower4, ext0, hw4]
        · rw [Function.update_of_ne hv]
          have hwt : weight (Fin.insertNth j false v : Vertex 5) = weight v := (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
          have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by have := Cube.CountingCompletion.weight_lt_of_ne_top v hv; omega
          simp only [lower4, ext0, hlt, ↓reduceDIte, oneStepBg5]
          rw [congrFun (splitProfX_eq_weightFin5 Q x) v]; rw [show (⟨weight (Fin.insertNth j false v : Vertex 5), by omega⟩ : Fin 5) = weightFin5 v from Fin.ext hwt]
      rw [eval_lowerA4 (multiAffine4_polyFn hMA), hlow4]
      have hs : slope4 (polyFn Q) (Function.update (splitProfX Q x) top4V 0) = MvPolynomial.eval (splitProfX Q x) (pderiv top4V Q) := by
        have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (splitProfX Q x) 1
        unfold slope4 polyFn; simp only [Function.update_idem]; linear_combination h1
      rw [hs, eval_pderiv_top4V_splitProfX hMA]
    have hAZ : eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerA4 (polyFn Q) j) *
        genLowerZ Q x (edge123Curve 1000 100 1 e) j =
        - eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerB4 (polyFn Q) j) := by
      unfold genLowerZ
      have hneA : PowerSeries.constantCoeff (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerA4 (polyFn Q) j)) ≠ 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA0]; exact hAx
      have hinv := PowerSeries.mul_inv_cancel _ hneA
      calc _ = (- eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerB4 (polyFn Q) j)) *
            (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerA4 (polyFn Q) j) *
              (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerA4 (polyFn Q) j))⁻¹) := by ring
        _ = _ := by rw [hinv, mul_one]
    have hZ_lt : ∀ k < D_low, PowerSeries.coeff k (genLowerZ Q x (edge123Curve 1000 100 1 e) j) = 0 := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        have hck := congrArg (PowerSeries.coeff k) hAZ
        rw [PowerSeries.coeff_mul, map_neg, hB_lt k hk, neg_zero,
          ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (zero_add k) : (0, k) ∈ Finset.antidiagonal k)] at hck
        have hrest : ∑ ab ∈ (Finset.antidiagonal k).erase (0, k),
            PowerSeries.coeff ab.1 (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerA4 (polyFn Q) j)) *
              PowerSeries.coeff ab.2 (genLowerZ Q x (edge123Curve 1000 100 1 e) j) = 0 := by
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          have hne := Finset.ne_of_mem_erase hab; have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
          have hab2 : ab.2 < k := by rcases ab with ⟨a1, a2⟩; dsimp at hne hsum ⊢; by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          rw [ih ab.2 hab2 (by omega), mul_zero]
        rw [hrest, add_zero, hA0] at hck; exact (mul_eq_zero.mp hck).resolve_left hAx
    refine ⟨hZ_lt, ?_⟩
    have hck := congrArg (PowerSeries.coeff D_low) hAZ
    rw [PowerSeries.coeff_mul, map_neg, hB_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (zero_add D_low) : (0, D_low) ∈ Finset.antidiagonal D_low)] at hck
    have hrest : ∑ ab ∈ (Finset.antidiagonal D_low).erase (0, D_low),
        PowerSeries.coeff ab.1 (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 1000 100 1 e M) (lowerA4 (polyFn Q) j)) *
          PowerSeries.coeff ab.2 (genLowerZ Q x (edge123Curve 1000 100 1 e) j) = 0 := by
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hne := Finset.ne_of_mem_erase hab; have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
      have hab2 : ab.2 < D_low := by rcases ab with ⟨a1, a2⟩; dsimp at hne hsum ⊢; by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      rw [hZ_lt ab.2 hab2, mul_zero]
    rw [hrest, add_zero, hA0] at hck
    have hzP0 : MvPolynomial.eval e (zPoly14 P₀ j) = cZ * MvPolynomial.eval e (zPoly14 P₀_raw j) := by
      dsimp only [P₀, zPoly14]; rw [eval₂_mul, eval₂_C, map_mul, eval_C]
    rw [hzP0]
    calc PowerSeries.coeff D_low (genLowerZ Q x (edge123Curve 1000 100 1 e) j)
        = (MvPolynomial.eval x (allDegA Q))⁻¹ * (MvPolynomial.eval x (allDegA Q) *
            PowerSeries.coeff D_low (genLowerZ Q x (edge123Curve 1000 100 1 e) j)) := by rw [inv_mul_cancel_left₀ hAx]
      _ = _ := by rw [hck]; dsimp only [cZ]; ring
  -- Compute `genUpBSer` on `edge123Curve 1000 100 1 e` using `shiftF14Up` + `dx_0 * (pderiv (Sum.inl 1) F14_sym)`!
  let F14_dx : MvPolynomial (Var10Base ⊕ Fin 4) K :=
    eval₂ C (Sum.elim (fun q ↦ C (y q)) X) (pderiv (Sum.inl 1) F14_sym)
  have hF14_dx_min (μ : (Var10Base ⊕ Fin 4) →₀ ℕ) (hμ : μ ∈ F14_dx.support) :
      N₀ ≤ μ.sum (fun u d ↦ wt14_up u * d) := by
    have hne := mem_support_iff.mp hμ; dsimp only [F14_dx] at hne
    rw [(pderiv (Sum.inl 1) F14_sym).as_sum, eval₂_sum, coeff_sum] at hne
    obtain ⟨m, hm, hcm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hm1 : m + Finsupp.single (Sum.inl 1) 1 ∈ F14_sym.support := by
      have hc := mem_support_iff.mp hm; rw [coeff_pderiv] at hc
      exact mem_support_iff.mpr (left_ne_zero_of_mul hc)
    rw [eval₂_monomial] at hcm
    let mL := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    let mR := m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
    have hsp : (m.prod fun u d ↦ (Sum.elim (fun q ↦ (C (y q) : MvPolynomial (Var10Base ⊕ Fin 4) K)) X u) ^ d) =
        C (mL.prod fun q d ↦ y q ^ d) * monomial mR 1 := by
      rw [monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type, map_prod]
      congr 1; refine Finset.prod_congr rfl fun q _ ↦ by simp [mL]
    rw [hsp, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, coeff_monomial] at hcm
    split_ifs at hcm with hμ_eq
    · subst hμ_eq
      have hle := hmF_min _ hm1
      have hsum_eq : mR.sum (fun u d ↦ wt14_up u * d) = wF (m + Finsupp.single (Sum.inl 1) 1) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; dsimp only [wF, mR]
        refine Finset.sum_congr rfl fun u _ ↦ by simp [Finsupp.single_apply]
      rw [hsum_eq]; exact hle
    · exact absurd rfl hcm
  have hUpB_split (e : Var25H3 → K) (i : Fin 5) :
      genUpBSer Q x (edge123Curve 1000 100 1 e) i 0 =
      eval₂ PowerSeries.C (fun u : Var10Base ⊕ Fin 4 ↦ match u with
        | Sum.inl (Sum.inl q) => PowerSeries.C (e (Sum.inr (starEdge5 i q))) * PowerSeries.X ^ 100
        | Sum.inl (Sum.inr p) => PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X
        | Sum.inr q => genLowerZ Q x (edge123Curve 1000 100 1 e) (i.succAbove q)) (shiftF14Up Q x) +
      (PowerSeries.C (e (Sum.inl (Sum.inl i))) * PowerSeries.X ^ 1000) *
      eval₂ PowerSeries.C (fun u : Var10Base ⊕ Fin 4 ↦ match u with
        | Sum.inl (Sum.inl q) => PowerSeries.C (e (Sum.inr (starEdge5 i q))) * PowerSeries.X ^ 100
        | Sum.inl (Sum.inr p) => PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X
        | Sum.inr q => genLowerZ Q x (edge123Curve 1000 100 1 e) (i.succAbove q)) F14_dx := by
    -- Express `killVarBT top4V Q = killVarBT bot4V (killVarBT top4V Q) + X bot4V * pderiv bot4V (killVarBT top4V Q)`!
    have hsp_bot := eq_killVarBT_add_X_mul_pderiv ((degreeOf_killVarBT_le top4V bot4V Q).trans (hMA bot4V))
    have hpd_F14 : pderiv (Sum.inl 1) F14_sym =
        eval₂ C (fun v : Vertex 4 ↦
          if weight v = 0 then X (Sum.inl 1)
          else if weight v = 1 then X (Sum.inl 2) + X (Sum.inr (Sum.inl (Sum.inl (singCoord4 v))))
          else if weight v = 2 then X (Sum.inr (Sum.inl (Sum.inr (vertexToPair4 v))))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else 0) (pderiv bot4V (killVarBT top4V Q)) := by
      have hgen : ∀ R : MvPolynomial (Vertex 4) K,
          pderiv (Sum.inl 1) (eval₂ C (fun v : Vertex 4 ↦
            if weight v = 0 then X (Sum.inl 1)
            else if weight v = 1 then X (Sum.inl 2) + X (Sum.inr (Sum.inl (Sum.inl (singCoord4 v))))
            else if weight v = 2 then X (Sum.inr (Sum.inl (Sum.inr (vertexToPair4 v))))
            else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
            else (0 : MvPolynomial (Fin 3 ⊕ (Var10Base ⊕ Fin 4)) K)) R) =
          eval₂ C (fun v : Vertex 4 ↦
            if weight v = 0 then X (Sum.inl 1)
            else if weight v = 1 then X (Sum.inl 2) + X (Sum.inr (Sum.inl (Sum.inl (singCoord4 v))))
            else if weight v = 2 then X (Sum.inr (Sum.inl (Sum.inr (vertexToPair4 v))))
            else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
            else 0) (pderiv bot4V R) := by
        intro R; induction R using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
        | mul_X p v hp =>
          simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, hp]
          by_cases hvb : v = bot4V
          · subst hvb
            have hw0 : weight (bot4V : Vertex 4) = 0 := by decide
            simp [hw0, pderiv_X]
          · have hw0 : weight v ≠ 0 := fun h0 ↦ hvb ((by decide : ∀ v' : Vertex 4, weight v' = 0 → v' = bot4V) v h0)
            have hpd0 : pderiv (Sum.inl 1) (if weight v = 0 then X (Sum.inl 1)
                else if weight v = 1 then X (Sum.inl 2) + X (Sum.inr (Sum.inl (Sum.inl (singCoord4 v))))
                else if weight v = 2 then X (Sum.inr (Sum.inl (Sum.inr (vertexToPair4 v))))
                else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
                else (0 : MvPolynomial (Fin 3 ⊕ (Var10Base ⊕ Fin 4)) K)) = 0 := by
              split_ifs with h0
              · exact absurd h0 hw0
              · simp [pderiv_X]
              · simp [pderiv_X]
              · simp [pderiv_X]
              · simp
            rw [hpd0, mul_zero, zero_add, pderiv_X, Pi.single_apply, ite_eq_right hvb, eval₂_add, eval₂_mul, eval₂_zero,
              mul_zero, zero_add, eval₂_mul]
            simp only [eval₂_X]
      exact hgen (killVarBT top4V Q)
    have hF14_dx_eq : F14_dx = eval₂ C (fun v : Vertex 4 ↦
        if weight v = 0 then C (y 1)
        else if weight v = 1 then C (y 2) + X (Sum.inl (Sum.inl (singCoord4 v)))
        else if weight v = 2 then X (Sum.inl (Sum.inr (vertexToPair4 v)))
        else if weight v = 3 then X (Sum.inr (missCoord4 v))
        else 0) (pderiv bot4V (killVarBT top4V Q)) := by
      dsimp only [F14_dx]; rw [hpd_F14, eval₂_C_eval₂_C]
      congr 1; funext v; split_ifs <;> simp
    have hB_kill : genUpBSer Q x (edge123Curve 1000 100 1 e) i 0 =
        eval₂ PowerSeries.C (genUpSer Q x (edge123Curve 1000 100 1 e) i 0) (killVarBT top4V Q) := by
      unfold genUpBSer; have hsp := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
      conv_lhs => arg 3; rw [hsp]
      rw [eval₂_add, eval₂_mul, eval₂_X]
      have htop0 : genUpSer Q x (edge123Curve 1000 100 1 e) i 0 top4V = 0 := by
        unfold genUpSer; have hw5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 :=
          (by decide : ∀ i' : Fin 5, weight (Fin.insertNth i' true top4V : Vertex 5) = 5) i
        simp [hw5]
      rw [htop0, zero_mul, add_zero]
    let gUp : Vertex 4 → PowerSeries K := fun v ↦
      if weight v = 0 then PowerSeries.C (y 1)
      else if weight v = 1 then PowerSeries.C (y 2) + PowerSeries.C (e (Sum.inr (starEdge5 i (singCoord4 v)))) * PowerSeries.X ^ 100
      else if weight v = 2 then PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i (vertexToPair4 v))))) * PowerSeries.X
      else if weight v = 3 then genLowerZ Q x (edge123Curve 1000 100 1 e) (i.succAbove (missCoord4 v))
      else 0
    have hgenUp_eq : genUpSer Q x (edge123Curve 1000 100 1 e) i 0 =
        Function.update gUp bot4V (PowerSeries.C (y 1) + PowerSeries.C (e (Sum.inl (Sum.inl i))) * PowerSeries.X ^ 1000) := by
      funext v
      have hwt : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 :=
        (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1) i v
      have hle := Cube.CountingCompletion.weight_le v
      have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
      rcases hc4 with h0 | h1 | h2 | h3 | h4
      · have hvb : v = bot4V := (by decide : ∀ v' : Vertex 4, weight v' = 0 → v' = bot4V) v h0
        subst hvb; rw [Function.update_self]
        have hlt : weight (Fin.insertNth i true bot4V : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth i true bot4V, hlt⟩ : Cube.InitialVertex 4) = singInit5 i := by
          apply Subtype.ext; exact insertNth_true_bot4V_eq_singInit5 i
        unfold genUpSer; simp only [hlt, ↓reduceDIte]; rw [hM_eq]
        have hw1 : weight (singInit5 i).val = 1 := (by decide : ∀ i' : Fin 5, weight (singInit5 i').val = 1) i
        simp [oneStepBg5, edge123Curve, hw1, init1ToFin5_singInit5, x]
      · have hvb : v ≠ bot4V := fun h ↦ by subst h; exact (by decide : weight (bot4V : Vertex 4) ≠ 1) h1
        rw [Function.update_of_ne hvb]
        have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = edge5ToInit2 (starEdge5 i (singCoord4 v)) := by
          apply Subtype.ext; rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]
        unfold genUpSer; simp only [hlt, ↓reduceDIte]; rw [hM_eq]
        have hw2 : weight (edge5ToInit2 (starEdge5 i (singCoord4 v))).val = 2 := by
          rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]; omega
        simp [gUp, oneStepBg5, edge123Curve, hw2, h1, init2ToEdge5_edge5ToInit2, x]
      · have hvb : v ≠ bot4V := fun h ↦ by subst h; exact (by decide : weight (bot4V : Vertex 4) ≠ 2) h2
        rw [Function.update_of_ne hvb]
        have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = edge5ToInit (upEdge5 i (vertexToPair4 v)) := by
          apply Subtype.ext; rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]
        unfold genUpSer; simp only [hlt, ↓reduceDIte]; rw [hM_eq]
        have hw3 : weight (edge5ToInit (upEdge5 i (vertexToPair4 v))).val = 3 := by
          rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]; omega
        simp [gUp, oneStepBg5, edge123Curve, hw3, h2, initToEdge5_edge5ToInit, x]
      · have hvb : v ≠ bot4V := fun h ↦ by subst h; exact (by decide : weight (bot4V : Vertex 4) ≠ 3) h3
        rw [Function.update_of_ne hvb]
        have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
        have hmiss : missCoord (Fin.insertNth i true v) = i.succAbove (missCoord4 v) := by
          conv_lhs => rw [← lagW3_missCoord4 h3]
          exact (by decide : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q') i (missCoord4 v)
        unfold genUpSer; simp [gUp, heq4, h3, hmiss]
      · have hvb : v ≠ bot4V := fun h ↦ by subst h; exact (by decide : weight (bot4V : Vertex 4) ≠ 4) h4
        rw [Function.update_of_ne hvb]
        have hlt : ¬ (weight (Fin.insertNth i true v : Vertex 5) < 4) := by omega
        have hne4 : weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by omega
        unfold genUpSer; simp [gUp, hlt, hne4, h4]
    have hev_gUp : eval₂ PowerSeries.C (fun u : Var10Base ⊕ Fin 4 ↦ match u with
        | Sum.inl (Sum.inl q) => PowerSeries.C (e (Sum.inr (starEdge5 i q))) * PowerSeries.X ^ 100
        | Sum.inl (Sum.inr p) => PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X
        | Sum.inr q => genLowerZ Q x (edge123Curve 1000 100 1 e) (i.succAbove q)) (shiftF14Up Q x) =
        eval₂ PowerSeries.C gUp (killVarBT top4V Q) := by
      unfold shiftF14Up; rw [eval₂_PS_eval₂_C_f]
      congr 1; funext v; dsimp only [gUp]; split_ifs <;> simp [x]
    have hev_dx : eval₂ PowerSeries.C (fun u : Var10Base ⊕ Fin 4 ↦ match u with
        | Sum.inl (Sum.inl q) => PowerSeries.C (e (Sum.inr (starEdge5 i q))) * PowerSeries.X ^ 100
        | Sum.inl (Sum.inr p) => PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X
        | Sum.inr q => genLowerZ Q x (edge123Curve 1000 100 1 e) (i.succAbove q)) F14_dx =
        eval₂ PowerSeries.C gUp (pderiv bot4V (killVarBT top4V Q)) := by
      rw [hF14_dx_eq, eval₂_PS_eval₂_C_f]
      congr 1; funext v; dsimp only [gUp]; split_ifs <;> simp
    have hno_bot (R : MvPolynomial (Vertex 4) K) (h0 : R.degreeOf bot4V = 0) (val : PowerSeries K) :
        eval₂ PowerSeries.C (Function.update gUp bot4V val) R = eval₂ PowerSeries.C gUp R := by
      rw [R.as_sum, eval₂_sum, eval₂_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [eval₂_monomial, eval₂_monomial]; congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v = bot4V
      · subst hv; have hm0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hm).trans h0.le); simp [hm0]
      · rw [Function.update_of_ne hv]
    rw [hB_kill, hgenUp_eq, hev_gUp, hev_dx]
    conv_lhs => arg 3; rw [hsp_bot]
    conv_rhs => arg 1; arg 3; rw [hsp_bot]
    rw [eval₂_add, eval₂_mul, eval₂_X, Function.update_self, eval₂_add, eval₂_mul, eval₂_X]
    rw [hno_bot _ (degreeOf_killVarBT_self _ _), hno_bot _ (degreeOf_pderiv_self_eq_zero_bt ((degreeOf_killVarBT_le top4V bot4V Q).trans (hMA bot4V)))]
    have hg0 : gUp bot4V = PowerSeries.C (y 1) := by dsimp only [gUp]; simp [show weight (bot4V : Vertex 4) = 0 by decide]
    rw [hg0]; ring
  have hUpB_coeff (e : Var25H3 → K) (i : Fin 5) :
      (∀ k < N₀, PowerSeries.coeff k (genUpBSer Q x (edge123Curve 1000 100 1 e) i 0) = 0) ∧
      PowerSeries.coeff N₀ (genUpBSer Q x (edge123Curve 1000 100 1 e) i 0) =
        MvPolynomial.eval e (upperPoly14 P₀ F₀ i) := by
    let sUp : Var10Base ⊕ Fin 4 → PowerSeries K := fun u ↦ match u with
      | Sum.inl (Sum.inl q) => PowerSeries.C (e (Sum.inr (starEdge5 i q))) * PowerSeries.X ^ 100
      | Sum.inl (Sum.inr p) => PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X
      | Sum.inr q => genLowerZ Q x (edge123Curve 1000 100 1 e) (i.succAbove q)
    have hsUp_lt : ∀ u k, k < wt14_up u → PowerSeries.coeff k (sUp u) = 0 := by
      intro u k hk; rcases u with (q | p) | q
      · dsimp [wt14_up] at hk; simp [sUp, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Nat.ne_of_lt hk]
      · have hk0 : k = 0 := by dsimp [wt14_up] at hk; omega
        subst hk0; simp [sUp]
      · exact (hZ_coeff e (i.succAbove q)).1 k hk
    have hmain := coeff_eval₂_PS_of_min_wdeg_n0 wt14_up N₀ (shiftF14Up Q x) hF14_min sUp hsUp_lt
    have hdx := coeff_eval₂_PS_of_min_wdeg_n0 wt14_up N₀ F14_dx hF14_dx_min sUp hsUp_lt
    have hdx_zero (n : ℕ) (hn : n ≤ N₀) :
        PowerSeries.coeff n ((PowerSeries.C (e (Sum.inl (Sum.inl i))) * PowerSeries.X ^ 1000) * eval₂ PowerSeries.C sUp F14_dx) = 0 := by
      rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases h1 : ab.1 < 1000
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt h1), mul_zero, zero_mul]
      · rw [hdx.1 ab.2 (by omega), mul_zero]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [hUpB_split e i, map_add, hmain.1 k hk, hdx_zero k (le_of_lt hk), add_zero]
    · rw [hUpB_split e i, map_add, hmain.2, hdx_zero N₀ le_rfl, add_zero]
      unfold upperPoly14; rw [eval_eval₂]
      have hid : (MvPolynomial.eval e).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ F₀ = MvPolynomial.eval _ F₀
      refine congrArg (fun g ↦ MvPolynomial.eval g F₀) (funext fun u ↦ ?_)
      rcases u with (q | p) | q
      · simp [sUp, wt14_up, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      · simp [sUp, wt14_up, PowerSeries.coeff_C_mul]
      · exact (hZ_coeff e (i.succAbove q)).2
  -- Compute `genUpASer` up to order `kA ≤ 6 < 100` (ONLY `up_dz(i)` enters, exact mirror of `layer1_peel_H3`)!
  have hUpA_coeff (e : Var25H3 → K) (i : Fin 5) :
      (∀ k < kA, PowerSeries.coeff k (genUpASer Q x (edge123Curve 1000 100 1 e) i) = 0) ∧
      PowerSeries.coeff kA (genUpASer Q x (edge123Curve 1000 100 1 e) i) =
        MvPolynomial.eval e (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 i p))) A₀) := by
    let gA : Vertex 4 → PowerSeries K := fun v ↦
      if weight v = 0 then PowerSeries.C (y 1)
      else if weight v = 1 then PowerSeries.C (y 2)
      else if weight v = 2 then PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i (vertexToPair4 v))))) * PowerSeries.X
      else 0
    have hagree (v : Vertex 4) (n : ℕ) (hn : n < 100) :
        PowerSeries.coeff n (genUpSer Q x (edge123Curve 1000 100 1 e) i 0 v) = PowerSeries.coeff n (gA v) := by
      have hwt : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 :=
        (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1) i v
      have hle := Cube.CountingCompletion.weight_le v
      have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
      rcases hc4 with h0 | h1 | h2 | h3 | h4
      · have hvb : v = bot4V := (by decide : ∀ v' : Vertex 4, weight v' = 0 → v' = bot4V) v h0
        have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = singInit5 i := by
          apply Subtype.ext; change (Fin.insertNth i true v : Vertex 5) = (singInit5 i).val
          rw [hvb, insertNth_true_bot4V_eq_singInit5]
        unfold genUpSer; simp only [hlt, ↓reduceDIte]; rw [hM_eq]
        have hw1 : weight (singInit5 i).val = 1 := (by decide : ∀ i' : Fin 5, weight (singInit5 i').val = 1) i
        simp only [oneStepBg5, edge123Curve, hw1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, init1ToFin5_singInit5, gA, h0, map_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (show n ≠ 1000 by omega), mul_zero, add_zero, x]; rfl
      · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = edge5ToInit2 (starEdge5 i (singCoord4 v)) := by
          apply Subtype.ext; rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]
        unfold genUpSer; simp only [hlt, ↓reduceDIte]; rw [hM_eq]
        have hw2 : weight (edge5ToInit2 (starEdge5 i (singCoord4 v))).val = 2 := by
          rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]; omega
        simp only [oneStepBg5, edge123Curve, hw2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, init2ToEdge5_edge5ToInit2,
          gA, h1, show (1 : ℕ) ≠ 0 by decide, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right (show n ≠ 100 by omega), mul_zero, add_zero, x]; rfl
      · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = edge5ToInit (upEdge5 i (vertexToPair4 v)) := by
          apply Subtype.ext; rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]
        unfold genUpSer; simp only [hlt, ↓reduceDIte]; rw [hM_eq]
        have hw3 : weight (edge5ToInit (upEdge5 i (vertexToPair4 v))).val = 3 := by
          rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]; omega
        simp [oneStepBg5, edge123Curve, hw3, initToEdge5_edge5ToInit, gA, h2, x]
      · have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
        have hmiss : missCoord (Fin.insertNth i true v) = i.succAbove (missCoord4 v) := by
          conv_lhs => rw [← lagW3_missCoord4 h3]
          exact (by decide : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q') i (missCoord4 v)
        unfold genUpSer; simp only [show ¬ (weight (Fin.insertNth i true v : Vertex 5) < 4) by omega, ↓reduceDIte, heq4, ↓reduceIte,
          hmiss, gA, h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, map_zero]
        exact (hZ_coeff e (i.succAbove (missCoord4 v))).1 n (by omega)
      · unfold genUpSer; simp [gA, h4, show ¬ (weight (Fin.insertNth i true v : Vertex 5) < 4) by omega,
          show weight (Fin.insertNth i true v : Vertex 5) ≠ 4 by omega]
    have hA_agree (n : ℕ) (hn : n < 100) :
        PowerSeries.coeff n (genUpASer Q x (edge123Curve 1000 100 1 e) i) =
        PowerSeries.coeff n (eval₂ PowerSeries.C gA (pderiv top4V Q)) := by
      unfold genUpASer
      have hgen : ∀ (R : MvPolynomial (Vertex 4) K) (k : ℕ), k < 100 →
          PowerSeries.coeff k (eval₂ PowerSeries.C (genUpSer Q x (edge123Curve 1000 100 1 e) i 0) R) =
          PowerSeries.coeff k (eval₂ PowerSeries.C gA R) := by
        intro R; induction R using MvPolynomial.induction_on with
        | C c => intro _ _; simp
        | add p q hp hq => intro k hk; simp only [eval₂_add, map_add, hp k hk, hq k hk]
        | mul_X p v hp =>
          intro k hk; simp only [eval₂_mul, eval₂_X, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun ab hab ↦ ?_
          have hsum := Finset.mem_antidiagonal.mp hab
          rw [hp ab.1 (by omega), hagree v ab.2 (by omega)]
      exact hgen (pderiv top4V Q) n hn
    have hA_eval : eval₂ PowerSeries.C gA (pderiv top4V Q) =
        eval₂ PowerSeries.C (fun p : Pair4 ↦ PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X) A_up := by
      dsimp only [A_up]; rw [eval₂_PS_eval₂_C_f]; congr 1; funext v; dsimp only [gA]; split_ifs <;> simp
    have hA_res := coeff_eval₂_PS_of_min_wdeg_n0 wtA kA A_up hmAp_min
      (fun p : Pair4 ↦ PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X)
      (fun _ k hk ↦ by
        have hk0 : k = 0 := by dsimp [wtA] at hk; omega
        subst hk0; simp)
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [hA_agree k (by omega), hA_eval]; exact hA_res.1 k hk
    · rw [hA_agree kA (by omega), hA_eval, hA_res.2, eval_rename]
      refine congrArg (fun g ↦ MvPolynomial.eval g A₀) (funext fun p ↦ ?_); simp [wtA]
  -- Step 8: Extract `A₀(up_dz(j)) * U(i) = A₀(up_dz(i)) * U(j)` and apply `kill_F0_of_A0_cross_eq_H123`!
  have hcross : ∀ i j : Fin 5,
      rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 j p))) A₀ * upperPoly14 P₀ F₀ i =
      rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 i p))) A₀ * upperPoly14 P₀ F₀ j := by
    intro i j; refine MvPolynomial.funext fun e ↦ ?_; rw [map_mul, map_mul]
    have hu0 := coeff_zero_edge123Curve (a := 1000) (b := 100) (c := 1) (by omega) (by omega) le_rfl e
    have hcr := allDeg_oneStep_general_series_cross_eq hMA hc hAx (edge123Curve 1000 100 1 e) hu0 i j 0
    have hc_eq := congrArg (PowerSeries.coeff (N₀ + kA)) hcr
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hc_eq
    have hmem_NK : (N₀, kA) ∈ Finset.antidiagonal (N₀ + kA) := Finset.mem_antidiagonal.mpr rfl
    have hLHS : ∑ ab ∈ Finset.antidiagonal (N₀ + kA),
        PowerSeries.coeff ab.1 (genUpBSer Q x (edge123Curve 1000 100 1 e) i 0) *
        PowerSeries.coeff ab.2 (genUpASer Q x (edge123Curve 1000 100 1 e) j) =
        MvPolynomial.eval e (upperPoly14 P₀ F₀ i) *
        MvPolynomial.eval e (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 j p))) A₀) := by
      rw [Finset.sum_eq_single (N₀, kA)]
      · rw [(hUpB_coeff e i).2, (hUpA_coeff e j).2]
      · intro ab hab hne; have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < N₀
        · rw [(hUpB_coeff e i).1 ab.1 h1, zero_mul]
        · by_cases h2 : ab.2 < kA
          · rw [(hUpA_coeff e j).1 ab.2 h2, mul_zero]
          · exact False.elim (hne (Prod.ext (by omega) (by omega)))
      · intro h; exact False.elim (h hmem_NK)
    have hRHS : ∑ ab ∈ Finset.antidiagonal (N₀ + kA),
        PowerSeries.coeff ab.1 (genUpBSer Q x (edge123Curve 1000 100 1 e) j 0) *
        PowerSeries.coeff ab.2 (genUpASer Q x (edge123Curve 1000 100 1 e) i) =
        MvPolynomial.eval e (upperPoly14 P₀ F₀ j) *
        MvPolynomial.eval e (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 i p))) A₀) := by
      rw [Finset.sum_eq_single (N₀, kA)]
      · rw [(hUpB_coeff e j).2, (hUpA_coeff e i).2]
      · intro ab hab hne; have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < N₀
        · rw [(hUpB_coeff e j).1 ab.1 h1, zero_mul]
        · by_cases h2 : ab.2 < kA
          · rw [(hUpA_coeff e i).1 ab.2 h2, mul_zero]
          · exact False.elim (hne (Prod.ext (by omega) (by omega)))
      · intro h; exact False.elim (h hmem_NK)
    rw [hLHS, hRHS] at hc_eq
    rw [mul_comm (MvPolynomial.eval e (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 j p))) A₀)),
        mul_comm (MvPolynomial.eval e (rename (fun p ↦ Sum.inl (Sum.inr (upEdge5 i p))) A₀))]
    exact hc_eq
  exact hF₀_ne (kill_F0_of_A0_cross_eq_H123 hP₀_ne hP₀_MA hP₀_c1 hP₀_c2 hP₀_dz0 hP₀_rpos
    hA₀_ne hF₀_MA hF₀_c1 hk₀_pos hF₀_zdeg hcross)

end CloseH123

end IntegrableSystems.BHCC.GlobalO1Branch2W2
