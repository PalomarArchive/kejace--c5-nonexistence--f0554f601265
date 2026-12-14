module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N0AllDeg

/-!
# Pure-`dy` Star-Constant Classification (`pure_dy_kill_of_P1` & `G_all_faces_class`)

This module proves the two pure polynomial algebra theorems that close the final remaining subcase
of `|N| = 0` (`World2N0Complete.lean`):
1. **`pure_dy_kill_of_P1`:** for any nonzero multiaffine homogeneous `P₀ : MvPolynomial Pair4 K`
   of degree `1 ≤ d₀ ≤ 5` with `eval (fun _ ↦ 1) P₀ = 0`, and any multiaffine weighted-homogeneous
   `F₀ : MvPolynomial (Fin 4 ⊕ Fin 4) K` (`wt(inl q) = 1, wt(inr q) = d₀`) satisfying
   `F₀(const c, Z) = 0` and `∀ i j, F₀(star_dy(i), Z(i)) = F₀(star_dy(j), Z(j))`, we have `F₀ = 0`.
2. **`G_all_faces_class`:** for any such `P₀` and any multiaffine weighted-homogeneous
   `G : MvPolynomial (Fin 4 ⊕ Fin 4) K` satisfying `∀ i, G(star_dy(i), Z(i)) = 0`, either `G = 0`
   or `d₀ = 1 ∧ D = 2 ∧ P₀ = C λ * (X p01 - X p23) ∧ G = C μ * ((s₀ - s₁) + λ (Z₀ - Z₁)) * ((s₂ - s₃) - λ (Z₂ - Z₃))`.

Both follow from the Taylor-hierarchy reduction (`m₀ ∈ {1, 2, 3}` in `P₀(1 + t δ)`) to:
- `m₀ = 1`: `star_c_class_linear` (5-parameter linear `P₀`),
- `m₀ = 2`: `star_c_class_deg2_ti` (9-dim degree-2 translation-invariant `Q₂`, via the two universal
  one-pair lemmas `kill_G_of_one_pair_deg2` and `kill_G_of_one_pair_private`),
- `m₀ = 3`: `star_c_class_deg3_ti` (5-dim degree-3 translation-invariant `Q₃`: `L_v ≠ 0` via
  `kill_G_of_one_pair_deg2`, and the unique 1-dim ray `H_cubic` via direct `6×4` Jacobian & `Y01=Y02=Y03=0`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ## 1. `Var7C`, `starCMap`, 16-Coefficient Decomposition `gCoeff`, and `eCoeff` -/

section StarCSetup

variable {K : Type*} [Field K]

/-- The 7 variables on the hyperplane `{dy(starEdge5 k) = c}` viewed from face `i ≠ k`:
- `Sum.inl q` (`q : Fin 4`): `s_q = star_dy(i)(q)` (with `s_{predSlot5SC i k} = c`),
- `Sum.inr r` (`r : Fin 3`): the 3 triangle edges on `Fin 5 \ {i, k}`. -/
abbrev Var7C := Fin 4 ⊕ Fin 3

/-- The unique `q : Fin 4` such that `i.succAbove q = j` (valid when `i ≠ j`). -/
def predSlot5SC (i j : Fin 5) : Fin 4 :=
  if h : j.val < i.val then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by omega⟩

theorem succAbove_predSlot5SC {i j : Fin 5} (h : i ≠ j) :
    i.succAbove (predSlot5SC i j) = j := by
  revert i j h; decide

theorem predSlot5SC_succAbove (i : Fin 5) (q : Fin 4) :
    predSlot5SC i (i.succAbove q) = q := by
  revert i q; decide

/-- The `r`-th vertex of `Fin 5 \ {i, k}` in increasing order (valid when `k ≠ i`). -/
def triVertSC (k i : Fin 5) (r : Fin 3) : Fin 5 :=
  i.succAbove ((predSlot5SC i k).succAbove r)

/-- The `r`-th triangle edge on `Fin 5 \ {i, k}`, opposite `triVertSC k i r`. -/
def triEdgeSC (k i : Fin 5) (r : Fin 3) : Edge5 :=
  let a := triVertSC k i (r.succAbove 0)
  let b := triVertSC k i (r.succAbove 1)
  if h : a < b then ⟨(a, b), h⟩ else ⟨(b, a), by
    have hne : a ≠ b := by
      dsimp only [a, b, triVertSC]
      exact fun heq ↦ by
        have h01 := Fin.succAbove_right_injective (Fin.succAbove_right_injective heq)
        exact (by decide : ∀ r' : Fin 3, r'.succAbove 0 ≠ r'.succAbove 1) r h01
    exact lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

/-- The `Fin 4` slot of `triVertSC k i r` inside `Fin 5 \ {i}`. -/
def triSlotSC (k i : Fin 5) (r : Fin 3) : Fin 4 :=
  (predSlot5SC i k).succAbove r

theorem succAbove_triSlotSC (k i : Fin 5) (r : Fin 3) :
    i.succAbove (triSlotSC k i r) = triVertSC k i r := rfl

/-- Explicit map `Edge5 → Var7C` implementing `dy(starEdge5 k) = s_{q_k}`,
`dy(starEdge5 i q) = s_q`, and `dy(triEdgeSC k i r) = e_r`. -/
def edge5ToVar7 (k i : Fin 5) (ed : Edge5) : Var7C :=
  if ed.val.1 = k ∨ ed.val.2 = k then Sum.inl (predSlot5SC i k)
  else if ed.val.1 = i then Sum.inl (predSlot5SC i ed.val.2)
  else if ed.val.2 = i then Sum.inl (predSlot5SC i ed.val.1)
  else if ed = triEdgeSC k i 0 then Sum.inr 0
  else if ed = triEdgeSC k i 1 then Sum.inr 1
  else Sum.inr 2

theorem edge5ToVar7_starEdge5_i {k i : Fin 5} (hki : k ≠ i) (q : Fin 4) :
    edge5ToVar7 k i (starEdge5 i q) = Sum.inl q := by
  revert k i hki q; decide

theorem edge5ToVar7_starEdge5_k {k i : Fin 5} (hki : k ≠ i) (q : Fin 4) :
    edge5ToVar7 k i (starEdge5 k q) = Sum.inl (predSlot5SC i k) := by
  revert k i hki q; decide

theorem edge5ToVar7_triEdgeSC {k i : Fin 5} (hki : k ≠ i) (r : Fin 3) :
    edge5ToVar7 k i (triEdgeSC k i r) = Sum.inr r := by
  revert k i hki r; decide

/-- The `Fin 5` face evaluation of `P₀` on `lower_j` (full 10-variable `Edge5` version). -/
def lowerZEdge5 (P₀ : MvPolynomial Pair4 K) (j : Fin 5) : MvPolynomial Edge5 K :=
  rename (fun p : Pair4 ↦ upEdge5 j (pair4Comp p)) P₀

/-- The full 10-variable face polynomial `U_i = G(star_dy(i), Z(i)) ∈ K[Edge5]`. -/
def upperDy (P₀ : MvPolynomial Pair4 K) (G : MvPolynomial (Fin 4 ⊕ Fin 4) K) (i : Fin 5) :
    MvPolynomial Edge5 K :=
  eval₂ C (Sum.elim (fun q ↦ X (starEdge5 i q)) (fun q ↦ lowerZEdge5 P₀ (i.succAbove q))) G

/-- `zStarC P₀ k i q` is `lowerZEdge5 P₀ (i.succAbove q)` restricted to `{starEdge5 k = c}`. -/
def zStarC (P₀ : MvPolynomial Pair4 K) (k i : Fin 5) (q : Fin 4) : MvPolynomial Var7C K :=
  rename (fun p : Pair4 ↦ edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p))) P₀

/-- Substitution `Fin 4 ⊕ Fin 4 → K[Var7C]` evaluating `G(star_dy(i), Z(i))` on `{starEdge5 k = c}`. -/
def starCMap (P₀ : MvPolynomial Pair4 K) (k i : Fin 5) : Fin 4 ⊕ Fin 4 → MvPolynomial Var7C K :=
  Sum.elim (fun q ↦ X (Sum.inl q)) (zStarC P₀ k i)

private theorem eval₂_C_eval₂_C_sc {α β γ : Type*} (f : α → MvPolynomial β K)
    (g : β → MvPolynomial γ K) (P : MvPolynomial α K) :
    eval₂ C g (eval₂ C f P) = eval₂ C (fun a ↦ eval₂ C g (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | mul_X p a hp => simp [eval₂_mul, eval₂_X, hp]

theorem rename_edge5ToVar7_upperDy {P₀ : MvPolynomial Pair4 K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K}
    {k i : Fin 5} (hki : k ≠ i) :
    rename (edge5ToVar7 k i) (upperDy P₀ G i) = eval₂ C (starCMap P₀ k i) G := by
  unfold upperDy starCMap
  rw [rename_eq_eval₂, eval₂_C_eval₂_C_sc]
  congr 1; funext u; rcases u with q | q
  · simp [edge5ToVar7_starEdge5_i hki q]
  · simp [lowerZEdge5, zStarC, rename_eq_eval₂, eval₂_C_eval₂_C_sc]

theorem rename_edge5ToVar7_upperDy_k [Infinite K] {P₀ : MvPolynomial Pair4 K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K}
    {k i : Fin 5} (hki : k ≠ i)
    (hP1 : ∀ (c : K) (Z : Fin 4 → K), MvPolynomial.eval (Sum.elim (fun _ ↦ c) Z) G = 0) :
    rename (edge5ToVar7 k i) (upperDy P₀ G k) = 0 := by
  refine MvPolynomial.funext fun f ↦ ?_
  rw [map_zero, eval_rename]; unfold upperDy; rw [eval_eval₂]
  have hid : (MvPolynomial.eval (f ∘ edge5ToVar7 k i)).comp C = RingHom.id K := by ext c; simp
  rw [hid]; change MvPolynomial.eval _ G = 0
  have hfn : (fun u : Fin 4 ⊕ Fin 4 ↦ MvPolynomial.eval (f ∘ edge5ToVar7 k i)
      (Sum.elim (fun q ↦ (X (starEdge5 k q) : MvPolynomial Edge5 K))
        (fun q ↦ lowerZEdge5 P₀ (k.succAbove q)) u)) =
      Sum.elim (fun _ ↦ f (Sum.inl (predSlot5SC i k)))
        (fun q ↦ MvPolynomial.eval (f ∘ edge5ToVar7 k i) (lowerZEdge5 P₀ (k.succAbove q))) := by
    funext u; rcases u with q | q
    · simp [edge5ToVar7_starEdge5_k hki q]
    · rfl
  rw [hfn]; exact hP1 _ _

/-- From `upperDy P₀ G i = upperDy P₀ G k` and `P1`, we immediately get `eval₂ C (starCMap P₀ k i) G = 0`! -/
theorem eval₂_starCMap_eq_zero_of_upperDy_eq [Infinite K] {P₀ : MvPolynomial Pair4 K}
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K}
    (hP1 : ∀ (c : K) (Z : Fin 4 → K), MvPolynomial.eval (Sum.elim (fun _ ↦ c) Z) G = 0)
    (heq : ∀ i j : Fin 5, upperDy P₀ G i = upperDy P₀ G j)
    {k i : Fin 5} (hki : k ≠ i) :
    eval₂ C (starCMap P₀ k i) G = 0 := by
  rw [← rename_edge5ToVar7_upperDy hki, heq i k, rename_edge5ToVar7_upperDy_k hki hP1]

/-- From `∀ i, upperDy P₀ G i = 0`, we immediately get `eval₂ C (starCMap P₀ k i) G = 0`! -/
theorem eval₂_starCMap_eq_zero_of_upperDy_zero {P₀ : MvPolynomial Pair4 K}
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K}
    (h0 : ∀ i : Fin 5, upperDy P₀ G i = 0)
    {k i : Fin 5} (hki : k ≠ i) :
    eval₂ C (starCMap P₀ k i) G = 0 := by
  rw [← rename_edge5ToVar7_upperDy hki, h0 i, map_zero]

/-- Helper `Finsupp` on `α ⊕ β` from `f : α → ℕ` and `g : β → ℕ`. -/
def mkFinsuppSum {α β : Type*} [Fintype α] [Fintype β] (f : α → ℕ) (g : β → ℕ) : α ⊕ β →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim f g)

@[simp] theorem mkFinsuppSum_inl {α β : Type*} [Fintype α] [Fintype β] (f : α → ℕ) (g : β → ℕ) (a : α) :
    mkFinsuppSum f g (Sum.inl a) = f a := rfl

@[simp] theorem mkFinsuppSum_inr {α β : Type*} [Fintype α] [Fintype β] (f : α → ℕ) (g : β → ℕ) (b : β) :
    mkFinsuppSum f g (Sum.inr b) = g b := rfl

/-- Extract the coefficient in `K[Fin 4]` of a given `e`-monomial `d : Fin 3 → ℕ` from `R ∈ K[Var7C]`. -/
def eCoeff (d : Fin 3 → ℕ) (R : MvPolynomial Var7C K) : MvPolynomial (Fin 4) K :=
  ∑ m ∈ R.support.filter (fun m ↦ ∀ r : Fin 3, m (Sum.inr r) = d r),
    monomial (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) (R.coeff m)

theorem coeff_eCoeff (d : Fin 3 → ℕ) (R : MvPolynomial Var7C K) (ms : Fin 4 →₀ ℕ) :
    (eCoeff d R).coeff ms = R.coeff (mkFinsuppSum (fun q ↦ ms q) d) := by
  classical
  let mFull : Var7C →₀ ℕ := mkFinsuppSum (fun q ↦ ms q) d
  unfold eCoeff; rw [coeff_sum]
  by_cases hmem : mFull ∈ R.support
  · have hfmem : mFull ∈ R.support.filter (fun m ↦ ∀ r : Fin 3, m (Sum.inr r) = d r) :=
      Finset.mem_filter.mpr ⟨hmem, fun _ ↦ rfl⟩
    rw [Finset.sum_eq_single mFull]
    · rw [coeff_monomial, ite_eq_left]; ext q; rfl
    · intro m hm hne
      rw [coeff_monomial, ite_eq_right]
      intro hceq; apply hne
      have hmR := (Finset.mem_filter.mp hm).2
      ext u; rcases u with q | r
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f q) hceq; exact this
      · rw [hmR r]; rfl
    · intro h; exact False.elim (h hfmem)
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [coeff_monomial, ite_eq_right]
    intro hceq; apply hmem
    have hm_eq : m = mFull := by
      have hmR := (Finset.mem_filter.mp hm).2
      ext u; rcases u with q | r
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f q) hceq; exact this
      · rw [hmR r]; rfl
    exact hm_eq ▸ (Finset.mem_filter.mp hm).1

theorem eCoeff_zero (d : Fin 3 → ℕ) : eCoeff d (0 : MvPolynomial Var7C K) = 0 := by
  ext ms; rw [coeff_eCoeff]; simp

theorem eCoeff_add (d : Fin 3 → ℕ) (A B : MvPolynomial Var7C K) :
    eCoeff d (A + B) = eCoeff d A + eCoeff d B := by
  ext ms; rw [MvPolynomial.coeff_add, coeff_eCoeff, coeff_eCoeff, coeff_eCoeff, MvPolynomial.coeff_add]

theorem eCoeff_sub (d : Fin 3 → ℕ) (A B : MvPolynomial Var7C K) :
    eCoeff d (A - B) = eCoeff d A - eCoeff d B := by
  ext ms; rw [coeff_sub, coeff_eCoeff, coeff_eCoeff, coeff_eCoeff, coeff_sub]

theorem eCoeff_sum {ι : Type*} (s : Finset ι) (d : Fin 3 → ℕ) (f : ι → MvPolynomial Var7C K) :
    eCoeff d (∑ x ∈ s, f x) = ∑ x ∈ s, eCoeff d (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eCoeff_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eCoeff_add, ih]

theorem eCoeff_C_mul (d : Fin 3 → ℕ) (c : K) (A : MvPolynomial Var7C K) :
    eCoeff d (C c * A) = C c * eCoeff d A := by
  ext ms; rw [coeff_C_mul, coeff_eCoeff, coeff_C_mul, coeff_eCoeff]

theorem eCoeff_rename_inl_mul (d : Fin 3 → ℕ) (A : MvPolynomial (Fin 4) K) (B : MvPolynomial Var7C K) :
    eCoeff d (rename Sum.inl A * B) = A * eCoeff d B := by
  classical
  have hX (q : Fin 4) (R : MvPolynomial Var7C K) : eCoeff d (X (Sum.inl q) * R) = X q * eCoeff d R := by
    ext ms
    rw [coeff_eCoeff, coeff_X_mul', coeff_X_mul']
    by_cases hq : q ∈ ms.support
    · have hq' : Sum.inl q ∈ (mkFinsuppSum (fun r ↦ ms r) d).support := by
        rw [Finsupp.mem_support_iff] at hq ⊢; exact hq
      rw [ite_eq_left hq', ite_eq_left hq, coeff_eCoeff]
      congr 1; ext u; rcases u with q' | r
      · simp only [Finsupp.tsub_apply, Finsupp.single_apply, mkFinsuppSum_inl]
        by_cases he : q' = q
        · subst he; simp
        · simp [he]
      · simp only [Finsupp.tsub_apply, Finsupp.single_apply, mkFinsuppSum_inr, reduceCtorEq, ite_false, Nat.sub_zero]
    · have hq' : Sum.inl q ∉ (mkFinsuppSum (fun r ↦ ms r) d).support := by
        rw [Finsupp.mem_support_iff] at hq ⊢; exact hq
      rw [ite_eq_right hq', ite_eq_right hq]
  induction A using MvPolynomial.induction_on generalizing B with
  | C c => simp [eCoeff_C_mul]
  | add p q hp hq => rw [map_add, add_mul, add_mul, eCoeff_add, hp, hq]
  | mul_X p q ih =>
    rw [map_mul, rename_X, mul_assoc, ih (X (Sum.inl q) * B), hX q B, mul_assoc]

theorem eCoeff_rename_inl (d : Fin 3 → ℕ) (A : MvPolynomial (Fin 4) K) :
    eCoeff d (rename Sum.inl A) = if d = 0 then A else 0 := by
  have h1 := eCoeff_rename_inl_mul d A (1 : MvPolynomial Var7C K)
  rw [mul_one] at h1; rw [h1]
  have hone : eCoeff d (1 : MvPolynomial Var7C K) = if d = 0 then 1 else 0 := by
    ext ms; rw [coeff_eCoeff, coeff_one]
    by_cases hd : d = 0
    · subst hd; rw [ite_eq_left rfl, coeff_one]
      have hiff : (0 : Var7C →₀ ℕ) = mkFinsuppSum (fun q ↦ ms q) (0 : Fin 3 → ℕ) ↔ 0 = ms := by
        constructor
        · intro h; ext q; have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inl q)) h; simpa using this
        · intro h; subst h; ext u; rcases u with q | r <;> simp
      split_ifs with h1 h2 h2 <;> first | rfl | exact False.elim (h2 (hiff.mp h1)) | exact False.elim (h1 (hiff.mpr h2))
    · rw [ite_eq_right hd, AddMonoidAlgebra.coeff_zero]
      have hne0 : (0 : Var7C →₀ ℕ) ≠ mkFinsuppSum (fun q ↦ ms q) d := by
        intro h; apply hd; funext r
        have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inr r)) h
        simpa using this.symm
      rw [ite_eq_right hne0]; rfl
  rw [hone]; split_ifs <;> simp

theorem eCoeff_X_inr_mul (d : Fin 3 → ℕ) (r : Fin 3) (B : MvPolynomial Var7C K) :
    eCoeff d (X (Sum.inr r) * B) =
      if 1 ≤ d r then eCoeff (Function.update d r (d r - 1)) B else 0 := by
  ext ms; rw [coeff_eCoeff, coeff_X_mul']
  by_cases hr : 1 ≤ d r
  · have hr' : Sum.inr r ∈ (mkFinsuppSum (fun q ↦ ms q) d).support := by
      rw [Finsupp.mem_support_iff]; change d r ≠ 0; omega
    rw [ite_eq_left hr', ite_eq_left hr, coeff_eCoeff]
    congr 1; ext u; rcases u with q | r'
    · simp only [Finsupp.tsub_apply, Finsupp.single_apply, mkFinsuppSum_inl, reduceCtorEq, ite_false, Nat.sub_zero]
    · simp only [Finsupp.tsub_apply, Finsupp.single_apply, mkFinsuppSum_inr]
      by_cases he : r' = r
      · subst he; simp only [ite_true, Function.update_self]
      · have hne : (Sum.inr r : Var7C) ≠ Sum.inr r' := fun h ↦ he (Sum.inr.inj h).symm
        simp only [hne, ite_false, Nat.sub_zero, Function.update_of_ne he]
  · have hr' : Sum.inr r ∉ (mkFinsuppSum (fun q ↦ ms q) d).support := by
      rw [Finsupp.mem_support_iff]; change ¬ d r ≠ 0; omega
    rw [ite_eq_right hr', ite_eq_right hr]; rfl

theorem eCoeff_eq_zero_of_eDeg_lt {d : Fin 3 → ℕ} {R : MvPolynomial Var7C K}
    (h : ∀ m ∈ R.support, ∃ r : Fin 3, m (Sum.inr r) < d r) :
    eCoeff d R = 0 := by
  ext ms; rw [coeff_eCoeff, AddMonoidAlgebra.coeff_zero]
  by_contra hne
  obtain ⟨r, hr⟩ := h _ (mem_support_iff.mpr hne)
  exact Nat.lt_irrefl (d r) hr

theorem eCoeff_eq_zero_of_total_eDeg_lt {d : Fin 3 → ℕ} {R : MvPolynomial Var7C K}
    (h : ∀ m ∈ R.support, ∑ r : Fin 3, m (Sum.inr r) < ∑ r : Fin 3, d r) :
    eCoeff d R = 0 := by
  ext ms; rw [coeff_eCoeff, AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hlt := h _ (mem_support_iff.mpr hne)
  have heq : ∑ r : Fin 3, (mkFinsuppSum (fun q ↦ ms q) d) (Sum.inr r) = ∑ r : Fin 3, d r := rfl
  omega

/-- Extract the 16 `K[Fin 4]`-coefficients of a multiaffine `G : MvPolynomial (Fin 4 ⊕ Fin 4) K`. -/
def gCoeff (G : MvPolynomial (Fin 4 ⊕ Fin 4) K) (S : Fin 4 → Bool) : MvPolynomial (Fin 4) K :=
  ∑ m ∈ G.support.filter (fun m ↦ ∀ q : Fin 4, m (Sum.inr q) = if S q then 1 else 0),
    monomial (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) (G.coeff m)

theorem coeff_gCoeff (G : MvPolynomial (Fin 4 ⊕ Fin 4) K) (S : Fin 4 → Bool) (ms : Fin 4 →₀ ℕ) :
    (gCoeff G S).coeff ms =
      G.coeff (mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0)) := by
  classical
  let mFull : Fin 4 ⊕ Fin 4 →₀ ℕ := mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0)
  unfold gCoeff; rw [coeff_sum]
  by_cases hmem : mFull ∈ G.support
  · have hfmem : mFull ∈ G.support.filter (fun m ↦ ∀ q : Fin 4, m (Sum.inr q) = if S q then 1 else 0) :=
      Finset.mem_filter.mpr ⟨hmem, fun _ ↦ rfl⟩
    rw [Finset.sum_eq_single mFull]
    · rw [coeff_monomial, ite_eq_left]; ext q; rfl
    · intro m hm hne
      rw [coeff_monomial, ite_eq_right]
      intro hceq; apply hne
      have hmR := (Finset.mem_filter.mp hm).2
      ext u; rcases u with q | q
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f q) hceq; exact this
      · exact hmR q
    · intro h; exact False.elim (h hfmem)
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [coeff_monomial, ite_eq_right]
    intro hceq; apply hmem
    have hm_eq : m = mFull := by
      have hmR := (Finset.mem_filter.mp hm).2
      ext u; rcases u with q | q
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f q) hceq; exact this
      · exact hmR q
    exact hm_eq ▸ (Finset.mem_filter.mp hm).1

theorem isMA_gCoeff {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G) (S : Fin 4 → Bool) :
    IsMA (gCoeff G S) := by
  intro q; rw [degreeOf_eq_sup]; refine Finset.sup_le fun ms hms ↦ ?_
  have hne := mem_support_iff.mp hms
  rw [coeff_gCoeff] at hne
  have hm_mem := mem_support_iff.mpr hne
  have hle := (monomial_le_degreeOf (Sum.inl q) hm_mem).trans (hMA (Sum.inl q))
  simpa using hle

theorem eq_zero_of_gCoeff_eq_zero {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (h : ∀ S : Fin 4 → Bool, gCoeff G S = 0) : G = 0 := by
  ext m; rw [AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hm := mem_support_iff.mpr hne
  let S : Fin 4 → Bool := fun q ↦ decide (m (Sum.inr q) = 1)
  let ms : Fin 4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
  have hc0 := congrArg (fun R : MvPolynomial (Fin 4) K ↦ R.coeff ms) (h S)
  rw [AddMonoidAlgebra.coeff_zero, coeff_gCoeff] at hc0
  have hmeq : mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0) = m := by
    ext u; rcases u with q | q
    · rfl
    · have hle : m (Sum.inr q) ≤ 1 := (monomial_le_degreeOf (Sum.inr q) hm).trans (hMA (Sum.inr q))
      change (if decide (m (Sum.inr q) = 1) = true then 1 else 0) = m (Sum.inr q)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [hmeq] at hc0; exact hne hc0

theorem gCoeff_add (G₁ G₂ : MvPolynomial (Fin 4 ⊕ Fin 4) K) (S : Fin 4 → Bool) :
    gCoeff (G₁ + G₂) S = gCoeff G₁ S + gCoeff G₂ S := by
  ext ms; rw [MvPolynomial.coeff_add, coeff_gCoeff, coeff_gCoeff, coeff_gCoeff, MvPolynomial.coeff_add]

theorem gCoeff_sub (G₁ G₂ : MvPolynomial (Fin 4 ⊕ Fin 4) K) (S : Fin 4 → Bool) :
    gCoeff (G₁ - G₂) S = gCoeff G₁ S - gCoeff G₂ S := by
  ext ms; rw [coeff_sub, coeff_gCoeff, coeff_gCoeff, coeff_gCoeff, coeff_sub]

theorem gCoeff_C_mul (c : K) (G : MvPolynomial (Fin 4 ⊕ Fin 4) K) (S : Fin 4 → Bool) :
    gCoeff (C c * G) S = C c * gCoeff G S := by
  ext ms; rw [coeff_C_mul, coeff_gCoeff, coeff_C_mul, coeff_gCoeff]

theorem eval₂_starCMap_eq_sum_gCoeff {P₀ : MvPolynomial Pair4 K}
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G) (k i : Fin 5) :
    eval₂ C (starCMap P₀ k i) G =
      ∑ S : Fin 4 → Bool,
        rename Sum.inl (gCoeff G S) *
          ∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), zStarC P₀ k i q := by
  classical
  have hprod_mon (S : Fin 4 → Bool) :
      (∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), (X (Sum.inr q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)) =
        monomial (mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0)) 1 := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
    simp only [mkFinsuppSum_inl, pow_zero, Finset.prod_const_one, one_mul, mkFinsuppSum_inr]
    rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun q _ ↦ by cases S q <;> simp
  have hmd_inr (ms' : Fin 4 →₀ ℕ) (q : Fin 4) :
      Finsupp.mapDomain (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 4) ms' (Sum.inr q) = 0 :=
    Finsupp.mapDomain_of_notMem_range ms' _ (by rintro ⟨_, h⟩; cases h)
  have hG_decomp : G = ∑ S : Fin 4 → Bool,
      rename Sum.inl (gCoeff G S) *
        ∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), X (Sum.inr q) := by
    ext m; rw [coeff_sum]
    by_cases hm : m ∈ G.support
    · let S₀ : Fin 4 → Bool := fun q ↦ decide (m (Sum.inr q) = 1)
      have hS₀ (q : Fin 4) : (if S₀ q then 1 else 0) = m (Sum.inr q) := by
        have hle : m (Sum.inr q) ≤ 1 := (monomial_le_degreeOf (Sum.inr q) hm).trans (hMA (Sum.inr q))
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · simp [S₀, h0]
        · simp [S₀, h1]
      have hterm (S : Fin 4 → Bool) :
          (rename Sum.inl (gCoeff G S) *
            ∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), X (Sum.inr q)).coeff m =
            if S = S₀ then G.coeff m else 0 := by
        rw [hprod_mon S, coeff_mul_monomial']
        by_cases hS : S = S₀
        · subst hS
          have hle_m : mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S₀ q then 1 else 0) ≤ m := by
            intro u; rcases u with q | q
            · simp
            · simp [hS₀ q]
          rw [ite_eq_left hle_m, ite_eq_left rfl, mul_one]
          let ms : Fin 4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          have hsub_eq : m - mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S₀ q then 1 else 0) =
              Finsupp.mapDomain Sum.inl ms := by
            ext u; rcases u with q | q
            · simp [ms, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
            · simp [hS₀ q, hmd_inr]
          rw [hsub_eq, coeff_rename_mapDomain _ Sum.inl_injective, coeff_gCoeff]
          congr 1; ext u; rcases u with q | q
          · rfl
          · exact hS₀ q
        · rw [ite_eq_right hS]
          by_cases hle_m : mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0) ≤ m
          · rw [ite_eq_left hle_m, mul_one]
            let b : Fin 4 ⊕ Fin 4 →₀ ℕ := mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0)
            have hex : ∃ q : Fin 4, (m - b) (Sum.inr q) ≠ 0 := by
              by_contra hall; push Not at hall; apply hS; funext q
              have hq0 := hall q
              have hle_q := hle_m (Sum.inr q)
              simp only [b, Finsupp.tsub_apply, mkFinsuppSum_inr] at hq0 hle_q
              have heq_q : (if S q = true then 1 else 0) = m (Sum.inr q) := by omega
              rw [← hS₀ q] at heq_q; cases h1' : S q <;> cases h2' : S₀ q <;> simp_all
            obtain ⟨q, hq⟩ := hex
            rw [MvPolynomial.coeff_rename_eq_zero]
            intro s hs; exfalso; apply hq
            have hq' := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr q)) hs
            rw [← hq', hmd_inr]
          · rw [ite_eq_right hle_m]
      rw [Finset.sum_congr rfl fun S _ ↦ hterm S, Finset.sum_ite_eq']
      simp
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      symm; refine Finset.sum_eq_zero fun S _ ↦ ?_
      rw [hprod_mon S, coeff_mul_monomial']
      split_ifs with hle_m
      · rw [mul_one]
        by_cases heq_r : ∀ q : Fin 4, m (Sum.inr q) = if S q then 1 else 0
        · let ms : Fin 4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          have hsub_eq : m - mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0) =
              Finsupp.mapDomain Sum.inl ms := by
            ext u; rcases u with q | q
            · simp [ms, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
            · simp [heq_r q, hmd_inr]
          rw [hsub_eq, coeff_rename_mapDomain _ Sum.inl_injective, coeff_gCoeff]
          have hmeq : mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0) = m := by
            ext u; rcases u with q | q
            · rfl
            · exact (heq_r q).symm
          rw [hmeq, MvPolynomial.notMem_support_iff.mp hm]
        · push Not at heq_r; obtain ⟨q, hq⟩ := heq_r
          rw [MvPolynomial.coeff_rename_eq_zero]
          intro s hs; exfalso; apply hq
          have hle_q := hle_m (Sum.inr q)
          have hsub_q := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr q)) hs
          rw [hmd_inr] at hsub_q
          simp only [Finsupp.tsub_apply, mkFinsuppSum_inr] at hle_q hsub_q
          omega
      · rfl
  conv_lhs => rw [hG_decomp]
  rw [eval₂_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [eval₂_mul, eval₂_prod]
  congr 1
  · rw [rename_eq_eval₂, eval₂_C_eval₂_C_sc, rename_eq_eval₂]; congr 1; funext q; simp [starCMap]
  · refine Finset.prod_congr rfl fun q _ ↦ by simp [starCMap]

/-- Convenient named projections for the 16 `K[Fin 4]`-coefficients of `G`:
`gE` (`k=4`), `gD q` (`k=3`, missing `q`), `gC p q` (`k=2`, `{p, q}`), `gB q` (`k=1`, `{q}`), `gA` (`k=0`). -/
def maskAll : Fin 4 → Bool := fun _ ↦ true
def maskDrop (q : Fin 4) : Fin 4 → Bool := fun r ↦ decide (r ≠ q)
def maskPair (a b : Fin 4) : Fin 4 → Bool := fun r ↦ decide (r = a ∨ r = b)
def maskSing (q : Fin 4) : Fin 4 → Bool := fun r ↦ decide (r = q)
def maskEmpty : Fin 4 → Bool := fun _ ↦ false

def gE (G : MvPolynomial (Fin 4 ⊕ Fin 4) K) : MvPolynomial (Fin 4) K := gCoeff G maskAll
def gD (G : MvPolynomial (Fin 4 ⊕ Fin 4) K) (q : Fin 4) : MvPolynomial (Fin 4) K := gCoeff G (maskDrop q)
def gC (G : MvPolynomial (Fin 4 ⊕ Fin 4) K) (a b : Fin 4) : MvPolynomial (Fin 4) K := gCoeff G (maskPair a b)
def gB (G : MvPolynomial (Fin 4 ⊕ Fin 4) K) (q : Fin 4) : MvPolynomial (Fin 4) K := gCoeff G (maskSing q)
def gA (G : MvPolynomial (Fin 4 ⊕ Fin 4) K) : MvPolynomial (Fin 4) K := gCoeff G maskEmpty

theorem gC_comm (G : MvPolynomial (Fin 4 ⊕ Fin 4) K) (a b : Fin 4) : gC G a b = gC G b a := by
  unfold gC maskPair; congr 1; funext r; simp [or_comm]

theorem eq_zero_of_all_g16_zero {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hE : gE G = 0) (hD : ∀ q : Fin 4, gD G q = 0)
    (hC : ∀ a b : Fin 4, a < b → gC G a b = 0)
    (hB : ∀ q : Fin 4, gB G q = 0) (hA : gA G = 0) : G = 0 := by
  refine eq_zero_of_gCoeff_eq_zero hMA fun S ↦ ?_
  have h16 : S = maskAll ∨ (∃ q, S = maskDrop q) ∨ (∃ a b, a < b ∧ S = maskPair a b) ∨
      (∃ q, S = maskSing q) ∨ S = maskEmpty := by
    revert S; decide
  rcases h16 with rfl | ⟨q, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨q, rfl⟩ | rfl
  · exact hE
  · exact hD q
  · exact hC a b hab
  · exact hB q
  · exact hA

end StarCSetup

/-! ## 2. Exact Linear Classification (`star_c_class_linear`, `d₀ = 1`) -/

section LinearStarC

variable {K : Type*} [Field K]

/-- Convenience constructors for the 6 edges of `Pair4`. -/
abbrev p01 : Pair4 := ⟨(0, 1), by decide⟩
abbrev p02 : Pair4 := ⟨(0, 2), by decide⟩
abbrev p03 : Pair4 := ⟨(0, 3), by decide⟩
abbrev p12 : Pair4 := ⟨(1, 2), by decide⟩
abbrev p13 : Pair4 := ⟨(1, 3), by decide⟩
abbrev p23 : Pair4 := ⟨(2, 3), by decide⟩

/-- The unique linear polynomial on `Pair4` with coefficients `c : Pair4 → K`. -/
def linP0 (c : Pair4 → K) : MvPolynomial Pair4 K :=
  ∑ p : Pair4, C (c p) * X p

/-- On `{starEdge5 k = c}` for linear `P₀ = linP0 c`, compute the exact `e`-coefficient `eCoeff d (zStarC (linP0 c) k i q)`
by summing over `Pair4`! -/
theorem zStarC_linP0_eq (c : Pair4 → K) (k i : Fin 5) (q : Fin 4) :
    zStarC (linP0 c) k i q =
      ∑ p : Pair4, C (c p) * X (edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p))) := by
  unfold zStarC linP0
  rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ by simp

/-- The `e`-linear coefficient of `X (Sum.inr r)` in `zStarC (linP0 c) k i q` is `c p` where `edge5ToVar7` hits `inr r`, or `0`. -/
def linECoeff (c : Pair4 → K) (k i : Fin 5) (q : Fin 4) (r : Fin 3) : K :=
  ∑ p : Pair4, if edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p)) = Sum.inr r then c p else 0

/-- The `s`-linear (`e = 0`) part of `zStarC (linP0 c) k i q`, as a polynomial in `K[Fin 4]`. -/
def linSPart (c : Pair4 → K) (k i : Fin 5) (q : Fin 4) : MvPolynomial (Fin 4) K :=
  ∑ p : Pair4, match edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p)) with
    | Sum.inl sq => C (c p) * X sq
    | Sum.inr _ => 0

theorem zStarC_linP0_split (c : Pair4 → K) (k i : Fin 5) (q : Fin 4) :
    zStarC (linP0 c) k i q =
      rename Sum.inl (linSPart c k i q) +
        C (linECoeff c k i q 0) * X (Sum.inr 0) +
        C (linECoeff c k i q 1) * X (Sum.inr 1) +
        C (linECoeff c k i q 2) * X (Sum.inr 2) := by
  rw [zStarC_linP0_eq]
  unfold linSPart linECoeff
  simp only [map_sum, Finset.sum_mul, add_assoc]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases h : edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p)) with
  | inl sq => simp
  | inr r => fin_cases r <;> simp

/-- For `e`-monomial `d : Fin 3 → ℕ`, write the exact `eCoeff d` of a product of `zStarC (linP0 c)`!
Specifically, for any linear polynomial `L = rename Sum.inl s0 + C a0 * X (inr 0) + C a1 * X (inr 1) + C a2 * X (inr 2)`:
`eCoeff d (L * R)` expands cleanly by linearity! -/
theorem eCoeff_lin_mul (d : Fin 3 → ℕ) (s0 : MvPolynomial (Fin 4) K) (a0 a1 a2 : K)
    (R : MvPolynomial Var7C K) :
    eCoeff d ((rename Sum.inl s0 + C a0 * X (Sum.inr 0) + C a1 * X (Sum.inr 1) + C a2 * X (Sum.inr 2)) * R) =
      s0 * eCoeff d R +
      C a0 * (if 1 ≤ d 0 then eCoeff (Function.update d 0 (d 0 - 1)) R else 0) +
      C a1 * (if 1 ≤ d 1 then eCoeff (Function.update d 1 (d 1 - 1)) R else 0) +
      C a2 * (if 1 ≤ d 2 then eCoeff (Function.update d 2 (d 2 - 1)) R else 0) := by
  simp only [add_mul, eCoeff_add, eCoeff_rename_inl_mul, mul_assoc, eCoeff_C_mul, eCoeff_X_inr_mul]

/-- Fast helper: for linear `P₀ = linP0 c`, compute `eCoeff d (eval₂ C (starCMap (linP0 c) k i) G)`
explicitly when `gE = 0` or general!
Even cleaner: define `zLinProd (c : Pair4 → K) (k i : Fin 5) (S : Fin 4 → Bool) (d : Fin 3 → ℕ)`!
Notice: for ANY `S : Fin 4 → Bool` and ANY `d : Fin 3 → ℕ` with `∑ r, d r = (Finset.univ.filter (fun q ↦ S q = true)).card`,
ONLY the `e`-linear parts of `zStarC` contribute to `eCoeff d (∏_{q ∈ S} zStarC)` — so it is a PURE SCALAR `C (linTopCoeff c k i S d)`! -/
def linTopCoeff (c : Pair4 → K) (k i : Fin 5) :
    List (Fin 4) → (Fin 3 → ℕ) → K
  | [], d => if d = 0 then 1 else 0
  | q :: qs, d =>
      (if 1 ≤ d 0 then linECoeff c k i q 0 * linTopCoeff c k i qs (Function.update d 0 (d 0 - 1)) else 0) +
      (if 1 ≤ d 1 then linECoeff c k i q 1 * linTopCoeff c k i qs (Function.update d 1 (d 1 - 1)) else 0) +
      (if 1 ≤ d 2 then linECoeff c k i q 2 * linTopCoeff c k i qs (Function.update d 2 (d 2 - 1)) else 0)

theorem eCoeff_prod_lin_eq_zero_of_lt (c : Pair4 → K) (k i : Fin 5) (qs : List (Fin 4))
    (d : Fin 3 → ℕ) (hlt : qs.length < d 0 + d 1 + d 2) :
    eCoeff d ((qs.map (zStarC (linP0 c) k i)).prod) = 0 := by
  induction qs generalizing d with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil] at hlt ⊢
    have h1 := eCoeff_rename_inl d (1 : MvPolynomial (Fin 4) K)
    rw [map_one] at h1; rw [h1, if_neg]
    intro h0; subst h0; simp at hlt
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons] at hlt ⊢
    rw [zStarC_linP0_split, eCoeff_lin_mul]
    rw [ih d (by omega), mul_zero, zero_add]
    have h0 : (if 1 ≤ d 0 then eCoeff (Function.update d 0 (d 0 - 1)) (qs.map (zStarC (linP0 c) k i)).prod else 0) = 0 := by
      split_ifs with hd; · exact ih _ (by simp; omega)
      · rfl
    have h1 : (if 1 ≤ d 1 then eCoeff (Function.update d 1 (d 1 - 1)) (qs.map (zStarC (linP0 c) k i)).prod else 0) = 0 := by
      split_ifs with hd; · exact ih _ (by simp; omega)
      · rfl
    have h2 : (if 1 ≤ d 2 then eCoeff (Function.update d 2 (d 2 - 1)) (qs.map (zStarC (linP0 c) k i)).prod else 0) = 0 := by
      split_ifs with hd; · exact ih _ (by simp; omega)
      · rfl
    rw [h0, h1, h2]; simp

theorem eCoeff_prod_lin_eq_top (c : Pair4 → K) (k i : Fin 5) (qs : List (Fin 4))
    (d : Fin 3 → ℕ) (heq : qs.length = d 0 + d 1 + d 2) :
    eCoeff d ((qs.map (zStarC (linP0 c) k i)).prod) = C (linTopCoeff c k i qs d) := by
  induction qs generalizing d with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, linTopCoeff] at heq ⊢
    have hd0 : d = 0 := by funext r; fin_cases r <;> simp <;> omega
    subst hd0
    have h1 := eCoeff_rename_inl (0 : Fin 3 → ℕ) (1 : MvPolynomial (Fin 4) K)
    simp at h1 ⊢; exact h1
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, linTopCoeff] at heq ⊢
    rw [zStarC_linP0_split, eCoeff_lin_mul]
    rw [eCoeff_prod_lin_eq_zero_of_lt c k i qs d (by omega), mul_zero, zero_add]
    have h0 : C (linECoeff c k i q 0) *
        (if 1 ≤ d 0 then eCoeff (Function.update d 0 (d 0 - 1)) (qs.map (zStarC (linP0 c) k i)).prod else 0) =
        C (if 1 ≤ d 0 then linECoeff c k i q 0 * linTopCoeff c k i qs (Function.update d 0 (d 0 - 1)) else 0) := by
      split_ifs with hd
      · rw [ih _ (by simp; omega), map_mul]
      · simp
    have h1 : C (linECoeff c k i q 1) *
        (if 1 ≤ d 1 then eCoeff (Function.update d 1 (d 1 - 1)) (qs.map (zStarC (linP0 c) k i)).prod else 0) =
        C (if 1 ≤ d 1 then linECoeff c k i q 1 * linTopCoeff c k i qs (Function.update d 1 (d 1 - 1)) else 0) := by
      split_ifs with hd
      · rw [ih _ (by simp; omega), map_mul]
      · simp
    have h2 : C (linECoeff c k i q 2) *
        (if 1 ≤ d 2 then eCoeff (Function.update d 2 (d 2 - 1)) (qs.map (zStarC (linP0 c) k i)).prod else 0) =
        C (if 1 ≤ d 2 then linECoeff c k i q 2 * linTopCoeff c k i qs (Function.update d 2 (d 2 - 1)) else 0) := by
      split_ifs with hd
      · rw [ih _ (by simp; omega), map_mul]
      · simp
    rw [h0, h1, h2, ← map_add, ← map_add]

/-- Express `∏ q ∈ filter (S q = true), zStarC` as `((List.finRange 4).filter S).map (zStarC ...) |>.prod`. -/
theorem prod_filter_zStarC_eq_list (P₀ : MvPolynomial Pair4 K) (k i : Fin 5) (S : Fin 4 → Bool) :
    (∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), zStarC P₀ k i q) =
      (((List.finRange 4).filter S).map (zStarC P₀ k i)).prod := by
  have hnd : ((List.finRange 4).filter S).Nodup := (List.nodup_finRange 4).filter S
  have hto : ((List.finRange 4).filter S).toFinset = Finset.univ.filter (fun q : Fin 4 ↦ S q = true) := by
    ext q; simp
  rw [← hto, List.prod_toFinset _ hnd]

/-- Master top-`e`-degree extraction for linear `P₀ = linP0 c`:
if `gCoeff G S = 0` for all `S` of cardinality `> n`, and `d 0 + d 1 + d 2 = n`, then
`∑_{|S| = n} C (linTopCoeff c k i (filter S) d) * gCoeff G S = 0`! -/
theorem lin_top_eCoeff_eq_zero {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    {n : ℕ} (hgt : ∀ S : Fin 4 → Bool, n < ((List.finRange 4).filter S).length → gCoeff G S = 0)
    (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = n) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin 4 → Bool ↦ ((List.finRange 4).filter S).length = n),
      C (linTopCoeff c k i ((List.finRange 4).filter S) d) * gCoeff G S = 0 := by
  have h0 := congrArg (eCoeff d) hvan
  rw [eCoeff_zero, eval₂_starCMap_eq_sum_gCoeff hMA, eCoeff_sum] at h0
  rw [← h0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [eCoeff_rename_inl_mul, prod_filter_zStarC_eq_list]
  set qs := (List.finRange 4).filter S
  by_cases hlt : qs.length < n
  · rw [ite_eq_right (ne_of_lt hlt), eCoeff_prod_lin_eq_zero_of_lt c k i qs d (by omega), mul_zero]
  · by_cases heq : qs.length = n
    · rw [ite_eq_left heq, eCoeff_prod_lin_eq_top c k i qs d (by omega), mul_comm]
    · have hgt_s : n < ((List.finRange 4).filter S).length := by change n < qs.length; omega
      rw [ite_eq_right heq, hgt S hgt_s, zero_mul]

/-- Explicit specialization of `lin_top_eCoeff_eq_zero` for `n = 4` (`gE G`). -/
theorem lin_eq_k4 {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = 4) :
    C (linTopCoeff c k i [0, 1, 2, 3] d) * gE G = 0 := by
  have h := lin_top_eCoeff_eq_zero hMA hvan (n := 4)
    (fun S hlt ↦ by have : ((List.finRange 4).filter S).length ≤ 4 := by revert S; decide
                    omega) d hd
  have hset : Finset.univ.filter (fun S : Fin 4 → Bool ↦ ((List.finRange 4).filter S).length = 4) =
      {maskAll} := by decide
  have hf : (List.finRange 4).filter maskAll = [0, 1, 2, 3] := by decide
  rw [hset, Finset.sum_singleton, hf] at h
  exact h

/-- Explicit specialization of `lin_top_eCoeff_eq_zero` for `n = 3` (`gD G 0..3`). -/
theorem lin_eq_k3 {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = 3) :
    C (linTopCoeff c k i [1, 2, 3] d) * gD G 0 +
    C (linTopCoeff c k i [0, 2, 3] d) * gD G 1 +
    C (linTopCoeff c k i [0, 1, 3] d) * gD G 2 +
    C (linTopCoeff c k i [0, 1, 2] d) * gD G 3 = 0 := by
  have h := lin_top_eCoeff_eq_zero hMA hvan (n := 3)
    (fun S hlt ↦ by
      have hS : S = maskAll := by revert S hlt; decide
      rw [hS]; exact hE) d hd
  have hset : Finset.univ.filter (fun S : Fin 4 → Bool ↦ ((List.finRange 4).filter S).length = 3) =
      {maskDrop 0, maskDrop 1, maskDrop 2, maskDrop 3} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have hf0 : (List.finRange 4).filter (maskDrop 0) = [1, 2, 3] := by decide
  have hf1 : (List.finRange 4).filter (maskDrop 1) = [0, 2, 3] := by decide
  have hf2 : (List.finRange 4).filter (maskDrop 2) = [0, 1, 3] := by decide
  have hf3 : (List.finRange 4).filter (maskDrop 3) = [0, 1, 2] := by decide
  rw [hf0, hf1, hf2, hf3] at h
  dsimp only [gD]; linear_combination h

/-- Explicit specialization of `lin_top_eCoeff_eq_zero` for `n = 2` (`gC G`). -/
theorem lin_eq_k2 {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (hD : ∀ q : Fin 4, gD G q = 0)
    (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = 2) :
    C (linTopCoeff c k i [0, 1] d) * gC G 0 1 +
    C (linTopCoeff c k i [0, 2] d) * gC G 0 2 +
    C (linTopCoeff c k i [0, 3] d) * gC G 0 3 +
    C (linTopCoeff c k i [1, 2] d) * gC G 1 2 +
    C (linTopCoeff c k i [1, 3] d) * gC G 1 3 +
    C (linTopCoeff c k i [2, 3] d) * gC G 2 3 = 0 := by
  have h := lin_top_eCoeff_eq_zero hMA hvan (n := 2)
    (fun S hlt ↦ by
      have hS : S = maskAll ∨ S = maskDrop 0 ∨ S = maskDrop 1 ∨ S = maskDrop 2 ∨ S = maskDrop 3 := by
        revert S hlt; decide
      rcases hS with rfl | rfl | rfl | rfl | rfl
      · exact hE
      · exact hD 0
      · exact hD 1
      · exact hD 2
      · exact hD 3) d hd
  have hset : Finset.univ.filter (fun S : Fin 4 → Bool ↦ ((List.finRange 4).filter S).length = 2) =
      {maskPair 0 1, maskPair 0 2, maskPair 0 3, maskPair 1 2, maskPair 1 3, maskPair 2 3} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have hf01 : (List.finRange 4).filter (maskPair 0 1) = [0, 1] := by decide
  have hf02 : (List.finRange 4).filter (maskPair 0 2) = [0, 2] := by decide
  have hf03 : (List.finRange 4).filter (maskPair 0 3) = [0, 3] := by decide
  have hf12 : (List.finRange 4).filter (maskPair 1 2) = [1, 2] := by decide
  have hf13 : (List.finRange 4).filter (maskPair 1 3) = [1, 3] := by decide
  have hf23 : (List.finRange 4).filter (maskPair 2 3) = [2, 3] := by decide
  rw [hf01, hf02, hf03, hf12, hf13, hf23] at h
  dsimp only [gC]; linear_combination h

/-- Explicit specialization of `lin_top_eCoeff_eq_zero` for `n = 1` (`gB G 0..3`). -/
theorem lin_eq_k1 {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (hD : ∀ q : Fin 4, gD G q = 0)
    (hC : ∀ a b : Fin 4, a < b → gC G a b = 0)
    (r : Fin 3) :
    C (linECoeff c k i 0 r) * gB G 0 +
    C (linECoeff c k i 1 r) * gB G 1 +
    C (linECoeff c k i 2 r) * gB G 2 +
    C (linECoeff c k i 3 r) * gB G 3 = 0 := by
  let d : Fin 3 → ℕ := Pi.single r 1
  have hd : d 0 + d 1 + d 2 = 1 := by fin_cases r <;> decide
  have h := lin_top_eCoeff_eq_zero hMA hvan (n := 1)
    (fun S hlt ↦ by
      have hS : S = maskAll ∨ (∃ q, S = maskDrop q) ∨ (∃ a b, a < b ∧ S = maskPair a b) := by
        revert S hlt; decide
      rcases hS with rfl | ⟨q, rfl⟩ | ⟨a, b, hab, rfl⟩
      · exact hE
      · exact hD q
      · exact hC a b hab) d hd
  have hset : Finset.univ.filter (fun S : Fin 4 → Bool ↦ ((List.finRange 4).filter S).length = 1) =
      {maskSing 0, maskSing 1, maskSing 2, maskSing 3} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have hf0 : (List.finRange 4).filter (maskSing 0) = [0] := by decide
  have hf1 : (List.finRange 4).filter (maskSing 1) = [1] := by decide
  have hf2 : (List.finRange 4).filter (maskSing 2) = [2] := by decide
  have hf3 : (List.finRange 4).filter (maskSing 3) = [3] := by decide
  have htop (q : Fin 4) : linTopCoeff c k i [q] d = linECoeff c k i q r := by
    fin_cases r
    · have h0 : Function.update (Pi.single 0 1 : Fin 3 → ℕ) 0 0 = 0 := by funext x; fin_cases x <;> decide
      simp [linTopCoeff, d, h0]
    · have h1 : Function.update (Pi.single 1 1 : Fin 3 → ℕ) 1 0 = 0 := by funext x; fin_cases x <;> decide
      simp [linTopCoeff, d, h1]
    · have h2 : Function.update (Pi.single 2 1 : Fin 3 → ℕ) 2 0 = 0 := by funext x; fin_cases x <;> decide
      simp [linTopCoeff, d, h2]
  rw [hf0, hf1, hf2, hf3, htop 0, htop 1, htop 2, htop 3] at h
  dsimp only [gB]; linear_combination h

/-- Helper to kill a polynomial `R : MvPolynomial (Fin 4) K` from `C a * R = 0` and `a ≠ 0`. -/
theorem eq_zero_of_C_mul_eq_zero_sc {a : K} {R : MvPolynomial (Fin 4) K}
    (ha : a ≠ 0) (h : C a * R = 0) : R = 0 :=
  (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr ha)

/-- Fast computable lookup: which (unique) `Pair4` hits `Sum.inr r` in `zStarC (linP0 c) k i q`. -/
def edge5HitPair (k i : Fin 5) (q : Fin 4) (r : Fin 3) : Option Pair4 :=
  if edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p01)) = Sum.inr r then some p01
  else if edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p02)) = Sum.inr r then some p02
  else if edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p03)) = Sum.inr r then some p03
  else if edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p12)) = Sum.inr r then some p12
  else if edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p13)) = Sum.inr r then some p13
  else if edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p23)) = Sum.inr r then some p23
  else none

/-- Evaluate `Option Pair4` at `c : Pair4 → K`. -/
def optPairVal (c : Pair4 → K) : Option Pair4 → K
  | some p => c p
  | none => 0

theorem linECoeff_eq_opt (c : Pair4 → K) {k i : Fin 5} (hki : k ≠ i) (q : Fin 4) (r : Fin 3) :
    linECoeff c k i q r = optPairVal c (edge5HitPair k i q r) := by
  have huniq : ∀ (k' i' : Fin 5), k' ≠ i' → ∀ (q' : Fin 4) (r' : Fin 3) (p₁ p₂ : Pair4),
      edge5ToVar7 k' i' (upEdge5 (i'.succAbove q') (pair4Comp p₁)) = Sum.inr r' →
      edge5ToVar7 k' i' (upEdge5 (i'.succAbove q') (pair4Comp p₂)) = Sum.inr r' → p₁ = p₂ := by decide
  have hmem : ∀ (k' i' : Fin 5), k' ≠ i' → ∀ (q' : Fin 4) (r' : Fin 3) (p' : Pair4),
      edge5HitPair k' i' q' r' = some p' ↔
        edge5ToVar7 k' i' (upEdge5 (i'.succAbove q') (pair4Comp p')) = Sum.inr r' := by decide
  unfold linECoeff
  cases hopt : edge5HitPair k i q r with
  | none =>
    simp only [optPairVal]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p)) ≠ Sum.inr r := fun he ↦ by
      have := (hmem k i hki q r p).mpr he; rw [hopt] at this; simp at this
    simp [hne]
  | some p₀ =>
    simp only [optPairVal]
    have hp₀ : edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p₀)) = Sum.inr r :=
      (hmem k i hki q r p₀).mp hopt
    rw [Finset.sum_eq_single p₀]
    · simp [hp₀]
    · intro p _ hpne
      have hne : edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p)) ≠ Sum.inr r := fun he ↦
        hpne (huniq k i hki q r p p₀ he hp₀)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ p₀))

/-- Instant evaluator for `lin_eq_k1` using `edge5HitPair` (0 heartbeats!). -/
theorem lin_eq_k1_opt {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hki : k ≠ i) (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (hD : ∀ q : Fin 4, gD G q = 0)
    (hC : ∀ a b : Fin 4, a < b → gC G a b = 0)
    (r : Fin 3) (o0 o1 o2 o3 : Option Pair4)
    (h0 : edge5HitPair k i 0 r = o0) (h1 : edge5HitPair k i 1 r = o1)
    (h2 : edge5HitPair k i 2 r = o2) (h3 : edge5HitPair k i 3 r = o3) :
    C (optPairVal c o0) * gB G 0 + C (optPairVal c o1) * gB G 1 +
    C (optPairVal c o2) * gB G 2 + C (optPairVal c o3) * gB G 3 = 0 := by
  have h := lin_eq_k1 hMA hvan hE hD hC r
  rw [linECoeff_eq_opt c hki 0 r, linECoeff_eq_opt c hki 1 r,
    linECoeff_eq_opt c hki 2 r, linECoeff_eq_opt c hki 3 r, h0, h1, h2, h3] at h
  exact h

/-- Step 2.4 (`k = 1`): for ANY nonzero linear `P₀ = linP0 c` with `∑ c = 0`,
`gE = 0, gD = 0, gC = 0 ⇒ gB = 0 ∧ gA = 0` (so `G = 0`)! -/
theorem lin_kill_k1_k0 [CharZero K] {c : Pair4 → K}
    (hsum : c p01 + c p02 + c p03 + c p12 + c p13 + c p23 = 0)
    (hne : ∃ p : Pair4, c p ≠ 0)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (hD : ∀ q : Fin 4, gD G q = 0)
    (hC : ∀ a b : Fin 4, a < b → gC G a b = 0) :
    G = 0 := by
  have hp6_all : ∀ p : Pair4, p = p01 ∨ p = p02 ∨ p = p03 ∨ p = p12 ∨ p = p13 ∨ p = p23 := by decide
  have e_01_01 : C (c p01) * gB G 0 + C (c p01) * gB G 1 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE hD hC 0
      (some p01) (some p01) none none (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_01_02 : C (c p02) * gB G 0 + C (c p02) * gB G 1 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (0 : Fin 5) ≠ 2) (hvan 0 2 (by decide)) hE hD hC 0
      (some p01) (some p01) none none (by decide) (by decide) (by decide) (by decide)
    -- Wait: let's use `(0, 3) r=0` for `(c02, c02)`!
    have h2 := lin_eq_k1_opt hMA (by decide : (0 : Fin 5) ≠ 3) (hvan 0 3 (by decide)) hE hD hC 0
      (some p02) (some p02) none none (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h2
  have e_01_03 : C (c p03) * gB G 0 + C (c p03) * gB G 1 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) hE hD hC 0
      (some p03) (some p03) none none (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_12_02 : C (c p02) * gB G 1 + C (c p02) * gB G 2 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (2 : Fin 5) ≠ 0) (hvan 2 0 (by decide)) hE hD hC 1
      none (some p02) (some p02) none (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_12_12 : C (c p12) * gB G 1 + C (c p12) * gB G 2 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (1 : Fin 5) ≠ 2) (hvan 1 2 (by decide)) hE hD hC 1
      none (some p12) (some p12) none (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_12_13 : C (c p13) * gB G 1 + C (c p13) * gB G 2 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (1 : Fin 5) ≠ 4) (hvan 1 4 (by decide)) hE hD hC 1
      none (some p13) (some p13) none (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_23_03 : C (c p03) * gB G 2 + C (c p03) * gB G 3 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (3 : Fin 5) ≠ 0) (hvan 3 0 (by decide)) hE hD hC 2
      none none (some p03) (some p03) (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_23_13 : C (c p13) * gB G 2 + C (c p13) * gB G 3 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (3 : Fin 5) ≠ 1) (hvan 3 1 (by decide)) hE hD hC 2
      none none (some p13) (some p13) (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_23_23 : C (c p23) * gB G 2 + C (c p23) * gB G 3 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) hE hD hC 2
      none none (some p23) (some p23) (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_02_a : C (c p02) * gB G 0 + C (c p01) * gB G 2 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE hD hC 1
      (some p02) none (some p01) none (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_02_b : C (c p12) * gB G 0 + C (c p02) * gB G 2 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (0 : Fin 5) ≠ 2) (hvan 0 2 (by decide)) hE hD hC 1
      (some p12) none (some p02) none (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_02_c : C (c p13) * gB G 0 + C (c p03) * gB G 2 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) hE hD hC 1
      (some p13) none (some p03) none (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_03_a : C (c p03) * gB G 0 + C (c p01) * gB G 3 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE hD hC 2
      (some p03) none none (some p01) (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_03_b : C (c p13) * gB G 0 + C (c p02) * gB G 3 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (0 : Fin 5) ≠ 2) (hvan 0 2 (by decide)) hE hD hC 2
      (some p13) none none (some p02) (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_03_c : C (c p23) * gB G 0 + C (c p03) * gB G 3 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) hE hD hC 2
      (some p23) none none (some p03) (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_13_a : C (c p03) * gB G 1 + C (c p02) * gB G 3 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (2 : Fin 5) ≠ 0) (hvan 2 0 (by decide)) hE hD hC 2
      none (some p03) none (some p02) (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_13_b : C (c p13) * gB G 1 + C (c p12) * gB G 3 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (1 : Fin 5) ≠ 2) (hvan 1 2 (by decide)) hE hD hC 2
      none (some p13) none (some p12) (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  have e_13_c : C (c p23) * gB G 1 + C (c p13) * gB G 3 = 0 := by
    have h := lin_eq_k1_opt hMA (by decide : (1 : Fin 5) ≠ 4) (hvan 1 4 (by decide)) hE hD hC 2
      none (some p23) none (some p13) (by decide) (by decide) (by decide) (by decide)
    simpa [optPairVal] using h
  -- Helper: if `gB G 0 + gB G 1 = 0`, `gB G 1 + gB G 2 = 0`, `gB G 2 + gB G 3 = 0`, then `gB = (-1)^q * B0`,
  -- so `e_02_a` gives `(c p02 + c p01) * B0 = 0`, `e_03_a` gives `(c p03 - c p01) * B0 = 0`, etc.!
  have hB_alt_kill (h01 : gB G 0 + gB G 1 = 0) (h12 : gB G 1 + gB G 2 = 0) (h23 : gB G 2 + gB G 3 = 0) :
      ∀ q : Fin 4, gB G q = 0 := by
    have hb1 : gB G 1 = -gB G 0 := by linear_combination h01
    have hb2 : gB G 2 = gB G 0 := by linear_combination h12 - h01
    have hb3 : gB G 3 = -gB G 0 := by linear_combination h23 - h12 + h01
    have hB0 : gB G 0 = 0 := by
      have h1 : C (c p02 + c p01) * gB G 0 = 0 := by rw [map_add]; linear_combination e_02_a + C (c p01) * (h01 - h12)
      have h2 : C (c p12 + c p02) * gB G 0 = 0 := by rw [map_add]; linear_combination e_02_b + C (c p02) * (h01 - h12)
      have h3 : C (c p13 + c p03) * gB G 0 = 0 := by rw [map_add]; linear_combination e_02_c + C (c p03) * (h01 - h12)
      have h4 : C (c p03 - c p01) * gB G 0 = 0 := by rw [map_sub]; linear_combination e_03_a - C (c p01) * (h23 - h12 + h01)
      have h5 : C (c p13 - c p02) * gB G 0 = 0 := by rw [map_sub]; linear_combination e_03_b - C (c p02) * (h23 - h12 + h01)
      have h6 : C (c p23 - c p03) * gB G 0 = 0 := by rw [map_sub]; linear_combination e_03_c - C (c p03) * (h23 - h12 + h01)
      have h7 : C (c p03 + c p02) * gB G 0 = 0 := by
        rw [map_add]; linear_combination -e_13_a + C (c p03) * h01 + C (c p02) * (h23 - h12 + h01)
      -- From h1..h7: if `gB G 0 ≠ 0`, then `c02 = -c01`, `c12 = c01`, `c03 = c01`, `c13 = -c01`, `c23 = c01`,
      -- AND `c03 + c02 = 0` holds, while `sum = c01 - c01 + c01 + c01 - c01 + c01 = 2 * c01 = 0 => c01 = 0`, contradicting `hne`!
      by_contra hne0
      have s1 : c p02 + c p01 = 0 := by by_contra hc; exact hne0 (eq_zero_of_C_mul_eq_zero_sc hc h1)
      have s2 : c p12 + c p02 = 0 := by by_contra hc; exact hne0 (eq_zero_of_C_mul_eq_zero_sc hc h2)
      have s4 : c p03 - c p01 = 0 := by by_contra hc; exact hne0 (eq_zero_of_C_mul_eq_zero_sc hc h4)
      have s5 : c p13 - c p02 = 0 := by by_contra hc; exact hne0 (eq_zero_of_C_mul_eq_zero_sc hc h5)
      have s6 : c p23 - c p03 = 0 := by by_contra hc; exact hne0 (eq_zero_of_C_mul_eq_zero_sc hc h6)
      have h2c : (2 : K) * c p01 = 0 := by linear_combination hsum - s1 - s2 - 2 * s4 - s5 - s6
      have hc01_0 : c p01 = 0 := (mul_eq_zero.mp h2c).resolve_left (by norm_num)
      obtain ⟨p, hp⟩ := hne
      rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hp hc01_0
      · exact hp (by linear_combination s1 - hc01_0)
      · exact hp (by linear_combination s4 + hc01_0)
      · exact hp (by linear_combination s2 - s1 + hc01_0)
      · exact hp (by linear_combination s5 + s1 - hc01_0)
      · exact hp (by linear_combination s6 + s4 + hc01_0)
    intro q; fin_cases q <;> simp [hb1, hb2, hb3, hB0]
  have hB0 : ∀ q : Fin 4, gB G q = 0 := by
    by_cases h01 : c p01 ≠ 0 ∨ c p02 ≠ 0 ∨ c p03 ≠ 0
    · have hB01 : gB G 0 + gB G 1 = 0 := by
        rcases h01 with h | h | h
        · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_01_01)
        · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_01_02)
        · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_01_03)
      by_cases h12 : c p02 ≠ 0 ∨ c p12 ≠ 0 ∨ c p13 ≠ 0
      · have hB12 : gB G 1 + gB G 2 = 0 := by
          rcases h12 with h | h | h
          · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_12_02)
          · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_12_12)
          · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_12_13)
        by_cases h23 : c p03 ≠ 0 ∨ c p13 ≠ 0 ∨ c p23 ≠ 0
        · have hB23 : gB G 2 + gB G 3 = 0 := by
            rcases h23 with h | h | h
            · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_23_03)
            · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_23_13)
            · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_23_23)
          exact hB_alt_kill hB01 hB12 hB23
        · -- `c03 = c13 = c23 = 0`, so `c01 + c02 + c12 = 0`!
          push Not at h23; rcases h23 with ⟨h03, h13, h23⟩
          have hB3 : gB G 3 = 0 := by
            by_cases hc01 : c p01 ≠ 0
            · exact eq_zero_of_C_mul_eq_zero_sc hc01 (by rw [h03, map_zero, zero_mul, zero_add] at e_03_a; exact e_03_a)
            · push Not at hc01
              by_cases hc02 : c p02 ≠ 0
              · exact eq_zero_of_C_mul_eq_zero_sc hc02 (by rw [h13, map_zero, zero_mul, zero_add] at e_03_b; exact e_03_b)
              · push Not at hc02
                have hc12 : c p12 ≠ 0 := by
                  obtain ⟨p, hp⟩ := hne
                  rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd hc01 hp
                  · exact absurd hc02 hp
                  · exact absurd h03 hp
                  · exact hp
                  · exact absurd h13 hp
                  · exact absurd h23 hp
                exact eq_zero_of_C_mul_eq_zero_sc hc12 (by rw [h13, map_zero, zero_mul, zero_add] at e_13_b; exact e_13_b)
          have hB0' : gB G 0 = 0 := by
            by_contra hne0
            have s1 : c p02 + c p01 = 0 := by
              by_contra hc; exact hne0 (eq_zero_of_C_mul_eq_zero_sc hc (by rw [map_add]; linear_combination e_02_a + C (c p01) * (hB01 - hB12)))
            have s2 : c p12 + c p02 = 0 := by
              by_contra hc; exact hne0 (eq_zero_of_C_mul_eq_zero_sc hc (by rw [map_add]; linear_combination e_02_b + C (c p02) * (hB01 - hB12)))
            have hc01_0 : c p01 = 0 := by linear_combination hsum - s2 - h03 - h13 - h23
            obtain ⟨p, hp⟩ := hne
            rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hp hc01_0
            · exact hp (by linear_combination s1 - hc01_0)
            · exact hp h03
            · exact hp (by linear_combination s2 - s1 + hc01_0)
            · exact hp h13
            · exact hp h23
          intro q; fin_cases q
          · exact hB0'
          · change gB G 1 = 0; linear_combination hB01 - hB0'
          · change gB G 2 = 0; linear_combination hB12 - hB01 + hB0'
          · exact hB3
      · -- `c02 = c12 = c13 = 0`, so `c01 + c03 + c23 = 0`!
        push Not at h12; rcases h12 with ⟨h02, h12, h13⟩
        have hB2 : gB G 2 = 0 := by
          rcases h01 with hc01 | hc02 | hc03
          · exact eq_zero_of_C_mul_eq_zero_sc hc01 (by rw [h02, map_zero, zero_mul, zero_add] at e_02_a; exact e_02_a)
          · exact absurd h02 hc02
          · exact eq_zero_of_C_mul_eq_zero_sc hc03 (by rw [h13, map_zero, zero_mul, zero_add] at e_02_c; exact e_02_c)
        have hB1 : gB G 1 = 0 := by
          by_cases hc03 : c p03 ≠ 0
          · exact eq_zero_of_C_mul_eq_zero_sc hc03 (by rw [h02, map_zero, zero_mul, add_zero] at e_13_a; exact e_13_a)
          · push Not at hc03
            have hc23 : c p23 ≠ 0 := by
              rcases h01 with hc01 | hc02 | hc03'
              · intro h23; exact hc01 (by linear_combination hsum - h02 - hc03 - h12 - h13 - h23)
              · exact absurd h02 hc02
              · exact absurd hc03 hc03'
            exact eq_zero_of_C_mul_eq_zero_sc hc23 (by rw [h13, map_zero, zero_mul, add_zero] at e_13_c; exact e_13_c)
        have hB0' : gB G 0 = 0 := by linear_combination hB01 - hB1
        have hB3 : gB G 3 = 0 := by
          by_cases hc01 : c p01 ≠ 0
          · exact eq_zero_of_C_mul_eq_zero_sc hc01 (by rw [hB0', mul_zero, zero_add] at e_03_a; exact e_03_a)
          · push Not at hc01
            have hc03 : c p03 ≠ 0 := by rcases h01 with h | h | h <;> first | exact absurd hc01 h | exact absurd h02 h | exact h
            exact eq_zero_of_C_mul_eq_zero_sc hc03 (by rw [hB0', mul_zero, zero_add] at e_03_c; exact e_03_c)
        intro q; fin_cases q <;> assumption
    · -- `c01 = c02 = c03 = 0`, so `c12 + c13 + c23 = 0`!
      push Not at h01; rcases h01 with ⟨h01, h02, h03⟩
      have hB0' : gB G 0 = 0 := by
        by_cases hc12 : c p12 ≠ 0
        · exact eq_zero_of_C_mul_eq_zero_sc hc12 (by rw [h02, map_zero, zero_mul, add_zero] at e_02_b; exact e_02_b)
        · push Not at hc12
          by_cases hc13 : c p13 ≠ 0
          · exact eq_zero_of_C_mul_eq_zero_sc hc13 (by rw [h03, map_zero, zero_mul, add_zero] at e_02_c; exact e_02_c)
          · push Not at hc13
            have hc23 : c p23 ≠ 0 := by
              obtain ⟨p, hp⟩ := hne
              rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd h01 hp
              · exact absurd h02 hp
              · exact absurd h03 hp
              · exact absurd hc12 hp
              · exact absurd hc13 hp
              · exact hp
            exact eq_zero_of_C_mul_eq_zero_sc hc23 (by rw [h03, map_zero, zero_mul, add_zero] at e_03_c; exact e_03_c)
      have h12_nz : c p12 ≠ 0 ∨ c p13 ≠ 0 := by
        by_contra hall; push Not at hall
        have hc23 : c p23 = 0 := by linear_combination hsum - h01 - h02 - h03 - hall.1 - hall.2
        obtain ⟨p, hp⟩ := hne
        rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hp h01
        · exact hp h02
        · exact hp h03
        · exact hp hall.1
        · exact hp hall.2
        · exact hp hc23
      have h23_nz : c p13 ≠ 0 ∨ c p23 ≠ 0 := by
        by_contra hall; push Not at hall
        have hc12 : c p12 = 0 := by linear_combination hsum - h01 - h02 - h03 - hall.1 - hall.2
        obtain ⟨p, hp⟩ := hne
        rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hp h01
        · exact hp h02
        · exact hp h03
        · exact hp hc12
        · exact hp hall.1
        · exact hp hall.2
      have hB12 : gB G 1 + gB G 2 = 0 := by
        rcases h12_nz with h | h
        · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_12_12)
        · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_12_13)
      have hB23 : gB G 2 + gB G 3 = 0 := by
        rcases h23_nz with h | h
        · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_23_13)
        · exact eq_zero_of_C_mul_eq_zero_sc h (by linear_combination e_23_23)
      have hB1 : gB G 1 = 0 := by
        by_contra hne1
        have s1 : c p13 + c p12 = 0 := by
          by_contra hc; exact hne1 (eq_zero_of_C_mul_eq_zero_sc hc (by rw [map_add]; linear_combination e_13_b - C (c p12) * (hB23 - hB12)))
        have s2 : c p23 + c p13 = 0 := by
          by_contra hc; exact hne1 (eq_zero_of_C_mul_eq_zero_sc hc (by rw [map_add]; linear_combination e_13_c - C (c p13) * (hB23 - hB12)))
        have hc23 : c p23 = 0 := by linear_combination hsum - h01 - h02 - h03 - s1
        have hc13 : c p13 = 0 := by linear_combination s2 - hc23
        have hc12 : c p12 = 0 := by linear_combination s1 - hc13
        rcases h12_nz with h | h <;> [exact h hc12; exact h hc13]
      intro q; fin_cases q
      · exact hB0'
      · exact hB1
      · change gB G 2 = 0; linear_combination hB12 - hB1
      · change gB G 3 = 0; linear_combination hB23 - hB12 + hB1
  -- Step 2.5 (`k = 0`): `eCoeff 0` gives `gA G = 0`!
  have hA0 : gA G = 0 := by
    have h := lin_top_eCoeff_eq_zero hMA (hvan 0 1 (by decide)) (n := 0)
      (fun S hlt ↦ by
        have hS : S = maskAll ∨ (∃ q, S = maskDrop q) ∨ (∃ a b, a < b ∧ S = maskPair a b) ∨ (∃ q, S = maskSing q) := by
          revert S hlt; decide
        rcases hS with rfl | ⟨q, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨q, rfl⟩
        · exact hE
        · exact hD q
        · exact hC a b hab
        · exact hB0 q) (0 : Fin 3 → ℕ) rfl
    have hset : Finset.univ.filter (fun S : Fin 4 → Bool ↦ ((List.finRange 4).filter S).length = 0) =
        {maskEmpty} := by decide
    rw [hset, Finset.sum_singleton] at h
    have hf : (List.finRange 4).filter maskEmpty = [] := by decide
    rw [hf] at h; simpa [linTopCoeff, gA] using h
  exact eq_zero_of_all_g16_zero hMA hE hD hC hB0 hA0

/-! ### Computable 0-heartbeat evaluator for `linTopCoeff` (degrees `k = 4, 3, 2`) -/

/-- Purely computable list of `Pair4` monomials for `linTopCoeff c k i qs d`. -/
def linTopCoeffList (k i : Fin 5) : List (Fin 4) → (Fin 3 → ℕ) → List (List Pair4)
  | [], d => if d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 then [[]] else []
  | q :: qs, d =>
    (if d 0 = 0 then [] else match edge5HitPair k i q 0 with
      | none => []
      | some p => (linTopCoeffList k i qs (Function.update d 0 (d 0 - 1))).map (p :: ·)) ++
    (if d 1 = 0 then [] else match edge5HitPair k i q 1 with
      | none => []
      | some p => (linTopCoeffList k i qs (Function.update d 1 (d 1 - 1))).map (p :: ·)) ++
    (if d 2 = 0 then [] else match edge5HitPair k i q 2 with
      | none => []
      | some p => (linTopCoeffList k i qs (Function.update d 2 (d 2 - 1))).map (p :: ·))

/-- Evaluate a `List (List Pair4)` sum-of-products at `c : Pair4 → K`. -/
def evalPairList (c : Pair4 → K) (L : List (List Pair4)) : K :=
  (L.map fun ps ↦ (ps.map c).prod).sum

private lemma evalPairList_append (c : Pair4 → K) (L₁ L₂ : List (List Pair4)) :
    evalPairList c (L₁ ++ L₂) = evalPairList c L₁ + evalPairList c L₂ := by
  simp [evalPairList, List.map_append, List.sum_append]

private lemma evalPairList_map_cons (c : Pair4 → K) (p : Pair4) (L : List (List Pair4)) :
    evalPairList c (L.map (p :: ·)) = c p * evalPairList c L := by
  induction L with
  | nil => simp [evalPairList]
  | cons ps rest ih =>
    simp only [evalPairList, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem linTopCoeff_eq_evalPairList (c : Pair4 → K) {k i : Fin 5} (hki : k ≠ i)
    (qs : List (Fin 4)) (d : Fin 3 → ℕ) :
    linTopCoeff c k i qs d = evalPairList c (linTopCoeffList k i qs d) := by
  induction qs generalizing d with
  | nil =>
    simp only [linTopCoeff, linTopCoeffList, evalPairList]
    have hiff : d = 0 ↔ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨h0, h1, h2⟩; funext r; fin_cases r <;> assumption
    by_cases hd : d = 0
    · rw [ite_eq_left hd, ite_eq_left (hiff.mp hd)]; simp
    · rw [ite_eq_right hd, ite_eq_right (mt hiff.mpr hd)]; simp
  | cons q qs ih =>
    simp only [linTopCoeff, linTopCoeffList, evalPairList_append]
    have hstep (r : Fin 3) :
        (if 1 ≤ d r then linECoeff c k i q r * linTopCoeff c k i qs (Function.update d r (d r - 1)) else 0) =
        evalPairList c (if d r = 0 then [] else match edge5HitPair k i q r with
          | none => []
          | some p => (linTopCoeffList k i qs (Function.update d r (d r - 1))).map (p :: ·)) := by
      by_cases hr : d r = 0
      · have hnot : ¬ 1 ≤ d r := by omega
        simp [hr, hnot, evalPairList]
      · have hle : 1 ≤ d r := Nat.one_le_iff_ne_zero.mpr hr
        simp only [hr, hle, ite_true, ite_false]
        rw [linECoeff_eq_opt c hki q r, ih]
        cases edge5HitPair k i q r with
        | none => simp [optPairVal, evalPairList]
        | some p => simp [optPairVal, evalPairList_map_cons]
    rw [hstep 0, hstep 1, hstep 2]

/-- Instant 0-heartbeat evaluator for `lin_eq_k4`. -/
theorem lin_eq_k4_opt {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hki : k ≠ i) (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = 4)
    (L : List (List Pair4)) (hL : linTopCoeffList k i [0, 1, 2, 3] d = L) :
    C (evalPairList c L) * gE G = 0 := by
  have h := lin_eq_k4 hMA hvan d hd
  rw [linTopCoeff_eq_evalPairList c hki, hL] at h
  exact h

/-- Instant 0-heartbeat evaluator for `lin_eq_k3`. -/
theorem lin_eq_k3_opt {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hki : k ≠ i) (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = 3)
    (L0 L1 L2 L3 : List (List Pair4))
    (h0 : linTopCoeffList k i [1, 2, 3] d = L0) (h1 : linTopCoeffList k i [0, 2, 3] d = L1)
    (h2 : linTopCoeffList k i [0, 1, 3] d = L2) (h3 : linTopCoeffList k i [0, 1, 2] d = L3) :
    C (evalPairList c L0) * gD G 0 + C (evalPairList c L1) * gD G 1 +
    C (evalPairList c L2) * gD G 2 + C (evalPairList c L3) * gD G 3 = 0 := by
  have h := lin_eq_k3 hMA hvan hE d hd
  rw [linTopCoeff_eq_evalPairList c hki, linTopCoeff_eq_evalPairList c hki,
    linTopCoeff_eq_evalPairList c hki, linTopCoeff_eq_evalPairList c hki,
    h0, h1, h2, h3] at h
  exact h

/-- Instant 0-heartbeat evaluator for `lin_eq_k2`. -/
theorem lin_eq_k2_opt {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hki : k ≠ i) (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (hD : ∀ q : Fin 4, gD G q = 0) (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = 2)
    (L01 L02 L03 L12 L13 L23 : List (List Pair4))
    (h01 : linTopCoeffList k i [0, 1] d = L01) (h02 : linTopCoeffList k i [0, 2] d = L02)
    (h03 : linTopCoeffList k i [0, 3] d = L03) (h12 : linTopCoeffList k i [1, 2] d = L12)
    (h13 : linTopCoeffList k i [1, 3] d = L13) (h23 : linTopCoeffList k i [2, 3] d = L23) :
    C (evalPairList c L01) * gC G 0 1 + C (evalPairList c L02) * gC G 0 2 +
    C (evalPairList c L03) * gC G 0 3 + C (evalPairList c L12) * gC G 1 2 +
    C (evalPairList c L13) * gC G 1 3 + C (evalPairList c L23) * gC G 2 3 = 0 := by
  have h := lin_eq_k2 hMA hvan hE hD d hd
  rw [linTopCoeff_eq_evalPairList c hki, linTopCoeff_eq_evalPairList c hki,
    linTopCoeff_eq_evalPairList c hki, linTopCoeff_eq_evalPairList c hki,
    linTopCoeff_eq_evalPairList c hki, linTopCoeff_eq_evalPairList c hki,
    h01, h02, h03, h12, h13, h23] at h
  exact h

/-- Explicit `zStarC` formula on any 2-term ray `c p₁ = λ, c p₂ = -λ` (all other `c p = 0`). -/
theorem zStarC_linP0_two {c : Pair4 → K} {p₁ p₂ : Pair4} (hp : p₁ ≠ p₂)
    (hother : ∀ p : Pair4, p ≠ p₁ → p ≠ p₂ → c p = 0) (h2 : c p₂ = -c p₁)
    (k i : Fin 5) (q : Fin 4) :
    zStarC (linP0 c) k i q =
      C (c p₁) * (X (edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p₁))) -
                  X (edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p₂)))) := by
  unfold zStarC linP0
  rw [map_sum, Finset.sum_eq_add p₁ p₂ hp (fun p _ ⟨hp1, hp2⟩ ↦ by simp [hother p hp1 hp2])
    (fun h ↦ False.elim (h (Finset.mem_univ _))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [map_mul, rename_C, rename_X, h2, map_neg]
  ring

/-- Helper: `eCoeff d (X (Sum.inl v) * P) = X v * eCoeff d P`. -/
theorem eCoeff_X_inl_mul (d : Fin 3 → ℕ) (v : Fin 4) (P : MvPolynomial Var7C K) :
    eCoeff d (X (Sum.inl v) * P) = X v * eCoeff d P := by
  have h : (X (Sum.inl v) : MvPolynomial Var7C K) = rename Sum.inl (X v) := by simp
  rw [h, eCoeff_rename_inl_mul]

/-- Helper: `X a - X b ≠ 0` in `MvPolynomial (Fin 4) K` whenever `a ≠ b`. -/
theorem X_sub_X_ne_zero {a b : Fin 4} (hab : a ≠ b) :
    (X a - X b : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h
  have hc := congrArg (fun P : MvPolynomial (Fin 4) K ↦ P.coeff (Finsupp.single a 1)) h
  simp [coeff_X, Finsupp.single_eq_single_iff, hab.symm] at hc

private lemma eCoeff_mul_X_sub_X_inr_inr (a b : Fin 3) (P : MvPolynomial Var7C K) (d : Fin 3 → ℕ) :
    eCoeff d ((X (Sum.inr a) - X (Sum.inr b)) * P) =
      (if 1 ≤ d a then eCoeff (Function.update d a (d a - 1)) P else 0) -
      (if 1 ≤ d b then eCoeff (Function.update d b (d b - 1)) P else 0) := by
  rw [sub_mul, eCoeff_sub, eCoeff_X_inr_mul, eCoeff_X_inr_mul]

private lemma eCoeff_mul_X_sub_X_inr_inl (a : Fin 3) (b : Fin 4) (P : MvPolynomial Var7C K) (d : Fin 3 → ℕ) :
    eCoeff d ((X (Sum.inr a) - X (Sum.inl b)) * P) =
      (if 1 ≤ d a then eCoeff (Function.update d a (d a - 1)) P else 0) - X b * eCoeff d P := by
  rw [sub_mul, eCoeff_sub, eCoeff_X_inr_mul, eCoeff_X_inl_mul]

private lemma eCoeff_mul_X_sub_X_inl_inr (a : Fin 4) (b : Fin 3) (P : MvPolynomial Var7C K) (d : Fin 3 → ℕ) :
    eCoeff d ((X (Sum.inl a) - X (Sum.inr b)) * P) =
      X a * eCoeff d P - (if 1 ≤ d b then eCoeff (Function.update d b (d b - 1)) P else 0) := by
  rw [sub_mul, eCoeff_sub, eCoeff_X_inl_mul, eCoeff_X_inr_mul]

private lemma eCoeff_mul_X_sub_X_inl_inl (a b : Fin 4) (P : MvPolynomial Var7C K) (d : Fin 3 → ℕ) :
    eCoeff d ((X (Sum.inl a) - X (Sum.inl b)) * P) = (X a - X b) * eCoeff d P := by
  rw [sub_mul, eCoeff_sub, eCoeff_X_inl_mul, eCoeff_X_inl_mul]; ring

private lemma eCoeff_lin_prod_eq_zero_of_lt {P₀ : MvPolynomial Pair4 K}
    (hdeg : ∀ (k i : Fin 5) (q : Fin 4), ∀ m ∈ (zStarC P₀ k i q).support,
      m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) ≤ 1)
    {k i : Fin 5} (S : Fin 4 → Bool) (Q : MvPolynomial (Fin 4) K)
    {d : Fin 3 → ℕ} (hlt : ((List.finRange 4).filter S).length < d 0 + d 1 + d 2) :
    eCoeff d (rename Sum.inl Q * ∏ q with S q = true, zStarC P₀ k i q) = 0 := by
  rw [eCoeff_rename_inl_mul]
  suffices h0 : eCoeff d (∏ q with S q = true, zStarC P₀ k i q) = 0 by rw [h0, mul_zero]
  ext ms; rw [coeff_eCoeff, AddMonoidAlgebra.coeff_zero]
  refine MvPolynomial.notMem_support_iff.mp fun hm ↦ ?_
  have hle : ∀ (T : Finset (Fin 4)) (m : Var7C →₀ ℕ),
      m ∈ (∏ q ∈ T, zStarC P₀ k i q).support → m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) ≤ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro m hm'; rw [Finset.prod_empty] at hm'
      have hm0 : m = 0 := by
        by_contra hne
        have hnz := MvPolynomial.mem_support_iff.mp hm'
        rw [coeff_one, ite_eq_right (Ne.symm hne)] at hnz
        exact hnz rfl
      subst hm0; simp
    | insert a T ha ih =>
      intro m hm'; rw [Finset.prod_insert ha] at hm'
      have hm_add := MvPolynomial.support_mul _ _ hm'
      rcases Finset.mem_add.mp hm_add with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have h1 := hdeg k i a m₁ hm₁
      have h2 := ih m₂ hm₂
      rw [Finset.card_insert_of_notMem ha]
      simp only [Finsupp.add_apply]; omega
  have hcard : ∀ S' : Fin 4 → Bool,
      (Finset.univ.filter fun q : Fin 4 ↦ S' q = true).card = ((List.finRange 4).filter S').length := by
    decide
  have hbound := hle (Finset.univ.filter fun q : Fin 4 ↦ S q = true) (mkFinsuppSum (fun q ↦ ms q) d) hm
  simp only [mkFinsuppSum_inr, hcard S] at hbound
  omega

/-- Every `zStarC (linP0 c) k i q` has `e`-degree `≤ 1`. -/
private lemma linP0_zStarC_eDeg_le_one (c : Pair4 → K) (k i : Fin 5) (q : Fin 4)
    (m : Var7C →₀ ℕ) (hm : m ∈ (zStarC (linP0 c) k i q).support) :
    m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) ≤ 1 := by
  have hmem := MvPolynomial.support_sum (s := (Finset.univ : Finset Pair4))
    (f := fun p ↦ C (c p) * X (edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p))))
  have hlin : zStarC (linP0 c) k i q =
      ∑ p : Pair4, C (c p) * X (edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p))) := by
    simp [zStarC, linP0]
  rw [hlin] at hm
  rcases Finset.mem_biUnion.mp (hmem hm) with ⟨p, _, hmp⟩
  have hX : m = Finsupp.single (edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p))) 1 := by
    have hsub : (C (c p) * X (edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p))) : MvPolynomial Var7C K).support ⊆
        {Finsupp.single (edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p))) 1} := by
      rw [C_mul_X_eq_monomial]; exact MvPolynomial.support_monomial_subset
    exact Finset.mem_singleton.mp (hsub hmp)
  subst hX
  cases h : edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p)) with
  | inl v => simp
  | inr r => fin_cases r <;> simp

/-- Helper: `eCoeff d (eval₂ C (starCMap (linP0 c) k i) G) = 0` keeping ONLY terms of `Z`-degree `≥ d 0 + d 1 + d 2`. -/
private theorem eCoeff_lin_ge_eq_zero {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K}
    (hMA : IsMA G) {k i : Fin 5} (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (d : Fin 3 → ℕ) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin 4 → Bool ↦ d 0 + d 1 + d 2 ≤ ((List.finRange 4).filter S).length),
      gCoeff G S * eCoeff d (∏ q with S q = true, zStarC (linP0 c) k i q) = 0 := by
  have h := congrArg (eCoeff d) hvan
  rw [eCoeff_zero, eval₂_starCMap_eq_sum_gCoeff hMA, eCoeff_sum] at h
  have hsum_eq :
      ∑ S ∈ Finset.univ.filter (fun S : Fin 4 → Bool ↦ d 0 + d 1 + d 2 ≤ ((List.finRange 4).filter S).length),
        eCoeff d (rename Sum.inl (gCoeff G S) * ∏ q with S q = true, zStarC (linP0 c) k i q) =
      ∑ S : Fin 4 → Bool,
        eCoeff d (rename Sum.inl (gCoeff G S) * ∏ q with S q = true, zStarC (linP0 c) k i q) := by
    refine Finset.sum_subset (fun S _ ↦ Finset.mem_univ S) fun S _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact eCoeff_lin_prod_eq_zero_of_lt (linP0_zStarC_eDeg_le_one c) S (gCoeff G S) hnot
  rw [← h, ← hsum_eq]
  refine Finset.sum_congr rfl fun S _ ↦ (eCoeff_rename_inl_mul d (gCoeff G S) _).symm

/-- Explicit 5-term (`Z`-deg ≥ 3) `eCoeff` identity for `linP0 c` at `sum d = 3`. -/
private theorem lin_ge3_eq_zero {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K}
    (hMA : IsMA G) {k i : Fin 5} (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = 3) :
    let Z : Fin 4 → MvPolynomial Var7C K := zStarC (linP0 c) k i
    gE G * eCoeff d (Z 0 * Z 1 * Z 2 * Z 3) +
    gD G 0 * eCoeff d (Z 1 * Z 2 * Z 3) +
    gD G 1 * eCoeff d (Z 0 * Z 2 * Z 3) +
    gD G 2 * eCoeff d (Z 0 * Z 1 * Z 3) +
    gD G 3 * eCoeff d (Z 0 * Z 1 * Z 2) = 0 := by
  intro Z
  have h := eCoeff_lin_ge_eq_zero hMA hvan d
  rw [hd] at h
  have hset : Finset.univ.filter (fun S : Fin 4 → Bool ↦ 3 ≤ ((List.finRange 4).filter S).length) =
      {maskAll, maskDrop 0, maskDrop 1, maskDrop 2, maskDrop 3} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have hp_all : (Finset.univ.filter fun q : Fin 4 ↦ maskAll q = true) = {0, 1, 2, 3} := by decide
  have hp_d0 : (Finset.univ.filter fun q : Fin 4 ↦ maskDrop 0 q = true) = {1, 2, 3} := by decide
  have hp_d1 : (Finset.univ.filter fun q : Fin 4 ↦ maskDrop 1 q = true) = {0, 2, 3} := by decide
  have hp_d2 : (Finset.univ.filter fun q : Fin 4 ↦ maskDrop 2 q = true) = {0, 1, 3} := by decide
  have hp_d3 : (Finset.univ.filter fun q : Fin 4 ↦ maskDrop 3 q = true) = {0, 1, 2} := by decide
  have hpr4 : ∏ q ∈ ({0, 1, 2, 3} : Finset (Fin 4)), Z q = Z 0 * Z 1 * Z 2 * Z 3 := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]; ring
  have hpr3 (a b c : Fin 4) (h1 : a ∉ ({b, c} : Finset (Fin 4))) (h2 : b ∉ ({c} : Finset (Fin 4))) :
      ∏ q ∈ ({a, b, c} : Finset (Fin 4)), Z q = Z a * Z b * Z c := by
    rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]; ring
  dsimp only [gE, gD, Z] at h ⊢
  rw [hp_all, hp_d0, hp_d1, hp_d2, hp_d3, hpr4,
    hpr3 1 2 3 (by decide) (by decide), hpr3 0 2 3 (by decide) (by decide),
    hpr3 0 1 3 (by decide) (by decide), hpr3 0 1 2 (by decide) (by decide)] at h
  linear_combination h

/-- Explicit `Z`-deg ≥ 2 `eCoeff` identity for `linP0 c` at `sum d = 2` (when `gE = 0`). -/
private theorem lin_ge2_eq_zero {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K}
    (hMA : IsMA G) {k i : Fin 5} (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = 2) :
    let Z : Fin 4 → MvPolynomial Var7C K := zStarC (linP0 c) k i
    gD G 0 * eCoeff d (Z 1 * Z 2 * Z 3) +
    gD G 1 * eCoeff d (Z 0 * Z 2 * Z 3) +
    gD G 2 * eCoeff d (Z 0 * Z 1 * Z 3) +
    gD G 3 * eCoeff d (Z 0 * Z 1 * Z 2) +
    gC G 0 1 * eCoeff d (Z 0 * Z 1) +
    gC G 0 2 * eCoeff d (Z 0 * Z 2) +
    gC G 0 3 * eCoeff d (Z 0 * Z 3) +
    gC G 1 2 * eCoeff d (Z 1 * Z 2) +
    gC G 1 3 * eCoeff d (Z 1 * Z 3) +
    gC G 2 3 * eCoeff d (Z 2 * Z 3) = 0 := by
  intro Z
  have h := eCoeff_lin_ge_eq_zero hMA hvan d
  rw [hd] at h
  have hset : Finset.univ.filter (fun S : Fin 4 → Bool ↦ 2 ≤ ((List.finRange 4).filter S).length) =
      {maskAll, maskDrop 0, maskDrop 1, maskDrop 2, maskDrop 3,
       maskPair 0 1, maskPair 0 2, maskPair 0 3, maskPair 1 2, maskPair 1 3, maskPair 2 3} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have hp_d0 : (Finset.univ.filter fun q : Fin 4 ↦ maskDrop 0 q = true) = {1, 2, 3} := by decide
  have hp_d1 : (Finset.univ.filter fun q : Fin 4 ↦ maskDrop 1 q = true) = {0, 2, 3} := by decide
  have hp_d2 : (Finset.univ.filter fun q : Fin 4 ↦ maskDrop 2 q = true) = {0, 1, 3} := by decide
  have hp_d3 : (Finset.univ.filter fun q : Fin 4 ↦ maskDrop 3 q = true) = {0, 1, 2} := by decide
  have hp_01 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 0 1 q = true) = {0, 1} := by decide
  have hp_02 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 0 2 q = true) = {0, 2} := by decide
  have hp_03 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 0 3 q = true) = {0, 3} := by decide
  have hp_12 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 1 2 q = true) = {1, 2} := by decide
  have hp_13 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 1 3 q = true) = {1, 3} := by decide
  have hp_23 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 2 3 q = true) = {2, 3} := by decide
  change gE G * _ + _ = 0 at h
  rw [hE, zero_mul, zero_add, hp_d0, hp_d1, hp_d2, hp_d3, hp_01, hp_02, hp_03, hp_12, hp_13, hp_23] at h
  have hpr3 (a b c : Fin 4) (h1 : a ∉ ({b, c} : Finset (Fin 4))) (h2 : b ∉ ({c} : Finset (Fin 4))) :
      ∏ q ∈ ({a, b, c} : Finset (Fin 4)), Z q = Z a * Z b * Z c := by
    rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]; ring
  have hpr2 (a b : Fin 4) (h1 : a ∉ ({b} : Finset (Fin 4))) :
      ∏ q ∈ ({a, b} : Finset (Fin 4)), Z q = Z a * Z b := by
    rw [Finset.prod_insert h1, Finset.prod_singleton]
  dsimp only [gD, gC, Z] at h ⊢
  rw [hpr3 1 2 3 (by decide) (by decide), hpr3 0 2 3 (by decide) (by decide),
    hpr3 0 1 3 (by decide) (by decide), hpr3 0 1 2 (by decide) (by decide),
    hpr2 0 1 (by decide), hpr2 0 2 (by decide), hpr2 0 3 (by decide),
    hpr2 1 2 (by decide), hpr2 1 3 (by decide), hpr2 2 3 (by decide)] at h
  linear_combination h

/-- Explicit `Z`-deg ≥ 1 `eCoeff` identity for `linP0 c` at `sum d = 1` (when `gE = 0` and `gD = 0`). -/
private theorem lin_ge1_eq_zero {c : Pair4 → K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K}
    (hMA : IsMA G) {k i : Fin 5} (hvan : eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (hD : ∀ q : Fin 4, gD G q = 0) (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = 1) :
    let Z : Fin 4 → MvPolynomial Var7C K := zStarC (linP0 c) k i
    gC G 0 1 * eCoeff d (Z 0 * Z 1) +
    gC G 0 2 * eCoeff d (Z 0 * Z 2) +
    gC G 0 3 * eCoeff d (Z 0 * Z 3) +
    gC G 1 2 * eCoeff d (Z 1 * Z 2) +
    gC G 1 3 * eCoeff d (Z 1 * Z 3) +
    gC G 2 3 * eCoeff d (Z 2 * Z 3) +
    gB G 0 * eCoeff d (Z 0) +
    gB G 1 * eCoeff d (Z 1) +
    gB G 2 * eCoeff d (Z 2) +
    gB G 3 * eCoeff d (Z 3) = 0 := by
  intro Z
  have h := eCoeff_lin_ge_eq_zero hMA hvan d
  rw [hd] at h
  have hset : Finset.univ.filter (fun S : Fin 4 → Bool ↦ 1 ≤ ((List.finRange 4).filter S).length) =
      {maskAll, maskDrop 0, maskDrop 1, maskDrop 2, maskDrop 3,
       maskPair 0 1, maskPair 0 2, maskPair 0 3, maskPair 1 2, maskPair 1 3, maskPair 2 3,
       maskSing 0, maskSing 1, maskSing 2, maskSing 3} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  change gE G * _ + (gD G 0 * _ + (gD G 1 * _ + (gD G 2 * _ + (gD G 3 * _ + _)))) = 0 at h
  rw [hE, hD 0, hD 1, hD 2, hD 3] at h
  simp only [zero_mul, zero_add] at h
  have hp_01 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 0 1 q = true) = {0, 1} := by decide
  have hp_02 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 0 2 q = true) = {0, 2} := by decide
  have hp_03 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 0 3 q = true) = {0, 3} := by decide
  have hp_12 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 1 2 q = true) = {1, 2} := by decide
  have hp_13 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 1 3 q = true) = {1, 3} := by decide
  have hp_23 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 2 3 q = true) = {2, 3} := by decide
  have hp_s0 : (Finset.univ.filter fun q : Fin 4 ↦ maskSing 0 q = true) = {0} := by decide
  have hp_s1 : (Finset.univ.filter fun q : Fin 4 ↦ maskSing 1 q = true) = {1} := by decide
  have hp_s2 : (Finset.univ.filter fun q : Fin 4 ↦ maskSing 2 q = true) = {2} := by decide
  have hp_s3 : (Finset.univ.filter fun q : Fin 4 ↦ maskSing 3 q = true) = {3} := by decide
  have hpr2 (a b : Fin 4) (h1 : a ∉ ({b} : Finset (Fin 4))) :
      ∏ q ∈ ({a, b} : Finset (Fin 4)), Z q = Z a * Z b := by
    rw [Finset.prod_insert h1, Finset.prod_singleton]
  dsimp only [gC, gB, Z] at h ⊢
  rw [hp_01, hp_02, hp_03, hp_12, hp_13, hp_23, hp_s0, hp_s1, hp_s2, hp_s3,
    hpr2 0 1 (by decide), hpr2 0 2 (by decide), hpr2 0 3 (by decide),
    hpr2 1 2 (by decide), hpr2 1 3 (by decide), hpr2 2 3 (by decide),
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton] at h
  linear_combination h

/-- Helper: `eCoeff d (C a * P * (C a * Q)) = C (a * a) * eCoeff d (P * Q)` etc. -/
private lemma eCoeff_C_mul_2 (a : K) (P Q : MvPolynomial Var7C K) (d : Fin 3 → ℕ) :
    eCoeff d ((C a * P) * (C a * Q)) = C (a * a) * eCoeff d (P * Q) := by
  have h : (C a * P) * (C a * Q) = C (a * a) * (P * Q) := by rw [map_mul]; ring
  rw [h, eCoeff_C_mul]

private lemma eCoeff_C_mul_3 (a : K) (P Q R : MvPolynomial Var7C K) (d : Fin 3 → ℕ) :
    eCoeff d ((C a * P) * (C a * Q) * (C a * R)) = C (a * a * a) * eCoeff d (P * Q * R) := by
  have h : (C a * P) * (C a * Q) * (C a * R) = C (a * a * a) * (P * Q * R) := by
    simp only [map_mul]; ring
  rw [h, eCoeff_C_mul]

private lemma eCoeff_C_mul_4 (a : K) (P Q R S : MvPolynomial Var7C K) (d : Fin 3 → ℕ) :
    eCoeff d ((C a * P) * (C a * Q) * (C a * R) * (C a * S)) =
      C (a * a * a * a) * eCoeff d (P * Q * R * S) := by
  have h : (C a * P) * (C a * Q) * (C a * R) * (C a * S) = C (a * a * a * a) * (P * Q * R * S) := by
    simp only [map_mul]; ring
  rw [h, eCoeff_C_mul]

/-- Fast helper: compute `eCoeff d (X v)` for `v : Var7C`. -/
private lemma eCoeff_X_inl (v : Fin 4) (d : Fin 3 → ℕ) :
    eCoeff d (X (Sum.inl v) : MvPolynomial Var7C K) =
      if d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 then X v else 0 := by
  have h : (X (Sum.inl v) : MvPolynomial Var7C K) = rename Sum.inl (X v) := by simp
  rw [h, eCoeff_rename_inl]
  have hiff : d = 0 ↔ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩; funext r; fin_cases r <;> assumption
  by_cases hd : d = 0
  · rw [ite_eq_left hd, ite_eq_left (hiff.mp hd)]
  · rw [ite_eq_right hd, ite_eq_right (mt hiff.mpr hd)]

private lemma eCoeff_X_inr (r : Fin 3) (d : Fin 3 → ℕ) :
    eCoeff d (X (Sum.inr r) : MvPolynomial Var7C K) =
      if d r = 1 ∧ d 0 + d 1 + d 2 = 1 then 1 else 0 := by
  have h := eCoeff_X_inr_mul d r (1 : MvPolynomial Var7C K)
  rw [mul_one] at h; rw [h]
  have h1 (d' : Fin 3 → ℕ) : eCoeff d' (1 : MvPolynomial Var7C K) =
      if d' = 0 then 1 else 0 := by
    have := eCoeff_rename_inl d' (1 : MvPolynomial (Fin 4) K)
    simpa using this
  rw [h1]
  have hiff : (1 ≤ d r ∧ Function.update d r (d r - 1) = 0) ↔
      (d r = 1 ∧ d 0 + d 1 + d 2 = 1) := by
    constructor
    · intro ⟨hle, hup⟩
      have h0 := congrArg (fun f : Fin 3 → ℕ ↦ f 0) hup
      have h1' := congrArg (fun f : Fin 3 → ℕ ↦ f 1) hup
      have h2 := congrArg (fun f : Fin 3 → ℕ ↦ f 2) hup
      fin_cases r <;> simp [Function.update] at h0 h1' h2 hle ⊢ <;> omega
    · intro ⟨hr1, hsum⟩
      refine ⟨by omega, funext fun s ↦ ?_⟩
      fin_cases r <;> fin_cases s <;> simp [Function.update] at hr1 hsum ⊢ <;> omega
  by_cases hle : 1 ≤ d r
  · rw [ite_eq_left hle]
    by_cases hup : Function.update d r (d r - 1) = 0
    · rw [ite_eq_left hup, ite_eq_left (hiff.mp ⟨hle, hup⟩)]
    · rw [ite_eq_right hup, ite_eq_right (fun hc ↦ hup (hiff.mpr hc).2)]
  · rw [ite_eq_right hle, ite_eq_right (fun hc ↦ hle (hiff.mpr hc).1)]

/-- Cleanly kill `R = 0` from `2 * (X a - X b) * R = 0` (when `a ≠ b`, `[CharZero K]`). -/
private lemma eq_zero_of_two_mul_X_sub_X_mul_eq_zero [CharZero K] {a b : Fin 4} (hab : a ≠ b)
    {R : MvPolynomial (Fin 4) K} (h : C (2 : K) * (X a - X b) * R = 0) : R = 0 := by
  have h1 : (X a - X b : MvPolynomial (Fin 4) K) * R = 0 :=
    eq_zero_of_C_mul_eq_zero_sc (by norm_num : (2 : K) ≠ 0) (by linear_combination h)
  exact (mul_eq_zero.mp h1).resolve_left (X_sub_X_ne_zero hab)

/-- Cleanly kill `R = 0` from `(X a - X b) * R = 0` (`a ≠ b`). -/
private lemma eq_zero_of_X_sub_X_mul_eq_zero {a b : Fin 4} (hab : a ≠ b)
    {R : MvPolynomial (Fin 4) K} (h : (X a - X b) * R = 0) : R = 0 :=
  (mul_eq_zero.mp h).resolve_left (X_sub_X_ne_zero hab)

/-- Step 2.1 (`k = 4`): for ANY nonzero linear `P₀ = linP0 c` with `∑ c = 0`, `gE G = 0`! -/
theorem lin_kill_k4 [CharZero K] {c : Pair4 → K}
    (hsum : c p01 + c p02 + c p03 + c p12 + c p13 + c p23 = 0)
    (hne : ∃ p : Pair4, c p ≠ 0)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap (linP0 c) k i) G = 0) :
    gE G = 0 := by
  have hp6_all : ∀ p : Pair4, p = p01 ∨ p = p02 ∨ p = p03 ∨ p = p12 ∨ p = p13 ∨ p = p23 := by decide
  by_cases hc01 : c p01 ≠ 0
  · have h := lin_eq_k4_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) ![2, 1, 1] rfl
      [[p01, p01, p01, p01]] (by decide)
    exact eq_zero_of_C_mul_eq_zero_sc (by simp [evalPairList, hc01]) h
  push Not at hc01
  by_cases hc03 : c p03 ≠ 0
  · have h := lin_eq_k4_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) ![2, 1, 1] rfl
      [[p03, p03, p03, p03]] (by decide)
    exact eq_zero_of_C_mul_eq_zero_sc (by simp [evalPairList, hc03]) h
  push Not at hc03
  by_cases hc23 : c p23 ≠ 0
  · have h := lin_eq_k4_opt hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) ![1, 1, 2] rfl
      [[p23, p23, p23, p23]] (by decide)
    exact eq_zero_of_C_mul_eq_zero_sc (by simp [evalPairList, hc23]) h
  push Not at hc23
  -- Now `c01 = c03 = c23 = 0`, so `c02 + c12 + c13 = 0`!
  by_cases hmid : c p02 ≠ 0 ∧ c p12 ≠ 0 ∧ c p13 ≠ 0
  · have h := lin_eq_k4_opt hMA (by decide : (1 : Fin 5) ≠ 3) (hvan 1 3 (by decide)) ![2, 1, 1] rfl
      [[p02, p02, p12, p13]] (by decide)
    exact eq_zero_of_C_mul_eq_zero_sc (by simp [evalPairList, hmid.1, hmid.2.1, hmid.2.2]) h
  -- Only the 3 two-term rays survive: `y02-y12` (`c13=0`), `y02-y13` (`c12=0`), `y12-y13` (`c02=0`)!
  have h3rays : (c p13 = 0 ∧ c p02 ≠ 0 ∧ c p12 = -c p02) ∨
      (c p12 = 0 ∧ c p02 ≠ 0 ∧ c p13 = -c p02) ∨
      (c p02 = 0 ∧ c p12 ≠ 0 ∧ c p13 = -c p12) := by
    by_cases h13 : c p13 = 0
    · left; refine ⟨h13, ?_, by linear_combination hsum - hc01 - hc03 - hc23 - h13⟩
      intro h02; have h12 : c p12 = 0 := by linear_combination hsum - hc01 - h02 - hc03 - h13 - hc23
      obtain ⟨p, hp⟩ := hne
      rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hp (by assumption)
    · by_cases h12 : c p12 = 0
      · right; left; refine ⟨h12, ?_, by linear_combination hsum - hc01 - hc03 - hc23 - h12⟩
        intro h02; exact h13 (by linear_combination hsum - hc01 - h02 - hc03 - h12 - hc23)
      · right; right
        have h02 : c p02 = 0 := by by_contra hc02; exact hmid ⟨hc02, h12, h13⟩
        exact ⟨h02, h12, by linear_combination hsum - hc01 - h02 - hc03 - hc23⟩
  rcases h3rays with ⟨hc13, hc02, hc12⟩ | ⟨hc12, hc02, hc13⟩ | ⟨hc02, hc12, hc13⟩
  · -- Ray `y02 - y12`: `(1,2)` and `(2,0)` at `d = ![0, 2, 1]`!
    have hother : ∀ p : Pair4, p ≠ p02 → p ≠ p12 → c p = 0 := fun p h1 h2 ↦ by
      rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | exact absurd rfl h1 | exact absurd rfl h2
    have h12_eq := lin_ge3_eq_zero hMA (hvan 1 2 (by decide)) ![0, 2, 1] rfl
    have h20_eq := lin_ge3_eq_zero hMA (hvan 2 0 (by decide)) ![0, 2, 1] rfl
    have hz12 (q : Fin 4) := zStarC_linP0_two (by decide : p02 ≠ p12) hother hc12 1 2 q
    have hz20 (q : Fin 4) := zStarC_linP0_two (by decide : p02 ≠ p12) hother hc12 2 0 q
    -- Evaluate `edge5ToVar7` literals on `(1,2)` and `(2,0)`!
    have e12_0 : zStarC (linP0 c) 1 2 0 = C (c p02) * (X (Sum.inl 3) - X (Sum.inl 1)) := hz12 0
    have e12_1 : zStarC (linP0 c) 1 2 1 = C (c p02) * (X (Sum.inl 3) - X (Sum.inr 1)) := hz12 1
    have e12_2 : zStarC (linP0 c) 1 2 2 = C (c p02) * (X (Sum.inl 1) - X (Sum.inr 1)) := hz12 2
    have e12_3 : zStarC (linP0 c) 1 2 3 = C (c p02) * (X (Sum.inl 1) - X (Sum.inr 2)) := hz12 3
    have e20_0 : zStarC (linP0 c) 2 0 0 = C (c p02) * (X (Sum.inl 1) - X (Sum.inl 3)) := hz20 0
    have e20_1 : zStarC (linP0 c) 2 0 1 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 3)) := hz20 1
    have e20_2 : zStarC (linP0 c) 2 0 2 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 3)) := hz20 2
    have e20_3 : zStarC (linP0 c) 2 0 3 = C (c p02) * (X (Sum.inr 2) - X (Sum.inl 2)) := hz20 3
    dsimp only at h12_eq h20_eq
    rw [e12_0, e12_1, e12_2, e12_3] at h12_eq
    rw [e20_0, e20_1, e20_2, e20_3] at h20_eq
    simp only [eCoeff_C_mul_4, eCoeff_C_mul_3] at h12_eq h20_eq
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inl_inr,
      eCoeff_mul_X_sub_X_inr_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h12_eq h20_eq
    norm_num [Function.update] at h12_eq h20_eq
    have hsum_eq : C (2 : K) * (X 1 - X 3) * (C (c p02 * c p02 * c p02 * c p02) * gE G) = 0 := by
      simp only [map_mul, map_ofNat]; linear_combination h12_eq + h20_eq
    have hE4 := eq_zero_of_two_mul_X_sub_X_mul_eq_zero (by decide : (1 : Fin 4) ≠ 3) hsum_eq
    exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero (mul_ne_zero (mul_ne_zero hc02 hc02) hc02) hc02) hE4
  · -- Ray `y02 - y13`: `(1,4)` and `(2,0)` at `d = ![0, 2, 1]`!
    have hother : ∀ p : Pair4, p ≠ p02 → p ≠ p13 → c p = 0 := fun p h1 h2 ↦ by
      rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | exact absurd rfl h1 | exact absurd rfl h2
    have h14_eq := lin_ge3_eq_zero hMA (hvan 1 4 (by decide)) ![0, 2, 1] rfl
    have h20_eq := lin_ge3_eq_zero hMA (hvan 2 0 (by decide)) ![0, 2, 1] rfl
    have hz14 (q : Fin 4) := zStarC_linP0_two (by decide : p02 ≠ p13) hother hc13 1 4 q
    have hz20 (q : Fin 4) := zStarC_linP0_two (by decide : p02 ≠ p13) hother hc13 2 0 q
    have e14_0 : zStarC (linP0 c) 1 4 0 = C (c p02) * (X (Sum.inl 2) - X (Sum.inl 1)) := hz14 0
    have e14_1 : zStarC (linP0 c) 1 4 1 = C (c p02) * (X (Sum.inl 2) - X (Sum.inr 1)) := hz14 1
    have e14_2 : zStarC (linP0 c) 1 4 2 = C (c p02) * (X (Sum.inl 1) - X (Sum.inr 1)) := hz14 2
    have e14_3 : zStarC (linP0 c) 1 4 3 = C (c p02) * (X (Sum.inl 1) - X (Sum.inr 2)) := hz14 3
    have e20_0 : zStarC (linP0 c) 2 0 0 = C (c p02) * (X (Sum.inl 1) - X (Sum.inl 2)) := hz20 0
    have e20_1 : zStarC (linP0 c) 2 0 1 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 2)) := hz20 1
    have e20_2 : zStarC (linP0 c) 2 0 2 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 1)) := hz20 2
    have e20_3 : zStarC (linP0 c) 2 0 3 = C (c p02) * (X (Sum.inr 2) - X (Sum.inl 1)) := hz20 3
    dsimp only at h14_eq h20_eq
    rw [e14_0, e14_1, e14_2, e14_3] at h14_eq
    rw [e20_0, e20_1, e20_2, e20_3] at h20_eq
    simp only [eCoeff_C_mul_4, eCoeff_C_mul_3] at h14_eq h20_eq
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inl_inr,
      eCoeff_mul_X_sub_X_inr_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h14_eq h20_eq
    norm_num [Function.update] at h14_eq h20_eq
    have hsum_eq : C (2 : K) * (X 1 - X 2) * (C (c p02 * c p02 * c p02 * c p02) * gE G) = 0 := by
      simp only [map_mul, map_ofNat]; linear_combination h14_eq + h20_eq
    have hE4 := eq_zero_of_two_mul_X_sub_X_mul_eq_zero (by decide : (1 : Fin 4) ≠ 2) hsum_eq
    exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero (mul_ne_zero (mul_ne_zero hc02 hc02) hc02) hc02) hE4
  · -- Ray `y12 - y13`: `(2,3)` and `(3,2)` at `d = ![1, 2, 0]`!
    have hother : ∀ p : Pair4, p ≠ p12 → p ≠ p13 → c p = 0 := fun p h1 h2 ↦ by
      rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | exact absurd rfl h1 | exact absurd rfl h2
    have h23_eq := lin_ge3_eq_zero hMA (hvan 2 3 (by decide)) ![1, 2, 0] rfl
    have h32_eq := lin_ge3_eq_zero hMA (hvan 3 2 (by decide)) ![1, 2, 0] rfl
    have hz23 (q : Fin 4) := zStarC_linP0_two (by decide : p12 ≠ p13) hother hc13 2 3 q
    have hz32 (q : Fin 4) := zStarC_linP0_two (by decide : p12 ≠ p13) hother hc13 3 2 q
    have e23_0 : zStarC (linP0 c) 2 3 0 = C (c p12) * (X (Sum.inr 0) - X (Sum.inl 1)) := hz23 0
    have e23_1 : zStarC (linP0 c) 2 3 1 = C (c p12) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz23 1
    have e23_2 : zStarC (linP0 c) 2 3 2 = C (c p12) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz23 2
    have e23_3 : zStarC (linP0 c) 2 3 3 = C (c p12) * (X (Sum.inl 0) - X (Sum.inl 2)) := hz23 3
    have e32_0 : zStarC (linP0 c) 3 2 0 = C (c p12) * (X (Sum.inr 0) - X (Sum.inl 2)) := hz32 0
    have e32_1 : zStarC (linP0 c) 3 2 1 = C (c p12) * (X (Sum.inr 1) - X (Sum.inl 2)) := hz32 1
    have e32_2 : zStarC (linP0 c) 3 2 2 = C (c p12) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz32 2
    have e32_3 : zStarC (linP0 c) 3 2 3 = C (c p12) * (X (Sum.inl 2) - X (Sum.inl 0)) := hz32 3
    dsimp only at h23_eq h32_eq
    rw [e23_0, e23_1, e23_2, e23_3] at h23_eq
    rw [e32_0, e32_1, e32_2, e32_3] at h32_eq
    simp only [eCoeff_C_mul_4, eCoeff_C_mul_3] at h23_eq h32_eq
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inl_inr,
      eCoeff_mul_X_sub_X_inr_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h23_eq h32_eq
    norm_num [Function.update] at h23_eq h32_eq
    have hdiff_eq : C (2 : K) * (X 0 - X 2) * (C (c p12 * c p12 * c p12 * c p12) * gE G) = 0 := by
      simp only [map_mul, map_ofNat]; linear_combination h23_eq - h32_eq
    have hE4 := eq_zero_of_two_mul_X_sub_X_mul_eq_zero (by decide : (0 : Fin 4) ≠ 2) hdiff_eq
    exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero (mul_ne_zero (mul_ne_zero hc12 hc12) hc12) hc12) hE4

/-- Ray-specific full kill for `y02 - y12`: `G = 0`! -/
private theorem lin_kill_y02_y12 [CharZero K] {c : Pair4 → K}
    (hc01 : c p01 = 0) (hc03 : c p03 = 0) (hc13 : c p13 = 0) (hc23 : c p23 = 0)
    (hc02 : c p02 ≠ 0) (hc12 : c p12 = -c p02)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (hD0 : gD G 0 = 0) (hD1 : gD G 1 = 0) (hD3 : gD G 3 = 0) :
    G = 0 := by
  have hp6_all : ∀ p : Pair4, p = p01 ∨ p = p02 ∨ p = p03 ∨ p = p12 ∨ p = p13 ∨ p = p23 := by decide
  have hsum : c p01 + c p02 + c p03 + c p12 + c p13 + c p23 = 0 := by
    rw [hc01, hc03, hc13, hc23, hc12]; ring
  have hother : ∀ p : Pair4, p ≠ p02 → p ≠ p12 → c p = 0 := fun p h1 h2 ↦ by
    rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | exact absurd rfl h1 | exact absurd rfl h2
  have hz (k i : Fin 5) (q : Fin 4) := zStarC_linP0_two (by decide : p02 ≠ p12) hother hc12 k i q
  -- 1. `gC 0 2 = 0` from `(0, 2)` at `d = ![0, 2, 0]`, `gC 1 2 = 0` from `(1, 2)` at `d = ![0, 2, 0]`!
  have hC02 : gC G 0 2 = 0 := by
    have h := lin_ge2_eq_zero hMA (hvan 0 2 (by decide)) hE ![0, 2, 0] rfl
    dsimp only at h; rw [hD0, hD1, hD3] at h; simp only [zero_mul, zero_add] at h
    have e0 : zStarC (linP0 c) 0 2 0 = C (c p02) * (X (Sum.inl 3) - X (Sum.inr 1)) := hz 0 2 0
    have e1 : zStarC (linP0 c) 0 2 1 = C (c p02) * (X (Sum.inl 3) - X (Sum.inl 0)) := hz 0 2 1
    have e2 : zStarC (linP0 c) 0 2 2 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz 0 2 2
    have e3 : zStarC (linP0 c) 0 2 3 = C (c p02) * (X (Sum.inr 2) - X (Sum.inl 0)) := hz 0 2 3
    rw [e0, e1, e2, e3] at h
    simp only [eCoeff_C_mul_3, eCoeff_C_mul_2] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inl_inr,
      eCoeff_mul_X_sub_X_inr_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    exact h.resolve_right hc02
  have hC12 : gC G 1 2 = 0 := by
    have h := lin_ge2_eq_zero hMA (hvan 1 2 (by decide)) hE ![0, 2, 0] rfl
    dsimp only at h; rw [hD0, hD1, hD3] at h; simp only [zero_mul, zero_add] at h
    have e0 : zStarC (linP0 c) 1 2 0 = C (c p02) * (X (Sum.inl 3) - X (Sum.inl 1)) := hz 1 2 0
    have e1 : zStarC (linP0 c) 1 2 1 = C (c p02) * (X (Sum.inl 3) - X (Sum.inr 1)) := hz 1 2 1
    have e2 : zStarC (linP0 c) 1 2 2 = C (c p02) * (X (Sum.inl 1) - X (Sum.inr 1)) := hz 1 2 2
    have e3 : zStarC (linP0 c) 1 2 3 = C (c p02) * (X (Sum.inl 1) - X (Sum.inr 2)) := hz 1 2 3
    rw [e0, e1, e2, e3] at h
    simp only [eCoeff_C_mul_3, eCoeff_C_mul_2] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inl_inr,
      eCoeff_mul_X_sub_X_inr_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    exact h.resolve_right hc02
  -- 2. `gC 0 1 = 0` from `(3, 0)` at `d = ![1, 1, 0]` (`Z_3 = 0`!)
  have hC01 : gC G 0 1 = 0 := by
    have h := lin_ge2_eq_zero hMA (hvan 3 0 (by decide)) hE ![1, 1, 0] rfl
    dsimp only at h; rw [hD0, hD1, hD3, hC02, hC12] at h; simp only [zero_mul, zero_add, add_zero] at h
    have e0 : zStarC (linP0 c) 3 0 0 = C (c p02) * (X (Sum.inr 0) - X (Sum.inl 3)) := hz 3 0 0
    have e1 : zStarC (linP0 c) 3 0 1 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 3)) := hz 3 0 1
    have e2 : zStarC (linP0 c) 3 0 2 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 3)) := hz 3 0 2
    have e3 : zStarC (linP0 c) 3 0 3 = 0 := by
      have := hz 3 0 3; change zStarC (linP0 c) 3 0 3 = C (c p02) * (X (Sum.inl 2) - X (Sum.inl 2)) at this
      rw [sub_self, mul_zero] at this; exact this
    rw [e0, e1, e2, e3] at h
    simp only [mul_zero, eCoeff_zero, eCoeff_C_mul_2, zero_add, add_zero] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inr_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    exact h.resolve_right hc02
  -- 3. `gD 2 = 0` from `(0, 3)` at `d = ![2, 0, 0]`!
  have hD2 : gD G 2 = 0 := by
    have h := lin_ge2_eq_zero hMA (hvan 0 3 (by decide)) hE ![2, 0, 0] rfl
    dsimp only at h; rw [hD0, hD1, hD3, hC01, hC02, hC12] at h
    simp only [zero_mul, zero_add, add_zero] at h
    have e0 : zStarC (linP0 c) 0 3 0 = C (c p02) * (X (Sum.inr 0) - X (Sum.inr 1)) := hz 0 3 0
    have e1 : zStarC (linP0 c) 0 3 1 = C (c p02) * (X (Sum.inr 0) - X (Sum.inl 0)) := hz 0 3 1
    have e2 : zStarC (linP0 c) 0 3 2 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz 0 3 2
    have e3 : zStarC (linP0 c) 0 3 3 = C (c p02) * (X (Sum.inl 1) - X (Sum.inl 0)) := hz 0 3 3
    rw [e0, e1, e2, e3] at h
    simp only [eCoeff_C_mul_3, eCoeff_C_mul_2] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inr_inr, eCoeff_mul_X_sub_X_inr_inl,
      eCoeff_mul_X_sub_X_inl_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    rcases h with h0 | hc | hX
    · exact h0
    · exact absurd hc hc02
    · exact absurd hX (X_sub_X_ne_zero (by decide : (1 : Fin 4) ≠ 0))
  have hD_all : ∀ q : Fin 4, gD G q = 0 := fun q ↦ by fin_cases q <;> assumption
  -- 4. `gC 0 3 = gC 2 3` from `(0, 2)` `[0, 1, 1]`, and `gC 1 3 = -gC 2 3` from `(1, 2)` `[0, 1, 1]`!
  have hC03 : gC G 0 3 = gC G 2 3 := by
    have h := lin_ge2_eq_zero hMA (hvan 0 2 (by decide)) hE ![0, 1, 1] rfl
    dsimp only at h; rw [hD0, hD1, hD2, hD3, hC01, hC02, hC12] at h
    simp only [zero_mul, zero_add, add_zero] at h
    have e0 : zStarC (linP0 c) 0 2 0 = C (c p02) * (X (Sum.inl 3) - X (Sum.inr 1)) := hz 0 2 0
    have e1 : zStarC (linP0 c) 0 2 1 = C (c p02) * (X (Sum.inl 3) - X (Sum.inl 0)) := hz 0 2 1
    have e2 : zStarC (linP0 c) 0 2 2 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz 0 2 2
    have e3 : zStarC (linP0 c) 0 2 3 = C (c p02) * (X (Sum.inr 2) - X (Sum.inl 0)) := hz 0 2 3
    rw [e0, e1, e2, e3] at h
    simp only [eCoeff_C_mul_2] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inl_inr,
      eCoeff_mul_X_sub_X_inr_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    have h0 : gC G 2 3 - gC G 0 3 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc02 hc02) (by simp only [map_mul]; linear_combination h)
    linear_combination -h0
  have hC13 : gC G 1 3 = -gC G 2 3 := by
    have h := lin_ge2_eq_zero hMA (hvan 1 2 (by decide)) hE ![0, 1, 1] rfl
    dsimp only at h; rw [hD0, hD1, hD2, hD3, hC01, hC02, hC12] at h
    simp only [zero_mul, zero_add, add_zero] at h
    have e0 : zStarC (linP0 c) 1 2 0 = C (c p02) * (X (Sum.inl 3) - X (Sum.inl 1)) := hz 1 2 0
    have e1 : zStarC (linP0 c) 1 2 1 = C (c p02) * (X (Sum.inl 3) - X (Sum.inr 1)) := hz 1 2 1
    have e2 : zStarC (linP0 c) 1 2 2 = C (c p02) * (X (Sum.inl 1) - X (Sum.inr 1)) := hz 1 2 2
    have e3 : zStarC (linP0 c) 1 2 3 = C (c p02) * (X (Sum.inl 1) - X (Sum.inr 2)) := hz 1 2 3
    rw [e0, e1, e2, e3] at h
    simp only [eCoeff_C_mul_2] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inl_inr,
      eCoeff_mul_X_sub_X_inr_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    have h0 : gC G 1 3 + gC G 2 3 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc02 hc02) (by simp only [map_mul]; linear_combination h)
    linear_combination h0
  -- 5. Kill `gC 2 3 = 0` via `(0, 1)` and `(1, 0)` at `d = ![0, 1, 0]`!
  have hC23 : gC G 2 3 = 0 := by
    have h01_eq := lin_ge1_eq_zero hMA (hvan 0 1 (by decide)) hE hD_all ![0, 1, 0] rfl
    have h10_eq := lin_ge1_eq_zero hMA (hvan 1 0 (by decide)) hE hD_all ![0, 1, 0] rfl
    dsimp only at h01_eq h10_eq
    rw [hC01, hC02, hC12, hC03, hC13] at h01_eq h10_eq
    simp only [zero_mul, zero_add] at h01_eq h10_eq
    have e01_0 : zStarC (linP0 c) 0 1 0 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 3)) := hz 0 1 0
    have e01_1 : zStarC (linP0 c) 0 1 1 = C (c p02) * (X (Sum.inl 3) - X (Sum.inl 0)) := hz 0 1 1
    have e01_2 : zStarC (linP0 c) 0 1 2 = C (c p02) * (X (Sum.inl 3) - X (Sum.inl 0)) := hz 0 1 2
    have e01_3 : zStarC (linP0 c) 0 1 3 = C (c p02) * (X (Sum.inl 2) - X (Sum.inl 0)) := hz 0 1 3
    have e10_0 : zStarC (linP0 c) 1 0 0 = C (c p02) * (X (Sum.inr 1) - X (Sum.inl 3)) := hz 1 0 0
    have e10_1 : zStarC (linP0 c) 1 0 1 = C (c p02) * (X (Sum.inl 0) - X (Sum.inl 3)) := hz 1 0 1
    have e10_2 : zStarC (linP0 c) 1 0 2 = C (c p02) * (X (Sum.inl 0) - X (Sum.inl 3)) := hz 1 0 2
    have e10_3 : zStarC (linP0 c) 1 0 3 = C (c p02) * (X (Sum.inl 0) - X (Sum.inl 2)) := hz 1 0 3
    rw [e01_0, e01_1, e01_2, e01_3] at h01_eq
    rw [e10_0, e10_1, e10_2, e10_3] at h10_eq
    simp only [eCoeff_C_mul_2, eCoeff_C_mul] at h01_eq h10_eq
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inr_inl,
      eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h01_eq h10_eq
    norm_num [Function.update] at h01_eq h10_eq
    have hdiff : C (2 : K) * (X 0 - X 2) * (C (c p02 * c p02) * gC G 2 3) = 0 := by
      simp only [map_mul, map_ofNat]; linear_combination h10_eq - h01_eq
    exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc02 hc02)
      (eq_zero_of_two_mul_X_sub_X_mul_eq_zero (by decide : (0 : Fin 4) ≠ 2) hdiff)
  have hC_all : ∀ a b : Fin 4, a < b → gC G a b = 0 := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  exact lin_kill_k1_k0 hsum ⟨p02, hc02⟩ hMA hvan hE hD_all hC_all

/-- Ray-specific full kill for `y12 - y13`: `G = 0`! -/
private theorem lin_kill_y12_y13 [CharZero K] {c : Pair4 → K}
    (hc01 : c p01 = 0) (hc02 : c p02 = 0) (hc03 : c p03 = 0) (hc23 : c p23 = 0)
    (hc12 : c p12 ≠ 0) (hc13 : c p13 = -c p12)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (hD0 : gD G 0 = 0) (hD2 : gD G 2 = 0) (hD3 : gD G 3 = 0) :
    G = 0 := by
  have hp6_all : ∀ p : Pair4, p = p01 ∨ p = p02 ∨ p = p03 ∨ p = p12 ∨ p = p13 ∨ p = p23 := by decide
  have hsum : c p01 + c p02 + c p03 + c p12 + c p13 + c p23 = 0 := by
    rw [hc01, hc02, hc03, hc23, hc13]; ring
  have hother : ∀ p : Pair4, p ≠ p12 → p ≠ p13 → c p = 0 := fun p h1 h2 ↦ by
    rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | exact absurd rfl h1 | exact absurd rfl h2
  have hz (k i : Fin 5) (q : Fin 4) := zStarC_linP0_two (by decide : p12 ≠ p13) hother hc13 k i q
  -- 1. `gC 1 2 = 0` and `gC 1 3 = 0` from `(1, 2)` at `d = ![0, 2, 0]` and `![0, 0, 2]` (`Z_0 = 0`!)
  have hC12 : gC G 1 2 = 0 := by
    have h := lin_ge2_eq_zero hMA (hvan 1 2 (by decide)) hE ![0, 2, 0] rfl
    dsimp only at h; rw [hD0, hD2, hD3] at h; simp only [zero_mul, zero_add] at h
    have e0 : zStarC (linP0 c) 1 2 0 = 0 := by
      have := hz 1 2 0; change zStarC (linP0 c) 1 2 0 = C (c p12) * (X (Sum.inl 1) - X (Sum.inl 1)) at this
      rw [sub_self, mul_zero] at this; exact this
    have e1 : zStarC (linP0 c) 1 2 1 = C (c p12) * (X (Sum.inr 1) - X (Sum.inr 2)) := hz 1 2 1
    have e2 : zStarC (linP0 c) 1 2 2 = C (c p12) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz 1 2 2
    have e3 : zStarC (linP0 c) 1 2 3 = C (c p12) * (X (Sum.inr 2) - X (Sum.inl 0)) := hz 1 2 3
    rw [e0, e1, e2, e3] at h
    simp only [zero_mul, mul_zero, eCoeff_zero, eCoeff_C_mul_2, zero_add, add_zero] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inr_inr, eCoeff_mul_X_sub_X_inr_inl,
      eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    exact h.resolve_right hc12
  have hC13 : gC G 1 3 = 0 := by
    have h := lin_ge2_eq_zero hMA (hvan 1 2 (by decide)) hE ![0, 0, 2] rfl
    dsimp only at h; rw [hD0, hD2, hD3] at h; simp only [zero_mul, zero_add] at h
    have e0 : zStarC (linP0 c) 1 2 0 = 0 := by
      have := hz 1 2 0; change zStarC (linP0 c) 1 2 0 = C (c p12) * (X (Sum.inl 1) - X (Sum.inl 1)) at this
      rw [sub_self, mul_zero] at this; exact this
    have e1 : zStarC (linP0 c) 1 2 1 = C (c p12) * (X (Sum.inr 1) - X (Sum.inr 2)) := hz 1 2 1
    have e2 : zStarC (linP0 c) 1 2 2 = C (c p12) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz 1 2 2
    have e3 : zStarC (linP0 c) 1 2 3 = C (c p12) * (X (Sum.inr 2) - X (Sum.inl 0)) := hz 1 2 3
    rw [e0, e1, e2, e3] at h
    simp only [zero_mul, mul_zero, eCoeff_zero, eCoeff_C_mul_2, zero_add, add_zero] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inr_inr, eCoeff_mul_X_sub_X_inr_inl,
      eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    exact h.resolve_right hc12
  -- 2. `gC 2 3 = 0` from `(1, 4)` at `d = ![0, 1, 1]` (`Z_0 = 0`!)
  have hC23 : gC G 2 3 = 0 := by
    have h := lin_ge2_eq_zero hMA (hvan 1 4 (by decide)) hE ![0, 1, 1] rfl
    dsimp only at h; rw [hD0, hD2, hD3, hC12, hC13] at h; simp only [zero_mul, zero_add, add_zero] at h
    have e0 : zStarC (linP0 c) 1 4 0 = 0 := by
      have := hz 1 4 0; change zStarC (linP0 c) 1 4 0 = C (c p12) * (X (Sum.inl 1) - X (Sum.inl 1)) at this
      rw [sub_self, mul_zero] at this; exact this
    have e1 : zStarC (linP0 c) 1 4 1 = C (c p12) * (X (Sum.inl 0) - X (Sum.inr 1)) := hz 1 4 1
    have e2 : zStarC (linP0 c) 1 4 2 = C (c p12) * (X (Sum.inl 0) - X (Sum.inr 1)) := hz 1 4 2
    have e3 : zStarC (linP0 c) 1 4 3 = C (c p12) * (X (Sum.inl 0) - X (Sum.inr 2)) := hz 1 4 3
    rw [e0, e1, e2, e3] at h
    simp only [zero_mul, mul_zero, eCoeff_zero, eCoeff_C_mul_2, zero_add, add_zero] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inr, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    exact h.resolve_right hc12
  -- 3. `gD 1 = 0` from `(3, 1)` at `d = ![0, 0, 2]`!
  have hD1 : gD G 1 = 0 := by
    have h := lin_ge2_eq_zero hMA (hvan 3 1 (by decide)) hE ![0, 0, 2] rfl
    dsimp only at h; rw [hD0, hD2, hD3, hC12, hC13, hC23] at h
    simp only [zero_mul, zero_add, add_zero] at h
    have e0 : zStarC (linP0 c) 3 1 0 = C (c p12) * (X (Sum.inl 3) - X (Sum.inl 2)) := hz 3 1 0
    have e1 : zStarC (linP0 c) 3 1 1 = C (c p12) * (X (Sum.inr 1) - X (Sum.inl 2)) := hz 3 1 1
    have e2 : zStarC (linP0 c) 3 1 2 = C (c p12) * (X (Sum.inr 1) - X (Sum.inr 2)) := hz 3 1 2
    have e3 : zStarC (linP0 c) 3 1 3 = C (c p12) * (X (Sum.inl 2) - X (Sum.inr 2)) := hz 3 1 3
    rw [e0, e1, e2, e3] at h
    simp only [eCoeff_C_mul_3, eCoeff_C_mul_2] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inr_inl,
      eCoeff_mul_X_sub_X_inr_inr, eCoeff_mul_X_sub_X_inl_inr, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    rcases h with h0 | hc | hX
    · exact h0
    · exact absurd hc hc12
    · exact absurd hX (X_sub_X_ne_zero (by decide : (3 : Fin 4) ≠ 2))
  have hD_all : ∀ q : Fin 4, gD G q = 0 := fun q ↦ by fin_cases q <;> assumption
  -- 4. `gC 0 2 = -gC 0 1` from `(2, 3)` `[1, 1, 0]` and `gC 0 3 = gC 0 1` from `(4, 2)` `[1, 1, 0]`!
  have hC02 : gC G 0 2 = -gC G 0 1 := by
    have h := lin_ge2_eq_zero hMA (hvan 2 3 (by decide)) hE ![1, 1, 0] rfl
    dsimp only at h; rw [hD0, hD1, hD2, hD3, hC12, hC13, hC23] at h
    simp only [zero_mul, zero_add, add_zero] at h
    have e0 : zStarC (linP0 c) 2 3 0 = C (c p12) * (X (Sum.inr 0) - X (Sum.inl 1)) := hz 2 3 0
    have e1 : zStarC (linP0 c) 2 3 1 = C (c p12) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz 2 3 1
    have e2 : zStarC (linP0 c) 2 3 2 = C (c p12) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz 2 3 2
    have e3 : zStarC (linP0 c) 2 3 3 = C (c p12) * (X (Sum.inl 0) - X (Sum.inl 2)) := hz 2 3 3
    rw [e0, e1, e2, e3] at h
    simp only [eCoeff_C_mul_2] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inr_inl,
      eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    have h0 : gC G 0 1 + gC G 0 2 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc12 hc12) (by simp only [map_mul]; linear_combination h)
    linear_combination h0
  have hC03 : gC G 0 3 = gC G 0 1 := by
    have h := lin_ge2_eq_zero hMA (hvan 4 2 (by decide)) hE ![1, 1, 0] rfl
    dsimp only at h; rw [hD0, hD1, hD2, hD3, hC12, hC13, hC23] at h
    simp only [zero_mul, zero_add, add_zero] at h
    have e0 : zStarC (linP0 c) 4 2 0 = C (c p12) * (X (Sum.inl 3) - X (Sum.inr 0)) := hz 4 2 0
    have e1 : zStarC (linP0 c) 4 2 1 = C (c p12) * (X (Sum.inl 3) - X (Sum.inr 1)) := hz 4 2 1
    have e2 : zStarC (linP0 c) 4 2 2 = C (c p12) * (X (Sum.inl 3) - X (Sum.inl 0)) := hz 4 2 2
    have e3 : zStarC (linP0 c) 4 2 3 = C (c p12) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz 4 2 3
    rw [e0, e1, e2, e3] at h
    simp only [eCoeff_C_mul_2] at h
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inl_inr,
      eCoeff_mul_X_sub_X_inr_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
    norm_num [Function.update] at h
    have h0 : gC G 0 1 - gC G 0 3 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc12 hc12) (by simp only [map_mul]; linear_combination h)
    linear_combination -h0
  -- 5. Kill `gC 0 1 = 0` via `(3, 4)` and `(4, 3)` at `d = ![0, 1, 0]`!
  have hC01 : gC G 0 1 = 0 := by
    have h34_eq := lin_ge1_eq_zero hMA (hvan 3 4 (by decide)) hE hD_all ![0, 1, 0] rfl
    have h43_eq := lin_ge1_eq_zero hMA (hvan 4 3 (by decide)) hE hD_all ![0, 1, 0] rfl
    dsimp only at h34_eq h43_eq
    rw [hC12, hC13, hC23, hC02, hC03] at h34_eq h43_eq
    simp only [zero_mul, zero_add, add_zero] at h34_eq h43_eq
    have e34_0 : zStarC (linP0 c) 3 4 0 = C (c p12) * (X (Sum.inl 1) - X (Sum.inl 3)) := hz 3 4 0
    have e34_1 : zStarC (linP0 c) 3 4 1 = C (c p12) * (X (Sum.inl 0) - X (Sum.inl 3)) := hz 3 4 1
    have e34_2 : zStarC (linP0 c) 3 4 2 = C (c p12) * (X (Sum.inl 0) - X (Sum.inl 3)) := hz 3 4 2
    have e34_3 : zStarC (linP0 c) 3 4 3 = C (c p12) * (X (Sum.inl 0) - X (Sum.inr 1)) := hz 3 4 3
    have e43_0 : zStarC (linP0 c) 4 3 0 = C (c p12) * (X (Sum.inl 3) - X (Sum.inl 1)) := hz 4 3 0
    have e43_1 : zStarC (linP0 c) 4 3 1 = C (c p12) * (X (Sum.inl 3) - X (Sum.inl 0)) := hz 4 3 1
    have e43_2 : zStarC (linP0 c) 4 3 2 = C (c p12) * (X (Sum.inl 3) - X (Sum.inl 0)) := hz 4 3 2
    have e43_3 : zStarC (linP0 c) 4 3 3 = C (c p12) * (X (Sum.inl 0) - X (Sum.inr 1)) := hz 4 3 3
    rw [e34_0, e34_1, e34_2, e34_3] at h34_eq
    rw [e43_0, e43_1, e43_2, e43_3] at h43_eq
    simp only [eCoeff_C_mul_2, eCoeff_C_mul] at h34_eq h43_eq
    simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inl, eCoeff_mul_X_sub_X_inl_inr,
      eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h34_eq h43_eq
    norm_num [Function.update] at h34_eq h43_eq
    have hdiff : C (2 : K) * (X 1 - X 3) * (C (c p12 * c p12) * gC G 0 1) = 0 := by
      simp only [map_mul, map_ofNat]; linear_combination h43_eq - h34_eq
    exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc12 hc12)
      (eq_zero_of_two_mul_X_sub_X_mul_eq_zero (by decide : (1 : Fin 4) ≠ 3) hdiff)
  have hC_all : ∀ a b : Fin 4, a < b → gC G a b = 0 := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  exact lin_kill_k1_k0 hsum ⟨p12, hc12⟩ hMA hvan hE hD_all hC_all

/-- The unique exceptional degree-2 polynomial for `P₀ = λ (X p01 - X p23)`:
`G_exc(λ) = (C λ * (s₀ - s₁) - (Z₀ - Z₁)) * (C λ * (s₂ - s₃) + (Z₂ - Z₃))`. -/
def gExcLinear (lam : K) : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
  (C lam * (X (Sum.inl 0) - X (Sum.inl 1)) - (X (Sum.inr 0) - X (Sum.inr 1))) *
  (C lam * (X (Sum.inl 2) - X (Sum.inl 3)) + (X (Sum.inr 2) - X (Sum.inr 3)))

theorem gExcLinear_isMA (lam : K) : IsMA (gExcLinear lam) := by
  unfold gExcLinear
  intro u
  have hdeg_mul := MvPolynomial.degreeOf_mul_le u
    ((C lam * (X (Sum.inl 0) - X (Sum.inl 1)) - (X (Sum.inr 0) - X (Sum.inr 1))) : MvPolynomial (Fin 4 ⊕ Fin 4) K)
    ((C lam * (X (Sum.inl 2) - X (Sum.inl 3)) + (X (Sum.inr 2) - X (Sum.inr 3))) : MvPolynomial (Fin 4 ⊕ Fin 4) K)
  have hL_deg (v : Fin 4 ⊕ Fin 4) :
      ((C lam * (X (Sum.inl 0) - X (Sum.inl 1)) - (X (Sum.inr 0) - X (Sum.inr 1))) : MvPolynomial (Fin 4 ⊕ Fin 4) K).degreeOf v ≤
        if v = Sum.inl 0 ∨ v = Sum.inl 1 ∨ v = Sum.inr 0 ∨ v = Sum.inr 1 then 1 else 0 := by
    refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
    have hsub : (C lam * (X (Sum.inl 0) - X (Sum.inl 1)) - (X (Sum.inr 0) - X (Sum.inr 1)) :
        MvPolynomial (Fin 4 ⊕ Fin 4) K) =
      C lam * X (Sum.inl 0) + C (-lam) * X (Sum.inl 1) + C (-1) * X (Sum.inr 0) + C 1 * X (Sum.inr 1) := by
      simp only [map_neg, map_one]; ring
    rw [hsub] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h4
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h1) with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1' | h2'
        · rw [C_mul_X_eq_monomial] at h1'
          have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1'); subst this
          by_cases hv : v = Sum.inl 0 <;> simp [hv, Finsupp.single_apply]
        · rw [C_mul_X_eq_monomial] at h2'
          have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2'); subst this
          by_cases hv : v = Sum.inl 1 <;> simp [hv, Finsupp.single_apply]
      · rw [C_mul_X_eq_monomial] at h3
        have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h3); subst this
        by_cases hv : v = Sum.inr 0 <;> simp [hv, Finsupp.single_apply]
    · rw [C_mul_X_eq_monomial] at h4
      have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h4); subst this
      by_cases hv : v = Sum.inr 1 <;> simp [hv, Finsupp.single_apply]
  have hR_deg (v : Fin 4 ⊕ Fin 4) :
      ((C lam * (X (Sum.inl 2) - X (Sum.inl 3)) + (X (Sum.inr 2) - X (Sum.inr 3))) : MvPolynomial (Fin 4 ⊕ Fin 4) K).degreeOf v ≤
        if v = Sum.inl 2 ∨ v = Sum.inl 3 ∨ v = Sum.inr 2 ∨ v = Sum.inr 3 then 1 else 0 := by
    refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
    have hsub : (C lam * (X (Sum.inl 2) - X (Sum.inl 3)) + (X (Sum.inr 2) - X (Sum.inr 3)) :
        MvPolynomial (Fin 4 ⊕ Fin 4) K) =
      C lam * X (Sum.inl 2) + C (-lam) * X (Sum.inl 3) + C 1 * X (Sum.inr 2) + C (-1) * X (Sum.inr 3) := by
      simp only [map_neg, map_one]; ring
    rw [hsub] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h4
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h1) with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1' | h2'
        · rw [C_mul_X_eq_monomial] at h1'
          have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1'); subst this
          by_cases hv : v = Sum.inl 2 <;> simp [hv, Finsupp.single_apply]
        · rw [C_mul_X_eq_monomial] at h2'
          have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2'); subst this
          by_cases hv : v = Sum.inl 3 <;> simp [hv, Finsupp.single_apply]
      · rw [C_mul_X_eq_monomial] at h3
        have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h3); subst this
        by_cases hv : v = Sum.inr 2 <;> simp [hv, Finsupp.single_apply]
    · rw [C_mul_X_eq_monomial] at h4
      have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h4); subst this
      by_cases hv : v = Sum.inr 3 <;> simp [hv, Finsupp.single_apply]
  have hbound : ∀ u' : Fin 4 ⊕ Fin 4,
      (if u' = Sum.inl 0 ∨ u' = Sum.inl 1 ∨ u' = Sum.inr 0 ∨ u' = Sum.inr 1 then 1 else 0) +
      (if u' = Sum.inl 2 ∨ u' = Sum.inl 3 ∨ u' = Sum.inr 2 ∨ u' = Sum.inr 3 then 1 else 0) ≤ 1 := by decide
  exact hdeg_mul.trans ((Nat.add_le_add (hL_deg u) (hR_deg u)).trans (hbound u))

/-- `gExcLinear lam` vanishes on ALL 20 `{starEdge5 k = c}` restrictions for `P₀ = lam * (X p01 - X p23)`. -/
theorem eval₂_starCMap_gExcLinear {c : Pair4 → K}
    (hc02 : c p02 = 0) (hc03 : c p03 = 0) (hc12 : c p12 = 0) (hc13 : c p13 = 0)
    (hc23 : c p23 = -c p01) (k i : Fin 5) (hki : k ≠ i) :
    eval₂ C (starCMap (linP0 c) k i) (gExcLinear (c p01)) = 0 := by
  have hp6_all : ∀ p : Pair4, p = p01 ∨ p = p02 ∨ p = p03 ∨ p = p12 ∨ p = p13 ∨ p = p23 := by decide
  have hother : ∀ p : Pair4, p ≠ p01 → p ≠ p23 → c p = 0 := fun p h1 h2 ↦ by
    rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | exact absurd rfl h1 | exact absurd rfl h2
  have hz (q : Fin 4) := zStarC_linP0_two (by decide : p01 ≠ p23) hother hc23 k i q
  -- Combinatorial miracle: for EVERY `k ≠ i`, EITHER
  -- `(edge5ToVar7 k i (upEdge5 (i.succAbove 0) p23), edge5ToVar7 k i (upEdge5 (i.succAbove 0) p01))` cancels `(s0-s1)`
  -- OR `(2, 3)` cancels `(s2-s3)`!
  have hcomb : ∀ k' i' : Fin 5, k' ≠ i' →
      ((edge5ToVar7 k' i' (upEdge5 (i'.succAbove 0) (pair4Comp p01)) =
          edge5ToVar7 k' i' (upEdge5 (i'.succAbove 1) (pair4Comp p01)) ∧
        edge5ToVar7 k' i' (upEdge5 (i'.succAbove 0) (pair4Comp p23)) = Sum.inl 1 ∧
        edge5ToVar7 k' i' (upEdge5 (i'.succAbove 1) (pair4Comp p23)) = Sum.inl 0) ∨
       (edge5ToVar7 k' i' (upEdge5 (i'.succAbove 2) (pair4Comp p23)) =
          edge5ToVar7 k' i' (upEdge5 (i'.succAbove 3) (pair4Comp p23)) ∧
        edge5ToVar7 k' i' (upEdge5 (i'.succAbove 2) (pair4Comp p01)) = Sum.inl 3 ∧
        edge5ToVar7 k' i' (upEdge5 (i'.succAbove 3) (pair4Comp p01)) = Sum.inl 2)) := by decide
  unfold gExcLinear
  simp only [eval₂_mul, eval₂_sub, eval₂_add, eval₂_C, eval₂_X, starCMap, Sum.elim_inl, Sum.elim_inr]
  rw [hz 0, hz 1, hz 2, hz 3]
  rcases hcomb k i hki with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2, h3]; ring
  · rw [h1, h2, h3]; ring

/-- `gCoeff` values of `gExcLinear lam`: `gE = 0`, `gD = 0`, `gC` = `0, -1, 1, 1, -1, 0`. -/
theorem gCoeff_gExcLinear (lam : K) :
    gE (gExcLinear lam) = 0 ∧
    (∀ q : Fin 4, gD (gExcLinear lam) q = 0) ∧
    gC (gExcLinear lam) 0 1 = 0 ∧ gC (gExcLinear lam) 0 2 = -1 ∧
    gC (gExcLinear lam) 0 3 = 1 ∧ gC (gExcLinear lam) 1 2 = 1 ∧
    gC (gExcLinear lam) 1 3 = -1 ∧ gC (gExcLinear lam) 2 3 = 0 := by
  -- Use `gCoeff` linearity + direct computation on the expanded 16-term expression!
  have h16 : ∀ (S : Fin 4 → Bool) (ms : Fin 4 →₀ ℕ),
      (gCoeff (gExcLinear lam) S).coeff ms =
        (gExcLinear lam).coeff (mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0)) :=
    fun S ms ↦ coeff_gCoeff _ S ms
  -- Expand `gExcLinear lam` cleanly as a sum of products of `rename Sum.inl` and `X (Sum.inr)`!
  have hexp : gExcLinear lam =
      rename Sum.inl (C (lam * lam) * (X 0 - X 1) * (X 2 - X 3)) +
      rename Sum.inl (C lam * (X 0 - X 1)) * (X (Sum.inr 2) - X (Sum.inr 3)) -
      rename Sum.inl (C lam * (X 2 - X 3)) * (X (Sum.inr 0) - X (Sum.inr 1)) -
      (X (Sum.inr 0) - X (Sum.inr 1)) * (X (Sum.inr 2) - X (Sum.inr 3)) := by
    unfold gExcLinear; simp only [map_mul, map_sub, rename_X, rename_C]; ring
  -- Helper: any monomial `m` with `m (inr 0) + m (inr 1) + m (inr 2) + m (inr 3) ≥ 3` has coeff 0 in `gExcLinear lam`!
  -- Actually even simpler: compare `gExcLinear lam` directly via `eval₂_starCMap_expand16`? No, just compute `coeff`!
  -- Better: `gCoeff` is linear (`gCoeff (P + Q) = gCoeff P + gCoeff Q`), and for `rename Sum.inl A * ∏_{q ∈ T} X (inr q)`,
  -- `gCoeff S` is `A` if `S = T` and `0` otherwise!
  have hgc_term (A : MvPolynomial (Fin 4) K) (T : Fin 4 → Bool) (S : Fin 4 → Bool) :
      gCoeff (rename Sum.inl A * ∏ q with T q = true, X (Sum.inr q)) S = if S = T then A else 0 := by
    ext ms; rw [coeff_gCoeff]
    have hprod_mon : ∏ q with T q = true, (X (Sum.inr q) : MvPolynomial (Fin 4 ⊕ Fin 4) K) =
        monomial (mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if T q then 1 else 0)) 1 := by
      have : ∀ (U : Finset (Fin 4)), ∏ q ∈ U, (X (Sum.inr q) : MvPolynomial (Fin 4 ⊕ Fin 4) K) =
          monomial (mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if q ∈ U then 1 else 0)) 1 := by
        intro U; induction U using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero']
          refine congrArg (fun m ↦ monomial m (1 : K)) ?_
          ext u; rcases u with q | q <;> simp
        | insert a U ha ih =>
          rw [Finset.prod_insert ha, ih, X, monomial_mul_monomial, one_mul]
          refine congrArg (fun m ↦ monomial m (1 : K)) ?_
          ext u; rcases u with q | q
          · simp
          · by_cases hqa : q = a
            · subst hqa; simp [ha]
            · simp [hqa]
      simpa using this (Finset.univ.filter fun q ↦ T q = true)
    rw [hprod_mon, coeff_mul_monomial']
    by_cases hST : S = T
    · subst hST
      have hle : mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0) ≤
          mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0) := by
        intro u; rcases u with q | q <;> simp
      rw [ite_eq_left hle, ite_eq_left rfl, mul_one]
      have hsub : mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0) -
          mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0) = Finsupp.mapDomain Sum.inl ms := by
        ext u; rcases u with q | q
        · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        · have h0 : (Finsupp.mapDomain Sum.inl ms : Fin 4 ⊕ Fin 4 →₀ ℕ) (Sum.inr q) = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; cases h
          simp [h0]
      rw [hsub, coeff_rename_mapDomain _ Sum.inl_injective]
    · rw [ite_eq_right hST, AddMonoidAlgebra.coeff_zero]
      split_ifs with hle
      · rw [mul_one]
        refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun s hs ↦ ?_
        exfalso; apply hST; funext q
        have hq := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr q)) hs
        have h0 : (Finsupp.mapDomain Sum.inl s : Fin 4 ⊕ Fin 4 →₀ ℕ) (Sum.inr q) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; cases h
        have hleq := hle (Sum.inr q)
        simp only [h0, Finsupp.tsub_apply, mkFinsuppSum_inr] at hq hleq
        cases h1 : S q <;> cases h2 : T q <;> rw [h1, h2] at hq hleq <;> simp at hq hleq <;> omega
      · rfl
  have hgc_add (P Q : MvPolynomial (Fin 4 ⊕ Fin 4) K) (S : Fin 4 → Bool) :
      gCoeff (P + Q) S = gCoeff P S + gCoeff Q S := by
    ext ms; simp [coeff_gCoeff, AddMonoidAlgebra.coeff_add]
  have hgc_sub (P Q : MvPolynomial (Fin 4 ⊕ Fin 4) K) (S : Fin 4 → Bool) :
      gCoeff (P - Q) S = gCoeff P S - gCoeff Q S := by
    have h := hgc_add (P - Q) Q S; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
  -- Rewrite `gExcLinear lam` explicitly as a linear combination of `rename Sum.inl A * ∏_{T}`!
  have hdecomp : gExcLinear lam =
      rename Sum.inl (C (lam * lam) * (X 0 - X 1) * (X 2 - X 3)) * (∏ q with maskEmpty q = true, X (Sum.inr q)) +
      rename Sum.inl (C lam * (X 0 - X 1)) * (∏ q with maskSing 2 q = true, X (Sum.inr q)) -
      rename Sum.inl (C lam * (X 0 - X 1)) * (∏ q with maskSing 3 q = true, X (Sum.inr q)) -
      rename Sum.inl (C lam * (X 2 - X 3)) * (∏ q with maskSing 0 q = true, X (Sum.inr q)) +
      rename Sum.inl (C lam * (X 2 - X 3)) * (∏ q with maskSing 1 q = true, X (Sum.inr q)) -
      rename Sum.inl (1 : MvPolynomial (Fin 4) K) * (∏ q with maskPair 0 2 q = true, X (Sum.inr q)) +
      rename Sum.inl (1 : MvPolynomial (Fin 4) K) * (∏ q with maskPair 0 3 q = true, X (Sum.inr q)) +
      rename Sum.inl (1 : MvPolynomial (Fin 4) K) * (∏ q with maskPair 1 2 q = true, X (Sum.inr q)) -
      rename Sum.inl (1 : MvPolynomial (Fin 4) K) * (∏ q with maskPair 1 3 q = true, X (Sum.inr q)) := by
    have hp_em : (Finset.univ.filter fun q : Fin 4 ↦ maskEmpty q = true) = ∅ := by decide
    have hp_s0 : (Finset.univ.filter fun q : Fin 4 ↦ maskSing 0 q = true) = {0} := by decide
    have hp_s1 : (Finset.univ.filter fun q : Fin 4 ↦ maskSing 1 q = true) = {1} := by decide
    have hp_s2 : (Finset.univ.filter fun q : Fin 4 ↦ maskSing 2 q = true) = {2} := by decide
    have hp_s3 : (Finset.univ.filter fun q : Fin 4 ↦ maskSing 3 q = true) = {3} := by decide
    have hp_02 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 0 2 q = true) = {0, 2} := by decide
    have hp_03 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 0 3 q = true) = {0, 3} := by decide
    have hp_12 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 1 2 q = true) = {1, 2} := by decide
    have hp_13 : (Finset.univ.filter fun q : Fin 4 ↦ maskPair 1 3 q = true) = {1, 3} := by decide
    have hpr2 (a b : Fin 4) (h1 : a ∉ ({b} : Finset (Fin 4))) :
        ∏ q ∈ ({a, b} : Finset (Fin 4)), (X (Sum.inr q) : MvPolynomial (Fin 4 ⊕ Fin 4) K) =
          X (Sum.inr a) * X (Sum.inr b) := by
      rw [Finset.prod_insert h1, Finset.prod_singleton]
    rw [hp_em, hp_s0, hp_s1, hp_s2, hp_s3, hp_02, hp_03, hp_12, hp_13,
      hpr2 0 2 (by decide), hpr2 0 3 (by decide), hpr2 1 2 (by decide), hpr2 1 3 (by decide)]
    simp only [Finset.prod_empty, Finset.prod_singleton, map_one, one_mul, mul_one]
    rw [hexp]; ring
  have hval (S : Fin 4 → Bool) :
      gCoeff (gExcLinear lam) S =
        (if S = maskEmpty then C (lam * lam) * (X 0 - X 1) * (X 2 - X 3) else 0) +
        (if S = maskSing 2 then C lam * (X 0 - X 1) else 0) -
        (if S = maskSing 3 then C lam * (X 0 - X 1) else 0) -
        (if S = maskSing 0 then C lam * (X 2 - X 3) else 0) +
        (if S = maskSing 1 then C lam * (X 2 - X 3) else 0) -
        (if S = maskPair 0 2 then 1 else 0) +
        (if S = maskPair 0 3 then 1 else 0) +
        (if S = maskPair 1 2 then 1 else 0) -
        (if S = maskPair 1 3 then 1 else 0) := by
    rw [hdecomp]
    simp only [hgc_add, hgc_sub, hgc_term]
  have hne_all : ∀ (S : Fin 4 → Bool),
      ((S = maskAll ∨ ∃ q, S = maskDrop q) →
        S ≠ maskEmpty ∧ S ≠ maskSing 0 ∧ S ≠ maskSing 1 ∧ S ≠ maskSing 2 ∧ S ≠ maskSing 3 ∧
        S ≠ maskPair 0 2 ∧ S ≠ maskPair 0 3 ∧ S ≠ maskPair 1 2 ∧ S ≠ maskPair 1 3) := by decide
  have hne_pair : ∀ (a b : Fin 4), a < b →
      maskPair a b ≠ maskEmpty ∧ maskPair a b ≠ maskSing 0 ∧ maskPair a b ≠ maskSing 1 ∧
      maskPair a b ≠ maskSing 2 ∧ maskPair a b ≠ maskSing 3 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold gE; rw [hval]; rcases hne_all maskAll (Or.inl rfl) with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · intro q; unfold gD; rw [hval]; rcases hne_all (maskDrop q) (Or.inr ⟨q, rfl⟩) with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · unfold gC; rw [hval]; rcases hne_pair 0 1 (by decide) with ⟨h1, h2, h3, h4, h5⟩
    simp [h1, h2, h3, h4, h5, show maskPair 0 1 ≠ maskPair 0 2 by decide,
      show maskPair 0 1 ≠ maskPair 0 3 by decide, show maskPair 0 1 ≠ maskPair 1 2 by decide,
      show maskPair 0 1 ≠ maskPair 1 3 by decide]
  · unfold gC; rw [hval]; rcases hne_pair 0 2 (by decide) with ⟨h1, h2, h3, h4, h5⟩
    simp [h1, h2, h3, h4, h5, show maskPair 0 2 ≠ maskPair 0 3 by decide,
      show maskPair 0 2 ≠ maskPair 1 2 by decide, show maskPair 0 2 ≠ maskPair 1 3 by decide]
  · unfold gC; rw [hval]; rcases hne_pair 0 3 (by decide) with ⟨h1, h2, h3, h4, h5⟩
    simp [h1, h2, h3, h4, h5, show maskPair 0 3 ≠ maskPair 0 2 by decide,
      show maskPair 0 3 ≠ maskPair 1 2 by decide, show maskPair 0 3 ≠ maskPair 1 3 by decide]
  · unfold gC; rw [hval]; rcases hne_pair 1 2 (by decide) with ⟨h1, h2, h3, h4, h5⟩
    simp [h1, h2, h3, h4, h5, show maskPair 1 2 ≠ maskPair 0 2 by decide,
      show maskPair 1 2 ≠ maskPair 0 3 by decide, show maskPair 1 2 ≠ maskPair 1 3 by decide]
  · unfold gC; rw [hval]; rcases hne_pair 1 3 (by decide) with ⟨h1, h2, h3, h4, h5⟩
    simp [h1, h2, h3, h4, h5, show maskPair 1 3 ≠ maskPair 0 2 by decide,
      show maskPair 1 3 ≠ maskPair 0 3 by decide, show maskPair 1 3 ≠ maskPair 1 2 by decide]
  · unfold gC; rw [hval]; rcases hne_pair 2 3 (by decide) with ⟨h1, h2, h3, h4, h5⟩
    simp [h1, h2, h3, h4, h5, show maskPair 2 3 ≠ maskPair 0 2 by decide,
      show maskPair 2 3 ≠ maskPair 0 3 by decide, show maskPair 2 3 ≠ maskPair 1 2 by decide,
      show maskPair 2 3 ≠ maskPair 1 3 by decide]

/-- Helper: if `(X a - X b) * P` has `degreeOf a ≤ 1` (with `a ≠ b`), then `P.degreeOf a = 0`! -/
private lemma degreeOf_eq_zero_of_mul_X_sub_X_le_one {a b : Fin 4} (hab : a ≠ b)
    {P : MvPolynomial (Fin 4) K} (hle : ((X a - X b) * P).degreeOf a ≤ 1) :
    P.degreeOf a = 0 := by
  by_contra hne
  have hpos : 1 ≤ P.degreeOf a := Nat.one_le_iff_ne_zero.mpr hne
  -- Let `d = P.degreeOf a ≥ 1`; pick `m ∈ P.support` with `m a = d`!
  have hP0 : P ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hex : ∃ m ∈ P.support, m a = P.degreeOf a := by
    rw [MvPolynomial.degreeOf_eq_sup]
    have hne_s : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup P.support hne_s (fun m : Fin 4 →₀ ℕ ↦ m a)
    exact ⟨m, hm, hmax.symm⟩
  obtain ⟨m, hm, hma⟩ := hex
  let m' : Fin 4 →₀ ℕ := m + Finsupp.single a 1
  have hcoeff : ((X a - X b) * P).coeff m' = P.coeff m := by
    have h1 : m' a = P.degreeOf a + 1 := by simp [m', hma]
    have hne0 : m' a ≠ 0 := by omega
    have hsub_a : m' - Finsupp.single a 1 = m := by simp [m']
    have hX1 : (X a * P).coeff m' = P.coeff m := by
      rw [MvPolynomial.coeff_X_mul']
      simp [Finsupp.mem_support_iff, hne0, hsub_a]
    have hX2 : (X b * P).coeff m' = 0 := by
      rw [MvPolynomial.coeff_X_mul']
      split_ifs with hleb
      · apply MvPolynomial.notMem_support_iff.mp
        intro hmem
        have hle_d := MvPolynomial.monomial_le_degreeOf a hmem
        have ha_val : ((m' - Finsupp.single b 1 : Fin 4 →₀ ℕ)) a = P.degreeOf a + 1 := by
          simp [m', Finsupp.tsub_apply, Finsupp.single_apply, hab.symm, hma]
        omega
      · rfl
    rw [sub_mul, coeff_sub, hX1, hX2, sub_zero]
  have hm' : m' ∈ ((X a - X b) * P).support := MvPolynomial.mem_support_iff.mpr (by
    rw [hcoeff]; exact MvPolynomial.mem_support_iff.mp hm)
  have hle' := MvPolynomial.monomial_le_degreeOf a hm'
  have h1 : m' a = P.degreeOf a + 1 := by simp [m', hma]
  omega

theorem gCoeff_isMA {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (S : Fin 4 → Bool) (q : Fin 4) : (gCoeff G S).degreeOf q ≤ 1 := by
  refine MvPolynomial.degreeOf_le_iff.mpr fun ms hms ↦ ?_
  have hmem : mkFinsuppSum (fun r ↦ ms r) (fun r ↦ if S r then 1 else 0) ∈ G.support := by
    rw [MvPolynomial.mem_support_iff] at hms ⊢
    rwa [coeff_gCoeff] at hms
  have hle := MvPolynomial.monomial_le_degreeOf (Sum.inl q) hmem
  simpa using hle.trans (hMA (Sum.inl q))

/-- Helper for `star_c_class_linear`: handles `k = 2` (and `k = 1, 0`) once `gE = 0` and `gD = 0`. -/
private theorem star_c_class_linear_afterD [CharZero K] {c : Pair4 → K}
    (hsum : c p01 + c p02 + c p03 + c p12 + c p13 + c p23 = 0)
    (hne : ∃ p : Pair4, c p ≠ 0)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap (linP0 c) k i) G = 0)
    (hE : gE G = 0) (hD : ∀ q : Fin 4, gD G q = 0) :
    G = 0 ∨ (c p02 = 0 ∧ c p03 = 0 ∧ c p12 = 0 ∧ c p13 = 0 ∧ c p23 = -c p01 ∧ c p01 ≠ 0 ∧
      ∃ μ : K, G = C μ * gExcLinear (c p01)) := by
  have hp6_all : ∀ p : Pair4, p = p01 ∨ p = p02 ∨ p = p03 ∨ p = p12 ∨ p = p13 ∨ p = p23 := by decide
-- The 6 pure single-C kills (1 line each!)
  have hC01_kill : c p01 ≠ 0 ∨ c p02 ≠ 0 ∨ c p03 ≠ 0 → gC G 0 1 = 0 := by
    rintro (hc | hc | hc)
    · have h := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE hD ![2, 0, 0] rfl
        [[p01, p01]] [] [] [] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc hc) h
    · have h := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 3) (hvan 0 3 (by decide)) hE hD ![2, 0, 0] rfl
        [[p02, p02]] [] [] [] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc hc) h
    · have h := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) hE hD ![2, 0, 0] rfl
        [[p03, p03]] [] [] [] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc hc) h
  have hC12_kill : c p02 ≠ 0 ∨ c p12 ≠ 0 ∨ c p13 ≠ 0 → gC G 1 2 = 0 := by
    rintro (hc | hc | hc)
    · have h := lin_eq_k2_opt hMA (by decide : (2 : Fin 5) ≠ 0) (hvan 2 0 (by decide)) hE hD ![0, 2, 0] rfl
        [] [] [] [[p02, p02]] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc hc) h
    · have h := lin_eq_k2_opt hMA (by decide : (1 : Fin 5) ≠ 2) (hvan 1 2 (by decide)) hE hD ![0, 2, 0] rfl
        [] [] [] [[p12, p12]] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc hc) h
    · have h := lin_eq_k2_opt hMA (by decide : (1 : Fin 5) ≠ 4) (hvan 1 4 (by decide)) hE hD ![0, 2, 0] rfl
        [] [] [] [[p13, p13]] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc hc) h
  have hC23_kill : c p03 ≠ 0 ∨ c p13 ≠ 0 ∨ c p23 ≠ 0 → gC G 2 3 = 0 := by
    rintro (hc | hc | hc)
    · have h := lin_eq_k2_opt hMA (by decide : (3 : Fin 5) ≠ 0) (hvan 3 0 (by decide)) hE hD ![0, 0, 2] rfl
        [] [] [] [] [] [[p03, p03]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc hc) h
    · have h := lin_eq_k2_opt hMA (by decide : (3 : Fin 5) ≠ 1) (hvan 3 1 (by decide)) hE hD ![0, 0, 2] rfl
        [] [] [] [] [] [[p13, p13]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc hc) h
    · have h := lin_eq_k2_opt hMA (by decide : (2 : Fin 5) ≠ 3) (hvan 2 3 (by decide)) hE hD ![0, 0, 2] rfl
        [] [] [] [] [] [[p23, p23]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc hc) h
  have hC02_kill : (c p01 ≠ 0 ∧ c p02 ≠ 0) ∨ (c p02 ≠ 0 ∧ c p12 ≠ 0) ∨ (c p03 ≠ 0 ∧ c p13 ≠ 0) →
      gC G 0 2 = 0 := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE hD ![0, 2, 0] rfl
        [] [[p02, p01]] [] [] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h2 h1) h
    · have h := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 2) (hvan 0 2 (by decide)) hE hD ![0, 2, 0] rfl
        [] [[p12, p02]] [] [] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h2 h1) h
    · have h := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) hE hD ![0, 2, 0] rfl
        [] [[p13, p03]] [] [] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h2 h1) h
  have hC03_kill : (c p01 ≠ 0 ∧ c p03 ≠ 0) ∨ (c p02 ≠ 0 ∧ c p13 ≠ 0) ∨ (c p03 ≠ 0 ∧ c p23 ≠ 0) →
      gC G 0 3 = 0 := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE hD ![0, 0, 2] rfl
        [] [] [[p03, p01]] [] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h2 h1) h
    · have h := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 2) (hvan 0 2 (by decide)) hE hD ![0, 0, 2] rfl
        [] [] [[p13, p02]] [] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h2 h1) h
    · have h := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 3) (hvan 0 3 (by decide)) hE hD ![0, 0, 2] rfl
        [] [] [[p23, p03]] [] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h2 h1) h
  have hC13_kill : (c p12 ≠ 0 ∧ c p13 ≠ 0) ∨ (c p13 ≠ 0 ∧ c p23 ≠ 0) ∨ (c p02 ≠ 0 ∧ c p03 ≠ 0) →
      gC G 1 3 = 0 := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h := lin_eq_k2_opt hMA (by decide : (1 : Fin 5) ≠ 2) (hvan 1 2 (by decide)) hE hD ![0, 0, 2] rfl
        [] [] [] [] [[p13, p12]] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h2 h1) h
    · have h := lin_eq_k2_opt hMA (by decide : (1 : Fin 5) ≠ 3) (hvan 1 3 (by decide)) hE hD ![0, 0, 2] rfl
        [] [] [] [] [[p23, p13]] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h2 h1) h
    · have h := lin_eq_k2_opt hMA (by decide : (2 : Fin 5) ≠ 0) (hvan 2 0 (by decide)) hE hD ![0, 0, 2] rfl
        [] [] [] [] [[p03, p02]] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h2 h1) h
  have hfinish (h01 : gC G 0 1 = 0) (h02 : gC G 0 2 = 0) (h03 : gC G 0 3 = 0)
      (h12 : gC G 1 2 = 0) (h13 : gC G 1 3 = 0) (h23 : gC G 2 3 = 0) : G = 0 :=
    lin_kill_k1_k0 hsum hne hMA hvan hE hD fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
  -- Branch 1: `c03 ≠ 0`
  by_cases hc03 : c p03 ≠ 0
  · left
    have h01 := hC01_kill (Or.inr (Or.inr hc03))
    have h23 := hC23_kill (Or.inl hc03)
    have h04_110 := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) hE hD ![1, 1, 0] rfl
      [[p13, p03]] [[p03, p03]] [] [[p03, p03]] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h04_101 := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) hE hD ![1, 0, 1] rfl
      [[p23, p03]] [] [[p03, p03]] [] [[p03, p03]] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h04_011 := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) hE hD ![0, 1, 1] rfl
      [] [[p23, p03]] [[p13, p03]] [] [] [[p03, p03]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul, h01, h23, mul_zero] at h04_110 h04_101 h04_011
    have h02_12 : gC G 0 2 + gC G 1 2 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc03 hc03) (by linear_combination h04_110)
    have h03_13 : gC G 0 3 + gC G 1 3 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc03 hc03) (by linear_combination h04_101)
    have h12 : gC G 1 2 = 0 := by
      by_cases hmid : c p02 ≠ 0 ∨ c p12 ≠ 0 ∨ c p13 ≠ 0
      · exact hC12_kill hmid
      · push Not at hmid; rcases hmid with ⟨hc02, hc12, hc13⟩
        -- `c02 = c12 = c13 = 0`, so `c01 + c03 + c23 = 0`!
        -- Wait: if `c01 ≠ 0` or `c23 ≠ 0`... even simpler: check `(0, 4, (0, 1, 1))` gives `c23*c03 * C02 = 0`!
        -- And `(0, 1, (1, 1, 0))` gives `c01²*(C02+C12)` — no, `(3, 4, (0, 1, 1))` gives `c23²*(C12+C13)`!
        -- Wait: `h03 = 0`? Let's kill `C03 = C13 = 0` FIRST!
        by_cases hc23 : c p23 ≠ 0
        · have hC02' : gC G 0 2 = 0 := eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc23 hc03) (by
            rw [hc13, zero_mul, map_zero, zero_mul, add_zero] at h04_011; exact h04_011)
          linear_combination h02_12 - hC02'
        · push Not at hc23
          have hc01 : c p01 ≠ 0 := fun h ↦ hc03 (by linear_combination hsum - h - hc02 - hc12 - hc13 - hc23)
          -- `c01 = -c03 ≠ 0`, `c02 = c12 = c13 = c23 = 0`!
          -- `(0, 1)` `[0, 1, 1]` gives `c01*c03*C02 = 0 => C02 = 0 => C12 = 0`!
          have h01_011 := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE hD ![0, 1, 1] rfl
            [] [[p03, p01]] [[p02, p01]] [] [] [[p01, p01]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
            hc02, h23, mul_zero] at h01_011
          have hC02' : gC G 0 2 = 0 := eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc03 hc01) h01_011
          linear_combination h02_12 - hC02'
    have h02 : gC G 0 2 = 0 := by linear_combination h02_12 - h12
    have h03 : gC G 0 3 = 0 := by
      by_cases hc01 : c p01 ≠ 0
      · exact hC03_kill (Or.inl ⟨hc01, hc03⟩)
      by_cases hc23 : c p23 ≠ 0
      · exact hC03_kill (Or.inr (Or.inr ⟨hc03, hc23⟩))
      by_cases hc02 : c p02 ≠ 0
      · have h13 := hC13_kill (Or.inr (Or.inr ⟨hc02, hc03⟩)); linear_combination h03_13 - h13
      by_cases hc13 : c p13 ≠ 0
      · rw [h02, mul_zero, zero_add] at h04_011
        exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc13 hc03) h04_011
      push Not at hc01 hc23 hc02 hc13
      have hc12 : c p12 ≠ 0 := fun h ↦ hc03 (by linear_combination hsum - hc01 - hc02 - h - hc13 - hc23)
      have h12_011 := lin_eq_k2_opt hMA (by decide : (1 : Fin 5) ≠ 2) (hvan 1 2 (by decide)) hE hD ![0, 1, 1] rfl
        [] [] [] [[p13, p12]] [[p12, p12]] [[p12, p12]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
        h12, h23, mul_zero] at h12_011
      have h13 : gC G 1 3 = 0 := eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc12 hc12) h12_011
      linear_combination h03_13 - h13
    have h13 : gC G 1 3 = 0 := by linear_combination h03_13 - h03
    exact hfinish h01 h02 h03 h12 h13 h23
  push Not at hc03
  -- Branch 2: `c03 = 0`, `c01 ≠ 0`
  by_cases hc01 : c p01 ≠ 0
  · have h01 := hC01_kill (Or.inl hc01)
    have h01_110 := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE hD ![1, 1, 0] rfl
      [[p02, p01]] [[p01, p01]] [] [[p01, p01]] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h01_101 := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE hD ![1, 0, 1] rfl
      [[p03, p01]] [] [[p01, p01]] [] [[p01, p01]] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h01_011 := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE hD ![0, 1, 1] rfl
      [] [[p03, p01]] [[p02, p01]] [] [] [[p01, p01]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
      hc03, h01, mul_zero] at h01_110 h01_101 h01_011
    have h02_12 : gC G 0 2 + gC G 1 2 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc01 hc01) (by linear_combination h01_110)
    have h03_13 : gC G 0 3 + gC G 1 3 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc01 hc01) (by linear_combination h01_101)
    by_cases hc02 : c p02 ≠ 0
    · left
      have h12 := hC12_kill (Or.inl hc02)
      have h02 := hC02_kill (Or.inl ⟨hc01, hc02⟩)
      have h20_011 := lin_eq_k2_opt hMA (by decide : (2 : Fin 5) ≠ 0) (hvan 2 0 (by decide)) hE hD ![0, 1, 1] rfl
        [] [] [] [[p03, p02]] [[p02, p02]] [[p02, p02]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
        hc03, h12, mul_zero] at h20_011
      have h13_23 : gC G 1 3 + gC G 2 3 = 0 :=
        eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc02 hc02) (by linear_combination h20_011)
      have h23 : gC G 2 3 = 0 := by
        by_cases hc13 : c p13 ≠ 0
        · exact hC23_kill (Or.inr (Or.inl hc13))
        by_cases hc23 : c p23 ≠ 0
        · exact hC23_kill (Or.inr (Or.inr hc23))
        push Not at hc13 hc23
        have h02_011 := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 2) (hvan 0 2 (by decide)) hE hD ![0, 1, 1] rfl
          [] [[p13, p02]] [[p12, p02]] [] [] [[p02, p02]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
          hc13, h02, mul_zero] at h02_011
        have h03_eq : gC G 0 3 = gC G 2 3 := by linear_combination h03_13 - h13_23
        rw [h03_eq] at h02_011
        have heq1 : C (c p12 + c p02) * gC G 2 3 = 0 :=
          eq_zero_of_C_mul_eq_zero_sc hc02 (by simp only [map_add, map_mul] at h02_011 ⊢; linear_combination h02_011)
        have hne_sum : c p12 + c p02 ≠ 0 := fun h ↦ hc01 (by linear_combination hsum - h - hc03 - hc13 - hc23)
        exact eq_zero_of_C_mul_eq_zero_sc hne_sum heq1
      have h13 : gC G 1 3 = 0 := by linear_combination h13_23 - h23
      have h03 : gC G 0 3 = 0 := by linear_combination h03_13 - h13
      exact hfinish h01 h02 h03 h12 h13 h23
    push Not at hc02
    have h23 : gC G 2 3 = 0 := by
      rw [hc02, zero_mul, map_zero, zero_mul, zero_add] at h01_011
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc01 hc01) h01_011
    by_cases hc12 : c p12 ≠ 0
    · left
      have h12 := hC12_kill (Or.inr (Or.inl hc12))
      have h02 : gC G 0 2 = 0 := by linear_combination h02_12 - h12
      have h12_011 := lin_eq_k2_opt hMA (by decide : (1 : Fin 5) ≠ 2) (hvan 1 2 (by decide)) hE hD ![0, 1, 1] rfl
        [] [] [] [[p13, p12]] [[p12, p12]] [[p12, p12]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
        h12, h23, mul_zero] at h12_011
      have h13 : gC G 1 3 = 0 := eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc12 hc12) h12_011
      have h03 : gC G 0 3 = 0 := by linear_combination h03_13 - h13
      exact hfinish h01 h02 h03 h12 h13 h23
    push Not at hc12
    by_cases hc13 : c p13 ≠ 0
    · left
      have h12 := hC12_kill (Or.inr (Or.inr hc13))
      have h02 : gC G 0 2 = 0 := by linear_combination h02_12 - h12
      have h14_011 := lin_eq_k2_opt hMA (by decide : (1 : Fin 5) ≠ 4) (hvan 1 4 (by decide)) hE hD ![0, 1, 1] rfl
        [] [] [] [[p23, p13]] [[p13, p13]] [[p13, p13]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
        h12, h23, mul_zero] at h14_011
      have h13 : gC G 1 3 = 0 := eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc13 hc13) h14_011
      have h03 : gC G 0 3 = 0 := by linear_combination h03_13 - h13
      exact hfinish h01 h02 h03 h12 h13 h23
    push Not at hc13
    -- THE SOLE EXCEPTIONAL RAY: `c02 = c03 = c12 = c13 = 0`, `c23 = -c01`, `c01 ≠ 0`!
    right
    have hc23_eq : c p23 = -c p01 := by linear_combination hsum - hc02 - hc03 - hc12 - hc13
    have hc23_ne : c p23 ≠ 0 := by rw [hc23_eq]; exact neg_ne_zero.mpr hc01
    have h34_101 := lin_eq_k2_opt hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) hE hD ![1, 0, 1] rfl
      [] [[p23, p23]] [[p23, p23]] [] [] [[p23, p03]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
      hc03, h23, mul_zero] at h34_101
    have h02_03 : gC G 0 2 + gC G 0 3 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc23_ne hc23_ne) (by linear_combination h34_101)
    have hC03 : gC G 0 3 = -gC G 0 2 := by linear_combination h02_03
    have hC12 : gC G 1 2 = -gC G 0 2 := by linear_combination h02_12
    have hC13 : gC G 1 3 = gC G 0 2 := by linear_combination h03_13 - h02_03
    -- Now use `lin_ge1_eq_zero` on `(0, 1)` `[0, 1, 0]` and `(3, 4)` `[1, 0, 0]` to prove `gC G 0 2` is constant!
    have hother : ∀ p : Pair4, p ≠ p01 → p ≠ p23 → c p = 0 := fun p h1 h2 ↦ by
      rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | exact absurd rfl h1 | exact absurd rfl h2
    have hz (k i : Fin 5) (q : Fin 4) := zStarC_linP0_two (by decide : p01 ≠ p23) hother hc23_eq k i q
    have hB2_rel : gB G 2 + C (c p01) * (X 0 - X 1) * gC G 0 2 = 0 := by
      have h := lin_ge1_eq_zero hMA (hvan 0 1 (by decide)) hE hD ![0, 1, 0] rfl
      dsimp only at h; rw [h01, h23, hC03, hC12, hC13] at h; simp only [zero_mul, zero_add, add_zero] at h
      have e0 : zStarC (linP0 c) 0 1 0 = C (c p01) * (X (Sum.inr 0) - X (Sum.inl 1)) := hz 0 1 0
      have e1 : zStarC (linP0 c) 0 1 1 = C (c p01) * (X (Sum.inr 0) - X (Sum.inl 0)) := hz 0 1 1
      have e2 : zStarC (linP0 c) 0 1 2 = C (c p01) * (X (Sum.inr 1) - X (Sum.inl 0)) := hz 0 1 2
      have e3 : zStarC (linP0 c) 0 1 3 = C (c p01) * (X (Sum.inr 2) - X (Sum.inl 0)) := hz 0 1 3
      rw [e0, e1, e2, e3] at h
      simp only [eCoeff_C_mul_2, eCoeff_C_mul] at h
      simp only [mul_assoc, eCoeff_mul_X_sub_X_inr_inl, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
      norm_num [Function.update] at h
      exact eq_zero_of_C_mul_eq_zero_sc hc01 (by linear_combination h)
    have hB0_rel : -gB G 0 + C (c p01) * (X 2 - X 3) * gC G 0 2 = 0 := by
      have h := lin_ge1_eq_zero hMA (hvan 3 4 (by decide)) hE hD ![1, 0, 0] rfl
      dsimp only at h; rw [h01, h23, hC03, hC12, hC13] at h; simp only [zero_mul, zero_add, add_zero] at h
      have e0 : zStarC (linP0 c) 3 4 0 = C (c p01) * (X (Sum.inl 3) - X (Sum.inr 0)) := hz 3 4 0
      have e1 : zStarC (linP0 c) 3 4 1 = C (c p01) * (X (Sum.inl 3) - X (Sum.inr 1)) := hz 3 4 1
      have e2 : zStarC (linP0 c) 3 4 2 = C (c p01) * (X (Sum.inl 3) - X (Sum.inr 2)) := hz 3 4 2
      have e3 : zStarC (linP0 c) 3 4 3 = C (c p01) * (X (Sum.inl 2) - X (Sum.inr 2)) := hz 3 4 3
      rw [e0, e1, e2, e3] at h
      simp only [eCoeff_C_mul_2, eCoeff_C_mul] at h
      simp only [mul_assoc, eCoeff_mul_X_sub_X_inl_inr, eCoeff_sub, eCoeff_X_inl, eCoeff_X_inr] at h
      norm_num [Function.update] at h
      exact eq_zero_of_C_mul_eq_zero_sc hc01 (by linear_combination h)
    have hma_B2 : ∀ q : Fin 4, (gB G 2).degreeOf q ≤ 1 := gCoeff_isMA hMA _
    have hma_B0 : ∀ q : Fin 4, (gB G 0).degreeOf q ≤ 1 := gCoeff_isMA hMA _
    have hdeg_C02 : ∀ q : Fin 4, (gC G 0 2).degreeOf q = 0 := by
      have hB2_eq : (X 0 - X 1) * (C (c p01) * gC G 0 2) = -gB G 2 := by linear_combination hB2_rel
      have hB2_eq' : (X 1 - X 0) * (C (c p01) * gC G 0 2) = gB G 2 := by linear_combination -hB2_rel
      have hB0_eq : (X 2 - X 3) * (C (c p01) * gC G 0 2) = gB G 0 := by linear_combination hB0_rel
      have hB0_eq' : (X 3 - X 2) * (C (c p01) * gC G 0 2) = -gB G 0 := by linear_combination -hB0_rel
      have hscale (q : Fin 4) : (C (c p01) * gC G 0 2).degreeOf q = (gC G 0 2).degreeOf q := by
        rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
        congr 1; ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, hc01]
      intro q; rw [← hscale q]; fin_cases q
      · exact degreeOf_eq_zero_of_mul_X_sub_X_le_one (by decide : (0 : Fin 4) ≠ 1)
          (by rw [hB2_eq, MvPolynomial.degreeOf_neg]; exact hma_B2 0)
      · exact degreeOf_eq_zero_of_mul_X_sub_X_le_one (by decide : (1 : Fin 4) ≠ 0)
          (by rw [hB2_eq']; exact hma_B2 1)
      · exact degreeOf_eq_zero_of_mul_X_sub_X_le_one (by decide : (2 : Fin 4) ≠ 3)
          (by rw [hB0_eq]; exact hma_B0 2)
      · exact degreeOf_eq_zero_of_mul_X_sub_X_le_one (by decide : (3 : Fin 4) ≠ 2)
          (by rw [hB0_eq', MvPolynomial.degreeOf_neg]; exact hma_B0 3)
    -- Therefore `gC G 0 2 = C (-μ)` with `μ = -(gC G 0 2).coeff 0`!
    let μ : K := -(gC G 0 2).coeff 0
    have hC02_const : gC G 0 2 = C (-μ) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp [μ]
      · have hex : ∃ q : Fin 4, m q ≠ 0 := by
          by_contra hall; push Not at hall; exact hm (Finsupp.ext hall)
        obtain ⟨q, hq⟩ := hex
        rw [coeff_C, ite_eq_right (Ne.symm hm)]
        by_contra hnz
        have hle := MvPolynomial.monomial_le_degreeOf q (MvPolynomial.mem_support_iff.mpr hnz)
        rw [hdeg_C02 q] at hle; omega
    refine ⟨hc02, hc03, hc12, hc13, hc23_eq, hc01, μ, ?_⟩
    -- Subtract `C μ * gExcLinear (c p01)` and kill via `lin_kill_k1_k0`!
    let G' := G - C μ * gExcLinear (c p01)
    have hMA' : IsMA G' := by
      intro u
      refine (MvPolynomial.degreeOf_sub_le u _ _).trans (max_le (hMA u) ?_)
      exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (gExcLinear_isMA (c p01) u)
    have hvan' : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap (linP0 c) k i) G' = 0 := fun k i hki ↦ by
      simp only [G', eval₂_sub, eval₂_mul, eval₂_C, hvan k i hki,
        eval₂_starCMap_gExcLinear hc02 hc03 hc12 hc13 hc23_eq k i hki, mul_zero, sub_self]
    have hgc_sub' (S : Fin 4 → Bool) : gCoeff G' S = gCoeff G S - C μ * gCoeff (gExcLinear (c p01)) S := by
      ext ms; simp [G', coeff_gCoeff, AddMonoidAlgebra.coeff_sub, MvPolynomial.coeff_C_mul]
    obtain ⟨hEe, hDe, hC01e, hC02e, hC03e, hC12e, hC13e, hC23e⟩ := gCoeff_gExcLinear (c p01)
    have hE' : gE G' = 0 := by unfold gE; rw [hgc_sub']; change gE G - C μ * gE _ = 0; rw [hE, hEe]; ring
    have hD' : ∀ q : Fin 4, gD G' q = 0 := fun q ↦ by
      unfold gD; rw [hgc_sub']; change gD G q - C μ * gD _ q = 0; rw [hD q, hDe q]; ring
    have hC' : ∀ a b : Fin 4, a < b → gC G' a b = 0 := fun a b hab ↦ by
      unfold gC; rw [hgc_sub']; change gC G a b - C μ * gC _ a b = 0
      fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
      · change gC G 0 1 - C μ * gC _ 0 1 = 0; rw [h01, hC01e]; ring
      · change gC G 0 2 - C μ * gC _ 0 2 = 0; rw [hC02_const, hC02e, map_neg]; ring
      · change gC G 0 3 - C μ * gC _ 0 3 = 0; rw [hC03, hC02_const, hC03e, map_neg]; ring
      · change gC G 1 2 - C μ * gC _ 1 2 = 0; rw [hC12, hC02_const, hC12e, map_neg]; ring
      · change gC G 1 3 - C μ * gC _ 1 3 = 0; rw [hC13, hC02_const, hC13e, map_neg]; ring
      · change gC G 2 3 - C μ * gC _ 2 3 = 0; rw [h23, hC23e]; ring
    have hG'0 := lin_kill_k1_k0 hsum hne hMA' hvan' hE' hD' hC'
    exact sub_eq_zero.mp hG'0
  push Not at hc01
  -- Branch 3: `c01 = c03 = 0`, `c23 ≠ 0`
  by_cases hc23 : c p23 ≠ 0
  · left
    have h23 := hC23_kill (Or.inr (Or.inr hc23))
    have h34_110 := lin_eq_k2_opt hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) hE hD ![1, 1, 0] rfl
      [[p23, p23]] [] [[p23, p13]] [] [[p23, p03]] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h34_101 := lin_eq_k2_opt hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) hE hD ![1, 0, 1] rfl
      [] [[p23, p23]] [[p23, p23]] [] [] [[p23, p03]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h34_011 := lin_eq_k2_opt hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) hE hD ![0, 1, 1] rfl
      [] [] [] [[p23, p23]] [[p23, p23]] [[p23, p13]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
      hc03, h23, mul_zero] at h34_110 h34_101 h34_011
    have h02_03 : gC G 0 2 + gC G 0 3 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc23 hc23) (by linear_combination h34_101)
    have h12_13 : gC G 1 2 + gC G 1 3 = 0 :=
      eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc23 hc23) (by linear_combination h34_011)
    by_cases hc13 : c p13 ≠ 0
    · have h12 := hC12_kill (Or.inr (Or.inr hc13))
      have h13 := hC13_kill (Or.inr (Or.inl ⟨hc13, hc23⟩))
      have h24_110 := lin_eq_k2_opt hMA (by decide : (2 : Fin 5) ≠ 4) (hvan 2 4 (by decide)) hE hD ![1, 1, 0] rfl
        [[p13, p13]] [[p13, p13]] [] [[p13, p03]] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
        hc03, h12, mul_zero] at h24_110
      have h01_02 : gC G 0 1 + gC G 0 2 = 0 :=
        eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc13 hc13) (by linear_combination h24_110)
      have h01 : gC G 0 1 = 0 := by
        by_cases hc02 : c p02 ≠ 0
        · exact hC01_kill (Or.inr (Or.inl hc02))
        push Not at hc02
        have h03_eq : gC G 0 3 = gC G 0 1 := by linear_combination h02_03 - h01_02
        by_cases hc12 : c p12 ≠ 0
        · rw [h03_eq] at h34_110
          have h1 : C (c p23 + c p13) * gC G 0 1 = 0 :=
            eq_zero_of_C_mul_eq_zero_sc hc23 (by simp only [map_add, map_mul] at h34_110 ⊢; linear_combination h34_110)
          have hne_s : c p23 + c p13 ≠ 0 := fun h ↦ hc12 (by linear_combination hsum - hc01 - hc02 - hc03 - h)
          exact eq_zero_of_C_mul_eq_zero_sc hne_s h1
        push Not at hc12
        have h42_110 := lin_eq_k2_opt hMA (by decide : (4 : Fin 5) ≠ 2) (hvan 4 2 (by decide)) hE hD ![1, 1, 0] rfl
          [[p13, p13]] [] [[p13, p12]] [] [[p13, p02]] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
          hc12, hc02, mul_zero] at h42_110
        exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc13 hc13) h42_110
      have h02 : gC G 0 2 = 0 := by linear_combination h01_02 - h01
      have h03 : gC G 0 3 = 0 := by linear_combination h02_03 - h02
      exact hfinish h01 h02 h03 h12 h13 h23
    push Not at hc13
    have h01 : gC G 0 1 = 0 := by
      rw [hc13, mul_zero, map_zero, zero_mul, add_zero] at h34_110
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc23 hc23) h34_110
    by_cases hc12 : c p12 ≠ 0
    · have h12 := hC12_kill (Or.inr (Or.inl hc12))
      have h13 : gC G 1 3 = 0 := by linear_combination h12_13 - h12
      have h23_110 := lin_eq_k2_opt hMA (by decide : (2 : Fin 5) ≠ 3) (hvan 2 3 (by decide)) hE hD ![1, 1, 0] rfl
        [[p12, p12]] [[p12, p12]] [] [[p12, p02]] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
        h01, h12, mul_zero] at h23_110
      have h02 : gC G 0 2 = 0 := eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc12 hc12) h23_110
      have h03 : gC G 0 3 = 0 := by linear_combination h02_03 - h02
      exact hfinish h01 h02 h03 h12 h13 h23
    push Not at hc12
    have hc02 : c p02 ≠ 0 := fun h ↦ hc23 (by linear_combination hsum - hc01 - h - hc03 - hc12 - hc13)
    have h12 := hC12_kill (Or.inl hc02)
    have h13 : gC G 1 3 = 0 := by linear_combination h12_13 - h12
    have h30_110 := lin_eq_k2_opt hMA (by decide : (3 : Fin 5) ≠ 0) (hvan 3 0 (by decide)) hE hD ![1, 1, 0] rfl
      [[p02, p02]] [[p02, p02]] [] [[p02, p01]] [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
      h01, h12, mul_zero] at h30_110
    have h02 : gC G 0 2 = 0 := eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc02 hc02) h30_110
    have h03 : gC G 0 3 = 0 := by linear_combination h02_03 - h02
    exact hfinish h01 h02 h03 h12 h13 h23
  push Not at hc23
  -- Branch 4: `c01 = c03 = c23 = 0`, so `c02 + c12 + c13 = 0`!
  left
  by_cases hc13 : c p13 = 0
  · have hc02 : c p02 ≠ 0 := fun h ↦ by
      have hc12 : c p12 = 0 := by linear_combination hsum - hc01 - h - hc03 - hc13 - hc23
      obtain ⟨p, hp⟩ := hne
      rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hp (by assumption)
    exact lin_kill_y02_y12 hc01 hc03 hc13 hc23 hc02
      (by linear_combination hsum - hc01 - hc03 - hc13 - hc23) hMA hvan hE (hD 0) (hD 1) (hD 3)
  by_cases hc02 : c p02 = 0
  · have hc12 : c p12 ≠ 0 := fun h ↦ hc13 (by linear_combination hsum - hc01 - hc02 - hc03 - h - hc23)
    exact lin_kill_y12_y13 hc01 hc02 hc03 hc23 hc12
      (by linear_combination hsum - hc01 - hc02 - hc03 - hc23) hMA hvan hE (hD 0) (hD 2) (hD 3)
  -- Now `c02 ≠ 0` AND `c13 ≠ 0`!
  have h01 := hC01_kill (Or.inr (Or.inl hc02))
  have h12 := hC12_kill (Or.inl hc02)
  have h23 := hC23_kill (Or.inr (Or.inl hc13))
  have h03 := hC03_kill (Or.inr (Or.inl ⟨hc02, hc13⟩))
  by_cases hc12 : c p12 ≠ 0
  · exact hfinish h01 (hC02_kill (Or.inr (Or.inl ⟨hc02, hc12⟩))) h03 h12
      (hC13_kill (Or.inl ⟨hc12, hc13⟩)) h23
  push Not at hc12
  have h02_011 := lin_eq_k2_opt hMA (by decide : (0 : Fin 5) ≠ 2) (hvan 0 2 (by decide)) hE hD ![0, 1, 1] rfl
    [] [[p13, p02]] [[p12, p02]] [] [] [[p02, p02]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20_011 := lin_eq_k2_opt hMA (by decide : (2 : Fin 5) ≠ 0) (hvan 2 0 (by decide)) hE hD ![0, 1, 1] rfl
    [] [] [] [[p03, p02]] [[p02, p02]] [[p02, p02]] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul,
    hc03, h03, h12, h23, mul_zero] at h02_011 h20_011
  have h02 : gC G 0 2 = 0 := eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc13 hc02) h02_011
  have h13 : gC G 1 3 = 0 := eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc02 hc02) h20_011
  exact hfinish h01 h02 h03 h12 h13 h23

/-- Master Section 2 Theorem (`star_c_class_linear`): for ANY nonzero linear `P₀ = linP0 c` with `∑ c = 0`,
if multiaffine `G` vanishes on ALL 20 `{starEdge5 k = c}` restrictions, then EITHER `G = 0`, OR
`P₀` is a nonzero multiple of `X p01 - X p23` and `G = C μ * gExcLinear (c p01)`! -/
theorem star_c_class_linear [CharZero K] {c : Pair4 → K}
    (hsum : c p01 + c p02 + c p03 + c p12 + c p13 + c p23 = 0)
    (hne : ∃ p : Pair4, c p ≠ 0)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap (linP0 c) k i) G = 0) :
    G = 0 ∨ (c p02 = 0 ∧ c p03 = 0 ∧ c p12 = 0 ∧ c p13 = 0 ∧ c p23 = -c p01 ∧ c p01 ≠ 0 ∧
      ∃ μ : K, G = C μ * gExcLinear (c p01)) := by
  have hp6_all : ∀ p : Pair4, p = p01 ∨ p = p02 ∨ p = p03 ∨ p = p12 ∨ p = p13 ∨ p = p23 := by decide
  have hE : gE G = 0 := lin_kill_k4 hsum hne hMA hvan
  -- Step 2.2 (`k = 3`): first kill `gD G 0 = 0` and `gD G 3 = 0` unconditionally!
  have hD0 : gD G 0 = 0 := by
    by_cases h12 : c p12 ≠ 0
    · have h := lin_eq_k3_opt hMA (by decide : (1 : Fin 5) ≠ 2) (hvan 1 2 (by decide)) hE ![0, 2, 1] rfl
        [[p12, p12, p12]] [] [] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h12 (mul_ne_zero h12 h12)) h
    by_cases h13 : c p13 ≠ 0
    · have h := lin_eq_k3_opt hMA (by decide : (1 : Fin 5) ≠ 4) (hvan 1 4 (by decide)) hE ![0, 2, 1] rfl
        [[p13, p13, p13]] [] [] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h13 (mul_ne_zero h13 h13)) h
    by_cases h02 : c p02 ≠ 0
    · have h := lin_eq_k3_opt hMA (by decide : (2 : Fin 5) ≠ 0) (hvan 2 0 (by decide)) hE ![0, 2, 1] rfl
        [[p02, p02, p02]] [] [] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h02 (mul_ne_zero h02 h02)) h
    by_cases h23 : c p23 ≠ 0
    · have h := lin_eq_k3_opt hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) hE ![0, 1, 2] rfl
        [[p23, p23, p23]] [] [] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h23 (mul_ne_zero h23 h23)) h
    by_cases h03 : c p03 ≠ 0
    · have h := lin_eq_k3_opt hMA (by decide : (4 : Fin 5) ≠ 0) (hvan 4 0 (by decide)) hE ![0, 1, 2] rfl
        [[p03, p03, p03]] [] [] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h03 (mul_ne_zero h03 h03)) h
    push Not at h12 h13 h02 h23 h03
    exfalso; obtain ⟨p, hp⟩ := hne
    have h01 : c p01 = 0 := by linear_combination hsum - h02 - h03 - h12 - h13 - h23
    rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hp (by assumption)
  have hD3 : gD G 3 = 0 := by
    by_cases h01 : c p01 ≠ 0
    · have h := lin_eq_k3_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE ![2, 1, 0] rfl
        [] [] [] [[p01, p01, p01]] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h01 (mul_ne_zero h01 h01)) h
    by_cases h02 : c p02 ≠ 0
    · have h := lin_eq_k3_opt hMA (by decide : (0 : Fin 5) ≠ 3) (hvan 0 3 (by decide)) hE ![2, 1, 0] rfl
        [] [] [] [[p02, p02, p02]] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h02 (mul_ne_zero h02 h02)) h
    by_cases h03 : c p03 ≠ 0
    · have h := lin_eq_k3_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) hE ![2, 1, 0] rfl
        [] [] [] [[p03, p03, p03]] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h03 (mul_ne_zero h03 h03)) h
    by_cases h12 : c p12 ≠ 0
    · have h := lin_eq_k3_opt hMA (by decide : (2 : Fin 5) ≠ 3) (hvan 2 3 (by decide)) hE ![1, 2, 0] rfl
        [] [] [] [[p12, p12, p12]] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h12 (mul_ne_zero h12 h12)) h
    by_cases h13 : c p13 ≠ 0
    · have h := lin_eq_k3_opt hMA (by decide : (2 : Fin 5) ≠ 4) (hvan 2 4 (by decide)) hE ![1, 2, 0] rfl
        [] [] [] [[p13, p13, p13]] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero h13 (mul_ne_zero h13 h13)) h
    push Not at h01 h02 h03 h12 h13
    exfalso; obtain ⟨p, hp⟩ := hne
    have h23 : c p23 = 0 := by linear_combination hsum - h01 - h02 - h03 - h12 - h13
    rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hp (by assumption)
  -- Now finish `gD G 1 = 0` and `gD G 2 = 0` and dispatch to `hAfterD` (or `lin_kill_y02_y12`/`lin_kill_y12_y13`)!
  by_cases hc03 : c p03 ≠ 0
  · have hD1 : gD G 1 = 0 := by
      have h := lin_eq_k3_opt hMA (by decide : (4 : Fin 5) ≠ 0) (hvan 4 0 (by decide)) hE ![1, 0, 2] rfl
        [] [[p03, p03, p03]] [] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc03 (mul_ne_zero hc03 hc03)) h
    have hD2 : gD G 2 = 0 := by
      have h := lin_eq_k3_opt hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) hE ![2, 0, 1] rfl
        [] [] [[p03, p03, p03]] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc03 (mul_ne_zero hc03 hc03)) h
    exact star_c_class_linear_afterD hsum hne hMA hvan hE fun q ↦ by fin_cases q <;> assumption
  push Not at hc03
  by_cases hc01 : c p01 ≠ 0
  · have hD2 : gD G 2 = 0 := by
      have h := lin_eq_k3_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE ![2, 0, 1] rfl
        [] [] [[p01, p01, p01]] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc01 (mul_ne_zero hc01 hc01)) h
    have hD1 : gD G 1 = 0 := by
      have h := lin_eq_k3_opt hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) hE ![1, 1, 1] rfl
        [[p01, p01, p01]] [[p01, p01, p01]] [[p02, p01, p01]] [[p03, p01, p01]]
        (by decide) (by decide) (by decide) (by decide)
      rw [hD0, hD2, hD3] at h
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, mul_zero] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc01 (mul_ne_zero hc01 hc01)) h
    exact star_c_class_linear_afterD hsum hne hMA hvan hE fun q ↦ by fin_cases q <;> assumption
  push Not at hc01
  by_cases hc23 : c p23 ≠ 0
  · have hD1 : gD G 1 = 0 := by
      have h := lin_eq_k3_opt hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) hE ![1, 0, 2] rfl
        [] [[p23, p23, p23]] [] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc23 (mul_ne_zero hc23 hc23)) h
    have hD2 : gD G 2 = 0 := by
      have h := lin_eq_k3_opt hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) hE ![1, 1, 1] rfl
        [[p23, p23, p03]] [[p23, p23, p13]] [[p23, p23, p23]] [[p23, p23, p23]]
        (by decide) (by decide) (by decide) (by decide)
      rw [hD0, hD1, hD3] at h
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, mul_zero] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc23 (mul_ne_zero hc23 hc23)) h
    exact star_c_class_linear_afterD hsum hne hMA hvan hE fun q ↦ by fin_cases q <;> assumption
  push Not at hc23
  -- Now `c01 = c03 = c23 = 0`, so `c02 + c12 + c13 = 0`!
  by_cases hc13 : c p13 = 0
  · left
    have hc02 : c p02 ≠ 0 := fun h ↦ by
      have hc12 : c p12 = 0 := by linear_combination hsum - hc01 - h - hc03 - hc13 - hc23
      obtain ⟨p, hp⟩ := hne
      rcases hp6_all p with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hp (by assumption)
    have hc12_eq : c p12 = -c p02 := by linear_combination hsum - hc01 - hc03 - hc13 - hc23
    have hc12_ne : c p12 ≠ 0 := by rw [hc12_eq]; exact neg_ne_zero.mpr hc02
    have hD1 : gD G 1 = 0 := by
      have h := lin_eq_k3_opt hMA (by decide : (0 : Fin 5) ≠ 2) (hvan 0 2 (by decide)) hE ![0, 2, 1] rfl
        [] [[p12, p02, p02]] [] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc12_ne (mul_ne_zero hc02 hc02)) h
    exact lin_kill_y02_y12 hc01 hc03 hc13 hc23 hc02 hc12_eq hMA hvan hE hD0 hD1 hD3
  by_cases hc02 : c p02 = 0
  · left
    have hc12 : c p12 ≠ 0 := fun h ↦ hc13 (by linear_combination hsum - hc01 - hc02 - hc03 - h - hc23)
    have hc13_eq : c p13 = -c p12 := by linear_combination hsum - hc01 - hc02 - hc03 - hc23
    have hD2 : gD G 2 = 0 := by
      have h := lin_eq_k3_opt hMA (by decide : (4 : Fin 5) ≠ 2) (hvan 4 2 (by decide)) hE ![1, 2, 0] rfl
        [] [] [[p13, p13, p12]] [] (by decide) (by decide) (by decide) (by decide)
      simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
      exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc13 (mul_ne_zero hc13 hc12)) h
    exact lin_kill_y12_y13 hc01 hc02 hc03 hc23 hc12 hc13_eq hMA hvan hE hD0 hD2 hD3
  -- Both `c02 ≠ 0` and `c13 ≠ 0`: kill `D1` and `D2` directly!
  have hD1 : gD G 1 = 0 := by
    have h := lin_eq_k3_opt hMA (by decide : (0 : Fin 5) ≠ 2) (hvan 0 2 (by decide)) hE ![0, 1, 2] rfl
      [] [[p13, p02, p02]] [] [] (by decide) (by decide) (by decide) (by decide)
    simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
    exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc13 (mul_ne_zero hc02 hc02)) h
  have hD2 : gD G 2 = 0 := by
    have h := lin_eq_k3_opt hMA (by decide : (1 : Fin 5) ≠ 3) (hvan 1 3 (by decide)) hE ![2, 0, 1] rfl
      [] [] [[p02, p02, p13]] [] (by decide) (by decide) (by decide) (by decide)
    simp only [evalPairList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
    exact eq_zero_of_C_mul_eq_zero_sc (mul_ne_zero hc02 (mul_ne_zero hc02 hc13)) h
  exact star_c_class_linear_afterD hsum hne hMA hvan hE fun q ↦ by fin_cases q <;> assumption

end LinearStarC

end IntegrableSystems.BHCC.GlobalO1Branch2W2
