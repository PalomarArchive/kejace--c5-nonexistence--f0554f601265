module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2BotTopDisc

/-!
# World II `|N| = 0` Layer 3 Peel (`World2N0Layer3.lean`)

This module proves the **Layer 3 Peel** for `|N| = 0` in arbitrary degree `d ≤ 16` over any field `K`
of characteristic zero:
for any `Q : MvPolynomial (Vertex 4) K` in the `|N| = 0` translated normal form
(`IsMultiAffine Q`, `Consistent5 (polyFn Q)`, `allDegBeta Q = 0`, `allDegDelta Q = 0`,
`splitRegPoly Q ≠ 0`, `∀ v ≠ top4V, clearedGradY Q v = 0`), writing `B_top := killVarBT top4V Q`:
1. **Pure `K_5` Edge-Algebra Closure for `k₃ = 2` (`k3_quad_eq_zero`):**
   Any multiaffine weighted-homogeneous `F(V_6, W_4)` (`wt(V) = 1, wt(W) = 2`, total degree `≥ 2`)
   whose evaluation on `upper_i` is independent of `i : Fin 5` for a nonzero translation-invariant
   quadratic form `G₂(u) = c₁ (u₀ - u₁)(u₂ - u₃) + c₂ (u₀ - u₂)(u₁ - u₃)` MUST vanish identically.
   Proof: differentiate w.r.t. the `r_max` star-`i` edges matching a top `W`-monomial `T₀`, yielding
   `deg_{star_a}(RHS) ≥ r_max > r_max - 1 ≥ deg_{star_a}(LHS)`.
2. **Pure `K_5` Edge-Algebra Closure for `k₃ = 1` (`k3_lin_eq_zero`):**
   Any multiaffine homogeneous `F(V_6, W_4)` of degree `m ≥ 2` whose evaluation on `upper_i` is
   independent of `i : Fin 5` for a nonzero zero-sum linear form `∑ a_q u_q` (and satisfying
   `∑_v ∂_v ∂_{W_q} F = 0` when `m = 2`, from differentiating `clearedGradY Q (lagW3 q) = 0` w.r.t.
   `x₃`) MUST vanish identically.
3. **Layer 3 Peel (`layer3_peel_P1` and `layer3_peel_P2`):**
   - **(P1):** `B_top(x₀, x₁, x₂, w₃) = 0` identically for all `x₀, x₁, x₂ : K` and `w₃ : Fin 4 → K`.
   - **(P2):** `B_top(x₀, x₁, w₂, 0) = 0` identically for all `x₀, x₁ : K` and `w₂ : Pair4 → K`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revVertex revDirPoly revVertex_lagW3)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ## 1. `K_5` Edge & Slot Combinatorics and `Var10` Polynomial Infrastructure -/

section K5EdgeAlgebra

/-- Unordered edges of `K_5`, represented canonically as pairs `(a, b)` with `a < b`. -/
abbrev Edge5 := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- Unordered pairs of `Fin 4`, represented canonically as `(p, q)` with `p < q` (6 elements,
indexing the 6 weight-2 vertices of a 4-cube via their two `false` coordinates). -/
abbrev Pair4 := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- The 10 upper-face variables `(V_6, W_4) = Pair4 ⊕ Fin 4`. -/
abbrev Var10 := Pair4 ⊕ Fin 4

/-- Canonical edge of `K_5` joining distinct vertices `a ≠ b`. -/
def mkEdge5 (a b : Fin 5) (h : a ≠ b) : Edge5 :=
  if hlt : a < b then ⟨(a, b), hlt⟩
  else ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩

theorem mkEdge5_symm {a b : Fin 5} (h : a ≠ b) : mkEdge5 a b h = mkEdge5 b a (Ne.symm h) := by
  unfold mkEdge5
  by_cases h1 : a < b
  · have h2 : ¬ b < a := not_lt.mpr (le_of_lt h1)
    simp [h1, h2]
  · have h2 : b < a := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h)
    simp [h1, h2]

/-- Canonical pair of `Fin 4` from `p ≠ q`. -/
def mkPair4 (p q : Fin 4) (h : p ≠ q) : Pair4 :=
  if hlt : p < q then ⟨(p, q), hlt⟩
  else ⟨(q, p), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩

theorem mkPair4_symm {p q : Fin 4} (h : p ≠ q) : mkPair4 p q h = mkPair4 q p (Ne.symm h) := by
  unfold mkPair4
  by_cases h1 : p < q
  · have h2 : ¬ q < p := not_lt.mpr (le_of_lt h1)
    simp [h1, h2]
  · have h2 : q < p := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h)
    simp [h1, h2]

/-- The unique `q : Fin 4` such that `i.succAbove q = j` (for `i ≠ j` in `Fin 5`). -/
def slot5 (i j : Fin 5) : Fin 4 :=
  if h : j.val < i.val then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by
    have := j.isLt; have := i.isLt
    by_cases hij : j.val = 0
    · omega
    · omega⟩

theorem succAbove_slot5 {i j : Fin 5} (h : j ≠ i) : i.succAbove (slot5 i j) = j := by
  revert i j h; decide

theorem slot5_succAbove (i : Fin 5) (q : Fin 4) : slot5 i (i.succAbove q) = q := by
  revert i q; decide

theorem edge_of_pair4_lt (i : Fin 5) (e : Pair4) :
    i.succAbove e.val.1 < i.succAbove e.val.2 :=
  (Fin.succAbove_lt_succAbove_iff).mpr e.property

/-- Edge of `K_5` placed in `V`-slot `e : Pair4` of `upper_i`. -/
def upEdge5 (i : Fin 5) (e : Pair4) : Edge5 :=
  ⟨(i.succAbove e.val.1, i.succAbove e.val.2), edge_of_pair4_lt i e⟩

/-- Whether an edge `ed : Edge5` is incident to vertex `a : Fin 5` (i.e. in `star_a`). -/
def inStar5 (a : Fin 5) (ed : Edge5) : Bool :=
  decide (ed.val.1 = a ∨ ed.val.2 = a)

/-- The star edge joining `a` and `a.succAbove q`. -/
def starEdge5 (a : Fin 5) (q : Fin 4) : Edge5 :=
  mkEdge5 a (a.succAbove q) (Ne.symm (Fin.succAbove_ne a q))

theorem inStar5_starEdge5 (a : Fin 5) (q : Fin 4) : inStar5 a (starEdge5 a q) = true := by
  revert a q; decide

theorem inStar5_upEdge5_self (i : Fin 5) (e : Pair4) : inStar5 i (upEdge5 i e) = false := by
  revert i e; decide

theorem starEdge5_ne_upEdge5 (i : Fin 5) (q : Fin 4) (e : Pair4) :
    starEdge5 i q ≠ upEdge5 i e := by
  revert i q e; decide

theorem starEdge5_injective (i : Fin 5) : Function.Injective (starEdge5 i) := by
  intro q₁ q₂ h; revert i q₁ q₂ h; decide

theorem upEdge5_injective (i : Fin 5) : Function.Injective (upEdge5 i) := by
  intro e₁ e₂ h; revert i e₁ e₂ h; decide

theorem starEdge5_eq_mkEdge5 {i j : Fin 5} (hij : i ≠ j) :
    starEdge5 i (slot5 i j) = mkEdge5 i j hij := by
  revert i j hij; decide

/-- The weight-2 vertex of a 4-cube with `false` at `e.val.1` and `e.val.2` and `true` elsewhere. -/
def pair4ToVertex (e : Pair4) : Vertex 4 :=
  fun m ↦ decide (m ≠ e.val.1 ∧ m ≠ e.val.2)

/-- The weight-3 vertex of a 5-cube with `false` at `ed.val.1` and `ed.val.2` and `true` elsewhere. -/
def edge5ToInit (ed : Edge5) : Cube.InitialVertex 4 :=
  ⟨fun m ↦ decide (m ≠ ed.val.1 ∧ m ≠ ed.val.2), by
    revert ed; decide⟩

theorem insertNth_false_lagW3_eq_edge5 (j : Fin 5) (q : Fin 4) :
    (Fin.insertNth j false (lagW3 q) : Vertex 5) = (edge5ToInit (starEdge5 j q)).val := by
  revert j q; decide

theorem insertNth_true_pair4_eq_edge5 (i : Fin 5) (e : Pair4) :
    (Fin.insertNth i true (pair4ToVertex e) : Vertex 5) = (edge5ToInit (upEdge5 i e)).val := by
  revert i e; decide

theorem weight_pair4ToVertex (e : Pair4) : weight (pair4ToVertex e) = 2 := by
  revert e; decide

theorem pair4ToVertex_injective : Function.Injective pair4ToVertex := by
  intro e₁ e₂ h; revert e₁ e₂ h; decide

theorem edge5ToInit_injective : Function.Injective edge5ToInit := by
  intro e₁ e₂ h
  have hv : (edge5ToInit e₁).val = (edge5ToInit e₂).val := congrArg Subtype.val h
  revert e₁ e₂ hv; decide

theorem exists_pair4_of_weight_two (v : Vertex 4) (h : weight v = 2) :
    ∃ e : Pair4, pair4ToVertex e = v := by
  revert v h; decide

theorem exists_edge5_of_weight_three (M : Cube.InitialVertex 4) (h : weight M.val = 3) :
    ∃ ed : Edge5, edge5ToInit ed = M := by
  obtain ⟨v, hv⟩ := M
  suffices ∀ (v : Vertex 5) (h3 : weight v = 3), ∃ ed : Edge5, (edge5ToInit ed).val = v by
    obtain ⟨ed, hed⟩ := this v h
    exact ⟨ed, Subtype.ext hed⟩
  decide

/-! ### Multiaffine & Star-Degree Polynomial Helpers -/

section PolyHelpers

variable {K : Type*} [Field K]

/-- Multiaffine predicate on an arbitrary variable type `σ`. -/
def IsMA {σ : Type*} (F : MvPolynomial σ K) : Prop :=
  ∀ v : σ, F.degreeOf v ≤ 1

theorem isMA_zero {σ : Type*} : IsMA (0 : MvPolynomial σ K) := fun v ↦ by simp

theorem isMA_pderiv {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} (h : IsMA F) (v : σ) :
    IsMA (pderiv v F) := by
  intro w
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hpm : m + Finsupp.single v 1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hle := (monomial_le_degreeOf w hpm).trans (h w)
  have : m w ≤ (m + Finsupp.single v 1 : σ →₀ ℕ) w := by rw [Finsupp.add_apply]; omega
  omega

theorem rename_eq_eval₂ {σ τ : Type*} (f : σ → τ) (P : MvPolynomial σ K) :
    rename f P = eval₂ C (fun v ↦ X (f v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

theorem pderiv_X_self {σ : Type*} [DecidableEq σ] (v : σ) :
    pderiv v (X v : MvPolynomial σ K) = 1 := by
  rw [pderiv_X, Pi.single_eq_same]

theorem pderiv_X_of_ne {σ : Type*} [DecidableEq σ] {v w : σ} (h : v ≠ w) :
    pderiv v (X w : MvPolynomial σ K) = 0 := by
  rw [pderiv_X, Pi.single_eq_of_ne h.symm]

private theorem mapDomain_apply_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (m : α →₀ ℕ) (a : α) :
    Finsupp.mapDomain f m (f a) = m a := by
  classical
  rw [Finsupp.mapDomain_apply]
  unfold Finsupp.sum
  by_cases ha : a ∈ m.support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [show f b ≠ f a from fun h ↦ hba (hf h)]
    · intro h; exact absurd ha h
  · rw [Finsupp.notMem_support_iff.mp ha]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
    simp [show f b ≠ f a from fun h ↦ hba (hf h)]

theorem pderiv_pderiv_self_eq_zero_of_isMA {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} (h : IsMA F) (v : σ) :
    pderiv v (pderiv v F) = 0 := by
  classical
  ext m
  rw [coeff_pderiv, coeff_pderiv, MvPolynomial.coeff_zero]
  by_cases h0 : F.coeff (m + Finsupp.single v 1 + Finsupp.single v 1) = 0
  · simp [h0]
  · exfalso
    have hmem : m + Finsupp.single v 1 + Finsupp.single v 1 ∈ F.support := mem_support_iff.mpr h0
    have hle := (monomial_le_degreeOf v hmem).trans (h v)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega

theorem degreeOf_pderiv_self_eq_zero_of_isMA {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} (h : IsMA F) (v : σ) :
    (pderiv v F).degreeOf v = 0 := by
  classical
  rw [degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
  have hne := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hpm : m + Finsupp.single v 1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hle := (monomial_le_degreeOf v hpm).trans (h v)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega

theorem pderiv_comm_n0 {σ : Type*} [DecidableEq σ] (u v : σ) (F : MvPolynomial σ K) :
    pderiv u (pderiv v F) = pderiv v (pderiv u F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w ih =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, ih, Pi.single_apply]
    split_ifs <;> simp_all <;> ring

/-- Exact chain rule for `pderiv w (eval₂ C f F)`! -/
theorem pderiv_eval₂_C {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ K) (F : MvPolynomial σ K) (w : τ) :
    pderiv w (eval₂ C f F) =
      ∑ v : σ, eval₂ C f (pderiv v F) * pderiv w (f v) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [eval₂_add, map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p u ih =>
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have hsum :
        ∑ v : σ, eval₂ C f (pderiv v (p * X u)) * pderiv w (f v) =
          (∑ v : σ, f u * (eval₂ C f (pderiv v p) * pderiv w (f v))) +
          eval₂ C f p * pderiv w (f u) := by
      have hterm (v : σ) :
          eval₂ C f (pderiv v (p * X u)) * pderiv w (f v) =
            f u * (eval₂ C f (pderiv v p) * pderiv w (f v)) +
            if v = u then eval₂ C f p * pderiv w (f u) else 0 := by
        rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul,
          eval₂_mul, eval₂_X]
        by_cases hvu : v = u
        · subst hvu; simp; ring
        · simp [Pi.single_eq_of_ne (Ne.symm hvu), hvu]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq' Finset.univ u]
      simp
    rw [hsum, add_comm]

theorem degreeOf_eq_zero_of_pderiv_eq_zero [CharZero K] {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {v : σ} (h : pderiv v F = 0) :
    F.degreeOf v = 0 := by
  classical
  rw [degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
  by_contra hpos
  have hpos' : 0 < m v := Nat.pos_of_ne_zero (by omega)
  let m' : σ →₀ ℕ := m - Finsupp.single v 1
  have hm' : m' + Finsupp.single v 1 = m := by
    ext w
    simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hvw
    · subst hvw; omega
    · omega
  have h0 := congrArg (fun Q : MvPolynomial σ K ↦ Q.coeff m') h
  rw [coeff_pderiv, MvPolynomial.coeff_zero, hm'] at h0
  have hne : (m v : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff0 : F.coeff m = 0 := by
    have : (m' v + 1 : ℕ) = m v := by
      have := congrArg (fun g : σ →₀ ℕ ↦ g v) hm'
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      exact this
    have hcast : ((m' v : K) + 1) = (m v : K) := by rw [← this]; push_cast; rfl
    rw [hcast] at h0
    exact (mul_eq_zero.mp h0).resolve_right hne
  exact mem_support_iff.mp hm hcoeff0

theorem pderiv_eq_zero_of_degreeOf_eq_zero {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {v : σ} (h : F.degreeOf v = 0) :
    pderiv v F = 0 := by
  classical
  ext m
  rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_cases h0 : F.coeff (m + Finsupp.single v 1) = 0
  · simp [h0]
  · exfalso
    have hmem : m + Finsupp.single v 1 ∈ F.support := mem_support_iff.mpr h0
    have hle := monomial_le_degreeOf v hmem
    rw [h, Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega

/-- Weighted degree of a monomial `m : σ →₀ ℕ` with weight function `wt : σ → ℕ`. -/
def wdegMon {σ : Type*} (wt : σ → ℕ) (m : σ →₀ ℕ) : ℕ :=
  m.sum fun v e ↦ wt v * e

/-- Weighted degree of a polynomial `P : MvPolynomial σ K`. -/
def wdeg {σ : Type*} (wt : σ → ℕ) (P : MvPolynomial σ K) : ℕ :=
  P.support.sup (wdegMon wt)

theorem wdeg_zero {σ : Type*} (wt : σ → ℕ) : wdeg wt (0 : MvPolynomial σ K) = 0 := by
  simp [wdeg]

theorem wdeg_C {σ : Type*} (wt : σ → ℕ) (a : K) : wdeg wt (C a : MvPolynomial σ K) = 0 := by
  classical
  unfold wdeg
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
  have hm0 : m = 0 := by
    have := mem_support_iff.mp hm
    rw [coeff_C] at this
    by_contra hne; exact this (if_neg (Ne.symm hne))
  subst hm0; simp [wdegMon]

theorem wdeg_X {σ : Type*} (wt : σ → ℕ) (v : σ) : wdeg wt (X v : MvPolynomial σ K) = wt v := by
  classical
  unfold wdeg
  have hsup : (X v : MvPolynomial σ K).support = {Finsupp.single v 1} := by
    ext m; simp [mem_support_iff, coeff_X', eq_comm]
  rw [hsup, Finset.sup_singleton]
  simp [wdegMon]

theorem wdeg_add_le {σ : Type*} (wt : σ → ℕ) (P Q : MvPolynomial σ K) :
    wdeg wt (P + Q) ≤ max (wdeg wt P) (wdeg wt Q) := by
  classical
  unfold wdeg
  refine Finset.sup_le fun m hm ↦ ?_
  have hmem := support_add hm
  rcases Finset.mem_union.mp hmem with hP | hQ
  · exact le_trans (Finset.le_sup hP) (le_max_left _ _)
  · exact le_trans (Finset.le_sup hQ) (le_max_right _ _)

theorem wdeg_sum_le {σ ι : Type*} (wt : σ → ℕ) (s : Finset ι) (f : ι → MvPolynomial σ K)
    {d : ℕ} (h : ∀ i ∈ s, wdeg wt (f i) ≤ d) :
    wdeg wt (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wdeg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wdeg_add_le wt _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

theorem wdeg_neg {σ : Type*} (wt : σ → ℕ) (P : MvPolynomial σ K) :
    wdeg wt (-P) = wdeg wt P := by
  classical
  unfold wdeg
  have hsup : (-P).support = P.support := by ext m; simp [mem_support_iff]
  rw [hsup]

theorem wdeg_sub_le {σ : Type*} (wt : σ → ℕ) (P Q : MvPolynomial σ K) :
    wdeg wt (P - Q) ≤ max (wdeg wt P) (wdeg wt Q) := by
  rw [sub_eq_add_neg, ← wdeg_neg wt Q]; exact wdeg_add_le wt P (-Q)

theorem wdegMon_add {σ : Type*} (wt : σ → ℕ) (m₁ m₂ : σ →₀ ℕ) :
    wdegMon wt (m₁ + m₂) = wdegMon wt m₁ + wdegMon wt m₂ := by
  classical
  unfold wdegMon
  rw [Finsupp.sum_add_index']
  · intro v; simp
  · intro v e₁ e₂; ring

theorem wdeg_mul_le {σ : Type*} (wt : σ → ℕ) (P Q : MvPolynomial σ K) :
    wdeg wt (P * Q) ≤ wdeg wt P + wdeg wt Q := by
  classical
  unfold wdeg
  refine Finset.sup_le fun m hm ↦ ?_
  have hmem := support_mul P Q hm
  rcases Finset.mem_add.mp hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [wdegMon_add]
  exact Nat.add_le_add (Finset.le_sup hm₁) (Finset.le_sup hm₂)

theorem wdeg_one {σ : Type*} (wt : σ → ℕ) : wdeg wt (1 : MvPolynomial σ K) = 0 := by
  simpa using wdeg_C (K := K) wt 1

theorem wdeg_prod_le {σ ι : Type*} (wt : σ → ℕ) (s : Finset ι) (f : ι → MvPolynomial σ K) :
    wdeg wt (∏ i ∈ s, f i) ≤ ∑ i ∈ s, wdeg wt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wdeg_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (wdeg_mul_le wt _ _).trans (Nat.add_le_add_left ih _)

/-- Exact multiplicativity of `wdeg` for nonzero polynomials over a field `K` (proved by
grading `P` into its top `wdeg`-part as a univariate polynomial in `t`, `eval₂ C (t^{wt v} X v)`!). -/
theorem wdeg_mul_eq {σ : Type*} [DecidableEq σ] (wt : σ → ℕ)
    {P Q : MvPolynomial σ K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    wdeg wt (P * Q) = wdeg wt P + wdeg wt Q := by
  classical
  refine le_antisymm (wdeg_mul_le wt P Q) ?_
  -- Grade `P` and `Q` into `Polynomial (MvPolynomial σ K)` via `X v ↦ X^wt v * C (X v)`:
  let φ : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
    eval₂Hom (Polynomial.C.comp C) (fun v ↦ Polynomial.C (X v) * Polynomial.X ^ wt v)
  have hφ_coeff (R : MvPolynomial σ K) (d : ℕ) :
      (φ R).coeff d = ∑ m ∈ R.support.filter (fun m ↦ wdegMon wt m = d), monomial m (R.coeff m) := by
    have hmon (m : σ →₀ ℕ) (a : K) :
        φ (monomial m a) = Polynomial.C (monomial m a) * Polynomial.X ^ wdegMon wt m := by
      rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
      have hC : φ (C a) = Polynomial.C (C a) := by simp [φ]
      rw [hC]
      have hpr : (∏ v ∈ m.support, φ (X v ^ m v)) =
          Polynomial.C (∏ v ∈ m.support, X v ^ m v) * Polynomial.X ^ wdegMon wt m := by
        unfold wdegMon
        rw [Finsupp.sum]
        induction m.support using Finset.induction_on with
        | empty => simp
        | insert v s hv ih =>
          rw [Finset.prod_insert hv, Finset.prod_insert hv, Finset.sum_insert hv, ih]
          have hXv : φ (X v ^ m v) = Polynomial.C (X v ^ m v) * Polynomial.X ^ (wt v * m v) := by
            rw [map_pow]
            have : φ (X v) = Polynomial.C (X v) * Polynomial.X ^ wt v := by simp [φ]
            rw [this, mul_pow, ← map_pow, ← pow_mul]
          rw [hXv, pow_add, map_mul]; ring
      rw [hpr, map_mul, mul_assoc]
    conv_lhs => rw [R.as_sum, map_sum]
    rw [Polynomial.finsetSum_coeff]
    have hterm (m : σ →₀ ℕ) :
        (φ (monomial m (R.coeff m))).coeff d =
          if wdegMon wt m = d then monomial m (R.coeff m) else 0 := by
      rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : d = wdegMon wt m
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hterm]
    rw [Finset.sum_filter]
  have htop_ne (R : MvPolynomial σ K) (hR : R ≠ 0) : (φ R).coeff (wdeg wt R) ≠ 0 := by
    obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_mem_eq_sup R.support (support_nonempty.mpr hR) (wdegMon wt)
    intro h0
    have hc := congrArg (fun S : MvPolynomial σ K ↦ S.coeff m₀) h0
    rw [hφ_coeff, coeff_sum, MvPolynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single m₀] at hc
    · rw [coeff_monomial, if_pos rfl] at hc
      exact mem_support_iff.mp hm₀ hc
    · intro m _ hmne; rw [coeff_monomial, if_neg hmne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hm₀, hmax.symm⟩) hnot
  have hgt_zero (R : MvPolynomial σ K) (d : ℕ) (hd : wdeg wt R < d) : (φ R).coeff d = 0 := by
    rw [hφ_coeff]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hle : wdegMon wt m ≤ wdeg wt R := Finset.le_sup (Finset.mem_filter.mp hm).1
    have heq : wdegMon wt m = d := (Finset.mem_filter.mp hm).2
    omega
  have hprod_coeff :
      (φ (P * Q)).coeff (wdeg wt P + wdeg wt Q) =
        (φ P).coeff (wdeg wt P) * (φ Q).coeff (wdeg wt Q) := by
    rw [map_mul, Polynomial.coeff_mul, Finset.sum_eq_single (wdeg wt P, wdeg wt Q)]
    · intro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : wdeg wt P < a
      · rw [hgt_zero P a ha, zero_mul]
      · have hb : wdeg wt Q < b := by
          by_contra hle
          have : a = wdeg wt P := by omega
          have : b = wdeg wt Q := by omega
          exact hne (Prod.ext ‹a = wdeg wt P› ‹b = wdeg wt Q›)
        rw [hgt_zero Q b hb, mul_zero]
    · intro hnot
      have hmem : (wdeg wt P, wdeg wt Q) ∈ Finset.antidiagonal (wdeg wt P + wdeg wt Q) :=
        Finset.mem_antidiagonal.mpr rfl
      exact absurd hmem hnot
  have hprod_ne : (φ (P * Q)).coeff (wdeg wt P + wdeg wt Q) ≠ 0 := by
    rw [hprod_coeff]
    exact mul_ne_zero (htop_ne P hP) (htop_ne Q hQ)
  by_contra hlt
  exact hprod_ne (hgt_zero (P * Q) (wdeg wt P + wdeg wt Q) (Nat.lt_of_not_ge hlt))

theorem wdeg_pderiv_le {σ : Type*} [DecidableEq σ] (wt : σ → ℕ) (v : σ) (P : MvPolynomial σ K) :
    wdeg wt (pderiv v P) ≤ wdeg wt P - wt v := by
  classical
  unfold wdeg
  refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hpm : m + Finsupp.single v 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hle : wdegMon wt (m + Finsupp.single v 1) ≤ P.support.sup (wdegMon wt) := Finset.le_sup hpm
  rw [wdegMon_add] at hle
  have hsing : wdegMon wt (Finsupp.single v 1) = wt v := by simp [wdegMon]
  rw [hsing] at hle
  omega

/-- Indicator weight of `star_a` edges on `Edge5`. -/
def starWt (a : Fin 5) (ed : Edge5) : ℕ :=
  if inStar5 a ed then 1 else 0

/-- `W`-degree weight on `Var10 = Pair4 ⊕ Fin 4` (`wt(V) = 0`, `wt(W) = 1`). -/
def wOnlyWt : Var10 → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Weighted degree `(wt(V) = 1, wt(W) = 2)` on `Var10` (for `k₃ = 2`). -/
def k3QuadWt : Var10 → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 2

/-- Pure-`V` invariance lemma (`r_max = 0`): if `F : MvPolynomial Var10 K` has `∀ q, F.degreeOf (Sum.inr q) = 0`
(depends ONLY on `V_6`), `F.coeff 0 = 0`, and `eval₂ C f_i F = eval₂ C f_0 F` where `f_i (Sum.inl e) = X (upEdge5 i e)`,
then **`F = 0`**! -/
theorem pure_V_invariant_eq_zero [CharZero K]
    (f : Fin 5 → Var10 → MvPolynomial Edge5 K)
    (hfV : ∀ (i : Fin 5) (e : Pair4), f i (Sum.inl e) = X (upEdge5 i e))
    {F : MvPolynomial Var10 K} (hF0 : F.coeff 0 = 0)
    (hnoW : ∀ q : Fin 4, F.degreeOf (Sum.inr q) = 0)
    (hinv : ∀ i : Fin 5, eval₂ C (f i) F = eval₂ C (f 0) F) :
    F = 0 := by
  classical
  -- Step 1: Since `F` has zero degree in every `Sum.inr q`, `eval₂ C (f i) F` depends ONLY on `f i ∘ Sum.inl`!
  have hev_V (i : Fin 5) :
      eval₂ C (f i) F = eval₂ C (fun v : Var10 ↦ match v with | Sum.inl e => X (upEdge5 i e) | Sum.inr _ => 0) F := by
    conv_lhs => rw [F.as_sum]
    conv_rhs => rw [F.as_sum]
    rw [eval₂_sum, eval₂_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval₂_monomial, eval₂_monomial]
    congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    cases v with
    | inl e => rw [hfV]
    | inr q =>
      exfalso
      have hpos : 0 < m (Sum.inr q) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hle := monomial_le_degreeOf (Sum.inr q) hm
      rw [hnoW q] at hle; omega
  -- Step 2: For every `e : Pair4`, pick `k ∈ {1, 2, 3, 4}` such that `upEdge5 0 e` is incident to `k`!
  -- Then `upEdge5 0 e` NEVER appears among `upEdge5 k e'` (`inStar5 k (upEdge5 k e') = false`!)!
  have hkillV (e : Pair4) : F.degreeOf (Sum.inl e) = 0 := by
    have hex_k : ∃ k : Fin 5, k ≠ 0 ∧ inStar5 k (upEdge5 0 e) = true := by
      refine ⟨(0 : Fin 5).succAbove e.val.1, Fin.succAbove_ne 0 e.val.1, ?_⟩
      revert e; decide
    obtain ⟨k, _, hink⟩ := hex_k
    -- Differentiate `eval₂ C (f 0) F = eval₂ C (f k) F` w.r.t. `upEdge5 0 e`:
    have hd0 : pderiv (upEdge5 0 e) (eval₂ C (f 0) F) = eval₂ C (f 0) (pderiv (Sum.inl e) F) := by
      rw [hev_V 0, pderiv_eval₂_C]
      rw [Finset.sum_eq_single (Sum.inl e)]
      · simp only [pderiv_X, Pi.single_eq_same, mul_one]
        symm
        conv_lhs => rw [(pderiv (Sum.inl e) F).as_sum]
        conv_rhs => rw [(pderiv (Sum.inl e) F).as_sum]
        rw [eval₂_sum, eval₂_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [eval₂_monomial, eval₂_monomial]
        congr 1
        refine Finsupp.prod_congr fun v hv ↦ ?_
        cases v with
        | inl e' => rw [hfV]
        | inr q =>
          exfalso
          have hpos : 0 < m (Sum.inr q) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hne := mem_support_iff.mp hm
          rw [coeff_pderiv] at hne
          have hpm : m + Finsupp.single (Sum.inl e) 1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
          have hle := monomial_le_degreeOf (Sum.inr q) hpm
          rw [hnoW q, Finsupp.add_apply] at hle; omega
      · intro v _ hve
        cases v with
        | inr q => simp
        | inl e' =>
          have hne : e' ≠ e := fun h ↦ hve (congrArg Sum.inl h)
          have hed_ne : upEdge5 0 e ≠ upEdge5 0 e' := fun h ↦ hne (upEdge5_injective 0 h).symm
          rw [pderiv_X_of_ne hed_ne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdk : pderiv (upEdge5 0 e) (eval₂ C (f k) F) = 0 := by
      rw [hev_V k, pderiv_eval₂_C]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      cases v with
      | inr q => simp
      | inl e' =>
        have hed_ne : upEdge5 0 e ≠ upEdge5 k e' := fun h ↦ by
          have h1 := inStar5_upEdge5_self k e'
          rw [← h, hink] at h1; exact Bool.noConfusion h1
        rw [pderiv_X_of_ne hed_ne, mul_zero]
    have h0 : eval₂ C (f 0) (pderiv (Sum.inl e) F) = 0 := by
      rw [← hd0, ← hinv k, hdk]
    -- Since `pderiv (Sum.inl e) F` depends ONLY on `Sum.inl` and `upEdge5 0` is injective, `pderiv (Sum.inl e) F = 0`!
    have hpd0 : pderiv (Sum.inl e) F = 0 := by
      let emb : Var10 → Edge5 := fun v ↦ match v with | Sum.inl e' => upEdge5 0 e' | Sum.inr q => starEdge5 0 q
      have hren : eval₂ C (f 0) (pderiv (Sum.inl e) F) =
          eval₂ C (fun v : Var10 ↦ X (emb v)) (pderiv (Sum.inl e) F) := by
        conv_lhs => rw [(pderiv (Sum.inl e) F).as_sum]
        conv_rhs => rw [(pderiv (Sum.inl e) F).as_sum]
        rw [eval₂_sum, eval₂_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [eval₂_monomial, eval₂_monomial]
        congr 1
        refine Finsupp.prod_congr fun v hv ↦ ?_
        cases v with
        | inl e' => rw [hfV]
        | inr q =>
          exfalso
          have hpos : 0 < m (Sum.inr q) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hne := mem_support_iff.mp hm
          rw [coeff_pderiv] at hne
          have hpm : m + Finsupp.single (Sum.inl e) 1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
          have hle := monomial_le_degreeOf (Sum.inr q) hpm
          rw [hnoW q, Finsupp.add_apply] at hle; omega
      have hemb : Function.Injective emb := by
        intro v₁ v₂ h
        cases v₁ <;> cases v₂
        · exact congrArg Sum.inl (upEdge5_injective 0 h)
        · exact absurd h.symm (starEdge5_ne_upEdge5 0 _ _)
        · exact absurd h (starEdge5_ne_upEdge5 0 _ _)
        · exact congrArg Sum.inr (starEdge5_injective 0 h)
      have hren2 : rename emb (pderiv (Sum.inl e) F) = 0 := by
        rw [rename_eq]
        change eval₂ C (fun v ↦ X (emb v)) (pderiv (Sum.inl e) F) = 0
        rw [← hren, h0]
      exact MvPolynomial.rename_injective emb hemb (by simpa using hren2)
    exact degreeOf_eq_zero_of_pderiv_eq_zero hpd0
  ext m
  by_cases hm0 : m = 0
  · subst hm0; simpa using hF0
  · obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    by_contra hne
    have hle := monomial_le_degreeOf v (mem_support_iff.mpr hne)
    cases v with
    | inl e => rw [hkillV e] at hle; omega
    | inr q => rw [hnoW q] at hle; omega

end PolyHelpers

/-! ## 2. `k₃ = 2` Universal Closure (`k3_quad_eq_zero`) -/

section K3Quad

variable {K : Type*} [Field K]

/-- The 2-parameter family of translation-invariant multiaffine quadratic forms in 4 variables:
`G₂(u₀, u₁, u₂, u₃) = c₁ (u₀ - u₁)(u₂ - u₃) + c₂ (u₀ - u₂)(u₁ - u₃)`. -/
def g2Poly {σ : Type*} (c₁ c₂ : K) (u : Fin 4 → MvPolynomial σ K) : MvPolynomial σ K :=
  C c₁ * ((u 0 - u 1) * (u 2 - u 3)) + C c₂ * ((u 0 - u 2) * (u 1 - u 3))

/-- The `z_j = G₂(e_{j, ·})` quadratic edge form at vertex `j : Fin 5`. -/
def zQuad (c₁ c₂ : K) (j : Fin 5) : MvPolynomial Edge5 K :=
  g2Poly c₁ c₂ (fun q ↦ X (starEdge5 j q))

/-- The `upper_i` substitution map `Var10 → K[Edge5]` for `k₃ = 2`. -/
def upperQuadMap (c₁ c₂ : K) (i : Fin 5) : Var10 → MvPolynomial Edge5 K
  | Sum.inl e => X (upEdge5 i e)
  | Sum.inr q => zQuad c₁ c₂ (i.succAbove q)

/-- The exact second derivative `∂²G₂ / ∂u_r ∂u_s` for `r ≠ s` in `Fin 4`:
`{0,1}, {2,3} ↦ c₂`; `{0,2}, {1,3} ↦ c₁`; `{0,3}, {1,2} ↦ -(c₁ + c₂)`. -/
def g2PairCoeff (c₁ c₂ : K) (r s : Fin 4) : K :=
  if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) ∨ (r = 2 ∧ s = 3) ∨ (r = 3 ∧ s = 2) then c₂
  else if (r = 0 ∧ s = 2) ∨ (r = 2 ∧ s = 0) ∨ (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1) then c₁
  else if r = s then 0
  else -(c₁ + c₂)

/-- Which of the 3 pair-classes `{c₂, c₁, -(c₁+c₂)}` a pair `(r, s)` (`r ≠ s`) belongs to. -/
def g2Class (r s : Fin 4) : Fin 3 :=
  if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) ∨ (r = 2 ∧ s = 3) ∨ (r = 3 ∧ s = 2) then 0
  else if (r = 0 ∧ s = 2) ∨ (r = 2 ∧ s = 0) ∨ (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1) then 1
  else 2

/-- Finite combinatorial witness (`by decide`): for ANY nonempty `T₀ ⊆ Fin 4` and ANY `bad : Fin 3`
(the at-most-one vanishing pair-class among `{c₂, c₁, -(c₁+c₂)}`), there exist `i : Fin 5` and
`q ∈ T₀` (setting `a := i.succAbove q`) such that for ALL `p ∈ T₀` with `p ≠ q`, setting
`k := i.succAbove p`, the pair `(slot5 k a, slot5 k i)` does NOT lie in class `bad`! -/
private theorem k3_quad_star_witness_decide (T₀ : Finset (Fin 4)) (hT : T₀.Nonempty) (bad : Fin 3) :
    ∃ (i : Fin 5) (q : Fin 4), q ∈ T₀ ∧
      ∀ p ∈ T₀, p ≠ q →
        g2Class (slot5 (i.succAbove p) (i.succAbove q)) (slot5 (i.succAbove p) i) ≠ bad := by
  revert T₀ hT bad; decide

theorem g2PairCoeff_ne_zero_of_class_ne {c₁ c₂ : K} {bad : Fin 3}
    (hbad : ∀ cl : Fin 3, cl ≠ bad →
      (cl = 0 → c₂ ≠ 0) ∧ (cl = 1 → c₁ ≠ 0) ∧ (cl = 2 → -(c₁ + c₂) ≠ 0))
    {r s : Fin 4} (hrs : r ≠ s) (hcl : g2Class r s ≠ bad) :
    g2PairCoeff c₁ c₂ r s ≠ 0 := by
  unfold g2Class at hcl
  unfold g2PairCoeff
  by_cases h1 : (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) ∨ (r = 2 ∧ s = 3) ∨ (r = 3 ∧ s = 2)
  · rw [if_pos h1] at hcl ⊢; exact (hbad 0 hcl).1 rfl
  · rw [if_neg h1] at hcl ⊢
    by_cases h2 : (r = 0 ∧ s = 2) ∨ (r = 2 ∧ s = 0) ∨ (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1)
    · rw [if_pos h2] at hcl ⊢; exact (hbad 1 hcl).2.1 rfl
    · rw [if_neg h2] at hcl ⊢; rw [if_neg hrs]; exact (hbad 2 hcl).2.2 rfl

/-- Exact partial derivative `∂_{e_{i, j}} (zQuad c₁ c₂ j)` (for `i ≠ j`):
a linear combination of the 3 OTHER star-`j` edges `{starEdge5 j r : r ≠ slot5 j i}`! -/
theorem pderiv_zQuad_self (c₁ c₂ : K) {i j : Fin 5} (hij : i ≠ j) :
    pderiv (mkEdge5 i j hij) (zQuad c₁ c₂ j) =
      ∑ r ∈ Finset.univ.erase (slot5 j i),
        C (g2PairCoeff c₁ c₂ (slot5 j i) r) * X (starEdge5 j r) := by
  have hmk : mkEdge5 i j hij = starEdge5 j (slot5 j i) := by
    rw [mkEdge5_symm hij, ← starEdge5_eq_mkEdge5 (Ne.symm hij)]
  rw [hmk]
  unfold zQuad g2Poly
  have h1 : ∀ (s : Fin 4),
      pderiv (starEdge5 j s)
        (C c₁ * ((X (starEdge5 j 0) - X (starEdge5 j 1)) * (X (starEdge5 j 2) - X (starEdge5 j 3))) +
         C c₂ * ((X (starEdge5 j 0) - X (starEdge5 j 2)) * (X (starEdge5 j 1) - X (starEdge5 j 3)))) =
      ∑ r ∈ Finset.univ.erase s, C (g2PairCoeff c₁ c₂ s r) * X (starEdge5 j r) := by
    intro s
    have hp (q : Fin 4) :
        pderiv (starEdge5 j s) (X (starEdge5 j q) : MvPolynomial Edge5 K) =
          if q = s then 1 else 0 := by
      by_cases hq : q = s
      · subst hq; simp [pderiv_X_self]
      · have hne : starEdge5 j s ≠ starEdge5 j q := fun h ↦ hq (starEdge5_injective j h).symm
        simp [hq, pderiv_X_of_ne hne]
    simp only [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, zero_add,
      map_sub, hp]
    fin_cases s
    · change _ = ∑ r ∈ Finset.univ.erase (0 : Fin 4), C (g2PairCoeff c₁ c₂ 0 r) * X (starEdge5 j r)
      rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]
      simp [g2PairCoeff]; ring
    · change _ = ∑ r ∈ Finset.univ.erase (1 : Fin 4), C (g2PairCoeff c₁ c₂ 1 r) * X (starEdge5 j r)
      rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]
      simp [g2PairCoeff]; ring
    · change _ = ∑ r ∈ Finset.univ.erase (2 : Fin 4), C (g2PairCoeff c₁ c₂ 2 r) * X (starEdge5 j r)
      rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]
      simp [g2PairCoeff]; ring
    · change _ = ∑ r ∈ Finset.univ.erase (3 : Fin 4), C (g2PairCoeff c₁ c₂ 3 r) * X (starEdge5 j r)
      rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
      simp [g2PairCoeff]; ring
  exact h1 (slot5 j i)

theorem pderiv_zQuad_other (c₁ c₂ : K) {i j k : Fin 5} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    pderiv (mkEdge5 i j hij) (zQuad c₁ c₂ k) = 0 := by
  unfold zQuad g2Poly
  have hne (q : Fin 4) : mkEdge5 i j hij ≠ starEdge5 k q := by
    revert i j k hij hki hkj q; decide
  have hp (q : Fin 4) : pderiv (mkEdge5 i j hij) (X (starEdge5 k q) : MvPolynomial Edge5 K) = 0 :=
    pderiv_X_of_ne (hne q)
  simp [map_add, map_sub, Derivation.leibniz, pderiv_C, hp]

theorem wdeg_star_zQuad_le_one (c₁ c₂ : K) {a j : Fin 5} (haj : a ≠ j) :
    wdeg (starWt a) (zQuad c₁ c₂ j) ≤ 1 := by
  -- Among the 4 star edges of `j`, ONLY `starEdge5 j (slot5 j a)` is in `star_a`!
  -- And `g2Poly` is multiaffine (degree ≤ 1 in each of the 4 inputs)!
  set s₀ : Fin 4 := slot5 j a
  have hwt (q : Fin 4) : starWt a (starEdge5 j q) = if q = s₀ then 1 else 0 := by
    unfold starWt
    have : inStar5 a (starEdge5 j q) = decide (q = slot5 j a) := by
      have : ∀ (a' j' : Fin 5), a' ≠ j' → ∀ (q' : Fin 4), inStar5 a' (starEdge5 j' q') = decide (q' = slot5 j' a') := by decide
      exact this a j haj q
    rw [this]; by_cases hq : q = s₀ <;> simp [hq, s₀]
  have hX (q : Fin 4) : wdeg (starWt a) (X (starEdge5 j q) : MvPolynomial Edge5 K) = if q = s₀ then 1 else 0 := by
    rw [wdeg_X, hwt]
  unfold zQuad g2Poly
  dsimp only
  refine (wdeg_add_le _ _ _).trans (max_le ?_ ?_)
  · refine (wdeg_mul_le _ _ _).trans ?_
    rw [wdeg_C, zero_add]
    refine (wdeg_mul_le _ _ _).trans ?_
    have h1 := (wdeg_sub_le (starWt a) (X (starEdge5 j 0) : MvPolynomial Edge5 K) (X (starEdge5 j 1)))
    have h2 := (wdeg_sub_le (starWt a) (X (starEdge5 j 2) : MvPolynomial Edge5 K) (X (starEdge5 j 3)))
    rw [hX 0, hX 1] at h1; rw [hX 2, hX 3] at h2
    generalize s₀ = s at h1 h2
    fin_cases s <;> (dsimp only at h1 h2; norm_num at h1 h2; omega)
  · refine (wdeg_mul_le _ _ _).trans ?_
    rw [wdeg_C, zero_add]
    refine (wdeg_mul_le _ _ _).trans ?_
    have h1 := (wdeg_sub_le (starWt a) (X (starEdge5 j 0) : MvPolynomial Edge5 K) (X (starEdge5 j 2)))
    have h2 := (wdeg_sub_le (starWt a) (X (starEdge5 j 1) : MvPolynomial Edge5 K) (X (starEdge5 j 3)))
    rw [hX 0, hX 2] at h1; rw [hX 1, hX 3] at h2
    generalize s₀ = s at h1 h2
    fin_cases s <;> (dsimp only at h1 h2; norm_num at h1 h2; omega)

/-- Upper bound `deg_{star_a}(eval₂ C (upperQuadMap c₁ c₂ a) F) ≤ wdeg wOnlyWt F`! -/
theorem wdeg_star_upperQuad_le (c₁ c₂ : K) (a : Fin 5) (F : MvPolynomial Var10 K) :
    wdeg (starWt a) (eval₂ C (upperQuadMap c₁ c₂ a) F) ≤ wdeg wOnlyWt F := by
  classical
  conv_lhs => rw [F.as_sum, eval₂_sum]
  refine wdeg_sum_le _ _ _ fun m hm ↦ ?_
  rw [eval₂_monomial]
  refine (wdeg_mul_le _ _ _).trans ?_
  rw [wdeg_C, zero_add, Finsupp.prod]
  refine (wdeg_prod_le _ _ _).trans ?_
  have hterm (v : Var10) :
      wdeg (starWt a) (upperQuadMap c₁ c₂ a v ^ m v) ≤ wOnlyWt v * m v := by
    have hpow : ∀ n : ℕ, wdeg (starWt a) (upperQuadMap c₁ c₂ a v ^ n) ≤ wdeg (starWt a) (upperQuadMap c₁ c₂ a v) * n := by
      intro n; induction n with
      | zero => simp [wdeg_one]
      | succ n ih =>
        rw [pow_succ]
        exact (wdeg_mul_le _ _ _).trans (by rw [mul_add, mul_one]; exact Nat.add_le_add_right ih _)
    refine (hpow (m v)).trans ?_
    cases v with
    | inl e =>
      have h0 : wdeg (starWt a) (upperQuadMap c₁ c₂ a (Sum.inl e)) = 0 := by
        simp [upperQuadMap, wdeg_X, starWt, inStar5_upEdge5_self]
      rw [h0, zero_mul]; exact Nat.zero_le _
    | inr q =>
      have h1 : wdeg (starWt a) (upperQuadMap c₁ c₂ a (Sum.inr q)) ≤ 1 :=
        wdeg_star_zQuad_le_one c₁ c₂ (Ne.symm (Fin.succAbove_ne a q))
      have : wOnlyWt (Sum.inr q) = 1 := rfl
      rw [this, one_mul]
      exact (Nat.mul_le_mul_right (m (Sum.inr q)) h1).trans (by simp)
  exact (Finset.sum_le_sum fun v _ ↦ hterm v).trans (Finset.le_sup (f := wdegMon wOnlyWt) hm)

/-- Helper: differentiating `eval₂ C (upperQuadMap c₁ c₂ i) F` w.r.t. a star-`i` edge `starEdge5 i p`
pulls out `pderiv (Sum.inr p) F` times `pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p))`! -/
theorem pderiv_starEdge5_upperQuad (c₁ c₂ : K) (i : Fin 5) (p : Fin 4) (F : MvPolynomial Var10 K) :
    pderiv (starEdge5 i p) (eval₂ C (upperQuadMap c₁ c₂ i) F) =
      eval₂ C (upperQuadMap c₁ c₂ i) (pderiv (Sum.inr p) F) *
        pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p)) := by
  rw [pderiv_eval₂_C]
  rw [Finset.sum_eq_single (Sum.inr p)]
  · rfl
  · intro v _ hvp
    cases v with
    | inl e =>
      simp only [upperQuadMap]
      rw [pderiv_X_of_ne (starEdge5_ne_upEdge5 i p e), mul_zero]
    | inr q =>
      have hqp : q ≠ p := fun h ↦ hvp (congrArg Sum.inr h)
      have h1 : starEdge5 i p = mkEdge5 i (i.succAbove p) (Ne.symm (Fin.succAbove_ne i p)) := rfl
      have hki : i.succAbove q ≠ i := Fin.succAbove_ne i q
      have hkj : i.succAbove q ≠ i.succAbove p := fun h ↦ hqp (Fin.succAbove_right_injective h)
      simp only [upperQuadMap, h1]
      rw [pderiv_zQuad_other c₁ c₂ (Ne.symm (Fin.succAbove_ne i p)) hki hkj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Iterated differentiation over a Finset `S : Finset (Fin 4)` of `W`-variables. -/
def iterPderivW {σ : Type*} [DecidableEq σ] (S : Finset (Fin 4)) (F : MvPolynomial (σ ⊕ Fin 4) K) :
    MvPolynomial (σ ⊕ Fin 4) K :=
  let F0 := if (0 : Fin 4) ∈ S then pderiv (Sum.inr 0) F else F
  let F1 := if (1 : Fin 4) ∈ S then pderiv (Sum.inr 1) F0 else F0
  let F2 := if (2 : Fin 4) ∈ S then pderiv (Sum.inr 2) F1 else F1
  if (3 : Fin 4) ∈ S then pderiv (Sum.inr 3) F2 else F2

theorem iterPderivW_empty {σ : Type*} [DecidableEq σ] (F : MvPolynomial (σ ⊕ Fin 4) K) :
    iterPderivW (∅ : Finset (Fin 4)) F = F := by
  simp [iterPderivW]

theorem iterPderivW_insert {σ : Type*} [DecidableEq σ] {q : Fin 4} {S : Finset (Fin 4)}
    (hq : q ∉ S) (F : MvPolynomial (σ ⊕ Fin 4) K) :
    iterPderivW (insert q S) F = pderiv (Sum.inr q) (iterPderivW S F) := by
  fin_cases q
  · change iterPderivW (insert 0 S) F = pderiv (Sum.inr 0) (iterPderivW S F)
    have hq0 : (0 : Fin 4) ∉ S := hq
    dsimp only [iterPderivW]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
      false_or, hq0]
    by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp only [h1, h2, h3, ↓reduceIte]
    · rw [pderiv_comm_n0 (Sum.inr 0) (Sum.inr 3), pderiv_comm_n0 (Sum.inr 0) (Sum.inr 2),
        pderiv_comm_n0 (Sum.inr 0) (Sum.inr 1)]
    · rw [pderiv_comm_n0 (Sum.inr 0) (Sum.inr 2), pderiv_comm_n0 (Sum.inr 0) (Sum.inr 1)]
    · rw [pderiv_comm_n0 (Sum.inr 0) (Sum.inr 3), pderiv_comm_n0 (Sum.inr 0) (Sum.inr 1)]
    · rw [pderiv_comm_n0 (Sum.inr 0) (Sum.inr 1)]
    · rw [pderiv_comm_n0 (Sum.inr 0) (Sum.inr 3), pderiv_comm_n0 (Sum.inr 0) (Sum.inr 2)]
    · rw [pderiv_comm_n0 (Sum.inr 0) (Sum.inr 2)]
    · rw [pderiv_comm_n0 (Sum.inr 0) (Sum.inr 3)]
  · change iterPderivW (insert 1 S) F = pderiv (Sum.inr 1) (iterPderivW S F)
    have hq1 : (1 : Fin 4) ∉ S := hq
    dsimp only [iterPderivW]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      false_or, hq1]
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp only [h2, h3, ↓reduceIte]
    · rw [pderiv_comm_n0 (Sum.inr 1) (Sum.inr 3), pderiv_comm_n0 (Sum.inr 1) (Sum.inr 2)]
    · rw [pderiv_comm_n0 (Sum.inr 1) (Sum.inr 2)]
    · rw [pderiv_comm_n0 (Sum.inr 1) (Sum.inr 3)]
  · change iterPderivW (insert 2 S) F = pderiv (Sum.inr 2) (iterPderivW S F)
    have hq2 : (2 : Fin 4) ∉ S := hq
    dsimp only [iterPderivW]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 2 by decide,
      false_or, hq2]
    by_cases h3 : (3 : Fin 4) ∈ S <;> simp only [h3, ↓reduceIte]
    · rw [pderiv_comm_n0 (Sum.inr 2) (Sum.inr 3)]
  · change iterPderivW (insert 3 S) F = pderiv (Sum.inr 3) (iterPderivW S F)
    have hq3 : (3 : Fin 4) ∉ S := hq
    dsimp only [iterPderivW]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
      false_or, hq3]

/-- Iterated differentiation over `S : Finset (Fin 4)` of star-`i` edges in `K[Edge5]`. -/
def iterPderivStar (i : Fin 5) (S : Finset (Fin 4)) (P : MvPolynomial Edge5 K) :
    MvPolynomial Edge5 K :=
  let P0 := if (0 : Fin 4) ∈ S then pderiv (starEdge5 i 0) P else P
  let P1 := if (1 : Fin 4) ∈ S then pderiv (starEdge5 i 1) P0 else P0
  let P2 := if (2 : Fin 4) ∈ S then pderiv (starEdge5 i 2) P1 else P1
  if (3 : Fin 4) ∈ S then pderiv (starEdge5 i 3) P2 else P2

theorem iterPderivStar_empty (i : Fin 5) (P : MvPolynomial Edge5 K) :
    iterPderivStar i ∅ P = P := by
  simp [iterPderivStar]

theorem iterPderivStar_insert (i : Fin 5) {q : Fin 4} {S : Finset (Fin 4)}
    (hq : q ∉ S) (P : MvPolynomial Edge5 K) :
    iterPderivStar i (insert q S) P = pderiv (starEdge5 i q) (iterPderivStar i S P) := by
  fin_cases q
  · change iterPderivStar i (insert 0 S) P = pderiv (starEdge5 i 0) (iterPderivStar i S P)
    have hq0 : (0 : Fin 4) ∉ S := hq
    dsimp only [iterPderivStar]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
      false_or, hq0]
    by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp only [h1, h2, h3, ↓reduceIte]
    · rw [pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 3), pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 2),
        pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 1)]
    · rw [pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 2), pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 1)]
    · rw [pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 3), pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 1)]
    · rw [pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 1)]
    · rw [pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 3), pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 2)]
    · rw [pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 2)]
    · rw [pderiv_comm_n0 (starEdge5 i 0) (starEdge5 i 3)]
  · change iterPderivStar i (insert 1 S) P = pderiv (starEdge5 i 1) (iterPderivStar i S P)
    have hq1 : (1 : Fin 4) ∉ S := hq
    dsimp only [iterPderivStar]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      false_or, hq1]
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp only [h2, h3, ↓reduceIte]
    · rw [pderiv_comm_n0 (starEdge5 i 1) (starEdge5 i 3), pderiv_comm_n0 (starEdge5 i 1) (starEdge5 i 2)]
    · rw [pderiv_comm_n0 (starEdge5 i 1) (starEdge5 i 2)]
    · rw [pderiv_comm_n0 (starEdge5 i 1) (starEdge5 i 3)]
  · change iterPderivStar i (insert 2 S) P = pderiv (starEdge5 i 2) (iterPderivStar i S P)
    have hq2 : (2 : Fin 4) ∉ S := hq
    dsimp only [iterPderivStar]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 2 by decide,
      false_or, hq2]
    by_cases h3 : (3 : Fin 4) ∈ S <;> simp only [h3, ↓reduceIte]
    · rw [pderiv_comm_n0 (starEdge5 i 2) (starEdge5 i 3)]
  · change iterPderivStar i (insert 3 S) P = pderiv (starEdge5 i 3) (iterPderivStar i S P)
    have hq3 : (3 : Fin 4) ∉ S := hq
    dsimp only [iterPderivStar]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
      false_or, hq3]

theorem pderiv_zQuad_self_starEdge_indep (c₁ c₂ : K) (i : Fin 5) {p q : Fin 4} (hpq : p ≠ q) :
    pderiv (starEdge5 i q) (pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p))) = 0 := by
  have h1 : starEdge5 i p = mkEdge5 i (i.succAbove p) (Ne.symm (Fin.succAbove_ne i p)) := rfl
  rw [h1, pderiv_zQuad_self c₁ c₂ (Ne.symm (Fin.succAbove_ne i p)), map_sum]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hrne : r ≠ slot5 (i.succAbove p) i := (Finset.mem_erase.mp hr).1
  have hed_ne : starEdge5 i q ≠ starEdge5 (i.succAbove p) r := by
    have : ∀ (i' : Fin 5) (p' q' : Fin 4), p' ≠ q' → ∀ (r' : Fin 4), r' ≠ slot5 (i'.succAbove p') i' →
        starEdge5 i' q' ≠ starEdge5 (i'.succAbove p') r' := by decide
    exact this i p q hpq r hrne
  rw [Derivation.leibniz, pderiv_C, pderiv_X_of_ne hed_ne]; simp

theorem iterPderivStar_upperQuad (c₁ c₂ : K) (i : Fin 5) (S : Finset (Fin 4)) (F : MvPolynomial Var10 K) :
    iterPderivStar i S (eval₂ C (upperQuadMap c₁ c₂ i) F) =
      eval₂ C (upperQuadMap c₁ c₂ i) (iterPderivW S F) *
        ∏ p ∈ S, pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [iterPderivStar_empty, iterPderivW_empty]
  | insert q S hq ih =>
    rw [iterPderivStar_insert i hq, ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      pderiv_starEdge5_upperQuad, iterPderivW_insert hq]
    have hprod0 : pderiv (starEdge5 i q) (∏ p ∈ S, pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p))) = 0 := by
      clear ih F
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have hqa : a ≠ q := fun h ↦ hq (h ▸ Finset.mem_insert_self a s)
        have hq' : q ∉ s := fun h ↦ hq (Finset.mem_insert_of_mem h)
        rw [pderiv_zQuad_self_starEdge_indep c₁ c₂ i hqa, ihs hq']; ring
    rw [hprod0, mul_zero, zero_add, Finset.prod_insert hq]; ring

/-- **10-Line `k₃ = 2` Universal Closure (`d ≤ 16`, ALL `(c₁, c₂) ≠ (0, 0)`, ALL `D ≥ 2`):**
if `F : MvPolynomial Var10 K` is multiaffine with `F.coeff 0 = 0`, and
`eval₂ C (upperQuadMap c₁ c₂ i) F = eval₂ C (upperQuadMap c₁ c₂ 0) F` for all `i : Fin 5`,
then **`F = 0`**! -/
theorem k3_quad_eq_zero [CharZero K] {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    {F : MvPolynomial Var10 K} (hMA : IsMA F) (hF0 : F.coeff 0 = 0)
    (hinv : ∀ i : Fin 5, eval₂ C (upperQuadMap c₁ c₂ i) F = eval₂ C (upperQuadMap c₁ c₂ 0) F) :
    F = 0 := by
  classical
  set r_max := wdeg wOnlyWt F
  by_cases hr0 : r_max = 0
  · refine pure_V_invariant_eq_zero (upperQuadMap c₁ c₂) (fun _ _ ↦ rfl) hF0 ?_ hinv
    intro q
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
    have hle : wdegMon wOnlyWt m ≤ r_max := Finset.le_sup hm
    rw [hr0] at hle
    have hqle : m (Sum.inr q) ≤ wdegMon wOnlyWt m := by
      unfold wdegMon; rw [Finsupp.sum]
      by_cases hmem : Sum.inr q ∈ m.support
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem).trans' (by simp [wOnlyWt])
      · have : m (Sum.inr q) = 0 := Finsupp.notMem_support_iff.mp hmem; omega
    omega
  · exfalso
    have hFne : F ≠ 0 := fun h0 ↦ hr0 (by simp [r_max, h0, wdeg_zero])
    -- Pick a monomial `m₀ ∈ F.support` realizing `wdegMon wOnlyWt m₀ = r_max ≥ 1`!
    obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.mpr hFne) (wdegMon wOnlyWt)
    let T₀ : Finset (Fin 4) := Finset.univ.filter (fun q ↦ m₀ (Sum.inr q) ≠ 0)
    have hTcard : T₀.card = r_max := by
      have h1 : r_max = wdegMon wOnlyWt m₀ := hmax
      rw [h1]; unfold wdegMon; rw [Finsupp.sum]
      have hsum_eq : (∑ v ∈ m₀.support, wOnlyWt v * m₀ v) = ∑ q ∈ T₀, 1 := by
        have hsub : T₀.image Sum.inr ⊆ m₀.support := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
          exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hq).2
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun a _ b _ h ↦ Sum.inr.inj h)]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hpos : 0 < m₀ (Sum.inr q) := Nat.pos_of_ne_zero (Finset.mem_filter.mp hq).2
          have hle1 : m₀ (Sum.inr q) ≤ 1 := (monomial_le_degreeOf (Sum.inr q) hm₀).trans (hMA (Sum.inr q))
          have heq1 : m₀ (Sum.inr q) = 1 := by omega
          simp [wOnlyWt, heq1]
        · intro v hv hnot
          cases v with
          | inl _ => simp [wOnlyWt]
          | inr q =>
            exfalso; apply hnot
            exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finsupp.mem_support_iff.mp hv⟩, rfl⟩
      rw [hsum_eq, Finset.sum_const, smul_eq_mul, mul_one]
    have hTne : T₀.Nonempty := Finset.card_pos.mp (by omega)
    -- At most one of `{c₂, c₁, -(c₁+c₂)}` vanishes!
    have hex_bad : ∃ bad : Fin 3, ∀ cl : Fin 3, cl ≠ bad →
        (cl = 0 → c₂ ≠ 0) ∧ (cl = 1 → c₁ ≠ 0) ∧ (cl = 2 → -(c₁ + c₂) ≠ 0) := by
      by_cases h2 : c₂ = 0
      · have h1ne : c₁ ≠ 0 := hc.resolve_right (not_not.mpr h2)
        refine ⟨0, fun cl hcl ↦ ⟨fun h ↦ absurd h hcl, fun _ ↦ h1ne, fun _ h0 ↦ ?_⟩⟩
        rw [h2, add_zero, neg_eq_zero] at h0; exact h1ne h0
      · by_cases h1 : c₁ = 0
        · refine ⟨1, fun cl hcl ↦ ⟨fun _ ↦ h2, fun h ↦ absurd h hcl, fun _ h0 ↦ ?_⟩⟩
          rw [h1, zero_add, neg_eq_zero] at h0; exact h2 h0
        · exact ⟨2, fun cl hcl ↦ ⟨fun _ ↦ h2, fun _ ↦ h1, fun h ↦ absurd h hcl⟩⟩
    obtain ⟨bad, hbad⟩ := hex_bad
    obtain ⟨i, q₀, hq₀, hwit⟩ := k3_quad_star_witness_decide T₀ hTne bad
    set a : Fin 5 := i.succAbove q₀
    -- Differentiate `P := eval₂ C (upperQuadMap c₁ c₂ i) F` over `T₀` along star-`i`!
    set P : MvPolynomial Edge5 K := eval₂ C (upperQuadMap c₁ c₂ i) F
    -- 1. UPPER BOUND on `deg_{star_a}(iterPderivStar i T₀ P) ≤ r_max - 1`:
    have hP_deg : wdeg (starWt a) P ≤ r_max := by
      have heq : P = eval₂ C (upperQuadMap c₁ c₂ a) F := by dsimp only [P]; rw [hinv i, hinv a]
      rw [heq]; exact wdeg_star_upperQuad_le c₁ c₂ a F
    have hLHS_deg : wdeg (starWt a) (iterPderivStar i T₀ P) ≤ r_max - 1 := by
      -- Peel `q₀` last, since `starEdge5 i q₀` IS in `star_a` (`starWt a = 1`)!
      have hins : insert q₀ (T₀.erase q₀) = T₀ := Finset.insert_erase hq₀
      rw [← hins, iterPderivStar_insert i (Finset.notMem_erase q₀ T₀)]
      have hsub_le : ∀ S : Finset (Fin 4), wdeg (starWt a) (iterPderivStar i S P) ≤ r_max := by
        intro S; induction S using Finset.induction_on with
        | empty => simpa [iterPderivStar_empty] using hP_deg
        | insert p s hp ihs =>
          rw [iterPderivStar_insert i hp]
          exact (wdeg_pderiv_le (starWt a) _ _).trans (Nat.sub_le _ _ |>.trans ihs)
      have hwt_q0 : starWt a (starEdge5 i q₀) = 1 := by
        have : inStar5 (i.succAbove q₀) (starEdge5 i q₀) = true :=
          (by decide : ∀ (i' : Fin 5) (q' : Fin 4), inStar5 (i'.succAbove q') (starEdge5 i' q') = true) i q₀
        simp [starWt, a, this]
      exact (wdeg_pderiv_le (starWt a) (starEdge5 i q₀) _).trans
        (by rw [hwt_q0]; exact Nat.sub_le_sub_right (hsub_le _) 1)
    -- 2. LOWER BOUND on `deg_{star_a}(RHS) ≥ r_max`:
    -- First show `iterPderivW T₀ F` is NONZERO and has ZERO `W`-degree (`∀ q, degreeOf (Sum.inr q) = 0`)!
    have hcoeff_iterW : ∀ (S : Finset (Fin 4)) (m : Var10 →₀ ℕ),
        (iterPderivW S F).coeff m =
          (∏ q ∈ S, ((m (Sum.inr q) + 1 : ℕ) : K)) *
            F.coeff (m + ∑ q ∈ S, Finsupp.single (Sum.inr q) 1) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro m; simp [iterPderivW_empty]
      | insert q s hq ih =>
        intro m
        rw [iterPderivW_insert hq, coeff_pderiv, ih, Finset.prod_insert hq, Finset.sum_insert hq]
        have hadd : m + Finsupp.single (Sum.inr q) 1 + ∑ x ∈ s, Finsupp.single (Sum.inr x) 1 =
            m + (Finsupp.single (Sum.inr q) 1 + ∑ x ∈ s, Finsupp.single (Sum.inr x) 1) := by abel
        rw [hadd]
        have hpr_eq : (∏ x ∈ s, ((((m + Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ) (Sum.inr x)) + 1 : ℕ) : K)) =
            ∏ x ∈ s, ((m (Sum.inr x) + 1 : ℕ) : K) := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxq : x ≠ q := fun h ↦ hq (h ▸ hx)
          simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h ↦ hxq (Sum.inr.inj h))]
        rw [hpr_eq]; push_cast; ring
    -- Evaluate at `m₁ := m₀ - ∑ q ∈ T₀, Finsupp.single (Sum.inr q) 1`:
    let m₁ : Var10 →₀ ℕ := m₀ - ∑ q ∈ T₀, Finsupp.single (Sum.inr q) 1
    have hm₁_add : m₁ + ∑ q ∈ T₀, Finsupp.single (Sum.inr q) 1 = m₀ := by
      ext v
      simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
      cases v with
      | inl e => simp
      | inr q =>
        by_cases hq : q ∈ T₀
        · rw [Finset.sum_eq_single q]
          · simp only [↓reduceIte]
            have hpos : 0 < m₀ (Sum.inr q) := Nat.pos_of_ne_zero (Finset.mem_filter.mp hq).2
            omega
          · intro x _ hxq; simp [show (Sum.inr x : Var10) ≠ Sum.inr q from fun h ↦ hxq (Sum.inr.inj h)]
          · intro h; exact absurd hq h
        · rw [Finset.sum_eq_zero (fun x hx ↦ by
            simp [show (Sum.inr x : Var10) ≠ Sum.inr q from fun h ↦ hq (Sum.inr.inj h ▸ hx)])]
          omega
    have hFT_ne : iterPderivW T₀ F ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun Q : MvPolynomial Var10 K ↦ Q.coeff m₁) h0
      rw [hcoeff_iterW, hm₁_add, MvPolynomial.coeff_zero] at hc0
      have hpr_ne : (∏ q ∈ T₀, ((m₁ (Sum.inr q) + 1 : ℕ) : K)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q _ ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact mem_support_iff.mp hm₀ ((mul_eq_zero.mp hc0).resolve_left hpr_ne)
    have hFT_noW : ∀ q : Fin 4, (iterPderivW T₀ F).degreeOf (Sum.inr q) = 0 := by
      intro q
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hne := mem_support_iff.mp hm
      rw [hcoeff_iterW] at hne
      have hpm : m + ∑ x ∈ T₀, Finsupp.single (Sum.inr x) 1 ∈ F.support :=
        mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hle : wdegMon wOnlyWt (m + ∑ x ∈ T₀, Finsupp.single (Sum.inr x) 1) ≤ r_max :=
        Finset.le_sup hpm
      rw [wdegMon_add] at hle
      have hsum_T : wdegMon wOnlyWt (∑ x ∈ T₀, Finsupp.single (Sum.inr x) 1) = r_max := by
        rw [← hTcard]
        clear hle hpm hne hm m hm₀ hmax hTcard hTne hq₀ hwit hP_deg hLHS_deg hFT_ne m₁ hm₁_add
        induction T₀ using Finset.induction_on with
        | empty => simp [wdegMon]
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, wdegMon_add, Finset.card_insert_of_notMem hx, ih]
          simp [wdegMon, wOnlyWt]; omega
      rw [hsum_T] at hle
      have hmq : m (Sum.inr q) ≤ wdegMon wOnlyWt m := by
        unfold wdegMon; rw [Finsupp.sum]
        by_cases hmem : Sum.inr q ∈ m.support
        · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem).trans' (by simp [wOnlyWt])
        · have : m (Sum.inr q) = 0 := Finsupp.notMem_support_iff.mp hmem; omega
      omega
    -- Because `iterPderivW T₀ F` has zero `W`-degree and `upEdge5 i` is injective, `eval₂ C (upperQuadMap c₁ c₂ i) (iterPderivW T₀ F) ≠ 0`!
    have hEvFT_ne : eval₂ C (upperQuadMap c₁ c₂ i) (iterPderivW T₀ F) ≠ 0 := by
      let emb : Var10 → Edge5 := fun v ↦ match v with | Sum.inl e => upEdge5 i e | Sum.inr q => starEdge5 i q
      have hemb : Function.Injective emb := by
        intro v₁ v₂ h
        cases v₁ <;> cases v₂
        · exact congrArg Sum.inl (upEdge5_injective i h)
        · exact absurd h.symm (starEdge5_ne_upEdge5 i _ _)
        · exact absurd h (starEdge5_ne_upEdge5 i _ _)
        · exact congrArg Sum.inr (starEdge5_injective i h)
      have heq : eval₂ C (upperQuadMap c₁ c₂ i) (iterPderivW T₀ F) = rename emb (iterPderivW T₀ F) := by
        rw [rename_eq]
        change eval₂ C (upperQuadMap c₁ c₂ i) (iterPderivW T₀ F) = eval₂ C (fun v ↦ X (emb v)) (iterPderivW T₀ F)
        conv_lhs => rw [(iterPderivW T₀ F).as_sum, eval₂_sum]
        conv_rhs => rw [(iterPderivW T₀ F).as_sum, eval₂_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [eval₂_monomial, eval₂_monomial]
        congr 1
        refine Finsupp.prod_congr fun v hv ↦ ?_
        cases v with
        | inl e => rfl
        | inr q =>
          exfalso
          have hpos : 0 < m (Sum.inr q) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hle := monomial_le_degreeOf (Sum.inr q) hm
          rw [hFT_noW q] at hle; omega
      rw [heq]
      intro h0
      exact hFT_ne (MvPolynomial.rename_injective emb hemb (by simpa using h0))
    -- Now show every factor `pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p))` (`p ∈ T₀`) is NONZERO
    -- and has `wdeg (starWt a) = 1`!
    have hfac_props (p : Fin 4) (hp : p ∈ T₀) :
        let L := pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p))
        L ≠ 0 ∧ 1 ≤ wdeg (starWt a) L := by
      intro L
      have hL : L = ∑ r ∈ Finset.univ.erase (slot5 (i.succAbove p) i),
          C (g2PairCoeff c₁ c₂ (slot5 (i.succAbove p) i) r) * X (starEdge5 (i.succAbove p) r) :=
        pderiv_zQuad_self c₁ c₂ (Ne.symm (Fin.succAbove_ne i p))
      by_cases hpq : p = q₀
      · subst hpq
        -- For `p = q₀`, `i.succAbove q₀ = a`, so ALL 3 edges `starEdge5 a r` are in `star_a` (`starWt a = 1`),
        -- and at least ONE `r ≠ slot5 a i` has `g2PairCoeff ≠ 0`!
        have hex_r : ∃ r : Fin 4, r ≠ slot5 a i ∧ g2Class (slot5 a i) r ≠ bad :=
          (by decide : ∀ (a' i' : Fin 5) (bad' : Fin 3), ∃ r : Fin 4, r ≠ slot5 a' i' ∧ g2Class (slot5 a' i') r ≠ bad') a i bad
        obtain ⟨r₀, hr₀_ne, hr₀_cl⟩ := hex_r
        have hc_ne : g2PairCoeff c₁ c₂ (slot5 a i) r₀ ≠ 0 :=
          g2PairCoeff_ne_zero_of_class_ne hbad (Ne.symm hr₀_ne) hr₀_cl
        have hcoeff_ne : L.coeff (Finsupp.single (starEdge5 a r₀) 1) ≠ 0 := by
          rw [hL, coeff_sum, Finset.sum_eq_single r₀]
          · rw [coeff_C_mul, coeff_X', if_pos rfl, mul_one]; exact hc_ne
          · intro r _ hrr₀
            have hne : starEdge5 a r₀ ≠ starEdge5 a r := fun h ↦ hrr₀ (starEdge5_injective a h).symm
            rw [coeff_C_mul, coeff_X']
            have hsing_ne : Finsupp.single (starEdge5 a r) 1 ≠ Finsupp.single (starEdge5 a r₀) 1 := by
              intro h
              have h1 := congrArg (fun g : Edge5 →₀ ℕ ↦ g (starEdge5 a r₀)) h
              rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
              exact zero_ne_one h1
            rw [if_neg hsing_ne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hr₀_ne, Finset.mem_univ _⟩) hnot
        refine ⟨fun h0 ↦ hcoeff_ne (by simp [h0]), ?_⟩
        have hle := Finset.le_sup (f := wdegMon (starWt a)) (mem_support_iff.mpr hcoeff_ne)
        have h1 : wdegMon (starWt a) (Finsupp.single (starEdge5 a r₀) 1) = 1 := by
          simp [wdegMon, starWt, inStar5_starEdge5]
        exact h1 ▸ hle
      · -- For `p ≠ q₀`, let `k := i.succAbove p` (`k ≠ a, i`), and `r₀ := slot5 k a`!
        let k : Fin 5 := i.succAbove p
        let r₀ : Fin 4 := slot5 k a
        have hka : k ≠ a := fun h ↦ hpq (Fin.succAbove_right_injective h)
        have hki : k ≠ i := Fin.succAbove_ne i p
        have hr₀_ne : r₀ ≠ slot5 k i := fun h ↦ by
          have := congrArg k.succAbove h
          rw [succAbove_slot5 (Ne.symm hka), succAbove_slot5 (Ne.symm hki)] at this
          exact Fin.succAbove_ne i q₀ this
        have hr₀_cl : g2Class (slot5 k i) r₀ ≠ bad := by
          have hsym : g2Class (slot5 k i) r₀ = g2Class r₀ (slot5 k i) :=
            (by decide : ∀ u v : Fin 4, g2Class u v = g2Class v u) (slot5 k i) r₀
          rw [hsym]; exact hwit p hp hpq
        have hc_ne : g2PairCoeff c₁ c₂ (slot5 k i) r₀ ≠ 0 :=
          g2PairCoeff_ne_zero_of_class_ne hbad (Ne.symm hr₀_ne) hr₀_cl
        have hcoeff_ne : L.coeff (Finsupp.single (starEdge5 k r₀) 1) ≠ 0 := by
          rw [hL, coeff_sum, Finset.sum_eq_single r₀]
          · rw [coeff_C_mul, coeff_X', if_pos rfl, mul_one]; exact hc_ne
          · intro r _ hrr₀
            have hne : starEdge5 k r₀ ≠ starEdge5 k r := fun h ↦ hrr₀ (starEdge5_injective k h).symm
            rw [coeff_C_mul, coeff_X']
            have hsing_ne : Finsupp.single (starEdge5 k r) 1 ≠ Finsupp.single (starEdge5 k r₀) 1 := by
              intro h
              have h1 := congrArg (fun g : Edge5 →₀ ℕ ↦ g (starEdge5 k r₀)) h
              rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
              exact zero_ne_one h1
            rw [if_neg hsing_ne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hr₀_ne, Finset.mem_univ _⟩) hnot
        refine ⟨fun h0 ↦ hcoeff_ne (by simp [h0]), ?_⟩
        have hle := Finset.le_sup (f := wdegMon (starWt a)) (mem_support_iff.mpr hcoeff_ne)
        have hin : inStar5 a (starEdge5 k r₀) = true := by
          have : starEdge5 k (slot5 k a) = mkEdge5 k a hka := starEdge5_eq_mkEdge5 hka
          dsimp only [r₀]; rw [this]
          exact (by decide : ∀ (k' a' : Fin 5) (h' : k' ≠ a'), inStar5 a' (mkEdge5 k' a' h') = true) k a hka
        have h1 : wdegMon (starWt a) (Finsupp.single (starEdge5 k r₀) 1) = 1 := by
          simp [wdegMon, starWt, hin]
        exact h1 ▸ hle
    -- Multiply out using `wdeg_mul_eq`!
    have hprod_props :
        (∏ p ∈ T₀, pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p))) ≠ 0 ∧
        T₀.card ≤ wdeg (starWt a) (∏ p ∈ T₀, pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p))) := by
      have hgen (S : Finset (Fin 4)) (hS : S ⊆ T₀) :
          (∏ p ∈ S, pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p))) ≠ 0 ∧
          S.card ≤ wdeg (starWt a) (∏ p ∈ S, pderiv (starEdge5 i p) (zQuad c₁ c₂ (i.succAbove p))) := by
        induction S using Finset.induction_on with
        | empty => simp [wdeg_C]
        | insert p s hp ih =>
          have hpT : p ∈ T₀ := hS (Finset.mem_insert_self p s)
          have hsT : s ⊆ T₀ := fun x hx ↦ hS (Finset.mem_insert_of_mem hx)
          obtain ⟨hLne, hLdeg⟩ := hfac_props p hpT
          obtain ⟨hPne, hPdeg⟩ := ih hsT
          rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
          refine ⟨mul_ne_zero hLne hPne, ?_⟩
          rw [wdeg_mul_eq (starWt a) hLne hPne]
          omega
      exact hgen T₀ (Finset.Subset.refl T₀)
    have hRHS_deg : r_max ≤ wdeg (starWt a) (iterPderivStar i T₀ P) := by
      rw [iterPderivStar_upperQuad, wdeg_mul_eq (starWt a) hEvFT_ne hprod_props.1]
      omega
    omega

end K3Quad

/-! ## 3. `k₃ = 1` Universal Closure (`k3_lin_eq_zero`) -/

section K3Lin

variable {K : Type*} [Field K]

/-- The linear edge form `z_j = ∑_{r : Fin 4} a_r * e_{j, j.succAbove r}` at vertex `j : Fin 5`. -/
def zLin (a : Fin 4 → K) (j : Fin 5) : MvPolynomial Edge5 K :=
  ∑ r : Fin 4, C (a r) * X (starEdge5 j r)

/-- The `upper_i` linear substitution map `Var10 → K[Edge5]` for `k₃ = 1`. -/
def upperLinMap (a : Fin 4 → K) (i : Fin 5) : Var10 → MvPolynomial Edge5 K
  | Sum.inl e => X (upEdge5 i e)
  | Sum.inr q => zLin a (i.succAbove q)

theorem pderiv_starEdge_zLin (a : Fin 4 → K) {i j : Fin 5} (hij : i ≠ j) :
    pderiv (mkEdge5 i j hij) (zLin a j) = C (a (slot5 j i)) := by
  have hmk : mkEdge5 i j hij = starEdge5 j (slot5 j i) := by
    rw [mkEdge5_symm hij, ← starEdge5_eq_mkEdge5 (Ne.symm hij)]
  rw [hmk, zLin, map_sum, Finset.sum_eq_single (slot5 j i)]
  · rw [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same]; simp
  · intro r _ hr
    have hne : starEdge5 j (slot5 j i) ≠ starEdge5 j r := fun h ↦ hr (starEdge5_injective j h).symm
    rw [Derivation.leibniz, pderiv_C, pderiv_X_of_ne hne]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pderiv_other_zLin (a : Fin 4 → K) {i j k : Fin 5} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    pderiv (mkEdge5 i j hij) (zLin a k) = 0 := by
  rw [zLin, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hne : mkEdge5 i j hij ≠ starEdge5 k r :=
    (by decide : ∀ (i' j' k' : Fin 5) (h' : i' ≠ j'), k' ≠ i' → k' ≠ j' → ∀ r' : Fin 4,
      mkEdge5 i' j' h' ≠ starEdge5 k' r') i j k hij hki hkj r
  rw [Derivation.leibniz, pderiv_C, pderiv_X_of_ne hne]; simp

/-- Differentiating `eval₂ C (upperLinMap a i) F` along `mkEdge5 i j hij` gives
`a (slot5 j i) * eval₂ C (upperLinMap a i) (pderiv (Sum.inr (slot5 i j)) F)`! -/
theorem pderiv_edge_upperLin (a : Fin 4 → K) {i j : Fin 5} (hij : i ≠ j) (F : MvPolynomial Var10 K) :
    pderiv (mkEdge5 i j hij) (eval₂ C (upperLinMap a i) F) =
      C (a (slot5 j i)) * eval₂ C (upperLinMap a i) (pderiv (Sum.inr (slot5 i j)) F) := by
  rw [pderiv_eval₂_C]
  rw [Finset.sum_eq_single (Sum.inr (slot5 i j))]
  · simp only [upperLinMap, succAbove_slot5 (Ne.symm hij), pderiv_starEdge_zLin a hij]; ring
  · intro v _ hv
    cases v with
    | inl e =>
      have hne : mkEdge5 i j hij ≠ upEdge5 i e := by
        rw [← starEdge5_eq_mkEdge5 hij]; exact starEdge5_ne_upEdge5 i _ e
      simp only [upperLinMap]
      rw [pderiv_X_of_ne hne, mul_zero]
    | inr q =>
      have hq : q ≠ slot5 i j := fun h ↦ hv (congrArg Sum.inr h)
      have hki : i.succAbove q ≠ i := Fin.succAbove_ne i q
      have hkj : i.succAbove q ≠ j := fun h ↦ hq (by rw [← h, slot5_succAbove])
      simp only [upperLinMap, pderiv_other_zLin a hij hki hkj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **10-Edge Derivative Identity:** if `eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F`
for all `i : Fin 5`, then for ALL `i ≠ j` in `Fin 5`:
`C (a (slot5 j i)) * eval₂ C (upperLinMap a i) (pderiv (Sum.inr (slot5 i j)) F) =`
`C (a (slot5 i j)) * eval₂ C (upperLinMap a j) (pderiv (Sum.inr (slot5 j i)) F)`! -/
theorem edge_deriv_eq_upperLin {a : Fin 4 → K} {F : MvPolynomial Var10 K}
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F)
    {i j : Fin 5} (hij : i ≠ j) :
    C (a (slot5 j i)) * eval₂ C (upperLinMap a i) (pderiv (Sum.inr (slot5 i j)) F) =
      C (a (slot5 i j)) * eval₂ C (upperLinMap a j) (pderiv (Sum.inr (slot5 j i)) F) := by
  rw [← pderiv_edge_upperLin a hij F, ← pderiv_edge_upperLin a (Ne.symm hij) F,
    mkEdge5_symm hij, hinv i, hinv j]

/-- Helper: map a non-star edge of `i` back to `Pair4`. -/
private def invUpEdge5 (i : Fin 5) (ed : Edge5) : Option Pair4 :=
  if h : ed.val.1 ≠ i ∧ ed.val.2 ≠ i then
    some (mkPair4 (slot5 i ed.val.1) (slot5 i ed.val.2) (fun heq ↦ by
      have := congrArg i.succAbove heq
      rw [succAbove_slot5 h.1, succAbove_slot5 h.2] at this
      exact ne_of_lt ed.property this))
  else none

private theorem invUpEdge5_upEdge5 (i : Fin 5) (e : Pair4) :
    invUpEdge5 i (upEdge5 i e) = some e := by
  revert i e; decide

private theorem invUpEdge5_starEdge5 (i : Fin 5) (q : Fin 4) :
    invUpEdge5 i (starEdge5 i q) = none := by
  revert i q; decide

private theorem invUpEdge5_other_star (i : Fin 5) (q r : Fin 4) (hr : r ≠ slot5 (i.succAbove q) i) :
    invUpEdge5 i (starEdge5 (i.succAbove q) r) =
      some (mkPair4 q (slot5 i ((i.succAbove q).succAbove r)) (by
        have h : ∀ (i' : Fin 5) (q' r' : Fin 4), r' ≠ slot5 (i'.succAbove q') i' →
            q' ≠ slot5 i' ((i'.succAbove q').succAbove r') := by decide
        exact h i q r hr)) := by
  revert i q r hr; decide

/-- **Invertibility of `upperLinMap a i`:** whenever `∀ k ≠ i, a (slot5 k i) ≠ 0`,
`eval₂ C (upperLinMap a i)` is INJECTIVE on `MvPolynomial Var10 K`! -/
theorem eval₂_upperLinMap_injective {a : Fin 4 → K} {i : Fin 5}
    (hi : ∀ k : Fin 5, k ≠ i → a (slot5 k i) ≠ 0) :
    Function.Injective (eval₂ C (upperLinMap a i) : MvPolynomial Var10 K → MvPolynomial Edge5 K) := by
  let invMap : Edge5 → MvPolynomial Var10 K := fun ed ↦
    match invUpEdge5 i ed with
    | some e => X (Sum.inl e)
    | none =>
      let k : Fin 5 := if ed.val.1 = i then ed.val.2 else ed.val.1
      let q : Fin 4 := slot5 i k
      C (a (slot5 k i))⁻¹ *
        (X (Sum.inr q) - ∑ r ∈ Finset.univ.erase (slot5 k i),
          C (a r) * match invUpEdge5 i (starEdge5 k r) with | some e => X (Sum.inl e) | none => 0)
  have hcomp (v : Var10) : eval₂ C invMap (upperLinMap a i v) = X v := by
    cases v with
    | inl e =>
      simp only [upperLinMap, eval₂_X, invMap, invUpEdge5_upEdge5]
    | inr q =>
      simp only [upperLinMap, zLin, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
      set k : Fin 5 := i.succAbove q
      have hki : k ≠ i := Fin.succAbove_ne i q
      have haki : a (slot5 k i) ≠ 0 := hi k hki
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (slot5 k i))]
      have hstar_eq : starEdge5 k (slot5 k i) = starEdge5 i q :=
        (by decide : ∀ (i' : Fin 5) (q' : Fin 4), starEdge5 (i'.succAbove q') (slot5 (i'.succAbove q') i') = starEdge5 i' q') i q
      have hk_eq : (if (starEdge5 i q).val.1 = i then (starEdge5 i q).val.2 else (starEdge5 i q).val.1) = k :=
        (by decide : ∀ (i' : Fin 5) (q' : Fin 4),
          (if (starEdge5 i' q').val.1 = i' then (starEdge5 i' q').val.2 else (starEdge5 i' q').val.1) = i'.succAbove q') i q
      have hq_eq : slot5 i k = q := slot5_succAbove i q
      have hterm0 : C (a (slot5 k i)) * invMap (starEdge5 k (slot5 k i)) =
          X (Sum.inr q) - ∑ r ∈ Finset.univ.erase (slot5 k i),
            C (a r) * match invUpEdge5 i (starEdge5 k r) with | some e => X (Sum.inl e) | none => 0 := by
        rw [hstar_eq]
        dsimp only [invMap]
        rw [invUpEdge5_starEdge5]
        simp only [hk_eq, hq_eq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ haki, map_one, one_mul]
      have hterm_other (r : Fin 4) (hr : r ∈ Finset.univ.erase (slot5 k i)) :
          C (a r) * invMap (starEdge5 k r) =
            C (a r) * match invUpEdge5 i (starEdge5 k r) with | some e => X (Sum.inl e) | none => 0 := by
        have hrne : r ≠ slot5 k i := (Finset.mem_erase.mp hr).1
        have hsome := invUpEdge5_other_star i q r hrne
        dsimp only [invMap]
        rw [show starEdge5 k r = starEdge5 (i.succAbove q) r from rfl, hsome]
      rw [hterm0, Finset.sum_congr rfl hterm_other]
      ring
  intro P Q hPQ
  have hL (R : MvPolynomial Var10 K) : eval₂ C invMap (eval₂ C (upperLinMap a i) R) = R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v hp => simp [hp, hcomp]
  rw [← hL P, ← hL Q, hPQ]

/-- Whenever `a ≠ 0` and `∑ q, a q = 0`, at least one `i₀ ∈ {0, 2, 4}` has `upperLinMap a i₀` invertible! -/
theorem exists_invertible_face_of_sum_zero {a : Fin 4 → K} (hsum : ∑ q : Fin 4, a q = 0)
    (hne : ∃ q : Fin 4, a q ≠ 0) :
    ∃ i₀ : Fin 5, ∀ k : Fin 5, k ≠ i₀ → a (slot5 k i₀) ≠ 0 := by
  by_cases h0 : a 0 ≠ 0
  · refine ⟨0, fun k hk ↦ ?_⟩
    have : slot5 k 0 = 0 := by revert k hk; decide
    rw [this]; exact h0
  · push Not at h0
    by_cases h3 : a 3 ≠ 0
    · refine ⟨4, fun k hk ↦ ?_⟩
      have : slot5 k 4 = 3 := by revert k hk; decide
      rw [this]; exact h3
    · push Not at h3
      have h12 : a 1 + a 2 = 0 := by
        rw [Fin.sum_univ_four, h0, h3, zero_add, add_zero] at hsum; exact hsum
      have h1 : a 1 ≠ 0 := by
        intro h10
        have h20 : a 2 = 0 := by linear_combination h12 - h10
        obtain ⟨q, hq⟩ := hne
        fin_cases q <;> simp_all
      have h2 : a 2 ≠ 0 := fun h20 ↦ h1 (by linear_combination h12 - h20)
      refine ⟨2, fun k hk ↦ ?_⟩
      have : slot5 k 2 = 1 ∨ slot5 k 2 = 2 := by revert k hk; decide
      rcases this with hs | hs <;> rw [hs]
      · exact h1
      · exact h2

/-- Immediate consequence: if `a q = 0`, then `pderiv (Sum.inr q) F = 0`! -/
theorem pderiv_W_eq_zero_of_a_eq_zero {a : Fin 4 → K} (hsum : ∑ q : Fin 4, a q = 0)
    (hne : ∃ q : Fin 4, a q ≠ 0) {F : MvPolynomial Var10 K}
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F)
    {q : Fin 4} (haq : a q = 0) :
    pderiv (Sum.inr q) F = 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_invertible_face_of_sum_zero hsum hne
  let j : Fin 5 := i₀.succAbove q
  have hij : i₀ ≠ j := Ne.symm (Fin.succAbove_ne i₀ q)
  have hed := edge_deriv_eq_upperLin hinv hij
  rw [slot5_succAbove, haq, map_zero, zero_mul] at hed
  have haki : a (slot5 j i₀) ≠ 0 := hi₀ j (Ne.symm hij)
  have hev0 : eval₂ C (upperLinMap a i₀) (pderiv (Sum.inr q) F) = 0 := by
    have := congrArg (C (a (slot5 j i₀))⁻¹ * ·) hed
    simp only [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ haki, map_one, one_mul] at this
    exact this
  exact eval₂_upperLinMap_injective hi₀ (by simpa using hev0)

set_option maxHeartbeats 400000 in
/-- **Two-Entry Adjacent Cases (`a 2 = a 3 = 0`, `a 0 = a 3 = 0`, `a 0 = a 1 = 0`):**
in each case, `F` reduces to a 3-variable multiaffine polynomial of degree `m ≥ 2` and vanishes! -/
private theorem k3_lin_two_adj_01 [CharZero K] {a : Fin 4 → K}
    (ha0 : a 0 ≠ 0) (ha1 : a 1 = -a 0) (ha2 : a 2 = 0) (ha3 : a 3 = 0)
    {F : MvPolynomial Var10 K} (hMA : IsMA F) (hF0 : F.coeff 0 = 0)
    (hdeg1 : ∀ v : Var10, F.coeff (Finsupp.single v 1) = 0)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F) :
    F = 0 := by
  classical
  have hsum : ∑ q : Fin 4, a q = 0 := by rw [Fin.sum_univ_four, ha1, ha2, ha3]; ring
  have hne : ∃ q : Fin 4, a q ≠ 0 := ⟨0, ha0⟩
  have hhi0 : ∀ k : Fin 5, k ≠ 0 → a (slot5 k 0) ≠ 0 := fun k hk ↦ by
    have : slot5 k 0 = 0 := by revert k hk; decide
    rw [this]; exact ha0
  -- On `upper_4`, all 4 edges in `star_4` enter `lower_0..3` at slot `3` (`a 3 = 0`), so `pderiv ed (eval₂ C (upperLinMap a 0) F) = 0`!
  -- On `upper_3`, all 4 edges in `star_3` enter at slot `2` or `3` (`a 2 = a 3 = 0`)!
  have hstar_zero (u : Fin 5) (hu : u = 3 ∨ u = 4) (q : Fin 4) :
      pderiv (starEdge5 u q) (eval₂ C (upperLinMap a 0) F) = 0 := by
    rw [← hinv u]
    have h1 : starEdge5 u q = mkEdge5 u (u.succAbove q) (Ne.symm (Fin.succAbove_ne u q)) := rfl
    rw [h1, pderiv_edge_upperLin]
    have ha_sl : a (slot5 (u.succAbove q) u) = 0 := by
      rcases hu with rfl | rfl
      · have : slot5 ((3 : Fin 5).succAbove q) 3 = 2 ∨ slot5 ((3 : Fin 5).succAbove q) 3 = 3 := by revert q; decide
        rcases this with h | h <;> rw [h] <;> assumption
      · have : slot5 ((4 : Fin 5).succAbove q) 4 = 3 := by revert q; decide
        rw [this]; exact ha3
    rw [ha_sl, map_zero, zero_mul]
  -- Pull back to `F` via `upper_0`: `W_2, W_3` vanish by `pderiv_W_eq_zero_of_a_eq_zero`,
  -- AND every `V`-variable `e ≠ (0, 1)` (`upEdge5 0 e` touches 3 or 4!) vanishes!
  have hW2 : pderiv (Sum.inr 2) F = 0 := pderiv_W_eq_zero_of_a_eq_zero hsum hne hinv ha2
  have hW3 : pderiv (Sum.inr 3) F = 0 := pderiv_W_eq_zero_of_a_eq_zero hsum hne hinv ha3
  have hV_other (e : Pair4) (he : e ≠ ⟨(0, 1), by decide⟩) : pderiv (Sum.inl e) F = 0 := by
    -- `upEdge5 0 e` is a star edge of `3` or `4`!
    have hex : ∃ (u : Fin 5) (q : Fin 4), (u = 3 ∨ u = 4) ∧ starEdge5 u q = upEdge5 0 e := by
      revert e he; decide
    obtain ⟨u, q, hu, hed⟩ := hex
    have h0 := hstar_zero u hu q
    rw [hed, pderiv_eval₂_C] at h0
    -- Compute `pderiv (upEdge5 0 e) (upperLinMap a 0 v)`:
    -- `Sum.inl e` gives `1`; `Sum.inl e'` (`e' ≠ e`) gives `0`; `Sum.inr 2, 3` have `pderiv F = 0`;
    -- `Sum.inr 0` (`zLin a 1`) and `Sum.inr 1` (`zLin a 2`): check coeff of `upEdge5 0 e` in `zLin a 1` and `zLin a 2`!
    -- For `e ≠ (0, 1)`, `upEdge5 0 e` touches 3 or 4, so its slot in `lower_1` or `lower_2` is `2` or `3`, where `a = 0`!!
    have hz0 (r : Fin 4) (hr : r = 0 ∨ r = 1) :
        pderiv (upEdge5 0 e) (zLin a ((0 : Fin 5).succAbove r)) = 0 := by
      rw [zLin, map_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hmatch : upEdge5 0 e = starEdge5 ((0 : Fin 5).succAbove r) s
      · have hs : s = 2 ∨ s = 3 :=
          (by decide : ∀ (e' : Pair4), e' ≠ ⟨(0, 1), by decide⟩ → ∀ (r' : Fin 4), (r' = 0 ∨ r' = 1) →
            ∀ (s' : Fin 4), upEdge5 0 e' = starEdge5 ((0 : Fin 5).succAbove r') s' → s' = 2 ∨ s' = 3)
            e he r hr s hmatch
        have has0 : a s = 0 := by rcases hs with rfl | rfl <;> assumption
        rw [has0, map_zero, zero_mul, map_zero]
      · rw [Derivation.leibniz, pderiv_C, pderiv_X_of_ne hmatch]; simp
    rw [Finset.sum_eq_single (Sum.inl e)] at h0
    · simp only [upperLinMap, pderiv_X_self, mul_one] at h0
      exact eval₂_upperLinMap_injective hhi0 (by simpa using h0)
    · intro v _ hve
      cases v with
      | inl e' =>
        have hne' : upEdge5 0 e ≠ upEdge5 0 e' := fun h ↦ hve (congrArg Sum.inl (upEdge5_injective 0 h.symm))
        simp only [upperLinMap]; rw [pderiv_X_of_ne hne', mul_zero]
      | inr r =>
        fin_cases r
        · change eval₂ C (upperLinMap a 0) (pderiv (Sum.inr 0) F) * pderiv (upEdge5 0 e) (zLin a ((0 : Fin 5).succAbove 0)) = 0
          rw [hz0 0 (Or.inl rfl), mul_zero]
        · change eval₂ C (upperLinMap a 0) (pderiv (Sum.inr 1) F) * pderiv (upEdge5 0 e) (zLin a ((0 : Fin 5).succAbove 1)) = 0
          rw [hz0 1 (Or.inr rfl), mul_zero]
        · simp [hW2]
        · simp [hW3]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Now `F` depends ONLY on the 3 variables `v₀ := Sum.inl ⟨(0,1),_⟩`, `w₀ := Sum.inr 0`, `w₁ := Sum.inr 1`!
  let v₀ : Var10 := Sum.inl ⟨(0, 1), by decide⟩
  let w₀ : Var10 := Sum.inr 0
  let w₁ : Var10 := Sum.inr 1
  have hdeg_other (v : Var10) (h1 : v ≠ v₀) (h2 : v ≠ w₀) (h3 : v ≠ w₁) : F.degreeOf v = 0 := by
    cases v with
    | inl e => exact degreeOf_eq_zero_of_pderiv_eq_zero (hV_other e (fun h ↦ h1 (congrArg Sum.inl h)))
    | inr q =>
      fin_cases q
      · exact absurd rfl h2
      · exact absurd rfl h3
      · exact degreeOf_eq_zero_of_pderiv_eq_zero hW2
      · exact degreeOf_eq_zero_of_pderiv_eq_zero hW3
  -- Expand multiaffine `F` in the 3 variables `(v₀, w₀, w₁)` (4 coefficients: `c01, c02, c12, c012`)!
  let m01 : Var10 →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single w₀ 1
  let m02 : Var10 →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single w₁ 1
  let m12 : Var10 →₀ ℕ := Finsupp.single w₀ 1 + Finsupp.single w₁ 1
  let m012 : Var10 →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single w₀ 1 + Finsupp.single w₁ 1
  let c01 := F.coeff m01; let c02 := F.coeff m02; let c12 := F.coeff m12; let c012 := F.coeff m012
  have hF_eq : F = C c01 * X v₀ * X w₀ + C c02 * X v₀ * X w₁ + C c12 * X w₀ * X w₁ +
      C c012 * X v₀ * X w₀ * X w₁ := by
    ext m
    have hcoeff_rhs (m : Var10 →₀ ℕ) :
        (C c01 * X v₀ * X w₀ + C c02 * X v₀ * X w₁ + C c12 * X w₀ * X w₁ +
          C c012 * X v₀ * X w₀ * X w₁).coeff m =
          (if m01 = m then c01 else 0) + (if m02 = m then c02 else 0) +
          (if m12 = m then c12 else 0) + (if m012 = m then c012 else 0) := by
      have hm_eq (a : K) (u₁ u₂ : Var10) :
          C a * X u₁ * X u₂ = monomial (Finsupp.single u₁ 1 + Finsupp.single u₂ 1) a := by
        rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [mul_assoc]
      have hm3_eq (a : K) (u₁ u₂ u₃ : Var10) :
          C a * X u₁ * X u₂ * X u₃ =
            monomial (Finsupp.single u₁ 1 + Finsupp.single u₂ 1 + Finsupp.single u₃ 1) a := by
        rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [mul_assoc]
      rw [hm_eq, hm_eq, hm_eq, hm3_eq]
      simp only [MvPolynomial.coeff_add, coeff_monomial]
      rfl
    rw [hcoeff_rhs]
    by_cases hm_s : m ∈ F.support
    · have hle_other (v : Var10) (h1 : v ≠ v₀) (h2 : v ≠ w₀) (h3 : v ≠ w₁) : m v = 0 :=
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hm_s).trans (by rw [hdeg_other v h1 h2 h3]))
      have hle0 : m v₀ ≤ 1 := (monomial_le_degreeOf v₀ hm_s).trans (hMA v₀)
      have hle1 : m w₀ ≤ 1 := (monomial_le_degreeOf w₀ hm_s).trans (hMA w₀)
      have hle2 : m w₁ ≤ 1 := (monomial_le_degreeOf w₁ hm_s).trans (hMA w₁)
      have hne_pair : ∀ (p q : Var10 →₀ ℕ),
          (p, q) ∈ [(m01, m02), (m01, m12), (m01, m012), (m02, m12), (m02, m012), (m12, m012)] → p ≠ q := by
        intro p q hpq heq
        rcases List.mem_cons.mp hpq with h | hpq
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          have := congrArg (fun g : Var10 →₀ ℕ ↦ g w₀) heq; simp [m01, m02, v₀, w₀, w₁] at this
        · rcases List.mem_cons.mp hpq with h | hpq
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            have := congrArg (fun g : Var10 →₀ ℕ ↦ g v₀) heq; simp [m01, m12, v₀, w₀, w₁] at this
          · rcases List.mem_cons.mp hpq with h | hpq
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              have := congrArg (fun g : Var10 →₀ ℕ ↦ g w₁) heq; simp [m01, m012, v₀, w₀, w₁] at this
            · rcases List.mem_cons.mp hpq with h | hpq
              · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                have := congrArg (fun g : Var10 →₀ ℕ ↦ g v₀) heq; simp [m02, m12, v₀, w₀, w₁] at this
              · rcases List.mem_cons.mp hpq with h | hpq
                · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  have := congrArg (fun g : Var10 →₀ ℕ ↦ g w₀) heq; simp [m02, m012, v₀, w₀, w₁] at this
                · rcases List.mem_singleton.mp hpq with h
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  have := congrArg (fun g : Var10 →₀ ℕ ↦ g v₀) heq; simp [m12, m012, v₀, w₀, w₁] at this
      have hdecomp : m = 0 ∨ m = Finsupp.single v₀ 1 ∨ m = Finsupp.single w₀ 1 ∨ m = Finsupp.single w₁ 1 ∨
          m = m01 ∨ m = m02 ∨ m = m12 ∨ m = m012 := by
        have hmk (a0 a1 a2 : ℕ) (h0 : m v₀ = a0) (h1 : m w₀ = a1) (h2 : m w₁ = a2) :
            m = a0 • Finsupp.single v₀ 1 + a1 • Finsupp.single w₀ 1 + a2 • Finsupp.single w₁ 1 := by
          ext v
          by_cases hv0 : v = v₀
          · subst hv0; simp [h0, v₀, w₀, w₁]
          · by_cases hw0 : v = w₀
            · subst hw0; simp [h1, v₀, w₀, w₁]
            · by_cases hw1 : v = w₁
              · subst hw1; simp [h2, v₀, w₀, w₁]
              · simp [hle_other v hv0 hw0 hw1, hv0, hw0, hw1]
        have hcases : (m v₀ = 0 ∨ m v₀ = 1) ∧ (m w₀ = 0 ∨ m w₀ = 1) ∧ (m w₁ = 0 ∨ m w₁ = 1) := by omega
        rcases hcases with ⟨h0 | h0, h1 | h1, h2 | h2⟩ <;>
          have hm := hmk _ _ _ h0 h1 h2 <;> simp only [zero_smul, one_smul, zero_add, add_zero] at hm
        · exact Or.inl hm
        · exact Or.inr (Or.inr (Or.inr (Or.inl hm)))
        · exact Or.inr (Or.inr (Or.inl hm))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm))))))
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm))))))
      rcases hdecomp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact mem_support_iff.mp hm_s hF0
      · exfalso; exact mem_support_iff.mp hm_s (hdeg1 v₀)
      · exfalso; exact mem_support_iff.mp hm_s (hdeg1 w₀)
      · exfalso; exact mem_support_iff.mp hm_s (hdeg1 w₁)
      · rw [if_pos rfl, if_neg (hne_pair m01 m02 (by simp)).symm,
          if_neg (hne_pair m01 m12 (by simp)).symm, if_neg (hne_pair m01 m012 (by simp)).symm]; simp [c01]
      · rw [if_neg (hne_pair m01 m02 (by simp)), if_pos rfl,
          if_neg (hne_pair m02 m12 (by simp)).symm, if_neg (hne_pair m02 m012 (by simp)).symm]; simp [c02]
      · rw [if_neg (hne_pair m01 m12 (by simp)), if_neg (hne_pair m02 m12 (by simp)),
          if_pos rfl, if_neg (hne_pair m12 m012 (by simp)).symm]; simp [c12]
      · rw [if_neg (hne_pair m01 m012 (by simp)), if_neg (hne_pair m02 m012 (by simp)),
          if_neg (hne_pair m12 m012 (by simp)), if_pos rfl]; simp [c012]
    · have hc0 : F.coeff m = 0 := Classical.not_not.mp (by simpa [mem_support_iff] using hm_s)
      rw [hc0]
      split_ifs <;> simp_all [c01, c02, c12, c012]
  -- Evaluate `eval₂ C (upperLinMap a 0) F = eval₂ C (upperLinMap a 1) F` at 4 tiny edge assignments!
  let e01 : Edge5 := ⟨(0, 1), by decide⟩
  let e02 : Edge5 := ⟨(0, 2), by decide⟩
  let e12 : Edge5 := ⟨(1, 2), by decide⟩
  have heval_eq (x01 x02 x12 : K) :
      let f : Edge5 → K := fun ed ↦ if ed = e01 then x01 else if ed = e02 then x02 else if ed = e12 then x12 else 0
      c01 * x12 * (a 0 * (x01 - x12)) + c02 * x12 * (a 0 * (x02 - x12)) +
      c12 * (a 0 * (x01 - x12)) * (a 0 * (x02 - x12)) +
      c012 * x12 * (a 0 * (x01 - x12)) * (a 0 * (x02 - x12)) =
      c01 * x02 * (a 0 * (x01 - x02)) + c02 * x02 * (a 0 * (x02 - x12)) +
      c12 * (a 0 * (x01 - x02)) * (a 0 * (x02 - x12)) +
      c012 * x02 * (a 0 * (x01 - x02)) * (a 0 * (x02 - x12)) := by
    intro f
    have h01 := congrArg (MvPolynomial.eval f) (hinv 1)
    rw [hF_eq] at h01
    have hup0_v : MvPolynomial.eval f (upperLinMap a 0 v₀) = x12 := by
      have : upEdge5 0 ⟨(0, 1), by decide⟩ = e12 := by decide
      simp [upperLinMap, v₀, this, f, show e12 ≠ e01 by decide, show e12 ≠ e02 by decide]
    have hup1_v : MvPolynomial.eval f (upperLinMap a 1 v₀) = x02 := by
      have : upEdge5 1 ⟨(0, 1), by decide⟩ = e02 := by decide
      simp [upperLinMap, v₀, this, f, show e02 ≠ e01 by decide]
    have hup0_w0 : MvPolynomial.eval f (upperLinMap a 0 w₀) = a 0 * (x01 - x12) := by
      have h0' : starEdge5 ((0 : Fin 5).succAbove 0) 0 = e01 := by decide
      have h1' : starEdge5 ((0 : Fin 5).succAbove 0) 1 = e12 := by decide
      have hfe01 : f e01 = x01 := if_pos rfl
      have hfe12 : f e12 = x12 := by simp only [f, show e12 ≠ e01 by decide, show e12 ≠ e02 by decide, ↓reduceIte]
      simp only [upperLinMap, w₀, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha1, ha2, ha3, zero_mul, add_zero, h0', h1', hfe01, hfe12]
      ring
    have hup1_w0 : MvPolynomial.eval f (upperLinMap a 1 w₀) = a 0 * (x01 - x02) := by
      have h0' : starEdge5 ((1 : Fin 5).succAbove 0) 0 = e01 := by decide
      have h1' : starEdge5 ((1 : Fin 5).succAbove 0) 1 = e02 := by decide
      have hfe01 : f e01 = x01 := if_pos rfl
      have hfe02 : f e02 = x02 := by simp only [f, show e02 ≠ e01 by decide, ↓reduceIte]
      simp only [upperLinMap, w₀, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha1, ha2, ha3, zero_mul, add_zero, h0', h1', hfe01, hfe02]
      ring
    have hup0_w1 : MvPolynomial.eval f (upperLinMap a 0 w₁) = a 0 * (x02 - x12) := by
      have h0' : starEdge5 ((0 : Fin 5).succAbove 1) 0 = e02 := by decide
      have h1' : starEdge5 ((0 : Fin 5).succAbove 1) 1 = e12 := by decide
      have hfe02 : f e02 = x02 := by simp only [f, show e02 ≠ e01 by decide, ↓reduceIte]
      have hfe12 : f e12 = x12 := by simp only [f, show e12 ≠ e01 by decide, show e12 ≠ e02 by decide, ↓reduceIte]
      simp only [upperLinMap, w₁, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha1, ha2, ha3, zero_mul, add_zero, h0', h1', hfe02, hfe12]
      ring
    have hup1_w1 : MvPolynomial.eval f (upperLinMap a 1 w₁) = a 0 * (x02 - x12) := by
      have : (1 : Fin 5).succAbove 1 = (0 : Fin 5).succAbove 1 := by decide
      simp only [upperLinMap, w₁, this]; exact hup0_w1
    have h01 := hinv 1
    rw [hF_eq] at h01
    have h01' := congrArg (MvPolynomial.eval f) h01
    have hstep (i : Fin 5) :
        MvPolynomial.eval f (eval₂ C (upperLinMap a i)
          (C c01 * X v₀ * X w₀ + C c02 * X v₀ * X w₁ + C c12 * X w₀ * X w₁ + C c012 * X v₀ * X w₀ * X w₁)) =
        c01 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₀) +
        c02 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₁) +
        c12 * MvPolynomial.eval f (upperLinMap a i w₀) * MvPolynomial.eval f (upperLinMap a i w₁) +
        c012 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₀) *
          MvPolynomial.eval f (upperLinMap a i w₁) := by
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, map_add, map_mul, eval_C]
    rw [hstep 1, hstep 0, hup0_v, hup1_v, hup0_w0, hup1_w0, hup0_w1, hup1_w1] at h01'
    exact h01'.symm
  -- One point on `upper_0 = upper_2` at `e01 = 1`, all other edges `= 0`:
  have h02_100 : (0 : K) = c01 * a 0 + c02 * a 0 + c12 * a 0 ^ 2 + c012 * a 0 ^ 2 := by
    let f : Edge5 → K := fun ed ↦ if ed = e01 then 1 else 0
    have h02 := hinv 2
    rw [hF_eq] at h02
    have h02' := congrArg (MvPolynomial.eval f) h02
    have hstep (i : Fin 5) :
        MvPolynomial.eval f (eval₂ C (upperLinMap a i)
          (C c01 * X v₀ * X w₀ + C c02 * X v₀ * X w₁ + C c12 * X w₀ * X w₁ + C c012 * X v₀ * X w₀ * X w₁)) =
        c01 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₀) +
        c02 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₁) +
        c12 * MvPolynomial.eval f (upperLinMap a i w₀) * MvPolynomial.eval f (upperLinMap a i w₁) +
        c012 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₀) *
          MvPolynomial.eval f (upperLinMap a i w₁) := by
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, map_add, map_mul, eval_C]
    have hv0 : MvPolynomial.eval f (upperLinMap a 0 v₀) = 0 := by
      simp only [upperLinMap, v₀, eval_X, show upEdge5 0 ⟨(0, 1), by decide⟩ = e12 by decide, f,
        show e12 ≠ e01 by decide, ↓reduceIte]
    have hv2 : MvPolynomial.eval f (upperLinMap a 2 v₀) = 1 := by
      simp only [upperLinMap, v₀, eval_X, show upEdge5 2 ⟨(0, 1), by decide⟩ = e01 by decide, f, ↓reduceIte]
    have hw0_1 : MvPolynomial.eval f (upperLinMap a 0 w₁) = 0 := by
      simp only [upperLinMap, w₁, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha1, ha2, ha3, zero_mul, add_zero,
        show starEdge5 ((0 : Fin 5).succAbove 1) 0 = e02 by decide,
        show starEdge5 ((0 : Fin 5).succAbove 1) 1 = e12 by decide,
        f, show e02 ≠ e01 by decide, show e12 ≠ e01 by decide, ↓reduceIte, mul_zero]
    have hw2_0 : MvPolynomial.eval f (upperLinMap a 2 w₀) = a 0 := by
      simp only [upperLinMap, w₀, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha1, ha2, ha3, zero_mul, add_zero,
        show starEdge5 ((2 : Fin 5).succAbove 0) 0 = e01 by decide,
        show starEdge5 ((2 : Fin 5).succAbove 0) 1 = e02 by decide,
        f, show e02 ≠ e01 by decide, ↓reduceIte, mul_one, mul_zero]
    have hw2_1 : MvPolynomial.eval f (upperLinMap a 2 w₁) = a 0 := by
      simp only [upperLinMap, w₁, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha1, ha2, ha3, zero_mul, add_zero,
        show starEdge5 ((2 : Fin 5).succAbove 1) 0 = e01 by decide,
        show starEdge5 ((2 : Fin 5).succAbove 1) 1 = e12 by decide,
        f, show e12 ≠ e01 by decide, ↓reduceIte, mul_one, mul_zero]
    rw [hstep 2, hstep 0, hv0, hv2, hw0_1, hw2_0, hw2_1] at h02'
    linear_combination -h02'
  -- Plug in 3 tiny integer triples `(x01, x02, x12)`!
  have hA := heval_eq 0 1 0
  have hB := heval_eq 0 (-1) 0
  have hC := heval_eq 1 1 0
  have hc012 : c012 = 0 := by
    have h1 : 2 * a 0 ^ 2 * c012 = 0 := by linear_combination hA - hB
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha0))
  have hc01 : c01 = 0 := by
    have h1 : a 0 * c01 = 0 := by linear_combination hA - hC - a 0 ^ 2 * hc012
    exact (mul_eq_zero.mp h1).resolve_left ha0
  have hc12 : c12 = 0 := by
    have h1 : 2 * a 0 ^ 2 * c12 = 0 := by linear_combination hC - h02_100 - a 0 * hc01 - a 0 ^ 2 * hc012
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha0))
  have hc02 : c02 = 0 := by
    have h1 : a 0 * c02 = 0 := by linear_combination -hC + a 0 ^ 2 * hc12
    exact (mul_eq_zero.mp h1).resolve_left ha0
  rw [hF_eq, hc01, hc02, hc12, hc012]; simp only [map_zero, zero_mul, add_zero]

/-- Reversing `Fin 5` (`i ↦ i.rev`) reverses `a` (`a ↦ a ∘ Fin.rev`) and conjugates `upperLinMap`. -/
def revPair4 (e : Pair4) : Pair4 :=
  ⟨(e.val.2.rev, e.val.1.rev), by revert e; decide⟩

def revEdge5 (ed : Edge5) : Edge5 :=
  ⟨(ed.val.2.rev, ed.val.1.rev), by revert ed; decide⟩

def revVar10 : Var10 → Var10
  | Sum.inl e => Sum.inl (revPair4 e)
  | Sum.inr q => Sum.inr q.rev

theorem revVar10_involutive : Function.Involutive revVar10 := by
  intro v; cases v with
  | inl e => simp only [revVar10]; congr 1; revert e; decide
  | inr q => simp [revVar10]

theorem revEdge5_involutive : Function.Involutive revEdge5 := by
  intro ed; revert ed; decide

theorem upperLinMap_rev (a : Fin 4 → K) (i : Fin 5) (v : Var10) :
    upperLinMap (a ∘ Fin.rev) i.rev (revVar10 v) = rename revEdge5 (upperLinMap a i v) := by
  cases v with
  | inl e =>
    simp only [upperLinMap, revVar10, rename_X]
    congr 1; revert i e; decide
  | inr q =>
    simp only [upperLinMap, revVar10, zLin, map_sum, map_mul, rename_C, rename_X]
    rw [← Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.rev_involutive.bijective)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Equiv.ofBijective_apply, Function.comp_apply, Fin.rev_rev]
    congr 2; revert i q r; decide

theorem eval₂_upperLinMap_rev (a : Fin 4 → K) (i : Fin 5) (F : MvPolynomial Var10 K) :
    eval₂ C (upperLinMap (a ∘ Fin.rev) i.rev) (rename revVar10 F) =
      rename revEdge5 (eval₂ C (upperLinMap a i) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp, upperLinMap_rev]

private theorem k3_lin_two_adj_23 [CharZero K] {a : Fin 4 → K}
    (ha3 : a 3 ≠ 0) (ha2 : a 2 = -a 3) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    {F : MvPolynomial Var10 K} (hMA : IsMA F) (hF0 : F.coeff 0 = 0)
    (hdeg1 : ∀ v : Var10, F.coeff (Finsupp.single v 1) = 0)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F) :
    F = 0 := by
  let F' := rename revVar10 F
  have hMA' : IsMA F' := fun v ↦ by
    have : F'.degreeOf v = F.degreeOf (revVar10 v) := by
      classical
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      have h1 (m : Var10 →₀ ℕ) : F'.coeff m = F.coeff (Finsupp.mapDomain revVar10 m) := by
        dsimp only [F']
        have hinv_e : revVar10 ∘ revVar10 = id := funext revVar10_involutive
        have h2 : F.coeff (Finsupp.mapDomain revVar10 m) =
            (rename revVar10 F).coeff (Finsupp.mapDomain revVar10 (Finsupp.mapDomain revVar10 m)) :=
          (MvPolynomial.coeff_rename_mapDomain revVar10 revVar10_involutive.injective F _).symm
        rw [← Finsupp.mapDomain_comp, hinv_e, Finsupp.mapDomain_id] at h2
        exact h2.symm
      refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) (Finset.sup_le fun m hm ↦ ?_)
      · have hne := mem_support_iff.mp hm; rw [h1] at hne
        have hle := Finset.le_sup (f := fun s : Var10 →₀ ℕ ↦ s (revVar10 v)) (mem_support_iff.mpr hne)
        have hm' : (Finsupp.mapDomain revVar10 m) (revVar10 v) = m v :=
          mapDomain_apply_inj revVar10_involutive.injective m v
        exact hm' ▸ hle
      · have hne := mem_support_iff.mp hm
        have hne' : F'.coeff (Finsupp.mapDomain revVar10 m) ≠ 0 := by
          rw [h1, ← Finsupp.mapDomain_comp, show revVar10 ∘ revVar10 = id from funext revVar10_involutive,
            Finsupp.mapDomain_id]; exact hne
        have hle := Finset.le_sup (f := fun s : Var10 →₀ ℕ ↦ s v) (mem_support_iff.mpr hne')
        have hm' : (Finsupp.mapDomain revVar10 m) v = m (revVar10 v) := by
          conv_lhs => rw [← revVar10_involutive v]
          exact mapDomain_apply_inj revVar10_involutive.injective m (revVar10 v)
        exact hm' ▸ hle
    rw [this]; exact hMA (revVar10 v)
  have hF0' : F'.coeff 0 = 0 := by
    dsimp only [F']
    rw [show (0 : Var10 →₀ ℕ) = Finsupp.mapDomain revVar10 0 by simp,
      MvPolynomial.coeff_rename_mapDomain revVar10 revVar10_involutive.injective]; exact hF0
  have hdeg1' (v : Var10) : F'.coeff (Finsupp.single v 1) = 0 := by
    dsimp only [F']
    rw [show Finsupp.single v 1 = Finsupp.mapDomain revVar10 (Finsupp.single (revVar10 v) 1) by
      rw [Finsupp.mapDomain_single, revVar10_involutive],
      MvPolynomial.coeff_rename_mapDomain revVar10 revVar10_involutive.injective]
    exact hdeg1 (revVar10 v)
  have hinv' (i : Fin 5) : eval₂ C (upperLinMap (a ∘ Fin.rev) i) F' = eval₂ C (upperLinMap (a ∘ Fin.rev) 0) F' := by
    have h1 := eval₂_upperLinMap_rev a i.rev F
    have h2 := eval₂_upperLinMap_rev a (0 : Fin 5).rev F
    rw [Fin.rev_rev] at h1 h2
    rw [show F' = rename revVar10 F from rfl, h1, h2, hinv i.rev, hinv (0 : Fin 5).rev]
  have h0' : F' = 0 := k3_lin_two_adj_01 (a := a ∘ Fin.rev)
    (by simpa using ha3) (by simpa using ha2) (by simpa using ha1) (by simpa using ha0)
    hMA' hF0' hdeg1' hinv'
  exact MvPolynomial.rename_injective revVar10 revVar10_involutive.injective (by simpa [F'] using h0')

set_option maxHeartbeats 400000 in
private theorem k3_lin_two_adj_12 [CharZero K] {a : Fin 4 → K}
    (ha1 : a 1 ≠ 0) (ha2 : a 2 = -a 1) (ha0 : a 0 = 0) (ha3 : a 3 = 0)
    {F : MvPolynomial Var10 K} (hMA : IsMA F) (hF0 : F.coeff 0 = 0)
    (hdeg1 : ∀ v : Var10, F.coeff (Finsupp.single v 1) = 0)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F) :
    F = 0 := by
  classical
  have hsum : ∑ q : Fin 4, a q = 0 := by rw [Fin.sum_univ_four, ha0, ha2, ha3]; ring
  have hne : ∃ q : Fin 4, a q ≠ 0 := ⟨1, ha1⟩
  have hhi2 : ∀ k : Fin 5, k ≠ 2 → a (slot5 k 2) ≠ 0 := fun k hk ↦ by
    have : slot5 k 2 = 1 ∨ slot5 k 2 = 2 := by revert k hk; decide
    rcases this with h | h <;> rw [h]
    · exact ha1
    · rw [ha2]; exact neg_ne_zero.mpr ha1
  have hstar_zero (u : Fin 5) (hu : u = 0 ∨ u = 4) (q : Fin 4) :
      pderiv (starEdge5 u q) (eval₂ C (upperLinMap a 2) F) = 0 := by
    rw [hinv 2, ← hinv u]
    have h1 : starEdge5 u q = mkEdge5 u (u.succAbove q) (Ne.symm (Fin.succAbove_ne u q)) := rfl
    rw [h1, pderiv_edge_upperLin]
    have ha_sl : a (slot5 (u.succAbove q) u) = 0 := by
      rcases hu with rfl | rfl
      · have : slot5 ((0 : Fin 5).succAbove q) 0 = 0 := by revert q; decide
        rw [this]; exact ha0
      · have : slot5 ((4 : Fin 5).succAbove q) 4 = 3 := by revert q; decide
        rw [this]; exact ha3
    rw [ha_sl, map_zero, zero_mul]
  have hW0 : pderiv (Sum.inr 0) F = 0 := pderiv_W_eq_zero_of_a_eq_zero hsum hne hinv ha0
  have hW3 : pderiv (Sum.inr 3) F = 0 := pderiv_W_eq_zero_of_a_eq_zero hsum hne hinv ha3
  have hV_other (e : Pair4) (he : e ≠ ⟨(1, 2), by decide⟩) : pderiv (Sum.inl e) F = 0 := by
    have hex : ∃ (u : Fin 5) (q : Fin 4), (u = 0 ∨ u = 4) ∧ starEdge5 u q = upEdge5 2 e := by
      revert e he; decide
    obtain ⟨u, q, hu, hed⟩ := hex
    have h0 := hstar_zero u hu q
    rw [hed, pderiv_eval₂_C] at h0
    have hz12 (r : Fin 4) (hr : r = 1 ∨ r = 2) :
        pderiv (upEdge5 2 e) (zLin a ((2 : Fin 5).succAbove r)) = 0 := by
      rw [zLin, map_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hmatch : upEdge5 2 e = starEdge5 ((2 : Fin 5).succAbove r) s
      · have hs : s = 0 ∨ s = 3 :=
          (by decide : ∀ (e' : Pair4), e' ≠ ⟨(1, 2), by decide⟩ → ∀ (r' : Fin 4), (r' = 1 ∨ r' = 2) →
            ∀ (s' : Fin 4), upEdge5 2 e' = starEdge5 ((2 : Fin 5).succAbove r') s' → s' = 0 ∨ s' = 3)
            e he r hr s hmatch
        have has0 : a s = 0 := by rcases hs with rfl | rfl <;> assumption
        rw [has0, map_zero, zero_mul, map_zero]
      · rw [Derivation.leibniz, pderiv_C, pderiv_X_of_ne hmatch]; simp
    rw [Finset.sum_eq_single (Sum.inl e)] at h0
    · simp only [upperLinMap, pderiv_X_self, mul_one] at h0
      exact eval₂_upperLinMap_injective hhi2 (by simpa using h0)
    · intro v _ hve
      cases v with
      | inl e' =>
        have hne' : upEdge5 2 e ≠ upEdge5 2 e' := fun h ↦ hve (congrArg Sum.inl (upEdge5_injective 2 h.symm))
        simp only [upperLinMap]; rw [pderiv_X_of_ne hne', mul_zero]
      | inr r =>
        fin_cases r
        · simp [hW0]
        · change eval₂ C (upperLinMap a 2) (pderiv (Sum.inr 1) F) * pderiv (upEdge5 2 e) (zLin a ((2 : Fin 5).succAbove 1)) = 0
          rw [hz12 1 (Or.inl rfl), mul_zero]
        · change eval₂ C (upperLinMap a 2) (pderiv (Sum.inr 2) F) * pderiv (upEdge5 2 e) (zLin a ((2 : Fin 5).succAbove 2)) = 0
          rw [hz12 2 (Or.inr rfl), mul_zero]
        · simp [hW3]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Now `F` depends ONLY on `v₀ := Sum.inl ⟨(1,2), _⟩`, `w₁ := Sum.inr 1`, `w₂ := Sum.inr 2`!
  let v₀ : Var10 := Sum.inl ⟨(1, 2), by decide⟩
  let w₁ : Var10 := Sum.inr 1
  let w₂ : Var10 := Sum.inr 2
  have hdeg_other (v : Var10) (h1 : v ≠ v₀) (h2 : v ≠ w₁) (h3 : v ≠ w₂) : F.degreeOf v = 0 := by
    cases v with
    | inl e => exact degreeOf_eq_zero_of_pderiv_eq_zero (hV_other e (fun h ↦ h1 (congrArg Sum.inl h)))
    | inr q =>
      fin_cases q
      · exact degreeOf_eq_zero_of_pderiv_eq_zero hW0
      · exact absurd rfl h2
      · exact absurd rfl h3
      · exact degreeOf_eq_zero_of_pderiv_eq_zero hW3
  let m01 : Var10 →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single w₁ 1
  let m02 : Var10 →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single w₂ 1
  let m12 : Var10 →₀ ℕ := Finsupp.single w₁ 1 + Finsupp.single w₂ 1
  let m012 : Var10 →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single w₁ 1 + Finsupp.single w₂ 1
  let c01 := F.coeff m01; let c02 := F.coeff m02; let c12 := F.coeff m12; let c012 := F.coeff m012
  have hF_eq : F = C c01 * X v₀ * X w₁ + C c02 * X v₀ * X w₂ + C c12 * X w₁ * X w₂ +
      C c012 * X v₀ * X w₁ * X w₂ := by
    ext m
    have hcoeff_rhs (m : Var10 →₀ ℕ) :
        (C c01 * X v₀ * X w₁ + C c02 * X v₀ * X w₂ + C c12 * X w₁ * X w₂ +
          C c012 * X v₀ * X w₁ * X w₂).coeff m =
          (if m01 = m then c01 else 0) + (if m02 = m then c02 else 0) +
          (if m12 = m then c12 else 0) + (if m012 = m then c012 else 0) := by
      have hm_eq (c : K) (u₁ u₂ : Var10) :
          C c * X u₁ * X u₂ = monomial (Finsupp.single u₁ 1 + Finsupp.single u₂ 1) c := by
        rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [mul_assoc]
      have hm3_eq (c : K) (u₁ u₂ u₃ : Var10) :
          C c * X u₁ * X u₂ * X u₃ =
            monomial (Finsupp.single u₁ 1 + Finsupp.single u₂ 1 + Finsupp.single u₃ 1) c := by
        rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [mul_assoc]
      rw [hm_eq, hm_eq, hm_eq, hm3_eq]; simp only [MvPolynomial.coeff_add, coeff_monomial]; rfl
    rw [hcoeff_rhs]
    by_cases hm_s : m ∈ F.support
    · have hle_other (v : Var10) (h1 : v ≠ v₀) (h2 : v ≠ w₁) (h3 : v ≠ w₂) : m v = 0 :=
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hm_s).trans (by rw [hdeg_other v h1 h2 h3]))
      have hle0 : m v₀ ≤ 1 := (monomial_le_degreeOf v₀ hm_s).trans (hMA v₀)
      have hle1 : m w₁ ≤ 1 := (monomial_le_degreeOf w₁ hm_s).trans (hMA w₁)
      have hle2 : m w₂ ≤ 1 := (monomial_le_degreeOf w₂ hm_s).trans (hMA w₂)
      have hne_pair : ∀ (p q : Var10 →₀ ℕ),
          (p, q) ∈ [(m01, m02), (m01, m12), (m01, m012), (m02, m12), (m02, m012), (m12, m012)] → p ≠ q := by
        intro p q hpq heq
        rcases List.mem_cons.mp hpq with h | hpq
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          have := congrArg (fun g : Var10 →₀ ℕ ↦ g w₁) heq; simp [m01, m02, v₀, w₁, w₂] at this
        · rcases List.mem_cons.mp hpq with h | hpq
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            have := congrArg (fun g : Var10 →₀ ℕ ↦ g v₀) heq; simp [m01, m12, v₀, w₁, w₂] at this
          · rcases List.mem_cons.mp hpq with h | hpq
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              have := congrArg (fun g : Var10 →₀ ℕ ↦ g w₂) heq; simp [m01, m012, v₀, w₁, w₂] at this
            · rcases List.mem_cons.mp hpq with h | hpq
              · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                have := congrArg (fun g : Var10 →₀ ℕ ↦ g v₀) heq; simp [m02, m12, v₀, w₁, w₂] at this
              · rcases List.mem_cons.mp hpq with h | hpq
                · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  have := congrArg (fun g : Var10 →₀ ℕ ↦ g w₁) heq; simp [m02, m012, v₀, w₁, w₂] at this
                · rcases List.mem_singleton.mp hpq with h
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  have := congrArg (fun g : Var10 →₀ ℕ ↦ g v₀) heq; simp [m12, m012, v₀, w₁, w₂] at this
      have hdecomp : m = 0 ∨ m = Finsupp.single v₀ 1 ∨ m = Finsupp.single w₁ 1 ∨ m = Finsupp.single w₂ 1 ∨
          m = m01 ∨ m = m02 ∨ m = m12 ∨ m = m012 := by
        have hmk (a0 a1 a2 : ℕ) (h0 : m v₀ = a0) (h1 : m w₁ = a1) (h2 : m w₂ = a2) :
            m = a0 • Finsupp.single v₀ 1 + a1 • Finsupp.single w₁ 1 + a2 • Finsupp.single w₂ 1 := by
          ext v
          by_cases hv0 : v = v₀
          · subst hv0; simp [h0, v₀, w₁, w₂]
          · by_cases hw1 : v = w₁
            · subst hw1; simp [h1, v₀, w₁, w₂]
            · by_cases hw2 : v = w₂
              · subst hw2; simp [h2, v₀, w₁, w₂]
              · simp [hle_other v hv0 hw1 hw2, hv0, hw1, hw2]
        have hcases : (m v₀ = 0 ∨ m v₀ = 1) ∧ (m w₁ = 0 ∨ m w₁ = 1) ∧ (m w₂ = 0 ∨ m w₂ = 1) := by omega
        rcases hcases with ⟨h0 | h0, h1 | h1, h2 | h2⟩ <;>
          have hm := hmk _ _ _ h0 h1 h2 <;> simp only [zero_smul, one_smul, zero_add, add_zero] at hm
        · exact Or.inl hm
        · exact Or.inr (Or.inr (Or.inr (Or.inl hm)))
        · exact Or.inr (Or.inr (Or.inl hm))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm))))))
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm))))))
      rcases hdecomp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact mem_support_iff.mp hm_s hF0
      · exfalso; exact mem_support_iff.mp hm_s (hdeg1 v₀)
      · exfalso; exact mem_support_iff.mp hm_s (hdeg1 w₁)
      · exfalso; exact mem_support_iff.mp hm_s (hdeg1 w₂)
      · rw [if_pos rfl, if_neg (hne_pair m01 m02 (by simp)).symm,
          if_neg (hne_pair m01 m12 (by simp)).symm, if_neg (hne_pair m01 m012 (by simp)).symm]; simp [c01]
      · rw [if_neg (hne_pair m01 m02 (by simp)), if_pos rfl,
          if_neg (hne_pair m02 m12 (by simp)).symm, if_neg (hne_pair m02 m012 (by simp)).symm]; simp [c02]
      · rw [if_neg (hne_pair m01 m12 (by simp)), if_neg (hne_pair m02 m12 (by simp)),
          if_pos rfl, if_neg (hne_pair m12 m012 (by simp)).symm]; simp [c12]
      · rw [if_neg (hne_pair m01 m012 (by simp)), if_neg (hne_pair m02 m012 (by simp)),
          if_neg (hne_pair m12 m012 (by simp)), if_pos rfl]; simp [c012]
    · have hc0 : F.coeff m = 0 := Classical.not_not.mp (by simpa [mem_support_iff] using hm_s)
      rw [hc0]; split_ifs <;> simp_all [c01, c02, c12, c012]
  -- Compare `upper_2` vs `upper_1` on the 3 edges `e12, e13, e23`!
  let e12 : Edge5 := ⟨(1, 2), by decide⟩
  let e13 : Edge5 := ⟨(1, 3), by decide⟩
  let e23 : Edge5 := ⟨(2, 3), by decide⟩
  have heval_eq (x12 x13 x23 : K) :
      let f : Edge5 → K := fun ed ↦ if ed = e12 then x12 else if ed = e13 then x13 else if ed = e23 then x23 else 0
      c01 * x13 * (a 1 * (x12 - x13)) + c02 * x13 * (a 1 * (x13 - x23)) +
      c12 * (a 1 * (x12 - x13)) * (a 1 * (x13 - x23)) +
      c012 * x13 * (a 1 * (x12 - x13)) * (a 1 * (x13 - x23)) =
      c01 * x23 * (a 1 * (x12 - x23)) + c02 * x23 * (a 1 * (x13 - x23)) +
      c12 * (a 1 * (x12 - x23)) * (a 1 * (x13 - x23)) +
      c012 * x23 * (a 1 * (x12 - x23)) * (a 1 * (x13 - x23)) := by
    intro f
    have h21 : eval₂ C (upperLinMap a 2) F = eval₂ C (upperLinMap a 1) F := by rw [hinv 2, hinv 1]
    have h01 := congrArg (MvPolynomial.eval f) h21
    rw [hF_eq] at h01
    have hup2_v : MvPolynomial.eval f (upperLinMap a 2 v₀) = x13 := by
      have : upEdge5 2 ⟨(1, 2), by decide⟩ = e13 := by decide
      simp [upperLinMap, v₀, this, f, show e13 ≠ e12 by decide]
    have hup1_v : MvPolynomial.eval f (upperLinMap a 1 v₀) = x23 := by
      have : upEdge5 1 ⟨(1, 2), by decide⟩ = e23 := by decide
      simp [upperLinMap, v₀, this, f, show e23 ≠ e12 by decide, show e23 ≠ e13 by decide]
    have hup2_w1 : MvPolynomial.eval f (upperLinMap a 2 w₁) = a 1 * (x12 - x13) := by
      have h1' : starEdge5 ((2 : Fin 5).succAbove 1) 1 = e12 := by decide
      have h2' : starEdge5 ((2 : Fin 5).succAbove 1) 2 = e13 := by decide
      have hfe12 : f e12 = x12 := if_pos rfl
      have hfe13 : f e13 = x13 := by simp only [f, show e13 ≠ e12 by decide, ↓reduceIte]
      simp only [upperLinMap, w₁, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha0, ha2, ha3, zero_mul, zero_add, add_zero, h1', h2', hfe12, hfe13]
      ring
    have hup1_w1 : MvPolynomial.eval f (upperLinMap a 1 w₁) = a 1 * (x12 - x23) := by
      have h1' : starEdge5 ((1 : Fin 5).succAbove 1) 1 = e12 := by decide
      have h2' : starEdge5 ((1 : Fin 5).succAbove 1) 2 = e23 := by decide
      have hfe12 : f e12 = x12 := if_pos rfl
      have hfe23 : f e23 = x23 := by simp only [f, show e23 ≠ e12 by decide, show e23 ≠ e13 by decide, ↓reduceIte]
      simp only [upperLinMap, w₁, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha0, ha2, ha3, zero_mul, zero_add, add_zero, h1', h2', hfe12, hfe23]
      ring
    have hup2_w2 : MvPolynomial.eval f (upperLinMap a 2 w₂) = a 1 * (x13 - x23) := by
      have h1' : starEdge5 ((2 : Fin 5).succAbove 2) 1 = e13 := by decide
      have h2' : starEdge5 ((2 : Fin 5).succAbove 2) 2 = e23 := by decide
      have hfe13 : f e13 = x13 := by simp only [f, show e13 ≠ e12 by decide, ↓reduceIte]
      have hfe23 : f e23 = x23 := by simp only [f, show e23 ≠ e12 by decide, show e23 ≠ e13 by decide, ↓reduceIte]
      simp only [upperLinMap, w₂, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha0, ha2, ha3, zero_mul, zero_add, add_zero, h1', h2', hfe13, hfe23]
      ring
    have hup1_w2 : MvPolynomial.eval f (upperLinMap a 1 w₂) = a 1 * (x13 - x23) := by
      have : (1 : Fin 5).succAbove 2 = (2 : Fin 5).succAbove 2 := by decide
      simp only [upperLinMap, w₂, this]; exact hup2_w2
    have h21' := h21
    rw [hF_eq] at h21'
    have h01' := congrArg (MvPolynomial.eval f) h21'
    have hstep (i : Fin 5) :
        MvPolynomial.eval f (eval₂ C (upperLinMap a i)
          (C c01 * X v₀ * X w₁ + C c02 * X v₀ * X w₂ + C c12 * X w₁ * X w₂ + C c012 * X v₀ * X w₁ * X w₂)) =
        c01 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₁) +
        c02 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₂) +
        c12 * MvPolynomial.eval f (upperLinMap a i w₁) * MvPolynomial.eval f (upperLinMap a i w₂) +
        c012 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₁) *
          MvPolynomial.eval f (upperLinMap a i w₂) := by
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, map_add, map_mul, eval_C]
    rw [hstep 2, hstep 1, hup2_v, hup1_v, hup2_w1, hup1_w1, hup2_w2, hup1_w2] at h01'
    exact h01'
  -- One point on `upper_1 = upper_3` at `e12 = 1`, all other edges `= 0`:
  have h13_100 : (0 : K) = c01 * a 1 + c02 * a 1 + c12 * a 1 ^ 2 + c012 * a 1 ^ 2 := by
    let f : Edge5 → K := fun ed ↦ if ed = e12 then 1 else 0
    have h13 : eval₂ C (upperLinMap a 3) F = eval₂ C (upperLinMap a 1) F := by rw [hinv 3, hinv 1]
    rw [hF_eq] at h13
    have h13' := congrArg (MvPolynomial.eval f) h13
    have hstep (i : Fin 5) :
        MvPolynomial.eval f (eval₂ C (upperLinMap a i)
          (C c01 * X v₀ * X w₁ + C c02 * X v₀ * X w₂ + C c12 * X w₁ * X w₂ + C c012 * X v₀ * X w₁ * X w₂)) =
        c01 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₁) +
        c02 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₂) +
        c12 * MvPolynomial.eval f (upperLinMap a i w₁) * MvPolynomial.eval f (upperLinMap a i w₂) +
        c012 * MvPolynomial.eval f (upperLinMap a i v₀) * MvPolynomial.eval f (upperLinMap a i w₁) *
          MvPolynomial.eval f (upperLinMap a i w₂) := by
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, map_add, map_mul, eval_C]
    have hv1 : MvPolynomial.eval f (upperLinMap a 1 v₀) = 0 := by
      simp only [upperLinMap, v₀, eval_X, show upEdge5 1 ⟨(1, 2), by decide⟩ = e23 by decide, f,
        show e23 ≠ e12 by decide, ↓reduceIte]
    have hv3 : MvPolynomial.eval f (upperLinMap a 3 v₀) = 1 := by
      simp only [upperLinMap, v₀, eval_X, show upEdge5 3 ⟨(1, 2), by decide⟩ = e12 by decide, f, ↓reduceIte]
    have hw1_2 : MvPolynomial.eval f (upperLinMap a 1 w₂) = 0 := by
      simp only [upperLinMap, w₂, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha0, ha2, ha3, zero_mul, zero_add, add_zero,
        show starEdge5 ((1 : Fin 5).succAbove 2) 1 = e13 by decide,
        show starEdge5 ((1 : Fin 5).succAbove 2) 2 = e23 by decide,
        f, show e13 ≠ e12 by decide, show e23 ≠ e12 by decide, ↓reduceIte, mul_zero]
    have hw3_1 : MvPolynomial.eval f (upperLinMap a 3 w₁) = a 1 := by
      simp only [upperLinMap, w₁, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha0, ha2, ha3, zero_mul, zero_add, add_zero,
        show starEdge5 ((3 : Fin 5).succAbove 1) 1 = e12 by decide,
        show starEdge5 ((3 : Fin 5).succAbove 1) 2 = e13 by decide,
        f, show e13 ≠ e12 by decide, ↓reduceIte, mul_one, mul_zero]
    have hw3_2 : MvPolynomial.eval f (upperLinMap a 3 w₂) = a 1 := by
      simp only [upperLinMap, w₂, zLin, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X,
        ha0, ha2, ha3, zero_mul, zero_add, add_zero,
        show starEdge5 ((3 : Fin 5).succAbove 2) 1 = e12 by decide,
        show starEdge5 ((3 : Fin 5).succAbove 2) 2 = e23 by decide,
        f, show e23 ≠ e12 by decide, ↓reduceIte, mul_one, mul_zero]
    rw [hstep 3, hstep 1, hv1, hv3, hw1_2, hw3_1, hw3_2] at h13'
    linear_combination -h13'
  have hA := heval_eq 0 0 1
  have hB := heval_eq 0 0 (-1)
  have hC := heval_eq 1 0 1
  have hc012 : c012 = 0 := by
    have h1 : 2 * a 1 ^ 2 * c012 = 0 := by linear_combination hB - hA
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha1))
  have hc01 : c01 = 0 := by
    have h1 : a 1 * c01 = 0 := by linear_combination hA - hC + a 1 ^ 2 * hc012
    exact (mul_eq_zero.mp h1).resolve_left ha1
  have hc12 : c12 = 0 := by
    have h1 : 2 * a 1 ^ 2 * c12 = 0 := by linear_combination -hC - h13_100 - a 1 * hc01 - a 1 ^ 2 * hc012
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha1))
  have hc02 : c02 = 0 := by
    have h1 : a 1 * c02 = 0 := by linear_combination hC + a 1 ^ 2 * hc12
    exact (mul_eq_zero.mp h1).resolve_left ha1
  rw [hF_eq, hc01, hc02, hc12, hc012]; simp only [map_zero, zero_mul, add_zero]

/-- **The 1-Parameter Shift Derivative Lemma (`(e_{j k} += t a_{k, i}, e_{i k} -= t a_{k, j})`):**
for ANY distinct `i, j, k : Fin 5` and ANY multiaffine `F` satisfying `edge_deriv_eq_upperLin`:
`C (a (slot5 j i) * a (slot5 k i)) * eval₂ C (upperLinMap a i) (pderiv (Sum.inl v_i) (pderiv (Sum.inr (slot5 i j)) F)) =`
`-C (a (slot5 i j) * a (slot5 k j)) * eval₂ C (upperLinMap a j) (pderiv (Sum.inl v_j) (pderiv (Sum.inr (slot5 j i)) F))`! -/
theorem shift_pderiv_eq_upperLin {a : Fin 4 → K} {F : MvPolynomial Var10 K} (hMA : IsMA F)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let q := slot5 i j; let p := slot5 i k
    let q' := slot5 j i; let p' := slot5 j k
    let v_i : Pair4 := mkPair4 q p (fun h ↦ hjk (by
      have := congrArg i.succAbove h; rwa [succAbove_slot5 (Ne.symm hij), succAbove_slot5 (Ne.symm hik)] at this))
    let v_j : Pair4 := mkPair4 q' p' (fun h ↦ hik (by
      have := congrArg j.succAbove h; rwa [succAbove_slot5 hij, succAbove_slot5 (Ne.symm hjk)] at this))
    C (a q' * a (slot5 k i)) * eval₂ C (upperLinMap a i) (pderiv (Sum.inl v_i) (pderiv (Sum.inr q) F)) =
      -C (a q * a (slot5 k j)) * eval₂ C (upperLinMap a j) (pderiv (Sum.inl v_j) (pderiv (Sum.inr q') F)) := by
  intro q p q' p' v_i v_j
  have hed := edge_deriv_eq_upperLin hinv hij
  -- Apply the directional derivative `a (slot5 k i) * ∂_{e_{j k}} - a (slot5 k j) * ∂_{e_{i k}}` to `hed`!
  let e_jk : Edge5 := mkEdge5 j k hjk
  let e_ik : Edge5 := mkEdge5 i k hik
  have hD : ∀ (G : MvPolynomial Var10 K) (i' j' : Fin 5) (hi'j' : i' ≠ j') (hi'k : i' ≠ k) (hj'k : j' ≠ k),
      pderiv (Sum.inr (slot5 i' j')) G = 0 →
      C (a (slot5 k i')) * pderiv (mkEdge5 j' k hj'k) (eval₂ C (upperLinMap a i') G) -
      C (a (slot5 k j')) * pderiv (mkEdge5 i' k hi'k) (eval₂ C (upperLinMap a i') G) =
        C (a (slot5 k i')) * eval₂ C (upperLinMap a i')
          (pderiv (Sum.inl (mkPair4 (slot5 i' j') (slot5 i' k) (fun h ↦ hj'k (by
            have := congrArg i'.succAbove h
            rwa [succAbove_slot5 (Ne.symm hi'j'), succAbove_slot5 (Ne.symm hi'k)] at this)))) G) := by
    intro G i' j' hi'j' hi'k hj'k hG0
    rw [pderiv_eval₂_C, pderiv_eval₂_C, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    set v' : Pair4 := mkPair4 (slot5 i' j') (slot5 i' k) (fun h ↦ hj'k (by
      have := congrArg i'.succAbove h
      rwa [succAbove_slot5 (Ne.symm hi'j'), succAbove_slot5 (Ne.symm hi'k)] at this))
    rw [Finset.sum_eq_single (Sum.inl v')]
    · have hv_eq : upEdge5 i' v' = mkEdge5 j' k hj'k :=
        (by decide : ∀ (i₁ j₁ k₁ : Fin 5) (h12 : i₁ ≠ j₁) (h13 : i₁ ≠ k₁) (h23 : j₁ ≠ k₁),
          upEdge5 i₁ (mkPair4 (slot5 i₁ j₁) (slot5 i₁ k₁) (fun h ↦ h23 (by
            have := congrArg i₁.succAbove h
            rwa [succAbove_slot5 (Ne.symm h12), succAbove_slot5 (Ne.symm h13)] at this))) = mkEdge5 j₁ k₁ h23)
          i' j' k hi'j' hi'k hj'k
      have hv_ne : mkEdge5 i' k hi'k ≠ upEdge5 i' v' := by
        rw [← starEdge5_eq_mkEdge5 hi'k]; exact starEdge5_ne_upEdge5 i' _ v'
      simp only [upperLinMap, hv_eq, pderiv_X_self, pderiv_X_of_ne (hv_eq ▸ hv_ne), mul_one, mul_zero, sub_zero]
    · intro v _ hvv'
      cases v with
      | inl e =>
        have hne1 : mkEdge5 j' k hj'k ≠ upEdge5 i' e := by
          have hv_eq : upEdge5 i' v' = mkEdge5 j' k hj'k :=
            (by decide : ∀ (i₁ j₁ k₁ : Fin 5) (h12 : i₁ ≠ j₁) (h13 : i₁ ≠ k₁) (h23 : j₁ ≠ k₁),
              upEdge5 i₁ (mkPair4 (slot5 i₁ j₁) (slot5 i₁ k₁) (fun h ↦ h23 (by
                have := congrArg i₁.succAbove h
                rwa [succAbove_slot5 (Ne.symm h12), succAbove_slot5 (Ne.symm h13)] at this))) = mkEdge5 j₁ k₁ h23)
              i' j' k hi'j' hi'k hj'k
          rw [← hv_eq]; exact fun h ↦ hvv' (congrArg Sum.inl (upEdge5_injective i' h.symm))
        have hne2 : mkEdge5 i' k hi'k ≠ upEdge5 i' e := by
          rw [← starEdge5_eq_mkEdge5 hi'k]; exact starEdge5_ne_upEdge5 i' _ e
        simp only [upperLinMap, pderiv_X_of_ne hne1, pderiv_X_of_ne hne2, mul_zero, sub_zero]
      | inr r =>
        by_cases hr1 : r = slot5 i' j'
        · subst hr1; simp [hG0]
        · by_cases hr2 : r = slot5 i' k
          · subst hr2
            simp only [upperLinMap, succAbove_slot5 (Ne.symm hi'k),
              pderiv_starEdge_zLin a hj'k, pderiv_starEdge_zLin a hi'k]
            ring
          · have hki' : i'.succAbove r ≠ i' := Fin.succAbove_ne i' r
            have hkj' : i'.succAbove r ≠ j' := fun h ↦ hr1 (by rw [← h, slot5_succAbove])
            have hkk : i'.succAbove r ≠ k := fun h ↦ hr2 (by rw [← h, slot5_succAbove])
            simp only [upperLinMap, pderiv_other_zLin a hj'k hkj' hkk, pderiv_other_zLin a hi'k hki' hkk,
              mul_zero, sub_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 := congrArg (fun R : MvPolynomial Edge5 K ↦
    C (a (slot5 k i)) * pderiv e_jk R - C (a (slot5 k j)) * pderiv e_ik R) hed
  simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero] at h1
  have hL : C (a (slot5 k i)) * (C (a q') * pderiv e_jk (eval₂ C (upperLinMap a i) (pderiv (Sum.inr q) F))) -
      C (a (slot5 k j)) * (C (a q') * pderiv e_ik (eval₂ C (upperLinMap a i) (pderiv (Sum.inr q) F))) =
      C (a q' * a (slot5 k i)) * eval₂ C (upperLinMap a i) (pderiv (Sum.inl v_i) (pderiv (Sum.inr q) F)) := by
    have hsub := hD (pderiv (Sum.inr q) F) i j hij hik hjk (pderiv_pderiv_self_eq_zero_of_isMA hMA (Sum.inr q))
    calc _ = C (a q') * (C (a (slot5 k i)) * pderiv e_jk (eval₂ C (upperLinMap a i) (pderiv (Sum.inr q) F)) -
          C (a (slot5 k j)) * pderiv e_ik (eval₂ C (upperLinMap a i) (pderiv (Sum.inr q) F))) := by ring
      _ = C (a q') * (C (a (slot5 k i)) * eval₂ C (upperLinMap a i) (pderiv (Sum.inl v_i) (pderiv (Sum.inr q) F))) := by
          rw [hsub]
      _ = _ := by rw [map_mul]; ring
  have hR : C (a (slot5 k i)) * (C (a q) * pderiv e_jk (eval₂ C (upperLinMap a j) (pderiv (Sum.inr q') F))) -
      C (a (slot5 k j)) * (C (a q) * pderiv e_ik (eval₂ C (upperLinMap a j) (pderiv (Sum.inr q') F))) =
      -C (a q * a (slot5 k j)) * eval₂ C (upperLinMap a j) (pderiv (Sum.inl v_j) (pderiv (Sum.inr q') F)) := by
    have hsub := hD (pderiv (Sum.inr q') F) j i (Ne.symm hij) hjk hik (pderiv_pderiv_self_eq_zero_of_isMA hMA (Sum.inr q'))
    calc _ = -C (a q) * (C (a (slot5 k j)) * pderiv e_ik (eval₂ C (upperLinMap a j) (pderiv (Sum.inr q') F)) -
          C (a (slot5 k i)) * pderiv e_jk (eval₂ C (upperLinMap a j) (pderiv (Sum.inr q') F))) := by ring
      _ = -C (a q) * (C (a (slot5 k j)) * eval₂ C (upperLinMap a j) (pderiv (Sum.inl v_j) (pderiv (Sum.inr q') F))) := by
          rw [hsub]
      _ = _ := by rw [map_mul]; ring
  rw [← hL, ← hR]
  exact h1

/-- **`D_{pq}^2 F = 0` Identity:** for ANY face `i : Fin 5` and ANY `e : Pair4`, the second derivative
of `eval₂ C (upperLinMap a i) F` along `upEdge5 i e` vanishes (since `P(e) = eval₂ C (upperLinMap a 0) F`
is multiaffine in every edge `ed : Edge5`!). -/
theorem Dpq2_upperLin_eq_zero [CharZero K] {a : Fin 4 → K} {F : MvPolynomial Var10 K} (hMA : IsMA F)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F)
    (i : Fin 5) (e : Pair4) :
    let u : Fin 5 := i.succAbove e.val.1
    let v : Fin 5 := i.succAbove e.val.2
    let α := a (slot5 u v)
    let β := a (slot5 v u)
    eval₂ C (upperLinMap a i)
      (C α * pderiv (Sum.inl e) (pderiv (Sum.inr e.val.1) F) +
       C β * pderiv (Sum.inl e) (pderiv (Sum.inr e.val.2) F) +
       C (α * β) * pderiv (Sum.inr e.val.1) (pderiv (Sum.inr e.val.2) F)) = 0 := by
  intro u v α β
  -- First, `pderiv (upEdge5 i e) (pderiv (upEdge5 i e) (eval₂ C (upperLinMap a u) F)) = 0` because
  -- `upEdge5 i e = mkEdge5 u v` is a star-`u` edge and `F` is multiaffine!
  have huv : u ≠ v := ne_of_lt (edge_of_pair4_lt i e)
  have hed_eq : upEdge5 i e = mkEdge5 u v huv :=
    (by decide : ∀ (i' : Fin 5) (e' : Pair4),
      upEdge5 i' e' = mkEdge5 (i'.succAbove e'.val.1) (i'.succAbove e'.val.2) (ne_of_lt (edge_of_pair4_lt i' e'))) i e
  have h2zero : pderiv (upEdge5 i e) (pderiv (upEdge5 i e) (eval₂ C (upperLinMap a i) F)) = 0 := by
    rw [hinv i, ← hinv u, hed_eq, pderiv_edge_upperLin a huv F, Derivation.leibniz, pderiv_C]
    simp only [smul_eq_mul, mul_zero, add_zero]
    rw [pderiv_edge_upperLin a huv, pderiv_pderiv_self_eq_zero_of_isMA hMA, eval₂_zero, mul_zero, mul_zero]
  -- Now expand `pderiv (upEdge5 i e)` on `eval₂ C (upperLinMap a i) G` for ANY `G`:
  have hpd1 (G : MvPolynomial Var10 K) :
      pderiv (upEdge5 i e) (eval₂ C (upperLinMap a i) G) =
        eval₂ C (upperLinMap a i)
          (pderiv (Sum.inl e) G + C α * pderiv (Sum.inr e.val.1) G + C β * pderiv (Sum.inr e.val.2) G) := by
    rw [pderiv_eval₂_C]
    have hsum_eq :
        ∑ w : Var10, eval₂ C (upperLinMap a i) (pderiv w G) * pderiv (upEdge5 i e) (upperLinMap a i w) =
          eval₂ C (upperLinMap a i) (pderiv (Sum.inl e) G) * 1 +
          eval₂ C (upperLinMap a i) (pderiv (Sum.inr e.val.1) G) * C α +
          eval₂ C (upperLinMap a i) (pderiv (Sum.inr e.val.2) G) * C β := by
      have hne1 : (Sum.inl e : Var10) ≠ Sum.inr e.val.1 := Sum.inl_ne_inr
      have hne2 : (Sum.inl e : Var10) ≠ Sum.inr e.val.2 := Sum.inl_ne_inr
      have hne12 : (Sum.inr e.val.1 : Var10) ≠ Sum.inr e.val.2 := fun h ↦ ne_of_lt e.property (Sum.inr.inj h)
      let S3 : Finset Var10 := {Sum.inl e, Sum.inr e.val.1, Sum.inr e.val.2}
      rw [← Finset.sum_subset (Finset.subset_univ S3)]
      · have hnot1 : (Sum.inl e : Var10) ∉ ({Sum.inr e.val.1, Sum.inr e.val.2} : Finset Var10) := by
          simp [hne1, hne2]
        dsimp only [S3]
        rw [Finset.sum_insert hnot1, Finset.sum_pair hne12]
        have he1 : pderiv (upEdge5 i e) (upperLinMap a i (Sum.inl e)) = 1 := by
          simp only [upperLinMap, pderiv_X_self]
        have he2 : pderiv (upEdge5 i e) (upperLinMap a i (Sum.inr e.val.1)) = C α := by
          simp only [upperLinMap, hed_eq, mkEdge5_symm huv]
          exact pderiv_starEdge_zLin a (Ne.symm huv)
        have he3 : pderiv (upEdge5 i e) (upperLinMap a i (Sum.inr e.val.2)) = C β := by
          simp only [upperLinMap, hed_eq]
          exact pderiv_starEdge_zLin a huv
        rw [he1, he2, he3]; ring
      · intro w _ hw
        cases w with
        | inl e' =>
          have hnee : upEdge5 i e ≠ upEdge5 i e' := fun h ↦ hw (by
            have := upEdge5_injective i h.symm; subst this; simp [S3])
          simp only [upperLinMap]; rw [pderiv_X_of_ne hnee, mul_zero]
        | inr q =>
          have hq1 : q ≠ e.val.1 := fun h ↦ hw (by subst h; simp [S3])
          have hq2 : q ≠ e.val.2 := fun h ↦ hw (by subst h; simp [S3])
          have hku : i.succAbove q ≠ u := fun h ↦ hq1 (Fin.succAbove_right_injective h)
          have hkv : i.succAbove q ≠ v := fun h ↦ hq2 (Fin.succAbove_right_injective h)
          simp only [upperLinMap, hed_eq, pderiv_other_zLin a huv hku hkv, mul_zero]
    rw [hsum_eq]; simp only [eval₂_add, eval₂_mul, eval₂_C]; ring
  rw [hpd1, hpd1] at h2zero
  -- Expand the second application using multiaffinity (`∂²/∂v² F = 0`) and `pderiv_comm_n0`:
  have hsimp :
      pderiv (Sum.inl e) (pderiv (Sum.inl e) F + C α * pderiv (Sum.inr e.val.1) F + C β * pderiv (Sum.inr e.val.2) F) +
      C α * pderiv (Sum.inr e.val.1) (pderiv (Sum.inl e) F + C α * pderiv (Sum.inr e.val.1) F + C β * pderiv (Sum.inr e.val.2) F) +
      C β * pderiv (Sum.inr e.val.2) (pderiv (Sum.inl e) F + C α * pderiv (Sum.inr e.val.1) F + C β * pderiv (Sum.inr e.val.2) F) =
      C (2 : K) * (C α * pderiv (Sum.inl e) (pderiv (Sum.inr e.val.1) F) +
        C β * pderiv (Sum.inl e) (pderiv (Sum.inr e.val.2) F) +
        C (α * β) * pderiv (Sum.inr e.val.1) (pderiv (Sum.inr e.val.2) F)) := by
    simp only [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      pderiv_pderiv_self_eq_zero_of_isMA hMA, map_mul]
    rw [pderiv_comm_n0 (Sum.inr e.val.1) (Sum.inl e),
      pderiv_comm_n0 (Sum.inr e.val.2) (Sum.inl e),
      pderiv_comm_n0 (Sum.inr e.val.2) (Sum.inr e.val.1)]
    have h2C : (C (2 : K) : MvPolynomial Var10 K) = 2 := map_ofNat C 2
    rw [h2C]; ring
  rw [hsimp, eval₂_mul, eval₂_C] at h2zero
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hmul := congrArg (C (2 : K)⁻¹ * ·) h2zero
  simp only [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2ne, map_one, one_mul] at hmul
  exact hmul

/-- Helper: 3×3 determinant elimination for `Dpq2_upperLin_eq_zero` on `a = c * (1, -1, 1, -1)`
and on pair `(0, 1)` for `a = c * (1, -1, -1, 1)`! -/
private theorem kill_pair_by_Dpq2 [CharZero K] {a : Fin 4 → K} {F : MvPolynomial Var10 K}
    (hMA : IsMA F)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F)
    (ha_nz : ∀ q : Fin 4, a q ≠ 0)
    (e : Pair4) (i₁ i₂ i₃ : Fin 5)
    (hdet :
      let α (i : Fin 5) := a (slot5 (i.succAbove e.val.1) (i.succAbove e.val.2))
      let β (i : Fin 5) := a (slot5 (i.succAbove e.val.2) (i.succAbove e.val.1))
      α i₁ * (β i₂ * (α i₃ * β i₃) - β i₃ * (α i₂ * β i₂)) -
      β i₁ * (α i₂ * (α i₃ * β i₃) - α i₃ * (α i₂ * β i₂)) +
      (α i₁ * β i₁) * (α i₂ * β i₃ - α i₃ * β i₂) ≠ 0) :
    pderiv (Sum.inl e) (pderiv (Sum.inr e.val.1) F) = 0 ∧
    pderiv (Sum.inl e) (pderiv (Sum.inr e.val.2) F) = 0 ∧
    pderiv (Sum.inr e.val.1) (pderiv (Sum.inr e.val.2) F) = 0 := by
  let A : MvPolynomial Var10 K := pderiv (Sum.inl e) (pderiv (Sum.inr e.val.1) F)
  let B : MvPolynomial Var10 K := pderiv (Sum.inl e) (pderiv (Sum.inr e.val.2) F)
  let D : MvPolynomial Var10 K := pderiv (Sum.inr e.val.1) (pderiv (Sum.inr e.val.2) F)
  let α (i : Fin 5) : K := a (slot5 (i.succAbove e.val.1) (i.succAbove e.val.2))
  let β (i : Fin 5) : K := a (slot5 (i.succAbove e.val.2) (i.succAbove e.val.1))
  have heq (i : Fin 5) : C (α i) * A + C (β i) * B + C (α i * β i) * D = 0 := by
    have h0 := Dpq2_upperLin_eq_zero hMA hinv i e
    exact eval₂_upperLinMap_injective (fun k _ ↦ ha_nz _) (by simpa [A, B, D, α, β] using h0)
  have h1 := heq i₁; have h2 := heq i₂; have h3 := heq i₃
  set det : K :=
    α i₁ * (β i₂ * (α i₃ * β i₃) - β i₃ * (α i₂ * β i₂)) -
    β i₁ * (α i₂ * (α i₃ * β i₃) - α i₃ * (α i₂ * β i₂)) +
    (α i₁ * β i₁) * (α i₂ * β i₃ - α i₃ * β i₂)
  have hA : C det * A = 0 := by
    have hcomb :
        C (β i₂ * (α i₃ * β i₃) - β i₃ * (α i₂ * β i₂)) * (C (α i₁) * A + C (β i₁) * B + C (α i₁ * β i₁) * D) -
        C (β i₁ * (α i₃ * β i₃) - β i₃ * (α i₁ * β i₁)) * (C (α i₂) * A + C (β i₂) * B + C (α i₂ * β i₂) * D) +
        C (β i₁ * (α i₂ * β i₂) - β i₂ * (α i₁ * β i₁)) * (C (α i₃) * A + C (β i₃) * B + C (α i₃ * β i₃) * D) =
        C det * A := by
      simp only [det, map_add, map_sub, map_mul]; ring
    rw [← hcomb, h1, h2, h3]; ring
  have hB : C det * B = 0 := by
    have hcomb :
        -C (α i₂ * (α i₃ * β i₃) - α i₃ * (α i₂ * β i₂)) * (C (α i₁) * A + C (β i₁) * B + C (α i₁ * β i₁) * D) +
        C (α i₁ * (α i₃ * β i₃) - α i₃ * (α i₁ * β i₁)) * (C (α i₂) * A + C (β i₂) * B + C (α i₂ * β i₂) * D) -
        C (α i₁ * (α i₂ * β i₂) - α i₂ * (α i₁ * β i₁)) * (C (α i₃) * A + C (β i₃) * B + C (α i₃ * β i₃) * D) =
        C det * B := by
      simp only [det, map_add, map_sub, map_mul]; ring
    rw [← hcomb, h1, h2, h3]; ring
  have hD : C det * D = 0 := by
    have hcomb :
        C (α i₂ * β i₃ - α i₃ * β i₂) * (C (α i₁) * A + C (β i₁) * B + C (α i₁ * β i₁) * D) -
        C (α i₁ * β i₃ - α i₃ * β i₁) * (C (α i₂) * A + C (β i₂) * B + C (α i₂ * β i₂) * D) +
        C (α i₁ * β i₂ - α i₂ * β i₁) * (C (α i₃) * A + C (β i₃) * B + C (α i₃ * β i₃) * D) =
        C det * D := by
      simp only [det, map_add, map_sub, map_mul]; ring
    rw [← hcomb, h1, h2, h3]; ring
  have hdet' : det ≠ 0 := hdet
  have hcancel (P : MvPolynomial Var10 K) (hP : C det * P = 0) : P = 0 := by
    have := congrArg (C det⁻¹ * ·) hP
    simp only [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet', map_one, one_mul] at this
    exact this
  exact ⟨hcancel A hA, hcancel B hB, hcancel D hD⟩

/-- For `a = c * (1, -1, 1, -1)` (`c ≠ 0`), ALL 12 incident derivatives `∂_{V_{qp}} ∂_{W_q} F = 0`! -/
private theorem k3_lin_alt_incident_zero [CharZero K] {a : Fin 4 → K}
    (ha0 : a 0 ≠ 0) (ha1 : a 1 = -a 0) (ha2 : a 2 = a 0) (ha3 : a 3 = -a 0)
    {F : MvPolynomial Var10 K} (hMA : IsMA F)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F) :
    ∀ (q p : Fin 4) (h : q ≠ p), pderiv (Sum.inl (mkPair4 q p h)) (pderiv (Sum.inr q) F) = 0 := by
  have hanz : ∀ q : Fin 4, a q ≠ 0 := fun q ↦ by
    fin_cases q
    · exact ha0
    · show a 1 ≠ 0; rw [ha1]; exact neg_ne_zero.mpr ha0
    · show a 2 ≠ 0; rw [ha2]; exact ha0
    · show a 3 ≠ 0; rw [ha3]; exact neg_ne_zero.mpr ha0
  have hpair : ∀ e : Pair4,
      pderiv (Sum.inl e) (pderiv (Sum.inr e.val.1) F) = 0 ∧
      pderiv (Sum.inl e) (pderiv (Sum.inr e.val.2) F) = 0 := by
    intro e
    have h4 : (-4 : K) * a 0 ^ 4 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (by norm_num)) (pow_ne_zero 4 ha0)
    have hcases : e = ⟨(0,1), by decide⟩ ∨ e = ⟨(0,2), by decide⟩ ∨ e = ⟨(0,3), by decide⟩ ∨
        e = ⟨(1,2), by decide⟩ ∨ e = ⟨(1,3), by decide⟩ ∨ e = ⟨(2,3), by decide⟩ := by
      revert e; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have h := kill_pair_by_Dpq2 hMA hinv hanz ⟨(0,1), by decide⟩ 0 1 2 (by
        have s01 : slot5 ((0:Fin 5).succAbove 0) ((0:Fin 5).succAbove 1) = 1 := by decide
        have s02 : slot5 ((0:Fin 5).succAbove 1) ((0:Fin 5).succAbove 0) = 1 := by decide
        have s11 : slot5 ((1:Fin 5).succAbove 0) ((1:Fin 5).succAbove 1) = 1 := by decide
        have s12 : slot5 ((1:Fin 5).succAbove 1) ((1:Fin 5).succAbove 0) = 0 := by decide
        have s21 : slot5 ((2:Fin 5).succAbove 0) ((2:Fin 5).succAbove 1) = 0 := by decide
        have s22 : slot5 ((2:Fin 5).succAbove 1) ((2:Fin 5).succAbove 0) = 0 := by decide
        dsimp only; rw [s01, s02, s11, s12, s21, s22, ha1]; convert h4 using 1; ring)
      exact ⟨h.1, h.2.1⟩
    · have h := kill_pair_by_Dpq2 hMA hinv hanz ⟨(0,2), by decide⟩ 0 1 3 (by
        have s01 : slot5 ((0:Fin 5).succAbove 0) ((0:Fin 5).succAbove 2) = 2 := by decide
        have s02 : slot5 ((0:Fin 5).succAbove 2) ((0:Fin 5).succAbove 0) = 1 := by decide
        have s11 : slot5 ((1:Fin 5).succAbove 0) ((1:Fin 5).succAbove 2) = 2 := by decide
        have s12 : slot5 ((1:Fin 5).succAbove 2) ((1:Fin 5).succAbove 0) = 0 := by decide
        have s31 : slot5 ((3:Fin 5).succAbove 0) ((3:Fin 5).succAbove 2) = 1 := by decide
        have s32 : slot5 ((3:Fin 5).succAbove 2) ((3:Fin 5).succAbove 0) = 0 := by decide
        dsimp only; rw [s01, s02, s11, s12, s31, s32, ha1, ha2]; convert h4 using 1; ring)
      exact ⟨h.1, h.2.1⟩
    · have h := kill_pair_by_Dpq2 hMA hinv hanz ⟨(0,3), by decide⟩ 0 1 4 (by
        have s01 : slot5 ((0:Fin 5).succAbove 0) ((0:Fin 5).succAbove 3) = 3 := by decide
        have s02 : slot5 ((0:Fin 5).succAbove 3) ((0:Fin 5).succAbove 0) = 1 := by decide
        have s11 : slot5 ((1:Fin 5).succAbove 0) ((1:Fin 5).succAbove 3) = 3 := by decide
        have s12 : slot5 ((1:Fin 5).succAbove 3) ((1:Fin 5).succAbove 0) = 0 := by decide
        have s41 : slot5 ((4:Fin 5).succAbove 0) ((4:Fin 5).succAbove 3) = 2 := by decide
        have s42 : slot5 ((4:Fin 5).succAbove 3) ((4:Fin 5).succAbove 0) = 0 := by decide
        dsimp only; rw [s01, s02, s11, s12, s41, s42, ha1, ha2, ha3]; convert h4 using 1; ring)
      exact ⟨h.1, h.2.1⟩
    · have h := kill_pair_by_Dpq2 hMA hinv hanz ⟨(1,2), by decide⟩ 0 2 3 (by
        have s01 : slot5 ((0:Fin 5).succAbove 1) ((0:Fin 5).succAbove 2) = 2 := by decide
        have s02 : slot5 ((0:Fin 5).succAbove 2) ((0:Fin 5).succAbove 1) = 2 := by decide
        have s21 : slot5 ((2:Fin 5).succAbove 1) ((2:Fin 5).succAbove 2) = 2 := by decide
        have s22 : slot5 ((2:Fin 5).succAbove 2) ((2:Fin 5).succAbove 1) = 1 := by decide
        have s31 : slot5 ((3:Fin 5).succAbove 1) ((3:Fin 5).succAbove 2) = 1 := by decide
        have s32 : slot5 ((3:Fin 5).succAbove 2) ((3:Fin 5).succAbove 1) = 1 := by decide
        dsimp only; rw [s01, s02, s21, s22, s31, s32, ha1, ha2]; convert h4 using 1; ring)
      exact ⟨h.1, h.2.1⟩
    · have h := kill_pair_by_Dpq2 hMA hinv hanz ⟨(1,3), by decide⟩ 0 2 4 (by
        have s01 : slot5 ((0:Fin 5).succAbove 1) ((0:Fin 5).succAbove 3) = 3 := by decide
        have s02 : slot5 ((0:Fin 5).succAbove 3) ((0:Fin 5).succAbove 1) = 2 := by decide
        have s21 : slot5 ((2:Fin 5).succAbove 1) ((2:Fin 5).succAbove 3) = 3 := by decide
        have s22 : slot5 ((2:Fin 5).succAbove 3) ((2:Fin 5).succAbove 1) = 1 := by decide
        have s41 : slot5 ((4:Fin 5).succAbove 1) ((4:Fin 5).succAbove 3) = 2 := by decide
        have s42 : slot5 ((4:Fin 5).succAbove 3) ((4:Fin 5).succAbove 1) = 1 := by decide
        dsimp only; rw [s01, s02, s21, s22, s41, s42, ha1, ha2, ha3]; convert h4 using 1; ring)
      exact ⟨h.1, h.2.1⟩
    · have h := kill_pair_by_Dpq2 hMA hinv hanz ⟨(2,3), by decide⟩ 0 3 4 (by
        have s01 : slot5 ((0:Fin 5).succAbove 2) ((0:Fin 5).succAbove 3) = 3 := by decide
        have s02 : slot5 ((0:Fin 5).succAbove 3) ((0:Fin 5).succAbove 2) = 3 := by decide
        have s31 : slot5 ((3:Fin 5).succAbove 2) ((3:Fin 5).succAbove 3) = 3 := by decide
        have s32 : slot5 ((3:Fin 5).succAbove 3) ((3:Fin 5).succAbove 2) = 2 := by decide
        have s41 : slot5 ((4:Fin 5).succAbove 2) ((4:Fin 5).succAbove 3) = 2 := by decide
        have s42 : slot5 ((4:Fin 5).succAbove 3) ((4:Fin 5).succAbove 2) = 2 := by decide
        dsimp only; rw [s01, s02, s31, s32, s41, s42, ha2, ha3]; convert h4 using 1; ring)
      exact ⟨h.1, h.2.1⟩
  intro q p hqp
  rcases lt_or_gt_of_ne hqp with hlt | hgt
  · have hmk : mkPair4 q p hqp = ⟨(q, p), hlt⟩ := by simp [mkPair4, hlt]
    rw [hmk]; exact (hpair ⟨(q, p), hlt⟩).1
  · have hmk : mkPair4 q p hqp = ⟨(p, q), hgt⟩ := by
      rw [mkPair4_symm hqp]; simp [mkPair4, hgt]
    rw [hmk]; exact (hpair ⟨(p, q), hgt⟩).2

/-- The 3 vertices of `Fin 5 \ {i, j}` in increasing order (for `i ≠ j`). -/
def kList (i j : Fin 5) (r : Fin 3) : Fin 5 :=
  i.succAbove ((slot5 i j).succAbove r)

theorem kList_symm {i j : Fin 5} (hij : i ≠ j) (r : Fin 3) : kList i j r = kList j i r := by
  revert i j hij r; decide

theorem kList_ne_left {i j : Fin 5} (hij : i ≠ j) (r : Fin 3) : kList i j r ≠ i := by
  revert i j hij r; decide

theorem kList_ne_right {i j : Fin 5} (hij : i ≠ j) (r : Fin 3) : kList i j r ≠ j := by
  revert i j hij r; decide

theorem kList_injective {i j : Fin 5} (hij : i ≠ j) : Function.Injective (kList i j) := by
  intro r₁ r₂ h; revert i j hij r₁ r₂ h; decide

/-- Canonical incident `Pair4` edge at `q : Fin 4` indexed by `r : Fin 3`. -/
def incPair4 (q : Fin 4) (r : Fin 3) : Pair4 :=
  mkPair4 q (q.succAbove r) (Ne.symm (Fin.succAbove_ne q r))

/-- Iterated `V`-derivative along `incPair4 q r` for `r ∈ S`. -/
def iterShiftV (q : Fin 4) (S : Finset (Fin 3)) (G : MvPolynomial Var10 K) : MvPolynomial Var10 K :=
  let G0 := if (0 : Fin 3) ∈ S then pderiv (Sum.inl (incPair4 q 0)) G else G
  let G1 := if (1 : Fin 3) ∈ S then pderiv (Sum.inl (incPair4 q 1)) G0 else G0
  if (2 : Fin 3) ∈ S then pderiv (Sum.inl (incPair4 q 2)) G1 else G1

theorem iterShiftV_empty (q : Fin 4) (G : MvPolynomial Var10 K) :
    iterShiftV q ∅ G = G := by
  simp [iterShiftV]

theorem iterShiftV_insert (q : Fin 4) {r : Fin 3} {S : Finset (Fin 3)} (hr : r ∉ S)
    (G : MvPolynomial Var10 K) :
    iterShiftV q (insert r S) G = pderiv (Sum.inl (incPair4 q r)) (iterShiftV q S G) := by
  fin_cases r
  · change iterShiftV q (insert 0 S) G = pderiv (Sum.inl (incPair4 q 0)) (iterShiftV q S G)
    have hr0 : (0 : Fin 3) ∉ S := hr
    dsimp only [iterShiftV]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, false_or, hr0]
    by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S <;> simp only [h1, h2, ↓reduceIte]
    · rw [pderiv_comm_n0 (Sum.inl (incPair4 q 0)) (Sum.inl (incPair4 q 2)),
        pderiv_comm_n0 (Sum.inl (incPair4 q 0)) (Sum.inl (incPair4 q 1))]
    · rw [pderiv_comm_n0 (Sum.inl (incPair4 q 0)) (Sum.inl (incPair4 q 1))]
    · rw [pderiv_comm_n0 (Sum.inl (incPair4 q 0)) (Sum.inl (incPair4 q 2))]
  · change iterShiftV q (insert 1 S) G = pderiv (Sum.inl (incPair4 q 1)) (iterShiftV q S G)
    have hr1 : (1 : Fin 3) ∉ S := hr
    dsimp only [iterShiftV]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, false_or, hr1]
    by_cases h2 : (2 : Fin 3) ∈ S <;> simp only [h2, ↓reduceIte]
    · rw [pderiv_comm_n0 (Sum.inl (incPair4 q 1)) (Sum.inl (incPair4 q 2))]
  · change iterShiftV q (insert 2 S) G = pderiv (Sum.inl (incPair4 q 2)) (iterShiftV q S G)
    have hr2 : (2 : Fin 3) ∉ S := hr
    dsimp only [iterShiftV]
    simp only [Finset.mem_insert, true_or, ↓reduceIte,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, false_or, hr2]

theorem iterShiftV_singleton (q : Fin 4) (r : Fin 3) (G : MvPolynomial Var10 K) :
    iterShiftV q {r} G = pderiv (Sum.inl (incPair4 q r)) G := by
  have hs : ({r} : Finset (Fin 3)) = insert r ∅ := rfl
  rw [hs, iterShiftV_insert q (Finset.notMem_empty r), iterShiftV_empty]

theorem pderiv_W_iterShiftV_eq_zero {q : Fin 4} {S : Finset (Fin 3)} {G : MvPolynomial Var10 K}
    (h0 : pderiv (Sum.inr q) G = 0) :
    pderiv (Sum.inr q) (iterShiftV q S G) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [iterShiftV_empty] using h0
  | insert r s hr ih =>
    rw [iterShiftV_insert q hr, pderiv_comm_n0, ih, map_zero]

/-- **Iterated 1-Parameter Shift Derivative Identity:**
for ANY `S : Finset (Fin 3)` and ANY `i ≠ j` in `Fin 5`:
`C (a (slot5 j i) * ∏ r ∈ S, a (slot5 (kList i j r) i)) * eval₂ C (upperLinMap a i) (iterShiftV (slot5 i j) S (pderiv (Sum.inr (slot5 i j)) F)) =`
`C ((-1 : K) ^ S.card * a (slot5 i j) * ∏ r ∈ S, a (slot5 (kList i j r) j)) * eval₂ C (upperLinMap a j) (iterShiftV (slot5 j i) S (pderiv (Sum.inr (slot5 j i)) F))`! -/
theorem iterShift_pderiv_eq_upperLin {a : Fin 4 → K} {F : MvPolynomial Var10 K} (hMA : IsMA F)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F)
    {i j : Fin 5} (hij : i ≠ j) (S : Finset (Fin 3)) :
    C (a (slot5 j i) * ∏ r ∈ S, a (slot5 (kList i j r) i)) *
      eval₂ C (upperLinMap a i) (iterShiftV (slot5 i j) S (pderiv (Sum.inr (slot5 i j)) F)) =
    C ((-1 : K) ^ S.card * a (slot5 i j) * ∏ r ∈ S, a (slot5 (kList i j r) j)) *
      eval₂ C (upperLinMap a j) (iterShiftV (slot5 j i) S (pderiv (Sum.inr (slot5 j i)) F)) := by
  classical
  have hD : ∀ (G : MvPolynomial Var10 K) (i' j' : Fin 5) (hi'j' : i' ≠ j') (r : Fin 3),
      pderiv (Sum.inr (slot5 i' j')) G = 0 →
      let k := kList i' j' r
      have hi'k : i' ≠ k := Ne.symm (kList_ne_left hi'j' r)
      have hj'k : j' ≠ k := Ne.symm (kList_ne_right hi'j' r)
      C (a (slot5 k i')) * pderiv (mkEdge5 j' k hj'k) (eval₂ C (upperLinMap a i') G) -
      C (a (slot5 k j')) * pderiv (mkEdge5 i' k hi'k) (eval₂ C (upperLinMap a i') G) =
        C (a (slot5 k i')) * eval₂ C (upperLinMap a i')
          (pderiv (Sum.inl (incPair4 (slot5 i' j') r)) G) := by
    intro G i' j' hi'j' r hG0 k hi'k hj'k
    rw [pderiv_eval₂_C, pderiv_eval₂_C, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    set v' : Pair4 := incPair4 (slot5 i' j') r
    have hv_eq : upEdge5 i' v' = mkEdge5 j' k hj'k :=
      (by decide : ∀ (i₁ j₁ : Fin 5) (h12 : i₁ ≠ j₁) (r₁ : Fin 3),
        upEdge5 i₁ (incPair4 (slot5 i₁ j₁) r₁) = mkEdge5 j₁ (kList i₁ j₁ r₁) (Ne.symm (kList_ne_right h12 r₁)))
        i' j' hi'j' r
    rw [Finset.sum_eq_single (Sum.inl v')]
    · have hv_ne : mkEdge5 i' k hi'k ≠ upEdge5 i' v' := by
        rw [← starEdge5_eq_mkEdge5 hi'k]; exact starEdge5_ne_upEdge5 i' _ v'
      simp only [upperLinMap, hv_eq, pderiv_X_self, pderiv_X_of_ne (hv_eq ▸ hv_ne), mul_one, mul_zero, sub_zero]
    · intro v _ hvv'
      cases v with
      | inl e =>
        have hne1 : mkEdge5 j' k hj'k ≠ upEdge5 i' e := by
          rw [← hv_eq]; exact fun h ↦ hvv' (congrArg Sum.inl (upEdge5_injective i' h.symm))
        have hne2 : mkEdge5 i' k hi'k ≠ upEdge5 i' e := by
          rw [← starEdge5_eq_mkEdge5 hi'k]; exact starEdge5_ne_upEdge5 i' _ e
        simp only [upperLinMap, pderiv_X_of_ne hne1, pderiv_X_of_ne hne2, mul_zero, sub_zero]
      | inr s =>
        by_cases hs1 : s = slot5 i' j'
        · subst hs1; simp [hG0]
        · by_cases hs2 : s = slot5 i' k
          · subst hs2
            simp only [upperLinMap, succAbove_slot5 (Ne.symm hi'k),
              pderiv_starEdge_zLin a hj'k, pderiv_starEdge_zLin a hi'k]
            ring
          · have hki' : i'.succAbove s ≠ i' := Fin.succAbove_ne i' s
            have hkj' : i'.succAbove s ≠ j' := fun h ↦ hs1 (by rw [← h, slot5_succAbove])
            have hkk : i'.succAbove s ≠ k := fun h ↦ hs2 (by rw [← h, slot5_succAbove])
            simp only [upperLinMap, pderiv_other_zLin a hj'k hkj' hkk, pderiv_other_zLin a hi'k hki' hkk,
              mul_zero, sub_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  induction S using Finset.induction_on with
  | empty =>
    simpa [iterShiftV_empty] using edge_deriv_eq_upperLin hinv hij
  | insert r s hr ih =>
    set k : Fin 5 := kList i j r
    have hik : i ≠ k := Ne.symm (kList_ne_left hij r)
    have hjk : j ≠ k := Ne.symm (kList_ne_right hij r)
    have hstep := congrArg (fun R : MvPolynomial Edge5 K ↦
      C (a (slot5 k i)) * pderiv (mkEdge5 j k hjk) R -
      C (a (slot5 k j)) * pderiv (mkEdge5 i k hik) R) ih
    simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero] at hstep
    have hLi :
        C (a (slot5 k i)) * pderiv (mkEdge5 j k hjk) (eval₂ C (upperLinMap a i) (iterShiftV (slot5 i j) s (pderiv (Sum.inr (slot5 i j)) F))) -
        C (a (slot5 k j)) * pderiv (mkEdge5 i k hik) (eval₂ C (upperLinMap a i) (iterShiftV (slot5 i j) s (pderiv (Sum.inr (slot5 i j)) F))) =
          C (a (slot5 k i)) * eval₂ C (upperLinMap a i) (iterShiftV (slot5 i j) (insert r s) (pderiv (Sum.inr (slot5 i j)) F)) := by
      rw [iterShiftV_insert (slot5 i j) hr]
      exact hD _ i j hij r (pderiv_W_iterShiftV_eq_zero (pderiv_pderiv_self_eq_zero_of_isMA hMA _))
    have hRj :
        C (a (slot5 k j)) * pderiv (mkEdge5 i k hik) (eval₂ C (upperLinMap a j) (iterShiftV (slot5 j i) s (pderiv (Sum.inr (slot5 j i)) F))) -
        C (a (slot5 k i)) * pderiv (mkEdge5 j k hjk) (eval₂ C (upperLinMap a j) (iterShiftV (slot5 j i) s (pderiv (Sum.inr (slot5 j i)) F))) =
          C (a (slot5 k j)) * eval₂ C (upperLinMap a j) (iterShiftV (slot5 j i) (insert r s) (pderiv (Sum.inr (slot5 j i)) F)) := by
      rw [iterShiftV_insert (slot5 j i) hr]
      have hsym : kList j i r = k := (kList_symm hij r).symm
      have hsub := hD (iterShiftV (slot5 j i) s (pderiv (Sum.inr (slot5 j i)) F)) j i (Ne.symm hij) r
        (pderiv_W_iterShiftV_eq_zero (pderiv_pderiv_self_eq_zero_of_isMA hMA _))
      simpa only [hsym] using hsub
    rw [Finset.prod_insert hr, Finset.prod_insert hr, Finset.card_insert_of_notMem hr, pow_succ]
    calc _ = C (a (slot5 j i) * ∏ x ∈ s, a (slot5 (kList i j x) i)) *
          (C (a (slot5 k i)) * eval₂ C (upperLinMap a i) (iterShiftV (slot5 i j) (insert r s) (pderiv (Sum.inr (slot5 i j)) F))) := by
          simp only [map_mul]; ring
      _ = C (a (slot5 j i) * ∏ x ∈ s, a (slot5 (kList i j x) i)) *
          (C (a (slot5 k i)) * pderiv (mkEdge5 j k hjk) (eval₂ C (upperLinMap a i) (iterShiftV (slot5 i j) s (pderiv (Sum.inr (slot5 i j)) F))) -
           C (a (slot5 k j)) * pderiv (mkEdge5 i k hik) (eval₂ C (upperLinMap a i) (iterShiftV (slot5 i j) s (pderiv (Sum.inr (slot5 i j)) F)))) := by
          rw [hLi]
      _ = C (a (slot5 k i)) * (C (a (slot5 j i) * ∏ x ∈ s, a (slot5 (kList i j x) i)) *
            pderiv (mkEdge5 j k hjk) (eval₂ C (upperLinMap a i) (iterShiftV (slot5 i j) s (pderiv (Sum.inr (slot5 i j)) F)))) -
          C (a (slot5 k j)) * (C (a (slot5 j i) * ∏ x ∈ s, a (slot5 (kList i j x) i)) *
            pderiv (mkEdge5 i k hik) (eval₂ C (upperLinMap a i) (iterShiftV (slot5 i j) s (pderiv (Sum.inr (slot5 i j)) F)))) := by ring
      _ = C (a (slot5 k i)) * (C ((-1 : K) ^ s.card * a (slot5 i j) * ∏ x ∈ s, a (slot5 (kList i j x) j)) *
            pderiv (mkEdge5 j k hjk) (eval₂ C (upperLinMap a j) (iterShiftV (slot5 j i) s (pderiv (Sum.inr (slot5 j i)) F)))) -
          C (a (slot5 k j)) * (C ((-1 : K) ^ s.card * a (slot5 i j) * ∏ x ∈ s, a (slot5 (kList i j x) j)) *
            pderiv (mkEdge5 i k hik) (eval₂ C (upperLinMap a j) (iterShiftV (slot5 j i) s (pderiv (Sum.inr (slot5 j i)) F)))) := hstep
      _ = -C ((-1 : K) ^ s.card * a (slot5 i j) * ∏ x ∈ s, a (slot5 (kList i j x) j)) *
          (C (a (slot5 k j)) * pderiv (mkEdge5 i k hik) (eval₂ C (upperLinMap a j) (iterShiftV (slot5 j i) s (pderiv (Sum.inr (slot5 j i)) F))) -
           C (a (slot5 k i)) * pderiv (mkEdge5 j k hjk) (eval₂ C (upperLinMap a j) (iterShiftV (slot5 j i) s (pderiv (Sum.inr (slot5 j i)) F)))) := by ring
      _ = -C ((-1 : K) ^ s.card * a (slot5 i j) * ∏ x ∈ s, a (slot5 (kList i j x) j)) *
          (C (a (slot5 k j)) * eval₂ C (upperLinMap a j) (iterShiftV (slot5 j i) (insert r s) (pderiv (Sum.inr (slot5 j i)) F))) := by
          rw [hRj]
      _ = _ := by simp only [map_mul, map_neg, map_one]; ring

/-- The 6 remaining variables `(V_{K_4 \ {q}}, W_{Fin 4 \ {q}})` embedded into `Var10`. -/
def embed6 (q : Fin 4) : Fin 3 ⊕ Fin 3 → Var10
  | Sum.inl 0 => Sum.inl (mkPair4 (q.succAbove 0) (q.succAbove 1) ((by decide : ∀ q' : Fin 4, q'.succAbove 0 ≠ q'.succAbove 1) q))
  | Sum.inl 1 => Sum.inl (mkPair4 (q.succAbove 0) (q.succAbove 2) ((by decide : ∀ q' : Fin 4, q'.succAbove 0 ≠ q'.succAbove 2) q))
  | Sum.inl 2 => Sum.inl (mkPair4 (q.succAbove 1) (q.succAbove 2) ((by decide : ∀ q' : Fin 4, q'.succAbove 1 ≠ q'.succAbove 2) q))
  | Sum.inr r => Sum.inr (q.succAbove r)

theorem embed6_injective (q : Fin 4) : Function.Injective (embed6 q) := by
  intro u v h; revert q u v h; decide

/-- Left inverse `Option` lookup for `embed6 q`. -/
def findEmbed6 (q : Fin 4) (v : Var10) : Option (Fin 3 ⊕ Fin 3) :=
  if v = embed6 q (Sum.inl 0) then some (Sum.inl 0)
  else if v = embed6 q (Sum.inl 1) then some (Sum.inl 1)
  else if v = embed6 q (Sum.inl 2) then some (Sum.inl 2)
  else if v = embed6 q (Sum.inr 0) then some (Sum.inr 0)
  else if v = embed6 q (Sum.inr 1) then some (Sum.inr 1)
  else if v = embed6 q (Sum.inr 2) then some (Sum.inr 2)
  else none

theorem findEmbed6_embed6 (q : Fin 4) (u : Fin 3 ⊕ Fin 3) : findEmbed6 q (embed6 q u) = some u := by
  revert q u; decide

theorem findEmbed6_eq_none_iff (q : Fin 4) (v : Var10) :
    findEmbed6 q v = none ↔ (v = Sum.inr q ∨ ∃ r : Fin 3, v = Sum.inl (incPair4 q r)) := by
  revert q v; decide

/-- Extract the 6-variable polynomial from `G : MvPolynomial Var10 K` independent of `W_q` and `V_{q, ·}`. -/
def unembed6 (q : Fin 4) (G : MvPolynomial Var10 K) : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
  eval₂ C (fun v ↦ match findEmbed6 q v with | some u => X u | none => 0) G

theorem rename_embed6_unembed6 {q : Fin 4} {G : MvPolynomial Var10 K}
    (hW : G.degreeOf (Sum.inr q) = 0)
    (hV : ∀ r : Fin 3, G.degreeOf (Sum.inl (incPair4 q r)) = 0) :
    rename (embed6 q) (unembed6 q G) = G := by
  classical
  unfold unembed6
  rw [rename_eq]
  change eval₂ C (fun u ↦ X (embed6 q u)) (eval₂ C _ G) = G
  conv_lhs => rw [G.as_sum, eval₂_sum, eval₂_sum]
  conv_rhs => rw [G.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval₂_monomial, eval₂_mul, eval₂_C, monomial_eq]
  congr 1
  rw [Finsupp.prod, eval₂_prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [eval₂_pow]
  congr 1
  cases h : findEmbed6 q v with
  | none =>
    exfalso
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle := monomial_le_degreeOf v hm
    rcases (findEmbed6_eq_none_iff q v).mp h with rfl | ⟨r, rfl⟩
    · rw [hW] at hle; omega
    · rw [hV r] at hle; omega
  | some u =>
    have hv_eq : v = embed6 q u := by
      have : ∀ (q' : Fin 4) (v' : Var10) (u' : Fin 3 ⊕ Fin 3), findEmbed6 q' v' = some u' → v' = embed6 q' u' := by
        decide
      exact this q v u h
    simp [hv_eq]

/-- On any pair `i ≠ j`, `upperLinMap a i ∘ embed6 (slot5 i j)` and `upperLinMap a j ∘ embed6 (slot5 j i)`
are IDENTICAL! -/
theorem upperLinMap_comp_embed6_symm (a : Fin 4 → K) {i j : Fin 5} (hij : i ≠ j) (u : Fin 3 ⊕ Fin 3) :
    upperLinMap a i (embed6 (slot5 i j) u) = upperLinMap a j (embed6 (slot5 j i) u) := by
  cases u with
  | inl r =>
    simp only [upperLinMap, embed6]
    fin_cases r <;> dsimp only
    · congr 1
      exact (by decide : ∀ (i' j' : Fin 5) (h : i' ≠ j'),
        upEdge5 i' (mkPair4 ((slot5 i' j').succAbove 0) ((slot5 i' j').succAbove 1) ((by decide : ∀ q : Fin 4, q.succAbove 0 ≠ q.succAbove 1) _)) =
        upEdge5 j' (mkPair4 ((slot5 j' i').succAbove 0) ((slot5 j' i').succAbove 1) ((by decide : ∀ q : Fin 4, q.succAbove 0 ≠ q.succAbove 1) _))) i j hij
    · congr 1
      exact (by decide : ∀ (i' j' : Fin 5) (h : i' ≠ j'),
        upEdge5 i' (mkPair4 ((slot5 i' j').succAbove 0) ((slot5 i' j').succAbove 2) ((by decide : ∀ q : Fin 4, q.succAbove 0 ≠ q.succAbove 2) _)) =
        upEdge5 j' (mkPair4 ((slot5 j' i').succAbove 0) ((slot5 j' i').succAbove 2) ((by decide : ∀ q : Fin 4, q.succAbove 0 ≠ q.succAbove 2) _))) i j hij
    · congr 1
      exact (by decide : ∀ (i' j' : Fin 5) (h : i' ≠ j'),
        upEdge5 i' (mkPair4 ((slot5 i' j').succAbove 1) ((slot5 i' j').succAbove 2) ((by decide : ∀ q : Fin 4, q.succAbove 1 ≠ q.succAbove 2) _)) =
        upEdge5 j' (mkPair4 ((slot5 j' i').succAbove 1) ((slot5 j' i').succAbove 2) ((by decide : ∀ q : Fin 4, q.succAbove 1 ≠ q.succAbove 2) _))) i j hij
  | inr r =>
    simp only [upperLinMap, embed6]
    congr 1
    exact (by decide : ∀ (i' j' : Fin 5) (h : i' ≠ j') (r' : Fin 3),
      i'.succAbove ((slot5 i' j').succAbove r') = j'.succAbove ((slot5 j' i').succAbove r')) i j hij r

/-- The 3 edges of the triangle `K_5 \ {i, j}` (for `i ≠ j`). -/
def triEdge (i j : Fin 5) (r : Fin 3) : Edge5 :=
  match r with
  | 0 => upEdge5 i (mkPair4 ((slot5 i j).succAbove 0) ((slot5 i j).succAbove 1)
      ((by decide : ∀ q' : Fin 4, q'.succAbove 0 ≠ q'.succAbove 1) (slot5 i j)))
  | 1 => upEdge5 i (mkPair4 ((slot5 i j).succAbove 0) ((slot5 i j).succAbove 2)
      ((by decide : ∀ q' : Fin 4, q'.succAbove 0 ≠ q'.succAbove 2) (slot5 i j)))
  | 2 => upEdge5 i (mkPair4 ((slot5 i j).succAbove 1) ((slot5 i j).succAbove 2)
      ((by decide : ∀ q' : Fin 4, q'.succAbove 1 ≠ q'.succAbove 2) (slot5 i j)))

private theorem triEdge_injective {i j : Fin 5} (hij : i ≠ j) : Function.Injective (triEdge i j) := by
  intro r₁ r₂ h; revert i j hij r₁ r₂ h; decide

private theorem pivEdge_injective_aux {i j : Fin 5} (hij : i ≠ j) (r₁ r₂ : Fin 3)
    (u₁ u₂ : Fin 5) (hu₁ : u₁ = i ∨ u₁ = j) (hu₂ : u₂ = i ∨ u₂ = j)
    (h1 : u₁ ≠ kList i j r₁) (h2 : u₂ ≠ kList i j r₂)
    (heq : mkEdge5 u₁ (kList i j r₁) h1 = mkEdge5 u₂ (kList i j r₂) h2) : r₁ = r₂ := by
  revert i j hij r₁ r₂ u₁ u₂ hu₁ hu₂ h1 h2 heq; decide

private theorem triEdge_ne_pivEdge_aux {i j : Fin 5} (hij : i ≠ j) (r₁ r₂ : Fin 3)
    (u : Fin 5) (hu : u = i ∨ u = j) (hne : u ≠ kList i j r₂) :
    triEdge i j r₁ ≠ mkEdge5 u (kList i j r₂) hne := by
  revert i j hij r₁ r₂ u hu hne; decide

/-- Injectivity of `eval₂ C (upperLinMap a i ∘ embed6 (slot5 i j))` whenever for every `r : Fin 3`,
at least one of `a (slot5 (kList i j r) i)` or `a (slot5 (kList i j r) j)` is nonzero! -/
theorem eval₂_upperLinMap_embed6_injective {a : Fin 4 → K} {i j : Fin 5} (hij : i ≠ j)
    (hinj : ∀ r : Fin 3, a (slot5 (kList i j r) i) ≠ 0 ∨ a (slot5 (kList i j r) j) ≠ 0) :
    Function.Injective (eval₂ C (fun u : Fin 3 ⊕ Fin 3 ↦ upperLinMap a i (embed6 (slot5 i j) u))) := by
  classical
  let piv (r : Fin 3) : Fin 5 := if a (slot5 (kList i j r) i) ≠ 0 then i else j
  have hpiv_ne (r : Fin 3) : piv r ≠ kList i j r := by
    dsimp only [piv]; split_ifs
    · exact Ne.symm (kList_ne_left hij r)
    · exact Ne.symm (kList_ne_right hij r)
  have hpiv_nz (r : Fin 3) : a (slot5 (kList i j r) (piv r)) ≠ 0 := by
    dsimp only [piv]; split_ifs with h
    · exact h
    · exact (hinj r).resolve_left h
  let pivEdge (r : Fin 3) : Edge5 := mkEdge5 (piv r) (kList i j r) (hpiv_ne r)
  let findTri (ed : Edge5) : Option (Fin 3) :=
    if ed = triEdge i j 0 then some 0
    else if ed = triEdge i j 1 then some 1
    else if ed = triEdge i j 2 then some 2
    else none
  let findPiv (ed : Edge5) : Option (Fin 3) :=
    if ed = pivEdge 0 then some 0
    else if ed = pivEdge 1 then some 1
    else if ed = pivEdge 2 then some 2
    else none
  have htri_inj : Function.Injective (triEdge i j) := triEdge_injective hij
  have hpiv_inj : Function.Injective pivEdge := fun r₁ r₂ h ↦
    pivEdge_injective_aux hij r₁ r₂ (piv r₁) (piv r₂)
      (by dsimp [piv]; split_ifs <;> simp) (by dsimp [piv]; split_ifs <;> simp)
      (hpiv_ne r₁) (hpiv_ne r₂) h
  have htri_ne_piv (r₁ r₂ : Fin 3) : triEdge i j r₁ ≠ pivEdge r₂ :=
    triEdge_ne_pivEdge_aux hij r₁ r₂ (piv r₂) (by dsimp [piv]; split_ifs <;> simp) (hpiv_ne r₂)
  let invMap : Edge5 → MvPolynomial (Fin 3 ⊕ Fin 3) K := fun ed ↦
    match findTri ed with
    | some r => X (Sum.inl r)
    | none =>
      match findPiv ed with
      | some r =>
        let k := kList i j r
        C (a (slot5 k (piv r)))⁻¹ *
          (X (Sum.inr r) - ∑ s ∈ Finset.univ.erase (slot5 k (piv r)),
            C (a s) * match findTri (starEdge5 k s) with | some t => X (Sum.inl t) | none => 0)
      | none => 0
  have hfindTri_eq (r : Fin 3) : findTri (triEdge i j r) = some r := by
    fin_cases r
    · simp [findTri]
    · simp [findTri, show triEdge i j 1 ≠ triEdge i j 0 from fun h ↦ absurd (htri_inj h) (by decide)]
    · simp [findTri, show triEdge i j 2 ≠ triEdge i j 0 from fun h ↦ absurd (htri_inj h) (by decide),
        show triEdge i j 2 ≠ triEdge i j 1 from fun h ↦ absurd (htri_inj h) (by decide)]
  have hfindPiv_eq (r : Fin 3) : findPiv (pivEdge r) = some r := by
    fin_cases r
    · simp [findPiv]
    · simp [findPiv, show pivEdge 1 ≠ pivEdge 0 from fun h ↦ absurd (hpiv_inj h) (by decide)]
    · simp [findPiv, show pivEdge 2 ≠ pivEdge 0 from fun h ↦ absurd (hpiv_inj h) (by decide),
        show pivEdge 2 ≠ pivEdge 1 from fun h ↦ absurd (hpiv_inj h) (by decide)]
  have hcomp (u : Fin 3 ⊕ Fin 3) :
      eval₂ C invMap (upperLinMap a i (embed6 (slot5 i j) u)) = X u := by
    cases u with
    | inl r =>
      have htri : upperLinMap a i (embed6 (slot5 i j) (Sum.inl r)) = X (triEdge i j r) := by
        fin_cases r <;> rfl
      rw [htri, eval₂_X]
      simp [invMap, hfindTri_eq r]
    | inr r =>
      set k := kList i j r
      have hzk : upperLinMap a i (embed6 (slot5 i j) (Sum.inr r)) = zLin a k := rfl
      rw [hzk, zLin, eval₂_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (slot5 k (piv r)))]
      have hstar_piv : starEdge5 k (slot5 k (piv r)) = pivEdge r := by
        rw [starEdge5_eq_mkEdge5 (Ne.symm (hpiv_ne r)), mkEdge5_symm (Ne.symm (hpiv_ne r))]
      have hterm0 : eval₂ C invMap (C (a (slot5 k (piv r))) * X (starEdge5 k (slot5 k (piv r)))) =
          X (Sum.inr r) - ∑ s ∈ Finset.univ.erase (slot5 k (piv r)),
            C (a s) * match findTri (starEdge5 k s) with | some t => X (Sum.inl t) | none => 0 := by
        rw [hstar_piv, eval₂_mul, eval₂_C, eval₂_X]
        have hnotTri : findTri (pivEdge r) = none := by
          simp only [findTri]
          rw [if_neg (htri_ne_piv 0 r).symm, if_neg (htri_ne_piv 1 r).symm, if_neg (htri_ne_piv 2 r).symm]
        simp only [invMap, hnotTri, hfindPiv_eq r]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hpiv_nz r), map_one, one_mul]
      have hterm_other (s : Fin 4) (hs : s ∈ Finset.univ.erase (slot5 k (piv r))) :
          eval₂ C invMap (C (a s) * X (starEdge5 k s)) =
            C (a s) * match findTri (starEdge5 k s) with | some t => X (Sum.inl t) | none => 0 := by
        rw [eval₂_mul, eval₂_C, eval₂_X]
        congr 1
        dsimp only [invMap]
        cases hft : findTri (starEdge5 k s) with
        | some t => rfl
        | none =>
          -- `starEdge5 k s` is NOT in the triangle and NOT `pivEdge r`, so it's the OTHER edge `mkEdge5 (other) k`
          -- and is NOT equal to ANY `pivEdge r'`!
          have hnotPiv : findPiv (starEdge5 k s) = none := by
            have hne_piv (r' : Fin 3) : starEdge5 k s ≠ pivEdge r' := by
              by_cases hrr : r' = r
              · subst hrr; rw [← hstar_piv]
                exact fun h ↦ (Finset.mem_erase.mp hs).1 (starEdge5_injective k h)
              · -- `starEdge5 k s` connects `k` to `k.succAbove s`; `pivEdge r'` connects `piv r' ∈ {i, j}` to `kList i j r' ≠ k`.
                have hdisj : ∀ (u : Fin 5), (u = i ∨ u = j) → ∀ (hu : u ≠ kList i j r'),
                    starEdge5 (kList i j r) s ≠ mkEdge5 u (kList i j r') hu := by
                  intro u hu hne heq
                  -- If `starEdge5 k s = mkEdge5 u k'`, then `{k, k.succAbove s} = {u, k'}`.
                  -- Since `k ∉ {i, j}` and `k ≠ k'`, IMPOSSIBLE!
                  have : ∀ (i' j' : Fin 5) (hi'j' : i' ≠ j') (r₁ r₂ : Fin 3) (hr12 : r₂ ≠ r₁)
                      (s' : Fin 4) (u' : Fin 5) (hu' : u' = i' ∨ u' = j') (hne' : u' ≠ kList i' j' r₂),
                      starEdge5 (kList i' j' r₁) s' ≠ mkEdge5 u' (kList i' j' r₂) hne' := by decide
                  exact this i j hij r r' hrr s u hu hne heq
                exact hdisj (piv r') (by dsimp [piv]; split_ifs <;> simp) (hpiv_ne r')
            simp [findPiv, hne_piv 0, hne_piv 1, hne_piv 2]
          simp [hnotPiv]
      rw [hterm0, Finset.sum_congr rfl hterm_other]; ring
  intro P Q hPQ
  have hL (R : MvPolynomial (Fin 3 ⊕ Fin 3) K) :
      eval₂ C invMap (eval₂ C (fun u ↦ upperLinMap a i (embed6 (slot5 i j) u)) R) = R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p u hp => simp [hp, hcomp]
  rw [← hL P, ← hL Q, hPQ]

/-- Given `G_q` depending only on `embed6 q` (`∀ q, H q = unembed6 q G_q`), deduce the exact 2-term equation
between `H (slot5 i j)` and `H (slot5 j i)` on any injective pair `(i, j)`. -/
theorem unembed6_pair_eq {a : Fin 4 → K} {F : MvPolynomial Var10 K} (hMA : IsMA F)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F)
    (S : Finset (Fin 3))
    (hind : ∀ (q : Fin 4) (r : Fin 3),
      (iterShiftV q S (pderiv (Sum.inr q) F)).degreeOf (Sum.inl (incPair4 q r)) = 0)
    {i j : Fin 5} (hij : i ≠ j)
    (hinj : ∀ r : Fin 3, a (slot5 (kList i j r) i) ≠ 0 ∨ a (slot5 (kList i j r) j) ≠ 0) :
    let H (q : Fin 4) := unembed6 q (iterShiftV q S (pderiv (Sum.inr q) F))
    C (a (slot5 j i) * ∏ r ∈ S, a (slot5 (kList i j r) i)) * H (slot5 i j) =
    C ((-1 : K) ^ S.card * a (slot5 i j) * ∏ r ∈ S, a (slot5 (kList i j r) j)) * H (slot5 j i) := by
  intro H
  have heq := iterShift_pderiv_eq_upperLin hMA hinv hij S
  have hW (q : Fin 4) : (iterShiftV q S (pderiv (Sum.inr q) F)).degreeOf (Sum.inr q) = 0 := by
    classical
    have hdeg_le : ∀ (s : Finset (Fin 3)) (P : MvPolynomial Var10 K),
        (iterShiftV q s P).degreeOf (Sum.inr q) ≤ P.degreeOf (Sum.inr q) := by
      intro s P; induction s using Finset.induction_on with
      | empty => simp [iterShiftV_empty]
      | insert r t hr ih =>
        rw [iterShiftV_insert q hr]
        refine le_trans ?_ ih
        rw [degreeOf_eq_sup, degreeOf_eq_sup]
        refine Finset.sup_le fun m' hm' ↦ ?_
        have hne := mem_support_iff.mp hm'
        rw [coeff_pderiv] at hne
        have hpm := mem_support_iff.mpr (left_ne_zero_of_mul hne)
        have := Finset.le_sup (f := fun g : Var10 →₀ ℕ ↦ g (Sum.inr q)) hpm
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne Sum.inl_ne_inr.symm, add_zero] at this
        exact this
    exact Nat.eq_zero_of_le_zero ((hdeg_le S _).trans (degreeOf_pderiv_self_eq_zero_of_isMA hMA (Sum.inr q)).le)
  have hri : iterShiftV (slot5 i j) S (pderiv (Sum.inr (slot5 i j)) F) =
      rename (embed6 (slot5 i j)) (H (slot5 i j)) :=
    (rename_embed6_unembed6 (hW _) (hind _)).symm
  have hrj : iterShiftV (slot5 j i) S (pderiv (Sum.inr (slot5 j i)) F) =
      rename (embed6 (slot5 j i)) (H (slot5 j i)) :=
    (rename_embed6_unembed6 (hW _) (hind _)).symm
  rw [hri, hrj, eval₂_rename, eval₂_rename] at heq
  have hfun : upperLinMap a j ∘ embed6 (slot5 j i) = upperLinMap a i ∘ embed6 (slot5 i j) :=
    funext fun u ↦ (upperLinMap_comp_embed6_symm a hij u).symm
  rw [hfun] at heq
  have hphi : eval₂ C (fun u ↦ upperLinMap a i (embed6 (slot5 i j) u))
      (C (a (slot5 j i) * ∏ r ∈ S, a (slot5 (kList i j r) i)) * H (slot5 i j)) =
      eval₂ C (fun u ↦ upperLinMap a i (embed6 (slot5 i j) u))
      (C ((-1 : K) ^ S.card * a (slot5 i j) * ∏ r ∈ S, a (slot5 (kList i j r) j)) * H (slot5 j i)) := by
    simp only [eval₂_mul, eval₂_C]; exact heq
  exact eval₂_upperLinMap_embed6_injective hij hinj hphi

/-- Helper: kill `H q = 0` from `C c * H q = 0` with `c ≠ 0`. -/
private theorem eq_zero_of_C_mul_eq_zero {σ : Type*} {c : K} (hc : c ≠ 0)
    {P : MvPolynomial σ K} (h : C c * P = 0) : P = 0 := by
  have := congrArg (C c⁻¹ * ·) h
  simp only [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
  exact this

/-- Helper: for `C cL * P = C cR * Q` with `P = 0` and `cR ≠ 0`, `Q = 0`. -/
private theorem eq_zero_right_of_C_mul {σ : Type*} {cL cR : K} (hcR : cR ≠ 0)
    {P Q : MvPolynomial σ K} (hP : P = 0) (h : C cL * P = C cR * Q) : Q = 0 := by
  rw [hP, mul_zero] at h
  exact eq_zero_of_C_mul_eq_zero hcR h.symm

/-- Helper: for `C cL * P = C cR * Q` with `Q = 0` and `cL ≠ 0`, `P = 0`. -/
private theorem eq_zero_left_of_C_mul {σ : Type*} {cL cR : K} (hcL : cL ≠ 0)
    {P Q : MvPolynomial σ K} (hQ : Q = 0) (h : C cL * P = C cR * Q) : P = 0 := by
  rw [hQ, mul_zero] at h
  exact eq_zero_of_C_mul_eq_zero hcL h

/-- Helper: from `C cL * P = C cR * P` and `cL - cR ≠ 0`, `P = 0`. -/
private theorem eq_zero_of_C_diag {σ : Type*} {cL cR : K} (hsub : cL - cR ≠ 0)
    {P : MvPolynomial σ K} (h : C cL * P = C cR * P) : P = 0 := by
  have h1 : C (cL - cR) * P = 0 := by rw [map_sub, sub_mul, h, sub_self]
  exact eq_zero_of_C_mul_eq_zero hsub h1

private theorem slot5_kList_0_eq (j : Fin 5) (hj : (0 : Fin 5) ≠ j) (r : Fin 3) :
    slot5 (kList 0 j r) 0 = 0 := by revert j hj r; decide

private theorem slot5_kList_4_eq (i : Fin 5) (hi : i ≠ 4) (r : Fin 3) :
    slot5 (kList i 4 r) 4 = 3 := by revert i hi r; decide

private theorem slot5_kList_01_1 (r : Fin 3) : slot5 (kList 0 1 r) 1 = 1 := by revert r; decide
private theorem slot5_kList_34_3 (r : Fin 3) : slot5 (kList 3 4 r) 3 = 2 := by revert r; decide
private theorem slot5_kList_24_2 (r : Fin 3) : slot5 (kList 2 4 r) 2 = 1 ∨ slot5 (kList 2 4 r) 2 = 2 := by revert r; decide
private theorem slot5_kList_02_2 (r : Fin 3) : slot5 (kList 0 2 r) 2 = 1 ∨ slot5 (kList 0 2 r) 2 = 2 := by revert r; decide
private theorem slot5_kList_ne {i j : Fin 5} (hij : i ≠ j) (r : Fin 3) :
    slot5 (kList i j r) i ≠ slot5 (kList i j r) j := by revert i j hij r; decide

set_option maxHeartbeats 400000 in
/-- **Universal Kill of One Nonempty Subset `S ⊆ Fin 3` (`kill_H_of_nonempty`):**
assuming `a` is NOT one of the 3 two-entry adjacent vectors and NOT `c * (1, -1, 1, -1)`,
and assuming the downward induction hypothesis on `S`, EVERY `iterShiftV q S (pderiv (Sum.inr q) F) = 0`! -/
private theorem kill_H_of_nonempty [CharZero K] {a : Fin 4 → K}
    (hsum : ∑ q : Fin 4, a q = 0) (hne : ∃ q : Fin 4, a q ≠ 0)
    (hnot01 : ¬ (a 2 = 0 ∧ a 3 = 0))
    (hnot12 : ¬ (a 0 = 0 ∧ a 3 = 0))
    (hnot23 : ¬ (a 0 = 0 ∧ a 1 = 0))
    (hnotAlt : ¬ (a 1 = -a 0 ∧ a 2 = a 0 ∧ a 3 = -a 0))
    {F : MvPolynomial Var10 K} (hMA : IsMA F)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F)
    (S : Finset (Fin 3)) (hSne : S.Nonempty)
    (hind : ∀ (q : Fin 4) (r : Fin 3),
      (iterShiftV q S (pderiv (Sum.inr q) F)).degreeOf (Sum.inl (incPair4 q r)) = 0) :
    ∀ q : Fin 4, iterShiftV q S (pderiv (Sum.inr q) F) = 0 := by
  let H (q : Fin 4) := unembed6 q (iterShiftV q S (pderiv (Sum.inr q) F))
  have hW (q : Fin 4) : (iterShiftV q S (pderiv (Sum.inr q) F)).degreeOf (Sum.inr q) = 0 := by
    have h0 := pderiv_W_iterShiftV_eq_zero (S := S) (pderiv_pderiv_self_eq_zero_of_isMA hMA (Sum.inr q))
    exact degreeOf_eq_zero_of_pderiv_eq_zero h0
  suffices hH : ∀ q : Fin 4, H q = 0 by
    intro q
    rw [← rename_embed6_unembed6 (hW q) (hind q)]
    change rename (embed6 q) (H q) = 0
    rw [hH q, map_zero]
  have hH_zero_of_a (q : Fin 4) (haq : a q = 0) : H q = 0 := by
    have hp0 := pderiv_W_eq_zero_of_a_eq_zero hsum hne hinv haq
    have hiter0 : ∀ (s : Finset (Fin 3)), iterShiftV q s (0 : MvPolynomial Var10 K) = 0 := by
      intro s; classical induction s using Finset.induction_on with
      | empty => simp [iterShiftV_empty]
      | insert r t hr ih =>
        rw [iterShiftV_insert q hr, ih, map_zero]
    simp only [H, hp0, hiter0, unembed6, eval₂_zero]
  have hsum4 : a 0 + a 1 + a 2 + a 3 = 0 := by rwa [Fin.sum_univ_four] at hsum
  have hpair_eq (i j : Fin 5) (hij : i ≠ j)
      (hinj : ∀ r : Fin 3, a (slot5 (kList i j r) i) ≠ 0 ∨ a (slot5 (kList i j r) j) ≠ 0) :
      C (a (slot5 j i) * ∏ r ∈ S, a (slot5 (kList i j r) i)) * H (slot5 i j) =
      C ((-1 : K) ^ S.card * a (slot5 i j) * ∏ r ∈ S, a (slot5 (kList i j r) j)) * H (slot5 j i) :=
    unembed6_pair_eq hMA hinv S hind hij hinj
  -- Helper: whenever `a` has at most ONE zero, EVERY pair `(i, j)` (`i ≠ j`) is injective!
  have hinj_of_at_most_one_zero (h1z : ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ → a q₁ ≠ 0 ∨ a q₂ ≠ 0)
      (i j : Fin 5) (hij : i ≠ j) :
      ∀ r : Fin 3, a (slot5 (kList i j r) i) ≠ 0 ∨ a (slot5 (kList i j r) j) ≠ 0 :=
    fun r ↦ h1z _ _ (slot5_kList_ne hij r)
  -- Helper: enumerate all 7 nonempty subsets `S ⊆ Fin 3`!
  have hScases : S = {0, 1, 2} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨
      S = {0} ∨ S = {1} ∨ S = {2} :=
    (by decide : ∀ S' : Finset (Fin 3), S'.Nonempty →
      S' = {0, 1, 2} ∨ S' = {0, 1} ∨ S' = {0, 2} ∨ S' = {1, 2} ∨ S' = {0} ∨ S' = {1} ∨ S' = {2}) S hSne
  -- Split by which entries of `a` vanish!
  by_cases ha0 : a 0 = 0
  · -- `a 0 = 0`, so `a 1 ≠ 0` (by `hnot23`), `a 3 ≠ 0` (by `hnot12`), and `a 1 + a 2 + a 3 = 0`.
    have ha1 : a 1 ≠ 0 := fun h ↦ hnot23 ⟨ha0, h⟩
    have ha3 : a 3 ≠ 0 := fun h ↦ hnot12 ⟨ha0, h⟩
    have hH0 : H 0 = 0 := hH_zero_of_a 0 ha0
    by_cases ha2 : a 2 = 0
    · -- Non-adjacent 2-zero case `a = (0, a 1, 0, -a 1)`!
      have hH2 : H 2 = 0 := hH_zero_of_a 2 ha2
      have hinj34 : ∀ r : Fin 3, a (slot5 (kList 3 4 r) 3) ≠ 0 ∨ a (slot5 (kList 3 4 r) 4) ≠ 0 := fun r ↦
        Or.inr (by rw [slot5_kList_4_eq 3 (by decide) r]; exact ha3)
      have hinj14 : ∀ r : Fin 3, a (slot5 (kList 1 4 r) 1) ≠ 0 ∨ a (slot5 (kList 1 4 r) 4) ≠ 0 := fun r ↦
        Or.inr (by rw [slot5_kList_4_eq 1 (by decide) r]; exact ha3)
      have h34 := hpair_eq 3 4 (by decide) hinj34
      have h14 := hpair_eq 1 4 (by decide) hinj14
      have hH3 : H 3 = 0 := by
        simp only [show slot5 3 4 = 3 by decide, show slot5 4 3 = 3 by decide] at h34
        have hL0 : a 3 * ∏ r ∈ S, a (slot5 (kList 3 4 r) 3) = 0 := by
          obtain ⟨r₀, hr₀⟩ := hSne
          have h0r : a (slot5 (kList 3 4 r₀) 3) = 0 := by rw [slot5_kList_34_3 r₀]; exact ha2
          rw [Finset.prod_eq_zero hr₀ h0r, mul_zero]
        have hRnz : (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 3 4 r) 4) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha3)
            (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by rw [slot5_kList_4_eq 3 (by decide) r]; exact ha3)
        exact eq_zero_of_C_diag (by rw [hL0, zero_sub]; exact neg_ne_zero.mpr hRnz) h34
      have hH1 : H 1 = 0 := by
        simp only [show slot5 1 4 = 3 by decide, show slot5 4 1 = 1 by decide, hH3, mul_zero] at h14
        have hRnz : (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 1 4 r) 4) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha3)
            (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by rw [slot5_kList_4_eq 1 (by decide) r]; exact ha3)
        exact eq_zero_of_C_mul_eq_zero hRnz h14.symm
      intro q; fin_cases q
      · exact hH0
      · exact hH1
      · exact hH2
      · exact hH3
    · -- 1-zero case `a 0 = 0`, `a 1, a 2, a 3 ≠ 0`!
      have h1z : ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ → a q₁ ≠ 0 ∨ a q₂ ≠ 0 := fun q₁ q₂ hne' ↦ by
        fin_cases q₁ <;> fin_cases q₂ <;> first | exact absurd rfl hne' | exact Or.inl ha1 | exact Or.inl ha2 | exact Or.inl ha3 | exact Or.inr ha1 | exact Or.inr ha2 | exact Or.inr ha3
      have ha3eq : a 3 = -(a 1 + a 2) := by linear_combination hsum4 - ha0
      have h12 := hpair_eq 1 2 (by decide) (hinj_of_at_most_one_zero h1z 1 2 (by decide))
      have h13 := hpair_eq 1 3 (by decide) (hinj_of_at_most_one_zero h1z 1 3 (by decide))
      have h14 := hpair_eq 1 4 (by decide) (hinj_of_at_most_one_zero h1z 1 4 (by decide))
      have h23 := hpair_eq 2 3 (by decide) (hinj_of_at_most_one_zero h1z 2 3 (by decide))
      have h24 := hpair_eq 2 4 (by decide) (hinj_of_at_most_one_zero h1z 2 4 (by decide))
      have h34 := hpair_eq 3 4 (by decide) (hinj_of_at_most_one_zero h1z 3 4 (by decide))
      -- Helper: if `H 2 ≠ 0` AND `H 3 ≠ 0`, both `(2,3)` and `(3,4)` diagonal coeffs vanish!
      -- Wait: `(2,4)` connects `H 3` and `H 2` with nonzero coeffs `a1^? a2^?` and `± a3^?`!
      have h24_iff : H 2 = 0 ↔ H 3 = 0 := by
        simp only [show slot5 2 4 = 3 by decide, show slot5 4 2 = 2 by decide] at h24
        have hLnz : a 2 * ∏ r ∈ S, a (slot5 (kList 2 4 r) 2) ≠ 0 := by
          refine mul_ne_zero ha2 (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
          rcases slot5_kList_24_2 r with h | h <;> rw [h] <;> assumption
        have hRnz : (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 2 4 r) 4) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha3)
            (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
          rw [slot5_kList_4_eq 2 (by decide) r]; exact ha3
        exact ⟨fun h20 ↦ eq_zero_left_of_C_mul hLnz h20 h24,
               fun h30 ↦ eq_zero_right_of_C_mul hRnz h30 h24⟩
      have hH23 : H 2 = 0 ∧ H 3 = 0 := by
        by_contra hnot
        have h2ne : H 2 ≠ 0 := fun h20 ↦ hnot ⟨h20, h24_iff.mp h20⟩
        have h3ne : H 3 ≠ 0 := fun h30 ↦ h2ne (h24_iff.mpr h30)
        have hdiag23 : a 2 * ∏ r ∈ S, a (slot5 (kList 2 3 r) 2) -
            (-1 : K) ^ S.card * a 2 * ∏ r ∈ S, a (slot5 (kList 2 3 r) 3) = 0 := by
          by_contra hne'
          exact h2ne (eq_zero_of_C_diag hne' (by simpa [show slot5 2 3 = 2 by decide, show slot5 3 2 = 2 by decide] using h23))
        have hdiag34 : a 3 * ∏ r ∈ S, a (slot5 (kList 3 4 r) 3) -
            (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 3 4 r) 4) = 0 := by
          by_contra hne'
          exact h3ne (eq_zero_of_C_diag hne' (by simpa [show slot5 3 4 = 3 by decide, show slot5 4 3 = 3 by decide] using h34))
        rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- S = {0,1,2}: (2,3) gives `a2^2*(a1^2 - a1*a2 - a2^2) = 0`, (3,4) gives `a1*(a1+a2)*(a1^2+3a1a2+3a2^2) = 0`!
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
            Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
            show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide] at hdiag23 hdiag34
          simp only [show slot5 (kList 2 3 0) 2 = 1 by decide, show slot5 (kList 2 3 1) 2 = 1 by decide,
            show slot5 (kList 2 3 2) 2 = 2 by decide, show slot5 (kList 2 3 0) 3 = 2 by decide,
            show slot5 (kList 2 3 1) 3 = 2 by decide, show slot5 (kList 2 3 2) 3 = 3 by decide,
            show slot5 (kList 3 4 0) 3 = 2 by decide, show slot5 (kList 3 4 1) 3 = 2 by decide,
            show slot5 (kList 3 4 2) 3 = 2 by decide, show slot5 (kList 3 4 0) 4 = 3 by decide,
            show slot5 (kList 3 4 1) 4 = 3 by decide, show slot5 (kList 3 4 2) 4 = 3 by decide, ha3eq] at hdiag23 hdiag34
          have hf1 : a 1 ^ 2 - a 1 * a 2 - a 2 ^ 2 = 0 := by
            have h1 : a 2 ^ 2 * (a 1 ^ 2 - a 1 * a 2 - a 2 ^ 2) = 0 := by linear_combination hdiag23
            exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha2)
          have hf2 : a 1 ^ 2 + 3 * a 1 * a 2 + 3 * a 2 ^ 2 = 0 := by
            have h2 : a 1 * (a 1 + a 2) * (a 1 ^ 2 + 3 * a 1 * a 2 + 3 * a 2 ^ 2) = 0 := by linear_combination hdiag34
            have h12ne : a 1 + a 2 ≠ 0 := fun h0 ↦ ha3 (by rw [ha3eq, h0, neg_zero])
            exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero ha1 h12ne)
          have h4a1 : (4 : K) * a 1 ^ 2 = 0 := by linear_combination 3 * hf1 + hf2
          exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha1)) h4a1
        · -- S = {0,1}: (2,3) gives `a1 = a2` or `a1 + a2 = 0`, (3,4) gives `a1 + 2a2 = 0`
          rw [Finset.prod_insert (by decide), Finset.prod_singleton,
            Finset.prod_insert (by decide), Finset.prod_singleton,
            show ({0, 1} : Finset (Fin 3)).card = 2 by decide] at hdiag23 hdiag34
          simp only [show slot5 (kList 2 3 0) 2 = 1 by decide, show slot5 (kList 2 3 1) 2 = 1 by decide,
            show slot5 (kList 2 3 0) 3 = 2 by decide, show slot5 (kList 2 3 1) 3 = 2 by decide,
            show slot5 (kList 3 4 0) 3 = 2 by decide, show slot5 (kList 3 4 1) 3 = 2 by decide,
            show slot5 (kList 3 4 0) 4 = 3 by decide, show slot5 (kList 3 4 1) 4 = 3 by decide, ha3eq] at hdiag23 hdiag34
          have h12ne : a 1 + a 2 ≠ 0 := fun h0 ↦ ha3 (by rw [ha3eq, h0, neg_zero])
          have hf1 : a 1 - a 2 = 0 := by
            have h1 : a 2 * (a 1 + a 2) * (a 1 - a 2) = 0 := by linear_combination hdiag23
            exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero ha2 h12ne)
          have hf2 : a 1 + 2 * a 2 = 0 := by
            have h2 : a 1 * (a 1 + a 2) * (a 1 + 2 * a 2) = 0 := by linear_combination hdiag34
            exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero ha1 h12ne)
          have h3a2 : (3 : K) * a 2 = 0 := by linear_combination hf2 - hf1
          exact (mul_ne_zero (by norm_num) ha2) h3a2
        · -- S = {0,2}: (2,3) gives `2a1 + a2 = 0`, (3,4) gives `a1 + 2a2 = 0`
          rw [Finset.prod_insert (by decide), Finset.prod_singleton,
            Finset.prod_insert (by decide), Finset.prod_singleton,
            show ({0, 2} : Finset (Fin 3)).card = 2 by decide] at hdiag23 hdiag34
          simp only [show slot5 (kList 2 3 0) 2 = 1 by decide, show slot5 (kList 2 3 2) 2 = 2 by decide,
            show slot5 (kList 2 3 0) 3 = 2 by decide, show slot5 (kList 2 3 2) 3 = 3 by decide,
            show slot5 (kList 3 4 0) 3 = 2 by decide, show slot5 (kList 3 4 2) 3 = 2 by decide,
            show slot5 (kList 3 4 0) 4 = 3 by decide, show slot5 (kList 3 4 2) 4 = 3 by decide, ha3eq] at hdiag23 hdiag34
          have h12ne : a 1 + a 2 ≠ 0 := fun h0 ↦ ha3 (by rw [ha3eq, h0, neg_zero])
          have hf1 : 2 * a 1 + a 2 = 0 := by
            have h1 : a 2 ^ 2 * (2 * a 1 + a 2) = 0 := by linear_combination hdiag23
            exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha2)
          have hf2 : a 1 + 2 * a 2 = 0 := by
            have h2 : a 1 * (a 1 + a 2) * (a 1 + 2 * a 2) = 0 := by linear_combination hdiag34
            exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero ha1 h12ne)
          have h3a1 : (3 : K) * a 1 = 0 := by linear_combination 2 * hf1 - hf2
          exact (mul_ne_zero (by norm_num) ha1) h3a1
        · -- S = {1,2}: same as {0,2}!
          rw [Finset.prod_insert (by decide), Finset.prod_singleton,
            Finset.prod_insert (by decide), Finset.prod_singleton,
            show ({1, 2} : Finset (Fin 3)).card = 2 by decide] at hdiag23 hdiag34
          simp only [show slot5 (kList 2 3 1) 2 = 1 by decide, show slot5 (kList 2 3 2) 2 = 2 by decide,
            show slot5 (kList 2 3 1) 3 = 2 by decide, show slot5 (kList 2 3 2) 3 = 3 by decide,
            show slot5 (kList 3 4 1) 3 = 2 by decide, show slot5 (kList 3 4 2) 3 = 2 by decide,
            show slot5 (kList 3 4 1) 4 = 3 by decide, show slot5 (kList 3 4 2) 4 = 3 by decide, ha3eq] at hdiag23 hdiag34
          have h12ne : a 1 + a 2 ≠ 0 := fun h0 ↦ ha3 (by rw [ha3eq, h0, neg_zero])
          have hf1 : 2 * a 1 + a 2 = 0 := by
            have h1 : a 2 ^ 2 * (2 * a 1 + a 2) = 0 := by linear_combination hdiag23
            exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha2)
          have hf2 : a 1 + 2 * a 2 = 0 := by
            have h2 : a 1 * (a 1 + a 2) * (a 1 + 2 * a 2) = 0 := by linear_combination hdiag34
            exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero ha1 h12ne)
          have h3a1 : (3 : K) * a 1 = 0 := by linear_combination 2 * hf1 - hf2
          exact (mul_ne_zero (by norm_num) ha1) h3a1
        · -- S = {0}: (3,4) gives `a1 * (a1 + a2) = 0`, impossible!
          rw [Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton] at hdiag34
          simp only [show slot5 (kList 3 4 0) 3 = 2 by decide, show slot5 (kList 3 4 0) 4 = 3 by decide, ha3eq] at hdiag34
          have h1 : a 1 * (a 1 + a 2) = 0 := by linear_combination hdiag34
          have h12ne : a 1 + a 2 ≠ 0 := fun h0 ↦ ha3 (by rw [ha3eq, h0, neg_zero])
          exact mul_ne_zero ha1 h12ne h1
        · -- S = {1}: same!
          rw [Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton] at hdiag34
          simp only [show slot5 (kList 3 4 1) 3 = 2 by decide, show slot5 (kList 3 4 1) 4 = 3 by decide, ha3eq] at hdiag34
          have h1 : a 1 * (a 1 + a 2) = 0 := by linear_combination hdiag34
          have h12ne : a 1 + a 2 ≠ 0 := fun h0 ↦ ha3 (by rw [ha3eq, h0, neg_zero])
          exact mul_ne_zero ha1 h12ne h1
        · -- S = {2}: same!
          rw [Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton] at hdiag34
          simp only [show slot5 (kList 3 4 2) 3 = 2 by decide, show slot5 (kList 3 4 2) 4 = 3 by decide, ha3eq] at hdiag34
          have h1 : a 1 * (a 1 + a 2) = 0 := by linear_combination hdiag34
          have h12ne : a 1 + a 2 ≠ 0 := fun h0 ↦ ha3 (by rw [ha3eq, h0, neg_zero])
          exact mul_ne_zero ha1 h12ne h1
      have hH1 : H 1 = 0 := by
        simp only [show slot5 1 4 = 3 by decide, show slot5 4 1 = 1 by decide, hH23.2, mul_zero] at h14
        have hRnz : (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 1 4 r) 4) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha3)
            (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
          rw [slot5_kList_4_eq 1 (by decide) r]; exact ha3
        exact eq_zero_of_C_mul_eq_zero hRnz h14.symm
      intro q; fin_cases q
      · exact hH0
      · exact hH1
      · exact hH23.1
      · exact hH23.2
  · -- `a 0 ≠ 0`!
    by_cases ha1 : a 1 = 0
    · -- `a 0 ≠ 0, a 1 = 0`, so `a 2 ≠ 0 ∨ a 3 ≠ 0` (by `hnot01`).
      have hH1 : H 1 = 0 := hH_zero_of_a 1 ha1
      by_cases ha2 : a 2 = 0
      · -- Non-adjacent 2-zero case `a = (a 0, 0, 0, -a 0)`!
        have ha3 : a 3 ≠ 0 := fun h ↦ hnot01 ⟨ha2, h⟩
        have hH2 : H 2 = 0 := hH_zero_of_a 2 ha2
        have hinj01 : ∀ r : Fin 3, a (slot5 (kList 0 1 r) 0) ≠ 0 ∨ a (slot5 (kList 0 1 r) 1) ≠ 0 := fun r ↦
          Or.inl (by rw [slot5_kList_0_eq 1 (by decide) r]; exact ha0)
        have hinj34 : ∀ r : Fin 3, a (slot5 (kList 3 4 r) 3) ≠ 0 ∨ a (slot5 (kList 3 4 r) 4) ≠ 0 := fun r ↦
          Or.inr (by rw [slot5_kList_4_eq 3 (by decide) r]; exact ha3)
        have h01 := hpair_eq 0 1 (by decide) hinj01
        have h34 := hpair_eq 3 4 (by decide) hinj34
        have hH0 : H 0 = 0 := by
          simp only [show slot5 0 1 = 0 by decide, show slot5 1 0 = 0 by decide] at h01
          have hLnz : a 0 * ∏ r ∈ S, a (slot5 (kList 0 1 r) 0) ≠ 0 :=
            mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
              rw [slot5_kList_0_eq 1 (by decide) r]; exact ha0)
          have hR0 : (-1 : K) ^ S.card * a 0 * ∏ r ∈ S, a (slot5 (kList 0 1 r) 1) = 0 := by
            obtain ⟨r₀, hr₀⟩ := hSne
            have h0r : a (slot5 (kList 0 1 r₀) 1) = 0 := by rw [slot5_kList_01_1 r₀]; exact ha1
            rw [Finset.prod_eq_zero hr₀ h0r, mul_zero]
          exact eq_zero_of_C_diag (by rw [hR0, sub_zero]; exact hLnz) h01
        have hH3 : H 3 = 0 := by
          simp only [show slot5 3 4 = 3 by decide, show slot5 4 3 = 3 by decide] at h34
          have hL0 : a 3 * ∏ r ∈ S, a (slot5 (kList 3 4 r) 3) = 0 := by
            obtain ⟨r₀, hr₀⟩ := hSne
            have h0r : a (slot5 (kList 3 4 r₀) 3) = 0 := by rw [slot5_kList_34_3 r₀]; exact ha2
            rw [Finset.prod_eq_zero hr₀ h0r, mul_zero]
          have hRnz : (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 3 4 r) 4) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha3)
              (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_4_eq 3 (by decide) r]; exact ha3)
          exact eq_zero_of_C_diag (by rw [hL0, zero_sub]; exact neg_ne_zero.mpr hRnz) h34
        intro q; fin_cases q
        · exact hH0
        · exact hH1
        · exact hH2
        · exact hH3
      · by_cases ha3 : a 3 = 0
        · -- Non-adjacent 2-zero case `a = (a 0, 0, -a 0, 0)`!
          have hH3 : H 3 = 0 := hH_zero_of_a 3 ha3
          have hinj01 : ∀ r : Fin 3, a (slot5 (kList 0 1 r) 0) ≠ 0 ∨ a (slot5 (kList 0 1 r) 1) ≠ 0 := fun r ↦
            Or.inl (by rw [slot5_kList_0_eq 1 (by decide) r]; exact ha0)
          have hinj03 : ∀ r : Fin 3, a (slot5 (kList 0 3 r) 0) ≠ 0 ∨ a (slot5 (kList 0 3 r) 3) ≠ 0 := fun r ↦
            Or.inl (by rw [slot5_kList_0_eq 3 (by decide) r]; exact ha0)
          have h01 := hpair_eq 0 1 (by decide) hinj01
          have h03 := hpair_eq 0 3 (by decide) hinj03
          have hH0 : H 0 = 0 := by
            simp only [show slot5 0 1 = 0 by decide, show slot5 1 0 = 0 by decide] at h01
            have hLnz : a 0 * ∏ r ∈ S, a (slot5 (kList 0 1 r) 0) ≠ 0 :=
              mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_0_eq 1 (by decide) r]; exact ha0)
            have hR0 : (-1 : K) ^ S.card * a 0 * ∏ r ∈ S, a (slot5 (kList 0 1 r) 1) = 0 := by
              obtain ⟨r₀, hr₀⟩ := hSne
              have h0r : a (slot5 (kList 0 1 r₀) 1) = 0 := by rw [slot5_kList_01_1 r₀]; exact ha1
              rw [Finset.prod_eq_zero hr₀ h0r, mul_zero]
            exact eq_zero_of_C_diag (by rw [hR0, sub_zero]; exact hLnz) h01
          have hH2 : H 2 = 0 := by
            simp only [show slot5 0 3 = 2 by decide, show slot5 3 0 = 0 by decide, hH0, mul_zero] at h03
            have hLnz : a 0 * ∏ r ∈ S, a (slot5 (kList 0 3 r) 0) ≠ 0 :=
              mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_0_eq 3 (by decide) r]; exact ha0)
            exact eq_zero_of_C_mul_eq_zero hLnz h03
          intro q; fin_cases q
          · exact hH0
          · exact hH1
          · exact hH2
          · exact hH3
        · -- 1-zero case `a 1 = 0`, `a 0, a 2, a 3 ≠ 0`! (1-LINE KILL: `(0,1)` kills `H 0`, then `(0,3),(0,4)` kill `H 2, H 3`!)
          have h1z : ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ → a q₁ ≠ 0 ∨ a q₂ ≠ 0 := fun q₁ q₂ hne' ↦ by
            fin_cases q₁ <;> fin_cases q₂ <;> first | exact absurd rfl hne' | exact Or.inl ha0 | exact Or.inl ha2 | exact Or.inl ha3 | exact Or.inr ha0 | exact Or.inr ha2 | exact Or.inr ha3
          have h01 := hpair_eq 0 1 (by decide) (hinj_of_at_most_one_zero h1z 0 1 (by decide))
          have h03 := hpair_eq 0 3 (by decide) (hinj_of_at_most_one_zero h1z 0 3 (by decide))
          have h04 := hpair_eq 0 4 (by decide) (hinj_of_at_most_one_zero h1z 0 4 (by decide))
          have hH0 : H 0 = 0 := by
            simp only [show slot5 0 1 = 0 by decide, show slot5 1 0 = 0 by decide] at h01
            have hLnz : a 0 * ∏ r ∈ S, a (slot5 (kList 0 1 r) 0) ≠ 0 :=
              mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_0_eq 1 (by decide) r]; exact ha0)
            have hR0 : (-1 : K) ^ S.card * a 0 * ∏ r ∈ S, a (slot5 (kList 0 1 r) 1) = 0 := by
              obtain ⟨r₀, hr₀⟩ := hSne
              have h0r : a (slot5 (kList 0 1 r₀) 1) = 0 := by rw [slot5_kList_01_1 r₀]; exact ha1
              rw [Finset.prod_eq_zero hr₀ h0r, mul_zero]
            exact eq_zero_of_C_diag (by rw [hR0, sub_zero]; exact hLnz) h01
          have hH2 : H 2 = 0 := by
            simp only [show slot5 0 3 = 2 by decide, show slot5 3 0 = 0 by decide, hH0, mul_zero] at h03
            have hLnz : a 0 * ∏ r ∈ S, a (slot5 (kList 0 3 r) 0) ≠ 0 :=
              mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_0_eq 3 (by decide) r]; exact ha0)
            exact eq_zero_of_C_mul_eq_zero hLnz h03
          have hH3 : H 3 = 0 := by
            simp only [show slot5 0 4 = 3 by decide, show slot5 4 0 = 0 by decide, hH0, mul_zero] at h04
            have hLnz : a 0 * ∏ r ∈ S, a (slot5 (kList 0 4 r) 0) ≠ 0 :=
              mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_0_eq 4 (by decide) r]; exact ha0)
            exact eq_zero_of_C_mul_eq_zero hLnz h04
          intro q; fin_cases q
          · exact hH0
          · exact hH1
          · exact hH2
          · exact hH3
    · -- `a 0 ≠ 0, a 1 ≠ 0`!
      by_cases ha2 : a 2 = 0
      · -- 1-zero case `a 2 = 0`, `a 0, a 1, a 3 ≠ 0`! (1-LINE KILL: `(3,4)` kills `H 3`, then `(0,4),(1,4)` kill `H 0, H 1`!)
        have ha3 : a 3 ≠ 0 := fun h ↦ hnot01 ⟨ha2, h⟩
        have hH2 : H 2 = 0 := hH_zero_of_a 2 ha2
        have h1z : ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ → a q₁ ≠ 0 ∨ a q₂ ≠ 0 := fun q₁ q₂ hne' ↦ by
          fin_cases q₁ <;> fin_cases q₂ <;> first | exact absurd rfl hne' | exact Or.inl ha0 | exact Or.inl ha1 | exact Or.inl ha3 | exact Or.inr ha0 | exact Or.inr ha1 | exact Or.inr ha3
        have h34 := hpair_eq 3 4 (by decide) (hinj_of_at_most_one_zero h1z 3 4 (by decide))
        have h04 := hpair_eq 0 4 (by decide) (hinj_of_at_most_one_zero h1z 0 4 (by decide))
        have h14 := hpair_eq 1 4 (by decide) (hinj_of_at_most_one_zero h1z 1 4 (by decide))
        have hH3 : H 3 = 0 := by
          simp only [show slot5 3 4 = 3 by decide, show slot5 4 3 = 3 by decide] at h34
          have hL0 : a 3 * ∏ r ∈ S, a (slot5 (kList 3 4 r) 3) = 0 := by
            obtain ⟨r₀, hr₀⟩ := hSne
            have h0r : a (slot5 (kList 3 4 r₀) 3) = 0 := by rw [slot5_kList_34_3 r₀]; exact ha2
            rw [Finset.prod_eq_zero hr₀ h0r, mul_zero]
          have hRnz : (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 3 4 r) 4) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha3)
              (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_4_eq 3 (by decide) r]; exact ha3)
          exact eq_zero_of_C_diag (by rw [hL0, zero_sub]; exact neg_ne_zero.mpr hRnz) h34
        have hH0 : H 0 = 0 := by
          simp only [show slot5 0 4 = 3 by decide, show slot5 4 0 = 0 by decide, hH3, mul_zero] at h04
          have hRnz : (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 0 4 r) 4) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha3)
              (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_4_eq 0 (by decide) r]; exact ha3)
          exact eq_zero_of_C_mul_eq_zero hRnz h04.symm
        have hH1 : H 1 = 0 := by
          simp only [show slot5 1 4 = 3 by decide, show slot5 4 1 = 1 by decide, hH3, mul_zero] at h14
          have hRnz : (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 1 4 r) 4) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha3)
              (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_4_eq 1 (by decide) r]; exact ha3)
          exact eq_zero_of_C_mul_eq_zero hRnz h14.symm
        intro q; fin_cases q
        · exact hH0
        · exact hH1
        · exact hH2
        · exact hH3
      · by_cases ha3 : a 3 = 0
        · -- 1-zero case `a 3 = 0`, `a 0, a 1, a 2 ≠ 0`! (Mirror of `a 0 = 0`!)
          have hH3 : H 3 = 0 := hH_zero_of_a 3 ha3
          have h1z : ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ → a q₁ ≠ 0 ∨ a q₂ ≠ 0 := fun q₁ q₂ hne' ↦ by
            fin_cases q₁ <;> fin_cases q₂ <;> first | exact absurd rfl hne' | exact Or.inl ha0 | exact Or.inl ha1 | exact Or.inl ha2 | exact Or.inr ha0 | exact Or.inr ha1 | exact Or.inr ha2
          have ha2eq : a 2 = -(a 0 + a 1) := by linear_combination hsum4 - ha3
          have h01 := hpair_eq 0 1 (by decide) (hinj_of_at_most_one_zero h1z 0 1 (by decide))
          have h02 := hpair_eq 0 2 (by decide) (hinj_of_at_most_one_zero h1z 0 2 (by decide))
          have h03 := hpair_eq 0 3 (by decide) (hinj_of_at_most_one_zero h1z 0 3 (by decide))
          have h12 := hpair_eq 1 2 (by decide) (hinj_of_at_most_one_zero h1z 1 2 (by decide))
          have h02_iff : H 0 = 0 ↔ H 1 = 0 := by
            simp only [show slot5 0 2 = 1 by decide, show slot5 2 0 = 0 by decide] at h02
            have hLnz : a 0 * ∏ r ∈ S, a (slot5 (kList 0 2 r) 0) ≠ 0 :=
              mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_0_eq 2 (by decide) r]; exact ha0)
            have hRnz : (-1 : K) ^ S.card * a 1 * ∏ r ∈ S, a (slot5 (kList 0 2 r) 2) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha1)
                (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                  rcases slot5_kList_02_2 r with h | h <;> rw [h] <;> assumption)
            exact ⟨fun h00 ↦ eq_zero_left_of_C_mul hLnz h00 h02,
                   fun h10 ↦ eq_zero_right_of_C_mul hRnz h10 h02⟩
          have hH01 : H 0 = 0 ∧ H 1 = 0 := by
            by_contra hnot
            have h0ne : H 0 ≠ 0 := fun h00 ↦ hnot ⟨h00, h02_iff.mp h00⟩
            have h1ne : H 1 ≠ 0 := fun h10 ↦ h0ne (h02_iff.mpr h10)
            have hdiag01 : a 0 * ∏ r ∈ S, a (slot5 (kList 0 1 r) 0) -
                (-1 : K) ^ S.card * a 0 * ∏ r ∈ S, a (slot5 (kList 0 1 r) 1) = 0 := by
              by_contra hne'
              exact h0ne (eq_zero_of_C_diag hne' (by simpa [show slot5 0 1 = 0 by decide, show slot5 1 0 = 0 by decide] using h01))
            have hdiag12 : a 1 * ∏ r ∈ S, a (slot5 (kList 1 2 r) 1) -
                (-1 : K) ^ S.card * a 1 * ∏ r ∈ S, a (slot5 (kList 1 2 r) 2) = 0 := by
              by_contra hne'
              exact h1ne (eq_zero_of_C_diag hne' (by simpa [show slot5 1 2 = 1 by decide, show slot5 2 1 = 1 by decide] using h12))
            have h01ne : a 0 + a 1 ≠ 0 := fun h0 ↦ ha2 (by rw [ha2eq, h0, neg_zero])
            rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
                Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
                show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide] at hdiag01 hdiag12
              simp only [show slot5 (kList 0 1 0) 0 = 0 by decide, show slot5 (kList 0 1 1) 0 = 0 by decide,
                show slot5 (kList 0 1 2) 0 = 0 by decide, show slot5 (kList 0 1 0) 1 = 1 by decide,
                show slot5 (kList 0 1 1) 1 = 1 by decide, show slot5 (kList 0 1 2) 1 = 1 by decide,
                show slot5 (kList 1 2 0) 1 = 0 by decide, show slot5 (kList 1 2 1) 1 = 1 by decide,
                show slot5 (kList 1 2 2) 1 = 1 by decide, show slot5 (kList 1 2 0) 2 = 1 by decide,
                show slot5 (kList 1 2 1) 2 = 2 by decide, show slot5 (kList 1 2 2) 2 = 2 by decide, ha2eq] at hdiag01 hdiag12
              have hf1 : a 0 ^ 2 - a 0 * a 1 + a 1 ^ 2 = 0 := by
                have h1 : a 0 * (a 0 + a 1) * (a 0 ^ 2 - a 0 * a 1 + a 1 ^ 2) = 0 := by linear_combination hdiag01
                exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero ha0 h01ne)
              have hf2 : a 0 ^ 2 + 3 * a 0 * a 1 + a 1 ^ 2 = 0 := by
                have h2 : a 1 ^ 2 * (a 0 ^ 2 + 3 * a 0 * a 1 + a 1 ^ 2) = 0 := by linear_combination hdiag12
                exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 ha1)
              have h4 : (4 : K) * a 0 * a 1 = 0 := by linear_combination hf2 - hf1
              exact mul_ne_zero (mul_ne_zero (by norm_num) ha0) ha1 h4
            · rw [Finset.prod_insert (by decide), Finset.prod_singleton,
                Finset.prod_insert (by decide), Finset.prod_singleton,
                show ({0, 1} : Finset (Fin 3)).card = 2 by decide] at hdiag01 hdiag12
              simp only [show slot5 (kList 0 1 0) 0 = 0 by decide, show slot5 (kList 0 1 1) 0 = 0 by decide,
                show slot5 (kList 0 1 0) 1 = 1 by decide, show slot5 (kList 0 1 1) 1 = 1 by decide,
                show slot5 (kList 1 2 0) 1 = 0 by decide, show slot5 (kList 1 2 1) 1 = 1 by decide,
                show slot5 (kList 1 2 0) 2 = 1 by decide, show slot5 (kList 1 2 1) 2 = 2 by decide, ha2eq] at hdiag01 hdiag12
              have hf1 : a 0 - a 1 = 0 := by
                have h1 : a 0 * (a 0 + a 1) * (a 0 - a 1) = 0 := by linear_combination hdiag01
                exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero ha0 h01ne)
              have hf2 : 2 * a 0 + a 1 = 0 := by
                have h2 : a 1 ^ 2 * (2 * a 0 + a 1) = 0 := by linear_combination hdiag12
                exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 ha1)
              have h3 : (3 : K) * a 0 = 0 := by linear_combination hf1 + hf2
              exact mul_ne_zero (by norm_num) ha0 h3
            · rw [Finset.prod_insert (by decide), Finset.prod_singleton,
                Finset.prod_insert (by decide), Finset.prod_singleton,
                show ({0, 2} : Finset (Fin 3)).card = 2 by decide] at hdiag01 hdiag12
              simp only [show slot5 (kList 0 1 0) 0 = 0 by decide, show slot5 (kList 0 1 2) 0 = 0 by decide,
                show slot5 (kList 0 1 0) 1 = 1 by decide, show slot5 (kList 0 1 2) 1 = 1 by decide,
                show slot5 (kList 1 2 0) 1 = 0 by decide, show slot5 (kList 1 2 2) 1 = 1 by decide,
                show slot5 (kList 1 2 0) 2 = 1 by decide, show slot5 (kList 1 2 2) 2 = 2 by decide, ha2eq] at hdiag01 hdiag12
              have hf1 : a 0 - a 1 = 0 := by
                have h1 : a 0 * (a 0 + a 1) * (a 0 - a 1) = 0 := by linear_combination hdiag01
                exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero ha0 h01ne)
              have hf2 : 2 * a 0 + a 1 = 0 := by
                have h2 : a 1 ^ 2 * (2 * a 0 + a 1) = 0 := by linear_combination hdiag12
                exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 ha1)
              have h3 : (3 : K) * a 0 = 0 := by linear_combination hf1 + hf2
              exact mul_ne_zero (by norm_num) ha0 h3
            · rw [Finset.prod_insert (by decide), Finset.prod_singleton,
                Finset.prod_insert (by decide), Finset.prod_singleton,
                show ({1, 2} : Finset (Fin 3)).card = 2 by decide] at hdiag01 hdiag12
              simp only [show slot5 (kList 0 1 1) 0 = 0 by decide, show slot5 (kList 0 1 2) 0 = 0 by decide,
                show slot5 (kList 0 1 1) 1 = 1 by decide, show slot5 (kList 0 1 2) 1 = 1 by decide,
                show slot5 (kList 1 2 1) 1 = 1 by decide, show slot5 (kList 1 2 2) 1 = 1 by decide,
                show slot5 (kList 1 2 1) 2 = 2 by decide, show slot5 (kList 1 2 2) 2 = 2 by decide, ha2eq] at hdiag01 hdiag12
              have hf1 : a 0 - a 1 = 0 := by
                have h1 : a 0 * (a 0 + a 1) * (a 0 - a 1) = 0 := by linear_combination hdiag01
                exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero ha0 h01ne)
              have hf2 : a 0 + 2 * a 1 = 0 := by
                have h2 : a 0 * a 1 * (a 0 + 2 * a 1) = 0 := by linear_combination -hdiag12
                exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero ha0 ha1)
              have h3 : (3 : K) * a 1 = 0 := by linear_combination hf2 - hf1
              exact mul_ne_zero (by norm_num) ha1 h3
            · rw [Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton] at hdiag01
              simp only [show slot5 (kList 0 1 0) 0 = 0 by decide, show slot5 (kList 0 1 0) 1 = 1 by decide] at hdiag01
              have h1 : a 0 * (a 0 + a 1) = 0 := by linear_combination hdiag01
              exact mul_ne_zero ha0 h01ne h1
            · rw [Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton] at hdiag01
              simp only [show slot5 (kList 0 1 1) 0 = 0 by decide, show slot5 (kList 0 1 1) 1 = 1 by decide] at hdiag01
              have h1 : a 0 * (a 0 + a 1) = 0 := by linear_combination hdiag01
              exact mul_ne_zero ha0 h01ne h1
            · rw [Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton] at hdiag01
              simp only [show slot5 (kList 0 1 2) 0 = 0 by decide, show slot5 (kList 0 1 2) 1 = 1 by decide] at hdiag01
              have h1 : a 0 * (a 0 + a 1) = 0 := by linear_combination hdiag01
              exact mul_ne_zero ha0 h01ne h1
          have hH2 : H 2 = 0 := by
            simp only [show slot5 0 3 = 2 by decide, show slot5 3 0 = 0 by decide, hH01.1, mul_zero] at h03
            have hLnz : a 0 * ∏ r ∈ S, a (slot5 (kList 0 3 r) 0) ≠ 0 :=
              mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
                rw [slot5_kList_0_eq 3 (by decide) r]; exact ha0)
            exact eq_zero_of_C_mul_eq_zero hLnz h03
          intro q; fin_cases q
          · exact hH01.1
          · exact hH01.2
          · exact hH2
          · exact hH3
        · -- ALL FOUR `a 0, a 1, a 2, a 3 ≠ 0`!
          have hanz : ∀ q : Fin 4, a q ≠ 0 := fun q ↦ by
            fin_cases q
            · exact ha0
            · exact ha1
            · exact ha2
            · exact ha3
          have hall_inj (i j : Fin 5) (hij : i ≠ j) :
              ∀ r : Fin 3, a (slot5 (kList i j r) i) ≠ 0 ∨ a (slot5 (kList i j r) j) ≠ 0 :=
            fun r ↦ Or.inl (hanz _)
          have h01 := hpair_eq 0 1 (by decide) (hall_inj 0 1 (by decide))
          have h12 := hpair_eq 1 2 (by decide) (hall_inj 1 2 (by decide))
          have h23 := hpair_eq 2 3 (by decide) (hall_inj 2 3 (by decide))
          have h34 := hpair_eq 3 4 (by decide) (hall_inj 3 4 (by decide))
          have h02 := hpair_eq 0 2 (by decide) (hall_inj 0 2 (by decide))
          have h03 := hpair_eq 0 3 (by decide) (hall_inj 0 3 (by decide))
          have h04 := hpair_eq 0 4 (by decide) (hall_inj 0 4 (by decide))
          have hconn (q : Fin 4) : H q = 0 ↔ H 0 = 0 := by
            fin_cases q
            · exact Iff.rfl
            · simp only [show slot5 0 2 = 1 by decide, show slot5 2 0 = 0 by decide] at h02
              have hL : a 0 * ∏ r ∈ S, a (slot5 (kList 0 2 r) 0) ≠ 0 :=
                mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hanz _)
              have hR : (-1 : K) ^ S.card * a 1 * ∏ r ∈ S, a (slot5 (kList 0 2 r) 2) ≠ 0 :=
                mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha1)
                  (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hanz _)
              exact ⟨fun h1 ↦ eq_zero_right_of_C_mul hR h1 h02, fun h0 ↦ eq_zero_left_of_C_mul hL h0 h02⟩
            · simp only [show slot5 0 3 = 2 by decide, show slot5 3 0 = 0 by decide] at h03
              have hL : a 0 * ∏ r ∈ S, a (slot5 (kList 0 3 r) 0) ≠ 0 :=
                mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hanz _)
              have hR : (-1 : K) ^ S.card * a 2 * ∏ r ∈ S, a (slot5 (kList 0 3 r) 3) ≠ 0 :=
                mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha2)
                  (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hanz _)
              exact ⟨fun h2 ↦ eq_zero_right_of_C_mul hR h2 h03, fun h0 ↦ eq_zero_left_of_C_mul hL h0 h03⟩
            · simp only [show slot5 0 4 = 3 by decide, show slot5 4 0 = 0 by decide] at h04
              have hL : a 0 * ∏ r ∈ S, a (slot5 (kList 0 4 r) 0) ≠ 0 :=
                mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hanz _)
              have hR : (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 0 4 r) 4) ≠ 0 :=
                mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha3)
                  (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hanz _)
              exact ⟨fun h3 ↦ eq_zero_right_of_C_mul hR h3 h04, fun h0 ↦ eq_zero_left_of_C_mul hL h0 h04⟩
          suffices hH0 : H 0 = 0 by intro q; exact (hconn q).mpr hH0
          by_contra h0ne
          have h1ne : H 1 ≠ 0 := fun h ↦ h0ne ((hconn 1).mp h)
          have h2ne : H 2 ≠ 0 := fun h ↦ h0ne ((hconn 2).mp h)
          have h3ne : H 3 ≠ 0 := fun h ↦ h0ne ((hconn 3).mp h)
          have hd01 : a 0 * ∏ r ∈ S, a (slot5 (kList 0 1 r) 0) -
              (-1 : K) ^ S.card * a 0 * ∏ r ∈ S, a (slot5 (kList 0 1 r) 1) = 0 := by
            by_contra h; exact h0ne (eq_zero_of_C_diag h (by simpa [show slot5 0 1 = 0 by decide, show slot5 1 0 = 0 by decide] using h01))
          have hd12 : a 1 * ∏ r ∈ S, a (slot5 (kList 1 2 r) 1) -
              (-1 : K) ^ S.card * a 1 * ∏ r ∈ S, a (slot5 (kList 1 2 r) 2) = 0 := by
            by_contra h; exact h1ne (eq_zero_of_C_diag h (by simpa [show slot5 1 2 = 1 by decide, show slot5 2 1 = 1 by decide] using h12))
          have hd23 : a 2 * ∏ r ∈ S, a (slot5 (kList 2 3 r) 2) -
              (-1 : K) ^ S.card * a 2 * ∏ r ∈ S, a (slot5 (kList 2 3 r) 3) = 0 := by
            by_contra h; exact h2ne (eq_zero_of_C_diag h (by simpa [show slot5 2 3 = 2 by decide, show slot5 3 2 = 2 by decide] using h23))
          have hd34 : a 3 * ∏ r ∈ S, a (slot5 (kList 3 4 r) 3) -
              (-1 : K) ^ S.card * a 3 * ∏ r ∈ S, a (slot5 (kList 3 4 r) 4) = 0 := by
            by_contra h; exact h3ne (eq_zero_of_C_diag h (by simpa [show slot5 3 4 = 3 by decide, show slot5 4 3 = 3 by decide] using h34))
          rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- `S = {0, 1, 2}`: 5-line proof forces `(1, -1, 1, -1)` (excluded!) or `(1, -1, -1, 1)` (killed by `Dpq2` on `(0,1)`!)
            rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
              Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
              show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide] at hd01 hd12 hd23 hd34
            simp only [show slot5 (kList 0 1 0) 0 = 0 by decide, show slot5 (kList 0 1 1) 0 = 0 by decide,
              show slot5 (kList 0 1 2) 0 = 0 by decide, show slot5 (kList 0 1 0) 1 = 1 by decide,
              show slot5 (kList 0 1 1) 1 = 1 by decide, show slot5 (kList 0 1 2) 1 = 1 by decide,
              show slot5 (kList 1 2 0) 1 = 0 by decide, show slot5 (kList 1 2 1) 1 = 1 by decide,
              show slot5 (kList 1 2 2) 1 = 1 by decide, show slot5 (kList 1 2 0) 2 = 1 by decide,
              show slot5 (kList 1 2 1) 2 = 2 by decide, show slot5 (kList 1 2 2) 2 = 2 by decide,
              show slot5 (kList 2 3 0) 2 = 1 by decide, show slot5 (kList 2 3 1) 2 = 1 by decide,
              show slot5 (kList 2 3 2) 2 = 2 by decide, show slot5 (kList 2 3 0) 3 = 2 by decide,
              show slot5 (kList 2 3 1) 3 = 2 by decide, show slot5 (kList 2 3 2) 3 = 3 by decide,
              show slot5 (kList 3 4 0) 3 = 2 by decide, show slot5 (kList 3 4 1) 3 = 2 by decide,
              show slot5 (kList 3 4 2) 3 = 2 by decide, show slot5 (kList 3 4 0) 4 = 3 by decide,
              show slot5 (kList 3 4 1) 4 = 3 by decide, show slot5 (kList 3 4 2) 4 = 3 by decide] at hd01 hd12 hd23 hd34
            have h01' : (a 0 + a 1) * (a 0 ^ 2 - a 0 * a 1 + a 1 ^ 2) = 0 := by
              have h1 : a 0 * ((a 0 + a 1) * (a 0 ^ 2 - a 0 * a 1 + a 1 ^ 2)) = 0 := by linear_combination hd01
              exact (mul_eq_zero.mp h1).resolve_left ha0
            have h12' : a 0 * a 1 + a 2 ^ 2 = 0 := by
              have h1 : a 1 ^ 2 * (a 0 * a 1 + a 2 ^ 2) = 0 := by linear_combination hd12
              exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha1)
            have h23' : a 1 ^ 2 + a 2 * a 3 = 0 := by
              have h1 : a 2 ^ 2 * (a 1 ^ 2 + a 2 * a 3) = 0 := by linear_combination hd23
              exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha2)
            have h34' : (a 2 + a 3) * (a 2 ^ 2 - a 2 * a 3 + a 3 ^ 2) = 0 := by
              have h1 : a 3 * ((a 2 + a 3) * (a 2 ^ 2 - a 2 * a 3 + a 3 ^ 2)) = 0 := by linear_combination hd34
              exact (mul_eq_zero.mp h1).resolve_left ha3
            have ha01_eq : a 0 + a 1 = 0 := by
              by_contra hne01
              have hq1 : a 0 ^ 2 - a 0 * a 1 + a 1 ^ 2 = 0 := (mul_eq_zero.mp h01').resolve_left hne01
              have hne23 : a 2 + a 3 ≠ 0 := fun h ↦ hne01 (by linear_combination hsum4 - h)
              have hq2 : a 2 ^ 2 - a 2 * a 3 + a 3 ^ 2 = 0 := (mul_eq_zero.mp h34').resolve_left hne23
              have h3mul : (3 : K) * (a 2 * a 3 - a 0 * a 1) = 0 := by
                linear_combination ((a 2 + a 3) - (a 0 + a 1)) * hsum4 - hq2 + hq1
              have hprod : a 2 * a 3 = a 0 * a 1 := by
                have := (mul_eq_zero.mp h3mul).resolve_left (by norm_num)
                linear_combination this
              have h10 : a 1 * (a 0 + a 1) = 0 := by linear_combination h23' - hprod
              exact mul_ne_zero ha1 hne01 h10
            have ha1eq : a 1 = -a 0 := by linear_combination ha01_eq
            have ha2sq : (a 2 - a 0) * (a 2 + a 0) = 0 := by linear_combination h12' - a 0 * ha1eq
            rcases mul_eq_zero.mp ha2sq with h2p | h2m
            · have ha2eq : a 2 = a 0 := by linear_combination h2p
              have ha3eq : a 3 = -a 0 := by linear_combination hsum4 - ha1eq - ha2eq
              exact hnotAlt ⟨ha1eq, ha2eq, ha3eq⟩
            · -- `a = a 0 * (1, -1, -1, 1)`! Kill `H 0` in 3 lines by `Dpq2` on `(0, 1)`!
              have ha2eq : a 2 = -a 0 := by linear_combination h2m
              have ha3eq : a 3 = a 0 := by linear_combination hsum4 - ha1eq - ha2eq
              have h4 : (-4 : K) * a 0 ^ 4 ≠ 0 :=
                mul_ne_zero (neg_ne_zero.mpr (by norm_num)) (pow_ne_zero 4 ha0)
              have hd01_kill := (kill_pair_by_Dpq2 hMA hinv hanz ⟨(0,1), by decide⟩ 0 1 2 (by
                have s01 : slot5 ((0:Fin 5).succAbove 0) ((0:Fin 5).succAbove 1) = 1 := by decide
                have s02 : slot5 ((0:Fin 5).succAbove 1) ((0:Fin 5).succAbove 0) = 1 := by decide
                have s11 : slot5 ((1:Fin 5).succAbove 0) ((1:Fin 5).succAbove 1) = 1 := by decide
                have s12 : slot5 ((1:Fin 5).succAbove 1) ((1:Fin 5).succAbove 0) = 0 := by decide
                have s21 : slot5 ((2:Fin 5).succAbove 0) ((2:Fin 5).succAbove 1) = 0 := by decide
                have s22 : slot5 ((2:Fin 5).succAbove 1) ((2:Fin 5).succAbove 0) = 0 := by decide
                dsimp only; rw [s01, s02, s11, s12, s21, s22, ha1eq]; convert h4 using 1; ring)).1
              have hiter0 : iterShiftV 0 ({0, 1, 2} : Finset (Fin 3)) (pderiv (Sum.inr 0) F) = 0 := by
                have hf1 : iterShiftV 0 ({0, 1, 2} : Finset (Fin 3)) (pderiv (Sum.inr 0) F) =
                    pderiv (Sum.inl (incPair4 0 2)) (pderiv (Sum.inl (incPair4 0 1))
                      (pderiv (Sum.inl (incPair4 0 0)) (pderiv (Sum.inr 0) F))) := by
                  simp [iterShiftV]
                have hinc0 : incPair4 0 0 = ⟨(0, 1), by decide⟩ := by decide
                rw [hf1, hinc0, hd01_kill, map_zero, map_zero]
              apply h0ne
              simp only [H, hiter0, unembed6, eval₂_zero]
          · -- `S = {0, 1}`
            rw [Finset.prod_insert (by decide), Finset.prod_singleton,
              Finset.prod_insert (by decide), Finset.prod_singleton,
              show ({0, 1} : Finset (Fin 3)).card = 2 by decide] at hd01 hd12 hd34
            simp only [show slot5 (kList 0 1 0) 0 = 0 by decide, show slot5 (kList 0 1 1) 0 = 0 by decide,
              show slot5 (kList 0 1 0) 1 = 1 by decide, show slot5 (kList 0 1 1) 1 = 1 by decide,
              show slot5 (kList 1 2 0) 1 = 0 by decide, show slot5 (kList 1 2 1) 1 = 1 by decide,
              show slot5 (kList 1 2 0) 2 = 1 by decide, show slot5 (kList 1 2 1) 2 = 2 by decide,
              show slot5 (kList 3 4 0) 3 = 2 by decide, show slot5 (kList 3 4 1) 3 = 2 by decide,
              show slot5 (kList 3 4 0) 4 = 3 by decide, show slot5 (kList 3 4 1) 4 = 3 by decide] at hd01 hd12 hd34
            have ha2eq : a 2 = a 0 := by
              have h1 : a 1 ^ 2 * (a 0 - a 2) = 0 := by linear_combination hd12
              have := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha1)
              linear_combination -this
            have h01' : (a 0 - a 1) * (a 0 + a 1) = 0 := by
              have h1 : a 0 * ((a 0 - a 1) * (a 0 + a 1)) = 0 := by linear_combination hd01
              exact (mul_eq_zero.mp h1).resolve_left ha0
            rcases mul_eq_zero.mp h01' with hm | hp
            · have ha1eq : a 1 = a 0 := by linear_combination -hm
              have ha3eq : a 3 = -3 * a 0 := by linear_combination hsum4 - ha1eq - ha2eq
              have h24' : (24 : K) * a 0 ^ 3 = 0 := by
                rw [ha2eq, ha3eq] at hd34; linear_combination hd34
              exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha0) h24'
            · have ha1eq : a 1 = -a 0 := by linear_combination hp
              have ha3eq : a 3 = -a 0 := by linear_combination hsum4 - ha1eq - ha2eq
              exact hnotAlt ⟨ha1eq, ha2eq, ha3eq⟩
          · -- `S = {0, 2}`
            rw [Finset.prod_insert (by decide), Finset.prod_singleton,
              Finset.prod_insert (by decide), Finset.prod_singleton,
              show ({0, 2} : Finset (Fin 3)).card = 2 by decide] at hd12 hd23
            simp only [show slot5 (kList 1 2 0) 1 = 0 by decide, show slot5 (kList 1 2 2) 1 = 1 by decide,
              show slot5 (kList 1 2 0) 2 = 1 by decide, show slot5 (kList 1 2 2) 2 = 2 by decide,
              show slot5 (kList 2 3 0) 2 = 1 by decide, show slot5 (kList 2 3 2) 2 = 2 by decide,
              show slot5 (kList 2 3 0) 3 = 2 by decide, show slot5 (kList 2 3 2) 3 = 3 by decide] at hd12 hd23
            have ha2eq : a 2 = a 0 := by
              have h1 : a 1 ^ 2 * (a 0 - a 2) = 0 := by linear_combination hd12
              have := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha1)
              linear_combination -this
            have ha3eq : a 3 = a 1 := by
              have h1 : a 2 ^ 2 * (a 1 - a 3) = 0 := by linear_combination hd23
              have := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha2)
              linear_combination -this
            have h2sum : (2 : K) * (a 0 + a 1) = 0 := by linear_combination hsum4 - ha2eq - ha3eq
            have ha1eq : a 1 = -a 0 := by
              have := (mul_eq_zero.mp h2sum).resolve_left two_ne_zero
              linear_combination this
            exact hnotAlt ⟨ha1eq, ha2eq, by rw [ha3eq, ha1eq]⟩
          · -- `S = {1, 2}`
            rw [Finset.prod_insert (by decide), Finset.prod_singleton,
              Finset.prod_insert (by decide), Finset.prod_singleton,
              show ({1, 2} : Finset (Fin 3)).card = 2 by decide] at hd01 hd23 hd34
            simp only [show slot5 (kList 0 1 1) 0 = 0 by decide, show slot5 (kList 0 1 2) 0 = 0 by decide,
              show slot5 (kList 0 1 1) 1 = 1 by decide, show slot5 (kList 0 1 2) 1 = 1 by decide,
              show slot5 (kList 2 3 1) 2 = 1 by decide, show slot5 (kList 2 3 2) 2 = 2 by decide,
              show slot5 (kList 2 3 1) 3 = 2 by decide, show slot5 (kList 2 3 2) 3 = 3 by decide,
              show slot5 (kList 3 4 1) 3 = 2 by decide, show slot5 (kList 3 4 2) 3 = 2 by decide,
              show slot5 (kList 3 4 1) 4 = 3 by decide, show slot5 (kList 3 4 2) 4 = 3 by decide] at hd01 hd23 hd34
            have ha3eq : a 3 = a 1 := by
              have h1 : a 2 ^ 2 * (a 1 - a 3) = 0 := by linear_combination hd23
              have := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha2)
              linear_combination -this
            have h34' : (a 2 - a 3) * (a 2 + a 3) = 0 := by
              have h1 : a 3 * ((a 2 - a 3) * (a 2 + a 3)) = 0 := by linear_combination hd34
              exact (mul_eq_zero.mp h1).resolve_left ha3
            rcases mul_eq_zero.mp h34' with hm | hp
            · have ha2eq : a 2 = a 1 := by linear_combination hm + ha3eq
              have ha0eq : a 0 = -3 * a 1 := by linear_combination hsum4 - ha2eq - ha3eq
              have h24 : (-24 : K) * a 1 ^ 3 = 0 := by
                rw [ha0eq] at hd01; linear_combination hd01
              exact mul_ne_zero (neg_ne_zero.mpr (by norm_num)) (pow_ne_zero 3 ha1) h24
            · have ha2eq : a 2 = -a 1 := by linear_combination hp - ha3eq
              have ha0eq : a 0 = -a 1 := by linear_combination hsum4 - ha2eq - ha3eq
              exact hnotAlt ⟨by linear_combination ha0eq, by linear_combination ha2eq - ha0eq, by linear_combination ha3eq + ha0eq⟩
          · -- `S = {0}`
            rw [Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton] at hd01 hd23
            simp only [show slot5 (kList 0 1 0) 0 = 0 by decide, show slot5 (kList 0 1 0) 1 = 1 by decide,
              show slot5 (kList 2 3 0) 2 = 1 by decide, show slot5 (kList 2 3 0) 3 = 2 by decide] at hd01 hd23
            have ha1eq : a 1 = -a 0 := by
              have h1 : a 0 * (a 0 + a 1) = 0 := by linear_combination hd01
              have := (mul_eq_zero.mp h1).resolve_left ha0; linear_combination this
            have ha2eq : a 2 = a 0 := by
              have h1 : a 2 * (a 1 + a 2) = 0 := by linear_combination hd23
              have := (mul_eq_zero.mp h1).resolve_left ha2; linear_combination this - ha1eq
            have ha3eq : a 3 = -a 0 := by linear_combination hsum4 - ha1eq - ha2eq
            exact hnotAlt ⟨ha1eq, ha2eq, ha3eq⟩
          · -- `S = {1}`
            rw [Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton] at hd01 hd12
            simp only [show slot5 (kList 0 1 1) 0 = 0 by decide, show slot5 (kList 0 1 1) 1 = 1 by decide,
              show slot5 (kList 1 2 1) 1 = 1 by decide, show slot5 (kList 1 2 1) 2 = 2 by decide] at hd01 hd12
            have ha1eq : a 1 = -a 0 := by
              have h1 : a 0 * (a 0 + a 1) = 0 := by linear_combination hd01
              have := (mul_eq_zero.mp h1).resolve_left ha0; linear_combination this
            have ha2eq : a 2 = a 0 := by
              have h1 : a 1 * (a 1 + a 2) = 0 := by linear_combination hd12
              have := (mul_eq_zero.mp h1).resolve_left ha1; linear_combination this - ha1eq
            have ha3eq : a 3 = -a 0 := by linear_combination hsum4 - ha1eq - ha2eq
            exact hnotAlt ⟨ha1eq, ha2eq, ha3eq⟩
          · -- `S = {2}`
            rw [Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton] at hd01 hd12
            simp only [show slot5 (kList 0 1 2) 0 = 0 by decide, show slot5 (kList 0 1 2) 1 = 1 by decide,
              show slot5 (kList 1 2 2) 1 = 1 by decide, show slot5 (kList 1 2 2) 2 = 2 by decide] at hd01 hd12
            have ha1eq : a 1 = -a 0 := by
              have h1 : a 0 * (a 0 + a 1) = 0 := by linear_combination hd01
              have := (mul_eq_zero.mp h1).resolve_left ha0; linear_combination this
            have ha2eq : a 2 = a 0 := by
              have h1 : a 1 * (a 1 + a 2) = 0 := by linear_combination hd12
              have := (mul_eq_zero.mp h1).resolve_left ha1; linear_combination this - ha1eq
            have ha3eq : a 3 = -a 0 := by linear_combination hsum4 - ha1eq - ha2eq
            exact hnotAlt ⟨ha1eq, ha2eq, ha3eq⟩

/-- **Downward Induction (`|S| = 3 → 2 → 1`):** for ALL non-2-adjacent `a`,
every incident mixed derivative `∂_{V_{qp}} ∂_{W_q} F = 0`! -/
private theorem k3_lin_all_incident_zero [CharZero K] {a : Fin 4 → K}
    (hsum : ∑ q : Fin 4, a q = 0) (hne : ∃ q : Fin 4, a q ≠ 0)
    (hnot01 : ¬ (a 2 = 0 ∧ a 3 = 0))
    (hnot12 : ¬ (a 0 = 0 ∧ a 3 = 0))
    (hnot23 : ¬ (a 0 = 0 ∧ a 1 = 0))
    {F : MvPolynomial Var10 K} (hMA : IsMA F)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F) :
    ∀ (q : Fin 4) (r : Fin 3), pderiv (Sum.inl (incPair4 q r)) (pderiv (Sum.inr q) F) = 0 := by
  by_cases halt : a 1 = -a 0 ∧ a 2 = a 0 ∧ a 3 = -a 0
  · have ha0 : a 0 ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := hne
      fin_cases q <;> simp_all
    intro q r
    exact k3_lin_alt_incident_zero ha0 halt.1 halt.2.1 halt.2.2 hMA hinv q (q.succAbove r) (Ne.symm (Fin.succAbove_ne q r))
  · have hdeg_of_mem (q : Fin 4) (S : Finset (Fin 3)) (r : Fin 3) (hr : r ∈ S) :
        (iterShiftV q S (pderiv (Sum.inr q) F)).degreeOf (Sum.inl (incPair4 q r)) = 0 := by
      have hins : insert r (S.erase r) = S := Finset.insert_erase hr
      rw [← hins, iterShiftV_insert q (Finset.notMem_erase r S)]
      -- `iterShiftV` preserves `IsMA`!
      have hma_iter : ∀ (s : Finset (Fin 3)) (P : MvPolynomial Var10 K), IsMA P → IsMA (iterShiftV q s P) := by
        intro s P hP; classical induction s using Finset.induction_on with
        | empty => simpa [iterShiftV_empty] using hP
        | insert x t hx ih =>
          rw [iterShiftV_insert q hx]; intro v
          refine le_trans ?_ (ih v)
          rw [degreeOf_eq_sup, degreeOf_eq_sup]
          refine Finset.sup_le fun m hm ↦ ?_
          have hne' := mem_support_iff.mp hm
          rw [coeff_pderiv] at hne'
          have hpm := mem_support_iff.mpr (left_ne_zero_of_mul hne')
          have hle := Finset.le_sup (f := fun g : Var10 →₀ ℕ ↦ g v) hpm
          simp only [Finsupp.add_apply] at hle; omega
      have hmaW : IsMA (pderiv (Sum.inr q) F) := fun v ↦ by
        refine le_trans ?_ (hMA v)
        rw [degreeOf_eq_sup, degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        have hne' := mem_support_iff.mp hm
        rw [coeff_pderiv] at hne'
        have hpm := mem_support_iff.mpr (left_ne_zero_of_mul hne')
        have hle := Finset.le_sup (f := fun g : Var10 →₀ ℕ ↦ g v) hpm
        simp only [Finsupp.add_apply] at hle; omega
      exact degreeOf_pderiv_self_eq_zero_of_isMA (hma_iter _ _ hmaW) _
    have hstep_deg (S : Finset (Fin 3))
        (hsup : ∀ (q : Fin 4) (r : Fin 3), r ∉ S → iterShiftV q (insert r S) (pderiv (Sum.inr q) F) = 0) :
        ∀ (q : Fin 4) (r : Fin 3),
          (iterShiftV q S (pderiv (Sum.inr q) F)).degreeOf (Sum.inl (incPair4 q r)) = 0 := by
      intro q r
      by_cases hr : r ∈ S
      · exact hdeg_of_mem q S r hr
      · refine degreeOf_eq_zero_of_pderiv_eq_zero ?_
        rw [← iterShiftV_insert q hr]; exact hsup q r hr
    -- Level 3: `S = {0, 1, 2}`
    have hL3 : ∀ q : Fin 4, iterShiftV q ({0, 1, 2} : Finset (Fin 3)) (pderiv (Sum.inr q) F) = 0 :=
      kill_H_of_nonempty hsum hne hnot01 hnot12 hnot23 halt hMA hinv {0, 1, 2} (by decide)
        (fun q r ↦ hdeg_of_mem q {0, 1, 2} r (by revert r; decide))
    -- Level 2: `{0, 1}`, `{0, 2}`, `{1, 2}`
    have hL2_01 : ∀ q : Fin 4, iterShiftV q ({0, 1} : Finset (Fin 3)) (pderiv (Sum.inr q) F) = 0 :=
      kill_H_of_nonempty hsum hne hnot01 hnot12 hnot23 halt hMA hinv {0, 1} (by decide)
        (hstep_deg {0, 1} fun q r hr ↦ by
          have hr2 : r = 2 := by revert r hr; decide
          subst hr2; rw [show ({2, 0, 1} : Finset (Fin 3)) = {0, 1, 2} by decide]; exact hL3 q)
    have hL2_02 : ∀ q : Fin 4, iterShiftV q ({0, 2} : Finset (Fin 3)) (pderiv (Sum.inr q) F) = 0 :=
      kill_H_of_nonempty hsum hne hnot01 hnot12 hnot23 halt hMA hinv {0, 2} (by decide)
        (hstep_deg {0, 2} fun q r hr ↦ by
          have hr1 : r = 1 := by revert r hr; decide
          subst hr1; rw [show ({1, 0, 2} : Finset (Fin 3)) = {0, 1, 2} by decide]; exact hL3 q)
    have hL2_12 : ∀ q : Fin 4, iterShiftV q ({1, 2} : Finset (Fin 3)) (pderiv (Sum.inr q) F) = 0 :=
      kill_H_of_nonempty hsum hne hnot01 hnot12 hnot23 halt hMA hinv {1, 2} (by decide)
        (hstep_deg {1, 2} fun q r hr ↦ by
          have hr0 : r = 0 := by revert r hr; decide
          subst hr0; exact hL3 q)
    -- Level 1: `{0}`, `{1}`, `{2}`
    have hL1_0 : ∀ q : Fin 4, iterShiftV q ({0} : Finset (Fin 3)) (pderiv (Sum.inr q) F) = 0 :=
      kill_H_of_nonempty hsum hne hnot01 hnot12 hnot23 halt hMA hinv {0} (by decide)
        (hstep_deg {0} fun q r hr ↦ by
          have : r = 1 ∨ r = 2 := by revert r hr; decide
          rcases this with rfl | rfl
          · rw [show ({1, 0} : Finset (Fin 3)) = {0, 1} by decide]; exact hL2_01 q
          · rw [show ({2, 0} : Finset (Fin 3)) = {0, 2} by decide]; exact hL2_02 q)
    have hL1_1 : ∀ q : Fin 4, iterShiftV q ({1} : Finset (Fin 3)) (pderiv (Sum.inr q) F) = 0 :=
      kill_H_of_nonempty hsum hne hnot01 hnot12 hnot23 halt hMA hinv {1} (by decide)
        (hstep_deg {1} fun q r hr ↦ by
          have : r = 0 ∨ r = 2 := by revert r hr; decide
          rcases this with rfl | rfl
          · exact hL2_01 q
          · rw [show ({2, 1} : Finset (Fin 3)) = {1, 2} by decide]; exact hL2_12 q)
    have hL1_2 : ∀ q : Fin 4, iterShiftV q ({2} : Finset (Fin 3)) (pderiv (Sum.inr q) F) = 0 :=
      kill_H_of_nonempty hsum hne hnot01 hnot12 hnot23 halt hMA hinv {2} (by decide)
        (hstep_deg {2} fun q r hr ↦ by
          have : r = 0 ∨ r = 1 := by revert r hr; decide
          rcases this with rfl | rfl
          · exact hL2_02 q
          · exact hL2_12 q)
    intro q r
    rw [← iterShiftV_singleton q r]
    fin_cases r
    · exact hL1_0 q
    · exact hL1_1 q
    · exact hL1_2 q

/-- **`k₃ = 1` Universal Closure (`d ≤ 16`, ALL zero-sum `a ≠ 0`):**
if `F : MvPolynomial Var10 K` is multiaffine with `F.coeff 0 = 0`, all linear coefficients zero,
and `∀ q, ∑ e : Pair4, F.coeff (single (inl e) 1 + single (inr q) 1) = 0` (from differentiating
`clearedGradY Q (lagW3 q) = 0` w.r.t. `x₃`), and `eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F`
for all `i : Fin 5`, then **`F = 0`**! -/
theorem k3_lin_eq_zero [CharZero K] {a : Fin 4 → K}
    (hsum : ∑ q : Fin 4, a q = 0) (hne : ∃ q : Fin 4, a q ≠ 0)
    {F : MvPolynomial Var10 K} (hMA : IsMA F)
    (hF0 : F.coeff 0 = 0)
    (hdeg1 : ∀ v : Var10, F.coeff (Finsupp.single v 1) = 0)
    (hm2_cond : ∀ q : Fin 4,
      ∑ e : Pair4, F.coeff (Finsupp.single (Sum.inl e) 1 + Finsupp.single (Sum.inr q) 1) = 0)
    (hinv : ∀ i : Fin 5, eval₂ C (upperLinMap a i) F = eval₂ C (upperLinMap a 0) F) :
    F = 0 := by
  classical
  have hsum4 : a 0 + a 1 + a 2 + a 3 = 0 := by rwa [Fin.sum_univ_four] at hsum
  -- Step 1: Exclude the 3 adjacent two-zero cases!
  by_cases h01 : a 2 = 0 ∧ a 3 = 0
  · have ha0 : a 0 ≠ 0 := by
      intro h0
      have ha1 : a 1 = 0 := by linear_combination hsum4 - h0 - h01.1 - h01.2
      obtain ⟨q, hq⟩ := hne; fin_cases q <;> simp_all
    exact k3_lin_two_adj_01 ha0 (by linear_combination hsum4 - h01.1 - h01.2) h01.1 h01.2 hMA hF0 hdeg1 hinv
  by_cases h12 : a 0 = 0 ∧ a 3 = 0
  · have ha1 : a 1 ≠ 0 := by
      intro h1
      have ha2 : a 2 = 0 := by linear_combination hsum4 - h12.1 - h1 - h12.2
      obtain ⟨q, hq⟩ := hne; fin_cases q <;> simp_all
    exact k3_lin_two_adj_12 ha1 (by linear_combination hsum4 - h12.1 - h12.2) h12.1 h12.2 hMA hF0 hdeg1 hinv
  by_cases h23 : a 0 = 0 ∧ a 1 = 0
  · have ha3 : a 3 ≠ 0 := by
      intro h3
      have ha2 : a 2 = 0 := by linear_combination hsum4 - h23.1 - h23.2 - h3
      obtain ⟨q, hq⟩ := hne; fin_cases q <;> simp_all
    exact k3_lin_two_adj_23 ha3 (by linear_combination hsum4 - h23.1 - h23.2) h23.1 h23.2 hMA hF0 hdeg1 hinv
  -- Step 2: All 12 incident derivatives vanish: `∀ q r, pderiv (Sum.inl (incPair4 q r)) (pderiv (Sum.inr q) F) = 0`!
  have hinc := k3_lin_all_incident_zero hsum hne h01 h12 h23 hMA hinv
  have hinc_deg (q : Fin 4) (r : Fin 3) :
      (pderiv (Sum.inr q) F).degreeOf (Sum.inl (incPair4 q r)) = 0 :=
    degreeOf_eq_zero_of_pderiv_eq_zero (hinc q r)
  -- Step 3: `S = ∅` extraction: `∃ G₀ : MvPolynomial (Fin 3 ⊕ Fin 3) K, ∀ q, pderiv (Sum.inr q) F = C (a q) * rename (embed6 q) G₀`!
  let G (q : Fin 4) : MvPolynomial (Fin 3 ⊕ Fin 3) K := unembed6 q (pderiv (Sum.inr q) F)
  have hG_ren (q : Fin 4) : pderiv (Sum.inr q) F = rename (embed6 q) (G q) :=
    (rename_embed6_unembed6 (degreeOf_pderiv_self_eq_zero_of_isMA hMA (Sum.inr q)) (hinc_deg q)).symm
  have hG_zero (q : Fin 4) (haq : a q = 0) : G q = 0 := by
    simp only [G, pderiv_W_eq_zero_of_a_eq_zero hsum hne hinv haq, unembed6, eval₂_zero]
  have hpair0 (i j : Fin 5) (hij : i ≠ j)
      (hinj : ∀ r : Fin 3, a (slot5 (kList i j r) i) ≠ 0 ∨ a (slot5 (kList i j r) j) ≠ 0) :
      C (a (slot5 j i)) * G (slot5 i j) = C (a (slot5 i j)) * G (slot5 j i) := by
    have h := unembed6_pair_eq hMA hinv ∅ (fun q r ↦ by simpa [iterShiftV] using hinc_deg q r) hij hinj
    simpa [iterShiftV, G] using h
  -- Prove `C (a q') * G q = C (a q) * G q'` for ALL `q, q' : Fin 4`!
  have hG_prop (q q' : Fin 4) : C (a q') * G q = C (a q) * G q' := by
    by_cases haq : a q = 0
    · rw [haq, map_zero, zero_mul, hG_zero q haq, mul_zero]
    by_cases haq' : a q' = 0
    · rw [haq', map_zero, zero_mul, hG_zero q' haq', mul_zero]
    by_cases hqq : q = q'
    · subst hqq; rfl
    -- Pick the canonical pair `(i, j)` with `slot5 i j = q, slot5 j i = q'` (when `q' < q`, swap!):
    suffices hlt : ∀ (p₁ p₂ : Fin 4), p₁ < p₂ → a p₁ ≠ 0 → a p₂ ≠ 0 →
        C (a p₁) * G p₂ = C (a p₂) * G p₁ by
      rcases lt_or_gt_of_ne hqq with h | h
      · exact (hlt q q' h haq haq').symm
      · exact hlt q' q h haq' haq
    intro p₁ p₂ hlt hp₁ hp₂
    -- For `p₁ < p₂` in `Fin 4`, take `i := p₁.castSucc` and `j := p₂.succ`!
    -- Then `slot5 i j = p₂` and `slot5 j i = p₁`!
    let i : Fin 5 := p₁.castSucc
    let j : Fin 5 := p₂.succ
    have hij : i ≠ j := (by decide : ∀ (u v : Fin 4), u < v → u.castSucc ≠ v.succ) p₁ p₂ hlt
    have hsij : slot5 i j = p₂ := (by decide : ∀ (u v : Fin 4), u < v → slot5 u.castSucc v.succ = v) p₁ p₂ hlt
    have hsji : slot5 j i = p₁ := (by decide : ∀ (u v : Fin 4), u < v → slot5 v.succ u.castSucc = u) p₁ p₂ hlt
    have hinj : ∀ r : Fin 3, a (slot5 (kList i j r) i) ≠ 0 ∨ a (slot5 (kList i j r) j) ≠ 0 := by
      intro r
      have hcases : (p₁, p₂) = (0, 1) ∨ (p₁, p₂) = (0, 2) ∨ (p₁, p₂) = (0, 3) ∨
          (p₁, p₂) = (1, 2) ∨ (p₁, p₂) = (1, 3) ∨ (p₁, p₂) = (2, 3) :=
        (by decide : ∀ (u v : Fin 4), u < v → (u, v) = (0, 1) ∨ (u, v) = (0, 2) ∨ (u, v) = (0, 3) ∨
          (u, v) = (1, 2) ∨ (u, v) = (1, 3) ∨ (u, v) = (2, 3)) p₁ p₂ hlt
      dsimp only [i, j]
      rcases hcases with h | h | h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact Or.inl (by rw [show slot5 (kList (Fin.castSucc 0) (Fin.succ 1) r) (Fin.castSucc 0) = 0 by revert r; decide]; exact hp₁)
      · exact Or.inl (by rw [show slot5 (kList (Fin.castSucc 0) (Fin.succ 2) r) (Fin.castSucc 0) = 0 by revert r; decide]; exact hp₁)
      · exact Or.inl (by rw [show slot5 (kList (Fin.castSucc 0) (Fin.succ 3) r) (Fin.castSucc 0) = 0 by revert r; decide]; exact hp₁)
      · have hr : slot5 (kList (Fin.castSucc 1) (Fin.succ 2) r) (Fin.succ 2) = 2 ∨
            slot5 (kList (Fin.castSucc 1) (Fin.succ 2) r) (Fin.castSucc 1) = 1 :=
          (by decide : ∀ r' : Fin 3, slot5 (kList (Fin.castSucc 1) (Fin.succ 2) r') (Fin.succ 2) = 2 ∨
            slot5 (kList (Fin.castSucc 1) (Fin.succ 2) r') (Fin.castSucc 1) = 1) r
        rcases hr with h2 | h1
        · exact Or.inr (by rw [h2]; exact hp₂)
        · exact Or.inl (by rw [h1]; exact hp₁)
      · exact Or.inr (by rw [show slot5 (kList (Fin.castSucc 1) (Fin.succ 3) r) (Fin.succ 3) = 3 by revert r; decide]; exact hp₂)
      · exact Or.inr (by rw [show slot5 (kList (Fin.castSucc 2) (Fin.succ 3) r) (Fin.succ 3) = 3 by revert r; decide]; exact hp₂)
    simpa only [hsij, hsji] using hpair0 i j hij hinj
  obtain ⟨q₀, hq₀⟩ := hne
  let G₀ : MvPolynomial (Fin 3 ⊕ Fin 3) K := C (a q₀)⁻¹ * G q₀
  have hG_eq (q : Fin 4) : G q = C (a q) * G₀ := by
    have h := hG_prop q q₀
    have hmul := congrArg (C (a q₀)⁻¹ * ·) h
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq₀, map_one, one_mul] at hmul
    rw [hmul, map_mul]; dsimp only [G₀]; ring
  have hpdW_eq (q : Fin 4) : pderiv (Sum.inr q) F = C (a q) * rename (embed6 q) G₀ := by
    rw [hG_ren q, hG_eq q, map_mul, rename_C]
  -- Step 4: Mixed-partial symmetry `∂_{W_p} ∂_{W_q} F = ∂_{W_q} ∂_{W_p} F` kills `∀ r : Fin 3, pderiv (Sum.inr r) G₀ = 0`!
  let slot4 (q p : Fin 4) : Fin 3 :=
    if h : p.val < q.val then ⟨p.val, by omega⟩ else ⟨p.val - 1, by omega⟩
  have hsuccAbove_slot4 (q p : Fin 4) (hpq : p ≠ q) : q.succAbove (slot4 q p) = p :=
    (by decide : ∀ (q' p' : Fin 4), p' ≠ q' →
      q'.succAbove (if h : p'.val < q'.val then ⟨p'.val, by omega⟩ else ⟨p'.val - 1, by omega⟩) = p') q p hpq
  have hpd_embed6 (q p : Fin 4) (hpq : p ≠ q) :
      pderiv (Sum.inr p) (rename (embed6 q) G₀) =
        rename (embed6 q) (pderiv (Sum.inr (slot4 q p)) G₀) := by
    rw [rename_eq_eval₂, rename_eq_eval₂, pderiv_eval₂_C]
    rw [Finset.sum_eq_single (Sum.inr (slot4 q p))]
    · have hem : embed6 q (Sum.inr (slot4 q p)) = Sum.inr p := by
        simp [embed6, hsuccAbove_slot4 q p hpq]
      rw [hem, pderiv_X_self, mul_one]
    · intro u _ hu
      have hne' : Sum.inr p ≠ embed6 q u := by
        intro heq
        have hem : embed6 q (Sum.inr (slot4 q p)) = Sum.inr p := by
          simp [embed6, hsuccAbove_slot4 q p hpq]
        exact hu (embed6_injective q (heq.symm.trans hem.symm))
      rw [pderiv_X_of_ne hne', mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let M (r : Fin 3) : MvPolynomial (Fin 3 ⊕ Fin 3) K := pderiv (Sum.inr r) G₀
  have hM_comm (p q : Fin 4) (hpq : p ≠ q) :
      C (a q) * rename (embed6 q) (M (slot4 q p)) =
        C (a p) * rename (embed6 p) (M (slot4 p q)) := by
    have hc := pderiv_comm_n0 (Sum.inr p) (Sum.inr q) F
    rw [hpdW_eq q, hpdW_eq p] at hc
    simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero] at hc
    rw [hpd_embed6 q p hpq, hpd_embed6 p q (Ne.symm hpq)] at hc
    exact hc
  -- Helper: if `a p = 0` and `a q ≠ 0` (`p ≠ q`), then `M (slot4 q p) = 0`!
  have hM_zero_of_a_zero (p q : Fin 4) (hpq : p ≠ q) (hap : a p = 0) (haq : a q ≠ 0) :
      M (slot4 q p) = 0 := by
    have h := hM_comm p q hpq
    rw [hap, map_zero, zero_mul] at h
    have hren0 : rename (embed6 q) (M (slot4 q p)) = 0 := eq_zero_of_C_mul_eq_zero haq h
    exact MvPolynomial.rename_injective (embed6 q) (embed6_injective q) (by simpa using hren0)
  -- Helper: if `M (slot4 q p) = 0` and `a p ≠ 0` (`p ≠ q`), then `M (slot4 p q) = 0`!
  have hM_prop (p q : Fin 4) (hpq : p ≠ q) (hap : a p ≠ 0) (h0 : M (slot4 q p) = 0) :
      M (slot4 p q) = 0 := by
    have h := hM_comm p q hpq
    rw [h0, map_zero, mul_zero] at h
    have hren0 : rename (embed6 p) (M (slot4 p q)) = 0 := eq_zero_of_C_mul_eq_zero hap h.symm
    exact MvPolynomial.rename_injective (embed6 p) (embed6_injective p) (by simpa using hren0)
  -- Helper: adjacent difference kill (`(a (p+1) - a p) ≠ 0 → M p = 0`)!
  have hM_adj (p q : Fin 4) (r : Fin 3) (hpq : p ≠ q)
      (hsqp : slot4 q p = r) (hspq : slot4 p q = r)
      (hdiff : a q - a p ≠ 0)
      (hagree : ∀ u : Fin 3 ⊕ Fin 3, embed6 q u = embed6 p u ∨
        (∀ w : Fin 3 ⊕ Fin 3, embed6 p w ≠ embed6 q u) ∧ (∀ w : Fin 3 ⊕ Fin 3, embed6 q w ≠ embed6 p u)) :
      M r = 0 := by
    by_cases haq : a q = 0
    · have hap : a p ≠ 0 := fun h ↦ hdiff (by rw [haq, h, sub_zero])
      rw [← hspq]; exact hM_zero_of_a_zero q p (Ne.symm hpq) haq hap
    · have h := hM_comm p q hpq
      rw [hsqp, hspq] at h
      -- Show `M r` has degree 0 in every `u` where `embed6 q u ≠ embed6 p u`:
      have hdeg0 (u : Fin 3 ⊕ Fin 3) (hne' : embed6 q u ≠ embed6 p u) : (M r).degreeOf u = 0 := by
        have hnot_in_p : ∀ w : Fin 3 ⊕ Fin 3, embed6 p w ≠ embed6 q u :=
          ((hagree u).resolve_left hne').1
        have hdeg_rhs : (C (a p) * rename (embed6 p) (M r)).degreeOf (embed6 q u) = 0 := by
          rw [degreeOf_eq_sup]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
          have hmne := mem_support_iff.mp hm
          rw [coeff_C_mul] at hmne
          have hren_ne := right_ne_zero_of_mul hmne
          rw [rename_eq_eval₂, (M r).as_sum, eval₂_sum, coeff_sum] at hren_ne
          obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hren_ne
          have hrm := rename_monomial (embed6 p) s ((M r).coeff s)
          rw [rename_eq_eval₂] at hrm
          rw [hrm, coeff_monomial] at hs
          split_ifs at hs with hsm
          · rw [← hsm]
            exact Nat.le_zero.mpr (Finsupp.mapDomain_notin_range s (embed6 q u) (fun ⟨w, hw⟩ ↦ hnot_in_p w hw))
          · exact absurd rfl hs
        rw [← h] at hdeg_rhs
        rw [degreeOf_eq_sup]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
        have hcoeff_ne : (C (a q) * rename (embed6 q) (M r)).coeff (Finsupp.mapDomain (embed6 q) s) ≠ 0 := by
          rw [coeff_C_mul, MvPolynomial.coeff_rename_mapDomain (embed6 q) (embed6_injective q)]
          exact mul_ne_zero haq (mem_support_iff.mp hs)
        have hle := (monomial_le_degreeOf (embed6 q u) (mem_support_iff.mpr hcoeff_ne)).trans hdeg_rhs.le
        rw [mapDomain_apply_inj (embed6_injective q)] at hle
        exact hle
      -- Therefore `rename (embed6 q) (M r) = rename (embed6 p) (M r)`!
      have hren_eq : rename (embed6 q) (M r) = rename (embed6 p) (M r) := by
        rw [rename_eq_eval₂, rename_eq_eval₂, (M r).as_sum, eval₂_sum, eval₂_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [eval₂_monomial, eval₂_monomial]; congr 1
        refine Finsupp.prod_congr fun u hu ↦ ?_
        by_cases heq : embed6 q u = embed6 p u
        · rw [heq]
        · exfalso
          have hpos : 0 < s u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
          have hle := monomial_le_degreeOf u hs
          rw [hdeg0 u heq] at hle; omega
      rw [hren_eq] at h
      have h0 : rename (embed6 p) (M r) = 0 := eq_zero_of_C_diag hdiff h
      exact MvPolynomial.rename_injective (embed6 p) (embed6_injective p) (by simpa using h0)
  have hM0_adj : a 1 - a 0 ≠ 0 → M 0 = 0 := fun hd ↦
    hM_adj 0 1 0 (by decide) (by decide) (by decide) hd (by intro u; revert u; decide)
  have hM1_adj : a 2 - a 1 ≠ 0 → M 1 = 0 := fun hd ↦
    hM_adj 1 2 1 (by decide) (by decide) (by decide) hd (by intro u; revert u; decide)
  have hM2_adj : a 3 - a 2 ≠ 0 → M 2 = 0 := fun hd ↦
    hM_adj 2 3 2 (by decide) (by decide) (by decide) hd (by intro u; revert u; decide)
  -- Close `∀ r : Fin 3, M r = 0` for ALL `a` (not 2-adj, `∑ a = 0`, `a ≠ 0`)!
  have hM_all_zero : ∀ r : Fin 3, M r = 0 := by
    have hfin3 (h0 : M 0 = 0) (h1 : M 1 = 0) (h2 : M 2 = 0) : ∀ r : Fin 3, M r = 0 := fun r ↦ by
      fin_cases r
      · exact h0
      · exact h1
      · exact h2
    by_cases ha0 : a 0 = 0
    · have ha1 : a 1 ≠ 0 := fun h ↦ h23 ⟨ha0, h⟩
      have ha3 : a 3 ≠ 0 := fun h ↦ h12 ⟨ha0, h⟩
      have hM0 : M 0 = 0 := by
        have := hM_zero_of_a_zero 0 1 (by decide) ha0 ha1
        rwa [show slot4 1 0 = 0 by decide] at this
      by_cases ha2 : a 2 = 0
      · have hM1 : M 1 = 0 := by
          have := hM_zero_of_a_zero 2 1 (by decide) ha2 ha1
          rwa [show slot4 1 2 = 1 by decide] at this
        have hM2 : M 2 = 0 := by
          have := hM_zero_of_a_zero 2 3 (by decide) ha2 ha3
          rwa [show slot4 3 2 = 2 by decide] at this
        exact hfin3 hM0 hM1 hM2
      · have hnot_eq : a 2 - a 1 ≠ 0 ∨ a 3 - a 2 ≠ 0 := by
          by_contra h; push Not at h
          have h3 : (3 : K) * a 1 = 0 := by linear_combination hsum4 - ha0 - 2 * h.1 - h.2
          exact mul_ne_zero (by norm_num) ha1 h3
        rcases hnot_eq with hd1 | hd2
        · have hM1 : M 1 = 0 := hM1_adj hd1
          have hM2 : M 2 = 0 := by
            have := hM_prop 1 3 (by decide) ha1 (by rwa [show slot4 3 1 = 1 by decide])
            rwa [show slot4 1 3 = 2 by decide] at this
          exact hfin3 hM0 hM1 hM2
        · have hM2 : M 2 = 0 := hM2_adj hd2
          have hM1 : M 1 = 0 := by
            have := hM_prop 3 1 (by decide) ha3 (by rwa [show slot4 1 3 = 2 by decide])
            rwa [show slot4 3 1 = 1 by decide] at this
          exact hfin3 hM0 hM1 hM2
    · by_cases ha1 : a 1 = 0
      · have hM0 : M 0 = 0 := by
          have := hM_zero_of_a_zero 1 0 (by decide) ha1 ha0
          rwa [show slot4 0 1 = 0 by decide] at this
        have hM2 : M 2 = 0 := by
          have := hM_prop 0 3 (by decide) ha0 (by rwa [show slot4 3 0 = 0 by decide])
          rwa [show slot4 0 3 = 2 by decide] at this
        have hM1 : M 1 = 0 := by
          have := hM_prop 0 2 (by decide) ha0 (by rwa [show slot4 2 0 = 0 by decide])
          rwa [show slot4 0 2 = 1 by decide] at this
        exact hfin3 hM0 hM1 hM2
      · by_cases ha2 : a 2 = 0
        · have ha3 : a 3 ≠ 0 := fun h ↦ h01 ⟨ha2, h⟩
          have hM1 : M 1 = 0 := by
            have := hM_zero_of_a_zero 2 0 (by decide) ha2 ha0
            rwa [show slot4 0 2 = 1 by decide] at this
          have hM2 : M 2 = 0 := by
            have := hM_zero_of_a_zero 2 3 (by decide) ha2 ha3
            rwa [show slot4 3 2 = 2 by decide] at this
          have hM0 : M 0 = 0 := by
            have := hM_prop 3 0 (by decide) ha3 (by rwa [show slot4 0 3 = 2 by decide])
            rwa [show slot4 3 0 = 0 by decide] at this
          exact hfin3 hM0 hM1 hM2
        · by_cases ha3 : a 3 = 0
          · have hM2 : M 2 = 0 := by
              have := hM_zero_of_a_zero 3 0 (by decide) ha3 ha0
              rwa [show slot4 0 3 = 2 by decide] at this
            have hnot_eq : a 1 - a 0 ≠ 0 ∨ a 2 - a 1 ≠ 0 := by
              by_contra h; push Not at h
              have h3 : (3 : K) * a 0 = 0 := by linear_combination hsum4 - ha3 - 2 * h.1 - h.2
              exact mul_ne_zero (by norm_num) ha0 h3
            rcases hnot_eq with hd0 | hd1
            · have hM0 : M 0 = 0 := hM0_adj hd0
              have hM1 : M 1 = 0 := by
                have := hM_prop 0 2 (by decide) ha0 (by rwa [show slot4 2 0 = 0 by decide])
                rwa [show slot4 0 2 = 1 by decide] at this
              exact hfin3 hM0 hM1 hM2
            · have hM1 : M 1 = 0 := hM1_adj hd1
              have hM0 : M 0 = 0 := by
                have := hM_prop 2 0 (by decide) ha2 (by rwa [show slot4 0 2 = 1 by decide])
                rwa [show slot4 2 0 = 0 by decide] at this
              exact hfin3 hM0 hM1 hM2
          · have hnot_eq : a 1 - a 0 ≠ 0 ∨ a 2 - a 1 ≠ 0 ∨ a 3 - a 2 ≠ 0 := by
              by_contra h; push Not at h
              have h4 : (4 : K) * a 0 = 0 := by linear_combination hsum4 - 3 * h.1 - 2 * h.2.1 - h.2.2
              exact mul_ne_zero (by norm_num) ha0 h4
            rcases hnot_eq with hd0 | hd1 | hd2
            · have hM0 : M 0 = 0 := hM0_adj hd0
              have hM1 : M 1 = 0 := by
                have := hM_prop 0 2 (by decide) ha0 (by rwa [show slot4 2 0 = 0 by decide])
                rwa [show slot4 0 2 = 1 by decide] at this
              have hM2 : M 2 = 0 := by
                have := hM_prop 0 3 (by decide) ha0 (by rwa [show slot4 3 0 = 0 by decide])
                rwa [show slot4 0 3 = 2 by decide] at this
              exact hfin3 hM0 hM1 hM2
            · have hM1 : M 1 = 0 := hM1_adj hd1
              have hM0 : M 0 = 0 := by
                have := hM_prop 2 0 (by decide) ha2 (by rwa [show slot4 0 2 = 1 by decide])
                rwa [show slot4 2 0 = 0 by decide] at this
              have hM2 : M 2 = 0 := by
                have := hM_prop 1 3 (by decide) ha1 (by rwa [show slot4 3 1 = 1 by decide])
                rwa [show slot4 1 3 = 2 by decide] at this
              exact hfin3 hM0 hM1 hM2
            · have hM2 : M 2 = 0 := hM2_adj hd2
              have hM0 : M 0 = 0 := by
                have := hM_prop 3 0 (by decide) ha3 (by rwa [show slot4 0 3 = 2 by decide])
                rwa [show slot4 3 0 = 0 by decide] at this
              have hM1 : M 1 = 0 := by
                have := hM_prop 3 1 (by decide) ha3 (by rwa [show slot4 1 3 = 2 by decide])
                rwa [show slot4 3 1 = 1 by decide] at this
              exact hfin3 hM0 hM1 hM2
  -- Step 5: `G₀` depends ONLY on `Fin 3` (the 3 triangle `V`-variables); kill `G₀ = 0` via disjoint-edge commutator!
  let G0V : MvPolynomial (Fin 3) K :=
    eval₂ C (fun u : Fin 3 ⊕ Fin 3 ↦ match u with | Sum.inl r => X r | Sum.inr _ => 0) G₀
  have hG0_noW (r : Fin 3) : G₀.degreeOf (Sum.inr r) = 0 :=
    degreeOf_eq_zero_of_pderiv_eq_zero (hM_all_zero r)
  have hG0_eq : G₀ = rename Sum.inl G0V := by
    rw [rename_eq_eval₂]
    dsimp only [G0V]
    conv_lhs => rw [G₀.as_sum]
    conv_rhs => rw [G₀.as_sum, eval₂_sum, eval₂_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval₂_monomial, eval₂_mul, eval₂_C, monomial_eq]
    congr 1
    rw [Finsupp.prod, Finsupp.prod, eval₂_prod]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    cases u with
    | inl r => simp
    | inr r =>
      exfalso
      have hpos : 0 < m (Sum.inr r) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
      have hle := monomial_le_degreeOf (Sum.inr r) hm
      rw [hG0_noW r] at hle; omega
  -- Key 1-line identity: `pderiv (mkEdge5 i j hij) (eval₂ C (upperLinMap a 0) F) = C (a (slot5 j i) * a (slot5 i j)) * rename (triEdge i j) G0V`!
  have hpderiv_edge_G0V {i j : Fin 5} (hij : i ≠ j) :
      pderiv (mkEdge5 i j hij) (eval₂ C (upperLinMap a 0) F) =
        C (a (slot5 j i) * a (slot5 i j)) * rename (triEdge i j) G0V := by
    rw [← hinv i, pderiv_edge_upperLin a hij F, hpdW_eq (slot5 i j), hG0_eq,
      eval₂_mul, eval₂_C, rename_rename, eval₂_rename, ← mul_assoc, ← map_mul]
    congr 1
    rw [rename_eq_eval₂]
    have hfn : (upperLinMap a i ∘ (embed6 (slot5 i j) ∘ Sum.inl)) = fun r : Fin 3 ↦ X (triEdge i j r) := by
      funext r; fin_cases r <;> rfl
    rw [hfn]
  -- Disjoint-edge commutator identity!
  have hdisj_eq {i j u v : Fin 5} (hij : i ≠ j) (huv : u ≠ v) (r₁ r₂ : Fin 3)
      (h1 : triEdge i j r₁ = mkEdge5 u v huv) (h2 : triEdge u v r₂ = mkEdge5 i j hij) :
      C (a (slot5 j i) * a (slot5 i j)) * rename (triEdge i j) (pderiv r₁ G0V) =
        C (a (slot5 v u) * a (slot5 u v)) * rename (triEdge u v) (pderiv r₂ G0V) := by
    have hpd_ren {x y : Fin 5} (hxy : x ≠ y) (r : Fin 3) (P : MvPolynomial (Fin 3) K) :
        pderiv (triEdge x y r) (rename (triEdge x y) P) = rename (triEdge x y) (pderiv r P) := by
      have hinj : Function.Injective (triEdge x y) := triEdge_injective hxy
      rw [rename_eq_eval₂, rename_eq_eval₂, pderiv_eval₂_C, Finset.sum_eq_single r]
      · simp [pderiv_X_self]
      · intro s _ hs
        have hne' : triEdge x y r ≠ triEdge x y s := fun h ↦ hs (hinj h).symm
        rw [pderiv_X_of_ne hne', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc := pderiv_comm_n0 (mkEdge5 u v huv) (mkEdge5 i j hij) (eval₂ C (upperLinMap a 0) F)
    rw [hpderiv_edge_G0V hij, hpderiv_edge_G0V huv] at hc
    simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero] at hc
    rw [← h1, hpd_ren hij r₁ G0V, ← h2, hpd_ren huv r₂ G0V] at hc
    exact hc
  -- Every `pderiv r₁ G0V` is CONSTANT (`∀ s : Fin 3, (pderiv r₁ G0V).degreeOf s = 0`)!
  have hG0V_MA : IsMA G0V := by
    intro r
    have hma_ren : (rename (embed6 q₀ ∘ Sum.inl) G0V).degreeOf (embed6 q₀ (Sum.inl r)) = G0V.degreeOf r := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      have hinj : Function.Injective (embed6 q₀ ∘ Sum.inl) := (embed6_injective q₀).comp Sum.inl_injective
      refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) (Finset.sup_le fun m hm ↦ ?_)
      · have hmne := mem_support_iff.mp hm
        rw [rename_eq_eval₂, G0V.as_sum, eval₂_sum, coeff_sum] at hmne
        obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
        have hrm := rename_monomial (embed6 q₀ ∘ Sum.inl) s (G0V.coeff s)
        rw [rename_eq_eval₂] at hrm
        rw [hrm, coeff_monomial] at hcs
        split_ifs at hcs with hsm
        · rw [← hsm]
          change (Finsupp.mapDomain (embed6 q₀ ∘ Sum.inl) s) ((embed6 q₀ ∘ Sum.inl) r) ≤ _
          rw [mapDomain_apply_inj hinj]; exact Finset.le_sup (f := fun m : Fin 3 →₀ ℕ ↦ m r) hs
        · exact absurd rfl hcs
      · have hne' : (rename (embed6 q₀ ∘ Sum.inl) G0V).coeff (Finsupp.mapDomain (embed6 q₀ ∘ Sum.inl) m) ≠ 0 := by
          rw [MvPolynomial.coeff_rename_mapDomain _ hinj]; exact mem_support_iff.mp hm
        have hle := Finset.le_sup (f := fun g : Var10 →₀ ℕ ↦ g (embed6 q₀ (Sum.inl r))) (mem_support_iff.mpr hne')
        change (Finsupp.mapDomain (embed6 q₀ ∘ Sum.inl) m) ((embed6 q₀ ∘ Sum.inl) r) ≤ _ at hle
        rwa [mapDomain_apply_inj hinj] at hle
    have hle1 : (pderiv (Sum.inr q₀) F).degreeOf (embed6 q₀ (Sum.inl r)) ≤ 1 := by
      refine le_trans ?_ (hMA (embed6 q₀ (Sum.inl r)))
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne' := mem_support_iff.mp hm; rw [coeff_pderiv] at hne'
      have hpm := mem_support_iff.mpr (left_ne_zero_of_mul hne')
      have hle := Finset.le_sup (f := fun g : Var10 →₀ ℕ ↦ g (embed6 q₀ (Sum.inl r))) hpm
      simp only [Finsupp.add_apply] at hle; omega
    have hdeg_C : (C (a q₀) * rename (embed6 q₀ ∘ Sum.inl) G0V).degreeOf (embed6 q₀ (Sum.inl r)) =
        (rename (embed6 q₀ ∘ Sum.inl) G0V).degreeOf (embed6 q₀ (Sum.inl r)) := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      congr 1; ext m; simp [mem_support_iff, coeff_C_mul, hq₀]
    rw [hpdW_eq q₀, hG0_eq, rename_rename, hdeg_C, hma_ren] at hle1
    exact hle1
  have hG0V_deg1 (r₁ s : Fin 3) : (pderiv r₁ G0V).degreeOf s = 0 := by
    by_cases hrs : s = r₁
    · subst hrs; exact degreeOf_pderiv_self_eq_zero_of_isMA hG0V_MA s
    · -- Use `(i, j) = (q₀.castSucc, q₀.succ)` (coeff `a q₀ ^ 2 ≠ 0`) against disjoint `(u, v)`!
      let i : Fin 5 := q₀.castSucc
      let j : Fin 5 := q₀.succ
      have hij : i ≠ j := (by decide : ∀ q' : Fin 4, q'.castSucc ≠ q'.succ) q₀
      have hcij : a (slot5 j i) * a (slot5 i j) ≠ 0 := by
        have h1 : slot5 j i = q₀ := (by decide : ∀ q' : Fin 4, slot5 q'.succ q'.castSucc = q') q₀
        have h2 : slot5 i j = q₀ := (by decide : ∀ q' : Fin 4, slot5 q'.castSucc q'.succ = q') q₀
        rw [h1, h2]; exact mul_ne_zero hq₀ hq₀
      let ed := triEdge i j r₁
      let u : Fin 5 := ed.val.1
      let v : Fin 5 := ed.val.2
      have huv : u ≠ v := ne_of_lt ed.property
      have h1 : triEdge i j r₁ = mkEdge5 u v huv := by simp [ed, u, v, mkEdge5, ed.property]
      have hex_r2 : ∃ r₂ : Fin 3, triEdge u v r₂ = mkEdge5 i j hij ∧
          ∀ w : Fin 3, triEdge u v w ≠ triEdge i j s :=
        (by decide : ∀ (q' : Fin 4) (r₁' s' : Fin 3), s' ≠ r₁' →
          let i' := q'.castSucc; let j' := q'.succ
          let ed' := triEdge i' j' r₁'
          ∃ r₂ : Fin 3, triEdge ed'.val.1 ed'.val.2 r₂ = mkEdge5 i' j' (by revert q'; decide) ∧
            ∀ w : Fin 3, triEdge ed'.val.1 ed'.val.2 w ≠ triEdge i' j' s') q₀ r₁ s hrs
      obtain ⟨r₂, h2, hnot_in⟩ := hex_r2
      have hdeq := hdisj_eq hij huv r₁ r₂ h1 h2
      have hdeg_rhs : (C (a (slot5 v u) * a (slot5 u v)) * rename (triEdge u v) (pderiv r₂ G0V)).degreeOf (triEdge i j s) = 0 := by
        rw [degreeOf_eq_sup]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
        have hmne := mem_support_iff.mp hm
        rw [coeff_C_mul] at hmne
        have hren_ne := right_ne_zero_of_mul hmne
        rw [rename_eq_eval₂, (pderiv r₂ G0V).as_sum, eval₂_sum, coeff_sum] at hren_ne
        obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hren_ne
        have hrm := rename_monomial (triEdge u v) t ((pderiv r₂ G0V).coeff t)
        rw [rename_eq_eval₂] at hrm
        rw [hrm, coeff_monomial] at ht
        split_ifs at ht with htm
        · rw [← htm]
          exact Nat.le_zero.mpr (Finsupp.mapDomain_notin_range t (triEdge i j s) (fun ⟨w, hw⟩ ↦ hnot_in w hw))
        · exact absurd rfl ht
      rw [← hdeq] at hdeg_rhs
      have hinj : Function.Injective (triEdge i j) := triEdge_injective hij
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hcoeff_ne : (C (a (slot5 j i) * a (slot5 i j)) * rename (triEdge i j) (pderiv r₁ G0V)).coeff
          (Finsupp.mapDomain (triEdge i j) m) ≠ 0 := by
        rw [coeff_C_mul, MvPolynomial.coeff_rename_mapDomain (triEdge i j) hinj]
        exact mul_ne_zero hcij (mem_support_iff.mp hm)
      have hle := (monomial_le_degreeOf (triEdge i j s) (mem_support_iff.mpr hcoeff_ne)).trans hdeg_rhs.le
      rwa [mapDomain_apply_inj hinj] at hle
  -- Now `G0V` has `G0V.coeff 0 = 0` and all `pderiv r G0V = C (g r)`!
  let g (r : Fin 3) : K := G0V.coeff (Finsupp.single r 1)
  have hpd_G0V_eq (r : Fin 3) : pderiv r G0V = C (g r) := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp [g, coeff_pderiv]
    · obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have hpos : 0 < m s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
      rw [coeff_C, if_neg (Ne.symm hm0)]
      by_contra hne'
      have hle := monomial_le_degreeOf s (mem_support_iff.mpr hne')
      rw [hG0V_deg1 r s] at hle; omega
  have hG0V_c0 : G0V.coeff 0 = 0 := by
    have h1 := hdeg1 (Sum.inr q₀)
    have h2 : (pderiv (Sum.inr q₀) F).coeff 0 = F.coeff (Finsupp.single (Sum.inr q₀) 1) := by
      simp [coeff_pderiv]
    rw [h1, hpdW_eq q₀, hG0_eq, rename_rename, coeff_C_mul] at h2
    have hren0 : (rename (embed6 q₀ ∘ Sum.inl) G0V).coeff 0 = G0V.coeff 0 := by
      have hinj : Function.Injective (embed6 q₀ ∘ Sum.inl) := (embed6_injective q₀).comp Sum.inl_injective
      rw [show (0 : Var10 →₀ ℕ) = Finsupp.mapDomain (embed6 q₀ ∘ Sum.inl) 0 by simp,
        MvPolynomial.coeff_rename_mapDomain _ hinj]
    rw [hren0] at h2
    exact (mul_eq_zero.mp h2).resolve_left hq₀
  -- From `hm2_cond q₀`: `g 0 + g 1 + g 2 = 0`!
  have hg_sum : g 0 + g 1 + g 2 = 0 := by
    have hmc := hm2_cond q₀
    have hterm (e : Pair4) :
        F.coeff (Finsupp.single (Sum.inl e) 1 + Finsupp.single (Sum.inr q₀) 1) =
          (pderiv (Sum.inr q₀) F).coeff (Finsupp.single (Sum.inl e) 1) := by
      simp [coeff_pderiv]
    simp_rw [hterm, hpdW_eq q₀, hG0_eq, rename_rename, coeff_C_mul] at hmc
    rw [← Finset.mul_sum] at hmc
    have hsum0 : ∑ e : Pair4, (rename (embed6 q₀ ∘ Sum.inl) G0V).coeff (Finsupp.single (Sum.inl e) 1) = 0 :=
      (mul_eq_zero.mp hmc).resolve_left hq₀
    -- The 3 incident pairs give 0 (not in range), and the 3 non-incident pairs give `g 0, g 1, g 2`!
    have hinj : Function.Injective (embed6 q₀ ∘ Sum.inl) := (embed6_injective q₀).comp Sum.inl_injective
    let e0 : Pair4 := mkPair4 (q₀.succAbove 0) (q₀.succAbove 1) ((by decide : ∀ q' : Fin 4, q'.succAbove 0 ≠ q'.succAbove 1) q₀)
    let e1 : Pair4 := mkPair4 (q₀.succAbove 0) (q₀.succAbove 2) ((by decide : ∀ q' : Fin 4, q'.succAbove 0 ≠ q'.succAbove 2) q₀)
    let e2 : Pair4 := mkPair4 (q₀.succAbove 1) (q₀.succAbove 2) ((by decide : ∀ q' : Fin 4, q'.succAbove 1 ≠ q'.succAbove 2) q₀)
    have hdistinct : e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 :=
      (by decide : ∀ q' : Fin 4,
        let a0 := mkPair4 (q'.succAbove 0) (q'.succAbove 1) ((by decide : ∀ q'' : Fin 4, q''.succAbove 0 ≠ q''.succAbove 1) q')
        let a1 := mkPair4 (q'.succAbove 0) (q'.succAbove 2) ((by decide : ∀ q'' : Fin 4, q''.succAbove 0 ≠ q''.succAbove 2) q')
        let a2 := mkPair4 (q'.succAbove 1) (q'.succAbove 2) ((by decide : ∀ q'' : Fin 4, q''.succAbove 1 ≠ q''.succAbove 2) q')
        a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2) q₀
    have hsub : ({e0, e1, e2} : Finset Pair4) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub] at hsum0
    · rw [Finset.sum_insert (by simp [hdistinct.1, hdistinct.2.1]),
        Finset.sum_pair hdistinct.2.2] at hsum0
      have hc_r (r : Fin 3) :
          (rename (embed6 q₀ ∘ Sum.inl) G0V).coeff (Finsupp.single (embed6 q₀ (Sum.inl r)) 1) = g r := by
        rw [show Finsupp.single (embed6 q₀ (Sum.inl r)) 1 = Finsupp.mapDomain (embed6 q₀ ∘ Sum.inl) (Finsupp.single r 1) by
          rw [Finsupp.mapDomain_single]; rfl, MvPolynomial.coeff_rename_mapDomain _ hinj]
      have h0' : Sum.inl e0 = embed6 q₀ (Sum.inl 0) := rfl
      have h1' : Sum.inl e1 = embed6 q₀ (Sum.inl 1) := rfl
      have h2' : Sum.inl e2 = embed6 q₀ (Sum.inl 2) := rfl
      rw [h0', h1', h2', hc_r 0, hc_r 1, hc_r 2] at hsum0
      linear_combination hsum0
    · intro e _ he
      have hnot : ∀ r : Fin 3, embed6 q₀ (Sum.inl r) ≠ Sum.inl e := by
        intro r hr; apply he
        fin_cases r
        · have : e = e0 := Sum.inl.inj hr.symm; simp [this]
        · have : e = e1 := Sum.inl.inj hr.symm; simp [this]
        · have : e = e2 := Sum.inl.inj hr.symm; simp [this]
      rw [rename_eq_eval₂, G0V.as_sum, eval₂_sum, coeff_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hrm := rename_monomial (embed6 q₀ ∘ Sum.inl) s (G0V.coeff s)
      rw [rename_eq_eval₂] at hrm; rw [hrm, coeff_monomial]
      split_ifs with hsm
      · exfalso
        have h1 := congrArg (fun f : Var10 →₀ ℕ ↦ f (Sum.inl e)) hsm
        rw [Finsupp.single_eq_same] at h1
        have hnot' : Sum.inl e ∉ Set.range (embed6 q₀ ∘ Sum.inl) := fun ⟨r, hr⟩ ↦ hnot r hr
        rw [Finsupp.mapDomain_notin_range s (Sum.inl e) hnot'] at h1
        exact zero_ne_one h1
      · rfl
  -- Scalar disjoint-edge equation on `g`:
  have hg_disj {i j u v : Fin 5} (hij : i ≠ j) (huv : u ≠ v) (r₁ r₂ : Fin 3)
      (h1 : triEdge i j r₁ = mkEdge5 u v huv) (h2 : triEdge u v r₂ = mkEdge5 i j hij) :
      a (slot5 j i) * a (slot5 i j) * g r₁ = a (slot5 v u) * a (slot5 u v) * g r₂ := by
    have h := hdisj_eq hij huv r₁ r₂ h1 h2
    rw [hpd_G0V_eq r₁, hpd_G0V_eq r₂, rename_C, rename_C, ← map_mul, ← map_mul] at h
    exact MvPolynomial.C_injective Edge5 K h
  -- Instantiate the 8 disjoint-edge identities that kill `g 0 = g 2 = g 1 = 0` in 15 lines!
  have heq_01_23 : a 0 ^ 2 * g 0 = a 2 ^ 2 * g 0 := by
    have := hg_disj (i := 0) (j := 1) (u := 2) (v := 3) (by decide) (by decide) 0 0 (by decide) (by decide)
    simpa [show slot5 1 0 = 0 by decide, show slot5 0 1 = 0 by decide,
      show slot5 3 2 = 2 by decide, show slot5 2 3 = 2 by decide, sq] using this
  have heq_02_13 : a 0 * a 1 * g 0 = a 1 * a 2 * g 0 := by
    have := hg_disj (i := 0) (j := 2) (u := 1) (v := 3) (by decide) (by decide) 0 0 (by decide) (by decide)
    simpa [show slot5 2 0 = 0 by decide, show slot5 0 2 = 1 by decide,
      show slot5 3 1 = 1 by decide, show slot5 1 3 = 2 by decide] using this
  have heq_03_12 : a 0 * a 2 * g 0 = a 1 ^ 2 * g 0 := by
    have := hg_disj (i := 0) (j := 3) (u := 1) (v := 2) (by decide) (by decide) 0 0 (by decide) (by decide)
    simpa [show slot5 3 0 = 0 by decide, show slot5 0 3 = 2 by decide,
      show slot5 2 1 = 1 by decide, show slot5 1 2 = 1 by decide, sq] using this
  have heq_01_24 : a 0 ^ 2 * g 1 = a 2 * a 3 * g 0 := by
    have := hg_disj (i := 0) (j := 1) (u := 2) (v := 4) (by decide) (by decide) 1 0 (by decide) (by decide)
    simpa [show slot5 1 0 = 0 by decide, show slot5 0 1 = 0 by decide,
      show slot5 4 2 = 2 by decide, show slot5 2 4 = 3 by decide, sq] using this
  have heq_01_34 : a 0 ^ 2 * g 2 = a 3 ^ 2 * g 0 := by
    have := hg_disj (i := 0) (j := 1) (u := 3) (v := 4) (by decide) (by decide) 2 0 (by decide) (by decide)
    simpa [show slot5 1 0 = 0 by decide, show slot5 0 1 = 0 by decide,
      show slot5 4 3 = 3 by decide, show slot5 3 4 = 3 by decide, sq] using this
  have heq_04_12 : a 0 * a 3 * g 0 = a 1 ^ 2 * g 1 := by
    have := hg_disj (i := 0) (j := 4) (u := 1) (v := 2) (by decide) (by decide) 0 1 (by decide) (by decide)
    simpa [show slot5 4 0 = 0 by decide, show slot5 0 4 = 3 by decide,
      show slot5 2 1 = 1 by decide, show slot5 1 2 = 1 by decide, sq] using this
  have heq_12_34 : a 1 ^ 2 * g 2 = a 3 ^ 2 * g 2 := by
    have := hg_disj (i := 1) (j := 2) (u := 3) (v := 4) (by decide) (by decide) 2 2 (by decide) (by decide)
    simpa [show slot5 2 1 = 1 by decide, show slot5 1 2 = 1 by decide,
      show slot5 4 3 = 3 by decide, show slot5 3 4 = 3 by decide, sq] using this
  have heq_13_24 : a 1 * a 2 * g 2 = a 2 * a 3 * g 2 := by
    have := hg_disj (i := 1) (j := 3) (u := 2) (v := 4) (by decide) (by decide) 2 2 (by decide) (by decide)
    simpa [show slot5 3 1 = 1 by decide, show slot5 1 3 = 2 by decide,
      show slot5 4 2 = 2 by decide, show slot5 2 4 = 3 by decide] using this
  have heq_14_23 : a 1 * a 3 * g 2 = a 2 ^ 2 * g 2 := by
    have := hg_disj (i := 1) (j := 4) (u := 2) (v := 3) (by decide) (by decide) 2 2 (by decide) (by decide)
    simpa [show slot5 4 1 = 1 by decide, show slot5 1 4 = 3 by decide,
      show slot5 3 2 = 2 by decide, show slot5 2 3 = 2 by decide, sq] using this
  have hg0 : g 0 = 0 := by
    by_contra hg0ne
    have hsq02 : (a 0 - a 2) * (a 0 + a 2) = 0 := by
      have h1 : ((a 0 - a 2) * (a 0 + a 2)) * g 0 = 0 := by linear_combination heq_01_23
      exact (mul_eq_zero.mp h1).resolve_right hg0ne
    have h12' : a 1 * (a 0 - a 2) = 0 := by
      have h1 : (a 1 * (a 0 - a 2)) * g 0 = 0 := by linear_combination heq_02_13
      exact (mul_eq_zero.mp h1).resolve_right hg0ne
    have h021 : a 0 * a 2 - a 1 ^ 2 = 0 := by
      have h1 : (a 0 * a 2 - a 1 ^ 2) * g 0 = 0 := by linear_combination heq_03_12
      exact (mul_eq_zero.mp h1).resolve_right hg0ne
    have ha2eq : a 2 = a 0 := by
      rcases mul_eq_zero.mp hsq02 with hm | hp
      · linear_combination -hm
      · by_cases h0z : a 0 = 0
        · linear_combination hp - 2 * h0z
        · have hne02 : a 0 - a 2 ≠ 0 := by
            intro heq; have h2a : (2 : K) * a 0 = 0 := by linear_combination hp + heq
            exact mul_ne_zero two_ne_zero h0z h2a
          have ha1z : a 1 = 0 := (mul_eq_zero.mp h12').resolve_right hne02
          have ha0sq : -(a 0 ^ 2) = 0 := by linear_combination h021 - a 0 * hp + a 1 * ha1z
          exact absurd (sq_eq_zero_iff.mp (neg_eq_zero.mp ha0sq)) h0z
    have ha0ne : a 0 ≠ 0 := by
      intro h0z
      have ha2z : a 2 = 0 := by rw [ha2eq, h0z]
      have ha1z : a 1 = 0 := sq_eq_zero_iff.mp (by linear_combination -h021 + a 2 * h0z)
      have ha3z : a 3 = 0 := by linear_combination hsum4 - h0z - ha1z - ha2z
      fin_cases q₀ <;> simp_all
    have h1sq : (a 1 - a 0) * (a 1 + a 0) = 0 := by linear_combination -h021 + a 0 * ha2eq
    rcases mul_eq_zero.mp h1sq with h1p | h1m
    · have ha1eq : a 1 = a 0 := by linear_combination h1p
      have ha3eq : a 3 = -3 * a 0 := by linear_combination hsum4 - ha1eq - ha2eq
      have hg1' : a 0 ^ 2 * g 1 = -3 * a 0 ^ 2 * g 0 := by
        rw [ha2eq, ha3eq] at heq_01_24; linear_combination heq_01_24
      have hg2' : a 0 ^ 2 * g 2 = 9 * a 0 ^ 2 * g 0 := by
        rw [ha3eq] at heq_01_34; linear_combination heq_01_34
      have h7' : (7 : K) * a 0 ^ 2 * g 0 = 0 := by linear_combination a 0 ^ 2 * hg_sum - hg1' - hg2'
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha0ne)) hg0ne h7'
    · have ha1eq : a 1 = -a 0 := by linear_combination h1m
      have ha3eq : a 3 = -a 0 := by linear_combination hsum4 - ha1eq - ha2eq
      have hg1' : a 0 ^ 2 * g 1 = -a 0 ^ 2 * g 0 := by
        rw [ha2eq, ha3eq] at heq_01_24; linear_combination heq_01_24
      have hg2' : a 0 ^ 2 * g 2 = a 0 ^ 2 * g 0 := by
        rw [ha3eq] at heq_01_34; linear_combination heq_01_34
      have h1' : a 0 ^ 2 * g 0 = 0 := by linear_combination a 0 ^ 2 * hg_sum - hg1' - hg2'
      exact mul_ne_zero (pow_ne_zero 2 ha0ne) hg0ne h1'
  have hg2 : g 2 = 0 := by
    by_contra hg2ne
    have hsq13 : (a 1 - a 3) * (a 1 + a 3) = 0 := by
      have h1 : ((a 1 - a 3) * (a 1 + a 3)) * g 2 = 0 := by linear_combination heq_12_34
      exact (mul_eq_zero.mp h1).resolve_right hg2ne
    have h23' : a 2 * (a 1 - a 3) = 0 := by
      have h1 : (a 2 * (a 1 - a 3)) * g 2 = 0 := by linear_combination heq_13_24
      exact (mul_eq_zero.mp h1).resolve_right hg2ne
    have h132 : a 1 * a 3 - a 2 ^ 2 = 0 := by
      have h1 : (a 1 * a 3 - a 2 ^ 2) * g 2 = 0 := by linear_combination heq_14_23
      exact (mul_eq_zero.mp h1).resolve_right hg2ne
    have ha3eq : a 3 = a 1 := by
      rcases mul_eq_zero.mp hsq13 with hm | hp
      · linear_combination -hm
      · by_cases h1z : a 1 = 0
        · linear_combination hp - 2 * h1z
        · have hne13 : a 1 - a 3 ≠ 0 := by
            intro heq; have h2a : (2 : K) * a 1 = 0 := by linear_combination hp + heq
            exact mul_ne_zero two_ne_zero h1z h2a
          have ha2z : a 2 = 0 := (mul_eq_zero.mp h23').resolve_right hne13
          have ha1sq : -(a 1 ^ 2) = 0 := by linear_combination h132 - a 1 * hp + a 2 * ha2z
          exact absurd (sq_eq_zero_iff.mp (neg_eq_zero.mp ha1sq)) h1z
    have ha1ne : a 1 ≠ 0 := by
      intro h1z
      have ha3z : a 3 = 0 := by rw [ha3eq, h1z]
      have ha2z : a 2 = 0 := sq_eq_zero_iff.mp (by linear_combination -h132 + a 3 * h1z)
      have ha0z : a 0 = 0 := by linear_combination hsum4 - h1z - ha2z - ha3z
      fin_cases q₀ <;> simp_all
    rw [hg0, mul_zero] at heq_04_12
    have hg1 : g 1 = 0 := (mul_eq_zero.mp heq_04_12.symm).resolve_left (pow_ne_zero 2 ha1ne)
    exact hg2ne (by linear_combination hg_sum - hg0 - hg1)
  have hg1 : g 1 = 0 := by linear_combination hg_sum - hg0 - hg2
  -- Therefore `G0V = 0`, `G₀ = 0`, `∀ q, F.degreeOf (Sum.inr q) = 0`, and `pure_V_invariant_eq_zero` kills `F = 0`!
  have hG0V_zero : G0V = 0 := by
    have hpd0 (r : Fin 3) : pderiv r G0V = 0 := by
      rw [hpd_G0V_eq r]; fin_cases r <;> simp [hg0, hg1, hg2]
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simpa using hG0V_c0
    · obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have hpos : 0 < m r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
      rw [AddMonoidAlgebra.coeff_zero]
      by_contra hne'
      have hle := monomial_le_degreeOf r (mem_support_iff.mpr hne')
      rw [degreeOf_eq_zero_of_pderiv_eq_zero (hpd0 r)] at hle; omega
  have hnoW (q : Fin 4) : F.degreeOf (Sum.inr q) = 0 := by
    refine degreeOf_eq_zero_of_pderiv_eq_zero ?_
    rw [hpdW_eq q, hG0_eq, hG0V_zero, map_zero, map_zero, mul_zero]
  exact pure_V_invariant_eq_zero (upperLinMap a) (fun _ _ ↦ rfl) hF0 hnoW hinv

end K3Lin

end K5EdgeAlgebra

/-! ## 4. Layer 3 Peel (`layer3_peel_P1` and `layer3_peel_P2`) -/

section Layer3Peel

variable {K : Type*} [Field K]

/-- The unique `false` coordinate of a weight-3 vertex `v : Vertex 4`. -/
def missCoord4 (v : Vertex 4) : Fin 4 :=
  if v 0 = false then 0 else if v 1 = false then 1 else if v 2 = false then 2 else 3

theorem missCoord4_lagW3 (q : Fin 4) : missCoord4 (lagW3 q) = q := by
  revert q; decide

theorem lagW3_missCoord4 {v : Vertex 4} (hv : weight v = 3) : lagW3 (missCoord4 v) = v := by
  revert v hv; decide

/-- The canonical `Pair4` of the two `false` coordinates of a weight-2 vertex `v : Vertex 4`. -/
def vertexToPair4 (v : Vertex 4) : Pair4 :=
  if v 0 = false ∧ v 1 = false then ⟨(0, 1), by decide⟩
  else if v 0 = false ∧ v 2 = false then ⟨(0, 2), by decide⟩
  else if v 0 = false ∧ v 3 = false then ⟨(0, 3), by decide⟩
  else if v 1 = false ∧ v 2 = false then ⟨(1, 2), by decide⟩
  else if v 1 = false ∧ v 3 = false then ⟨(1, 3), by decide⟩
  else ⟨(2, 3), by decide⟩

theorem vertexToPair4_pair4ToVertex (e : Pair4) : vertexToPair4 (pair4ToVertex e) = e := by
  revert e; decide

theorem pair4ToVertex_vertexToPair4 {v : Vertex 4} (hv : weight v = 2) :
    pair4ToVertex (vertexToPair4 v) = v := by
  revert v hv; decide

/-- The canonical `Edge5` of the two `false` coordinates of a weight-3 `InitialVertex 4`. -/
def initToEdge5 (M : Cube.InitialVertex 4) : Edge5 :=
  if M.val 0 = false ∧ M.val 1 = false then ⟨(0, 1), by decide⟩
  else if M.val 0 = false ∧ M.val 2 = false then ⟨(0, 2), by decide⟩
  else if M.val 0 = false ∧ M.val 3 = false then ⟨(0, 3), by decide⟩
  else if M.val 0 = false ∧ M.val 4 = false then ⟨(0, 4), by decide⟩
  else if M.val 1 = false ∧ M.val 2 = false then ⟨(1, 2), by decide⟩
  else if M.val 1 = false ∧ M.val 3 = false then ⟨(1, 3), by decide⟩
  else if M.val 1 = false ∧ M.val 4 = false then ⟨(1, 4), by decide⟩
  else if M.val 2 = false ∧ M.val 3 = false then ⟨(2, 3), by decide⟩
  else if M.val 2 = false ∧ M.val 4 = false then ⟨(2, 4), by decide⟩
  else ⟨(3, 4), by decide⟩

theorem initToEdge5_edge5ToInit (ed : Edge5) : initToEdge5 (edge5ToInit ed) = ed := by
  revert ed; decide

theorem edge5ToInit_initToEdge5 {M : Cube.InitialVertex 4} (h3 : weight M.val = 3) :
    edge5ToInit (initToEdge5 M) = M := by
  obtain ⟨v, hv⟩ := M
  suffices ∀ (v : Vertex 5) (hv : weight v < 4), weight v = 3 →
      (edge5ToInit (initToEdge5 ⟨v, hv⟩)).val = v from Subtype.ext (this v hv h3)
  decide

/-- 4-cube profile `(x₀, x₁, w₂, w₃, 0)` with arbitrary weight-2 values `w₂ : Pair4 → K`
and arbitrary weight-3 values `w₃ : Fin 4 → K`. -/
def prof01w2w3 (x₀ x₁ : K) (w₂ : Pair4 → K) (w₃ : Fin 4 → K) (v : Vertex 4) : K :=
  if weight v = 0 then x₀
  else if weight v = 1 then x₁
  else if weight v = 2 then w₂ (vertexToPair4 v)
  else if weight v = 3 then w₃ (missCoord4 v)
  else 0

/-- 4-cube profile `(x₀, x₁, x₂, w₃, 0)` with constant layers `0, 1, 2` and free weight-3 values `w₃`. -/
def prof012w (x₀ x₁ x₂ : K) (w₃ : Fin 4 → K) : Vertex 4 → K :=
  prof01w2w3 x₀ x₁ (fun _ ↦ x₂) w₃

/-- 4-cube profile `(x₀, x₁, w₂, 0, 0)` with constant layers `0, 1`, free weight-2 values `w₂`,
and zero weight-3/weight-4 layers. -/
def prof01w2 (x₀ x₁ : K) (w₂ : Pair4 → K) : Vertex 4 → K :=
  prof01w2w3 x₀ x₁ w₂ (fun _ ↦ 0)

/-- The 4-variable shifted weight-3 polynomial `B_top(x 0, x 1, x 2, x 3 + u)`. -/
def shiftGX (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  eval₂ C (fun v ↦
    if weight v = 0 then C (x 0)
    else if weight v = 1 then C (x 1)
    else if weight v = 2 then C (x 2)
    else if weight v = 3 then C (x 3) + X (missCoord4 v)
    else 0) (killVarBT top4V Q)

/-- The 10-variable shifted upper-face polynomial `B_top(x 1, x 2, x 3 + V, W)`. -/
def shiftFY (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial Var10 K :=
  eval₂ C (fun v ↦
    if weight v = 0 then C (x 1)
    else if weight v = 1 then C (x 2)
    else if weight v = 2 then C (x 3) + X (Sum.inl (vertexToPair4 v))
    else if weight v = 3 then X (Sum.inr (missCoord4 v))
    else 0) (killVarBT top4V Q)

/-- Weighted homogeneous part of degree `D` of a polynomial `F : MvPolynomial σ K`. -/
def wHomogPart {σ : Type*} (wt : σ → ℕ) (D : ℕ) (F : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ F.support.filter (fun m ↦ m.sum (fun v e ↦ wt v * e) = D), monomial m (F.coeff m)

private theorem coeff_wHomogPart {σ : Type*} (wt : σ → ℕ) (D : ℕ) (F : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (wHomogPart wt D F).coeff m = if m.sum (fun v e ↦ wt v * e) = D then F.coeff m else 0 := by
  classical
  unfold wHomogPart
  rw [coeff_sum]
  by_cases hm : m.sum (fun v e ↦ wt v * e) = D
  · rw [ite_eq_left hm]
    by_cases hms : m ∈ F.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro s _ hsm; rw [coeff_monomial, ite_eq_right hsm]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hms, hm⟩) h
    · have h0 : F.coeff m = 0 := Classical.not_not.mp (by simpa [mem_support_iff] using hms)
      rw [h0]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsm : s ≠ m := fun h ↦ hms (h ▸ (Finset.mem_filter.mp hs).1)
      rw [coeff_monomial, ite_eq_right hsm]
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsm : s ≠ m := fun h ↦ hm (h ▸ (Finset.mem_filter.mp hs).2)
    rw [coeff_monomial, ite_eq_right hsm]

private theorem isMA_wHomogPart {σ : Type*} (wt : σ → ℕ) (D : ℕ) {F : MvPolynomial σ K} (hMA : IsMA F) :
    IsMA (wHomogPart wt D F) := by
  classical
  intro v
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_wHomogPart] at hne
  split_ifs at hne with h
  · exact (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans (hMA v)
  · exact absurd rfl hne

private theorem wdeg_wHomogPart_le {σ : Type*} (wt : σ → ℕ) (D : ℕ) (F : MvPolynomial σ K) :
    wdeg wt (wHomogPart wt D F) ≤ D := by
  classical
  unfold wdeg
  refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_wHomogPart] at hne
  split_ifs at hne with h
  · exact le_of_eq h
  · exact absurd rfl hne

/-- Universal power-series leading-order extractor:
if every monomial `m ∈ F.support` has weighted degree `≥ D` and every `f v` vanishes below
order `wt v`, then `eval₂ PowerSeries.C f F` vanishes below order `D` and its `X^D`-coefficient
is `eval (fun v ↦ coeff (wt v) (f v)) (wHomogPart wt D F)`! -/
private theorem coeff_eval₂_PS_of_min_wdeg {σ : Type*} (wt : σ → ℕ) (D : ℕ)
    (F : MvPolynomial σ K) (hmin : ∀ m ∈ F.support, D ≤ m.sum (fun v e ↦ wt v * e))
    (f : σ → PowerSeries K) (hf : ∀ v k, k < wt v → PowerSeries.coeff k (f v) = 0) :
    (∀ k < D, PowerSeries.coeff k (eval₂ PowerSeries.C f F) = 0) ∧
    PowerSeries.coeff D (eval₂ PowerSeries.C f F) =
      MvPolynomial.eval (fun v ↦ PowerSeries.coeff (wt v) (f v)) (wHomogPart wt D F) := by
  classical
  -- Helper on a single monomial `s.prod (fun v e ↦ f v ^ e)`:
  have hpow_vanish (v : σ) (e : ℕ) :
      (∀ k < wt v * e, PowerSeries.coeff k (f v ^ e) = 0) ∧
      PowerSeries.coeff (wt v * e) (f v ^ e) = (PowerSeries.coeff (wt v) (f v)) ^ e := by
    induction e with
    | zero =>
      refine ⟨fun k hk ↦ by omega, ?_⟩
      simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      have hmul_zero (k : ℕ) (hk : k < wt v * (n + 1)) : PowerSeries.coeff k (f v ^ n * f v) = 0 := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < wt v * n
        · rw [ih.1 ab.1 h1, zero_mul]
        · have h2 : ab.2 < wt v := by nlinarith
          rw [hf v ab.2 h2, mul_zero]
      refine ⟨hmul_zero, ?_⟩
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (wt v * n, wt v)]
      · rw [ih.2]
      · intro ab hab hne
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < wt v * n
        · rw [ih.1 ab.1 h1, zero_mul]
        · have h2 : ab.2 < wt v := by
            by_contra hge
            have h1eq : ab.1 = wt v * n := by nlinarith
            have h2eq : ab.2 = wt v := by nlinarith
            exact hne (Prod.ext h1eq h2eq)
          rw [hf v ab.2 h2, mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by ring)) h
  have hprod_vanish (s : Finset σ) (m : σ →₀ ℕ) :
      (∀ k < ∑ v ∈ s, wt v * m v, PowerSeries.coeff k (∏ v ∈ s, f v ^ m v) = 0) ∧
      PowerSeries.coeff (∑ v ∈ s, wt v * m v) (∏ v ∈ s, f v ^ m v) =
        ∏ v ∈ s, (PowerSeries.coeff (wt v) (f v)) ^ m v := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun k hk ↦ by simp at hk, by simp⟩
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < wt a * m a
        · rw [(hpow_vanish a (m a)).1 ab.1 h1, zero_mul]
        · have h2 : ab.2 < ∑ v ∈ t, wt v * m v := by omega
          rw [ih.1 ab.2 h2, mul_zero]
      · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (wt a * m a, ∑ v ∈ t, wt v * m v)]
        · rw [(hpow_vanish a (m a)).2, ih.2]
        · intro ab hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases h1 : ab.1 < wt a * m a
          · rw [(hpow_vanish a (m a)).1 ab.1 h1, zero_mul]
          · have h2 : ab.2 < ∑ v ∈ t, wt v * m v := by
              by_contra hge
              have h1eq : ab.1 = wt a * m a := by omega
              have h2eq : ab.2 = ∑ v ∈ t, wt v * m v := by omega
              exact hne (Prod.ext h1eq h2eq)
            rw [ih.1 ab.2 h2, mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by rfl)) h
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · conv_lhs => rw [F.as_sum, eval₂_sum]
    rw [map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [eval₂_monomial, PowerSeries.coeff_C_mul]
    have hlt : k < ∑ v ∈ m.support, wt v * m v := lt_of_lt_of_le hk (hmin m hm)
    rw [Finsupp.prod, (hprod_vanish m.support m).1 k hlt, mul_zero]
  · conv_lhs => rw [F.as_sum, eval₂_sum]
    rw [map_sum]
    unfold wHomogPart
    rw [map_sum, ← Finset.sum_subset (Finset.filter_subset (fun m ↦ m.sum (fun v e ↦ wt v * e) = D) F.support)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hDm : m.sum (fun v e ↦ wt v * e) = D := (Finset.mem_filter.mp hm).2
      rw [eval₂_monomial, PowerSeries.coeff_C_mul, eval_monomial]
      congr 1
      rw [Finsupp.prod, Finsupp.prod, ← hDm]
      exact (hprod_vanish m.support m).2
    · intro m hm hnf
      have hne : m.sum (fun v e ↦ wt v * e) ≠ D := fun h ↦ hnf (Finset.mem_filter.mpr ⟨hm, h⟩)
      have hgt : D < ∑ v ∈ m.support, wt v * m v := lt_of_le_of_ne (hmin m hm) (Ne.symm hne)
      rw [eval₂_monomial, PowerSeries.coeff_C_mul, Finsupp.prod, (hprod_vanish m.support m).1 D hgt, mul_zero]

/-- The Layer-3 formal perturbation curve `u_e(M) = e(initToEdge5 M) * X` on weight-3 vertices,
and `0` on weight `≤ 2` vertices. -/
def edge3Curve (e : Edge5 → K) (M : Cube.InitialVertex 4) : PowerSeries K :=
  if weight M.val = 3 then PowerSeries.C (e (initToEdge5 M)) * PowerSeries.X else 0

private theorem coeff_zero_edge3Curve (e : Edge5 → K) (M : Cube.InitialVertex 4) :
    PowerSeries.coeff 0 (edge3Curve e M) = 0 := by
  unfold edge3Curve; split_ifs <;> simp

private theorem coeff_one_edge3Curve_edge5 (e : Edge5 → K) (ed : Edge5) :
    PowerSeries.coeff 1 (edge3Curve e (edge5ToInit ed)) = e ed := by
  have h3 : weight (edge5ToInit ed).val = 3 := by revert ed; decide
  simp [edge3Curve, h3, initToEdge5_edge5ToInit]

private theorem isMA_killVarBT_top4V {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    IsMultiAffine (killVarBT top4V Q) := by
  classical
  intro v
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_killVarBT] at hne
  split_ifs at hne with h
  · exact (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans (hMA v)
  · exact absurd rfl hne

private theorem eval_shiftGX (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (u : Fin 4 → K) :
    MvPolynomial.eval u (shiftGX Q x) =
      MvPolynomial.eval (prof012w (x 0) (x 1) (x 2) (fun q ↦ x 3 + u q)) (killVarBT top4V Q) := by
  unfold shiftGX prof012w prof01w2w3
  rw [eval_eval₂]
  have hid : (MvPolynomial.eval u).comp C = RingHom.id K := by ext a; simp
  rw [hid]
  change MvPolynomial.eval _ (killVarBT top4V Q) = _
  refine congrArg (fun f ↦ MvPolynomial.eval f (killVarBT top4V Q)) (funext fun v ↦ ?_)
  split_ifs <;> simp

private theorem eval_shiftFY (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : Var10 → K) :
    MvPolynomial.eval f (shiftFY Q x) =
      MvPolynomial.eval (prof01w2w3 (x 1) (x 2) (fun e ↦ x 3 + f (Sum.inl e)) (fun q ↦ f (Sum.inr q)))
        (killVarBT top4V Q) := by
  unfold shiftFY prof01w2w3
  rw [eval_eval₂]
  have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext a; simp
  rw [hid]
  change MvPolynomial.eval _ (killVarBT top4V Q) = _
  refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
  split_ifs <;> simp

private theorem isMA_shiftGX {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftGX Q x) := by
  intro q
  -- `shiftGX Q x` only uses `X q` in the single variable `v = lagW3 q`!
  have hdeg_eval : ∀ (P : MvPolynomial (Vertex 4) K),
      (eval₂ C (fun v ↦
        if weight v = 0 then C (x 0)
        else if weight v = 1 then C (x 1)
        else if weight v = 2 then C (x 2)
        else if weight v = 3 then C (x 3) + X (missCoord4 v)
        else 0) P).degreeOf q ≤ P.degreeOf (lagW3 q) := by
    intro P
    classical
    conv_lhs => rw [P.as_sum, eval₂_sum]
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hmne := mem_support_iff.mp hm
    rw [coeff_sum] at hmne
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
    have hle_mon : m q ≤ (eval₂ C (fun v ↦
        if weight v = 0 then C (x 0)
        else if weight v = 1 then C (x 1)
        else if weight v = 2 then C (x 2)
        else if weight v = 3 then C (x 3) + X (missCoord4 v)
        else 0) (monomial s (P.coeff s))).degreeOf q :=
      monomial_le_degreeOf q (mem_support_iff.mpr hcs)
    refine hle_mon.trans ?_
    rw [eval₂_monomial]
    refine (degreeOf_mul_le q _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    have hprod_le : ∀ (t : Finset (Vertex 4)),
        (∏ v ∈ t, (if weight v = 0 then C (x 0)
          else if weight v = 1 then C (x 1)
          else if weight v = 2 then C (x 2)
          else if weight v = 3 then C (x 3) + X (missCoord4 v)
          else 0) ^ s v).degreeOf q ≤ ∑ v ∈ t, if v = lagW3 q then s v else 0 := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine (degreeOf_mul_le q _ _).trans (add_le_add ?_ ih)
        have hbase : ((if weight a = 0 then C (x 0)
            else if weight a = 1 then C (x 1)
            else if weight a = 2 then C (x 2)
            else if weight a = 3 then C (x 3) + X (missCoord4 a)
            else (0 : MvPolynomial (Fin 4) K))).degreeOf q ≤ if a = lagW3 q then 1 else 0 := by
          by_cases h0 : weight a = 0
          · rw [ite_eq_left h0, degreeOf_C]; exact Nat.zero_le _
          · rw [ite_eq_right h0]
            by_cases h1 : weight a = 1
            · rw [ite_eq_left h1, degreeOf_C]; exact Nat.zero_le _
            · rw [ite_eq_right h1]
              by_cases h2 : weight a = 2
              · rw [ite_eq_left h2, degreeOf_C]; exact Nat.zero_le _
              · rw [ite_eq_right h2]
                by_cases h3 : weight a = 3
                · rw [ite_eq_left h3]
                  by_cases haq : a = lagW3 q
                  · subst haq
                    rw [ite_eq_left rfl, missCoord4_lagW3]
                    exact (degreeOf_add_le q _ _).trans (max_le (by simp) (by simp [degreeOf_X]))
                  · rw [ite_eq_right haq]
                    have hne : missCoord4 a ≠ q := fun h ↦ haq (by rw [← lagW3_missCoord4 h3, h])
                    exact (degreeOf_add_le q _ _).trans (max_le (by simp) (by simp [degreeOf_X, hne.symm]))
                · rw [ite_eq_right h3, degreeOf_zero]; exact Nat.zero_le _
        have hpow : ∀ n : ℕ, ∀ (R : MvPolynomial (Fin 4) K), (R ^ n).degreeOf q ≤ n * R.degreeOf q := by
          intro n R; induction n with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ]
            refine (degreeOf_mul_le q _ _).trans ?_
            have := add_le_add ihk (le_refl (R.degreeOf q)); nlinarith
        refine (hpow (s a) _).trans ?_
        have := Nat.mul_le_mul_left (s a) hbase
        split_ifs at this ⊢ <;> omega
    refine (hprod_le s.support).trans ?_
    have hsum_le : (∑ v ∈ s.support, if v = lagW3 q then s v else 0) ≤ s (lagW3 q) := by
      by_cases hmem : lagW3 q ∈ s.support
      · rw [Finset.sum_eq_single (lagW3 q)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero (fun b hb ↦ by rw [ite_eq_right (fun h ↦ hmem (by subst h; exact hb))])]
        exact Nat.zero_le _
    exact hsum_le.trans (monomial_le_degreeOf (lagW3 q) hs)
  exact (hdeg_eval (killVarBT top4V Q)).trans (isMA_killVarBT_top4V hMA (lagW3 q))

private theorem isMA_shiftFY {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftFY Q x) := by
  intro u
  let v₀ : Vertex 4 := match u with | Sum.inl e => pair4ToVertex e | Sum.inr q => lagW3 q
  have hdeg_eval : ∀ (P : MvPolynomial (Vertex 4) K),
      (eval₂ C (fun v ↦
        if weight v = 0 then C (x 1)
        else if weight v = 1 then C (x 2)
        else if weight v = 2 then C (x 3) + X (Sum.inl (vertexToPair4 v))
        else if weight v = 3 then X (Sum.inr (missCoord4 v))
        else 0) P).degreeOf u ≤ P.degreeOf v₀ := by
    intro P
    classical
    conv_lhs => rw [P.as_sum, eval₂_sum]
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hmne := mem_support_iff.mp hm
    rw [coeff_sum] at hmne
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
    refine (monomial_le_degreeOf u (mem_support_iff.mpr hcs)).trans ?_
    rw [eval₂_monomial]
    refine (degreeOf_mul_le u _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    have hprod_le : ∀ (t : Finset (Vertex 4)),
        (∏ v ∈ t, (if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2)
          else if weight v = 2 then C (x 3) + X (Sum.inl (vertexToPair4 v))
          else if weight v = 3 then X (Sum.inr (missCoord4 v))
          else 0) ^ s v).degreeOf u ≤ ∑ v ∈ t, if v = v₀ then s v else 0 := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert a w ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine (degreeOf_mul_le u _ _).trans (add_le_add ?_ ih)
        have hbase : ((if weight a = 0 then C (x 1)
            else if weight a = 1 then C (x 2)
            else if weight a = 2 then C (x 3) + X (Sum.inl (vertexToPair4 a))
            else if weight a = 3 then X (Sum.inr (missCoord4 a))
            else (0 : MvPolynomial Var10 K))).degreeOf u ≤ if a = v₀ then 1 else 0 := by
          by_cases h0 : weight a = 0
          · rw [ite_eq_left h0, degreeOf_C]; exact Nat.zero_le _
          · rw [ite_eq_right h0]
            by_cases h1 : weight a = 1
            · rw [ite_eq_left h1, degreeOf_C]; exact Nat.zero_le _
            · rw [ite_eq_right h1]
              by_cases h2 : weight a = 2
              · rw [ite_eq_left h2]
                cases u with
                | inl e =>
                  by_cases hae : a = pair4ToVertex e
                  · rw [ite_eq_left hae]; subst hae
                    rw [vertexToPair4_pair4ToVertex]
                    exact (degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X]))
                  · rw [ite_eq_right hae]
                    have hne : (Sum.inl (vertexToPair4 a) : Var10) ≠ Sum.inl e := fun h ↦
                      hae (by rw [← pair4ToVertex_vertexToPair4 h2, Sum.inl.inj h])
                    exact (degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X, hne.symm]))
                | inr q =>
                  have hae : a ≠ lagW3 q := fun h ↦ by
                    have := congrArg weight h
                    rw [h2, (by decide : ∀ q' : Fin 4, weight (lagW3 q') = 3) q] at this; omega
                  rw [ite_eq_right hae]
                  exact (degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X]))
              · rw [ite_eq_right h2]
                by_cases h3 : weight a = 3
                · rw [ite_eq_left h3]
                  cases u with
                  | inl e =>
                    have hae : a ≠ pair4ToVertex e := fun h ↦ by
                      have := congrArg weight h; rw [h3, weight_pair4ToVertex] at this; omega
                    rw [ite_eq_right hae]; simp [degreeOf_X]
                  | inr q =>
                    by_cases haq : a = lagW3 q
                    · rw [ite_eq_left haq]; subst haq; rw [missCoord4_lagW3]; simp [degreeOf_X]
                    · rw [ite_eq_right haq]
                      have hne : (Sum.inr (missCoord4 a) : Var10) ≠ Sum.inr q := fun h ↦
                        haq (by rw [← lagW3_missCoord4 h3, Sum.inr.inj h])
                      simp [degreeOf_X, hne.symm]
                · rw [ite_eq_right h3, degreeOf_zero]; exact Nat.zero_le _
        have hpow : ∀ n : ℕ, ∀ (R : MvPolynomial Var10 K), (R ^ n).degreeOf u ≤ n * R.degreeOf u := by
          intro n R; induction n with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ]
            refine (degreeOf_mul_le u _ _).trans ?_
            have := add_le_add ihk (le_refl (R.degreeOf u)); nlinarith
        refine (hpow (s a) _).trans ?_
        have := Nat.mul_le_mul_left (s a) hbase
        split_ifs at this ⊢ <;> omega
    refine (hprod_le s.support).trans ?_
    have hsum_le : (∑ v ∈ s.support, if v = v₀ then s v else 0) ≤ s v₀ := by
      by_cases hmem : v₀ ∈ s.support
      · rw [Finset.sum_eq_single v₀]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero (fun b hb ↦ by rw [ite_eq_right (fun h ↦ hmem (by subst h; exact hb))])]
        exact Nat.zero_le _
    exact hsum_le.trans (monomial_le_degreeOf v₀ hs)
  exact (hdeg_eval (killVarBT top4V Q)).trans (isMA_killVarBT_top4V hMA v₀)

private theorem pderiv_shiftGX (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (q : Fin 4) :
    pderiv q (shiftGX Q x) = shiftGX (pderiv (lagW3 q) Q) x := by
  -- Both sides evaluate `pderiv (lagW3 q) (killVarBT top4V Q)` under the same map!
  have hcomm : pderiv (lagW3 q) (killVarBT top4V Q) = killVarBT top4V (pderiv (lagW3 q) Q) := by
    have hne : top4V ≠ lagW3 q := by revert q; decide
    ext m
    rw [coeff_pderiv, coeff_killVarBT, coeff_killVarBT, coeff_pderiv]
    have hval : (m + Finsupp.single (lagW3 q) 1 : Vertex 4 →₀ ℕ) top4V = m top4V := by
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
    rw [hval]; split_ifs <;> simp
  unfold shiftGX
  rw [← hcomm, pderiv_eval₂_C, Finset.sum_eq_single (lagW3 q)]
  · have hw3 : weight (lagW3 q) = 3 := (by decide : ∀ q' : Fin 4, weight (lagW3 q') = 3) q
    simp [hw3, missCoord4_lagW3]
  · intro v _ hv
    split_ifs with h0 h1 h2 h3
    · simp
    · simp
    · simp
    · have hne : q ≠ missCoord4 v := fun h ↦ hv (by rw [← lagW3_missCoord4 h3, ← h])
      simp [pderiv_X_of_ne hne]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pderiv_shiftFY_inl (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (e : Pair4) :
    pderiv (Sum.inl e) (shiftFY Q x) = shiftFY (pderiv (pair4ToVertex e) Q) x := by
  have hcomm : pderiv (pair4ToVertex e) (killVarBT top4V Q) = killVarBT top4V (pderiv (pair4ToVertex e) Q) := by
    have hne : top4V ≠ pair4ToVertex e := by revert e; decide
    ext m
    rw [coeff_pderiv, coeff_killVarBT, coeff_killVarBT, coeff_pderiv]
    have hval : (m + Finsupp.single (pair4ToVertex e) 1 : Vertex 4 →₀ ℕ) top4V = m top4V := by
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
    rw [hval]; split_ifs <;> simp
  unfold shiftFY
  rw [← hcomm, pderiv_eval₂_C, Finset.sum_eq_single (pair4ToVertex e)]
  · simp [weight_pair4ToVertex, vertexToPair4_pair4ToVertex, pderiv_X_self]
  · intro v _ hv
    split_ifs with h0 h1 h2 h3
    · simp
    · simp
    · have hne : (Sum.inl e : Var10) ≠ Sum.inl (vertexToPair4 v) := fun h ↦
        hv (by rw [← pair4ToVertex_vertexToPair4 h2, ← Sum.inl.inj h])
      simp [pderiv_X_of_ne hne]
    · simp [pderiv_X_of_ne Sum.inl_ne_inr]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pderiv_shiftFY_inr (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (q : Fin 4) :
    pderiv (Sum.inr q) (shiftFY Q x) = shiftFY (pderiv (lagW3 q) Q) x := by
  have hcomm : pderiv (lagW3 q) (killVarBT top4V Q) = killVarBT top4V (pderiv (lagW3 q) Q) := by
    have hne : top4V ≠ lagW3 q := by revert q; decide
    ext m
    rw [coeff_pderiv, coeff_killVarBT, coeff_killVarBT, coeff_pderiv]
    have hval : (m + Finsupp.single (lagW3 q) 1 : Vertex 4 →₀ ℕ) top4V = m top4V := by
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
    rw [hval]; split_ifs <;> simp
  unfold shiftFY
  rw [← hcomm, pderiv_eval₂_C, Finset.sum_eq_single (lagW3 q)]
  · have hw3 : weight (lagW3 q) = 3 := (by decide : ∀ q' : Fin 4, weight (lagW3 q') = 3) q
    simp [hw3, missCoord4_lagW3]
  · intro v _ hv
    split_ifs with h0 h1 h2 h3
    · simp
    · simp
    · simp [pderiv_X_of_ne Sum.inl_ne_inr.symm]
    · have hne : (Sum.inr q : Var10) ≠ Sum.inr (missCoord4 v) := fun h ↦
        hv (by rw [← lagW3_missCoord4 h3, ← Sum.inr.inj h])
      simp [pderiv_X_of_ne hne]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem splitProfX_eq_prof012w {Q : MvPolynomial (Vertex 4) K} (hβ : allDegBeta Q = 0) (x : Fin 4 → K) :
    splitProfX Q x = prof012w (x 0) (x 1) (x 2) (fun _ ↦ x 3) := by
  funext v
  rw [congrFun (splitProfX_eq_weightFin5 Q x) v]
  have hx4 : x4Val Q x = 0 := by unfold x4Val; simp [hβ]
  rw [hx4]
  unfold prof012w prof01w2w3
  have hle := Cube.CountingCompletion.weight_le v
  have hwf : weightFin5 v = ⟨weight v, by omega⟩ := rfl
  rw [hwf]
  rcases (by omega : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4) with h | h | h | h | h <;>
    simp [h]

private theorem oneStepProfY_eq_prof01w2 {Q : MvPolynomial (Vertex 4) K} (hβ : allDegBeta Q = 0) (x : Fin 4 → K) :
    oneStepProfY Q x 0 = prof01w2 (x 1) (x 2) (fun _ ↦ x 3) := by
  funext v
  rw [congrFun (oneStepProfY_eq_weightFin5_bt Q x 0) v]
  have hx4 : x4Val Q x = 0 := by unfold x4Val; simp [hβ]
  rw [hx4]
  unfold prof01w2 prof01w2w3
  have hle := Cube.CountingCompletion.weight_le v
  have hwf : weightFin5 v = ⟨weight v, by omega⟩ := rfl
  rw [hwf]
  rcases (by omega : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4) with h | h | h | h | h <;>
    simp [h]

private theorem splitProfY_eq_oneStepProfY_zero {Q : MvPolynomial (Vertex 4) K}
    (hβ : allDegBeta Q = 0) (x : Fin 4 → K) :
    splitProfY Q x = oneStepProfY Q x 0 := by
  funext v
  rw [congrFun (splitProfY_eq_weightFin5 Q x) v, congrFun (oneStepProfY_eq_weightFin5_bt Q x 0) v]
  have hx5 : x5Val Q x = 0 := by unfold x5Val x4Val; simp [hβ]
  rw [hx5]

private theorem eval_zero_eq_coeff_zero {σ : Type*} (P : MvPolynomial σ K) :
    MvPolynomial.eval 0 P = P.coeff 0 := by
  rw [MvPolynomial.eval_zero, constantCoeff_eq]

private theorem coeff_zero_shiftGX {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) (hβ : allDegBeta Q = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    (shiftGX Q x).coeff 0 = 0 := by
  rw [← eval_zero_eq_coeff_zero, eval_shiftGX]
  have heq : prof012w (x 0) (x 1) (x 2) (fun q ↦ x 3 + (0 : Fin 4 → K) q) = splitProfX Q x := by
    rw [splitProfX_eq_prof012w hβ]; simp
  rw [heq, eval_killVarBT]
  have htop : splitProfX Q x top4V = 0 := by
    rw [splitProfX_eq_prof012w hβ]; simp [prof012w, prof01w2w3, show weight top4V = 4 by decide]
  conv_lhs => rw [← htop, Function.update_eq_self]
  exact eval_splitProfX_eq_zero hMA hΔ hα

private theorem coeff_zero_shiftFY {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) (hβ : allDegBeta Q = 0) {x : Fin 4 → K} (hsr : IsSplitRegular Q x) :
    (shiftFY Q x).coeff 0 = 0 := by
  rw [← eval_zero_eq_coeff_zero, eval_shiftFY]
  have heq : prof01w2w3 (x 1) (x 2) (fun e ↦ x 3 + (0 : Var10 → K) (Sum.inl e))
      (fun q ↦ (0 : Var10 → K) (Sum.inr q)) = splitProfY Q x := by
    rw [splitProfY_eq_oneStepProfY_zero hβ, oneStepProfY_eq_prof01w2 hβ]; simp [prof01w2]
  rw [heq, eval_killVarBT]
  have htop : splitProfY Q x top4V = 0 := by
    rw [splitProfY_eq_oneStepProfY_zero hβ, oneStepProfY_eq_prof01w2 hβ]
    simp [prof01w2, prof01w2w3, show weight top4V = 4 by decide]
  conv_lhs => rw [← htop, Function.update_eq_self]
  exact eval_splitProfY_eq_zero hMA hΔ hsr.2.1

private theorem coeff_single_shiftFY [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular Q x) (u : Var10) :
    (shiftFY Q x).coeff (Finsupp.single u 1) = 0 := by
  have h1 : (shiftFY Q x).coeff (Finsupp.single u 1) = MvPolynomial.eval 0 (pderiv u (shiftFY Q x)) := by
    rw [eval_zero_eq_coeff_zero]; simp [coeff_pderiv]
  rw [h1]
  have heq : prof01w2w3 (x 1) (x 2) (fun e ↦ x 3 + (0 : Var10 → K) (Sum.inl e))
      (fun q ↦ (0 : Var10 → K) (Sum.inr q)) = splitProfY Q x := by
    rw [splitProfY_eq_oneStepProfY_zero hβ, oneStepProfY_eq_prof01w2 hβ]; simp [prof01w2]
  have htop : splitProfY Q x top4V = 0 := by
    rw [splitProfY_eq_oneStepProfY_zero hβ, oneStepProfY_eq_prof01w2 hβ]
    simp [prof01w2, prof01w2w3, show weight top4V = 4 by decide]
  cases u with
  | inl e =>
    rw [pderiv_shiftFY_inl, eval_shiftFY, heq, eval_killVarBT]
    conv_lhs => rw [← htop, Function.update_eq_self]
    exact (clearedGradY_eq_zero_iff_eval_split hreg (pair4ToVertex e)).mp
      (hnt (pair4ToVertex e) ((by decide : ∀ e' : Pair4, pair4ToVertex e' ≠ top4V) e)) x hsr
  | inr q =>
    rw [pderiv_shiftFY_inr, eval_shiftFY, heq, eval_killVarBT]
    conv_lhs => rw [← htop, Function.update_eq_self]
    exact (clearedGradY_eq_zero_iff_eval_split hreg (lagW3 q)).mp
      (hnt (lagW3 q) ((by decide : ∀ q' : Fin 4, lagW3 q' ≠ top4V) q)) x hsr

/-- Evaluating a `Vertex 4` polynomial at `splitProfX` as a polynomial in `x : Fin 4 → K`. -/
private def splitXPoly (R : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  eval₂ C (fun v ↦
    if weight v = 0 then X 0
    else if weight v = 1 then X 1
    else if weight v = 2 then X 2
    else if weight v = 3 then X 3
    else 0) (killVarBT top4V R)

private theorem eval_splitXPoly (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    MvPolynomial.eval x (splitXPoly R) =
      MvPolynomial.eval (prof012w (x 0) (x 1) (x 2) (fun _ ↦ x 3)) (killVarBT top4V R) := by
  unfold splitXPoly prof012w prof01w2w3
  rw [eval_eval₂]
  have hid : (MvPolynomial.eval x).comp C = RingHom.id K := by ext a; simp
  rw [hid]
  change MvPolynomial.eval _ (killVarBT top4V R) = _
  refine congrArg (fun f ↦ MvPolynomial.eval f (killVarBT top4V R)) (funext fun v ↦ ?_)
  split_ifs <;> simp

private theorem pderiv_3_splitXPoly (R : MvPolynomial (Vertex 4) K) :
    pderiv 3 (splitXPoly R) = ∑ q : Fin 4, splitXPoly (pderiv (lagW3 q) R) := by
  have hcomm (q : Fin 4) : pderiv (lagW3 q) (killVarBT top4V R) = killVarBT top4V (pderiv (lagW3 q) R) := by
    have hne : top4V ≠ lagW3 q := by revert q; decide
    ext m
    rw [coeff_pderiv, coeff_killVarBT, coeff_killVarBT, coeff_pderiv]
    have hval : (m + Finsupp.single (lagW3 q) 1 : Vertex 4 →₀ ℕ) top4V = m top4V := by
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
    rw [hval]; split_ifs <;> simp
  unfold splitXPoly
  rw [pderiv_eval₂_C]
  have hsub : (Finset.image lagW3 Finset.univ : Finset (Vertex 4)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h ↦ by revert a b h; decide)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hw3 : weight (lagW3 q) = 3 := by revert q; decide
    simp [hw3, pderiv_X_self, hcomm q]
  · intro v _ hv
    split_ifs with h0 h1 h2 h3
    · simp [pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    · simp [pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    · simp [pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 2)]
    · exfalso; apply hv; exact Finset.mem_image.mpr ⟨missCoord4 v, Finset.mem_univ _, lagW3_missCoord4 h3⟩
    · simp

/-- Evaluating a `Vertex 4` polynomial at `oneStepProfY Q x 0` as a polynomial in `x : Fin 4 → K`. -/
private def splitY0Poly (R : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  eval₂ C (fun v ↦
    if weight v = 0 then X 1
    else if weight v = 1 then X 2
    else if weight v = 2 then X 3
    else 0) (killVarBT top4V R)

private theorem eval_splitY0Poly (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    MvPolynomial.eval x (splitY0Poly R) =
      MvPolynomial.eval (prof01w2 (x 1) (x 2) (fun _ ↦ x 3)) (killVarBT top4V R) := by
  unfold splitY0Poly prof01w2 prof01w2w3
  rw [eval_eval₂]
  have hid : (MvPolynomial.eval x).comp C = RingHom.id K := by ext a; simp
  rw [hid]
  change MvPolynomial.eval _ (killVarBT top4V R) = _
  refine congrArg (fun f ↦ MvPolynomial.eval f (killVarBT top4V R)) (funext fun v ↦ ?_)
  split_ifs <;> simp

private theorem pderiv_3_splitY0Poly (R : MvPolynomial (Vertex 4) K) :
    pderiv 3 (splitY0Poly R) = ∑ e : Pair4, splitY0Poly (pderiv (pair4ToVertex e) R) := by
  have hcomm (e : Pair4) : pderiv (pair4ToVertex e) (killVarBT top4V R) = killVarBT top4V (pderiv (pair4ToVertex e) R) := by
    have hne : top4V ≠ pair4ToVertex e := by revert e; decide
    ext m
    rw [coeff_pderiv, coeff_killVarBT, coeff_killVarBT, coeff_pderiv]
    have hval : (m + Finsupp.single (pair4ToVertex e) 1 : Vertex 4 →₀ ℕ) top4V = m top4V := by
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
    rw [hval]; split_ifs <;> simp
  unfold splitY0Poly
  rw [pderiv_eval₂_C]
  have hsub : (Finset.image pair4ToVertex Finset.univ : Finset (Vertex 4)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h ↦ pair4ToVertex_injective h)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [weight_pair4ToVertex, pderiv_X_self, hcomm e]
  · intro v _ hv
    split_ifs with h0 h1 h2
    · simp [pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    · simp [pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 2)]
    · exfalso; apply hv; exact Finset.mem_image.mpr ⟨vertexToPair4 v, Finset.mem_univ _, pair4ToVertex_vertexToPair4 h2⟩
    · simp

/-- `hm2_cond` for `shiftFY Q x`: for every `q : Fin 4`,
`∑ e : Pair4, (shiftFY Q x).coeff (single (inl e) 1 + single (inr q) 1) = 0`. -/
private theorem hm2_cond_shiftFY [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0)
    (x : Fin 4 → K) (q : Fin 4) :
    ∑ e : Pair4, (shiftFY Q x).coeff (Finsupp.single (Sum.inl e) 1 + Finsupp.single (Sum.inr q) 1) = 0 := by
  have hY0 : splitY0Poly (pderiv (lagW3 q) Q) = 0 := by
    have hmul : splitRegPoly Q * splitY0Poly (pderiv (lagW3 q) Q) = 0 := by
      refine MvPolynomial.funext fun y ↦ ?_
      rw [map_mul, map_zero]
      by_cases hy : MvPolynomial.eval y (splitRegPoly Q) = 0
      · rw [hy, zero_mul]
      · have hsr := (eval_splitRegPoly_ne_zero_iff Q y).mp hy
        rw [eval_splitY0Poly, ← oneStepProfY_eq_prof01w2 hβ, ← splitProfY_eq_oneStepProfY_zero hβ, eval_killVarBT]
        have htop : splitProfY Q y top4V = 0 := by
          rw [splitProfY_eq_oneStepProfY_zero hβ, oneStepProfY_eq_prof01w2 hβ]
          simp [prof01w2, prof01w2w3, show weight top4V = 4 by decide]
        have hupd : Function.update (splitProfY Q y) top4V 0 = splitProfY Q y := by
          rw [← htop, Function.update_eq_self]
        rw [hupd, (clearedGradY_eq_zero_iff_eval_split hreg (lagW3 q)).mp (hnt (lagW3 q) (by revert q; decide)) y hsr, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hreg
  have hd := congrArg (fun R ↦ MvPolynomial.eval x (pderiv 3 R)) hY0
  rw [map_zero, map_zero, pderiv_3_splitY0Poly, map_sum] at hd
  rw [← hd]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hc : (shiftFY Q x).coeff (Finsupp.single (Sum.inl e) 1 + Finsupp.single (Sum.inr q) 1) =
      MvPolynomial.eval 0 (pderiv (Sum.inl e) (pderiv (Sum.inr q) (shiftFY Q x))) := by
    rw [eval_zero_eq_coeff_zero, coeff_pderiv, coeff_pderiv]
    simp [add_comm]
  rw [hc, pderiv_shiftFY_inr, pderiv_shiftFY_inl, eval_shiftFY, eval_splitY0Poly]
  refine congrArg (fun f ↦ MvPolynomial.eval f _) (funext fun v ↦ ?_)
  unfold prof01w2 prof01w2w3; split_ifs <;> simp

private theorem eval₂_PS_eval₂_C {σ τ : Type*} (g : σ → MvPolynomial τ K) (h : τ → PowerSeries K)
    (P : MvPolynomial σ K) :
    eval₂ PowerSeries.C h (eval₂ C g P) = eval₂ PowerSeries.C (fun v ↦ eval₂ PowerSeries.C h (g v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq]
  | mul_X p v hp => simp only [eval₂_mul, eval₂_X, hp]

/-- Exact connection between `lowerB4 (polyFn Q) j` on `bg5 + edge3Curve e` and `shiftGX Q x`. -/
private theorem eval₂_lowerB4_edge3Curve [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (e : Edge5 → K) (j : Fin 5) :
    eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge3Curve e M) (lowerB4 (polyFn Q) j) =
      eval₂ PowerSeries.C (fun q : Fin 4 ↦ PowerSeries.C (e (starEdge5 j q)) * PowerSeries.X) (shiftGX Q x) := by
  have hlowB : lowerB4 (polyFn Q) j =
      eval₂ C (fun v : Vertex 4 ↦
        if hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 then
          X ⟨Fin.insertNth j false v, hlt⟩
        else 0) (killVarBT top4V Q) := by
    refine MvPolynomial.funext fun a ↦ ?_
    rw [eval_lowerB4 (multiAffine4_polyFn hMA), eval_eval₂]
    have hid : (MvPolynomial.eval a).comp C = RingHom.id K := by ext c; simp
    rw [hid]
    change MvPolynomial.eval (lower4 a j) Q = MvPolynomial.eval _ (killVarBT top4V Q)
    rw [eval_killVarBT]
    refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv
      have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 :=
        (by decide : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4) j
      simp [lower4, ext0, hw4]
    · rw [Function.update_of_ne hv]
      have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by
        have h1 : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
          (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
        have h2 := Cube.CountingCompletion.weight_lt_of_ne_top v hv
        omega
      simp [lower4, ext0, hlt]
  rw [hlowB, eval₂_PS_eval₂_C]
  unfold shiftGX
  rw [eval₂_PS_eval₂_C]
  congr 1; funext v
  have hwt : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
    (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp [hlt, h0, oneStepBg5, edge3Curve, hwt]
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp [hlt, h1, oneStepBg5, edge3Curve, hwt]
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp [hlt, h2, oneStepBg5, edge3Curve, hwt]
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    have hM_eq : (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) =
        edge5ToInit (starEdge5 j (missCoord4 v)) := by
      apply Subtype.ext
      rw [← insertNth_false_lagW3_eq_edge5, lagW3_missCoord4 h3]
    simp only [hlt, ↓reduceDIte, eval₂_X, h3, ↓reduceIte, eval₂_add, eval₂_C,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
    rw [hM_eq]
    have hw3 : weight (edge5ToInit (starEdge5 j (missCoord4 v))).val = 3 := by
      rw [← insertNth_false_lagW3_eq_edge5]
      exact (by decide : ∀ (j' : Fin 5) (q' : Fin 4), weight (Fin.insertNth j' false (lagW3 q') : Vertex 5) = 3) j (missCoord4 v)
    have hbg3 : oneStepBg5 Q x (edge5ToInit (starEdge5 j (missCoord4 v))) = x 3 := by
      simp [oneStepBg5, hw3]
    have hed3 : edge3Curve e (edge5ToInit (starEdge5 j (missCoord4 v))) =
        PowerSeries.C (e (starEdge5 j (missCoord4 v))) * PowerSeries.X := by
      simp [edge3Curve, hw3, initToEdge5_edge5ToInit]
    rw [hbg3, hed3]
  · have hge : ¬ weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp [hge, h4]

/-- Exact connection between `genUpBSer Q x (edge3Curve e) i 0` and `shiftFY Q x`. -/
private theorem eval₂_genUpBSer_edge3Curve {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (e : Edge5 → K) (i : Fin 5) :
    genUpBSer Q x (edge3Curve e) i 0 =
      eval₂ PowerSeries.C (fun u : Var10 ↦
        match u with
        | Sum.inl p => PowerSeries.C (e (upEdge5 i p)) * PowerSeries.X
        | Sum.inr q => genLowerZ Q x (edge3Curve e) (i.succAbove q)) (shiftFY Q x) := by
  unfold genUpBSer shiftFY
  rw [eval₂_PS_eval₂_C, eval₂_killVarBT]
  congr 1; funext v
  have hwt : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by revert i v; decide
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hvne : v ≠ top4V := fun h ↦ by subst h; simp [show weight top4V = 4 by decide] at h0
    have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    rw [Function.update_of_ne hvne]
    simp [genUpSer, hlt, h0, oneStepBg5, edge3Curve, hwt]
  · have hvne : v ≠ top4V := fun h ↦ by subst h; simp [show weight top4V = 4 by decide] at h1
    have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    rw [Function.update_of_ne hvne]
    simp [genUpSer, hlt, h1, oneStepBg5, edge3Curve, hwt]
  · have hvne : v ≠ top4V := fun h ↦ by subst h; simp [show weight top4V = 4 by decide] at h2
    have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    rw [Function.update_of_ne hvne]
    have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) =
        edge5ToInit (upEdge5 i (vertexToPair4 v)) := by
      apply Subtype.ext
      rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]
    simp only [genUpSer, hlt, ↓reduceDIte, h2, ↓reduceIte,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, eval₂_add, eval₂_C, eval₂_X]
    rw [hM_eq]
    have hbg3 : oneStepBg5 Q x (edge5ToInit (upEdge5 i (vertexToPair4 v))) = x 3 := by
      have hw3 : weight (edge5ToInit (upEdge5 i (vertexToPair4 v))).val = 3 := by
        rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]; omega
      simp [oneStepBg5, hw3]
    have hed3 : edge3Curve e (edge5ToInit (upEdge5 i (vertexToPair4 v))) =
        PowerSeries.C (e (upEdge5 i (vertexToPair4 v))) * PowerSeries.X := by
      have hw3 : weight (edge5ToInit (upEdge5 i (vertexToPair4 v))).val = 3 := by
        rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]; omega
      simp [edge3Curve, hw3, initToEdge5_edge5ToInit]
    rw [hbg3, hed3]
  · have hvne : v ≠ top4V := fun h ↦ by subst h; simp [show weight top4V = 4 by decide] at h3
    have hge : ¬ weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
    have hmiss : missCoord (Fin.insertNth i true v) = i.succAbove (missCoord4 v) := by
      conv_lhs => rw [← lagW3_missCoord4 h3]
      exact (by decide : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q') i (missCoord4 v)
    rw [Function.update_of_ne hvne]
    simp [genUpSer, hge, heq4, h3, hmiss]
  · have hvtop : v = top4V :=
      (by decide : ∀ v' : Vertex 4, weight v' = 4 → v' = top4V) v h4
    subst hvtop
    have hwt5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 :=
      (by decide : ∀ i' : Fin 5, weight (Fin.insertNth i' true top4V : Vertex 5) = 5) i
    simp [genUpSer, hwt5]

/-- Leading-order power-series coefficient of `genLowerZ Q x (edge3Curve e) j` when `shiftGX Q x`
has minimum degree `≥ k₃ ≥ 1`. -/
private theorem coeff_genLowerZ_edge3Curve [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : MvPolynomial.eval x (allDegA Q) ≠ 0)
    (k₃ : ℕ) (hmin : ∀ m ∈ (shiftGX Q x).support, k₃ ≤ m.sum (fun _ d ↦ d))
    (e : Edge5 → K) (j : Fin 5) :
    (∀ k < k₃, PowerSeries.coeff k (genLowerZ Q x (edge3Curve e) j) = 0) ∧
    PowerSeries.coeff k₃ (genLowerZ Q x (edge3Curve e) j) =
      -(MvPolynomial.eval x (allDegA Q))⁻¹ *
        MvPolynomial.eval (fun q ↦ e (starEdge5 j q)) (wHomogPart (fun _ ↦ 1) k₃ (shiftGX Q x)) := by
  unfold genLowerZ
  set fB := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge3Curve e M) (lowerB4 (polyFn Q) j)
  set fA := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge3Curve e M) (lowerA4 (polyFn Q) j)
  have hfB_eq : fB = eval₂ PowerSeries.C (fun q : Fin 4 ↦ PowerSeries.C (e (starEdge5 j q)) * PowerSeries.X) (shiftGX Q x) :=
    eval₂_lowerB4_edge3Curve hMA x e j
  have hmin' : ∀ m ∈ (shiftGX Q x).support, k₃ ≤ m.sum (fun _ d ↦ 1 * d) := by
    intro m hm; simpa using hmin m hm
  have hlead := coeff_eval₂_PS_of_min_wdeg (fun _ : Fin 4 ↦ 1) k₃ (shiftGX Q x) hmin'
    (fun q ↦ PowerSeries.C (e (starEdge5 j q)) * PowerSeries.X) (fun q k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; simp)
  rw [← hfB_eq] at hlead
  have hA0 : PowerSeries.coeff 0 fA = MvPolynomial.eval x (allDegA Q) := by
    have hf0 : (fun M ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepBg5 Q x M) + edge3Curve e M)) = oneStepBg5 Q x := by
      funext M; rw [map_add, PowerSeries.coeff_zero_C, coeff_zero_edge3Curve, add_zero]
    have hev0 : ∀ (P : MvPolynomial (Cube.InitialVertex 4) K) (g : Cube.InitialVertex 4 → PowerSeries K),
        PowerSeries.coeff 0 (eval₂ PowerSeries.C g P) = MvPolynomial.eval (fun M ↦ PowerSeries.coeff 0 (g M)) P := by
      intro P g; induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p M hp =>
        rw [eval₂_mul, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hp]; simp
    rw [hev0, hf0]
    have hlow4 : lower4 (oneStepBg5 Q x) j = Function.update (splitProfX Q x) top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv
        have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 :=
          (by decide : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4) j
        simp [lower4, ext0, hw4]
      · rw [Function.update_of_ne hv]
        have hlt : weight v < 4 := Cube.CountingCompletion.weight_lt_of_ne_top v hv
        have hw : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
          (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
        have hlt5 : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
        simp only [lower4, ext0, hlt5, ↓reduceDIte, oneStepBg5, splitProfX_eq_weightFin5]
        congr 1; exact Fin.ext hw
    rw [eval_lowerA4 (multiAffine4_polyFn hMA), hlow4]
    have hs : slope4 (polyFn Q) (Function.update (splitProfX Q x) top4V 0) =
        MvPolynomial.eval (splitProfX Q x) (pderiv top4V Q) := by
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (splitProfX Q x) 1
      have h3 : Function.update (Function.update (splitProfX Q x) top4V 0) top4V 1 = Function.update (splitProfX Q x) top4V 1 := by simp
      have h4 : Function.update (Function.update (splitProfX Q x) top4V 0) top4V 0 = Function.update (splitProfX Q x) top4V 0 := by simp
      unfold slope4 polyFn; rw [h3, h4]; linear_combination h1
    rw [hs, eval_pderiv_top4V_splitProfX hMA]
  have hinv0 : PowerSeries.coeff 0 fA⁻¹ = (MvPolynomial.eval x (allDegA Q))⁻¹ := by
    have hmul : fA * fA⁻¹ = 1 := PowerSeries.mul_inv_cancel fA
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA0]; exact hA)
    have h0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hA0] at h0
    field_simp [hA]; linear_combination h0
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [map_neg, hlead.1 ab.1 (by omega), neg_zero, zero_mul]
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k₃, 0)]
    · rw [map_neg, hlead.2, hinv0]
      have hfn : (fun q : Fin 4 ↦ PowerSeries.coeff 1 (PowerSeries.C (e (starEdge5 j q)) * PowerSeries.X)) =
          fun q ↦ e (starEdge5 j q) := by funext q; simp [PowerSeries.coeff_X]
      rw [hfn]; ring
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have hab1 : ab.1 < k₃ := by
        by_contra hge
        have h1eq : ab.1 = k₃ := by omega
        have h2eq : ab.2 = 0 := by omega
        exact hne (Prod.ext h1eq h2eq)
      rw [map_neg, hlead.1 ab.1 hab1, neg_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero k₃)) h

/-- Extracting `coeff D (genUpBSer i 0) = coeff D (genUpBSer 0 0)` from `allDeg_oneStep_general_series_cross_eq`. -/
private theorem coeff_genUpBSer_eq_of_lt_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hβ : allDegBeta Q = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular Q x) (e : Edge5 → K) (D : ℕ)
    (hlt : ∀ (i : Fin 5) (k : ℕ), k < D → PowerSeries.coeff k (genUpBSer Q x (edge3Curve e) i 0) = 0)
    (i : Fin 5) :
    PowerSeries.coeff D (genUpBSer Q x (edge3Curve e) i 0) =
      PowerSeries.coeff D (genUpBSer Q x (edge3Curve e) 0 0) := by
  have hcross := allDeg_oneStep_general_series_cross_eq hMA hc hsr.2.2.1 (edge3Curve e) (coeff_zero_edge3Curve e) i 0 0
  have hD := congrArg (PowerSeries.coeff D) hcross
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hD
  have hsplit (j l : Fin 5) :
      (∑ ab ∈ Finset.antidiagonal D,
        PowerSeries.coeff ab.1 (genUpBSer Q x (edge3Curve e) j 0) *
        PowerSeries.coeff ab.2 (genUpASer Q x (edge3Curve e) l)) =
      PowerSeries.coeff D (genUpBSer Q x (edge3Curve e) j 0) *
        PowerSeries.coeff 0 (genUpASer Q x (edge3Curve e) l) := by
    rw [Finset.sum_eq_single (D, 0)]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have h1 : ab.1 < D := by
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [hlt j ab.1 h1, zero_mul]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero D)) h
  rw [hsplit i 0, hsplit 0 i] at hD
  have hA0 (j : Fin 5) : PowerSeries.coeff 0 (genUpASer Q x (edge3Curve e) j) =
      MvPolynomial.eval (shift4Val Q x) (allDegA Q) := by
    unfold genUpASer
    have hev0 : ∀ (P : MvPolynomial (Vertex 4) K) (g : Vertex 4 → PowerSeries K),
        PowerSeries.coeff 0 (eval₂ PowerSeries.C g P) = MvPolynomial.eval (fun v ↦ PowerSeries.coeff 0 (g v)) P := by
      intro P g; induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p v hp =>
        rw [eval₂_mul, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hp]; simp
    rw [hev0]
    have hfg : (fun v ↦ PowerSeries.coeff 0 (genUpSer Q x (edge3Curve e) j 0 v)) = splitProfY Q x := by
      funext v
      rw [coeff_zero_genUpSer hMA hΔ hsr.1 hsr.2.2.1 (coeff_zero_edge3Curve e) j 0 v,
        splitProfY_eq_oneStepProfY_zero hβ]
    rw [hfg, eval_pderiv_top4V_splitProfY hMA]
  rw [hA0 0, hA0 i] at hD
  have hfac : (PowerSeries.coeff D (genUpBSer Q x (edge3Curve e) i 0) -
      PowerSeries.coeff D (genUpBSer Q x (edge3Curve e) 0 0)) *
      MvPolynomial.eval (shift4Val Q x) (allDegA Q) = 0 := by linear_combination hD
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsr.2.2.2)

/-- **`k₃ = 1` Kill of `shiftFY Q x`:** if `shiftGX Q x` has a nonzero linear term at a split-regular `x`,
then `shiftFY Q x = 0` identically! -/
private theorem shiftFY_eq_zero_of_k3_lin [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular Q x)
    (hlin_ne : ∃ q : Fin 4, (shiftGX Q x).coeff (Finsupp.single q 1) ≠ 0) :
    shiftFY Q x = 0 := by
  classical
  -- `a q = -(eval x (allDegA Q))⁻¹ * coeff (single q 1) (shiftGX Q x)` has `∑ a = 0` and `∃ q, a q ≠ 0`!
  let a : Fin 4 → K := fun q ↦ -(MvPolynomial.eval x (allDegA Q))⁻¹ * (shiftGX Q x).coeff (Finsupp.single q 1)
  have hsum_a : ∑ q : Fin 4, a q = 0 := by
    have hX0 : splitXPoly Q = 0 := by
      have hmul : splitRegPoly Q * splitXPoly Q = 0 := by
        refine MvPolynomial.funext fun y ↦ ?_
        rw [map_mul, map_zero]
        by_cases hy : MvPolynomial.eval y (splitRegPoly Q) = 0
        · rw [hy, zero_mul]
        · have hsry := (eval_splitRegPoly_ne_zero_iff Q y).mp hy
          rw [eval_splitXPoly, ← splitProfX_eq_prof012w hβ, eval_killVarBT]
          have htop : splitProfX Q y top4V = 0 := by
            rw [splitProfX_eq_prof012w hβ]; simp [prof012w, prof01w2w3, show weight top4V = 4 by decide]
          have hupd : Function.update (splitProfX Q y) top4V 0 = splitProfX Q y := by
            rw [← htop, Function.update_eq_self]
          rw [hupd, eval_splitProfX_eq_zero hMA hΔ hsry.1, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hreg
    have hd := congrArg (fun R ↦ MvPolynomial.eval x (pderiv 3 R)) hX0
    rw [map_zero, map_zero, pderiv_3_splitXPoly, map_sum] at hd
    have hterm (q : Fin 4) : (shiftGX Q x).coeff (Finsupp.single q 1) =
        MvPolynomial.eval x (splitXPoly (pderiv (lagW3 q) Q)) := by
      have h1 : (shiftGX Q x).coeff (Finsupp.single q 1) = MvPolynomial.eval 0 (pderiv q (shiftGX Q x)) := by
        rw [eval_zero_eq_coeff_zero]; simp [coeff_pderiv]
      rw [h1, pderiv_shiftGX, eval_shiftGX, eval_splitXPoly]
      refine congrArg (fun f ↦ MvPolynomial.eval f _) (funext fun v ↦ ?_)
      unfold prof012w prof01w2w3; split_ifs <;> simp
    dsimp only [a]
    rw [← Finset.mul_sum]
    simp_rw [hterm]; rw [hd, mul_zero]
  have hne_a : ∃ q : Fin 4, a q ≠ 0 := by
    obtain ⟨q, hq⟩ := hlin_ne
    exact ⟨q, mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hsr.2.2.1)) hq⟩
  have hmin1 : ∀ m ∈ (shiftGX Q x).support, 1 ≤ m.sum (fun _ d ↦ d) := by
    intro m hm
    by_contra hlt
    have hm0 : m = 0 := by
      ext q
      have hle : m q ≤ m.sum (fun _ d ↦ d) := by
        rw [Finsupp.sum]
        by_cases hq : q ∈ m.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq
        · rw [Finsupp.notMem_support_iff.mp hq]; exact Nat.zero_le _
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    subst hm0
    exact mem_support_iff.mp hm (coeff_zero_shiftGX hMA hΔ hβ hsr.1)
  -- Check `-(eval x (allDegA Q))⁻¹ * eval ... (wHomogPart 1 (shiftGX Q x)) = eval e (zLin a j)`!
  have hlead_eq (e : Edge5 → K) (j : Fin 5) :
      PowerSeries.coeff 1 (genLowerZ Q x (edge3Curve e) j) = MvPolynomial.eval e (zLin a j) := by
    rw [(coeff_genLowerZ_edge3Curve hMA hsr.2.2.1 1 hmin1 e j).2]
    unfold zLin wHomogPart
    rw [map_sum, map_sum, Finset.mul_sum]
    -- Every monomial `m` of `Fin 4 →₀ ℕ` with `m.sum = 1` is `Finsupp.single q 1`!
    have hsub : (shiftGX Q x).support.filter (fun m ↦ m.sum (fun _ d ↦ 1 * d) = 1) ⊆
        Finset.image (fun q : Fin 4 ↦ Finsupp.single q 1) Finset.univ := by
      intro m hm
      have h1 : m.sum (fun _ d ↦ d) = 1 := by simpa using (Finset.mem_filter.mp hm).2
      have hmne : m ≠ 0 := fun h0 ↦ by simp [h0] at h1
      obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hmne
      have hqpos : 1 ≤ m q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
      have hmq : m = Finsupp.single q 1 := by
        ext r
        by_cases hrq : r = q
        · subst hrq
          have hle : m r ≤ m.sum (fun _ d ↦ d) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq
          simp; omega
        · rw [Finsupp.single_eq_of_ne hrq]
          by_contra hrne
          have hrpos : 1 ≤ m r := Nat.pos_of_ne_zero hrne
          have h2 : m q + m r ≤ m.sum (fun _ d ↦ d) := by
            rw [Finsupp.sum]
            have hsub2 : ({q, r} : Finset (Fin 4)) ⊆ m.support := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact hq
              · exact Finsupp.mem_support_iff.mpr hrne
            calc m q + m r = ∑ t ∈ ({q, r} : Finset (Fin 4)), m t := by rw [Finset.sum_pair (Ne.symm hrq)]
              _ ≤ ∑ t ∈ m.support, m t := Finset.sum_le_sum_of_subset hsub2
          omega
      exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hmq.symm⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun q₁ _ q₂ _ h ↦ Finsupp.single_left_injective one_ne_zero h)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [eval_monomial]
      dsimp only
      have hps : ((Finsupp.single q 1 : Fin 4 →₀ ℕ).prod fun n e_1 ↦ e (starEdge5 j n) ^ e_1) =
          e (starEdge5 j q) := by
        rw [Finsupp.prod_single_index (by simp), pow_one]
      rw [hps]
      simp only [a, map_mul, eval_C, eval_X]
      ring
    · intro m hm hnf
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hm
      have hsum1 : (Finsupp.single q 1 : Fin 4 →₀ ℕ).sum (fun _ d ↦ 1 * d) = 1 := by simp
      have hnot_supp : Finsupp.single q 1 ∉ (shiftGX Q x).support := fun hs ↦
        hnf (Finset.mem_filter.mpr ⟨hs, hsum1⟩)
      have hc0 : (shiftGX Q x).coeff (Finsupp.single q 1) = 0 :=
        Classical.not_not.mp (by simpa [mem_support_iff] using hnot_supp)
      simp [eval_monomial, hc0]
  -- Now assume `shiftFY Q x ≠ 0` and kill its minimal-degree homogeneous part via `k3_lin_eq_zero`!
  by_contra hFY_ne
  have hsupp_ne : (shiftFY Q x).support.Nonempty := MvPolynomial.support_nonempty.mpr hFY_ne
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ :=
    Finset.exists_min_image (shiftFY Q x).support (fun m ↦ m.sum (fun _ d ↦ d)) hsupp_ne
  let D : ℕ := m₀.sum (fun _ d ↦ d)
  let F_D : MvPolynomial Var10 K := wHomogPart (fun _ ↦ 1) D (shiftFY Q x)
  have hD_ge2 : 2 ≤ D := by
    by_contra hlt
    have hcases : D = 0 ∨ D = 1 := by omega
    rcases hcases with h0 | h1
    · have hm0 : m₀ = 0 := by
        ext u
        have hle : m₀ u ≤ D := by
          dsimp only [D]; rw [Finsupp.sum]
          by_cases hu : u ∈ m₀.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
          · rw [Finsupp.notMem_support_iff.mp hu]; exact Nat.zero_le _
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      subst hm0
      exact mem_support_iff.mp hm₀_mem (coeff_zero_shiftFY hMA hΔ hβ hsr)
    · have hmne : m₀ ≠ 0 := fun h0 ↦ by dsimp only [D] at h1; simp [h0] at h1
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hmne
      have hm1 : m₀ = Finsupp.single u 1 := by
        ext v
        by_cases hvu : v = u
        · subst hvu
          have hpos : 1 ≤ m₀ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
          have hle : m₀ v ≤ D := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
          simp; omega
        · rw [Finsupp.single_eq_of_ne hvu]
          by_contra hvne
          have hposu : 1 ≤ m₀ u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
          have hposv : 1 ≤ m₀ v := Nat.pos_of_ne_zero hvne
          have h2 : m₀ u + m₀ v ≤ D := by
            dsimp only [D]; rw [Finsupp.sum]
            have hsub2 : ({u, v} : Finset Var10) ⊆ m₀.support := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact hu
              · exact Finsupp.mem_support_iff.mpr hvne
            calc m₀ u + m₀ v = ∑ t ∈ ({u, v} : Finset Var10), m₀ t := by rw [Finset.sum_pair (Ne.symm hvu)]
              _ ≤ ∑ t ∈ m₀.support, m₀ t := Finset.sum_le_sum_of_subset hsub2
          omega
      subst hm1
      exact mem_support_iff.mp hm₀_mem (coeff_single_shiftFY hreg hβ hnt hsr u)
  have hFD_MA : IsMA F_D := isMA_wHomogPart _ D (isMA_shiftFY hMA x)
  have hFD_0 : F_D.coeff 0 = 0 := by
    rw [coeff_wHomogPart]; split_ifs with h
    · simp at h; omega
    · rfl
  have hFD_1 (v : Var10) : F_D.coeff (Finsupp.single v 1) = 0 := by
    rw [coeff_wHomogPart]; split_ifs with h
    · simp at h; omega
    · rfl
  have hFD_m2 (q : Fin 4) :
      ∑ e : Pair4, F_D.coeff (Finsupp.single (Sum.inl e) 1 + Finsupp.single (Sum.inr q) 1) = 0 := by
    by_cases hD2 : D = 2
    · have hterm (e : Pair4) :
          F_D.coeff (Finsupp.single (Sum.inl e) 1 + Finsupp.single (Sum.inr q) 1) =
            (shiftFY Q x).coeff (Finsupp.single (Sum.inl e) 1 + Finsupp.single (Sum.inr q) 1) := by
        rw [coeff_wHomogPart]
        have hs2 : (Finsupp.single (Sum.inl e) 1 + Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ).sum (fun _ d ↦ 1 * d) = 2 := by
          rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]; simp
        rw [ite_eq_left (hs2.trans hD2.symm)]
      simp_rw [hterm]; exact hm2_cond_shiftFY hreg hβ hnt x q
    · refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [coeff_wHomogPart]
      have hs2 : (Finsupp.single (Sum.inl e) 1 + Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ).sum (fun _ d ↦ 1 * d) = 2 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]; simp
      rw [ite_eq_right (fun h ↦ hD2 (h.symm.trans hs2))]
  have hFD_inv (i : Fin 5) : eval₂ C (upperLinMap a i) F_D = eval₂ C (upperLinMap a 0) F_D := by
    refine MvPolynomial.funext fun e ↦ ?_
    have hmin_FY : ∀ m ∈ (shiftFY Q x).support, D ≤ m.sum (fun _ d ↦ 1 * d) := fun m hm ↦ by
      simpa using hm₀_min m hm
    have hlead_up (j : Fin 5) :=
      coeff_eval₂_PS_of_min_wdeg (fun _ : Var10 ↦ 1) D (shiftFY Q x) hmin_FY
        (fun u ↦ match u with
          | Sum.inl p => PowerSeries.C (e (upEdge5 j p)) * PowerSeries.X
          | Sum.inr q => genLowerZ Q x (edge3Curve e) (j.succAbove q))
        (fun u k hk ↦ by
          have hk0 : k = 0 := by omega
          subst hk0
          cases u with
          | inl p => simp
          | inr q => exact (coeff_genLowerZ_edge3Curve hMA hsr.2.2.1 1 hmin1 e (j.succAbove q)).1 0 (by omega))
    have hlt_all (j : Fin 5) (k : ℕ) (hk : k < D) :
        PowerSeries.coeff k (genUpBSer Q x (edge3Curve e) j 0) = 0 := by
      rw [eval₂_genUpBSer_edge3Curve]; exact (hlead_up j).1 k hk
    have hD_eq := coeff_genUpBSer_eq_of_lt_zero hMA hc hΔ hβ hsr e D hlt_all i
    rw [eval₂_genUpBSer_edge3Curve, eval₂_genUpBSer_edge3Curve, (hlead_up i).2, (hlead_up 0).2] at hD_eq
    have hev_up (j : Fin 5) :
        MvPolynomial.eval e (eval₂ C (upperLinMap a j) F_D) =
          MvPolynomial.eval (fun u ↦ PowerSeries.coeff 1 (match u with
            | Sum.inl p => PowerSeries.C (e (upEdge5 j p)) * PowerSeries.X
            | Sum.inr q => genLowerZ Q x (edge3Curve e) (j.succAbove q))) F_D := by
      rw [eval_eval₂]
      have hid : (MvPolynomial.eval e).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ F_D = _
      refine congrArg (fun g ↦ MvPolynomial.eval g F_D) (funext fun u ↦ ?_)
      cases u with
      | inl p => simp [upperLinMap, PowerSeries.coeff_X]
      | inr q => simp [upperLinMap, hlead_eq e (j.succAbove q)]
    rw [hev_up i, hev_up 0]; exact hD_eq
  have hFD_zero : F_D = 0 := k3_lin_eq_zero hsum_a hne_a hFD_MA hFD_0 hFD_1 hFD_m2 hFD_inv
  have hcm0 : F_D.coeff m₀ = 0 := by simp [hFD_zero]
  rw [coeff_wHomogPart, ite_eq_left (by simp [D])] at hcm0
  exact mem_support_iff.mp hm₀_mem hcm0

/-- **`k₃ = 2` Kill of `shiftFY Q x`:** if `shiftGX Q x` has zero linear part and quadratic part
`g2Poly c₁ c₂` with `c₁ ≠ 0 ∨ c₂ ≠ 0` at a split-regular `x`, then `shiftFY Q x = 0` identically! -/
private theorem shiftFY_eq_zero_of_k3_quad [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular Q x)
    (hlin0 : ∀ q : Fin 4, (shiftGX Q x).coeff (Finsupp.single q 1) = 0)
    {c₁ c₂ : K} (hne : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hquad : wHomogPart (fun _ ↦ 1) 2 (shiftGX Q x) = g2Poly c₁ c₂ (fun q ↦ X q)) :
    shiftFY Q x = 0 := by
  classical
  let s : K := -(MvPolynomial.eval x (allDegA Q))⁻¹
  have hs_ne : s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hsr.2.2.1)
  let c₁' : K := s * c₁
  let c₂' : K := s * c₂
  have hne' : c₁' ≠ 0 ∨ c₂' ≠ 0 := by
    rcases hne with h1 | h2
    · exact Or.inl (mul_ne_zero hs_ne h1)
    · exact Or.inr (mul_ne_zero hs_ne h2)
  have hmin2 : ∀ m ∈ (shiftGX Q x).support, 2 ≤ m.sum (fun _ d ↦ d) := by
    intro m hm
    by_contra hlt
    have hcases : m.sum (fun _ d ↦ d) = 0 ∨ m.sum (fun _ d ↦ d) = 1 := by omega
    rcases hcases with h0 | h1
    · have hm0 : m = 0 := by
        ext q
        have hle : m q ≤ m.sum (fun _ d ↦ d) := by
          rw [Finsupp.sum]
          by_cases hq : q ∈ m.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq
          · rw [Finsupp.notMem_support_iff.mp hq]; exact Nat.zero_le _
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      subst hm0; exact mem_support_iff.mp hm (coeff_zero_shiftGX hMA hΔ hβ hsr.1)
    · have hmne : m ≠ 0 := fun h0 ↦ by simp [h0] at h1
      obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hmne
      have hm1 : m = Finsupp.single q 1 := by
        ext r
        by_cases hrq : r = q
        · subst hrq
          have hpos : 1 ≤ m r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
          have hle : m r ≤ m.sum (fun _ d ↦ d) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq
          simp; omega
        · rw [Finsupp.single_eq_of_ne hrq]
          by_contra hrne
          have hposq : 1 ≤ m q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
          have hposr : 1 ≤ m r := Nat.pos_of_ne_zero hrne
          have h2 : m q + m r ≤ m.sum (fun _ d ↦ d) := by
            rw [Finsupp.sum]
            have hsub2 : ({q, r} : Finset (Fin 4)) ⊆ m.support := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact hq
              · exact Finsupp.mem_support_iff.mpr hrne
            calc m q + m r = ∑ t ∈ ({q, r} : Finset (Fin 4)), m t := by rw [Finset.sum_pair (Ne.symm hrq)]
              _ ≤ ∑ t ∈ m.support, m t := Finset.sum_le_sum_of_subset hsub2
          omega
      subst hm1; exact mem_support_iff.mp hm (hlin0 q)
  have hlead_eq (e : Edge5 → K) (j : Fin 5) :
      PowerSeries.coeff 2 (genLowerZ Q x (edge3Curve e) j) = MvPolynomial.eval e (zQuad c₁' c₂' j) := by
    rw [(coeff_genLowerZ_edge3Curve hMA hsr.2.2.1 2 hmin2 e j).2, hquad]
    unfold zQuad g2Poly
    simp [c₁', c₂', s]; ring
  let wQuadWt : Var10 → ℕ := fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr _ => 2
  by_contra hFY_ne
  have hsupp_ne : (shiftFY Q x).support.Nonempty := MvPolynomial.support_nonempty.mpr hFY_ne
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ :=
    Finset.exists_min_image (shiftFY Q x).support (fun m ↦ m.sum (fun u d ↦ wQuadWt u * d)) hsupp_ne
  let D : ℕ := m₀.sum (fun u d ↦ wQuadWt u * d)
  let F_D : MvPolynomial Var10 K := wHomogPart wQuadWt D (shiftFY Q x)
  have hFD_MA : IsMA F_D := isMA_wHomogPart wQuadWt D (isMA_shiftFY hMA x)
  have hFD_0 : F_D.coeff 0 = 0 := by
    rw [coeff_wHomogPart]; split_ifs with h
    · exact coeff_zero_shiftFY hMA hΔ hβ hsr
    · rfl
  have hFD_inv (i : Fin 5) : eval₂ C (upperQuadMap c₁' c₂' i) F_D = eval₂ C (upperQuadMap c₁' c₂' 0) F_D := by
    refine MvPolynomial.funext fun e ↦ ?_
    have hlead_up (j : Fin 5) :=
      coeff_eval₂_PS_of_min_wdeg wQuadWt D (shiftFY Q x) hm₀_min
        (fun u ↦ match u with
          | Sum.inl p => PowerSeries.C (e (upEdge5 j p)) * PowerSeries.X
          | Sum.inr q => genLowerZ Q x (edge3Curve e) (j.succAbove q))
        (fun u k hk ↦ by
          cases u with
          | inl p =>
            have hk0 : k = 0 := by simp [wQuadWt] at hk; omega
            subst hk0; simp
          | inr q =>
            have hk2 : k < 2 := by simpa [wQuadWt] using hk
            exact (coeff_genLowerZ_edge3Curve hMA hsr.2.2.1 2 hmin2 e (j.succAbove q)).1 k hk2)
    have hlt_all (j : Fin 5) (k : ℕ) (hk : k < D) :
        PowerSeries.coeff k (genUpBSer Q x (edge3Curve e) j 0) = 0 := by
      rw [eval₂_genUpBSer_edge3Curve]; exact (hlead_up j).1 k hk
    have hD_eq := coeff_genUpBSer_eq_of_lt_zero hMA hc hΔ hβ hsr e D hlt_all i
    rw [eval₂_genUpBSer_edge3Curve, eval₂_genUpBSer_edge3Curve, (hlead_up i).2, (hlead_up 0).2] at hD_eq
    have hev_up (j : Fin 5) :
        MvPolynomial.eval e (eval₂ C (upperQuadMap c₁' c₂' j) F_D) =
          MvPolynomial.eval (fun u ↦ PowerSeries.coeff (wQuadWt u) (match u with
            | Sum.inl p => PowerSeries.C (e (upEdge5 j p)) * PowerSeries.X
            | Sum.inr q => genLowerZ Q x (edge3Curve e) (j.succAbove q))) F_D := by
      rw [eval_eval₂]
      have hid : (MvPolynomial.eval e).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ F_D = _
      refine congrArg (fun g ↦ MvPolynomial.eval g F_D) (funext fun u ↦ ?_)
      cases u with
      | inl p => simp [upperQuadMap, wQuadWt, PowerSeries.coeff_X]
      | inr q => simp [upperQuadMap, wQuadWt, hlead_eq e (j.succAbove q)]
    rw [hev_up i, hev_up 0]; exact hD_eq
  -- Check if `F_D` has a linear `W`-term (`F_D.coeff (single (inr q) 1) = 0` by `coeff_single_shiftFY`!):
  have hFD_no1 : ∀ u : Var10, F_D.coeff (Finsupp.single u 1) = 0 := fun u ↦ by
    rw [coeff_wHomogPart]; split_ifs
    · exact coeff_single_shiftFY hreg hβ hnt hsr u
    · rfl
  have hFD_zero : F_D = 0 := k3_quad_eq_zero hne' hFD_MA hFD_0 hFD_inv
  have hcm0 : F_D.coeff m₀ = 0 := by simp [hFD_zero]
  rw [coeff_wHomogPart, ite_eq_left rfl] at hcm0
  exact mem_support_iff.mp hm₀_mem hcm0

/-- Zariski-density propagation: if `shiftFY Q y = 0` on a nonempty Zariski-open locus (`R ≠ 0`),
then `eval (prof01w2w3 x₀ x₁ w₂ w₃) (killVarBT top4V Q) = 0` for ALL `x₀, x₁, w₂, w₃`! -/
private theorem eval_prof01w2w3_eq_zero_of_shiftFY_zero_on_open [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {R : MvPolynomial (Fin 4) K} (hR : R ≠ 0)
    (hopen : ∀ y : Fin 4 → K, MvPolynomial.eval y R ≠ 0 → shiftFY Q y = 0) :
    ∀ (x₀ x₁ : K) (w₂ : Pair4 → K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof01w2w3 x₀ x₁ w₂ w₃) (killVarBT top4V Q) = 0 := by
  intro x₀ x₁ w₂ w₃
  let H : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 1
      else if weight v = 1 then X 2
      else if weight v = 2 then C (w₂ (vertexToPair4 v))
      else if weight v = 3 then C (w₃ (missCoord4 v))
      else 0) (killVarBT top4V Q)
  have hHev (y : Fin 4 → K) : MvPolynomial.eval y H =
      MvPolynomial.eval (prof01w2w3 (y 1) (y 2) w₂ w₃) (killVarBT top4V Q) := by
    dsimp only [H]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof01w2w3; split_ifs <;> simp
  have hmul : R * H = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_mul, map_zero]
    by_cases hy : MvPolynomial.eval y R = 0
    · rw [hy, zero_mul]
    · have hFY0 := hopen y hy
      have h0 := congrArg (MvPolynomial.eval (fun u : Var10 ↦
        match u with | Sum.inl e => w₂ e - y 3 | Sum.inr q => w₃ q)) hFY0
      rw [eval_shiftFY, map_zero] at h0
      have heq : prof01w2w3 (y 1) (y 2) (fun e ↦ y 3 + (w₂ e - y 3)) w₃ = prof01w2w3 (y 1) (y 2) w₂ w₃ := by
        funext v; unfold prof01w2w3; split_ifs <;> simp
      rw [heq] at h0
      rw [hHev y, h0, mul_zero]
  have hH0 : H = 0 := (mul_eq_zero.mp hmul).resolve_left hR
  have := congrArg (MvPolynomial.eval ![0, x₀, x₁, 0]) hH0
  rw [hHev, map_zero] at this
  exact this

set_option maxHeartbeats 400000 in
/-- **Layer 3 Peel `(P1)` (All Degrees `d ≤ 16`):**
for any `Q` in `|N| = 0` normal form, `killVarBT top4V Q` vanishes identically on every profile
`(x₀, x₁, x₂, w₃, 0)` with arbitrary weight-3 values `w₃ : Fin 4 → K`! -/
theorem layer3_peel_P1 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0)
    (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0) :
    ∀ (x₀ x₁ x₂ : K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof012w x₀ x₁ x₂ w₃) (killVarBT top4V Q) = 0 := by
  classical
  -- Helper: `splitXPoly Q = 0`!
  have hX0 : splitXPoly Q = 0 := by
    have hmul : splitRegPoly Q * splitXPoly Q = 0 := by
      refine MvPolynomial.funext fun y ↦ ?_
      rw [map_mul, map_zero]
      by_cases hy : MvPolynomial.eval y (splitRegPoly Q) = 0
      · rw [hy, zero_mul]
      · have hsry := (eval_splitRegPoly_ne_zero_iff Q y).mp hy
        rw [eval_splitXPoly, ← splitProfX_eq_prof012w hβ, eval_killVarBT]
        have htop : splitProfX Q y top4V = 0 := by
          rw [splitProfX_eq_prof012w hβ]; simp [prof012w, prof01w2w3, show weight top4V = 4 by decide]
        have hupd : Function.update (splitProfX Q y) top4V 0 = splitProfX Q y := by
          rw [← htop, Function.update_eq_self]
        rw [hupd, eval_splitProfX_eq_zero hMA hΔ hsry.1, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hreg
  -- Step 1: Level 1 (`splitXPoly (pderiv (lagW3 q) Q) = 0` for all `q : Fin 4`)!
  have hL1 (q : Fin 4) : splitXPoly (pderiv (lagW3 q) Q) = 0 := by
    by_contra hne
    let R := splitRegPoly Q * splitXPoly (pderiv (lagW3 q) Q)
    have hR : R ≠ 0 := mul_ne_zero hreg hne
    have hall := eval_prof01w2w3_eq_zero_of_shiftFY_zero_on_open hR fun y hy ↦ by
      rw [map_mul, mul_ne_zero_iff] at hy
      have hsry := (eval_splitRegPoly_ne_zero_iff Q y).mp hy.1
      refine shiftFY_eq_zero_of_k3_lin hMA hc hΔ hreg hβ hnt hsry ⟨q, ?_⟩
      have h1 : (shiftGX Q y).coeff (Finsupp.single q 1) = MvPolynomial.eval 0 (pderiv q (shiftGX Q y)) := by
        rw [eval_zero_eq_coeff_zero]; simp [coeff_pderiv]
      rw [h1, pderiv_shiftGX, eval_shiftGX]
      have h2 : prof012w (y 0) (y 1) (y 2) (fun r ↦ y 3 + (0 : Fin 4 → K) r) = prof012w (y 0) (y 1) (y 2) (fun _ ↦ y 3) := by
        funext v; unfold prof012w prof01w2w3; split_ifs <;> simp
      rw [h2, ← eval_splitXPoly]; exact hy.2
    -- `hall` implies `shiftGX Q y = 0` for ALL `y`, contradicting `hne`!
    apply hne
    refine MvPolynomial.funext fun y ↦ ?_
    have hGX0 : shiftGX Q y = 0 := MvPolynomial.funext fun u ↦ by
      rw [eval_shiftGX, map_zero]; exact hall (y 0) (y 1) (fun _ ↦ y 2) (fun r ↦ y 3 + u r)
    have h1 := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv q P)) hGX0
    rw [pderiv_shiftGX, eval_shiftGX, map_zero, map_zero] at h1
    have h2 : prof012w (y 0) (y 1) (y 2) (fun r ↦ y 3 + (0 : Fin 4 → K) r) = prof012w (y 0) (y 1) (y 2) (fun _ ↦ y 3) := by
      funext v; unfold prof012w prof01w2w3; split_ifs <;> simp
    rw [h2, ← eval_splitXPoly] at h1
    rw [map_zero]; exact h1
  -- Step 2: Level 2 (`splitXPoly (pderiv (lagW3 p) (pderiv (lagW3 q) Q)) = 0` for all `p ≠ q`)!
  have hL2 (p q : Fin 4) (hpq : p ≠ q) : splitXPoly (pderiv (lagW3 p) (pderiv (lagW3 q) Q)) = 0 := by
    -- Helper: for ANY `y`, `wHomogPart 2 (shiftGX Q y) = g2Poly c₁ c₂`!
    have hcoeff2 (y : Fin 4 → K) (r s : Fin 4) (hrs : r ≠ s) :
        (shiftGX Q y).coeff (Finsupp.single r 1 + Finsupp.single s 1) =
          MvPolynomial.eval y (splitXPoly (pderiv (lagW3 r) (pderiv (lagW3 s) Q))) := by
      have h1 : (shiftGX Q y).coeff (Finsupp.single r 1 + Finsupp.single s 1) =
          MvPolynomial.eval 0 (pderiv r (pderiv s (shiftGX Q y))) := by
        rw [eval_zero_eq_coeff_zero, coeff_pderiv, coeff_pderiv]
        simp [Finsupp.single_eq_of_ne hrs.symm, add_comm]
      rw [h1, pderiv_shiftGX, pderiv_shiftGX, eval_shiftGX, eval_splitXPoly]
      refine congrArg (fun f ↦ MvPolynomial.eval f _) (funext fun v ↦ ?_)
      unfold prof012w prof01w2w3; split_ifs <;> simp
    have hsum_row (y : Fin 4 → K) (r : Fin 4) :
        ∑ s ∈ Finset.univ.erase r, MvPolynomial.eval y (splitXPoly (pderiv (lagW3 s) (pderiv (lagW3 r) Q))) = 0 := by
      have hd := congrArg (fun P ↦ MvPolynomial.eval y (pderiv 3 P)) (hL1 r)
      rw [map_zero, map_zero, pderiv_3_splitXPoly, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hd
      have hself : pderiv (lagW3 r) (pderiv (lagW3 r) Q) = 0 :=
        pderiv_pderiv_self_eq_zero_of_isMA hMA (lagW3 r)
      rw [hself, show splitXPoly (0 : MvPolynomial (Vertex 4) K) = 0 by simp [splitXPoly, killVarBT], map_zero, zero_add] at hd
      exact hd
    have hsymm (y : Fin 4 → K) (r s : Fin 4) :
        MvPolynomial.eval y (splitXPoly (pderiv (lagW3 r) (pderiv (lagW3 s) Q))) =
          MvPolynomial.eval y (splitXPoly (pderiv (lagW3 s) (pderiv (lagW3 r) Q))) := by
      rw [pderiv_comm_n0]
    have hquad_eq (y : Fin 4 → K) :
        let b (r s : Fin 4) := MvPolynomial.eval y (splitXPoly (pderiv (lagW3 r) (pderiv (lagW3 s) Q)))
        wHomogPart (fun _ ↦ 1) 2 (shiftGX Q y) = g2Poly (b 0 2) (b 0 1) (fun r ↦ X r) := by
      intro b
      have h0 : b 1 0 + b 2 0 + b 3 0 = 0 := by
        have := hsum_row y 0; rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide] at this
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linear_combination this
      have h1 : b 0 1 + b 2 1 + b 3 1 = 0 := by
        have := hsum_row y 1; rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide] at this
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linear_combination this
      have h2 : b 0 2 + b 1 2 + b 3 2 = 0 := by
        have := hsum_row y 2; rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide] at this
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linear_combination this
      have h3 : b 0 3 + b 1 3 + b 2 3 = 0 := by
        have := hsum_row y 3; rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide] at this
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linear_combination this
      have hs01 : b 1 0 = b 0 1 := hsymm y 1 0
      have hs02 : b 2 0 = b 0 2 := hsymm y 2 0
      have hs03 : b 3 0 = b 0 3 := hsymm y 3 0
      have hs12 : b 2 1 = b 1 2 := hsymm y 2 1
      have hs13 : b 3 1 = b 1 3 := hsymm y 3 1
      have hs23 : b 3 2 = b 2 3 := hsymm y 3 2
      have hb03 : b 0 3 = -(b 0 1 + b 0 2) := by linear_combination h0 - hs01 - hs02 - hs03
      have hb12 : b 1 2 = -(b 0 1 + b 0 2) := by
        have h2x : (2 : K) * (b 1 2 + b 0 1 + b 0 2) = 0 := by
          linear_combination h1 + h2 - h3 + hb03 - hs12 - hs13 - hs23
        have := (mul_eq_zero.mp h2x).resolve_left two_ne_zero; linear_combination this
      have hb13 : b 1 3 = b 0 2 := by linear_combination h1 - hs12 - hs13 - hb12
      have hb23 : b 2 3 = b 0 1 := by linear_combination h2 - hs23 - hb12
      -- Compare `coeff m` of both multiaffine degree-2 polynomials on `Fin 4`!
      refine MvPolynomial.funext fun u ↦ ?_
      have hdeg2_sum : wHomogPart (fun _ ↦ 1) 2 (shiftGX Q y) =
          C (b 0 1) * X 0 * X 1 + C (b 0 2) * X 0 * X 2 + C (b 0 3) * X 0 * X 3 +
          C (b 1 2) * X 1 * X 2 + C (b 1 3) * X 1 * X 3 + C (b 2 3) * X 2 * X 3 := by
        ext m
        have hmaG : IsMA (shiftGX Q y) := isMA_shiftGX hMA y
        have hcoeff_rhs (c : K) (r s : Fin 4) :
            (C c * X r * X s : MvPolynomial (Fin 4) K) = monomial (Finsupp.single r 1 + Finsupp.single s 1) c := by
          rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [mul_assoc]
        rw [hcoeff_rhs, hcoeff_rhs, hcoeff_rhs, hcoeff_rhs, hcoeff_rhs, hcoeff_rhs]
        rw [coeff_wHomogPart]
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
        by_cases hsum2 : m.sum (fun _ d ↦ 1 * d) = 2 ∧ ∀ r : Fin 4, m r ≤ 1
        · rw [ite_eq_left hsum2.1]
          have hpair : ∃ r s : Fin 4, r < s ∧ m = Finsupp.single r 1 + Finsupp.single s 1 := by
            have hs : m 0 + m 1 + m 2 + m 3 = 2 := by
              have h1' : m.sum (fun _ d ↦ 1 * d) = ∑ r : Fin 4, m r := by
                rw [Finsupp.sum_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ ↦ by simp)]
                simp
              rw [h1', Fin.sum_univ_four] at hsum2; exact hsum2.1
            have h0le := hsum2.2 0; have h1le := hsum2.2 1; have h2le := hsum2.2 2; have h3le := hsum2.2 3
            have hc0 : m 0 = 0 ∨ m 0 = 1 := by omega
            have hc1 : m 1 = 0 ∨ m 1 = 1 := by omega
            have hc2 : m 2 = 0 ∨ m 2 = 1 := by omega
            have hc3 : m 3 = 0 ∨ m 3 = 1 := by omega
            rcases hc0 with e0 | e0 <;> rcases hc1 with e1 | e1 <;> rcases hc2 with e2 | e2 <;> rcases hc3 with e3 | e3
            · omega
            · omega
            · omega
            · exact ⟨2, 3, by decide, by ext t; fin_cases t <;> simp [e0, e1, e2, e3]⟩
            · omega
            · exact ⟨1, 3, by decide, by ext t; fin_cases t <;> simp [e0, e1, e2, e3]⟩
            · exact ⟨1, 2, by decide, by ext t; fin_cases t <;> simp [e0, e1, e2, e3]⟩
            · omega
            · omega
            · exact ⟨0, 3, by decide, by ext t; fin_cases t <;> simp [e0, e1, e2, e3]⟩
            · exact ⟨0, 2, by decide, by ext t; fin_cases t <;> simp [e0, e1, e2, e3]⟩
            · omega
            · exact ⟨0, 1, by decide, by ext t; fin_cases t <;> simp [e0, e1, e2, e3]⟩
            · omega
            · omega
            · omega
          obtain ⟨r, s, hrs, rfl⟩ := hpair
          have hne_s (a b c d : Fin 4) (hab : a < b) (hcd : c < d) (hne : (a, b) ≠ (c, d)) :
              (Finsupp.single a 1 + Finsupp.single b 1 : Fin 4 →₀ ℕ) ≠ Finsupp.single c 1 + Finsupp.single d 1 := by
            intro heq
            apply hne
            have hval (t : Fin 4) : (if a = t then 1 else 0) + (if b = t then 1 else 0) =
                (if c = t then 1 else 0) + (if d = t then 1 else 0) := by
              have := congrFun (congrArg DFunLike.coe heq) t
              simpa [Finsupp.single_apply] using this
            have hab_ne : a ≠ b := ne_of_lt hab
            have ha : c = a ∨ d = a := by
              have := hval a; simp only [ite_true, ite_eq_right hab_ne.symm, add_zero] at this
              by_cases hca : c = a
              · exact Or.inl hca
              · by_cases hda : d = a
                · exact Or.inr hda
                · simp [hca, hda] at this
            have hb : c = b ∨ d = b := by
              have := hval b; simp only [ite_true, ite_eq_right hab_ne, zero_add] at this
              by_cases hcb : c = b
              · exact Or.inl hcb
              · by_cases hdb : d = b
                · exact Or.inr hdb
                · simp [hcb, hdb] at this
            rcases ha with rfl | rfl <;> rcases hb with h1 | h1
            · exact absurd h1 hab_ne
            · subst h1; rfl
            · subst h1; exact absurd (lt_trans hab hcd) (lt_irrefl _)
            · exact absurd h1 hab_ne
          have hrc : (r = 0 ∧ s = 1) ∨ (r = 0 ∧ s = 2) ∨ (r = 0 ∧ s = 3) ∨
              (r = 1 ∧ s = 2) ∨ (r = 1 ∧ s = 3) ∨ (r = 2 ∧ s = 3) :=
            (by decide : ∀ r' s' : Fin 4, r' < s' → (r' = 0 ∧ s' = 1) ∨ (r' = 0 ∧ s' = 2) ∨
              (r' = 0 ∧ s' = 3) ∨ (r' = 1 ∧ s' = 2) ∨ (r' = 1 ∧ s' = 3) ∨ (r' = 2 ∧ s' = 3)) r s hrs
          rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hcoeff2 y 0 1 (by decide)]
            simp [hne_s 0 2 0 1 (by decide) (by decide) (by decide),
              hne_s 0 3 0 1 (by decide) (by decide) (by decide),
              hne_s 1 2 0 1 (by decide) (by decide) (by decide),
              hne_s 1 3 0 1 (by decide) (by decide) (by decide),
              hne_s 2 3 0 1 (by decide) (by decide) (by decide), b]
          · rw [hcoeff2 y 0 2 (by decide)]
            simp [hne_s 0 1 0 2 (by decide) (by decide) (by decide),
              hne_s 0 3 0 2 (by decide) (by decide) (by decide),
              hne_s 1 2 0 2 (by decide) (by decide) (by decide),
              hne_s 1 3 0 2 (by decide) (by decide) (by decide),
              hne_s 2 3 0 2 (by decide) (by decide) (by decide), b]
          · rw [hcoeff2 y 0 3 (by decide)]
            simp [hne_s 0 1 0 3 (by decide) (by decide) (by decide),
              hne_s 0 2 0 3 (by decide) (by decide) (by decide),
              hne_s 1 2 0 3 (by decide) (by decide) (by decide),
              hne_s 1 3 0 3 (by decide) (by decide) (by decide),
              hne_s 2 3 0 3 (by decide) (by decide) (by decide), b]
          · rw [hcoeff2 y 1 2 (by decide)]
            simp [hne_s 0 1 1 2 (by decide) (by decide) (by decide),
              hne_s 0 2 1 2 (by decide) (by decide) (by decide),
              hne_s 0 3 1 2 (by decide) (by decide) (by decide),
              hne_s 1 3 1 2 (by decide) (by decide) (by decide),
              hne_s 2 3 1 2 (by decide) (by decide) (by decide), b]
          · rw [hcoeff2 y 1 3 (by decide)]
            simp [hne_s 0 1 1 3 (by decide) (by decide) (by decide),
              hne_s 0 2 1 3 (by decide) (by decide) (by decide),
              hne_s 0 3 1 3 (by decide) (by decide) (by decide),
              hne_s 1 2 1 3 (by decide) (by decide) (by decide),
              hne_s 2 3 1 3 (by decide) (by decide) (by decide), b]
          · rw [hcoeff2 y 2 3 (by decide)]
            simp [hne_s 0 1 2 3 (by decide) (by decide) (by decide),
              hne_s 0 2 2 3 (by decide) (by decide) (by decide),
              hne_s 0 3 2 3 (by decide) (by decide) (by decide),
              hne_s 1 2 2 3 (by decide) (by decide) (by decide),
              hne_s 1 3 2 3 (by decide) (by decide) (by decide), b]
        · have hnot_eq (r s : Fin 4) (hrs : r ≠ s) : Finsupp.single r 1 + Finsupp.single s 1 ≠ m := by
            intro heq; apply hsum2; subst heq
            refine ⟨by rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]; simp, fun t ↦ ?_⟩
            by_cases htr : t = r
            · subst htr; simp [Finsupp.single_eq_of_ne hrs]
            · by_cases hts : t = s
              · subst hts; simp [Finsupp.single_eq_of_ne (Ne.symm hrs)]
              · simp [Finsupp.single_eq_of_ne htr, Finsupp.single_eq_of_ne hts]
          rw [ite_eq_right (hnot_eq 0 1 (by decide)), ite_eq_right (hnot_eq 0 2 (by decide)),
            ite_eq_right (hnot_eq 0 3 (by decide)), ite_eq_right (hnot_eq 1 2 (by decide)),
            ite_eq_right (hnot_eq 1 3 (by decide)), ite_eq_right (hnot_eq 2 3 (by decide))]
          simp only [add_zero]
          split_ifs with hs2
          · by_contra hne_c
            apply hsum2
            exact ⟨hs2, fun r ↦ (monomial_le_degreeOf r (mem_support_iff.mpr hne_c)).trans (hmaG r)⟩
          · rfl
      rw [hdeg2_sum, hb03, hb12, hb13, hb23]
      unfold g2Poly
      simp only [map_add, map_mul, map_sub, eval_C, eval_X]
      ring
    -- Now prove `hL2 p q hpq` by contradiction!
    by_contra hne
    let R := splitRegPoly Q * splitXPoly (pderiv (lagW3 p) (pderiv (lagW3 q) Q))
    have hR : R ≠ 0 := mul_ne_zero hreg hne
    have hall := eval_prof01w2w3_eq_zero_of_shiftFY_zero_on_open hR fun y hy ↦ by
      rw [map_mul, mul_ne_zero_iff] at hy
      have hsry := (eval_splitRegPoly_ne_zero_iff Q y).mp hy.1
      have hlin0 (r : Fin 4) : (shiftGX Q y).coeff (Finsupp.single r 1) = 0 := by
        have h1 : (shiftGX Q y).coeff (Finsupp.single r 1) = MvPolynomial.eval 0 (pderiv r (shiftGX Q y)) := by
          rw [eval_zero_eq_coeff_zero]; simp [coeff_pderiv]
        rw [h1, pderiv_shiftGX, eval_shiftGX]
        have h2 : prof012w (y 0) (y 1) (y 2) (fun t ↦ y 3 + (0 : Fin 4 → K) t) = prof012w (y 0) (y 1) (y 2) (fun _ ↦ y 3) := by
          funext v; unfold prof012w prof01w2w3; split_ifs <;> simp
        rw [h2, ← eval_splitXPoly, hL1 r, map_zero]
      have hq_ne : MvPolynomial.eval y (splitXPoly (pderiv (lagW3 0) (pderiv (lagW3 2) Q))) ≠ 0 ∨
          MvPolynomial.eval y (splitXPoly (pderiv (lagW3 0) (pderiv (lagW3 1) Q))) ≠ 0 := by
        by_contra h00; push Not at h00
        have hq0 := hquad_eq y
        dsimp only at hq0
        rw [h00.1, h00.2] at hq0
        have hgz : g2Poly (0 : K) 0 (fun r : Fin 4 ↦ (X r : MvPolynomial (Fin 4) K)) = 0 := by
          unfold g2Poly; simp
        rw [hgz] at hq0
        have hcpq := congrArg (fun P : MvPolynomial (Fin 4) K ↦ P.coeff (Finsupp.single p 1 + Finsupp.single q 1)) hq0
        rw [coeff_wHomogPart, AddMonoidAlgebra.coeff_zero] at hcpq
        have hs2 : (Finsupp.single p 1 + Finsupp.single q 1 : Fin 4 →₀ ℕ).sum (fun _ d ↦ 1 * d) = 2 := by
          rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]; simp
        rw [ite_eq_left hs2, hcoeff2 y p q hpq] at hcpq
        exact hy.2 hcpq
      exact shiftFY_eq_zero_of_k3_quad hMA hc hΔ hreg hβ hnt hsry hlin0 hq_ne (hquad_eq y)
    apply hne
    refine MvPolynomial.funext fun y ↦ ?_
    have hGX0 : shiftGX Q y = 0 := MvPolynomial.funext fun u ↦ by
      rw [eval_shiftGX, map_zero]; exact hall (y 0) (y 1) (fun _ ↦ y 2) (fun r ↦ y 3 + u r)
    have h1 := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv p (pderiv q P))) hGX0
    rw [pderiv_shiftGX, pderiv_shiftGX, eval_shiftGX, map_zero, map_zero, map_zero] at h1
    have h2 : prof012w (y 0) (y 1) (y 2) (fun t ↦ y 3 + (0 : Fin 4 → K) t) = prof012w (y 0) (y 1) (y 2) (fun _ ↦ y 3) := by
      funext v; unfold prof012w prof01w2w3; split_ifs <;> simp
    rw [h2, ← eval_splitXPoly] at h1
    rw [map_zero]; exact h1
  -- Step 3: Level 3 (`splitXPoly (pderiv (lagW3 r) (pderiv (lagW3 p) (pderiv (lagW3 q) Q))) = 0` for distinct `r, p, q`)!
  have hL3 (y : Fin 4 → K) (p q r : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
      MvPolynomial.eval y (splitXPoly (pderiv (lagW3 p) (pderiv (lagW3 q) (pderiv (lagW3 r) Q)))) = 0 := by
    let c (s : Fin 4) : K :=
      MvPolynomial.eval y (splitXPoly (pderiv (lagW3 (s.succAbove 0))
        (pderiv (lagW3 (s.succAbove 1)) (pderiv (lagW3 (s.succAbove 2)) Q))))
    have hpair_sum (u v : Fin 4) (huv : u ≠ v) :
        ∑ t ∈ (Finset.univ.erase u).erase v,
          MvPolynomial.eval y (splitXPoly (pderiv (lagW3 t) (pderiv (lagW3 u) (pderiv (lagW3 v) Q)))) = 0 := by
      have hd := congrArg (fun P ↦ MvPolynomial.eval y (pderiv 3 P)) (hL2 u v huv)
      rw [map_zero, map_zero, pderiv_3_splitXPoly, map_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩)] at hd
      have hu0 : pderiv (lagW3 u) (pderiv (lagW3 u) (pderiv (lagW3 v) Q)) = 0 :=
        pderiv_pderiv_self_eq_zero_of_isMA (isMA_pderiv hMA _) (lagW3 u)
      have hv0 : pderiv (lagW3 v) (pderiv (lagW3 u) (pderiv (lagW3 v) Q)) = 0 := by
        rw [pderiv_comm_n0 (lagW3 u) (lagW3 v) Q]
        exact pderiv_pderiv_self_eq_zero_of_isMA (isMA_pderiv hMA _) (lagW3 v)
      rw [hu0, hv0, show splitXPoly (0 : MvPolynomial (Vertex 4) K) = 0 by simp [splitXPoly, killVarBT],
        map_zero, zero_add, zero_add] at hd
      exact hd
    -- Fast 10-line permutation invariance of 3 partial derivatives (ZERO `fin_cases`!):
    have heq_perm (a₁ a₂ a₃ b₁ b₂ b₃ : Fin 4) (hset : ({a₁, a₂, a₃} : Finset (Fin 4)) = {b₁, b₂, b₃})
        (hd1 : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) (hd2 : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃) :
        pderiv (lagW3 a₁) (pderiv (lagW3 a₂) (pderiv (lagW3 a₃) Q)) =
          pderiv (lagW3 b₁) (pderiv (lagW3 b₂) (pderiv (lagW3 b₃) Q)) := by
      have hcases : (a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) ∨ (a₁ = b₁ ∧ a₂ = b₃ ∧ a₃ = b₂) ∨
          (a₁ = b₂ ∧ a₂ = b₁ ∧ a₃ = b₃) ∨ (a₁ = b₂ ∧ a₂ = b₃ ∧ a₃ = b₁) ∨
          (a₁ = b₃ ∧ a₂ = b₁ ∧ a₃ = b₂) ∨ (a₁ = b₃ ∧ a₂ = b₂ ∧ a₃ = b₁) := by
        revert a₁ a₂ a₃ b₁ b₂ b₃ hset hd1 hd2; decide
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rfl
      · rw [pderiv_comm_n0 (lagW3 a₂) (lagW3 a₃)]
      · rw [pderiv_comm_n0 (lagW3 a₁) (lagW3 a₂)]
      · rw [pderiv_comm_n0 (lagW3 a₂) (lagW3 a₃), pderiv_comm_n0 (lagW3 a₁) (lagW3 a₃)]
      · rw [pderiv_comm_n0 (lagW3 a₁) (lagW3 a₂), pderiv_comm_n0 (lagW3 a₁) (lagW3 a₃)]
      · rw [pderiv_comm_n0 (lagW3 a₁) (lagW3 a₂), pderiv_comm_n0 (lagW3 a₁) (lagW3 a₃),
          pderiv_comm_n0 (lagW3 a₂) (lagW3 a₃)]
    have h01 : c 3 + c 2 = 0 := by
      have h := hpair_sum 0 1 (by decide)
      rw [show ((Finset.univ.erase (0 : Fin 4)).erase 1) = {2, 3} by decide, Finset.sum_pair (by decide)] at h
      have e1 : pderiv (lagW3 2) (pderiv (lagW3 0) (pderiv (lagW3 1) Q)) =
          pderiv (lagW3 ((3 : Fin 4).succAbove 0)) (pderiv (lagW3 ((3 : Fin 4).succAbove 1)) (pderiv (lagW3 ((3 : Fin 4).succAbove 2)) Q)) :=
        heq_perm 2 0 1 0 1 2 (by decide) (by decide) (by decide)
      have e2 : pderiv (lagW3 3) (pderiv (lagW3 0) (pderiv (lagW3 1) Q)) =
          pderiv (lagW3 ((2 : Fin 4).succAbove 0)) (pderiv (lagW3 ((2 : Fin 4).succAbove 1)) (pderiv (lagW3 ((2 : Fin 4).succAbove 2)) Q)) :=
        heq_perm 3 0 1 0 1 3 (by decide) (by decide) (by decide)
      rw [e1, e2] at h; exact h
    have h02 : c 3 + c 1 = 0 := by
      have h := hpair_sum 0 2 (by decide)
      rw [show ((Finset.univ.erase (0 : Fin 4)).erase 2) = {1, 3} by decide, Finset.sum_pair (by decide)] at h
      have e1 : pderiv (lagW3 1) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) =
          pderiv (lagW3 ((3 : Fin 4).succAbove 0)) (pderiv (lagW3 ((3 : Fin 4).succAbove 1)) (pderiv (lagW3 ((3 : Fin 4).succAbove 2)) Q)) :=
        heq_perm 1 0 2 0 1 2 (by decide) (by decide) (by decide)
      have e2 : pderiv (lagW3 3) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) =
          pderiv (lagW3 ((1 : Fin 4).succAbove 0)) (pderiv (lagW3 ((1 : Fin 4).succAbove 1)) (pderiv (lagW3 ((1 : Fin 4).succAbove 2)) Q)) :=
        heq_perm 3 0 2 0 2 3 (by decide) (by decide) (by decide)
      rw [e1, e2] at h; exact h
    have h03 : c 2 + c 1 = 0 := by
      have h := hpair_sum 0 3 (by decide)
      rw [show ((Finset.univ.erase (0 : Fin 4)).erase 3) = {1, 2} by decide, Finset.sum_pair (by decide)] at h
      have e1 : pderiv (lagW3 1) (pderiv (lagW3 0) (pderiv (lagW3 3) Q)) =
          pderiv (lagW3 ((2 : Fin 4).succAbove 0)) (pderiv (lagW3 ((2 : Fin 4).succAbove 1)) (pderiv (lagW3 ((2 : Fin 4).succAbove 2)) Q)) :=
        heq_perm 1 0 3 0 1 3 (by decide) (by decide) (by decide)
      have e2 : pderiv (lagW3 2) (pderiv (lagW3 0) (pderiv (lagW3 3) Q)) =
          pderiv (lagW3 ((1 : Fin 4).succAbove 0)) (pderiv (lagW3 ((1 : Fin 4).succAbove 1)) (pderiv (lagW3 ((1 : Fin 4).succAbove 2)) Q)) :=
        heq_perm 2 0 3 0 2 3 (by decide) (by decide) (by decide)
      rw [e1, e2] at h; exact h
    have h12 : c 3 + c 0 = 0 := by
      have h := hpair_sum 1 2 (by decide)
      rw [show ((Finset.univ.erase (1 : Fin 4)).erase 2) = {0, 3} by decide, Finset.sum_pair (by decide)] at h
      have e1 : pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) Q)) =
          pderiv (lagW3 ((3 : Fin 4).succAbove 0)) (pderiv (lagW3 ((3 : Fin 4).succAbove 1)) (pderiv (lagW3 ((3 : Fin 4).succAbove 2)) Q)) :=
        heq_perm 0 1 2 0 1 2 (by decide) (by decide) (by decide)
      have e2 : pderiv (lagW3 3) (pderiv (lagW3 1) (pderiv (lagW3 2) Q)) =
          pderiv (lagW3 ((0 : Fin 4).succAbove 0)) (pderiv (lagW3 ((0 : Fin 4).succAbove 1)) (pderiv (lagW3 ((0 : Fin 4).succAbove 2)) Q)) :=
        heq_perm 3 1 2 1 2 3 (by decide) (by decide) (by decide)
      rw [e1, e2] at h; exact h
    have hc3 : c 3 = 0 := (mul_eq_zero.mp (show (2 : K) * c 3 = 0 by linear_combination h01 + h02 - h03)).resolve_left two_ne_zero
    have hc2 : c 2 = 0 := by linear_combination h01 - hc3
    have hc1 : c 1 = 0 := by linear_combination h02 - hc3
    have hc0 : c 0 = 0 := by linear_combination h12 - hc3
    have hex_s : ∃ s : Fin 4, ({p, q, r} : Finset (Fin 4)) = {s.succAbove 0, s.succAbove 1, s.succAbove 2} := by
      revert p q r hpq hpr hqr; decide
    obtain ⟨s, hs⟩ := hex_s
    rw [heq_perm p q r (s.succAbove 0) (s.succAbove 1) (s.succAbove 2) hs ⟨hpq, hpr, hqr⟩
      ((by decide : ∀ s' : Fin 4, s'.succAbove 0 ≠ s'.succAbove 1 ∧ s'.succAbove 0 ≠ s'.succAbove 2 ∧ s'.succAbove 1 ≠ s'.succAbove 2) s)]
    change c s = 0
    match s with
    | 0 => exact hc0
    | 1 => exact hc1
    | 2 => exact hc2
    | 3 => exact hc3
  -- Step 4: For EVERY `y`, `shiftGX Q y = 0`!
  have hGX_all (y : Fin 4 → K) : shiftGX Q y = 0 := by
    have hmaG : IsMA (shiftGX Q y) := isMA_shiftGX hMA y
    -- Show every monomial `m ≠ (1,1,1,1)` has `(shiftGX Q y).coeff m = 0`:
    have hc_lt4 (m : Fin 4 →₀ ℕ) (hlt : m.sum (fun _ d ↦ d) < 4) : (shiftGX Q y).coeff m = 0 := by
      by_contra hne
      have hle1 (r : Fin 4) : m r ≤ 1 := (monomial_le_degreeOf r (mem_support_iff.mpr hne)).trans (hmaG r)
      have hs : m 0 + m 1 + m 2 + m 3 = m.sum (fun _ d ↦ d) := by
        rw [Finsupp.sum_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ ↦ rfl), Fin.sum_univ_four]
      have h0 := hle1 0; have h1 := hle1 1; have h2 := hle1 2; have h3 := hle1 3
      -- Helper to evaluate `coeff` via `pderiv`:
      have hc0 : (shiftGX Q y).coeff 0 = 0 := by
        rw [← eval_zero_eq_coeff_zero, eval_shiftGX]
        have h2' : prof012w (y 0) (y 1) (y 2) (fun t ↦ y 3 + (0 : Fin 4 → K) t) = prof012w (y 0) (y 1) (y 2) (fun _ ↦ y 3) := by
          funext v; unfold prof012w prof01w2w3; split_ifs <;> simp
        rw [h2', ← eval_splitXPoly, hX0, map_zero]
      have hc1 (q : Fin 4) : (shiftGX Q y).coeff (Finsupp.single q 1) = 0 := by
        have := congrArg (MvPolynomial.eval y) (hL1 q)
        rw [map_zero, eval_splitXPoly] at this
        have h1' : (shiftGX Q y).coeff (Finsupp.single q 1) = MvPolynomial.eval 0 (pderiv q (shiftGX Q y)) := by
          rw [eval_zero_eq_coeff_zero]; simp [coeff_pderiv]
        rw [h1', pderiv_shiftGX, eval_shiftGX]
        have h2' : prof012w (y 0) (y 1) (y 2) (fun t ↦ y 3 + (0 : Fin 4 → K) t) = prof012w (y 0) (y 1) (y 2) (fun _ ↦ y 3) := by
          funext v; unfold prof012w prof01w2w3; split_ifs <;> simp
        rw [h2']; exact this
      have hc2 (p q : Fin 4) (hpq : p ≠ q) : (shiftGX Q y).coeff (Finsupp.single p 1 + Finsupp.single q 1) = 0 := by
        have := congrArg (MvPolynomial.eval y) (hL2 p q hpq)
        rw [map_zero, eval_splitXPoly] at this
        have h1' : (shiftGX Q y).coeff (Finsupp.single p 1 + Finsupp.single q 1) =
            MvPolynomial.eval 0 (pderiv p (pderiv q (shiftGX Q y))) := by
          rw [eval_zero_eq_coeff_zero, coeff_pderiv, coeff_pderiv]; simp [Finsupp.single_eq_of_ne hpq.symm, add_comm]
        rw [h1', pderiv_shiftGX, pderiv_shiftGX, eval_shiftGX]
        have h2' : prof012w (y 0) (y 1) (y 2) (fun t ↦ y 3 + (0 : Fin 4 → K) t) = prof012w (y 0) (y 1) (y 2) (fun _ ↦ y 3) := by
          funext v; unfold prof012w prof01w2w3; split_ifs <;> simp
        rw [h2']; exact this
      have hc3 (p q r : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
          (shiftGX Q y).coeff (Finsupp.single p 1 + Finsupp.single q 1 + Finsupp.single r 1) = 0 := by
        have h1' : (shiftGX Q y).coeff (Finsupp.single p 1 + Finsupp.single q 1 + Finsupp.single r 1) =
            MvPolynomial.eval 0 (pderiv p (pderiv q (pderiv r (shiftGX Q y)))) := by
          rw [eval_zero_eq_coeff_zero, coeff_pderiv, coeff_pderiv, coeff_pderiv]
          simp [Finsupp.single_eq_of_ne hpq.symm, Finsupp.single_eq_of_ne hpr.symm,
            Finsupp.single_eq_of_ne hqr.symm, add_comm, add_left_comm]
        rw [h1', pderiv_shiftGX, pderiv_shiftGX, pderiv_shiftGX, eval_shiftGX]
        have h2' : prof012w (y 0) (y 1) (y 2) (fun t ↦ y 3 + (0 : Fin 4 → K) t) = prof012w (y 0) (y 1) (y 2) (fun _ ↦ y 3) := by
          funext v; unfold prof012w prof01w2w3; split_ifs <;> simp
        rw [h2', ← eval_splitXPoly]
        exact hL3 y p q r hpq hpr hqr
      have heq_of (a0 a1 a2 a3 : ℕ) (e0 : m 0 = a0) (e1 : m 1 = a1) (e2 : m 2 = a2) (e3 : m 3 = a3) :
          m = a0 • Finsupp.single 0 1 + a1 • Finsupp.single 1 1 + a2 • Finsupp.single 2 1 + a3 • Finsupp.single 3 1 := by
        ext t; fin_cases t <;> simp [e0, e1, e2, e3]
      have b0 : m 0 = 0 ∨ m 0 = 1 := by omega
      have b1 : m 1 = 0 ∨ m 1 = 1 := by omega
      have b2 : m 2 = 0 ∨ m 2 = 1 := by omega
      have b3 : m 3 = 0 ∨ m 3 = 1 := by omega
      rcases b0 with e0 | e0 <;> rcases b1 with e1 | e1 <;> rcases b2 with e2 | e2 <;> rcases b3 with e3 | e3 <;>
        have hm := heq_of _ _ _ _ e0 e1 e2 e3 <;>
        simp only [zero_smul, one_smul, zero_add, add_zero] at hm
      · rw [hm] at hne; exact hne hc0
      · rw [hm] at hne; exact hne (hc1 3)
      · rw [hm] at hne; exact hne (hc1 2)
      · rw [hm] at hne; exact hne (hc2 2 3 (by decide))
      · rw [hm] at hne; exact hne (hc1 1)
      · rw [hm] at hne; exact hne (hc2 1 3 (by decide))
      · rw [hm] at hne; exact hne (hc2 1 2 (by decide))
      · rw [hm] at hne; exact hne (hc3 1 2 3 (by decide) (by decide) (by decide))
      · rw [hm] at hne; exact hne (hc1 0)
      · rw [hm] at hne; exact hne (hc2 0 3 (by decide))
      · rw [hm] at hne; exact hne (hc2 0 2 (by decide))
      · rw [hm] at hne; exact hne (hc3 0 2 3 (by decide) (by decide) (by decide))
      · rw [hm] at hne; exact hne (hc2 0 1 (by decide))
      · rw [hm] at hne; exact hne (hc3 0 1 3 (by decide) (by decide) (by decide))
      · rw [hm] at hne; exact hne (hc3 0 1 2 (by decide) (by decide) (by decide))
      · omega
    -- Now `shiftGX Q y = C c4 * X 0 * X 1 * X 2 * X 3`; evaluate at `(1, 1, 1, 1)` to kill `c4 = 0`!
    let m4 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
    have htop_eq : shiftGX Q y = monomial m4 ((shiftGX Q y).coeff m4) := by
      ext m
      rw [coeff_monomial]
      by_cases hm4 : m = m4
      · subst hm4; simp
      · rw [ite_eq_right (Ne.symm hm4)]
        by_contra hne
        have hle (r : Fin 4) : m r ≤ 1 := (monomial_le_degreeOf r (mem_support_iff.mpr hne)).trans (hmaG r)
        have hsum_le : m.sum (fun _ d ↦ d) ≤ 4 := by
          rw [Finsupp.sum_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ ↦ rfl), Fin.sum_univ_four]
          have := hle 0; have := hle 1; have := hle 2; have := hle 3; omega
        by_cases hlt4 : m.sum (fun _ d ↦ d) < 4
        · exact hne (hc_lt4 m hlt4)
        · apply hm4; ext r
          have hsum4 : m 0 + m 1 + m 2 + m 3 = 4 := by
            rw [Finsupp.sum_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ ↦ rfl), Fin.sum_univ_four] at hlt4 hsum_le
            omega
          have := hle 0; have := hle 1; have := hle 2; have := hle 3
          fin_cases r <;> simp [m4] <;> omega
    have hev1 : MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : K)) (shiftGX Q y) = 0 := by
      rw [eval_shiftGX]
      have h1 := congrArg (MvPolynomial.eval ![y 0, y 1, y 2, y 3 + 1]) hX0
      rw [eval_splitXPoly, map_zero] at h1
      exact h1
    rw [htop_eq, eval_monomial] at hev1
    have hprod1 : (m4.prod fun _ e ↦ (1 : K) ^ e) = 1 := by
      rw [Finsupp.prod]; exact Finset.prod_eq_one fun _ _ ↦ one_pow _
    rw [hprod1, mul_one] at hev1
    rw [htop_eq, hev1, map_zero]
  intro x₀ x₁ x₂ w₃
  have h := congrArg (MvPolynomial.eval w₃) (hGX_all ![x₀, x₁, x₂, 0])
  rw [eval_shiftGX, map_zero] at h
  simpa [prof012w, prof01w2w3] using h

set_option maxHeartbeats 400000 in
/-- **Layer 3 Peel `(P2)` (All Degrees `d ≤ 16`):**
for any `Q` in `|N| = 0` normal form, `killVarBT top4V Q` vanishes identically on every profile
`(x₀, x₁, w₂, 0, 0)` with arbitrary weight-2 values `w₂ : Pair4 → K`! -/
theorem layer3_peel_P2 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0)
    (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0) :
    ∀ (x₀ x₁ : K) (w₂ : Pair4 → K),
      MvPolynomial.eval (prof01w2 x₀ x₁ w₂) (killVarBT top4V Q) = 0 := by
  classical
  have hP1 := layer3_peel_P1 hMA hc hΔ hreg hβ hnt
  -- For EVERY split-regular `x`, `F0 := shiftFY Q x` evaluated at `W = 0` vanishes identically!
  have hF0_zero (x : Fin 4 → K) (hsr : IsSplitRegular Q x) :
      eval₂ C (fun u : Var10 ↦ match u with | Sum.inl p => (X (Sum.inl p) : MvPolynomial Var10 K) | Sum.inr _ => 0)
        (shiftFY Q x) = 0 := by
    let F0 : MvPolynomial Var10 K :=
      eval₂ C (fun u : Var10 ↦ match u with | Sum.inl p => X (Sum.inl p) | Sum.inr _ => 0) (shiftFY Q x)
    have hGX0 : shiftGX Q x = 0 := MvPolynomial.funext fun u ↦ by
      rw [eval_shiftGX, map_zero]; exact hP1 (x 0) (x 1) (x 2) (fun q ↦ x 3 + u q)
    have hZ0 (e : Edge5 → K) (j : Fin 5) : genLowerZ Q x (edge3Curve e) j = 0 := by
      unfold genLowerZ
      rw [eval₂_lowerB4_edge3Curve hMA x e j, hGX0, eval₂_zero, neg_zero, zero_mul]
    have hup_eq (e : Edge5 → K) (i : Fin 5) :
        genUpBSer Q x (edge3Curve e) i 0 =
          eval₂ PowerSeries.C (fun u : Var10 ↦
            match u with | Sum.inl p => PowerSeries.C (e (upEdge5 i p)) * PowerSeries.X | Sum.inr _ => 0) F0 := by
      rw [eval₂_genUpBSer_edge3Curve]
      change _ = eval₂ PowerSeries.C _ (eval₂ C _ (shiftFY Q x))
      rw [eval₂_PS_eval₂_C]
      congr 1; funext u
      cases u with
      | inl p => simp
      | inr q => simp [hZ0 e (i.succAbove q)]
    have hF0_noW (q : Fin 4) : F0.degreeOf (Sum.inr q) = 0 := by
      dsimp only [F0]
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hmne := mem_support_iff.mp hm
      rw [(shiftFY Q x).as_sum, eval₂_sum, coeff_sum] at hmne
      obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
      rw [eval₂_monomial] at hs
      by_cases hhas : ∃ r : Fin 4, s (Sum.inr r) ≠ 0
      · obtain ⟨r, hr⟩ := hhas
        have hmem : Sum.inr r ∈ s.support := Finsupp.mem_support_iff.mpr hr
        have hpr0 : (s.prod fun u d ↦ (match u with | Sum.inl p => (X (Sum.inl p) : MvPolynomial Var10 K) | Sum.inr _ => 0) ^ d) = 0 := by
          rw [Finsupp.prod]; exact Finset.prod_eq_zero hmem (by simp [zero_pow hr])
        rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at hs; exact absurd rfl hs
      · push Not at hhas
        have hpr_eq : (s.prod fun u d ↦ (match u with | Sum.inl p => (X (Sum.inl p) : MvPolynomial Var10 K) | Sum.inr _ => 0) ^ d) =
            monomial s 1 := by
          rw [monomial_eq, map_one, one_mul]
          refine Finsupp.prod_congr fun u hu ↦ ?_
          cases u with
          | inl p => rfl
          | inr r => exact absurd (hhas r) (Finsupp.mem_support_iff.mp hu)
        rw [hpr_eq, C_mul_monomial, mul_one, coeff_monomial] at hs
        split_ifs at hs with hsm
        · rw [← hsm, hhas q]
        · exact absurd rfl hs
    have hF0_0 : F0.coeff 0 = 0 := by
      rw [← eval_zero_eq_coeff_zero]
      dsimp only [F0]; rw [eval_eval₂]
      have hid : (MvPolynomial.eval (0 : Var10 → K)).comp C = RingHom.id K := by ext c; simp
      rw [hid]
      have hfn : (fun u : Var10 ↦ MvPolynomial.eval (0 : Var10 → K)
          (match u with | Sum.inl p => X (Sum.inl p) | Sum.inr _ => 0)) = 0 := by
        funext u; cases u <;> simp
      change MvPolynomial.eval _ (shiftFY Q x) = 0
      rw [hfn, eval_zero_eq_coeff_zero]
      exact coeff_zero_shiftFY hMA hΔ hβ hsr
    by_contra hF0_ne
    have hsupp_ne : F0.support.Nonempty := MvPolynomial.support_nonempty.mpr hF0_ne
    obtain ⟨m₀, hm₀_mem, hm₀_min⟩ :=
      Finset.exists_min_image F0.support (fun m ↦ m.sum (fun _ d ↦ d)) hsupp_ne
    let D : ℕ := m₀.sum (fun _ d ↦ d)
    let F_D : MvPolynomial Var10 K := wHomogPart (fun _ ↦ 1) D F0
    have hFD_0 : F_D.coeff 0 = 0 := by
      rw [coeff_wHomogPart]; split_ifs
      · exact hF0_0
      · rfl
    have hFD_noW (q : Fin 4) : F_D.degreeOf (Sum.inr q) = 0 := by
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hmne := mem_support_iff.mp hm
      rw [coeff_wHomogPart] at hmne
      split_ifs at hmne with h
      · exact (monomial_le_degreeOf (Sum.inr q) (mem_support_iff.mpr hmne)).trans (hF0_noW q).le
      · exact absurd rfl hmne
    have hFD_inv (i : Fin 5) :
        eval₂ C (fun u : Var10 ↦ match u with | Sum.inl p => X (upEdge5 i p) | Sum.inr _ => 0) F_D =
        eval₂ C (fun u : Var10 ↦ match u with | Sum.inl p => X (upEdge5 0 p) | Sum.inr _ => 0) F_D := by
      refine MvPolynomial.funext fun e ↦ ?_
      have hmin_F0 : ∀ m ∈ F0.support, D ≤ m.sum (fun _ d ↦ 1 * d) := fun m hm ↦ by simpa using hm₀_min m hm
      have hlead (j : Fin 5) :=
        coeff_eval₂_PS_of_min_wdeg (fun _ : Var10 ↦ 1) D F0 hmin_F0
          (fun u ↦ match u with | Sum.inl p => PowerSeries.C (e (upEdge5 j p)) * PowerSeries.X | Sum.inr _ => 0)
          (fun u k hk ↦ by
            have hk0 : k = 0 := by omega
            subst hk0; cases u <;> simp)
      have hlt_all (j : Fin 5) (k : ℕ) (hk : k < D) :
          PowerSeries.coeff k (genUpBSer Q x (edge3Curve e) j 0) = 0 := by
        rw [hup_eq e j]; exact (hlead j).1 k hk
      have hD_eq := coeff_genUpBSer_eq_of_lt_zero hMA hc hΔ hβ hsr e D hlt_all i
      rw [hup_eq e i, hup_eq e 0, (hlead i).2, (hlead 0).2] at hD_eq
      have hev (j : Fin 5) :
          MvPolynomial.eval e (eval₂ C (fun u : Var10 ↦ match u with | Sum.inl p => X (upEdge5 j p) | Sum.inr _ => 0) F_D) =
            MvPolynomial.eval (fun u ↦ PowerSeries.coeff 1 (match u with
              | Sum.inl p => PowerSeries.C (e (upEdge5 j p)) * PowerSeries.X | Sum.inr _ => 0)) F_D := by
        rw [eval_eval₂]
        have hid : (MvPolynomial.eval e).comp C = RingHom.id K := by ext c; simp
        rw [hid]; change MvPolynomial.eval _ F_D = _
        refine congrArg (fun g ↦ MvPolynomial.eval g F_D) (funext fun u ↦ ?_)
        cases u <;> simp
      rw [hev i, hev 0]; exact hD_eq
    have hFD_zero : F_D = 0 :=
      pure_V_invariant_eq_zero (fun i u ↦ match u with | Sum.inl p => X (upEdge5 i p) | Sum.inr _ => 0)
        (fun _ _ ↦ rfl) hFD_0 hFD_noW hFD_inv
    have hcm0 : F_D.coeff m₀ = 0 := by simp [hFD_zero]
    rw [coeff_wHomogPart, ite_eq_left (by simp [D])] at hcm0
    exact mem_support_iff.mp hm₀_mem hcm0
  -- Propagate from `splitRegPoly Q ≠ 0` to ALL `(x₀, x₁, w₂)`!
  intro x₀ x₁ w₂
  let H : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 1
      else if weight v = 1 then X 2
      else if weight v = 2 then C (w₂ (vertexToPair4 v))
      else 0) (killVarBT top4V Q)
  have hHev (y : Fin 4 → K) : MvPolynomial.eval y H =
      MvPolynomial.eval (prof01w2 (y 1) (y 2) w₂) (killVarBT top4V Q) := by
    dsimp only [H]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof01w2 prof01w2w3; split_ifs <;> simp
  have hmul : splitRegPoly Q * H = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_mul, map_zero]
    by_cases hy : MvPolynomial.eval y (splitRegPoly Q) = 0
    · rw [hy, zero_mul]
    · have hsry := (eval_splitRegPoly_ne_zero_iff Q y).mp hy
      have h0 := congrArg (MvPolynomial.eval (fun u : Var10 ↦
        match u with | Sum.inl p => w₂ p - y 3 | Sum.inr _ => 0)) (hF0_zero y hsry)
      rw [map_zero, eval_eval₂] at h0
      have hid : (MvPolynomial.eval (fun u : Var10 ↦
          match u with | Sum.inl p => w₂ p - y 3 | Sum.inr _ => 0)).comp C = RingHom.id K := by ext c; simp
      rw [hid] at h0
      change MvPolynomial.eval _ (shiftFY Q y) = 0 at h0
      have hfn : (fun u : Var10 ↦ MvPolynomial.eval (fun u' : Var10 ↦
          match u' with | Sum.inl p => w₂ p - y 3 | Sum.inr _ => 0)
          (match u with | Sum.inl p => X (Sum.inl p) | Sum.inr _ => 0)) =
        (fun u : Var10 ↦ match u with | Sum.inl p => w₂ p - y 3 | Sum.inr _ => 0) := by
        funext u; cases u <;> simp
      rw [hfn, eval_shiftFY] at h0
      have heq : prof01w2w3 (y 1) (y 2) (fun e ↦ y 3 + (w₂ e - y 3)) (fun _ ↦ 0) = prof01w2 (y 1) (y 2) w₂ := by
        funext v; unfold prof01w2 prof01w2w3; split_ifs <;> simp
      have hev0 : MvPolynomial.eval (prof01w2w3 (y 1) (y 2) (fun e ↦ y 3 + (w₂ e - y 3)) (fun _ ↦ 0)) (killVarBT top4V Q) = 0 := by
        simpa using h0
      rw [heq] at hev0
      rw [hHev y, hev0, mul_zero]
  have hH0 : H = 0 := (mul_eq_zero.mp hmul).resolve_left hreg
  have := congrArg (MvPolynomial.eval ![0, x₀, x₁, 0]) hH0
  rw [hHev, map_zero] at this
  exact this

end Layer3Peel

end IntegrableSystems.BHCC.GlobalO1Branch2W2
