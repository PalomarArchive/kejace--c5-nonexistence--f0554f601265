module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoDualDr
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# World II, Subcase S2, `DoublePoleVanish`: `Tg = {0, 3}` `S = {0, 4}` Linear-Algebra Engine (`World2S2FlatBotRevS2DegW3Two03Engine`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`) `S = {0, 4}` `kerImgClosure`
engine for `Tg = {0, 3}` (`g 0 ≠ 0`, `g 3 ≠ 0`, `g 1 = g 2 = 0`):

1. **Universal `s`-Domination & Row-Span Determinant Bridge (`Section 1`):**
   - `det_ne_zero_of_row_span`: if the 10 rows of `M : Matrix (Fin 10) (Fin 10) K` span `e10 0..9`,
     then `M.det ≠ 0`.
   - `exists_ne_zero_det_smul_add`: if `M_u.det ≠ 0`, then over any infinite field `K` there exists
     `s ≠ 0` such that `(s⁻¹ • M_u + M_v).det ≠ 0` (eliminating ALL `v`-casework along
     `a(s) = s⁻¹ • u + v`!).
   - `e10_mem_of_det_ne_zero` & `kerImgClosure_full15_of_full10_04`: lifts any `10 × 10` matrix
     of vectors in `kerImgClosure {0, 4} R b ∩ (W₂ ∪ W₃)` with `M.det ≠ 0` directly to full 15D
     closure (`∀ w, w top4V = 0 → w ∈ kerImgClosure {0, 4} R b`).
2. **The 6 Explicit `W₂ ∪ W₃` Seeds & 19-Entry Sparse Inverse (`Section 2`):**
   - `seedS1, seedS2, seedS3, seedD1, seedD2, seedD3`: explicit linear-in-`a` formulas for the
     six `W₂ ∪ W₃` seeds in `kerImgClosure {0, 4} R b`, with `mem_kerImgClosure` proofs.
   - `row_span_of_T40_orb9_e6` & `row_span_of_T40_orb9_u1`: the 19-entry sparse inverse proving
     that `T40^0..8(e0)` together with ANY vector `w` satisfying `u1 · w ≠ 0` spans all of
     `Fin 10 → K` (unconditionally for ALL `g 0 ≠ 0, g 3 ≠ 0`, including `g 0 = g 3`!).
3. **Explicit Full-Rank Matrices on All Three Fifth-Slot Orbits of `Tg = {0, 3}` (`Section 3`):**
   - `orbit1a` (`star0`, `u 0 + u 1 ≠ 0`), `orbit1b` (`star0`, `u 0 + u 1 = 0`),
   - `orbit2` (`star2 + spec3`, `u = ![0, -t, 0, t, 0, 0]`),
   - `orbit3` (`spec0 + spec3`, `u = ![0, t, -t, -t, t, 0]` when `g 0 ≠ g 3`, or when `g 0 = g 3`
     and `v` has a nonzero `u1`-dot on one of the 6 seeds).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K]

/-! ### Section 1: Universal `s`-Domination & Row-Span Determinant Bridge -/

/-- If every standard basis vector `e10 k` is a linear combination of the rows of `M`, then
`M.det ≠ 0`. -/
theorem det_ne_zero_of_row_span {M : Matrix (Fin 10) (Fin 10) K}
    (hspan : ∀ k : Fin 10, ∃ c : Fin 10 → K, (∑ j : Fin 10, c j • M j) = e10 k) :
    M.det ≠ 0 := by
  classical
  let C : Matrix (Fin 10) (Fin 10) K := Matrix.of fun k j ↦ (hspan k).choose j
  have hCM : C * M = 1 := by
    ext k m
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hk := congrFun (hspan k).choose_spec m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    have he10 : e10 k m = if k = m then (1 : K) else 0 := by
      fin_cases k <;> fin_cases m <;> rfl
    rw [he10] at hk
    exact hk
  intro hdet0
  have h1 := congrArg Matrix.det hCM
  rw [Matrix.det_mul, Matrix.det_one, hdet0, mul_zero] at h1
  exact zero_ne_one h1

/-- **Universal `s`-Domination Lemma:** if `M_u.det ≠ 0`, then over any infinite field `K` there
exists `s ≠ 0` such that `(s⁻¹ • M_u + M_v).det ≠ 0`. -/
theorem exists_ne_zero_det_smul_add [Infinite K]
    (M_u M_v : Matrix (Fin 10) (Fin 10) K) (hdet : M_u.det ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ (s⁻¹ • M_u + M_v).det ≠ 0 := by
  classical
  let P : Polynomial K :=
    (M_u.map (Polynomial.C : K →+* Polynomial K) +
      (Polynomial.X : Polynomial K) • M_v.map (Polynomial.C : K →+* Polynomial K)).det
  have hP_eval (s : K) : P.eval s = (M_u + s • M_v).det := by
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply, Polynomial.coe_evalRingHom]; ring
  have hP_ne : P ≠ 0 := by
    intro h0
    have h0' := hP_eval 0
    rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at h0'
    exact hdet h0'.symm
  have hXP_ne : Polynomial.X * P ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hP_ne
  obtain ⟨s, hs⟩ : ∃ s : K, (Polynomial.X * P).eval s ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : Set.Infinite (Set.univ : Set K) := Set.infinite_univ
    have hfin : {s : K | (Polynomial.X * P).eval s = 0}.Finite :=
      (Polynomial.X * P).roots.toFinset.finite_toSet.subset fun s hs' ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hXP_ne]
        exact hs'
    exact hinf (hfin.subset fun s _ ↦ hall s)
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at hs
  refine ⟨s, hs.1, ?_⟩
  have hsmul : s⁻¹ • M_u + M_v = s⁻¹ • (M_u + s • M_v) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hs.1]
  rw [hsmul, Matrix.det_smul, Fintype.card_fin, ← hP_eval s]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs.1)) hs.2

/-- If `M.det ≠ 0` and every row `M j` embeds into a submodule `U`, then every `embed10 (e10 k)`
lies in `U`. -/
theorem e10_mem_of_det_ne_zero {U : Submodule K (Vertex 4 → K)}
    {M : Matrix (Fin 10) (Fin 10) K} (hdet : M.det ≠ 0)
    (hrows : ∀ j : Fin 10, embed10 (M j) ∈ U) (k : Fin 10) :
    embed10 (e10 k) ∈ U := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have heq : e10 k = ∑ j : Fin 10, M⁻¹ k j • M j := by
    funext m
    have hkm := congrFun (congrFun hmul k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at hkm
    have he10 : e10 k m = if k = m then (1 : K) else 0 := by
      fin_cases k <;> fin_cases m <;> rfl
    rw [he10, ← hkm]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hem : embed10 (e10 k) = ∑ j : Fin 10, M⁻¹ k j • embed10 (M j) := by
    rw [heq]
    clear heq hmul hunit hdet hrows
    induction (Finset.univ : Finset (Fin 10)) using Finset.cons_induction with
    | empty => simp [embed10_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, embed10_add, embed10_smul, ih]
  rw [hem]
  exact U.sum_mem fun j _ ↦ U.smul_mem _ (hrows j)

/-- The canonical `S = {0, 4}` face pair for `Tg = {0, 3}`. -/
def S04 : Finset (Fin 5) := {0, 4}

theorem mem_S04_0 : (0 : Fin 5) ∈ S04 := by decide
theorem mem_S04_4 : (4 : Fin 5) ∈ S04 := by decide

private theorem v4_cases_ne_top_03 (v : Vertex 4) (hv : v ≠ top4V) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) := by
  revert v hv; decide

private theorem embed10_eq_sum_e10_03 (v : Fin 10 → K) :
    embed10 v = ∑ k : Fin 10, v k • embed10 (e10 k) := by
  funext u
  rw [Finset.sum_apply]
  by_cases hu : u = top4V
  · subst hu
    rw [embed10_apply_of_not_w23 _ (by decide)]
    symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Pi.smul_apply, embed10_apply_of_not_w23 _ (by decide), smul_zero]
  · rcases v4_cases_ne_top_03 u hu with rfl | ⟨p, rfl⟩ | ⟨k₀, rfl⟩
    · rw [embed10_apply_of_not_w23 _ (by decide)]
      symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Pi.smul_apply, embed10_apply_of_not_w23 _ (by decide), smul_zero]
    · have hnw : Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3 := by revert p; decide
      rw [embed10_apply_of_not_w23 _ hnw]
      symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Pi.smul_apply, embed10_apply_of_not_w23 _ hnw, smul_zero]
    · have he10_eq (k₁ k₂ : Fin 10) : (e10 k₁ k₂ : K) = if k₁ = k₂ then 1 else 0 := by
        fin_cases k₁ <;> fin_cases k₂ <;> rfl
      rw [embed10_apply_w23V, Finset.sum_eq_single k₀]
      · rw [Pi.smul_apply, embed10_apply_w23V, he10_eq, ite_eq_left rfl]
        simp
      · intro k _ hk
        rw [Pi.smul_apply, embed10_apply_w23V, he10_eq, ite_eq_right hk]
        simp
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot

/-- **Full 15D Closure from Full 10D `W₂ ∪ W₃` Closure on `S = {0, 4}`:**
if `g 0 ≠ 0`, `g 3 ≠ 0`, and all ten `embed10 (e10 k)` lie in `kerImgClosure S04 R b`, then EVERY
`w : Vertex 4 → K` with `w top4V = 0` lies in `kerImgClosure S04 R b`! -/
theorem kerImgClosure_full15_of_full10_04 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg0 : g 0 ≠ 0) (hg3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (h10 : ∀ k : Fin 10, embed10 (e10 k) ∈ kerImgClosure S04 R b) :
    ∀ w : Vertex 4 → K, w top4V = 0 → w ∈ kerImgClosure S04 R b := by
  have hmem10 (v : Fin 10 → K) : embed10 v ∈ kerImgClosure S04 R b := by
    rw [embed10_eq_sum_e10_03]
    exact (kerImgClosure S04 R b).sum_mem fun k _ ↦ (kerImgClosure S04 R b).smul_mem _ (h10 k)
  have hbot : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure S04 R b :=
    bot4V_mem_kerImgClosure_of_pair R b S04 a g hW23 mem_S04_0 mem_S04_4 (by decide)
  have hsing (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S04 R b := by
    have h_of_u5 (u₅ : Vertex 5) (hu2 : Cube.weight u₅ = 2) (j i : Fin 5)
        (hiS : i ∈ S04) (hjS : j ∈ S04) (hjInv : FaceInv g j)
        (hj : u₅ j = false) (hi : u₅ i = true) (hrem : Fin.removeNth i u₅ = singV p) :
        (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S04 R b := by
      have hlift := w1Lift_mem_kerImgClosure_of_S R b S04 a g hW23 hu2 hiS hjS hjInv hj hi
      rw [hrem] at hlift
      have hsub := (kerImgClosure S04 R b).sub_mem hlift (hmem10 (vw2Vec g a u₅ j i))
      simpa using hsub
    fin_cases p
    · exact h_of_u5 ![true, true, false, false, false] (by decide) 4 0 mem_S04_0 mem_S04_4
        hg3 (by decide) (by decide) (by decide)
    · exact h_of_u5 ![true, false, true, false, false] (by decide) 4 0 mem_S04_0 mem_S04_4
        hg3 (by decide) (by decide) (by decide)
    · exact h_of_u5 ![true, false, false, true, false] (by decide) 4 0 mem_S04_0 mem_S04_4
        hg3 (by decide) (by decide) (by decide)
    · exact h_of_u5 ![false, false, false, true, true] (by decide) 0 4 mem_S04_4 mem_S04_0
        hg0 (by decide) (by decide) (by decide)
  intro w hw_top
  have hw_eq : w = w bot4V • Pi.single bot4V (1 : K) +
      (∑ p : Fin 4, w (singV p) • Pi.single (singV p) (1 : K)) +
      embed10 (fun k ↦ w (w23V k)) := by
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    by_cases hut : u = top4V
    · subst hut
      rw [hw_top, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : top4V ≠ bot4V),
        embed10_apply_of_not_w23 _ (by decide)]
      have h0 : ∑ p : Fin 4, w (singV p) * (Pi.single (singV p) (1 : K) : Vertex 4 → K) top4V = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert p; decide : top4V ≠ singV p),
            mul_zero]
      rw [h0]; ring
    · rcases v4_cases_ne_top_03 u hut with rfl | ⟨p₀, rfl⟩ | ⟨k₀, rfl⟩
      · rw [Pi.single_eq_same, embed10_apply_of_not_w23 _ (by decide)]
        have h0 : ∑ p : Fin 4, w (singV p) * (Pi.single (singV p) (1 : K) : Vertex 4 → K) bot4V = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert p; decide : bot4V ≠ singV p),
              mul_zero]
        rw [h0]; ring
      · have hnw : Cube.weight (singV p₀) ≠ 2 ∧ Cube.weight (singV p₀) ≠ 3 := by revert p₀; decide
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert p₀; decide : singV p₀ ≠ bot4V),
          embed10_apply_of_not_w23 _ hnw, Finset.sum_eq_single p₀]
        · rw [Pi.single_eq_same]; ring
        · intro p _ hp
          have hne : singV p₀ ≠ singV p := by revert p₀ p hp; decide
          rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
      · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert k₀; decide : w23V k₀ ≠ bot4V),
          embed10_apply_w23V]
        have h0 : ∑ p : Fin 4, w (singV p) * (Pi.single (singV p) (1 : K) : Vertex 4 → K) (w23V k₀) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            have hne : w23V k₀ ≠ singV p := by revert k₀ p; decide
            rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero]
        rw [h0]; ring
  rw [hw_eq]
  refine (kerImgClosure S04 R b).add_mem
    ((kerImgClosure S04 R b).add_mem ((kerImgClosure S04 R b).smul_mem _ hbot)
      ((kerImgClosure S04 R b).sum_mem fun p _ ↦ (kerImgClosure S04 R b).smul_mem _ (hsing p)))
    (hmem10 _)

/-! ### Section 2: Explicit `Tg = {0, 3}` Seeds & 19-Entry Sparse Inverse -/

/-- `g`-vector with support `{0, 3}`: `g03 g0 g3 = ![g0, 0, 0, g3]`. -/
def g03 (g₀ g₃ : K) : Fin 4 → K := ![g₀, 0, 0, g₃]

/-- Forward operator `T_{4,0}` on `W₂ ∪ W₃` for `g = ![g₀, 0, 0, g₃]`. -/
def T40 (g₀ g₃ : K) : (Fin 10 → K) → (Fin 10 → K) := T10 (g03 g₀ g₃) 4 0

/-- Inverse operator `T_{0,4}` on `W₂ ∪ W₃` for `g = ![g₀, 0, 0, g₃]`. -/
def T04 (g₀ g₃ : K) : (Fin 10 → K) → (Fin 10 → K) := T10 (g03 g₀ g₃) 0 4

theorem T40_add (g₀ g₃ : K) (u v : Fin 10 → K) : T40 g₀ g₃ (u + v) = T40 g₀ g₃ u + T40 g₀ g₃ v := by
  funext k; fin_cases k <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> ring

theorem T40_smul (g₀ g₃ c : K) (u : Fin 10 → K) : T40 g₀ g₃ (c • u) = c • T40 g₀ g₃ u := by
  funext k; fin_cases k <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> ring

theorem T04_add (g₀ g₃ : K) (u v : Fin 10 → K) : T04 g₀ g₃ (u + v) = T04 g₀ g₃ u + T04 g₀ g₃ v := by
  funext k; fin_cases k <;> dsimp [T04, T10, A10Mat, A10MatInv, g03] <;> ring

theorem T04_smul (g₀ g₃ c : K) (u : Fin 10 → K) : T04 g₀ g₃ (c • u) = c • T04 g₀ g₃ u := by
  funext k; fin_cases k <;> dsimp [T04, T10, A10Mat, A10MatInv, g03] <;> ring

theorem T40_iter_add (g₀ g₃ : K) (n : ℕ) (u v : Fin 10 → K) :
    (T40 g₀ g₃)^[n] (u + v) = (T40 g₀ g₃)^[n] u + (T40 g₀ g₃)^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, T40_add, ih]

theorem T40_iter_smul (g₀ g₃ c : K) (n : ℕ) (u : Fin 10 → K) :
    (T40 g₀ g₃)^[n] (c • u) = c • (T40 g₀ g₃)^[n] u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, T40_smul, ih]

theorem T04_iter_add (g₀ g₃ : K) (n : ℕ) (u v : Fin 10 → K) :
    (T04 g₀ g₃)^[n] (u + v) = (T04 g₀ g₃)^[n] u + (T04 g₀ g₃)^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, T04_add, ih]

theorem T04_iter_smul (g₀ g₃ c : K) (n : ℕ) (u : Fin 10 → K) :
    (T04 g₀ g₃)^[n] (c • u) = c • (T04 g₀ g₃)^[n] u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, T04_smul, ih]

theorem T40_iter_mem_kerImgClosure (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₃ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {v : Fin 10 → K} (hv : embed10 v ∈ kerImgClosure S04 R b) (n : ℕ) :
    embed10 ((T40 g₀ g₃)^[n] v) ∈ kerImgClosure S04 R b := by
  induction n generalizing v with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (T10_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23 mem_S04_4 mem_S04_0 hg0 hv)

theorem T04_iter_mem_kerImgClosure (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₃ : K} (hg3 : g₃ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {v : Fin 10 → K} (hv : embed10 v ∈ kerImgClosure S04 R b) (n : ℕ) :
    embed10 ((T04 g₀ g₃)^[n] v) ∈ kerImgClosure S04 R b := by
  induction n generalizing v with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (T10_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23 mem_S04_0 mem_S04_4 hg3 hv)

/-- The six explicit `W₂ ∪ W₃` seeds for `Tg = {0, 3}` on `S = {0, 4}`, linear in `a : Fin 6 → K`. -/
def seedS1 (g₀ g₃ : K) (a : Fin 6 → K) : Fin 10 → K :=
  vw2Vec (g03 g₀ g₃) a ![false, true, true, false, false] 0 4

def seedS2 (g₀ g₃ : K) (a : Fin 6 → K) : Fin 10 → K :=
  vw2Vec (g03 g₀ g₃) a ![false, true, false, true, false] 0 4

def seedS3 (g₀ g₃ : K) (a : Fin 6 → K) : Fin 10 → K :=
  vw2Vec (g03 g₀ g₃) a ![false, false, true, true, false] 0 4

def seedD1 (g₀ g₃ : K) (a : Fin 6 → K) : Fin 10 → K :=
  vw2Vec (g03 g₀ g₃) a ![true, false, true, false, false] 4 0 -
  vw2Vec (g03 g₀ g₃) a ![false, true, false, false, true] 0 4

def seedD2 (g₀ g₃ : K) (a : Fin 6 → K) : Fin 10 → K :=
  vw2Vec (g03 g₀ g₃) a ![true, false, false, true, false] 4 0 -
  vw2Vec (g03 g₀ g₃) a ![false, false, true, false, true] 0 4

def seedD3 (g₀ g₃ : K) (a : Fin 6 → K) : Fin 10 → K :=
  w3Spill a ![true, false, false, false, true] 4 +
  T40 g₀ g₃ (vw2Vec (g03 g₀ g₃) a ![false, false, false, true, true] 0 4 -
    w3Spill a ![true, false, false, false, true] 0) -
  vw2Vec (g03 g₀ g₃) a ![true, true, false, false, false] 4 0

private theorem w3SpillQ_eq_zero_03 (a : Fin 6 → K) {u₅ : Vertex 5} {i : Fin 5} {q : Fin 4}
    (h : ∀ r : Fin 6, Fin.insertNth (i.succAbove q) false (w2V r) ≠ u₅) :
    w3SpillQ a u₅ i q = 0 := by
  unfold w3SpillQ
  refine Finset.sum_eq_zero fun r _ ↦ by rw [decide_eq_false (h r)]; rfl

private theorem w3SpillQ_eq_single_03 (a : Fin 6 → K) {u₅ : Vertex 5} {i : Fin 5} {q : Fin 4}
    (r₀ : Fin 6)
    (h0 : Fin.insertNth (i.succAbove q) false (w2V r₀) = u₅)
    (hne : ∀ r : Fin 6, r ≠ r₀ → Fin.insertNth (i.succAbove q) false (w2V r) ≠ u₅) :
    w3SpillQ a u₅ i q = a r₀ := by
  unfold w3SpillQ
  rw [Finset.sum_eq_single r₀]
  · rw [decide_eq_true h0]; rfl
  · intro r _ hr; rw [decide_eq_false (hne r hr)]; rfl
  · intro hnot; exact absurd (Finset.mem_univ r₀) hnot

private theorem w3Spill_01100_0 (a : Fin 6 → K) :
    w3Spill a ![false, true, true, false, false] 0 = ![0, 0, 0, 0, 0, 0, 0, 0, a 2, a 2] := by
  unfold w3Spill
  rw [w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_zero_03 a (by decide),
    w3SpillQ_eq_single_03 a 2 (by decide) (by decide), w3SpillQ_eq_single_03 a 2 (by decide) (by decide)]

private theorem w3Spill_01100_4 (a : Fin 6 → K) :
    w3Spill a ![false, true, true, false, false] 4 = ![0, 0, 0, 0, 0, 0, a 5, 0, 0, a 2] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 5 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide),
    w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 2 (by decide) (by decide)]

private theorem w3Spill_01010_0 (a : Fin 6 → K) :
    w3Spill a ![false, true, false, true, false] 0 = ![0, 0, 0, 0, 0, 0, 0, a 2, 0, a 1] := by
  unfold w3Spill
  rw [w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 2 (by decide) (by decide),
    w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 1 (by decide) (by decide)]

private theorem w3Spill_01010_4 (a : Fin 6 → K) :
    w3Spill a ![false, true, false, true, false] 4 = ![0, 0, 0, 0, 0, 0, a 4, 0, a 2, 0] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 4 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide),
    w3SpillQ_eq_single_03 a 2 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide)]

private theorem w3Spill_00110_0 (a : Fin 6 → K) :
    w3Spill a ![false, false, true, true, false] 0 = ![0, 0, 0, 0, 0, 0, a 2, 0, 0, a 0] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 2 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide),
    w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 0 (by decide) (by decide)]

private theorem w3Spill_00110_4 (a : Fin 6 → K) :
    w3Spill a ![false, false, true, true, false] 4 = ![0, 0, 0, 0, 0, 0, a 2, a 2, 0, 0] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 2 (by decide) (by decide), w3SpillQ_eq_single_03 a 2 (by decide) (by decide),
    w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_zero_03 a (by decide)]

private theorem w3Spill_10100_0 (a : Fin 6 → K) :
    w3Spill a ![true, false, true, false, false] 0 = ![0, 0, 0, 0, 0, 0, a 5, 0, a 4, a 4] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 5 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide),
    w3SpillQ_eq_single_03 a 4 (by decide) (by decide), w3SpillQ_eq_single_03 a 4 (by decide) (by decide)]

private theorem w3Spill_10100_4 (a : Fin 6 → K) :
    w3Spill a ![true, false, true, false, false] 4 = ![0, 0, 0, 0, 0, 0, 0, a 5, 0, a 4] := by
  unfold w3Spill
  rw [w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 5 (by decide) (by decide),
    w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 4 (by decide) (by decide)]

private theorem w3Spill_01001_0 (a : Fin 6 → K) :
    w3Spill a ![false, true, false, false, true] 0 = ![0, 0, 0, 0, 0, 0, 0, a 1, a 1, 0] := by
  unfold w3Spill
  rw [w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 1 (by decide) (by decide),
    w3SpillQ_eq_single_03 a 1 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide)]

private theorem w3Spill_01001_4 (a : Fin 6 → K) :
    w3Spill a ![false, true, false, false, true] 4 = ![0, 0, 0, 0, 0, 0, a 3, 0, a 1, a 1] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 3 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide),
    w3SpillQ_eq_single_03 a 1 (by decide) (by decide), w3SpillQ_eq_single_03 a 1 (by decide) (by decide)]

private theorem w3Spill_10010_0 (a : Fin 6 → K) :
    w3Spill a ![true, false, false, true, false] 0 = ![0, 0, 0, 0, 0, 0, a 4, a 4, 0, a 3] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 4 (by decide) (by decide), w3SpillQ_eq_single_03 a 4 (by decide) (by decide),
    w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 3 (by decide) (by decide)]

private theorem w3Spill_10010_4 (a : Fin 6 → K) :
    w3Spill a ![true, false, false, true, false] 4 = ![0, 0, 0, 0, 0, 0, 0, a 4, a 4, 0] := by
  unfold w3Spill
  rw [w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 4 (by decide) (by decide),
    w3SpillQ_eq_single_03 a 4 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide)]

private theorem w3Spill_00101_0 (a : Fin 6 → K) :
    w3Spill a ![false, false, true, false, true] 0 = ![0, 0, 0, 0, 0, 0, a 1, 0, a 0, 0] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 1 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide),
    w3SpillQ_eq_single_03 a 0 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide)]

private theorem w3Spill_00101_4 (a : Fin 6 → K) :
    w3Spill a ![false, false, true, false, true] 4 = ![0, 0, 0, 0, 0, 0, a 1, a 1, 0, a 0] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 1 (by decide) (by decide), w3SpillQ_eq_single_03 a 1 (by decide) (by decide),
    w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 0 (by decide) (by decide)]

private theorem w3Spill_10001_0 (a : Fin 6 → K) :
    w3Spill a ![true, false, false, false, true] 0 = ![0, 0, 0, 0, 0, 0, a 3, a 3, a 3, 0] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 3 (by decide) (by decide), w3SpillQ_eq_single_03 a 3 (by decide) (by decide),
    w3SpillQ_eq_single_03 a 3 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide)]

private theorem w3Spill_10001_4 (a : Fin 6 → K) :
    w3Spill a ![true, false, false, false, true] 4 = ![0, 0, 0, 0, 0, 0, 0, a 3, a 3, a 3] := by
  unfold w3Spill
  rw [w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 3 (by decide) (by decide),
    w3SpillQ_eq_single_03 a 3 (by decide) (by decide), w3SpillQ_eq_single_03 a 3 (by decide) (by decide)]

private theorem w3Spill_00011_0 (a : Fin 6 → K) :
    w3Spill a ![false, false, false, true, true] 0 = ![0, 0, 0, 0, 0, 0, a 0, a 0, 0, 0] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 0 (by decide) (by decide), w3SpillQ_eq_single_03 a 0 (by decide) (by decide),
    w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_zero_03 a (by decide)]

private theorem w3Spill_00011_4 (a : Fin 6 → K) :
    w3Spill a ![false, false, false, true, true] 4 = ![0, 0, 0, 0, 0, 0, a 0, a 0, a 0, 0] := by
  unfold w3Spill
  rw [w3SpillQ_eq_single_03 a 0 (by decide) (by decide), w3SpillQ_eq_single_03 a 0 (by decide) (by decide),
    w3SpillQ_eq_single_03 a 0 (by decide) (by decide), w3SpillQ_eq_zero_03 a (by decide)]

private theorem w3Spill_11000_0 (a : Fin 6 → K) :
    w3Spill a ![true, true, false, false, false] 0 = ![0, 0, 0, 0, 0, 0, 0, a 5, a 5, a 5] := by
  unfold w3Spill
  rw [w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_single_03 a 5 (by decide) (by decide),
    w3SpillQ_eq_single_03 a 5 (by decide) (by decide), w3SpillQ_eq_single_03 a 5 (by decide) (by decide)]

private theorem w3Spill_11000_4 (a : Fin 6 → K) :
    w3Spill a ![true, true, false, false, false] 4 = ![0, 0, 0, 0, 0, 0, 0, 0, a 5, a 5] := by
  unfold w3Spill
  rw [w3SpillQ_eq_zero_03 a (by decide), w3SpillQ_eq_zero_03 a (by decide),
    w3SpillQ_eq_single_03 a 5 (by decide) (by decide), w3SpillQ_eq_single_03 a 5 (by decide) (by decide)]

theorem seedS1_eq {g₀ : K} (hg0 : g₀ ≠ 0) (g₃ : K) (a : Fin 6 → K) :
    seedS1 g₀ g₃ a = ![0, 0, -a 2 / g₀, 0, 0, 0, -a 2 * g₃ / g₀ + a 5, 0, 0, 0] := by
  unfold seedS1 vw2Vec
  rw [w3Spill_01100_0, w3Spill_01100_4]
  funext k; fin_cases k <;> dsimp [T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring

theorem seedS2_eq {g₀ : K} (hg0 : g₀ ≠ 0) (g₃ : K) (a : Fin 6 → K) :
    seedS2 g₀ g₃ a = ![0, -a 2 / g₀, 0, 0, 0, 0, -a 1 * g₃ / g₀ + a 4, 0, 0, 0] := by
  unfold seedS2 vw2Vec
  rw [w3Spill_01010_0, w3Spill_01010_4]
  funext k; fin_cases k <;> dsimp [T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring

theorem seedS3_eq {g₀ : K} (hg0 : g₀ ≠ 0) (g₃ : K) (a : Fin 6 → K) :
    seedS3 g₀ g₃ a = ![-a 2 / g₀, 0, 0, 0, 0, 0, -a 0 * g₃ / g₀, 0, 0, 0] := by
  unfold seedS3 vw2Vec
  rw [w3Spill_00110_0, w3Spill_00110_4]
  funext k; fin_cases k <;> dsimp [T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring

theorem seedD1_eq {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0) (a : Fin 6 → K) :
    seedD1 g₀ g₃ a = ![0, a 1 / g₀, a 1 / g₀ - a 5 / g₃, 0, 0, -a 4 / g₃, -a 3, 0, 0, 0] := by
  unfold seedD1 vw2Vec
  rw [w3Spill_10100_0, w3Spill_10100_4, w3Spill_01001_0, w3Spill_01001_4]
  funext k; fin_cases k <;> dsimp [T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0, hg3] <;> ring

theorem seedD2_eq {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0) (a : Fin 6 → K) :
    seedD2 g₀ g₃ a = ![a 1 / g₀, 0, a 0 / g₀ - a 4 / g₃, 0, -a 4 / g₃, 0, 0, 0, 0, a 3] := by
  unfold seedD2 vw2Vec
  rw [w3Spill_10010_0, w3Spill_10010_4, w3Spill_00101_0, w3Spill_00101_4]
  funext k; fin_cases k <;> dsimp [T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0, hg3] <;> ring

theorem seedD3_eq {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0) (a : Fin 6 → K) :
    seedD3 g₀ g₃ a = ![-a 3 / g₀, -a 3 / g₀, -a 3 / g₀, -a 0 / g₀, -a 0 / g₀ + a 5 / g₃,
      a 5 / g₃, -a 3, 0, 0, 0] := by
  unfold seedD3 vw2Vec
  rw [w3Spill_10001_0, w3Spill_10001_4, w3Spill_00011_0, w3Spill_00011_4,
    w3Spill_11000_0, w3Spill_11000_4]
  funext k; fin_cases k <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0, hg3] <;> ring

theorem seedS1_linear (g₀ g₃ s : K) (u v : Fin 6 → K) :
    seedS1 g₀ g₃ (s • u + v) = s • seedS1 g₀ g₃ u + seedS1 g₀ g₃ v := by
  unfold seedS1 vw2Vec
  rw [w3Spill_01100_0, w3Spill_01100_4, w3Spill_01100_0, w3Spill_01100_4, w3Spill_01100_0, w3Spill_01100_4]
  funext k; fin_cases k <;> dsimp [T10, A10Mat, A10MatInv, g03] <;> ring

theorem seedS2_linear (g₀ g₃ s : K) (u v : Fin 6 → K) :
    seedS2 g₀ g₃ (s • u + v) = s • seedS2 g₀ g₃ u + seedS2 g₀ g₃ v := by
  unfold seedS2 vw2Vec
  rw [w3Spill_01010_0, w3Spill_01010_4, w3Spill_01010_0, w3Spill_01010_4, w3Spill_01010_0, w3Spill_01010_4]
  funext k; fin_cases k <;> dsimp [T10, A10Mat, A10MatInv, g03] <;> ring

theorem seedS3_linear (g₀ g₃ s : K) (u v : Fin 6 → K) :
    seedS3 g₀ g₃ (s • u + v) = s • seedS3 g₀ g₃ u + seedS3 g₀ g₃ v := by
  unfold seedS3 vw2Vec
  rw [w3Spill_00110_0, w3Spill_00110_4, w3Spill_00110_0, w3Spill_00110_4, w3Spill_00110_0, w3Spill_00110_4]
  funext k; fin_cases k <;> dsimp [T10, A10Mat, A10MatInv, g03] <;> ring

theorem seedD1_linear (g₀ g₃ s : K) (u v : Fin 6 → K) :
    seedD1 g₀ g₃ (s • u + v) = s • seedD1 g₀ g₃ u + seedD1 g₀ g₃ v := by
  unfold seedD1 vw2Vec
  rw [w3Spill_10100_0, w3Spill_10100_4, w3Spill_01001_0, w3Spill_01001_4,
    w3Spill_10100_0, w3Spill_10100_4, w3Spill_01001_0, w3Spill_01001_4,
    w3Spill_10100_0, w3Spill_10100_4, w3Spill_01001_0, w3Spill_01001_4]
  funext k; fin_cases k <;> dsimp [T10, A10Mat, A10MatInv, g03] <;> ring

theorem seedD2_linear (g₀ g₃ s : K) (u v : Fin 6 → K) :
    seedD2 g₀ g₃ (s • u + v) = s • seedD2 g₀ g₃ u + seedD2 g₀ g₃ v := by
  unfold seedD2 vw2Vec
  rw [w3Spill_10010_0, w3Spill_10010_4, w3Spill_00101_0, w3Spill_00101_4,
    w3Spill_10010_0, w3Spill_10010_4, w3Spill_00101_0, w3Spill_00101_4,
    w3Spill_10010_0, w3Spill_10010_4, w3Spill_00101_0, w3Spill_00101_4]
  funext k; fin_cases k <;> dsimp [T10, A10Mat, A10MatInv, g03] <;> ring

theorem seedD3_linear {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0) (s : K) (u v : Fin 6 → K) :
    seedD3 g₀ g₃ (s • u + v) = s • seedD3 g₀ g₃ u + seedD3 g₀ g₃ v := by
  rw [seedD3_eq hg0 hg3, seedD3_eq hg0 hg3, seedD3_eq hg0 hg3]
  funext k; fin_cases k <;> simp <;> ring

theorem seedS1_mem (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₃ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    embed10 (seedS1 g₀ g₃ a) ∈ kerImgClosure S04 R b :=
  vw2Vec_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23 (by decide) mem_S04_4 mem_S04_0 hg0
    (by decide) (by decide)

theorem seedS2_mem (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₃ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    embed10 (seedS2 g₀ g₃ a) ∈ kerImgClosure S04 R b :=
  vw2Vec_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23 (by decide) mem_S04_4 mem_S04_0 hg0
    (by decide) (by decide)

theorem seedS3_mem (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₃ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    embed10 (seedS3 g₀ g₃ a) ∈ kerImgClosure S04 R b :=
  vw2Vec_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23 (by decide) mem_S04_4 mem_S04_0 hg0
    (by decide) (by decide)

theorem seedD1_mem (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    embed10 (seedD1 g₀ g₃ a) ∈ kerImgClosure S04 R b := by
  have h1 := w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23
    (u₅ := ![true, false, true, false, false]) (by decide) mem_S04_0 mem_S04_4 hg3
    (by decide) (by decide)
  have h2 := w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23
    (u₅ := ![false, true, false, false, true]) (by decide) mem_S04_4 mem_S04_0 hg0
    (by decide) (by decide)
  have hrem : Fin.removeNth (0 : Fin 5) ![true, false, true, false, false] =
      Fin.removeNth (4 : Fin 5) ![false, true, false, false, true] := by decide
  rw [hrem] at h1
  have hsub := (kerImgClosure S04 R b).sub_mem h1 h2
  have heq : (Pi.single (Fin.removeNth (4 : Fin 5) ![false, true, false, false, true]) (1 : K) +
      embed10 (vw2Vec (g03 g₀ g₃) a ![true, false, true, false, false] 4 0)) -
      (Pi.single (Fin.removeNth (4 : Fin 5) ![false, true, false, false, true]) (1 : K) +
      embed10 (vw2Vec (g03 g₀ g₃) a ![false, true, false, false, true] 0 4)) =
      embed10 (seedD1 g₀ g₃ a) := by
    unfold seedD1; rw [embed10_sub]; funext v; simp
  rwa [heq] at hsub

theorem seedD2_mem (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    embed10 (seedD2 g₀ g₃ a) ∈ kerImgClosure S04 R b := by
  have h1 := w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23
    (u₅ := ![true, false, false, true, false]) (by decide) mem_S04_0 mem_S04_4 hg3
    (by decide) (by decide)
  have h2 := w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23
    (u₅ := ![false, false, true, false, true]) (by decide) mem_S04_4 mem_S04_0 hg0
    (by decide) (by decide)
  have hrem : Fin.removeNth (0 : Fin 5) ![true, false, false, true, false] =
      Fin.removeNth (4 : Fin 5) ![false, false, true, false, true] := by decide
  rw [hrem] at h1
  have hsub := (kerImgClosure S04 R b).sub_mem h1 h2
  have heq : (Pi.single (Fin.removeNth (4 : Fin 5) ![false, false, true, false, true]) (1 : K) +
      embed10 (vw2Vec (g03 g₀ g₃) a ![true, false, false, true, false] 4 0)) -
      (Pi.single (Fin.removeNth (4 : Fin 5) ![false, false, true, false, true]) (1 : K) +
      embed10 (vw2Vec (g03 g₀ g₃) a ![false, false, true, false, true] 0 4)) =
      embed10 (seedD2 g₀ g₃ a) := by
    unfold seedD2; rw [embed10_sub]; funext v; simp
  rwa [heq] at hsub

theorem seedD3_mem (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    embed10 (seedD3 g₀ g₃ a) ∈ kerImgClosure S04 R b := by
  have hL3 := w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23
    (u₅ := ![false, false, false, true, true]) (by decide) mem_S04_4 mem_S04_0 hg0
    (by decide) (by decide)
  have hL0 := w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₃) hW23
    (u₅ := ![true, true, false, false, false]) (by decide) mem_S04_0 mem_S04_4 hg3
    (by decide) (by decide)
  set u₅ : Vertex 5 := ![true, false, false, false, true]
  set v_in : Fin 10 → K :=
    vw2Vec (g03 g₀ g₃) a ![false, false, false, true, true] 0 4 - w3Spill a u₅ 0
  let η : Vertex 5 → K := Pi.single u₅ 1 + embedEdge (A10MatInv (g03 g₀ g₃) 0 v_in)
  have hadd_lin (m : Fin 5) : tauUp R b η m =
      tauUp R b (Pi.single u₅ 1) m + tauUp R b (embedEdge (A10MatInv (g03 g₀ g₃) 0 v_in)) m := by
    funext v
    have hη_eq : η = fun S ↦ 1 * (Pi.single u₅ (1 : K) : Vertex 5 → K) S +
        embedEdge (A10MatInv (g03 g₀ g₃) 0 v_in) S := by
      funext S; simp [η]
    rw [hη_eq]
    have h := tauUp_lin R b (Pi.single u₅ 1) (embedEdge (A10MatInv (g03 g₀ g₃) 0 v_in)) 1 m v
    simpa [one_mul] using h
  have hrem0 : Fin.removeNth (0 : Fin 5) u₅ =
      Fin.removeNth (4 : Fin 5) ![false, false, false, true, true] := by decide
  have hrem4 : Fin.removeNth (4 : Fin 5) u₅ =
      Fin.removeNth (0 : Fin 5) ![true, true, false, false, false] := by decide
  have htau0 : tauUpLin R b 0 η =
      (Pi.single (Fin.removeNth (4 : Fin 5) ![false, false, false, true, true]) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec (g03 g₀ g₃) a ![false, false, false, true, true] 0 4) := by
    change tauUp R b η 0 = _
    rw [hadd_lin 0, tauUp_single_w2_eq R b a (g03 g₀ g₃) hW23 (by decide) 0,
      ite_eq_left (by decide : u₅ 0 = true), tauUp_embedEdge_eq R b a (g03 g₀ g₃) hW23,
      A10Mat_A10MatInv_of_faceInv (i := 0) (by simpa [FaceInv, g03] using hg0), hrem0]
    dsimp only [v_in]; rw [embed10_sub]; funext v; simp
  have htau4 : tauUpLin R b 4 η =
      (Pi.single (Fin.removeNth (0 : Fin 5) ![true, true, false, false, false]) (1 : K) : Vertex 4 → K) +
      embed10 (w3Spill a u₅ 4 + T40 g₀ g₃ v_in) := by
    change tauUp R b η 4 = _
    rw [hadd_lin 4, tauUp_single_w2_eq R b a (g03 g₀ g₃) hW23 (by decide) 4,
      ite_eq_left (by decide : u₅ 4 = true), tauUp_embedEdge_eq R b a (g03 g₀ g₃) hW23, hrem4]
    rw [embed10_add, add_assoc]; rfl
  have hmem4 : tauUpLin R b 4 η ∈ kerImgClosure S04 R b := by
    rw [mem_kerImgClosure_iff] at hL3 ⊢
    obtain ⟨n, hn⟩ := hL3
    refine ⟨n + 1, ?_⟩
    rw [kerImgStep, Submodule.mem_sup]
    refine ⟨0, Submodule.zero_mem _, tauUpLin R b 4 η, ?_, zero_add _⟩
    refine Submodule.mem_iSup_of_mem 4 (Submodule.mem_iSup_of_mem mem_S04_4 ?_)
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem mem_S04_0 ?_)
    exact ⟨η, by change tauUpLin R b 0 η ∈ kerImgStep S04 R b n; rw [htau0]; exact hn, rfl⟩
  rw [htau4] at hmem4
  have hsub := (kerImgClosure S04 R b).sub_mem hmem4 hL0
  have heq : (Pi.single (Fin.removeNth (0 : Fin 5) ![true, true, false, false, false]) (1 : K) +
      embed10 (w3Spill a u₅ 4 + T40 g₀ g₃ v_in)) -
      (Pi.single (Fin.removeNth (0 : Fin 5) ![true, true, false, false, false]) (1 : K) +
      embed10 (vw2Vec (g03 g₀ g₃) a ![true, true, false, false, false] 4 0)) =
      embed10 (seedD3 g₀ g₃ a) := by
    unfold seedD3; dsimp only [u₅, v_in]; rw [embed10_sub]; funext v; simp
  rwa [heq] at hsub

/-- The `Tg = {0, 3}` invariant functional `u1(w) = g₀ w_6 + g₃ w_9 - g₀ g₃ w_2`. -/
def u1Dot (g₀ g₃ : K) (w : Fin 10 → K) : K :=
  g₀ * w 6 + g₃ * w 9 - g₀ * g₃ * w 2

set_option maxHeartbeats 800000 in
/-- **19-Entry Sparse Inverse:** `T40^0..8(e0)` together with `e6` spans all 10 standard basis
vectors `e10 0..9` (for ALL `g₀ ≠ 0, g₃ ≠ 0`, including `g₀ = g₃`!). -/
theorem row_span_T40_orb9_e6 {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0) (k : Fin 10) :
    ∃ c : Fin 10 → K,
      (∑ j : Fin 10, c j • (if _h : j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else e10 6)) = e10 k := by
  let R : Fin 10 → Fin 10 → K := fun j ↦
    if j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else e10 6
  have hR0 : R 0 = ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by funext i; fin_cases i <;> rfl
  have hR1 : R 1 = ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> dsimp [R, T40, T10, A10Mat, A10MatInv, g03, e10] <;> ring
  have hR2 : R 2 = ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> dsimp [R, T40, T10, A10Mat, A10MatInv, g03, e10] <;> ring
  have hR3 : R 3 = ![0, 0, -g₃ / g₀, 0, 0, 0, -g₃ ^ 2 / g₀, 0, 0, 0] := by
    funext i; fin_cases i <;> dsimp [R, T40, T10, A10Mat, A10MatInv, g03, e10] <;>
      field_simp [hg0] <;> ring
  have hR4 : R 4 = ![0, 0, 0, 0, 0, 0, 0, -g₃ ^ 2 / g₀, 0, 0] := by
    have h4 : R 4 = T40 g₀ g₃ (R 3) := rfl
    rw [h4, hR3]; funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;>
      field_simp [hg0] <;> ring
  have hR5 : R 5 = ![0, -g₃ ^ 2 / g₀ ^ 2, 0, 0, 0, 0, 0, 0, -g₃ ^ 2 / g₀, 0] := by
    have h5 : R 5 = T40 g₀ g₃ (R 4) := rfl
    rw [h5, hR4]; funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;>
      field_simp [hg0] <;> ring
  have hR6 : R 6 = ![0, 0, -g₃ ^ 2 / g₀ ^ 2, 0, -g₃ ^ 2 / g₀ ^ 2, 0, 0, 0, 0, -g₃ ^ 2 / g₀] := by
    have h6 : R 6 = T40 g₀ g₃ (R 5) := rfl
    rw [h6, hR5]; funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;>
      field_simp [hg0] <;> ring
  have hR7 : R 7 = ![g₃ ^ 3 / g₀ ^ 3, g₃ ^ 3 / g₀ ^ 3, 0, 0, 0, 0, 0, 0, 0, 0] := by
    have h7 : R 7 = T40 g₀ g₃ (R 6) := rfl
    rw [h7, hR6]; funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;>
      field_simp [hg0] <;> ring
  have hR8 : R 8 = ![0, 0, 0, g₃ ^ 3 / g₀ ^ 3, g₃ ^ 3 / g₀ ^ 3, 0, 0, 0, 0, 0] := by
    have h8 : R 8 = T40 g₀ g₃ (R 7) := rfl
    rw [h8, hR7]; funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;>
      field_simp [hg0] <;> ring
  have hR9 : R 9 = e10 6 := rfl
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  have hsum10 (f : Fin 10 → K) :
      (∑ j : Fin 10, f j) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    rw [Fin.sum_univ_def, hfr10]; simp [add_assoc]
  change ∃ c : Fin 10 → K, (∑ j : Fin 10, c j • R j) = e10 k
  fin_cases k
  · exact ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0], by
      funext i; rw [Finset.sum_apply, hsum10]
      simp only [Pi.smul_apply, smul_eq_mul, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9]
      fin_cases i <;> dsimp [e10] <;> ring⟩
  · exact ⟨![-1, 0, 0, 0, 0, 0, 0, g₀ ^ 3 / g₃ ^ 3, 0, 0], by
      funext i; rw [Finset.sum_apply, hsum10]
      simp only [Pi.smul_apply, smul_eq_mul, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9]
      fin_cases i <;> dsimp [e10] <;> field_simp [hg0, hg3] <;> ring⟩
  · exact ⟨![0, 0, 0, -g₀ / g₃, 0, 0, 0, 0, 0, -g₃], by
      funext i; rw [Finset.sum_apply, hsum10]
      simp only [Pi.smul_apply, smul_eq_mul, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9]
      fin_cases i <;> dsimp [e10] <;> field_simp [hg0, hg3] <;> ring⟩
  · exact ⟨![0, 1, 0, 0, 0, 0, 0, 0, 0, 0], by
      funext i; rw [Finset.sum_apply, hsum10]
      simp only [Pi.smul_apply, smul_eq_mul, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9]
      fin_cases i <;> dsimp [e10] <;> ring⟩
  · exact ⟨![0, -1, 0, 0, 0, 0, 0, 0, g₀ ^ 3 / g₃ ^ 3, 0], by
      funext i; rw [Finset.sum_apply, hsum10]
      simp only [Pi.smul_apply, smul_eq_mul, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9]
      fin_cases i <;> dsimp [e10] <;> field_simp [hg0, hg3] <;> ring⟩
  · exact ⟨![0, 0, 1, 0, 0, 0, 0, 0, 0, 0], by
      funext i; rw [Finset.sum_apply, hsum10]
      simp only [Pi.smul_apply, smul_eq_mul, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9]
      fin_cases i <;> dsimp [e10] <;> ring⟩
  · exact ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 1], by
      funext i; rw [Finset.sum_apply, hsum10]
      simp only [Pi.smul_apply, smul_eq_mul, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9]
      fin_cases i <;> dsimp [e10] <;> ring⟩
  · exact ⟨![0, 0, 0, 0, -g₀ / g₃ ^ 2, 0, 0, 0, 0, 0], by
      funext i; rw [Finset.sum_apply, hsum10]
      simp only [Pi.smul_apply, smul_eq_mul, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9]
      fin_cases i <;> dsimp [e10] <;> field_simp [hg0, hg3] <;> ring⟩
  · exact ⟨![1 / g₀, 0, 0, 0, 0, -g₀ / g₃ ^ 2, 0, -g₀ ^ 2 / g₃ ^ 3, 0, 0], by
      funext i; rw [Finset.sum_apply, hsum10]
      simp only [Pi.smul_apply, smul_eq_mul, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9]
      fin_cases i <;> dsimp [e10] <;> field_simp [hg0, hg3] <;> ring⟩
  · exact ⟨![0, 1 / g₀, 0, 1 / g₃, 0, 0, -g₀ / g₃ ^ 2, 0, -g₀ ^ 2 / g₃ ^ 3, g₃ / g₀], by
      funext i; rw [Finset.sum_apply, hsum10]
      simp only [Pi.smul_apply, smul_eq_mul, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9]
      fin_cases i <;> dsimp [e10] <;> field_simp [hg0, hg3] <;> ring⟩

/-- **General `u1`-lift:** `T40^0..8(e0)` together with ANY vector `w` satisfying `u1Dot g₀ g₃ w ≠ 0`
has nonzero determinant (hence spans all of `Fin 10 → K`)! -/
theorem det_T40_orb9_of_u1Dot_ne_zero {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0)
    (w : Fin 10 → K) (hw : u1Dot g₀ g₃ w ≠ 0) :
    (Matrix.of fun j : Fin 10 ↦
      if j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else w).det ≠ 0 := by
  let M₀ : Matrix (Fin 10) (Fin 10) K := fun j ↦
    if j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else e10 6
  have hM₀_det : M₀.det ≠ 0 := det_ne_zero_of_row_span (row_span_T40_orb9_e6 hg0 hg3)
  have hM₀_inv : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ (isUnit_iff_ne_zero.mpr hM₀_det)
  let α : Fin 10 → K := fun j ↦ ∑ m : Fin 10, w m * M₀⁻¹ m j
  have hw_eq : w = ∑ j : Fin 10, α j • M₀ j := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, α, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrow (m : Fin 10) : ∑ j : Fin 10, w m * M₀⁻¹ m j * M₀ j i =
        w m * (if m = i then (1 : K) else 0) := by
      have h1 : (if m = i then (1 : K) else 0) = (1 : Matrix (Fin 10) (Fin 10) K) m i := by
        simp [Matrix.one_apply]
      rw [h1, ← hM₀_inv, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow]
    simp
  have hu1_lin (u v : Fin 10 → K) : u1Dot g₀ g₃ (u + v) = u1Dot g₀ g₃ u + u1Dot g₀ g₃ v := by
    unfold u1Dot; simp; ring
  have hu1_smul (c : K) (u : Fin 10 → K) : u1Dot g₀ g₃ (c • u) = c * u1Dot g₀ g₃ u := by
    unfold u1Dot; simp; ring
  have hu1_T40 (u : Fin 10 → K) : u1Dot g₀ g₃ (T40 g₀ g₃ u) = u1Dot g₀ g₃ u := by
    dsimp [u1Dot, T40, T10, A10Mat, A10MatInv, g03]; field_simp [hg0]; ring
  have hu1_iter (n : ℕ) : u1Dot g₀ g₃ ((T40 g₀ g₃)^[n] (e10 0)) = 0 := by
    induction n with
    | zero => dsimp [u1Dot, e10]; ring
    | succ n ih => rw [Function.iterate_succ_apply', hu1_T40, ih]
  have hu1_M₀ (j : Fin 10) : u1Dot g₀ g₃ (M₀ j) = if j = 9 then g₀ else 0 := by
    dsimp only [M₀]
    by_cases hj : j.1 < 9
    · rw [ite_eq_left hj, ite_eq_right (fun h ↦ by subst h; omega)]
      exact hu1_iter j.1
    · have hj9 : j = 9 := Fin.ext (by omega)
      subst hj9
      rw [ite_eq_right hj, ite_eq_left rfl]
      dsimp [u1Dot, e10]; ring
  have hu1_w : u1Dot g₀ g₃ w = α 9 * g₀ := by
    have hsum_u1 : ∀ s : Finset (Fin 10),
        u1Dot g₀ g₃ (∑ j ∈ s, α j • M₀ j) = ∑ j ∈ s, α j * u1Dot g₀ g₃ (M₀ j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [u1Dot]
      | cons a s' ha ih => rw [Finset.sum_cons, Finset.sum_cons, hu1_lin, hu1_smul, ih]
    rw [hw_eq, hsum_u1, Finset.sum_eq_single (9 : Fin 10)]
    · rw [hu1_M₀ 9, ite_eq_left rfl]
    · intro j _ hne; rw [hu1_M₀ j, ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hα9 : α 9 ≠ 0 := fun h0 ↦ hw (by rw [hu1_w, h0, zero_mul])
  let M_w : Matrix (Fin 10) (Fin 10) K := fun j ↦
    if j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else w
  change M_w.det ≠ 0
  refine det_ne_zero_of_row_span fun k ↦ ?_
  obtain ⟨c, hc⟩ := row_span_T40_orb9_e6 hg0 hg3 k
  let c' : Fin 10 → K := fun j ↦
    if j.1 < 9 then c j - c 9 * (α 9)⁻¹ * α j else c 9 * (α 9)⁻¹
  refine ⟨c', ?_⟩
  rw [← hc]
  have he6 : e10 6 = (α 9)⁻¹ • w - ∑ j ∈ Finset.univ.erase (9 : Fin 10), ((α 9)⁻¹ * α j) • M₀ j := by
    have hsplit : w = α 9 • M₀ 9 + ∑ j ∈ Finset.univ.erase (9 : Fin 10), α j • M₀ j := by
      rw [hw_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (9 : Fin 10))]
    have hM9 : M₀ 9 = e10 6 := rfl
    rw [hM9] at hsplit
    funext i
    have hi := congrFun hsplit i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul] at hi ⊢
    rw [hi, mul_add, ← mul_assoc, inv_mul_cancel₀ hα9, one_mul, Finset.mul_sum]
    have hterm : ∑ x ∈ Finset.univ.erase (9 : Fin 10), (α 9)⁻¹ * (α x * M₀ x i) =
        ∑ x ∈ Finset.univ.erase (9 : Fin 10), (α 9)⁻¹ * α x * M₀ x i :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hterm]; ring
  funext i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (9 : Fin 10)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (9 : Fin 10))]
  have h9_lhs : (c' 9 • M_w 9) i = (c 9 * (α 9)⁻¹) * w i := by
    dsimp only [c', M_w, Pi.smul_apply, smul_eq_mul]; simp
  have h9_rhs : (c 9 • (if h : (9 : Fin 10).1 < 9 then (T40 g₀ g₃)^[(9 : Fin 10).1] (e10 0) else e10 6)) i =
      c 9 * e10 6 i := by
    simp [Pi.smul_apply, smul_eq_mul]
  simp only [Pi.add_apply]
  rw [h9_lhs, h9_rhs, congrFun he6 i]
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, add_assoc]
  have hlt9 (x : Fin 10) (hx : x ∈ Finset.univ.erase (9 : Fin 10)) : x.1 < 9 := by
    have hne : x ≠ 9 := Finset.ne_of_mem_erase hx
    have hlt := x.isLt
    by_contra hge
    exact hne (Fin.ext (by omega))
  have hsum_eq :
      ∑ x ∈ Finset.univ.erase (9 : Fin 10), c' x * M_w x i =
        -(∑ x ∈ Finset.univ.erase (9 : Fin 10), c 9 * ((α 9)⁻¹ * α x * M₀ x i)) +
        ∑ x ∈ Finset.univ.erase (9 : Fin 10),
          c x * (if h : x.1 < 9 then (T40 g₀ g₃)^[x.1] (e10 0) else e10 6) i := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt := hlt9 x hx
    dsimp only [c', M_w, M₀]
    rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt, dite_eq_left hlt]
    ring
  rw [hsum_eq]; ring

/-- **Explicit `ker(u1)` containment from `e0`:** if `embed10 (e10 0) ∈ U` and `U` is `T40`-invariant,
then every `w : Fin 10 → K` with `u1Dot g₀ g₃ w = 0` satisfies `embed10 w ∈ U`. -/
theorem kerU1_sub_of_e0_mem {U : Submodule K (Vertex 4 → K)} {g₀ g₃ : K}
    (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0)
    (he0 : ∀ n : ℕ, n < 9 → embed10 ((T40 g₀ g₃)^[n] (e10 0)) ∈ U)
    {w : Fin 10 → K} (hw : u1Dot g₀ g₃ w = 0) :
    embed10 w ∈ U := by
  let M₀ : Matrix (Fin 10) (Fin 10) K := fun j ↦
    if j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else e10 6
  have hM₀_det : M₀.det ≠ 0 := det_ne_zero_of_row_span (row_span_T40_orb9_e6 hg0 hg3)
  have hM₀_inv : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ (isUnit_iff_ne_zero.mpr hM₀_det)
  let α : Fin 10 → K := fun j ↦ ∑ m : Fin 10, w m * M₀⁻¹ m j
  have hw_eq : w = ∑ j : Fin 10, α j • M₀ j := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, α, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrow (m : Fin 10) : ∑ j : Fin 10, w m * M₀⁻¹ m j * M₀ j i =
        w m * (if m = i then (1 : K) else 0) := by
      have h1 : (if m = i then (1 : K) else 0) = (1 : Matrix (Fin 10) (Fin 10) K) m i := by
        simp [Matrix.one_apply]
      rw [h1, ← hM₀_inv, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow]; simp
  have hu1_lin (u v : Fin 10 → K) : u1Dot g₀ g₃ (u + v) = u1Dot g₀ g₃ u + u1Dot g₀ g₃ v := by
    unfold u1Dot; simp; ring
  have hu1_smul (c : K) (u : Fin 10 → K) : u1Dot g₀ g₃ (c • u) = c * u1Dot g₀ g₃ u := by
    unfold u1Dot; simp; ring
  have hu1_T40 (u : Fin 10 → K) : u1Dot g₀ g₃ (T40 g₀ g₃ u) = u1Dot g₀ g₃ u := by
    dsimp [u1Dot, T40, T10, A10Mat, A10MatInv, g03]; field_simp [hg0]; ring
  have hu1_iter (n : ℕ) : u1Dot g₀ g₃ ((T40 g₀ g₃)^[n] (e10 0)) = 0 := by
    induction n with
    | zero => dsimp [u1Dot, e10]; ring
    | succ n ih => rw [Function.iterate_succ_apply', hu1_T40, ih]
  have hu1_M₀ (j : Fin 10) : u1Dot g₀ g₃ (M₀ j) = if j = 9 then g₀ else 0 := by
    dsimp only [M₀]
    by_cases hj : j.1 < 9
    · rw [ite_eq_left hj, ite_eq_right (fun h ↦ by subst h; omega)]
      exact hu1_iter j.1
    · have hj9 : j = 9 := Fin.ext (by omega)
      subst hj9; rw [ite_eq_right hj, ite_eq_left rfl]; dsimp [u1Dot, e10]; ring
  have hu1_w : u1Dot g₀ g₃ w = α 9 * g₀ := by
    have hsum_u1 : ∀ s : Finset (Fin 10),
        u1Dot g₀ g₃ (∑ j ∈ s, α j • M₀ j) = ∑ j ∈ s, α j * u1Dot g₀ g₃ (M₀ j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [u1Dot]
      | cons a s' ha ih => rw [Finset.sum_cons, Finset.sum_cons, hu1_lin, hu1_smul, ih]
    rw [hw_eq, hsum_u1, Finset.sum_eq_single (9 : Fin 10)]
    · rw [hu1_M₀ 9, ite_eq_left rfl]
    · intro j _ hne; rw [hu1_M₀ j, ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hα9 : α 9 = 0 := (mul_eq_zero.mp (hw.symm.trans hu1_w).symm).resolve_right hg0
  have hem : embed10 w = ∑ j ∈ Finset.univ.erase (9 : Fin 10), α j • embed10 (M₀ j) := by
    have hw_erase : w = ∑ j ∈ Finset.univ.erase (9 : Fin 10), α j • M₀ j := by
      rw [hw_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (9 : Fin 10)), hα9, zero_smul, zero_add]
    rw [hw_erase]
    clear hw_erase hw_eq hα9 hu1_w
    induction (Finset.univ.erase (9 : Fin 10)) using Finset.cons_induction with
    | empty => simp [embed10_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, embed10_add, embed10_smul, ih]
  rw [hem]
  refine U.sum_mem fun j hj ↦ U.smul_mem _ ?_
  have hlt : j.1 < 9 := by
    have hne : j ≠ 9 := Finset.ne_of_mem_erase hj
    have hjl := j.isLt
    by_contra hge; exact hne (Fin.ext (by omega))
  dsimp only [M₀]
  rw [ite_eq_left hlt]
  exact he0 j.1 hlt

/-! ### Section 3: Explicit Full-Rank Matrices on All Three Fifth-Slot Orbits -/

/-- **Orbit 1a (`star0`, `u 0 + u 1 ≠ 0`):** `T04^3(seedS1)` gives `e0`, and either `seedS3`
(`u 0 ≠ 0`) or `seedS2` (`u 1 ≠ 0`) has nonzero `u1Dot`. -/
theorem exists_linear_full_matrix_orbit1a {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0)
    {u : Fin 6 → K} (hu2 : u 2 = -(u 0 + u 1)) (_hu3 : u 3 = 0) (hu4 : u 4 = 0) (hu5 : u 5 = 0)
    (hsum : u 0 + u 1 ≠ 0) :
    ∃ M : (Fin 6 → K) → Matrix (Fin 10) (Fin 10) K,
      (∀ (s : K) u' v', M (s • u' + v') = s • M u' + M v') ∧
      (∀ (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (a : Fin 6 → K),
        (∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
          tauUp R b η i (lagW3 q) =
            ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
            ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) →
        ∀ j : Fin 10, embed10 (M a j) ∈ kerImgClosure S04 R b) ∧
      (M u).det ≠ 0 := by
  classical
  have hT04_s1 : (T04 g₀ g₃)^[3] (seedS1 g₀ g₃ u) = (-(u 0 + u 1) / g₃) • e10 0 := by
    have hs1 : seedS1 g₀ g₃ u = ![0, 0, (u 0 + u 1) / g₀, 0, 0, 0, (u 0 + u 1) * g₃ / g₀, 0, 0, 0] := by
      rw [seedS1_eq hg0, hu2, hu5]; funext k; fin_cases k <;> simp
    have h1 : T04 g₀ g₃ (seedS1 g₀ g₃ u) = ![0, 0, 0, 0, 0, -(u 0 + u 1) / g₃, 0, 0, 0, 0] := by
      rw [hs1]; funext k; fin_cases k <;> dsimp [T04, T10, A10Mat, A10MatInv, g03] <;>
        field_simp [hg0, hg3] <;> ring
    have h2 : T04 g₀ g₃ (T04 g₀ g₃ (seedS1 g₀ g₃ u)) =
        ![0, 0, 0, -(u 0 + u 1) / g₃, 0, 0, 0, 0, 0, 0] := by
      rw [h1]; funext k; fin_cases k <;> dsimp [T04, T10, A10Mat, A10MatInv, g03] <;>
        field_simp [hg0, hg3] <;> ring
    have h3 : T04 g₀ g₃ (T04 g₀ g₃ (T04 g₀ g₃ (seedS1 g₀ g₃ u))) = (-(u 0 + u 1) / g₃) • e10 0 := by
      rw [h2]; funext k; fin_cases k <;> dsimp [T04, T10, A10Mat, A10MatInv, g03, e10] <;>
        field_simp [hg0, hg3] <;> ring
    exact h3
  have hcoeff_ne : -(u 0 + u 1) / g₃ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hsum) hg3
  have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h; exact hsum (by rw [h.1, h.2, add_zero])
  let w_last : (Fin 6 → K) → Fin 10 → K :=
    if u 0 ≠ 0 then seedS3 g₀ g₃ else seedS2 g₀ g₃
  have hw_u1 : u1Dot g₀ g₃ (w_last u) ≠ 0 := by
    dsimp only [w_last]
    by_cases hu0 : u 0 ≠ 0
    · rw [ite_eq_left hu0, seedS3_eq hg0]
      have : u1Dot g₀ g₃ ![-u 2 / g₀, 0, 0, 0, 0, 0, -u 0 * g₃ / g₀, 0, 0, 0] = -u 0 * g₃ := by
        dsimp [u1Dot]; field_simp [hg0]; ring
      rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hu0) hg3
    · rw [ite_eq_right hu0, seedS2_eq hg0, hu4]
      have hu1 : u 1 ≠ 0 := hu01.resolve_left hu0
      have : u1Dot g₀ g₃ ![0, -u 2 / g₀, 0, 0, 0, 0, -u 1 * g₃ / g₀ + 0, 0, 0, 0] = -u 1 * g₃ := by
        dsimp [u1Dot]; field_simp [hg0]; ring
      rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hu1) hg3
  refine ⟨fun a ↦ Matrix.of fun j ↦
    if j.1 < 9 then (T40 g₀ g₃)^[j.1] ((T04 g₀ g₃)^[3] (seedS1 g₀ g₃ a)) else w_last a, ?_, ?_, ?_⟩
  · intro s u' v'; ext j m
    dsimp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [seedS1_linear, T04_iter_add, T04_iter_smul, T40_iter_add, T40_iter_smul]
      simp [Pi.add_apply, Pi.smul_apply]
    · dsimp only [w_last]; split_ifs
      · rw [seedS3_linear]; simp [Pi.add_apply, Pi.smul_apply]
      · rw [seedS2_linear]; simp [Pi.add_apply, Pi.smul_apply]
  · intro R b a hW23 j
    change embed10 (if j.1 < 9 then (T40 g₀ g₃)^[j.1] ((T04 g₀ g₃)^[3] (seedS1 g₀ g₃ a)) else w_last a) ∈
      kerImgClosure S04 R b
    split_ifs
    · exact T40_iter_mem_kerImgClosure R b a hg0 hW23
        (T04_iter_mem_kerImgClosure R b a hg3 hW23 (seedS1_mem R b a hg0 hW23) 3) _
    · dsimp only [w_last]; split_ifs
      · exact seedS3_mem R b a hg0 hW23
      · exact seedS2_mem R b a hg0 hW23
  · dsimp only
    have hM_u : (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₃)^[j.1] ((T04 g₀ g₃)^[3] (seedS1 g₀ g₃ u)) else w_last u) =
        Matrix.of fun j : Fin 10 ↦
          if j.1 < 9 then (-(u 0 + u 1) / g₃) • (T40 g₀ g₃)^[j.1] (e10 0) else w_last u := by
      ext j m; dsimp only [Matrix.of_apply]; split_ifs
      · rw [hT04_s1, T40_iter_smul]
      · rfl
    rw [hM_u]
    have hbase := det_T40_orb9_of_u1Dot_ne_zero hg0 hg3 (w_last u) hw_u1
    refine det_ne_zero_of_row_span fun k ↦ ?_
    have hunit : IsUnit (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else w_last u).det :=
      isUnit_iff_ne_zero.mpr hbase
    set M₀ : Matrix (Fin 10) (Fin 10) K := Matrix.of fun j : Fin 10 ↦
      if j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else w_last u
    have hmul : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ hunit
    refine ⟨fun j ↦ if j.1 < 9 then M₀⁻¹ k j * (-(u 0 + u 1) / g₃)⁻¹ else M₀⁻¹ k j, ?_⟩
    funext m
    have hkm := congrFun (congrFun hmul k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at hkm
    have he10 : e10 k m = if k = m then (1 : K) else 0 := by fin_cases k <;> fin_cases m <;> rfl
    rw [he10, ← hkm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [M₀, Matrix.of_apply]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hcoeff_ne]
    · rfl

/-- **Orbit 1b (`star0`, `u 0 + u 1 = 0`, `u 0 ≠ 0`):** `seedS3 = (-u 0 * g₃ / g₀) • e6`, and
the 4-term combination `(g₀^2/g₃)(T40^3(e6) - T40^4(e6)) - g₃ e6 + (g₀/u 0) seedD1 = e0`! -/
theorem exists_linear_full_matrix_orbit1b {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0)
    {u : Fin 6 → K} (hu0 : u 0 ≠ 0) (hu1 : u 1 = -u 0) (hu2 : u 2 = 0)
    (hu3 : u 3 = 0) (hu4 : u 4 = 0) (hu5 : u 5 = 0) :
    ∃ M : (Fin 6 → K) → Matrix (Fin 10) (Fin 10) K,
      (∀ (s : K) u' v', M (s • u' + v') = s • M u' + M v') ∧
      (∀ (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (a : Fin 6 → K),
        (∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
          tauUp R b η i (lagW3 q) =
            ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
            ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) →
        ∀ j : Fin 10, embed10 (M a j) ∈ kerImgClosure S04 R b) ∧
      (M u).det ≠ 0 := by
  -- Define `v0(a) := (-g₀^3 / g₃^2) • (T40^3(seedS3 a) - T40^4(seedS3 a)) + g₀ • seedS3 a + g₀ • seedD1 a`
  -- Check at `a = u`: `seedS3 u = (-u 0 * g₃ / g₀) • e6`, `seedD1 u = (-u 0 / g₀) • (e1 + e2)`,
  -- so `v0(u) = u 0 • e0`!!
  let v0 : (Fin 6 → K) → Fin 10 → K := fun a ↦
    (-(g₀ ^ 3 / g₃ ^ 2)) • (T40 g₀ g₃)^[3] (seedS3 g₀ g₃ a) +
    (g₀ ^ 3 / g₃ ^ 2) • (T40 g₀ g₃)^[4] (seedS3 g₀ g₃ a) +
    g₀ • seedS3 g₀ g₃ a + g₀ • seedD1 g₀ g₃ a
  have hv0_u : v0 u = u 0 • e10 0 := by
    have hs3 : seedS3 g₀ g₃ u = (-u 0 * g₃ / g₀) • e10 6 := by
      rw [seedS3_eq hg0, hu2]; funext k; fin_cases k <;> simp [e10]
    have hd1 : seedD1 g₀ g₃ u = ![0, -u 0 / g₀, -u 0 / g₀, 0, 0, 0, 0, 0, 0, 0] := by
      rw [seedD1_eq hg0 hg3, hu1, hu3, hu4, hu5]; funext k; fin_cases k <;> simp <;> ring
    have he6_1 : T40 g₀ g₃ (e10 6) = ![1 / g₀, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by
      funext k; fin_cases k <;> dsimp [T40, T10, A10Mat, A10MatInv, g03, e10] <;> field_simp [hg0] <;> ring
    have he6_2 : (T40 g₀ g₃)^[2] (e10 6) = ![1 / g₀, 1 / g₀, 0, 1 / g₀, 0, 0, 1, 1, 1, 0] := by
      change T40 g₀ g₃ (T40 g₀ g₃ (e10 6)) = _; rw [he6_1]
      funext k; fin_cases k <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring
    have he6_3 : (T40 g₀ g₃)^[3] (e10 6) =
        ![1 / g₀, 1 / g₀, 1 / g₀, 1 / g₀, 1 / g₀, 1 / g₀, 1, 1, 1, 1] := by
      change T40 g₀ g₃ ((T40 g₀ g₃)^[2] (e10 6)) = _; rw [he6_2]
      funext k; fin_cases k <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring
    have he6_4 : (T40 g₀ g₃)^[4] (e10 6) =
        ![(g₀ - g₃) / g₀ ^ 2, (g₀ - g₃) / g₀ ^ 2, (g₀ - g₃) / g₀ ^ 2, 1 / g₀, 1 / g₀, 1 / g₀,
          (g₀ ^ 2 - g₃ ^ 2) / g₀ ^ 2, 1, 1, 1] := by
      change T40 g₀ g₃ ((T40 g₀ g₃)^[3] (e10 6)) = _; rw [he6_3]
      funext k; fin_cases k <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring
    dsimp only [v0]
    rw [hs3, T40_iter_smul, T40_iter_smul, he6_3, he6_4, hd1]
    funext k; fin_cases k <;> simp [e10] <;> field_simp [hg0, hg3] <;> ring
  have hs3_u1 : u1Dot g₀ g₃ (seedS3 g₀ g₃ u) ≠ 0 := by
    rw [seedS3_eq hg0, hu2]
    have : u1Dot g₀ g₃ ![-0 / g₀, 0, 0, 0, 0, 0, -u 0 * g₃ / g₀, 0, 0, 0] = -u 0 * g₃ := by
      dsimp [u1Dot]; field_simp [hg0]; ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hu0) hg3
  refine ⟨fun a ↦ Matrix.of fun j ↦
    if j.1 < 9 then (T40 g₀ g₃)^[j.1] (v0 a) else seedS3 g₀ g₃ a, ?_, ?_, ?_⟩
  · intro s u' v'; ext j m
    dsimp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · have hv_lin : v0 (s • u' + v') = s • v0 u' + v0 v' := by
        dsimp only [v0]
        rw [seedS3_linear, seedD1_linear, T40_iter_add, T40_iter_smul, T40_iter_add, T40_iter_smul]
        funext k; simp; ring
      rw [hv_lin, T40_iter_add, T40_iter_smul]; simp [Pi.add_apply, Pi.smul_apply]
    · rw [seedS3_linear]; simp [Pi.add_apply, Pi.smul_apply]
  · intro R b a hW23 j
    change embed10 (if j.1 < 9 then (T40 g₀ g₃)^[j.1] (v0 a) else seedS3 g₀ g₃ a) ∈
      kerImgClosure S04 R b
    split_ifs
    · have hv_mem : embed10 (v0 a) ∈ kerImgClosure S04 R b := by
        dsimp only [v0]
        rw [embed10_add, embed10_add, embed10_add, embed10_smul, embed10_smul, embed10_smul, embed10_smul]
        have hs3m := seedS3_mem R b a hg0 hW23
        have hd1m := seedD1_mem R b a hg0 hg3 hW23
        exact (kerImgClosure S04 R b).add_mem
          ((kerImgClosure S04 R b).add_mem
            ((kerImgClosure S04 R b).add_mem
              ((kerImgClosure S04 R b).smul_mem _ (T40_iter_mem_kerImgClosure R b a hg0 hW23 hs3m 3))
              ((kerImgClosure S04 R b).smul_mem _ (T40_iter_mem_kerImgClosure R b a hg0 hW23 hs3m 4)))
            ((kerImgClosure S04 R b).smul_mem _ hs3m))
          ((kerImgClosure S04 R b).smul_mem _ hd1m)
      exact T40_iter_mem_kerImgClosure R b a hg0 hW23 hv_mem _
    · exact seedS3_mem R b a hg0 hW23
  · dsimp only
    have hM_u : (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₃)^[j.1] (v0 u) else seedS3 g₀ g₃ u) =
        Matrix.of fun j : Fin 10 ↦
          if j.1 < 9 then u 0 • (T40 g₀ g₃)^[j.1] (e10 0) else seedS3 g₀ g₃ u := by
      ext j m; dsimp only [Matrix.of_apply]; split_ifs
      · rw [hv0_u, T40_iter_smul]
      · rfl
    rw [hM_u]
    have hbase := det_T40_orb9_of_u1Dot_ne_zero hg0 hg3 (seedS3 g₀ g₃ u) hs3_u1
    refine det_ne_zero_of_row_span fun k ↦ ?_
    set M₀ : Matrix (Fin 10) (Fin 10) K := Matrix.of fun j : Fin 10 ↦
      if j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else seedS3 g₀ g₃ u
    have hmul : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ (isUnit_iff_ne_zero.mpr hbase)
    refine ⟨fun j ↦ if j.1 < 9 then M₀⁻¹ k j * (u 0)⁻¹ else M₀⁻¹ k j, ?_⟩
    funext m
    have hkm := congrFun (congrFun hmul k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at hkm
    have he10 : e10 k m = if k = m then (1 : K) else 0 := by fin_cases k <;> fin_cases m <;> rfl
    rw [he10, ← hkm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [M₀, Matrix.of_apply]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]
    · rfl

/-- **Orbit 2 (`star2 + spec3`, `u = ![0, -t, 0, t, 0, 0]`, `t ≠ 0`):**
`seedD1 - seedD3 = (t / g₀) • e0` (1 subtraction!) and `seedS2 = (t * g₃ / g₀) • e6`! -/
theorem exists_linear_full_matrix_orbit2 {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0)
    {u : Fin 6 → K} (hu0 : u 0 = 0) (hu1 : u 1 ≠ 0) (hu2 : u 2 = 0)
    (hu3 : u 3 = -u 1) (hu4 : u 4 = 0) (hu5 : u 5 = 0) :
    ∃ M : (Fin 6 → K) → Matrix (Fin 10) (Fin 10) K,
      (∀ (s : K) u' v', M (s • u' + v') = s • M u' + M v') ∧
      (∀ (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (a : Fin 6 → K),
        (∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
          tauUp R b η i (lagW3 q) =
            ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
            ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) →
        ∀ j : Fin 10, embed10 (M a j) ∈ kerImgClosure S04 R b) ∧
      (M u).det ≠ 0 := by
  let v0 : (Fin 6 → K) → Fin 10 → K := fun a ↦ seedD1 g₀ g₃ a - seedD3 g₀ g₃ a
  have hv0_u : v0 u = (-u 1 / g₀) • e10 0 := by
    dsimp only [v0]; rw [seedD1_eq hg0 hg3, seedD3_eq hg0 hg3, hu0, hu3, hu4, hu5]
    funext k; fin_cases k <;> simp [e10] <;> ring
  have hcoeff_ne : -u 1 / g₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu1) hg0
  have hs2_u1 : u1Dot g₀ g₃ (seedS2 g₀ g₃ u) ≠ 0 := by
    rw [seedS2_eq hg0, hu2, hu4]
    have : u1Dot g₀ g₃ ![0, -0 / g₀, 0, 0, 0, 0, -u 1 * g₃ / g₀ + 0, 0, 0, 0] = -u 1 * g₃ := by
      dsimp [u1Dot]; field_simp [hg0]; ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hu1) hg3
  refine ⟨fun a ↦ Matrix.of fun j ↦
    if j.1 < 9 then (T40 g₀ g₃)^[j.1] (v0 a) else seedS2 g₀ g₃ a, ?_, ?_, ?_⟩
  · intro s u' v'; ext j m
    dsimp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · have hv_lin : v0 (s • u' + v') = s • v0 u' + v0 v' := by
        dsimp only [v0]; rw [seedD1_linear, seedD3_linear hg0 hg3]; funext k; simp; ring
      rw [hv_lin, T40_iter_add, T40_iter_smul]; simp [Pi.add_apply, Pi.smul_apply]
    · rw [seedS2_linear]; simp [Pi.add_apply, Pi.smul_apply]
  · intro R b a hW23 j
    change embed10 (if j.1 < 9 then (T40 g₀ g₃)^[j.1] (v0 a) else seedS2 g₀ g₃ a) ∈
      kerImgClosure S04 R b
    split_ifs
    · have hv_mem : embed10 (v0 a) ∈ kerImgClosure S04 R b := by
        dsimp only [v0]; rw [embed10_sub]
        exact (kerImgClosure S04 R b).sub_mem (seedD1_mem R b a hg0 hg3 hW23)
          (seedD3_mem R b a hg0 hg3 hW23)
      exact T40_iter_mem_kerImgClosure R b a hg0 hW23 hv_mem _
    · exact seedS2_mem R b a hg0 hW23
  · dsimp only
    have hM_u : (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₃)^[j.1] (v0 u) else seedS2 g₀ g₃ u) =
        Matrix.of fun j : Fin 10 ↦
          if j.1 < 9 then (-u 1 / g₀) • (T40 g₀ g₃)^[j.1] (e10 0) else seedS2 g₀ g₃ u := by
      ext j m; dsimp only [Matrix.of_apply]; split_ifs
      · rw [hv0_u, T40_iter_smul]
      · rfl
    rw [hM_u]
    have hbase := det_T40_orb9_of_u1Dot_ne_zero hg0 hg3 (seedS2 g₀ g₃ u) hs2_u1
    refine det_ne_zero_of_row_span fun k ↦ ?_
    set M₀ : Matrix (Fin 10) (Fin 10) K := Matrix.of fun j : Fin 10 ↦
      if j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else seedS2 g₀ g₃ u
    have hmul : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ (isUnit_iff_ne_zero.mpr hbase)
    refine ⟨fun j ↦ if j.1 < 9 then M₀⁻¹ k j * (-u 1 / g₀)⁻¹ else M₀⁻¹ k j, ?_⟩
    funext m
    have hkm := congrFun (congrFun hmul k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at hkm
    have he10 : e10 k m = if k = m then (1 : K) else 0 := by fin_cases k <;> fin_cases m <;> rfl
    rw [he10, ← hkm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [M₀, Matrix.of_apply]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hcoeff_ne]
    · rfl

/-- **Orbit 3 (`spec0 + spec3`, `u = ![0, t, -t, -t, t, 0]`, `t ≠ 0`) when `g₀ ≠ g₃`:**
`seedS3 = (t / g₀) • e0` and `u1Dot (seedS2) = t * (g₀ - g₃) ≠ 0`! -/
theorem exists_linear_full_matrix_orbit3_ne {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0)
    (hne : g₀ ≠ g₃) {u : Fin 6 → K} (hu0 : u 0 = 0) (hu1 : u 1 ≠ 0)
    (hu2 : u 2 = -u 1) (hu4 : u 4 = u 1) :
    ∃ M : (Fin 6 → K) → Matrix (Fin 10) (Fin 10) K,
      (∀ (s : K) u' v', M (s • u' + v') = s • M u' + M v') ∧
      (∀ (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (a : Fin 6 → K),
        (∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
          tauUp R b η i (lagW3 q) =
            ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
            ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) →
        ∀ j : Fin 10, embed10 (M a j) ∈ kerImgClosure S04 R b) ∧
      (M u).det ≠ 0 := by
  have hs3_u : seedS3 g₀ g₃ u = (u 1 / g₀) • e10 0 := by
    rw [seedS3_eq hg0, hu0, hu2]; funext k; fin_cases k <;> simp [e10]
  have hcoeff_ne : u 1 / g₀ ≠ 0 := div_ne_zero hu1 hg0
  have hs2_u1 : u1Dot g₀ g₃ (seedS2 g₀ g₃ u) ≠ 0 := by
    rw [seedS2_eq hg0, hu2, hu4]
    have : u1Dot g₀ g₃ ![0, - -u 1 / g₀, 0, 0, 0, 0, -u 1 * g₃ / g₀ + u 1, 0, 0, 0] =
        u 1 * (g₀ - g₃) := by
      dsimp [u1Dot]; field_simp [hg0]; ring
    rw [this]; exact mul_ne_zero hu1 (sub_ne_zero.mpr hne)
  refine ⟨fun a ↦ Matrix.of fun j ↦
    if j.1 < 9 then (T40 g₀ g₃)^[j.1] (seedS3 g₀ g₃ a) else seedS2 g₀ g₃ a, ?_, ?_, ?_⟩
  · intro s u' v'; ext j m
    dsimp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [seedS3_linear, T40_iter_add, T40_iter_smul]; simp [Pi.add_apply, Pi.smul_apply]
    · rw [seedS2_linear]; simp [Pi.add_apply, Pi.smul_apply]
  · intro R b a hW23 j
    change embed10 (if j.1 < 9 then (T40 g₀ g₃)^[j.1] (seedS3 g₀ g₃ a) else seedS2 g₀ g₃ a) ∈
      kerImgClosure S04 R b
    split_ifs
    · exact T40_iter_mem_kerImgClosure R b a hg0 hW23 (seedS3_mem R b a hg0 hW23) _
    · exact seedS2_mem R b a hg0 hW23
  · dsimp only
    have hM_u : (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₃)^[j.1] (seedS3 g₀ g₃ u) else seedS2 g₀ g₃ u) =
        Matrix.of fun j : Fin 10 ↦
          if j.1 < 9 then (u 1 / g₀) • (T40 g₀ g₃)^[j.1] (e10 0) else seedS2 g₀ g₃ u := by
      ext j m; dsimp only [Matrix.of_apply]; split_ifs
      · rw [hs3_u, T40_iter_smul]
      · rfl
    rw [hM_u]
    have hbase := det_T40_orb9_of_u1Dot_ne_zero hg0 hg3 (seedS2 g₀ g₃ u) hs2_u1
    refine det_ne_zero_of_row_span fun k ↦ ?_
    set M₀ : Matrix (Fin 10) (Fin 10) K := Matrix.of fun j : Fin 10 ↦
      if j.1 < 9 then (T40 g₀ g₃)^[j.1] (e10 0) else seedS2 g₀ g₃ u
    have hmul : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ (isUnit_iff_ne_zero.mpr hbase)
    refine ⟨fun j ↦ if j.1 < 9 then M₀⁻¹ k j * (u 1 / g₀)⁻¹ else M₀⁻¹ k j, ?_⟩
    funext m
    have hkm := congrFun (congrFun hmul k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at hkm
    have he10 : e10 k m = if k = m then (1 : K) else 0 := by fin_cases k <;> fin_cases m <;> rfl
    rw [he10, ← hkm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [M₀, Matrix.of_apply]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hcoeff_ne]
    · rfl

/-- **Orbit 3 at `g₀ = g₃` off-subspace kill (explicit `β`):**
if `w` is a linear-in-`a` seed such that `w u = ∑ j < 9, β j • T40^j(seedS3 u)` and
`u1Dot g₀ g₀ (w v - ∑ j < 9, β j • T40^j(seedS3 v)) ≠ 0`, then for generic `s ≠ 0`,
`T40^0..8(seedS3 (s⁻¹ • u + v))` together with `w (s⁻¹ • u + v)` has nonzero determinant! -/
theorem exists_ne_zero_det_orbit3_eq_off [Infinite K] {g₀ : K} (hg0 : g₀ ≠ 0)
    {u v : Fin 6 → K} (hu0 : u 0 = 0) (hu1 : u 1 ≠ 0) (hu2 : u 2 = -u 1)
    (w : (Fin 6 → K) → Fin 10 → K)
    (hw_lin : ∀ (s : K) u' v', w (s • u' + v') = s • w u' + w v')
    (β : Fin 10 → K)
    (hwu_β : w u = ∑ j ∈ Finset.univ.erase (9 : Fin 10),
      β j • (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ u))
    (hwc : u1Dot g₀ g₀ (w v - ∑ j ∈ Finset.univ.erase (9 : Fin 10),
      β j • (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ v)) ≠ 0) :
    ∃ s : K, s ≠ 0 ∧
      (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ (s⁻¹ • u + v))
        else w (s⁻¹ • u + v)).det ≠ 0 := by
  have hs3_u : seedS3 g₀ g₀ u = (u 1 / g₀) • e10 0 := by
    rw [seedS3_eq hg0, hu0, hu2]; funext k; fin_cases k <;> simp [e10]
  have hcoeff_ne : u 1 / g₀ ≠ 0 := div_ne_zero hu1 hg0
  set w_const : Fin 10 → K :=
    w v - ∑ j ∈ Finset.univ.erase (9 : Fin 10), β j • (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ v)
  have hw_const_eq (s : K) :
      w (s⁻¹ • u + v) -
        ∑ j ∈ Finset.univ.erase (9 : Fin 10), β j • (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ (s⁻¹ • u + v)) =
      w_const := by
    rw [hw_lin, seedS3_linear]
    have hsum :
        ∑ j ∈ Finset.univ.erase (9 : Fin 10),
          β j • (T40 g₀ g₀)^[j.1] (s⁻¹ • seedS3 g₀ g₀ u + seedS3 g₀ g₀ v) =
        s⁻¹ • w u +
          ∑ j ∈ Finset.univ.erase (9 : Fin 10), β j • (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ v) := by
      rw [hwu_β, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [T40_iter_add, T40_iter_smul, smul_add, smul_smul, smul_smul, mul_comm (β j) s⁻¹]
    rw [hsum]; dsimp only [w_const]; funext i; simp
  let P : Polynomial K :=
    (Matrix.of fun j : Fin 10 ↦
      if j.1 < 9 then
        fun m ↦ Polynomial.C ((T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ u) m) +
          Polynomial.X * Polynomial.C ((T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ v) m)
      else fun m ↦ Polynomial.C (w_const m)).det
  have hP_eval (s : K) : P.eval s =
      (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ u) + s • (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ v)
        else w_const).det := by
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext j m
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    dsimp only [Matrix.of_apply]
    split_ifs
    · simp only [Polynomial.coe_evalRingHom, map_add, map_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have hP0 : P.eval 0 ≠ 0 := by
    rw [hP_eval 0]
    have hM0 : (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ u) + (0 : K) • (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ v)
        else w_const) =
        Matrix.of fun j : Fin 10 ↦
          if j.1 < 9 then (u 1 / g₀) • (T40 g₀ g₀)^[j.1] (e10 0) else w_const := by
      ext j m; dsimp only [Matrix.of_apply]; split_ifs
      · rw [zero_smul, add_zero, hs3_u, T40_iter_smul]
      · rfl
    rw [hM0]
    have hbase := det_T40_orb9_of_u1Dot_ne_zero hg0 hg0 w_const hwc
    refine det_ne_zero_of_row_span fun k ↦ ?_
    set N₀ : Matrix (Fin 10) (Fin 10) K := Matrix.of fun j : Fin 10 ↦
      if j.1 < 9 then (T40 g₀ g₀)^[j.1] (e10 0) else w_const
    have hmul : N₀⁻¹ * N₀ = 1 := Matrix.nonsing_inv_mul N₀ (isUnit_iff_ne_zero.mpr hbase)
    refine ⟨fun j ↦ if j.1 < 9 then N₀⁻¹ k j * (u 1 / g₀)⁻¹ else N₀⁻¹ k j, ?_⟩
    funext m
    have hkm := congrFun (congrFun hmul k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at hkm
    have he10 : e10 k m = if k = m then (1 : K) else 0 := by fin_cases k <;> fin_cases m <;> rfl
    rw [he10, ← hkm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [N₀, Matrix.of_apply]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hcoeff_ne]
    · rfl
  have hP_ne : P ≠ 0 := fun h0 ↦ hP0 (by rw [h0, Polynomial.eval_zero])
  have hXP_ne : Polynomial.X * P ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hP_ne
  obtain ⟨s, hs⟩ : ∃ s : K, (Polynomial.X * P).eval s ≠ 0 := by
    by_contra hall; push Not at hall
    classical
    have hfin : {s : K | (Polynomial.X * P).eval s = 0}.Finite :=
      (Polynomial.X * P).roots.toFinset.finite_toSet.subset fun s hs' ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hXP_ne]
        exact hs'
    exact Set.infinite_univ (hfin.subset fun s _ ↦ hall s)
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at hs
  refine ⟨s, hs.1, ?_⟩
  set M_s : Matrix (Fin 10) (Fin 10) K := Matrix.of fun j ↦
    if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ (s⁻¹ • u + v)) else w (s⁻¹ • u + v)
  set M_ev : Matrix (Fin 10) (Fin 10) K := Matrix.of fun j ↦
    if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ u) + s • (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ v)
    else w_const
  have hM_ev_det : M_ev.det ≠ 0 := by rw [← hP_eval s]; exact hs.2
  let E : Matrix (Fin 10) (Fin 10) K := Matrix.of fun i j ↦
    if i.1 < 9 then (if i = j then s else 0)
    else (if j = 9 then 1 else -β j)
  have hEM : E * M_s = M_ev := by
    ext i m
    rw [Matrix.mul_apply]
    by_cases hi : i.1 < 9
    · rw [Finset.sum_eq_single i]
      · dsimp only [E, M_s, M_ev, Matrix.of_apply]
        rw [ite_eq_left hi, ite_eq_left rfl, ite_eq_left hi, ite_eq_left hi,
          seedS3_linear, T40_iter_add, T40_iter_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hs.1]
      · intro j _ hji
        dsimp only [E, Matrix.of_apply]
        rw [ite_eq_left hi, ite_eq_right (Ne.symm hji), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · have hi9 : i = 9 := Fin.ext (by omega)
      subst hi9
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (9 : Fin 10))]
      have h9 : E 9 9 * M_s 9 m = w (s⁻¹ • u + v) m := by
        dsimp only [E, M_s, Matrix.of_apply]; simp
      rw [h9]
      have hsum_er :
          ∑ j ∈ Finset.univ.erase (9 : Fin 10), E 9 j * M_s j m =
            -(∑ j ∈ Finset.univ.erase (9 : Fin 10),
              β j * (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ (s⁻¹ • u + v)) m) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ 9 := Finset.ne_of_mem_erase hj
        have hlt : j.1 < 9 := by have := j.isLt; by_contra hge; exact hne (Fin.ext (by omega))
        dsimp only [E, M_s, Matrix.of_apply]
        rw [ite_eq_right (by omega : ¬ (9 : Fin 10).1 < 9), ite_eq_right hne, ite_eq_left hlt]
        ring
      rw [hsum_er]
      have hwc_m := congrFun (hw_const_eq s) m
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hwc_m
      dsimp only [M_ev, Matrix.of_apply]
      rw [ite_eq_right (by omega : ¬ (9 : Fin 10).1 < 9), ← hwc_m]; ring
  intro hdet0
  have h1 := congrArg Matrix.det hEM
  rw [Matrix.det_mul, hdet0, mul_zero] at h1
  exact hM_ev_det h1.symm

private theorem u1Dot_T40_iter_eq {g₀ : K} (hg0 : g₀ ≠ 0) (n : ℕ) (w : Fin 10 → K) :
    u1Dot g₀ g₀ ((T40 g₀ g₀)^[n] w) = u1Dot g₀ g₀ w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 (x : Fin 10 → K) : u1Dot g₀ g₀ (T40 g₀ g₀ x) = u1Dot g₀ g₀ x := by
      dsimp [u1Dot, T40, T10, A10Mat, A10MatInv, g03]; field_simp [hg0]; ring
    rw [h1, ih]

private theorem T40_iter3_e0_eq {g₀ : K} (hg0 : g₀ ≠ 0) :
    (T40 g₀ g₀)^[3] (e10 0) = ![0, 0, -1, 0, 0, 0, -g₀, 0, 0, 0] := by
  have h1 : (T40 g₀ g₀)^[1] (e10 0) = ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03, e10] <;> ring
  have h2 : (T40 g₀ g₀)^[2] (e10 0) = ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0] := by
    rw [Function.iterate_succ_apply', h1]
    funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> ring
  rw [Function.iterate_succ_apply', h2]
  funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring

private theorem T40_iter7_e0_eq {g₀ : K} (hg0 : g₀ ≠ 0) :
    (T40 g₀ g₀)^[7] (e10 0) = ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by
  have h3 := T40_iter3_e0_eq hg0
  have h4 : (T40 g₀ g₀)^[4] (e10 0) = ![0, 0, 0, 0, 0, 0, 0, -g₀, 0, 0] := by
    rw [Function.iterate_succ_apply', h3]
    funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring
  have h5 : (T40 g₀ g₀)^[5] (e10 0) = ![0, -1, 0, 0, 0, 0, 0, 0, -g₀, 0] := by
    rw [Function.iterate_succ_apply', h4]
    funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring
  have h6 : (T40 g₀ g₀)^[6] (e10 0) = ![0, 0, -1, 0, -1, 0, 0, 0, 0, -g₀] := by
    rw [Function.iterate_succ_apply', h5]
    funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring
  rw [Function.iterate_succ_apply', h6]
  funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring

/-- **Orbit 3 at `g₀ = g₃`, `v 5 ≠ v 0`:** `seedS1` + `T40^0..8(seedS3)` has nonzero det for
generic `s ≠ 0`. -/
theorem exists_ne_zero_det_orbit3_eq_v5_ne [Infinite K] {g₀ : K} (hg0 : g₀ ≠ 0)
    {u v : Fin 6 → K} (hu0 : u 0 = 0) (hu1 : u 1 ≠ 0) (hu2 : u 2 = -u 1) (hu5 : u 5 = 0)
    (hv5 : v 5 ≠ v 0) :
    ∃ s : K, s ≠ 0 ∧
      (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ (s⁻¹ • u + v))
        else seedS1 g₀ g₀ (s⁻¹ • u + v)).det ≠ 0 := by
  have hs3_u : seedS3 g₀ g₀ u = (u 1 / g₀) • e10 0 := by
    rw [seedS3_eq hg0, hu0, hu2]; funext k; fin_cases k <;> simp [e10]
  refine exists_ne_zero_det_orbit3_eq_off hg0 hu0 hu1 hu2 (seedS1 g₀ g₀)
    (fun s u' v' ↦ seedS1_linear g₀ g₀ s u' v') (Pi.single 3 (-1)) ?_ ?_
  · rw [Finset.sum_eq_single (3 : Fin 10)]
    · simp only [Pi.single_eq_same, show (3 : Fin 10).1 = 3 from rfl]
      rw [hs3_u, T40_iter_smul, T40_iter3_e0_eq hg0, seedS1_eq hg0, hu2, hu5]
      funext k; fin_cases k <;> dsimp <;> field_simp [hg0] <;> ring
    · intro j _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
    · intro hnot; exact absurd (by decide : (3 : Fin 10) ∈ Finset.univ.erase 9) hnot
  · rw [Finset.sum_eq_single (3 : Fin 10)]
    · simp only [Pi.single_eq_same, neg_one_smul, sub_neg_eq_add, show (3 : Fin 10).1 = 3 from rfl]
      have hlin : u1Dot g₀ g₀ (seedS1 g₀ g₀ v + (T40 g₀ g₀)^[3] (seedS3 g₀ g₀ v)) =
          u1Dot g₀ g₀ (seedS1 g₀ g₀ v) + u1Dot g₀ g₀ ((T40 g₀ g₀)^[3] (seedS3 g₀ g₀ v)) := by
        unfold u1Dot; simp; ring
      rw [hlin, u1Dot_T40_iter_eq hg0, seedS1_eq hg0, seedS3_eq hg0]
      have hval : u1Dot g₀ g₀ ![0, 0, -v 2 / g₀, 0, 0, 0, -v 2 * g₀ / g₀ + v 5, 0, 0, 0] +
          u1Dot g₀ g₀ ![-v 2 / g₀, 0, 0, 0, 0, 0, -v 0 * g₀ / g₀, 0, 0, 0] =
          g₀ * (v 5 - v 0) := by
        dsimp [u1Dot]; field_simp [hg0]; ring
      rw [hval]
      exact mul_ne_zero hg0 (sub_ne_zero.mpr hv5)
    · intro j _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
    · intro hnot; exact absurd (by decide : (3 : Fin 10) ∈ Finset.univ.erase 9) hnot

/-- **Orbit 3 at `g₀ = g₃`, `v 4 ≠ v 1`:** `seedS2` + `T40^0..8(seedS3)` has nonzero det for
generic `s ≠ 0`. -/
theorem exists_ne_zero_det_orbit3_eq_v4_ne [Infinite K] {g₀ : K} (hg0 : g₀ ≠ 0)
    {u v : Fin 6 → K} (hu0 : u 0 = 0) (hu1 : u 1 ≠ 0) (hu2 : u 2 = -u 1) (hu4 : u 4 = u 1)
    (hv4 : v 4 ≠ v 1) :
    ∃ s : K, s ≠ 0 ∧
      (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ (s⁻¹ • u + v))
        else seedS2 g₀ g₀ (s⁻¹ • u + v)).det ≠ 0 := by
  have hs3_u : seedS3 g₀ g₀ u = (u 1 / g₀) • e10 0 := by
    rw [seedS3_eq hg0, hu0, hu2]; funext k; fin_cases k <;> simp [e10]
  let β : Fin 10 → K := ![-1, 0, 0, 0, 0, 0, 0, 1, 0, 0]
  have hsum_er (f : Fin 10 → Fin 10 → K) :
      ∑ j ∈ Finset.univ.erase (9 : Fin 10), β j • f j = -f 0 + f 7 := by
    have hset : (Finset.univ.erase (9 : Fin 10) : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} :=
      by decide
    rw [hset]
    funext k
    simp [Finset.sum_insert, β]
  refine exists_ne_zero_det_orbit3_eq_off hg0 hu0 hu1 hu2 (seedS2 g₀ g₀)
    (fun s u' v' ↦ seedS2_linear g₀ g₀ s u' v') β ?_ ?_
  · rw [hsum_er]
    simp only [Fin.val_zero, show (7 : Fin 10).1 = 7 from rfl, Function.iterate_zero_apply]
    rw [hs3_u, T40_iter_smul, T40_iter7_e0_eq hg0, seedS2_eq hg0, hu2, hu4]
    funext k; fin_cases k <;> dsimp [e10] <;> field_simp [hg0] <;> ring
  · rw [hsum_er]
    simp only [Fin.val_zero, show (7 : Fin 10).1 = 7 from rfl, Function.iterate_zero_apply]
    have hlin : u1Dot g₀ g₀ (seedS2 g₀ g₀ v - (-seedS3 g₀ g₀ v + (T40 g₀ g₀)^[7] (seedS3 g₀ g₀ v))) =
        u1Dot g₀ g₀ (seedS2 g₀ g₀ v) + u1Dot g₀ g₀ (seedS3 g₀ g₀ v) -
          u1Dot g₀ g₀ ((T40 g₀ g₀)^[7] (seedS3 g₀ g₀ v)) := by
      unfold u1Dot; simp; ring
    rw [hlin, u1Dot_T40_iter_eq hg0, add_sub_cancel_right, seedS2_eq hg0]
    have hval : u1Dot g₀ g₀ ![0, -v 2 / g₀, 0, 0, 0, 0, -v 1 * g₀ / g₀ + v 4, 0, 0, 0] =
        g₀ * (v 4 - v 1) := by
      dsimp [u1Dot]; field_simp [hg0]; ring
    rw [hval]
    exact mul_ne_zero hg0 (sub_ne_zero.mpr hv4)

private theorem T40_iter2_e0_eq {g₀ : K} :
    (T40 g₀ g₀)^[2] (e10 0) = ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0] := by
  have h1 : (T40 g₀ g₀)^[1] (e10 0) = ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03, e10] <;> ring
  rw [Function.iterate_succ_apply', h1]
  funext i; fin_cases i <;> dsimp [T40, T10, A10Mat, A10MatInv, g03] <;> ring

private theorem hsum_er_v3 (f : Fin 10 → Fin 10 → K) :
    ∑ j ∈ Finset.univ.erase (9 : Fin 10),
      (![-1, 0, -1, -1, 0, 0, 0, 1, 0, 0] : Fin 10 → K) j • f j = -f 0 - f 2 - f 3 + f 7 := by
  have hset : (Finset.univ.erase (9 : Fin 10) : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} :=
    by decide
  rw [hset]
  funext k
  simp [Finset.sum_insert]
  ring

private theorem v3_ne_u_eq {g₀ : K} (hg0 : g₀ ≠ 0) {u : Fin 6 → K}
    (hu0 : u 0 = 0) (hu2 : u 2 = -u 1) (hu3 : u 3 = -u 1) (hu4 : u 4 = u 1) (hu5 : u 5 = 0) :
    -seedS3 g₀ g₀ u - (T40 g₀ g₀)^[2] (seedS3 g₀ g₀ u) - (T40 g₀ g₀)^[3] (seedS3 g₀ g₀ u) +
      (T40 g₀ g₀)^[7] (seedS3 g₀ g₀ u) = seedD1 g₀ g₀ u := by
  have hs3_u : seedS3 g₀ g₀ u = (u 1 / g₀) • e10 0 := by
    rw [seedS3_eq hg0, hu0, hu2]; funext k; fin_cases k <;> simp [e10]
  rw [hs3_u, T40_iter_smul, T40_iter_smul, T40_iter_smul, T40_iter2_e0_eq, T40_iter3_e0_eq hg0,
    T40_iter7_e0_eq hg0, seedD1_eq hg0 hg0, hu3, hu4, hu5]
  funext k; fin_cases k <;> dsimp [e10] <;> field_simp [hg0] <;> ring

private theorem v3_ne_v_val {g₀ : K} (hg0 : g₀ ≠ 0) {v : Fin 6 → K} (hv5 : v 5 = v 0) :
    u1Dot g₀ g₀ (seedD1 g₀ g₀ v) + 2 * u1Dot g₀ g₀ (seedS3 g₀ g₀ v) =
      -g₀ * (v 3 - (-v 0 - v 1)) := by
  rw [seedD1_eq hg0 hg0, seedS3_eq hg0, hv5]
  dsimp [u1Dot]; field_simp [hg0]; ring

private theorem u1Dot_lin5 (g₀ : K) (w₀ w₁ w₂ w₃ w₄ : Fin 10 → K) :
    u1Dot g₀ g₀ (w₀ - (-w₁ - w₂ - w₃ + w₄)) =
      u1Dot g₀ g₀ w₀ + u1Dot g₀ g₀ w₁ + u1Dot g₀ g₀ w₂ + u1Dot g₀ g₀ w₃ - u1Dot g₀ g₀ w₄ := by
  unfold u1Dot; simp; ring

/-- **Orbit 3 at `g₀ = g₃`, `v 5 = v 0 ∧ v 3 ≠ -v 0 - v 1`:** `seedD1` + `T40^0..8(seedS3)` has
nonzero det for generic `s ≠ 0`. -/
theorem exists_ne_zero_det_orbit3_eq_v3_ne [Infinite K] {g₀ : K} (hg0 : g₀ ≠ 0)
    {u v : Fin 6 → K} (hu0 : u 0 = 0) (hu1 : u 1 ≠ 0) (hu2 : u 2 = -u 1) (hu3 : u 3 = -u 1)
    (hu4 : u 4 = u 1) (hu5 : u 5 = 0) (hv5 : v 5 = v 0) (hv3 : v 3 ≠ -v 0 - v 1) :
    ∃ s : K, s ≠ 0 ∧
      (Matrix.of fun j : Fin 10 ↦
        if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ (s⁻¹ • u + v))
        else seedD1 g₀ g₀ (s⁻¹ • u + v)).det ≠ 0 := by
  refine exists_ne_zero_det_orbit3_eq_off hg0 hu0 hu1 hu2 (seedD1 g₀ g₀)
    (fun s u' v' ↦ seedD1_linear g₀ g₀ s u' v') ![-1, 0, -1, -1, 0, 0, 0, 1, 0, 0] ?_ ?_
  · rw [hsum_er_v3]
    simp only [Fin.val_zero, Fin.val_two, show (3 : Fin 10).1 = 3 from rfl,
      show (7 : Fin 10).1 = 7 from rfl, Function.iterate_zero_apply]
    exact (v3_ne_u_eq hg0 hu0 hu2 hu3 hu4 hu5).symm
  · rw [hsum_er_v3]
    simp only [Fin.val_zero, Fin.val_two, show (3 : Fin 10).1 = 3 from rfl,
      show (7 : Fin 10).1 = 7 from rfl, Function.iterate_zero_apply]
    rw [u1Dot_lin5, u1Dot_T40_iter_eq hg0, u1Dot_T40_iter_eq hg0, u1Dot_T40_iter_eq hg0]
    have h2 : u1Dot g₀ g₀ (seedD1 g₀ g₀ v) + u1Dot g₀ g₀ (seedS3 g₀ g₀ v) +
        u1Dot g₀ g₀ (seedS3 g₀ g₀ v) + u1Dot g₀ g₀ (seedS3 g₀ g₀ v) -
        u1Dot g₀ g₀ (seedS3 g₀ g₀ v) =
        u1Dot g₀ g₀ (seedD1 g₀ g₀ v) + 2 * u1Dot g₀ g₀ (seedS3 g₀ g₀ v) := by ring
    rw [h2, v3_ne_v_val hg0 hv5]
    exact mul_ne_zero (neg_ne_zero.mpr hg0) (sub_ne_zero.mpr hv3)

/-! ### Section 6: Face-1 Surjectivity & Full 15D Kill for Orbit 3 at `g₀ = g₃, v 0 ≠ 0` -/

/-- Face set `S014 = {0, 1, 4} ⊆ Fin 5`. -/
def S014 : Finset (Fin 5) := {0, 1, 4}

private theorem mem_S014_0 : (0 : Fin 5) ∈ S014 := by decide
private theorem mem_S014_1 : (1 : Fin 5) ∈ S014 := by decide
private theorem mem_S014_4 : (4 : Fin 5) ∈ S014 := by decide
private theorem S04_subset_S014 : S04 ⊆ S014 := by decide

private theorem kerImgStep_mono_S {R : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S₁ S₂ : Finset (Fin 5)} (hsub : S₁ ⊆ S₂) :
    ∀ n : ℕ, kerImgStep S₁ R b n ≤ kerImgStep S₂ R b n
  | 0 => le_rfl
  | n + 1 => by
    have ih := kerImgStep_mono_S (R := R) (b := b) hsub n
    rw [kerImgStep, kerImgStep]
    refine sup_le (ih.trans le_sup_left) ?_
    refine iSup_le fun i ↦ iSup_le fun hi ↦ iSup_le fun j ↦ iSup_le fun hj ↦ ?_
    refine (Submodule.map_mono (Submodule.comap_mono ih)).trans ?_
    refine le_trans ?_ le_sup_right
    refine le_trans ?_ (le_iSup (fun i' : Fin 5 ↦ ⨆ (_ : i' ∈ S₂), ⨆ j' : Fin 5, ⨆ (_ : j' ∈ S₂),
      Submodule.map (tauUpLin R b i') (Submodule.comap (tauUpLin R b j') (kerImgStep S₂ R b n))) i)
    refine le_trans ?_ (le_iSup (fun _ : i ∈ S₂ ↦ ⨆ j' : Fin 5, ⨆ (_ : j' ∈ S₂),
      Submodule.map (tauUpLin R b i) (Submodule.comap (tauUpLin R b j') (kerImgStep S₂ R b n))) (hsub hi))
    refine le_trans ?_ (le_iSup (fun j' : Fin 5 ↦ ⨆ (_ : j' ∈ S₂),
      Submodule.map (tauUpLin R b i) (Submodule.comap (tauUpLin R b j') (kerImgStep S₂ R b n))) j)
    exact le_iSup (fun _ : j ∈ S₂ ↦
      Submodule.map (tauUpLin R b i) (Submodule.comap (tauUpLin R b j) (kerImgStep S₂ R b n))) (hsub hj)

private theorem kerImgClosure_mono_S {R : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S₁ S₂ : Finset (Fin 5)} (hsub : S₁ ⊆ S₂) :
    kerImgClosure S₁ R b ≤ kerImgClosure S₂ R b := by
  intro v hv
  rw [mem_kerImgClosure_iff] at hv ⊢
  obtain ⟨n, hn⟩ := hv
  exact ⟨n, kerImgStep_mono_S hsub n hn⟩

private theorem sum_w2_single_eq_zero {a : Fin 6 → K} {m : Fin 5} {u₅ : Vertex 5}
    (h : ∀ r : Fin 6, (Fin.insertNth m false (w2V r) : Vertex 5) ≠ u₅) :
    ∑ r : Fin 6, a r * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (w2V r)) = 0 :=
  Finset.sum_eq_zero fun r _ ↦ by rw [Pi.single_eq_of_ne (h r), mul_zero]

private theorem sum_w2_single_eq_single {a : Fin 6 → K} {m : Fin 5} {u₅ : Vertex 5} (r₀ : Fin 6)
    (heq : (Fin.insertNth m false (w2V r₀) : Vertex 5) = u₅)
    (hne : ∀ r : Fin 6, r ≠ r₀ → (Fin.insertNth m false (w2V r) : Vertex 5) ≠ u₅) :
    ∑ r : Fin 6, a r * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (w2V r)) = a r₀ := by
  rw [Finset.sum_eq_single r₀]
  · rw [heq, Pi.single_eq_same, mul_one]
  · intro r _ hr; rw [Pi.single_eq_of_ne (hne r hr), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ r₀) hnot

private theorem sum_w3_single_eq_zero {g : Fin 4 → K} {m : Fin 5} {u₅ : Vertex 5}
    (h : ∀ p : Fin 4, (Fin.insertNth m false (lagW3 p) : Vertex 5) ≠ u₅) :
    ∑ p : Fin 4, g p * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (lagW3 p)) = 0 :=
  Finset.sum_eq_zero fun p _ ↦ by rw [Pi.single_eq_of_ne (h p), mul_zero]

private theorem sum_w3_single_eq_single {g : Fin 4 → K} {m : Fin 5} {u₅ : Vertex 5} (p₀ : Fin 4)
    (heq : (Fin.insertNth m false (lagW3 p₀) : Vertex 5) = u₅)
    (hne : ∀ p : Fin 4, p ≠ p₀ → (Fin.insertNth m false (lagW3 p) : Vertex 5) ≠ u₅) :
    ∑ p : Fin 4, g p * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (lagW3 p)) = g p₀ := by
  rw [Finset.sum_eq_single p₀]
  · rw [heq, Pi.single_eq_same, mul_one]
  · intro p _ hp; rw [Pi.single_eq_of_ne (hne p hp), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ p₀) hnot

/-- **Explicit lower-triangular right inverse of `tauUp · 1` whenever `g₀ ≠ 0, a 0 ≠ 0`:**
on the 4 columns `(0,0,1,1,1), (0,0,0,1,1), (0,0,1,0,1), (0,0,1,1,0)` (all with coord 1 = `false`),
the `W₃`-block of `tauUp · 1` is lower-triangular with diagonal `(g₀, a 0, a 0, a 0)` (`det = -g₀ (a 0)³`),
so `tauUp R b · 1` is **unconditionally surjective onto `{w | w top4V = 0}`**! -/
theorem surj_tau1_of_g03_a0_ne (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (ha0 : a 0 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (w : Vertex 4 → K) (hwtop : w top4V = 0) :
    ∃ η : Vertex 5 → K, tauUp R b η 1 = w := by
  classical
  let c0 : Vertex 5 := ![false, false, true, true, true]
  let c1 : Vertex 5 := ![false, false, false, true, true]
  let c2 : Vertex 5 := ![false, false, true, false, true]
  let c3 : Vertex 5 := ![false, false, true, true, false]
  -- Base vector `η₀` fixes all weight `< 3` vertices (supported strictly on `u₅ 1 = true`).
  let η₀ : Vertex 5 → K := fun u₅ ↦
    if u₅ 1 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 1 u₅) else 0
  let y1 : K := (w (lagW3 1) - tauUp R b η₀ 1 (lagW3 1)) / a 0
  let y2 : K := (w (lagW3 2) - tauUp R b η₀ 1 (lagW3 2)) / a 0
  let y3 : K := (w (lagW3 3) - tauUp R b η₀ 1 (lagW3 3)) / a 0
  let y0 : K := (w (lagW3 0) - tauUp R b η₀ 1 (lagW3 0) -
      a 0 * y1 - a 1 * y2 - a 2 * y3) / g₀
  let η : Vertex 5 → K :=
    η₀ + y0 • Pi.single c0 1 + y1 • Pi.single c1 1 + y2 • Pi.single c2 1 + y3 • Pi.single c3 1
  have hlin (η₁ η₂ : Vertex 5 → K) (v : Vertex 4) :
      tauUp R b (η₁ + η₂) 1 v = tauUp R b η₁ 1 v + tauUp R b η₂ 1 v := by
    have h := tauUp_lin R b η₁ η₂ 1 1 v
    have heq : (fun S ↦ η₁ S + 1 * η₂ S) = η₁ + η₂ := by funext S; simp
    rw [heq, one_mul] at h; exact h
  have hsmul (c : K) (η₁ : Vertex 5 → K) (v : Vertex 4) :
      tauUp R b (c • η₁) 1 v = c * tauUp R b η₁ 1 v := by
    have h := tauUp_lin R b (fun _ ↦ 0) η₁ c 1 v
    have heq : (fun S ↦ (0 : K) + c * η₁ S) = c • η₁ := by funext S; simp
    rw [heq, tauUp_zero, zero_add] at h; exact h
  have hlt_single (u₅ : Vertex 5) (hu1 : u₅ 1 = false) (v : Vertex 4)
      (hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true v : Vertex 5) < 4) :
      tauUp R b (Pi.single u₅ (1 : K)) 1 v = 0 := by
    simp only [tauUp, hlt, ↓reduceIte]
    have hne : (Fin.insertNth (1 : Fin 5) true v : Vertex 5) ≠ u₅ := fun h ↦ by
      have h1 := congrFun h 1
      simp [hu1] at h1
    exact Pi.single_eq_of_ne hne 1
  have hW3_c0 (q : Fin 4) : tauUp R b (Pi.single c0 (1 : K)) 1 (lagW3 q) =
      if q = 0 then g₀ else 0 := by
    rw [hW23]
    fin_cases q
    · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_single 0 (by decide) (by decide)]
      simp [g03]
    · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; simp
  have hW3_c1 (q : Fin 4) : tauUp R b (Pi.single c1 (1 : K)) 1 (lagW3 q) =
      if q = 0 ∨ q = 1 then a 0 else 0 := by
    rw [hW23]
    fin_cases q
    · rw [sum_w2_single_eq_single 0 (by decide) (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_single 0 (by decide) (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; simp
  have hW3_c2 (q : Fin 4) : tauUp R b (Pi.single c2 (1 : K)) 1 (lagW3 q) =
      if q = 0 then a 1 else if q = 2 then a 0 else 0 := by
    rw [hW23]
    fin_cases q
    · rw [sum_w2_single_eq_single 1 (by decide) (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_single 0 (by decide) (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; simp
  have hW3_c3 (q : Fin 4) : tauUp R b (Pi.single c3 (1 : K)) 1 (lagW3 q) =
      if q = 0 then a 2 else if q = 3 then a 0 else 0 := by
    rw [hW23]
    fin_cases q
    · rw [sum_w2_single_eq_single 2 (by decide) (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; simp
    · rw [sum_w2_single_eq_single 0 (by decide) (by decide), sum_w3_single_eq_zero (by decide)]; simp
  refine ⟨η, ?_⟩
  funext v
  by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true v : Vertex 5) < 4
  · dsimp only [η]
    rw [hlin, hlin, hlin, hlin, hsmul, hsmul, hsmul, hsmul,
      hlt_single c0 rfl v hlt, hlt_single c1 rfl v hlt, hlt_single c2 rfl v hlt,
      hlt_single c3 rfl v hlt]
    simp only [mul_zero, add_zero, tauUp, hlt, ↓reduceIte, η₀, Fin.insertNth_apply_same, true_and,
      Fin.removeNth_insertNth]
  · by_cases htop : v = top4V
    · subst htop; rw [hwtop]; exact tauUp_top R b η 1
    · obtain ⟨q, rfl⟩ := (show ∀ u : Vertex 4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u : Vertex 5) < 4 →
          u ≠ top4V → ∃ q : Fin 4, u = lagW3 q from by decide) v hlt htop
      dsimp only [η]
      rw [hlin, hlin, hlin, hlin, hsmul, hsmul, hsmul, hsmul,
        hW3_c0 q, hW3_c1 q, hW3_c2 q, hW3_c3 q]
      fin_cases q <;> dsimp [y0, y1, y2, y3] <;> field_simp [hg0, ha0] <;> ring

/-- **Orbit 3 at `g₀ = g₃, v 0 ≠ 0`, Case A (`a = ![v₀, 0, t₂, -v₀, 0, v₀]`):**
`e_{(1,0,1,0,0)} ∈ ker(tauUp · 1)` produces `2 v₀ • e10 6`, and `d1 - 2 v₀ • e10 6 = (v₀/g₀) T40^3(e0)`,
giving **FULL 15D** `kerImgClosure S014` for ARBITRARY `t₂ : K`! -/
theorem kerImgClosure_full15_014_of_v0_ne_t1_zero [CharZero K]
    (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {g₀ v₀ t₂ : K} (hg0 : g₀ ≠ 0) (hv0 : v₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, (![v₀, 0, t₂, -v₀, 0, v₀] : Fin 6 → K) r *
          η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₀ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (v : Vertex 4 → K) (hvtop : v top4V = 0) :
    v ∈ kerImgClosure S014 R b := by
  set a : Fin 6 → K := ![v₀, 0, t₂, -v₀, 0, v₀]
  have hmono := kerImgClosure_mono_S (R := R) (b := b) S04_subset_S014
  -- `e_{(1,0,1,0,0)} ∈ ker(tauUp · 1)` because `a 4 = 0`!
  let u₅ : Vertex 5 := ![true, false, true, false, false]
  have hker1 : tauUp R b (Pi.single u₅ (1 : K)) 1 = 0 := by
    funext w
    by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w : Vertex 5) < 4
    · simp only [tauUp, hlt, ↓reduceIte, Pi.zero_apply]
      have hne : (Fin.insertNth (1 : Fin 5) true w : Vertex 5) ≠ u₅ := fun h ↦ by
        have h1 := congrFun h 1; simp [u₅] at h1
      exact Pi.single_eq_of_ne hne 1
    · by_cases htop : w = top4V
      · subst htop; exact tauUp_top R b (Pi.single u₅ 1) 1
      · obtain ⟨q, rfl⟩ := (show ∀ u : Vertex 4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u : Vertex 5) < 4 →
            u ≠ top4V → ∃ q : Fin 4, u = lagW3 q from by decide) w hlt htop
        rw [hW23, Pi.zero_apply]
        fin_cases q
        · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; ring
        · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; ring
        · rw [sum_w2_single_eq_single 4 (by decide) (by decide), sum_w3_single_eq_zero (by decide)]
          simp [a]
        · rw [sum_w2_single_eq_single 4 (by decide) (by decide), sum_w3_single_eq_zero (by decide)]
          simp [a]
  have hmem_t0 : tauUp R b (Pi.single u₅ (1 : K)) 0 ∈ kerImgClosure S014 R b := by
    rw [mem_kerImgClosure_iff]
    refine ⟨1, ?_⟩
    rw [kerImgStep, Submodule.mem_sup]
    refine ⟨0, Submodule.zero_mem _, tauUp R b (Pi.single u₅ (1 : K)) 0, ?_, zero_add _⟩
    refine Submodule.mem_iSup_of_mem (0 : Fin 5) (Submodule.mem_iSup_of_mem mem_S014_0 ?_)
    refine Submodule.mem_iSup_of_mem (1 : Fin 5) (Submodule.mem_iSup_of_mem mem_S014_1 ?_)
    exact ⟨Pi.single u₅ 1, by simp [kerImgStep]; exact hker1, rfl⟩
  have ht0_eq : tauUp R b (Pi.single u₅ (1 : K)) 0 =
      Pi.single (Fin.removeNth (0 : Fin 5) u₅) 1 + embed10 (w3Spill a u₅ 0) := by
    rw [tauUp_single_w2_eq R b a (g03 g₀ g₀) hW23 (by decide) 0,
      ite_eq_left (by decide : u₅ 0 = true)]
  rw [ht0_eq] at hmem_t0
  have hL4a : Pi.single (Fin.removeNth (4 : Fin 5) ![false, true, false, false, true]) 1 +
      embed10 (vw2Vec (g03 g₀ g₀) a ![false, true, false, false, true] 0 4) ∈
      kerImgClosure S014 R b :=
    hmono (w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23 (by decide)
      mem_S04_4 mem_S04_0 hg0 (by decide) (by decide))
  have hrem : Fin.removeNth (4 : Fin 5) ![false, true, false, false, true] =
      Fin.removeNth (0 : Fin 5) u₅ := by decide
  rw [hrem] at hL4a
  have hsub := (kerImgClosure S014 R b).sub_mem hmem_t0 hL4a
  have hseedA_eq : (Pi.single (Fin.removeNth (0 : Fin 5) u₅) (1 : K) + embed10 (w3Spill a u₅ 0)) -
      (Pi.single (Fin.removeNth (0 : Fin 5) u₅) 1 +
        embed10 (vw2Vec (g03 g₀ g₀) a ![false, true, false, false, true] 0 4)) =
      embed10 ((2 * v₀) • e10 6) := by
    have hvec : w3Spill a u₅ 0 - vw2Vec (g03 g₀ g₀) a ![false, true, false, false, true] 0 4 =
        (2 * v₀) • e10 6 := by
      unfold vw2Vec
      rw [w3Spill_10100_0, w3Spill_01001_4, w3Spill_01001_0]
      funext k; fin_cases k <;>
        dsimp [a, T10, A10Mat, A10MatInv, g03, e10] <;> field_simp [hg0] <;> ring
    rw [← hvec, embed10_sub]; funext w; simp
  rw [hseedA_eq] at hsub
  have he6 : embed10 (e10 6 : Fin 10 → K) ∈ kerImgClosure S014 R b := by
    have h2v : (2 * v₀ : K) ≠ 0 := mul_ne_zero (by norm_num) hv0
    have hs := (kerImgClosure S014 R b).smul_mem (2 * v₀)⁻¹ hsub
    have hsm : (2 * v₀)⁻¹ • embed10 ((2 * v₀) • (e10 6 : Fin 10 → K)) =
        embed10 (e10 6 : Fin 10 → K) := by
      rw [← embed10_smul, smul_smul, inv_mul_cancel₀ h2v, one_smul]
    rwa [hsm] at hs
  -- `d1 - (2 * v₀) • e10 6 = (v₀ / g₀) • T40^3(e0)` ⇒ `e10 0 ∈ kerImgClosure S014`!
  have hd1 : embed10 (seedD1 g₀ g₀ a) ∈ kerImgClosure S014 R b :=
    hmono (seedD1_mem R b a hg0 hg0 hW23)
  have hdiff := (kerImgClosure S014 R b).sub_mem hd1 hsub
  have hdiff_eq : embed10 (seedD1 g₀ g₀ a) - embed10 ((2 * v₀) • e10 6) =
      embed10 ((v₀ / g₀) • (T40 g₀ g₀)^[3] (e10 0)) := by
    rw [← embed10_sub]; congr 1
    rw [seedD1_eq hg0 hg0, T40_iter3_e0_eq hg0]
    funext k; fin_cases k <;> dsimp [a, e10] <;> field_simp [hg0] <;> ring
  rw [hdiff_eq] at hdiff
  have hT04_step (w : Fin 10 → K) (hw : embed10 w ∈ kerImgClosure S014 R b) :
      embed10 (T04 g₀ g₀ w) ∈ kerImgClosure S014 R b :=
    T10_mem_kerImgClosure_of_S R b S014 a (g03 g₀ g₀) hW23 mem_S014_0 mem_S014_4 hg0 hw
  have h3 := hT04_step _ (hT04_step _ (hT04_step _ hdiff))
  have hT04_T40 (w : Fin 10 → K) : T04 g₀ g₀ (T40 g₀ g₀ w) = w := by
    unfold T04 T40 T10
    rw [A10MatInv_A10Mat_of_faceInv (g := g03 g₀ g₀) (i := 4) hg0,
      A10Mat_A10MatInv_of_faceInv (g := g03 g₀ g₀) (i := 0) hg0]
  have hT04_smul (c : K) (w : Fin 10 → K) : T04 g₀ g₀ (c • w) = c • T04 g₀ g₀ w := by
    funext k; fin_cases k <;> dsimp [T04, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring
  have h3_eq : T04 g₀ g₀ (T04 g₀ g₀ (T04 g₀ g₀ ((v₀ / g₀) • (T40 g₀ g₀)^[3] (e10 0)))) =
      (v₀ / g₀) • e10 0 := by
    rw [hT04_smul, hT04_smul, hT04_smul]
    congr 1
    change T04 g₀ g₀ (T04 g₀ g₀ (T04 g₀ g₀ (T40 g₀ g₀ (T40 g₀ g₀ (T40 g₀ g₀ (e10 0)))))) = e10 0
    rw [hT04_T40, hT04_T40, hT04_T40]
  rw [h3_eq] at h3
  have he0 : embed10 (e10 0 : Fin 10 → K) ∈ kerImgClosure S014 R b := by
    have hvg : v₀ / g₀ ≠ 0 := div_ne_zero hv0 hg0
    have hs := (kerImgClosure S014 R b).smul_mem (v₀ / g₀)⁻¹ h3
    have hsm : (v₀ / g₀)⁻¹ • embed10 ((v₀ / g₀) • (e10 0 : Fin 10 → K)) =
        embed10 (e10 0 : Fin 10 → K) := by
      rw [← embed10_smul, smul_smul, inv_mul_cancel₀ hvg, one_smul]
    rwa [hsm] at hs
  have hembed_sum : ∀ (s : Finset (Fin 10)) (f : Fin 10 → Fin 10 → K),
      embed10 (∑ j ∈ s, f j) = ∑ j ∈ s, embed10 (f j) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [embed10_zero]
    | cons x s' hx ih => rw [Finset.sum_cons, Finset.sum_cons, embed10_add, ih]
  have hall10 : ∀ k : Fin 10, embed10 (e10 k : Fin 10 → K) ∈ kerImgClosure S014 R b := by
    intro k
    obtain ⟨c, hc⟩ := row_span_T40_orb9_e6 hg0 hg0 k
    rw [← hc, hembed_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [embed10_smul]
    refine Submodule.smul_mem _ _ ?_
    split_ifs
    · have hiter (n : ℕ) : embed10 ((T40 g₀ g₀)^[n] (e10 0)) ∈ kerImgClosure S014 R b := by
        induction n with
        | zero => exact he0
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact T10_mem_kerImgClosure_of_S R b S014 a (g03 g₀ g₀) hW23 mem_S014_4 mem_S014_0 hg0 ih
      exact hiter j.1
    · exact he6
  have h10_sub (u : Fin 10 → K) : embed10 u ∈ kerImgClosure S014 R b := by
    have he10_eq : ∀ s t : Fin 10, (e10 t s : K) = if s = t then 1 else 0 := fun s t ↦ by
      fin_cases t <;> fin_cases s <;> rfl
    have hu : u = ∑ t : Fin 10, u t • (e10 t : Fin 10 → K) := by
      funext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [he10_eq i i, ite_eq_left rfl, mul_one]
      · intro j _ hji; rw [he10_eq i j, ite_eq_right (Ne.symm hji), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hu, hembed_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [embed10_smul]
    exact Submodule.smul_mem _ _ (hall10 t)
  have hbot : Pi.single bot4V (1 : K) ∈ kerImgClosure S014 R b :=
    hmono (bot4V_mem_kerImgClosure_of_pair R b S04 a (g03 g₀ g₀) hW23 mem_S04_0 mem_S04_4 (by decide))
  have hw1 : ∀ k : Fin 4, Pi.single (singV k) (1 : K) ∈ kerImgClosure S014 R b := by
    intro k
    fin_cases k
    · have hL := hmono (w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23
        (u₅ := ![true, true, false, false, false]) (by decide) mem_S04_0 mem_S04_4 hg0
        (by decide) (by decide))
      have hrem' : Fin.removeNth (0 : Fin 5) ![true, true, false, false, false] = singV 0 := by decide
      rw [hrem'] at hL
      have h0 : Pi.single (singV 0) (1 : K) ∈ kerImgClosure S014 R b := by
        simpa only [add_sub_cancel_right] using (kerImgClosure S014 R b).sub_mem hL
          (h10_sub (vw2Vec (g03 g₀ g₀) a ![true, true, false, false, false] 4 0))
      exact h0
    · have hL := hmono (w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23
        (u₅ := ![true, false, true, false, false]) (by decide) mem_S04_0 mem_S04_4 hg0
        (by decide) (by decide))
      have hrem' : Fin.removeNth (0 : Fin 5) ![true, false, true, false, false] = singV 1 := by decide
      rw [hrem'] at hL
      have h1 : Pi.single (singV 1) (1 : K) ∈ kerImgClosure S014 R b := by
        simpa only [add_sub_cancel_right] using (kerImgClosure S014 R b).sub_mem hL
          (h10_sub (vw2Vec (g03 g₀ g₀) a ![true, false, true, false, false] 4 0))
      exact h1
    · have hL := hmono (w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23
        (u₅ := ![true, false, false, true, false]) (by decide) mem_S04_0 mem_S04_4 hg0
        (by decide) (by decide))
      have hrem' : Fin.removeNth (0 : Fin 5) ![true, false, false, true, false] = singV 2 := by decide
      rw [hrem'] at hL
      have h2 : Pi.single (singV 2) (1 : K) ∈ kerImgClosure S014 R b := by
        simpa only [add_sub_cancel_right] using (kerImgClosure S014 R b).sub_mem hL
          (h10_sub (vw2Vec (g03 g₀ g₀) a ![true, false, false, true, false] 4 0))
      exact h2
    · have hL := hmono (w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23
        (u₅ := ![false, false, false, true, true]) (by decide) mem_S04_4 mem_S04_0 hg0
        (by decide) (by decide))
      have hrem' : Fin.removeNth (4 : Fin 5) ![false, false, false, true, true] = singV 3 := by decide
      rw [hrem'] at hL
      have h3 : Pi.single (singV 3) (1 : K) ∈ kerImgClosure S014 R b := by
        simpa only [add_sub_cancel_right] using (kerImgClosure S014 R b).sub_mem hL
          (h10_sub (vw2Vec (g03 g₀ g₀) a ![false, false, false, true, true] 0 4))
      exact h3
  have hsingle (u : Vertex 4) (hutop : u ≠ top4V) : Pi.single u (1 : K) ∈ kerImgClosure S014 R b := by
    have hcases : u = bot4V ∨ (∃ k : Fin 4, u = singV k) ∨ (∃ t : Fin 10, u = w23V t) :=
      (show ∀ w : Vertex 4, w ≠ top4V →
        w = bot4V ∨ (∃ k : Fin 4, w = singV k) ∨ (∃ t : Fin 10, w = w23V t) from by decide) u hutop
    rcases hcases with rfl | ⟨k, rfl⟩ | ⟨t, rfl⟩
    · exact hbot
    · exact hw1 k
    · have he10_eq : ∀ s t : Fin 10, (e10 t s : K) = if s = t then 1 else 0 := fun s t ↦ by
        fin_cases t <;> fin_cases s <;> rfl
      have heq : embed10 (e10 t : Fin 10 → K) = Pi.single (w23V t) (1 : K) := by
        funext w
        by_cases hw : w = w23V t
        · subst hw; rw [embed10_apply_w23V, Pi.single_eq_same, he10_eq t t, ite_eq_left rfl]
        · rw [Pi.single_eq_of_ne hw]
          by_cases hex : ∃ s : Fin 10, w = w23V s
          · obtain ⟨s, rfl⟩ := hex
            rw [embed10_apply_w23V, he10_eq s t, ite_eq_right (fun h ↦ hw (by rw [h]))]
          · have hnot : Cube.weight w ≠ 2 ∧ Cube.weight w ≠ 3 :=
              (show ∀ u : Vertex 4, (¬ ∃ s : Fin 10, u = w23V s) →
                Cube.weight u ≠ 2 ∧ Cube.weight u ≠ 3 from by decide) w hex
            exact embed10_apply_of_not_w23 _ hnot
      rw [← heq]; exact hall10 t
  have hv_sum : v = ∑ u ∈ Finset.univ.erase top4V, v u • Pi.single u (1 : K) := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hwt : w = top4V
    · subst hwt; rw [hvtop]
      symm
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Pi.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase hu)), mul_zero]
    · rw [Finset.sum_eq_single w]
      · simp
      · intro u _ huw; rw [Pi.single_eq_of_ne (Ne.symm huw), mul_zero]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hwt, Finset.mem_univ w⟩) hnot
  rw [hv_sum]
  exact Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ _ (hsingle u (Finset.ne_of_mem_erase hu))

/-- **Orbit 3 at `g₀ = g₃, v 0 ≠ 0`, Case B (`a = ![v₀, -v₀, t₂, 0, -v₀, v₀]`):**
`e_{(1,0,0,0,1)} ∈ ker(tauUp · 1)` produces `(v₀/g₀) (e0 + e1) = (v₀/g₀) T40^7(e0)` ⇒ `e10 0`,
together with `u1Dot(seedS3) = -v₀ g₀ ≠ 0`, giving **FULL 15D** `kerImgClosure S014` for ARBITRARY `t₂ : K`! -/
theorem kerImgClosure_full15_014_of_v0_ne_t1_neg
    (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {g₀ v₀ t₂ : K} (hg0 : g₀ ≠ 0) (hv0 : v₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, (![v₀, -v₀, t₂, 0, -v₀, v₀] : Fin 6 → K) r *
          η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₀ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (v : Vertex 4 → K) (hvtop : v top4V = 0) :
    v ∈ kerImgClosure S014 R b := by
  set a : Fin 6 → K := ![v₀, -v₀, t₂, 0, -v₀, v₀]
  have hmono := kerImgClosure_mono_S (R := R) (b := b) S04_subset_S014
  -- `e_{(1,0,0,0,1)} ∈ ker(tauUp · 1)` because `a 3 = 0`!
  let u₅ : Vertex 5 := ![true, false, false, false, true]
  have hker1 : tauUp R b (Pi.single u₅ (1 : K)) 1 = 0 := by
    funext w
    by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w : Vertex 5) < 4
    · simp only [tauUp, hlt, ↓reduceIte, Pi.zero_apply]
      have hne : (Fin.insertNth (1 : Fin 5) true w : Vertex 5) ≠ u₅ := fun h ↦ by
        have h1 := congrFun h 1; simp [u₅] at h1
      exact Pi.single_eq_of_ne hne 1
    · by_cases htop : w = top4V
      · subst htop; exact tauUp_top R b (Pi.single u₅ 1) 1
      · obtain ⟨q, rfl⟩ := (show ∀ u : Vertex 4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u : Vertex 5) < 4 →
            u ≠ top4V → ∃ q : Fin 4, u = lagW3 q from by decide) w hlt htop
        rw [hW23, Pi.zero_apply]
        fin_cases q
        · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; ring
        · rw [sum_w2_single_eq_single 3 (by decide) (by decide), sum_w3_single_eq_zero (by decide)]
          simp [a]
        · rw [sum_w2_single_eq_single 3 (by decide) (by decide), sum_w3_single_eq_zero (by decide)]
          simp [a]
        · rw [sum_w2_single_eq_zero (by decide), sum_w3_single_eq_zero (by decide)]; ring
  have hmem_t0 : tauUp R b (Pi.single u₅ (1 : K)) 0 ∈ kerImgClosure S014 R b := by
    rw [mem_kerImgClosure_iff]
    refine ⟨1, ?_⟩
    rw [kerImgStep, Submodule.mem_sup]
    refine ⟨0, Submodule.zero_mem _, tauUp R b (Pi.single u₅ (1 : K)) 0, ?_, zero_add _⟩
    refine Submodule.mem_iSup_of_mem (0 : Fin 5) (Submodule.mem_iSup_of_mem mem_S014_0 ?_)
    refine Submodule.mem_iSup_of_mem (1 : Fin 5) (Submodule.mem_iSup_of_mem mem_S014_1 ?_)
    exact ⟨Pi.single u₅ 1, by simp [kerImgStep]; exact hker1, rfl⟩
  have ht0_eq : tauUp R b (Pi.single u₅ (1 : K)) 0 =
      Pi.single (Fin.removeNth (0 : Fin 5) u₅) 1 + embed10 (w3Spill a u₅ 0) := by
    rw [tauUp_single_w2_eq R b a (g03 g₀ g₀) hW23 (by decide) 0,
      ite_eq_left (by decide : u₅ 0 = true)]
  rw [ht0_eq] at hmem_t0
  have hL3 : Pi.single (Fin.removeNth (4 : Fin 5) ![false, false, false, true, true]) 1 +
      embed10 (vw2Vec (g03 g₀ g₀) a ![false, false, false, true, true] 0 4) ∈
      kerImgClosure S014 R b :=
    hmono (w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23 (by decide)
      mem_S04_4 mem_S04_0 hg0 (by decide) (by decide))
  have hrem : Fin.removeNth (4 : Fin 5) ![false, false, false, true, true] =
      Fin.removeNth (0 : Fin 5) u₅ := by decide
  rw [hrem] at hL3
  have hsub := (kerImgClosure S014 R b).sub_mem hmem_t0 hL3
  have hseedB_eq : (Pi.single (Fin.removeNth (0 : Fin 5) u₅) (1 : K) + embed10 (w3Spill a u₅ 0)) -
      (Pi.single (Fin.removeNth (0 : Fin 5) u₅) 1 +
        embed10 (vw2Vec (g03 g₀ g₀) a ![false, false, false, true, true] 0 4)) =
      embed10 ((v₀ / g₀) • (T40 g₀ g₀)^[7] (e10 0)) := by
    have hvec : w3Spill a u₅ 0 - vw2Vec (g03 g₀ g₀) a ![false, false, false, true, true] 0 4 =
        (v₀ / g₀) • (T40 g₀ g₀)^[7] (e10 0) := by
      rw [T40_iter7_e0_eq hg0]
      unfold vw2Vec
      rw [w3Spill_10001_0, w3Spill_00011_4, w3Spill_00011_0]
      funext k; fin_cases k <;>
        dsimp [a, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring
    rw [← hvec, embed10_sub]; funext w; simp
  rw [hseedB_eq] at hsub
  have hT04_step (w : Fin 10 → K) (hw : embed10 w ∈ kerImgClosure S014 R b) :
      embed10 (T04 g₀ g₀ w) ∈ kerImgClosure S014 R b :=
    T10_mem_kerImgClosure_of_S R b S014 a (g03 g₀ g₀) hW23 mem_S014_0 mem_S014_4 hg0 hw
  have hT04_T40 (w : Fin 10 → K) : T04 g₀ g₀ (T40 g₀ g₀ w) = w := by
    unfold T04 T40 T10
    rw [A10MatInv_A10Mat_of_faceInv (g := g03 g₀ g₀) (i := 4) hg0,
      A10Mat_A10MatInv_of_faceInv (g := g03 g₀ g₀) (i := 0) hg0]
  have hT04_smul (c : K) (w : Fin 10 → K) : T04 g₀ g₀ (c • w) = c • T04 g₀ g₀ w := by
    funext k; fin_cases k <;> dsimp [T04, T10, A10Mat, A10MatInv, g03] <;> field_simp [hg0] <;> ring
  have h7 := hT04_step _ (hT04_step _ (hT04_step _ (hT04_step _
    (hT04_step _ (hT04_step _ (hT04_step _ hsub))))))
  have h7_eq : T04 g₀ g₀ (T04 g₀ g₀ (T04 g₀ g₀ (T04 g₀ g₀
      (T04 g₀ g₀ (T04 g₀ g₀ (T04 g₀ g₀ ((v₀ / g₀) • (T40 g₀ g₀)^[7] (e10 0)))))))) =
      (v₀ / g₀) • e10 0 := by
    rw [hT04_smul, hT04_smul, hT04_smul, hT04_smul, hT04_smul, hT04_smul, hT04_smul]
    congr 1
    change T04 g₀ g₀ (T04 g₀ g₀ (T04 g₀ g₀ (T04 g₀ g₀ (T04 g₀ g₀ (T04 g₀ g₀ (T04 g₀ g₀
      (T40 g₀ g₀ (T40 g₀ g₀ (T40 g₀ g₀ (T40 g₀ g₀ (T40 g₀ g₀ (T40 g₀ g₀ (T40 g₀ g₀ (e10 0)))))))))))))) = e10 0
    rw [hT04_T40, hT04_T40, hT04_T40, hT04_T40, hT04_T40, hT04_T40, hT04_T40]
  rw [h7_eq] at h7
  have he0 : embed10 (e10 0 : Fin 10 → K) ∈ kerImgClosure S014 R b := by
    have hvg : v₀ / g₀ ≠ 0 := div_ne_zero hv0 hg0
    have hs := (kerImgClosure S014 R b).smul_mem (v₀ / g₀)⁻¹ h7
    have hsm : (v₀ / g₀)⁻¹ • embed10 ((v₀ / g₀) • (e10 0 : Fin 10 → K)) =
        embed10 (e10 0 : Fin 10 → K) := by
      rw [← embed10_smul, smul_smul, inv_mul_cancel₀ hvg, one_smul]
    rwa [hsm] at hs
  have hs3 : embed10 (seedS3 g₀ g₀ a) ∈ kerImgClosure S014 R b :=
    hmono (seedS3_mem R b a hg0 hW23)
  have hu1_s3 : u1Dot g₀ g₀ (seedS3 g₀ g₀ a) ≠ 0 := by
    rw [seedS3_eq hg0]
    have hval : u1Dot g₀ g₀ ![-a 2 / g₀, 0, 0, 0, 0, 0, -a 0 * g₀ / g₀, 0, 0, 0] = -v₀ * g₀ := by
      dsimp [u1Dot, a]; field_simp [hg0]; ring
    rw [hval]
    exact mul_ne_zero (neg_ne_zero.mpr hv0) hg0
  have hdet := det_T40_orb9_of_u1Dot_ne_zero hg0 hg0 (seedS3 g₀ g₀ a) hu1_s3
  have hall10 : ∀ k : Fin 10, embed10 (e10 k : Fin 10 → K) ∈ kerImgClosure S014 R b :=
    e10_mem_of_det_ne_zero hdet fun j ↦ by
      change embed10 (if j.1 < 9 then (T40 g₀ g₀)^[j.1] (e10 0) else seedS3 g₀ g₀ a) ∈
        kerImgClosure S014 R b
      split_ifs
      · have hiter (n : ℕ) : embed10 ((T40 g₀ g₀)^[n] (e10 0)) ∈ kerImgClosure S014 R b := by
          induction n with
          | zero => exact he0
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            exact T10_mem_kerImgClosure_of_S R b S014 a (g03 g₀ g₀) hW23 mem_S014_4 mem_S014_0 hg0 ih
        exact hiter j.1
      · exact hs3
  have hembed_sum : ∀ (s : Finset (Fin 10)) (f : Fin 10 → Fin 10 → K),
      embed10 (∑ j ∈ s, f j) = ∑ j ∈ s, embed10 (f j) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [embed10_zero]
    | cons x s' hx ih => rw [Finset.sum_cons, Finset.sum_cons, embed10_add, ih]
  have h10_sub (u : Fin 10 → K) : embed10 u ∈ kerImgClosure S014 R b := by
    have he10_eq : ∀ s t : Fin 10, (e10 t s : K) = if s = t then 1 else 0 := fun s t ↦ by
      fin_cases t <;> fin_cases s <;> rfl
    have hu : u = ∑ t : Fin 10, u t • (e10 t : Fin 10 → K) := by
      funext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [he10_eq i i, ite_eq_left rfl, mul_one]
      · intro j _ hji; rw [he10_eq i j, ite_eq_right (Ne.symm hji), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hu, hembed_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [embed10_smul]
    exact Submodule.smul_mem _ _ (hall10 t)
  have hbot : Pi.single bot4V (1 : K) ∈ kerImgClosure S014 R b :=
    hmono (bot4V_mem_kerImgClosure_of_pair R b S04 a (g03 g₀ g₀) hW23 mem_S04_0 mem_S04_4 (by decide))
  have hw1 : ∀ k : Fin 4, Pi.single (singV k) (1 : K) ∈ kerImgClosure S014 R b := by
    intro k
    fin_cases k
    · have hL := hmono (w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23
        (u₅ := ![true, true, false, false, false]) (by decide) mem_S04_0 mem_S04_4 hg0
        (by decide) (by decide))
      have hrem' : Fin.removeNth (0 : Fin 5) ![true, true, false, false, false] = singV 0 := by decide
      rw [hrem'] at hL
      have h0 : Pi.single (singV 0) (1 : K) ∈ kerImgClosure S014 R b := by
        simpa only [add_sub_cancel_right] using (kerImgClosure S014 R b).sub_mem hL
          (h10_sub (vw2Vec (g03 g₀ g₀) a ![true, true, false, false, false] 4 0))
      exact h0
    · have hL := hmono (w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23
        (u₅ := ![true, false, true, false, false]) (by decide) mem_S04_0 mem_S04_4 hg0
        (by decide) (by decide))
      have hrem' : Fin.removeNth (0 : Fin 5) ![true, false, true, false, false] = singV 1 := by decide
      rw [hrem'] at hL
      have h1 : Pi.single (singV 1) (1 : K) ∈ kerImgClosure S014 R b := by
        simpa only [add_sub_cancel_right] using (kerImgClosure S014 R b).sub_mem hL
          (h10_sub (vw2Vec (g03 g₀ g₀) a ![true, false, true, false, false] 4 0))
      exact h1
    · have hL := hmono (w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23
        (u₅ := ![true, false, false, true, false]) (by decide) mem_S04_0 mem_S04_4 hg0
        (by decide) (by decide))
      have hrem' : Fin.removeNth (0 : Fin 5) ![true, false, false, true, false] = singV 2 := by decide
      rw [hrem'] at hL
      have h2 : Pi.single (singV 2) (1 : K) ∈ kerImgClosure S014 R b := by
        simpa only [add_sub_cancel_right] using (kerImgClosure S014 R b).sub_mem hL
          (h10_sub (vw2Vec (g03 g₀ g₀) a ![true, false, false, true, false] 4 0))
      exact h2
    · have hL := hmono (w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23
        (u₅ := ![false, false, false, true, true]) (by decide) mem_S04_4 mem_S04_0 hg0
        (by decide) (by decide))
      have hrem' : Fin.removeNth (4 : Fin 5) ![false, false, false, true, true] = singV 3 := by decide
      rw [hrem'] at hL
      have h3 : Pi.single (singV 3) (1 : K) ∈ kerImgClosure S014 R b := by
        simpa only [add_sub_cancel_right] using (kerImgClosure S014 R b).sub_mem hL
          (h10_sub (vw2Vec (g03 g₀ g₀) a ![false, false, false, true, true] 0 4))
      exact h3
  have hsingle (u : Vertex 4) (hutop : u ≠ top4V) : Pi.single u (1 : K) ∈ kerImgClosure S014 R b := by
    have hcases : u = bot4V ∨ (∃ k : Fin 4, u = singV k) ∨ (∃ t : Fin 10, u = w23V t) :=
      (show ∀ w : Vertex 4, w ≠ top4V →
        w = bot4V ∨ (∃ k : Fin 4, w = singV k) ∨ (∃ t : Fin 10, w = w23V t) from by decide) u hutop
    rcases hcases with rfl | ⟨k, rfl⟩ | ⟨t, rfl⟩
    · exact hbot
    · exact hw1 k
    · have he10_eq : ∀ s t : Fin 10, (e10 t s : K) = if s = t then 1 else 0 := fun s t ↦ by
        fin_cases t <;> fin_cases s <;> rfl
      have heq : embed10 (e10 t : Fin 10 → K) = Pi.single (w23V t) (1 : K) := by
        funext w
        by_cases hw : w = w23V t
        · subst hw; rw [embed10_apply_w23V, Pi.single_eq_same, he10_eq t t, ite_eq_left rfl]
        · rw [Pi.single_eq_of_ne hw]
          by_cases hex : ∃ s : Fin 10, w = w23V s
          · obtain ⟨s, rfl⟩ := hex
            rw [embed10_apply_w23V, he10_eq s t, ite_eq_right (fun h ↦ hw (by rw [h]))]
          · have hnot : Cube.weight w ≠ 2 ∧ Cube.weight w ≠ 3 :=
              (show ∀ u : Vertex 4, (¬ ∃ s : Fin 10, u = w23V s) →
                Cube.weight u ≠ 2 ∧ Cube.weight u ≠ 3 from by decide) w hex
            exact embed10_apply_of_not_w23 _ hnot
      rw [← heq]; exact hall10 t
  have hv_sum : v = ∑ u ∈ Finset.univ.erase top4V, v u • Pi.single u (1 : K) := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hwt : w = top4V
    · subst hwt; rw [hvtop]
      symm
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Pi.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase hu)), mul_zero]
    · rw [Finset.sum_eq_single w]
      · simp
      · intro u _ huw; rw [Pi.single_eq_of_ne (Ne.symm huw), mul_zero]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hwt, Finset.mem_univ w⟩) hnot
  rw [hv_sum]
  exact Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ _ (hsingle u (Finset.ne_of_mem_erase hu))

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
