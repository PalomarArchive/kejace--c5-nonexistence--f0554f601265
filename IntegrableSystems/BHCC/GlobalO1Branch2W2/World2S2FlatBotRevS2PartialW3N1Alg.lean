module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1b
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSameLift

/-!
# World II, Subcase S2, `DoublePoleVanish` Partial-`W₃` (`n₀ = 1`) Pure Algebraic Core (`World2S2FlatBotRevS2PartialW3N1Alg`)

Proves the pure-algebraic core for the `|supp(G_R[W₃])| = 3`, `n₀ = 1` branch (`g 1 = 0`,
`g 0 ≠ 0`, `g 2 ≠ 0`, `g 3 ≠ 0`, `g 0 + g 2 + g 3 ≠ 0`):

1. **Subset `S1 = {0, 3, 4}` Invertibility & `H9` Irreducibility (`H9_sub_kerImgClosure_n1`, `uCov15N1_codim1`):**
   - `A10Mat g i` and `A10MatInv g i` (reused verbatim from `Sub1a`) are mutual inverses on `S1 = {0, 3, 4}`.
   - For EVERY nonzero `a : Fin 6 → K`, `kerImgClosure S1 R b` contains `H9 = uCov10(g0, 0, g2, g3)⊥`,
     `Pi.single bot4V 1`, and all four `singV p` lifts (`uL0..uL3` using only faces in `S1`), yielding
     codimension `≤ 1` with explicit covector `uCov15N1 g a` whose `W₂ ∪ W₃` restriction is `uCov10 g`
     (independent of `a`!).
2. **Two-Nonproportional-Covector Codim-1 Kill (`topAt_eq_zero_of_two_nonprop_codim1`):**
   - If two initial data `b₁, b₂` share the same limit `U` on `S` and yield codim-1 `kerImgClosure S`
     with non-proportional covectors `v₁, v₂` (`v₁ top4V = v₂ top4V = 0`), then `∃ c, topAt c R = 0`
     with ZERO nonvanishing hypotheses on `vars(L)` or `vars(H_k)`!
3. **`w2 = 0` Multiaffine `Γ`-Semi-Invariant Classification (`multiaffine_gamma_semiInv_classify_n1`):**
   - Every nonzero homogeneous multiaffine `P : MvPolynomial (Fin 10) K` of arbitrary degree `d`
     satisfying `∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * aeval (A10Poly g 0) P` with
     `c 0 ≠ 0, c 3 ≠ 0, c 4 ≠ 0` is either `d = 0 ∧ P = C α` or `d = 1 ∧ P = C α * P1Poly g`
     (ZERO degree `≥ 2` semi-invariants, even at `g 0 = g 2 = g 3`!).
4. **`Dr` Kill for `P_1` when `g 1 = 0` (`false_of_dr_P1_n1`):**
   - Works for ANY nonzero `Dr` vanishing when `W₁` is constant and `W₂ = 0` (excluding `Dr` supported
     only on `{singV 1} ∪ W₃`).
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
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

private theorem wt_ins_true_n1 (i : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by
  revert i v; decide

private theorem wt_ins_false_w2V_n1 (m : Fin 5) (r : Fin 6) :
    Cube.weight (Fin.insertNth m false (w2V r) : Vertex 5) = 2 := by
  revert m r; decide

private theorem wt_ins_false_lagW3_n1 (m : Fin 5) (p : Fin 4) :
    Cube.weight (Fin.insertNth m false (lagW3 p) : Vertex 5) = 3 := by
  revert m p; decide

private theorem wt_ins_true_bot4V_n1 (m : Fin 5) :
    Cube.weight (Fin.insertNth m true bot4V : Vertex 5) = 1 := by
  revert m; decide

private theorem wt_ins_true_singV_n1 (m : Fin 5) (p : Fin 4) :
    Cube.weight (Fin.insertNth m true (singV p) : Vertex 5) = 2 := by
  revert m p; decide

private theorem wt_ins_true_w2V_n1 (m : Fin 5) (r : Fin 6) :
    Cube.weight (Fin.insertNth m true (w2V r) : Vertex 5) = 3 := by
  revert m r; decide

private theorem wt_removeNth_of_true_n1 (m : Fin 5) (u₅ : Vertex 5) (hm : u₅ m = true) :
    Cube.weight (Fin.removeNth m u₅) + 1 = Cube.weight u₅ := by
  have h := congrArg Cube.weight (Fin.insertNth_self_removeNth m u₅)
  rw [hm, wt_ins_true_n1] at h
  exact h

private theorem v4_cases_n1 (v : Vertex 4) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) ∨ v = top4V := by
  revert v; decide

private theorem w3Spill_lt6_n1 (a : Fin 6 → K) (u₅ : Vertex 5) (m : Fin 5) (r : Fin 6) :
    w3Spill a u₅ m ⟨r.1, by omega⟩ = 0 := by
  fin_cases r <;> rfl

private theorem w3Spill_ge6_n1 (a : Fin 6 → K) (u₅ : Vertex 5) (m : Fin 5) (q : Fin 4) :
    w3Spill a u₅ m ⟨q.1 + 6, by omega⟩ = w3SpillQ a u₅ m q := by
  fin_cases q <;> rfl

/-! ### 1. Face Subset `S1 = {0, 3, 4}` & `A10Mat` / `A10MatInv` / `T10` Identities -/

/-- The three invertible faces for `n₀ = 1` (`g 1 = 0`, `g 0, g 2, g 3 ≠ 0`). -/
def S1N1 : Finset (Fin 5) := {0, 3, 4}

theorem mem_S1N1_iff (i : Fin 5) : i ∈ S1N1 ↔ i = 0 ∨ i = 3 ∨ i = 4 := by
  simp [S1N1]

theorem A10Mat_A10MatInv_n1 {g : Fin 4 → K} (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {i : Fin 5} (hi : i ∈ S1N1) (w : Fin 10 → K) :
    A10Mat g i (A10MatInv g i w) = w := by
  rw [mem_S1N1_iff] at hi
  funext k
  rcases hi with rfl | rfl | rfl <;>
    fin_cases k <;> simp [A10Mat, A10MatInv, hg1] <;> field_simp [h0, h2, h3] <;> ring

theorem A10MatInv_A10Mat_n1 {g : Fin 4 → K} (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {i : Fin 5} (hi : i ∈ S1N1) (x : Fin 10 → K) :
    A10MatInv g i (A10Mat g i x) = x := by
  rw [mem_S1N1_iff] at hi
  funext k
  rcases hi with rfl | rfl | rfl <;>
    fin_cases k <;> simp [A10Mat, A10MatInv, hg1] <;> field_simp [h0, h2, h3] <;> ring

theorem uCov10_dot_T10_n1 {g : Fin 4 → K} (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {i j : Fin 5} (hj : j ∈ S1N1) (w : Fin 10 → K) :
    ∑ k : Fin 10, uCov10 g k * T10 g i j w k = ∑ k : Fin 10, uCov10 g k * w k := by
  unfold T10
  rw [uCov10_dot_A10Mat, ← uCov10_dot_A10Mat g j (A10MatInv g j w),
    A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hj w]

private theorem tauUp_direct_le2_n1 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    tauUp R b η i v = η (Fin.insertNth i true v) := by
  unfold tauUp
  have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 :=
    wt_ins_true_n1 i v
  rw [ite_eq_left (by omega)]

/-- Surjectivity of `tauUp R b · i` on `V₄ \ {top4V}` for every `i ∈ S1N1 = {0, 3, 4}`. -/
theorem surj_n1 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {i : Fin 5} (hi : i ∈ S1N1) (w : Vertex 4 → K) :
    ∃ η : Vertex 5 → K, ∀ v : Vertex 4, v ≠ top4V → tauUp R b η i v = w v := by
  let ηle2 : Vertex 5 → K := fun u₅ ↦
    if Cube.weight u₅ ≤ 2 then
      if u₅ i = true then w (Fin.removeNth i u₅) else 0
    else 0
  let w_rem : Fin 10 → K := fun k ↦
    if k.1 < 6 then w (w23V k)
    else w (w23V k) -
      ∑ r : Fin 6, a r * ηle2 (Fin.insertNth (i.succAbove ⟨k.1 - 6, by omega⟩) false (w2V r))
  let x : Fin 10 → K := A10MatInv g i w_rem
  let η : Vertex 5 → K := ηle2 + embedEdge x
  refine ⟨η, fun v hv ↦ ?_⟩
  have hv_cases : v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ r : Fin 6, v = w2V r) ∨
      (∃ q : Fin 4, v = lagW3 q) := by
    revert v hv; decide
  rcases hv_cases with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨q, rfl⟩
  · rw [tauUp_direct_le2_n1 R b η i (by decide)]
    have hwt := wt_ins_true_bot4V_n1 i
    have hne3 : Cube.weight (Fin.insertNth i true bot4V : Vertex 5) ≠ 3 := by omega
    simp only [η, Pi.add_apply, embedEdge_apply_of_wt_ne3 x hne3, add_zero, ηle2,
      show Cube.weight (Fin.insertNth i true bot4V : Vertex 5) ≤ 2 by omega, ↓reduceIte,
      Fin.insertNth_apply_same (α := fun _ ↦ Bool), Fin.removeNth_insertNth]
  · rw [tauUp_direct_le2_n1 R b η i (by revert p; decide)]
    have hwt := wt_ins_true_singV_n1 i p
    have hne3 : Cube.weight (Fin.insertNth i true (singV p) : Vertex 5) ≠ 3 := by omega
    simp only [η, Pi.add_apply, embedEdge_apply_of_wt_ne3 x hne3, add_zero, ηle2,
      show Cube.weight (Fin.insertNth i true (singV p) : Vertex 5) ≤ 2 by omega, ↓reduceIte,
      Fin.insertNth_apply_same (α := fun _ ↦ Bool), Fin.removeNth_insertNth]
  · have hwt2_w2V (r' : Fin 6) : Cube.weight (w2V r') ≤ 2 := by revert r'; decide
    rw [tauUp_direct_le2_n1 R b η i (hwt2_w2V r)]
    have hwt := wt_ins_true_w2V_n1 i r
    have hle2_0 : ηle2 (Fin.insertNth i true (w2V r)) = 0 := by
      dsimp only [ηle2]; rw [ite_eq_right (by omega)]
    have hw23 : w23V ⟨r.1, by omega⟩ = w2V r := by fin_cases r <;> rfl
    have hA := congrFun (tauUp_embedEdge_eq R b a g hW23 x i) (w2V r)
    rw [← hw23, embed10_apply_w23V, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hi w_rem] at hA
    have htau_edge : tauUp R b (embedEdge x) i (w2V r) =
        embedEdge x (Fin.insertNth i true (w2V r)) :=
      tauUp_direct_le2_n1 R b (embedEdge x) i (hwt2_w2V r)
    dsimp only [η]
    rw [Pi.add_apply, hle2_0, zero_add, ← htau_edge, ← hw23, hA]
    dsimp only [w_rem]; rw [ite_eq_left r.2, hw23]
  · rw [hW23]
    have h1 (r : Fin 6) : η (Fin.insertNth (i.succAbove q) false (w2V r)) =
        ηle2 (Fin.insertNth (i.succAbove q) false (w2V r)) := by
      have hne3 : Cube.weight (Fin.insertNth (i.succAbove q) false (w2V r) : Vertex 5) ≠ 3 := by
        rw [wt_ins_false_w2V_n1]; decide
      simp only [η, Pi.add_apply, embedEdge_apply_of_wt_ne3 x hne3, add_zero]
    have h2' (p : Fin 4) : η (Fin.insertNth (i.succAbove q) false (lagW3 p)) =
        embedEdge x (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
      have hwt := wt_ins_false_lagW3_n1 (i.succAbove q) p
      have h0' : ηle2 (Fin.insertNth (i.succAbove q) false (lagW3 p)) = 0 := by
        dsimp only [ηle2]; rw [ite_eq_right (by omega)]
      simp only [η, Pi.add_apply, h0', zero_add]
    simp_rw [h1, h2']
    have hw23q : w23V ⟨q.1 + 6, by omega⟩ = lagW3 q := by fin_cases q <;> rfl
    have hA := congrFun (tauUp_embedEdge_eq R b a g hW23 x i) (lagW3 q)
    rw [← hw23q, embed10_apply_w23V, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hi w_rem, hw23q] at hA
    rw [hW23] at hA
    have h0e (r : Fin 6) : embedEdge x (Fin.insertNth (i.succAbove q) false (w2V r)) = 0 := by
      have hne3 : Cube.weight (Fin.insertNth (i.succAbove q) false (w2V r) : Vertex 5) ≠ 3 := by
        rw [wt_ins_false_w2V_n1]; decide
      exact embedEdge_apply_of_wt_ne3 x hne3
    simp only [h0e, mul_zero, Finset.sum_const_zero, zero_add] at hA
    rw [hA]
    dsimp only [w_rem]
    rw [ite_eq_right (by omega)]
    have hq_idx : (⟨q.1 + 6 - 6, by omega⟩ : Fin 4) = q := Fin.ext (by dsimp; omega)
    rw [hq_idx, hw23q]; ring

/-- `e_{bot4V} ∈ kerImgClosure S1N1 R b` using faces `0, 3 ∈ S1N1`. -/
theorem bot4V_mem_kerImgClosure_n1 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 R b := by
  let u₅ : Vertex 5 := Fin.insertNth (0 : Fin 5) true bot4V
  let η : Vertex 5 → K := Pi.single u₅ 1
  have hwt_u5 : Cube.weight u₅ = 1 := by decide
  have h0_j : tauUpLin R b 3 η = 0 := by
    funext v; change tauUp R b η 3 v = 0
    have hv_cases : Cube.weight v ≤ 2 ∨ (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
      revert v; decide
    rcases hv_cases with hle | ⟨q, rfl⟩ | rfl
    · rw [tauUp_direct_le2_n1 R b _ 3 hle]
      have hne : Fin.insertNth (3 : Fin 5) true v ≠ u₅ := by revert v; decide
      exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
    · rw [hW23]
      have h1 (r : Fin 6) : η (Fin.insertNth ((3 : Fin 5).succAbove q) false (w2V r)) = 0 := by
        have hne : Fin.insertNth ((3 : Fin 5).succAbove q) false (w2V r) ≠ u₅ := fun h ↦ by
          have := congrArg Cube.weight h
          have hw2 := wt_ins_false_w2V_n1 ((3 : Fin 5).succAbove q) r
          omega
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
      have h2 (p : Fin 4) : η (Fin.insertNth ((3 : Fin 5).succAbove q) false (lagW3 p)) = 0 := by
        have hne : Fin.insertNth ((3 : Fin 5).succAbove q) false (lagW3 p) ≠ u₅ := fun h ↦ by
          have := congrArg Cube.weight h
          have hw3 := wt_ins_false_lagW3_n1 ((3 : Fin 5).succAbove q) p
          omega
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
      simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
    · exact tauUp_top R b η 3
  have h0_i : tauUpLin R b 0 η = Pi.single bot4V 1 := by
    funext v; change tauUp R b η 0 v = _
    by_cases hvb : v = bot4V
    · subst hvb; rw [tauUp_direct_le2_n1 R b _ 0 (by decide)]; simp [η, u₅]
    · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hvb]
      have hv_cases : Cube.weight v ≤ 2 ∨ (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
        revert v; decide
      rcases hv_cases with hle | ⟨q, rfl⟩ | rfl
      · rw [tauUp_direct_le2_n1 R b _ 0 hle]
        have hne : Fin.insertNth (0 : Fin 5) true v ≠ u₅ := fun h ↦
          hvb (by have := congrArg (Fin.removeNth (0 : Fin 5)) h; simpa [u₅] using this)
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
      · rw [hW23]
        have h1 (r : Fin 6) : η (Fin.insertNth ((0 : Fin 5).succAbove q) false (w2V r)) = 0 := by
          have hne : Fin.insertNth ((0 : Fin 5).succAbove q) false (w2V r) ≠ u₅ := fun h ↦ by
            have := congrArg Cube.weight h
            have hw2 := wt_ins_false_w2V_n1 ((0 : Fin 5).succAbove q) r
            omega
          exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
        have h2 (p : Fin 4) : η (Fin.insertNth ((0 : Fin 5).succAbove q) false (lagW3 p)) = 0 := by
          have hne : Fin.insertNth ((0 : Fin 5).succAbove q) false (lagW3 p) ≠ u₅ := fun h ↦ by
            have := congrArg Cube.weight h
            have hw3 := wt_ins_false_lagW3_n1 ((0 : Fin 5).succAbove q) p
            omega
          exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
        simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
      · exact tauUp_top R b η 0
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, Pi.single bot4V 1, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem (0 : Fin 5) (Submodule.mem_iSup_of_mem (by decide : (0 : Fin 5) ∈ S1N1) ?_)
  refine Submodule.mem_iSup_of_mem (3 : Fin 5) (Submodule.mem_iSup_of_mem (by decide : (3 : Fin 5) ∈ S1N1) ?_)
  exact ⟨η, by simp [kerImgStep, h0_j], h0_i⟩

/-- `T10`-invariance of `kerImgClosure S1N1 R b ∩ (W₂ ∪ W₃)` for `i, j ∈ S1N1`. -/
theorem T10_mem_kerImgClosure_n1 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {v : Fin 10 → K} (hv : embed10 v ∈ kerImgClosure S1N1 R b)
    {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) :
    embed10 (T10 g i j v) ∈ kerImgClosure S1N1 R b := by
  rw [mem_kerImgClosure_iff] at hv ⊢
  obtain ⟨n, hn⟩ := hv
  refine ⟨n + 1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, embed10 (T10 g i j v), ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
  refine ⟨embedEdge (A10MatInv g j v), ?_, ?_⟩
  · change tauUp R b (embedEdge (A10MatInv g j v)) j ∈ kerImgStep S1N1 R b n
    rw [tauUp_embedEdge_eq R b a g hW23, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hj v]
    exact hn
  · change tauUp R b (embedEdge (A10MatInv g j v)) i = embed10 (T10 g i j v)
    rw [tauUp_embedEdge_eq R b a g hW23]; rfl

/-- Weight-2 `W₁`-lift in `kerImgClosure S1N1 R b` for `i, j ∈ S1N1`. -/
theorem w1Lift_mem_kerImgClosure_n1 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} {j i : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1)
    (hwt : Cube.weight u₅ = 2) (huj : u₅ j = false) (hui : u₅ i = true) :
    (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure S1N1 R b := by
  let x : Fin 10 → K := A10MatInv g j (w3Spill a u₅ j)
  let η : Vertex 5 → K := (Pi.single u₅ (1 : K) : Vertex 5 → K) - embedEdge x
  have htau_u5 (m : Fin 5) : tauUpLin R b m (Pi.single u₅ 1) =
      (if u₅ m = true then Pi.single (Fin.removeNth m u₅) 1 else 0) +
        embed10 (w3Spill a u₅ m) := by
    funext v; change tauUp R b (Pi.single u₅ 1) m v = _
    have hv_cases : v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ r : Fin 6, v = w2V r) ∨
        (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
      revert v; decide
    rcases hv_cases with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨q, rfl⟩ | rfl
    · rw [tauUp_direct_le2_n1 R b _ m (by decide)]
      have hne_u5 : Fin.insertNth m true bot4V ≠ u₅ := fun h ↦ by
        have := congrArg Cube.weight h
        have hw1 := wt_ins_true_bot4V_n1 m
        omega
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne_u5, Pi.add_apply,
        embed10_apply_of_not_w23 _ (u := bot4V) (by decide), add_zero]
      split_ifs with hm
      · have hne' : bot4V ≠ Fin.removeNth m u₅ := fun h ↦ by
          have h1 := wt_removeNth_of_true_n1 m u₅ hm
          have hb0 : Cube.weight bot4V = 0 := by decide
          rw [← h, hb0] at h1; omega
        exact (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne' 1).symm
      · rfl
    · rw [tauUp_direct_le2_n1 R b _ m (by revert p; decide)]
      rw [Pi.add_apply, embed10_apply_of_not_w23 _ (by revert p; decide : Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3),
        add_zero]
      by_cases hm : u₅ m = true
      · rw [ite_eq_left hm]
        by_cases hpeq : singV p = Fin.removeNth m u₅
        · rw [hpeq, Pi.single_eq_same]
          have heq : Fin.insertNth m true (Fin.removeNth m u₅) = u₅ := by
            rw [← hm]; exact Fin.insertNth_self_removeNth m u₅
          rw [heq, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hpeq]
          have hne : Fin.insertNth m true (singV p) ≠ u₅ := fun h ↦
            hpeq (by have := congrArg (Fin.removeNth m) h; simpa using this)
          exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
      · rw [ite_eq_right hm]
        have hne : Fin.insertNth m true (singV p) ≠ u₅ := fun h ↦
          hm (by have := congrFun h m; simpa using this.symm)
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
    · rw [tauUp_direct_le2_n1 R b _ m (by revert r; decide)]
      have hne : Fin.insertNth m true (w2V r) ≠ u₅ := fun h ↦ by
        have := congrArg Cube.weight h
        have hw3 := wt_ins_true_w2V_n1 m r
        omega
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne, Pi.add_apply]
      have hw23 : w2V r = w23V ⟨r.1, by omega⟩ := by fin_cases r <;> rfl
      rw [hw23, embed10_apply_w23V, w3Spill_lt6_n1, add_zero]
      split_ifs with hm
      · have hne' : w23V ⟨r.1, by omega⟩ ≠ Fin.removeNth m u₅ := fun h ↦ by
          have h1 := wt_removeNth_of_true_n1 m u₅ hm
          have hw2 : Cube.weight (w23V ⟨r.1, by omega⟩) = 2 := by rw [← hw23]; exact wt_w2V r
          rw [← h, hw2] at h1; omega
        exact (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne' 1).symm
      · rfl
    · rw [hW23]
      have h3_0 (p : Fin 4) : (Pi.single u₅ (1 : K) : Vertex 5 → K)
          (Fin.insertNth (m.succAbove q) false (lagW3 p)) = 0 := by
        have hne : Fin.insertNth (m.succAbove q) false (lagW3 p) ≠ u₅ := fun h ↦ by
          have := congrArg Cube.weight h
          have hw3 := wt_ins_false_lagW3_n1 (m.succAbove q) p
          omega
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
      simp only [h3_0, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Pi.add_apply]
      have hw23 : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := by fin_cases q <;> rfl
      have hzero_left : (if u₅ m = true then (Pi.single (Fin.removeNth m u₅) (1 : K) : Vertex 4 → K)
          else 0) (lagW3 q) = 0 := by
        split_ifs with hm
        · have hne' : lagW3 q ≠ Fin.removeNth m u₅ := fun h ↦ by
            have h1 := wt_removeNth_of_true_n1 m u₅ hm
            have hw3 : Cube.weight (lagW3 q) = 3 := wt_lagW3_eq3_s1a q
            rw [← h, hw3] at h1; omega
          exact Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne' 1
        · rfl
      rw [hzero_left, zero_add, hw23, embed10_apply_w23V, w3Spill_ge6_n1]
      unfold w3SpillQ
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases heq : Fin.insertNth (m.succAbove q) false (w2V r) = u₅
      · rw [heq, Pi.single_eq_same, mul_one]; simp only [decide_eq_true_eq, ite_true]
      · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) heq, mul_zero]; simp only [decide_eq_true_eq, ite_eq_right heq]
    · rw [tauUp_top, Pi.add_apply, embed10_apply_of_not_w23 _ (u := top4V) (by decide), add_zero]
      split_ifs with hm
      · have hne' : top4V ≠ Fin.removeNth m u₅ := fun h ↦ by
          have h1 := wt_removeNth_of_true_n1 m u₅ hm
          have ht4 : Cube.weight top4V = 4 := by decide
          rw [← h, ht4] at h1; omega
        exact (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne' 1).symm
      · rfl
  have hη_j : tauUpLin R b j η = 0 := by
    rw [show η = Pi.single u₅ 1 - embedEdge x from rfl, map_sub, htau_u5 j]
    change _ - tauUp R b (embedEdge x) j = 0
    rw [tauUp_embedEdge_eq R b a g hW23 x j,
      A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hj (w3Spill a u₅ j)]
    simp [huj]
  have hη_i : tauUpLin R b i η = (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a u₅ j i) := by
    rw [show η = Pi.single u₅ 1 - embedEdge x from rfl, map_sub, htau_u5 i]
    change _ - tauUp R b (embedEdge x) i = _
    rw [tauUp_embedEdge_eq R b a g hW23 x i, ite_eq_left hui, add_sub_assoc,
      ← embed10_sub]
    rfl
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, _, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
  exact ⟨η, by simp [kerImgStep, hη_j], hη_i⟩

/-- Pure-`W₂₃` seed `embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure S1N1 R b` when `u₅ i = u₅ j = false`. -/
theorem vw2Vec_mem_kerImgClosure_n1 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} {j i : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1)
    (hwt : Cube.weight u₅ = 2) (huj : u₅ j = false) (hui : u₅ i = false) :
    embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure S1N1 R b := by
  let x : Fin 10 → K := A10MatInv g j (w3Spill a u₅ j)
  let η : Vertex 5 → K := (Pi.single u₅ (1 : K) : Vertex 5 → K) - embedEdge x
  have htau_u5_false (m : Fin 5) (hm : u₅ m = false) :
      tauUpLin R b m (Pi.single u₅ 1) = embed10 (w3Spill a u₅ m) := by
    funext v; change tauUp R b (Pi.single u₅ 1) m v = _
    have hv_cases : v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ r : Fin 6, v = w2V r) ∨
        (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by revert v; decide
    rcases hv_cases with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨q, rfl⟩ | rfl
    · rw [tauUp_direct_le2_n1 R b _ m (by decide),
        embed10_apply_of_not_w23 _ (u := bot4V) (by decide)]
      have hne : Fin.insertNth m true bot4V ≠ u₅ := fun h ↦ by
        have := congrFun h m; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hm] at this
        exact Bool.noConfusion this
      exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
    · rw [tauUp_direct_le2_n1 R b _ m (by revert p; decide),
        embed10_apply_of_not_w23 _ (by revert p; decide : Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3)]
      have hne : Fin.insertNth m true (singV p) ≠ u₅ := fun h ↦ by
        have := congrFun h m; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hm] at this
        exact Bool.noConfusion this
      exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
    · rw [tauUp_direct_le2_n1 R b _ m (by revert r; decide)]
      have hne : Fin.insertNth m true (w2V r) ≠ u₅ := fun h ↦ by
        have := congrFun h m; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hm] at this
        exact Bool.noConfusion this
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne]
      have hw23 : w2V r = w23V ⟨r.1, by omega⟩ := by fin_cases r <;> rfl
      rw [hw23, embed10_apply_w23V, w3Spill_lt6_n1]
    · rw [hW23]
      have h3_0 (p : Fin 4) : (Pi.single u₅ (1 : K) : Vertex 5 → K)
          (Fin.insertNth (m.succAbove q) false (lagW3 p)) = 0 := by
        have hne : Fin.insertNth (m.succAbove q) false (lagW3 p) ≠ u₅ := fun h ↦ by
          have := congrArg Cube.weight h
          have hw3 := wt_ins_false_lagW3_n1 (m.succAbove q) p
          omega
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
      simp only [h3_0, mul_zero, Finset.sum_const_zero, add_zero]
      have hw23 : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := by fin_cases q <;> rfl
      rw [hw23, embed10_apply_w23V, w3Spill_ge6_n1]
      unfold w3SpillQ
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases heq : Fin.insertNth (m.succAbove q) false (w2V r) = u₅
      · rw [heq, Pi.single_eq_same, mul_one]; simp only [decide_eq_true_eq, ite_true]
      · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) heq, mul_zero]; simp only [decide_eq_true_eq, ite_eq_right heq]
    · rw [tauUp_top, embed10_apply_of_not_w23 _ (u := top4V) (by decide)]
  have hη_j : tauUpLin R b j η = 0 := by
    rw [show η = Pi.single u₅ 1 - embedEdge x from rfl, map_sub, htau_u5_false j huj]
    change _ - tauUp R b (embedEdge x) j = 0
    rw [tauUp_embedEdge_eq R b a g hW23 x j,
      A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hj (w3Spill a u₅ j), sub_self]
  have hη_i : tauUpLin R b i η = embed10 (vw2Vec g a u₅ j i) := by
    rw [show η = Pi.single u₅ 1 - embedEdge x from rfl, map_sub, htau_u5_false i hui]
    change _ - tauUp R b (embedEdge x) i = _
    rw [tauUp_embedEdge_eq R b a g hW23 x i, ← embed10_sub]
    rfl
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, _, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
  exact ⟨η, by simp [kerImgStep, hη_j], hη_i⟩

/-! ### 2. `H9 ⊆ kerImgClosure S1N1 R b` & Unconditional Codim-1 Covector `uCov15N1` -/

set_option maxHeartbeats 800000 in
/-- **Complete `H9` Irreducibility for `n₀ = 1` (`w2 ≠ 0`):** for ANY `a ≠ 0` and ANY `g` with
`g 1 = 0`, `g 0, g 2, g 3 ≠ 0`, the ENTIRE 9-dimensional hyperplane `H9 = uCov10(g)⊥` lies in
`kerImgClosure S1N1 R b`! -/
theorem H9_sub_kerImgClosure_n1 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha_ne : ∃ r : Fin 6, a r ≠ 0) :
    ∀ v : Fin 10 → K, (∑ k : Fin 10, uCov10 g k * v k = 0) →
      embed10 v ∈ kerImgClosure S1N1 R b := by
  let W : Submodule K (Fin 10 → K) :=
    (kerImgClosure S1N1 R b).comap
      ({ toFun := embed10
         map_add' := embed10_add
         map_smul' := embed10_smul } : (Fin 10 → K) →ₗ[K] (Vertex 4 → K))
  have hT {v : Fin 10 → K} (hv : v ∈ W) {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) :
      T10 g i j v ∈ W :=
    T10_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 hv hi hj
  have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
  have hvw {u₅ : Vertex 5} {j i : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1)
      (hwt : Cube.weight u₅ = 2) (huj : u₅ j = false) (hui : u₅ i = false) :
      vw2Vec g a u₅ j i ∈ W :=
    vw2Vec_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 hi hj hwt huj hui
  have hsmul_inv {c : K} (hc : c ≠ 0) {v : Fin 10 → K} (hv : c • v ∈ W) : v ∈ W := by
    have := W.smul_mem c⁻¹ hv
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  -- 9 explicit basis vectors of `H9`: `e0, e3, e4, e7` and `b1, b2, b5, b8, b9`.
  let b1 : Fin 10 → K := e10 1 + g 2 • e10 6
  let b2 : Fin 10 → K := e10 2 + g 3 • e10 6
  let b5 : Fin 10 → K := g 0 • e10 5 + (g 2 * g 3) • e10 6
  let b8 : Fin 10 → K := g 2 • e10 6 - g 0 • e10 8
  let b9 : Fin 10 → K := g 3 • e10 6 - g 0 • e10 9
  let v59 : Fin 10 → K := e10 5 + g 2 • e10 9
  let v29 : Fin 10 → K := e10 2 + g 0 • e10 9
  -- Step A: Helper reductions to `e10 4 ∈ W` (ZERO `g 2 + g 3` denominators!).
  have h_e7_to_e4 (h : e10 7 ∈ W) : e10 4 ∈ W := by
    have h1 : T10 g 3 4 (e10 7) - e10 7 ∈ W := W.sub_mem (hT h hS3 hS4) h
    have heq : T10 g 3 4 (e10 7) - e10 7 = (g 3)⁻¹ • e10 4 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10, hg1] <;> (try field_simp [h3]) <;> ring
    rw [heq] at h1; exact hsmul_inv (inv_ne_zero h3) h1
  have h_b1_to_e4 (h : b1 ∈ W) : e10 4 ∈ W := by
    have h1 := hT h hS3 hS0
    have heq : T10 g 3 0 b1 = g 2 • e10 7 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, e10, hg1] <;> field_simp [h0] <;> ring
    rw [heq] at h1; exact h_e7_to_e4 (hsmul_inv h2 h1)
  have h_b2_to_e4 (h : b2 ∈ W) : e10 4 ∈ W := by
    have h1 := hT h hS4 hS0
    have heq : T10 g 4 0 b2 = g 3 • e10 7 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b2, e10, hg1] <;> field_simp [h0] <;> ring
    rw [heq] at h1; exact h_e7_to_e4 (hsmul_inv h3 h1)
  have h_e3_to_e4 (h : e10 3 ∈ W) : e10 4 ∈ W := by
    have h1 := hT h hS3 hS0
    have heq : T10 g 3 0 (e10 3) = (-(g 2 / g 0)) • b1 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, e10, hg1] <;> field_simp [h0] <;> ring
    rw [heq] at h1; exact h_b1_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero h2 h0)) h1)
  have h_e0_to_e4 (h : e10 0 ∈ W) : e10 4 ∈ W := by
    have h1 := hT h hS3 hS0
    have heq : T10 g 3 0 (e10 0) = e10 3 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10, hg1]
    rw [heq] at h1; exact h_e3_to_e4 h1
  have h_v59_to_e4 (h : v59 ∈ W) : e10 4 ∈ W := by
    have h1 := hT h hS4 hS0
    have heq : T10 g 4 0 v59 = (-(g 3 / g 0)) • b2 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, v59, b2, e10, hg1] <;> field_simp [h0] <;> ring
    rw [heq] at h1; exact h_b2_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h0)) h1)
  have h_v29_to_e4 (h : v29 ∈ W) : e10 4 ∈ W := by
    have h1 := hT h hS4 hS0
    have heq : T10 g 4 0 v29 = (-(g 3 / g 0)) • e10 0 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, v29, e10, hg1] <;> field_simp [h0] <;> ring
    rw [heq] at h1; exact h_e0_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h0)) h1)
  -- Step B: Obtain `e10 4 ∈ W` from whichever `a r ≠ 0`!
  have hw3_eq (u₅ : Vertex 5) (i : Fin 5) (c : Fin 4 → Option (Fin 6))
      (hc : ∀ (q : Fin 4) (r : Fin 6), (Fin.insertNth (i.succAbove q) false (w2V r) = u₅) ↔ c q = some r) :
      w3Spill a u₅ i =
        ![0, 0, 0, 0, 0, 0,
          (c 0).elim 0 a, (c 1).elim 0 a, (c 2).elim 0 a, (c 3).elim 0 a] := by
    have hq (q : Fin 4) : w3SpillQ a u₅ i q = (c q).elim 0 a := by
      unfold w3SpillQ
      simp only [decide_eq_true_eq]
      cases hcq : c q with
      | none =>
        refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun heq ↦ ?_
        have hnone := (hc q r).mp heq; rw [hcq] at hnone; cases hnone
      | some r₀ =>
        rw [Finset.sum_eq_single r₀]
        · exact ite_eq_left ((hc q r₀).mpr hcq)
        · intro r _ hne
          exact ite_eq_right fun heq ↦ hne (Option.some.inj (hcq.symm.trans ((hc q r).mp heq))).symm
        · intro h; exact absurd (Finset.mem_univ r₀) h
    funext k; fin_cases k <;> simp [w3Spill, hq]
  have he4 : e10 4 ∈ W := by
    by_cases ha5 : a 5 ≠ 0
    · have hseed := hvw (u₅ := ![true, false, true, false, false]) (j := 4) (i := 3)
        hS3 hS4 (by decide) (by decide) (by decide)
      have hsp3 := hw3_eq ![true, false, true, false, false] 3 ![none, some 5, none, some 4] (by decide)
      have hsp4 := hw3_eq ![true, false, true, false, false] 4 ![none, some 5, none, some 4] (by decide)
      have heq : vw2Vec g a ![true, false, true, false, false] 4 3 = (-(a 5 / g 3)) • e10 4 := by
        unfold vw2Vec; rw [hsp3, hsp4]
        funext k; fin_cases k <;>
          simp [T10, A10Mat, A10MatInv, e10, hg1] <;> (try field_simp [h3]) <;> ring
      rw [heq] at hseed
      exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero ha5 h3)) hseed
    by_cases ha3 : a 3 ≠ 0
    · have hseed := hvw (u₅ := ![false, true, false, false, true]) (j := 3) (i := 0)
        hS0 hS3 (by decide) (by decide) (by decide)
      have hsp0 := hw3_eq ![false, true, false, false, true] 0 ![none, some 1, some 1, none] (by decide)
      have hsp3 := hw3_eq ![false, true, false, false, true] 3 ![some 3, none, some 1, none] (by decide)
      have h1 := W.sub_mem (hT hseed hS3 hS4) hseed
      have heq : T10 g 3 4 (vw2Vec g a ![false, true, false, false, true] 3 0) -
          vw2Vec g a ![false, true, false, false, true] 3 0 =
          (-(a 3 * g 0 / (g 2 * g 3))) • v59 := by
        unfold vw2Vec; rw [hsp0, hsp3]
        funext k; fin_cases k <;>
          simp [T10, A10Mat, A10MatInv, v59, e10, hg1, h3] <;> (try field_simp [h2, h3]) <;> ring
      rw [heq] at h1
      exact h_v59_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ha3 h0) (mul_ne_zero h2 h3))) h1)
    by_cases ha0 : a 0 ≠ 0
    · have hseed := hvw (u₅ := ![false, false, true, false, true]) (j := 3) (i := 0)
        hS0 hS3 (by decide) (by decide) (by decide)
      have hsp0 := hw3_eq ![false, false, true, false, true] 0 ![some 1, none, some 0, none] (by decide)
      have hsp3 := hw3_eq ![false, false, true, false, true] 3 ![some 1, some 1, none, none] (by decide)
      have h1 := W.sub_mem (hT hseed hS3 hS4) hseed
      have heq : T10 g 3 4 (vw2Vec g a ![false, false, true, false, true] 3 0) -
          vw2Vec g a ![false, false, true, false, true] 3 0 = (a 0 / g 3) • v59 := by
        unfold vw2Vec; rw [hsp0, hsp3]
        funext k; fin_cases k <;>
          simp [T10, A10Mat, A10MatInv, v59, e10, hg1, h3] <;> (try field_simp [h2, h3]) <;> ring
      rw [heq] at h1
      exact h_v59_to_e4 (hsmul_inv (div_ne_zero ha0 h3) h1)
    push Not at ha5 ha3 ha0
    by_cases ha2 : a 2 ≠ 0
    · have hseed := hvw (u₅ := ![false, false, true, true, false]) (j := 4) (i := 0)
        hS0 hS4 (by decide) (by decide) (by decide)
      have hsp0 := hw3_eq ![false, false, true, true, false] 0 ![some 2, none, none, some 0] (by decide)
      have hsp4 := hw3_eq ![false, false, true, true, false] 4 ![some 2, some 2, none, none] (by decide)
      have heq : vw2Vec g a ![false, false, true, true, false] 4 0 = (-(a 2 / g 3)) • v29 := by
        unfold vw2Vec; rw [hsp0, hsp4]
        funext k; fin_cases k <;>
          simp [T10, A10Mat, A10MatInv, v29, e10, hg1, ha0] <;> (try field_simp [h3]); try ring
      rw [heq] at hseed
      exact h_v29_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero ha2 h3)) hseed)
    by_cases ha1 : a 1 ≠ 0
    · have hseed := hvw (u₅ := ![false, true, false, false, true]) (j := 3) (i := 0)
        hS0 hS3 (by decide) (by decide) (by decide)
      have hsp0 := hw3_eq ![false, true, false, false, true] 0 ![none, some 1, some 1, none] (by decide)
      have hsp3 := hw3_eq ![false, true, false, false, true] 3 ![some 3, none, some 1, none] (by decide)
      have heq : vw2Vec g a ![false, true, false, false, true] 3 0 = (-(a 1 / g 2)) • e10 3 := by
        unfold vw2Vec; rw [hsp0, hsp3]
        funext k; fin_cases k <;>
          simp [T10, A10Mat, A10MatInv, e10, hg1, ha3] <;> (try field_simp [h2]) <;> ring
      rw [heq] at hseed
      exact h_e3_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero ha1 h2)) hseed)
    push Not at ha2 ha1
    have ha4 : a 4 ≠ 0 := by
      rcases ha_ne with ⟨r, hr⟩
      fin_cases r <;> first | exact absurd ha0 hr | exact absurd ha1 hr | exact absurd ha2 hr |
        exact absurd ha3 hr | exact hr | exact absurd ha5 hr
    have hseed := hvw (u₅ := ![false, true, false, true, false]) (j := 4) (i := 0)
      hS0 hS4 (by decide) (by decide) (by decide)
    have hsp0 := hw3_eq ![false, true, false, true, false] 0 ![none, some 2, none, some 1] (by decide)
    have hsp4 := hw3_eq ![false, true, false, true, false] 4 ![some 4, none, some 2, none] (by decide)
    have heq : vw2Vec g a ![false, true, false, true, false] 4 0 = (-(a 4 * g 0 / g 3)) • e10 9 := by
      unfold vw2Vec; rw [hsp0, hsp4]
      funext k; fin_cases k <;>
        simp [T10, A10Mat, A10MatInv, e10, hg1, ha1, ha2] <;> (try field_simp [h3]); try ring
    rw [heq] at hseed
    have he9 : e10 9 ∈ W := hsmul_inv (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ha4 h0) h3)) hseed
    have h1 := W.sub_mem (hT he9 hS3 hS0) he9
    have heq2 : T10 g 3 0 (e10 9) - e10 9 = (g 0)⁻¹ • b2 := by
      funext k; (fin_cases k <;> simp [T10, A10Mat, A10MatInv, b2, e10, hg1] <;> field_simp [h0]); ring
    rw [heq2] at h1
    exact h_b2_to_e4 (hsmul_inv (inv_ne_zero h0) h1)
  -- Step C: Generate all 9 basis vectors of `H9` from `e10 4` in 8 one-liners!
  have hb1 : b1 ∈ W := by
    have h1 := hT he4 hS4 hS0
    have heq : T10 g 4 0 (e10 4) = (-(g 3 / g 0)) • b1 := by
      funext k; (fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, e10, hg1] <;> field_simp [h0]); ring
    rw [heq] at h1; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h0)) h1
  have he7 : e10 7 ∈ W := by
    have h1 := hT hb1 hS3 hS0
    have heq : T10 g 3 0 b1 = g 2 • e10 7 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, e10, hg1] <;> field_simp [h0] <;> ring
    rw [heq] at h1; exact hsmul_inv h2 h1
  have he3 : e10 3 ∈ W := by
    have h1 := hT hb1 hS0 hS3
    have heq : T10 g 0 3 b1 = (-(g 0 / g 2)) • e10 3 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, e10, hg1] <;> field_simp [h2] <;> ring
    rw [heq] at h1; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h0 h2)) h1
  have he0 : e10 0 ∈ W := by
    have h1 := hT he3 hS0 hS3
    have heq : T10 g 0 3 (e10 3) = e10 0 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10, hg1]
    rw [heq] at h1; exact h1
  have hb2 : b2 ∈ W := by
    have h1 := hT he7 hS0 hS4
    have heq : T10 g 0 4 (e10 7) = (g 3)⁻¹ • b2 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b2, e10, hg1] <;> field_simp [h3]
    rw [heq] at h1; exact hsmul_inv (inv_ne_zero h3) h1
  have hb8 : b8 ∈ W := by
    have h1 := hT he7 hS3 hS0
    have heq : T10 g 3 0 (e10 7) = (g 0)⁻¹ • (b1 - b8) := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, b8, e10, hg1] <;> field_simp [h0]
    rw [heq] at h1
    have hsub := hsmul_inv (inv_ne_zero h0) h1
    have := W.sub_mem hb1 hsub
    rwa [sub_sub_cancel] at this
  have hb9 : b9 ∈ W := by
    have h1 := hT hb2 hS4 hS3
    have heq : T10 g 4 3 b2 = b9 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b2, b9, e10, hg1] <;> field_simp [h2, h3]
    rw [heq] at h1; exact h1
  have hb5 : b5 ∈ W := by
    have h1 := W.sub_mem (hT hb1 hS4 hS3) hb1
    have heq : T10 g 4 3 b1 - b1 = b2 - (g 2)⁻¹ • b5 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, b2, b5, e10, hg1, h2] <;>
        (try field_simp [h2]) <;> ring
    rw [heq] at h1
    have h2' := W.sub_mem hb2 h1
    rw [sub_sub_cancel] at h2'
    exact hsmul_inv (inv_ne_zero h2) h2'
  -- Step D: Expand any `v ∈ H9` in `{e0, e3, e4, e7, b1, b2, b5, b8, b9}`!
  intro v hv
  have hv_eq : v = v 0 • e10 0 + v 3 • e10 3 + v 4 • e10 4 + v 7 • e10 7 +
      v 1 • b1 + v 2 • b2 + (v 5 / g 0) • b5 + (-(v 8 / g 0)) • b8 + (-(v 9 / g 0)) • b9 := by
    have hv_sum : g 0 * v 6 = g 0 * g 2 * v 1 + g 0 * g 3 * v 2 + g 2 * g 3 * v 5 -
        g 2 * v 8 - g 3 * v 9 := by
      have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
      rw [Fin.sum_univ_def, hfr10] at hv
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, uCov10, hg1] at hv
      linear_combination hv
    funext k
    fin_cases k <;> dsimp [b1, b2, b5, b8, b9, e10]
    · ring
    · ring
    · ring
    · ring
    · ring
    · field_simp [h0]; ring
    · apply mul_left_cancel₀ h0
      rw [hv_sum]; field_simp [h0]; ring
    · ring
    · field_simp [h0]; ring
    · field_simp [h0]; ring
  change v ∈ W
  rw [hv_eq]
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem
    (W.smul_mem _ he0) (W.smul_mem _ he3)) (W.smul_mem _ he4)) (W.smul_mem _ he7))
    (W.smul_mem _ hb1)) (W.smul_mem _ hb2)) (W.smul_mem _ hb5)) (W.smul_mem _ hb8)) (W.smul_mem _ hb9)

/-- Explicit 15-vertex covector for `n₀ = 1` (`w2 ≠ 0`) whose `W₂ ∪ W₃` entries are `uCov10 g`
(completely independent of `a`!) and whose `top4V` and `bot4V` entries are `0`. -/
def uCov15N1 (g : Fin 4 → K) (a : Fin 6 → K) (v : Vertex 4) : K :=
  if v = singV 0 then -(∑ k : Fin 10, uCov10 g k * vw2Vec g a ![true, true, false, false, false] 3 0 k)
  else if v = singV 1 then -(∑ k : Fin 10, uCov10 g k * vw2Vec g a ![true, false, true, false, false] 3 0 k)
  else if v = singV 2 then -(∑ k : Fin 10, uCov10 g k * vw2Vec g a ![true, false, false, true, false] 4 0 k)
  else if v = singV 3 then -(∑ k : Fin 10, uCov10 g k * vw2Vec g a ![true, false, false, false, true] 3 0 k)
  else if h : ∃ k : Fin 10, w23V k = v then uCov10 g (Classical.choose h)
  else 0

theorem uCov15N1_top (g : Fin 4 → K) (a : Fin 6 → K) : uCov15N1 g a top4V = 0 := by
  unfold uCov15N1
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_right (by decide)]

theorem uCov15N1_bot (g : Fin 4 → K) (a : Fin 6 → K) : uCov15N1 g a bot4V = 0 := by
  unfold uCov15N1
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_right (by decide)]

theorem uCov15N1_apply_w23V (g : Fin 4 → K) (a : Fin 6 → K) (k : Fin 10) :
    uCov15N1 g a (w23V k) = uCov10 g k := by
  unfold uCov15N1
  have hns (p : Fin 4) : w23V k ≠ singV p := by revert k p; decide
  rw [ite_eq_right (hns 0), ite_eq_right (hns 1), ite_eq_right (hns 2), ite_eq_right (hns 3)]
  have hex : ∃ j : Fin 10, w23V j = w23V k := ⟨k, rfl⟩
  rw [dite_eq_left hex]
  exact congrArg (uCov10 g) (w23V_injective (Classical.choose_spec hex))

/-- **Unconditional Codim-1 Containment for `n₀ = 1` (`w2 ≠ 0`):** for EVERY `a ≠ 0`,
`ker(uCov15N1 g a) ∩ {e top4V = 0} ⊆ kerImgClosure S1N1 R b`! -/
theorem uCov15N1_codim1 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha_ne : ∃ r : Fin 6, a r ≠ 0) :
    ∀ e : Vertex 4 → K, e top4V = 0 → (∑ r : Vertex 4, uCov15N1 g a r * e r = 0) →
      e ∈ kerImgClosure S1N1 R b := by
  have hbot := bot4V_mem_kerImgClosure_n1 R b a g hW23
  have hH9 := H9_sub_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 ha_ne
  let uL0 : Vertex 5 := ![true, true, false, false, false]
  let uL1 : Vertex 5 := ![true, false, true, false, false]
  let uL2 : Vertex 5 := ![true, false, false, true, false]
  let uL3 : Vertex 5 := ![true, false, false, false, true]
  have hL0 : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL0 3 0) ∈
      kerImgClosure S1N1 R b := by
    have := w1Lift_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 (u₅ := uL0) (j := 3) (i := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [show Fin.removeNth (0 : Fin 5) uL0 = singV 0 by decide] at this
  have hL1 : (Pi.single (singV 1) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL1 3 0) ∈
      kerImgClosure S1N1 R b := by
    have := w1Lift_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 (u₅ := uL1) (j := 3) (i := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [show Fin.removeNth (0 : Fin 5) uL1 = singV 1 by decide] at this
  have hL2 : (Pi.single (singV 2) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL2 4 0) ∈
      kerImgClosure S1N1 R b := by
    have := w1Lift_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 (u₅ := uL2) (j := 4) (i := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [show Fin.removeNth (0 : Fin 5) uL2 = singV 2 by decide] at this
  have hL3 : (Pi.single (singV 3) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL3 3 0) ∈
      kerImgClosure S1N1 R b := by
    have := w1Lift_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 (u₅ := uL3) (j := 3) (i := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [show Fin.removeNth (0 : Fin 5) uL3 = singV 3 by decide] at this
  intro e he_top he_hyp
  let v_rem : Fin 10 → K := fun k ↦
    e (w23V k) - e (singV 0) * vw2Vec g a uL0 3 0 k - e (singV 1) * vw2Vec g a uL1 3 0 k -
      e (singV 2) * vw2Vec g a uL2 4 0 k - e (singV 3) * vw2Vec g a uL3 3 0 k
  have hrem_H9 : ∑ k : Fin 10, uCov10 g k * v_rem k = 0 := by
    have hsplit_e : (∑ r : Vertex 4, uCov15N1 g a r * e r) =
        uCov15N1 g a (singV 0) * e (singV 0) + uCov15N1 g a (singV 1) * e (singV 1) +
        uCov15N1 g a (singV 2) * e (singV 2) + uCov15N1 g a (singV 3) * e (singV 3) +
        ∑ k : Fin 10, uCov10 g k * e (w23V k) := by
      have hsub : (Finset.univ : Finset (Vertex 4)) =
          {bot4V, top4V} ∪ (Finset.univ.image singV ∪ Finset.univ.image w23V) := by decide
      have hdisj1 : Disjoint ({bot4V, top4V} : Finset (Vertex 4))
          (Finset.univ.image singV ∪ Finset.univ.image w23V) := by decide
      have hdisj2 : Disjoint (Finset.univ.image singV) (Finset.univ.image w23V) := by decide
      rw [hsub, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      have hbt : ∑ r ∈ ({bot4V, top4V} : Finset (Vertex 4)), uCov15N1 g a r * e r = 0 := by
        rw [Finset.sum_pair (by decide), uCov15N1_bot, uCov15N1_top]; ring
      rw [hbt, zero_add, Finset.sum_image (fun x _ y _ h ↦ by revert x y h; decide),
        Finset.sum_image (fun x _ y _ h ↦ w23V_injective h), Fin.sum_univ_four]
      simp only [uCov15N1_apply_w23V]
    have hs0 : uCov15N1 g a (singV 0) = -(∑ k : Fin 10, uCov10 g k * vw2Vec g a uL0 3 0 k) := by
      unfold uCov15N1; rw [ite_eq_left rfl]
    have hs1 : uCov15N1 g a (singV 1) = -(∑ k : Fin 10, uCov10 g k * vw2Vec g a uL1 3 0 k) := by
      unfold uCov15N1; rw [ite_eq_right (by decide), ite_eq_left rfl]
    have hs2 : uCov15N1 g a (singV 2) = -(∑ k : Fin 10, uCov10 g k * vw2Vec g a uL2 4 0 k) := by
      unfold uCov15N1; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    have hs3 : uCov15N1 g a (singV 3) = -(∑ k : Fin 10, uCov10 g k * vw2Vec g a uL3 3 0 k) := by
      unfold uCov15N1; rw [ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left rfl]
    have hexpand : ∑ k : Fin 10, uCov10 g k * v_rem k =
        (∑ k : Fin 10, uCov10 g k * e (w23V k)) -
        e (singV 0) * (∑ k : Fin 10, uCov10 g k * vw2Vec g a uL0 3 0 k) -
        e (singV 1) * (∑ k : Fin 10, uCov10 g k * vw2Vec g a uL1 3 0 k) -
        e (singV 2) * (∑ k : Fin 10, uCov10 g k * vw2Vec g a uL2 4 0 k) -
        e (singV 3) * (∑ k : Fin 10, uCov10 g k * vw2Vec g a uL3 3 0 k) := by
      simp only [v_rem, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs0, hs1, hs2, hs3] at hsplit_e
    rw [hexpand]
    linear_combination he_hyp - hsplit_e
  have hdecomp : e = e bot4V • Pi.single bot4V 1 +
      e (singV 0) • ((Pi.single (singV 0) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL0 3 0)) +
      e (singV 1) • ((Pi.single (singV 1) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL1 3 0)) +
      e (singV 2) • ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL2 4 0)) +
      e (singV 3) • ((Pi.single (singV 3) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL3 3 0)) +
      embed10 v_rem := by
    funext v
    rcases v4_cases_n1 v with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩ | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : bot4V ≠ singV 0),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : bot4V ≠ singV 1),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : bot4V ≠ singV 2),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : bot4V ≠ singV 3),
        embed10_apply_of_not_w23 _ (u := bot4V) (by decide)]
      ring
    · have hnot_w23_sing (q : Fin 4) : Cube.weight (singV q) ≠ 2 ∧ Cube.weight (singV q) ≠ 3 := by
        revert q; decide
      have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by revert p; decide
      rcases hp with rfl | rfl | rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          embed10_apply_of_not_w23 _ (hnot_w23_sing 0),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 0 ≠ bot4V),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 0 ≠ singV 1),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 0 ≠ singV 2),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 0 ≠ singV 3)]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          embed10_apply_of_not_w23 _ (hnot_w23_sing 1),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 1 ≠ bot4V),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 1 ≠ singV 0),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 1 ≠ singV 2),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 1 ≠ singV 3)]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          embed10_apply_of_not_w23 _ (hnot_w23_sing 2),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 2 ≠ bot4V),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 2 ≠ singV 0),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 2 ≠ singV 1),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 2 ≠ singV 3)]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          embed10_apply_of_not_w23 _ (hnot_w23_sing 3),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 3 ≠ bot4V),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 3 ≠ singV 0),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 3 ≠ singV 1),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 3 ≠ singV 2)]
        ring
    · have hnb : w23V k ≠ bot4V := by revert k; decide
      have hns (p : Fin 4) : w23V k ≠ singV p := by revert k p; decide
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hnb,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (hns 0),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (hns 1),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (hns 2),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (hns 3),
        embed10_apply_w23V, v_rem]
      ring
    · rw [he_top]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : top4V ≠ bot4V),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : top4V ≠ singV 0),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : top4V ≠ singV 1),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : top4V ≠ singV 2),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : top4V ≠ singV 3),
        embed10_apply_of_not_w23 _ (u := top4V) (by decide)]
      ring
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hbot) (Submodule.smul_mem _ _ hL0))
    (Submodule.smul_mem _ _ hL1)) (Submodule.smul_mem _ _ hL2)) (Submodule.smul_mem _ _ hL3))
    (hH9 v_rem hrem_H9)

/-! ### 3. Two-Nonproportional-Covector Codim-1 Kill (Zero Support Hypotheses!) -/

private theorem eval_homogPart_pderiv_top_update_n1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (U : Vertex 4 → K) (w : Vertex 4 → K) (a : ℕ) :
    eval w (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) =
      eval (update w top4V 0) (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) := by
  have h1 := eval_homogPart_topAt_update hMA 1 U w a
  have h0 := eval_homogPart_topAt_update hMA 0 U w a
  rw [homogPart_topAt_eq Q U 1 a, map_add, map_mul, eval_C, one_mul,
    map_add, map_mul, eval_C, one_mul] at h1
  linear_combination h1 - h0

/-- **Two-Covector Codim-1 Kill:** if TWO initial data `b₁, b₂` share the SAME limit `U` on `S`
and yield codim-1 `kerImgClosure S` with non-proportional covectors `v₁, v₂` (`v₁ top4V = v₂ top4V = 0`),
then `∃ c : K, topAt c Q = 0` with ZERO hypotheses on `vars(L)` or `vars(H_k)`! -/
theorem topAt_eq_zero_of_two_nonprop_codim1 [Infinite K] [CharZero K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hA_ne : pderiv top4V Q ≠ 0)
    (U : Vertex 4 → K) (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (b₁ b₂ : InitialData 4 K)
    (hreg₁ : ∀ m, eval (lower4 b₁ m) (pderiv top4V Q) ≠ 0)
    (hreg₂ : ∀ m, eval (lower4 b₂ m) (pderiv top4V Q) ≠ 0)
    (hU₁ : ∀ i ∈ S, upLimB b₁ (lowVal Q b₁) i = U)
    (hU₂ : ∀ i ∈ S, upLimB b₂ (lowVal Q b₂) i = U)
    (hSURJ₁ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b₁ η i v = w v)
    (hSURJ₂ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b₂ η i v = w v)
    (v₁ v₂ : Vertex 4 → K) (hv₁_top : v₁ top4V = 0) (hv₂_top : v₂ top4V = 0)
    (hCodim₁ : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, v₁ r * w r = 0) →
      w ∈ kerImgClosure S Q b₁)
    (hCodim₂ : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, v₂ r * w r = 0) →
      w ∈ kerImgClosure S Q b₂)
    (hsep : ∃ u : Vertex 4 → K, (∑ r : Vertex 4, v₁ r * u r = 0) ∧ (∑ r : Vertex 4, v₂ r * u r ≠ 0))
    (hv₁_ne : ∃ r : Vertex 4, v₁ r ≠ 0) :
    ∃ c : K, topAt c Q = 0 := by
  classical
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hA_ne)
  set a : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 := by
    intro m hm; by_contra hne; exact Nat.find_min hexA hm hne
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V Q)) with hL
  set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c Q)) with hH
  have hH0 (c : K) : H c 0 = 0 := by
    apply homogPart_zero_shift_eq_zero
    simp only [topAt, map_add, map_mul, eval_C, hA, hB, mul_zero, add_zero]
  have hlin_ne (v : Vertex 4 → K) (h : ∃ r, v r ≠ 0) : linFormV v ≠ 0 := by
    obtain ⟨r₀, hr₀⟩ := h
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single r₀ (1 : K))) h0
    rw [map_zero, eval_linFormV, Finset.sum_eq_single r₀] at hev
    · simp at hev; exact hr₀ hev
    · intro r _ hru; simp [Pi.single_eq_of_ne hru]
    · intro hm; exact absurd (Finset.mem_univ r₀) hm
  have hlin₁_ne : linFormV v₁ ≠ 0 := hlin_ne v₁ hv₁_ne
  have hv₂_ne : ∃ r : Vertex 4, v₂ r ≠ 0 := by
    obtain ⟨u, _, hu2⟩ := hsep
    by_contra h0; push Not at h0
    exact hu2 (Finset.sum_eq_zero fun r _ ↦ by rw [h0 r, zero_mul])
  have hlin₂_ne : linFormV v₂ ≠ 0 := hlin_ne v₂ hv₂_ne
  -- Core scaling lemma for any `(b, v)` with codim-1 `kerImgClosure S`:
  have hscale_of (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
      (hU : ∀ i ∈ S, upLimB b (lowVal Q b) i = U)
      (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
      (v : Vertex 4 → K) (hv_top : v top4V = 0) (hlin : linFormV v ≠ 0)
      (hCodim : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, v r * w r = 0) →
        w ∈ kerImgClosure S Q b) :
      ∀ c k, (∀ m < k, H c m = 0) →
        ∃ ρ : K, (linFormV v) ^ a * H c k = C ρ * (linFormV v) ^ k * L := by
    obtain ⟨w₁_raw, hw₁_raw⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hlin hLa_ne)
    rw [map_mul, eval_linFormV] at hw₁_raw
    have hvw_ne : (∑ r : Vertex 4, v r * w₁_raw r) ≠ 0 := (mul_ne_zero_iff.mp hw₁_raw).1
    have hLw_ne : eval w₁_raw L ≠ 0 := (mul_ne_zero_iff.mp hw₁_raw).2
    set s₀ : K := (∑ r : Vertex 4, v r * w₁_raw r)⁻¹
    set w₁ : Vertex 4 → K := update (fun r ↦ s₀ * w₁_raw r) top4V 0
    have hw₁_top : w₁ top4V = 0 := by simp [w₁]
    have hw₁_v : ∑ r : Vertex 4, v r * w₁ r = 1 := by
      have hterm : ∀ r : Vertex 4, v r * w₁ r = s₀ * (v r * w₁_raw r) := fun r ↦ by
        by_cases hr : r = top4V
        · subst hr; simp [hv_top]
        · simp [w₁, update_of_ne hr]; ring
      simp only [hterm, ← Finset.mul_sum, s₀]
      exact inv_mul_cancel₀ hvw_ne
    have hw₁_L : eval w₁ L ≠ 0 := by
      rw [show eval w₁ L = eval (fun r ↦ s₀ * w₁_raw r) L from
        (eval_homogPart_pderiv_top_update_n1 hMA U (fun r ↦ s₀ * w₁_raw r) a).symm,
        hL, eval_smul_homogPartBT]
      exact mul_ne_zero (pow_ne_zero a (inv_ne_zero hvw_ne)) hLw_ne
    set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
      fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i with hf
    have hlim : ∀ η, offLim Q b η = lowVal Q b := fun η ↦ by
      funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
    have hf0 : ∀ η, ∀ i ∈ S, ∀ u, PowerSeries.coeff 0 (f η i u) = U u := fun η i hi u ↦ by
      have h := congrFun (coeff_zero_offUpSer Q b η i) u
      simp only [hf] at h ⊢; rw [h, hlim, hU i hi]
    have hf1 : ∀ η i, (fun u ↦ PowerSeries.coeff 1 (f η i u)) = tauUp Q b η i := fun η i ↦ by
      funext u; exact coeff_one_upSer Q b hreg η i u
    have hser : ∀ η i l, eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (f η l) (pderiv top4V Q) =
        eval₂ PowerSeries.C (f η l) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (f η i) (pderiv top4V Q) := fun η i l ↦
      off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
        (fun m hm ↦ absurd hm (hreg m)) i l
    intro c k hk
    have hpair : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
        eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) L := fun i hi j hj η ↦ by
      have h := lowestPart_degSlope_order Q c U k a hk hAmin (f η i) (f η j)
        (hf0 η i hi) (hf0 η j hj) (hser η i j)
      rwa [hf1, hf1] at h
    refine ⟨eval w₁ (H c k) / eval w₁ L, MvPolynomial.funext fun w ↦ ?_⟩
    simp only [map_mul, map_pow, eval_C, eval_linFormV]
    set t : K := ∑ r : Vertex 4, v r * w r
    set w' : Vertex 4 → K := update w top4V 0
    set e : Vertex 4 → K := fun r ↦ w' r - t * w₁ r
    have he_top : e top4V = 0 := by simp [e, w', hw₁_top]
    have he_v : ∑ r : Vertex 4, v r * e r = 0 := by
      have hterm : ∀ r : Vertex 4, v r * e r = v r * w r - t * (v r * w₁ r) := fun r ↦ by
        by_cases hr : r = top4V
        · subst hr; simp [hv_top]
        · simp [e, w', update_of_ne hr]; ring
      simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw₁_v, mul_one, t, sub_self]
    have hinv := invariant_of_mem_kerImgClosure b hLa_ne
      (fun u ↦ eval_homogPart_topAt_update hMA c U u k)
      (fun u ↦ eval_homogPart_pderiv_top_update_n1 hMA U u a)
      hSURJ hpair (hCodim e he_top he_v) (fun r ↦ t * w₁ r)
    have hsum : (fun r ↦ t * w₁ r) + e = w' := by funext r; simp [e]
    rw [hsum] at hinv
    have hHtw : eval (fun r ↦ t * w₁ r) (H c k) = t ^ k * eval w₁ (H c k) := by
      rw [hH, eval_smul_homogPartBT]
    have hLtw : eval (fun r ↦ t * w₁ r) L = t ^ a * eval w₁ L := by
      rw [hL, eval_smul_homogPartBT]
    rw [hHtw, hLtw] at hinv
    rw [eval_homogPart_topAt_update hMA c U w k, eval_homogPart_pderiv_top_update_n1 hMA U w a]
    change t ^ a * eval w' (H c k) = eval w₁ (H c k) / eval w₁ L * t ^ k * eval w' L
    field_simp [hw₁_L]; linear_combination hinv
  have hscale₁ := hscale_of b₁ hreg₁ hU₁ hSURJ₁ v₁ hv₁_top hlin₁_ne hCodim₁
  have hscale₂ := hscale_of b₂ hreg₂ hU₂ hSURJ₂ v₂ hv₂_top hlin₂_ne hCodim₂
  -- Helper: `(linFormV v₁)^n` and `(linFormV v₂)^n` are non-proportional for `n ≥ 1`!
  have hpow_indep {n : ℕ} (hn : 1 ≤ n) {α₁ α₂ : K} (hα₂ : α₂ ≠ 0)
      (heq : C α₁ * (linFormV v₁) ^ n = C α₂ * (linFormV v₂) ^ n) : False := by
    obtain ⟨u, hu1, hu2⟩ := hsep
    have hev := congrArg (MvPolynomial.eval u) heq
    simp only [map_mul, map_pow, eval_C, eval_linFormV, hu1, zero_pow (by omega : n ≠ 0), mul_zero] at hev
    exact mul_ne_zero hα₂ (pow_ne_zero n hu2) hev.symm
  -- Step 1: `∀ m < a, H 0 m = 0`!
  have hbelow : ∀ m < a, H 0 m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hma
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact hH0 0
      · by_contra hne
        obtain ⟨ρ₁, hρ₁⟩ := hscale₁ 0 m (fun r hr ↦ ih r hr (by omega))
        obtain ⟨ρ₂, hρ₂⟩ := hscale₂ 0 m (fun r hr ↦ ih r hr (by omega))
        have hpow₁ : (linFormV v₁) ^ a = (linFormV v₁) ^ m * (linFormV v₁) ^ (a - m) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hma)]
        have hpow₂ : (linFormV v₂) ^ a = (linFormV v₂) ^ m * (linFormV v₂) ^ (a - m) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hma)]
        rw [hpow₁, mul_assoc] at hρ₁
        rw [hpow₂, mul_assoc] at hρ₂
        have hc₁ : (linFormV v₁) ^ (a - m) * H 0 m = C ρ₁ * L :=
          mul_left_cancel₀ (pow_ne_zero m hlin₁_ne) (by linear_combination hρ₁)
        have hc₂ : (linFormV v₂) ^ (a - m) * H 0 m = C ρ₂ * L :=
          mul_left_cancel₀ (pow_ne_zero m hlin₂_ne) (by linear_combination hρ₂)
        have hρ₁_ne : ρ₁ ≠ 0 := by
          intro h0; rw [h0, map_zero, zero_mul] at hc₁
          exact hne ((mul_eq_zero.mp hc₁).resolve_left (pow_ne_zero (a - m) hlin₁_ne))
        have hcomb : C ρ₂ * (linFormV v₁) ^ (a - m) * H 0 m = C ρ₁ * (linFormV v₂) ^ (a - m) * H 0 m := by
          linear_combination C ρ₂ * hc₁ - C ρ₁ * hc₂
        have hcancel : C ρ₂ * (linFormV v₁) ^ (a - m) = C ρ₁ * (linFormV v₂) ^ (a - m) :=
          mul_right_cancel₀ hne hcomb
        exact hpow_indep (by omega) hρ₁_ne hcancel
  -- Step 2: `H 0 a = C ρ * L` → choose `c' := -ρ` so `∀ m ≤ a, H c' m = 0`!
  obtain ⟨ρ, hρ⟩ := hscale₁ 0 a hbelow
  have hHa_eq : H 0 a = C ρ * L :=
    mul_left_cancel₀ (pow_ne_zero a hlin₁_ne) (by linear_combination hρ)
  set c' : K := -ρ
  have hle_a : ∀ m ≤ a, H c' m = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [hH]; dsimp only
      rw [homogPart_topAt_eq Q U c' m, hAmin m hlt, mul_zero, add_zero]
      exact hbelow m hlt
    · rw [hH]; dsimp only
      rw [homogPart_topAt_eq Q U c' a]
      change H 0 a + C c' * L = 0
      rw [hHa_eq]; simp [c']
  -- Step 3: `∀ m, H c' m = 0` → `topAt c' Q = 0`!
  have hall_zero : ∀ m, H c' m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hma : m ≤ a
      · exact hle_a m hma
      · by_contra hne
        obtain ⟨μ₁, hμ₁⟩ := hscale₁ c' m ih
        obtain ⟨μ₂, hμ₂⟩ := hscale₂ c' m ih
        have hpow₁ : (linFormV v₁) ^ m = (linFormV v₁) ^ a * (linFormV v₁) ^ (m - a) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have hpow₂ : (linFormV v₂) ^ m = (linFormV v₂) ^ a * (linFormV v₂) ^ (m - a) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow₁] at hμ₁; rw [hpow₂] at hμ₂
        have hc₁ : H c' m = C μ₁ * (linFormV v₁) ^ (m - a) * L :=
          mul_left_cancel₀ (pow_ne_zero a hlin₁_ne) (by linear_combination hμ₁)
        have hc₂ : H c' m = C μ₂ * (linFormV v₂) ^ (m - a) * L :=
          mul_left_cancel₀ (pow_ne_zero a hlin₂_ne) (by linear_combination hμ₂)
        have hμ₂_ne : μ₂ ≠ 0 := by
          intro h0; rw [h0, map_zero, zero_mul, zero_mul] at hc₂; exact hne hc₂
        have hcancel : C μ₁ * (linFormV v₁) ^ (m - a) = C μ₂ * (linFormV v₂) ^ (m - a) :=
          mul_right_cancel₀ hLa_ne (hc₁.symm.trans hc₂)
        exact hpow_indep (by omega) hμ₂_ne hcancel
  refine ⟨c', ?_⟩
  by_contra hne
  obtain ⟨m, hm⟩ := exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hne)
  exact hm (hall_zero m)

/-! ### 4. `w2 = 0` Multiaffine `Γ`-Semi-Invariant Classification for `n₀ = 1` (`d ≤ 1`!) -/

private theorem eval_aeval_n1 {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (x : τ → K) :
    eval x (aeval f P) = eval (fun a ↦ eval x (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem eval_linPoly10_n1 (M : (Fin 10 → K) → (Fin 10 → K))
    (hlin : ∀ x a, ∑ k : Fin 10, M (e10 k) a * x k = M x a)
    (P : MvPolynomial (Fin 10) K) (x : Fin 10 → K) :
    eval x (aeval (linPoly10 M) P) = eval (M x) P := by
  rw [eval_aeval_n1]
  refine congrArg (fun f ↦ eval f P) (funext fun a ↦ ?_)
  unfold linPoly10
  rw [map_sum]; simp only [map_mul, eval_C, eval_X]; exact hlin x a

private theorem A10Mat_lin_n1 (g : Fin 4 → K) (i : Fin 5) (x : Fin 10 → K) (a : Fin 10) :
    ∑ k : Fin 10, A10Mat g i (e10 k) a * x k = A10Mat g i x a := by
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [Fin.sum_univ_def, hfr10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  fin_cases i <;> fin_cases a <;> dsimp [A10Mat, e10] <;> ring

private theorem A10MatInv_lin_n1 (g : Fin 4 → K) (i : Fin 5) (w : Fin 10 → K) (a : Fin 10) :
    ∑ k : Fin 10, A10MatInv g i (e10 k) a * w k = A10MatInv g i w a := by
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [Fin.sum_univ_def, hfr10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  fin_cases i <;> fin_cases a <;> dsimp [A10MatInv, e10] <;> ring

private theorem T10_lin_n1 (g : Fin 4 → K) (i j : Fin 5) (w : Fin 10 → K) (a : Fin 10) :
    ∑ k : Fin 10, T10 g i j (e10 k) a * w k = T10 g i j w a := by
  have h1 (k : Fin 10) : T10 g i j (e10 k) a * w k =
      ∑ r : Fin 10, A10Mat g i (e10 r) a * (A10MatInv g j (e10 k) r * w k) := by
    unfold T10; rw [← A10Mat_lin_n1 g i (A10MatInv g j (e10 k)) a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm]
  have h2 (r : Fin 10) : ∑ k : Fin 10, A10Mat g i (e10 r) a * (A10MatInv g j (e10 k) r * w k) =
      A10Mat g i (e10 r) a * A10MatInv g j w r := by
    rw [← Finset.mul_sum, A10MatInv_lin_n1 g j w r]
  simp_rw [h2]; exact A10Mat_lin_n1 g i (A10MatInv g j w) a

private theorem eval_A10Poly_n1 (g : Fin 4 → K) (i : Fin 5) (P : MvPolynomial (Fin 10) K) (x : Fin 10 → K) :
    eval x (aeval (A10Poly g i) P) = eval (A10Mat g i x) P :=
  eval_linPoly10_n1 (A10Mat g i) (A10Mat_lin_n1 g i) P x

private theorem eval_A10InvPoly_n1 (g : Fin 4 → K) (i : Fin 5) (P : MvPolynomial (Fin 10) K) (w : Fin 10 → K) :
    eval w (aeval (A10InvPoly g i) P) = eval (A10MatInv g i w) P :=
  eval_linPoly10_n1 (A10MatInv g i) (A10MatInv_lin_n1 g i) P w

private theorem eval_T10Poly_n1 (g : Fin 4 → K) (i j : Fin 5) (P : MvPolynomial (Fin 10) K) (w : Fin 10 → K) :
    eval w (aeval (T10Poly g i j) P) = eval (T10 g i j w) P :=
  eval_linPoly10_n1 (T10 g i j) (T10_lin_n1 g i j) P w

private theorem aeval_A10InvPoly_A10Poly_n1 [Infinite K] {g : Fin 4 → K} (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) {i : Fin 5} (hi : i ∈ S1N1)
    (P : MvPolynomial (Fin 10) K) :
    aeval (A10InvPoly g i) (aeval (A10Poly g i) P) = P := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_A10InvPoly_n1, eval_A10Poly_n1, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hi w]

private theorem aeval_A10Poly_A10InvPoly_n1 [Infinite K] {g : Fin 4 → K} (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) {i : Fin 5} (hi : i ∈ S1N1)
    (Q : MvPolynomial (Fin 10) K) :
    aeval (A10Poly g i) (aeval (A10InvPoly g i) Q) = Q := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_A10Poly_n1, eval_A10InvPoly_n1, A10MatInv_A10Mat_n1 hg1 h0 h2 h3 hi x]

private theorem aeval_T10Poly_eq_comp_n1 [Infinite K] (g : Fin 4 → K) (i j : Fin 5)
    (P : MvPolynomial (Fin 10) K) :
    aeval (T10Poly g i j) P = aeval (A10InvPoly g j) (aeval (A10Poly g i) P) := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_T10Poly_n1, eval_A10InvPoly_n1, eval_A10Poly_n1]; rfl

private theorem aeval_T10Poly_inv_n1 [Infinite K] {g : Fin 4 → K} (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1)
    (P : MvPolynomial (Fin 10) K) :
    aeval (T10Poly g j i) (aeval (T10Poly g i j) P) = P := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_T10Poly_n1, eval_T10Poly_n1]
  unfold T10
  rw [A10MatInv_A10Mat_n1 hg1 h0 h2 h3 hj, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hi]

private theorem aeval_linPoly10_isHomogeneous_n1 (M : (Fin 10 → K) → (Fin 10 → K))
    {P : MvPolynomial (Fin 10) K} {d : ℕ} (hP : P.IsHomogeneous d) :
    (aeval (linPoly10 M) P).IsHomogeneous d := by
  have hlin (a : Fin 10) : (linPoly10 M a).IsHomogeneous 1 := by
    unfold linPoly10
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    simpa only [zero_add] using (isHomogeneous_C (Fin 10) (M (e10 k) a)).mul (isHomogeneous_X K k)
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hsd : ∑ a ∈ s.support, s a = d := by
    have := hP (mem_support_iff.mp hs)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  rw [MvPolynomial.monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
  have hprod : (∏ a ∈ s.support, aeval (linPoly10 M) ((X a : MvPolynomial (Fin 10) K) ^ s a)).IsHomogeneous
      (∑ a ∈ s.support, s a) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun a _ ↦ ?_
    rw [map_pow, aeval_X]
    simpa only [one_mul] using (hlin a).pow (s a)
  rw [hsd] at hprod
  simpa only [zero_add, MvPolynomial.algebraMap_eq] using (isHomogeneous_C (Fin 10) (P.coeff s)).mul hprod

private theorem hessian_A10_eq_zero_n1 [CharZero K] {g : Fin 4 → K} (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {i : Fin 5} (hi : i ∈ S1N1) {k : Fin 10}
    (hdeg : (aeval (A10Poly g i) P).degreeOf k ≤ 1) :
    ∑ a : Fin 10, ∑ b : Fin 10,
      C (A10Mat g i (e10 k) a * A10Mat g i (e10 k) b) * pderiv a (pderiv b P) = 0 := by
  have h2' : pderiv k (pderiv k (aeval (A10Poly g i) P)) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one hdeg
  rw [A10Poly, pderiv_aeval_linPoly10, map_sum] at h2'
  have hterm (a : Fin 10) :
      pderiv k (C (A10Mat g i (e10 k) a) * aeval (linPoly10 (A10Mat g i)) (pderiv a P)) =
      ∑ b : Fin 10, C (A10Mat g i (e10 k) a * A10Mat g i (e10 k) b) *
        aeval (A10Poly g i) (pderiv b (pderiv a P)) := by
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_aeval_linPoly10, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [A10Poly, map_mul]; ring
  simp_rw [hterm] at h2'
  have hpull := congrArg (aeval (A10InvPoly g i)) h2'
  rw [map_zero, map_sum] at hpull
  have hpull_eq : ∑ a : Fin 10, ∑ b : Fin 10,
      C (A10Mat g i (e10 k) a * A10Mat g i (e10 k) b) * pderiv b (pderiv a P) = 0 := by
    refine Eq.trans ?_ hpull
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul (aeval (A10InvPoly g i)), aeval_C, MvPolynomial.algebraMap_eq,
      aeval_A10InvPoly_A10Poly_n1 hg1 h0 h2 h3 hi]
  refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [pderiv_comm_s1b a b]).trans hpull_eq

private theorem hessian_T10_eq_zero_n1 [CharZero K] {g : Fin 4 → K} (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) {k : Fin 10}
    (hdeg : (aeval (T10Poly g i j) P).degreeOf k ≤ 1) :
    ∑ a : Fin 10, ∑ b : Fin 10,
      C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv a (pderiv b P) = 0 := by
  have h2' : pderiv k (pderiv k (aeval (T10Poly g i j) P)) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one hdeg
  rw [T10Poly, pderiv_aeval_linPoly10, map_sum] at h2'
  have hterm (a : Fin 10) :
      pderiv k (C (T10 g i j (e10 k) a) * aeval (linPoly10 (T10 g i j)) (pderiv a P)) =
      ∑ b : Fin 10, C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) *
        aeval (T10Poly g i j) (pderiv b (pderiv a P)) := by
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_aeval_linPoly10, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [T10Poly, map_mul]; ring
  simp_rw [hterm] at h2'
  have hpull := congrArg (aeval (T10Poly g j i)) h2'
  rw [map_zero, map_sum] at hpull
  have hpull_eq : ∑ a : Fin 10, ∑ b : Fin 10,
      C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv b (pderiv a P) = 0 := by
    refine Eq.trans ?_ hpull
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul (aeval (T10Poly g j i)), aeval_C, MvPolynomial.algebraMap_eq,
      aeval_T10Poly_inv_n1 hg1 h0 h2 h3 hi hj]
  refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [pderiv_comm_s1b a b]).trans hpull_eq

private theorem pderiv_eq_zero_iff_deg0 [CharZero K] {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {a : σ} : pderiv a P = 0 ↔ P.degreeOf a = 0 := by
  constructor
  · intro h0
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    by_contra hpos
    have hge : 1 ≤ s a := by omega
    let t : σ →₀ ℕ := s - Finsupp.single a 1
    have hts : t + Finsupp.single a 1 = s := by
      ext r; dsimp only [t]; by_cases hr : r = a
      · subst hr; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [hr]
    have hc := congrArg (fun F : MvPolynomial σ K ↦ F.coeff t) h0
    change (pderiv a P).coeff t = 0 at hc
    rw [coeff_pderiv, hts] at hc
    have ht1 : ((t a : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (t a)
    exact mul_ne_zero (mem_support_iff.mp hs) ht1 hc
  · intro h0; exact pderiv_eq_zero_of_degreeOf_eq_zero h0

private theorem sum_eq_add_fin10 {M : Type*} [AddCommMonoid M] (f : Fin 10 → M)
    {a b : Fin 10} (hab : a ≠ b) (h0 : ∀ r : Fin 10, r ≠ a → r ≠ b → f r = 0) :
    ∑ r : Fin 10, f r = f a + f b := by
  have hsub : ({a, b} : Finset (Fin 10)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_pair hab
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact h0 r hr.1 hr.2

set_option maxHeartbeats 1200000 in
private theorem false_of_A2_eq_zero_n1 [CharZero K] {g : Fin 4 → K}
    (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K}
    (hP_ne : P ≠ 0) (hMA : ∀ a : Fin 10, P.degreeOf a ≤ 1)
    {c : Fin 5 → K}
    (hA2_0 : aeval (A10Poly g 2) P = 0)
    (hA_MA : ∀ {i : Fin 5}, i ∈ S1N1 → ∀ k : Fin 10, (aeval (A10Poly g i) P).degreeOf k ≤ 1)
    (hTsemi : ∀ {i j : Fin 5}, j ∈ S1N1 → aeval (T10Poly g i j) P = C (c i / c j) * P)
    (hTMA : ∀ {i j : Fin 5}, j ∈ S1N1 → ∀ k : Fin 10, (aeval (T10Poly g i j) P).degreeOf k ≤ 1) :
    False := by
  have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
  have hdiag (a : Fin 10) : pderiv a (pderiv a P) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA a)
  have hA_hess2 {i : Fin 5} (hi : i ∈ S1N1) {k a b : Fin 10} (hab : a ≠ b) {ca cb : K}
      (hca : ca ≠ 0) (hcb : cb ≠ 0)
      (hcol : ∀ r : Fin 10, A10Mat g i (e10 k) r = if r = a then ca else if r = b then cb else 0) :
      pderiv a (pderiv b P) = 0 := by
    have h := hessian_A10_eq_zero_n1 hg1 h0 h2 h3 hi (hA_MA hi k)
    have hinner (r : Fin 10) :
        ∑ s : Fin 10, C (A10Mat g i (e10 k) r * A10Mat g i (e10 k) s) * pderiv r (pderiv s P) =
          C (A10Mat g i (e10 k) r * ca) * pderiv r (pderiv a P) +
          C (A10Mat g i (e10 k) r * cb) * pderiv r (pderiv b P) := by
      rw [sum_eq_add_fin10 _ hab fun s hsa hsb ↦ by
        rw [hcol s, ite_eq_right hsa, ite_eq_right hsb, mul_zero, map_zero, zero_mul]]
      rw [hcol a, ite_eq_left rfl, hcol b, ite_eq_right hab.symm, ite_eq_left rfl]
    simp_rw [hinner] at h
    rw [sum_eq_add_fin10 _ hab fun r hra hrb ↦ by
      simp only [hcol r, ite_eq_right hra, ite_eq_right hrb, zero_mul, map_zero, add_zero]] at h
    rw [hcol a, ite_eq_left rfl, hcol b, ite_eq_right hab.symm, ite_eq_left rfl,
      hdiag a, hdiag b, mul_zero, mul_zero, zero_add, add_zero, pderiv_comm_s1b b a] at h
    have hne : C (2 * (ca * cb)) ≠ (0 : MvPolynomial (Fin 10) K) :=
      mt C_eq_zero.mp (mul_ne_zero two_ne_zero (mul_ne_zero hca hcb))
    have hcomb : C (2 * (ca * cb)) * pderiv a (pderiv b P) = 0 := by
      rw [map_mul, map_mul, map_ofNat]
      have hc : (C (ca * cb) : MvPolynomial (Fin 10) K) = C ca * C cb := map_mul _ _ _
      have hc' : (C (cb * ca) : MvPolynomial (Fin 10) K) = C ca * C cb := by rw [mul_comm, map_mul]
      rw [hc, hc'] at h; linear_combination h
    exact (mul_eq_zero.mp hcomb).resolve_left hne
  have hT_hess2 {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) {k a b : Fin 10} (hab : a ≠ b)
      {ca cb : K} (hca : ca ≠ 0) (hcb : cb ≠ 0)
      (hcol : ∀ r : Fin 10, T10 g i j (e10 k) r = if r = a then ca else if r = b then cb else 0) :
      pderiv a (pderiv b P) = 0 := by
    have h := hessian_T10_eq_zero_n1 hg1 h0 h2 h3 hi hj (hTMA hj k)
    have hinner (r : Fin 10) :
        ∑ s : Fin 10, C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) =
          C (T10 g i j (e10 k) r * ca) * pderiv r (pderiv a P) +
          C (T10 g i j (e10 k) r * cb) * pderiv r (pderiv b P) := by
      rw [sum_eq_add_fin10 _ hab fun s hsa hsb ↦ by
        rw [hcol s, ite_eq_right hsa, ite_eq_right hsb, mul_zero, map_zero, zero_mul]]
      rw [hcol a, ite_eq_left rfl, hcol b, ite_eq_right hab.symm, ite_eq_left rfl]
    simp_rw [hinner] at h
    rw [sum_eq_add_fin10 _ hab fun r hra hrb ↦ by
      simp only [hcol r, ite_eq_right hra, ite_eq_right hrb, zero_mul, map_zero, add_zero]] at h
    rw [hcol a, ite_eq_left rfl, hcol b, ite_eq_right hab.symm, ite_eq_left rfl,
      hdiag a, hdiag b, mul_zero, mul_zero, zero_add, add_zero, pderiv_comm_s1b b a] at h
    have hne : C (2 * (ca * cb)) ≠ (0 : MvPolynomial (Fin 10) K) := by
      rw [ne_eq, C_eq_zero]; exact mul_ne_zero two_ne_zero (mul_ne_zero hca hcb)
    have hcomb : C (2 * (ca * cb)) * pderiv a (pderiv b P) = 0 := by
      rw [map_mul, map_mul, map_ofNat]
      have hc : (C (ca * cb) : MvPolynomial (Fin 10) K) = C ca * C cb := map_mul _ _ _
      have hc' : (C (cb * ca) : MvPolynomial (Fin 10) K) = C ca * C cb := by rw [mul_comm, map_mul]
      rw [hc, hc'] at h; linear_combination h
    exact (mul_eq_zero.mp hcomb).resolve_left hne
  have hA_hess3 {i : Fin 5} (hi : i ∈ S1N1) {k a b m : Fin 10}
      (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {ca cb cm : K}
      (hcol : ∀ r : Fin 10, A10Mat g i (e10 k) r =
        if r = a then ca else if r = b then cb else if r = m then cm else 0) :
      C (ca * cb) * pderiv a (pderiv b P) + C (ca * cm) * pderiv a (pderiv m P) +
        C (cb * cm) * pderiv b (pderiv m P) = 0 := by
    have h := hessian_A10_eq_zero_n1 hg1 h0 h2 h3 hi (hA_MA hi k)
    have hsum3 (f : Fin 10 → MvPolynomial (Fin 10) K) (h0f : ∀ r, r ≠ a → r ≠ b → r ≠ m → f r = 0) :
        ∑ r : Fin 10, f r = f a + f b + f m := by
      have hsub : ({a, b, m} : Finset (Fin 10)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [hab, ham]), Finset.sum_pair hbm]; ring
      · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        exact h0f r hr.1 hr.2.1 hr.2.2
    have hinner (r : Fin 10) :
        ∑ s : Fin 10, C (A10Mat g i (e10 k) r * A10Mat g i (e10 k) s) * pderiv r (pderiv s P) =
          C (A10Mat g i (e10 k) r * ca) * pderiv r (pderiv a P) +
          C (A10Mat g i (e10 k) r * cb) * pderiv r (pderiv b P) +
          C (A10Mat g i (e10 k) r * cm) * pderiv r (pderiv m P) := by
      rw [hsum3 _ fun s hsa hsb hsm ↦ by
        rw [hcol s, ite_eq_right hsa, ite_eq_right hsb, ite_eq_right hsm, mul_zero, map_zero, zero_mul]]
      rw [hcol a, ite_eq_left rfl, hcol b, ite_eq_right hab.symm, ite_eq_left rfl,
        hcol m, ite_eq_right ham.symm, ite_eq_right hbm.symm, ite_eq_left rfl]
    simp_rw [hinner] at h
    rw [hsum3 _ fun r hra hrb hrm ↦ by
      rw [hcol r, ite_eq_right hra, ite_eq_right hrb, ite_eq_right hrm]
      simp only [zero_mul, map_zero, add_zero]] at h
    rw [hcol a, ite_eq_left rfl, hcol b, ite_eq_right hab.symm, ite_eq_left rfl,
      hcol m, ite_eq_right ham.symm, ite_eq_right hbm.symm, ite_eq_left rfl,
      hdiag a, hdiag b, hdiag m, pderiv_comm_s1b b a, pderiv_comm_s1b m a, pderiv_comm_s1b m b] at h
    have h2ne : C (2 : K) ≠ (0 : MvPolynomial (Fin 10) K) := by rw [ne_eq, C_eq_zero]; exact two_ne_zero
    refine (mul_eq_zero.mp ?_).resolve_left h2ne
    have hba : (C (cb * ca) : MvPolynomial (Fin 10) K) = C (ca * cb) := by rw [mul_comm]
    have hma : (C (cm * ca) : MvPolynomial (Fin 10) K) = C (ca * cm) := by rw [mul_comm]
    have hmb : (C (cm * cb) : MvPolynomial (Fin 10) K) = C (cb * cm) := by rw [mul_comm]
    rw [hba, hma, hmb] at h
    rw [map_ofNat]; linear_combination h
  have hH26 : pderiv 2 (pderiv 6 P) = 0 :=
    hA_hess2 hS0 (k := 6) (by decide) one_ne_zero h3 fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
  have hH47 : pderiv 4 (pderiv 7 P) = 0 :=
    hA_hess2 hS3 (k := 6) (by decide) one_ne_zero h3 fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
  have hH29 : pderiv 2 (pderiv 9 P) = 0 :=
    hT_hess2 hS0 hS4 (k := 0) (by decide)
      (neg_ne_zero.mpr (div_ne_zero h0 h3)) (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 h0) h3))
      fun r ↦ by (fin_cases r <;> simp [T10, A10Mat, A10MatInv, e10, hg1] <;> field_simp [h3]); ring
  have hH49 : pderiv 4 (pderiv 9 P) = 0 :=
    hT_hess2 hS0 hS4 (k := 1) (by decide)
      (neg_ne_zero.mpr (div_ne_zero h0 h3)) (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero h0 h2) h3))
      fun r ↦ by (fin_cases r <;> simp [T10, A10Mat, A10MatInv, e10, hg1] <;> field_simp [h3]); ring
  have hH69 : pderiv 6 (pderiv 9 P) = 0 := by
    have h := hA_hess3 hS3 (k := 3) (a := 2) (b := 6) (m := 9) (by decide) (by decide) (by decide)
      (ca := 1) (cb := g 3) (cm := g 0) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    simp only [hH26, hH29, mul_zero, zero_add] at h
    have hne : C (g 3 * g 0) ≠ (0 : MvPolynomial (Fin 10) K) := by
      rw [ne_eq, C_eq_zero]; exact mul_ne_zero h3 h0
    exact (mul_eq_zero.mp h).resolve_left hne
  have hH79 : pderiv 7 (pderiv 9 P) = 0 := by
    have h := hA_hess3 hS0 (k := 8) (a := 4) (b := 7) (m := 9) (by decide) (by decide) (by decide)
      (ca := 1) (cb := g 3) (cm := g 2) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    simp only [hH47, hH49, mul_zero, zero_add] at h
    have hne : C (g 3 * g 2) ≠ (0 : MvPolynomial (Fin 10) K) := by
      rw [ne_eq, C_eq_zero]; exact mul_ne_zero h3 h2
    exact (mul_eq_zero.mp h).resolve_left hne
  -- From `hA2_0` + `H_{6,9} = H_{7,9} = 0`, extract `pderiv 9 P = 0`!
  have hp9 : pderiv 9 P = 0 := by
    have hdeg6 : (pderiv 9 P).degreeOf 6 = 0 := pderiv_eq_zero_iff_deg0.mp hH69
    have hdeg7 : (pderiv 9 P).degreeOf 7 = 0 := pderiv_eq_zero_iff_deg0.mp hH79
    have hdeg9 : (pderiv 9 P).degreeOf 9 = 0 := pderiv_eq_zero_iff_deg0.mp (hdiag 9)
    refine MvPolynomial.funext fun w ↦ ?_
    rw [map_zero]
    let x : Fin 10 → K := ![w 0, 0, w 1, w 2, 0, w 3, w 4,
      (w 8 - g 0 * w 1 - g 3 * w 5) / g 2, (w 9 - g 0 * w 2 - g 3 * w 5) / g 2, w 5]
    let x1 : Fin 10 → K := ![w 0, 0, w 1, w 2, 0, w 3, w 4,
      (w 8 - g 0 * w 1 - g 3 * w 5) / g 2, (w 9 + 1 - g 0 * w 2 - g 3 * w 5) / g 2, w 5]
    have hAx_eq : A10Mat g 2 x1 = update (A10Mat g 2 x) 9 (A10Mat g 2 x 9 + 1) := by
      funext k; (fin_cases k <;> simp [A10Mat, x, x1, hg1, update]); field_simp [h2]; ring
    have hev0 : eval (A10Mat g 2 x) P = 0 := by
      have := congrArg (MvPolynomial.eval x) hA2_0
      rwa [map_zero, eval_A10Poly_n1] at this
    have hev1 : eval (A10Mat g 2 x1) P = 0 := by
      have := congrArg (MvPolynomial.eval x1) hA2_0
      rwa [map_zero, eval_A10Poly_n1] at this
    have hdiff_pd : eval (A10Mat g 2 x) (pderiv 9 P) = 0 := by
      have hdec := eq_killVarBT_add_X_mul_pderiv (hMA 9)
      have h0' := congrArg (MvPolynomial.eval (A10Mat g 2 x)) hdec
      have h1' := congrArg (MvPolynomial.eval (A10Mat g 2 x1)) hdec
      rw [hev0, map_add, map_mul, eval_X, eval_killVarBT] at h0'
      rw [hev1, hAx_eq, map_add, map_mul, eval_X, update_self, eval_killVarBT, update_idem] at h1'
      have hpd_upd : eval (update (A10Mat g 2 x) 9 (A10Mat g 2 x 9 + 1)) (pderiv 9 P) =
          eval (A10Mat g 2 x) (pderiv 9 P) := by
        have hk9 : killVarBT (9 : Fin 10) (pderiv 9 P) = pderiv 9 P := by
          ext s; rw [coeff_killVarBT]; split_ifs with hs
          · rfl
          · by_contra hne
            have := monomial_le_degreeOf 9 (mem_support_iff.mpr (Ne.symm hne)); omega
        rw [← hk9, eval_killVarBT, eval_killVarBT, update_idem]
      rw [hpd_upd] at h1'
      linear_combination -h1' + h0'
    have hagree : eval w (pderiv 9 P) = eval (A10Mat g 2 x) (pderiv 9 P) := by
      rw [(pderiv 9 P).as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun k hk ↦ ?_
      have hk6 : k ≠ 6 := fun h ↦ by
        subst h; have := monomial_le_degreeOf 6 hs; have := Finsupp.mem_support_iff.mp hk; omega
      have hk7 : k ≠ 7 := fun h ↦ by
        subst h; have := monomial_le_degreeOf 7 hs; have := Finsupp.mem_support_iff.mp hk; omega
      congr 1
      fin_cases k <;> first | exact absurd rfl hk6 | exact absurd rfl hk7 |
        (simp [A10Mat, x, hg1]; try (field_simp [h2]; ring))
    rw [hagree, hdiff_pd]
  have hT_pd {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) {k : Fin 10} (hpk : pderiv k P = 0) :
      ∑ a : Fin 10, C (T10 g i j (e10 k) a) * pderiv a P = 0 := by
    have h1 := congrArg (pderiv k) (hTsemi (i := i) (j := j) hj)
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hpk, mul_zero,
      T10Poly, pderiv_aeval_linPoly10] at h1
    have hpull := congrArg (aeval (T10Poly g j i)) h1
    rw [map_zero, map_sum] at hpull
    refine Eq.trans ?_ hpull
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul (aeval (T10Poly g j i)), aeval_C, MvPolynomial.algebraMap_eq]
    change C (T10 g i j (e10 k) a) * pderiv a P =
      C (T10 g i j (e10 k) a) * aeval (T10Poly g j i) (aeval (T10Poly g i j) (pderiv a P))
    rw [aeval_T10Poly_inv_n1 hg1 h0 h2 h3 hi hj]
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  have hC_cancel {α : K} (hα : α ≠ 0) {F : MvPolynomial (Fin 10) K} (h : C α * F = 0) : F = 0 :=
    (mul_eq_zero.mp h).resolve_left (mt C_eq_zero.mp hα)
  have hp6 : pderiv 6 P = 0 := by
    have h := hT_pd hS4 hS0 hp9
    rw [Fin.sum_univ_def, hfr10] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    dsimp [T10, A10Mat, A10MatInv, e10] at h
    simp only [hg1, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_div, map_zero] at h
    exact hC_cancel (mul_ne_zero h3 (div_ne_zero one_ne_zero h0)) h
  have hp2 : pderiv 2 P = 0 := by
    have h := hT_pd hS4 hS3 hp6
    rw [Fin.sum_univ_def, hfr10] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    dsimp [T10, A10Mat, A10MatInv, e10] at h
    simp only [hg1, hp6, hp9, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_div, map_zero] at h
    exact hC_cancel (div_ne_zero one_ne_zero h2) h
  have hp8 : pderiv 8 P = 0 := by
    have h := hT_pd hS0 hS3 hp6
    rw [Fin.sum_univ_def, hfr10] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    dsimp [T10, A10Mat, A10MatInv, e10] at h
    simp only [hg1, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_div, map_zero] at h
    exact hC_cancel (mul_ne_zero h0 (div_ne_zero one_ne_zero h2)) h
  have hp5 : pderiv 5 P = 0 := by
    have h := hT_pd hS0 hS3 hp9
    rw [Fin.sum_univ_def, hfr10] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    dsimp [T10, A10Mat, A10MatInv, e10] at h
    simp only [hg1, hp8, hp9, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_div, map_zero] at h
    exact hC_cancel (div_ne_zero one_ne_zero h3) h
  have hp0 : pderiv 0 P = 0 := by
    have h := hT_pd hS4 hS0 hp2
    rw [Fin.sum_univ_def, hfr10] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    dsimp [T10, A10Mat, A10MatInv, e10] at h
    simp only [hg1, hp6, mul_zero, mul_one, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, zero_div, map_zero] at h
    have h0c : g 0 * (-g 3 / g 0) + g 3 = 0 := by field_simp [h0]; ring
    rw [h0c, map_zero, zero_mul, add_zero] at h
    exact hC_cancel (div_ne_zero (neg_ne_zero.mpr h3) h0) h
  have hp7 : pderiv 7 P = 0 := by
    have h := hT_pd hS4 hS0 hp6
    rw [Fin.sum_univ_def, hfr10] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    dsimp [T10, A10Mat, A10MatInv, e10] at h
    simp only [hg1, hp0, hp6, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_div, map_zero] at h
    exact hC_cancel (mul_ne_zero h0 (div_ne_zero one_ne_zero h0)) h
  have hp4 : pderiv 4 P = 0 := by
    have h := hT_pd hS4 hS3 hp0
    rw [Fin.sum_univ_def, hfr10] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    dsimp [T10, A10Mat, A10MatInv, e10] at h
    simp only [hg1, hp0, hp2, hp6, hp7, hp9, mul_zero, mul_one, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, zero_div, map_zero] at h
    exact hC_cancel (div_ne_zero (neg_ne_zero.mpr h0) h2) h
  have hp1 : pderiv 1 P = 0 := by
    have h := hT_pd hS0 hS3 hp0
    rw [Fin.sum_univ_def, hfr10] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    dsimp [T10, A10Mat, A10MatInv, e10] at h
    simp only [hg1, hp6, hp8, mul_zero, mul_one, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, zero_div, map_zero] at h
    exact hC_cancel (div_ne_zero (neg_ne_zero.mpr h0) h2) h
  have hp3 : pderiv 3 P = 0 := by
    have h := hT_pd hS0 hS3 hp5
    rw [Fin.sum_univ_def, hfr10] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    dsimp [T10, A10Mat, A10MatInv, e10] at h
    simp only [hg1, hp4, hp5, hp7, hp8, hp9, mul_zero, mul_one, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, zero_div, map_zero] at h
    exact hC_cancel (div_ne_zero (neg_ne_zero.mpr h3) h2) h
  have hp_all (k : Fin 10) : P.degreeOf k = 0 := pderiv_eq_zero_iff_deg0.mp (by
    fin_cases k <;> assumption)
  have hP_const : P = C (P.coeff 0) := by
    ext s
    rw [coeff_C]
    by_cases hs : s = 0
    · subst hs; simp
    · rw [ite_eq_right (Ne.symm hs)]
      by_contra hne
      obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hs
      have := monomial_le_degreeOf k (mem_support_iff.mpr hne)
      rw [hp_all k] at this
      exact Finsupp.mem_support_iff.mp hk (by omega)
  rw [hP_const, aeval_C, MvPolynomial.algebraMap_eq] at hA2_0
  rw [hP_const, hA2_0] at hP_ne
  exact hP_ne rfl

set_option maxHeartbeats 1600000 in
/-- **Complete Multiaffine `Γ`-Semi-Invariant Classification for `n₀ = 1` (`d = 0` or `P_1` ONLY!):**
zero degree `≥ 2` solutions for ALL `g` with `g 1 = 0`, `g 0, g 2, g 3 ≠ 0` (even when `g 0 = g 2 = g 3`!). -/
theorem multiaffine_gamma_semiInv_classify_n1 [CharZero K] {g : Fin 4 → K}
    (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {d : ℕ}
    (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ a : Fin 10, P.degreeOf a ≤ 1)
    {c : Fin 5 → K} (hc0 : c 0 ≠ 0) (hc3 : c 3 ≠ 0) (hc4 : c 4 ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * aeval (A10Poly g 0) P) :
    (d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨
    (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) := by
  have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
  have hcS : ∀ i ∈ S1N1, c i ≠ 0 := fun i hi ↦ by
    rw [mem_S1N1_iff] at hi; rcases hi with rfl | rfl | rfl <;> assumption
  set Q := aeval (A10Poly g 0) P with hQ_def
  have hQ_ne : Q ≠ 0 := by
    intro h0Q; apply hP_ne
    rw [← aeval_A10InvPoly_A10Poly_n1 hg1 h0 h2 h3 hS0 P, ← hQ_def, h0Q, map_zero]
  have hQhom : Q.IsHomogeneous d := aeval_linPoly10_isHomogeneous_n1 (A10Mat g 0) hPhom
  have hTsemi {i j : Fin 5} (hj : j ∈ S1N1) : aeval (T10Poly g i j) P = C (c i / c j) * P := by
    rw [aeval_T10Poly_eq_comp_n1, hsemi i]
    have h0j : Q = C (c j)⁻¹ * aeval (A10Poly g j) P := by
      rw [hsemi j, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hcS j hj), map_one, one_mul]
    rw [h0j, ← mul_assoc, ← map_mul, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
      aeval_A10InvPoly_A10Poly_n1 hg1 h0 h2 h3 hj, div_eq_mul_inv]
  have hTMA {i j : Fin 5} (hj : j ∈ S1N1) (k : Fin 10) : (aeval (T10Poly g i j) P).degreeOf k ≤ 1 := by
    rw [hTsemi hj]
    exact (degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA k)
  -- First prove `Q` is multiaffine in ALL 10 variables `x 0..x 9` (using `i ∈ {0, 3, 4}` + `k = 4` on `A_0`)!
  have hQ_MA : ∀ k : Fin 10, Q.degreeOf k ≤ 1 := by
    have hQ_col {i : Fin 5} (hi : i ∈ S1N1) {k a : Fin 10} {coeff : K}
        (hcol : ∀ r : Fin 10, A10Mat g i (e10 k) r = if r = a then coeff else 0) :
        Q.degreeOf k ≤ 1 := by
      have hQi : Q = C (c i)⁻¹ * aeval (A10Poly g i) P := by
        rw [hsemi i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hcS i hi), map_one, one_mul]
      have hpd (F : MvPolynomial (Fin 10) K) :
          pderiv k (aeval (A10Poly g i) F) = C coeff * aeval (A10Poly g i) (pderiv a F) := by
        rw [A10Poly, pderiv_aeval_linPoly10, Finset.sum_eq_single a]
        · rw [hcol a, ite_eq_left rfl]
        · intro r _ hra; rw [hcol r, ite_eq_right hra, map_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      have h2' : pderiv k (pderiv k Q) = 0 := by
        rw [hQi, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
          hpd P, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
          Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
          hpd _, pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA a), map_zero, mul_zero, mul_zero, mul_zero]
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun s hs ↦ ?_
      by_contra hgt
      let t₀ : Fin 10 →₀ ℕ := s - Finsupp.single k 2
      have hadd : t₀ + Finsupp.single k 1 + Finsupp.single k 1 = s := by
        ext r; dsimp only [t₀]; by_cases hr : r = k
        · subst hr; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hr]
      have hc := congrArg (fun F : MvPolynomial (Fin 10) K ↦ F.coeff t₀) h2'
      change (pderiv k (pderiv k Q)).coeff t₀ = 0 at hc
      rw [coeff_pderiv, coeff_pderiv, hadd] at hc
      have h1' : ((((t₀ + Finsupp.single k (1 : ℕ) : Fin 10 →₀ ℕ) k : ℕ) : K) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero ((t₀ + Finsupp.single k (1 : ℕ) : Fin 10 →₀ ℕ) k)
      have h2'' : ((t₀ k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (t₀ k)
      exact mul_ne_zero (mul_ne_zero (mem_support_iff.mp hs) h1') h2'' hc
    intro k
    fin_cases k
    · exact hQ_col hS0 (a := 6) (coeff := g 0) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    · exact hQ_col hS0 (a := 7) (coeff := g 0) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    · exact hQ_col hS0 (a := 8) (coeff := g 0) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    · exact hQ_col hS0 (a := 9) (coeff := g 0) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    · exact hQ_col hS0 (a := 0) (coeff := 1) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    · exact hQ_col hS3 (a := 7) (coeff := g 2) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    · exact hQ_col hS4 (a := 7) (coeff := g 3) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    · exact hQ_col hS3 (a := 8) (coeff := g 2) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    · exact hQ_col hS4 (a := 8) (coeff := g 3) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    · exact hQ_col hS3 (a := 9) (coeff := g 3) fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
  -- Helper: from `pderiv 4 Q = pderiv 5 Q = pderiv 6 Q = 0`, prove `d ≤ 1` and `P = C α` or `C α * P1Poly g`!
  have h_from_456 (hp4 : pderiv 4 Q = 0) (hp5 : pderiv 5 Q = 0) (hp6 : pderiv 6 Q = 0) :
      (d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨
      (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) := by
    let M03 (x : Fin 10 → K) : Fin 10 → K := A10MatInv g 0 (A10Mat g 3 x)
    let M30 (x : Fin 10 → K) : Fin 10 → K := A10MatInv g 3 (A10Mat g 0 x)
    let M40 (x : Fin 10 → K) : Fin 10 → K := A10MatInv g 4 (A10Mat g 0 x)
    have hM_semi (i j : Fin 5) (hi : i ∈ S1N1) (hj : j ∈ S1N1) :
        aeval (linPoly10 (fun x ↦ A10MatInv g i (A10Mat g j x))) Q = C (c j / c i) * Q := by
      have hcomp : aeval (linPoly10 (fun x ↦ A10MatInv g i (A10Mat g j x))) Q =
          aeval (A10Poly g j) (aeval (A10InvPoly g i) Q) := by
        refine MvPolynomial.funext fun x ↦ ?_
        have hlin_M (y : Fin 10 → K) (a : Fin 10) :
            ∑ k : Fin 10, A10MatInv g i (A10Mat g j (e10 k)) a * y k =
              A10MatInv g i (A10Mat g j y) a := by
          have h1 (k : Fin 10) : A10MatInv g i (A10Mat g j (e10 k)) a * y k =
              ∑ r : Fin 10, A10MatInv g i (e10 r) a * (A10Mat g j (e10 k) r * y k) := by
            rw [← A10MatInv_lin_n1 g i (A10Mat g j (e10 k)) a, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          have h2 (r : Fin 10) : ∑ k : Fin 10, A10MatInv g i (e10 r) a * (A10Mat g j (e10 k) r * y k) =
              A10MatInv g i (e10 r) a * A10Mat g j y r := by
            rw [← Finset.mul_sum, A10Mat_lin_n1 g j y r]
          simp_rw [h2]; exact A10MatInv_lin_n1 g i (A10Mat g j y) a
        rw [eval_linPoly10_n1 _ hlin_M]
        conv_rhs => rw [eval_A10Poly_n1, eval_A10InvPoly_n1]
      rw [hcomp]
      have hQi : Q = C (c i)⁻¹ * aeval (A10Poly g i) P := by
        rw [hsemi i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hcS i hi), map_one, one_mul]
      conv_lhs => rw [hQi]
      rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq,
        aeval_A10InvPoly_A10Poly_n1 hg1 h0 h2 h3 hi, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
        hsemi j, ← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (c j)]
    have hM_pd (i j : Fin 5) (hi : i ∈ S1N1) (hj : j ∈ S1N1) (k : Fin 10) (hpk : pderiv k Q = 0) :
        ∑ a : Fin 10, C (A10MatInv g i (A10Mat g j (e10 k)) a) * pderiv a Q = 0 := by
      have h1 := congrArg (pderiv k) (hM_semi i j hi hj)
      rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hpk, mul_zero,
        pderiv_aeval_linPoly10] at h1
      have hpull := congrArg (aeval (linPoly10 (fun x ↦ A10MatInv g j (A10Mat g i x)))) h1
      rw [map_zero, map_sum] at hpull
      have hinv (F : MvPolynomial (Fin 10) K) :
          aeval (linPoly10 (fun x ↦ A10MatInv g j (A10Mat g i x)))
            (aeval (linPoly10 (fun x ↦ A10MatInv g i (A10Mat g j x))) F) = F := by
        refine MvPolynomial.funext fun x ↦ ?_
        have hlin1 (y : Fin 10 → K) (a : Fin 10) :
            ∑ r : Fin 10, A10MatInv g j (A10Mat g i (e10 r)) a * y r =
              A10MatInv g j (A10Mat g i y) a := by
          have hs (r : Fin 10) : A10MatInv g j (A10Mat g i (e10 r)) a * y r =
              ∑ s : Fin 10, A10MatInv g j (e10 s) a * (A10Mat g i (e10 r) s * y r) := by
            rw [← A10MatInv_lin_n1 g j (A10Mat g i (e10 r)) a, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
          simp_rw [hs]; rw [Finset.sum_comm]
          have hs2 (s : Fin 10) : ∑ r : Fin 10, A10MatInv g j (e10 s) a * (A10Mat g i (e10 r) s * y r) =
              A10MatInv g j (e10 s) a * A10Mat g i y s := by
            rw [← Finset.mul_sum, A10Mat_lin_n1 g i y s]
          simp_rw [hs2]; exact A10MatInv_lin_n1 g j (A10Mat g i y) a
        have hlin2 (y : Fin 10 → K) (a : Fin 10) :
            ∑ r : Fin 10, A10MatInv g i (A10Mat g j (e10 r)) a * y r =
              A10MatInv g i (A10Mat g j y) a := by
          have hs (r : Fin 10) : A10MatInv g i (A10Mat g j (e10 r)) a * y r =
              ∑ s : Fin 10, A10MatInv g i (e10 s) a * (A10Mat g j (e10 r) s * y r) := by
            rw [← A10MatInv_lin_n1 g i (A10Mat g j (e10 r)) a, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
          simp_rw [hs]; rw [Finset.sum_comm]
          have hs2 (s : Fin 10) : ∑ r : Fin 10, A10MatInv g i (e10 s) a * (A10Mat g j (e10 r) s * y r) =
              A10MatInv g i (e10 s) a * A10Mat g j y s := by
            rw [← Finset.mul_sum, A10Mat_lin_n1 g j y s]
          simp_rw [hs2]; exact A10MatInv_lin_n1 g i (A10Mat g j y) a
        rw [eval_linPoly10_n1 _ hlin1, eval_linPoly10_n1 _ hlin2,
          A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hj, A10MatInv_A10Mat_n1 hg1 h0 h2 h3 hi]
      refine Eq.trans ?_ hpull
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul (aeval (linPoly10 _)), aeval_C, MvPolynomial.algebraMap_eq, hinv]
    have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    -- 6 clean PDE equations on `Q`!
    have hp1 : pderiv 1 Q = 0 := by
      have h := hM_pd 0 3 hS0 hS3 5 hp5
      rw [Fin.sum_univ_def, hfr10] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      dsimp [A10MatInv, A10Mat, e10] at h
      simp only [hg1, mul_zero, mul_one, zero_mul, add_zero, zero_add,
        sub_zero, zero_div, map_zero] at h
      have hne : C (g 2 / g 0) ≠ (0 : MvPolynomial (Fin 10) K) := mt C_eq_zero.mp (div_ne_zero h2 h0)
      exact (mul_eq_zero.mp (by linear_combination h)).resolve_left hne
    have hp7 : pderiv 7 Q = C (g 2 / g 0) * pderiv 2 Q := by
      have h := hM_pd 0 3 hS0 hS3 4 hp4
      rw [Fin.sum_univ_def, hfr10] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      dsimp [A10MatInv, A10Mat, e10] at h
      simp only [hg1, hp1, mul_zero, mul_one, zero_mul, add_zero, zero_add,
        sub_zero, zero_sub, zero_div, map_zero, one_mul] at h
      rw [neg_div, map_neg] at h
      linear_combination h
    have hp8 : pderiv 8 Q = C (g 2 / g 0) * pderiv 3 Q := by
      have h := hM_pd 0 3 hS0 hS3 6 hp6
      rw [Fin.sum_univ_def, hfr10] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      dsimp [A10MatInv, A10Mat, e10] at h
      simp only [hg1, hp1, mul_zero, mul_one, zero_mul, add_zero, zero_add,
        sub_zero, zero_sub, zero_div, map_zero, one_mul] at h
      rw [neg_div, map_neg] at h
      linear_combination h
    have hp0 : pderiv 0 Q = C (g 0 / g 2) * pderiv 2 Q := by
      have h := hM_pd 3 0 hS3 hS0 4 hp4
      rw [Fin.sum_univ_def, hfr10] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      dsimp [A10MatInv, A10Mat, e10] at h
      simp only [hg1, hp5, mul_zero, mul_one, zero_mul, add_zero, zero_add,
        sub_zero, zero_sub, zero_div, map_zero, one_mul] at h
      rw [neg_div, map_neg] at h
      linear_combination h
    have hp3 : pderiv 3 Q = C (g 0 / g 3) * pderiv 9 Q := by
      have h := hM_pd 3 0 hS3 hS0 6 hp6
      rw [Fin.sum_univ_def, hfr10] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      dsimp [A10MatInv, A10Mat, e10] at h
      simp only [hg1, hp1, sub_self, mul_zero, mul_one, zero_mul, add_zero, zero_add,
        sub_zero, zero_sub, zero_div, map_zero, one_mul] at h
      rw [neg_div, map_neg] at h
      linear_combination h
    have hp2 : pderiv 2 Q = C (g 0 * g 2 / g 3 ^ 2) * pderiv 9 Q := by
      have h := hM_pd 4 0 hS4 hS0 6 hp6
      rw [Fin.sum_univ_def, hfr10] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      dsimp [A10MatInv, A10Mat, e10] at h
      simp only [hg1, mul_zero, mul_one, zero_mul, add_zero, zero_add,
        sub_zero, zero_sub, zero_div, map_zero, one_mul] at h
      rw [hp3] at h
      have hc1 : (C ((g 3 - g 2) / g 3) : MvPolynomial (Fin 10) K) * C (g 0 / g 3) + C (-g 0 / g 3) =
          -C (g 0 * g 2 / g 3 ^ 2) := by
        rw [← map_mul, ← map_add, ← map_neg]; congr 1; field_simp [h3]; ring
      have hcomb : pderiv 2 Q + (C ((g 3 - g 2) / g 3) * C (g 0 / g 3) + C (-g 0 / g 3)) * pderiv 9 Q = 0 := by
        linear_combination h
      rw [hc1] at hcomb
      linear_combination hcomb
    -- Put all 10 ratios into `r : Fin 10 → K` (`r 9 = 1`):
    let r : Fin 10 → K := ![g 0 ^ 2 / g 3 ^ 2, 0, g 0 * g 2 / g 3 ^ 2, g 0 / g 3, 0, 0, 0,
      g 2 ^ 2 / g 3 ^ 2, g 2 / g 3, 1]
    have hgrad (k : Fin 10) : pderiv k Q = C (r k) * pderiv 9 Q := by
      fin_cases k
      · change pderiv 0 Q = C (r 0) * pderiv 9 Q; dsimp [r]
        rw [hp0, hp2, ← mul_assoc, ← map_mul]; congr 2; field_simp [h2, h3]
      · change pderiv 1 Q = C (r 1) * pderiv 9 Q; dsimp [r]; rw [hp1, map_zero, zero_mul]
      · change pderiv 2 Q = C (r 2) * pderiv 9 Q; dsimp [r]; exact hp2
      · change pderiv 3 Q = C (r 3) * pderiv 9 Q; dsimp [r]; exact hp3
      · change pderiv 4 Q = C (r 4) * pderiv 9 Q; dsimp [r]; rw [hp4, map_zero, zero_mul]
      · change pderiv 5 Q = C (r 5) * pderiv 9 Q; dsimp [r]; rw [hp5, map_zero, zero_mul]
      · change pderiv 6 Q = C (r 6) * pderiv 9 Q; dsimp [r]; rw [hp6, map_zero, zero_mul]
      · change pderiv 7 Q = C (r 7) * pderiv 9 Q; dsimp [r]
        rw [hp7, hp2, ← mul_assoc, ← map_mul]; congr 2; field_simp [h0, h3]
      · change pderiv 8 Q = C (r 8) * pderiv 9 Q; dsimp [r]
        rw [hp8, hp3, ← mul_assoc, ← map_mul]; congr 2; field_simp [h0, h3]
      · change pderiv 9 Q = C (r 9) * pderiv 9 Q; dsimp [r]; simp
    -- Shear coordinates `φ(x)_9 = x 9 - ∑_{j ≠ 9} r j * x j` so `R := aeval φ Q` depends ONLY on `X 9`!
    let Mφ (x : Fin 10 → K) : Fin 10 → K := fun a ↦
      if a = 9 then x 9 - ∑ j : Fin 10, if j = 9 then 0 else r j * x j else x a
    let Mψ (x : Fin 10 → K) : Fin 10 → K := fun a ↦
      if a = 9 then x 9 + ∑ j : Fin 10, if j = 9 then 0 else r j * x j else x a
    have hMφ_lin (x : Fin 10 → K) (a : Fin 10) : ∑ k : Fin 10, Mφ (e10 k) a * x k = Mφ x a := by
      rw [Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      fin_cases a <;> simp [Mφ, e10, Fin.sum_univ_def, hfr10]; ring
    have hMψ_lin (x : Fin 10 → K) (a : Fin 10) : ∑ k : Fin 10, Mψ (e10 k) a * x k = Mψ x a := by
      rw [Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      fin_cases a <;> simp [Mψ, e10, Fin.sum_univ_def, hfr10]; ring
    have hMφ_Mψ (x : Fin 10 → K) : Mφ (Mψ x) = x := by
      funext a; fin_cases a <;> simp [Mφ, Mψ, Fin.sum_univ_def, hfr10]
    set R := aeval (linPoly10 Mφ) Q
    have hR_hom : R.IsHomogeneous d := aeval_linPoly10_isHomogeneous_n1 Mφ hQhom
    have hR_pd (k : Fin 10) (hk : k ≠ 9) : pderiv k R = 0 := by
      dsimp only [R]; rw [pderiv_aeval_linPoly10]
      have hterm (a : Fin 10) : Mφ (e10 k) a =
          if a = k then 1 else if a = 9 then -r k else 0 := by
        fin_cases k <;> fin_cases a <;> first | exact absurd rfl hk |
          simp [Mφ, e10, Fin.sum_univ_def, hfr10]
      rw [sum_eq_add_fin10 _ hk fun a hak ha9 ↦ by
        rw [hterm a, ite_eq_right hak, ite_eq_right ha9, map_zero, zero_mul]]
      rw [hterm k, ite_eq_left rfl, hterm 9, ite_eq_right hk.symm, ite_eq_left rfl,
        map_one, one_mul, map_neg, hgrad k, map_mul, aeval_C, MvPolynomial.algebraMap_eq]; ring
    have hR_eq : R = C (R.coeff (Finsupp.single 9 d)) * X 9 ^ d := by
      ext s
      rw [coeff_C_mul, show (X (9 : Fin 10) : MvPolynomial (Fin 10) K) ^ d =
          monomial (Finsupp.single 9 d) 1 from by simp [X, monomial_pow], coeff_monomial]
      by_cases hs : s ∈ R.support
      · have hzero (k : Fin 10) (hk : k ≠ 9) : s k = 0 := by
          have := monomial_le_degreeOf k hs
          rw [pderiv_eq_zero_iff_deg0.mp (hR_pd k hk)] at this; omega
        have hsd : s 9 = d := by
          have hhom := hR_hom (mem_support_iff.mp hs)
          simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hhom
          rw [Finset.sum_subset (Finset.subset_univ _), Finset.sum_eq_single 9] at hhom
          · exact hhom
          · intro k _ hk; exact hzero k hk
          · intro hm; exact absurd (Finset.mem_univ 9) hm
          · intro k _ hk; exact Finsupp.notMem_support_iff.mp hk
        have hs_eq : s = Finsupp.single 9 d := by
          ext k; by_cases hk : k = 9
          · subst hk; simp [hsd]
          · simp [hzero k hk, Ne.symm hk]
        rw [ite_eq_left hs_eq.symm, mul_one, hs_eq]
      · split_ifs with heq
        · rw [heq, notMem_support_iff.mp hs, mul_one]
        · rw [notMem_support_iff.mp hs, mul_zero]
    set α : K := R.coeff (Finsupp.single 9 d)
    -- Pull back via `Mψ`: `Q = C α * (∑ k, C (r k) * X k) ^ d`!
    let Lr : MvPolynomial (Fin 10) K := ∑ k : Fin 10, C (r k) * X k
    have hQ_eq_Lr : Q = C α * Lr ^ d := by
      refine MvPolynomial.funext fun x ↦ ?_
      have h1 : eval x Q = eval (Mψ x) R := by
        dsimp only [R]; rw [eval_linPoly10_n1 _ hMφ_lin, hMφ_Mψ]
      rw [h1, hR_eq, map_mul, map_pow, eval_C, eval_X, map_mul, map_pow, eval_C]
      congr 1; congr 1
      dsimp only [Lr, Mψ]; rw [map_sum, Fin.sum_univ_def, hfr10, Fin.sum_univ_def, hfr10]
      simp [r]; ring
    have hα_ne : α ≠ 0 := by
      intro h0α; rw [h0α, map_zero, zero_mul] at hQ_eq_Lr; exact hQ_ne hQ_eq_Lr
    -- `Q` has `degreeOf 9 Q ≤ 1` and `coeff (single 9 d) Q = α ≠ 0` → `d ≤ 1`!
    have hd_le1 : d ≤ 1 := by
      have hcf9 : Q.coeff (Finsupp.single 9 d) = α := by
        have hev_Q (t : K) : eval (t • e10 9) Q = α * t ^ d := by
          rw [hQ_eq_Lr, map_mul, map_pow, eval_C]
          congr 1; congr 1
          dsimp only [Lr]; rw [map_sum, Fin.sum_univ_def, hfr10]
          simp [r, e10]
        have hev_Q2 : eval (e10 9) Q = Q.coeff (Finsupp.single 9 d) := by
          rw [Q.as_sum, map_sum, Finset.sum_eq_single (Finsupp.single 9 d)]
          · rw [eval_monomial, Finsupp.prod]
            have hsub : (Finsupp.single (9 : Fin 10) d).support ⊆ {9} := Finsupp.support_single_subset
            rw [Finset.prod_subset hsub]
            · simp [e10]
            · intro k _ hk; rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
          · intro s hs hne
            have hex : ∃ k : Fin 10, k ≠ 9 ∧ s k ≠ 0 := by
              by_contra hall; push Not at hall
              apply hne; ext k
              by_cases hk : k = 9
              · subst hk
                have hhom := hQhom (mem_support_iff.mp hs)
                simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hhom
                rw [Finset.sum_subset (Finset.subset_univ _), Finset.sum_eq_single 9] at hhom
                · simp [hhom]
                · intro j _ hj; exact hall j hj
                · intro hm; exact absurd (Finset.mem_univ 9) hm
                · intro j _ hj; exact Finsupp.notMem_support_iff.mp hj
              · simp [hall k hk, Ne.symm hk]
            obtain ⟨k, hk9, hsk⟩ := hex
            have he0 : (e10 (9 : Fin 10) k : K) = 0 := by
              fin_cases k <;> first | exact absurd rfl hk9 | simp [e10]
            rw [eval_monomial, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsk)]
            · ring
            · rw [he0, zero_pow hsk]
          · intro hnot
            rw [notMem_support_iff.mp hnot, map_zero, map_zero]
        have := hev_Q 1
        simp only [one_smul, one_pow, mul_one] at this
        exact hev_Q2.symm.trans this
      have hmem : Finsupp.single 9 d ∈ Q.support := mem_support_iff.mpr (by rw [hcf9]; exact hα_ne)
      have hle := monomial_le_degreeOf 9 hmem
      rw [Finsupp.single_eq_same] at hle
      exact hle.trans (hQ_MA 9)
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · left
      refine ⟨rfl, α, hα_ne, ?_⟩
      rw [pow_zero, mul_one] at hQ_eq_Lr
      rw [← aeval_A10InvPoly_A10Poly_n1 hg1 h0 h2 h3 hS0 P, ← hQ_def, hQ_eq_Lr, aeval_C,
        MvPolynomial.algebraMap_eq]
    · right
      refine ⟨rfl, α / g 3 ^ 2, div_ne_zero hα_ne (pow_ne_zero 2 h3), ?_⟩
      have hQ_P1 : Q = C (α / g 3 ^ 2) * aeval (A10Poly g 0) (P1Poly g) := by
        rw [hQ_eq_Lr, pow_one]
        refine MvPolynomial.funext fun x ↦ ?_
        rw [map_mul, eval_C, map_mul, eval_C, eval_A10Poly_n1]
        dsimp only [Lr, P1Poly]
        rw [map_sum, map_sum, Fin.sum_univ_def, hfr10, Fin.sum_univ_def, hfr10]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          map_mul, eval_C, eval_X]
        dsimp [r, uCov10, A10Mat]
        rw [hg1]; field_simp [h3]; ring
      rw [← aeval_A10InvPoly_A10Poly_n1 hg1 h0 h2 h3 hS0 P, ← hQ_def, hQ_P1, map_mul, aeval_C,
        MvPolynomial.algebraMap_eq, aeval_A10InvPoly_A10Poly_n1 hg1 h0 h2 h3 hS0]
  -- Case split on `c 1 ≠ 0`, `c 2 ≠ 0`, or `c 1 = c 2 = 0`!
  by_cases hc1 : c 1 ≠ 0
  · have hQ1 : Q = C (c 1)⁻¹ * aeval (A10Poly g 1) P := by
      rw [hsemi 1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul]
    have hpd_zero {k : Fin 10} (hk : ∀ r : Fin 10, A10Mat g 1 (e10 k) r = 0) : pderiv k Q = 0 := by
      rw [hQ1, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        A10Poly, pderiv_aeval_linPoly10]
      rw [Finset.sum_eq_zero fun r _ ↦ by rw [hk r, map_zero, zero_mul], mul_zero]
    exact h_from_456
      (hpd_zero fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1])
      (hpd_zero fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1])
      (hpd_zero fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1])
  by_cases hc2 : c 2 ≠ 0
  · have hQ2 : Q = C (c 2)⁻¹ * aeval (A10Poly g 2) P := by
      rw [hsemi 2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc2, map_one, one_mul]
    have hpd_zero2 {k : Fin 10} (hk : ∀ r : Fin 10, A10Mat g 2 (e10 k) r = 0) : pderiv k Q = 0 := by
      rw [hQ2, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        A10Poly, pderiv_aeval_linPoly10]
      rw [Finset.sum_eq_zero fun r _ ↦ by rw [hk r, map_zero, zero_mul], mul_zero]
    have hp1 : pderiv 1 Q = 0 := hpd_zero2 fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    have hp4 : pderiv 4 Q = 0 := hpd_zero2 fun r ↦ by fin_cases r <;> simp [A10Mat, e10, hg1]
    -- Use `M30` and `M40` on `pderiv 1 Q = 0` to get `pderiv 5 Q = 0` and `pderiv 6 Q = 0`!
    have hM_pd1 (i : Fin 5) (hi : i ∈ S1N1) :
        ∑ a : Fin 10, C (A10MatInv g i (A10Mat g 0 (e10 1)) a) * pderiv a Q = 0 := by
      have hM_semi : aeval (linPoly10 (fun x ↦ A10MatInv g i (A10Mat g 0 x))) Q = C (c 0 / c i) * Q := by
        have hcomp : aeval (linPoly10 (fun x ↦ A10MatInv g i (A10Mat g 0 x))) Q =
            aeval (A10Poly g 0) (aeval (A10InvPoly g i) Q) := by
          refine MvPolynomial.funext fun x ↦ ?_
          have hlin_M (y : Fin 10 → K) (a : Fin 10) :
              ∑ k : Fin 10, A10MatInv g i (A10Mat g 0 (e10 k)) a * y k =
                A10MatInv g i (A10Mat g 0 y) a := by
            have h1 (k : Fin 10) : A10MatInv g i (A10Mat g 0 (e10 k)) a * y k =
                ∑ r : Fin 10, A10MatInv g i (e10 r) a * (A10Mat g 0 (e10 k) r * y k) := by
              rw [← A10MatInv_lin_n1 g i (A10Mat g 0 (e10 k)) a, Finset.sum_mul]
              exact Finset.sum_congr rfl fun r _ ↦ by ring
            simp_rw [h1]; rw [Finset.sum_comm]
            have h2 (r : Fin 10) : ∑ k : Fin 10, A10MatInv g i (e10 r) a * (A10Mat g 0 (e10 k) r * y k) =
                A10MatInv g i (e10 r) a * A10Mat g 0 y r := by
              rw [← Finset.mul_sum, A10Mat_lin_n1 g 0 y r]
            simp_rw [h2]; exact A10MatInv_lin_n1 g i (A10Mat g 0 y) a
          rw [eval_linPoly10_n1 _ hlin_M]
          conv_rhs => rw [eval_A10Poly_n1, eval_A10InvPoly_n1]
        rw [hcomp]
        have hQi : Q = C (c i)⁻¹ * aeval (A10Poly g i) P := by
          rw [hsemi i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hcS i hi), map_one, one_mul]
        conv_lhs => rw [hQi]
        rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq,
          aeval_A10InvPoly_A10Poly_n1 hg1 h0 h2 h3 hi, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
          hsemi 0, ← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (c 0)]
      have h1 := congrArg (pderiv 1) hM_semi
      rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hp1, mul_zero,
        pderiv_aeval_linPoly10] at h1
      have hpull := congrArg (aeval (linPoly10 (fun x ↦ A10MatInv g 0 (A10Mat g i x)))) h1
      rw [map_zero, map_sum] at hpull
      have hinv (F : MvPolynomial (Fin 10) K) :
          aeval (linPoly10 (fun x ↦ A10MatInv g 0 (A10Mat g i x)))
            (aeval (linPoly10 (fun x ↦ A10MatInv g i (A10Mat g 0 x))) F) = F := by
        refine MvPolynomial.funext fun x ↦ ?_
        have hlin1 (y : Fin 10 → K) (a : Fin 10) :
            ∑ r : Fin 10, A10MatInv g 0 (A10Mat g i (e10 r)) a * y r =
              A10MatInv g 0 (A10Mat g i y) a := by
          have hs (r : Fin 10) : A10MatInv g 0 (A10Mat g i (e10 r)) a * y r =
              ∑ s : Fin 10, A10MatInv g 0 (e10 s) a * (A10Mat g i (e10 r) s * y r) := by
            rw [← A10MatInv_lin_n1 g 0 (A10Mat g i (e10 r)) a, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
          simp_rw [hs]; rw [Finset.sum_comm]
          have hs2 (s : Fin 10) : ∑ r : Fin 10, A10MatInv g 0 (e10 s) a * (A10Mat g i (e10 r) s * y r) =
              A10MatInv g 0 (e10 s) a * A10Mat g i y s := by
            rw [← Finset.mul_sum, A10Mat_lin_n1 g i y s]
          simp_rw [hs2]; exact A10MatInv_lin_n1 g 0 (A10Mat g i y) a
        have hlin2 (y : Fin 10 → K) (a : Fin 10) :
            ∑ r : Fin 10, A10MatInv g i (A10Mat g 0 (e10 r)) a * y r =
              A10MatInv g i (A10Mat g 0 y) a := by
          have hs (r : Fin 10) : A10MatInv g i (A10Mat g 0 (e10 r)) a * y r =
              ∑ s : Fin 10, A10MatInv g i (e10 s) a * (A10Mat g 0 (e10 r) s * y r) := by
            rw [← A10MatInv_lin_n1 g i (A10Mat g 0 (e10 r)) a, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
          simp_rw [hs]; rw [Finset.sum_comm]
          have hs2 (s : Fin 10) : ∑ r : Fin 10, A10MatInv g i (e10 s) a * (A10Mat g 0 (e10 r) s * y r) =
              A10MatInv g i (e10 s) a * A10Mat g 0 y s := by
            rw [← Finset.mul_sum, A10Mat_lin_n1 g 0 y s]
          simp_rw [hs2]; exact A10MatInv_lin_n1 g i (A10Mat g 0 y) a
        rw [eval_linPoly10_n1 _ hlin1, eval_linPoly10_n1 _ hlin2,
          A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hS0, A10MatInv_A10Mat_n1 hg1 h0 h2 h3 hi]
      refine Eq.trans ?_ hpull
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul (aeval (linPoly10 _)), aeval_C, MvPolynomial.algebraMap_eq, hinv]
    have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    have hp5 : pderiv 5 Q = 0 := by
      have h := hM_pd1 3 hS3
      rw [Fin.sum_univ_def, hfr10] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      dsimp [A10MatInv, A10Mat, e10] at h
      simp only [hg1, mul_zero, mul_one, zero_mul, add_zero, zero_add,
        sub_zero, zero_div, map_zero] at h
      have hne : C (g 0 / g 2) ≠ (0 : MvPolynomial (Fin 10) K) := mt C_eq_zero.mp (div_ne_zero h0 h2)
      exact (mul_eq_zero.mp (by linear_combination h)).resolve_left hne
    have hp6 : pderiv 6 Q = 0 := by
      have h := hM_pd1 4 hS4
      rw [Fin.sum_univ_def, hfr10] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      dsimp [A10MatInv, A10Mat, e10] at h
      simp only [hg1, mul_zero, mul_one, zero_mul, add_zero, zero_add,
        sub_zero, zero_div, map_zero] at h
      have hne : C (g 0 / g 3) ≠ (0 : MvPolynomial (Fin 10) K) := mt C_eq_zero.mp (div_ne_zero h0 h3)
      exact (mul_eq_zero.mp (by linear_combination h)).resolve_left hne
    exact h_from_456 hp4 hp5 hp6
  -- Case 3 (`c 1 = 0 ∧ c 2 = 0`): delegate to `false_of_A2_eq_zero_n1`!
  push Not at hc1 hc2
  exact False.elim (false_of_A2_eq_zero_n1 hg1 h0 h2 h3 hP_ne hMA
    (by rw [hsemi 2, hc2, map_zero, zero_mul])
    (fun hi k ↦ by rw [hsemi _]; exact (degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hQ_MA k))
    hTsemi hTMA)

/-! ### 5. `Dr` Exclusion for `P_1` when `g 1 = 0` (`false_of_dr_P1_n1`) -/

private def w12PartN1 (s : Vertex 4 →₀ ℕ) : Vertex 4 →₀ ℕ :=
  s.filter (fun v ↦ Cube.weight v = 1 ∨ Cube.weight v = 2)

private def w3PartN1 (s : Vertex 4 →₀ ℕ) : Vertex 4 →₀ ℕ :=
  s.filter (fun v ↦ Cube.weight v = 3)

private def w3Fin4N1 (t : Vertex 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  ∑ p : Fin 4, Finsupp.single p (t (lagW3 p))

private theorem w3Fin4N1_apply (t : Vertex 4 →₀ ℕ) (p : Fin 4) :
    w3Fin4N1 t p = t (lagW3 p) := by
  unfold w3Fin4N1
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
  · exact Finsupp.single_eq_same
  · intro q _ hqp; exact Finsupp.single_eq_of_ne (Ne.symm hqp)
  · intro h; exact absurd (Finset.mem_univ p) h

private theorem w12_add_w3_n1 {P : MvPolynomial (Vertex 4) K}
    (hbot : P.degreeOf bot4V = 0) (htop : P.degreeOf top4V = 0)
    {s : Vertex 4 →₀ ℕ} (hs : s ∈ P.support) :
    w12PartN1 s + w3PartN1 s = s := by
  ext v
  simp only [w12PartN1, w3PartN1, Finsupp.add_apply, Finsupp.filter_apply]
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
  · have hvb : v = bot4V := by revert v h; decide
    subst hvb
    have h0 := monomial_le_degreeOf bot4V hs
    rw [hbot] at h0; simp [h]; omega
  · simp [h]
  · simp [h]
  · simp [h]
  · have hvt : v = top4V := by revert v h; decide
    subst hvt
    have h0 := monomial_le_degreeOf top4V hs
    rw [htop] at h0; simp [h]; omega

private theorem exists_true_ne_n0_of_wt12 (n₀ : Fin 4) (v : Vertex 4)
    (hv : Cube.weight v = 1 ∨ Cube.weight v = 2) (hne : v ≠ singV n₀) :
    ∃ b : Fin 4, b ≠ n₀ ∧ v b = true := by
  revert n₀ v hv hne; decide

private theorem lagW3_lagW3Idx_n1 (v : Vertex 4) (h3 : Cube.weight v = 3) :
    v = lagW3 (lagW3Idx v) := by
  revert v h3; decide

private def predFaceN1 (i m : Fin 5) : Fin 4 :=
  match i, m with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 2 | 2, 4 => 3
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 2 | 3, 4 => 3
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 3

private def specEta3N1 (b : Fin 4) (y₃ : Fin 4 → K) (t : K) : Fin 10 → K :=
  match b with
  | 0 => ![y₃ 0, y₃ 1, y₃ 2, y₃ 3, y₃ 1, y₃ 2, y₃ 3, t, 0, 0]
  | 1 => ![y₃ 0, y₃ 0, t, 0, y₃ 1, y₃ 2, y₃ 3, y₃ 2, y₃ 3, 0]
  | 2 => ![t, y₃ 0, y₃ 0, 0, y₃ 1, y₃ 1, 0, y₃ 2, y₃ 3, y₃ 3]
  | 3 => ![t, 0, y₃ 0, y₃ 0, 0, y₃ 1, y₃ 1, y₃ 2, y₃ 2, y₃ 3]

private theorem specEta3N1_w3 (b : Fin 4) (y₃ : Fin 4 → K) (t : K) (p : Fin 4) :
    embedEdge (specEta3N1 b y₃ t) (Fin.insertNth b.succ false (lagW3 p)) = y₃ p := by
  rw [ins_false_lagW3_eq_edgeV b.succ p, embedEdge_apply_edgeV]
  fin_cases b <;> fin_cases p <;> rfl

private theorem wt_singV_n1 (q : Fin 4) : Cube.weight (singV q) = 1 := by revert q; decide

private theorem succAbove_castSucc_self_n1 (b : Fin 4) :
    b.castSucc.succAbove b = b.succ := by revert b; decide

private theorem succAbove_succ_self_n1 (b : Fin 4) :
    b.succ.succAbove b = b.castSucc := by revert b; decide

private theorem succAbove_castSucc_ne_n1 (b q : Fin 4) (hqb : q ≠ b) :
    b.castSucc.succAbove q = b.succ.succAbove q ∧
    b.castSucc.succAbove q ≠ b.castSucc ∧
    b.castSucc.succAbove q ≠ b.succ ∧
    predFaceN1 b.castSucc (b.castSucc.succAbove q) = q ∧
    predFaceN1 b.succ (b.succ.succAbove q) = q := by revert b q hqb; decide

private theorem insertNth_false_succ_castSucc_n1 (b : Fin 4) (v₀ : Vertex 4) (hb : v₀ b = true) :
    (Fin.insertNth b.succ false v₀ : Vertex 5) b.castSucc = true := by revert b v₀ hb; decide

private theorem insertNth_false_injective_n1 (m : Fin 5) :
    Function.Injective (Fin.insertNth (α := fun _ ↦ Bool) m false) := by
  intro u v h; funext k; have h' := congrArg (Fin.removeNth m) h; simpa using congrFun h' k

set_option maxHeartbeats 800000 in
/-- **Unified `Dr` Kill for `P_1` when `g n₀ = 0` and `∀ b ≠ n₀, g b ≠ 0`:**
works for ANY `n₀ : Fin 4` (both `n₀ = 1` and `n₀ = 0`!), using `hDr_vanW1` (vanishing when `W₁`
is constant and `W₂ = 0`) to guarantee a variable `v₀ ∈ (W₁ ∪ W₂) \ {singV n₀}`! -/
theorem false_of_dr_P1_partial [Infinite K] {g : Fin 4 → K} (n₀ : Fin 4)
    (hg_ne : ∀ b : Fin 4, b ≠ n₀ → g b ≠ 0)
    {Dr : MvPolynomial (Vertex 4) K} (hDr_ne : Dr ≠ 0)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_vanW1 : ∀ (c₁ : K) (y : Vertex 4 → K),
      (∀ v : Vertex 4, Cube.weight v = 1 → y v = c₁) →
      (∀ v : Vertex 4, Cube.weight v = 2 → y v = 0) →
      eval y Dr = 0)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4, g q * eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) Dr =
        ∑ q : Fin 4, g q * eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) Dr) :
    False := by
  classical
  -- Step 1: pick `s₀ ∈ Dr.support` and `v₀ ∈ (w12PartN1 s₀).support` with `v₀ ≠ singV n₀`!
  have hex_sv : ∃ s ∈ Dr.support, ∃ v ∈ (w12PartN1 s).support, v ≠ singV n₀ := by
    by_contra hno; push Not at hno
    apply hDr_ne
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_zero]
    let y' : Vertex 4 → K := fun v ↦
      if Cube.weight v = 1 then y (singV n₀)
      else if Cube.weight v = 3 then y v else 0
    have hy' : eval y Dr = eval y' Dr := by
      rw [Dr.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hvs : v ∈ (w12PartN1 s + w3PartN1 s).support := by
        rwa [w12_add_w3_n1 hDr_bot hDr_top hs]
      by_cases h12 : Cube.weight v = 1 ∨ Cube.weight v = 2
      · have hv12 : v ∈ (w12PartN1 s).support := by
          rw [w12PartN1, Finsupp.mem_support_iff, Finsupp.filter_apply, ite_eq_left h12]
          exact Finsupp.mem_support_iff.mp hv
        have heq := hno s hs v hv12
        subst heq
        have h1 : Cube.weight (singV n₀) = 1 := wt_singV_n1 n₀
        dsimp only [y']; rw [ite_eq_left h1]
      · have h3 : Cube.weight v = 3 := by
          rw [← w12_add_w3_n1 hDr_bot hDr_top hs, Finsupp.mem_support_iff, Finsupp.add_apply,
            w12PartN1, w3PartN1, Finsupp.filter_apply, Finsupp.filter_apply, ite_eq_right h12,
            zero_add] at hv
          by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
        dsimp only [y']; rw [ite_eq_right (by omega), ite_eq_left h3]
    rw [hy']
    exact hDr_vanW1 (y (singV n₀)) y' (fun v h1 ↦ by dsimp only [y']; rw [ite_eq_left h1])
      (fun v h2 ↦ by dsimp only [y']; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
  obtain ⟨s₀, hs₀, v₀, hv₀, hv₀_ne⟩ := hex_sv
  have hv₀_12 : Cube.weight v₀ = 1 ∨ Cube.weight v₀ = 2 := by
    rw [w12PartN1, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv₀
    by_contra hne; rw [ite_eq_right hne] at hv₀; exact hv₀ rfl
  obtain ⟨b, hb_ne, hb⟩ := exists_true_ne_n0_of_wt12 n₀ v₀ hv₀_12 hv₀_ne
  have hgb : g b ≠ 0 := hg_ne b hb_ne
  -- Step 2: form `cPoly`, pick `y₃` with `eval y₃ cPoly ≠ 0`, set `η₃ := specEta3 b y₃ 0`!
  set s₁₂ := w12PartN1 s₀
  let cPoly : MvPolynomial (Fin 4) K :=
    ∑ t ∈ Dr.support.filter (fun t ↦ w12PartN1 t = s₁₂), monomial (w3Fin4N1 t) (Dr.coeff t)
  have hcPoly_ne : cPoly ≠ 0 := by
    intro h0c
    let e₃ : Fin 4 →₀ ℕ := w3Fin4N1 s₀
    have hcoeff := congrArg (fun F : MvPolynomial (Fin 4) K ↦ F.coeff e₃) h0c
    change cPoly.coeff e₃ = 0 at hcoeff
    rw [coeff_sum, Finset.sum_eq_single s₀] at hcoeff
    · rw [coeff_monomial, ite_eq_left rfl] at hcoeff
      exact mem_support_iff.mp hs₀ hcoeff
    · intro t ht hts₀
      rw [coeff_monomial, ite_eq_right]
      intro heq; apply hts₀
      have ht1 := (Finset.mem_filter.mp ht).1
      have ht12 := (Finset.mem_filter.mp ht).2
      rw [← w12_add_w3_n1 hDr_bot hDr_top ht1, ← w12_add_w3_n1 hDr_bot hDr_top hs₀, ht12]
      congr 1; ext v
      simp only [w3PartN1, Finsupp.filter_apply]
      split_ifs with h3
      · rw [lagW3_lagW3Idx_n1 v h3]
        have := congrFun (congrArg DFunLike.coe heq) (lagW3Idx v)
        simpa only [e₃, w3Fin4N1_apply] using this
      · rfl
    · intro h
      exact absurd ((Finset.mem_filter (p := fun t ↦ w12PartN1 t = s₁₂)).mpr ⟨hs₀, rfl⟩) h
  obtain ⟨y₃, hy₃⟩ := CubeType.exists_eval_ne_zero_iff.mpr hcPoly_ne
  let η₃ : Fin 10 → K := specEta3N1 b y₃ 0
  have hη₃_w3 (p : Fin 4) : embedEdge η₃ (Fin.insertNth b.succ false (lagW3 p)) = y₃ p :=
    specEta3N1_w3 b y₃ 0 p
  -- Step 3: evaluate `hDr_id b.castSucc b.succ` on `mkEta η₁₂`, extract `s₅` coeff → contradiction!
  let i : Fin 5 := b.castSucc
  let j : Fin 5 := b.succ
  let mkEta (η₁₂ : Vertex 5 → K) : Vertex 5 → K :=
    fun u₅ ↦ if Cube.weight u₅ = 3 then embedEdge η₃ u₅
      else if Cube.weight u₅ = 1 ∨ Cube.weight u₅ = 2 then η₁₂ u₅ else 0
  have hid_ij (η₁₂ : Vertex 5 → K) :
      g b * eval (fun v ↦ mkEta η₁₂ (Fin.insertNth j false v)) Dr =
        g b * eval (fun v ↦ mkEta η₁₂ (Fin.insertNth i false v)) Dr := by
    have h := hDr_id i j (mkEta η₁₂)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at h
    have hrest : ∑ q ∈ Finset.univ.erase b,
        g q * eval (fun v ↦ mkEta η₁₂ (Fin.insertNth (i.succAbove q) false v)) Dr =
        ∑ q ∈ Finset.univ.erase b,
        g q * eval (fun v ↦ mkEta η₁₂ (Fin.insertNth (j.succAbove q) false v)) Dr := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [(succAbove_castSucc_ne_n1 b q (Finset.ne_of_mem_erase hq)).1]
    rw [hrest, succAbove_castSucc_self_n1 b, succAbove_succ_self_n1 b] at h
    linear_combination h
  let subPoly (m : Fin 5) (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
    if Cube.weight v = 3 then C (embedEdge η₃ (Fin.insertNth m false v))
    else if Cube.weight v = 1 ∨ Cube.weight v = 2 then X (Fin.insertNth m false v)
    else 0
  have hev_sub (m : Fin 5) (η₁₂ : Vertex 5 → K) :
      eval η₁₂ (aeval (subPoly m) Dr) = eval (fun v ↦ mkEta η₁₂ (Fin.insertNth m false v)) Dr := by
    rw [eval_aeval_n1]
    refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
    have hwt : Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
      revert m v; decide
    dsimp only [subPoly, mkEta]; rw [hwt]; split_ifs <;> simp
  have hpoly_eq : C (g b) * aeval (subPoly j) Dr = C (g b) * aeval (subPoly i) Dr := by
    refine MvPolynomial.funext fun η₁₂ ↦ ?_
    rw [map_mul, map_mul, eval_C, hev_sub, hev_sub]; exact hid_ij η₁₂
  let s₅ : Vertex 5 →₀ ℕ := Finsupp.mapDomain (Fin.insertNth j false) s₁₂
  have hcoeff_m (m : Fin 5) :
      (aeval (subPoly m) Dr).coeff s₅ =
        ∑ t ∈ Dr.support,
          if Finsupp.mapDomain (Fin.insertNth m false) (w12PartN1 t) = s₅ then
            Dr.coeff t * ∏ p : Fin 4, (embedEdge η₃ (Fin.insertNth m false (lagW3 p))) ^ t (lagW3 p)
          else 0 := by
    conv_lhs => rw [Dr.as_sum, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hmon : monomial t (Dr.coeff t) = C (Dr.coeff t) *
        (∏ v ∈ (w3PartN1 t).support, (X v : MvPolynomial (Vertex 4) K) ^ t v) *
        (∏ v ∈ (w12PartN1 t).support, (X v : MvPolynomial (Vertex 4) K) ^ t v) := by
      have ht_eq := (w12_add_w3_n1 hDr_bot hDr_top ht).symm
      conv_lhs => arg 1; rw [ht_eq]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp only [Finsupp.prod, w12PartN1, w3PartN1]
      have h1 : ∏ v ∈ (t.filter fun v ↦ Cube.weight v = 3).support,
          (X v : MvPolynomial (Vertex 4) K) ^ (t.filter fun v ↦ Cube.weight v = 3) v =
          ∏ v ∈ (t.filter fun v ↦ Cube.weight v = 3).support, (X v) ^ t v :=
        Finset.prod_congr rfl fun v hv ↦ by
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_cases h3 : Cube.weight v = 3
          · simp [h3]
          · rw [ite_eq_right h3] at hv; exact absurd rfl hv
      have h2 : ∏ v ∈ (t.filter fun v ↦ Cube.weight v = 1 ∨ Cube.weight v = 2).support,
          (X v : MvPolynomial (Vertex 4) K) ^ (t.filter fun v ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) v =
          ∏ v ∈ (t.filter fun v ↦ Cube.weight v = 1 ∨ Cube.weight v = 2).support, (X v) ^ t v :=
        Finset.prod_congr rfl fun v hv ↦ by
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_cases h12 : Cube.weight v = 1 ∨ Cube.weight v = 2
          · simp [h12]
          · rw [ite_eq_right h12] at hv; exact absurd rfl hv
      rw [h1, h2]; ring
    rw [hmon, map_mul, map_mul, aeval_C, map_prod, map_prod]
    have hp3 : ∏ v ∈ (w3PartN1 t).support, aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
        C (∏ p : Fin 4, (embedEdge η₃ (Fin.insertNth m false (lagW3 p))) ^ t (lagW3 p)) := by
      have hterm : ∀ v ∈ (w3PartN1 t).support,
          aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
            C ((embedEdge η₃ (Fin.insertNth m false v)) ^ t v) := fun v hv ↦ by
        have h3 : Cube.weight v = 3 := by
          rw [w3PartN1, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
        rw [map_pow, aeval_X]; dsimp only [subPoly]; rw [ite_eq_left h3, map_pow]
      rw [Finset.prod_congr rfl hterm, ← map_prod]; congr 1
      have hsub : (w3PartN1 t).support ⊆ Finset.univ.image lagW3 := fun v hv ↦ by
        have h3 : Cube.weight v = 3 := by
          rw [w3PartN1, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
        exact Finset.mem_image.mpr ⟨lagW3Idx v, Finset.mem_univ _, (lagW3_lagW3Idx_n1 v h3).symm⟩
      rw [Finset.prod_subset hsub]
      · rw [Finset.prod_image (fun p _ q _ h ↦ by revert p q h; decide)]
      · intro v hv hnot
        have ht0 : t v = 0 := by
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
          by_contra hne
          exact hnot (Finsupp.mem_support_iff.mpr (by rw [w3PartN1, Finsupp.filter_apply, ite_eq_left (wt_lagW3_eq3_s1a p)]; exact hne))
        rw [ht0, pow_zero]
    have hp12 : ∏ v ∈ (w12PartN1 t).support, aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
        monomial (Finsupp.mapDomain (Fin.insertNth m false) (w12PartN1 t)) 1 := by
      have hterm : ∀ v ∈ (w12PartN1 t).support,
          aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
            (X (Fin.insertNth m false v)) ^ (w12PartN1 t) v := fun v hv ↦ by
        have h12 : Cube.weight v = 1 ∨ Cube.weight v = 2 := by
          rw [w12PartN1, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
        rw [map_pow, aeval_X]; dsimp only [subPoly]
        rw [ite_eq_right (by omega), ite_eq_left h12, w12PartN1, Finsupp.filter_apply, ite_eq_left h12]
      rw [Finset.prod_congr rfl hterm, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_mapDomain_index_inj (insertNth_false_injective_n1 m)]
      rfl
    rw [hp3, hp12, MvPolynomial.algebraMap_eq, ← map_mul, coeff_C_mul, coeff_monomial]
    split_ifs <;> simp
  have hi_zero : (aeval (subPoly i) Dr).coeff s₅ = 0 := by
    rw [hcoeff_m i]
    refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun heq ↦ ?_
    let u₀ : Vertex 5 := Fin.insertNth j false v₀
    have hu₀_pos : s₅ u₀ ≠ 0 := by
      dsimp only [s₅, u₀]
      rw [Finsupp.mapDomain_apply_of_injective (insertNth_false_injective_n1 j)]
      exact Finsupp.mem_support_iff.mp hv₀
    have hu₀_i : u₀ i = true := insertNth_false_succ_castSucc_n1 b v₀ hb
    have hval := congrFun (congrArg DFunLike.coe heq) u₀
    have hnotmem : u₀ ∉ Set.range (Fin.insertNth (α := fun _ ↦ Bool) i false) := by
      rintro ⟨v, hv⟩
      have := congrFun hv i
      rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hu₀_i] at this
      exact Bool.noConfusion this
    have hlhs0 : (Finsupp.mapDomain (Fin.insertNth i false) (w12PartN1 t)) u₀ = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ hnotmem
    rw [hlhs0] at hval; exact hu₀_pos hval.symm
  have hj_eq : (aeval (subPoly j) Dr).coeff s₅ = eval y₃ cPoly := by
    rw [hcoeff_m j]; dsimp only [cPoly]; rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hinj : Finsupp.mapDomain (Fin.insertNth j false) (w12PartN1 t) = s₅ ↔ w12PartN1 t = s₁₂ :=
      ⟨fun h ↦ Finsupp.mapDomain_injective (insertNth_false_injective_n1 j) h,
       fun h ↦ by dsimp only [s₅]; rw [h]⟩
    by_cases ht12 : w12PartN1 t = s₁₂
    · rw [ite_eq_left (hinj.mpr ht12), ite_eq_left ht12, eval_monomial]; congr 1
      rw [Finsupp.prod]
      conv_rhs =>
        rw [Finset.prod_subset (Finset.subset_univ _)
          (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [hη₃_w3 p, w3Fin4N1_apply]
    · rw [ite_eq_right (mt hinj.mp ht12), ite_eq_right ht12]
  have hcf := congrArg (fun F : MvPolynomial (Vertex 5) K ↦ F.coeff s₅) hpoly_eq
  rw [coeff_C_mul, coeff_C_mul, hi_zero, hj_eq, mul_zero] at hcf
  exact mul_ne_zero hgb hy₃ hcf

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
