module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseBase

/-!
# World II, Subcase S2: Complete Unconditional Exclusion of `W₁`-Only (`World2S2ZSparseW1`)

Unconditionally eliminates the entire `W₁`-only support `{singV 0, singV 1, singV 2, singV 3}`
inside `HypWorldIIS2FifthSingPerturbed K` over ANY `[Field K] [CharZero K]` (`[propext,
Classical.choice, Quot.sound]`, zero `sorry`) with **ZERO** root-of-unity exceptions and **ZERO**
`Δ = g₀ g₁ - g₀ g₂ + g₁² = 0` exceptions!

Key ingredients:
1. **Always-surjective face subset `S0134 = {0, 1, 3, 4}` (`w1Only_surj_0134`):**
   For ALL `g : Fin 4 → K` with `∀ r, g r ≠ 0` and `∑ r, g r = 0`, the four faces `0, 1, 3, 4` are
   ALWAYS surjective onto `{w | w top4V = 0}` (determinants `± g₀ g₁ g₂ g₃`, `± g₀² g₂ g₃`,
   `± g₀ g₁ g₃²` — NO `Δ ≠ 0` hypothesis needed!).
2. **One-step middle-layer closure (`w1Only_middle_mem_kerImgClosure_0134`):**
   Every basis vector `e_v` (`1 ≤ Cube.weight v ≤ 2`) lies in `kerImgStep S0134 Q b 1`.
3. **Complete Multiaffine `Γ`-Semi-Invariant Classification on `K⁵` (`w1Only_gamma_semiInv_classify`):**
   Every nonzero homogeneous multiaffine `P : MvPolynomial (Fin 5) K` satisfying
   `∀ i ∈ S0134, aeval (w1A5Poly g i) P = C (c i) * aeval (w1A5Poly g 0) P` (`c i ≠ 0`) is either:
   - `d = 0`: `P = C α` (`α ≠ 0`), or
   - `d = 1`: `P = C α * w1P1Poly g` (`α ≠ 0`, `w1P1Poly g = X 0 - ∑ r, C (g r)⁻¹ * X r.succ`).
   Zero root-of-unity or `Δ = 0` exceptions!
4. **10-Line `{0, 1, 3, 4}` `Dr` Kill (`false_of_dr_w1_0134`) & Main Exclusion (`false_of_w1Only_of_sing`):**
   Uses ONLY faces `{0, 1, 3, 4}` in `dr_pair_of_sing` to force `Dr = 0` whenever `k ≠ a`, closing
   `W₁`-only unconditionally via order induction on `topAt c' Q`.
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
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Always-Surjective Faces `S0134 = {0, 1, 3, 4}` & One-Step `W₁ ∪ W₂` Closure -/

/-- The four always-surjective faces `{0, 1, 3, 4}` for `W₁`-only (independent of `Δ`). -/
def S0134 : Finset (Fin 5) := {0, 1, 3, 4}

/-- The five quotient coordinates `(bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3)`. -/
def w1QuotV : Fin 5 → Vertex 4
  | 0 => bot4V
  | ⟨1, _⟩ => lagW3 0
  | ⟨2, _⟩ => lagW3 1
  | ⟨3, _⟩ => lagW3 2
  | ⟨4, _⟩ => lagW3 3

private theorem w1QuotV_injective : Function.Injective w1QuotV := by decide

private theorem w1QuotV_ne_top (k : Fin 5) : w1QuotV k ≠ top4V := by revert k; decide

private theorem w1QuotV_wt (k : Fin 5) :
    Cube.weight (w1QuotV k) = 0 ∨ Cube.weight (w1QuotV k) = 3 := by revert k; decide

/-- The five weight-1 vertices of the 5-cube. -/
def sing5V (k : Fin 5) : Vertex 5 := fun j ↦ decide (j = k)

private theorem sing5V_injective : Function.Injective sing5V := by decide

private theorem wt_sing5V (k : Fin 5) : Cube.weight (sing5V k) = 1 := by revert k; decide

private theorem ins_false_singV_eq_sing5V (m : Fin 5) (p : Fin 4) :
    Fin.insertNth m false (singV p) = sing5V (m.succAbove p) := by
  funext j; revert m p j; decide

private theorem ins_true_bot4V_eq_sing5V (i : Fin 5) :
    Fin.insertNth i true bot4V = sing5V i := by
  funext j; revert i j; decide

private theorem wt_ins_true_bot4V_lt4_w1 :
    ∀ i : Fin 5, Cube.weight (Fin.insertNth i true bot4V : Vertex 5) < 4 := by decide

private theorem wt_ins_true_eq_succ_w1 :
    ∀ (i : Fin 5) (v : Vertex 4),
      Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by decide

private theorem ins_true_self_w1 :
    ∀ (i : Fin 5) (v : Vertex 4), (Fin.insertNth i true v : Vertex 5) i = true := by decide

private theorem removeNth_ins_true_w1 :
    ∀ (i : Fin 5) (v : Vertex 4) (r : Fin 4),
      Fin.removeNth i (Fin.insertNth i true v : Vertex 5) r = v r := by decide

private theorem eq_bot4V_of_wt0_w1 :
    ∀ v : Vertex 4, Cube.weight v = 0 → v = bot4V := by decide

private theorem eq_lagW3_of_wt3_w1 :
    ∀ v : Vertex 4, Cube.weight v = 3 → v = lagW3 (lagW3Idx v) := by decide

private theorem eq_top4V_of_wt4_top_w1 :
    ∀ v : Vertex 4, Cube.weight v = 4 → v = top4V := by decide

private theorem exists_mid_bit_false_w1 :
    ∀ v : Vertex 4, 1 ≤ Cube.weight v → Cube.weight v ≤ 2 →
      ∃ i ∈ S0134, ∃ j ∈ S0134, (Fin.insertNth i true v : Vertex 5) j = false := by decide

private theorem wt_ins_true_lt4_of_le2_w1 :
    ∀ (i : Fin 5) (u : Vertex 4), Cube.weight u ≤ 2 →
      Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 := by decide

/-- Embed `e : Fin 5 → K` onto the five weight-1 vertices of the 5-cube (`0` elsewhere). -/
def embedSing5 (e : Fin 5 → K) : Vertex 5 → K :=
  fun S ↦ ∑ k : Fin 5, if S = sing5V k then e k else 0

private theorem embedSing5_apply (e : Fin 5 → K) (k : Fin 5) :
    embedSing5 e (sing5V k) = e k := by
  unfold embedSing5
  rw [Finset.sum_eq_single k]
  · simp
  · intro r _ hr; rw [if_neg (fun h ↦ hr (sing5V_injective h).symm)]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- The `5 × 5` linear map `A_i : (Fin 5 → K) → (Fin 5 → K)` on the weight-1 coordinates for `W₁`-only:
`(A_i e) 0 = e i`, `(A_i e) (q + 1) = ∑ p, g p * e ((i.succAbove q).succAbove p)`. -/
def w1A5Mat (g : Fin 4 → K) (i : Fin 5) (e : Fin 5 → K) : Fin 5 → K :=
  fun k ↦ if hk : k = 0 then e i
    else ∑ p : Fin 4, g p * e ((i.succAbove (k.pred hk)).succAbove p)

private theorem tauUp_embedSing5_w1QuotV {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    (g : Fin 4 → K)
    (hW1 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) = ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (singV p)))
    (e : Fin 5 → K) (i k : Fin 5) :
    tauUp Q b (embedSing5 e) i (w1QuotV k) = w1A5Mat g i e k := by
  fin_cases k
  · change tauUp Q b (embedSing5 e) i bot4V = e i
    unfold tauUp
    rw [ite_eq_left (wt_ins_true_bot4V_lt4_w1 i), ins_true_bot4V_eq_sing5V, embedSing5_apply]
  all_goals
    change tauUp Q b (embedSing5 e) i (lagW3 _) = _
    rw [hW1]; unfold w1A5Mat; simp only [Fin.isValue, Fin.pred_mk, ↓reduceDIte]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ins_false_singV_eq_sing5V, embedSing5_apply]
    rfl

/-- For ALL `g : Fin 4 → K` with `∀ r, g r ≠ 0` and `∑ r, g r = 0`, `w1A5Mat g i` is injective
(hence bijective) for all `i ∈ S0134 = {0, 1, 3, 4}` (NO `Δ ≠ 0` hypothesis!). -/
theorem w1A5Mat_injective_0134 {g : Fin 4 → K}
    (hg : ∀ r : Fin 4, g r ≠ 0) (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    {i : Fin 5} (hi : i ∈ S0134) :
    Function.Injective (w1A5Mat g i) := by
  intro e₁ e₂ heq
  have hsub : ∀ k : Fin 5, w1A5Mat g i (e₁ - e₂) k = 0 := fun k ↦ by
    have hk := congrFun heq k
    unfold w1A5Mat at hk ⊢
    split_ifs with h0
    · simp only [h0, ↓reduceDIte] at hk
      exact sub_eq_zero.mpr hk
    · simp only [h0, ↓reduceDIte] at hk
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hk
  set e : Fin 5 → K := e₁ - e₂
  have h0 : e i = 0 := by simpa [w1A5Mat] using hsub 0
  have hL (q : Fin 4) : ∑ p : Fin 4, g p * e ((i.succAbove q).succAbove p) = 0 := by
    simpa [w1A5Mat] using hsub q.succ
  have hL0 := hL 0; have hL1 := hL 1; have hL2 := hL 2; have hL3 := hL 3
  simp only [Fin.sum_univ_four] at hL0 hL1 hL2 hL3
  have he0_all : e = 0 := by
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 := by
      simp only [S0134, Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
    rcases hi_cases with rfl | rfl | rfl | rfl
    · change e 0 = 0 at h0
      change g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 = 0 at hL0
      change g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4 = 0 at hL1
      change g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4 = 0 at hL2
      change g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3 = 0 at hL3
      have h12 : e 1 = e 2 := sub_eq_zero.mp ((mul_eq_zero.mp (show g 1 * (e 1 - e 2) = 0 by
        linear_combination hL1 - hL0)).resolve_left (hg 1))
      have h23 : e 2 = e 3 := sub_eq_zero.mp ((mul_eq_zero.mp (show g 2 * (e 2 - e 3) = 0 by
        linear_combination hL2 - hL1)).resolve_left (hg 2))
      have h34 : e 3 = e 4 := sub_eq_zero.mp ((mul_eq_zero.mp (show g 3 * (e 3 - e 4) = 0 by
        linear_combination hL3 - hL2)).resolve_left (hg 3))
      have he4 : e 4 = 0 := (mul_eq_zero.mp (show g 0 * e 4 = 0 by
        rw [h0, h12, h23, h34] at hL3; linear_combination hsum * e 4 - hL3)).resolve_left (hg 0)
      funext k; fin_cases k <;> simp_all
    · change e 1 = 0 at h0
      change g 0 * e 1 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 = 0 at hL0
      change g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4 = 0 at hL1
      change g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4 = 0 at hL2
      change g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3 = 0 at hL3
      have h23 : e 2 = e 3 := sub_eq_zero.mp ((mul_eq_zero.mp (show g 2 * (e 2 - e 3) = 0 by
        linear_combination hL2 - hL1)).resolve_left (hg 2))
      have h34 : e 3 = e 4 := sub_eq_zero.mp ((mul_eq_zero.mp (show g 3 * (e 3 - e 4) = 0 by
        linear_combination hL3 - hL2)).resolve_left (hg 3))
      have he4 : e 4 = 0 := (mul_eq_zero.mp (show g 0 * e 4 = 0 by
        rw [h0, h23, h34] at hL0; linear_combination hsum * e 4 - hL0)).resolve_left (hg 0)
      have he0 : e 0 = 0 := (mul_eq_zero.mp (show g 0 * e 0 = 0 by
        rw [h0, h23, h34, he4] at hL3; linear_combination hL3)).resolve_left (hg 0)
      funext k; fin_cases k <;> simp_all
    · change e 3 = 0 at h0
      change g 0 * e 1 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 = 0 at hL0
      change g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 = 0 at hL1
      change g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4 = 0 at hL2
      change g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3 = 0 at hL3
      have h01 : e 0 = e 1 := sub_eq_zero.mp ((mul_eq_zero.mp (show g 0 * (e 0 - e 1) = 0 by
        linear_combination hL1 - hL0)).resolve_left (hg 0))
      have h12 : e 1 = e 2 := sub_eq_zero.mp ((mul_eq_zero.mp (show g 1 * (e 1 - e 2) = 0 by
        linear_combination hL2 - hL1)).resolve_left (hg 1))
      have he2 : e 2 = 0 := (mul_eq_zero.mp (show g 3 * e 2 = 0 by
        rw [h0, h01, h12] at hL3; linear_combination hsum * e 2 - hL3)).resolve_left (hg 3)
      have he4 : e 4 = 0 := (mul_eq_zero.mp (show g 3 * e 4 = 0 by
        rw [h0, h12, he2] at hL0; linear_combination hL0)).resolve_left (hg 3)
      funext k; fin_cases k <;> simp_all
    · change e 4 = 0 at h0
      change g 0 * e 1 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 = 0 at hL0
      change g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 = 0 at hL1
      change g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4 = 0 at hL2
      change g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4 = 0 at hL3
      have h01 : e 0 = e 1 := sub_eq_zero.mp ((mul_eq_zero.mp (show g 0 * (e 0 - e 1) = 0 by
        linear_combination hL1 - hL0)).resolve_left (hg 0))
      have h12 : e 1 = e 2 := sub_eq_zero.mp ((mul_eq_zero.mp (show g 1 * (e 1 - e 2) = 0 by
        linear_combination hL2 - hL1)).resolve_left (hg 1))
      have h23 : e 2 = e 3 := sub_eq_zero.mp ((mul_eq_zero.mp (show g 2 * (e 2 - e 3) = 0 by
        linear_combination hL3 - hL2)).resolve_left (hg 2))
      have he3 : e 3 = 0 := (mul_eq_zero.mp (show g 3 * e 3 = 0 by
        rw [h0, h01, h12, h23] at hL3; linear_combination hsum * e 3 - hL3)).resolve_left (hg 3)
      funext k; fin_cases k <;> simp_all
  exact sub_eq_zero.mp he0_all

/-- **Always-surjective `W₁`-only faces `{0, 1, 3, 4}`:** NO `Δ ≠ 0` hypothesis needed! -/
theorem w1Only_surj_0134 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    (g : Fin 4 → K)
    (hg : ∀ r : Fin 4, g r ≠ 0) (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    (hW1 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) = ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (singV p))) :
    ∀ i ∈ S0134, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → tauUp Q b η i v = w v := by
  intro i hi w
  let Fi : (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
    { toFun := w1A5Mat g i
      map_add' := fun x y ↦ by
        funext k; unfold w1A5Mat; simp only [Pi.add_apply]; split_ifs
        · rfl
        · simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        funext k; unfold w1A5Mat; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
        · rfl
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring }
  have hFi_surj : Function.Surjective Fi :=
    LinearMap.injective_iff_surjective.mp (w1A5Mat_injective_0134 hg hsum hi)
  obtain ⟨e, he⟩ := hFi_surj (fun k ↦ w (w1QuotV k))
  let η : Vertex 5 → K := fun S ↦
    if Cube.weight S = 1 then embedSing5 e S
    else if S i = true then w (Fin.removeNth i S) else 0
  have hη_sing (k : Fin 5) : η (sing5V k) = e k := by
    dsimp only [η]; rw [ite_eq_left (wt_sing5V k), embedSing5_apply]
  refine ⟨η, fun v hv_top ↦ ?_⟩
  have hle := Cube.CountingCompletion.weight_le v
  have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hv_top (eq_top4V_of_wt4_top_w1 v h4)
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 by omega) with h0 | h1 | h2 | h3
  · have hvb : v = bot4V := eq_bot4V_of_wt0_w1 v h0
    subst hvb
    unfold tauUp; rw [ite_eq_left (wt_ins_true_bot4V_lt4_w1 i), ins_true_bot4V_eq_sing5V, hη_sing]
    exact congrFun he 0
  · have hwt2 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 2 := by
      rw [wt_ins_true_eq_succ_w1, h1]
    have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have hbit : (Fin.insertNth i true v : Vertex 5) i = true := ins_true_self_w1 i v
    have hrem : Fin.removeNth i (Fin.insertNth i true v : Vertex 5) = v :=
      funext (removeNth_ins_true_w1 i v)
    unfold tauUp; rw [ite_eq_left hlt]; dsimp only [η]; rw [ite_eq_right (by omega), ite_eq_left hbit, hrem]
  · have hwt3 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 3 := by
      rw [wt_ins_true_eq_succ_w1, h2]
    have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have hbit : (Fin.insertNth i true v : Vertex 5) i = true := ins_true_self_w1 i v
    have hrem : Fin.removeNth i (Fin.insertNth i true v : Vertex 5) = v :=
      funext (removeNth_ins_true_w1 i v)
    unfold tauUp; rw [ite_eq_left hlt]; dsimp only [η]; rw [ite_eq_right (by omega), ite_eq_left hbit, hrem]
  · have hvl : v = lagW3 (lagW3Idx v) := eq_lagW3_of_wt3_w1 v h3
    rw [hvl, hW1]
    have hsum_eq : (∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove (lagW3Idx v)) false (singV p))) =
        Fi e (lagW3Idx v).succ := by
      change _ = w1A5Mat g i e (lagW3Idx v).succ
      unfold w1A5Mat; simp only [Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ins_false_singV_eq_sing5V, hη_sing]
    rw [hsum_eq, congrFun he (lagW3Idx v).succ]
    have hwq : w1QuotV (lagW3Idx v).succ = lagW3 (lagW3Idx v) := by
      generalize lagW3Idx v = q; fin_cases q <;> rfl
    rw [hwq]

/-- **One-step middle-layer closure on `S0134`:** every basis vector `Pi.single v 1` with
`1 ≤ Cube.weight v ≤ 2` lies in `kerImgClosure S0134 Q b`! -/
theorem w1Only_middle_mem_kerImgClosure_0134 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    (g : Fin 4 → K)
    (hW1 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) = ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (singV p)))
    {v : Vertex 4} (hv1 : 1 ≤ Cube.weight v) (hv2 : Cube.weight v ≤ 2) :
    (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosure S0134 Q b := by
  classical
  -- Find `i ∈ S0134` and `j ∈ S0134` such that `Fin.insertNth i true v` has bit `j = false`!
  obtain ⟨i, hi, j, hj, hbit_j⟩ := exists_mid_bit_false_w1 v hv1 hv2
  set S₀ : Vertex 5 := Fin.insertNth i true v
  have hwtS : 2 ≤ Cube.weight S₀ := by
    have : Cube.weight S₀ = Cube.weight v + 1 := wt_ins_true_eq_succ_w1 i v
    omega
  let η : Vertex 5 → K := Pi.single S₀ 1
  have hτ_j : tauUp Q b η j = 0 := by
    funext u
    have hle := Cube.CountingCompletion.weight_le u
    rcases (show Cube.weight u ≤ 2 ∨ Cube.weight u = 3 ∨ Cube.weight u = 4 by omega) with hu2 | hu3 | hu4
    · have hlt : Cube.weight (Fin.insertNth j true u : Vertex 5) < 4 := wt_ins_true_lt4_of_le2_w1 j u hu2
      unfold tauUp; rw [ite_eq_left hlt]
      have hne : (Fin.insertNth j true u : Vertex 5) ≠ S₀ := fun h ↦ by
        have := congrFun h j
        have ht : (Fin.insertNth j true u : Vertex 5) j = true := ins_true_self_w1 j u
        rw [ht, hbit_j] at this; exact Bool.noConfusion this
      exact Pi.single_eq_of_ne hne 1
    · have hul : u = lagW3 (lagW3Idx u) := eq_lagW3_of_wt3_w1 u hu3
      rw [hul, hW1]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : (Fin.insertNth (j.succAbove (lagW3Idx u)) false (singV p) : Vertex 5) ≠ S₀ := by
        intro h
        have hwt1 : Cube.weight (Fin.insertNth (j.succAbove (lagW3Idx u)) false (singV p) : Vertex 5) = 1 := by
          rw [ins_false_singV_eq_sing5V, wt_sing5V]
        rw [h] at hwt1; omega
      dsimp only [η]; rw [Pi.single_eq_of_ne hne 1, mul_zero]
    · have hut : u = top4V := eq_top4V_of_wt4_top_w1 u hu4
      subst hut; exact tauUp_top Q b η j
  have hτ_i : tauUp Q b η i = Pi.single v 1 := by
    funext u
    have hle := Cube.CountingCompletion.weight_le u
    rcases (show Cube.weight u ≤ 2 ∨ Cube.weight u = 3 ∨ Cube.weight u = 4 by omega) with hu2 | hu3 | hu4
    · have hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 := wt_ins_true_lt4_of_le2_w1 i u hu2
      unfold tauUp; rw [ite_eq_left hlt]
      by_cases huv : u = v
      · subst huv; simp [η, S₀]
      · have hne : (Fin.insertNth i true u : Vertex 5) ≠ S₀ := fun h ↦ huv (by
          funext r; have hr := congrFun h (i.succAbove r); simpa [S₀] using hr)
        dsimp only [η]; rw [Pi.single_eq_of_ne hne 1, Pi.single_eq_of_ne huv 1]
    · have hul : u = lagW3 (lagW3Idx u) := eq_lagW3_of_wt3_w1 u hu3
      have huv : u ≠ v := fun h ↦ by rw [h] at hu3; omega
      rw [Pi.single_eq_of_ne huv 1, hul, hW1]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : (Fin.insertNth (i.succAbove (lagW3Idx u)) false (singV p) : Vertex 5) ≠ S₀ := by
        intro h
        have hwt1 : Cube.weight (Fin.insertNth (i.succAbove (lagW3Idx u)) false (singV p) : Vertex 5) = 1 := by
          rw [ins_false_singV_eq_sing5V, wt_sing5V]
        rw [h] at hwt1; omega
      dsimp only [η]; rw [Pi.single_eq_of_ne hne 1, mul_zero]
    · have hut : u = top4V := eq_top4V_of_wt4_top_w1 u hu4
      have huv : u ≠ v := fun h ↦ by rw [h] at hu4; omega
      subst hut; rw [tauUp_top, Pi.single_eq_of_ne huv 1]
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, Pi.single v 1, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)))
  exact ⟨η, by change tauUp Q b η j ∈ kerImgStep S0134 Q b 0; rw [hτ_j]; exact Submodule.zero_mem _, hτ_i⟩

/-! ### Section 2: Complete Multiaffine `Γ`-Semi-Invariant Classification on `K⁵` -/

/-- Explicit linear polynomial map `w1A5Poly g i` corresponding to `w1A5Mat g i`. -/
def w1A5Poly (g : Fin 4 → K) (i : Fin 5) : Fin 5 → MvPolynomial (Fin 5) K :=
  fun k ↦ ∑ r : Fin 5, C (w1A5Mat g i (Pi.single r 1) k) * X r

private theorem eval_w1A5Poly (g : Fin 4 → K) (i : Fin 5) (e : Fin 5 → K) (k : Fin 5) :
    eval e (w1A5Poly g i k) = w1A5Mat g i e k := by
  classical
  unfold w1A5Poly
  rw [map_sum]
  have he : e = ∑ r : Fin 5, e r • Pi.single r (1 : K) := by
    funext s; simp [Finset.sum_apply, Pi.single_apply]
  unfold w1A5Mat
  split_ifs with hk
  · rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne (Ne.symm hr)]
    · intro h; exact absurd (Finset.mem_univ i) h
  · simp only [map_mul, eval_C, eval_X, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single ((i.succAbove (k.pred hk)).succAbove p)]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne (Ne.symm hr)]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Unique degree-1 `Γ`-invariant on `K⁵`: `X 0 - ∑ r, (g r)⁻¹ * X r.succ`. -/
def w1P1Poly (g : Fin 4 → K) : MvPolynomial (Fin 5) K :=
  X 0 - C (g 0)⁻¹ * X 1 - C (g 1)⁻¹ * X 2 - C (g 2)⁻¹ * X 3 - C (g 3)⁻¹ * X 4

/-- The explicit linear-form covector on `Vertex 4 → K` matching `w1P1Poly g`. -/
def w1DualCov (g : Fin 4 → K) : Vertex 4 → K := fun v ↦
  if v = bot4V then 1
  else if v = lagW3 0 then -(g 0)⁻¹
  else if v = lagW3 1 then -(g 1)⁻¹
  else if v = lagW3 2 then -(g 2)⁻¹
  else if v = lagW3 3 then -(g 3)⁻¹
  else 0

private theorem w1DualCov_top (g : Fin 4 → K) : w1DualCov g top4V = 0 := by
  unfold w1DualCov
  have h0 : top4V ≠ bot4V := by decide
  have h1 : top4V ≠ lagW3 0 := by decide
  have h2 : top4V ≠ lagW3 1 := by decide
  have h3 : top4V ≠ lagW3 2 := by decide
  have h4 : top4V ≠ lagW3 3 := by decide
  simp [h0, h1, h2, h3, h4]

private theorem w1DualCov_lagW3 (g : Fin 4 → K) (q : Fin 4) :
    w1DualCov g (lagW3 q) = -(g q)⁻¹ := by
  fin_cases q <;> unfold w1DualCov <;>
  · simp [show lagW3 0 ≠ bot4V by decide, show lagW3 1 ≠ bot4V by decide,
      show lagW3 2 ≠ bot4V by decide, show lagW3 3 ≠ bot4V by decide,
      show lagW3 1 ≠ lagW3 0 by decide, show lagW3 2 ≠ lagW3 0 by decide,
      show lagW3 3 ≠ lagW3 0 by decide, show lagW3 2 ≠ lagW3 1 by decide,
      show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide]

private theorem rename_w1QuotV_w1P1Poly (g : Fin 4 → K) :
    rename w1QuotV (w1P1Poly g) = linFormV (w1DualCov g) := by
  unfold w1P1Poly linFormV
  simp only [map_sub, map_mul, rename_C, rename_X]
  have huniv : (Finset.univ : Finset (Vertex 4)) =
      ({bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) ∪
      (Finset.univ \ {bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3}) := by
    ext v; simp [or_comm, em]
  rw [huniv, Finset.sum_union Finset.disjoint_sdiff]
  have hrest : ∑ v ∈ Finset.univ \ ({bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)),
      C (w1DualCov g v) * X v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hv
    unfold w1DualCov
    simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
  rw [hrest, add_zero]
  simp only [Finset.sum_insert (show bot4V ∉ ({lagW3 0, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide),
    Finset.sum_insert (show lagW3 0 ∉ ({lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide),
    Finset.sum_insert (show lagW3 1 ∉ ({lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide),
    Finset.sum_insert (show lagW3 2 ∉ ({lagW3 3} : Finset (Vertex 4)) by decide),
    Finset.sum_singleton]
  have hb : w1DualCov g bot4V = 1 := by unfold w1DualCov; simp
  rw [hb, w1DualCov_lagW3 g 0, w1DualCov_lagW3 g 1, w1DualCov_lagW3 g 2, w1DualCov_lagW3 g 3]
  change X bot4V - C (g 0)⁻¹ * X (lagW3 0) - C (g 1)⁻¹ * X (lagW3 1) -
      C (g 2)⁻¹ * X (lagW3 2) - C (g 3)⁻¹ * X (lagW3 3) = _
  simp only [map_one, one_mul, map_neg]; ring

/-- Explicit transfer maps `T10`, `T34`, `T40` on `Fin 5 → K` matching `A_1 A_0⁻¹`, `A_3 A_4⁻¹`,
`A_4 A_0⁻¹` for ALL `g₀, g₁, g₂, g₃ ≠ 0, ∑ g_r = 0`! -/
private def w1T10 (g : Fin 4 → K) (x : Fin 5 → K) : Fin 5 → K :=
  ![x 0 - ((g 0 + g 1) / (g 0 * g 1)) * x 1 -
      ((g 0 * g 1 - g 0 * g 2 + g 1 ^ 2) / (g 0 * g 1 * g 2)) * x 2 -
      (g 3 / (g 0 * g 2)) * x 3 - (1 / g 0) * x 4,
    -(g 0 / g 1) * x 1 - ((g 0 * g 1 - g 0 * g 2 + g 1 ^ 2) / (g 1 * g 2)) * x 2 -
      (g 3 / g 2) * x 3 - x 4,
    x 2, x 3, x 4]

private def w1T34 (g : Fin 4 → K) (x : Fin 5 → K) : Fin 5 → K :=
  ![x 0 - (1 / g 3) * x 1 - (g 0 / (g 1 * g 3)) * x 2 -
      ((g 0 * g 1 - g 0 * g 2 + g 1 ^ 2) / (g 1 * g 2 * g 3)) * x 3 +
      ((g 0 + g 1) / (g 2 * g 3)) * x 4,
    x 1, x 2, x 3,
    -x 1 - (g 0 / g 1) * x 2 - ((g 0 * g 1 - g 0 * g 2 + g 1 ^ 2) / (g 1 * g 2)) * x 3 -
      (g 3 / g 2) * x 4]

private def w1T40 (g : Fin 4 → K) (x : Fin 5 → K) : Fin 5 → K :=
  ![x 0 - (1 / g 0) * x 1 - (g 1 / (g 0 * g 2)) * x 2 -
      ((g 0 * g 1 + g 1 ^ 2 + 2 * g 1 * g 2 + g 2 ^ 2) / (g 0 * g 2 * g 3)) * x 3 +
      ((g 1 + g 2) / (g 0 * g 3)) * x 4,
    -(g 0 / g 1) * x 1 - ((g 0 * g 1 - g 0 * g 2 + g 1 ^ 2) / (g 1 * g 2)) * x 2 -
      (g 3 / g 2) * x 3 - x 4,
    x 1, x 2, x 3]

private theorem w1T10_comp_A0 {g : Fin 4 → K} (hg : ∀ r : Fin 4, g r ≠ 0)
    (hsum : g 0 + g 1 + g 2 + g 3 = 0) (e : Fin 5 → K) :
    w1T10 g (w1A5Mat g 0 e) = w1A5Mat g 1 e := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have hg3 : g 3 = -(g 0 + g 1 + g 2) := by linear_combination hsum
  have hA0 : w1A5Mat g 0 e 0 = e 0 := rfl
  have hA1 : w1A5Mat g 0 e 1 = g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hA2 : w1A5Mat g 0 e 2 = g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hA3 : w1A5Mat g 0 e 3 = g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hA4 : w1A5Mat g 0 e 4 = g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hB0 : w1A5Mat g 1 e 0 = e 1 := rfl
  have hB1 : w1A5Mat g 1 e 1 = g 0 * e 1 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]
  have hB2 : w1A5Mat g 1 e 2 = g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hB3 : w1A5Mat g 1 e 3 = g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hB4 : w1A5Mat g 1 e 4 = g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  funext k; fin_cases k
  · change w1T10 g (w1A5Mat g 0 e) 0 = w1A5Mat g 1 e 0
    simp only [w1T10, Matrix.cons_val_zero, Fin.isValue, hA0, hA1, hA2, hA3, hA4, hB0]
    field_simp [h0, h1, h2, h3]; rw [hg3]; ring
  · change w1T10 g (w1A5Mat g 0 e) 1 = w1A5Mat g 1 e 1
    simp only [w1T10, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue, hA0, hA1, hA2, hA3, hA4, hB1]
    field_simp [h0, h1, h2, h3]; rw [hg3]; ring
  · change w1T10 g (w1A5Mat g 0 e) 2 = w1A5Mat g 1 e 2
    simp only [w1T10, Matrix.cons_val, Fin.isValue, hA2, hB2]
  · change w1T10 g (w1A5Mat g 0 e) 3 = w1A5Mat g 1 e 3
    simp only [w1T10, Matrix.cons_val, Fin.isValue, hA3, hB3]
  · change w1T10 g (w1A5Mat g 0 e) 4 = w1A5Mat g 1 e 4
    simp only [w1T10, Matrix.cons_val, Fin.isValue, hA4, hB4]

private theorem w1T34_comp_A4 {g : Fin 4 → K} (hg : ∀ r : Fin 4, g r ≠ 0)
    (hsum : g 0 + g 1 + g 2 + g 3 = 0) (e : Fin 5 → K) :
    w1T34 g (w1A5Mat g 4 e) = w1A5Mat g 3 e := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have hg3 : g 3 = -(g 0 + g 1 + g 2) := by linear_combination hsum
  have hA0 : w1A5Mat g 4 e 0 = e 4 := rfl
  have hA1 : w1A5Mat g 4 e 1 = g 0 * e 1 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]
  have hA2 : w1A5Mat g 4 e 2 = g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hA3 : w1A5Mat g 4 e 3 = g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hA4 : w1A5Mat g 4 e 4 = g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hB0 : w1A5Mat g 3 e 0 = e 3 := rfl
  have hB1 : w1A5Mat g 3 e 1 = g 0 * e 1 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]
  have hB2 : w1A5Mat g 3 e 2 = g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hB3 : w1A5Mat g 3 e 3 = g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hB4 : w1A5Mat g 3 e 4 = g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  funext k; fin_cases k
  · change w1T34 g (w1A5Mat g 4 e) 0 = w1A5Mat g 3 e 0
    simp only [w1T34, Matrix.cons_val_zero, Fin.isValue, hA0, hA1, hA2, hA3, hA4, hB0]
    field_simp [h0, h1, h2, h3]; rw [hg3]; ring
  · change w1T34 g (w1A5Mat g 4 e) 1 = w1A5Mat g 3 e 1
    simp only [w1T34, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue, hA1, hB1]
  · change w1T34 g (w1A5Mat g 4 e) 2 = w1A5Mat g 3 e 2
    simp only [w1T34, Matrix.cons_val, Fin.isValue, hA2, hB2]
  · change w1T34 g (w1A5Mat g 4 e) 3 = w1A5Mat g 3 e 3
    simp only [w1T34, Matrix.cons_val, Fin.isValue, hA3, hB3]
  · change w1T34 g (w1A5Mat g 4 e) 4 = w1A5Mat g 3 e 4
    simp only [w1T34, Matrix.cons_val, Fin.isValue, hA0, hA1, hA2, hA3, hA4, hB4]
    field_simp [h0, h1, h2, h3]; rw [hg3]; ring

private theorem w1T40_comp_A0 {g : Fin 4 → K} (hg : ∀ r : Fin 4, g r ≠ 0)
    (hsum : g 0 + g 1 + g 2 + g 3 = 0) (e : Fin 5 → K) :
    w1T40 g (w1A5Mat g 0 e) = w1A5Mat g 4 e := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have hg3 : g 3 = -(g 0 + g 1 + g 2) := by linear_combination hsum
  have hA0 : w1A5Mat g 0 e 0 = e 0 := rfl
  have hA1 : w1A5Mat g 0 e 1 = g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hA2 : w1A5Mat g 0 e 2 = g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hA3 : w1A5Mat g 0 e 3 = g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hA4 : w1A5Mat g 0 e 4 = g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hB0 : w1A5Mat g 4 e 0 = e 4 := rfl
  have hB1 : w1A5Mat g 4 e 1 = g 0 * e 1 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]
  have hB2 : w1A5Mat g 4 e 2 = g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hB3 : w1A5Mat g 4 e 3 = g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  have hB4 : w1A5Mat g 4 e 4 = g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4 := by
    simp [w1A5Mat, Fin.sum_univ_four]; rfl
  funext k; fin_cases k
  · change w1T40 g (w1A5Mat g 0 e) 0 = w1A5Mat g 4 e 0
    simp only [w1T40, Matrix.cons_val_zero, Fin.isValue, hA0, hA1, hA2, hA3, hA4, hB0]
    field_simp [h0, h1, h2, h3]; rw [hg3]; ring
  · change w1T40 g (w1A5Mat g 0 e) 1 = w1A5Mat g 4 e 1
    simp only [w1T40, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue, hA0, hA1, hA2, hA3, hA4, hB1]
    field_simp [h0, h1, h2, h3]; rw [hg3]; ring
  · change w1T40 g (w1A5Mat g 0 e) 2 = w1A5Mat g 4 e 2
    simp only [w1T40, Matrix.cons_val, Fin.isValue, hA1, hB2]
  · change w1T40 g (w1A5Mat g 0 e) 3 = w1A5Mat g 4 e 3
    simp only [w1T40, Matrix.cons_val, Fin.isValue, hA2, hB3]
  · change w1T40 g (w1A5Mat g 0 e) 4 = w1A5Mat g 4 e 4
    simp only [w1T40, Matrix.cons_val, Fin.isValue, hA3, hB4]

private theorem eval_w1P1Poly_T {g : Fin 4 → K} (hg : ∀ r : Fin 4, g r ≠ 0)
    (hsum : g 0 + g 1 + g 2 + g 3 = 0) (x : Fin 5 → K) :
    eval (w1T10 g x) (w1P1Poly g) = eval x (w1P1Poly g) ∧
    eval (w1T34 g x) (w1P1Poly g) = eval x (w1P1Poly g) ∧
    eval (w1T40 g x) (w1P1Poly g) = eval x (w1P1Poly g) := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have hg3 : g 3 = -(g 0 + g 1 + g 2) := by linear_combination hsum
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [w1P1Poly, w1T10, w1T34, w1T40, map_sub, map_mul, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    field_simp [h0, h1, h2, h3]
    rw [hg3]; ring

private theorem eval_update_multiaffine_w1 {F : MvPolynomial (Fin 5) K} {k : Fin 5}
    (hdeg : F.degreeOf k ≤ 1) (x : Fin 5 → K) (t : K) :
    eval (update x k t) F = eval (update x k 0) F + t * eval x (pderiv k F) := by
  have h := eval_update_of_degreeOf_le_one hdeg x t
  linear_combination h

private theorem isHomogeneous_zero_eq_C_w1 {σ : Type*} {F : MvPolynomial σ K}
    (hF : F.IsHomogeneous 0) : F = C (F.coeff 0) := by
  classical
  ext s
  rw [coeff_C]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs)]
    by_contra hne
    have h0 := hF hne
    simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum] at h0
    apply hs
    ext k
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hk
    have hle : s k ≤ ∑ j ∈ s.support, s j :=
      Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hk)
    omega

private theorem eval_zero_of_isHomogeneous_pos_w1 {σ : Type*} {F : MvPolynomial σ K} {m : ℕ}
    (hm : 1 ≤ m) (hF : F.IsHomogeneous m) : eval 0 F = 0 := by
  rw [MvPolynomial.eval_zero]
  by_contra hne
  have h0 := hF hne
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum_zero_index] at h0
  omega

private theorem eq_zero_of_pderiv_eq_zero_all_w1 {F : MvPolynomial (Fin 5) K}
    {m : ℕ} (hm : 1 ≤ m) (hF_hom : F.IsHomogeneous m)
    (hF_MA : ∀ k : Fin 5, F.degreeOf k ≤ 1)
    (hpd : ∀ k : Fin 5, pderiv k F = 0) : F = 0 := by
  ext s
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hmem : s ∈ F.support := mem_support_iff.mpr hne
  have hsum : s.sum (fun _ e ↦ e) = m := by
    have h := hF_hom hne
    simpa only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] using h
  have hne0 : s ≠ 0 := fun h0 ↦ by rw [h0] at hsum; simp at hsum; omega
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hne0
  have hsk1 : s k = 1 :=
    le_antisymm ((monomial_le_degreeOf k hmem).trans (hF_MA k))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
  have hc : (pderiv k F).coeff (s - Finsupp.single k 1) = F.coeff s := by
    rw [MvPolynomial.coeff_pderiv]
    have hadd : s - Finsupp.single k 1 + Finsupp.single k 1 = s := by
      ext r; by_cases hr : r = k
      · subst hr; simp [hsk1]
      · simp [hr]
    rw [hadd]; simp [hsk1]
  rw [hpd k, AddMonoidAlgebra.coeff_zero] at hc
  exact hne hc.symm

private theorem pderiv_eq_zero_of_indep_w1 [Infinite K] {F : MvPolynomial (Fin 5) K} {k : Fin 5}
    (hdeg : F.degreeOf k ≤ 1)
    (hind : ∀ x : Fin 5 → K, eval x F = eval (update x k 0) F) :
    pderiv k F = 0 := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_zero]
  have h1 := eval_update_multiaffine_w1 hdeg x 1
  have h2 := hind (update x k 1)
  rw [update_idem] at h2
  linear_combination h2 - h1

private theorem eval_eq_of_pderiv_zero_w1 {F : MvPolynomial (Fin 5) K} {k : Fin 5}
    (hdeg : F.degreeOf k ≤ 1) (hpd : pderiv k F = 0) (x : Fin 5 → K) (t : K) :
    eval (update x k t) F = eval (update x k 0) F := by
  rw [eval_update_multiaffine_w1 hdeg x t, hpd, map_zero, mul_zero, add_zero]

private theorem eval_eq_of_eq_succ_w1 {F : MvPolynomial (Fin 5) K}
    (hF0_deg : F.degreeOf 0 ≤ 1) (hF0 : pderiv 0 F = 0)
    {x y : Fin 5 → K} (hxy : ∀ k : Fin 4, x k.succ = y k.succ) :
    eval x F = eval y F := by
  have hux : x = update y 0 (x 0) := by
    funext k; refine Fin.cases ?_ ?_ k
    · simp
    · intro r; simp [hxy r]
  have huy : y = update y 0 (y 0) := (update_eq_self 0 y).symm
  rw [hux, eval_eq_of_pderiv_zero_w1 hF0_deg hF0 y (x 0),
    ← eval_eq_of_pderiv_zero_w1 hF0_deg hF0 y (y 0), ← huy]

private theorem quad_coeff_zero_of_aff_w1 [CharZero K] {a b c d : K}
    (h : ∀ t : K, a * t ^ 2 + b * t + c = d * t + c) : a = 0 := by
  have h1 := h 1
  have h2 := h 2
  have h2a : (2 : K) * a = 0 := by linear_combination h2 - 2 * h1
  exact (mul_eq_zero.mp h2a).resolve_left two_ne_zero

private theorem pderiv_comm_w1 {F : MvPolynomial (Fin 5) K} (i j : Fin 5) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  ext m
  simp only [MvPolynomial.coeff_pderiv, add_right_comm]
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    ring

private theorem pderiv_degreeOf_le_w1 {F : MvPolynomial (Fin 5) K} (i j : Fin 5) :
    (pderiv i F).degreeOf j ≤ F.degreeOf j := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : F.coeff (m + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hm (by simp [h0])
  have hle := monomial_le_degreeOf j (mem_support_iff.mpr hne)
  exact (le_add_of_nonneg_right (Nat.zero_le _)).trans hle

private theorem pderiv_self_eq_zero_of_deg_le_one_w1 {F : MvPolynomial (Fin 5) K} {k : Fin 5}
    (hdeg : F.degreeOf k ≤ 1) : pderiv k (pderiv k F) = 0 := by
  ext m
  rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  have h0 : F.coeff (m + Finsupp.single k 1 + Finsupp.single k 1) = 0 := by
    by_contra hne
    have hle := monomial_le_degreeOf k (mem_support_iff.mpr hne)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  simp [h0]

private theorem isHomogeneous_pderiv_w1 {F : MvPolynomial (Fin 5) K} {m : ℕ}
    (hF : F.IsHomogeneous (m + 1)) (k : Fin 5) : (pderiv k F).IsHomogeneous m := by
  intro s hs
  rw [MvPolynomial.coeff_pderiv] at hs
  have hne : F.coeff (s + Finsupp.single k 1) ≠ 0 := fun h0 ↦ hs (by simp [h0])
  have hsum := hF hne
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hsum ⊢
  have hadd : (s + Finsupp.single k 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

/-- Every `X 0`-free multiaffine homogeneous semi-invariant of `w1T10, w1T34, w1T40` of degree
`m ≥ 1` vanishes identically — for ALL `g₀, g₁, g₂, g₃ ≠ 0, ∑ g_r = 0`! -/
private theorem w1_4var_semiInv_eq_zero [CharZero K] {g : Fin 4 → K}
    (hg : ∀ r : Fin 4, g r ≠ 0) (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    {F : MvPolynomial (Fin 5) K} {m : ℕ} (hm : 1 ≤ m)
    (hF_hom : F.IsHomogeneous m) (hF_MA : ∀ k : Fin 5, F.degreeOf k ≤ 1)
    (hF0 : pderiv 0 F = 0)
    {lam1 lam3 lam4 : K} (hlam1 : lam1 ≠ 0) (hlam3 : lam3 ≠ 0) (hlam4 : lam4 ≠ 0)
    (hT10 : ∀ x : Fin 5 → K, eval (w1T10 g x) F = lam1 * eval x F)
    (hT34 : ∀ x : Fin 5 → K, eval (w1T34 g x) F = lam3 * eval x F)
    (hT40 : ∀ x : Fin 5 → K, eval (w1T40 g x) F = lam4 * eval x F) :
    F = 0 := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  -- Set shorthand for the linear forms appearing in `w1T10`, `w1T34`, `w1T40`:
  set Δ : K := g 0 * g 1 - g 0 * g 2 + g 1 ^ 2
  let M₁ : (Fin 5 → K) → K := fun x ↦
    -(Δ / (g 1 * g 2)) * x 2 - (g 3 / g 2) * x 3 - x 4
  let M₄ : (Fin 5 → K) → K := fun x ↦
    -x 1 - (g 0 / g 1) * x 2 - (Δ / (g 1 * g 2)) * x 3
  -- From `hT10` at `x ↦ update x 1 0`: `(1 - lam1) * F(update x 1 0) + M₁ x * ∂₁ F(x) = 0`
  have h10_eq (x : Fin 5 → K) :
      (1 - lam1) * eval (update x 1 0) F + M₁ x * eval x (pderiv 1 F) = 0 := by
    have h := hT10 (update x 1 0)
    have hT : eval (w1T10 g (update x 1 0)) F = eval (update x 1 (M₁ x)) F := by
      refine eval_eq_of_eq_succ_w1 (hF_MA 0) hF0 fun k ↦ ?_
      fin_cases k <;> simp [w1T10, M₁, Δ]
    rw [hT, eval_update_multiaffine_w1 (hF_MA 1) x (M₁ x)] at h
    linear_combination h
  -- From `hT34` at `x ↦ update x 4 0`: `(1 - lam3) * F(update x 4 0) + M₄ x * ∂₄ F(x) = 0`
  have h34_eq (x : Fin 5 → K) :
      (1 - lam3) * eval (update x 4 0) F + M₄ x * eval x (pderiv 4 F) = 0 := by
    have h := hT34 (update x 4 0)
    have hT : eval (w1T34 g (update x 4 0)) F = eval (update x 4 (M₄ x)) F := by
      refine eval_eq_of_eq_succ_w1 (hF_MA 0) hF0 fun k ↦ ?_
      fin_cases k <;> simp [w1T34, M₄, Δ]
    rw [hT, eval_update_multiaffine_w1 (hF_MA 4) x (M₄ x)] at h
    linear_combination h
  -- From `hT40` comparing `update x 4 1` and `update x 4 0`:
  -- `lam4 * ∂₄ F(x) = - ∂₁ F(![0, 0, x 1, x 2, x 3])`
  have h40_d4 (x : Fin 5 → K) :
      lam4 * eval x (pderiv 4 F) = -eval ![0, 0, x 1, x 2, x 3] (pderiv 1 F) := by
    let y : Fin 5 → K := ![0, 0, x 1, x 2, x 3]
    let c₀ : K := -(g 0 / g 1) * x 1 - (Δ / (g 1 * g 2)) * x 2 - (g 3 / g 2) * x 3
    have hstep (s : K) : eval (w1T40 g (update x 4 s)) F =
        eval (update y 1 (c₀ - s)) F := by
      refine eval_eq_of_eq_succ_w1 (hF_MA 0) hF0 fun k ↦ ?_
      fin_cases k <;> simp [w1T40, y, c₀, Δ]
    have hs0 := hT40 (update x 4 0)
    have hs1 := hT40 (update x 4 1)
    rw [hstep 0, eval_update_multiaffine_w1 (hF_MA 1) y (c₀ - 0),
      eval_update_multiaffine_w1 (hF_MA 4) x 0] at hs0
    rw [hstep 1, eval_update_multiaffine_w1 (hF_MA 1) y (c₀ - 1),
      eval_update_multiaffine_w1 (hF_MA 4) x 1] at hs1
    linear_combination hs0 - hs1
  -- Split `m = 1` vs `m ≥ 2`!
  rcases eq_or_lt_of_le hm with rfl | hm2
  · -- Case `m = 1`: `F = a₁ X 1 + a₂ X 2 + a₃ X 3 + a₄ X 4`
    set a₁ : K := eval 0 (pderiv 1 F)
    set a₂ : K := eval 0 (pderiv 2 F)
    set a₃ : K := eval 0 (pderiv 3 F)
    set a₄ : K := eval 0 (pderiv 4 F)
    have hF_lin (x : Fin 5 → K) : eval x F = a₁ * x 1 + a₂ * x 2 + a₃ * x 3 + a₄ * x 4 := by
      have h0_ev : eval 0 F = 0 := eval_zero_of_isHomogeneous_pos_w1 le_rfl hF_hom
      have hpd_const (k : Fin 5) (y : Fin 5 → K) : eval y (pderiv k F) = eval 0 (pderiv k F) := by
        have hhom0 : (pderiv k F).IsHomogeneous 0 := isHomogeneous_pderiv_w1 hF_hom k
        rw [isHomogeneous_zero_eq_C_w1 hhom0, eval_C, eval_C]
      have hstep4 := eval_update_multiaffine_w1 (hF_MA 4) x (x 4)
      rw [update_eq_self] at hstep4
      have hstep3 := eval_update_multiaffine_w1 (hF_MA 3) (update x 4 0) (x 3)
      have hstep2 := eval_update_multiaffine_w1 (hF_MA 2) (update (update x 4 0) 3 0) (x 2)
      have hstep1 := eval_update_multiaffine_w1 (hF_MA 1) (update (update (update x 4 0) 3 0) 2 0) (x 1)
      have hstep0 := eval_eq_of_pderiv_zero_w1 (hF_MA 0) hF0
        (update (update (update (update x 4 0) 3 0) 2 0) 1 0) (x 0)
      have hzero_vec : update (update (update (update (update x 4 0) 3 0) 2 0) 1 0) 0 0 = 0 := by
        funext k; fin_cases k <;> simp
      have hstep0' : eval (update (update (update (update x 4 0) 3 0) 2 0) 1 0) F = 0 := by
        have hu : update (update (update (update x 4 0) 3 0) 2 0) 1 0 =
            update (update (update (update (update x 4 0) 3 0) 2 0) 1 0) 0 (x 0) := by
          funext k; fin_cases k <;> simp
        rw [hu, hstep0, hzero_vec, h0_ev]
      have hu3 : update (update x 4 0) 3 (x 3) = update x 4 0 := by funext k; fin_cases k <;> simp
      have hu2 : update (update (update x 4 0) 3 0) 2 (x 2) = update (update x 4 0) 3 0 := by
        funext k; fin_cases k <;> simp
      have hu1 : update (update (update (update x 4 0) 3 0) 2 0) 1 (x 1) =
          update (update (update x 4 0) 3 0) 2 0 := by funext k; fin_cases k <;> simp
      rw [hu3] at hstep3; rw [hu2] at hstep2; rw [hu1] at hstep1
      rw [hstep4, hstep3, hstep2, hstep1, hstep0', hpd_const 1, hpd_const 2, hpd_const 3,
        hpd_const 4]
      change 0 + x 1 * a₁ + x 2 * a₂ + x 3 * a₃ + x 4 * a₄ = _
      ring
    -- Evaluate `hT10, hT34, hT40` on basis vectors `e₁, e₂, e₄`!
    have ha1_eq0 : a₁ = 0 := by
      by_contra ha1_ne
      have h10_1 := hT10 ![0, 1, 0, 0, 0]
      have h10_4 := hT10 ![0, 0, 0, 0, 1]
      have h34_1 := hT34 ![0, 1, 0, 0, 0]
      have h34_2 := hT34 ![0, 0, 1, 0, 0]
      have h34_4 := hT34 ![0, 0, 0, 0, 1]
      have h40_1 := hT40 ![0, 1, 0, 0, 0]
      simp only [hF_lin, w1T10, w1T34, w1T40, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, mul_zero, mul_one, zero_add, add_zero, neg_zero, sub_zero,
        zero_sub] at h10_1 h10_4 h34_1 h34_2 h34_4 h40_1
      have hlam1_val : lam1 = -(g 0 / g 1) := by
        have : (lam1 + g 0 / g 1) * a₁ = 0 := by linear_combination -h10_1
        have := (mul_eq_zero.mp this).resolve_right ha1_ne
        linear_combination this
      have hsum01_a4 : (g 0 + g 1) * a₄ = g 1 * a₁ := by
        rw [hlam1_val] at h10_4
        field_simp [h1] at h10_4
        linear_combination h10_4
      have h01_ne : g 0 + g 1 ≠ 0 := fun h01 ↦ by
        rw [h01, zero_mul] at hsum01_a4
        exact mul_ne_zero h1 ha1_ne hsum01_a4.symm
      have ha4_ne : a₄ ≠ 0 := fun ha4 ↦ by
        rw [ha4, mul_zero] at hsum01_a4
        exact mul_ne_zero h1 ha1_ne hsum01_a4.symm
      have hlam3_val : lam3 = -(g 3 / g 2) := by
        have : (lam3 + g 3 / g 2) * a₄ = 0 := by linear_combination -h34_4
        have := (mul_eq_zero.mp this).resolve_right ha4_ne
        linear_combination this
      have h1_sub_lam3_ne : 1 - lam3 ≠ 0 := by
        rw [hlam3_val]
        intro h0'
        have h23 : g 2 + g 3 = 0 := by field_simp [h2] at h0'; linear_combination h0'
        exact h01_ne (by linear_combination hsum - h23)
      have ha4_eq : a₄ = (1 - lam3) * a₁ := by linear_combination -h34_1
      have ha2_eq : a₂ = (g 0 / g 1) * a₁ := by
        have h1' : (1 - lam3) * (a₂ - (g 0 / g 1) * a₁) = 0 := by
          rw [ha4_eq] at h34_2
          linear_combination h34_2
        have := (mul_eq_zero.mp h1').resolve_left h1_sub_lam3_ne
        linear_combination this
      rw [ha2_eq] at h40_1
      have hlam4_a1 : lam4 * a₁ = 0 := by linear_combination -h40_1
      exact mul_ne_zero hlam4 ha1_ne hlam4_a1
    have ha4_eq0 : a₄ = 0 := by
      have h := h40_d4 0
      have hz : (![0, 0, (0 : Fin 5 → K) 1, (0 : Fin 5 → K) 2, (0 : Fin 5 → K) 3] : Fin 5 → K) = 0 := by
        funext k; fin_cases k <;> simp
      rw [hz] at h
      change lam4 * a₄ = -a₁ at h
      rw [ha1_eq0, neg_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hlam4
    have ha2_eq0 : a₂ = 0 := by
      have h40_1 := hT40 ![0, 1, 0, 0, 0]
      simp only [hF_lin, w1T40, ha1_eq0, ha4_eq0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, mul_zero, mul_one, zero_mul, zero_add, add_zero] at h40_1
      exact h40_1
    have ha3_eq0 : a₃ = 0 := by
      have h40_2 := hT40 ![0, 0, 1, 0, 0]
      simp only [hF_lin, w1T40, ha1_eq0, ha2_eq0, ha4_eq0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, mul_zero, mul_one, zero_mul, zero_add,
        add_zero] at h40_2
      exact h40_2
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_zero, hF_lin, ha1_eq0, ha2_eq0, ha3_eq0, ha4_eq0]; ring
  · -- Case `m ≥ 2`: quadratic coefficients in `h10_eq` kill `∂₄∂₁ F` and `∂₃∂₁ F`, then `h40_d4`
    -- kills `∂₂∂₁ F`, forcing `∂₁ F = 0`, then `h40_d4` kills `∂₄ F`, and `hT40` kills `∂₂ F, ∂₃ F`!
    have hd4d1 : pderiv 4 (pderiv 1 F) = 0 := by
      refine MvPolynomial.funext fun x ↦ ?_
      rw [map_zero]
      have hquad (t : K) :
          (-eval x (pderiv 4 (pderiv 1 F))) * t ^ 2 +
            ((1 - lam1) * eval (update x 1 0) (pderiv 4 F) +
              M₁ (update x 4 0) * eval x (pderiv 4 (pderiv 1 F)) -
              eval (update x 4 0) (pderiv 1 F)) * t +
            ((1 - lam1) * eval (update (update x 1 0) 4 0) F +
              M₁ (update x 4 0) * eval (update x 4 0) (pderiv 1 F)) = 0 := by
        have h := h10_eq (update x 4 t)
        have hM1 : M₁ (update x 4 t) = M₁ (update x 4 0) - t := by
          dsimp only [M₁]; simp
        have h14 : update (update x 4 t) 1 0 = update (update x 1 0) 4 t :=
          update_comm (by decide : (4 : Fin 5) ≠ 1) t 0 x
        rw [hM1, h14, eval_update_multiaffine_w1 (hF_MA 4) (update x 1 0) t,
          eval_update_multiaffine_w1 (pderiv_degreeOf_le_w1 1 4 |>.trans (hF_MA 4)) x t] at h
        linear_combination h
      have h2 : (2 : K) * eval x (pderiv 4 (pderiv 1 F)) = 0 := by
        linear_combination -(hquad 1 + hquad (-1) - 2 * hquad 0)
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hd3d1 : pderiv 3 (pderiv 1 F) = 0 := by
      refine MvPolynomial.funext fun x ↦ ?_
      rw [map_zero]
      have hquad (t : K) :
          (-(g 3 / g 2) * eval x (pderiv 3 (pderiv 1 F))) * t ^ 2 +
            ((1 - lam1) * eval (update x 1 0) (pderiv 3 F) +
              M₁ (update x 3 0) * eval x (pderiv 3 (pderiv 1 F)) -
              (g 3 / g 2) * eval (update x 3 0) (pderiv 1 F)) * t +
            ((1 - lam1) * eval (update (update x 1 0) 3 0) F +
              M₁ (update x 3 0) * eval (update x 3 0) (pderiv 1 F)) = 0 := by
        have h := h10_eq (update x 3 t)
        have hM1 : M₁ (update x 3 t) = M₁ (update x 3 0) - (g 3 / g 2) * t := by
          dsimp only [M₁]; simp; ring
        have h13 : update (update x 3 t) 1 0 = update (update x 1 0) 3 t :=
          update_comm (by decide : (3 : Fin 5) ≠ 1) t 0 x
        rw [hM1, h13, eval_update_multiaffine_w1 (hF_MA 3) (update x 1 0) t,
          eval_update_multiaffine_w1 (pderiv_degreeOf_le_w1 1 3 |>.trans (hF_MA 3)) x t] at h
        linear_combination h
      have h2eq : (2 : K) * ((g 3 / g 2) * eval x (pderiv 3 (pderiv 1 F))) = 0 := by
        linear_combination -(hquad 1 + hquad (-1) - 2 * hquad 0)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left two_ne_zero)).resolve_left (div_ne_zero h3 h2)
    have hd1d4 : pderiv 1 (pderiv 4 F) = 0 := by rw [pderiv_comm_w1]; exact hd4d1
    have hd0d1 : pderiv 0 (pderiv 1 F) = 0 := by rw [pderiv_comm_w1, hF0, map_zero]
    have hd1d1 : pderiv 1 (pderiv 1 F) = 0 := pderiv_self_eq_zero_of_deg_le_one_w1 (hF_MA 1)
    have hd2d1 : pderiv 2 (pderiv 1 F) = 0 := by
      refine pderiv_eq_zero_of_indep_w1 ((pderiv_degreeOf_le_w1 1 2).trans (hF_MA 2)) fun y ↦ ?_
      have hev_shift (a : K) :
          eval ![0, 0, a, y 3, y 4] (pderiv 1 F) = eval (update y 2 a) (pderiv 1 F) := by
        have hu1 : update (update y 2 a) 0 (y 0) = update y 2 a := by funext k; fin_cases k <;> simp
        have hu2 : update (update (update y 2 a) 0 0) 1 (y 1) = update (update y 2 a) 0 0 := by
          funext k; fin_cases k <;> simp
        have hu3 : update (update (update y 2 a) 0 0) 1 0 = ![0, 0, a, y 3, y 4] := by
          funext k; fin_cases k <;> simp
        have h1a := eval_eq_of_pderiv_zero_w1 ((pderiv_degreeOf_le_w1 1 0).trans (hF_MA 0)) hd0d1
          (update y 2 a) (y 0)
        have h2a := eval_eq_of_pderiv_zero_w1 ((pderiv_degreeOf_le_w1 1 1).trans (hF_MA 1)) hd1d1
          (update (update y 2 a) 0 0) (y 1)
        rw [hu1] at h1a; rw [hu2] at h2a; rw [← hu3, ← h2a, ← h1a]
      let z : Fin 5 → K := ![0, y 2, y 3, y 4, 0]
      have h40_a := h40_d4 (update z 1 (y 2))
      have h40_0 := h40_d4 (update z 1 0)
      have hz_eq := eval_eq_of_pderiv_zero_w1 ((pderiv_degreeOf_le_w1 4 1).trans (hF_MA 1)) hd1d4
        z (y 2)
      have hvec_a : (![0, 0, (update z 1 (y 2)) 1, (update z 1 (y 2)) 2, (update z 1 (y 2)) 3] : Fin 5 → K) =
          ![0, 0, y 2, y 3, y 4] := by funext k; fin_cases k <;> simp [z]
      have hvec_0 : (![0, 0, (update z 1 0) 1, (update z 1 0) 2, (update z 1 0) 3] : Fin 5 → K) =
          ![0, 0, 0, y 3, y 4] := by funext k; fin_cases k <;> simp [z]
      rw [hvec_a] at h40_a; rw [hvec_0] at h40_0
      have heq_y2 : eval ![0, 0, y 2, y 3, y 4] (pderiv 1 F) =
          eval ![0, 0, 0, y 3, y 4] (pderiv 1 F) := by
        linear_combination h40_a - h40_0 - lam4 * hz_eq
      rw [hev_shift (y 2), hev_shift 0, update_eq_self] at heq_y2
      exact heq_y2
    -- All 5 partial derivatives of `pderiv 1 F` vanish, and `deg (pderiv 1 F) = m - 1 ≥ 1`!
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hd1 : pderiv 1 F = 0 := by
      refine eq_zero_of_pderiv_eq_zero_all_w1 (m := m') (by omega) (isHomogeneous_pderiv_w1 hF_hom 1)
        (fun k ↦ (pderiv_degreeOf_le_w1 1 k).trans (hF_MA k)) fun k ↦ ?_
      fin_cases k
      · exact hd0d1
      · exact hd1d1
      · exact hd2d1
      · exact hd3d1
      · exact hd4d1
    have hd4 : pderiv 4 F = 0 := by
      refine MvPolynomial.funext fun x ↦ ?_
      rw [map_zero]
      have h := h40_d4 x
      rw [hd1, map_zero, neg_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hlam4
    -- Now `w1T40` reduces to `F(![0, 0, x 1, x 2, x 3]) = lam4 * F(![0, x 1, x 2, x 3, 0])`!
    have h40_shift (a b c : K) :
        eval ![0, 0, a, b, c] F = lam4 * eval ![0, a, b, c, 0] F := by
      have h := hT40 ![0, a, b, c, 0]
      have hT : eval (w1T40 g ![0, a, b, c, 0]) F = eval ![0, 0, a, b, c] F := by
        have hstep1 := eval_eq_of_eq_succ_w1 (hF_MA 0) hF0 (x := w1T40 g ![0, a, b, c, 0])
          (y := update ![0, 0, a, b, c] 1 ((w1T40 g ![0, a, b, c, 0]) 1)) (fun k ↦ by
            fin_cases k <;> simp [w1T40])
        rw [hstep1, eval_eq_of_pderiv_zero_w1 (hF_MA 1) hd1]
        have hu0 : update ![0, 0, a, b, c] 1 0 = ![0, 0, a, b, c] := by funext k; fin_cases k <;> simp
        rw [hu0]
      rwa [hT] at h
    have hev_014 (x : Fin 5 → K) : eval x F = eval ![0, 0, x 2, x 3, 0] F := by
      have h0' := eval_eq_of_pderiv_zero_w1 (hF_MA 0) hF0 x (x 0)
      have h1' := eval_eq_of_pderiv_zero_w1 (hF_MA 1) hd1 (update x 0 0) (x 1)
      have h4' := eval_eq_of_pderiv_zero_w1 (hF_MA 4) hd4 (update (update x 0 0) 1 0) (x 4)
      have hu0 : update x 0 (x 0) = x := update_eq_self 0 x
      have hu1 : update (update x 0 0) 1 (x 1) = update x 0 0 := by funext k; fin_cases k <;> simp
      have hu4 : update (update (update x 0 0) 1 0) 4 (x 4) = update (update x 0 0) 1 0 := by
        funext k; fin_cases k <;> simp
      have hvec : update (update (update x 0 0) 1 0) 4 0 = ![0, 0, x 2, x 3, 0] := by
        funext k; fin_cases k <;> simp
      rw [hu0] at h0'; rw [hu1] at h1'; rw [hu4, hvec] at h4'
      rw [h0', h1', h4']
    have hd2 : pderiv 2 F = 0 := by
      refine pderiv_eq_zero_of_indep_w1 (hF_MA 2) fun x ↦ ?_
      have he1 : eval x F = lam4 * eval ![0, x 2, x 3, 0, 0] F := by
        rw [hev_014 x, h40_shift (x 2) (x 3) 0]
      have he2 : eval (update x 2 0) F = lam4 * eval ![0, 0, x 3, 0, 0] F := by
        rw [hev_014 (update x 2 0)]; simp only [update_self, update_of_ne (by decide : (3 : Fin 5) ≠ 2)]
        exact h40_shift 0 (x 3) 0
      rw [he1, he2, hev_014 ![0, x 2, x 3, 0, 0], hev_014 ![0, 0, x 3, 0, 0]]
      simp
    have hd3 : pderiv 3 F = 0 := by
      refine pderiv_eq_zero_of_indep_w1 (hF_MA 3) fun x ↦ ?_
      have he1 : eval x F = lam4 * eval ![0, x 2, x 3, 0, 0] F := by
        rw [hev_014 x, h40_shift (x 2) (x 3) 0]
      have he2 : eval (update x 3 0) F = lam4 * eval ![0, x 2, 0, 0, 0] F := by
        rw [hev_014 (update x 3 0)]; simp only [update_self, update_of_ne (by decide : (2 : Fin 5) ≠ 3)]
        exact h40_shift (x 2) 0 0
      have hkill2 (b : K) : eval ![0, x 2, b, 0, 0] F = eval ![0, x 2, 0, 0, 0] F := by
        have h := eval_eq_of_pderiv_zero_w1 (hF_MA 2) hd2 ![0, x 2, b, 0, 0] b
        have hu1 : update ![0, x 2, b, 0, 0] 2 b = ![0, x 2, b, 0, 0] := by funext k; fin_cases k <;> simp
        have hu0 : update ![0, x 2, b, 0, 0] 2 0 = ![0, x 2, 0, 0, 0] := by funext k; fin_cases k <;> simp
        rw [hu1, hu0] at h; exact h
      rw [he1, he2, hkill2 (x 3)]
    refine eq_zero_of_pderiv_eq_zero_all_w1 (by omega) hF_hom hF_MA fun k ↦ ?_
    fin_cases k
    · exact hF0
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4

private theorem w1A5Mat_surjective_0134 {g : Fin 4 → K}
    (hg : ∀ r : Fin 4, g r ≠ 0) (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    {i : Fin 5} (hi : i ∈ S0134) : Function.Surjective (w1A5Mat g i) := by
  let fLin : (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
    { toFun := w1A5Mat g i
      map_add' := fun e₁ e₂ ↦ by
        funext k; unfold w1A5Mat; simp only [Pi.add_apply]; split_ifs
        · rfl
        · simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c e ↦ by
        funext k; unfold w1A5Mat; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
        · rfl
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring }
  exact LinearMap.surjective_of_injective (f := fLin) (w1A5Mat_injective_0134 hg hsum hi)

/-- **Complete Multiaffine `Γ`-Semi-Invariant Classification for `W₁`-Only on `S0134 = {0, 1, 3, 4}`:**
Every nonzero homogeneous multiaffine `P : MvPolynomial (Fin 5) K` whose pullbacks under
`w1A5Mat g i` (`i ∈ S0134`) are nonzero scalar multiples of its `i = 0` pullback is either:
- `d = 0`: `P = C α` (`α ≠ 0`), or
- `d = 1`: `P = C α * w1P1Poly g` (`α ≠ 0`).
Zero root-of-unity exceptions and zero `Δ = 0` exceptions! -/
theorem w1Only_gamma_semiInv_classify [CharZero K] {g : Fin 4 → K}
    (hg : ∀ r : Fin 4, g r ≠ 0) (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    {P : MvPolynomial (Fin 5) K} {d : ℕ} (hP_ne : P ≠ 0)
    (hP_hom : P.IsHomogeneous d) (hP_MA : ∀ k : Fin 5, P.degreeOf k ≤ 1)
    (hsemi : ∀ i ∈ S0134, ∃ c : K, c ≠ 0 ∧
      ∀ e : Fin 5 → K, eval (w1A5Mat g i e) P = c * eval (w1A5Mat g 0 e) P) :
    (d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨
    (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * w1P1Poly g) := by
  obtain ⟨lam1, hlam1, hP1⟩ := hsemi 1 (by decide)
  obtain ⟨c₃, hc3, hP3⟩ := hsemi 3 (by decide)
  obtain ⟨lam4, hlam4, hP4⟩ := hsemi 4 (by decide)
  have hsurj0 := w1A5Mat_surjective_0134 hg hsum (show (0 : Fin 5) ∈ S0134 by decide)
  have hsurj4 := w1A5Mat_surjective_0134 hg hsum (show (4 : Fin 5) ∈ S0134 by decide)
  have hT10 (x : Fin 5 → K) : eval (w1T10 g x) P = lam1 * eval x P := by
    obtain ⟨e, rfl⟩ := hsurj0 x
    rw [w1T10_comp_A0 hg hsum e]; exact hP1 e
  have hT40 (x : Fin 5 → K) : eval (w1T40 g x) P = lam4 * eval x P := by
    obtain ⟨e, rfl⟩ := hsurj0 x
    rw [w1T40_comp_A0 hg hsum e]; exact hP4 e
  set lam3 : K := c₃ / lam4
  have hlam3 : lam3 ≠ 0 := div_ne_zero hc3 hlam4
  have hT34 (x : Fin 5 → K) : eval (w1T34 g x) P = lam3 * eval x P := by
    obtain ⟨e, rfl⟩ := hsurj4 x
    rw [w1T34_comp_A4 hg hsum e, hP3 e, hP4 e]
    dsimp only [lam3]; field_simp [hlam4]
  -- Taking the `x 0`-derivative of `hT10, hT34, hT40` gives the exact same semi-invariance for `∂₀ P`!
  have hT_d0 {T : (Fin 5 → K) → Fin 5 → K} {μ : K}
      (hT : ∀ x : Fin 5 → K, eval (T x) P = μ * eval x P)
      (hT_shift : ∀ (x : Fin 5 → K) (s : K), T (update x 0 s) = update (T (update x 0 0)) 0 ((T (update x 0 0)) 0 + s)) :
      ∀ x : Fin 5 → K, eval (T x) (pderiv 0 P) = μ * eval x (pderiv 0 P) := by
    intro x
    have hs0 := hT (update x 0 0)
    have hs1 := hT (update x 0 1)
    rw [hT_shift x 1, eval_update_multiaffine_w1 (hP_MA 0) (T (update x 0 0)),
      eval_update_multiaffine_w1 (hP_MA 0) x 1] at hs1
    have h0_split := eval_update_multiaffine_w1 (hP_MA 0) (T (update x 0 0)) ((T (update x 0 0)) 0)
    rw [update_eq_self] at h0_split
    rw [h0_split, eval_update_multiaffine_w1 (hP_MA 0) x 0] at hs0
    have hpd_indep : eval (T (update x 0 0)) (pderiv 0 P) = eval (T x) (pderiv 0 P) := by
      have hx_upd : x = update x 0 (x 0) := (update_eq_self 0 x).symm
      conv_rhs => rw [hx_upd, hT_shift x (x 0)]
      have h00 := pderiv_self_eq_zero_of_deg_le_one_w1 (hP_MA 0)
      rw [eval_eq_of_pderiv_zero_w1 ((pderiv_degreeOf_le_w1 0 0).trans (hP_MA 0)) h00,
        ← eval_eq_of_pderiv_zero_w1 ((pderiv_degreeOf_le_w1 0 0).trans (hP_MA 0)) h00
          (T (update x 0 0)) ((T (update x 0 0)) 0), update_eq_self]
    rw [← hpd_indep]
    linear_combination hs1 - hs0
  have hT10_d0 : ∀ x, eval (w1T10 g x) (pderiv 0 P) = lam1 * eval x (pderiv 0 P) :=
    hT_d0 hT10 fun x s ↦ by funext k; fin_cases k <;> simp [w1T10] <;> ring
  have hT34_d0 : ∀ x, eval (w1T34 g x) (pderiv 0 P) = lam3 * eval x (pderiv 0 P) :=
    hT_d0 hT34 fun x s ↦ by funext k; fin_cases k <;> simp [w1T34] <;> ring
  have hT40_d0 : ∀ x, eval (w1T40 g x) (pderiv 0 P) = lam4 * eval x (pderiv 0 P) :=
    hT_d0 hT40 fun x s ↦ by funext k; fin_cases k <;> simp [w1T40] <;> ring
  rcases d with _ | _ | d'
  · -- `d = 0`
    left
    refine ⟨rfl, P.coeff 0, ?_, isHomogeneous_zero_eq_C_w1 hP_hom⟩
    intro h0; apply hP_ne; rw [isHomogeneous_zero_eq_C_w1 hP_hom, h0, map_zero]
  · -- `d = 1`
    right
    set α : K := (pderiv 0 P).coeff 0
    have hpd0_eq : pderiv 0 P = C α := isHomogeneous_zero_eq_C_w1 (isHomogeneous_pderiv_w1 hP_hom 0)
    by_cases hα : α = 0
    · exfalso
      rw [hα, map_zero] at hpd0_eq
      exact hP_ne (w1_4var_semiInv_eq_zero hg hsum le_rfl hP_hom hP_MA hpd0_eq hlam1 hlam3 hlam4
        hT10 hT34 hT40)
    · have hlam1_one : lam1 = 1 := by
        have h := hT10_d0 0; rw [hpd0_eq, eval_C, eval_C] at h
        have : (lam1 - 1) * α = 0 := by linear_combination -h
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hα)
      have hlam3_one : lam3 = 1 := by
        have h := hT34_d0 0; rw [hpd0_eq, eval_C, eval_C] at h
        have : (lam3 - 1) * α = 0 := by linear_combination -h
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hα)
      have hlam4_one : lam4 = 1 := by
        have h := hT40_d0 0; rw [hpd0_eq, eval_C, eval_C] at h
        have : (lam4 - 1) * α = 0 := by linear_combination -h
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hα)
      set R : MvPolynomial (Fin 5) K := P - C α * w1P1Poly g
      have hw1P1_hom : (w1P1Poly g).IsHomogeneous 1 := by
        unfold w1P1Poly
        have h1 : (C (g 0)⁻¹ * X (1 : Fin 5) : MvPolynomial (Fin 5) K).IsHomogeneous 1 := by
          simpa using (isHomogeneous_C (σ := Fin 5) (g 0)⁻¹).mul (isHomogeneous_X K 1)
        have h2 : (C (g 1)⁻¹ * X (2 : Fin 5) : MvPolynomial (Fin 5) K).IsHomogeneous 1 := by
          simpa using (isHomogeneous_C (σ := Fin 5) (g 1)⁻¹).mul (isHomogeneous_X K 2)
        have h3 : (C (g 2)⁻¹ * X (3 : Fin 5) : MvPolynomial (Fin 5) K).IsHomogeneous 1 := by
          simpa using (isHomogeneous_C (σ := Fin 5) (g 2)⁻¹).mul (isHomogeneous_X K 3)
        have h4 : (C (g 3)⁻¹ * X (4 : Fin 5) : MvPolynomial (Fin 5) K).IsHomogeneous 1 := by
          simpa using (isHomogeneous_C (σ := Fin 5) (g 3)⁻¹).mul (isHomogeneous_X K 4)
        exact ((((isHomogeneous_X K (0 : Fin 5)).sub h1).sub h2).sub h3).sub h4
      have hR_hom : R.IsHomogeneous 1 :=
        hP_hom.sub (by simpa using (isHomogeneous_C (σ := Fin 5) α).mul hw1P1_hom)
      have hR_MA (k : Fin 5) : R.degreeOf k ≤ 1 := by
        rw [degreeOf_le_iff]; intro s hs
        have hsum_s : ∑ j ∈ s.support, s j = 1 := by
          have h := hR_hom (mem_support_iff.mp hs)
          simpa only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum] using h
        by_cases hk0 : s k = 0
        · omega
        · exact (Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hk0)).trans_eq hsum_s
      have hR0 : pderiv 0 R = 0 := by
        dsimp only [R]
        rw [map_sub, hpd0_eq, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero,
          add_zero]
        have hp0 : pderiv 0 (w1P1Poly g) = 1 := by
          unfold w1P1Poly
          simp only [map_sub, Derivation.leibniz, pderiv_C, pderiv_X_self,
            pderiv_X_of_ne (by decide : (0 : Fin 5) ≠ 1),
            pderiv_X_of_ne (by decide : (0 : Fin 5) ≠ 2),
            pderiv_X_of_ne (by decide : (0 : Fin 5) ≠ 3),
            pderiv_X_of_ne (by decide : (0 : Fin 5) ≠ 4),
            smul_eq_mul, mul_zero, add_zero, sub_zero]
        rw [hp0, mul_one, sub_self]
      have hR_eq0 : R = 0 := by
        refine w1_4var_semiInv_eq_zero hg hsum le_rfl hR_hom hR_MA hR0 one_ne_zero one_ne_zero
          one_ne_zero ?_ ?_ ?_
        · intro x; dsimp only [R]
          rw [map_sub, map_mul, eval_C, hT10 x, hlam1_one, one_mul, (eval_w1P1Poly_T hg hsum x).1]
          simp [map_sub, map_mul]
        · intro x; dsimp only [R]
          rw [map_sub, map_mul, eval_C, hT34 x, hlam3_one, one_mul, (eval_w1P1Poly_T hg hsum x).2.1]
          simp [map_sub, map_mul]
        · intro x; dsimp only [R]
          rw [map_sub, map_mul, eval_C, hT40 x, hlam4_one, one_mul, (eval_w1P1Poly_T hg hsum x).2.2]
          simp [map_sub, map_mul]
      exact ⟨rfl, α, hα, sub_eq_zero.mp hR_eq0⟩
  · -- `d = d' + 2 ≥ 2`
    exfalso
    have hpd0_eq0 : pderiv 0 P = 0 :=
      w1_4var_semiInv_eq_zero hg hsum (by omega : 1 ≤ d' + 1) (isHomogeneous_pderiv_w1 hP_hom 0)
        (fun k ↦ (pderiv_degreeOf_le_w1 0 k).trans (hP_MA k))
        (pderiv_self_eq_zero_of_deg_le_one_w1 (hP_MA 0))
        hlam1 hlam3 hlam4 hT10_d0 hT34_d0 hT40_d0
    exact hP_ne (w1_4var_semiInv_eq_zero hg hsum (by omega : 1 ≤ d' + 2) hP_hom hP_MA hpd0_eq0
      hlam1 hlam3 hlam4 hT10 hT34 hT40)

/-! ### Section 3: 15-Line `{0, 1, 3, 4}` `Dr` Kill & Unconditional `W₁`-Only Exclusion -/

private def u12V : Vertex 4 := fun j ↦ decide (j = 1 ∨ j = 2)

private theorem w1_active_vertices_trichotomy :
    ∀ u : Vertex 4, u ≠ bot4V → u 0 = false → u 3 = false →
      u = singV 1 ∨ u = singV 2 ∨ u = u12V := by decide

private theorem succAbove_01_diff_w1 :
    (∀ q : Fin 4, q ≠ 0 → (0 : Fin 5).succAbove q = (1 : Fin 5).succAbove q) ∧
    (0 : Fin 5).succAbove 0 = 1 ∧ (1 : Fin 5).succAbove 0 = 0 := by decide

private theorem succAbove_34_diff_w1 :
    (∀ q : Fin 4, q ≠ 3 → (3 : Fin 5).succAbove q = (4 : Fin 5).succAbove q) ∧
    (3 : Fin 5).succAbove 3 = 4 ∧ (4 : Fin 5).succAbove 3 = 3 := by decide

private theorem succAbove_13_vals_w1 :
    (1 : Fin 5).succAbove 0 = 0 ∧ (1 : Fin 5).succAbove 1 = 2 ∧
    (1 : Fin 5).succAbove 2 = 3 ∧ (1 : Fin 5).succAbove 3 = 4 ∧
    (3 : Fin 5).succAbove 0 = 0 ∧ (3 : Fin 5).succAbove 1 = 1 ∧
    (3 : Fin 5).succAbove 2 = 2 ∧ (3 : Fin 5).succAbove 3 = 4 := by decide

/-- **15-Line `{0, 1, 3, 4}` `Dr` Kill:**
Uses ONLY the four always-surjective faces `S0134 = {0, 1, 3, 4}` (never touches face `2`!). -/
theorem false_of_dr_w1_0134 [Infinite K]
    {Dr : MvPolynomial (Vertex 4) K} {r : ℕ} (hr1 : 1 ≤ r)
    (hDr_ne : Dr ≠ 0) (hDr_hom : Dr.IsHomogeneous r)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    {v : Vertex 4 → K} (hv_w3 : ∀ q : Fin 4, v (lagW3 q) ≠ 0)
    (hsum_eq : ∀ i ∈ S0134, ∀ j ∈ S0134, ∀ η : Vertex 5 → K,
      ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η (j.succAbove q)) Dr) :
    False := by
  -- Step 1: `(i, j) = (0, 1)` kills `u 0 = true`
  have hadj0 (η : Vertex 5 → K) : eval (lowEta η 1) Dr = eval (lowEta η 0) Dr := by
    have h := hsum_eq 0 (by decide) 1 (by decide) η
    have hsub : ∑ q : Fin 4, v (lagW3 q) *
        (eval (lowEta η ((0 : Fin 5).succAbove q)) Dr - eval (lowEta η ((1 : Fin 5).succAbove q)) Dr) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr h
    rw [Finset.sum_eq_single 0] at hsub
    · rw [succAbove_01_diff_w1.2.1, succAbove_01_diff_w1.2.2] at hsub
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (hv_w3 0))
    · intro q _ hq0; rw [succAbove_01_diff_w1.1 q hq0, sub_self, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ 0) h'
  -- Step 2: `(i, j) = (3, 4)` kills `u 3 = true`
  have hadj3 (η : Vertex 5 → K) : eval (lowEta η 4) Dr = eval (lowEta η 3) Dr := by
    have h := hsum_eq 3 (by decide) 4 (by decide) η
    have hsub : ∑ q : Fin 4, v (lagW3 q) *
        (eval (lowEta η ((3 : Fin 5).succAbove q)) Dr - eval (lowEta η ((4 : Fin 5).succAbove q)) Dr) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr h
    rw [Finset.sum_eq_single 3] at hsub
    · rw [succAbove_34_diff_w1.2.1, succAbove_34_diff_w1.2.2] at hsub
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (hv_w3 3))
    · intro q _ hq3; rw [succAbove_34_diff_w1.1 q hq3, sub_self, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ 3) h'
  have hdeg0 (u : Vertex 4) (hu : u 0 = true) : Dr.degreeOf u = 0 :=
    degreeOf_eq_zero_of_dr_adj_eq (k := 0) hDr_top hadj0 hu
  have hdeg3 (u : Vertex 4) (hu : u 3 = true) : Dr.degreeOf u = 0 :=
    degreeOf_eq_zero_of_dr_adj_eq (k := 3) hDr_top hadj3 hu
  -- Therefore `eval w Dr` depends ONLY on `(w (singV 1), w (singV 2), w u12V)`!
  have hev_congr {w₁ w₂ : Vertex 4 → K}
      (h1 : w₁ (singV 1) = w₂ (singV 1)) (h2 : w₁ (singV 2) = w₂ (singV 2))
      (h12 : w₁ u12V = w₂ u12V) : eval w₁ Dr = eval w₂ Dr := by
    rw [Dr.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]
    congr 1
    refine Finsupp.prod_congr fun u hu ↦ ?_
    have hpos : 0 < s u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
    have hdeg_ne : Dr.degreeOf u ≠ 0 := by
      have hle := monomial_le_degreeOf u hs; omega
    have hbot : u ≠ bot4V := fun h ↦ hdeg_ne (by subst h; exact hDr_bot)
    have hu0 : u 0 = false := by
      cases h : u 0 with
      | false => rfl
      | true => exact absurd (hdeg0 u h) hdeg_ne
    have hu3 : u 3 = false := by
      cases h : u 3 with
      | false => rfl
      | true => exact absurd (hdeg3 u h) hdeg_ne
    rcases w1_active_vertices_trichotomy u hbot hu0 hu3 with rfl | rfl | rfl
    · rw [h1]
    · rw [h2]
    · rw [h12]
  -- Step 3: `(i, j) = (1, 3)` gives `v₁ Dr(2) + v₂ Dr(3) = v₁ Dr(1) + v₂ Dr(2)`!
  have h13 (η : Vertex 5 → K) :
      v (lagW3 1) * eval (lowEta η 2) Dr + v (lagW3 2) * eval (lowEta η 3) Dr =
      v (lagW3 1) * eval (lowEta η 1) Dr + v (lagW3 2) * eval (lowEta η 2) Dr := by
    have h := hsum_eq 1 (by decide) 3 (by decide) η
    simp only [Fin.sum_univ_four, succAbove_13_vals_w1] at h
    linear_combination h
  have hDr_zero : eval 0 Dr = 0 := eval_zero_of_isHomogeneous_pos_w1 hr1 hDr_hom
  -- Step 4: Independence of `u12V` via `η` supported on `{2}, {3}, {2,3}` (`ins 1 false {singV 1, singV 2, u12V}`)
  set S_2 : Vertex 5 := Fin.insertNth 1 false (singV 1)
  set S_3 : Vertex 5 := Fin.insertNth 1 false (singV 2)
  set S_23 : Vertex 5 := Fin.insertNth 1 false u12V
  have hs1_top : singV 1 ≠ top4V := by decide
  have hs2_top : singV 2 ≠ top4V := by decide
  have hu12_top : u12V ≠ top4V := by decide
  have hind_u12 (w : Vertex 4 → K) : eval w Dr = eval (update w u12V 0) Dr := by
    let η : K → Vertex 5 → K := fun t S ↦
      if S = S_2 then w (singV 1)
      else if S = S_3 then w (singV 2)
      else if S = S_23 then t else 0
    have h1_ev (t : K) : eval (lowEta (η t) 1) Dr = eval (update w u12V t) Dr := by
      refine hev_congr ?_ ?_ ?_
      · simp [lowEta, η, S_2, hs1_top, show singV 1 ≠ u12V by decide]
      · simp [lowEta, η, S_2, S_3, hs2_top, show S_3 ≠ S_2 by decide, show singV 2 ≠ u12V by decide]
      · simp [lowEta, η, S_2, S_3, S_23, hu12_top, show S_23 ≠ S_2 by decide, show S_23 ≠ S_3 by decide]
    have h2_ev (t : K) : eval (lowEta (η t) 2) Dr = eval (lowEta (η 0) 2) Dr := by
      refine hev_congr ?_ ?_ ?_ <;>
      · simp [lowEta, η, S_2, S_3, S_23, hs1_top, hs2_top, hu12_top,
          show (Fin.insertNth 2 false (singV 1) : Vertex 5) ≠ S_23 by decide,
          show (Fin.insertNth 2 false (singV 2) : Vertex 5) ≠ S_23 by decide,
          show (Fin.insertNth 2 false u12V : Vertex 5) ≠ S_23 by decide]
    have h3_ev (t : K) : eval (lowEta (η t) 3) Dr = eval (lowEta (η 0) 3) Dr := by
      refine hev_congr ?_ ?_ ?_ <;>
      · simp [lowEta, η, S_2, S_3, S_23, hs1_top, hs2_top, hu12_top,
          show (Fin.insertNth 3 false (singV 1) : Vertex 5) ≠ S_23 by decide,
          show (Fin.insertNth 3 false (singV 2) : Vertex 5) ≠ S_23 by decide,
          show (Fin.insertNth 3 false u12V : Vertex 5) ≠ S_23 by decide]
    have h_w := h13 (η (w u12V))
    have h_0 := h13 (η 0)
    rw [h1_ev, h2_ev, h3_ev, update_eq_self] at h_w
    rw [h1_ev] at h_0
    have hdiff : v (lagW3 1) * (eval w Dr - eval (update w u12V 0) Dr) = 0 := by
      linear_combination h_0 - h_w
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (hv_w3 1))
  -- Step 5: Kill `(a, 0, 0)` and then `(a, b, 0)` via `η` supported on `{1}, {2}`!
  set S_1 : Vertex 5 := Fin.insertNth 3 false (singV 1)
  set S_2' : Vertex 5 := Fin.insertNth 3 false (singV 2)
  let ηAB : K → K → Vertex 5 → K := fun a b S ↦
    if S = S_1 then a else if S = S_2' then b else 0
  let pAB : K → K → Vertex 4 → K := fun a b u ↦
    if u = singV 1 then a else if u = singV 2 then b else 0
  have h1_AB (a b : K) : eval (lowEta (ηAB a b) 1) Dr = eval (pAB b 0) Dr := by
    refine hev_congr ?_ ?_ ?_
    · simp [lowEta, ηAB, pAB, S_1, S_2', hs1_top,
        show (Fin.insertNth 1 false (singV 1) : Vertex 5) = S_2' by decide,
        show S_2' ≠ S_1 by decide]
    · simp [lowEta, ηAB, pAB, S_1, S_2', hs2_top,
        show (Fin.insertNth 1 false (singV 2) : Vertex 5) ≠ S_1 by decide,
        show (Fin.insertNth 1 false (singV 2) : Vertex 5) ≠ S_2' by decide,
        show singV 2 ≠ singV 1 by decide]
    · simp [lowEta, ηAB, pAB, S_1, S_2', hu12_top,
        show (Fin.insertNth 1 false u12V : Vertex 5) ≠ S_1 by decide,
        show (Fin.insertNth 1 false u12V : Vertex 5) ≠ S_2' by decide,
        show u12V ≠ singV 1 by decide, show u12V ≠ singV 2 by decide]
  have h2_AB (a b : K) : eval (lowEta (ηAB a b) 2) Dr = eval (pAB a 0) Dr := by
    refine hev_congr ?_ ?_ ?_
    · simp [lowEta, ηAB, pAB, S_1, hs1_top,
        show (Fin.insertNth 2 false (singV 1) : Vertex 5) = S_1 by decide]
    · simp [lowEta, ηAB, pAB, S_1, S_2', hs2_top,
        show (Fin.insertNth 2 false (singV 2) : Vertex 5) ≠ S_1 by decide,
        show (Fin.insertNth 2 false (singV 2) : Vertex 5) ≠ S_2' by decide,
        show singV 2 ≠ singV 1 by decide]
    · simp [lowEta, ηAB, pAB, S_1, S_2', hu12_top,
        show (Fin.insertNth 2 false u12V : Vertex 5) ≠ S_1 by decide,
        show (Fin.insertNth 2 false u12V : Vertex 5) ≠ S_2' by decide,
        show u12V ≠ singV 1 by decide, show u12V ≠ singV 2 by decide]
  have h3_AB (a b : K) : eval (lowEta (ηAB a b) 3) Dr = eval (pAB a b) Dr := by
    refine hev_congr ?_ ?_ ?_
    · simp [lowEta, ηAB, pAB, S_1, hs1_top]
    · simp [lowEta, ηAB, pAB, S_1, S_2', hs2_top,
        show S_2' ≠ S_1 by decide, show singV 2 ≠ singV 1 by decide]
    · simp [lowEta, ηAB, pAB, S_1, S_2', hu12_top,
        show (Fin.insertNth 3 false u12V : Vertex 5) ≠ S_1 by decide,
        show (Fin.insertNth 3 false u12V : Vertex 5) ≠ S_2' by decide,
        show u12V ≠ singV 1 by decide, show u12V ≠ singV 2 by decide]
  have hp00 : eval (pAB 0 0) Dr = 0 := by
    have h : pAB 0 0 = 0 := by funext u; dsimp only [pAB]; split_ifs <;> rfl
    rw [h, hDr_zero]
  have hpA0 (a : K) : eval (pAB a 0) Dr = 0 := by
    have h := h13 (ηAB a 0)
    rw [h1_AB, h2_AB, h3_AB, hp00, mul_zero, zero_add] at h
    have h' : v (lagW3 1) * eval (pAB a 0) Dr = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (hv_w3 1)
  have hpAB (a b : K) : eval (pAB a b) Dr = 0 := by
    have h := h13 (ηAB a b)
    rw [h1_AB, h2_AB, h3_AB, hpA0 b, hpA0 a, mul_zero, mul_zero, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hv_w3 2)
  apply hDr_ne
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_zero, hind_u12 w]
  have heq_p : eval (update w u12V 0) Dr = eval (pAB (w (singV 1)) (w (singV 2))) Dr := by
    refine hev_congr ?_ ?_ ?_
    · simp [pAB, show singV 1 ≠ u12V by decide]
    · simp [pAB, show singV 2 ≠ u12V by decide, show singV 2 ≠ singV 1 by decide]
    · simp [pAB, show u12V ≠ singV 1 by decide, show u12V ≠ singV 2 by decide]
  rw [heq_p, hpAB]

-- Helper lemmas for UFD `gcd` factorization & `rename w1QuotV` descent:

private theorem isHomogeneous_of_dvd_w1 {σ : Type*} {F P : MvPolynomial σ K} {d : ℕ}
    (hF_hom : F.IsHomogeneous d) (hF_ne : F ≠ 0) (hP_dvd : P ∣ F) :
    ∃ dP : ℕ, P.IsHomogeneous dP := by
  classical
  obtain ⟨Q, hQ⟩ := hP_dvd
  have hP_ne : P ≠ 0 := fun h0 ↦ hF_ne (by rw [hQ, h0, zero_mul])
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hF_ne (by rw [hQ, h0, mul_zero])
  set dP := P.totalDegree
  set dQ := Q.totalDegree
  refine ⟨dP, ?_⟩
  -- Compare lowest and highest homogeneous components of `P` and `Q`:
  have hexP_min : ∃ m, homogPartBT m P ≠ 0 := exists_homogPartBT_ne_zero hP_ne
  have hexQ_min : ∃ m, homogPartBT m Q ≠ 0 := exists_homogPartBT_ne_zero hQ_ne
  set pMin := Nat.find hexP_min
  set qMin := Nat.find hexQ_min
  have hpMin_ne : homogPartBT pMin P ≠ 0 := Nat.find_spec hexP_min
  have hqMin_ne : homogPartBT qMin Q ≠ 0 := Nat.find_spec hexQ_min
  have hpMin_lt : ∀ m < pMin, homogPartBT m P = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexP_min hm hne
  have hqMin_lt : ∀ m < qMin, homogPartBT m Q = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexQ_min hm hne
  have hmul_min : homogPartBT (pMin + qMin) F = homogPartBT pMin P * homogPartBT qMin Q := by
    rw [hQ]
    ext s
    rw [coeff_homogPartBT]
    by_cases hs : s.sum (fun _ e ↦ e) = pMin + qMin
    · rw [ite_eq_left hs, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [coeff_homogPartBT, coeff_homogPartBT]
      have hsum_ab : ab.1.sum (fun _ e ↦ e) + ab.2.sum (fun _ e ↦ e) = pMin + qMin := by
        rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hab, hs]
      by_cases h1 : ab.1.sum (fun _ e ↦ e) = pMin
      · have h2 : ab.2.sum (fun _ e ↦ e) = qMin := by omega
        rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right h1, zero_mul]
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have hc : P.coeff ab.1 = 0 := by
            have h0 := congrArg (fun R ↦ R.coeff ab.1) (hpMin_lt _ hlt)
            rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at h0; exact h0
          rw [hc, zero_mul]
        · have h2lt : ab.2.sum (fun _ e ↦ e) < qMin := by omega
          have hc : Q.coeff ab.2 = 0 := by
            have h0 := congrArg (fun R ↦ R.coeff ab.2) (hqMin_lt _ h2lt)
            rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at h0; exact h0
          rw [hc, mul_zero]
    · rw [ite_eq_right hs]
      symm
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [coeff_homogPartBT, coeff_homogPartBT]
      split_ifs with h1 h2
      · exfalso; apply hs
        rw [← hab, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2]
      · simp
      · simp
      · simp
  have hmin_eq_d : pMin + qMin = d := by
    have hne : homogPartBT (pMin + qMin) F ≠ 0 := by rw [hmul_min]; exact mul_ne_zero hpMin_ne hqMin_ne
    obtain ⟨s, hs⟩ : ∃ s, (homogPartBT (pMin + qMin) F).coeff s ≠ 0 := by
      by_contra hall; push_neg at hall; exact hne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
    rw [coeff_homogPartBT] at hs
    split_ifs at hs with hsum_s
    · have hF_s := hF_hom hs
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hF_s
      exact hsum_s.symm.trans hF_s
    · exact absurd rfl hs
  -- Similarly `dP + dQ = d`!
  have hdeg_le_d : dP + dQ ≤ d := by
    have hPsupp_ne : P.support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hP_ne (by ext s; rw [AddMonoidAlgebra.coeff_zero]; by_contra hne; exact absurd (h ▸ mem_support_iff.mpr hne) (Finset.notMem_empty s))
    have hQsupp_ne : Q.support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hQ_ne (by ext s; rw [AddMonoidAlgebra.coeff_zero]; by_contra hne; exact absurd (h ▸ mem_support_iff.mpr hne) (Finset.notMem_empty s))
    obtain ⟨sP, hsP, hdP⟩ := Finset.exists_mem_eq_sup P.support hPsupp_ne
      (fun s ↦ s.sum fun _ e ↦ e)
    obtain ⟨sQ, hsQ, hdQ⟩ := Finset.exists_mem_eq_sup Q.support hQsupp_ne
      (fun s ↦ s.sum fun _ e ↦ e)
    -- `homogPartBT dP P * homogPartBT dQ Q = homogPartBT (dP + dQ) F`
    have hpMax_ne : homogPartBT dP P ≠ 0 := by
      intro h0
      have hc := congrArg (fun R ↦ R.coeff sP) h0
      rw [coeff_homogPartBT, ite_eq_left (by change sP.sum _ = dP; exact hdP.symm),
        AddMonoidAlgebra.coeff_zero] at hc
      exact mem_support_iff.mp hsP hc
    have hqMax_ne : homogPartBT dQ Q ≠ 0 := by
      intro h0
      have hc := congrArg (fun R ↦ R.coeff sQ) h0
      rw [coeff_homogPartBT, ite_eq_left (by change sQ.sum _ = dQ; exact hdQ.symm),
        AddMonoidAlgebra.coeff_zero] at hc
      exact mem_support_iff.mp hsQ hc
    have hmul_max : homogPartBT (dP + dQ) F = homogPartBT dP P * homogPartBT dQ Q := by
      rw [hQ]; ext s; rw [coeff_homogPartBT]
      by_cases hs : s.sum (fun _ e ↦ e) = dP + dQ
      · rw [ite_eq_left hs, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ab hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        rw [coeff_homogPartBT, coeff_homogPartBT]
        have hsum_ab : ab.1.sum (fun _ e ↦ e) + ab.2.sum (fun _ e ↦ e) = dP + dQ := by
          rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hab, hs]
        by_cases h1 : ab.1.sum (fun _ e ↦ e) = dP
        · have h2 : ab.2.sum (fun _ e ↦ e) = dQ := by omega
          rw [ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right h1, zero_mul]
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have h2gt : dQ < ab.2.sum (fun _ e ↦ e) := by omega
            have hc : Q.coeff ab.2 = 0 := by
              by_contra hne
              have hle : ab.2.sum (fun _ e ↦ e) ≤ dQ :=
                Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hne)
              omega
            rw [hc, mul_zero]
          · have hc : P.coeff ab.1 = 0 := by
              by_contra hne
              have hle : ab.1.sum (fun _ e ↦ e) ≤ dP :=
                Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hne)
              omega
            rw [hc, zero_mul]
      · rw [ite_eq_right hs]; symm; rw [coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        rw [coeff_homogPartBT, coeff_homogPartBT]
        split_ifs with h1 h2
        · exfalso; apply hs
          rw [← hab, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2]
        · simp
        · simp
        · simp
    have hne : homogPartBT (dP + dQ) F ≠ 0 := by rw [hmul_max]; exact mul_ne_zero hpMax_ne hqMax_ne
    obtain ⟨s, hs⟩ : ∃ s, (homogPartBT (dP + dQ) F).coeff s ≠ 0 := by
      by_contra hall; push_neg at hall; exact hne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
    rw [coeff_homogPartBT] at hs
    split_ifs at hs with hsum_s
    · have hF_s := hF_hom hs
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hF_s
      exact le_of_eq (hsum_s.symm.trans hF_s)
    · exact absurd rfl hs
  have hpMin_le : pMin ≤ dP := by
    obtain ⟨s, hs⟩ : ∃ s, (homogPartBT pMin P).coeff s ≠ 0 := by
      by_contra hall; push_neg at hall; exact hpMin_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
    rw [coeff_homogPartBT] at hs
    split_ifs at hs with hsum_s
    · rw [← hsum_s]
      exact Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hs)
    · exact absurd rfl hs
  have hqMin_le : qMin ≤ dQ := by
    obtain ⟨s, hs⟩ : ∃ s, (homogPartBT qMin Q).coeff s ≠ 0 := by
      by_contra hall; push_neg at hall; exact hqMin_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
    rw [coeff_homogPartBT] at hs
    split_ifs at hs with hsum_s
    · rw [← hsum_s]
      exact Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hs)
    · exact absurd rfl hs
  have hp_eq : pMin = dP := by omega
  intro s hs
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]
  have hle : s.sum (fun _ e ↦ e) ≤ dP :=
    Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hs)
  have hge : pMin ≤ s.sum (fun _ e ↦ e) := by
    by_contra hlt
    have h0 := congrArg (fun R ↦ R.coeff s) (hpMin_lt (s.sum fun _ e ↦ e) (by omega))
    rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at h0
    exact hs h0
  omega

private theorem degreeOf_eq_zero_of_relPrime_inv_w1 [Infinite K]
    {P R : MvPolynomial (Vertex 4) K} (hP_ne : P ≠ 0) (hR_ne : R ≠ 0)
    (hRP : IsRelPrime P R) {v : Vertex 4} (hP_deg : P.degreeOf v ≤ 1) (hR_deg : R.degreeOf v ≤ 1)
    (hinv : ∀ (w : Vertex 4 → K) (t : K),
      eval (w + t • Pi.single v 1) P * eval w R = eval w P * eval (w + t • Pi.single v 1) R) :
    P.degreeOf v = 0 ∧ R.degreeOf v = 0 := by
  have hpd_eq : pderiv v P * R = P * pderiv v R := by
    refine MvPolynomial.funext fun w ↦ ?_
    simp only [map_mul]
    have h1 := hinv w 1
    have hupd : w + (1 : K) • Pi.single v 1 = update w v (w v + 1) := by
      funext u; by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    rw [hupd] at h1
    have hP1 := eval_update_of_degreeOf_le_one hP_deg w (w v + 1)
    have hP0 := eval_update_of_degreeOf_le_one hP_deg w (w v)
    rw [update_eq_self] at hP0
    have hR1 := eval_update_of_degreeOf_le_one hR_deg w (w v + 1)
    have hR0 := eval_update_of_degreeOf_le_one hR_deg w (w v)
    rw [update_eq_self] at hR0
    linear_combination h1 - hP1 * eval w R + hP0 * eval w R + eval w P * hR1 - eval w P * hR0
  have hP0 : pderiv v P = 0 := by
    by_contra hne
    have hdvd : P ∣ pderiv v P := hRP.dvd_of_dvd_mul_right ⟨pderiv v R, hpd_eq⟩
    obtain ⟨Q, hQ⟩ := hdvd
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hne (by rw [hQ, h0, mul_zero])
    have hdeg_sum : (pderiv v P).degreeOf v = P.degreeOf v + Q.degreeOf v := by
      rw [hQ, MvPolynomial.degreeOf_mul_eq hP_ne hQ_ne]
    have hpd_zero : (pderiv v P).degreeOf v = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [degreeOf_le_iff]
      intro m hm
      rw [mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hne' : P.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hm (by simp [h0])
      have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne')).trans hP_deg
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
      omega
    have hP_deg0 : P.degreeOf v = 0 := by omega
    apply hne
    ext m
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv]
    have h0 : P.coeff (m + Finsupp.single v 1) = 0 := by
      by_contra hne'
      have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne')).trans_eq hP_deg0
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
      omega
    simp [h0]
  have hR0 : pderiv v R = 0 := by
    rw [hP0, zero_mul] at hpd_eq
    exact (mul_eq_zero.mp hpd_eq.symm).resolve_left hP_ne
  constructor
  · apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro m hm
    by_contra hpos
    have h1 : m v = 1 := by have hle := (monomial_le_degreeOf v hm).trans hP_deg; omega
    have hc := congrArg (fun F ↦ F.coeff (m - Finsupp.single v 1)) hP0
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
    have hadd : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext u; by_cases huv : u = v
      · subst huv; simp [h1]
      · simp [huv]
    rw [hadd] at hc; simp [h1] at hc
    exact mem_support_iff.mp hm hc
  · apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro m hm
    by_contra hpos
    have h1 : m v = 1 := by have hle := (monomial_le_degreeOf v hm).trans hR_deg; omega
    have hc := congrArg (fun F ↦ F.coeff (m - Finsupp.single v 1)) hR0
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
    have hadd : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext u; by_cases huv : u = v
      · subst huv; simp [h1]
      · simp [huv]
    rw [hadd] at hc; simp [h1] at hc
    exact mem_support_iff.mp hm hc

private def w1QuotIdx : Vertex 4 → Option (Fin 5) := fun v ↦
  if v = bot4V then some 0
  else if v = lagW3 0 then some 1
  else if v = lagW3 1 then some 2
  else if v = lagW3 2 then some 3
  else if v = lagW3 3 then some 4
  else none

private theorem w1QuotIdx_w1QuotV : ∀ k : Fin 5, w1QuotIdx (w1QuotV k) = some k := by decide

private theorem w1QuotIdx_none_iff :
    ∀ v : Vertex 4, w1QuotIdx v = none ↔ (v = top4V ∨ (1 ≤ Cube.weight v ∧ Cube.weight v ≤ 2)) := by
  decide

private theorem w1QuotIdx_ne_none_exists :
    ∀ v : Vertex 4, w1QuotIdx v ≠ none → ∃ k : Fin 5, v = w1QuotV k := by decide

private theorem exists_rename_w1QuotV {F : MvPolynomial (Vertex 4) K}
    (hdeg : ∀ v : Vertex 4, v = top4V ∨ (1 ≤ Cube.weight v ∧ Cube.weight v ≤ 2) → F.degreeOf v = 0) :
    ∃ p : MvPolynomial (Fin 5) K, rename w1QuotV p = F := by
  classical
  let proj : Vertex 4 → MvPolynomial (Fin 5) K := fun v ↦
    match w1QuotIdx v with
    | some k => X k
    | none => 0
  refine ⟨aeval proj F, ?_⟩
  have hcomp (v : Vertex 4) (hv : w1QuotIdx v ≠ none) :
      rename w1QuotV (proj v) = X v := by
    obtain ⟨k, rfl⟩ := w1QuotIdx_ne_none_exists v hv
    simp [proj, w1QuotIdx_w1QuotV k]
  conv_lhs => arg 2; rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [aeval_monomial, algebraMap_eq, map_mul, rename_C, Finsupp.prod, map_prod,
    monomial_eq, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv_ne : w1QuotIdx v ≠ none := by
    intro hnone
    have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle := (monomial_le_degreeOf v hs).trans_eq (hdeg v ((w1QuotIdx_none_iff v).mp hnone))
    omega
  rw [map_pow, hcomp v hv_ne]

private theorem isHomogeneous_of_rename_w1 {p : MvPolynomial (Fin 5) K} {d : ℕ}
    (h : (rename w1QuotV p).IsHomogeneous d) : p.IsHomogeneous d := by
  intro s hs
  have hs' : (rename w1QuotV p).coeff (Finsupp.mapDomain w1QuotV s) ≠ 0 := by
    rw [coeff_rename_mapDomain w1QuotV w1QuotV_injective]; exact hs
  have hsum := h hs'
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hsum ⊢
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum
  exact hsum

private theorem degreeOf_of_rename_w1 {p : MvPolynomial (Fin 5) K} (k : Fin 5) :
    p.degreeOf k ≤ (rename w1QuotV p).degreeOf (w1QuotV k) := by
  rw [degreeOf_le_iff]
  intro s hs
  have hs' : Finsupp.mapDomain w1QuotV s ∈ (rename w1QuotV p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain w1QuotV w1QuotV_injective]
    exact mem_support_iff.mp hs
  have hle := monomial_le_degreeOf (w1QuotV k) hs'
  have heq : (Finsupp.mapDomain w1QuotV s) (w1QuotV k) = s k := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_eq_single k]
    · simp
    · intro b _ hb; rw [Finsupp.single_apply]; exact ite_eq_right fun h ↦ absurd (w1QuotV_injective h) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [heq] at hle

private theorem isRelPrime_of_rename_w1 {p r : MvPolynomial (Fin 5) K}
    (hRP : IsRelPrime (rename w1QuotV p) (rename w1QuotV r)) : IsRelPrime p r := by
  let proj : Vertex 4 → MvPolynomial (Fin 5) K := fun v ↦
    match w1QuotIdx v with
    | some k => X k
    | none => 0
  have hleft_inv (f : MvPolynomial (Fin 5) K) : aeval proj (rename w1QuotV f) = f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a k ih =>
      rw [map_mul, map_mul, ih, rename_X, aeval_X]
      dsimp only [proj]; rw [w1QuotIdx_w1QuotV k]
  intro d hdp hdr
  have hu := hRP (map_dvd (rename w1QuotV) hdp) (map_dvd (rename w1QuotV) hdr)
  obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
  refine isUnit_iff_exists_inv.mpr ⟨aeval proj u, ?_⟩
  have h1 := congrArg (aeval proj) hu_eq
  rw [map_mul, map_one, hleft_inv] at h1
  exact h1

private theorem eval_aeval_w1 {σ τ : Type*} (f : σ → MvPolynomial τ K) (x : τ → K)
    (P : MvPolynomial σ K) :
    eval x (aeval f P) = eval (fun s ↦ eval x (f s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem isRelPrime_aeval_w1A5Poly [Infinite K] {g : Fin 4 → K}
    (hg : ∀ r : Fin 4, g r ≠ 0) (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    {i : Fin 5} (hi : i ∈ S0134) {p r : MvPolynomial (Fin 5) K} (hRP : IsRelPrime p r) :
    IsRelPrime (aeval (w1A5Poly g i) p) (aeval (w1A5Poly g i) r) := by
  let fLin : (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
    { toFun := w1A5Mat g i
      map_add' := fun e₁ e₂ ↦ by
        funext k; unfold w1A5Mat; simp only [Pi.add_apply]; split_ifs
        · rfl
        · simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c e ↦ by
        funext k; unfold w1A5Mat; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
        · rfl
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring }
  have hbij : Function.Bijective fLin :=
    ⟨w1A5Mat_injective_0134 hg hsum hi, w1A5Mat_surjective_0134 hg hsum hi⟩
  let eEquiv := LinearEquiv.ofBijective fLin hbij
  let invPoly : Fin 5 → MvPolynomial (Fin 5) K := fun k ↦
    ∑ s : Fin 5, C (eEquiv.symm (Pi.single s 1) k) * X s
  have heval_inv (y : Fin 5 → K) (k : Fin 5) : eval y (invPoly k) = eEquiv.symm y k := by
    classical
    dsimp only [invPoly]
    rw [map_sum]
    have hy : y = ∑ s : Fin 5, y s • Pi.single s (1 : K) := by
      funext t; simp [Finset.sum_apply, Pi.single_apply]
    have hlin := congrFun (_root_.map_sum eEquiv.symm.toLinearMap
      (fun s : Fin 5 ↦ y s • Pi.single s (1 : K)) Finset.univ) k
    rw [← hy] at hlin
    change eEquiv.symm y k = ∑ s : Fin 5, (eEquiv.symm (y s • Pi.single s 1)) k at hlin
    rw [hlin]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, eval_C, eval_X, map_smul]
    change eEquiv.symm (Pi.single s 1) k * y s = y s * eEquiv.symm (Pi.single s 1) k
    ring
  have hcomp_left (f : MvPolynomial (Fin 5) K) :
      aeval invPoly (aeval (w1A5Poly g i) f) = f := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [eval_aeval_w1, eval_aeval_w1]
    have harg : (fun s ↦ eval (fun t ↦ eval y (invPoly t)) (w1A5Poly g i s)) = y := by
      funext k
      rw [eval_w1A5Poly]
      have hfn : (fun t ↦ eval y (invPoly t)) = eEquiv.symm y := funext (heval_inv y)
      rw [hfn]
      exact congrFun (eEquiv.apply_symm_apply y) k
    rw [harg]
  have hcomp_right (f : MvPolynomial (Fin 5) K) :
      aeval (w1A5Poly g i) (aeval invPoly f) = f := by
    refine MvPolynomial.funext fun e ↦ ?_
    rw [eval_aeval_w1, eval_aeval_w1]
    have harg : (fun s ↦ eval (fun t ↦ eval e (w1A5Poly g i t)) (invPoly s)) = e := by
      funext k
      rw [heval_inv]
      have hfn : (fun t ↦ eval e (w1A5Poly g i t)) = eEquiv e := funext (eval_w1A5Poly g i e)
      rw [hfn]
      exact congrFun (eEquiv.symm_apply_apply e) k
    rw [harg]
  intro d hdp hdr
  have hd_p : aeval invPoly d ∣ p := by
    rw [← hcomp_left p]; exact map_dvd (aeval invPoly) hdp
  have hd_r : aeval invPoly d ∣ r := by
    rw [← hcomp_left r]; exact map_dvd (aeval invPoly) hdr
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hRP hd_p hd_r)
  refine isUnit_iff_exists_inv.mpr ⟨aeval (w1A5Poly g i) u, ?_⟩
  have h1 := congrArg (aeval (w1A5Poly g i)) hu
  rw [map_mul, map_one, hcomp_right] at h1
  exact h1

private theorem isHomogeneous_aeval_w1A5Poly {g : Fin 4 → K} (i : Fin 5)
    {p : MvPolynomial (Fin 5) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (aeval (w1A5Poly g i) p).IsHomogeneous d := by
  have hlin (k : Fin 5) : (w1A5Poly g i k).IsHomogeneous 1 := by
    unfold w1A5Poly
    refine IsHomogeneous.sum Finset.univ _ _ fun r _ ↦ ?_
    simpa using (isHomogeneous_C (σ := Fin 5) (w1A5Mat g i (Pi.single r 1) k)).mul (isHomogeneous_X K r)
  conv_lhs => rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum p.support _ _ fun s hs ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  have hsum : s.sum (fun _ e ↦ e) = d := by
    have h := hp (mem_support_iff.mp hs)
    simpa only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] using h
  have hprod : (s.prod fun k e ↦ w1A5Poly g i k ^ e).IsHomogeneous d := by
    rw [← hsum, Finsupp.prod, Finsupp.sum]
    have hgen : ∀ (t : Finset (Fin 5)),
        (∏ k ∈ t, w1A5Poly g i k ^ s k).IsHomogeneous (∑ k ∈ t, s k) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using isHomogeneous_one (Fin 5) K
      | cons a t ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have hpow : (w1A5Poly g i a ^ s a).IsHomogeneous (s a) := by
          simpa using (hlin a).pow (s a)
        exact hpow.mul ih
    exact hgen s.support
  simpa using (isHomogeneous_C (σ := Fin 5) (p.coeff s)).mul hprod

private theorem eq_C_mul_of_dvd_same_deg_w1 {σ : Type*} {F G : MvPolynomial σ K} {d : ℕ}
    (hF_ne : F ≠ 0) (hG_ne : G ≠ 0) (hF_hom : F.IsHomogeneous d) (hG_hom : G.IsHomogeneous d)
    (hdvd : F ∣ G) : ∃ c : K, c ≠ 0 ∧ G = C c * F := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hG_ne (by rw [hQ, h0, mul_zero])
  obtain ⟨dQ, hQ_hom⟩ := isHomogeneous_of_dvd_w1 hG_hom hG_ne ⟨F, by rw [hQ, mul_comm]⟩
  have hmul_hom : G.IsHomogeneous (d + dQ) := by rw [hQ]; exact hF_hom.mul hQ_hom
  have hdQ0 : dQ = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, G.coeff s ≠ 0 := by
      by_contra hall; push Not at hall; exact hG_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
    have h1 := hG_hom hs
    have h2 := hmul_hom hs
    omega
  rw [hdQ0] at hQ_hom
  have hQC := isHomogeneous_zero_eq_C_w1 hQ_hom
  refine ⟨Q.coeff 0, ?_, ?_⟩
  · intro h0; apply hQ_ne; rw [hQC, h0, map_zero]
  · calc G = F * Q := hQ
      _ = Q * F := mul_comm _ _
      _ = C (Q.coeff 0) * F := by rw [← hQC]

private theorem w1DualCov_tauUp_eq_0134 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {g : Fin 4 → K} (hg : ∀ r : Fin 4, g r ≠ 0) (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    (hW1 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) = ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (singV p)))
    {i j : Fin 5} (hi : i ∈ S0134) (hj : j ∈ S0134) (η : Vertex 5 → K) :
    ∑ r : Vertex 4, w1DualCov g r * tauUp Q b η i r =
      ∑ r : Vertex 4, w1DualCov g r * tauUp Q b η j r := by
  let e : Fin 5 → K := fun k ↦ η (sing5V k)
  have hval (m : Fin 5) :
      ∑ r : Vertex 4, w1DualCov g r * tauUp Q b η m r = eval (w1A5Mat g m e) (w1P1Poly g) := by
    have huniv : (Finset.univ : Finset (Vertex 4)) =
        ({bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) ∪
        (Finset.univ \ {bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3}) := by
      ext v; simp [em]
    rw [huniv, Finset.sum_union Finset.disjoint_sdiff]
    have hrest : ∑ v ∈ Finset.univ \ ({bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)),
        w1DualCov g v * tauUp Q b η m v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hv
      have h0 : w1DualCov g v = 0 := by unfold w1DualCov; simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
      rw [h0, zero_mul]
    rw [hrest, add_zero]
    simp only [Finset.sum_insert (show bot4V ∉ ({lagW3 0, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide),
      Finset.sum_insert (show lagW3 0 ∉ ({lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide),
      Finset.sum_insert (show lagW3 1 ∉ ({lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide),
      Finset.sum_insert (show lagW3 2 ∉ ({lagW3 3} : Finset (Vertex 4)) by decide),
      Finset.sum_singleton]
    have hb : w1DualCov g bot4V = 1 := by unfold w1DualCov; simp
    have hτ_bot : tauUp Q b η m bot4V = e m := by
      unfold tauUp; rw [ite_eq_left (wt_ins_true_bot4V_lt4_w1 m), ins_true_bot4V_eq_sing5V]
    have hτ_w3 (q : Fin 4) : tauUp Q b η m (lagW3 q) = w1A5Mat g m e q.succ := by
      rw [hW1]
      unfold w1A5Mat
      simp only [Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ins_false_singV_eq_sing5V]
    rw [hb, w1DualCov_lagW3 g 0, w1DualCov_lagW3 g 1, w1DualCov_lagW3 g 2, w1DualCov_lagW3 g 3,
      hτ_bot, hτ_w3 0, hτ_w3 1, hτ_w3 2, hτ_w3 3]
    unfold w1P1Poly
    simp only [map_sub, map_mul, eval_C, eval_X]
    have hA0 : w1A5Mat g m e 0 = e m := by unfold w1A5Mat; simp
    have hs0 : (0 : Fin 4).succ = (1 : Fin 5) := rfl
    have hs1 : (1 : Fin 4).succ = (2 : Fin 5) := rfl
    have hs2 : (2 : Fin 4).succ = (3 : Fin 5) := rfl
    have hs3 : (3 : Fin 4).succ = (4 : Fin 5) := rfl
    rw [hA0, hs0, hs1, hs2, hs3]; ring
  have heq0 (m : Fin 5) (hm : m ∈ S0134) :
      eval (w1A5Mat g m e) (w1P1Poly g) = eval (w1A5Mat g 0 e) (w1P1Poly g) := by
    have hT := eval_w1P1Poly_T hg hsum
    have h4 : eval (w1A5Mat g 4 e) (w1P1Poly g) = eval (w1A5Mat g 0 e) (w1P1Poly g) := by
      rw [← w1T40_comp_A0 hg hsum e]; exact (hT (w1A5Mat g 0 e)).2.2
    fin_cases m
    · rfl
    · change eval (w1A5Mat g 1 e) (w1P1Poly g) = eval (w1A5Mat g 0 e) (w1P1Poly g)
      rw [← w1T10_comp_A0 hg hsum e]; exact (hT (w1A5Mat g 0 e)).1
    · exfalso; exact (by decide : (2 : Fin 5) ∉ S0134) hm
    · change eval (w1A5Mat g 3 e) (w1P1Poly g) = eval (w1A5Mat g 0 e) (w1P1Poly g)
      rw [← w1T34_comp_A4 hg hsum e, (hT (w1A5Mat g 4 e)).2.1, h4]
    · exact h4
  rw [hval i, hval j, heq0 i hi, heq0 j hj]

private theorem wt_ins_false_top4V_w1 :
    ∀ m : Fin 5, Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by decide

private theorem wt_ins_false_eq_w1 :
    ∀ (m : Fin 5) (v : Vertex 4),
      Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by decide

private theorem eval_allDegA_w1 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA Q) =
      eval ![x₁, x₂, t] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, t] (allDegGamma Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_allDegB_w1 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB Q) =
      eval ![x₁, x₂, t] (allDegBeta Q) * x₀ + eval ![x₁, x₂, t] (allDegDelta Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_layer_A_w1 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ x₃ t : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) (pderiv top4V Q) =
      eval ![x₀, x₁, x₂, x₃] (allDegA Q) := by
  have h0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) (pderiv top4V Q) =
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) := by
    have hpd0 : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    rw [(pderiv top4V Q).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    have hne : v ≠ top4V := fun heq ↦ by
      subst heq; exact Finsupp.mem_support_iff.mp hv
        (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hpd0))
    have hle := Cube.CountingCompletion.weight_le v
    have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hne (eq_top4V_of_wt4_top_w1 v h4)
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with
      h | h | h | h <;> simp [topProfile, h]
  rw [h0, ← eval_topA]
  exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1

private theorem eval_layer_B_w1 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ x₃ t : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) (killVarBT top4V Q) =
      eval ![x₀, x₁, x₂, x₃] (allDegB Q) := by
  rw [eval_killVarBT]
  have hu0 : update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) top4V 0 = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
    · have hle := Cube.CountingCompletion.weight_le v
      have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_top_w1 v h4)
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with
        h | h | h | h <;> simp [hv, topProfile, h]
  rw [hu0, ← eval_topB]
  exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).2

private theorem s2_layered_setup_w1
    {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hαm : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hAx : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    (∀ m : Fin 5, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0) ∧
    (∀ i : Fin 5, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i = layU Q x₀ x₁ x₂ x₃) ∧
    eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 ∧
    eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  have hmid : midTriple x = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hlow (m : Fin 5) : lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      simp [lower4, ext0, wt_ins_false_top4V_w1 m, topProfile, show Cube.weight top4V = 4 by decide]
    · simp only [lower4, ext0, layB, w3PerturbInit, wt_ins_false_eq_w1 m v]
      have hle := Cube.CountingCompletion.weight_le v
      have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_top_w1 v h4)
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 by omega) with h | h | h | h <;> simp [topProfile, h]
  have hreg (m : Fin 5) : eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    rw [hlow m, eval_layer_A_w1 hMA]; exact hAx
  have hφ : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m; unfold lowVal
    rw [hlow m, eval_layer_A_w1 hMA, eval_layer_B_w1 hMA]
    have hN' := hAx; rw [eval_allDegA_w1] at hN' ⊢; rw [eval_allDegB_w1]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    have hφ_eq : φ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q) := by
      dsimp only [φ, x4Val]; rw [hmid]
    rw [hφ_eq, div_eq_div_iff hN' hαm]; linear_combination (-1 : K) * hd
  have hU (i : Fin 5) : upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    rw [hφ]
    funext v
    have hw := wt_ins_true_eq_succ_w1 i v
    have hle := Cube.CountingCompletion.weight_le v
    unfold upLimB layU topProfile
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · rw [dite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4)]
      simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4)]
      simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4)]
      simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_right (by omega : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4),
        ite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4)]
      simp [h, φ, x]
    · rw [dite_eq_right (by omega : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4),
        ite_eq_right (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 4)]
      simp [h]
  have hshift : shift4Val Q x = ![x₁, x₂, x₃, φ] := rfl
  have hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hαm
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαx
    rw [hA1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_A_w1 hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαx)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαx
    rw [hB1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_B_w1 hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαx)
  exact ⟨hreg, hU, hAU, hBU⟩

set_option maxHeartbeats 2000000 in
/-- **Main Unconditional Exclusion of `W₁`-Only inside `Sing`:**
If `Q` is an `IsBHCCPoly` in World II S2 satisfying `hSing`, and at a regular layered point `x`
with `Dr ≠ 0` the gradient `G_Q` is supported purely on `W₁` (with all four `g_p ≠ 0` and
`∑ g_p = 0`), then `False`! (ZERO root-of-unity exceptions and ZERO `Δ = 0` exceptions!) -/
theorem false_of_w1Only_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    {g : Fin 4 → K} (hg : ∀ r : Fin 4, g r ≠ 0) (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    (hW1 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (singV p))) :
    False := by
  classical
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  set b := layB (x 0) (x 1) (x 2) (x 3) with hb_def
  set U := layU Q (x 0) (x 1) (x 2) (x 3) with hU_def
  have hx' : ![x 0, x 1, x 2, x 3] = x := by funext l; fin_cases l <;> rfl
  have hmid : ![x 1, x 2, x 3] = midTriple x := by funext l; fin_cases l <;> rfl
  obtain ⟨hreg, hU_all, hAU, hBU⟩ := s2_layered_setup_w1 hC hΔ hA1 hB1
    (by rwa [hmid]) (by rwa [hx'])
  have hsurj : ∀ i ∈ S0134, ∀ w : Vertex 4 → K, w top4V = 0 →
      ∃ η : Vertex 5 → K, tauUp Q b η i = w := by
    intro i hi w hw_top
    obtain ⟨η, hη⟩ := w1Only_surj_0134 g hg hsum hW1 i hi w
    refine ⟨η, funext fun v ↦ ?_⟩
    by_cases hv : v = top4V
    · subst hv; rw [tauUp_top, hw_top]
    · exact hη v hv
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (by
      intro h0
      exact hAx (by rw [← hx', ← eval_layer_A_w1 hMA (x 0) (x 1) (x 2) (x 3) 0, h0, map_zero])))
  set a : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 := by
    intro m hm; by_contra hne; exact Nat.find_min hexA hm hne
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hLa_ne; exact hLa_ne (homogPart_zero_shift_eq_zero _ U hAU)
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V Q)) with hL_def
  set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c Q))
  have hH0 (c : K) : H c 0 = 0 := by
    apply homogPart_zero_shift_eq_zero
    rw [hU_def]
    simp only [topAt, map_add, map_mul, eval_C, hAU, hBU, mul_zero, add_zero]
  have hL_top_upd (w : Vertex 4 → K) : eval w L = eval (update w top4V 0) L := by
    have hpd0 : (pderiv top4V Q).degreeOf top4V = 0 := by
      apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro s hs
      rw [mem_support_iff, MvPolynomial.coeff_pderiv] at hs
      have hne : Q.coeff (s + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ hs (by simp [h0])
      have hle := (monomial_le_degreeOf top4V (mem_support_iff.mpr hne)).trans (hMA top4V)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
      omega
    have hdeg_sh : (shiftPolyBT U (pderiv top4V Q)).degreeOf top4V = 0 := by
      apply Nat.eq_zero_of_le_zero
      unfold shiftPolyBT
      conv_lhs => rw [(pderiv top4V Q).as_sum]
      rw [eval₂_sum]
      refine (degreeOf_sum_le top4V _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      rw [eval₂_monomial]
      refine (degreeOf_mul_le top4V _ _).trans ?_
      rw [degreeOf_C, zero_add, Finsupp.prod]
      have hm0 : m top4V = 0 := Nat.eq_zero_of_le_zero
        ((monomial_le_degreeOf top4V hm).trans_eq hpd0)
      refine (degreeOf_prod_le top4V _ _).trans (Finset.sum_nonpos fun v hv ↦ ?_)
      have hne_v : v ≠ top4V := fun heq ↦ by
        subst heq; exact Finsupp.mem_support_iff.mp hv hm0
      have hle1 := degreeOf_pow_le top4V (X v + C (U v)) (m v)
      have h0v : (X v + C (U v)).degreeOf top4V = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine (degreeOf_add_le top4V _ _).trans (max_le ?_ ?_)
        · rw [degreeOf_X, ite_eq_right hne_v.symm]
        · rw [degreeOf_C]
      rw [h0v, mul_zero] at hle1; omega
    have hL_deg0 : L.degreeOf top4V = 0 := by
      apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro s hs
      rw [mem_support_iff, hL_def, coeff_homogPartBT] at hs
      split_ifs at hs with h
      · exact (monomial_le_degreeOf top4V (mem_support_iff.mpr hs)).trans_eq hdeg_sh
      · exact absurd rfl hs
    rw [L.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun u hu ↦ ?_
    have hne : u ≠ top4V := fun heq ↦ by
      subst heq
      have hle := (monomial_le_degreeOf top4V hs).trans_eq hL_deg0
      exact Finsupp.mem_support_iff.mp hu (Nat.eq_zero_of_le_zero hle)
    rw [update_of_ne hne]
  have hL_deg (u : Vertex 4) : L.degreeOf u ≤ 1 := by
    rw [degreeOf_le_iff]; intro s hs
    rw [mem_support_iff, hL_def, coeff_homogPartBT] at hs
    split_ifs at hs with h
    · refine (monomial_le_degreeOf u (mem_support_iff.mpr hs)).trans ?_
      unfold shiftPolyBT
      conv_lhs => rw [(pderiv top4V Q).as_sum]
      rw [eval₂_sum]
      refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      rw [eval₂_monomial]
      refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add, Finsupp.prod]
      refine (degreeOf_prod_le u _ _).trans ?_
      have hm1 : m u ≤ 1 := by
        have hpd_le : (pderiv top4V Q).degreeOf u ≤ 1 := by
          rw [degreeOf_le_iff]; intro t ht
          rw [mem_support_iff, MvPolynomial.coeff_pderiv] at ht
          have hne : Q.coeff (t + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ ht (by simp [h0])
          exact (le_add_of_nonneg_right (Nat.zero_le _)).trans
            ((monomial_le_degreeOf u (mem_support_iff.mpr hne)).trans (hMA u))
        exact (monomial_le_degreeOf u hm).trans hpd_le
      calc ∑ v ∈ m.support, degreeOf u ((X v + C (U v) : MvPolynomial (Vertex 4) K) ^ m v)
          ≤ ∑ v ∈ m.support, m v * degreeOf u (X v + C (U v) : MvPolynomial (Vertex 4) K) :=
            Finset.sum_le_sum fun v _ ↦ degreeOf_pow_le u (X v + C (U v) : MvPolynomial (Vertex 4) K) (m v)
        _ ≤ ∑ v ∈ m.support, if v = u then m u else 0 := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            by_cases hvu : v = u
            · subst hvu; rw [ite_eq_left rfl]
              have h1 : (X v + C (U v)).degreeOf v ≤ 1 :=
                (degreeOf_add_le v _ _).trans (max_le (by rw [degreeOf_X, ite_eq_left rfl]) (by rw [degreeOf_C]; omega))
              calc m v * (X v + C (U v)).degreeOf v ≤ m v * 1 := Nat.mul_le_mul_left _ h1
                _ = m v := mul_one _
            · rw [ite_eq_right hvu]
              have h0 : (X v + C (U v)).degreeOf u = 0 := by
                apply Nat.eq_zero_of_le_zero
                refine (degreeOf_add_le u _ _).trans (max_le ?_ ?_)
                · rw [degreeOf_X, ite_eq_right (Ne.symm hvu)]
                · rw [degreeOf_C]
              rw [h0, mul_zero]
        _ ≤ m u := by
            by_cases hmem : u ∈ m.support
            · rw [Finset.sum_ite_eq' m.support u (fun _ ↦ m u), ite_eq_left hmem]
            · rw [Finset.sum_ite_eq' m.support u (fun _ ↦ m u), ite_eq_right hmem]; omega
        _ ≤ 1 := hm1
    · exact absurd rfl hs
  have hH_deg (c : K) (k : ℕ) (u : Vertex 4) : (H c k).degreeOf u ≤ 1 := by
    rw [degreeOf_le_iff]; intro s hs
    rw [mem_support_iff] at hs
    dsimp only [H] at hs
    rw [coeff_homogPartBT] at hs
    split_ifs at hs with h
    · refine (monomial_le_degreeOf u (mem_support_iff.mpr hs)).trans ?_
      have htop_le : (topAt c Q).degreeOf u ≤ 1 := by
        unfold topAt
        refine (degreeOf_add_le u _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_killVarBT_le top4V u Q).trans (hMA u)
        · refine (degreeOf_mul_le u _ _).trans ?_
          rw [degreeOf_C, zero_add]
          rw [degreeOf_le_iff]; intro t ht
          rw [mem_support_iff, MvPolynomial.coeff_pderiv] at ht
          have hne : Q.coeff (t + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ ht (by simp [h0])
          exact (le_add_of_nonneg_right (Nat.zero_le _)).trans
            ((monomial_le_degreeOf u (mem_support_iff.mpr hne)).trans (hMA u))
      unfold shiftPolyBT
      conv_lhs => rw [(topAt c Q).as_sum]
      rw [eval₂_sum]
      refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      rw [eval₂_monomial]
      refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add, Finsupp.prod]
      refine (degreeOf_prod_le u _ _).trans ?_
      have hm1 : m u ≤ 1 := (monomial_le_degreeOf u hm).trans htop_le
      calc ∑ v ∈ m.support, degreeOf u ((X v + C (U v) : MvPolynomial (Vertex 4) K) ^ m v)
          ≤ ∑ v ∈ m.support, m v * degreeOf u (X v + C (U v) : MvPolynomial (Vertex 4) K) :=
            Finset.sum_le_sum fun v _ ↦ degreeOf_pow_le u (X v + C (U v) : MvPolynomial (Vertex 4) K) (m v)
        _ ≤ ∑ v ∈ m.support, if v = u then m u else 0 := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            by_cases hvu : v = u
            · subst hvu; rw [ite_eq_left rfl]
              have h1 : (X v + C (U v)).degreeOf v ≤ 1 :=
                (degreeOf_add_le v _ _).trans (max_le (by rw [degreeOf_X, ite_eq_left rfl]) (by rw [degreeOf_C]; omega))
              calc m v * (X v + C (U v)).degreeOf v ≤ m v * 1 := Nat.mul_le_mul_left _ h1
                _ = m v := mul_one _
            · rw [ite_eq_right hvu]
              have h0 : (X v + C (U v)).degreeOf u = 0 := by
                apply Nat.eq_zero_of_le_zero
                refine (degreeOf_add_le u _ _).trans (max_le ?_ ?_)
                · rw [degreeOf_X, ite_eq_right (Ne.symm hvu)]
                · rw [degreeOf_C]
              rw [h0, mul_zero]
        _ ≤ m u := by
            by_cases hmem : u ∈ m.support
            · rw [Finset.sum_ite_eq' m.support u (fun _ ↦ m u), ite_eq_left hmem]
            · rw [Finset.sum_ite_eq' m.support u (fun _ ↦ m u), ite_eq_right hmem]; omega
        _ ≤ 1 := hm1
    · exact absurd rfl hs
  have hL_nz_0134 : ∀ j ∈ S0134, ∃ η : Vertex 5 → K, eval (tauUp Q b η j) L ≠ 0 := by
    intro j hj
    obtain ⟨w, hw⟩ : ∃ w : Vertex 4 → K, eval w L ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hLa_ne (MvPolynomial.funext fun w ↦ by rw [map_zero]; exact hall w)
    obtain ⟨η, hη⟩ := hsurj j hj (update w top4V 0) (update_self top4V 0 w)
    refine ⟨η, ?_⟩
    rw [hη, ← hL_top_upd w]; exact hw
  -- Power series setup for `hpair`:
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
  have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 (η : Vertex 5 → K) (i : Fin 5) (w : Vertex 4) :
      PowerSeries.coeff 0 (f η i w) = U w := by
    have h := congrFun (coeff_zero_offUpSer Q b η i) w
    dsimp only [f]; rw [h, hlim, hU_all i]
  have hf1 (η : Vertex 5 → K) (i : Fin 5) :
      (fun w ↦ PowerSeries.coeff 1 (f η i w)) = tauUp Q b η i := by
    funext w; exact coeff_one_upSer Q b hreg η i w
  have hser (η : Vertex 5 → K) (i j : Fin 5) :
      eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η j) (pderiv top4V Q) =
      eval₂ PowerSeries.C (f η j) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η i) (pderiv top4V Q) :=
    off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i j
  have hpair_of (c : K) (k : ℕ) (hk : ∀ m < k, H c m = 0) :
      ∀ i j : Fin 5, ∀ η : Vertex 5 → K,
        eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) L := by
    intro i j η
    have h := lowestPart_degSlope_order Q c U k a hk hAmin (f η i) (f η j)
      (hf0 η i) (hf0 η j) (hser η i j)
    rw [hf1, hf1] at h; exact h
  -- Core classification step: whenever `∀ m < k, H c m = 0` and `H c k ≠ 0`, we MUST have
  -- `k = a ∧ ∃ ρ ≠ 0, H c k = C ρ * L`! (Both `k = a + 1` and `a = k + 1` die via `false_of_dr_w1_0134`!)
  have hclass (c : K) (k : ℕ) (hk : ∀ m < k, H c m = 0) (hHk_ne : H c k ≠ 0) :
      k = a ∧ ∃ ρ : K, ρ ≠ 0 ∧ H c k = C ρ * L := by
    have hkpos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hHk_ne
      exact hHk_ne (hH0 c)
    have hpair := hpair_of c k hk
    -- UFD gcd factorization `H c k = D * H₀`, `L = D * L₀`, `IsRelPrime H₀ L₀`:
    let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
    obtain ⟨H₀, L₀, hH_fac, hL_fac, hgcd_u⟩ := extract_gcd (H c k) L
    set D : MvPolynomial (Vertex 4) K := gcd (H c k) L
    have hD_ne : D ≠ 0 := fun h0 ↦ hLa_ne (by rw [hL_fac, h0, zero_mul])
    have hH0_ne : H₀ ≠ 0 := fun h0 ↦ hHk_ne (by rw [hH_fac, h0, mul_zero])
    have hL0_ne : L₀ ≠ 0 := fun h0 ↦ hLa_ne (by rw [hL_fac, h0, mul_zero])
    have hRP : IsRelPrime H₀ L₀ := gcd_isUnit_iff_isRelPrime.mp hgcd_u
    have hH_hom : (H c k).IsHomogeneous k := homogPartBT_isHomogeneous k _
    have hL_hom : L.IsHomogeneous a := homogPartBT_isHomogeneous a _
    obtain ⟨dH, hH0_hom⟩ := isHomogeneous_of_dvd_w1 hH_hom hHk_ne ⟨D, by rw [hH_fac, mul_comm]⟩
    obtain ⟨dL, hL0_hom⟩ := isHomogeneous_of_dvd_w1 hL_hom hLa_ne ⟨D, by rw [hL_fac, mul_comm]⟩
    have hH0_deg (u : Vertex 4) : H₀.degreeOf u ≤ 1 := by
      have heq := MvPolynomial.degreeOf_mul_eq (n := u) hD_ne hH0_ne
      rw [← hH_fac] at heq; have hle := hH_deg c k u; omega
    have hL0_deg (u : Vertex 4) : L₀.degreeOf u ≤ 1 := by
      have heq := MvPolynomial.degreeOf_mul_eq (n := u) hD_ne hL0_ne
      rw [← hL_fac] at heq; have hle := hL_deg u; omega
    have hSURJ_S0134 : ∀ i ∈ S0134, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q b η i v = w v := fun i hi w ↦ by
      obtain ⟨η, hη⟩ := hsurj i hi (update w top4V 0) (by simp)
      exact ⟨η, fun v hv ↦ by rw [hη, update_of_ne hv]⟩
    -- Ratio-invariance of `(H₀, L₀)` on `e_v` (`1 ≤ wt v ≤ 2`) and `top4V`:
    have hinv_e (v : Vertex 4) (hv : v = top4V ∨ (1 ≤ Cube.weight v ∧ Cube.weight v ≤ 2)) :
        ∀ (w : Vertex 4 → K) (t : K),
          eval (w + t • Pi.single v 1) H₀ * eval w L₀ =
            eval w H₀ * eval (w + t • Pi.single v 1) L₀ := by
      have hinv_HL : ∀ (w : Vertex 4 → K) (t : K),
          eval (w + t • Pi.single v 1) (H c k) * eval w L =
            eval w (H c k) * eval (w + t • Pi.single v 1) L := by
        rcases hv with rfl | ⟨h1, h2⟩
        · intro w t
          have hupd (F : MvPolynomial (Vertex 4) K) (hF : ∀ u, eval u F = eval (update u top4V 0) F) :
              eval (w + t • Pi.single top4V 1) F = eval w F := by
            rw [hF (w + t • Pi.single top4V 1), hF w]
            exact congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun u ↦ by
              by_cases hu : u = top4V
              · subst hu; simp
              · simp [hu])
          rw [hupd (H c k) (fun u ↦ eval_homogPart_topAt_update hMA c U u k),
            hupd L hL_top_upd]
        · intro w t
          have hmem := w1Only_middle_mem_kerImgClosure_0134 g hW1 h1 h2
          have hsmul : t • Pi.single v (1 : K) ∈ kerImgClosure S0134 Q b :=
            Submodule.smul_mem _ t hmem
          exact invariant_of_mem_kerImgClosure b hLa_ne
            (fun u ↦ eval_homogPart_topAt_update hMA c U u k) hL_top_upd
            hSURJ_S0134 (fun i hi j hj η ↦ hpair i j η) hsmul w
      -- Cancel `D(w) * D(w + t e_v)` via polynomial identity in `MvPolynomial (Vertex 4) K`!
      intro w t
      let shiftT : Vertex 4 → MvPolynomial (Vertex 4) K := fun u ↦ X u + C (t * (Pi.single v (1 : K) : Vertex 4 → K) u)
      have hev_shift (F : MvPolynomial (Vertex 4) K) (u : Vertex 4 → K) :
          eval u (aeval shiftT F) = eval (u + t • Pi.single v 1) F := by
        rw [eval_aeval_w1]
        exact congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun r ↦ by simp [shiftT])
      have hpoly_HL : aeval shiftT (H c k) * L = H c k * aeval shiftT L := by
        refine MvPolynomial.funext fun u ↦ ?_
        simp only [map_mul, hev_shift]; exact hinv_HL u t
      rw [hH_fac, hL_fac, map_mul, map_mul] at hpoly_HL
      have hshD_ne : aeval shiftT D ≠ 0 := by
        intro h0
        have hD0 : D = 0 := MvPolynomial.funext fun u ↦ by
          rw [map_zero]
          have h := congrArg (MvPolynomial.eval (u - t • Pi.single v 1)) h0
          rw [hev_shift, sub_add_cancel, map_zero] at h; exact h
        exact hD_ne hD0
      have hpoly_0 : aeval shiftT H₀ * L₀ = H₀ * aeval shiftT L₀ := by
        have h1 : (aeval shiftT D * D) * (aeval shiftT H₀ * L₀) =
            (aeval shiftT D * D) * (H₀ * aeval shiftT L₀) := by linear_combination hpoly_HL
        exact mul_left_cancel₀ (mul_ne_zero hshD_ne hD_ne) h1
      have h := congrArg (MvPolynomial.eval w) hpoly_0
      simpa only [map_mul, hev_shift] using h
    have hdeg_zero (v : Vertex 4) (hv : v = top4V ∨ (1 ≤ Cube.weight v ∧ Cube.weight v ≤ 2)) :
        H₀.degreeOf v = 0 ∧ L₀.degreeOf v = 0 :=
      degreeOf_eq_zero_of_relPrime_inv_w1 hH0_ne hL0_ne hRP (hH0_deg v) (hL0_deg v) (hinv_e v hv)
    obtain ⟨p, hp_eq⟩ := exists_rename_w1QuotV (fun v hv ↦ (hdeg_zero v hv).1)
    obtain ⟨r, hr_eq⟩ := exists_rename_w1QuotV (fun v hv ↦ (hdeg_zero v hv).2)
    have hp_ne : p ≠ 0 := fun h0 ↦ hH0_ne (by rw [← hp_eq, h0, map_zero])
    have hr_ne : r ≠ 0 := fun h0 ↦ hL0_ne (by rw [← hr_eq, h0, map_zero])
    have hp_hom : p.IsHomogeneous dH := isHomogeneous_of_rename_w1 (by rwa [hp_eq])
    have hr_hom : r.IsHomogeneous dL := isHomogeneous_of_rename_w1 (by rwa [hr_eq])
    have hp_MA (m : Fin 5) : p.degreeOf m ≤ 1 := (degreeOf_of_rename_w1 m).trans (by rw [hp_eq]; exact hH0_deg _)
    have hr_MA (m : Fin 5) : r.degreeOf m ≤ 1 := (degreeOf_of_rename_w1 m).trans (by rw [hr_eq]; exact hL0_deg _)
    have hRP_pr : IsRelPrime p r := isRelPrime_of_rename_w1 (by rw [hp_eq, hr_eq]; exact hRP)
    -- Pull `hpair` back to `Fin 5 → K` via `embedSing5 e`!
    have hpair_0 (i : Fin 5) (hi : i ∈ S0134) :
        aeval (w1A5Poly g i) p * aeval (w1A5Poly g 0) r =
          aeval (w1A5Poly g 0) p * aeval (w1A5Poly g i) r := by
      -- First cancel `D(tauUp Q b η i) * D(tauUp Q b η 0)` in `MvPolynomial (Vertex 5) K`!
      let τP : Fin 5 → Vertex 4 → MvPolynomial (Vertex 5) K := fun m v ↦
        ∑ S : Vertex 5, C (tauUp Q b (Pi.single S 1) m v) * X S
      have hev_τP (m : Fin 5) (η : Vertex 5 → K) (F : MvPolynomial (Vertex 4) K) :
          eval η (aeval (τP m) F) = eval (tauUp Q b η m) F := by
        rw [eval_aeval_w1]
        refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun v ↦ ?_)
        dsimp only [τP]; rw [map_sum]
        have hdec : η = ∑ S : Vertex 5, η S • Pi.single S (1 : K) := by
          funext T; simp [Finset.sum_apply, Pi.single_apply]
        have hlin := congrFun (_root_.map_sum (tauUpLin Q b m)
          (fun S : Vertex 5 ↦ η S • Pi.single S (1 : K)) Finset.univ) v
        rw [← hdec, Finset.sum_apply] at hlin
        rw [show tauUp Q b η m v = (tauUpLin Q b m η) v from rfl, hlin]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [map_mul, eval_C, eval_X, (tauUpLin Q b m).map_smul]
        change tauUp Q b (Pi.single S 1) m v * η S = η S * tauUp Q b (Pi.single S 1) m v; ring
      have hD_τ_ne (m : Fin 5) (hm : m ∈ S0134) : aeval (τP m) D ≠ 0 := by
        obtain ⟨η, hη⟩ := hL_nz_0134 m hm
        intro h0
        have h1 := congrArg (MvPolynomial.eval η) h0
        rw [hev_τP, map_zero] at h1
        exact hη (by rw [hL_fac, map_mul, h1, zero_mul])
      have hpoly_5 : aeval (τP i) (H c k) * aeval (τP 0) L =
          aeval (τP 0) (H c k) * aeval (τP i) L := by
        refine MvPolynomial.funext fun η ↦ ?_
        simp only [map_mul, hev_τP]; exact hpair i 0 η
      rw [hH_fac, hL_fac, map_mul, map_mul, map_mul, map_mul] at hpoly_5
      have hpoly_50 : aeval (τP i) H₀ * aeval (τP 0) L₀ =
          aeval (τP 0) H₀ * aeval (τP i) L₀ := by
        have h1 : (aeval (τP i) D * aeval (τP 0) D) * (aeval (τP i) H₀ * aeval (τP 0) L₀) =
            (aeval (τP i) D * aeval (τP 0) D) * (aeval (τP 0) H₀ * aeval (τP i) L₀) := by
          linear_combination hpoly_5
        exact mul_left_cancel₀ (mul_ne_zero (hD_τ_ne i hi) (hD_τ_ne 0 (by decide))) h1
      refine MvPolynomial.funext fun e ↦ ?_
      have h := congrArg (MvPolynomial.eval (embedSing5 e)) hpoly_50
      simp only [map_mul, hev_τP] at h
      have hev_p (m : Fin 5) : eval (tauUp Q b (embedSing5 e) m) H₀ = eval (w1A5Mat g m e) p := by
        rw [← hp_eq, eval_rename]
        exact congrArg (fun f ↦ MvPolynomial.eval f p) (funext fun t ↦ tauUp_embedSing5_w1QuotV g hW1 e m t)
      have hev_r (m : Fin 5) : eval (tauUp Q b (embedSing5 e) m) L₀ = eval (w1A5Mat g m e) r := by
        rw [← hr_eq, eval_rename]
        exact congrArg (fun f ↦ MvPolynomial.eval f r) (funext fun t ↦ tauUp_embedSing5_w1QuotV g hW1 e m t)
      rw [hev_p i, hev_r 0, hev_p 0, hev_r i] at h
      simpa only [map_mul, eval_aeval_w1, eval_w1A5Poly] using h
    -- Semi-invariance of `p` and `r` under `w1A5Mat g i` (`i ∈ S0134`)!
    have hsemi_p : ∀ i ∈ S0134, ∃ cᵢ : K, cᵢ ≠ 0 ∧
        ∀ e : Fin 5 → K, eval (w1A5Mat g i e) p = cᵢ * eval (w1A5Mat g 0 e) p := by
      intro i hi
      have hRP0 := isRelPrime_aeval_w1A5Poly hg hsum (show (0 : Fin 5) ∈ S0134 by decide) hRP_pr
      have hdvd : aeval (w1A5Poly g 0) p ∣ aeval (w1A5Poly g i) p :=
        hRP0.dvd_of_dvd_mul_right ⟨aeval (w1A5Poly g i) r, hpair_0 i hi⟩
      have hne_i (m : Fin 5) (hm : m ∈ S0134) : aeval (w1A5Poly g m) p ≠ 0 := by
        intro h0
        apply hp_ne; refine MvPolynomial.funext fun y ↦ ?_
        rw [map_zero]
        obtain ⟨e, rfl⟩ := w1A5Mat_surjective_0134 hg hsum hm y
        have h1 := congrArg (MvPolynomial.eval e) h0
        simpa only [eval_aeval_w1, eval_w1A5Poly, map_zero] using h1
      obtain ⟨cᵢ, hcᵢ, hceq⟩ := eq_C_mul_of_dvd_same_deg_w1 (hne_i 0 (by decide)) (hne_i i hi)
        (isHomogeneous_aeval_w1A5Poly 0 hp_hom) (isHomogeneous_aeval_w1A5Poly i hp_hom) hdvd
      refine ⟨cᵢ, hcᵢ, fun e ↦ ?_⟩
      have h1 := congrArg (MvPolynomial.eval e) hceq
      simpa only [map_mul, eval_C, eval_aeval_w1, eval_w1A5Poly] using h1
    have hsemi_r : ∀ i ∈ S0134, ∃ cᵢ : K, cᵢ ≠ 0 ∧
        ∀ e : Fin 5 → K, eval (w1A5Mat g i e) r = cᵢ * eval (w1A5Mat g 0 e) r := by
      intro i hi
      have hRP0 := isRelPrime_aeval_w1A5Poly hg hsum (show (0 : Fin 5) ∈ S0134 by decide) hRP_pr
      have hdvd : aeval (w1A5Poly g 0) r ∣ aeval (w1A5Poly g i) r :=
        hRP0.symm.dvd_of_dvd_mul_left ⟨aeval (w1A5Poly g i) p, (hpair_0 i hi).symm.trans (mul_comm _ _)⟩
      have hne_i (m : Fin 5) (hm : m ∈ S0134) : aeval (w1A5Poly g m) r ≠ 0 := by
        intro h0
        apply hr_ne; refine MvPolynomial.funext fun y ↦ ?_
        rw [map_zero]
        obtain ⟨e, rfl⟩ := w1A5Mat_surjective_0134 hg hsum hm y
        have h1 := congrArg (MvPolynomial.eval e) h0
        simpa only [eval_aeval_w1, eval_w1A5Poly, map_zero] using h1
      obtain ⟨cᵢ, hcᵢ, hceq⟩ := eq_C_mul_of_dvd_same_deg_w1 (hne_i 0 (by decide)) (hne_i i hi)
        (isHomogeneous_aeval_w1A5Poly 0 hr_hom) (isHomogeneous_aeval_w1A5Poly i hr_hom) hdvd
      refine ⟨cᵢ, hcᵢ, fun e ↦ ?_⟩
      have h1 := congrArg (MvPolynomial.eval e) hceq
      simpa only [map_mul, eval_C, eval_aeval_w1, eval_w1A5Poly] using h1
    -- Apply `w1Only_gamma_semiInv_classify` to BOTH `p` and `r`!
    have hcp := w1Only_gamma_semiInv_classify hg hsum hp_ne hp_hom hp_MA hsemi_p
    have hcr := w1Only_gamma_semiInv_classify hg hsum hr_ne hr_hom hr_MA hsemi_r
    set rBT := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
    set DrBT := homogPartBT rBT (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    have hr2 : 2 ≤ rBT := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
    have hDr_bot : DrBT.degreeOf bot4V = 0 := by
      have h0 : (botTopDisc Q).degreeOf bot4V = 0 := (botTopDisc_deg_bot_top hMA).1
      apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro s hs
      rw [mem_support_iff] at hs; dsimp only [DrBT] at hs; rw [coeff_homogPartBT] at hs
      split_ifs at hs with h
      · have hle_sh : (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)).degreeOf bot4V ≤ 0 := by
          unfold shiftPolyBT; conv_lhs => rw [(botTopDisc Q).as_sum]; rw [eval₂_sum]
          refine (degreeOf_sum_le bot4V _ _).trans (Finset.sup_le fun m hm ↦ ?_)
          rw [eval₂_monomial]; refine (degreeOf_mul_le bot4V _ _).trans ?_
          rw [degreeOf_C, zero_add, Finsupp.prod]
          have hm0 : m bot4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hm).trans_eq h0)
          refine (degreeOf_prod_le bot4V _ _).trans (Finset.sum_nonpos fun v hv ↦ ?_)
          have hne_v : v ≠ bot4V := fun heq ↦ by subst heq; exact Finsupp.mem_support_iff.mp hv hm0
          have hle1 := degreeOf_pow_le bot4V (X v + C (midProf (midTriple x) v)) (m v)
          have h0v : (X v + C (midProf (midTriple x) v)).degreeOf bot4V = 0 := by
            apply Nat.eq_zero_of_le_zero
            refine (degreeOf_add_le bot4V _ _).trans (max_le ?_ ?_)
            · rw [degreeOf_X, ite_eq_right hne_v.symm]
            · rw [degreeOf_C]
          rw [h0v, mul_zero] at hle1; omega
        exact (monomial_le_degreeOf bot4V (mem_support_iff.mpr hs)).trans hle_sh
      · exact absurd rfl hs
    have hDr_top : DrBT.degreeOf top4V = 0 := by
      have h0 : (botTopDisc Q).degreeOf top4V = 0 := (botTopDisc_deg_bot_top hMA).2
      apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro s hs
      rw [mem_support_iff] at hs; dsimp only [DrBT] at hs; rw [coeff_homogPartBT] at hs
      split_ifs at hs with h
      · have hle_sh : (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)).degreeOf top4V ≤ 0 := by
          unfold shiftPolyBT; conv_lhs => rw [(botTopDisc Q).as_sum]; rw [eval₂_sum]
          refine (degreeOf_sum_le top4V _ _).trans (Finset.sup_le fun m hm ↦ ?_)
          rw [eval₂_monomial]; refine (degreeOf_mul_le top4V _ _).trans ?_
          rw [degreeOf_C, zero_add, Finsupp.prod]
          have hm0 : m top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hm).trans_eq h0)
          refine (degreeOf_prod_le top4V _ _).trans (Finset.sum_nonpos fun v hv ↦ ?_)
          have hne_v : v ≠ top4V := fun heq ↦ by subst heq; exact Finsupp.mem_support_iff.mp hv hm0
          have hle1 := degreeOf_pow_le top4V (X v + C (midProf (midTriple x) v)) (m v)
          have h0v : (X v + C (midProf (midTriple x) v)).degreeOf top4V = 0 := by
            apply Nat.eq_zero_of_le_zero
            refine (degreeOf_add_le top4V _ _).trans (max_le ?_ ?_)
            · rw [degreeOf_X, ite_eq_right hne_v.symm]
            · rw [degreeOf_C]
          rw [h0v, mul_zero] at hle1; omega
        exact (monomial_le_degreeOf top4V (mem_support_iff.mpr hs)).trans hle_sh
      · exact absurd rfl hs
    have hv_w3 : ∀ q : Fin 4, w1DualCov g (lagW3 q) ≠ 0 := fun q ↦ by
      rw [w1DualCov_lagW3]; exact neg_ne_zero.mpr (inv_ne_zero (hg q))
    rcases hcp with ⟨_, αp, hαp, hp_val⟩ | ⟨_, αp, hαp, hp_val⟩ <;>
      rcases hcr with ⟨_, αr, hαr, hr_val⟩ | ⟨_, αr, hαr, hr_val⟩
    · -- `p = C αp, r = C αr` → `H c k = C (αp / αr) * L` and `k = a`!
      have hH_eq : H c k = C (αp / αr) * L := by
        rw [hH_fac, hL_fac, ← hp_eq, ← hr_eq, hp_val, hr_val, rename_C, rename_C,
          ← mul_assoc, mul_comm (C (αp / αr)) D, mul_assoc, ← map_mul, div_mul_cancel₀ _ hαr]
      have hka : k = a := by
        obtain ⟨s, hs⟩ : ∃ s, L.coeff s ≠ 0 := by
          by_contra hall; push_neg at hall; exact hLa_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
        have h1 := hL_hom hs
        have hs' : (H c k).coeff s ≠ 0 := by
          rw [hH_eq, coeff_C_mul]
          exact mul_ne_zero (div_ne_zero hαp hαr) hs
        exact (hH_hom hs').symm.trans h1
      exact ⟨hka, αp / αr, div_ne_zero hαp hαr, hH_eq⟩
    · -- `p = C αp, r = C αr * w1P1Poly g` → `L = C (αr / αp) * linFormV (w1DualCov g) * H c k`!
      exfalso
      have hLeq : L = C (αr / αp) * linFormV (w1DualCov g) * H c k := by
        rw [hH_fac, hL_fac, ← hp_eq, ← hr_eq, hp_val, hr_val, map_mul, rename_C, rename_C,
          rename_w1QuotV_w1P1Poly]
        have hmul : (C (αr / αp) : MvPolynomial (Vertex 4) K) * C αp = C αr := by
          rw [← map_mul, div_mul_cancel₀ _ hαp]
        calc D * (C αr * linFormV (w1DualCov g))
            = D * ((C (αr / αp) * C αp) * linFormV (w1DualCov g)) := by rw [hmul]
          _ = C (αr / αp) * linFormV (w1DualCov g) * (D * C αp) := by ring
      have hH_nz_0134 (j : Fin 5) (hj : j ∈ S0134) :
          ∃ η : Vertex 5 → K, eval (tauUp Q b η j) (H c k) ≠ 0 := by
        obtain ⟨η, hη⟩ := hL_nz_0134 j hj
        refine ⟨η, fun h0 ↦ hη ?_⟩
        rw [hLeq, map_mul, h0, mul_zero]
      have hDr_swap (i j : Fin 5) (η : Vertex 5 → K) :
          ∑ q : Fin 4,
            (eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) (pderiv (lagW3 q) L) -
              eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) (H c k))) *
            eval (lowEta η (i.succAbove q)) DrBT =
          ∑ q : Fin 4,
            (eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) (pderiv (lagW3 q) L) -
              eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) (H c k))) *
            eval (lowEta η (j.succAbove q)) DrBT := by
        have hDr :
            ∑ q : Fin 4,
              (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) (H c k)) -
                eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
              eval (lowEta η (i.succAbove q)) DrBT =
            ∑ q : Fin 4,
              (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) (H c k)) -
                eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
              eval (lowEta η (j.succAbove q)) DrBT :=
          dr_pair_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx ha1 hkpos hAmin c hk i j η
        have hneg (m₁ m₂ : Fin 5) :
            ∑ q : Fin 4,
              (eval (tauUp Q b η m₂) (H c k) * eval (tauUp Q b η m₁) (pderiv (lagW3 q) L) -
                eval (tauUp Q b η m₂) L * eval (tauUp Q b η m₁) (pderiv (lagW3 q) (H c k))) *
              eval (lowEta η (m₁.succAbove q)) DrBT =
            -(∑ q : Fin 4,
              (eval (tauUp Q b η m₂) L * eval (tauUp Q b η m₁) (pderiv (lagW3 q) (H c k)) -
                eval (tauUp Q b η m₂) (H c k) * eval (tauUp Q b η m₁) (pderiv (lagW3 q) L)) *
              eval (lowEta η (m₁.succAbove q)) DrBT) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ by ring
        rw [hneg i j, hneg j i, hDr]
      have hsum_eq (i : Fin 5) (hi : i ∈ S0134) (j : Fin 5) (hj : j ∈ S0134) (η : Vertex 5 → K) :
          ∑ q : Fin 4, w1DualCov g (lagW3 q) * eval (lowEta η (i.succAbove q)) DrBT =
          ∑ q : Fin 4, w1DualCov g (lagW3 q) * eval (lowEta η (j.succAbove q)) DrBT :=
        dr_sum_eq_of_mul_linFormV (div_ne_zero hαr hαp) hLeq
          (w1DualCov_tauUp_eq_0134 hg hsum hW1 hi hj) (hH_nz_0134 i hi) (hH_nz_0134 j hj)
          (hDr_swap i j) η
      exact false_of_dr_w1_0134 (by omega) hDr_ne (homogPartBT_isHomogeneous rBT _)
        hDr_bot hDr_top hv_w3 hsum_eq
    · -- `p = C αp * w1P1Poly g, r = C αr` → `H c k = C (αp / αr) * linFormV (w1DualCov g) * L`!
      exfalso
      have hHeq : H c k = C (αp / αr) * linFormV (w1DualCov g) * L := by
        rw [hH_fac, hL_fac, ← hp_eq, ← hr_eq, hp_val, hr_val, map_mul, rename_C, rename_C,
          rename_w1QuotV_w1P1Poly]
        have hmul : (C (αp / αr) : MvPolynomial (Vertex 4) K) * C αr = C αp := by
          rw [← map_mul, div_mul_cancel₀ _ hαr]
        calc D * (C αp * linFormV (w1DualCov g))
            = D * ((C (αp / αr) * C αr) * linFormV (w1DualCov g)) := by rw [hmul]
          _ = C (αp / αr) * linFormV (w1DualCov g) * (D * C αr) := by ring
      have hDr_eq (i j : Fin 5) (η : Vertex 5 → K) :
          ∑ q : Fin 4,
            (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) (H c k)) -
              eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
            eval (lowEta η (i.succAbove q)) DrBT =
          ∑ q : Fin 4,
            (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) (H c k)) -
              eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
            eval (lowEta η (j.succAbove q)) DrBT :=
        dr_pair_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx ha1 hkpos hAmin c hk i j η
      have hsum_eq (i : Fin 5) (hi : i ∈ S0134) (j : Fin 5) (hj : j ∈ S0134) (η : Vertex 5 → K) :
          ∑ q : Fin 4, w1DualCov g (lagW3 q) * eval (lowEta η (i.succAbove q)) DrBT =
          ∑ q : Fin 4, w1DualCov g (lagW3 q) * eval (lowEta η (j.succAbove q)) DrBT :=
        dr_sum_eq_of_mul_linFormV (div_ne_zero hαp hαr) hHeq
          (w1DualCov_tauUp_eq_0134 hg hsum hW1 hi hj) (hL_nz_0134 i hi) (hL_nz_0134 j hj)
          (hDr_eq i j) η
      exact false_of_dr_w1_0134 (by omega) hDr_ne (homogPartBT_isHomogeneous rBT _)
        hDr_bot hDr_top hv_w3 hsum_eq
    · -- Both `p` and `r` divisible by `w1P1Poly g` → contradicts `IsRelPrime p r`!
      exfalso
      have hu : IsUnit (w1P1Poly g) := hRP_pr ⟨C αp, by rw [hp_val, mul_comm]⟩ ⟨C αr, by rw [hr_val, mul_comm]⟩
      obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
      have hev0 := congrArg (MvPolynomial.eval 0) hu_eq
      rw [map_mul, map_one] at hev0
      have h0 : eval 0 (w1P1Poly g) = 0 := by simp [w1P1Poly]
      rw [h0, zero_mul] at hev0
      exact zero_ne_one hev0
  -- Finish by exact order induction on `topAt c' Q`!
  have hbelow : ∀ m < a, H 0 m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hma
      by_contra hne
      have hka := (hclass 0 m (fun j hj ↦ ih j hj (hj.trans hma)) hne).1
      omega
  have hshift_add (P₁ P₂ : MvPolynomial (Vertex 4) K) :
      shiftPolyBT U (P₁ + P₂) = shiftPolyBT U P₁ + shiftPolyBT U P₂ := by
    unfold shiftPolyBT; rw [eval₂_add]
  have hshift_C_mul (c₁ : K) (P₁ : MvPolynomial (Vertex 4) K) :
      shiftPolyBT U (C c₁ * P₁) = C c₁ * shiftPolyBT U P₁ := by
    unfold shiftPolyBT; rw [eval₂_mul, eval₂_C]
  have hhom_add (m : ℕ) (P₁ P₂ : MvPolynomial (Vertex 4) K) :
      homogPartBT m (P₁ + P₂) = homogPartBT m P₁ + homogPartBT m P₂ := by
    ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_homogPartBT, coeff_homogPartBT]
    split_ifs <;> ring
  have hhom_C_mul (m : ℕ) (c₁ : K) (P₁ : MvPolynomial (Vertex 4) K) :
      homogPartBT m (C c₁ * P₁) = C c₁ * homogPartBT m P₁ := by
    ext s; rw [coeff_homogPartBT, coeff_C_mul, coeff_C_mul, coeff_homogPartBT]
    split_ifs <;> ring
  obtain ⟨c', hc'_eq⟩ : ∃ c' : K, H c' a = 0 := by
    by_cases hH0a : H 0 a = 0
    · exact ⟨0, hH0a⟩
    · obtain ⟨_, ρ, _, hHeq⟩ := hclass 0 a hbelow hH0a
      refine ⟨-ρ, ?_⟩
      have hlin : H (-ρ) a = H 0 a + C (-ρ) * L := by
        dsimp only [H, L]
        have htop : topAt (-ρ) Q = topAt 0 Q + C (-ρ) * pderiv top4V Q := by
          unfold topAt; simp
        rw [htop, hshift_add, hshift_C_mul, hhom_add, hhom_C_mul]
      rw [hlin, hHeq, map_neg]; ring
  have hbelow_c' : ∀ m < a, H c' m = 0 := by
    intro m hm
    have hlin : H c' m = H 0 m + C c' * homogPartBT m (shiftPolyBT U (pderiv top4V Q)) := by
      dsimp only [H]
      have htop : topAt c' Q = topAt 0 Q + C c' * pderiv top4V Q := by unfold topAt; simp
      rw [htop, hshift_add, hshift_C_mul, hhom_add, hhom_C_mul]
    rw [hlin, hbelow m hm, hAmin m hm, mul_zero, add_zero]
  have hall_c' : ∀ m : ℕ, H c' m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases lt_trichotomy m a with hlt | rfl | hgt
      · exact hbelow_c' m hlt
      · exact hc'_eq
      · by_contra hne
        have hma := (hclass c' m ih hne).1
        omega
  have htop_zero : topAt c' Q = 0 := by
    have hsh0 : shiftPolyBT U (topAt c' Q) = 0 := by
      by_contra hne
      obtain ⟨m, hm⟩ := exists_homogPartBT_ne_zero hne
      exact hm (hall_c' m)
    by_contra hne
    exact shiftPolyBT_ne_zero U hne hsh0
  have hQ_fac : Q = (X top4V - C c') * pderiv top4V Q := by
    have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
    have hB : killVarBT top4V Q = -(C c' * pderiv top4V Q) := by
      unfold topAt at htop_zero; linear_combination htop_zero
    rw [hB] at hdecomp
    linear_combination hdecomp
  have hunit_or := hC.irreducible.isUnit_or_isUnit hQ_fac
  rcases hunit_or with hu1 | hu2
  · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu1
    have h0 := congrArg (MvPolynomial.eval (fun _ ↦ c')) hu_eq
    simp [map_mul, eval_X, eval_C] at h0
  · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu2
    have h0 := congrArg (MvPolynomial.eval U) hu_eq
    rw [map_mul, map_one, hU_def, hAU, zero_mul] at h0
    exact zero_ne_one h0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

