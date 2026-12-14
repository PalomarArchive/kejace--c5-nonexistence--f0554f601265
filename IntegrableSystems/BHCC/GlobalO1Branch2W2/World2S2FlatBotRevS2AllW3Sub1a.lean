module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZQuotientKill

/-!
# World II, Subcase S2, `DoublePoleVanish` Case 1a: `W₂ ∪ W₃` Surjectivity, `H_9` Generation & Full/14D Closure (`World2S2FlatBotRevS2AllW3Sub1a`)

Pure linear-algebra engine for a regular layered basepoint `b` where:
- `G[bot4V] = 0` and `G[singV p] = 0` for all `p : Fin 4`,
- `G[lagW3 q] = g q ≠ 0` for all `q : Fin 4` with `g 0 + g 1 + g 2 + g 3 ≠ 0`,
- `G[w2V r] = a r` for `r : Fin 6`.

Proves:
1. **Explicit `10 × 10` maps `A10Mat`, `A10MatInv`, `T10 = A10Mat i ∘ A10MatInv j`** on `W₂ ∪ W₃`,
   preserving the exact covector `uCov10 g = (-g₀g₁, -g₀g₂, -g₀g₃, -g₁g₂, -g₁g₃, -g₂g₃, g₀, g₁, g₂, g₃)`.
2. **Unconditional surjectivity on all 5 faces (`surj_all_of_allW3`)** for ANY `a : Fin 6 → K`,
   together with `bot4V ∈ kerImgClosure`, `T10`-invariance of `kerImgClosure ∩ (W₂ ∪ W₃)`,
   weight-2 difference vectors `vw2Vec`, and weight-1 lifts `w1Lift`.
3. **Single-seed depth-≤1 generation of the 9D hyperplane `H_9 = ker(uCov10 g)` (`H9_sub_of_seedS31`)**
   with pure-monomial denominators (`g q ≠ 0` only, ZERO `g_i ± g_j` exceptions), plus 1–3 term
   reductions from `s0, s3_0, s5_1` to `s3_1`.
4. **Complete `a ≠ 0` dichotomy (`kerImgClosure_full_or_uCov15_of_w2_ne_zero`):**
   whenever `∃ r : Fin 6, a r ≠ 0`, EITHER:
   - `kerImgClosure Finset.univ R b` is ALL 15 dimensions `{e | e top4V = 0}`, OR
   - `∃ c ≠ 0`, `kerImgClosure Finset.univ R b` contains the entire 14-dimensional hyperplane
     `{e | e top4V = 0 ∧ ∑ r, uCov15 g c r * e r = 0}`, where `uCov15 g c r ≠ 0` for EVERY
     `r ∈ W₁ ∪ W₂ ∪ W₃` (`r ≠ bot4V ∧ r ≠ top4V`).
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

/-! ### 1. Canonical Indices for `W₂`, `W₂ ∪ W₃`, and `V5_w3` (`Fin 10`) -/

/-- The six weight-2 vertices of the 4-cube in lexicographic order. -/
def w2V : Fin 6 → Vertex 4
  | 0 => ![false, false, true, true]
  | 1 => ![false, true, false, true]
  | 2 => ![false, true, true, false]
  | 3 => ![true, false, false, true]
  | 4 => ![true, false, true, false]
  | 5 => ![true, true, false, false]

/-- The ten `W₂ ∪ W₃` vertices of the 4-cube (`0..5` weight 2, `6..9` weight 3 `lagW3 0..3`). -/
def w23V : Fin 10 → Vertex 4
  | 0 => w2V 0
  | 1 => w2V 1
  | 2 => w2V 2
  | 3 => w2V 3
  | 4 => w2V 4
  | 5 => w2V 5
  | 6 => lagW3 0
  | 7 => lagW3 1
  | 8 => lagW3 2
  | 9 => lagW3 3

/-- The ten weight-3 vertices of the 5-cube (`V5_w3`), ordered by their two `false` bits
`(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)`. -/
def edgeV : Fin 10 → Vertex 5
  | 0 => ![false, false, true, true, true]
  | 1 => ![false, true, false, true, true]
  | 2 => ![false, true, true, false, true]
  | 3 => ![false, true, true, true, false]
  | 4 => ![true, false, false, true, true]
  | 5 => ![true, false, true, false, true]
  | 6 => ![true, false, true, true, false]
  | 7 => ![true, true, false, false, true]
  | 8 => ![true, true, false, true, false]
  | 9 => ![true, true, true, false, false]

theorem w2V_injective : Function.Injective w2V := by decide
theorem w23V_injective : Function.Injective w23V := by decide
theorem edgeV_injective : Function.Injective edgeV := by decide

theorem wt_w2V (r : Fin 6) : Cube.weight (w2V r) = 2 := by revert r; decide
theorem wt_w23V (k : Fin 10) : Cube.weight (w23V k) = 2 ∨ Cube.weight (w23V k) = 3 := by
  revert k; decide
theorem wt_edgeV (k : Fin 10) : Cube.weight (edgeV k) = 3 := by revert k; decide

/-- Embed a `Fin 10 → K` vector into `Vertex 4 → K` supported on `W₂ ∪ W₃`. -/
def embed10 (v : Fin 10 → K) : Vertex 4 → K :=
  ∑ k : Fin 10, v k • (Pi.single (w23V k) (1 : K) : Vertex 4 → K)

/-- Embed a `Fin 10 → K` edge vector into `Vertex 5 → K` supported on `V5_w3`. -/
def embedEdge (x : Fin 10 → K) : Vertex 5 → K :=
  ∑ k : Fin 10, x k • (Pi.single (edgeV k) (1 : K) : Vertex 5 → K)

theorem embed10_apply_w23V (v : Fin 10 → K) (k : Fin 10) : embed10 v (w23V k) = v k := by
  unfold embed10
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (fun h ↦ hjk (w23V_injective h.symm)),
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem embed10_apply_of_not_w23 (v : Fin 10 → K) {u : Vertex 4}
    (hu : Cube.weight u ≠ 2 ∧ Cube.weight u ≠ 3) : embed10 v u = 0 := by
  unfold embed10
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : u ≠ w23V k := fun h ↦ by
    rw [h] at hu; rcases wt_w23V k with h2 | h3 <;> [exact hu.1 h2; exact hu.2 h3]
  rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero]

theorem embed10_add (u v : Fin 10 → K) : embed10 (u + v) = embed10 u + embed10 v := by
  unfold embed10; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem embed10_sub (u v : Fin 10 → K) : embed10 (u - v) = embed10 u - embed10 v := by
  unfold embed10; simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem embed10_smul (c : K) (v : Fin 10 → K) : embed10 (c • v) = c • embed10 v := by
  unfold embed10; simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem embed10_zero : embed10 (0 : Fin 10 → K) = 0 := by
  unfold embed10; simp

theorem embedEdge_apply_edgeV (x : Fin 10 → K) (k : Fin 10) : embedEdge x (edgeV k) = x k := by
  unfold embedEdge
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (fun h ↦ hjk (edgeV_injective h.symm)),
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem embedEdge_apply_of_wt_ne3 (x : Fin 10 → K) {u : Vertex 5} (hu : Cube.weight u ≠ 3) :
    embedEdge x u = 0 := by
  unfold embedEdge
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : u ≠ edgeV k := fun h ↦ hu (h ▸ wt_edgeV k)
  rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne, mul_zero]

/-! ### 2. Explicit `10 × 10` Maps `A10Mat`, `A10MatInv`, `T10` & Covector `uCov10` -/

/-- Exact `Γ`-invariant covector on `W₂ ∪ W₃`. -/
def uCov10 (g : Fin 4 → K) : Fin 10 → K
  | 0 => -(g 0 * g 1)
  | 1 => -(g 0 * g 2)
  | 2 => -(g 0 * g 3)
  | 3 => -(g 1 * g 2)
  | 4 => -(g 1 * g 3)
  | 5 => -(g 2 * g 3)
  | 6 => g 0
  | 7 => g 1
  | 8 => g 2
  | 9 => g 3

/-- Forward `10 × 10` map `A_i : (V5_w3 → K) → (W₂ ∪ W₃ → K)` for `i : Fin 5`. -/
def A10Mat (g : Fin 4 → K) : Fin 5 → (Fin 10 → K) → (Fin 10 → K)
  | 0, x => ![x 4, x 5, x 6, x 7, x 8, x 9,
      g 0 * x 0 + g 1 * x 4 + g 2 * x 5 + g 3 * x 6,
      g 0 * x 1 + g 1 * x 4 + g 2 * x 7 + g 3 * x 8,
      g 0 * x 2 + g 1 * x 5 + g 2 * x 7 + g 3 * x 9,
      g 0 * x 3 + g 1 * x 6 + g 2 * x 8 + g 3 * x 9]
  | 1, x => ![x 1, x 2, x 3, x 7, x 8, x 9,
      g 0 * x 0 + g 1 * x 1 + g 2 * x 2 + g 3 * x 3,
      g 0 * x 1 + g 1 * x 4 + g 2 * x 7 + g 3 * x 8,
      g 0 * x 2 + g 1 * x 5 + g 2 * x 7 + g 3 * x 9,
      g 0 * x 3 + g 1 * x 6 + g 2 * x 8 + g 3 * x 9]
  | 2, x => ![x 0, x 2, x 3, x 5, x 6, x 9,
      g 0 * x 0 + g 1 * x 1 + g 2 * x 2 + g 3 * x 3,
      g 0 * x 0 + g 1 * x 4 + g 2 * x 5 + g 3 * x 6,
      g 0 * x 2 + g 1 * x 5 + g 2 * x 7 + g 3 * x 9,
      g 0 * x 3 + g 1 * x 6 + g 2 * x 8 + g 3 * x 9]
  | 3, x => ![x 0, x 1, x 3, x 4, x 6, x 8,
      g 0 * x 0 + g 1 * x 1 + g 2 * x 2 + g 3 * x 3,
      g 0 * x 0 + g 1 * x 4 + g 2 * x 5 + g 3 * x 6,
      g 0 * x 1 + g 1 * x 4 + g 2 * x 7 + g 3 * x 8,
      g 0 * x 3 + g 1 * x 6 + g 2 * x 8 + g 3 * x 9]
  | 4, x => ![x 0, x 1, x 2, x 4, x 5, x 7,
      g 0 * x 0 + g 1 * x 1 + g 2 * x 2 + g 3 * x 3,
      g 0 * x 0 + g 1 * x 4 + g 2 * x 5 + g 3 * x 6,
      g 0 * x 1 + g 1 * x 4 + g 2 * x 7 + g 3 * x 8,
      g 0 * x 2 + g 1 * x 5 + g 2 * x 7 + g 3 * x 9]

/-- Explicit inverse `A_i⁻¹ : (W₂ ∪ W₃ → K) → (V5_w3 → K)` for `i : Fin 5`. -/
def A10MatInv (g : Fin 4 → K) : Fin 5 → (Fin 10 → K) → (Fin 10 → K)
  | 0, w => ![(w 6 - g 1 * w 0 - g 2 * w 1 - g 3 * w 2) / g 0,
      (w 7 - g 1 * w 0 - g 2 * w 3 - g 3 * w 4) / g 0,
      (w 8 - g 1 * w 1 - g 2 * w 3 - g 3 * w 5) / g 0,
      (w 9 - g 1 * w 2 - g 2 * w 4 - g 3 * w 5) / g 0,
      w 0, w 1, w 2, w 3, w 4, w 5]
  | 1, w => ![(w 6 - g 1 * w 0 - g 2 * w 1 - g 3 * w 2) / g 0,
      w 0, w 1, w 2,
      (w 7 - g 0 * w 0 - g 2 * w 3 - g 3 * w 4) / g 1,
      (w 8 - g 0 * w 1 - g 2 * w 3 - g 3 * w 5) / g 1,
      (w 9 - g 0 * w 2 - g 2 * w 4 - g 3 * w 5) / g 1,
      w 3, w 4, w 5]
  | 2, w => ![w 0,
      (w 6 - g 0 * w 0 - g 2 * w 1 - g 3 * w 2) / g 1,
      w 1, w 2,
      (w 7 - g 0 * w 0 - g 2 * w 3 - g 3 * w 4) / g 1,
      w 3, w 4,
      (w 8 - g 0 * w 1 - g 1 * w 3 - g 3 * w 5) / g 2,
      (w 9 - g 0 * w 2 - g 1 * w 4 - g 3 * w 5) / g 2,
      w 5]
  | 3, w => ![w 0, w 1,
      (w 6 - g 0 * w 0 - g 1 * w 1 - g 3 * w 2) / g 2,
      w 2, w 3,
      (w 7 - g 0 * w 0 - g 1 * w 3 - g 3 * w 4) / g 2,
      w 4,
      (w 8 - g 0 * w 1 - g 1 * w 3 - g 3 * w 5) / g 2,
      w 5,
      (w 9 - g 0 * w 2 - g 1 * w 4 - g 2 * w 5) / g 3]
  | 4, w => ![w 0, w 1, w 2,
      (w 6 - g 0 * w 0 - g 1 * w 1 - g 2 * w 2) / g 3,
      w 3, w 4,
      (w 7 - g 0 * w 0 - g 1 * w 3 - g 2 * w 4) / g 3,
      w 5,
      (w 8 - g 0 * w 1 - g 1 * w 3 - g 2 * w 5) / g 3,
      (w 9 - g 0 * w 2 - g 1 * w 4 - g 2 * w 5) / g 3]

/-- Quotient transition automorphism `T_{i,j} = A_i A_j⁻¹` on `W₂ ∪ W₃`. -/
def T10 (g : Fin 4 → K) (i j : Fin 5) (w : Fin 10 → K) : Fin 10 → K :=
  A10Mat g i (A10MatInv g j w)

theorem A10Mat_A10MatInv {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (i : Fin 5) (w : Fin 10 → K) : A10Mat g i (A10MatInv g i w) = w := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  funext k
  fin_cases i <;> fin_cases k <;> simp [A10Mat, A10MatInv] <;> field_simp <;> ring

theorem A10MatInv_A10Mat {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (i : Fin 5) (x : Fin 10 → K) : A10MatInv g i (A10Mat g i x) = x := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  funext k
  fin_cases i <;> fin_cases k <;> simp [A10Mat, A10MatInv] <;> field_simp <;> ring

theorem uCov10_dot_A10Mat (g : Fin 4 → K) (i : Fin 5) (x : Fin 10 → K) :
    ∑ k : Fin 10, uCov10 g k * A10Mat g i x k =
      g 0 ^ 2 * x 0 + g 0 * g 1 * x 1 + g 0 * g 2 * x 2 + g 0 * g 3 * x 3 +
      g 1 ^ 2 * x 4 + g 1 * g 2 * x 5 + g 1 * g 3 * x 6 +
      g 2 ^ 2 * x 7 + g 2 * g 3 * x 8 + g 3 ^ 2 * x 9 := by
  fin_cases i <;> simp [Fin.sum_univ_succ, uCov10, A10Mat] <;> ring

theorem uCov10_dot_T10 {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (i j : Fin 5) (w : Fin 10 → K) :
    ∑ k : Fin 10, uCov10 g k * T10 g i j w k = ∑ k : Fin 10, uCov10 g k * w k := by
  unfold T10
  rw [uCov10_dot_A10Mat g i, ← uCov10_dot_A10Mat g j, A10Mat_A10MatInv hg j]

/-! ### 3. Bridge to `tauUp`, Surjectivity on All 5 Faces & `kerImgClosure` -/

private theorem wt_ins_true_le2_s1a (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
  revert i v hv; decide

private theorem tauUp_direct_le2_s1a (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    tauUp R b η i v = η (Fin.insertNth i true v) := by
  unfold tauUp; rw [ite_eq_left (wt_ins_true_le2_s1a i v hv)]

private theorem v4_cases_s1a (v : Vertex 4) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) ∨ v = top4V := by
  revert v; decide

private theorem v4_cases_ne_top_s1a (v : Vertex 4) (hv : v ≠ top4V) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) := by
  revert v hv; decide

private theorem ins_true_bot_le2_s1a (i : Fin 5) :
    (Fin.insertNth (α := fun _ ↦ Bool) i true bot4V) i = true ∧
      Cube.weight (Fin.insertNth i true bot4V : Vertex 5) ≤ 2 := by
  revert i; decide

private theorem ins_true_singV_le2_s1a (i : Fin 5) (p : Fin 4) :
    (Fin.insertNth (α := fun _ ↦ Bool) i true (singV p)) i = true ∧
      Cube.weight (Fin.insertNth i true (singV p) : Vertex 5) ≤ 2 := by
  revert i p; decide

private theorem wt_singV_not_w23_s1a (p : Fin 4) :
    Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3 := by
  revert p; decide

private theorem wt_singV_le2_s1a (p : Fin 4) : Cube.weight (singV p) ≤ 2 := by
  revert p; decide

private theorem wt_ins_false_w2V_ne3_s1a (m : Fin 5) (r : Fin 6) :
    Cube.weight (Fin.insertNth m false (w2V r) : Vertex 5) ≠ 3 := by revert m r; decide

private theorem wt_ins_false_lagW3_eq3_s1a (m : Fin 5) (p : Fin 4) :
    Cube.weight (Fin.insertNth m false (lagW3 p) : Vertex 5) = 3 := by revert m p; decide

private theorem wt_ins_true_bot_eq1_s1a (m : Fin 5) :
    Cube.weight (Fin.insertNth m true bot4V : Vertex 5) = 1 := by revert m; decide

private theorem wt_ins_true_w2V_eq3_s1a (m : Fin 5) (r : Fin 6) :
    Cube.weight (Fin.insertNth m true (w2V r) : Vertex 5) = 3 := by revert m r; decide

private theorem wt_removeNth_eq1_s1a (i : Fin 5) (u₅ : Vertex 5)
    (hu2 : Cube.weight u₅ = 2) (hi : u₅ i = true) :
    Cube.weight (Fin.removeNth i u₅) = 1 := by
  revert i u₅ hu2 hi; decide

theorem wt_lagW3_eq3_s1a (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by
  revert q; decide

private theorem ins_false_lagW3_ne_ins_bot_s1a (m : Fin 5) (p : Fin 4) :
    (Fin.insertNth m false (lagW3 p) : Vertex 5) ≠ (Fin.insertNth (0 : Fin 5) true bot4V : Vertex 5) := by
  revert m p; decide

private theorem ins_false_w2V_ne_ins_bot_s1a (m : Fin 5) (r : Fin 6) :
    (Fin.insertNth m false (w2V r) : Vertex 5) ≠ (Fin.insertNth (0 : Fin 5) true bot4V : Vertex 5) := by
  revert m r; decide

/-- Exact index of `Fin.insertNth i true (w2V r)` inside `edgeV : Fin 10 → Vertex 5`. -/
private def insTrueW2Idx : Fin 5 → Fin 6 → Fin 10
  | 0, 0 => 4 | 0, 1 => 5 | 0, 2 => 6 | 0, 3 => 7 | 0, 4 => 8 | 0, 5 => 9
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 7 | 1, 4 => 8 | 1, 5 => 9
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 5 | 2, 4 => 6 | 2, 5 => 9
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 3 | 3, 3 => 4 | 3, 4 => 6 | 3, 5 => 8
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 4 | 4, 4 => 5 | 4, 5 => 7

private theorem ins_true_w2V_eq_edgeV (i : Fin 5) (r : Fin 6) :
    Fin.insertNth i true (w2V r) = edgeV (insTrueW2Idx i r) := by
  revert i r; decide

/-- Exact index of `Fin.insertNth m false (lagW3 p)` inside `edgeV : Fin 10 → Vertex 5`. -/
def insFalseW3Idx : Fin 5 → Fin 4 → Fin 10
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 0 | 1, 1 => 4 | 1, 2 => 5 | 1, 3 => 6
  | 2, 0 => 1 | 2, 1 => 4 | 2, 2 => 7 | 2, 3 => 8
  | 3, 0 => 2 | 3, 1 => 5 | 3, 2 => 7 | 3, 3 => 9
  | 4, 0 => 3 | 4, 1 => 6 | 4, 2 => 8 | 4, 3 => 9

theorem ins_false_lagW3_eq_edgeV (m : Fin 5) (p : Fin 4) :
    Fin.insertNth m false (lagW3 p) = edgeV (insFalseW3Idx m p) := by
  revert m p; decide

/-- **Bridge lemma:** on any `V5_w3`-supported `embedEdge x`, `tauUp R b (embedEdge x) i` equals
`embed10 (A10Mat g i x)` whenever `G[bot4V] = G[W₁] = 0` and `G[W₂] = a`, `G[W₃] = g`. -/
theorem tauUp_embedEdge_eq (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (x : Fin 10 → K) (i : Fin 5) :
    tauUp R b (embedEdge x) i = embed10 (A10Mat g i x) := by
  have hwt_ins_bot (m : Fin 5) : Cube.weight (Fin.insertNth m true bot4V : Vertex 5) ≠ 3 := by
    rw [wt_ins_true_bot_eq1_s1a]; decide
  have hwt_ins_w1 (m : Fin 5) (p : Fin 4) :
      Cube.weight (Fin.insertNth m true (singV p) : Vertex 5) ≠ 3 := by revert m p; decide
  funext v
  rcases v4_cases_s1a v with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩ | rfl
  · rw [tauUp_direct_le2_s1a R b _ i (by decide),
      embedEdge_apply_of_wt_ne3 x (hwt_ins_bot i),
      embed10_apply_of_not_w23 _ (by decide)]
  · rw [tauUp_direct_le2_s1a R b _ i (wt_singV_le2_s1a p),
      embedEdge_apply_of_wt_ne3 x (hwt_ins_w1 i p),
      embed10_apply_of_not_w23 _ (wt_singV_not_w23_s1a p)]
  · rw [embed10_apply_w23V]
    by_cases hk : k.1 < 6
    · set r : Fin 6 := ⟨k.1, hk⟩
      have hw : w23V k = w2V r := by fin_cases k <;> dsimp only at hk ⊢ <;> first | rfl | omega
      rw [hw, tauUp_direct_le2_s1a R b _ i (by rw [wt_w2V]),
        ins_true_w2V_eq_edgeV i r, embedEdge_apply_edgeV]
      fin_cases i <;> fin_cases k <;> dsimp only at hk ⊢ <;> first | rfl | omega
    · set q : Fin 4 := ⟨k.1 - 6, by omega⟩
      have hw : w23V k = lagW3 q := by fin_cases k <;> dsimp only at hk ⊢ <;> first | rfl | omega
      rw [hw, hW23]
      have ha0 : ∑ r : Fin 6, a r * embedEdge x (Fin.insertNth (i.succAbove q) false (w2V r)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [embedEdge_apply_of_wt_ne3 x (wt_ins_false_w2V_ne3_s1a _ r), mul_zero]
      rw [ha0, zero_add]
      have hterm (p : Fin 4) :
          embedEdge x (Fin.insertNth (i.succAbove q) false (lagW3 p)) =
            x (insFalseW3Idx (i.succAbove q) p) := by
        rw [ins_false_lagW3_eq_edgeV, embedEdge_apply_edgeV]
      simp_rw [hterm, Fin.sum_univ_four]
      have hA : ∀ (i' : Fin 5) (q' : Fin 4),
          g 0 * x (insFalseW3Idx (i'.succAbove q') 0) +
          g 1 * x (insFalseW3Idx (i'.succAbove q') 1) +
          g 2 * x (insFalseW3Idx (i'.succAbove q') 2) +
          g 3 * x (insFalseW3Idx (i'.succAbove q') 3) =
          A10Mat g i' x ⟨q'.1 + 6, by omega⟩ := by
        intro i' q'; fin_cases i' <;> fin_cases q' <;> rfl
      rw [hA i q]
      congr 1; exact Fin.ext (by dsimp only [q]; omega)
  · rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide)]

/-- **Unconditional Surjectivity on ALL 5 Faces** whenever all four `g q ≠ 0` (for ANY `a`). -/
theorem surj_all_of_allW3 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    ∀ i : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp R b η i v = w v := by
  intro i w
  let η₁ : Vertex 5 → K := fun u₅ ↦
    if u₅ i = true ∧ Cube.weight u₅ ≤ 2 then w (Fin.removeNth i u₅) else 0
  let w23_rem : Fin 10 → K := fun k ↦ w (w23V k) - tauUp R b η₁ i (w23V k)
  let η : Vertex 5 → K := fun u₅ ↦ η₁ u₅ + embedEdge (A10MatInv g i w23_rem) u₅
  refine ⟨η, fun v hv ↦ ?_⟩
  have hlin : tauUp R b η i v = tauUp R b η₁ i v + tauUp R b (embedEdge (A10MatInv g i w23_rem)) i v := by
    have h := tauUp_lin R b η₁ (embedEdge (A10MatInv g i w23_rem)) 1 i v
    simpa only [one_mul] using h
  rw [hlin, tauUp_embedEdge_eq R b a g hW23, A10Mat_A10MatInv hg i]
  rcases v4_cases_ne_top_s1a v hv with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
  · rw [embed10_apply_of_not_w23 _ (by decide), add_zero, tauUp_direct_le2_s1a R b _ i (by decide)]
    dsimp only [η₁]
    rw [ite_eq_left (ins_true_bot_le2_s1a i), Fin.removeNth_insertNth]
  · rw [embed10_apply_of_not_w23 _ (wt_singV_not_w23_s1a p), add_zero,
      tauUp_direct_le2_s1a R b _ i (wt_singV_le2_s1a p)]
    dsimp only [η₁]
    rw [ite_eq_left (ins_true_singV_le2_s1a i p), Fin.removeNth_insertNth]
  · rw [embed10_apply_w23V]
    dsimp only [w23_rem]; ring

/-- `e_{bot4V} ∈ kerImgClosure Finset.univ R b` unconditionally when `G[bot4V] = G[W₁] = 0`. -/
theorem bot4V_mem_kerImgClosure_of_allW3 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure Finset.univ R b := by
  let u₅ : Vertex 5 := Fin.insertNth (0 : Fin 5) true bot4V
  let η : Vertex 5 → K := Pi.single u₅ 1
  have h0_j : tauUpLin R b 1 η = 0 := by
    funext v
    change tauUp R b η 1 v = 0
    have hv_cases : Cube.weight v ≤ 2 ∨ (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
      revert v; decide
    rcases hv_cases with hle | ⟨q, rfl⟩ | rfl
    · rw [tauUp_direct_le2_s1a R b _ 1 hle]
      have hne : Fin.insertNth (1 : Fin 5) true v ≠ u₅ := by revert v; decide
      exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
    · rw [hW23]
      have h1 : ∀ r : Fin 6, η (Fin.insertNth ((1 : Fin 5).succAbove q) false (w2V r)) = 0 := fun r ↦
        Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (ins_false_w2V_ne_ins_bot_s1a _ r) 1
      have h2 : ∀ p : Fin 4, η (Fin.insertNth ((1 : Fin 5).succAbove q) false (lagW3 p)) = 0 := fun p ↦
        Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (ins_false_lagW3_ne_ins_bot_s1a _ p) 1
      simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
    · exact tauUp_top R b η 1
  have h0_i : tauUpLin R b 0 η = Pi.single bot4V 1 := by
    funext v
    change tauUp R b η 0 v = _
    by_cases hvb : v = bot4V
    · subst hvb; rw [tauUp_direct_le2_s1a R b _ 0 (by decide)]; simp [η, u₅]
    · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hvb]
      have hv_cases : Cube.weight v ≤ 2 ∨ (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
        revert v; decide
      rcases hv_cases with hle | ⟨q, rfl⟩ | rfl
      · rw [tauUp_direct_le2_s1a R b _ 0 hle]
        have hne : Fin.insertNth (0 : Fin 5) true v ≠ u₅ := fun h ↦
          hvb (by have := congrArg (Fin.removeNth (0 : Fin 5)) h; simpa [u₅] using this)
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
      · rw [hW23]
        have h1 : ∀ r : Fin 6, η (Fin.insertNth ((0 : Fin 5).succAbove q) false (w2V r)) = 0 := fun r ↦
          Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (ins_false_w2V_ne_ins_bot_s1a _ r) 1
        have h2 : ∀ p : Fin 4, η (Fin.insertNth ((0 : Fin 5).succAbove q) false (lagW3 p)) = 0 := fun p ↦
          Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (ins_false_lagW3_ne_ins_bot_s1a _ p) 1
        simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
      · exact tauUp_top R b η 0
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, Pi.single bot4V 1, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem (0 : Fin 5) (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ?_)
  refine Submodule.mem_iSup_of_mem (1 : Fin 5) (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ?_)
  exact ⟨η, by simp [kerImgStep, h0_j], h0_i⟩

/-- **`T10`-invariance of `kerImgClosure ∩ (W₂ ∪ W₃)`:** if `embed10 v ∈ kerImgClosure`, then
`embed10 (T10 g i j v) ∈ kerImgClosure`! -/
theorem T10_mem_kerImgClosure_of_allW3 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {v : Fin 10 → K} (hv : embed10 v ∈ kerImgClosure Finset.univ R b) (i j : Fin 5) :
    embed10 (T10 g i j v) ∈ kerImgClosure Finset.univ R b := by
  rw [mem_kerImgClosure_iff] at hv ⊢
  obtain ⟨n, hn⟩ := hv
  refine ⟨n + 1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, embed10 (T10 g i j v), ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ?_)
  refine ⟨embedEdge (A10MatInv g j v), ?_, ?_⟩
  · change tauUp R b (embedEdge (A10MatInv g j v)) j ∈ kerImgStep Finset.univ R b n
    rw [tauUp_embedEdge_eq R b a g hW23, A10Mat_A10MatInv hg j]
    exact hn
  · change tauUp R b (embedEdge (A10MatInv g j v)) i = embed10 (T10 g i j v)
    rw [tauUp_embedEdge_eq R b a g hW23]; rfl

/-- Single-slot `W₃` spillover of `Pi.single u₅ 1` in upper face `i` at `lagW3 q`. -/
def w3SpillQ (a : Fin 6 → K) (u₅ : Vertex 5) (i : Fin 5) (q : Fin 4) : K :=
  ∑ r : Fin 6, if decide (Fin.insertNth (i.succAbove q) false (w2V r) = u₅) then a r else 0

/-- Explicit `![0,0,0,0,0,0, ...]` `W₃`-spillover vector for weight-2 `u₅` in face `i`. -/
def w3Spill (a : Fin 6 → K) (u₅ : Vertex 5) (i : Fin 5) : Fin 10 → K :=
  ![0, 0, 0, 0, 0, 0,
    w3SpillQ a u₅ i 0, w3SpillQ a u₅ i 1, w3SpillQ a u₅ i 2, w3SpillQ a u₅ i 3]

/-- Pure `W₂ ∪ W₃` difference vector `M_i(e_{u₅}) - T_{i,j}(M_j(e_{u₅}))` for weight-2 `u₅`. -/
def vw2Vec (g : Fin 4 → K) (a : Fin 6 → K) (u₅ : Vertex 5) (j i : Fin 5) : Fin 10 → K :=
  w3Spill a u₅ i - T10 g i j (w3Spill a u₅ j)

theorem tauUp_single_w2_eq (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} (hu2 : Cube.weight u₅ = 2) (i : Fin 5) :
    tauUp R b (Pi.single u₅ 1) i =
      (if u₅ i = true then Pi.single (Fin.removeNth i u₅) 1 else 0) +
        embed10 (w3Spill a u₅ i) := by
  have hwt_ins_w3 (m : Fin 5) (p : Fin 4) : Fin.insertNth m false (lagW3 p) ≠ u₅ := fun h ↦ by
    have h1 := wt_ins_false_lagW3_eq3_s1a m p; rw [h, hu2] at h1; omega
  have hwt_ins_bot (m : Fin 5) : Fin.insertNth m true bot4V ≠ u₅ := fun h ↦ by
    have h1 := wt_ins_true_bot_eq1_s1a m; rw [h, hu2] at h1; omega
  have hwt_ins_w2 (m : Fin 5) (r : Fin 6) : Fin.insertNth m true (w2V r) ≠ u₅ := fun h ↦ by
    have h1 := wt_ins_true_w2V_eq3_s1a m r; rw [h, hu2] at h1; omega
  funext v
  simp only [Pi.add_apply]
  have hv_cases : v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ r : Fin 6, v = w2V r) ∨
      (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by revert v; decide
  rcases hv_cases with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨q, rfl⟩ | rfl
  · rw [tauUp_direct_le2_s1a R b _ i (by decide),
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (hwt_ins_bot i),
      embed10_apply_of_not_w23 _ (by decide), add_zero]
    split_ifs with hi
    · have hne : bot4V ≠ Fin.removeNth i u₅ := fun h ↦ by
        have hwt := wt_removeNth_eq1_s1a i u₅ hu2 hi
        rw [← h] at hwt; exact absurd hwt (by decide)
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne]
    · rfl
  · rw [tauUp_direct_le2_s1a R b _ i (wt_singV_le2_s1a p),
      embed10_apply_of_not_w23 _ (wt_singV_not_w23_s1a p), add_zero]
    split_ifs with hi
    · by_cases hvp : singV p = Fin.removeNth i u₅
      · rw [hvp, Pi.single_eq_same]
        have hins : Fin.insertNth i true (Fin.removeNth i u₅) = u₅ := by
          ext k; by_cases hk : k = i
          · subst hk; simp [hi]
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
            simp [Fin.insertNth_apply_succAbove, Fin.removeNth]
        rw [hins, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hvp]
        have hne : Fin.insertNth i true (singV p) ≠ u₅ := fun h ↦
          hvp (by have := congrArg (Fin.removeNth i) h; simpa using this)
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne]
    · have hne : Fin.insertNth i true (singV p) ≠ u₅ := fun h ↦ by
        have := congrFun h i
        rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at this
        exact hi this.symm
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne]; rfl
  · rw [tauUp_direct_le2_s1a R b _ i (by rw [wt_w2V]),
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (hwt_ins_w2 i r)]
    have hem : embed10 (w3Spill a u₅ i) (w2V r) = 0 := by
      have heq : w2V r = w23V ⟨r.1, by omega⟩ := by fin_cases r <;> rfl
      rw [heq, embed10_apply_w23V]
      fin_cases r <;> rfl
    rw [hem, add_zero]
    split_ifs with hi
    · have hne : w2V r ≠ Fin.removeNth i u₅ := fun h ↦ by
        have hwt := wt_removeNth_eq1_s1a i u₅ hu2 hi
        rw [← h, wt_w2V] at hwt; omega
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne]
    · rfl
  · rw [hW23]
    have hg0 : ∑ p : Fin 4, g p * (Pi.single u₅ (1 : K) : Vertex 5 → K)
        (Fin.insertNth (i.succAbove q) false (lagW3 p)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (hwt_ins_w3 _ p), mul_zero]
    rw [hg0, add_zero]
    have h0_if : (if u₅ i = true then (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K)
        else 0) (lagW3 q) = 0 := by
      split_ifs with hi
      · have hne : lagW3 q ≠ Fin.removeNth i u₅ := fun h ↦ by
          have hwt := wt_removeNth_eq1_s1a i u₅ hu2 hi
          rw [← h, wt_lagW3_eq3_s1a] at hwt; omega
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne]
      · rfl
    rw [h0_if, zero_add]
    have heq : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := by fin_cases q <;> rfl
    rw [heq, embed10_apply_w23V]
    have hsp : w3Spill a u₅ i ⟨q.1 + 6, by omega⟩ = w3SpillQ a u₅ i q := by
      fin_cases q <;> rfl
    rw [hsp, w3SpillQ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : Fin.insertNth (i.succAbove q) false (w2V r) = u₅
    · simp only [decide_eq_true_eq, h, ite_true, Pi.single_eq_same, mul_one]
    · simp only [decide_eq_true_eq, ite_eq_right h,
        Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) h, mul_zero]
  · rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide), add_zero]
    split_ifs with hi
    · have hne : top4V ≠ Fin.removeNth i u₅ := fun h ↦ by
        have hwt := wt_removeNth_eq1_s1a i u₅ hu2 hi
        rw [← h] at hwt; exact absurd hwt (by decide)
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne]
    · rfl

/-- For ANY weight-2 `u₅` with `u₅ j = false` and `u₅ i = false`, `embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure`! -/
theorem vw2Vec_mem_kerImgClosure_of_allW3 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} (hu2 : Cube.weight u₅ = 2) {j i : Fin 5}
    (hj : u₅ j = false) (hi : u₅ i = false) :
    embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure Finset.univ R b := by
  let η : Vertex 5 → K := Pi.single u₅ 1 - embedEdge (A10MatInv g j (w3Spill a u₅ j))
  have hsub_lin (m : Fin 5) : tauUp R b η m =
      tauUp R b (Pi.single u₅ 1) m - tauUp R b (embedEdge (A10MatInv g j (w3Spill a u₅ j))) m := by
    funext v
    have h := tauUp_lin R b (Pi.single u₅ 1) (embedEdge (A10MatInv g j (w3Spill a u₅ j))) (-1) m v
    have hη : (fun S ↦ (Pi.single u₅ (1 : K) : Vertex 5 → K) S +
        (-1) * embedEdge (A10MatInv g j (w3Spill a u₅ j)) S) = η := by
      funext S; simp [η, sub_eq_add_neg]
    rw [hη] at h
    simp only [Pi.sub_apply]
    linear_combination h
  have hker : tauUpLin R b j η = 0 := by
    change tauUp R b η j = 0
    rw [hsub_lin j, tauUp_single_w2_eq R b a g hW23 hu2 j, ite_eq_right (by simp [hj]), zero_add,
      tauUp_embedEdge_eq R b a g hW23, A10Mat_A10MatInv hg j, sub_self]
  have himg : tauUpLin R b i η = embed10 (vw2Vec g a u₅ j i) := by
    change tauUp R b η i = _
    rw [hsub_lin i, tauUp_single_w2_eq R b a g hW23 hu2 i, ite_eq_right (by simp [hi]), zero_add,
      tauUp_embedEdge_eq R b a g hW23, ← embed10_sub]
    rfl
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, embed10 (vw2Vec g a u₅ j i), ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ?_)
  exact ⟨η, by simp [kerImgStep, hker], himg⟩

/-- For ANY weight-2 `u₅` with `u₅ j = false` and `u₅ i = true`, the `W₁`-lift
`Pi.single (Fin.removeNth i u₅) 1 + embed10 (vw2Vec g a u₅ j i)` lies in `kerImgClosure`! -/
theorem w1Lift_mem_kerImgClosure_of_allW3 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} (hu2 : Cube.weight u₅ = 2) {j i : Fin 5}
    (hj : u₅ j = false) (hi : u₅ i = true) :
    (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure Finset.univ R b := by
  let η : Vertex 5 → K := Pi.single u₅ 1 - embedEdge (A10MatInv g j (w3Spill a u₅ j))
  have hsub_lin (m : Fin 5) : tauUp R b η m =
      tauUp R b (Pi.single u₅ 1) m - tauUp R b (embedEdge (A10MatInv g j (w3Spill a u₅ j))) m := by
    funext v
    have h := tauUp_lin R b (Pi.single u₅ 1) (embedEdge (A10MatInv g j (w3Spill a u₅ j))) (-1) m v
    have hη : (fun S ↦ (Pi.single u₅ (1 : K) : Vertex 5 → K) S +
        (-1) * embedEdge (A10MatInv g j (w3Spill a u₅ j)) S) = η := by
      funext S; simp [η, sub_eq_add_neg]
    rw [hη] at h
    simp only [Pi.sub_apply]
    linear_combination h
  have hker : tauUpLin R b j η = 0 := by
    change tauUp R b η j = 0
    rw [hsub_lin j, tauUp_single_w2_eq R b a g hW23 hu2 j, ite_eq_right (by simp [hj]), zero_add,
      tauUp_embedEdge_eq R b a g hW23, A10Mat_A10MatInv hg j, sub_self]
  have himg : tauUpLin R b i η =
      (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a u₅ j i) := by
    change tauUp R b η i = _
    rw [hsub_lin i, tauUp_single_w2_eq R b a g hW23 hu2 i, ite_eq_left hi,
      tauUp_embedEdge_eq R b a g hW23, add_sub_assoc, ← embed10_sub]
    rfl
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _,
    (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a u₅ j i),
    ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ?_)
  exact ⟨η, by simp [kerImgStep, hker], himg⟩

/-! ### 4. Single-Seed Generation of `H_9 = ker(uCov10 g)` (`s3_1` Depth-≤1 Basis) -/

/-- Canonical seed vectors in `H_9 = ker(uCov10 g)`. -/
def seedS0 (g : Fin 4 → K) : Fin 10 → K := ![1, 0, 0, 0, 0, 0, g 1, 0, 0, 0]
def seedS30 (g : Fin 4 → K) : Fin 10 → K := ![0, 0, 0, 1, 0, 0, 0, g 2, 0, 0]
def seedS31 (g : Fin 4 → K) : Fin 10 → K := ![0, 0, 0, 1, 0, 0, 0, 0, g 1, 0]
def seedS51 (g : Fin 4 → K) : Fin 10 → K := ![0, 0, 0, 0, 0, 1, 0, 0, 0, g 2]

/-- Explicit standard basis vectors `e_k : Fin 10 → K` as `![...]` literals (avoids `vecTail`). -/
def e10 : Fin 10 → Fin 10 → K
  | 0 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 3 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  | 5 => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
  | 7 => ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
  | 8 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  | 9 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Standard `H_9` basis vector `b_k = g 3 • e_k - uCov10 g k • e_9` (`k = 0..8`). -/
def h9Basis (g : Fin 4 → K) (k : Fin 9) : Fin 10 → K :=
  g 3 • e10 k.castSucc - uCov10 g k.castSucc • e10 9

/-- **Pure-Monomial `H_9` Generation from `seedS31 g`:**
if a `T10`-invariant submodule `U ≤ (Fin 10 → K)` contains `seedS31 g`, then `U` contains the
entire 9-dimensional hyperplane `{v | ∑ k, uCov10 g k * v k = 0}`! -/
theorem H9_sub_of_seedS31 {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (U : Submodule K (Fin 10 → K))
    (hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U)
    (hs : seedS31 g ∈ U) :
    ∀ v : Fin 10 → K, (∑ k : Fin 10, uCov10 g k * v k = 0) → v ∈ U := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  set v0 := seedS31 g
  set v01 := T10 g 0 1 v0
  set v02 := T10 g 0 2 v0
  set v04 := T10 g 0 4 v0
  set v12 := T10 g 1 2 v0
  set v14 := T10 g 1 4 v0
  set v20 := T10 g 2 0 v0
  set v24 := T10 g 2 4 v0
  set v40 := T10 g 4 0 v0
  have hv0 : v0 ∈ U := hs
  have hv01 : v01 ∈ U := hT 0 1 v0 hs
  have hv02 : v02 ∈ U := hT 0 2 v0 hs
  have hv04 : v04 ∈ U := hT 0 4 v0 hs
  have hv12 : v12 ∈ U := hT 1 2 v0 hs
  have hv14 : v14 ∈ U := hT 1 4 v0 hs
  have hv20 : v20 ∈ U := hT 2 0 v0 hs
  have hv24 : v24 ∈ U := hT 2 4 v0 hs
  have hv40 : v40 ∈ U := hT 4 0 v0 hs
  -- Precompute explicit `![...]` forms of the 8 depth-1 images once (fast `field_simp; ring`!).
  have hv01_eq : v01 = ![-g 2 / g 1, (g 1 - g 2) / g 1, 0, 1, 0, 0, -g 2 ^ 2 / g 1, 0, g 1, 0] := by
    funext r; fin_cases r <;> dsimp [v01, v0, seedS31, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
  have hv02_eq : v02 = ![-g 2 / g 1, 1, 0, 0, 0, 0, 0, -g 2, g 1, 0] := by
    funext r; fin_cases r <;> dsimp [v02, v0, seedS31, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
  have hv04_eq : v04 = ![1, 0, -g 1 / g 3, 0, 0, 0, 0, g 1, 0, -g 1 ^ 2 / g 3] := by
    funext r; fin_cases r <;> dsimp [v04, v0, seedS31, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
  have hv12_eq : v12 = ![0, 0, 0, 0, 0, 0, 0, -g 2, g 1, 0] := by
    funext r; fin_cases r <;> dsimp [v12, v0, seedS31, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
  have hv14_eq : v14 = ![0, 0, 0, 0, 0, 0, 0, g 1, 0, -g 1 ^ 2 / g 3] := by
    funext r; fin_cases r <;> dsimp [v14, v0, seedS31, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
  have hv20_eq : v20 = ![0, (g 1 - g 2) / g 0, 0, 0, 0, 0, -g 2 ^ 2 / g 0, 0, g 1, 0] := by
    funext r; fin_cases r <;> dsimp [v20, v0, seedS31, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
  have hv24_eq : v24 = ![0, 0, 0, 0, -g 1 / g 3, 0, 0, 0, 0, -g 1 ^ 2 / g 3] := by
    funext r; fin_cases r <;> dsimp [v24, v0, seedS31, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
  have hv40_eq : v40 = ![0, -g 2 / g 0, (g 1 - g 2) / g 0, 0, 0, 1, -g 2 ^ 2 / g 0, 0, 0, g 1] := by
    funext r; fin_cases r <;> dsimp [v40, v0, seedS31, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
  have hb0 : h9Basis g 0 ∈ U := by
    have heq : h9Basis g 0 =
        (g 1 * g 3 / g 2) • v0 + (-(g 1 * g 3 / g 2)) • v01 + (-(g 0 * g 3 / g 2)) • v12 +
        (-(g 0 * g 3 / g 1)) • v14 + (g 0 * g 3 / g 2) • v20 := by
      rw [hv01_eq, hv12_eq, hv14_eq, hv20_eq]
      funext r; fin_cases r <;> dsimp [h9Basis, e10, uCov10, v0, seedS31] <;> field_simp <;> ring
    rw [heq]; exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem _ hv0)
      (U.smul_mem _ hv01)) (U.smul_mem _ hv12)) (U.smul_mem _ hv14)) (U.smul_mem _ hv20)
  have hb1 : h9Basis g 1 ∈ U := by
    have heq : h9Basis g 1 =
        g 3 • v0 + (-g 3) • v01 + g 3 • v02 + (-(g 3 * (g 0 + g 1) / g 1)) • v12 +
        (-(g 0 * g 2 * g 3 / g 1 ^ 2)) • v14 + (g 0 * g 3 / g 1) • v20 := by
      rw [hv01_eq, hv02_eq, hv12_eq, hv14_eq, hv20_eq]
      funext r; fin_cases r <;> dsimp [h9Basis, e10, uCov10, v0, seedS31] <;> field_simp <;> ring
    rw [heq]; exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem _ hv0)
      (U.smul_mem _ hv01)) (U.smul_mem _ hv02)) (U.smul_mem _ hv12)) (U.smul_mem _ hv14))
      (U.smul_mem _ hv20)
  have hb2 : h9Basis g 2 ∈ U := by
    have heq : h9Basis g 2 =
        (g 3 ^ 2 / g 2) • v0 + (-(g 3 ^ 2 / g 2)) • v01 + (-(g 3 ^ 2 / g 1)) • v04 +
        (-(g 0 * g 3 ^ 2 / (g 1 * g 2))) • v12 + (-(g 3 ^ 2 * (g 0 - g 1) / g 1 ^ 2)) • v14 +
        (g 0 * g 3 ^ 2 / (g 1 * g 2)) • v20 := by
      rw [hv01_eq, hv04_eq, hv12_eq, hv14_eq, hv20_eq]
      funext r; fin_cases r <;> dsimp [h9Basis, e10, uCov10, v0, seedS31] <;> field_simp <;> ring
    rw [heq]; exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem _ hv0)
      (U.smul_mem _ hv01)) (U.smul_mem _ hv04)) (U.smul_mem _ hv12)) (U.smul_mem _ hv14))
      (U.smul_mem _ hv20)
  have hb3 : h9Basis g 3 ∈ U := by
    have heq : h9Basis g 3 = g 3 • v0 + (-g 3) • v12 + (-(g 2 * g 3 / g 1)) • v14 := by
      rw [hv12_eq, hv14_eq]
      funext r; fin_cases r <;> dsimp [h9Basis, e10, uCov10, v0, seedS31] <;> field_simp <;> ring
    rw [heq]; exact U.add_mem (U.add_mem (U.smul_mem _ hv0) (U.smul_mem _ hv12))
      (U.smul_mem _ hv14)
  have hb4 : h9Basis g 4 ∈ U := by
    have heq : h9Basis g 4 = (-(g 3 ^ 2 / g 1)) • v24 := by
      rw [hv24_eq]
      funext r; fin_cases r <;> dsimp [h9Basis, e10, uCov10] <;> field_simp <;> ring
    rw [heq]; exact U.smul_mem _ hv24
  have hb5 : h9Basis g 5 ∈ U := by
    have heq : h9Basis g 5 =
        (g 3 * (g 1 * g 2 - g 1 * g 3 + g 2 * g 3) / (g 0 * g 2)) • v0 +
        (-(g 3 * (g 1 * g 2 - g 1 * g 3 + g 2 * g 3) / (g 0 * g 2))) • v01 +
        (g 1 * g 3 / g 0) • v02 +
        (g 3 ^ 2 * (g 1 - g 2) / (g 0 * g 1)) • v04 +
        (g 3 * (g 0 * g 1 * g 3 - g 0 * g 2 * g 3 - g 1 ^ 2 * g 2) / (g 0 * g 1 * g 2)) • v12 +
        (g 3 ^ 2 * (g 0 - g 1) * (g 1 - g 2) / (g 0 * g 1 ^ 2)) • v14 +
        (-(g 3 ^ 2 * (g 1 - g 2) / (g 1 * g 2))) • v20 +
        g 3 • v40 := by
      rw [hv01_eq, hv02_eq, hv04_eq, hv12_eq, hv14_eq, hv20_eq, hv40_eq]
      funext r; fin_cases r <;> dsimp [h9Basis, e10, uCov10, v0, seedS31] <;> field_simp <;> ring
    rw [heq]
    exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem
      (U.smul_mem _ hv0) (U.smul_mem _ hv01)) (U.smul_mem _ hv02)) (U.smul_mem _ hv04))
      (U.smul_mem _ hv12)) (U.smul_mem _ hv14)) (U.smul_mem _ hv20)) (U.smul_mem _ hv40)
  have hb6 : h9Basis g 6 ∈ U := by
    have heq : h9Basis g 6 =
        (g 3 * (g 1 - g 2) / g 2 ^ 2) • v0 +
        (-(g 3 * (g 1 - g 2) / g 2 ^ 2)) • v01 +
        (g 3 * (g 1 - g 2) / g 2 ^ 2) • v02 +
        (g 3 * (g 0 * g 2 - g 1 ^ 2 + g 1 * g 2) / (g 1 * g 2 ^ 2)) • v12 +
        (g 0 * g 3 / g 1 ^ 2) • v14 +
        (-(g 0 * g 3 / (g 1 * g 2))) • v20 := by
      rw [hv01_eq, hv02_eq, hv12_eq, hv14_eq, hv20_eq]
      funext r; fin_cases r <;> dsimp [h9Basis, e10, uCov10, v0, seedS31] <;> field_simp <;> ring
    rw [heq]; exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem _ hv0)
      (U.smul_mem _ hv01)) (U.smul_mem _ hv02)) (U.smul_mem _ hv12)) (U.smul_mem _ hv14))
      (U.smul_mem _ hv20)
  have hb7 : h9Basis g 7 ∈ U := by
    have heq : h9Basis g 7 = (g 3 / g 1) • v14 := by
      rw [hv14_eq]
      funext r; fin_cases r <;> dsimp [h9Basis, e10, uCov10] <;> field_simp <;> ring
    rw [heq]; exact U.smul_mem _ hv14
  have hb8 : h9Basis g 8 ∈ U := by
    have heq : h9Basis g 8 = (g 3 / g 1) • v12 + (g 2 * g 3 / g 1 ^ 2) • v14 := by
      rw [hv12_eq, hv14_eq]
      funext r; fin_cases r <;> dsimp [h9Basis, e10, uCov10] <;> field_simp <;> ring
    rw [heq]; exact U.add_mem (U.smul_mem _ hv12) (U.smul_mem _ hv14)
  have hb (k : Fin 9) : h9Basis g k ∈ U := by
    fin_cases k
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6
    · exact hb7
    · exact hb8
  intro v hv
  have hsum10 (f : Fin 10 → K) :
      ∑ k : Fin 10, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
    ring
  have hsum9 (f : Fin 9 → K) :
      ∑ k : Fin 9, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) = _
    ring
  rw [hsum10] at hv
  have hdecomp : v = ∑ k : Fin 9, (v k.castSucc / g 3) • h9Basis g k := by
    funext r
    rw [Finset.sum_apply, hsum9]
    fin_cases r <;>
      dsimp only [Fin.castSucc_zero, Fin.castSucc_one, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        h9Basis, e10, uCov10] at hv ⊢ <;>
      dsimp at hv ⊢ <;>
      (field_simp [h3]; first | ring1 | linear_combination hv)
  rw [hdecomp]
  exact U.sum_mem fun k _ ↦ U.smul_mem _ (hb k)

theorem seedS31_mem_of_seedS30 {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (U : Submodule K (Fin 10 → K))
    (hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U)
    (hs : seedS30 g ∈ U) : seedS31 g ∈ U := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have heq : seedS31 g = (-(g 2 / g 1)) • T10 g 1 3 (seedS30 g) := by
    funext r; fin_cases r <;>
      dsimp [seedS31, seedS30, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
  rw [heq]; exact U.smul_mem _ (hT 1 3 _ hs)

theorem seedS31_mem_of_seedS0 {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (U : Submodule K (Fin 10 → K))
    (hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U)
    (hs : seedS0 g ∈ U) : seedS31 g ∈ U := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have heq : seedS31 g =
      (g 2 / g 0) • seedS0 g + (g 2 * (g 0 - g 1) / g 0 ^ 2) • T10 g 0 3 (seedS0 g) +
      (-(g 2 / g 0)) • T10 g 2 3 (seedS0 g) := by
    funext r; fin_cases r <;>
      dsimp [seedS31, seedS0, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
  rw [heq]
  exact U.add_mem (U.add_mem (U.smul_mem _ hs) (U.smul_mem _ (hT 0 3 _ hs)))
    (U.smul_mem _ (hT 2 3 _ hs))

theorem seedS31_mem_of_seedS51 {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (U : Submodule K (Fin 10 → K))
    (hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U)
    (hs : seedS51 g ∈ U) : seedS31 g ∈ U := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have hs30 : seedS30 g ∈ U := by
    have heq : seedS30 g =
        (g 1 / g 3) • seedS51 g + (g 1 * (g 3 - g 2) / g 3 ^ 2) • T10 g 4 1 (seedS51 g) +
        (-(g 1 / g 3)) • T10 g 2 1 (seedS51 g) := by
      funext r; fin_cases r <;>
        dsimp [seedS30, seedS51, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
    rw [heq]
    exact U.add_mem (U.add_mem (U.smul_mem _ hs) (U.smul_mem _ (hT 4 1 _ hs)))
      (U.smul_mem _ (hT 2 1 _ hs))
  exact seedS31_mem_of_seedS30 hg U hT hs30

/-! ### 5. Subcase 1a: `a ≠ 0` → `H_9 ⊆ kerImgClosure` → Full 15D OR 14D `ker(uCov15)` -/

/-- Exact 14D left-invariant covector on the special locus `a = c • (g₀g₁, g₀g₂, g₀g₃, g₁g₂, g₁g₃, g₂g₃)`.
Nonzero on EVERY vertex in `W₁ ∪ W₂ ∪ W₃` (`r ≠ bot4V ∧ r ≠ top4V`)! -/
def uCov15 (g : Fin 4 → K) (c : K) (v : Vertex 4) : K :=
  if v = singV 0 then -(c * g 1 * g 2 * g 3)
  else if v = singV 1 then -(c * g 0 * g 2 * g 3)
  else if v = singV 2 then -(c * g 0 * g 1 * g 3)
  else if v = singV 3 then -(c * g 0 * g 1 * g 2)
  else ∑ k : Fin 10, if v = w23V k then uCov10 g k else 0

theorem uCov15_top (g : Fin 4 → K) (c : K) : uCov15 g c top4V = 0 := by
  unfold uCov15
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]
  refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by revert k; decide)

theorem uCov15_bot (g : Fin 4 → K) (c : K) : uCov15 g c bot4V = 0 := by
  unfold uCov15
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]
  refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by revert k; decide)

theorem uCov15_apply_singV (g : Fin 4 → K) (c : K) (p : Fin 4) :
    uCov15 g c (singV p) =
      match p with
      | 0 => -(c * g 1 * g 2 * g 3)
      | 1 => -(c * g 0 * g 2 * g 3)
      | 2 => -(c * g 0 * g 1 * g 3)
      | 3 => -(c * g 0 * g 1 * g 2) := by
  fin_cases p <;> dsimp only <;> unfold uCov15
  · rw [ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]

theorem uCov15_apply_w23V (g : Fin 4 → K) (c : K) (k : Fin 10) :
    uCov15 g c (w23V k) = uCov10 g k := by
  have hns (p : Fin 4) : w23V k ≠ singV p := by revert k p; decide
  unfold uCov15
  rw [ite_eq_right (hns 0), ite_eq_right (hns 1), ite_eq_right (hns 2), ite_eq_right (hns 3)]
  rw [Finset.sum_eq_single k]
  · exact ite_eq_left rfl
  · intro j _ hjk; exact ite_eq_right (fun h ↦ hjk (w23V_injective h.symm))
  · intro h; exact absurd (Finset.mem_univ k) h

theorem uCov15_ne_zero_of_mid {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    {c : K} (hc : c ≠ 0) {v : Vertex 4} (hnb : v ≠ bot4V) (hnt : v ≠ top4V) :
    uCov15 g c v ≠ 0 := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have hv_cases : (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) := by
    revert v hnb hnt; decide
  rcases hv_cases with ⟨p, rfl⟩ | ⟨k, rfl⟩
  · rw [uCov15_apply_singV]
    fin_cases p
    · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hc h1) h2) h3)
    · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hc h0) h2) h3)
    · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hc h0) h1) h3)
    · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hc h0) h1) h2)
  · rw [uCov15_apply_w23V]
    fin_cases k
    · exact neg_ne_zero.mpr (mul_ne_zero h0 h1)
    · exact neg_ne_zero.mpr (mul_ne_zero h0 h2)
    · exact neg_ne_zero.mpr (mul_ne_zero h0 h3)
    · exact neg_ne_zero.mpr (mul_ne_zero h1 h2)
    · exact neg_ne_zero.mpr (mul_ne_zero h1 h3)
    · exact neg_ne_zero.mpr (mul_ne_zero h2 h3)
    · exact h0
    · exact h1
    · exact h2
    · exact h3

-- Fast `w3SpillQ` evaluators for concrete `(u₅, i, q)`!
private theorem w3SpillQ_eq_a {a : Fin 6 → K} {u₅ : Vertex 5} (i : Fin 5) (q : Fin 4) (r₀ : Fin 6)
    (h : ∀ r : Fin 6, (Fin.insertNth (i.succAbove q) false (w2V r) = u₅) ↔ r = r₀) :
    w3SpillQ a u₅ i q = a r₀ := by
  unfold w3SpillQ
  rw [Finset.sum_eq_single r₀]
  · simp only [decide_eq_true ((h r₀).mpr rfl), ite_true]
  · intro r _ hr; simp only [decide_eq_false (fun heq ↦ hr ((h r).mp heq)), Bool.false_eq_true, ite_false]
  · intro hmem; exact absurd (Finset.mem_univ r₀) hmem

private theorem w3SpillQ_eq_zero {a : Fin 6 → K} {u₅ : Vertex 5} (i : Fin 5) (q : Fin 4)
    (h : ∀ r : Fin 6, Fin.insertNth (i.succAbove q) false (w2V r) ≠ u₅) :
    w3SpillQ a u₅ i q = 0 := by
  unfold w3SpillQ
  exact Finset.sum_eq_zero fun r _ ↦ by
    simp only [decide_eq_false (h r), Bool.false_eq_true, ite_false]

private theorem w3Spill_eq_of_q (a : Fin 6 → K) (u₅ : Vertex 5) (i : Fin 5) (c6 c7 c8 c9 : K)
    (h6 : w3SpillQ a u₅ i 0 = c6) (h7 : w3SpillQ a u₅ i 1 = c7)
    (h8 : w3SpillQ a u₅ i 2 = c8) (h9 : w3SpillQ a u₅ i 3 = c9) :
    w3Spill a u₅ i = ![0, 0, 0, 0, 0, 0, c6, c7, c8, c9] := by
  unfold w3Spill; rw [h6, h7, h8, h9]

set_option maxHeartbeats 600000 in
/-- **Subcase 1a `H_9` Generation:** whenever `∀ q, g q ≠ 0`, `∑ q, g q ≠ 0`, and `∃ r, a r ≠ 0`,
`kerImgClosure Finset.univ R b` contains `embed10 v` for EVERY `v ∈ H_9 = ker(uCov10 g)`! -/
theorem H9_sub_kerImgClosure_of_w2_ne_zero (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hsum : g 0 + g 1 + g 2 + g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha_ne : ∃ r : Fin 6, a r ≠ 0) :
    ∀ v : Fin 10 → K, (∑ k : Fin 10, uCov10 g k * v k = 0) →
      embed10 v ∈ kerImgClosure Finset.univ R b := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  let U : Submodule K (Fin 10 → K) :=
    { carrier := {v | embed10 v ∈ kerImgClosure Finset.univ R b}
      add_mem' := fun {u v} hu hv ↦ by
        show embed10 (u + v) ∈ kerImgClosure Finset.univ R b
        rw [embed10_add]; exact Submodule.add_mem _ hu hv
      zero_mem' := by
        show embed10 (0 : Fin 10 → K) ∈ kerImgClosure Finset.univ R b
        rw [embed10_zero]; exact Submodule.zero_mem _
      smul_mem' := fun c {v} hv ↦ by
        show embed10 (c • v) ∈ kerImgClosure Finset.univ R b
        rw [embed10_smul]; exact Submodule.smul_mem _ c hv }
  have hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U := fun i j v hv ↦
    T10_mem_kerImgClosure_of_allW3 R b a g hg hW23 hv i j
  have hvw2 (u₅ : Vertex 5) (hu2 : Cube.weight u₅ = 2) (j i : Fin 5)
      (hj : u₅ j = false) (hi : u₅ i = false) : vw2Vec g a u₅ j i ∈ U :=
    vw2Vec_mem_kerImgClosure_of_allW3 R b a g hg hW23 hu2 hj hi
  suffices hs31 : seedS31 g ∈ U from H9_sub_of_seedS31 hg U hT hs31
  -- Case 1: `a 0 ≠ 0` → `vw2(00011, 0 → 1) = (-a0/g0) • seedS0`!
  by_cases ha0 : a 0 ≠ 0
  · let u := ![false, false, false, true, true]
    have hmem := hvw2 u (by decide) 0 1 (by decide) (by decide)
    have hsp0 : w3Spill a u 0 = ![0, 0, 0, 0, 0, 0, a 0, a 0, 0, 0] :=
      w3Spill_eq_of_q a u 0 (a 0) (a 0) 0 0
        (w3SpillQ_eq_a 0 0 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a 0 1 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero 0 2 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero 0 3 (by dsimp only [u]; decide))
    have hsp1 : w3Spill a u 1 = ![0, 0, 0, 0, 0, 0, a 0, a 0, 0, 0] :=
      w3Spill_eq_of_q a u 1 (a 0) (a 0) 0 0
        (w3SpillQ_eq_a 1 0 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a 1 1 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero 1 2 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero 1 3 (by dsimp only [u]; decide))
    have hs0 : seedS0 g ∈ U := by
      have heq : seedS0 g = (-(g 0 / a 0)) • vw2Vec g a u 0 1 := by
        unfold vw2Vec; rw [hsp0, hsp1]
        funext r; fin_cases r <;> dsimp [seedS0, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
      rw [heq]; exact U.smul_mem _ hmem
    exact seedS31_mem_of_seedS0 hg U hT hs0
  -- Case 2: `a 5 ≠ 0` → `vw2(11000, 4 → 3) = (-a5/g3) • seedS51`!
  by_cases ha5 : a 5 ≠ 0
  · let u := ![true, true, false, false, false]
    have hmem := hvw2 u (by decide) 4 3 (by decide) (by decide)
    have hsp4 : w3Spill a u 4 = ![0, 0, 0, 0, 0, 0, 0, 0, a 5, a 5] :=
      w3Spill_eq_of_q a u 4 0 0 (a 5) (a 5)
        (w3SpillQ_eq_zero 4 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero 4 1 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a 4 2 5 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a 4 3 5 (by dsimp only [u]; decide))
    have hsp3 : w3Spill a u 3 = ![0, 0, 0, 0, 0, 0, 0, 0, a 5, a 5] :=
      w3Spill_eq_of_q a u 3 0 0 (a 5) (a 5)
        (w3SpillQ_eq_zero 3 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero 3 1 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a 3 2 5 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a 3 3 5 (by dsimp only [u]; decide))
    have hs51 : seedS51 g ∈ U := by
      have heq : seedS51 g = (-(g 3 / a 5)) • vw2Vec g a u 4 3 := by
        unfold vw2Vec; rw [hsp4, hsp3]
        funext r; fin_cases r <;> dsimp [seedS51, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
      rw [heq]; exact U.smul_mem _ hmem
    exact seedS31_mem_of_seedS51 hg U hT hs51
  -- Case 3: `a 3 ≠ 0` → `vw2(10001, 2 → 3) = (-a3/g1) • seedS31`!
  by_cases ha3 : a 3 ≠ 0
  · let u := ![true, false, false, false, true]
    have hmem := hvw2 u (by decide) 2 3 (by decide) (by decide)
    have hsp2 : w3Spill a u 2 = ![0, 0, 0, 0, 0, 0, 0, a 3, a 3, 0] :=
      w3Spill_eq_of_q a u 2 0 (a 3) (a 3) 0
        (w3SpillQ_eq_zero 2 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a 2 1 3 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a 2 2 3 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero 2 3 (by dsimp only [u]; decide))
    have hsp3 : w3Spill a u 3 = ![0, 0, 0, 0, 0, 0, 0, a 3, a 3, 0] :=
      w3Spill_eq_of_q a u 3 0 (a 3) (a 3) 0
        (w3SpillQ_eq_zero 3 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a 3 1 3 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a 3 2 3 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero 3 3 (by dsimp only [u]; decide))
    have heq : seedS31 g = (-(g 1 / a 3)) • vw2Vec g a u 2 3 := by
      unfold vw2Vec; rw [hsp2, hsp3]
      funext r; fin_cases r <;> dsimp [seedS31, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
    rw [heq]; exact U.smul_mem _ hmem
  push Not at ha0 ha5 ha3
  -- Helpers: `e10 0`, `e10 5`, `e10 3` → `seedS31 g`!
  have hs_of_e0 (he0 : e10 0 ∈ U) (h01 : g 0 + g 1 ≠ 0) : seedS31 g ∈ U := by
    have hs0 : seedS0 g ∈ U := by
      have heq : seedS0 g = (-(g 0 / (g 0 + g 1))) • (T10 g 1 0 (e10 0) - e10 0) := by
        funext r; fin_cases r <;> dsimp [seedS0, e10, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
      rw [heq]; exact U.smul_mem _ (U.sub_mem (hT 1 0 _ he0) he0)
    exact seedS31_mem_of_seedS0 hg U hT hs0
  have hs_of_e5 (he5 : e10 5 ∈ U) (h23 : g 2 + g 3 ≠ 0) : seedS31 g ∈ U := by
    have hs51 : seedS51 g ∈ U := by
      have heq : seedS51 g = (-(g 3 / (g 2 + g 3))) • (T10 g 3 4 (e10 5) - e10 5) := by
        funext r; fin_cases r <;> dsimp [seedS51, e10, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
      rw [heq]; exact U.smul_mem _ (U.sub_mem (hT 3 4 _ he5) he5)
    exact seedS31_mem_of_seedS51 hg U hT hs51
  have hs_of_e3 (he3 : e10 3 ∈ U) (h12 : g 1 + g 2 ≠ 0) : seedS31 g ∈ U := by
    have heq : seedS31 g = (-(g 1 / (g 1 + g 2))) • (T10 g 3 2 (e10 3) - e10 3) := by
      funext r; fin_cases r <;> dsimp [seedS31, e10, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
    rw [heq]; exact U.smul_mem _ (U.sub_mem (hT 3 2 _ he3) he3)
  -- Case 4: `a 2 ≠ 0`
  by_cases ha2 : a 2 ≠ 0
  · by_cases h01 : g 0 + g 1 ≠ 0
    · let u := ![false, false, true, true, false]
      have hmem := hvw2 u (by decide) 0 4 (by decide) (by decide)
      have hsp0 : w3Spill a u 0 = ![0, 0, 0, 0, 0, 0, a 2, 0, 0, 0] :=
        w3Spill_eq_of_q a u 0 (a 2) 0 0 0
          (w3SpillQ_eq_a 0 0 2 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 0 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 0 2 (by dsimp only [u]; decide))
          (by rw [w3SpillQ_eq_a 0 3 0 (by dsimp only [u]; decide), ha0])
      have hsp4 : w3Spill a u 4 = ![0, 0, 0, 0, 0, 0, a 2, a 2, 0, 0] :=
        w3Spill_eq_of_q a u 4 (a 2) (a 2) 0 0
          (w3SpillQ_eq_a 4 0 2 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 4 1 2 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 4 2 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 4 3 (by dsimp only [u]; decide))
      have he0 : e10 0 ∈ U := by
        have heq : e10 0 = (-(g 0 / a 2)) • vw2Vec g a u 0 4 := by
          unfold vw2Vec; rw [hsp0, hsp4]
          funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
        rw [heq]; exact U.smul_mem _ hmem
      exact hs_of_e0 he0 h01
    · have h23 : g 2 + g 3 ≠ 0 := by
        push Not at h01; intro h23; exact hsum (by linear_combination h01 + h23)
      let u := ![false, true, true, false, false]
      have hmem := hvw2 u (by decide) 4 0 (by decide) (by decide)
      have hsp4 : w3Spill a u 4 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, a 2] :=
        w3Spill_eq_of_q a u 4 0 0 0 (a 2)
          (by rw [w3SpillQ_eq_a 4 0 5 (by dsimp only [u]; decide), ha5])
          (w3SpillQ_eq_zero 4 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 4 2 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 4 3 2 (by dsimp only [u]; decide))
      have hsp0 : w3Spill a u 0 = ![0, 0, 0, 0, 0, 0, 0, 0, a 2, a 2] :=
        w3Spill_eq_of_q a u 0 0 0 (a 2) (a 2)
          (w3SpillQ_eq_zero 0 0 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 0 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 0 2 2 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 0 3 2 (by dsimp only [u]; decide))
      have he5 : e10 5 ∈ U := by
        have heq : e10 5 = (-(g 3 / a 2)) • vw2Vec g a u 4 0 := by
          unfold vw2Vec; rw [hsp4, hsp0]
          funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
        rw [heq]; exact U.smul_mem _ hmem
      exact hs_of_e5 he5 h23
  -- Case 5: `a 1 ≠ 0`
  by_cases ha1 : a 1 ≠ 0
  · by_cases h01 : g 0 + g 1 ≠ 0
    · let u := ![false, false, true, false, true]
      have hmem := hvw2 u (by decide) 0 3 (by decide) (by decide)
      have hsp0 : w3Spill a u 0 = ![0, 0, 0, 0, 0, 0, a 1, 0, 0, 0] :=
        w3Spill_eq_of_q a u 0 (a 1) 0 0 0
          (w3SpillQ_eq_a 0 0 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 0 1 (by dsimp only [u]; decide))
          (by rw [w3SpillQ_eq_a 0 2 0 (by dsimp only [u]; decide), ha0])
          (w3SpillQ_eq_zero 0 3 (by dsimp only [u]; decide))
      have hsp3 : w3Spill a u 3 = ![0, 0, 0, 0, 0, 0, a 1, a 1, 0, 0] :=
        w3Spill_eq_of_q a u 3 (a 1) (a 1) 0 0
          (w3SpillQ_eq_a 3 0 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 3 1 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 3 2 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 3 3 (by dsimp only [u]; decide))
      have he0 : e10 0 ∈ U := by
        have heq : e10 0 = (-(g 0 / a 1)) • vw2Vec g a u 0 3 := by
          unfold vw2Vec; rw [hsp0, hsp3]
          funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
        rw [heq]; exact U.smul_mem _ hmem
      exact hs_of_e0 he0 h01
    · let u := ![false, true, false, false, true]
      have hsp0 : w3Spill a u 0 = ![0, 0, 0, 0, 0, 0, 0, a 1, a 1, 0] :=
        w3Spill_eq_of_q a u 0 0 (a 1) (a 1) 0
          (w3SpillQ_eq_zero 0 0 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 0 1 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 0 2 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 0 3 (by dsimp only [u]; decide))
      have hsp2 : w3Spill a u 2 = ![0, 0, 0, 0, 0, 0, 0, 0, a 1, 0] :=
        w3Spill_eq_of_q a u 2 0 0 (a 1) 0
          (by rw [w3SpillQ_eq_a 2 0 3 (by dsimp only [u]; decide), ha3])
          (w3SpillQ_eq_zero 2 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 2 2 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 2 3 (by dsimp only [u]; decide))
      by_cases h12 : g 1 + g 2 ≠ 0
      · have hmem := hvw2 u (by decide) 2 0 (by decide) (by decide)
        have he3 : e10 3 ∈ U := by
          have heq : e10 3 = (-(g 2 / a 1)) • vw2Vec g a u 2 0 := by
            unfold vw2Vec; rw [hsp2, hsp0]
            funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
          rw [heq]; exact U.smul_mem _ hmem
        exact hs_of_e3 he3 h12
      · push Not at h01 h12
        have hg1 : g 1 = -g 0 := by linear_combination h01
        have hg2 : g 2 = g 0 := by linear_combination h12 - h01
        have h23 : g 2 + g 3 ≠ 0 := by intro h; exact hsum (by linear_combination h01 + h)
        have hmem := hvw2 u (by decide) 0 2 (by decide) (by decide)
        have he1 : e10 1 ∈ U := by
          have heq : e10 1 = (-(g 0 / a 1)) • vw2Vec g a u 0 2 := by
            unfold vw2Vec; rw [hsp0, hsp2]
            funext r; fin_cases r <;>
              dsimp [e10, T10, A10Mat, A10MatInv] <;> (try simp only [hg1, hg2]) <;> field_simp <;> ring
          rw [heq]; exact U.smul_mem _ hmem
        have he2 : e10 2 ∈ U := by
          have heq : e10 2 = (g 3 / g 0) • (T10 g 2 4 (e10 1)) := by
            funext r; fin_cases r <;>
              dsimp [e10, T10, A10Mat, A10MatInv] <;> (try simp only [hg1, hg2]) <;> field_simp <;> ring
          rw [heq]; exact U.smul_mem _ (hT 2 4 _ he1)
        have he5 : e10 5 ∈ U := by
          have heq : e10 5 = e10 2 - (T10 g 4 3 (e10 1) - e10 1) := by
            funext r; fin_cases r <;>
              dsimp [e10, T10, A10Mat, A10MatInv] <;> (try simp only [hg1, hg2]) <;> field_simp <;> ring
          rw [heq]; exact U.sub_mem he2 (U.sub_mem (hT 4 3 _ he1) he1)
        exact hs_of_e5 he5 h23
  -- Case 6: `a 4 ≠ 0` (exact mirror of `a 1 ≠ 0`!)
  · push Not at ha2 ha1
    have ha4 : a 4 ≠ 0 := by
      rcases ha_ne with ⟨r, hr⟩
      fin_cases r <;> simp [ha0, ha1, ha2, ha3, ha5] at hr
      exact hr
    by_cases h23 : g 2 + g 3 ≠ 0
    · let u := ![true, false, true, false, false]
      have hmem := hvw2 u (by decide) 4 1 (by decide) (by decide)
      have hsp4 : w3Spill a u 4 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, a 4] :=
        w3Spill_eq_of_q a u 4 0 0 0 (a 4)
          (w3SpillQ_eq_zero 4 0 (by dsimp only [u]; decide))
          (by rw [w3SpillQ_eq_a 4 1 5 (by dsimp only [u]; decide), ha5])
          (w3SpillQ_eq_zero 4 2 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 4 3 4 (by dsimp only [u]; decide))
      have hsp1 : w3Spill a u 1 = ![0, 0, 0, 0, 0, 0, 0, 0, a 4, a 4] :=
        w3Spill_eq_of_q a u 1 0 0 (a 4) (a 4)
          (w3SpillQ_eq_zero 1 0 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 1 1 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 1 2 4 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 1 3 4 (by dsimp only [u]; decide))
      have he5 : e10 5 ∈ U := by
        have heq : e10 5 = (-(g 3 / a 4)) • vw2Vec g a u 4 1 := by
          unfold vw2Vec; rw [hsp4, hsp1]
          funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
        rw [heq]; exact U.smul_mem _ hmem
      exact hs_of_e5 he5 h23
    · let u := ![true, false, false, true, false]
      have hsp4 : w3Spill a u 4 = ![0, 0, 0, 0, 0, 0, 0, a 4, a 4, 0] :=
        w3Spill_eq_of_q a u 4 0 (a 4) (a 4) 0
          (w3SpillQ_eq_zero 4 0 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 4 1 4 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 4 2 4 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 4 3 (by dsimp only [u]; decide))
      have hsp2 : w3Spill a u 2 = ![0, 0, 0, 0, 0, 0, 0, a 4, 0, 0] :=
        w3Spill_eq_of_q a u 2 0 (a 4) 0 0
          (w3SpillQ_eq_zero 2 0 (by dsimp only [u]; decide))
          (w3SpillQ_eq_a 2 1 4 (by dsimp only [u]; decide))
          (w3SpillQ_eq_zero 2 2 (by dsimp only [u]; decide))
          (by rw [w3SpillQ_eq_a 2 3 3 (by dsimp only [u]; decide), ha3])
      by_cases h12 : g 1 + g 2 ≠ 0
      · have hmem := hvw2 u (by decide) 2 4 (by decide) (by decide)
        have he3 : e10 3 ∈ U := by
          have heq : e10 3 = (-(g 1 / a 4)) • vw2Vec g a u 2 4 := by
            unfold vw2Vec; rw [hsp2, hsp4]
            funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
          rw [heq]; exact U.smul_mem _ hmem
        exact hs_of_e3 he3 h12
      · push Not at h23 h12
        have hg2 : g 2 = -g 3 := by linear_combination h23
        have hg1 : g 1 = g 3 := by linear_combination h12 - h23
        have h01 : g 0 + g 1 ≠ 0 := by intro h; exact hsum (by linear_combination h + h23)
        have hmem := hvw2 u (by decide) 4 2 (by decide) (by decide)
        have he4 : e10 4 ∈ U := by
          have heq : e10 4 = (-(g 3 / a 4)) • vw2Vec g a u 4 2 := by
            unfold vw2Vec; rw [hsp4, hsp2]
            funext r; fin_cases r <;>
              dsimp [e10, T10, A10Mat, A10MatInv] <;> (try simp only [hg1, hg2]) <;> field_simp <;> ring
          rw [heq]; exact U.smul_mem _ hmem
        have he2 : e10 2 ∈ U := by
          have heq : e10 2 = (g 0 / g 3) • (T10 g 2 0 (e10 4)) := by
            funext r; fin_cases r <;>
              dsimp [e10, T10, A10Mat, A10MatInv] <;> (try simp only [hg1, hg2]) <;> field_simp <;> ring
          rw [heq]; exact U.smul_mem _ (hT 2 0 _ he4)
        have he0 : e10 0 ∈ U := by
          have heq : e10 0 = e10 2 - (T10 g 0 1 (e10 4) - e10 4) := by
            funext r; fin_cases r <;>
              dsimp [e10, T10, A10Mat, A10MatInv] <;> (try simp only [hg1, hg2]) <;> field_simp <;> ring
          rw [heq]; exact U.sub_mem he2 (U.sub_mem (hT 0 1 _ he4) he4)
        exact hs_of_e0 he0 h01

/-- **Complete Subcase 1a Dichotomy:** whenever `∀ q, g q ≠ 0`, `∑ q, g q ≠ 0`, and `∃ r, a r ≠ 0`,
EITHER `kerImgClosure Finset.univ R b` is FULL 15D (`{e | e top4V = 0}`), OR there exists `c ≠ 0`
such that `kerImgClosure Finset.univ R b` contains the entire 14D hyperplane `ker(uCov15 g c)`! -/
theorem kerImgClosure_full_or_uCov15_of_w2_ne_zero (R : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) (a : Fin 6 → K) (g : Fin 4 → K)
    (hg : ∀ q : Fin 4, g q ≠ 0) (hsum : g 0 + g 1 + g 2 + g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha_ne : ∃ r : Fin 6, a r ≠ 0) :
    (∀ e : Vertex 4 → K, e top4V = 0 → e ∈ kerImgClosure Finset.univ R b) ∨
    (∃ c : K, c ≠ 0 ∧ ∀ e : Vertex 4 → K, e top4V = 0 →
      (∑ r : Vertex 4, uCov15 g c r * e r = 0) → e ∈ kerImgClosure Finset.univ R b) := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have hbot : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure Finset.univ R b :=
    bot4V_mem_kerImgClosure_of_allW3 R b a g hW23
  have hH9 : ∀ v : Fin 10 → K, (∑ k : Fin 10, uCov10 g k * v k = 0) →
      embed10 v ∈ kerImgClosure Finset.univ R b :=
    H9_sub_kerImgClosure_of_w2_ne_zero R b a g hg hsum hW23 ha_ne
  let uL0 : Vertex 5 := ![true, true, false, false, false]
  let uL1 : Vertex 5 := ![true, false, true, false, false]
  let uL2 : Vertex 5 := ![true, false, false, true, false]
  let uL3 : Vertex 5 := ![true, false, false, false, true]
  have hL0 : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a uL0 2 0) ∈ kerImgClosure Finset.univ R b := by
    have hr : Fin.removeNth (0 : Fin 5) uL0 = singV 0 := by decide
    rw [← hr]
    exact w1Lift_mem_kerImgClosure_of_allW3 R b a g hg hW23 (u₅ := uL0) (j := 2) (i := 0)
      (by decide) (by decide) (by decide)
  have hL1 : (Pi.single (singV 1) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a uL1 1 0) ∈ kerImgClosure Finset.univ R b := by
    have hr : Fin.removeNth (0 : Fin 5) uL1 = singV 1 := by decide
    rw [← hr]
    exact w1Lift_mem_kerImgClosure_of_allW3 R b a g hg hW23 (u₅ := uL1) (j := 1) (i := 0)
      (by decide) (by decide) (by decide)
  have hL2 : (Pi.single (singV 2) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a uL2 1 0) ∈ kerImgClosure Finset.univ R b := by
    have hr : Fin.removeNth (0 : Fin 5) uL2 = singV 2 := by decide
    rw [← hr]
    exact w1Lift_mem_kerImgClosure_of_allW3 R b a g hg hW23 (u₅ := uL2) (j := 1) (i := 0)
      (by decide) (by decide) (by decide)
  have hL3 : (Pi.single (singV 3) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a uL3 1 0) ∈ kerImgClosure Finset.univ R b := by
    have hr : Fin.removeNth (0 : Fin 5) uL3 = singV 3 := by decide
    rw [← hr]
    exact w1Lift_mem_kerImgClosure_of_allW3 R b a g hg hW23 (u₅ := uL3) (j := 1) (i := 0)
      (by decide) (by decide) (by decide)
  have hfull_of_extra (v_ex : Fin 10 → K) (hv_ex : embed10 v_ex ∈ kerImgClosure Finset.univ R b)
      (hdot : ∑ k : Fin 10, uCov10 g k * v_ex k ≠ 0) :
      ∀ e : Vertex 4 → K, e top4V = 0 → e ∈ kerImgClosure Finset.univ R b := by
    have hall10 (v : Fin 10 → K) : embed10 v ∈ kerImgClosure Finset.univ R b := by
      set s : K := (∑ k : Fin 10, uCov10 g k * v k) / (∑ k : Fin 10, uCov10 g k * v_ex k)
      have hsub : ∑ k : Fin 10, uCov10 g k * (v - s • v_ex) k = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          show ∀ k, uCov10 g k * (s * v_ex k) = s * (uCov10 g k * v_ex k) from fun _ ↦ by ring,
          ← Finset.mul_sum]
        dsimp only [s]; field_simp [hdot]; ring
      have hv_eq : v = (v - s • v_ex) + s • v_ex := by ext k; simp
      rw [hv_eq, embed10_add, embed10_smul]
      exact Submodule.add_mem _ (hH9 _ hsub) (Submodule.smul_mem _ s hv_ex)
    have hsing (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈
        kerImgClosure Finset.univ R b := by
      have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by revert p; decide
      rcases hp with rfl | rfl | rfl | rfl
      · have heq : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) =
            ((Pi.single (singV 0) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL0 2 0)) -
              embed10 (vw2Vec g a uL0 2 0) := by abel
        rw [heq]; exact Submodule.sub_mem _ hL0 (hall10 _)
      · have heq : (Pi.single (singV 1) (1 : K) : Vertex 4 → K) =
            ((Pi.single (singV 1) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL1 1 0)) -
              embed10 (vw2Vec g a uL1 1 0) := by abel
        rw [heq]; exact Submodule.sub_mem _ hL1 (hall10 _)
      · have heq : (Pi.single (singV 2) (1 : K) : Vertex 4 → K) =
            ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL2 1 0)) -
              embed10 (vw2Vec g a uL2 1 0) := by abel
        rw [heq]; exact Submodule.sub_mem _ hL2 (hall10 _)
      · have heq : (Pi.single (singV 3) (1 : K) : Vertex 4 → K) =
            ((Pi.single (singV 3) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL3 1 0)) -
              embed10 (vw2Vec g a uL3 1 0) := by abel
        rw [heq]; exact Submodule.sub_mem _ hL3 (hall10 _)
    intro e he_top
    have hdecomp : e = e bot4V • Pi.single bot4V 1 +
        (∑ p : Fin 4, e (singV p) • Pi.single (singV p) 1) +
        embed10 (fun k ↦ e (w23V k)) := by
      funext v
      rcases v4_cases_s1a v with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩ | rfl
      · rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
          embed10_apply_of_not_w23 _ (u := bot4V) (by decide), add_zero, Finset.sum_apply,
          Finset.sum_eq_zero fun p _ ↦ by
            rw [Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert p; decide : bot4V ≠ singV p),
              mul_zero],
          add_zero]
      · rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert p; decide : singV p ≠ bot4V),
          mul_zero, zero_add, embed10_apply_of_not_w23 _ (wt_singV_not_w23_s1a p), add_zero,
          Finset.sum_apply, Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          have hne : singV p ≠ singV q := fun h ↦ hqp (by revert p q h; decide)
          rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ p) h
      · rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert k; decide : w23V k ≠ bot4V),
          mul_zero, zero_add, Finset.sum_apply, Finset.sum_eq_zero fun p _ ↦ by
            have hne : w23V k ≠ singV p := by revert k p; decide
            rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero],
          zero_add, embed10_apply_w23V]
      · rw [he_top, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : top4V ≠ bot4V),
          mul_zero, zero_add, Finset.sum_apply, Finset.sum_eq_zero fun p _ ↦ by
            have hne : top4V ≠ singV p := by revert p; decide
            rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero],
          zero_add, embed10_apply_of_not_w23 _ (u := top4V) (by decide)]
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hbot)
      (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hsing p))) (hall10 _)
  have hdot_vw2 (u₅ : Vertex 5) (j i : Fin 5) :
      ∑ k : Fin 10, uCov10 g k * vw2Vec g a u₅ j i k =
        (g 0 * w3SpillQ a u₅ i 0 + g 1 * w3SpillQ a u₅ i 1 +
          g 2 * w3SpillQ a u₅ i 2 + g 3 * w3SpillQ a u₅ i 3) -
        (g 0 * w3SpillQ a u₅ j 0 + g 1 * w3SpillQ a u₅ j 1 +
          g 2 * w3SpillQ a u₅ j 2 + g 3 * w3SpillQ a u₅ j 3) := by
    unfold vw2Vec
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, uCov10_dot_T10 hg i j,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    dsimp [uCov10, w3Spill]
    ring
  -- Test the 5 ratios defining the special locus `a = c • (g₀g₁, g₀g₂, g₀g₃, g₁g₂, g₁g₃, g₂g₃)`:
  by_cases hr1 : a 0 * g 2 - a 1 * g 1 ≠ 0
  · left
    refine hfull_of_extra (vw2Vec g a ![false, false, true, false, true] 3 0)
      (vw2Vec_mem_kerImgClosure_of_allW3 R b a g hg hW23 (by decide) (by decide) (by decide)) ?_
    rw [hdot_vw2,
      w3SpillQ_eq_a 0 0 1 (by decide), w3SpillQ_eq_zero 0 1 (by decide),
      w3SpillQ_eq_a 0 2 0 (by decide), w3SpillQ_eq_zero 0 3 (by decide),
      w3SpillQ_eq_a 3 0 1 (by decide), w3SpillQ_eq_a 3 1 1 (by decide),
      w3SpillQ_eq_zero 3 2 (by decide), w3SpillQ_eq_zero 3 3 (by decide)]
    convert hr1 using 1; ring
  by_cases hr2 : a 0 * g 3 - a 2 * g 1 ≠ 0
  · left
    refine hfull_of_extra (vw2Vec g a ![false, false, true, true, false] 4 0)
      (vw2Vec_mem_kerImgClosure_of_allW3 R b a g hg hW23 (by decide) (by decide) (by decide)) ?_
    rw [hdot_vw2,
      w3SpillQ_eq_a 0 0 2 (by decide), w3SpillQ_eq_zero 0 1 (by decide),
      w3SpillQ_eq_zero 0 2 (by decide), w3SpillQ_eq_a 0 3 0 (by decide),
      w3SpillQ_eq_a 4 0 2 (by decide), w3SpillQ_eq_a 4 1 2 (by decide),
      w3SpillQ_eq_zero 4 2 (by decide), w3SpillQ_eq_zero 4 3 (by decide)]
    convert hr2 using 1; ring
  by_cases hr3 : a 1 * g 1 - a 3 * g 0 ≠ 0
  · left
    refine hfull_of_extra (vw2Vec g a ![false, true, false, false, true] 2 0)
      (vw2Vec_mem_kerImgClosure_of_allW3 R b a g hg hW23 (by decide) (by decide) (by decide)) ?_
    rw [hdot_vw2,
      w3SpillQ_eq_zero 0 0 (by decide), w3SpillQ_eq_a 0 1 1 (by decide),
      w3SpillQ_eq_a 0 2 1 (by decide), w3SpillQ_eq_zero 0 3 (by decide),
      w3SpillQ_eq_a 2 0 3 (by decide), w3SpillQ_eq_zero 2 1 (by decide),
      w3SpillQ_eq_a 2 2 1 (by decide), w3SpillQ_eq_zero 2 3 (by decide)]
    convert hr3 using 1; ring
  by_cases hr4 : a 2 * g 1 - a 4 * g 0 ≠ 0
  · left
    refine hfull_of_extra (vw2Vec g a ![false, true, false, true, false] 2 0)
      (vw2Vec_mem_kerImgClosure_of_allW3 R b a g hg hW23 (by decide) (by decide) (by decide)) ?_
    rw [hdot_vw2,
      w3SpillQ_eq_zero 0 0 (by decide), w3SpillQ_eq_a 0 1 2 (by decide),
      w3SpillQ_eq_zero 0 2 (by decide), w3SpillQ_eq_a 0 3 1 (by decide),
      w3SpillQ_eq_a 2 0 4 (by decide), w3SpillQ_eq_zero 2 1 (by decide),
      w3SpillQ_eq_zero 2 2 (by decide), w3SpillQ_eq_a 2 3 1 (by decide)]
    convert hr4 using 1; ring
  by_cases hr5 : a 2 * g 2 - a 5 * g 0 ≠ 0
  · left
    refine hfull_of_extra (vw2Vec g a ![false, true, true, false, false] 3 0)
      (vw2Vec_mem_kerImgClosure_of_allW3 R b a g hg hW23 (by decide) (by decide) (by decide)) ?_
    rw [hdot_vw2,
      w3SpillQ_eq_zero 0 0 (by decide), w3SpillQ_eq_zero 0 1 (by decide),
      w3SpillQ_eq_a 0 2 2 (by decide), w3SpillQ_eq_a 0 3 2 (by decide),
      w3SpillQ_eq_a 3 0 5 (by decide), w3SpillQ_eq_zero 3 1 (by decide),
      w3SpillQ_eq_zero 3 2 (by decide), w3SpillQ_eq_a 3 3 2 (by decide)]
    convert hr5 using 1; ring
  -- Special locus `a = c • (g₀g₁, g₀g₂, g₀g₃, g₁g₂, g₁g₃, g₂g₃)`:
  push Not at hr1 hr2 hr3 hr4 hr5
  right
  set c : K := a 0 / (g 0 * g 1)
  have ha0_eq : a 0 = c * g 0 * g 1 := by dsimp only [c]; field_simp [h0, h1]
  have ha1_eq : a 1 = c * g 0 * g 2 := by
    apply mul_right_cancel₀ h1; linear_combination -hr1 + g 2 * ha0_eq
  have ha2_eq : a 2 = c * g 0 * g 3 := by
    apply mul_right_cancel₀ h1; linear_combination -hr2 + g 3 * ha0_eq
  have ha3_eq : a 3 = c * g 1 * g 2 := by
    apply mul_right_cancel₀ h0; linear_combination -hr3 + g 1 * ha1_eq
  have ha4_eq : a 4 = c * g 1 * g 3 := by
    apply mul_right_cancel₀ h0; linear_combination -hr4 + g 1 * ha2_eq
  have ha5_eq : a 5 = c * g 2 * g 3 := by
    apply mul_right_cancel₀ h0; linear_combination -hr5 + g 2 * ha2_eq
  have hc_ne : c ≠ 0 := by
    intro hc0
    rcases ha_ne with ⟨r, hr⟩
    fin_cases r <;> simp [ha0_eq, ha1_eq, ha2_eq, ha3_eq, ha4_eq, ha5_eq, hc0] at hr
  refine ⟨c, hc_ne, fun e he_top he_hyp ↦ ?_⟩
  let v_rem : Fin 10 → K := fun k ↦
    e (w23V k) - e (singV 0) * vw2Vec g a uL0 2 0 k - e (singV 1) * vw2Vec g a uL1 1 0 k -
      e (singV 2) * vw2Vec g a uL2 1 0 k - e (singV 3) * vw2Vec g a uL3 1 0 k
  have hrem_H9 : ∑ k : Fin 10, uCov10 g k * v_rem k = 0 := by
    have hd0 : ∑ k : Fin 10, uCov10 g k * vw2Vec g a uL0 2 0 k = c * g 1 * g 2 * g 3 := by
      rw [hdot_vw2,
        w3SpillQ_eq_zero 0 0 (by dsimp only [uL0]; decide),
        w3SpillQ_eq_a 0 1 5 (by dsimp only [uL0]; decide),
        w3SpillQ_eq_a 0 2 5 (by dsimp only [uL0]; decide),
        w3SpillQ_eq_a 0 3 5 (by dsimp only [uL0]; decide),
        w3SpillQ_eq_zero 2 0 (by dsimp only [uL0]; decide),
        w3SpillQ_eq_zero 2 1 (by dsimp only [uL0]; decide),
        w3SpillQ_eq_a 2 2 5 (by dsimp only [uL0]; decide),
        w3SpillQ_eq_a 2 3 5 (by dsimp only [uL0]; decide),
        ha5_eq]
      ring
    have hd1 : ∑ k : Fin 10, uCov10 g k * vw2Vec g a uL1 1 0 k = c * g 0 * g 2 * g 3 := by
      rw [hdot_vw2,
        w3SpillQ_eq_a 0 0 5 (by dsimp only [uL1]; decide),
        w3SpillQ_eq_zero 0 1 (by dsimp only [uL1]; decide),
        w3SpillQ_eq_a 0 2 4 (by dsimp only [uL1]; decide),
        w3SpillQ_eq_a 0 3 4 (by dsimp only [uL1]; decide),
        w3SpillQ_eq_zero 1 0 (by dsimp only [uL1]; decide),
        w3SpillQ_eq_zero 1 1 (by dsimp only [uL1]; decide),
        w3SpillQ_eq_a 1 2 4 (by dsimp only [uL1]; decide),
        w3SpillQ_eq_a 1 3 4 (by dsimp only [uL1]; decide),
        ha5_eq]
      ring
    have hd2 : ∑ k : Fin 10, uCov10 g k * vw2Vec g a uL2 1 0 k = c * g 0 * g 1 * g 3 := by
      rw [hdot_vw2,
        w3SpillQ_eq_a 0 0 4 (by dsimp only [uL2]; decide),
        w3SpillQ_eq_a 0 1 4 (by dsimp only [uL2]; decide),
        w3SpillQ_eq_zero 0 2 (by dsimp only [uL2]; decide),
        w3SpillQ_eq_a 0 3 3 (by dsimp only [uL2]; decide),
        w3SpillQ_eq_zero 1 0 (by dsimp only [uL2]; decide),
        w3SpillQ_eq_a 1 1 4 (by dsimp only [uL2]; decide),
        w3SpillQ_eq_zero 1 2 (by dsimp only [uL2]; decide),
        w3SpillQ_eq_a 1 3 3 (by dsimp only [uL2]; decide),
        ha4_eq]
      ring
    have hd3 : ∑ k : Fin 10, uCov10 g k * vw2Vec g a uL3 1 0 k = c * g 0 * g 1 * g 2 := by
      rw [hdot_vw2,
        w3SpillQ_eq_a 0 0 3 (by dsimp only [uL3]; decide),
        w3SpillQ_eq_a 0 1 3 (by dsimp only [uL3]; decide),
        w3SpillQ_eq_a 0 2 3 (by dsimp only [uL3]; decide),
        w3SpillQ_eq_zero 0 3 (by dsimp only [uL3]; decide),
        w3SpillQ_eq_zero 1 0 (by dsimp only [uL3]; decide),
        w3SpillQ_eq_a 1 1 3 (by dsimp only [uL3]; decide),
        w3SpillQ_eq_a 1 2 3 (by dsimp only [uL3]; decide),
        w3SpillQ_eq_zero 1 3 (by dsimp only [uL3]; decide),
        ha3_eq]
      ring
    have hsplit_e : (∑ r : Vertex 4, uCov15 g c r * e r) =
        -(c * g 1 * g 2 * g 3) * e (singV 0) + -(c * g 0 * g 2 * g 3) * e (singV 1) +
        -(c * g 0 * g 1 * g 3) * e (singV 2) + -(c * g 0 * g 1 * g 2) * e (singV 3) +
        ∑ k : Fin 10, uCov10 g k * e (w23V k) := by
      have hsub : (Finset.univ : Finset (Vertex 4)) =
          {bot4V, top4V} ∪ (Finset.univ.image singV ∪ Finset.univ.image w23V) := by decide
      have hdisj1 : Disjoint ({bot4V, top4V} : Finset (Vertex 4))
          (Finset.univ.image singV ∪ Finset.univ.image w23V) := by decide
      have hdisj2 : Disjoint (Finset.univ.image singV) (Finset.univ.image w23V) := by decide
      rw [hsub, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      have hbt : ∑ r ∈ ({bot4V, top4V} : Finset (Vertex 4)), uCov15 g c r * e r = 0 := by
        rw [Finset.sum_pair (by decide), uCov15_bot, uCov15_top]; ring
      rw [hbt, zero_add, Finset.sum_image (fun x _ y _ h ↦ by revert x y h; decide),
        Finset.sum_image (fun x _ y _ h ↦ w23V_injective h), Fin.sum_univ_four]
      simp only [uCov15_apply_singV, uCov15_apply_w23V]
    have hexpand : ∑ k : Fin 10, uCov10 g k * v_rem k =
        (∑ k : Fin 10, uCov10 g k * e (w23V k)) -
        e (singV 0) * (∑ k : Fin 10, uCov10 g k * vw2Vec g a uL0 2 0 k) -
        e (singV 1) * (∑ k : Fin 10, uCov10 g k * vw2Vec g a uL1 1 0 k) -
        e (singV 2) * (∑ k : Fin 10, uCov10 g k * vw2Vec g a uL2 1 0 k) -
        e (singV 3) * (∑ k : Fin 10, uCov10 g k * vw2Vec g a uL3 1 0 k) := by
      simp only [v_rem, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexpand, hd0, hd1, hd2, hd3]
    linear_combination he_hyp - hsplit_e
  have hdecomp : e = e bot4V • Pi.single bot4V 1 +
      e (singV 0) • ((Pi.single (singV 0) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL0 2 0)) +
      e (singV 1) • ((Pi.single (singV 1) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL1 1 0)) +
      e (singV 2) • ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL2 1 0)) +
      e (singV 3) • ((Pi.single (singV 3) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uL3 1 0)) +
      embed10 v_rem := by
    funext v
    rcases v4_cases_s1a v with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩ | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : bot4V ≠ singV 0),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : bot4V ≠ singV 1),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : bot4V ≠ singV 2),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : bot4V ≠ singV 3),
        embed10_apply_of_not_w23 _ (u := bot4V) (by decide)]
      ring
    · have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by revert p; decide
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          embed10_apply_of_not_w23 _ (wt_singV_not_w23_s1a _)]
      · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 0 ≠ bot4V),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 0 ≠ singV 1),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 0 ≠ singV 2),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 0 ≠ singV 3)]
        ring
      · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 1 ≠ bot4V),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 1 ≠ singV 0),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 1 ≠ singV 2),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 1 ≠ singV 3)]
        ring
      · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 2 ≠ bot4V),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 2 ≠ singV 0),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 2 ≠ singV 1),
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 2 ≠ singV 3)]
        ring
      · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 3 ≠ bot4V),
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

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
