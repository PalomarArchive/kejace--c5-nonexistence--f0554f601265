module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1a
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1b

/-!
# World II, Subcase S2, `DoublePoleVanish`: Algebraic Engine for `n₀ = 0` (`World2S2FlatBotRevS2PartialW3N0Alg`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`) algebraic engine for the
`n₀ = 0` stratum (`g 0 = 0`, `g 1 ≠ 0`, `g 2 ≠ 0`, `g 3 ≠ 0`, with NO `g 1 + g 2 + g 3 ≠ 0`
assumption!) inside `HypWorldIIS2DoublePoleVanish K`:

1. **Surjectivity & Closure Primitives (`Section 1`):**
   - `S1N0 := {2, 3, 4}` (unconditionally surjective for ALL `a : Fin 6 → K`, `g 1, g 2, g 3 ≠ 0`).
   - `S1N0_1 := {1, 2, 3, 4}` (surjective whenever `a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0`).
   - `A10Mat_A10MatInv_n0`, `A10MatInv_A10Mat_n0`, `T10_mem_kerImgClosure_n0`,
     `vw2Vec_mem_kerImgClosure_n0`, `w1Lift_mem_kerImgClosure_n0`.
2. **Complete `kerImgClosure` Dichotomy for `a ≠ 0` (`Section 2`):**
   - **Off-special `(a 0, a 1, a 2) ≠ 0`**: `{w | w top4V = 0 ∧ w (lagW3 0) = 0} ⊆ kerImgClosure S1N0_1 R b`.
   - **2-parameter special `(λ, μ)` with `λ ≠ 0, μ ≠ 0`**: `perp = {lagW3 0, uCov15N0_2param g λ μ}`
     (both invariant across `S1N0_1 = {1, 2, 3, 4}`).
   - **Proportional `(λ, 0)` with `λ ≠ 0`**: `perp = {lagW3 0, λ•s3 + w3, λ•s2 + w4, λ•s1 + w5, lagW3 1, 2, 3}`
     (7D quotient isomorphic to `{3,4,5,6,7,8,9}` of `a = 0`).
   - **Off-special `a 0 = a 1 = a 2 = 0`**: `{w | w top4V = 0 ∧ ∀ u ∈ {w2V 0, lagW3 0, lagW3 1}, w u = 0} ⊆ kerImgClosure S1N0 R b`.
   - **Special `a 0 = a 1 = a 2 = 0, a 3 * g 3 = a 4 * g 2, a 5 ≠ 0`**:
     `perp = {w2V 0, lagW3 0, lagW3 1, uCov15N0 g (a 4)}` (all 4 invariant across `S1N0`).
   - **Special `a 0 = a 1 = a 2 = 0, a 3 * g 3 = a 4 * g 2, a 5 = 0, a 4 ≠ 0`**:
     `perp = {w2V 0, lagW3 0, lagW3 1, (a 4 / g 3)•s0 + w5, g2 - g1•w3, g3 - g1•w4}`, where
     `{tau_2, tau_3, tau_4}` forces every multiaffine semi-invariant to depend only on `{w2V 0, lagW3 0, lagW3 1, uCov15N0}`.
   - **Alternating `g 2 = -g 1, g 3 = g 1, a 3 = a 5 = 0, a 4 ≠ 0`**:
     `perp ⊆ {w2V 0, lagW3 0, lagW3 1, lagW3 2, lagW3 3}`, where the `tau_3` shear + `tau_2` swap kill `lagW3 2, 3`.
(Sections 3 & 4 — `{T32, T43}`-semi-invariant classification and `alt` `E2` `Dr`-exclusion — live in
`World2S2FlatBotRevS2PartialW3N0SemiInv.lean`.)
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

/-! ### 1. Face Sets `S1N0`, `S1N0_1`, Surjectivity & Closure Primitives -/

/-- The three unconditionally surjective faces for `n₀ = 0` (`g 0 = 0`, `g 1, g 2, g 3 ≠ 0`). -/
def S1N0 : Finset (Fin 5) := {2, 3, 4}

/-- The four surjective faces for `n₀ = 0` when `a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0`. -/
def S1N0_1 : Finset (Fin 5) := {1, 2, 3, 4}

theorem mem_S1N0_iff {i : Fin 5} : i ∈ S1N0 ↔ i = 2 ∨ i = 3 ∨ i = 4 := by
  simp [S1N0]

theorem mem_S1N0_1_iff {i : Fin 5} : i ∈ S1N0_1 ↔ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  simp [S1N0_1]

def e10n0 (k : Fin 10) : Fin 10 → K := Pi.single k (1 : K)

private theorem embed10_neg (v : Fin 10 → K) : embed10 (-v) = -embed10 v := by
  rw [← neg_one_smul K, embed10_smul, neg_one_smul]

private def lagW3Inv (v : Vertex 4) (_h : Cube.weight v = 3) : Fin 4 :=
  if v = lagW3 0 then 0 else if v = lagW3 1 then 1 else if v = lagW3 2 then 2 else 3

private theorem lagW3_lagW3Inv (v : Vertex 4) (h : Cube.weight v = 3) :
    lagW3 (lagW3Inv v h) = v := by
  revert v h; decide

private theorem lagW3_eq_w23V_n0 (q : Fin 4) : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := by
  fin_cases q <;> rfl

private theorem w3Spill_add6_n0 (a : Fin 6 → K) (u₅ : Vertex 5) (m : Fin 5) (q : Fin 4) :
    w3Spill a u₅ m ⟨q.1 + 6, by omega⟩ = w3SpillQ a u₅ m q := by
  fin_cases q <;> rfl

private def ins5_n0 (m : Fin 5) (val : Bool) (v : Vertex 4) : Vertex 5 :=
  match m with
  | 0 => ![val, v 0, v 1, v 2, v 3]
  | 1 => ![v 0, val, v 1, v 2, v 3]
  | 2 => ![v 0, v 1, val, v 2, v 3]
  | 3 => ![v 0, v 1, v 2, val, v 3]
  | 4 => ![v 0, v 1, v 2, v 3, val]

private theorem insertNth_eq_ins5_n0 (m : Fin 5) (val : Bool) (v : Vertex 4) :
    Fin.insertNth (α := fun _ ↦ Bool) m val v = ins5_n0 m val v := by
  revert m val v; decide

theorem A10Mat_A10MatInv_n0 {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {i : Fin 5} (hi : i ∈ S1N0) (w : Fin 10 → K) :
    A10Mat g i (A10MatInv g i w) = w := by
  rw [mem_S1N0_iff] at hi
  rcases hi with rfl | rfl | rfl
  all_goals
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv, hg0] <;> (try field_simp [h1, h2, h3]) <;> ring

theorem A10MatInv_A10Mat_n0 {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {i : Fin 5} (hi : i ∈ S1N0) (x : Fin 10 → K) :
    A10MatInv g i (A10Mat g i x) = x := by
  rw [mem_S1N0_iff] at hi
  rcases hi with rfl | rfl | rfl
  all_goals
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv, hg0] <;> (try field_simp [h1, h2, h3]) <;> ring

private theorem tauUp_apply_n0 {R : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
    tauUp R b η i v =
      if h3 : Cube.weight v = 3 then
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove (lagW3Inv v h3)) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove (lagW3Inv v h3)) false (lagW3 p))
      else η (Fin.insertNth i true v) := by
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((by decide : ∀ u : Vertex 4, Cube.weight u = 4 → u = top4V) v h4)
  by_cases h3 : Cube.weight v = 3
  · rw [dite_eq_left h3]
    have hv_eq : v = lagW3 (lagW3Inv v h3) := (lagW3_lagW3Inv v h3).symm
    conv_lhs => rw [hv_eq]
    exact hW23 η i (lagW3Inv v h3)
  · rw [dite_eq_right h3]
    have hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
      have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 :=
        (by decide : ∀ (i : Fin 5) (v : Vertex 4),
          Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1) i v
      omega
    unfold tauUp; rw [ite_eq_left hlt4]

private theorem tauUp_add_n0 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (η₁ η₂ : Vertex 5 → K) (i : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    tauUp R b (η₁ + η₂) i v = tauUp R b η₁ i v + tauUp R b η₂ i v := by
  rw [tauUp_apply_n0 hW23 _ i v hv, tauUp_apply_n0 hW23 _ i v hv, tauUp_apply_n0 hW23 _ i v hv]
  split_ifs
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  · rfl

private theorem tauUp_sub_n0 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (η₁ η₂ : Vertex 5 → K) (i : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    tauUp R b (η₁ - η₂) i v = tauUp R b η₁ i v - tauUp R b η₂ i v := by
  rw [tauUp_apply_n0 hW23 _ i v hv, tauUp_apply_n0 hW23 _ i v hv, tauUp_apply_n0 hW23 _ i v hv]
  split_ifs
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  · rfl

private theorem tauUp_smul_n0 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (c : K) (η : Vertex 5 → K) (i : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    tauUp R b (c • η) i v = c * tauUp R b η i v := by
  rw [tauUp_apply_n0 hW23 _ i v hv, tauUp_apply_n0 hW23 _ i v hv]
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · rfl

/-- **Unconditional Surjectivity on `S1N0 = {2, 3, 4}`** for ALL `a : Fin 6 → K` and `g 0 = 0`,
`g 1, g 2, g 3 ≠ 0` (ZERO `g 1 + g 2 + g 3 ≠ 0` hypothesis needed!). -/
theorem surj_S1N0_of_n0 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    ∀ i ∈ S1N0, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → tauUp R b η i v = w v := by
  intro i hi w
  let η₀₁ : Vertex 5 → K :=
    w bot4V • (Pi.single (Fin.insertNth i true bot4V : Vertex 5) (1 : K)) +
    ∑ p : Fin 4, w (singV p) • (Pi.single (Fin.insertNth i true (singV p) : Vertex 5) (1 : K))
  have hη₀₁_wt3 : ∀ u : Vertex 5, Cube.weight u = 3 → η₀₁ u = 0 := by
    intro u hu
    dsimp only [η₀₁]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hb : u ≠ (Fin.insertNth i true bot4V : Vertex 5) := fun h ↦ by
      rw [h] at hu; exact (by decide : ∀ i : Fin 5, Cube.weight (Fin.insertNth i true bot4V : Vertex 5) ≠ 3) i hu
    rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hb, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hs : u ≠ (Fin.insertNth i true (singV p) : Vertex 5) := fun h ↦ by
      rw [h] at hu
      exact (by decide : ∀ (i : Fin 5) (p : Fin 4), Cube.weight (Fin.insertNth i true (singV p) : Vertex 5) ≠ 3) i p hu
    rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hs, mul_zero]
  let w_rem : Fin 10 → K := fun k ↦
    if h6 : k.1 < 6 then w (w23V k)
    else w (w23V k) - tauUp R b η₀₁ i (w23V k)
  let η : Vertex 5 → K := η₀₁ + embedEdge (A10MatInv g i w_rem)
  refine ⟨η, fun v hv ↦ ?_⟩
  rw [tauUp_add_n0 R b hW23 _ _ i hv]
  have hemb := congrFun (tauUp_embedEdge_eq R b a g hW23 (A10MatInv g i w_rem) i) v
  rw [A10Mat_A10MatInv_n0 hg0 h1 h2 h3 hi w_rem] at hemb
  rw [hemb]
  have hv_cases : v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) := by
    have := (by decide : ∀ u : Vertex 4, u ≠ top4V →
      u = bot4V ∨ (∃ p : Fin 4, u = singV p) ∨ (∃ k : Fin 10, u = w23V k)) v hv
    exact this
  rcases hv_cases with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
  · have hwt : Cube.weight bot4V ≠ 2 ∧ Cube.weight bot4V ≠ 3 := by decide
    rw [embed10_apply_of_not_w23 _ hwt, add_zero, tauUp_apply_n0 hW23 _ i bot4V hv,
      dite_eq_right (by decide : Cube.weight bot4V ≠ 3)]
    dsimp only [η₀₁]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    have hsum0 : ∑ p : Fin 4, w (singV p) *
        ((Pi.single (Fin.insertNth i true (singV p) : Vertex 5) (1 : K) : Vertex 5 → K)
          (Fin.insertNth i true bot4V)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K)
          ((by decide : ∀ (i : Fin 5) (p : Fin 4),
            (Fin.insertNth i true bot4V : Vertex 5) ≠ Fin.insertNth i true (singV p)) i p), mul_zero]
    rw [hsum0, add_zero]
  · have hwt : Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3 :=
      (by decide : ∀ p : Fin 4, Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3) p
    rw [embed10_apply_of_not_w23 _ hwt, add_zero, tauUp_apply_n0 hW23 _ i (singV p) hv, dite_eq_right hwt.2]
    dsimp only [η₀₁]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K)
      ((by decide : ∀ (i : Fin 5) (p : Fin 4),
        (Fin.insertNth i true (singV p) : Vertex 5) ≠ Fin.insertNth i true bot4V) i p), mul_zero, zero_add]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      have hne : (Fin.insertNth i true (singV p) : Vertex 5) ≠ Fin.insertNth i true (singV q) :=
        fun h ↦ hqp ((by decide : ∀ (i : Fin 5) (p q : Fin 4),
          (Fin.insertNth i true (singV p) : Vertex 5) = Fin.insertNth i true (singV q) → p = q) i p q h).symm
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  · rw [embed10_apply_w23V]
    dsimp only [w_rem]
    split_ifs with hk6
    · have hwt3 : Cube.weight (w23V k) ≠ 3 :=
        (by decide : ∀ k' : Fin 10, k'.1 < 6 → Cube.weight (w23V k') ≠ 3) k hk6
      have hwt_ins : Cube.weight (Fin.insertNth i true (w23V k) : Vertex 5) = 3 :=
        (by decide : ∀ (i' : Fin 5) (k' : Fin 10), k'.1 < 6 →
          Cube.weight (Fin.insertNth i' true (w23V k') : Vertex 5) = 3) i k hk6
      rw [tauUp_apply_n0 hW23 _ i (w23V k) hv, dite_eq_right hwt3, hη₀₁_wt3 _ hwt_ins, zero_add]
    · ring

/-- Partial right inverse `R1 g w : Fin 10 → K` of `A10Mat g 1`: for every `w : Fin 10 → K`,
`A10Mat g 1 (R1 g w)` equals `w` on all coords EXCEPT `6` (`g 1 * w 0 + g 2 * w 1 + g 3 * w 2`). -/
def A10RightInv1 (g : Fin 4 → K) (w : Fin 10 → K) : Fin 10 → K :=
  ![0, w 0, w 1, w 2,
    (w 7 - g 2 * w 3 - g 3 * w 4) / g 1,
    (w 8 - g 2 * w 3 - g 3 * w 5) / g 1,
    (w 9 - g 2 * w 4 - g 3 * w 5) / g 1,
    w 3, w 4, w 5]

theorem A10Mat_1_A10RightInv1 {g : Fin 4 → K} (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (w : Fin 10 → K) :
    A10Mat g 1 (A10RightInv1 g w) =
      update w 6 (g 1 * w 0 + g 2 * w 1 + g 3 * w 2) := by
  funext k; fin_cases k <;> simp [A10Mat, A10RightInv1, hg0, update] <;>
    (try field_simp [h1]) <;> ring

/-- **Face-1 Surjectivity whenever `a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0`** (`g 0 = 0, g 1, g 2, g 3 ≠ 0`). -/
theorem surj_face1_of_n0_a012 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha012 : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → tauUp R b η 1 v = w v := by
  -- Helper: hit `Pi.single (lagW3 0) (1 : K)` (mod `top4V`) on Face 1!
  have hhit_g0 : ∃ ηg : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → tauUp R b ηg 1 v = if v = lagW3 0 then 1 else 0 := by
    have hsp (u₅ : Vertex 5) (hu1 : u₅ 1 = false) (huwt : Cube.weight u₅ = 2) :
        ∀ v : Vertex 4, v ≠ top4V →
          tauUp R b (Pi.single u₅ (1 : K)) 1 v =
            if h3 : Cube.weight v = 3 then
              ∑ r : Fin 6, a r * ((Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth ((1 : Fin 5).succAbove (lagW3Inv v h3)) false (w2V r)))
            else 0 := by
      intro v hv
      rw [tauUp_apply_n0 hW23 _ 1 v hv]
      split_ifs with h3
      · have h0 : ∑ p : Fin 4, g p * ((Pi.single u₅ (1 : K) : Vertex 5 → K)
            (Fin.insertNth ((1 : Fin 5).succAbove (lagW3Inv v h3)) false (lagW3 p))) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            have hne : (Fin.insertNth ((1 : Fin 5).succAbove (lagW3Inv v h3)) false (lagW3 p) : Vertex 5) ≠ u₅ :=
              fun heq ↦ by
                have hwt3 : Cube.weight (Fin.insertNth ((1 : Fin 5).succAbove (lagW3Inv v h3)) false (lagW3 p) : Vertex 5) = 3 :=
                  (by decide : ∀ (m : Fin 5) (p : Fin 4),
                    Cube.weight (Fin.insertNth m false (lagW3 p) : Vertex 5) = 3) _ p
                rw [heq, huwt] at hwt3; omega
            rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne, mul_zero]
        rw [h0, add_zero]
      · have hne : (Fin.insertNth (1 : Fin 5) true v : Vertex 5) ≠ u₅ := fun heq ↦ by
          have := congrFun heq 1; simp [hu1] at this
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
    have heval_w2 (u₅ : Vertex 5) (hu1 : u₅ 1 = false) (huwt : Cube.weight u₅ = 2)
        (c0 c1 c2 c3 : K)
        (hc : ∀ q : Fin 4,
          (∑ r : Fin 6, a r * ((Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth ((1 : Fin 5).succAbove q) false (w2V r)))) =
            ![c0, c1, c2, c3] q)
        (hc0 : c0 ≠ 0) :
        ∃ ηg : Vertex 5 → K, ∀ v : Vertex 4, v ≠ top4V →
          tauUp R b ηg 1 v = if v = lagW3 0 then 1 else 0 := by
      let rem : Fin 10 → K := ![0, 0, 0, 0, 0, 0, 0, c1, c2, c3]
      refine ⟨c0⁻¹ • (Pi.single u₅ (1 : K) - embedEdge (A10RightInv1 g rem)), fun v hv ↦ ?_⟩
      rw [tauUp_smul_n0 R b hW23 _ _ 1 hv, tauUp_sub_n0 R b hW23 _ _ 1 hv]
      have hemb := congrFun (tauUp_embedEdge_eq R b a g hW23 (A10RightInv1 g rem) 1) v
      rw [A10Mat_1_A10RightInv1 hg0 h1 rem] at hemb
      rw [hemb, hsp u₅ hu1 huwt v hv]
      by_cases h3 : Cube.weight v = 3
      · rw [dite_eq_left h3]
        have hemb_q : ∀ q : Fin 4,
            embed10 (update rem 6 (g 1 * rem 0 + g 2 * rem 1 + g 3 * rem 2)) (lagW3 q) =
              ![0, c1, c2, c3] q := by
          intro q
          rw [lagW3_eq_w23V_n0 q, embed10_apply_w23V]
          fin_cases q <;> simp [rem, update]
        have hfin : ∀ q : Fin 4,
            c0⁻¹ * (![c0, c1, c2, c3] q - ![0, c1, c2, c3] q) =
              if lagW3 q = lagW3 0 then 1 else 0 := by
          intro q
          fin_cases q
          · simp [inv_mul_cancel₀ hc0]
          · simp [(by decide : lagW3 1 ≠ lagW3 0)]
          · simp [(by decide : lagW3 2 ≠ lagW3 0)]
          · simp [(by decide : lagW3 3 ≠ lagW3 0)]
        have hvq : v = lagW3 (lagW3Inv v h3) := (lagW3_lagW3Inv v h3).symm
        have heq_emb : embed10 (update rem 6 (g 1 * rem 0 + g 2 * rem 1 + g 3 * rem 2)) v =
            ![0, c1, c2, c3] (lagW3Inv v h3) := by
          conv_lhs => rw [hvq]
          exact hemb_q (lagW3Inv v h3)
        have heq_ite : (if v = lagW3 0 then (1 : K) else 0) =
            if lagW3 (lagW3Inv v h3) = lagW3 0 then 1 else 0 := by conv_lhs => rw [hvq]
        rw [hc (lagW3Inv v h3), heq_emb, heq_ite]
        exact hfin (lagW3Inv v h3)
      · rw [dite_eq_right h3, ite_eq_right (fun h ↦ h3 (by rw [h]; decide))]
        have hrem_v : embed10 (update rem 6 (g 1 * rem 0 + g 2 * rem 1 + g 3 * rem 2)) v = 0 := by
          by_cases h2 : Cube.weight v = 2
          · obtain ⟨r, hr⟩ := (by decide : ∀ u : Vertex 4, Cube.weight u = 2 → ∃ r : Fin 6, u = w2V r) v h2
            rw [hr, show w2V r = w23V ⟨r.1, by omega⟩ from by fin_cases r <;> rfl, embed10_apply_w23V]
            fin_cases r <;> simp [rem, update]
          · exact embed10_apply_of_not_w23 _ ⟨h2, h3⟩
        rw [hrem_v, sub_self, mul_zero]
    have hsum_lookup (u₅ : Vertex 5) (lut : Fin 4 → Option (Fin 6))
        (hlut : ∀ (q : Fin 4) (r : Fin 6),
          (Fin.insertNth ((1 : Fin 5).succAbove q) false (w2V r) : Vertex 5) = u₅ ↔ lut q = some r)
        (q : Fin 4) :
        ∑ r : Fin 6, a r * ((Pi.single u₅ (1 : K) : Vertex 5 → K)
          (Fin.insertNth ((1 : Fin 5).succAbove q) false (w2V r))) =
          match lut q with | none => 0 | some r => a r := by
      cases h : lut q with
      | none =>
        exact Finset.sum_eq_zero fun r _ ↦ by
          have hne : (Fin.insertNth ((1 : Fin 5).succAbove q) false (w2V r) : Vertex 5) ≠ u₅ :=
            fun heq ↦ by have := (hlut q r).mp heq; rw [h] at this; cases this
          rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne, mul_zero]
      | some r₀ =>
        rw [Finset.sum_eq_single r₀]
        · rw [(hlut q r₀).mpr h, Pi.single_eq_same, mul_one]
        · intro r _ hne
          have hneq : (Fin.insertNth ((1 : Fin 5).succAbove q) false (w2V r) : Vertex 5) ≠ u₅ :=
            fun heq ↦ hne (Option.some.inj (((hlut q r).mp heq).symm.trans h))
          rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hneq, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
    rcases ha012 with ha0 | ha1 | ha2
    · refine heval_w2 ![false, false, false, true, true] rfl (by decide) (a 0) (a 0) 0 0 (fun q ↦ ?_) ha0
      rw [hsum_lookup _ ![some 0, some 0, none, none] (by decide) q]; fin_cases q <;> rfl
    · refine heval_w2 ![false, false, true, false, true] rfl (by decide) (a 1) 0 (a 0) 0 (fun q ↦ ?_) ha1
      rw [hsum_lookup _ ![some 1, none, some 0, none] (by decide) q]; fin_cases q <;> rfl
    · refine heval_w2 ![false, false, true, true, false] rfl (by decide) (a 2) 0 0 (a 0) (fun q ↦ ?_) ha2
      rw [hsum_lookup _ ![some 2, none, none, some 0] (by decide) q]; fin_cases q <;> rfl
  obtain ⟨ηg, hηg⟩ := hhit_g0
  intro w
  let η₀₁ : Vertex 5 → K :=
    w bot4V • (Pi.single (Fin.insertNth (1 : Fin 5) true bot4V : Vertex 5) (1 : K)) +
    ∑ p : Fin 4, w (singV p) • (Pi.single (Fin.insertNth (1 : Fin 5) true (singV p) : Vertex 5) (1 : K))
  have hη₀₁_wt3 : ∀ u : Vertex 5, Cube.weight u = 3 → η₀₁ u = 0 := by
    intro u hu; dsimp only [η₀₁]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hb : u ≠ (Fin.insertNth (1 : Fin 5) true bot4V : Vertex 5) := fun h ↦ by
      rw [h] at hu; exact (by decide : Cube.weight (Fin.insertNth (1 : Fin 5) true bot4V : Vertex 5) ≠ 3) hu
    rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hb, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hs : u ≠ (Fin.insertNth (1 : Fin 5) true (singV p) : Vertex 5) := fun h ↦ by
      rw [h] at hu
      exact (by decide : ∀ p' : Fin 4, Cube.weight (Fin.insertNth (1 : Fin 5) true (singV p') : Vertex 5) ≠ 3) p hu
    rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hs, mul_zero]
  let w_rem : Fin 10 → K := fun k ↦
    if k.1 < 6 then w (w23V k) else w (w23V k) - tauUp R b η₀₁ 1 (w23V k)
  let δ : K := w_rem 6 - (g 1 * w_rem 0 + g 2 * w_rem 1 + g 3 * w_rem 2)
  refine ⟨η₀₁ + embedEdge (A10RightInv1 g w_rem) + δ • ηg, fun v hv ↦ ?_⟩
  rw [tauUp_add_n0 R b hW23 _ _ 1 hv, tauUp_add_n0 R b hW23 _ _ 1 hv, tauUp_smul_n0 R b hW23 _ _ 1 hv,
    hηg v hv]
  have hemb := congrFun (tauUp_embedEdge_eq R b a g hW23 (A10RightInv1 g w_rem) 1) v
  rw [A10Mat_1_A10RightInv1 hg0 h1 w_rem] at hemb
  rw [hemb]
  have hv_cases : v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) :=
    (by decide : ∀ u : Vertex 4, u ≠ top4V →
      u = bot4V ∨ (∃ p : Fin 4, u = singV p) ∨ (∃ k : Fin 10, u = w23V k)) v hv
  rcases hv_cases with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_eq_right (by decide : bot4V ≠ lagW3 0), mul_zero, add_zero,
      embed10_apply_of_not_w23 _ (by decide), add_zero,
      tauUp_apply_n0 hW23 _ 1 bot4V hv, dite_eq_right (by decide)]
    dsimp only [η₀₁]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    have hsum0 : ∑ p : Fin 4, w (singV p) *
        ((Pi.single (Fin.insertNth (1 : Fin 5) true (singV p) : Vertex 5) (1 : K) : Vertex 5 → K)
          (Fin.insertNth (1 : Fin 5) true bot4V)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K)
          ((by decide : ∀ p : Fin 4, (Fin.insertNth (1 : Fin 5) true bot4V : Vertex 5) ≠
            Fin.insertNth (1 : Fin 5) true (singV p)) p), mul_zero]
    rw [hsum0, add_zero]
  · have hwt : Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3 :=
      (by decide : ∀ p : Fin 4, Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3) p
    rw [ite_eq_right ((by decide : ∀ p : Fin 4, singV p ≠ lagW3 0) p), mul_zero, add_zero,
      embed10_apply_of_not_w23 _ hwt, add_zero, tauUp_apply_n0 hW23 _ 1 (singV p) hv, dite_eq_right hwt.2]
    dsimp only [η₀₁]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K)
      ((by decide : ∀ p : Fin 4, (Fin.insertNth (1 : Fin 5) true (singV p) : Vertex 5) ≠
        Fin.insertNth (1 : Fin 5) true bot4V) p), mul_zero, zero_add]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (fun h ↦ hqp
        ((by decide : ∀ p q : Fin 4, (Fin.insertNth (1 : Fin 5) true (singV p) : Vertex 5) =
          Fin.insertNth (1 : Fin 5) true (singV q) → p = q) p q h).symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  · rw [embed10_apply_w23V]
    by_cases hk6 : k.1 < 6
    · have hne : w23V k ≠ lagW3 0 :=
        (by decide : ∀ k' : Fin 10, k'.1 < 6 → w23V k' ≠ lagW3 0) k hk6
      have hwt3 : Cube.weight (w23V k) ≠ 3 :=
        (by decide : ∀ k' : Fin 10, k'.1 < 6 → Cube.weight (w23V k') ≠ 3) k hk6
      have hwt_ins : Cube.weight (Fin.insertNth (1 : Fin 5) true (w23V k) : Vertex 5) = 3 :=
        (by decide : ∀ k' : Fin 10, k'.1 < 6 →
          Cube.weight (Fin.insertNth (1 : Fin 5) true (w23V k') : Vertex 5) = 3) k hk6
      rw [ite_eq_right hne, mul_zero, add_zero, update_of_ne (show k ≠ 6 by intro h; subst h; omega),
        tauUp_apply_n0 hW23 _ 1 (w23V k) hv, dite_eq_right hwt3, hη₀₁_wt3 _ hwt_ins, zero_add]
      dsimp only [w_rem]; rw [ite_eq_left hk6]
    · by_cases hk_eq6 : k = 6
      · subst hk_eq6
        rw [show w23V 6 = lagW3 0 from rfl, ite_eq_left rfl, mul_one, update_self]
        dsimp only [δ, w_rem]; rw [ite_eq_right (by omega : ¬ (6 : Fin 10).1 < 6)]
        simp only [show w23V 6 = lagW3 0 from rfl]; ring
      · have hne : w23V k ≠ lagW3 0 := fun h ↦ hk_eq6 (w23V_injective h)
        rw [ite_eq_right hne, mul_zero, add_zero, update_of_ne hk_eq6]
        dsimp only [w_rem]; rw [ite_eq_right hk6]; ring

theorem surj_S1N0_1_of_n0_a012 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha012 : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) :
    ∀ i ∈ S1N0_1, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → tauUp R b η i v = w v := by
  intro i hi
  rw [mem_S1N0_1_iff] at hi
  rcases hi with rfl | h234
  · exact surj_face1_of_n0_a012 R b hg0 h1 hW23 ha012
  · exact surj_S1N0_of_n0 R b hg0 h1 h2 h3 hW23 i (mem_S1N0_iff.mpr h234)

private theorem kerImgClosure_push_n0 {S : Finset (Fin 5)} {R : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S) {η : Vertex 5 → K}
    (h : tauUp R b η j ∈ kerImgClosure S R b) :
    tauUp R b η i ∈ kerImgClosure S R b := by
  rw [mem_kerImgClosure_iff] at h ⊢
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, tauUp R b η i, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
  exact ⟨η, hn, rfl⟩

private theorem kerImgClosure_base_n0 {S : Finset (Fin 5)} {R : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S) {η : Vertex 5 → K}
    (h : tauUp R b η j = 0) :
    tauUp R b η i ∈ kerImgClosure S R b :=
  kerImgClosure_push_n0 hi hj (h.symm ▸ (kerImgClosure S R b).zero_mem)

theorem bot4V_mem_kerImgClosure_n0 {S : Finset (Fin 5)} (R : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) {a : Fin 6 → K} {g : Fin 4 → K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure S R b := by
  let u₅ : Vertex 5 := Fin.insertNth i true bot4V
  let η : Vertex 5 → K := Pi.single u₅ 1
  have hwt_u5 : Cube.weight u₅ = 1 :=
    (by decide : ∀ i' : Fin 5, Cube.weight (Fin.insertNth i' true bot4V : Vertex 5) = 1) i
  have hker : tauUp R b η j = 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; exact tauUp_top R b η j
    · rw [tauUp_apply_n0 hW23 η j v hv]
      by_cases h3 : Cube.weight v = 3
      · rw [dite_eq_left h3]
        set q := lagW3Inv v h3
        have h1 (r : Fin 6) : η (Fin.insertNth (j.succAbove q) false (w2V r)) = 0 := by
          have hne : (Fin.insertNth (j.succAbove q) false (w2V r) : Vertex 5) ≠ u₅ := fun heq ↦ by
            have hwt2 := (by decide : ∀ (m : Fin 5) (r' : Fin 6),
              Cube.weight (Fin.insertNth m false (w2V r') : Vertex 5) = 2) (j.succAbove q) r
            rw [heq, hwt_u5] at hwt2; omega
          exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
        have h2 (p : Fin 4) : η (Fin.insertNth (j.succAbove q) false (lagW3 p)) = 0 := by
          have hne : (Fin.insertNth (j.succAbove q) false (lagW3 p) : Vertex 5) ≠ u₅ := fun heq ↦ by
            have hwt3 := (by decide : ∀ (m : Fin 5) (p' : Fin 4),
              Cube.weight (Fin.insertNth m false (lagW3 p') : Vertex 5) = 3) (j.succAbove q) p
            rw [heq, hwt_u5] at hwt3; omega
          exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
        simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply]
      · rw [dite_eq_right h3]
        have hne : (Fin.insertNth j true v : Vertex 5) ≠ u₅ := fun heq ↦ by
          have := congrFun heq j
          have hjt : (Fin.insertNth (α := fun _ ↦ Bool) j true v) j = true :=
            Fin.insertNth_apply_same (α := fun _ ↦ Bool) j true v
          have huj : u₅ j = false :=
            (by decide : ∀ i' j' : Fin 5, i' ≠ j' →
              (Fin.insertNth (α := fun _ ↦ Bool) i' true bot4V) j' = false) i j hij
          rw [hjt, huj] at this; exact Bool.noConfusion this
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
  have himg : tauUp R b η i = Pi.single bot4V 1 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [tauUp_top R b η i, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide)]
    · rw [tauUp_apply_n0 hW23 η i v hv]
      by_cases hvb : v = bot4V
      · subst hvb; rw [dite_eq_right (by decide), Pi.single_eq_same]; simp [η, u₅]
      · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hvb]
        by_cases h3 : Cube.weight v = 3
        · rw [dite_eq_left h3]
          set q := lagW3Inv v h3
          have h1 (r : Fin 6) : η (Fin.insertNth (i.succAbove q) false (w2V r)) = 0 := by
            have hne : (Fin.insertNth (i.succAbove q) false (w2V r) : Vertex 5) ≠ u₅ := fun heq ↦ by
              have hwt2 := (by decide : ∀ (m : Fin 5) (r' : Fin 6),
                Cube.weight (Fin.insertNth m false (w2V r') : Vertex 5) = 2) (i.succAbove q) r
              rw [heq, hwt_u5] at hwt2; omega
            exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
          have h2 (p : Fin 4) : η (Fin.insertNth (i.succAbove q) false (lagW3 p)) = 0 := by
            have hne : (Fin.insertNth (i.succAbove q) false (lagW3 p) : Vertex 5) ≠ u₅ := fun heq ↦ by
              have hwt3 := (by decide : ∀ (m : Fin 5) (p' : Fin 4),
                Cube.weight (Fin.insertNth m false (lagW3 p') : Vertex 5) = 3) (i.succAbove q) p
              rw [heq, hwt_u5] at hwt3; omega
            exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
          simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
        · rw [dite_eq_right h3]
          have hne : (Fin.insertNth i true v : Vertex 5) ≠ u₅ := fun heq ↦
            hvb (by have := congrArg (Fin.removeNth i) heq; simpa [u₅] using this)
          exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
  rw [← himg]
  exact kerImgClosure_base_n0 hi hj hker

theorem T10_mem_kerImgClosure_n0 {S : Finset (Fin 5)} (R : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {v : Fin 10 → K} (hv : embed10 v ∈ kerImgClosure S R b)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S) (hj_n0 : j ∈ S1N0) :
    embed10 (T10 g i j v) ∈ kerImgClosure S R b := by
  have hpush := kerImgClosure_push_n0 hi hj (η := embedEdge (A10MatInv g j v)) (by
    rw [tauUp_embedEdge_eq R b a g hW23 (A10MatInv g j v) j, A10Mat_A10MatInv_n0 hg0 h1 h2 h3 hj_n0 v]
    exact hv)
  rwa [tauUp_embedEdge_eq R b a g hW23 (A10MatInv g j v) i] at hpush

theorem vw2Vec_mem_kerImgClosure_n0 {S : Finset (Fin 5)} (R : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} {j i : Fin 5} (hi : i ∈ S) (hj : j ∈ S) (hj_n0 : j ∈ S1N0)
    (hwt : Cube.weight u₅ = 2) (huj : u₅ j = false) (hui : u₅ i = false) :
    embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure S R b := by
  let η : Vertex 5 → K := Pi.single u₅ (1 : K) - embedEdge (A10MatInv g j (w3Spill a u₅ j))
  have htau_pt (m : Fin 5) (hum : u₅ m = false) :
      tauUp R b (Pi.single u₅ (1 : K)) m = embed10 (w3Spill a u₅ m) := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide)]
    · rw [tauUp_apply_n0 hW23 _ m v hv]
      by_cases h3' : Cube.weight v = 3
      · rw [dite_eq_left h3']
        set q := lagW3Inv v h3'
        have hvq : v = lagW3 q := (lagW3_lagW3Inv v h3').symm
        have hq_w23 : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := lagW3_eq_w23V_n0 q
        rw [hvq, hq_w23, embed10_apply_w23V]
        have h0 : ∑ p : Fin 4, g p * ((Pi.single u₅ (1 : K) : Vertex 5 → K)
            (Fin.insertNth (m.succAbove q) false (lagW3 p))) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            have hne : (Fin.insertNth (m.succAbove q) false (lagW3 p) : Vertex 5) ≠ u₅ := fun heq ↦ by
              have hwt3 := (by decide : ∀ (m : Fin 5) (p : Fin 4),
                Cube.weight (Fin.insertNth m false (lagW3 p) : Vertex 5) = 3) (m.succAbove q) p
              rw [heq, hwt] at hwt3; omega
            rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne, mul_zero]
        rw [h0, add_zero]
        rw [w3Spill_add6_n0]; unfold w3SpillQ
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Pi.single_apply]; simp only [decide_eq_true_eq]; split_ifs <;> simp
      · rw [dite_eq_right h3']
        have hne : (Fin.insertNth m true v : Vertex 5) ≠ u₅ := fun heq ↦ by
          have := congrFun heq m; simp [hum] at this
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne]
        by_cases h2' : Cube.weight v = 2
        · obtain ⟨r, hr⟩ := (by decide : ∀ u : Vertex 4, Cube.weight u = 2 → ∃ r : Fin 6, u = w2V r) v h2'
          rw [hr, show w2V r = w23V ⟨r.1, by omega⟩ from by fin_cases r <;> rfl, embed10_apply_w23V]
          fin_cases r <;> rfl
        · exact (embed10_apply_of_not_w23 _ ⟨h2', h3'⟩).symm
  have hker : tauUp R b η j = 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; exact tauUp_top R b η j
    · rw [tauUp_sub_n0 R b hW23 _ _ j hv, congrFun (htau_pt j huj) v,
        congrFun (tauUp_embedEdge_eq R b a g hW23 (A10MatInv g j (w3Spill a u₅ j)) j) v,
        A10Mat_A10MatInv_n0 hg0 h1 h2 h3 hj_n0 _, sub_self]; rfl
  have hmem := kerImgClosure_base_n0 hi hj hker
  have himg : tauUp R b η i = embed10 (vw2Vec g a u₅ j i) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide)]
    · rw [tauUp_sub_n0 R b hW23 _ _ i hv, congrFun (htau_pt i hui) v,
        congrFun (tauUp_embedEdge_eq R b a g hW23 (A10MatInv g j (w3Spill a u₅ j)) i) v,
        ← Pi.sub_apply, ← embed10_sub]
      rfl
  rwa [← himg]

theorem w1Lift_mem_kerImgClosure_n0 {S : Finset (Fin 5)} (R : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S) (hj_n0 : j ∈ S1N0)
    (p : Fin 4) (huj : (Fin.insertNth i true (singV p) : Vertex 5) j = false) :
    (Pi.single (singV p) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a (Fin.insertNth i true (singV p)) j i) ∈ kerImgClosure S R b := by
  set u₅ : Vertex 5 := Fin.insertNth i true (singV p)
  have hwt : Cube.weight u₅ = 2 :=
    (by decide : ∀ (i : Fin 5) (p : Fin 4), Cube.weight (Fin.insertNth i true (singV p) : Vertex 5) = 2) i p
  let η : Vertex 5 → K := Pi.single u₅ (1 : K) - embedEdge (A10MatInv g j (w3Spill a u₅ j))
  have htau_j : tauUp R b (Pi.single u₅ (1 : K)) j = embed10 (w3Spill a u₅ j) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide)]
    · rw [tauUp_apply_n0 hW23 _ j v hv]
      by_cases h3' : Cube.weight v = 3
      · rw [dite_eq_left h3']
        set q := lagW3Inv v h3'
        have hvq : v = lagW3 q := (lagW3_lagW3Inv v h3').symm
        have hq_w23 : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := lagW3_eq_w23V_n0 q
        rw [hvq, hq_w23, embed10_apply_w23V]
        have h0 : ∑ p' : Fin 4, g p' * ((Pi.single u₅ (1 : K) : Vertex 5 → K)
            (Fin.insertNth (j.succAbove q) false (lagW3 p'))) = 0 :=
          Finset.sum_eq_zero fun p' _ ↦ by
            have hne : (Fin.insertNth (j.succAbove q) false (lagW3 p') : Vertex 5) ≠ u₅ := fun heq ↦ by
              have hwt3 := (by decide : ∀ (m : Fin 5) (p' : Fin 4),
                Cube.weight (Fin.insertNth m false (lagW3 p') : Vertex 5) = 3) (j.succAbove q) p'
              rw [heq, hwt] at hwt3; omega
            rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne, mul_zero]
        rw [h0, add_zero]
        rw [w3Spill_add6_n0]; unfold w3SpillQ
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Pi.single_apply]; simp only [decide_eq_true_eq]; split_ifs <;> simp
      · rw [dite_eq_right h3']
        have hne : (Fin.insertNth j true v : Vertex 5) ≠ u₅ := fun heq ↦ by
          have := congrFun heq j; simp [huj] at this
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne]
        by_cases h2' : Cube.weight v = 2
        · obtain ⟨r, hr⟩ := (by decide : ∀ u : Vertex 4, Cube.weight u = 2 → ∃ r : Fin 6, u = w2V r) v h2'
          rw [hr, show w2V r = w23V ⟨r.1, by omega⟩ from by fin_cases r <;> rfl, embed10_apply_w23V]
          fin_cases r <;> rfl
        · exact (embed10_apply_of_not_w23 _ ⟨h2', h3'⟩).symm
  have hker : tauUp R b η j = 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; exact tauUp_top R b η j
    · rw [tauUp_sub_n0 R b hW23 _ _ j hv, congrFun htau_j v,
        congrFun (tauUp_embedEdge_eq R b a g hW23 (A10MatInv g j (w3Spill a u₅ j)) j) v,
        A10Mat_A10MatInv_n0 hg0 h1 h2 h3 hj_n0 _, sub_self]; rfl
  have hmem := kerImgClosure_base_n0 hi hj hker
  have himg : tauUp R b η i = (Pi.single (singV p) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a u₅ j i) := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      rw [tauUp_top, Pi.add_apply,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) ((by decide : ∀ p : Fin 4, top4V ≠ singV p) p),
        embed10_apply_of_not_w23 _ (by decide), add_zero]
    · rw [tauUp_sub_n0 R b hW23 _ _ i hv,
        congrFun (tauUp_embedEdge_eq R b a g hW23 (A10MatInv g j (w3Spill a u₅ j)) i) v]
      have hsp_i : tauUp R b (Pi.single u₅ (1 : K)) i v =
          (Pi.single (singV p) (1 : K) : Vertex 4 → K) v + embed10 (w3Spill a u₅ i) v := by
        rw [tauUp_apply_n0 hW23 _ i v hv]
        by_cases h3' : Cube.weight v = 3
        · rw [dite_eq_left h3']
          set q := lagW3Inv v h3'
          have hvq : v = lagW3 q := (lagW3_lagW3Inv v h3').symm
          have hq_w23 : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := lagW3_eq_w23V_n0 q
          rw [hvq,
            Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K)
              ((by decide : ∀ q p : Fin 4, lagW3 q ≠ singV p) q p), zero_add,
            hq_w23, embed10_apply_w23V]
          have h0 : ∑ p' : Fin 4, g p' * ((Pi.single u₅ (1 : K) : Vertex 5 → K)
              (Fin.insertNth (i.succAbove q) false (lagW3 p'))) = 0 :=
            Finset.sum_eq_zero fun p' _ ↦ by
              have hne : (Fin.insertNth (i.succAbove q) false (lagW3 p') : Vertex 5) ≠ u₅ := fun heq ↦ by
                have hwt3 := (by decide : ∀ (m : Fin 5) (p' : Fin 4),
                  Cube.weight (Fin.insertNth m false (lagW3 p') : Vertex 5) = 3) (i.succAbove q) p'
                rw [heq, hwt] at hwt3; omega
              rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne, mul_zero]
          rw [h0, add_zero]
          rw [w3Spill_add6_n0]; unfold w3SpillQ
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Pi.single_apply]; simp only [decide_eq_true_eq]; split_ifs <;> simp
        · rw [dite_eq_right h3']
          have h0 : embed10 (w3Spill a u₅ i) v = 0 := by
            by_cases h2' : Cube.weight v = 2
            · obtain ⟨r, hr⟩ := (by decide : ∀ u : Vertex 4, Cube.weight u = 2 → ∃ r : Fin 6, u = w2V r) v h2'
              rw [hr, show w2V r = w23V ⟨r.1, by omega⟩ from by fin_cases r <;> rfl, embed10_apply_w23V]
              fin_cases r <;> rfl
            · exact embed10_apply_of_not_w23 _ ⟨h2', h3'⟩
          rw [h0, add_zero, Pi.single_apply, Pi.single_apply]
          have hiff : (Fin.insertNth i true v : Vertex 5) = u₅ ↔ v = singV p :=
            ⟨fun h ↦ (by decide : ∀ (i : Fin 5) (v : Vertex 4) (p : Fin 4),
              (Fin.insertNth i true v : Vertex 5) = Fin.insertNth i true (singV p) → v = singV p) i v p h,
             fun h ↦ by rw [h]⟩
          simp [hiff]
      rw [hsp_i, Pi.add_apply, show vw2Vec g a u₅ j i = w3Spill a u₅ i - T10 g i j (w3Spill a u₅ j) from rfl,
        embed10_sub, Pi.sub_apply]
      change _ - embed10 (T10 g i j (w3Spill a u₅ j)) v = _
      ring
  rwa [← himg]

private theorem w3Spill_eq_lookup_n0 (a : Fin 6 → K) (u₅ : Vertex 5) (i : Fin 5)
    (c : Fin 4 → Option (Fin 6))
    (hc : ∀ (q : Fin 4) (r : Fin 6), (Fin.insertNth (i.succAbove q) false (w2V r) = u₅) ↔ c q = some r) :
    w3Spill a u₅ i =
      ![0, 0, 0, 0, 0, 0, (c 0).elim 0 a, (c 1).elim 0 a, (c 2).elim 0 a, (c 3).elim 0 a] := by
  have hq (q : Fin 4) : w3SpillQ a u₅ i q = (c q).elim 0 a := by
    unfold w3SpillQ; simp only [decide_eq_true_eq]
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

/-- Helper: decompose any `w : Vertex 4 → K` with `w top4V = 0` into `bot4V`, `singV`, and `W₂ ∪ W₃`. -/
private theorem decomp_v4_off_top_n0 (w : Vertex 4 → K) (htop : w top4V = 0) :
    w = w bot4V • (Pi.single bot4V (1 : K) : Vertex 4 → K) +
      ∑ p : Fin 4, w (singV p) • (Pi.single (singV p) (1 : K) : Vertex 4 → K) +
      embed10 (fun k : Fin 10 ↦ w (w23V k)) := by
  funext v
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hv : v = top4V
  · subst hv
    rw [htop, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : top4V ≠ bot4V),
      mul_zero, zero_add, embed10_apply_of_not_w23 _ (by decide), add_zero]
    exact (Finset.sum_eq_zero fun p _ ↦ by
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) ((by decide : ∀ p : Fin 4, top4V ≠ singV p) p),
        mul_zero]).symm
  · have hcases := (by decide : ∀ u : Vertex 4, u ≠ top4V →
      u = bot4V ∨ (∃ p : Fin 4, u = singV p) ∨ (∃ k : Fin 10, u = w23V k)) v hv
    rcases hcases with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
    · rw [Pi.single_eq_same, mul_one, embed10_apply_of_not_w23 _ (by decide), add_zero,
        Finset.sum_eq_zero fun p _ ↦ by
          rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) ((by decide : ∀ p : Fin 4, bot4V ≠ singV p) p),
            mul_zero], add_zero]
    · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) ((by decide : ∀ p : Fin 4, singV p ≠ bot4V) p),
        mul_zero, zero_add, embed10_apply_of_not_w23 _
          ((by decide : ∀ p : Fin 4, Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3) p),
        add_zero, Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K)
          (fun h ↦ hqp ((by decide : ∀ p q : Fin 4, singV p = singV q → p = q) p q h).symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    · rw [embed10_apply_w23V,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) ((by decide : ∀ k : Fin 10, w23V k ≠ bot4V) k),
        mul_zero, zero_add,
        Finset.sum_eq_zero fun p _ ↦ by
          rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) ((by decide : ∀ k p, w23V k ≠ singV p) k p),
            mul_zero], zero_add]

/-- Helper: whenever `a 0 = a 1 = a 2 = 0`, `singV 1 - (a 5 / g 2) • e10 1`, `singV 2`, and `singV 3`
lie in `kerImgClosure S1N0 R b`! -/
theorem singV_123_mem_kerImgClosure_S1N0 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha2 : a 2 = 0) :
    ((Pi.single (singV 1) (1 : K) : Vertex 4 → K) - embed10 ((a 5 / g 2) • e10n0 1)) ∈ kerImgClosure S1N0 R b ∧
    (Pi.single (singV 2) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0 R b ∧
    (Pi.single (singV 3) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0 R b := by
  have hS2 : (2 : Fin 5) ∈ S1N0 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N0 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · -- `singV 1`: `i = 2, j = 3`, `u₅ = ![false, true, true, false, false]`
    have hw := w1Lift_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hS2 hS3 hS3 1 (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![false, true, true, false, false] 2 ![some 5, none, some 2, some 2] (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![false, true, true, false, false] 3 ![some 5, none, none, some 2] (by decide)
    have hv : vw2Vec g a (Fin.insertNth (2 : Fin 5) true (singV 1)) 3 2 = -((a 5 / g 2) • e10n0 1) := by
      have hu : (Fin.insertNth (2 : Fin 5) true (singV 1) : Vertex 5) = ![false, true, true, false, false] := by decide
      rw [hu]; unfold vw2Vec; rw [hsp2, hsp3]
      funext k; fin_cases k <;>
        (simp [T10, A10Mat, A10MatInv, e10n0, hg0, ha2]; try (field_simp [h2]; ring))
    rw [hv, embed10_neg, ← sub_eq_add_neg] at hw; exact hw
  · -- `singV 2`: `i = 4, j = 3`, `u₅ = ![false, false, true, false, true]`
    have hw := w1Lift_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hS4 hS3 hS3 2 (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![false, false, true, false, true] 3 ![some 1, some 1, none, none] (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![false, false, true, false, true] 4 ![some 1, some 1, none, some 0] (by decide)
    have hv0 : vw2Vec g a (Fin.insertNth (4 : Fin 5) true (singV 2)) 3 4 = 0 := by
      have hu : (Fin.insertNth (4 : Fin 5) true (singV 2) : Vertex 5) = ![false, false, true, false, true] := by decide
      rw [hu]; unfold vw2Vec; rw [hsp3, hsp4]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, hg0, ha0, ha1]
    rw [hv0, embed10_zero, add_zero] at hw; exact hw
  · -- `singV 3`: `i = 3, j = 2`, `u₅ = ![false, false, false, true, true]`
    have hw := w1Lift_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hS3 hS2 hS2 3 (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![false, false, false, true, true] 2 ![some 0, some 0, none, none] (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![false, false, false, true, true] 3 ![some 0, some 0, some 0, none] (by decide)
    have hv0 : vw2Vec g a (Fin.insertNth (3 : Fin 5) true (singV 3)) 2 3 = 0 := by
      have hu : (Fin.insertNth (3 : Fin 5) true (singV 3) : Vertex 5) = ![false, false, false, true, true] := by decide
      rw [hu]; unfold vw2Vec; rw [hsp2, hsp3]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, hg0, ha0]
    rw [hv0, embed10_zero, add_zero] at hw; exact hw

/-! ### 2. Complete `kerImgClosure` Dichotomy for `n₀ = 0, a ≠ 0` -/

/-- The 4th invariant covector on `S1N0 = {2, 3, 4}` when `a 0 = a 1 = a 2 = 0` and
`a 3 * g 3 = a 4 * g 2`. -/
def uCov15N0 (g : Fin 4 → K) (a4 : K) (v : Vertex 4) : K :=
  if v = singV 0 then -(a4 * g 2)
  else if v = w2V 3 then -(g 1 * g 2)
  else if v = w2V 4 then -(g 1 * g 3)
  else if v = w2V 5 then -(g 2 * g 3)
  else if v = lagW3 2 then g 2
  else if v = lagW3 3 then g 3
  else 0

/-- The 2-parameter invariant covector on `S1N0_1 = {1, 2, 3, 4}` when
`a = ![lam * g 1, lam * g 2, lam * g 3, mu * g 1 * g 2, mu * g 1 * g 3, mu * g 2 * g 3]`. -/
def uCov15N0_2param (g : Fin 4 → K) (lam mu : K) (v : Vertex 4) : K :=
  if v = singV 0 then -(mu * g 1 * g 2 * g 3)
  else if v = singV 1 then -(lam * g 2 * g 3)
  else if v = singV 2 then -(lam * g 1 * g 3)
  else if v = singV 3 then -(lam * g 1 * g 2)
  else if v = w2V 3 then -(g 1 * g 2)
  else if v = w2V 4 then -(g 1 * g 3)
  else if v = w2V 5 then -(g 2 * g 3)
  else if v = lagW3 1 then g 1
  else if v = lagW3 2 then g 2
  else if v = lagW3 3 then g 3
  else 0

private theorem uCov15N0_sum_eq (g : Fin 4 → K) (a4 : K) (w : Vertex 4 → K) :
    ∑ v : Vertex 4, uCov15N0 g a4 v * w v =
      -(a4 * g 2) * w (singV 0) +
      -(g 1 * g 2) * w (w2V 3) +
      -(g 1 * g 3) * w (w2V 4) +
      -(g 2 * g 3) * w (w2V 5) +
      g 2 * w (lagW3 2) +
      g 3 * w (lagW3 3) := by
  let S6 : Finset (Vertex 4) := {singV 0, w2V 3, w2V 4, w2V 5, lagW3 2, lagW3 3}
  rw [← Finset.sum_subset (Finset.subset_univ S6)]
  · dsimp only [S6]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hv0 : uCov15N0 g a4 (singV 0) = -(a4 * g 2) := by simp [uCov15N0]
    have hv3 : uCov15N0 g a4 (w2V 3) = -(g 1 * g 2) := by
      simp [uCov15N0, show w2V 3 ≠ singV 0 by decide]
    have hv4 : uCov15N0 g a4 (w2V 4) = -(g 1 * g 3) := by
      simp [uCov15N0, show w2V 4 ≠ singV 0 by decide, show w2V 4 ≠ w2V 3 by decide]
    have hv5 : uCov15N0 g a4 (w2V 5) = -(g 2 * g 3) := by
      simp [uCov15N0, show w2V 5 ≠ singV 0 by decide, show w2V 5 ≠ w2V 3 by decide,
        show w2V 5 ≠ w2V 4 by decide]
    have hvg2 : uCov15N0 g a4 (lagW3 2) = g 2 := by
      simp [uCov15N0, show lagW3 2 ≠ singV 0 by decide, show lagW3 2 ≠ w2V 3 by decide,
        show lagW3 2 ≠ w2V 4 by decide, show lagW3 2 ≠ w2V 5 by decide]
    have hvg3 : uCov15N0 g a4 (lagW3 3) = g 3 := by
      simp [uCov15N0, show lagW3 3 ≠ singV 0 by decide, show lagW3 3 ≠ w2V 3 by decide,
        show lagW3 3 ≠ w2V 4 by decide, show lagW3 3 ≠ w2V 5 by decide,
        show lagW3 3 ≠ lagW3 2 by decide]
    rw [hv0, hv3, hv4, hv5, hvg2, hvg3]; ring
  · intro v _ hv
    simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rcases hv with ⟨h1', h2', h3', h4', h5', h6'⟩
    simp [uCov15N0, h1', h2', h3', h4', h5', h6']

private theorem uCov15N0_2param_sum_eq (g : Fin 4 → K) (lam mu : K) (w : Vertex 4 → K) :
    ∑ v : Vertex 4, uCov15N0_2param g lam mu v * w v =
      -(mu * g 1 * g 2 * g 3) * w (singV 0) +
      -(lam * g 2 * g 3) * w (singV 1) +
      -(lam * g 1 * g 3) * w (singV 2) +
      -(lam * g 1 * g 2) * w (singV 3) +
      -(g 1 * g 2) * w (w2V 3) +
      -(g 1 * g 3) * w (w2V 4) +
      -(g 2 * g 3) * w (w2V 5) +
      g 1 * w (lagW3 1) +
      g 2 * w (lagW3 2) +
      g 3 * w (lagW3 3) := by
  let S10 : Finset (Vertex 4) :=
    {singV 0, singV 1, singV 2, singV 3, w2V 3, w2V 4, w2V 5, lagW3 1, lagW3 2, lagW3 3}
  rw [← Finset.sum_subset (Finset.subset_univ S10)]
  · dsimp only [S10]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0 : uCov15N0_2param g lam mu (singV 0) = -(mu * g 1 * g 2 * g 3) := by simp [uCov15N0_2param]
    have h1 : uCov15N0_2param g lam mu (singV 1) = -(lam * g 2 * g 3) := by
      simp [uCov15N0_2param, show singV 1 ≠ singV 0 by decide]
    have h2 : uCov15N0_2param g lam mu (singV 2) = -(lam * g 1 * g 3) := by
      simp [uCov15N0_2param, show singV 2 ≠ singV 0 by decide, show singV 2 ≠ singV 1 by decide]
    have h3 : uCov15N0_2param g lam mu (singV 3) = -(lam * g 1 * g 2) := by
      simp [uCov15N0_2param, show singV 3 ≠ singV 0 by decide, show singV 3 ≠ singV 1 by decide,
        show singV 3 ≠ singV 2 by decide]
    have h4 : uCov15N0_2param g lam mu (w2V 3) = -(g 1 * g 2) := by
      simp [uCov15N0_2param, show w2V 3 ≠ singV 0 by decide, show w2V 3 ≠ singV 1 by decide,
        show w2V 3 ≠ singV 2 by decide, show w2V 3 ≠ singV 3 by decide]
    have h5 : uCov15N0_2param g lam mu (w2V 4) = -(g 1 * g 3) := by
      simp [uCov15N0_2param, show w2V 4 ≠ singV 0 by decide, show w2V 4 ≠ singV 1 by decide,
        show w2V 4 ≠ singV 2 by decide, show w2V 4 ≠ singV 3 by decide,
        show w2V 4 ≠ w2V 3 by decide]
    have h6 : uCov15N0_2param g lam mu (w2V 5) = -(g 2 * g 3) := by
      simp [uCov15N0_2param, show w2V 5 ≠ singV 0 by decide, show w2V 5 ≠ singV 1 by decide,
        show w2V 5 ≠ singV 2 by decide, show w2V 5 ≠ singV 3 by decide,
        show w2V 5 ≠ w2V 3 by decide, show w2V 5 ≠ w2V 4 by decide]
    have h7 : uCov15N0_2param g lam mu (lagW3 1) = g 1 := by
      simp [uCov15N0_2param, show lagW3 1 ≠ singV 0 by decide, show lagW3 1 ≠ singV 1 by decide,
        show lagW3 1 ≠ singV 2 by decide, show lagW3 1 ≠ singV 3 by decide,
        show lagW3 1 ≠ w2V 3 by decide, show lagW3 1 ≠ w2V 4 by decide,
        show lagW3 1 ≠ w2V 5 by decide]
    have h8 : uCov15N0_2param g lam mu (lagW3 2) = g 2 := by
      simp [uCov15N0_2param, show lagW3 2 ≠ singV 0 by decide, show lagW3 2 ≠ singV 1 by decide,
        show lagW3 2 ≠ singV 2 by decide, show lagW3 2 ≠ singV 3 by decide,
        show lagW3 2 ≠ w2V 3 by decide, show lagW3 2 ≠ w2V 4 by decide,
        show lagW3 2 ≠ w2V 5 by decide, show lagW3 2 ≠ lagW3 1 by decide]
    have h9 : uCov15N0_2param g lam mu (lagW3 3) = g 3 := by
      simp [uCov15N0_2param, show lagW3 3 ≠ singV 0 by decide, show lagW3 3 ≠ singV 1 by decide,
        show lagW3 3 ≠ singV 2 by decide, show lagW3 3 ≠ singV 3 by decide,
        show lagW3 3 ≠ w2V 3 by decide, show lagW3 3 ≠ w2V 4 by decide,
        show lagW3 3 ≠ w2V 5 by decide, show lagW3 3 ≠ lagW3 1 by decide,
        show lagW3 3 ≠ lagW3 2 by decide]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; ring
  · intro v _ hv
    simp only [S10, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rcases hv with ⟨h0', h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩
    simp [uCov15N0_2param, h0', h1', h2', h3', h4', h5', h6', h7', h8', h9']

theorem uCov15N0_dot_tauUp_eq (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K} (hg0 : g 0 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha2 : a 2 = 0) (ha34 : a 3 * g 3 = a 4 * g 2)
    (η : Vertex 5 → K) {i : Fin 5} (hi : i ∈ S1N0) :
    ∑ v : Vertex 4, uCov15N0 g (a 4) v * tauUp R b η i v =
      ∑ v : Vertex 4, uCov15N0 g (a 4) v * tauUp R b η 4 v := by
  rw [uCov15N0_sum_eq, uCov15N0_sum_eq]
  have hrew (m : Fin 5) :
      -(a 4 * g 2) * tauUp R b η m (singV 0) +
      -(g 1 * g 2) * tauUp R b η m (w2V 3) +
      -(g 1 * g 3) * tauUp R b η m (w2V 4) +
      -(g 2 * g 3) * tauUp R b η m (w2V 5) +
      g 2 * tauUp R b η m (lagW3 2) +
      g 3 * tauUp R b η m (lagW3 3) =
      -(a 4 * g 2) * η (Fin.insertNth m true (singV 0)) +
      -(g 1 * g 2) * η (Fin.insertNth m true (w2V 3)) +
      -(g 1 * g 3) * η (Fin.insertNth m true (w2V 4)) +
      -(g 2 * g 3) * η (Fin.insertNth m true (w2V 5)) +
      g 2 * (∑ r : Fin 6, a r * η (Fin.insertNth (m.succAbove 2) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (m.succAbove 2) false (lagW3 p))) +
      g 3 * (∑ r : Fin 6, a r * η (Fin.insertNth (m.succAbove 3) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (m.succAbove 3) false (lagW3 p))) := by
    rw [hW23 η m 2, hW23 η m 3,
      tauUp_apply_n0 hW23 η m (singV 0) (by decide), dite_eq_right (by decide),
      tauUp_apply_n0 hW23 η m (w2V 3) (by decide), dite_eq_right (by decide),
      tauUp_apply_n0 hW23 η m (w2V 4) (by decide), dite_eq_right (by decide),
      tauUp_apply_n0 hW23 η m (w2V 5) (by decide), dite_eq_right (by decide)]
  rw [hrew i, hrew 4]
  rw [mem_S1N0_iff] at hi
  rcases hi with rfl | rfl | rfl
  · simp [Fin.sum_univ_six, Fin.sum_univ_four, ha0, ha1, ha2, hg0,
      insertNth_eq_ins5_n0, ins5_n0, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]
    linear_combination -(η ![true, false, false, false, true] -
      η ![true, false, false, true, false]) * ha34
  · simp [Fin.sum_univ_six, Fin.sum_univ_four, ha0, ha1, ha2, hg0,
      insertNth_eq_ins5_n0, ins5_n0, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]
    linear_combination -(η ![true, false, false, false, true] -
      η ![true, false, false, true, false]) * ha34
  · rfl

theorem uCov15N0_2param_dot_tauUp_eq (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K} (hg0 : g 0 = 0) (lam mu : K)
    (ha : a = ![lam * g 1, lam * g 2, lam * g 3, mu * g 1 * g 2, mu * g 1 * g 3, mu * g 2 * g 3])
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (η : Vertex 5 → K) {i : Fin 5} (hi : i ∈ S1N0_1) :
    ∑ v : Vertex 4, uCov15N0_2param g lam mu v * tauUp R b η i v =
      ∑ v : Vertex 4, uCov15N0_2param g lam mu v * tauUp R b η 4 v := by
  rw [uCov15N0_2param_sum_eq, uCov15N0_2param_sum_eq]
  have hrew (m : Fin 5) :
      -(mu * g 1 * g 2 * g 3) * tauUp R b η m (singV 0) +
      -(lam * g 2 * g 3) * tauUp R b η m (singV 1) +
      -(lam * g 1 * g 3) * tauUp R b η m (singV 2) +
      -(lam * g 1 * g 2) * tauUp R b η m (singV 3) +
      -(g 1 * g 2) * tauUp R b η m (w2V 3) +
      -(g 1 * g 3) * tauUp R b η m (w2V 4) +
      -(g 2 * g 3) * tauUp R b η m (w2V 5) +
      g 1 * tauUp R b η m (lagW3 1) +
      g 2 * tauUp R b η m (lagW3 2) +
      g 3 * tauUp R b η m (lagW3 3) =
      -(mu * g 1 * g 2 * g 3) * η (Fin.insertNth m true (singV 0)) +
      -(lam * g 2 * g 3) * η (Fin.insertNth m true (singV 1)) +
      -(lam * g 1 * g 3) * η (Fin.insertNth m true (singV 2)) +
      -(lam * g 1 * g 2) * η (Fin.insertNth m true (singV 3)) +
      -(g 1 * g 2) * η (Fin.insertNth m true (w2V 3)) +
      -(g 1 * g 3) * η (Fin.insertNth m true (w2V 4)) +
      -(g 2 * g 3) * η (Fin.insertNth m true (w2V 5)) +
      g 1 * (∑ r : Fin 6, a r * η (Fin.insertNth (m.succAbove 1) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (m.succAbove 1) false (lagW3 p))) +
      g 2 * (∑ r : Fin 6, a r * η (Fin.insertNth (m.succAbove 2) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (m.succAbove 2) false (lagW3 p))) +
      g 3 * (∑ r : Fin 6, a r * η (Fin.insertNth (m.succAbove 3) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (m.succAbove 3) false (lagW3 p))) := by
    rw [hW23 η m 1, hW23 η m 2, hW23 η m 3,
      tauUp_apply_n0 hW23 η m (singV 0) (by decide), dite_eq_right (by decide),
      tauUp_apply_n0 hW23 η m (singV 1) (by decide), dite_eq_right (by decide),
      tauUp_apply_n0 hW23 η m (singV 2) (by decide), dite_eq_right (by decide),
      tauUp_apply_n0 hW23 η m (singV 3) (by decide), dite_eq_right (by decide),
      tauUp_apply_n0 hW23 η m (w2V 3) (by decide), dite_eq_right (by decide),
      tauUp_apply_n0 hW23 η m (w2V 4) (by decide), dite_eq_right (by decide),
      tauUp_apply_n0 hW23 η m (w2V 5) (by decide), dite_eq_right (by decide)]
  rw [hrew i, hrew 4]
  rw [mem_S1N0_1_iff] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · simp [Fin.sum_univ_six, Fin.sum_univ_four, ha, hg0,
      insertNth_eq_ins5_n0, ins5_n0, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; ring
  · simp [Fin.sum_univ_six, Fin.sum_univ_four, ha, hg0,
      insertNth_eq_ins5_n0, ins5_n0, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; ring
  · simp [Fin.sum_univ_six, Fin.sum_univ_four, ha, hg0,
      insertNth_eq_ins5_n0, ins5_n0, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; ring
  · rfl

/-- Helper: from `e10n0 3 ∈ W` and `e10n0 8 ∈ W` inside ANY `T10`-closed submodule `W ⊆ Fin 10 → K`
on `S1N0 = {2, 3, 4}`, ALL FIVE `{3, 4, 5, 8, 9}` lie in `W` (for EVERY `g 1, g 2, g 3 ≠ 0`, ZERO case splits!). -/
private theorem all_34589_of_e3_e8_n0 {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {W : Submodule K (Fin 10 → K)}
    (hT : ∀ {v : Fin 10 → K}, v ∈ W → ∀ {i j : Fin 5}, i ∈ S1N0 → j ∈ S1N0 → T10 g i j v ∈ W)
    (he3 : e10n0 3 ∈ W) (he8 : e10n0 8 ∈ W) :
    e10n0 3 ∈ W ∧ e10n0 4 ∈ W ∧ e10n0 5 ∈ W ∧ e10n0 8 ∈ W ∧ e10n0 9 ∈ W := by
  have hS2 : (2 : Fin 5) ∈ S1N0 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N0 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N0 := by decide
  have hsmul_inv {c : K} (hc : c ≠ 0) {v : Fin 10 → K} (hv : c • v ∈ W) : v ∈ W := by
    have := W.smul_mem c⁻¹ hv; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  let b5p : Fin 10 → K := e10n0 5 + g 2 • e10n0 9
  let b5 : Fin 10 → K := e10n0 5 + g 3 • e10n0 8
  have hb5p : b5p ∈ W := by
    have h := W.sub_mem (hT he8 hS4 hS3) he8
    have heq : T10 g 4 3 (e10n0 8) - e10n0 8 = (g 2)⁻¹ • b5p := by
      funext k; fin_cases k <;>
        simp [T10, A10Mat, A10MatInv, b5p, e10n0, hg0] <;> (try field_simp [h2]) <;> ring
    rw [heq] at h; exact hsmul_inv (inv_ne_zero h2) h
  have hb5 : b5 ∈ W := by
    have h := W.sub_mem (hT hb5p hS3 hS2) hb5p
    have heq : T10 g 3 2 b5p - b5p = (-(g 3 / g 2)) • b5 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b5p, b5, e10n0, hg0] <;>
        (try field_simp [h1, h2]) <;> ring
    rw [heq] at h; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h2)) h
  have he5 : e10n0 5 ∈ W := by
    have h := W.sub_mem hb5 (W.smul_mem (g 3) he8)
    have heq : b5 - g 3 • e10n0 8 = e10n0 5 := by dsimp only [b5]; abel
    rwa [heq] at h
  have he9 : e10n0 9 ∈ W := by
    have h := W.sub_mem hb5p he5
    have heq : b5p - e10n0 5 = g 2 • e10n0 9 := by dsimp only [b5p]; abel
    rw [heq] at h; exact hsmul_inv h2 h
  have he4 : e10n0 4 ∈ W := by
    have h := W.sub_mem (hT he3 hS4 hS3) he3
    have heq : T10 g 4 3 (e10n0 3) - e10n0 3 =
        (-(g 1 / g 2)) • (e10n0 4 + e10n0 5 + (g 1 + g 2) • e10n0 9) := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2]) <;> ring
    rw [heq] at h
    have hsum := hsmul_inv (neg_ne_zero.mpr (div_ne_zero h1 h2)) h
    have h4' := W.sub_mem (W.sub_mem hsum (W.smul_mem (g 1 + g 2) he9)) he5
    have heq4 : (e10n0 4 : Fin 10 → K) + e10n0 5 + (g 1 + g 2) • e10n0 9 - (g 1 + g 2) • e10n0 9 - e10n0 5 = e10n0 4 := by
      abel
    rwa [heq4] at h4'
  exact ⟨he3, he4, he5, he8, he9⟩

/-- Helper: from `e10n0 8 ∈ W` inside ANY `T10`-closed submodule `W` on `S1N0_1 = {1, 2, 3, 4}`,
ALL SIX `{3, 4, 5, 7, 8, 9}` lie in `W` (for EVERY `g 1, g 2, g 3 ≠ 0`, ZERO case splits!). -/
private theorem all_345789_of_e8_S1N0_1 {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {W : Submodule K (Fin 10 → K)}
    (hT : ∀ {v : Fin 10 → K}, v ∈ W → ∀ {i j : Fin 5}, i ∈ S1N0_1 → j ∈ S1N0 → T10 g i j v ∈ W)
    (he8 : e10n0 8 ∈ W) :
    e10n0 3 ∈ W ∧ e10n0 4 ∈ W ∧ e10n0 5 ∈ W ∧ e10n0 7 ∈ W ∧ e10n0 8 ∈ W ∧ e10n0 9 ∈ W := by
  have hS1 : (1 : Fin 5) ∈ S1N0_1 := by decide
  have hS2 : (2 : Fin 5) ∈ S1N0 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N0 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N0 := by decide
  have hS3' : (3 : Fin 5) ∈ S1N0_1 := by decide
  have hS4' : (4 : Fin 5) ∈ S1N0_1 := by decide
  have hsmul_inv {c : K} (hc : c ≠ 0) {v : Fin 10 → K} (hv : c • v ∈ W) : v ∈ W := by
    have := W.smul_mem c⁻¹ hv; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  let b5p : Fin 10 → K := e10n0 5 + g 2 • e10n0 9
  let b5 : Fin 10 → K := e10n0 5 + g 3 • e10n0 8
  have hb5p : b5p ∈ W := by
    have h := W.sub_mem (hT he8 hS4' hS3) he8
    have heq : T10 g 4 3 (e10n0 8) - e10n0 8 = (g 2)⁻¹ • b5p := by
      funext k; fin_cases k <;>
        simp [T10, A10Mat, A10MatInv, b5p, e10n0, hg0] <;> (try field_simp [h2]) <;> ring
    rw [heq] at h; exact hsmul_inv (inv_ne_zero h2) h
  have hb5 : b5 ∈ W := by
    have h := W.sub_mem (hT hb5p hS3' hS2) hb5p
    have heq : T10 g 3 2 b5p - b5p = (-(g 3 / g 2)) • b5 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b5p, b5, e10n0, hg0] <;>
        (try field_simp [h1, h2]) <;> ring
    rw [heq] at h; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h2)) h
  have he5 : e10n0 5 ∈ W := by
    have h := W.sub_mem hb5 (W.smul_mem (g 3) he8)
    have heq : b5 - g 3 • e10n0 8 = e10n0 5 := by dsimp only [b5]; abel
    rwa [heq] at h
  have he9 : e10n0 9 ∈ W := by
    have h := W.sub_mem hb5p he5
    have heq : b5p - e10n0 5 = g 2 • e10n0 9 := by dsimp only [b5p]; abel
    rw [heq] at h; exact hsmul_inv h2 h
  have h37 : e10n0 3 + g 2 • e10n0 7 ∈ W := by
    have h := W.sub_mem (hT he8 hS1 hS2) he8
    have heq : T10 g 1 2 (e10n0 8) - e10n0 8 = (g 2)⁻¹ • (e10n0 3 + g 2 • e10n0 7) := by
      funext k; fin_cases k <;>
        simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;> (try field_simp [h2]) <;> ring
    rw [heq] at h; exact hsmul_inv (inv_ne_zero h2) h
  have he4 : e10n0 4 ∈ W := by
    have h := hT h37 hS1 hS4
    have heq : T10 g 1 4 (e10n0 3 + g 2 • e10n0 7) = (-(g 1 / g 3)) • (e10n0 4 + g 1 • e10n0 9) := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h3]) <;> ring
    rw [heq] at h
    have h49 := hsmul_inv (neg_ne_zero.mpr (div_ne_zero h1 h3)) h
    have h4' := W.sub_mem h49 (W.smul_mem (g 1) he9)
    have heq4 : (e10n0 4 : Fin 10 → K) + g 1 • e10n0 9 - g 1 • e10n0 9 = e10n0 4 := by abel
    rwa [heq4] at h4'
  have he7 : e10n0 7 ∈ W := by
    have h := W.sub_mem (hT he9 hS1 hS2) he9
    have heq : T10 g 1 2 (e10n0 9) - e10n0 9 = (g 2)⁻¹ • (e10n0 4 + g 3 • e10n0 7) := by
      funext k; fin_cases k <;>
        simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;> (try field_simp [h2]) <;> ring
    rw [heq] at h
    have h47 := hsmul_inv (inv_ne_zero h2) h
    have h7' := W.sub_mem h47 he4
    have heq7 : (e10n0 4 : Fin 10 → K) + g 3 • e10n0 7 - e10n0 4 = g 3 • e10n0 7 := by abel
    rw [heq7] at h7'; exact hsmul_inv h3 h7'
  have he3 : e10n0 3 ∈ W := by
    have h := W.sub_mem h37 (W.smul_mem (g 2) he7)
    have heq : (e10n0 3 : Fin 10 → K) + g 2 • e10n0 7 - g 2 • e10n0 7 = e10n0 3 := by abel
    rwa [heq] at h
  exact ⟨he3, he4, he5, he7, he8, he9⟩

set_option maxHeartbeats 800000 in
/-- **Complete `kerImgClosure S1N0 R b` Dichotomy when `a 0 = a 1 = a 2 = 0` and `(a 3, a 4, a 5) ≠ 0`:**
1. Off-special (`a 3 * g 3 ≠ a 4 * g 2`, not `alt & a 3 = a 5 = 0`): codim 3 (`perp = {w2V 0, lagW3 0, lagW3 1}`).
2. Special `a 3 * g 3 = a 4 * g 2 ∧ a 5 ≠ 0`: codim 4 (`perp = {w2V 0, lagW3 0, lagW3 1, uCov15N0 g (a 4)}`).
3. Special `a 3 * g 3 = a 4 * g 2 ∧ a 5 = 0 ∧ a 4 ≠ 0`: codim 6 (`perp = {w2V 0, lagW3 0, lagW3 1, u1, u2, u3}`).
4. Alternating `g 1 + g 2 = 0 ∧ g 2 + g 3 = 0 ∧ a 3 = 0 ∧ a 5 = 0 ∧ a 4 ≠ 0`: codim 5 (`perp = {w2V 0, lagW3 0..3}`). -/
theorem kerImgClosure_n0_a012_zero_dichotomy (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha2 : a 2 = 0) (ha_ne : ∃ r : Fin 6, a r ≠ 0) :
    (∀ w : Vertex 4 → K, w top4V = 0 → w (w2V 0) = 0 → w (lagW3 0) = 0 → w (lagW3 1) = 0 →
      w ∈ kerImgClosure S1N0 R b) ∨
    (a 3 * g 3 = a 4 * g 2 ∧ a 5 ≠ 0 ∧
      ∀ w : Vertex 4 → K, w top4V = 0 → w (w2V 0) = 0 → w (lagW3 0) = 0 → w (lagW3 1) = 0 →
        (∑ v : Vertex 4, uCov15N0 g (a 4) v * w v = 0) → w ∈ kerImgClosure S1N0 R b) ∨
    (a 3 * g 3 = a 4 * g 2 ∧ a 5 = 0 ∧ a 4 ≠ 0 ∧
      ∀ w : Vertex 4 → K, w top4V = 0 → w (w2V 0) = 0 → w (lagW3 0) = 0 → w (lagW3 1) = 0 →
        (a 4 / g 3) * w (singV 0) + w (w2V 5) = 0 →
        w (lagW3 2) - g 1 * w (w2V 3) = 0 →
        w (lagW3 3) - g 1 * w (w2V 4) = 0 →
        w ∈ kerImgClosure S1N0 R b) ∨
    (g 1 + g 2 = 0 ∧ g 2 + g 3 = 0 ∧ a 3 = 0 ∧ a 5 = 0 ∧ a 4 ≠ 0 ∧
      ∀ w : Vertex 4 → K, w top4V = 0 → w (w2V 0) = 0 → (∀ q : Fin 4, w (lagW3 q) = 0) →
        w ∈ kerImgClosure S1N0 R b) := by
  have hS2 : (2 : Fin 5) ∈ S1N0 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N0 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N0 := by decide
  have hbot : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0 R b :=
    bot4V_mem_kerImgClosure_n0 (S := S1N0) R b hW23 hS2 hS3 (by decide)
  obtain ⟨hs1_raw, hs2, hs3⟩ := singV_123_mem_kerImgClosure_S1N0 R b hg0 h1 h2 h3 hW23 ha0 ha1 ha2
  let W : Submodule K (Fin 10 → K) :=
    { carrier := {v | embed10 v ∈ kerImgClosure S1N0 R b}
      add_mem' := fun hu hv ↦ by simp only [Set.mem_ofPred_eq, embed10_add]; exact Submodule.add_mem _ hu hv
      zero_mem' := by simp only [Set.mem_ofPred_eq, embed10_zero]; exact Submodule.zero_mem _
      smul_mem' := fun c _ hv ↦ by simp only [Set.mem_ofPred_eq, embed10_smul]; exact Submodule.smul_mem _ c hv }
  have hT : ∀ {v : Fin 10 → K}, v ∈ W → ∀ {i j : Fin 5}, i ∈ S1N0 → j ∈ S1N0 → T10 g i j v ∈ W :=
    fun {_} hv {_ _} hi hj ↦ T10_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hv hi hj hj
  have hvw {u₅ : Vertex 5} {j i : Fin 5} (hi : i ∈ S1N0) (hj : j ∈ S1N0)
      (hwt : Cube.weight u₅ = 2) (huj : u₅ j = false) (hui : u₅ i = false) :
      -vw2Vec g a u₅ j i ∈ W :=
    W.neg_mem (vw2Vec_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hi hj hj hwt huj hui)
  have hsmul_inv {c : K} (hc : c ≠ 0) {v : Fin 10 → K} (hv : c • v ∈ W) : v ∈ W := by
    have := W.smul_mem c⁻¹ hv; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have ha345 : a 3 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0 := by
    rcases ha_ne with ⟨r, hr⟩
    fin_cases r
    · exact absurd ha0 hr
    · exact absurd ha1 hr
    · exact absurd ha2 hr
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hr)
  -- Step 1: `e10n0 1 ∈ W` and `e10n0 2 ∈ W` ALWAYS!
  have he12 : e10n0 1 ∈ W ∧ e10n0 2 ∈ W := by
    have h1_to_2 (h : e10n0 1 ∈ W) : e10n0 2 ∈ W := by
      have h' := W.sub_mem (hT h hS4 hS3) h
      have heq : T10 g 4 3 (e10n0 1) - e10n0 1 = (-(g 1 / g 2)) • e10n0 2 := by
        funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
          (try field_simp [h2]) <;> ring
      rw [heq] at h'; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h1 h2)) h'
    have h2_to_1 (h : e10n0 2 ∈ W) : e10n0 1 ∈ W := by
      have h' := W.sub_mem (hT h hS3 hS2) h
      have heq : T10 g 3 2 (e10n0 2) - e10n0 2 = (-(g 3 / g 1)) • e10n0 1 := by
        funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
          (try field_simp [h1]) <;> ring
      rw [heq] at h'; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h1)) h'
    rcases ha345 with ha3 | ha4 | ha5
    · have hs := hvw (u₅ := ![false, true, false, false, true]) (j := 2) (i := 3)
        hS3 hS2 (by decide) (by decide) (by decide)
      have hsp2 := w3Spill_eq_lookup_n0 a ![false, true, false, false, true] 2 ![some 3, none, some 1, none] (by decide)
      have hsp3 := w3Spill_eq_lookup_n0 a ![false, true, false, false, true] 3 ![some 3, none, some 1, none] (by decide)
      have heq : -vw2Vec g a ![false, true, false, false, true] 2 3 = (a 3 / g 1) • e10n0 1 := by
        unfold vw2Vec; rw [hsp2, hsp3]
        funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, ha1] <;>
          (try field_simp [h1]) <;> ring
      rw [heq] at hs; have he1 := hsmul_inv (div_ne_zero ha3 h1) hs; exact ⟨he1, h1_to_2 he1⟩
    · have hs := hvw (u₅ := ![false, true, false, true, false]) (j := 2) (i := 4)
        hS4 hS2 (by decide) (by decide) (by decide)
      have hsp2 := w3Spill_eq_lookup_n0 a ![false, true, false, true, false] 2 ![some 4, none, none, some 1] (by decide)
      have hsp4 := w3Spill_eq_lookup_n0 a ![false, true, false, true, false] 4 ![some 4, none, some 2, none] (by decide)
      have heq : -vw2Vec g a ![false, true, false, true, false] 2 4 = (a 4 / g 1) • e10n0 1 := by
        unfold vw2Vec; rw [hsp2, hsp4]
        funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, ha1, ha2] <;>
          (try field_simp [h1]) <;> ring
      rw [heq] at hs; have he1 := hsmul_inv (div_ne_zero ha4 h1) hs; exact ⟨he1, h1_to_2 he1⟩
    · have hs := hvw (u₅ := ![false, true, true, false, false]) (j := 3) (i := 4)
        hS4 hS3 (by decide) (by decide) (by decide)
      have hsp3 := w3Spill_eq_lookup_n0 a ![false, true, true, false, false] 3 ![some 5, none, none, some 2] (by decide)
      have hsp4 := w3Spill_eq_lookup_n0 a ![false, true, true, false, false] 4 ![some 5, none, none, some 2] (by decide)
      have heq : -vw2Vec g a ![false, true, true, false, false] 3 4 = (a 5 / g 2) • e10n0 2 := by
        unfold vw2Vec; rw [hsp3, hsp4]
        funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, ha2] <;>
          (try field_simp [h2]) <;> ring
      rw [heq] at hs; have he2 := hsmul_inv (div_ne_zero ha5 h2) hs; exact ⟨h2_to_1 he2, he2⟩
  have hs1 : (Pi.single (singV 1) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0 R b := by
    have h := (kerImgClosure S1N0 R b).add_mem hs1_raw (W.smul_mem (a 5 / g 2) he12.1)
    rwa [sub_add_cancel] at h
  -- Step 2: The 5 explicit `vw2Vec` seeds on `{3, 4, 5, 8, 9}` + `s0` lift!
  have hu1 : (a 3 / g 1) • e10n0 3 + a 3 • e10n0 8 ∈ W := by
    have hs := hvw (u₅ := ![true, false, false, false, true]) (j := 2) (i := 3)
      hS3 hS2 (by decide) (by decide) (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 2 ![none, some 3, some 3, none] (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 3 ![none, some 3, some 3, none] (by decide)
    have heq : -vw2Vec g a ![true, false, false, false, true] 2 3 = (a 3 / g 1) • e10n0 3 + a 3 • e10n0 8 := by
      unfold vw2Vec; rw [hsp2, hsp3]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h1]) <;> ring
    rwa [heq] at hs
  have hu2 : (a 4 / g 1) • e10n0 3 + (a 3 * g 3 / g 2) • e10n0 8 ∈ W := by
    have hs := hvw (u₅ := ![true, false, false, true, false]) (j := 2) (i := 4)
      hS4 hS2 (by decide) (by decide) (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![true, false, false, true, false] 2 ![none, some 4, none, some 3] (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![true, false, false, true, false] 4 ![none, some 4, some 4, none] (by decide)
    have heq : -vw2Vec g a ![true, false, false, true, false] 2 4 =
        (a 4 / g 1) • e10n0 3 + (a 3 * g 3 / g 2) • e10n0 8 := by
      unfold vw2Vec; rw [hsp2, hsp4]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h1, h2]) <;> ring
    rwa [heq] at hs
  have hu3 : (a 5 / g 2) • (e10n0 4 + g 1 • e10n0 9) ∈ W := by
    have hs := hvw (u₅ := ![true, false, true, false, false]) (j := 3) (i := 4)
      hS4 hS3 (by decide) (by decide) (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![true, false, true, false, false] 3 ![none, some 5, none, some 4] (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![true, false, true, false, false] 4 ![none, some 5, none, some 4] (by decide)
    have heq : -vw2Vec g a ![true, false, true, false, false] 3 4 = (a 5 / g 2) • (e10n0 4 + g 1 • e10n0 9) := by
      unfold vw2Vec; rw [hsp3, hsp4]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2]) <;> ring
    rwa [heq] at hs
  have hu4 : (a 5 / g 2) • (e10n0 5 + g 3 • e10n0 8) ∈ W := by
    have hs := hvw (u₅ := ![true, true, false, false, false]) (j := 2) (i := 3)
      hS3 hS2 (by decide) (by decide) (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![true, true, false, false, false] 2 ![none, none, some 5, some 5] (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![true, true, false, false, false] 3 ![none, none, some 5, some 5] (by decide)
    have heq : -vw2Vec g a ![true, true, false, false, false] 2 3 = (a 5 / g 2) • (e10n0 5 + g 3 • e10n0 8) := by
      unfold vw2Vec; rw [hsp2, hsp3]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2]) <;> ring
    rwa [heq] at hs
  have hu5 : (a 5 / g 2) • (e10n0 5 + g 2 • e10n0 9) ∈ W := by
    have hs := hvw (u₅ := ![true, true, false, false, false]) (j := 3) (i := 4)
      hS4 hS3 (by decide) (by decide) (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![true, true, false, false, false] 3 ![none, none, some 5, some 5] (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![true, true, false, false, false] 4 ![none, none, some 5, some 5] (by decide)
    have heq : -vw2Vec g a ![true, true, false, false, false] 3 4 = (a 5 / g 2) • (e10n0 5 + g 2 • e10n0 9) := by
      unfold vw2Vec; rw [hsp3, hsp4]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2]) <;> ring
    rwa [heq] at hs
  -- `singV 0` lift (`i = 4, j = 3`, `u₅ = ![true, false, false, false, true]`):
  have hs0_lift43 : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) -
      embed10 ((a 3 / g 2) • e10n0 4 + (a 3 / g 2) • e10n0 5 +
        (a 3 * g 1 / g 2) • e10n0 9) ∈ kerImgClosure S1N0 R b := by
    have hw := w1Lift_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hS4 hS3 hS3 0 (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 3 ![none, some 3, some 3, none] (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 4 ![none, some 3, some 3, some 3] (by decide)
    have heq : vw2Vec g a (Fin.insertNth (4 : Fin 5) true (singV 0)) 3 4 =
        -((a 3 / g 2) • e10n0 4 + (a 3 / g 2) • e10n0 5 + (a 3 * g 1 / g 2) • e10n0 9) := by
      have hu : (Fin.insertNth (4 : Fin 5) true (singV 0) : Vertex 5) = ![true, false, false, false, true] := by decide
      rw [hu]; unfold vw2Vec; rw [hsp3, hsp4]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2]) <;> ring
    rw [heq, embed10_neg, ← sub_eq_add_neg] at hw; exact hw
  -- Helper: if all `{1, 2, 3, 4, 5, 8, 9} ⊆ W`, finish Case 1 (codim 3)!
  have hfinish_codim3 (h3' : e10n0 3 ∈ W) (h4' : e10n0 4 ∈ W) (h5' : e10n0 5 ∈ W)
      (h8' : e10n0 8 ∈ W) (h9' : e10n0 9 ∈ W) :
      ∀ w : Vertex 4 → K, w top4V = 0 → w (w2V 0) = 0 → w (lagW3 0) = 0 → w (lagW3 1) = 0 →
        w ∈ kerImgClosure S1N0 R b := by
    have hs0 : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0 R b := by
      have hsub : embed10 ((a 3 / g 2) • e10n0 4 + (a 3 / g 2) • e10n0 5 +
          (a 3 * g 1 / g 2) • e10n0 9) ∈ kerImgClosure S1N0 R b :=
        W.add_mem (W.add_mem (W.smul_mem _ h4') (W.smul_mem _ h5')) (W.smul_mem _ h9')
      have := (kerImgClosure S1N0 R b).add_mem hs0_lift43 hsub
      rwa [sub_add_cancel] at this
    intro w htop hw0 hg0' hg1'
    rw [decomp_v4_off_top_n0 w htop]
    refine (kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).add_mem
      ((kerImgClosure S1N0 R b).smul_mem _ hbot) ?_) ?_
    · rw [Fin.sum_univ_four]
      exact (kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).add_mem
        ((kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).smul_mem _ hs0)
          ((kerImgClosure S1N0 R b).smul_mem _ hs1))
        ((kerImgClosure S1N0 R b).smul_mem _ hs2))
        ((kerImgClosure S1N0 R b).smul_mem _ hs3)
    · have hvec : (fun k : Fin 10 ↦ w (w23V k)) =
          w (w23V 1) • e10n0 1 + w (w23V 2) • e10n0 2 + w (w23V 3) • e10n0 3 +
          w (w23V 4) • e10n0 4 + w (w23V 5) • e10n0 5 + w (w23V 8) • e10n0 8 +
          w (w23V 9) • e10n0 9 := by
        funext k; fin_cases k <;> simp [e10n0, w23V, hw0, hg0', hg1']
      change (fun k : Fin 10 ↦ w (w23V k)) ∈ W
      rw [hvec]
      exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem
        (W.smul_mem _ he12.1) (W.smul_mem _ he12.2)) (W.smul_mem _ h3')) (W.smul_mem _ h4'))
        (W.smul_mem _ h5')) (W.smul_mem _ h8')) (W.smul_mem _ h9')
  -- Now split on `a 3 * g 3 = a 4 * g 2`!
  by_cases ha34 : a 3 * g 3 = a 4 * g 2
  · -- Special locus `a 3 * g 3 = a 4 * g 2`!
    by_cases ha5 : a 5 ≠ 0
    · -- Case 2: `a 5 ≠ 0` → `b3, b4, b5, b5' ∈ W`, codim 4 (`uCov15N0`)!
      right; left; refine ⟨ha34, ha5, ?_⟩
      let b3 : Fin 10 → K := e10n0 3 + g 1 • e10n0 8
      let b4 : Fin 10 → K := e10n0 4 + g 1 • e10n0 9
      let b5 : Fin 10 → K := e10n0 5 + g 3 • e10n0 8
      let b5p : Fin 10 → K := e10n0 5 + g 2 • e10n0 9
      have hb4 : b4 ∈ W := hsmul_inv (div_ne_zero ha5 h2) hu3
      have hb5 : b5 ∈ W := hsmul_inv (div_ne_zero ha5 h2) hu4
      have hb5p : b5p ∈ W := hsmul_inv (div_ne_zero ha5 h2) hu5
      have hb3 : b3 ∈ W := by
        have h := W.sub_mem (hT hb4 hS3 hS2) hb4
        have heq : T10 g 3 2 b4 - b4 = (-(g 3 / g 1)) • b3 := by
          funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b4, b3, e10n0, hg0] <;>
            (try field_simp [h1, h2]) <;> ring
        rw [heq] at h; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h1)) h
      -- From `hs0_lift43`: `Pi.single (singV 0) 1 - (a 3 / g 2) • embed10 (b4 + e10n0 5)`!
      -- Wait: `e10n0 5 = b5p - g 2 • e10n0 9`, so `Pi.single (singV 0) 1 + (a 3) • embed10 (e10n0 9)` ∈ KIC!
      have hs0_adj : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) +
          (a 3) • embed10 (e10n0 9) ∈ kerImgClosure S1N0 R b := by
        have hcomb : (a 3 / g 2) • b4 + (a 3 / g 2) • b5p ∈ W :=
          W.add_mem (W.smul_mem _ hb4) (W.smul_mem _ hb5p)
        have hsum := (kerImgClosure S1N0 R b).add_mem hs0_lift43 hcomb
        have heq : ((Pi.single (singV 0) (1 : K) : Vertex 4 → K) -
            embed10 ((a 3 / g 2) • e10n0 4 + (a 3 / g 2) • e10n0 5 + (a 3 * g 1 / g 2) • e10n0 9)) +
            embed10 ((a 3 / g 2) • b4 + (a 3 / g 2) • b5p) =
            (Pi.single (singV 0) (1 : K) : Vertex 4 → K) + a 3 • embed10 (e10n0 9) := by
          rw [sub_add_eq_add_sub, add_sub_assoc, ← embed10_sub, ← embed10_smul]
          congr 1; congr 1
          funext k; fin_cases k <;> simp [b4, b5p, e10n0] <;> (try field_simp [h2]) <;> ring
        rwa [heq] at hsum
      intro w htop hw0 hg0' hg1' hcov
      have hcov_exp : -(a 4 * g 2) * w (singV 0) + -(g 1 * g 2) * w (w2V 3) +
          -(g 1 * g 3) * w (w2V 4) + -(g 2 * g 3) * w (w2V 5) +
          g 2 * w (lagW3 2) + g 3 * w (lagW3 3) = 0 := by
        rw [uCov15N0_sum_eq] at hcov; exact hcov
      have h9_eq : g 3 * (w (lagW3 3) - a 3 * w (singV 0)) =
          g 1 * g 2 * w (w2V 3) + g 1 * g 3 * w (w2V 4) + g 2 * g 3 * w (w2V 5) - g 2 * w (lagW3 2) := by
        linear_combination hcov_exp - w (singV 0) * ha34
      have hdecomp : w = w bot4V • (Pi.single bot4V (1 : K) : Vertex 4 → K) +
          w (singV 0) • ((Pi.single (singV 0) (1 : K) : Vertex 4 → K) + a 3 • embed10 (e10n0 9)) +
          w (singV 1) • (Pi.single (singV 1) (1 : K) : Vertex 4 → K) +
          w (singV 2) • (Pi.single (singV 2) (1 : K) : Vertex 4 → K) +
          w (singV 3) • (Pi.single (singV 3) (1 : K) : Vertex 4 → K) +
          embed10 (w (w2V 1) • e10n0 1 + w (w2V 2) • e10n0 2 + w (w2V 3) • b3 +
            w (w2V 4) • b4 + ((w (lagW3 2) - g 1 * w (w2V 3)) / g 3) • b5 +
            (w (w2V 5) - (w (lagW3 2) - g 1 * w (w2V 3)) / g 3) • b5p) := by
        conv_lhs => rw [decomp_v4_off_top_n0 w htop, Fin.sum_univ_four]
        simp only [smul_add, smul_smul, ← embed10_smul]
        have hrem : embed10 (fun k : Fin 10 ↦ w (w23V k)) =
            embed10 ((w (singV 0) * a 3) • e10n0 9) +
            embed10 (w (w2V 1) • e10n0 1 + w (w2V 2) • e10n0 2 + w (w2V 3) • b3 +
              w (w2V 4) • b4 + ((w (lagW3 2) - g 1 * w (w2V 3)) / g 3) • b5 +
              (w (w2V 5) - (w (lagW3 2) - g 1 * w (w2V 3)) / g 3) • b5p) := by
          rw [← embed10_add]; congr 1
          funext k; fin_cases k
          · simp [e10n0, b3, b4, b5, b5p, w23V, hw0]
          · simp [e10n0, b3, b4, b5, b5p, w23V]
          · simp [e10n0, b3, b4, b5, b5p, w23V]
          · simp [e10n0, b3, b4, b5, b5p, w23V]
          · simp [e10n0, b3, b4, b5, b5p, w23V]
          · simp [e10n0, b3, b4, b5, b5p, w23V]
          · simp [e10n0, b3, b4, b5, b5p, w23V, hg0']
          · simp [e10n0, b3, b4, b5, b5p, w23V, hg1']
          · simp [e10n0, b3, b4, b5, b5p, w23V]; field_simp [h3]; ring
          · simp [e10n0, b3, b4, b5, b5p, w23V]
            apply mul_left_cancel₀ h3
            have := h9_eq
            field_simp [h3] at this ⊢; linear_combination this
        rw [hrem]; funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdecomp]
      refine (kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).add_mem
        ((kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).add_mem
          ((kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).smul_mem _ hbot)
            ((kerImgClosure S1N0 R b).smul_mem _ hs0_adj))
          ((kerImgClosure S1N0 R b).smul_mem _ hs1))
        ((kerImgClosure S1N0 R b).smul_mem _ hs2))
        ((kerImgClosure S1N0 R b).smul_mem _ hs3)) ?_
      exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem
        (W.smul_mem _ he12.1) (W.smul_mem _ he12.2)) (W.smul_mem _ hb3)) (W.smul_mem _ hb4))
        (W.smul_mem _ hb5)) (W.smul_mem _ hb5p)
    · -- Case 3: `a 5 = 0 ∧ a 3 * g 3 = a 4 * g 2` → `a 4 ≠ 0` and codim 6!
      push Not at ha5
      have ha4 : a 4 ≠ 0 := by
        rcases ha345 with ha3 | ha4 | h5'
        · intro h40; rw [h40, zero_mul] at ha34; exact mul_ne_zero ha3 h3 ha34
        · exact ha4
        · exact absurd ha5 h5'
      have ha3 : a 3 ≠ 0 := fun h30 ↦ by rw [h30, zero_mul] at ha34; exact mul_ne_zero ha4 h2 ha34.symm
      right; right; left; refine ⟨ha34, ha5, ha4, ?_⟩
      let b3 : Fin 10 → K := e10n0 3 + g 1 • e10n0 8
      let b4 : Fin 10 → K := e10n0 4 + g 1 • e10n0 9
      have hb3 : b3 ∈ W := by
        have heq : (a 3 / g 1) • e10n0 3 + a 3 • e10n0 8 = (a 3 / g 1) • b3 := by
          funext k; fin_cases k <;> simp [b3, e10n0] <;> (try field_simp [h1]) <;> ring
        rw [heq] at hu1; exact hsmul_inv (div_ne_zero ha3 h1) hu1
      have hb4 : b4 ∈ W := by
        have h := W.sub_mem (hT hb3 hS4 hS3) hb3
        have heq : T10 g 4 3 b3 - b3 = (-(g 1 / g 2)) • b4 := by
          funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b3, b4, e10n0, hg0] <;>
            (try field_simp [h2]) <;> ring
        rw [heq] at h; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h1 h2)) h
      have hs0_adj : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) -
          (a 3 / g 2) • embed10 (e10n0 5) ∈ kerImgClosure S1N0 R b := by
        have hsum := (kerImgClosure S1N0 R b).add_mem hs0_lift43 (W.smul_mem (a 3 / g 2) hb4)
        have heq : ((Pi.single (singV 0) (1 : K) : Vertex 4 → K) -
            embed10 ((a 3 / g 2) • e10n0 4 + (a 3 / g 2) • e10n0 5 + (a 3 * g 1 / g 2) • e10n0 9)) +
            embed10 ((a 3 / g 2) • b4) =
            (Pi.single (singV 0) (1 : K) : Vertex 4 → K) - (a 3 / g 2) • embed10 (e10n0 5) := by
          rw [sub_add_eq_add_sub, add_sub_assoc, ← embed10_sub, ← embed10_smul,
            sub_eq_add_neg (Pi.single (singV 0) (1 : K) : Vertex 4 → K), ← embed10_neg]
          congr 1; congr 1
          funext k; fin_cases k <;> simp [b4, e10n0] <;> (try field_simp [h2]) <;> ring
        rwa [heq] at hsum
      intro w htop hw0 hg0' hg1' hu1_eq hu2_eq hu3_eq
      have hdecomp : w = w bot4V • (Pi.single bot4V (1 : K) : Vertex 4 → K) +
          w (singV 0) • ((Pi.single (singV 0) (1 : K) : Vertex 4 → K) - (a 3 / g 2) • embed10 (e10n0 5)) +
          w (singV 1) • (Pi.single (singV 1) (1 : K) : Vertex 4 → K) +
          w (singV 2) • (Pi.single (singV 2) (1 : K) : Vertex 4 → K) +
          w (singV 3) • (Pi.single (singV 3) (1 : K) : Vertex 4 → K) +
          embed10 (w (w2V 1) • e10n0 1 + w (w2V 2) • e10n0 2 + w (w2V 3) • b3 + w (w2V 4) • b4) := by
        conv_lhs => rw [decomp_v4_off_top_n0 w htop, Fin.sum_univ_four]
        simp only [smul_sub, smul_smul, ← embed10_smul]
        have hrem : embed10 (fun k : Fin 10 ↦ w (w23V k)) =
            -(embed10 ((w (singV 0) * (a 3 / g 2)) • e10n0 5)) +
            embed10 (w (w2V 1) • e10n0 1 + w (w2V 2) • e10n0 2 + w (w2V 3) • b3 + w (w2V 4) • b4) := by
          rw [← embed10_neg, ← embed10_add]
          congr 1; funext k; fin_cases k
          · simp [e10n0, b3, b4, w23V, hw0]
          · simp [e10n0, b3, b4, w23V]
          · simp [e10n0, b3, b4, w23V]
          · simp [e10n0, b3, b4, w23V]
          · simp [e10n0, b3, b4, w23V]
          · simp [e10n0, b3, b4, w23V]
            have hrel : a 3 / g 2 = a 4 / g 3 := by rw [div_eq_div_iff h2 h3]; exact ha34
            rw [hrel]; linear_combination hu1_eq
          · simp [e10n0, b3, b4, w23V, hg0']
          · simp [e10n0, b3, b4, w23V, hg1']
          · simp [e10n0, b3, b4, w23V]; linear_combination hu2_eq
          · simp [e10n0, b3, b4, w23V]; linear_combination hu3_eq
        rw [hrem]; funext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdecomp]
      refine (kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).add_mem
        ((kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).add_mem
          ((kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).smul_mem _ hbot)
            ((kerImgClosure S1N0 R b).smul_mem _ hs0_adj))
          ((kerImgClosure S1N0 R b).smul_mem _ hs1))
        ((kerImgClosure S1N0 R b).smul_mem _ hs2))
        ((kerImgClosure S1N0 R b).smul_mem _ hs3)) ?_
      exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ he12.1) (W.smul_mem _ he12.2))
        (W.smul_mem _ hb3)) (W.smul_mem _ hb4)
  · -- Off-special `a 3 * g 3 ≠ a 4 * g 2` → `e10n0 3 ∈ W` in ONE LINE!
    have he3 : e10n0 3 ∈ W := by
      have h := W.sub_mem (W.smul_mem (g 3) hu1) (W.smul_mem (g 2) hu2)
      have heq : g 3 • ((a 3 / g 1) • (e10n0 3 : Fin 10 → K) + a 3 • e10n0 8) -
          g 2 • ((a 4 / g 1) • (e10n0 3 : Fin 10 → K) + (a 3 * g 3 / g 2) • e10n0 8) =
          ((a 3 * g 3 - a 4 * g 2) / g 1) • e10n0 3 := by
        funext k; fin_cases k <;> simp [e10n0] <;> (try field_simp [h1, h2]) <;> ring
      rw [heq] at h; exact hsmul_inv (div_ne_zero (sub_ne_zero.mpr ha34) h1) h
    by_cases hg12 : g 1 + g 2 ≠ 0
    · have he8 : e10n0 8 ∈ W := by
        have h := W.add_mem (hT he3 hS3 hS2) (W.smul_mem (g 2 / g 1) he3)
        have heq : T10 g 3 2 (e10n0 3) + (g 2 / g 1) • e10n0 3 = (-(g 1 + g 2)) • e10n0 8 := by
          funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
            (try field_simp [h1]) <;> ring
        rw [heq] at h; exact hsmul_inv (neg_ne_zero.mpr hg12) h
      obtain ⟨h3', h4', h5', h8', h9'⟩ := all_34589_of_e3_e8_n0 hg0 h1 h2 h3 hT he3 he8
      exact Or.inl (hfinish_codim3 h3' h4' h5' h8' h9')
    · push Not at hg12
      have hg2_eq : g 2 = -g 1 := eq_neg_of_add_eq_zero_right hg12
      have he45 : e10n0 4 + e10n0 5 ∈ W := by
        have h := W.sub_mem (hT he3 hS4 hS3) he3
        have heq : T10 g 4 3 (e10n0 3) - e10n0 3 = e10n0 4 + e10n0 5 := by
          funext k; fin_cases k <;>
            (simp [T10, A10Mat, A10MatInv, e10n0, hg0, hg2_eq, h1]; try (field_simp [h1, neg_ne_zero.mpr h1]; ring))
        rwa [heq] at h
      have he4 : e10n0 4 ∈ W := by
        have h := W.sub_mem (hT he45 hS2 hS3) (W.smul_mem (g 3 / g 1) he3)
        have heq : T10 g 2 3 (e10n0 4 + e10n0 5) - (g 3 / g 1) • e10n0 3 = e10n0 4 := by
          funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, hg2_eq] <;>
            (try field_simp [h1, h3, neg_ne_zero.mpr h1]) <;> ring
        rwa [heq] at h
      have he5 : e10n0 5 ∈ W := by
        have h := W.sub_mem he45 he4
        have heq : (e10n0 4 : Fin 10 → K) + e10n0 5 - e10n0 4 = e10n0 5 := by abel
        rwa [heq] at h
      by_cases hg23 : g 2 + g 3 ≠ 0
      · have he8 : e10n0 8 ∈ W := by
          have h := W.add_mem (hT he5 hS3 hS2) (W.smul_mem (g 3 / g 2) he5)
          have heq : T10 g 3 2 (e10n0 5) + (g 3 / g 2) • e10n0 5 =
              (-(g 3 * (g 2 + g 3) / g 2)) • e10n0 8 := by
            funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
              (try field_simp [h2]) <;> ring
          rw [heq] at h
          exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero h3 hg23) h2)) h
        obtain ⟨h3', h4', h5', h8', h9'⟩ := all_34589_of_e3_e8_n0 hg0 h1 h2 h3 hT he3 he8
        exact Or.inl (hfinish_codim3 h3' h4' h5' h8' h9')
      · push Not at hg23
        by_cases ha3 : a 3 ≠ 0
        · have he8 : e10n0 8 ∈ W := by
            have h := W.sub_mem hu1 (W.smul_mem (a 3 / g 1) he3)
            have heq : (a 3 / g 1) • (e10n0 3 : Fin 10 → K) + a 3 • e10n0 8 - (a 3 / g 1) • e10n0 3 = a 3 • e10n0 8 := by abel
            rw [heq] at h; exact hsmul_inv ha3 h
          obtain ⟨h3', h4', h5', h8', h9'⟩ := all_34589_of_e3_e8_n0 hg0 h1 h2 h3 hT he3 he8
          exact Or.inl (hfinish_codim3 h3' h4' h5' h8' h9')
        · push Not at ha3
          by_cases ha5 : a 5 ≠ 0
          · have hb5 := hsmul_inv (div_ne_zero ha5 h2) hu4
            have he8 : e10n0 8 ∈ W := by
              have h := W.sub_mem hb5 he5
              have heq : (e10n0 5 : Fin 10 → K) + g 3 • e10n0 8 - e10n0 5 = g 3 • e10n0 8 := by abel
              rw [heq] at h; exact hsmul_inv h3 h
            obtain ⟨h3', h4', h5', h8', h9'⟩ := all_34589_of_e3_e8_n0 hg0 h1 h2 h3 hT he3 he8
            exact Or.inl (hfinish_codim3 h3' h4' h5' h8' h9')
          · push Not at ha5
            have ha4 : a 4 ≠ 0 := by
              rcases ha345 with h3' | h4' | h5'
              · exact absurd ha3 h3'
              · exact h4'
              · exact absurd ha5 h5'
            -- Case 4 (`alt`, `a 3 = a 5 = 0, a 4 ≠ 0`): `singV 0 ∈ KIC` from `hs0_lift43` (`a 3 = 0`)!
            right; right; right
            refine ⟨hg12, hg23, ha3, ha5, ha4, ?_⟩
            have hs0 : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0 R b := by
              simp only [ha3, zero_div, zero_mul, zero_smul, add_zero, embed10_zero, sub_zero] at hs0_lift43
              exact hs0_lift43
            intro w htop hw0 hg_all
            rw [decomp_v4_off_top_n0 w htop, Fin.sum_univ_four]
            refine (kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).add_mem
              ((kerImgClosure S1N0 R b).smul_mem _ hbot)
              ((kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).add_mem
                ((kerImgClosure S1N0 R b).add_mem ((kerImgClosure S1N0 R b).smul_mem _ hs0)
                  ((kerImgClosure S1N0 R b).smul_mem _ hs1))
                ((kerImgClosure S1N0 R b).smul_mem _ hs2))
                ((kerImgClosure S1N0 R b).smul_mem _ hs3))) ?_
            have hvec : (fun k : Fin 10 ↦ w (w23V k)) =
                w (w23V 1) • e10n0 1 + w (w23V 2) • e10n0 2 + w (w23V 3) • e10n0 3 +
                w (w23V 4) • e10n0 4 + w (w23V 5) • e10n0 5 := by
              funext k; fin_cases k <;> simp [e10n0, w23V, hw0, hg_all 0, hg_all 1, hg_all 2, hg_all 3]
            change (fun k : Fin 10 ↦ w (w23V k)) ∈ W
            rw [hvec]
            exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ he12.1) (W.smul_mem _ he12.2))
              (W.smul_mem _ he3)) (W.smul_mem _ he4)) (W.smul_mem _ he5)

/-- Helper: from `e10n0 9 ∈ W` inside ANY `T10`-closed submodule `W` on `S1N0_1 = {1, 2, 3, 4}`,
`e10n0 8 ∈ W` (and hence all six `{3, 4, 5, 7, 8, 9} ⊆ W`!). -/
private theorem e8_of_e9_S1N0_1 {g : Fin 4 → K}
    (hg0 : g 0 = 0) (_h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {W : Submodule K (Fin 10 → K)}
    (hT : ∀ {v : Fin 10 → K}, v ∈ W → ∀ {i j : Fin 5}, i ∈ S1N0_1 → j ∈ S1N0 → T10 g i j v ∈ W)
    (he9 : e10n0 9 ∈ W) : e10n0 8 ∈ W := by
  have hS1 : (1 : Fin 5) ∈ S1N0_1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N0 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N0 := by decide
  have hS4' : (4 : Fin 5) ∈ S1N0_1 := by decide
  have hsmul_inv {c : K} (hc : c ≠ 0) {v : Fin 10 → K} (hv : c • v ∈ W) : v ∈ W := by
    have := W.smul_mem c⁻¹ hv; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hb5 : e10n0 5 + g 3 • e10n0 8 ∈ W := by
    have h := W.sub_mem (hT he9 hS1 hS4) he9
    have heq : T10 g 1 4 (e10n0 9) - e10n0 9 = (g 3)⁻¹ • (e10n0 5 + g 3 • e10n0 8) := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h3]); ring
    rw [heq] at h; exact hsmul_inv (inv_ne_zero h3) h
  have hb5p : e10n0 5 + g 2 • e10n0 9 ∈ W := by
    have h := W.sub_mem (hT hb5 hS4' hS3) hb5
    have heq : T10 g 4 3 (e10n0 5 + g 3 • e10n0 8) - (e10n0 5 + g 3 • e10n0 8) =
        (-1 : K) • (e10n0 5 + g 2 • e10n0 9) := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0]; field_simp [h2]
    rw [heq] at h; exact hsmul_inv (neg_ne_zero.mpr one_ne_zero) h
  have he5 : e10n0 5 ∈ W := by
    have h := W.sub_mem hb5p (W.smul_mem (g 2) he9)
    have heq : (e10n0 5 : Fin 10 → K) + g 2 • e10n0 9 - g 2 • e10n0 9 = e10n0 5 := by abel
    rwa [heq] at h
  have h8' := W.sub_mem hb5 he5
  have heq8 : (e10n0 5 : Fin 10 → K) + g 3 • e10n0 8 - e10n0 5 = g 3 • e10n0 8 := by abel
  rw [heq8] at h8'; exact hsmul_inv h3 h8'

set_option maxHeartbeats 1200000 in
/-- **Complete `kerImgClosure S1N0_1 R b` Dichotomy when `a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0`:**
1. Generic / off 2-parameter locus: codim 1 (`perp = {lagW3 0}`).
2. 2-parameter locus `(lam, mu)` (`lam ≠ 0, mu ≠ 0`): codim 2 (`perp = {lagW3 0, uCov15N0_2param g lam mu}`).
3. Proportional `(lam, 0)` (`lam ≠ 0, a 3 = a 4 = a 5 = 0`): codim 7 (`perp = {lagW3 0..3, lam•s3+w3, lam•s2+w4, lam•s1+w5}`).
4. Alternating `g 1 + g 2 = 0 ∧ g 2 + g 3 = 0 ∧ a 0 = lam*g 1 ∧ a 1 = lam*g 2 ∧ a 2 = lam*g 3 ∧ a 3 = 0 ∧ a 5 = 0 ∧ a 4 ≠ 0`:
   codim 4 (`perp = {lagW3 0..3}`). -/
theorem kerImgClosure_n0_a012_ne_zero_dichotomy (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha012 : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) :
    (∀ w : Vertex 4 → K, w top4V = 0 → w (lagW3 0) = 0 → w ∈ kerImgClosure S1N0_1 R b) ∨
    (∃ lam mu : K, lam ≠ 0 ∧ mu ≠ 0 ∧
      a = ![lam * g 1, lam * g 2, lam * g 3, mu * g 1 * g 2, mu * g 1 * g 3, mu * g 2 * g 3] ∧
      ∀ w : Vertex 4 → K, w top4V = 0 → w (lagW3 0) = 0 →
        (∑ v : Vertex 4, uCov15N0_2param g lam mu v * w v = 0) → w ∈ kerImgClosure S1N0_1 R b) ∨
    (∃ lam : K, lam ≠ 0 ∧
      a = ![lam * g 1, lam * g 2, lam * g 3, 0, 0, 0] ∧
      ∀ w : Vertex 4 → K, w top4V = 0 → (∀ q : Fin 4, w (lagW3 q) = 0) →
        lam * w (singV 3) + w (w2V 3) = 0 →
        lam * w (singV 2) + w (w2V 4) = 0 →
        lam * w (singV 1) + w (w2V 5) = 0 →
        w ∈ kerImgClosure S1N0_1 R b) ∨
    (g 1 + g 2 = 0 ∧ g 2 + g 3 = 0 ∧ a 3 = 0 ∧ a 5 = 0 ∧ a 4 ≠ 0 ∧
      ∀ w : Vertex 4 → K, w top4V = 0 → (∀ q : Fin 4, w (lagW3 q) = 0) →
        w ∈ kerImgClosure S1N0_1 R b) := by
  have hS1 : (1 : Fin 5) ∈ S1N0_1 := by decide
  have hS2 : (2 : Fin 5) ∈ S1N0_1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N0_1 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N0_1 := by decide
  have hN2 : (2 : Fin 5) ∈ S1N0 := by decide
  have hN3 : (3 : Fin 5) ∈ S1N0 := by decide
  have hN4 : (4 : Fin 5) ∈ S1N0 := by decide
  have hbot : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b :=
    bot4V_mem_kerImgClosure_n0 (S := S1N0_1) R b hW23 hS2 hS3 (by decide)
  let W : Submodule K (Fin 10 → K) :=
    { carrier := {v | embed10 v ∈ kerImgClosure S1N0_1 R b}
      add_mem' := fun hu hv ↦ by simp only [Set.mem_ofPred_eq, embed10_add]; exact Submodule.add_mem _ hu hv
      zero_mem' := by simp only [Set.mem_ofPred_eq, embed10_zero]; exact Submodule.zero_mem _
      smul_mem' := fun c _ hv ↦ by simp only [Set.mem_ofPred_eq, embed10_smul]; exact Submodule.smul_mem _ c hv }
  have hT : ∀ {v : Fin 10 → K}, v ∈ W → ∀ {i j : Fin 5}, i ∈ S1N0_1 → j ∈ S1N0 → T10 g i j v ∈ W :=
    fun {_} hv {_ _} hi hj ↦ T10_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hv hi
      (by rw [mem_S1N0_iff] at hj; rw [mem_S1N0_1_iff]; exact Or.inr hj) hj
  have hvw {u₅ : Vertex 5} {j i : Fin 5} (hi : i ∈ S1N0_1) (hj : j ∈ S1N0)
      (hwt : Cube.weight u₅ = 2) (huj : u₅ j = false) (hui : u₅ i = false) :
      -vw2Vec g a u₅ j i ∈ W :=
    W.neg_mem (vw2Vec_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hi
      (by rw [mem_S1N0_iff] at hj; rw [mem_S1N0_1_iff]; exact Or.inr hj) hj hwt huj hui)
  have hsmul_inv {c : K} (hc : c ≠ 0) {v : Fin 10 → K} (hv : c • v ∈ W) : v ∈ W := by
    have := W.smul_mem c⁻¹ hv; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  -- `e10n0 0 ∈ W` unconditionally via `edgeV 0`: `tau_1(e_{edgeV 0}) = 0`, `tau_2(e_{edgeV 0}) = e10n0 0`!
  have he0 : e10n0 0 ∈ W := by
    have hker : tauUp R b (embedEdge (e10n0 0)) 1 = 0 := by
      rw [tauUp_embedEdge_eq R b a g hW23 (e10n0 0) 1]
      have h0 : A10Mat g 1 (e10n0 0) = 0 := by funext k; fin_cases k <;> simp [A10Mat, e10n0, hg0]
      rw [h0, embed10_zero]
    have hm := kerImgClosure_base_n0 hS2 hS1 hker
    rw [tauUp_embedEdge_eq R b a g hW23 (e10n0 0) 2] at hm
    have h2' : A10Mat g 2 (e10n0 0) = e10n0 0 := by funext k; fin_cases k <;> simp [A10Mat, e10n0, hg0]
    rwa [h2'] at hm
  -- The 4 `w1Lift` vectors (NONE contain `e10n0 6`!):
  have hs0_lift : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) -
      embed10 ((a 3 / g 2) • e10n0 4 + (a 3 / g 2) • e10n0 5 + (a 3 * g 1 / g 2) • e10n0 9) ∈
        kerImgClosure S1N0_1 R b := by
    have hw := w1Lift_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hS4 hS3 hN3 0 (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 3 ![none, some 3, some 3, none] (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 4 ![none, some 3, some 3, some 3] (by decide)
    have heq : vw2Vec g a (Fin.insertNth (4 : Fin 5) true (singV 0)) 3 4 =
        -((a 3 / g 2) • e10n0 4 + (a 3 / g 2) • e10n0 5 + (a 3 * g 1 / g 2) • e10n0 9) := by
      have hu : (Fin.insertNth (4 : Fin 5) true (singV 0) : Vertex 5) = ![true, false, false, false, true] := by decide
      rw [hu]; unfold vw2Vec; rw [hsp3, hsp4]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2]) <;> ring
    rw [heq, embed10_neg, ← sub_eq_add_neg] at hw; exact hw
  have hs1_lift : (Pi.single (singV 1) (1 : K) : Vertex 4 → K) -
      embed10 ((a 5 / g 2) • e10n0 1 + (a 2 / g 3) • e10n0 5) ∈ kerImgClosure S1N0_1 R b := by
    have hw := w1Lift_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hS2 hS3 hN3 1 (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![false, true, true, false, false] 2 ![some 5, none, some 2, some 2] (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![false, true, true, false, false] 3 ![some 5, none, none, some 2] (by decide)
    have heq : vw2Vec g a (Fin.insertNth (2 : Fin 5) true (singV 1)) 3 2 =
        -((a 5 / g 2) • e10n0 1 + (a 2 / g 3) • e10n0 5) := by
      have hu : (Fin.insertNth (2 : Fin 5) true (singV 1) : Vertex 5) = ![false, true, true, false, false] := by decide
      rw [hu]; unfold vw2Vec; rw [hsp2, hsp3]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2, h3]) <;> ring
    rw [heq, embed10_neg, ← sub_eq_add_neg] at hw; exact hw
  have hs2_lift : (Pi.single (singV 2) (1 : K) : Vertex 4 → K) -
      embed10 ((a 1 / g 2) • e10n0 2 + (a 1 / g 2) • e10n0 4 +
        ((a 1 * g 1 - a 0 * g 2) / g 2) • e10n0 9) ∈ kerImgClosure S1N0_1 R b := by
    have hw := w1Lift_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hS4 hS3 hN3 2 (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![false, false, true, false, true] 3 ![some 1, some 1, none, none] (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![false, false, true, false, true] 4 ![some 1, some 1, none, some 0] (by decide)
    have heq : vw2Vec g a (Fin.insertNth (4 : Fin 5) true (singV 2)) 3 4 =
        -((a 1 / g 2) • e10n0 2 + (a 1 / g 2) • e10n0 4 + ((a 1 * g 1 - a 0 * g 2) / g 2) • e10n0 9) := by
      have hu : (Fin.insertNth (4 : Fin 5) true (singV 2) : Vertex 5) = ![false, false, true, false, true] := by decide
      rw [hu]; unfold vw2Vec; rw [hsp3, hsp4]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2]) <;> ring
    rw [heq, embed10_neg, ← sub_eq_add_neg] at hw; exact hw
  have hs3_lift : (Pi.single (singV 3) (1 : K) : Vertex 4 → K) -
      embed10 ((a 0 / g 1) • e10n0 1 + (a 0 / g 1) • e10n0 3) ∈ kerImgClosure S1N0_1 R b := by
    have hw := w1Lift_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hS3 hS2 hN2 3 (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![false, false, false, true, true] 2 ![some 0, some 0, none, none] (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![false, false, false, true, true] 3 ![some 0, some 0, some 0, none] (by decide)
    have heq : vw2Vec g a (Fin.insertNth (3 : Fin 5) true (singV 3)) 2 3 =
        -((a 0 / g 1) • e10n0 1 + (a 0 / g 1) • e10n0 3) := by
      have hu : (Fin.insertNth (3 : Fin 5) true (singV 3) : Vertex 5) = ![false, false, false, true, true] := by decide
      rw [hu]; unfold vw2Vec; rw [hsp2, hsp3]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h1]) <;> ring
    rw [heq, embed10_neg, ← sub_eq_add_neg] at hw; exact hw
  -- Helper: `{e10n0 1, e10n0 2, e10n0 8} ⊆ W` → full codim 1 (`perp = {lagW3 0}`)!
  have hfinish_codim1 (he1 : e10n0 1 ∈ W) (he2 : e10n0 2 ∈ W) (he8 : e10n0 8 ∈ W) :
      ∀ w : Vertex 4 → K, w top4V = 0 → w (lagW3 0) = 0 → w ∈ kerImgClosure S1N0_1 R b := by
    obtain ⟨he3, he4, he5, he7, _, he9⟩ := all_345789_of_e8_S1N0_1 hg0 h1 h2 h3 hT he8
    have hs0 : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b := by
      have h := (kerImgClosure S1N0_1 R b).add_mem hs0_lift
        (W.add_mem (W.add_mem (W.smul_mem (a 3 / g 2) he4) (W.smul_mem (a 3 / g 2) he5))
          (W.smul_mem (a 3 * g 1 / g 2) he9))
      rwa [sub_add_cancel] at h
    have hs1 : (Pi.single (singV 1) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b := by
      have h := (kerImgClosure S1N0_1 R b).add_mem hs1_lift
        (W.add_mem (W.smul_mem (a 5 / g 2) he1) (W.smul_mem (a 2 / g 3) he5))
      rwa [sub_add_cancel] at h
    have hs2 : (Pi.single (singV 2) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b := by
      have h := (kerImgClosure S1N0_1 R b).add_mem hs2_lift
        (W.add_mem (W.add_mem (W.smul_mem (a 1 / g 2) he2) (W.smul_mem (a 1 / g 2) he4))
          (W.smul_mem ((a 1 * g 1 - a 0 * g 2) / g 2) he9))
      rwa [sub_add_cancel] at h
    have hs3 : (Pi.single (singV 3) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b := by
      have h := (kerImgClosure S1N0_1 R b).add_mem hs3_lift
        (W.add_mem (W.smul_mem (a 0 / g 1) he1) (W.smul_mem (a 0 / g 1) he3))
      rwa [sub_add_cancel] at h
    intro w htop hg0'
    rw [decomp_v4_off_top_n0 w htop, Fin.sum_univ_four]
    refine (kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).add_mem
      ((kerImgClosure S1N0_1 R b).smul_mem _ hbot)
      ((kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).add_mem
        ((kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).smul_mem _ hs0)
          ((kerImgClosure S1N0_1 R b).smul_mem _ hs1))
        ((kerImgClosure S1N0_1 R b).smul_mem _ hs2))
        ((kerImgClosure S1N0_1 R b).smul_mem _ hs3))) ?_
    have hvec : (fun k : Fin 10 ↦ w (w23V k)) =
        w (w23V 0) • e10n0 0 + w (w23V 1) • e10n0 1 + w (w23V 2) • e10n0 2 +
        w (w23V 3) • e10n0 3 + w (w23V 4) • e10n0 4 + w (w23V 5) • e10n0 5 +
        w (w23V 7) • e10n0 7 + w (w23V 8) • e10n0 8 + w (w23V 9) • e10n0 9 := by
      funext k; fin_cases k <;> simp [e10n0, w23V, hg0']
    change (fun k : Fin 10 ↦ w (w23V k)) ∈ W
    rw [hvec]
    exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem
      (W.smul_mem _ he0) (W.smul_mem _ he1)) (W.smul_mem _ he2)) (W.smul_mem _ he3))
      (W.smul_mem _ he4)) (W.smul_mem _ he5)) (W.smul_mem _ he7)) (W.smul_mem _ he8)) (W.smul_mem _ he9)
  have h1_to_2 (he1 : e10n0 1 ∈ W) : e10n0 2 ∈ W := by
    have h := W.sub_mem (hT he1 hS4 hN3) he1
    have heq : T10 g 4 3 (e10n0 1) - e10n0 1 = (-(g 1 / g 2)) • e10n0 2 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2]) <;> ring
    rw [heq] at h; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h1 h2)) h
  have h2_to_1 (he2 : e10n0 2 ∈ W) : e10n0 1 ∈ W := by
    have h := W.sub_mem (hT he2 hS3 hN2) he2
    have heq : T10 g 3 2 (e10n0 2) - e10n0 2 = (-(g 3 / g 1)) • e10n0 1 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h1]) <;> ring
    rw [heq] at h; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h1)) h
  -- Key `vw2Vec` seeds involving Face 1 (`u₅ = (0,0,1,0,1)` and `(0,0,1,1,0)`):
  have hv1 : (a 1 / g 2) • e10n0 1 + ((a 1 * g 1 - a 0 * g 2) / g 2) • e10n0 8 ∈ W := by
    have hs := hvw (u₅ := ![false, false, true, false, true]) (j := 3) (i := 1)
      hS1 hN3 (by decide) (by decide) (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![false, false, true, false, true] 3 ![some 1, some 1, none, none] (by decide)
    have hsp1 := w3Spill_eq_lookup_n0 a ![false, false, true, false, true] 1 ![some 1, none, some 0, none] (by decide)
    have heq : -vw2Vec g a ![false, false, true, false, true] 3 1 =
        (a 1 / g 2) • e10n0 1 + ((a 1 * g 1 - a 0 * g 2) / g 2) • e10n0 8 := by
      unfold vw2Vec; rw [hsp3, hsp1]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2]) <;> ring
    rwa [heq] at hs
  have hv2 : (a 2 / g 3) • e10n0 2 + ((a 2 * g 1 - a 0 * g 3) / g 3) • e10n0 9 ∈ W := by
    have hs := hvw (u₅ := ![false, false, true, true, false]) (j := 4) (i := 1)
      hS1 hN4 (by decide) (by decide) (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![false, false, true, true, false] 4 ![some 2, some 2, none, none] (by decide)
    have hsp1 := w3Spill_eq_lookup_n0 a ![false, false, true, true, false] 1 ![some 2, none, none, some 0] (by decide)
    have heq : -vw2Vec g a ![false, false, true, true, false] 4 1 =
        (a 2 / g 3) • e10n0 2 + ((a 2 * g 1 - a 0 * g 3) / g 3) • e10n0 9 := by
      unfold vw2Vec; rw [hsp4, hsp1]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h3]) <;> ring
    rwa [heq] at hs
  -- Helper: from `e10n0 1 + c • e10n0 7 ∈ W`, we get `e10n0 1, e10n0 2 ∈ W`!
  have he12_of_e1_c7 {c : K} (h : e10n0 1 + c • e10n0 7 ∈ W) : e10n0 1 ∈ W ∧ e10n0 2 ∈ W := by
    have he2 : e10n0 2 ∈ W := by
      have h' := W.sub_mem (hT h hS4 hN2) (hT h hS3 hN2)
      have heq : T10 g 4 2 (e10n0 1 + c • e10n0 7) - T10 g 3 2 (e10n0 1 + c • e10n0 7) = e10n0 2 := by
        funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
          (try field_simp [h1, h2]) <;> ring
      rwa [heq] at h'
    exact ⟨h2_to_1 he2, he2⟩
  -- Helper: explicit `tau_1`-lift of `e10n0 0 ∈ W` via `a 1 ≠ 0` (`eta1`) or `a 2 ≠ 0` (`eta2`)!
  have hpush_eta1 (ha1 : a 1 ≠ 0) : e10n0 1 + ((a 0 * g 2 - a 1 * g 1) / a 1) • e10n0 7 ∈ W := by
    let η1 : Vertex 5 → K := embedEdge (e10n0 1) - (g 1 / a 1) • Pi.single ![false, false, true, false, true] (1 : K) +
      (a 0 / a 1) • embedEdge (e10n0 5)
    have htau_pt (m : Fin 5) (hu : (![false, false, true, false, true] : Vertex 5) m = false) :
        tauUp R b (Pi.single ![false, false, true, false, true] (1 : K)) m =
          embed10 (w3Spill a ![false, false, true, false, true] m) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide)]
      · rw [tauUp_apply_n0 hW23 _ m v hv]
        by_cases h3' : Cube.weight v = 3
        · rw [dite_eq_left h3']; set q := lagW3Inv v h3'
          rw [(lagW3_lagW3Inv v h3').symm, lagW3_eq_w23V_n0 q, embed10_apply_w23V]
          have h0 : ∑ p : Fin 4, g p * ((Pi.single ![false, false, true, false, true] (1 : K) : Vertex 5 → K)
              (Fin.insertNth (m.succAbove q) false (lagW3 p))) = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              have hne : (Fin.insertNth (m.succAbove q) false (lagW3 p) : Vertex 5) ≠ ![false, false, true, false, true] :=
                fun heq ↦ by
                  have hwt3 := (by decide : ∀ (m' : Fin 5) (p : Fin 4),
                    Cube.weight (Fin.insertNth m' false (lagW3 p) : Vertex 5) = 3) (m.succAbove q) p
                  rw [heq] at hwt3; exact absurd hwt3 (by decide)
              rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne, mul_zero]
          rw [h0, add_zero, w3Spill_add6_n0]
          unfold w3SpillQ; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Pi.single_apply]; simp only [decide_eq_true_eq]; split_ifs <;> simp
        · rw [dite_eq_right h3']
          have hne : (Fin.insertNth m true v : Vertex 5) ≠ ![false, false, true, false, true] := fun heq ↦ by
            have := congrFun heq m; simp [hu] at this
          rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne]
          by_cases h2' : Cube.weight v = 2
          · obtain ⟨r, hr⟩ := (by decide : ∀ u : Vertex 4, Cube.weight u = 2 → ∃ r : Fin 6, u = w2V r) v h2'
            rw [hr, show w2V r = w23V ⟨r.1, by omega⟩ from by fin_cases r <;> rfl, embed10_apply_w23V]
            fin_cases r <;> rfl
          · exact (embed10_apply_of_not_w23 _ ⟨h2', h3'⟩).symm
    have hsp1 := w3Spill_eq_lookup_n0 a ![false, false, true, false, true] 1 ![some 1, none, some 0, none] (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![false, false, true, false, true] 3 ![some 1, some 1, none, none] (by decide)
    have ht1 : tauUp R b η1 1 = embed10 (e10n0 0) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide)]
      · rw [tauUp_add_n0 R b hW23 _ _ 1 hv, tauUp_sub_n0 R b hW23 _ _ 1 hv,
          tauUp_smul_n0 R b hW23 _ _ 1 hv, tauUp_smul_n0 R b hW23 _ _ 1 hv,
          congrFun (tauUp_embedEdge_eq R b a g hW23 (e10n0 1) 1) v,
          congrFun (tauUp_embedEdge_eq R b a g hW23 (e10n0 5) 1) v,
          congrFun (htau_pt 1 (by decide)) v, hsp1]
        have hcomb : A10Mat g 1 (e10n0 1) - (g 1 / a 1) • ![0, 0, 0, 0, 0, 0, a 1, 0, a 0, 0] +
            (a 0 / a 1) • A10Mat g 1 (e10n0 5) = e10n0 0 := by
          funext k; fin_cases k <;> simp [A10Mat, e10n0, hg0] <;> (try field_simp [ha1]) <;> ring
        have hlin := congrFun (by rw [← hcomb, embed10_add, embed10_sub, embed10_smul, embed10_smul] :
          embed10 (A10Mat g 1 (e10n0 1)) - (g 1 / a 1) • embed10 ![0, 0, 0, 0, 0, 0, a 1, 0, a 0, 0] +
            (a 0 / a 1) • embed10 (A10Mat g 1 (e10n0 5)) = embed10 (e10n0 0)) v
        simpa [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hlin
    have hpush := kerImgClosure_push_n0 hS3 hS1 (η := η1) (by rw [ht1]; exact he0)
    have ht3 : tauUp R b η1 3 = embed10 (e10n0 1 + ((a 0 * g 2 - a 1 * g 1) / a 1) • e10n0 7) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide)]
      · rw [tauUp_add_n0 R b hW23 _ _ 3 hv, tauUp_sub_n0 R b hW23 _ _ 3 hv,
          tauUp_smul_n0 R b hW23 _ _ 3 hv, tauUp_smul_n0 R b hW23 _ _ 3 hv,
          congrFun (tauUp_embedEdge_eq R b a g hW23 (e10n0 1) 3) v,
          congrFun (tauUp_embedEdge_eq R b a g hW23 (e10n0 5) 3) v,
          congrFun (htau_pt 3 (by decide)) v, hsp3]
        have hcomb : A10Mat g 3 (e10n0 1) - (g 1 / a 1) • ![0, 0, 0, 0, 0, 0, a 1, a 1, 0, 0] +
            (a 0 / a 1) • A10Mat g 3 (e10n0 5) = e10n0 1 + ((a 0 * g 2 - a 1 * g 1) / a 1) • e10n0 7 := by
          funext k; fin_cases k <;> simp [A10Mat, e10n0, hg0] <;> (try field_simp [ha1]) <;> ring
        have hlin := congrFun (by rw [← hcomb, embed10_add, embed10_sub, embed10_smul, embed10_smul] :
          embed10 (A10Mat g 3 (e10n0 1)) - (g 1 / a 1) • embed10 ![0, 0, 0, 0, 0, 0, a 1, a 1, 0, 0] +
            (a 0 / a 1) • embed10 (A10Mat g 3 (e10n0 5)) =
              embed10 (e10n0 1 + ((a 0 * g 2 - a 1 * g 1) / a 1) • e10n0 7)) v
        simpa [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hlin
    rwa [ht3] at hpush
  have hpush_eta2 (ha2 : a 2 ≠ 0) : e10n0 1 + ((a 0 * g 3 - a 2 * g 1) / a 2) • e10n0 7 ∈ W := by
    let η2 : Vertex 5 → K := embedEdge (e10n0 1) - (g 1 / a 2) • Pi.single ![false, false, true, true, false] (1 : K) +
      (a 0 / a 2) • embedEdge (e10n0 6)
    have htau_pt (m : Fin 5) (hu : (![false, false, true, true, false] : Vertex 5) m = false) :
        tauUp R b (Pi.single ![false, false, true, true, false] (1 : K)) m =
          embed10 (w3Spill a ![false, false, true, true, false] m) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide)]
      · rw [tauUp_apply_n0 hW23 _ m v hv]
        by_cases h3' : Cube.weight v = 3
        · rw [dite_eq_left h3']; set q := lagW3Inv v h3'
          rw [(lagW3_lagW3Inv v h3').symm, lagW3_eq_w23V_n0 q, embed10_apply_w23V]
          have h0 : ∑ p : Fin 4, g p * ((Pi.single ![false, false, true, true, false] (1 : K) : Vertex 5 → K)
              (Fin.insertNth (m.succAbove q) false (lagW3 p))) = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              have hne : (Fin.insertNth (m.succAbove q) false (lagW3 p) : Vertex 5) ≠ ![false, false, true, true, false] :=
                fun heq ↦ by
                  have hwt3 := (by decide : ∀ (m' : Fin 5) (p : Fin 4),
                    Cube.weight (Fin.insertNth m' false (lagW3 p) : Vertex 5) = 3) (m.succAbove q) p
                  rw [heq] at hwt3; exact absurd hwt3 (by decide)
              rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne, mul_zero]
          rw [h0, add_zero, w3Spill_add6_n0]
          unfold w3SpillQ; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Pi.single_apply]; simp only [decide_eq_true_eq]; split_ifs <;> simp
        · rw [dite_eq_right h3']
          have hne : (Fin.insertNth m true v : Vertex 5) ≠ ![false, false, true, true, false] := fun heq ↦ by
            have := congrFun heq m; simp [hu] at this
          rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne]
          by_cases h2' : Cube.weight v = 2
          · obtain ⟨r, hr⟩ := (by decide : ∀ u : Vertex 4, Cube.weight u = 2 → ∃ r : Fin 6, u = w2V r) v h2'
            rw [hr, show w2V r = w23V ⟨r.1, by omega⟩ from by fin_cases r <;> rfl, embed10_apply_w23V]
            fin_cases r <;> rfl
          · exact (embed10_apply_of_not_w23 _ ⟨h2', h3'⟩).symm
    have hsp1 := w3Spill_eq_lookup_n0 a ![false, false, true, true, false] 1 ![some 2, none, none, some 0] (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![false, false, true, true, false] 4 ![some 2, some 2, none, none] (by decide)
    have ht1 : tauUp R b η2 1 = embed10 (e10n0 0) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide)]
      · rw [tauUp_add_n0 R b hW23 _ _ 1 hv, tauUp_sub_n0 R b hW23 _ _ 1 hv,
          tauUp_smul_n0 R b hW23 _ _ 1 hv, tauUp_smul_n0 R b hW23 _ _ 1 hv,
          congrFun (tauUp_embedEdge_eq R b a g hW23 (e10n0 1) 1) v,
          congrFun (tauUp_embedEdge_eq R b a g hW23 (e10n0 6) 1) v,
          congrFun (htau_pt 1 (by decide)) v, hsp1]
        have hcomb : A10Mat g 1 (e10n0 1) - (g 1 / a 2) • ![0, 0, 0, 0, 0, 0, a 2, 0, 0, a 0] +
            (a 0 / a 2) • A10Mat g 1 (e10n0 6) = e10n0 0 := by
          funext k; fin_cases k <;> simp [A10Mat, e10n0, hg0] <;> (try field_simp [ha2]) <;> ring
        have hlin := congrFun (by rw [← hcomb, embed10_add, embed10_sub, embed10_smul, embed10_smul] :
          embed10 (A10Mat g 1 (e10n0 1)) - (g 1 / a 2) • embed10 ![0, 0, 0, 0, 0, 0, a 2, 0, 0, a 0] +
            (a 0 / a 2) • embed10 (A10Mat g 1 (e10n0 6)) = embed10 (e10n0 0)) v
        simpa [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hlin
    have hpush := kerImgClosure_push_n0 hS4 hS1 (η := η2) (by rw [ht1]; exact he0)
    have ht4 : tauUp R b η2 4 = embed10 (e10n0 1 + ((a 0 * g 3 - a 2 * g 1) / a 2) • e10n0 7) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, embed10_apply_of_not_w23 _ (by decide)]
      · rw [tauUp_add_n0 R b hW23 _ _ 4 hv, tauUp_sub_n0 R b hW23 _ _ 4 hv,
          tauUp_smul_n0 R b hW23 _ _ 4 hv, tauUp_smul_n0 R b hW23 _ _ 4 hv,
          congrFun (tauUp_embedEdge_eq R b a g hW23 (e10n0 1) 4) v,
          congrFun (tauUp_embedEdge_eq R b a g hW23 (e10n0 6) 4) v,
          congrFun (htau_pt 4 (by decide)) v, hsp4]
        have hcomb : A10Mat g 4 (e10n0 1) - (g 1 / a 2) • ![0, 0, 0, 0, 0, 0, a 2, a 2, 0, 0] +
            (a 0 / a 2) • A10Mat g 4 (e10n0 6) = e10n0 1 + ((a 0 * g 3 - a 2 * g 1) / a 2) • e10n0 7 := by
          funext k; fin_cases k <;> simp [A10Mat, e10n0, hg0] <;> (try field_simp [ha2]) <;> ring
        have hlin := congrFun (by rw [← hcomb, embed10_add, embed10_sub, embed10_smul, embed10_smul] :
          embed10 (A10Mat g 4 (e10n0 1)) - (g 1 / a 2) • embed10 ![0, 0, 0, 0, 0, 0, a 2, a 2, 0, 0] +
            (a 0 / a 2) • embed10 (A10Mat g 4 (e10n0 6)) =
              embed10 (e10n0 1 + ((a 0 * g 3 - a 2 * g 1) / a 2) • e10n0 7)) v
        simpa [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hlin
    rwa [ht4] at hpush
  -- Now split on `(a 0, a 1, a 2)` proportional to `(g 1, g 2, g 3)`!
  by_cases hp1 : a 0 * g 2 ≠ a 1 * g 1
  · left
    by_cases ha1 : a 1 ≠ 0
    · obtain ⟨he1, he2⟩ := he12_of_e1_c7 (hpush_eta1 ha1)
      have he8 : e10n0 8 ∈ W := by
        have h := W.sub_mem hv1 (W.smul_mem (a 1 / g 2) he1)
        have heq : (a 1 / g 2) • (e10n0 1 : Fin 10 → K) + ((a 1 * g 1 - a 0 * g 2) / g 2) • e10n0 8 -
            (a 1 / g 2) • e10n0 1 = ((a 1 * g 1 - a 0 * g 2) / g 2) • e10n0 8 := by abel
        rw [heq] at h
        exact hsmul_inv (div_ne_zero (sub_ne_zero.mpr (Ne.symm hp1)) h2) h
      exact hfinish_codim1 he1 he2 he8
    · push Not at ha1
      have ha0 : a 0 ≠ 0 := fun h0' ↦ hp1 (by rw [h0', ha1, zero_mul, zero_mul])
      have he8 : e10n0 8 ∈ W := by
        have heq : (a 1 / g 2) • (e10n0 1 : Fin 10 → K) + ((a 1 * g 1 - a 0 * g 2) / g 2) • e10n0 8 = (-a 0) • e10n0 8 := by
          funext k; fin_cases k <;> simp [e10n0, ha1] <;> (try field_simp [h2]) <;> ring
        rw [heq] at hv1; exact hsmul_inv (neg_ne_zero.mpr ha0) hv1
      obtain ⟨he3, _, _, _, _, _⟩ := all_345789_of_e8_S1N0_1 hg0 h1 h2 h3 hT he8
      -- Get `singV 3 ∈ KIC` from `w1Lift` on `i = 2, j = 3, u₅ = ![false, false, true, false, true]` (since `a 1 = 0`!)
      have hs3 : (Pi.single (singV 3) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b := by
        have hw := w1Lift_mem_kerImgClosure_n0 R b hg0 h1 h2 h3 hW23 hS2 hS3 hN3 3 (by decide)
        have hsp2 := w3Spill_eq_lookup_n0 a ![false, false, true, false, true] 2 ![some 1, some 1, some 0, none] (by decide)
        have hsp3 := w3Spill_eq_lookup_n0 a ![false, false, true, false, true] 3 ![some 1, some 1, none, none] (by decide)
        have heq : vw2Vec g a (Fin.insertNth (2 : Fin 5) true (singV 3)) 3 2 = a 0 • e10n0 8 := by
          have hu : (Fin.insertNth (2 : Fin 5) true (singV 3) : Vertex 5) = ![false, false, true, false, true] := by decide
          rw [hu]; unfold vw2Vec; rw [hsp2, hsp3]
          funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, ha1]
        rw [heq] at hw
        have h := (kerImgClosure S1N0_1 R b).sub_mem hw (W.smul_mem (a 0) he8)
        rwa [add_sub_cancel_right] at h
      -- From `hs3_lift`: `Pi.single (singV 3) 1 - embed10 ((a 0 / g 1) • e10n0 1 + (a 0 / g 1) • e10n0 3) ∈ KIC` → `e10n0 1 ∈ W`!
      have he1 : e10n0 1 ∈ W := by
        have h := (kerImgClosure S1N0_1 R b).sub_mem hs3 hs3_lift
        rw [sub_sub_cancel] at h
        have h1' := W.sub_mem h (W.smul_mem (a 0 / g 1) he3)
        have heq : (a 0 / g 1) • (e10n0 1 : Fin 10 → K) + (a 0 / g 1) • e10n0 3 - (a 0 / g 1) • e10n0 3 = (a 0 / g 1) • e10n0 1 := by abel
        rw [heq] at h1'; exact hsmul_inv (div_ne_zero ha0 h1) h1'
      exact hfinish_codim1 he1 (h1_to_2 he1) he8
  push Not at hp1
  by_cases hp2 : a 0 * g 3 ≠ a 2 * g 1
  · left
    by_cases ha2 : a 2 ≠ 0
    · obtain ⟨he1, he2⟩ := he12_of_e1_c7 (hpush_eta2 ha2)
      have he9 : e10n0 9 ∈ W := by
        have h := W.sub_mem hv2 (W.smul_mem (a 2 / g 3) he2)
        have heq : (a 2 / g 3) • (e10n0 2 : Fin 10 → K) + ((a 2 * g 1 - a 0 * g 3) / g 3) • e10n0 9 -
            (a 2 / g 3) • e10n0 2 = ((a 2 * g 1 - a 0 * g 3) / g 3) • e10n0 9 := by abel
        rw [heq] at h
        exact hsmul_inv (div_ne_zero (sub_ne_zero.mpr (Ne.symm hp2)) h3) h
      exact hfinish_codim1 he1 he2 (e8_of_e9_S1N0_1 hg0 h1 h2 h3 hT he9)
    · push Not at ha2
      have ha0 : a 0 ≠ 0 := fun h0' ↦ hp2 (by rw [h0', ha2, zero_mul, zero_mul])
      have ha1 : a 1 ≠ 0 := fun h1' ↦ by rw [h1', zero_mul] at hp1; exact mul_ne_zero ha0 h2 hp1
      have he1 : e10n0 1 ∈ W := by
        have heq : (a 1 / g 2) • (e10n0 1 : Fin 10 → K) + ((a 1 * g 1 - a 0 * g 2) / g 2) • e10n0 8 = (a 1 / g 2) • e10n0 1 := by
          rw [← hp1, sub_self, zero_div, zero_smul, add_zero]
        rw [heq] at hv1; exact hsmul_inv (div_ne_zero ha1 h2) hv1
      have he9 : e10n0 9 ∈ W := by
        have heq : (a 2 / g 3) • (e10n0 2 : Fin 10 → K) + ((a 2 * g 1 - a 0 * g 3) / g 3) • e10n0 9 = (-a 0) • e10n0 9 := by
          funext k; fin_cases k <;> simp [e10n0, ha2] <;> (try field_simp [h3]) <;> ring
        rw [heq] at hv2; exact hsmul_inv (neg_ne_zero.mpr ha0) hv2
      exact hfinish_codim1 he1 (h1_to_2 he1) (e8_of_e9_S1N0_1 hg0 h1 h2 h3 hT he9)
  push Not at hp2
  -- Now `(a 0, a 1, a 2) = lam * (g 1, g 2, g 3)` with `lam := a 0 / g 1 ≠ 0`!
  set lam : K := a 0 / g 1
  have ha0_eq : a 0 = lam * g 1 := by dsimp only [lam]; field_simp [h1]
  have ha1_eq : a 1 = lam * g 2 := by dsimp only [lam]; field_simp [h1]; exact hp1.symm
  have ha2_eq : a 2 = lam * g 3 := by dsimp only [lam]; field_simp [h1]; exact hp2.symm
  have hlam : lam ≠ 0 := by
    intro h0; rw [h0, zero_mul] at ha0_eq ha1_eq ha2_eq
    rcases ha012 with h | h | h <;> [exact h ha0_eq; exact h ha1_eq; exact h ha2_eq]
  have he1 : e10n0 1 ∈ W := by
    have heq : (a 1 / g 2) • (e10n0 1 : Fin 10 → K) + ((a 1 * g 1 - a 0 * g 2) / g 2) • e10n0 8 = lam • e10n0 1 := by
      rw [← hp1, sub_self, zero_div, zero_smul, add_zero, ha1_eq, mul_div_cancel_right₀ _ h2]
    rw [heq] at hv1; exact hsmul_inv hlam hv1
  have he2 : e10n0 2 ∈ W := h1_to_2 he1
  -- The `vw2Vec` seeds on `{3, 4, 5, 7, 8, 9}` (independent of `a 0, a 1, a 2`!):
  have hu1 : (a 3 / g 1) • e10n0 3 + a 3 • e10n0 8 ∈ W := by
    have hs := hvw (u₅ := ![true, false, false, false, true]) (j := 2) (i := 3)
      hS3 hN2 (by decide) (by decide) (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 2 ![none, some 3, some 3, none] (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 3 ![none, some 3, some 3, none] (by decide)
    have heq : -vw2Vec g a ![true, false, false, false, true] 2 3 = (a 3 / g 1) • e10n0 3 + a 3 • e10n0 8 := by
      unfold vw2Vec; rw [hsp2, hsp3]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h1]) <;> ring
    rwa [heq] at hs
  have hu2 : (a 4 / g 1) • e10n0 3 + (a 3 * g 3 / g 2) • e10n0 8 ∈ W := by
    have hs := hvw (u₅ := ![true, false, false, true, false]) (j := 2) (i := 4)
      hS4 hN2 (by decide) (by decide) (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![true, false, false, true, false] 2 ![none, some 4, none, some 3] (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![true, false, false, true, false] 4 ![none, some 4, some 4, none] (by decide)
    have heq : -vw2Vec g a ![true, false, false, true, false] 2 4 =
        (a 4 / g 1) • e10n0 3 + (a 3 * g 3 / g 2) • e10n0 8 := by
      unfold vw2Vec; rw [hsp2, hsp4]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h1, h2]) <;> ring
    rwa [heq] at hs
  have hu4 : (a 5 / g 2) • (e10n0 5 + g 3 • e10n0 8) ∈ W := by
    have hs := hvw (u₅ := ![true, true, false, false, false]) (j := 2) (i := 3)
      hS3 hN2 (by decide) (by decide) (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![true, true, false, false, false] 2 ![none, none, some 5, some 5] (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![true, true, false, false, false] 3 ![none, none, some 5, some 5] (by decide)
    have heq : -vw2Vec g a ![true, true, false, false, false] 2 3 = (a 5 / g 2) • (e10n0 5 + g 3 • e10n0 8) := by
      unfold vw2Vec; rw [hsp2, hsp3]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
        (try field_simp [h2]) <;> ring
    rwa [heq] at hs
  -- Split on `a 3 * g 3 = a 4 * g 2`!
  by_cases ha34 : a 3 * g 3 ≠ a 4 * g 2
  · have he3 : e10n0 3 ∈ W := by
      have h := W.sub_mem (W.smul_mem (g 3) hu1) (W.smul_mem (g 2) hu2)
      have heq : g 3 • ((a 3 / g 1) • (e10n0 3 : Fin 10 → K) + a 3 • e10n0 8) -
          g 2 • ((a 4 / g 1) • (e10n0 3 : Fin 10 → K) + (a 3 * g 3 / g 2) • e10n0 8) =
          ((a 3 * g 3 - a 4 * g 2) / g 1) • e10n0 3 := by
        funext k; fin_cases k <;> simp [e10n0] <;> (try field_simp [h1, h2]) <;> ring
      rw [heq] at h; exact hsmul_inv (div_ne_zero (sub_ne_zero.mpr ha34) h1) h
    by_cases hg12 : g 1 + g 2 ≠ 0
    · left
      have he8 : e10n0 8 ∈ W := by
        have h := W.add_mem (hT he3 hS3 hN2) (W.smul_mem (g 2 / g 1) he3)
        have heq : T10 g 3 2 (e10n0 3) + (g 2 / g 1) • e10n0 3 = (-(g 1 + g 2)) • e10n0 8 := by
          funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
            (try field_simp [h1]) <;> ring
        rw [heq] at h; exact hsmul_inv (neg_ne_zero.mpr hg12) h
      exact hfinish_codim1 he1 he2 he8
    · push Not at hg12
      have hg2_eq : g 2 = -g 1 := eq_neg_of_add_eq_zero_right hg12
      have he45 : e10n0 4 + e10n0 5 ∈ W := by
        have h := W.sub_mem (hT he3 hS4 hN3) he3
        have heq : T10 g 4 3 (e10n0 3) - e10n0 3 = e10n0 4 + e10n0 5 := by
          funext k; fin_cases k <;>
            (simp [T10, A10Mat, A10MatInv, e10n0, hg0, hg2_eq, h1]; try (field_simp [h1, neg_ne_zero.mpr h1]; ring))
        rwa [heq] at h
      have he4 : e10n0 4 ∈ W := by
        have h := W.sub_mem (hT he45 hS2 hN3) (W.smul_mem (g 3 / g 1) he3)
        have heq : T10 g 2 3 (e10n0 4 + e10n0 5) - (g 3 / g 1) • e10n0 3 = e10n0 4 := by
          funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, hg2_eq] <;>
            (try field_simp [h1, h3, neg_ne_zero.mpr h1]) <;> ring
        rwa [heq] at h
      have he5 : e10n0 5 ∈ W := by
        have h := W.sub_mem he45 he4
        have heq : (e10n0 4 : Fin 10 → K) + e10n0 5 - e10n0 4 = e10n0 5 := by abel
        rwa [heq] at h
      by_cases hg23 : g 2 + g 3 ≠ 0
      · left
        have he8 : e10n0 8 ∈ W := by
          have h := W.add_mem (hT he5 hS3 hN2) (W.smul_mem (g 3 / g 2) he5)
          have heq : T10 g 3 2 (e10n0 5) + (g 3 / g 2) • e10n0 5 =
              (-(g 3 * (g 2 + g 3) / g 2)) • e10n0 8 := by
            funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
              (try field_simp [h2]) <;> ring
          rw [heq] at h
          exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero h3 hg23) h2)) h
        exact hfinish_codim1 he1 he2 he8
      · push Not at hg23
        by_cases ha3 : a 3 ≠ 0
        · left
          have he8 : e10n0 8 ∈ W := by
            have h := W.sub_mem hu1 (W.smul_mem (a 3 / g 1) he3)
            have heq : (a 3 / g 1) • (e10n0 3 : Fin 10 → K) + a 3 • e10n0 8 - (a 3 / g 1) • e10n0 3 = a 3 • e10n0 8 := by abel
            rw [heq] at h; exact hsmul_inv ha3 h
          exact hfinish_codim1 he1 he2 he8
        · push Not at ha3
          by_cases ha5 : a 5 ≠ 0
          · left
            have hb5 := hsmul_inv (div_ne_zero ha5 h2) hu4
            have he8 : e10n0 8 ∈ W := by
              have h := W.sub_mem hb5 he5
              have heq : (e10n0 5 : Fin 10 → K) + g 3 • e10n0 8 - e10n0 5 = g 3 • e10n0 8 := by abel
              rw [heq] at h; exact hsmul_inv h3 h
            exact hfinish_codim1 he1 he2 he8
          · push Not at ha5
            have ha4 : a 4 ≠ 0 := fun h4' ↦ ha34 (by rw [ha3, h4', zero_mul, zero_mul])
            -- Case 4 (`alt`, `a 3 = a 5 = 0, a 4 ≠ 0`): `singV 0..3 ∈ KIC` since `{0..5} ⊆ W`!
            right; right; right
            refine ⟨hg12, hg23, ha3, ha5, ha4, ?_⟩
            have hs0 : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b := by
              simp only [ha3, zero_div, zero_mul, zero_smul, add_zero, embed10_zero, sub_zero] at hs0_lift
              exact hs0_lift
            have hs1 : (Pi.single (singV 1) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b := by
              have h := (kerImgClosure S1N0_1 R b).add_mem hs1_lift
                (show embed10 ((a 5 / g 2) • e10n0 1 + (a 2 / g 3) • e10n0 5) ∈ kerImgClosure S1N0_1 R b from
                  W.add_mem (W.smul_mem (a 5 / g 2) he1) (W.smul_mem (a 2 / g 3) he5))
              rwa [sub_add_cancel] at h
            have hs2 : (Pi.single (singV 2) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b := by
              rw [← hp1, sub_self, zero_div, zero_smul, add_zero] at hs2_lift
              have h := (kerImgClosure S1N0_1 R b).add_mem hs2_lift
                (show embed10 ((a 1 / g 2) • e10n0 2 + (a 1 / g 2) • e10n0 4) ∈ kerImgClosure S1N0_1 R b from
                  W.add_mem (W.smul_mem (a 1 / g 2) he2) (W.smul_mem (a 1 / g 2) he4))
              rwa [sub_add_cancel] at h
            have hs3 : (Pi.single (singV 3) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b := by
              have h := (kerImgClosure S1N0_1 R b).add_mem hs3_lift
                (show embed10 (lam • e10n0 1 + lam • e10n0 3) ∈ kerImgClosure S1N0_1 R b from
                  W.add_mem (W.smul_mem lam he1) (W.smul_mem lam he3))
              rwa [sub_add_cancel] at h
            intro w htop hg_all
            rw [decomp_v4_off_top_n0 w htop, Fin.sum_univ_four]
            refine (kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).add_mem
              ((kerImgClosure S1N0_1 R b).smul_mem _ hbot)
              ((kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).add_mem
                ((kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).smul_mem _ hs0)
                  ((kerImgClosure S1N0_1 R b).smul_mem _ hs1))
                ((kerImgClosure S1N0_1 R b).smul_mem _ hs2))
                ((kerImgClosure S1N0_1 R b).smul_mem _ hs3))) ?_
            have hvec : (fun k : Fin 10 ↦ w (w23V k)) =
                w (w23V 0) • e10n0 0 + w (w23V 1) • e10n0 1 + w (w23V 2) • e10n0 2 +
                w (w23V 3) • e10n0 3 + w (w23V 4) • e10n0 4 + w (w23V 5) • e10n0 5 := by
              funext k; fin_cases k <;> simp [e10n0, w23V, hg_all 0, hg_all 1, hg_all 2, hg_all 3]
            change (fun k : Fin 10 ↦ w (w23V k)) ∈ W
            rw [hvec]
            exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ he0)
              (W.smul_mem _ he1)) (W.smul_mem _ he2)) (W.smul_mem _ he3))
              (W.smul_mem _ he4)) (W.smul_mem _ he5)
  -- Now `a 3 * g 3 = a 4 * g 2`, so `a 3 = mu * g 1 * g 2`, `a 4 = mu * g 1 * g 3`!
  push Not at ha34
  set mu : K := a 3 / (g 1 * g 2)
  have ha3_eq : a 3 = mu * g 1 * g 2 := by dsimp only [mu]; field_simp [h1, h2]
  have ha4_eq : a 4 = mu * g 1 * g 3 := by
    dsimp only [mu]; field_simp [h1, h2]; linear_combination -ha34
  -- The 5 `vw2Vec` seeds involving Face 1 (`u₅ = (1,0,0,0,1), (1,0,0,1,0), (1,0,1,0,0)`):
  have h10001_2 : (g 1 * mu) • (e10n0 3 + g 2 • e10n0 7) ∈ W := by
    have hs := hvw (u₅ := ![true, false, false, false, true]) (j := 2) (i := 1)
      hS1 hN2 (by decide) (by decide) (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 2 ![none, some 3, some 3, none] (by decide)
    have hsp1 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 1 ![none, some 3, some 3, none] (by decide)
    have heq : -vw2Vec g a ![true, false, false, false, true] 2 1 = (g 1 * mu) • (e10n0 3 + g 2 • e10n0 7) := by
      unfold vw2Vec; rw [hsp2, hsp1]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, ha3_eq] <;>
        (try field_simp [h1, h2]) <;> ring
    rwa [heq] at hs
  have h10001_3 : (g 1 * mu) • (e10n0 3 + g 1 • e10n0 8) ∈ W := by
    have hs := hvw (u₅ := ![true, false, false, false, true]) (j := 3) (i := 1)
      hS1 hN3 (by decide) (by decide) (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 3 ![none, some 3, some 3, none] (by decide)
    have hsp1 := w3Spill_eq_lookup_n0 a ![true, false, false, false, true] 1 ![none, some 3, some 3, none] (by decide)
    have heq : -vw2Vec g a ![true, false, false, false, true] 3 1 = (g 1 * mu) • (e10n0 3 + g 1 • e10n0 8) := by
      unfold vw2Vec; rw [hsp3, hsp1]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, ha3_eq] <;>
        (try field_simp [h1, h2]) <;> ring
    rwa [heq] at hs
  have h10010_2 : (g 1 * mu) • (e10n0 4 + g 3 • e10n0 7) ∈ W := by
    have hs := hvw (u₅ := ![true, false, false, true, false]) (j := 2) (i := 1)
      hS1 hN2 (by decide) (by decide) (by decide)
    have hsp2 := w3Spill_eq_lookup_n0 a ![true, false, false, true, false] 2 ![none, some 4, none, some 3] (by decide)
    have hsp1 := w3Spill_eq_lookup_n0 a ![true, false, false, true, false] 1 ![none, some 4, none, some 3] (by decide)
    have heq : -vw2Vec g a ![true, false, false, true, false] 2 1 = (g 1 * mu) • (e10n0 4 + g 3 • e10n0 7) := by
      unfold vw2Vec; rw [hsp2, hsp1]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, ha3_eq, ha4_eq] <;>
        (try field_simp [h1, h2]) <;> ring
    rwa [heq] at hs
  have h10010_4 : (g 1 * mu) • (e10n0 4 + g 1 • e10n0 9) ∈ W := by
    have hs := hvw (u₅ := ![true, false, false, true, false]) (j := 4) (i := 1)
      hS1 hN4 (by decide) (by decide) (by decide)
    have hsp4 := w3Spill_eq_lookup_n0 a ![true, false, false, true, false] 4 ![none, some 4, some 4, none] (by decide)
    have hsp1 := w3Spill_eq_lookup_n0 a ![true, false, false, true, false] 1 ![none, some 4, none, some 3] (by decide)
    have heq : -vw2Vec g a ![true, false, false, true, false] 4 1 = (g 1 * mu) • (e10n0 4 + g 1 • e10n0 9) := by
      unfold vw2Vec; rw [hsp4, hsp1]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, ha3_eq, ha4_eq] <;>
        (try field_simp [h1, h2, h3]) <;> ring
    rwa [heq] at hs
  have h10100_3 : (g 1 * mu) • e10n0 5 + (a 5 * g 1 / g 2) • e10n0 8 ∈ W := by
    have hs := hvw (u₅ := ![true, false, true, false, false]) (j := 3) (i := 1)
      hS1 hN3 (by decide) (by decide) (by decide)
    have hsp3 := w3Spill_eq_lookup_n0 a ![true, false, true, false, false] 3 ![none, some 5, none, some 4] (by decide)
    have hsp1 := w3Spill_eq_lookup_n0 a ![true, false, true, false, false] 1 ![none, none, some 4, some 4] (by decide)
    have heq : -vw2Vec g a ![true, false, true, false, false] 3 1 =
        (g 1 * mu) • e10n0 5 + (a 5 * g 1 / g 2) • e10n0 8 := by
      unfold vw2Vec; rw [hsp3, hsp1]
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0, ha4_eq] <;>
        (try field_simp [h2, h3]) <;> ring
    rwa [heq] at hs
  by_cases ha5_eq : a 5 ≠ mu * g 2 * g 3
  · left
    by_cases ha5 : a 5 ≠ 0
    · have hb5 := hsmul_inv (div_ne_zero ha5 h2) hu4
      have he8 : e10n0 8 ∈ W := by
        have h := W.sub_mem h10100_3 (W.smul_mem (g 1 * mu) hb5)
        have heq : (g 1 * mu) • (e10n0 5 : Fin 10 → K) + (a 5 * g 1 / g 2) • e10n0 8 -
            (g 1 * mu) • (e10n0 5 + g 3 • e10n0 8) =
            (g 1 * (a 5 - mu * g 2 * g 3) / g 2) • e10n0 8 := by
          funext k; fin_cases k <;> simp [e10n0] <;> (try field_simp [h2]) <;> ring
        rw [heq] at h
        exact hsmul_inv (div_ne_zero (mul_ne_zero h1 (sub_ne_zero.mpr ha5_eq)) h2) h
      exact hfinish_codim1 he1 he2 he8
    · push Not at ha5
      have hmu : mu ≠ 0 := fun h0 ↦ ha5_eq (by rw [ha5, h0, zero_mul, zero_mul])
      have he5 : e10n0 5 ∈ W := by
        simp only [ha5, zero_mul, zero_div, zero_smul, add_zero] at h10100_3
        exact hsmul_inv (mul_ne_zero h1 hmu) h10100_3
      have hv1' : e10n0 3 + g 2 • e10n0 7 ∈ W := hsmul_inv (mul_ne_zero h1 hmu) h10001_2
      have hv2' : e10n0 3 + g 1 • e10n0 8 ∈ W := hsmul_inv (mul_ne_zero h1 hmu) h10001_3
      have hc4' : e10n0 4 + g 1 • e10n0 9 ∈ W := hsmul_inv (mul_ne_zero h1 hmu) h10010_4
      have hdiff : g 1 • e10n0 8 - g 2 • e10n0 7 ∈ W := by
        have h := W.sub_mem hv2' hv1'
        have heq : (e10n0 3 : Fin 10 → K) + g 1 • e10n0 8 - (e10n0 3 + g 2 • e10n0 7) = g 1 • e10n0 8 - g 2 • e10n0 7 := by abel
        rwa [heq] at h
      have he4 : e10n0 4 ∈ W := by
        have h := W.sub_mem (W.smul_mem (g 1 / g 2) he5) (W.sub_mem (hT hdiff hS4 hN3) hdiff)
        have hv_lit : g 1 • e10n0 8 - g 2 • e10n0 7 = ![0, 0, 0, 0, 0, 0, 0, -g 2, g 1, 0] := by
          funext k; fin_cases k <;> simp [e10n0]
        have heq : (g 1 / g 2) • e10n0 5 - (T10 g 4 3 (g 1 • e10n0 8 - g 2 • e10n0 7) - (g 1 • e10n0 8 - g 2 • e10n0 7)) =
            e10n0 4 := by
          rw [hv_lit]; funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10n0, hg0] <;>
            (try field_simp [h2]) <;> ring
        rwa [heq] at h
      have he9 : e10n0 9 ∈ W := by
        have h := W.sub_mem hc4' he4
        have heq : (e10n0 4 : Fin 10 → K) + g 1 • e10n0 9 - e10n0 4 = g 1 • e10n0 9 := by abel
        rw [heq] at h; exact hsmul_inv h1 h
      exact hfinish_codim1 he1 he2 (e8_of_e9_S1N0_1 hg0 h1 h2 h3 hT he9)
  push Not at ha5_eq
  have ha_eq_vec : a = ![lam * g 1, lam * g 2, lam * g 3, mu * g 1 * g 2, mu * g 1 * g 3, mu * g 2 * g 3] := by
    funext r; fin_cases r <;> simp [ha0_eq, ha1_eq, ha2_eq, ha3_eq, ha4_eq, ha5_eq]
  -- Clean `singV 1, 2, 3` adjustments: `s1 - lam•e5, s2 - lam•e4, s3 - lam•e3 ∈ KIC`!
  have hs1_lam : (Pi.single (singV 1) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 5) ∈ kerImgClosure S1N0_1 R b := by
    have h := (kerImgClosure S1N0_1 R b).add_mem hs1_lift (W.smul_mem (a 5 / g 2) he1)
    have heq : ((Pi.single (singV 1) (1 : K) : Vertex 4 → K) -
        embed10 ((a 5 / g 2) • e10n0 1 + (a 2 / g 3) • e10n0 5)) + embed10 ((a 5 / g 2) • e10n0 1) =
        (Pi.single (singV 1) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 5) := by
      rw [sub_add_eq_add_sub, add_sub_assoc, ← embed10_sub, ← embed10_smul,
        sub_eq_add_neg (Pi.single (singV 1) (1 : K) : Vertex 4 → K), ← embed10_neg]
      congr 1; congr 1
      funext k; fin_cases k <;> simp [e10n0, ha2_eq, mul_div_cancel_right₀ _ h3]
    rwa [heq] at h
  have hs2_lam : (Pi.single (singV 2) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 4) ∈ kerImgClosure S1N0_1 R b := by
    rw [← hp1, sub_self, zero_div, zero_smul, add_zero] at hs2_lift
    have h := (kerImgClosure S1N0_1 R b).add_mem hs2_lift (W.smul_mem (a 1 / g 2) he2)
    have heq : ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) -
        embed10 ((a 1 / g 2) • e10n0 2 + (a 1 / g 2) • e10n0 4)) + embed10 ((a 1 / g 2) • e10n0 2) =
        (Pi.single (singV 2) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 4) := by
      rw [sub_add_eq_add_sub, add_sub_assoc, ← embed10_sub, ← embed10_smul,
        sub_eq_add_neg (Pi.single (singV 2) (1 : K) : Vertex 4 → K), ← embed10_neg]
      congr 1; congr 1
      funext k; fin_cases k <;> simp [e10n0, ha1_eq, mul_div_cancel_right₀ _ h2]
    rwa [heq] at h
  have hs3_lam : (Pi.single (singV 3) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 3) ∈ kerImgClosure S1N0_1 R b := by
    have h := (kerImgClosure S1N0_1 R b).add_mem hs3_lift (W.smul_mem (a 0 / g 1) he1)
    have heq : ((Pi.single (singV 3) (1 : K) : Vertex 4 → K) -
        embed10 ((a 0 / g 1) • e10n0 1 + (a 0 / g 1) • e10n0 3)) + embed10 ((a 0 / g 1) • e10n0 1) =
        (Pi.single (singV 3) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 3) := by
      rw [sub_add_eq_add_sub, add_sub_assoc, ← embed10_sub, ← embed10_smul,
        sub_eq_add_neg (Pi.single (singV 3) (1 : K) : Vertex 4 → K), ← embed10_neg]
      congr 1; congr 1
      funext k; fin_cases k <;> simp [e10n0, ha0_eq, mul_div_cancel_right₀ _ h1]
    rwa [heq] at h
  by_cases hmu : mu ≠ 0
  · -- Case 2: 2-parameter locus `(lam, mu)` (`lam ≠ 0, mu ≠ 0`)!
    right; left; refine ⟨lam, mu, hlam, hmu, ha_eq_vec, ?_⟩
    let c1 : Fin 10 → K := e10n0 3 + g 2 • e10n0 7
    let c2 : Fin 10 → K := e10n0 3 + g 1 • e10n0 8
    let c3 : Fin 10 → K := e10n0 4 + g 3 • e10n0 7
    let c4 : Fin 10 → K := e10n0 4 + g 1 • e10n0 9
    let c5 : Fin 10 → K := e10n0 5 + g 3 • e10n0 8
    have hc1 : c1 ∈ W := hsmul_inv (mul_ne_zero h1 hmu) h10001_2
    have hc2 : c2 ∈ W := hsmul_inv (mul_ne_zero h1 hmu) h10001_3
    have hc3 : c3 ∈ W := hsmul_inv (mul_ne_zero h1 hmu) h10010_2
    have hc4 : c4 ∈ W := hsmul_inv (mul_ne_zero h1 hmu) h10010_4
    have hc5 : c5 ∈ W := by
      have heq : (g 1 * mu) • e10n0 5 + (a 5 * g 1 / g 2) • e10n0 8 = (g 1 * mu) • c5 := by
        funext k; fin_cases k <;> simp [c5, e10n0, ha5_eq] <;> (try field_simp [h2]) <;> ring
      rw [heq] at h10100_3; exact hsmul_inv (mul_ne_zero h1 hmu) h10100_3
    have hs0_mu : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) +
        (mu * g 1 * g 2) • embed10 (e10n0 9) ∈ kerImgClosure S1N0_1 R b := by
      have hb5p : e10n0 5 + g 2 • e10n0 9 ∈ W := by
        have hdiff := W.sub_mem hc2 hc1
        have h := W.add_mem (W.sub_mem (hT hdiff hS4 hN3) hdiff) hc4
        have hv_lit : c2 - c1 = ![0, 0, 0, 0, 0, 0, 0, -g 2, g 1, 0] := by
          funext k; fin_cases k <;> simp [c1, c2, e10n0]
        have heq : T10 g 4 3 (c2 - c1) - (c2 - c1) + c4 = (g 1 / g 2) • (e10n0 5 + g 2 • e10n0 9) := by
          rw [hv_lit]; funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, c4, e10n0, hg0] <;>
            (try field_simp [h2]) <;> ring
        rw [heq] at h; exact hsmul_inv (div_ne_zero h1 h2) h
      have hsum := (kerImgClosure S1N0_1 R b).add_mem hs0_lift
        (W.add_mem (W.smul_mem (mu * g 1) hc4) (W.smul_mem (mu * g 1) hb5p))
      have heq : ((Pi.single (singV 0) (1 : K) : Vertex 4 → K) -
          embed10 ((a 3 / g 2) • e10n0 4 + (a 3 / g 2) • e10n0 5 + (a 3 * g 1 / g 2) • e10n0 9)) +
          embed10 ((mu * g 1) • c4 + (mu * g 1) • (e10n0 5 + g 2 • e10n0 9)) =
          (Pi.single (singV 0) (1 : K) : Vertex 4 → K) + (mu * g 1 * g 2) • embed10 (e10n0 9) := by
        rw [sub_add_eq_add_sub, add_sub_assoc, ← embed10_sub, ← embed10_smul]
        congr 1; congr 1
        funext k; fin_cases k <;> simp [c4, e10n0, ha3_eq] <;> (try field_simp [h2]) <;> ring
      rwa [heq] at hsum
    intro w htop hg0' hcov
    have hcov_exp : -(mu * g 1 * g 2 * g 3) * w (singV 0) + -(lam * g 2 * g 3) * w (singV 1) +
        -(lam * g 1 * g 3) * w (singV 2) + -(lam * g 1 * g 2) * w (singV 3) +
        -(g 1 * g 2) * w (w2V 3) + -(g 1 * g 3) * w (w2V 4) + -(g 2 * g 3) * w (w2V 5) +
        g 1 * w (lagW3 1) + g 2 * w (lagW3 2) + g 3 * w (lagW3 3) = 0 := by
      rw [uCov15N0_2param_sum_eq] at hcov; exact hcov
    set d3 := w (w2V 3) + lam * w (singV 3)
    set d4 := w (w2V 4) + lam * w (singV 2)
    set d5 := w (w2V 5) + lam * w (singV 1)
    set t2 := (w (lagW3 2) - g 3 * d5) / g 1
    set t1 := d3 - t2
    set t3 := (w (lagW3 1) - g 2 * t1) / g 3
    set t4 := d4 - t3
    have hdecomp : w = w bot4V • (Pi.single bot4V (1 : K) : Vertex 4 → K) +
        w (singV 0) • ((Pi.single (singV 0) (1 : K) : Vertex 4 → K) + (mu * g 1 * g 2) • embed10 (e10n0 9)) +
        w (singV 1) • ((Pi.single (singV 1) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 5)) +
        w (singV 2) • ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 4)) +
        w (singV 3) • ((Pi.single (singV 3) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 3)) +
        embed10 (w (w2V 0) • e10n0 0 + w (w2V 1) • e10n0 1 + w (w2V 2) • e10n0 2 +
          t1 • c1 + t2 • c2 + t3 • c3 + t4 • c4 + d5 • c5) := by
      conv_lhs => rw [decomp_v4_off_top_n0 w htop, Fin.sum_univ_four]
      simp only [smul_add, smul_sub, smul_smul, ← embed10_smul]
      have hrem : embed10 (fun k : Fin 10 ↦ w (w23V k)) =
          embed10 ((w (singV 0) * (mu * g 1 * g 2)) • e10n0 9 -
            (w (singV 1) * lam) • e10n0 5 - (w (singV 2) * lam) • e10n0 4 -
            (w (singV 3) * lam) • e10n0 3) +
          embed10 (w (w2V 0) • e10n0 0 + w (w2V 1) • e10n0 1 + w (w2V 2) • e10n0 2 +
            t1 • c1 + t2 • c2 + t3 • c3 + t4 • c4 + d5 • c5) := by
        rw [← embed10_add]; congr 1
        funext k; fin_cases k
        · simp [e10n0, c1, c2, c3, c4, c5, w23V]
        · simp [e10n0, c1, c2, c3, c4, c5, w23V]
        · simp [e10n0, c1, c2, c3, c4, c5, w23V]
        · simp [e10n0, c1, c2, c3, c4, c5, w23V, t1, d3]; ring
        · simp [e10n0, c1, c2, c3, c4, c5, w23V, t4, d4]; ring
        · simp [e10n0, c1, c2, c3, c4, c5, w23V, d5]; ring
        · simp [e10n0, c1, c2, c3, c4, c5, w23V, hg0']
        · simp [e10n0, c1, c2, c3, c4, c5, w23V, t3]; field_simp [h3]; ring
        · simp [e10n0, c1, c2, c3, c4, c5, w23V, t2]; field_simp [h1]; ring
        · simp [e10n0, c1, c2, c3, c4, c5, w23V]
          apply mul_left_cancel₀ h3
          have hgoal : g 3 * (w (lagW3 3) - (w (singV 0) * (mu * g 1 * g 2) + t4 * g 1)) = 0 := by
            dsimp only [t4, t3, t1, t2, d3, d4, d5]
            have hmul : g 3 * (w (lagW3 3) - (w (singV 0) * (mu * g 1 * g 2) +
                (w (w2V 4) + lam * w (singV 2) - (w (lagW3 1) - g 2 * (w (w2V 3) + lam * w (singV 3) -
                  (w (lagW3 2) - g 3 * (w (w2V 5) + lam * w (singV 1))) / g 1)) / g 3) * g 1)) =
                -(mu * g 1 * g 2 * g 3) * w (singV 0) + -(lam * g 2 * g 3) * w (singV 1) +
                -(lam * g 1 * g 3) * w (singV 2) + -(lam * g 1 * g 2) * w (singV 3) +
                -(g 1 * g 2) * w (w2V 3) + -(g 1 * g 3) * w (w2V 4) + -(g 2 * g 3) * w (w2V 5) +
                g 1 * w (lagW3 1) + g 2 * w (lagW3 2) + g 3 * w (lagW3 3) := by
              field_simp [h1, h3]; ring
            rw [hmul]; exact hcov_exp
          linear_combination hgoal
      rw [hrem, embed10_sub, embed10_sub, embed10_sub]
      funext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdecomp]
    refine (kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).add_mem
      ((kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).add_mem
        ((kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).smul_mem _ hbot)
          ((kerImgClosure S1N0_1 R b).smul_mem _ hs0_mu))
        ((kerImgClosure S1N0_1 R b).smul_mem _ hs1_lam))
      ((kerImgClosure S1N0_1 R b).smul_mem _ hs2_lam))
      ((kerImgClosure S1N0_1 R b).smul_mem _ hs3_lam)) ?_
    exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem
      (W.smul_mem _ he0) (W.smul_mem _ he1)) (W.smul_mem _ he2)) (W.smul_mem _ hc1))
      (W.smul_mem _ hc2)) (W.smul_mem _ hc3)) (W.smul_mem _ hc4)) (W.smul_mem _ hc5)
  · -- Case 3: Proportional `(lam, 0)` (`lam ≠ 0, a 3 = a 4 = a 5 = 0`)!
    push Not at hmu
    have ha3_0 : a 3 = 0 := by rw [ha3_eq, hmu, zero_mul, zero_mul]
    have ha_eq0 : a = ![lam * g 1, lam * g 2, lam * g 3, 0, 0, 0] := by
      rw [ha_eq_vec, hmu]; funext r; fin_cases r <;> simp
    have hs0 : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N0_1 R b := by
      simp only [ha3_0, zero_div, zero_mul, zero_smul, add_zero, embed10_zero, sub_zero] at hs0_lift
      exact hs0_lift
    right; right; left; refine ⟨lam, hlam, ha_eq0, ?_⟩
    intro w htop hg_all h3_eq h4_eq h5_eq
    have hdecomp : w = w bot4V • (Pi.single bot4V (1 : K) : Vertex 4 → K) +
        w (singV 0) • (Pi.single (singV 0) (1 : K) : Vertex 4 → K) +
        w (singV 1) • ((Pi.single (singV 1) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 5)) +
        w (singV 2) • ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 4)) +
        w (singV 3) • ((Pi.single (singV 3) (1 : K) : Vertex 4 → K) - lam • embed10 (e10n0 3)) +
        embed10 (w (w2V 0) • e10n0 0 + w (w2V 1) • e10n0 1 + w (w2V 2) • e10n0 2) := by
      conv_lhs => rw [decomp_v4_off_top_n0 w htop, Fin.sum_univ_four]
      simp only [smul_sub, smul_smul, ← embed10_smul]
      have hrem : embed10 (fun k : Fin 10 ↦ w (w23V k)) =
          embed10 (-(w (singV 1) * lam) • e10n0 5 - (w (singV 2) * lam) • e10n0 4 -
            (w (singV 3) * lam) • e10n0 3) +
          embed10 (w (w2V 0) • e10n0 0 + w (w2V 1) • e10n0 1 + w (w2V 2) • e10n0 2) := by
        rw [← embed10_add]; congr 1
        funext k; fin_cases k
        · simp [e10n0, w23V]
        · simp [e10n0, w23V]
        · simp [e10n0, w23V]
        · simp [e10n0, w23V]; linear_combination h3_eq
        · simp [e10n0, w23V]; linear_combination h4_eq
        · simp [e10n0, w23V]; linear_combination h5_eq
        · simp [e10n0, w23V, hg_all 0]
        · simp [e10n0, w23V, hg_all 1]
        · simp [e10n0, w23V, hg_all 2]
        · simp [e10n0, w23V, hg_all 3]
      rw [hrem, embed10_sub, embed10_sub, neg_smul, ← neg_one_smul K, embed10_smul, neg_one_smul]
      funext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdecomp]
    exact (kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).add_mem
      ((kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).add_mem
        ((kerImgClosure S1N0_1 R b).add_mem ((kerImgClosure S1N0_1 R b).smul_mem _ hbot)
          ((kerImgClosure S1N0_1 R b).smul_mem _ hs0))
        ((kerImgClosure S1N0_1 R b).smul_mem _ hs1_lam))
      ((kerImgClosure S1N0_1 R b).smul_mem _ hs2_lam))
      ((kerImgClosure S1N0_1 R b).smul_mem _ hs3_lam))
      (W.add_mem (W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)) (W.smul_mem _ he2))


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
