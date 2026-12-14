module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VSmallAEngine
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VAltTriples
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorResidual

/-!
# World II, S2, case (T): Complete Closure of `HypWorldIIS2FifthTopPoleLine` (`World2S2VPoleLineClose`)

100% pure-kernel Lean 4 closure of `HypWorldIIS2FifthTopPoleLine K` (and direct reduction
`HypWorldIIS2FifthSing K → HypWorldIIS2FifthTop K`) over any `[Field K] [CharZero K]`:

1. **Exact `rank(MG) ≤ 3` classification (`rank3_classification_MG`):**
   Using 16 explicit `4 × 4` minors of the `10 × 5` weight-2 matrix `MG(G)` (plus `∑ G = 0, G ≠ 0`),
   proves that `∀ j : Fin 5, ¬ Indep4MG Q x f j` forces `G` into the exact 7 families:
   6 rank-3 pairs (`{01,02}, {02,03}, {02,12}, {03,13}, {12,13}, {13,23}`) and the four-term
   rank-3 family `f8` (`c₀ * [0, 1, -1, -1, 1, 0]`).
2. **Exact `rank(MG) ≥ 4` kill (`exists_kill_of_exists_indep4_MG`):**
   Whenever `∃ j₀, Indep4MG Q x f j₀`, for every `r₀ : Fin 4` there exists `(v₂, j, l)` with
   `G v₂ ≠ 0`, `Indep4MG j`, `Indep4MG l`, `l ∉ ins(j, v₂)`, and `col(ins(j, v₂)) = 0`.
3. **Complete `|supp(a)| ≤ 1` pointwise kill (`small_a_cofinite_kill`):**
   - Rank ≥ 4: immediate from `ex4_of_indep4_MG` + `clearLag4_g_eq_zero_or_s_eq_zero`.
   - 6 rank-3 pairs: normal `r₀` via `ex4_of_rank3_zeroSumKer`; special `r₀` via `a r₀ = 0`
     fallback OR `a r₀ ≠ 0` via `ex4_of_w3_inconsistent`.
   - `f8`: `clearLag4_top_ne_zero_or_of_f8` unconditionally forces `clearLag4_g(2, v₂) = 0`; then
     `ex4(2, ζ)` (via `ex4_of_rank3_zeroSumKer` / `ex4_of_f8_subcase2c_nonzero`) OR the explicit
     3-coordinate Twin 1 / Twin 2 limit vectors `(η₀, η₁)` via `eval_pG2Poly_eq_zero_of_clearLag4_of_limit`.
4. **Final closure theorems (`hypWorldIIS2FifthTopPoleLine_close`, `hypWorldIIS2FifthTop_of_sing_direct`):**
   Combines `two_nz_a_cofinite_kill` (`|supp(a)| ≥ 2`) and `small_a_cofinite_kill` (`|supp(a)| ≤ 1`)
   into `false_of_cofinite_pointwise_kill`, discharging `HypWorldIIS2FifthTopPoleLine K` unconditionally!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. Exact `rank(MG) ≤ 3` classification (`rank3_classification_MG`) -/

/-- Any `4 × 4` submatrix of `MG` avoiding column `j` has determinant `0` when `¬ Indep4MG Q x f j`. -/
private theorem det4_MG_eq_zero {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f : K}
    {j : Fin 5} (hno : ¬ Indep4MG Q x f j)
    (rows : Fin 4 → Vertex 5) (hrows : ∀ a : Fin 4, Cube.weight (rows a) = 2)
    (cols : Fin 4 → Fin 5) (hcols_inj : Function.Injective cols) (hcols_ne : ∀ b : Fin 4, cols b ≠ j) :
    (Matrix.of fun a b : Fin 4 ↦ poleCoefV5 Q x f (cols b) (rows a)).det = 0 := by
  classical
  unfold Indep4MG at hno
  push Not at hno
  obtain ⟨v, hvj, hvMG, hvne⟩ := hno
  -- `cols` bijects onto `Finset.univ.erase j`
  have hcover : Finset.univ.image cols = Finset.univ.erase j := by
    have hsub : Finset.univ.image cols ⊆ Finset.univ.erase j := by
      intro m hm
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_erase.mpr ⟨hcols_ne b, Finset.mem_univ _⟩
    have hcard : (Finset.univ.image cols).card = (Finset.univ.erase j).card := by
      rw [Finset.card_image_of_injective _ hcols_inj, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  let w : Fin 4 → K := fun b ↦ v (cols b)
  have hwne : w ≠ 0 := by
    intro hw0
    apply hvne; funext m
    by_cases hm : m = j
    · subst hm; exact hvj
    · have hmem : m ∈ Finset.univ.image cols := by
        rw [hcover]; exact Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hmem
      exact congrFun hw0 b
  set A : Matrix (Fin 4) (Fin 4) K := Matrix.of fun a b ↦ poleCoefV5 Q x f (cols b) (rows a)
  have hAw : A.mulVec w = 0 := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A, Matrix.of_apply, w]
    have h0 := hvMG (rows a) (hrows a)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hvj, mul_zero, zero_add, ← hcover,
      Finset.sum_image (fun b₁ _ b₂ _ h ↦ hcols_inj h)] at h0
    exact h0
  by_contra hdet
  have hadj := Matrix.adjugate_mul A
  have h1 := congrArg (fun M ↦ M.mulVec w) hadj
  rw [← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_zero] at h1
  have hsm : (A.det • (1 : Matrix (Fin 4) (Fin 4) K)).mulVec w = A.det • w := by
    ext k; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hsm] at h1
  exact hwne (funext fun b ↦ (mul_eq_zero.mp (by simpa using congrFun h1.symm b)).resolve_left hdet)

/-- The 7 exact `rank(MG) ≤ 3` families with `∑ G = 0, G ≠ 0`. -/
def Rank3Family (G : Vertex 4 → K) : Prop :=
  ∃ c₀ : K, c₀ ≠ 0 ∧ (
    (G (pairV 0 1) = c₀ ∧ G (pairV 0 2) = -c₀ ∧ G (pairV 0 3) = 0 ∧
      G (pairV 1 2) = 0 ∧ G (pairV 1 3) = 0 ∧ G (pairV 2 3) = 0) ∨
    (G (pairV 0 1) = 0 ∧ G (pairV 0 2) = c₀ ∧ G (pairV 0 3) = -c₀ ∧
      G (pairV 1 2) = 0 ∧ G (pairV 1 3) = 0 ∧ G (pairV 2 3) = 0) ∨
    (G (pairV 0 1) = 0 ∧ G (pairV 0 2) = c₀ ∧ G (pairV 0 3) = 0 ∧
      G (pairV 1 2) = -c₀ ∧ G (pairV 1 3) = 0 ∧ G (pairV 2 3) = 0) ∨
    (G (pairV 0 1) = 0 ∧ G (pairV 0 2) = 0 ∧ G (pairV 0 3) = c₀ ∧
      G (pairV 1 2) = 0 ∧ G (pairV 1 3) = -c₀ ∧ G (pairV 2 3) = 0) ∨
    (G (pairV 0 1) = 0 ∧ G (pairV 0 2) = 0 ∧ G (pairV 0 3) = 0 ∧
      G (pairV 1 2) = c₀ ∧ G (pairV 1 3) = -c₀ ∧ G (pairV 2 3) = 0) ∨
    (G (pairV 0 1) = 0 ∧ G (pairV 0 2) = 0 ∧ G (pairV 0 3) = 0 ∧
      G (pairV 1 2) = 0 ∧ G (pairV 1 3) = c₀ ∧ G (pairV 2 3) = -c₀) ∨
    (G (pairV 0 1) = 0 ∧ G (pairV 0 2) = c₀ ∧ G (pairV 0 3) = -c₀ ∧
      G (pairV 1 2) = -c₀ ∧ G (pairV 1 3) = c₀ ∧ G (pairV 2 3) = 0))

private theorem det_fin_four_pl {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
               M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
               M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
               M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
               M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one, show (-1 : R) ^ 2 = 1 by ring,
    show (-1 : R) ^ 3 = -1 by ring,
    show Fin.succ (0 : Fin 3) = (1 : Fin 4) by decide,
    show Fin.succ (1 : Fin 3) = (2 : Fin 4) by decide,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) by decide,
    show Fin.succAbove (0 : Fin 4) 0 = 1 by decide,
    show Fin.succAbove (0 : Fin 4) 1 = 2 by decide,
    show Fin.succAbove (0 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (1 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (1 : Fin 4) 1 = 2 by decide,
    show Fin.succAbove (1 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (2 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (2 : Fin 4) 1 = 1 by decide,
    show Fin.succAbove (2 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (3 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (3 : Fin 4) 1 = 1 by decide,
    show Fin.succAbove (3 : Fin 4) 2 = 2 by decide]
  ring

set_option maxHeartbeats 800000 in
/-- **Exact `rank(MG) ≤ 3` classification:** if `∑ G = 0`, `G ≠ 0`, and `∀ j, ¬ Indep4MG Q x f j`,
then `Rank3Family (poleCoef Q x f)`. -/
theorem rank3_classification_MG {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f : K}
    (hsum : poleCoef Q x f (pairV 0 1) + poleCoef Q x f (pairV 0 2) + poleCoef Q x f (pairV 0 3) +
      poleCoef Q x f (pairV 1 2) + poleCoef Q x f (pairV 1 3) + poleCoef Q x f (pairV 2 3) = 0)
    (hne0 : poleCoef Q x f (pairV 0 1) ≠ 0 ∨ poleCoef Q x f (pairV 0 2) ≠ 0 ∨
      poleCoef Q x f (pairV 0 3) ≠ 0 ∨ poleCoef Q x f (pairV 1 2) ≠ 0 ∨
      poleCoef Q x f (pairV 1 3) ≠ 0 ∨ poleCoef Q x f (pairV 2 3) ≠ 0)
    (hno4 : ∀ j : Fin 5, ¬ Indep4MG Q x f j) :
    Rank3Family (poleCoef Q x f) := by
  set G := poleCoef Q x f
  set g01 := G (pairV 0 1); set g02 := G (pairV 0 2); set g03 := G (pairV 0 3)
  set g12 := G (pairV 1 2); set g13 := G (pairV 1 3); set g23 := G (pairV 2 3)
  -- Helper evaluating any 4×4 minor of `MG` using `Matrix.det_fin_four`
  have minor : ∀ (j : Fin 5) (r0 r1 r2 r3 : Vertex 5) (c0 c1 c2 c3 : Fin 5),
      Cube.weight r0 = 2 → Cube.weight r1 = 2 → Cube.weight r2 = 2 → Cube.weight r3 = 2 →
      Function.Injective ![c0, c1, c2, c3] →
      (∀ b : Fin 4, (![c0, c1, c2, c3] : Fin 4 → Fin 5) b ≠ j) →
      (Matrix.of fun a b : Fin 4 ↦
        poleCoefV5 Q x f ((![c0, c1, c2, c3] : Fin 4 → Fin 5) b)
          ((![r0, r1, r2, r3] : Fin 4 → Vertex 5) a)).det = 0 := by
    intro j r0 r1 r2 r3 c0 c1 c2 c3 hr0 hr1 hr2 hr3 hinj hne
    refine det4_MG_eq_zero (hno4 j) ![r0, r1, r2, r3] (fun a ↦ by fin_cases a <;> assumption)
      ![c0, c1, c2, c3] hinj hne
  -- Compute our 16 minimal minors!
  have mk_inj : ∀ c0 c1 c2 c3 : Fin 5, c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      Function.Injective ![c0, c1, c2, c3] := by
    intro c0 c1 c2 c3 h01 h02 h03 h12 h13 h23 a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab <;>
      first | rfl | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)
  -- Helper: evaluate `poleCoefV5` on each of the 10 wt-2 vertices!
  have e_01 : ∀ m, poleCoefV5 Q x f m (v5Of [0, 1]) = if m = 0 ∨ m = 1 then 0 else g01 := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
    · simp [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 1]) (by decide)]
    · simp [poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [0, 1]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide), g01, G]
    · simp [poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide), g01, G]
    · simp [poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide), g01, G]
  have e_02 : ∀ m, poleCoefV5 Q x f m (v5Of [0, 2]) =
      if m = 1 then g01 else if m = 3 ∨ m = 4 then g02 else 0 := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
    · simp [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide), g01, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide), g02, G]
    · simp [poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide), g02, G]
  have e_03 : ∀ m, poleCoefV5 Q x f m (v5Of [0, 3]) =
      if m = 1 ∨ m = 2 then g02 else if m = 4 then g03 else 0 := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
    · simp [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide), g02, G]
    · simp [poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide), g02, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide), g03, G]
  have e_04 : ∀ m, poleCoefV5 Q x f m (v5Of [0, 4]) = if m = 0 ∨ m = 4 then 0 else g03 := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
    · simp [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide), g03, G]
    · simp [poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide), g03, G]
    · simp [poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide), g03, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide)]
  have e_12 : ∀ m, poleCoefV5 Q x f m (v5Of [1, 2]) =
      if m = 0 then g01 else if m = 3 ∨ m = 4 then g12 else 0 := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
    · simp [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide), g01, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 2]) (by decide)]
    · simp [poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide), g12, G]
    · simp [poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide), g12, G]
  have e_13 : ∀ m, poleCoefV5 Q x f m (v5Of [1, 3]) =
      if m = 0 then g02 else if m = 2 then g12 else if m = 4 then g13 else 0 := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
    · simp [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide), g02, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide), g12, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide), g13, G]
  have e_14 : ∀ m, poleCoefV5 Q x f m (v5Of [1, 4]) =
      if m = 0 then g03 else if m = 2 ∨ m = 3 then g13 else 0 := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
    · simp [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide), g03, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 4]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide), g13, G]
    · simp [poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide), g13, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide)]
  have e_23 : ∀ m, poleCoefV5 Q x f m (v5Of [2, 3]) =
      if m = 0 ∨ m = 1 then g12 else if m = 4 then g23 else 0 := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
    · simp [poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide), g12, G]
    · simp [poleCoefV5_eq_of_false Q x f 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide), g12, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 3]) (by decide)]
    · simp [poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [2, 3]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide), g23, G]
  have e_24 : ∀ m, poleCoefV5 Q x f m (v5Of [2, 4]) =
      if m = 0 ∨ m = 1 then g13 else if m = 3 then g23 else 0 := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
    · simp [poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide), g13, G]
    · simp [poleCoefV5_eq_of_false Q x f 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide), g13, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 4]) (by decide)]
    · simp [poleCoefV5_eq_of_false Q x f 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide), g23, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [2, 4]) (by decide)]
  have e_34 : ∀ m, poleCoefV5 Q x f m (v5Of [3, 4]) = if m = 3 ∨ m = 4 then 0 else g23 := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
    · simp [poleCoefV5_eq_of_false Q x f 0 (v5Of [3, 4]) (pairV 2 3) (by decide) (by decide) (by decide), g23, G]
    · simp [poleCoefV5_eq_of_false Q x f 1 (v5Of [3, 4]) (pairV 2 3) (by decide) (by decide) (by decide), g23, G]
    · simp [poleCoefV5_eq_of_false Q x f 2 (v5Of [3, 4]) (pairV 2 3) (by decide) (by decide) (by decide), g23, G]
    · simp [poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [3, 4]) (by decide)]
    · simp [poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [3, 4]) (by decide)]
  -- Case split 1: `g01 ≠ 0`
  by_cases hg01 : g01 ≠ 0
  · have m1 : g01 ^ 3 * g03 = 0 := by
      have h := minor 2 (v5Of [0, 1]) (v5Of [0, 2]) (v5Of [0, 3]) (v5Of [1, 2]) 0 1 3 4
        (by decide) (by decide) (by decide) (by decide)
        (mk_inj 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by intro b; fin_cases b <;> decide)
      rw [det_fin_four_pl] at h
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        e_01, e_02, e_03, e_12, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte] at h
      linear_combination h
    have m2 : g01 ^ 3 * g13 = 0 := by
      have h := minor 2 (v5Of [0, 1]) (v5Of [0, 2]) (v5Of [1, 2]) (v5Of [1, 3]) 0 1 3 4
        (by decide) (by decide) (by decide) (by decide)
        (mk_inj 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by intro b; fin_cases b <;> decide)
      rw [det_fin_four_pl] at h
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        e_01, e_02, e_12, e_13, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte] at h
      linear_combination -h
    have m3 : g01 ^ 3 * g23 = 0 := by
      have h := minor 2 (v5Of [0, 1]) (v5Of [0, 2]) (v5Of [1, 2]) (v5Of [2, 3]) 0 1 3 4
        (by decide) (by decide) (by decide) (by decide)
        (mk_inj 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by intro b; fin_cases b <;> decide)
      rw [det_fin_four_pl] at h
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        e_01, e_02, e_12, e_23, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte] at h
      linear_combination -h
    have m4 : g01 ^ 2 * g02 * (g01 + g02) = 0 := by
      have h := minor 4 (v5Of [0, 1]) (v5Of [0, 2]) (v5Of [0, 3]) (v5Of [1, 2]) 0 1 2 3
        (by decide) (by decide) (by decide) (by decide)
        (mk_inj 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by intro b; fin_cases b <;> decide)
      rw [det_fin_four_pl] at h
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        e_01, e_02, e_03, e_12, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte] at h
      linear_combination -h
    have m5 : g01 ^ 2 * g12 * (g02 + g12) = 0 := by
      have h := minor 4 (v5Of [0, 1]) (v5Of [0, 2]) (v5Of [1, 2]) (v5Of [2, 3]) 0 1 2 3
        (by decide) (by decide) (by decide) (by decide)
        (mk_inj 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by intro b; fin_cases b <;> decide)
      rw [det_fin_four_pl] at h
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        e_01, e_02, e_12, e_23, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte] at h
      linear_combination h
    have h03 : g03 = 0 := (mul_eq_zero.mp m1).resolve_left (pow_ne_zero 3 hg01)
    have h13 : g13 = 0 := (mul_eq_zero.mp m2).resolve_left (pow_ne_zero 3 hg01)
    have h23 : g23 = 0 := (mul_eq_zero.mp m3).resolve_left (pow_ne_zero 3 hg01)
    rcases mul_eq_zero.mp m4 with h4a | h012
    · have h02 : g02 = 0 := (mul_eq_zero.mp h4a).resolve_left (pow_ne_zero 2 hg01)
      have h12 : g12 = -g01 := by linear_combination hsum - h02 - h03 - h13 - h23
      rw [h02, h12] at m5
      have hpow : g01 ^ 4 = 0 := by linear_combination m5
      exact absurd (eq_zero_of_pow_eq_zero hpow) hg01
    · have h02 : g02 = -g01 := by linear_combination h012
      have h12 : g12 = 0 := by linear_combination hsum - h012 - h03 - h13 - h23
      exact ⟨g01, hg01, Or.inl ⟨rfl, h02, h03, h12, h13, h23⟩⟩
  · push Not at hg01
    -- Case split 2: `g01 = 0`, `g23 ≠ 0`
    by_cases hg23 : g23 ≠ 0
    · have m6 : g02 * g23 ^ 3 = 0 := by
        have h := minor 2 (v5Of [0, 3]) (v5Of [2, 3]) (v5Of [2, 4]) (v5Of [3, 4]) 0 1 3 4
          (by decide) (by decide) (by decide) (by decide)
          (mk_inj 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by intro b; fin_cases b <;> decide)
        rw [det_fin_four_pl] at h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          e_03, e_23, e_24, e_34, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte] at h
        linear_combination h
      have m7 : g03 * g23 ^ 3 = 0 := by
        have h := minor 2 (v5Of [0, 4]) (v5Of [2, 3]) (v5Of [2, 4]) (v5Of [3, 4]) 0 1 3 4
          (by decide) (by decide) (by decide) (by decide)
          (mk_inj 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by intro b; fin_cases b <;> decide)
        rw [det_fin_four_pl] at h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          e_04, e_23, e_24, e_34, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte] at h
        linear_combination h
      have m8 : g12 ^ 2 * g23 * (g12 + g13) = 0 := by
        have h := minor 1 (v5Of [1, 2]) (v5Of [1, 3]) (v5Of [2, 3]) (v5Of [2, 4]) 0 2 3 4
          (by decide) (by decide) (by decide) (by decide)
          (mk_inj 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by intro b; fin_cases b <;> decide)
        rw [det_fin_four_pl] at h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          e_12, e_13, e_23, e_24, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, hg01] at h
        linear_combination h
      have m9 : g13 * g12 * g23 * (g12 + g13) = 0 := by
        have h := minor 1 (v5Of [1, 2]) (v5Of [1, 4]) (v5Of [2, 3]) (v5Of [2, 4]) 0 2 3 4
          (by decide) (by decide) (by decide) (by decide)
          (mk_inj 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by intro b; fin_cases b <;> decide)
        rw [det_fin_four_pl] at h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          e_12, e_14, e_23, e_24, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, hg01] at h
        linear_combination h
      have h02 : g02 = 0 := (mul_eq_zero.mp m6).resolve_right (pow_ne_zero 3 hg23)
      have h03 : g03 = 0 := (mul_eq_zero.mp m7).resolve_right (pow_ne_zero 3 hg23)
      have h123 : g12 + g13 = -g23 := by linear_combination hsum - hg01 - h02 - h03
      have h123_ne : g12 + g13 ≠ 0 := by rw [h123]; exact neg_ne_zero.mpr hg23
      have h12sq : g12 ^ 2 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp m8).resolve_right h123_ne)).resolve_right hg23
      have h12 : g12 = 0 := eq_zero_of_pow_eq_zero h12sq
      have h13 : g13 = -g23 := by linear_combination h123 - h12
      exact ⟨-g23, neg_ne_zero.mpr hg23, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hg01, h02, h03, h12, h13, by ring⟩)))))⟩
    · push Not at hg23
      -- Case split 3: `g01 = 0 ∧ g23 = 0` (`g02 + g03 + g12 + g13 = 0`)
      have hsum4 : g02 + g03 + g12 + g13 = 0 := by linear_combination hsum - hg01 - hg23
      have m10 : g02 ^ 2 * g12 * (g02 + g12) = 0 := by
        have h := minor 4 (v5Of [0, 2]) (v5Of [0, 3]) (v5Of [1, 3]) (v5Of [2, 3]) 0 1 2 3
          (by decide) (by decide) (by decide) (by decide)
          (mk_inj 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by intro b; fin_cases b <;> decide)
        rw [det_fin_four_pl] at h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          e_02, e_03, e_13, e_23, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, hg01] at h
        linear_combination -h
      have m11 : g02 ^ 2 * g03 * (g02 + g03) = 0 := by
        have h := minor 2 (v5Of [0, 2]) (v5Of [0, 3]) (v5Of [0, 4]) (v5Of [1, 3]) 0 1 3 4
          (by decide) (by decide) (by decide) (by decide)
          (mk_inj 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by intro b; fin_cases b <;> decide)
        rw [det_fin_four_pl] at h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          e_02, e_03, e_04, e_13, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, hg01] at h
        linear_combination -h
      have m12 : g03 * g13 ^ 2 * (g03 + g13) = 0 := by
        have h := minor 3 (v5Of [0, 4]) (v5Of [1, 3]) (v5Of [1, 4]) (v5Of [2, 4]) 0 1 2 4
          (by decide) (by decide) (by decide) (by decide)
          (mk_inj 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by intro b; fin_cases b <;> decide)
        rw [det_fin_four_pl] at h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          e_04, e_13, e_14, e_24, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, hg23] at h
        linear_combination h
      have m13 : g12 * g13 ^ 2 * (g02 + g03) = 0 := by
        have h := minor 2 (v5Of [1, 2]) (v5Of [1, 3]) (v5Of [1, 4]) (v5Of [2, 4]) 0 1 3 4
          (by decide) (by decide) (by decide) (by decide)
          (mk_inj 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by intro b; fin_cases b <;> decide)
        rw [det_fin_four_pl] at h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          e_12, e_13, e_14, e_24, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, hg01, hg23] at h
        linear_combination h
      have m14 : g02 ^ 2 * (g02 * g13 - g03 * g12) = 0 := by
        have h := minor 4 (v5Of [0, 2]) (v5Of [0, 3]) (v5Of [1, 3]) (v5Of [1, 4]) 0 1 2 3
          (by decide) (by decide) (by decide) (by decide)
          (mk_inj 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by intro b; fin_cases b <;> decide)
        rw [det_fin_four_pl] at h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          e_02, e_03, e_13, e_14, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, hg01] at h
        linear_combination h
      have m15 : g03 * g12 * (g02 * g13 - g03 * g12) = 0 := by
        have h := minor 4 (v5Of [0, 4]) (v5Of [1, 2]) (v5Of [1, 3]) (v5Of [1, 4]) 0 1 2 3
          (by decide) (by decide) (by decide) (by decide)
          (mk_inj 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by intro b; fin_cases b <;> decide)
        rw [det_fin_four_pl] at h
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          e_04, e_12, e_13, e_14, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, hg01] at h
        linear_combination -h
      by_cases hg02 : g02 ≠ 0
      · have hdet0 : g02 * g13 - g03 * g12 = 0 := (mul_eq_zero.mp m14).resolve_left (pow_ne_zero 2 hg02)
        rcases mul_eq_zero.mp m10 with h10a | h0212
        · -- `g12 = 0`
          have h12 : g12 = 0 := (mul_eq_zero.mp h10a).resolve_left (pow_ne_zero 2 hg02)
          rw [h12, mul_zero, sub_zero] at hdet0
          have h13 : g13 = 0 := (mul_eq_zero.mp hdet0).resolve_left hg02
          have h03 : g03 = -g02 := by linear_combination hsum4 - h12 - h13
          exact ⟨g02, hg02, Or.inr (Or.inl ⟨hg01, rfl, h03, h12, h13, hg23⟩)⟩
        · -- `g02 + g12 = 0`, so `g12 = -g02` and `g03 + g13 = 0`
          have h12 : g12 = -g02 := by linear_combination h0212
          rcases mul_eq_zero.mp m11 with h11a | h0203
          · have h03 : g03 = 0 := (mul_eq_zero.mp h11a).resolve_left (pow_ne_zero 2 hg02)
            have h13 : g13 = 0 := by linear_combination hsum4 - h0212 - h03
            exact ⟨g02, hg02, Or.inr (Or.inr (Or.inl ⟨hg01, rfl, h03, h12, h13, hg23⟩))⟩
          · have h03 : g03 = -g02 := by linear_combination h0203
            have h13 : g13 = g02 := by linear_combination hsum4 - h0212 - h03
            exact ⟨g02, hg02, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hg01, rfl, h03, h12, h13, hg23⟩)))))⟩
      · push Not at hg02
        -- Now `g01 = g02 = g23 = 0`, so `g03 + g12 + g13 = 0`!
        rw [hg02, zero_mul, zero_sub] at m15
        have h0312 : g03 * g12 = 0 := by
          have hsq : (g03 * g12) ^ 2 = 0 := by linear_combination -m15
          exact eq_zero_of_pow_eq_zero hsq
        rcases mul_eq_zero.mp h0312 with h03 | h12
        · -- `g03 = 0`, so `g12 + g13 = 0`!
          have h13 : g13 = -g12 := by linear_combination hsum4 - hg02 - h03
          have hg12 : g12 ≠ 0 := by
            intro h12z
            have h13z : g13 = 0 := by rw [h13, h12z, neg_zero]
            rcases hne0 with h | h | h | h | h | h
            · exact h hg01
            · exact h hg02
            · exact h h03
            · exact h h12z
            · exact h h13z
            · exact h hg23
          exact ⟨g12, hg12, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hg01, hg02, h03, rfl, h13, hg23⟩))))⟩
        · -- `g12 = 0`, so `g03 + g13 = 0`!
          have h13 : g13 = -g03 := by linear_combination hsum4 - hg02 - h12
          have hg03 : g03 ≠ 0 := by
            intro h03z
            have h13z : g13 = 0 := by rw [h13, h03z, neg_zero]
            rcases hne0 with h | h | h | h | h | h
            · exact h hg01
            · exact h hg02
            · exact h h03z
            · exact h h12
            · exact h h13z
            · exact h hg23
          exact ⟨g03, hg03, Or.inr (Or.inr (Or.inr (Or.inl ⟨hg01, hg02, rfl, h12, h13, hg23⟩)))⟩

/-! ### 2. Exact `rank(MG) ≥ 4` kill (`exists_kill_of_exists_indep4_MG`) -/

/-- Helper predicate: `col(S₀) = 0` for `supp(a) ⊆ {r₀}`. -/
def ColZeroAt (S₀ : Vertex 5) (r₀ : Fin 4) : Prop :=
  ∀ m : Fin 5, S₀ m = false → Fin.removeNth m S₀ ≠ lagW3 r₀

theorem colZeroAt_imp_poleCoefV5_eq_zero {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f : K}
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    {r₀ : Fin 4} (ha0 : ∀ r : Fin 4, r ≠ r₀ → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    {S₀ : Vertex 5} (hS₀ : Cube.weight S₀ = 3) (hcz : ColZeroAt S₀ r₀)
    (m : Fin 5) (z : K) : poleCoefV5 Q x z m S₀ = 0 := by
  unfold poleCoefV5
  split_ifs with h
  · have hw : Cube.weight (Fin.removeNth m S₀) = 3 := by
      have : ∀ (m : Fin 5) (S : Vertex 5), Cube.weight S = 3 → S m = false →
          Cube.weight (Fin.removeNth m S) = 3 := by decide
      exact this m S₀ hS₀ h.1
    have hlag : ∃ r : Fin 4, Fin.removeNth m S₀ = lagW3 r := by
      have : ∀ v : Vertex 4, Cube.weight v = 3 → ∃ r : Fin 4, v = lagW3 r := by decide
      exact this _ hw
    obtain ⟨r, hr⟩ := hlag
    have hne : r ≠ r₀ := fun heq ↦ hcz m h.1 (by rw [hr, heq])
    rw [hr]; unfold poleCoef; rw [hE3 r, ha0 r hne]; ring
  · rfl

private def colZeroAtB (S : Vertex 5) (r₀ : Fin 4) : Bool :=
  (S 0 != false || Fin.removeNth 0 S != lagW3 r₀) &&
  (S 1 != false || Fin.removeNth 1 S != lagW3 r₀) &&
  (S 2 != false || Fin.removeNth 2 S != lagW3 r₀) &&
  (S 3 != false || Fin.removeNth 3 S != lagW3 r₀) &&
  (S 4 != false || Fin.removeNth 4 S != lagW3 r₀)

private theorem colZeroAt_of_bool {S : Vertex 5} {r₀ : Fin 4} (h : colZeroAtB S r₀ = true) :
    ColZeroAt S r₀ := by
  intro m hm heq
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with
    rfl | rfl | rfl | rfl | rfl <;>
    simp [colZeroAtB, hm, heq] at h

private theorem wt2_v5_cases_pl (S₂ : Vertex 5) (h : Cube.weight S₂ = 2) :
    S₂ = v5Of [0, 1] ∨ S₂ = v5Of [0, 2] ∨ S₂ = v5Of [0, 3] ∨ S₂ = v5Of [0, 4] ∨
    S₂ = v5Of [1, 2] ∨ S₂ = v5Of [1, 3] ∨ S₂ = v5Of [1, 4] ∨ S₂ = v5Of [2, 3] ∨
    S₂ = v5Of [2, 4] ∨ S₂ = v5Of [3, 4] := by
  revert S₂; decide

private theorem wt2_v4_cases_pl (v : Vertex 4) (h : Cube.weight v = 2) :
    v = pairV 0 1 ∨ v = pairV 0 2 ∨ v = pairV 0 3 ∨
    v = pairV 1 2 ∨ v = pairV 1 3 ∨ v = pairV 2 3 := by
  revert v; decide

private theorem wt3_ins_pl (j : Fin 5) (v : Vertex 4) (h : Cube.weight v = 2) :
    Cube.weight (Fin.insertNth j true v : Vertex 5) = 3 := by
  revert j v; decide

private theorem wt3_rem_pl (m : Fin 5) (S : Vertex 5) (h1 : Cube.weight S = 3) (h2 : S m = false) :
    Cube.weight (Fin.removeNth m S) = 3 := by
  revert m S; decide

private theorem wt3_eq_lagW3_pl (v : Vertex 4) (h : Cube.weight v = 3) :
    ∃ r : Fin 4, v = lagW3 r := by
  revert v; decide

private theorem filt_wt2_v4_pl :
    (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = 2) =
      {pairV 0 1, pairV 0 2, pairV 0 3, pairV 1 2, pairV 1 3, pairV 2 3} := by
  decide

private theorem check_MG_eq_zero_pl {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f : K}
    (u : Fin 5 → K)
    (e0 : (u 2 + u 3 + u 4) * poleCoef Q x f (pairV 0 1) = 0)
    (e1 : u 1 * poleCoef Q x f (pairV 0 1) + (u 3 + u 4) * poleCoef Q x f (pairV 0 2) = 0)
    (e2 : (u 1 + u 2) * poleCoef Q x f (pairV 0 2) + u 4 * poleCoef Q x f (pairV 0 3) = 0)
    (e3 : (u 1 + u 2 + u 3) * poleCoef Q x f (pairV 0 3) = 0)
    (e4 : u 0 * poleCoef Q x f (pairV 0 1) + (u 3 + u 4) * poleCoef Q x f (pairV 1 2) = 0)
    (e5 : u 0 * poleCoef Q x f (pairV 0 2) + u 2 * poleCoef Q x f (pairV 1 2) +
      u 4 * poleCoef Q x f (pairV 1 3) = 0)
    (e6 : u 0 * poleCoef Q x f (pairV 0 3) + (u 2 + u 3) * poleCoef Q x f (pairV 1 3) = 0)
    (e7 : (u 0 + u 1) * poleCoef Q x f (pairV 1 2) + u 4 * poleCoef Q x f (pairV 2 3) = 0)
    (e8 : (u 0 + u 1) * poleCoef Q x f (pairV 1 3) + u 3 * poleCoef Q x f (pairV 2 3) = 0)
    (e9 : (u 0 + u 1 + u 2) * poleCoef Q x f (pairV 2 3) = 0) :
    ∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * u m = 0 := by
  intro S₂ hS₂
  rw [Fin.sum_univ_five]
  rcases wt2_v5_cases_pl S₂ hS₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide),
      poleCoefV5_eq_of_false Q x f 2 _ (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 3 _ (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 4 _ (pairV 0 1) (by decide) (by decide) (by decide)]; linear_combination e0
  · rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
      poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide),
      poleCoefV5_eq_of_false Q x f 3 _ (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 4 _ (pairV 0 2) (by decide) (by decide) (by decide)]; linear_combination e1
  · rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
      poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 2 _ (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide),
      poleCoefV5_eq_of_false Q x f 4 _ (pairV 0 3) (by decide) (by decide) (by decide)]; linear_combination e2
  · rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
      poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 2 _ (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 3 _ (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)]; linear_combination e3
  · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide),
      poleCoefV5_eq_of_false Q x f 3 _ (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 4 _ (pairV 1 2) (by decide) (by decide) (by decide)]; linear_combination e4
  · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide),
      poleCoefV5_eq_of_false Q x f 2 _ (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide),
      poleCoefV5_eq_of_false Q x f 4 _ (pairV 1 3) (by decide) (by decide) (by decide)]; linear_combination e5
  · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide),
      poleCoefV5_eq_of_false Q x f 2 _ (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 3 _ (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)]; linear_combination e6
  · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 1 _ (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide),
      poleCoefV5_eq_of_false Q x f 4 _ (pairV 2 3) (by decide) (by decide) (by decide)]; linear_combination e7
  · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 1 _ (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide),
      poleCoefV5_eq_of_false Q x f 3 _ (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)]; linear_combination e8
  · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 1 _ (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 2 _ (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)]; linear_combination e9

/-- Helper: none of the 7 `Rank3Family` shapes can have `Indep4MG Q x f j₀`. -/
private theorem not_indep4_of_rank3Family {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f : K}
    (hfam : Rank3Family (poleCoef Q x f)) (j₀ : Fin 5) : ¬ Indep4MG Q x f j₀ := by
  intro hind
  have hwt2 : ∀ S₂ : Vertex 5, Cube.weight S₂ = 2 →
      S₂ = v5Of [0, 1] ∨ S₂ = v5Of [0, 2] ∨ S₂ = v5Of [0, 3] ∨ S₂ = v5Of [0, 4] ∨
      S₂ = v5Of [1, 2] ∨ S₂ = v5Of [1, 3] ∨ S₂ = v5Of [1, 4] ∨ S₂ = v5Of [2, 3] ∨
      S₂ = v5Of [2, 4] ∨ S₂ = v5Of [3, 4] := by
    have : ∀ S₂ : Vertex 5, Cube.weight S₂ = 2 →
        S₂ = v5Of [0, 1] ∨ S₂ = v5Of [0, 2] ∨ S₂ = v5Of [0, 3] ∨ S₂ = v5Of [0, 4] ∨
        S₂ = v5Of [1, 2] ∨ S₂ = v5Of [1, 3] ∨ S₂ = v5Of [1, 4] ∨ S₂ = v5Of [2, 3] ∨
        S₂ = v5Of [2, 4] ∨ S₂ = v5Of [3, 4] := by decide
    exact this
  -- Given a nonzero vector `v : Fin 5 → K` with `v j₀ = 0` and `MG * v = 0`, `hind` gives `False`!
  have kill_vec : ∀ (v : Fin 5 → K), v j₀ = 0 → (∃ m, v m ≠ 0) →
      (∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * v m = 0) →
      False := by
    intro v hvj ⟨m, hvm⟩ hvMG
    exact hvm (by simpa using congrFun (hind v hvj hvMG) m)
  -- For each of the 7 families, exhibit a 2D kernel basis `{u1, u2}` and take `u2 j₀ • u1 - u1 j₀ • u2` (or whichever has 0 at j₀)!
  have kill_2d : ∀ (u1 u2 : Fin 5 → K),
      (∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * u1 m = 0) →
      (∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * u2 m = 0) →
      (∃ m1 m2 : Fin 5, u1 m1 * u2 m2 - u1 m2 * u2 m1 ≠ 0) → False := by
    intro u1 u2 hu1 hu2 ⟨m1, m2, hdet⟩
    by_cases h1 : u1 j₀ = 0
    · refine kill_vec u1 h1 ?_ hu1
      by_contra hall; push Not at hall
      exact hdet (by rw [hall m1, hall m2]; ring)
    · let v : Fin 5 → K := fun m ↦ u1 j₀ * u2 m - u2 j₀ * u1 m
      refine kill_vec v (by dsimp only [v]; ring) ?_ (fun S₂ hS₂ ↦ ?_)
      · by_contra hall; push Not at hall
        have hm1 := hall m1; have hm2 := hall m2
        dsimp only [v] at hm1 hm2
        have hmul : u1 j₀ * (u1 m1 * u2 m2 - u1 m2 * u2 m1) = 0 := by
          linear_combination u1 m1 * hm2 - u1 m2 * hm1
        exact hdet ((mul_eq_zero.mp hmul).resolve_left h1)
      · have h1' := hu1 S₂ hS₂; have h2' := hu2 S₂ hS₂
        dsimp only [v]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have ha : ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * (u1 j₀ * u2 m) =
            u1 j₀ * ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * u2 m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        have hb : ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * (u2 j₀ * u1 m) =
            u2 j₀ * ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * u1 m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [ha, hb, h1', h2']; ring
  -- Evaluate `∑ m, poleCoefV5 Q x f m S₂ * u m = 0` on all 10 wt-2 vertices cleanly!
  have check_MG : ∀ (u : Fin 5 → K),
      let G := poleCoef Q x f
      (u 2 + u 3 + u 4) * G (pairV 0 1) = 0 →
      u 1 * G (pairV 0 1) + (u 3 + u 4) * G (pairV 0 2) = 0 →
      (u 1 + u 2) * G (pairV 0 2) + u 4 * G (pairV 0 3) = 0 →
      (u 1 + u 2 + u 3) * G (pairV 0 3) = 0 →
      u 0 * G (pairV 0 1) + (u 3 + u 4) * G (pairV 1 2) = 0 →
      u 0 * G (pairV 0 2) + u 2 * G (pairV 1 2) + u 4 * G (pairV 1 3) = 0 →
      u 0 * G (pairV 0 3) + (u 2 + u 3) * G (pairV 1 3) = 0 →
      (u 0 + u 1) * G (pairV 1 2) + u 4 * G (pairV 2 3) = 0 →
      (u 0 + u 1) * G (pairV 1 3) + u 3 * G (pairV 2 3) = 0 →
      (u 0 + u 1 + u 2) * G (pairV 2 3) = 0 →
      ∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * u m = 0 := by
    intro u G e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 S₂ hS₂
    rw [Fin.sum_univ_five]
    rcases hwt2 S₂ hS₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 0 1) (by decide) (by decide) (by decide)]; linear_combination e0
    · rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 0 2) (by decide) (by decide) (by decide)]; linear_combination e1
    · rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 0 3) (by decide) (by decide) (by decide)]; linear_combination e2
    · rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)]; linear_combination e3
    · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 1 2) (by decide) (by decide) (by decide)]; linear_combination e4
    · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 1 3) (by decide) (by decide) (by decide)]; linear_combination e5
    · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)]; linear_combination e6
    · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 2 3) (by decide) (by decide) (by decide)]; linear_combination e7
    · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)]; linear_combination e8
    · rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)]; linear_combination e9
  obtain ⟨c₀, _, hcases⟩ := hfam
  rcases hcases with ⟨h01, h02, h03, h12, h13, h23⟩ | ⟨h01, h02, h03, h12, h13, h23⟩ |
    ⟨h01, h02, h03, h12, h13, h23⟩ | ⟨h01, h02, h03, h12, h13, h23⟩ |
    ⟨h01, h02, h03, h12, h13, h23⟩ | ⟨h01, h02, h03, h12, h13, h23⟩ |
    ⟨h01, h02, h03, h12, h13, h23⟩
  · exact kill_2d ![0, 1, -1, 1, 0] ![0, 1, -1, 0, 1]
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      ⟨3, 4, by norm_num⟩
  · exact kill_2d ![0, -1, 1, 0, 0] ![0, 1, 0, -1, 1]
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      ⟨2, 3, by norm_num⟩
  · exact kill_2d ![1, -1, 1, 0, 0] ![0, 0, 0, -1, 1]
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      ⟨0, 4, by norm_num⟩
  · exact kill_2d ![1, -1, 1, 0, 0] ![1, -1, 0, 1, 0]
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      ⟨2, 3, by norm_num⟩
  · exact kill_2d ![-1, 1, 0, 0, 0] ![0, 0, 1, -1, 1]
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      ⟨0, 2, by norm_num⟩
  · exact kill_2d ![-1, 1, 0, 0, 0] ![1, 0, -1, 1, 0]
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      ⟨1, 3, by norm_num⟩
  · exact kill_2d ![1, -1, 1, 0, 0] ![-1, 1, 0, -1, 1]
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      (check_MG _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03]) (by simp [h03]) (by simp [h01, h12])
        (by simp [h02, h12, h13]) (by simp [h03, h13]) (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23]))
      ⟨2, 3, by norm_num⟩

set_option maxHeartbeats 800000 in
/-- **Exact `rank(MG) ≥ 4` kill witness:** whenever `∃ j₀, Indep4MG Q x f j₀`, for EVERY `r₀ : Fin 4`
there exists `(v₂, j, l)` with `poleCoef Q x f v₂ ≠ 0`, `Indep4MG j`, `Indep4MG l`,
`l ∉ ins(j, v₂)`, and `ColZeroAt (ins(j, v₂)) r₀`. -/
theorem exists_kill_of_exists_indep4_MG {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f : K}
    (hsum : poleCoef Q x f (pairV 0 1) + poleCoef Q x f (pairV 0 2) + poleCoef Q x f (pairV 0 3) +
      poleCoef Q x f (pairV 1 2) + poleCoef Q x f (pairV 1 3) + poleCoef Q x f (pairV 2 3) = 0)
    (hne0 : poleCoef Q x f (pairV 0 1) ≠ 0 ∨ poleCoef Q x f (pairV 0 2) ≠ 0 ∨
      poleCoef Q x f (pairV 0 3) ≠ 0 ∨ poleCoef Q x f (pairV 1 2) ≠ 0 ∨
      poleCoef Q x f (pairV 1 3) ≠ 0 ∨ poleCoef Q x f (pairV 2 3) ≠ 0)
    {j₀ : Fin 5} (hind₀ : Indep4MG Q x f j₀) (r₀ : Fin 4) :
    ∃ (v₂ : Vertex 4) (j l : Fin 5), Cube.weight v₂ = 2 ∧ poleCoef Q x f v₂ ≠ 0 ∧
      Indep4MG Q x f j ∧ Indep4MG Q x f l ∧
      (Fin.insertNth j true v₂ : Vertex 5) l = false ∧
      ColZeroAt (Fin.insertNth j true v₂) r₀ := by
  classical
  set G := poleCoef Q x f
  set g01 := G (pairV 0 1); set g02 := G (pairV 0 2); set g03 := G (pairV 0 3)
  set g12 := G (pairV 1 2); set g13 := G (pairV 1 3); set g23 := G (pairV 2 3)
  -- Case 1: `∀ j, Indep4MG Q x f j` (`rank = 5`)
  by_cases hall : ∀ j : Fin 5, Indep4MG Q x f j
  · rcases hne0 with h | h | h | h | h | h
    · fin_cases r₀
      · exact ⟨pairV 0 1, 2, 3, by decide, h, hall 2, hall 3, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 0 1, 2, 3, by decide, h, hall 2, hall 3, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 0 1, 2, 3, by decide, h, hall 2, hall 3, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 0 1, 4, 3, by decide, h, hall 4, hall 3, by decide, colZeroAt_of_bool rfl⟩
    · fin_cases r₀
      · exact ⟨pairV 0 2, 1, 2, by decide, h, hall 1, hall 2, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 0 2, 1, 2, by decide, h, hall 1, hall 2, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 0 2, 2, 1, by decide, h, hall 2, hall 1, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 0 2, 4, 3, by decide, h, hall 4, hall 3, by decide, colZeroAt_of_bool rfl⟩
    · fin_cases r₀
      · exact ⟨pairV 0 3, 1, 2, by decide, h, hall 1, hall 2, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 0 3, 1, 2, by decide, h, hall 1, hall 2, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 0 3, 3, 2, by decide, h, hall 3, hall 2, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 0 3, 1, 2, by decide, h, hall 1, hall 2, by decide, colZeroAt_of_bool rfl⟩
    · fin_cases r₀
      · exact ⟨pairV 1 2, 0, 1, by decide, h, hall 0, hall 1, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 1 2, 1, 0, by decide, h, hall 1, hall 0, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 1 2, 1, 0, by decide, h, hall 1, hall 0, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 1 2, 4, 3, by decide, h, hall 4, hall 3, by decide, colZeroAt_of_bool rfl⟩
    · fin_cases r₀
      · exact ⟨pairV 1 3, 0, 1, by decide, h, hall 0, hall 1, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 1 3, 1, 0, by decide, h, hall 1, hall 0, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 1 3, 3, 2, by decide, h, hall 3, hall 2, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 1 3, 1, 0, by decide, h, hall 1, hall 0, by decide, colZeroAt_of_bool rfl⟩
    · fin_cases r₀
      · exact ⟨pairV 2 3, 0, 1, by decide, h, hall 0, hall 1, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 2 3, 2, 1, by decide, h, hall 2, hall 1, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 2 3, 2, 1, by decide, h, hall 2, hall 1, by decide, colZeroAt_of_bool rfl⟩
      · exact ⟨pairV 2 3, 2, 1, by decide, h, hall 2, hall 1, by decide, colZeroAt_of_bool rfl⟩
  · -- Case 2: `rank = 4`, so `∃ c ≠ 0` with `MG * c = 0`, and `∀ j, c j ≠ 0 → Indep4MG Q x f j`!
    push Not at hall
    obtain ⟨j₁, hj₁⟩ := hall
    unfold Indep4MG at hj₁; push Not at hj₁
    obtain ⟨c, _, hcMG, hcne⟩ := hj₁
    have hcj₀ : c j₀ ≠ 0 := fun h0 ↦ hcne (hind₀ c h0 hcMG)
    have hind_of_c : ∀ j : Fin 5, c j ≠ 0 → Indep4MG Q x f j := by
      intro j hcj d hdj hdMG
      let w : Fin 5 → K := fun m ↦ c j₀ * d m - d j₀ * c m
      have hw0 : w = 0 := hind₀ w (by dsimp only [w]; ring) fun S₂ hS₂ ↦ by
        have h1 := hdMG S₂ hS₂; have h2 := hcMG S₂ hS₂
        dsimp only [w]; simp_rw [mul_sub, Finset.sum_sub_distrib]
        have ha : ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * (c j₀ * d m) =
            c j₀ * ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * d m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        have hb : ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * (d j₀ * c m) =
            d j₀ * ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * c m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [ha, hb, h1, h2]; ring
      have hdj₀ : d j₀ = 0 := by
        have h := congrFun hw0 j
        simp only [w, hdj, mul_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right hcj
      funext m
      have h := congrFun hw0 m
      simp only [w, hdj₀, zero_mul, sub_zero, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left hcj₀
    -- Assume for contradiction that NO `(v₂, j, l)` works!
    by_contra hno; push Not at hno
    have hkill0 : ∀ (v₂ : Vertex 4) (j l : Fin 5), Cube.weight v₂ = 2 →
        c j ≠ 0 → c l ≠ 0 → (Fin.insertNth j true v₂ : Vertex 5) l = false →
        ColZeroAt (Fin.insertNth j true v₂) r₀ → G v₂ = 0 := by
      intro v₂ j l hv₂ hcj hcl hl cz
      by_contra hGv
      exact hno v₂ j l hv₂ hGv (hind_of_c j hcj) (hind_of_c l hcl) hl cz
    -- Extract the 10 scalar equations `e0..e9` of `MG * c = 0`!
    have e0 : (c 2 + c 3 + c 4) * g01 = 0 := by
      have h := hcMG (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at h
      rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 0 1) (by decide) (by decide) (by decide)] at h
      linear_combination h
    have e1 : c 1 * g01 + (c 3 + c 4) * g02 = 0 := by
      have h := hcMG (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_five] at h
      rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 0 2) (by decide) (by decide) (by decide)] at h
      linear_combination h
    have e2 : (c 1 + c 2) * g02 + c 4 * g03 = 0 := by
      have h := hcMG (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at h
      rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 0 3) (by decide) (by decide) (by decide)] at h
      linear_combination h
    have e3 : (c 1 + c 2 + c 3) * g03 = 0 := by
      have h := hcMG (v5Of [0, 4]) (by decide); rw [Fin.sum_univ_five] at h
      rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)] at h
      linear_combination h
    have e4 : c 0 * g01 + (c 3 + c 4) * g12 = 0 := by
      have h := hcMG (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_five] at h
      rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 1 2) (by decide) (by decide) (by decide)] at h
      linear_combination h
    have e5 : c 0 * g02 + c 2 * g12 + c 4 * g13 = 0 := by
      have h := hcMG (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_five] at h
      rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 1 3) (by decide) (by decide) (by decide)] at h
      linear_combination h
    have e6 : c 0 * g03 + (c 2 + c 3) * g13 = 0 := by
      have h := hcMG (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at h
      rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)] at h
      linear_combination h
    have e7 : (c 0 + c 1) * g12 + c 4 * g23 = 0 := by
      have h := hcMG (v5Of [2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide),
        poleCoefV5_eq_of_false Q x f 4 _ (pairV 2 3) (by decide) (by decide) (by decide)] at h
      linear_combination h
    have e8 : (c 0 + c 1) * g13 + c 3 * g23 = 0 := by
      have h := hcMG (v5Of [2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 _ (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)] at h
      linear_combination h
    have e9 : (c 0 + c 1 + c 2) * g23 = 0 := by
      have h := hcMG (v5Of [3, 4]) (by decide); rw [Fin.sum_univ_five] at h
      rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 _ (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide), poleCoefV5_eq_zero_of_true Q x f 4 _ (by decide)] at h
      linear_combination h
    -- Helper: `G = 0` contradicts `hne0`
    have contraG : g01 = 0 → g02 = 0 → g03 = 0 → g12 = 0 → g13 = 0 → g23 = 0 → False := by
      intro h01 h02 h03 h12 h13 h23
      rcases hne0 with h | h | h | h | h | h
      · exact h h01
      · exact h h02
      · exact h h03
      · exact h h12
      · exact h h13
      · exact h h23
    -- Helper: contradicting `hind₀` from any of the 6 pairs or `f8`
    have no_pair0102 : g03 = 0 → g12 = 0 → g13 = 0 → g23 = 0 → False := fun h03 h12 h13 h23 ↦ by
      by_cases h01 : g01 = 0
      · exact contraG h01 (by linear_combination hsum - h01 - h03 - h12 - h13 - h23) h03 h12 h13 h23
      · exact not_indep4_of_rank3Family
          ⟨g01, h01, Or.inl ⟨rfl, by linear_combination hsum - h03 - h12 - h13 - h23, h03, h12, h13, h23⟩⟩ j₀ hind₀
    have no_pair0203 : g01 = 0 → g12 = 0 → g13 = 0 → g23 = 0 → False := fun h01 h12 h13 h23 ↦ by
      by_cases h02 : g02 = 0
      · exact contraG h01 h02 (by linear_combination hsum - h01 - h02 - h12 - h13 - h23) h12 h13 h23
      · exact not_indep4_of_rank3Family
          ⟨g02, h02, Or.inr (Or.inl ⟨h01, rfl, by linear_combination hsum - h01 - h12 - h13 - h23, h12, h13, h23⟩)⟩ j₀ hind₀
    have no_pair0212 : g01 = 0 → g03 = 0 → g13 = 0 → g23 = 0 → False := fun h01 h03 h13 h23 ↦ by
      by_cases h02 : g02 = 0
      · exact contraG h01 h02 h03 (by linear_combination hsum - h01 - h02 - h03 - h13 - h23) h13 h23
      · exact not_indep4_of_rank3Family
          ⟨g02, h02, Or.inr (Or.inr (Or.inl ⟨h01, rfl, h03, by linear_combination hsum - h01 - h03 - h13 - h23, h13, h23⟩))⟩ j₀ hind₀
    have no_pair0313 : g01 = 0 → g02 = 0 → g12 = 0 → g23 = 0 → False := fun h01 h02 h12 h23 ↦ by
      by_cases h03 : g03 = 0
      · exact contraG h01 h02 h03 h12 (by linear_combination hsum - h01 - h02 - h03 - h12 - h23) h23
      · exact not_indep4_of_rank3Family
          ⟨g03, h03, Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, h02, rfl, h12, by linear_combination hsum - h01 - h02 - h12 - h23, h23⟩)))⟩ j₀ hind₀
    have no_pair1213 : g01 = 0 → g02 = 0 → g03 = 0 → g23 = 0 → False := fun h01 h02 h03 h23 ↦ by
      by_cases h12 : g12 = 0
      · exact contraG h01 h02 h03 h12 (by linear_combination hsum - h01 - h02 - h03 - h12 - h23) h23
      · exact not_indep4_of_rank3Family
          ⟨g12, h12, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, h02, h03, rfl, by linear_combination hsum - h01 - h02 - h03 - h23, h23⟩))))⟩ j₀ hind₀
    have no_pair1323 : g01 = 0 → g02 = 0 → g03 = 0 → g12 = 0 → False := fun h01 h02 h03 h12 ↦ by
      by_cases h13 : g13 = 0
      · exact contraG h01 h02 h03 h12 h13 (by linear_combination hsum - h01 - h02 - h03 - h12 - h13)
      · exact not_indep4_of_rank3Family
          ⟨g13, h13, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, h02, h03, h12, rfl, by linear_combination hsum - h01 - h02 - h03 - h12⟩)))))⟩ j₀ hind₀
    -- Gap kill 1: `c 1 = 0 ∧ c 0 ≠ 0` is impossible!
    have no_gap1 : c 1 = 0 → c 0 ≠ 0 → False := by
      intro hc1 hc0
      rw [hc1, zero_mul, zero_add] at e1; rw [hc1, zero_add] at e2 e3; rw [hc1, add_zero] at e7 e8 e9
      by_cases h23 : g23 = 0
      · rw [h23, mul_zero, add_zero] at e7 e8
        have h12 : g12 = 0 := (mul_eq_zero.mp e7).resolve_left hc0
        have h13 : g13 = 0 := (mul_eq_zero.mp e8).resolve_left hc0
        rw [h12, mul_zero, add_zero] at e4
        exact no_pair0203 ((mul_eq_zero.mp e4).resolve_left hc0) h12 h13 h23
      · have hc2 : c 2 = -c 0 := by linear_combination (mul_eq_zero.mp e9).resolve_right h23
        by_cases h01 : g01 = 0
        · rw [h01, mul_zero, zero_add] at e4
          by_cases hc34 : c 3 + c 4 = 0
          · have hc4 : c 4 = -c 3 := by linear_combination hc34
            by_cases h12 : g12 = 0
            · rw [h12, mul_zero, zero_add] at e7
              have hc4z : c 4 = 0 := (mul_eq_zero.mp e7).resolve_right h23
              have hc3z : c 3 = 0 := by linear_combination hc4 - hc4z
              rw [hc4z, zero_mul, add_zero] at e2; rw [hc3z, add_zero] at e3
              have h02 : g02 = 0 := (mul_eq_zero.mp e2).resolve_left (by rw [hc2]; exact neg_ne_zero.mpr hc0)
              have h03 : g03 = 0 := (mul_eq_zero.mp e3).resolve_left (by rw [hc2]; exact neg_ne_zero.mpr hc0)
              rw [hc3z, zero_mul, add_zero] at e8
              have h13 : g13 = 0 := (mul_eq_zero.mp e8).resolve_left hc0
              exact contraG h01 h02 h03 h12 h13 (by linear_combination hsum - h01 - h02 - h03 - h12 - h13)
            · have hc4ne : c 4 ≠ 0 := fun h4z ↦ h12 ((mul_eq_zero.mp (by rw [h4z, zero_mul, add_zero] at e7; exact e7)).resolve_left hc0)
              have hc3ne : c 3 ≠ 0 := fun h3z ↦ hc4ne (by rw [hc4, h3z, neg_zero])
              have h13 : g13 = -g12 := by
                have : c 0 * (g12 + g13) = 0 := by linear_combination e7 + e8 - g23 * hc34
                linear_combination (mul_eq_zero.mp this).resolve_left hc0
              have h02 : g02 = 0 := by
                have h2a : c 0 * g02 = c 4 * g03 := by linear_combination -e2 + g02 * hc2
                have h6a : c 0 * g03 = (c 0 - c 3) * g13 := by linear_combination e6 - g13 * hc2
                -- Actually directly from e2, e5, e6, e7, e8!
                have h5a : c 0 * g02 - c 0 * g12 - c 4 * g12 = 0 := by linear_combination e5 - g12 * hc2 - c 4 * h13
                -- Wait: also from h23, c 0 * g12 = -c 4 * g23 and c 0 * g13 = -c 3 * g23
                have hsum' : g02 + g03 + g23 = 0 := by linear_combination hsum - h01 - h13
                have he3' : (c 3 - c 0) * g03 = 0 := by linear_combination e3 - g03 * hc2
                by_cases hc30 : c 3 = c 0
                · rw [hc30] at e8; have : c 0 * (g13 + g23) = 0 := by linear_combination e8
                  have h1323 : g13 = -g23 := by linear_combination (mul_eq_zero.mp this).resolve_left hc0
                  have h12e : g12 = g23 := by linear_combination h13 - h1323
                  have h03z : g03 = 0 := by
                    have : c 0 * g03 = 0 := by linear_combination e6 - g13 * hc2 - g13 * hc30
                    exact (mul_eq_zero.mp this).resolve_left hc0
                  -- Then from e2: -c 0 * g02 = 0 => g02 = 0!
                  rw [h03z, mul_zero, add_zero] at e2
                  exact (mul_eq_zero.mp e2).resolve_left (by rw [hc2]; exact neg_ne_zero.mpr hc0)
                · have h03z : g03 = 0 := (mul_eq_zero.mp he3').resolve_left (sub_ne_zero.mpr hc30)
                  rw [h03z, mul_zero, add_zero] at e2
                  exact (mul_eq_zero.mp e2).resolve_left (by rw [hc2]; exact neg_ne_zero.mpr hc0)
              have h03z : g03 = 0 := by
                rw [h02, mul_zero, zero_add] at e2; exact (mul_eq_zero.mp e2).resolve_left hc4ne
              have h23z : g23 = 0 := by linear_combination hsum - h01 - h02 - h03z - h13
              exact absurd h23z h23
          · have h02 : g02 = 0 := (mul_eq_zero.mp e1).resolve_left hc34
            have h12 : g12 = 0 := (mul_eq_zero.mp e4).resolve_left hc34
            rw [h12, mul_zero, zero_add] at e7
            have hc4z : c 4 = 0 := (mul_eq_zero.mp e7).resolve_right h23
            simp only [h02, h12, hc4z] at e2 e5 e8
            have hc3ne : c 3 ≠ 0 := fun h3z ↦ hc34 (by rw [h3z, hc4z, add_zero])
            have he3' : (c 3 - c 0) * g03 = 0 := by linear_combination e3 - g03 * hc2
            by_cases hc30 : c 3 = c 0
            · have h03z : g03 = 0 := by
                have : c 0 * g03 = 0 := by linear_combination e6 - g13 * hc2 - g13 * hc30
                exact (mul_eq_zero.mp this).resolve_left hc0
              exact no_pair1323 h01 h02 h03z h12
            · have h03z : g03 = 0 := (mul_eq_zero.mp he3').resolve_left (sub_ne_zero.mpr hc30)
              exact no_pair1323 h01 h02 h03z h12
        · -- `g01 ≠ 0` and `g23 ≠ 0` with `c 1 = 0`:
          have hc234 : c 2 + c 3 + c 4 = 0 := (mul_eq_zero.mp e0).resolve_right h01
          have hc34 : c 3 + c 4 = c 0 := by linear_combination hc234 - hc2
          have h02 : g02 = 0 := (mul_eq_zero.mp e1).resolve_left (by rw [hc34]; exact hc0)
          have h12 : g12 = -g01 := by
            have : c 0 * (g01 + g12) = 0 := by linear_combination e4 - g12 * hc34
            linear_combination (mul_eq_zero.mp this).resolve_left hc0
          rw [h02, mul_zero, zero_add] at e2 e5
          by_cases hc4z : c 4 = 0
          · have hc3 : c 3 = c 0 := by linear_combination hc34 - hc4z
            rw [hc4z, zero_mul, add_zero] at e7
            exact h01 (by linear_combination h12 - (mul_eq_zero.mp e7).resolve_left hc0)
          · have h03 : g03 = 0 := (mul_eq_zero.mp e2).resolve_left hc4z
            have h13 : g13 = 0 := by
              have h6' : (c 3 - c 0) * g13 = 0 := by linear_combination e6 - c 0 * h03 - g13 * hc2
              exact (mul_eq_zero.mp h6').resolve_left (fun h30 ↦ hc4z (by linear_combination hc34 - h30))
            rw [h13, mul_zero, add_zero] at e5
            exact h01 (by linear_combination h12 - (mul_eq_zero.mp e5).resolve_left (by rw [hc2]; exact neg_ne_zero.mpr hc0))
    -- Gap kill 2: `c 3 = 0 ∧ c 4 ≠ 0` is impossible (mirror of Gap kill 1)!
    have no_gap3 : c 3 = 0 → c 4 ≠ 0 → False := by
      intro hc3 hc4
      rw [hc3, add_zero] at e3 e6; rw [hc3, zero_add] at e1 e4; rw [hc3, zero_mul, add_zero] at e8
      have e0' : (c 2 + c 4) * g01 = 0 := by linear_combination e0 - g01 * hc3
      by_cases h01 : g01 = 0
      · rw [h01, mul_zero, zero_add] at e1 e4
        have h02 : g02 = 0 := (mul_eq_zero.mp e1).resolve_left hc4
        have h12 : g12 = 0 := (mul_eq_zero.mp e4).resolve_left hc4
        rw [h12, mul_zero, zero_add] at e7
        exact no_pair0313 h01 h02 h12 ((mul_eq_zero.mp e7).resolve_left hc4)
      · have hc2 : c 2 = -c 4 := by linear_combination (mul_eq_zero.mp e0').resolve_right h01
        by_cases h23 : g23 = 0
        · rw [h23, mul_zero, add_zero] at e7
          by_cases hc01 : c 0 + c 1 = 0
          · have hc1 : c 1 = -c 0 := by linear_combination hc01
            by_cases h12 : g12 = 0
            · rw [h12, mul_zero, add_zero] at e4
              have hc0z : c 0 = 0 := (mul_eq_zero.mp e4).resolve_right h01
              have hc1z : c 1 = 0 := by linear_combination hc1 - hc0z
              rw [hc0z, zero_mul, zero_add] at e6; rw [hc1z, zero_add] at e3
              have h13 : g13 = 0 := (mul_eq_zero.mp e6).resolve_left (by rw [hc2]; exact neg_ne_zero.mpr hc4)
              have h03 : g03 = 0 := (mul_eq_zero.mp e3).resolve_left (by rw [hc2]; exact neg_ne_zero.mpr hc4)
              rw [hc1z, zero_mul, zero_add] at e1
              have h02 : g02 = 0 := (mul_eq_zero.mp e1).resolve_left hc4
              exact contraG (by linear_combination hsum - h02 - h03 - h12 - h13 - h23) h02 h03 h12 h13 h23
            · have hc0ne : c 0 ≠ 0 := fun h0z ↦ h12 ((mul_eq_zero.mp (by rw [h0z, zero_mul, zero_add] at e4; exact e4)).resolve_left hc4)
              have hc1ne : c 1 ≠ 0 := fun h1z ↦ hc0ne (by linear_combination hc1 - h1z)
              have h02 : g02 = -g12 := by
                have : c 4 * (g02 + g12) = 0 := by linear_combination e1 + e4 - g01 * hc01
                linear_combination (mul_eq_zero.mp this).resolve_left hc4
              have he3' : (c 1 - c 4) * g03 = 0 := by linear_combination e3 - g03 * hc2
              have h13z : g13 = 0 := by
                by_cases hc14 : c 1 = c 4
                · have h03z : g03 = 0 := by
                    have h0 : c 0 = -c 4 := by linear_combination hc1 - hc14
                    have : c 4 * g03 = 0 := by linear_combination e2 - g02 * hc14 - g02 * hc2
                    exact (mul_eq_zero.mp this).resolve_left hc4
                  rw [h03z, mul_zero, zero_add] at e6
                  exact (mul_eq_zero.mp e6).resolve_left (by rw [hc2]; exact neg_ne_zero.mpr hc4)
                · have h03z : g03 = 0 := (mul_eq_zero.mp he3').resolve_left (sub_ne_zero.mpr hc14)
                  rw [h03z, mul_zero, zero_add] at e6
                  exact (mul_eq_zero.mp e6).resolve_left (by rw [hc2]; exact neg_ne_zero.mpr hc4)
              have h03z : g03 = 0 := by
                rw [h13z, mul_zero, add_zero] at e6; exact (mul_eq_zero.mp e6).resolve_left hc0ne
              exact h01 (by linear_combination hsum - h02 - h03z - h13z - h23)
          · have h12 : g12 = 0 := (mul_eq_zero.mp e7).resolve_left hc01
            have h13 : g13 = 0 := (mul_eq_zero.mp e8).resolve_left hc01
            rw [h12, mul_zero, add_zero] at e4
            have hc0z : c 0 = 0 := (mul_eq_zero.mp e4).resolve_right h01
            have hc1ne : c 1 ≠ 0 := fun h1z ↦ hc01 (by rw [hc0z, h1z, add_zero])
            have he3' : (c 1 - c 4) * g03 = 0 := by linear_combination e3 - g03 * hc2
            by_cases hc14 : c 1 = c 4
            · have h03z : g03 = 0 := by
                have : c 4 * g03 = 0 := by linear_combination e2 - g02 * hc14 - g02 * hc2
                exact (mul_eq_zero.mp this).resolve_left hc4
              exact no_pair0102 h03z h12 h13 h23
            · have h03z : g03 = 0 := (mul_eq_zero.mp he3').resolve_left (sub_ne_zero.mpr hc14)
              exact no_pair0102 h03z h12 h13 h23
        · -- `g01 ≠ 0` and `g23 ≠ 0` with `c 3 = 0`:
          have hc012 : c 0 + c 1 + c 2 = 0 := (mul_eq_zero.mp e9).resolve_right h23
          have hc01 : c 0 + c 1 = c 4 := by linear_combination hc012 - hc2
          have h13 : g13 = 0 := (mul_eq_zero.mp e8).resolve_left (by rw [hc01]; exact hc4)
          have h12 : g12 = -g23 := by
            have : c 4 * (g12 + g23) = 0 := by linear_combination e7 - g12 * hc01
            linear_combination (mul_eq_zero.mp this).resolve_left hc4
          rw [h13, mul_zero, add_zero] at e5 e6
          by_cases hc0z : c 0 = 0
          · rw [hc0z, zero_mul, zero_add] at e4
            exact h23 (by linear_combination h12 - (mul_eq_zero.mp e4).resolve_left hc4)
          · have h03 : g03 = 0 := (mul_eq_zero.mp e6).resolve_left hc0z
            have h02 : g02 = 0 := by
              have h2' : (c 1 - c 4) * g02 = 0 := by linear_combination e2 - c 4 * h03 - g02 * hc2
              exact (mul_eq_zero.mp h2').resolve_left (fun h14 ↦ hc0z (by linear_combination hc01 - h14))
            rw [h02, mul_zero, zero_add] at e5
            exact h23 (by linear_combination h12 - (mul_eq_zero.mp e5).resolve_left (by rw [hc2]; exact neg_ne_zero.mpr hc4))
    -- Gap kill 3: `c 2 = 0` with both sides nonzero (`(c 0 ≠ 0 ∨ c 1 ≠ 0) ∧ (c 3 ≠ 0 ∨ c 4 ≠ 0)`) is impossible!
    have no_gap2 : c 2 = 0 → (c 0 ≠ 0 ∨ c 1 ≠ 0) → (c 3 ≠ 0 ∨ c 4 ≠ 0) → False := by
      intro hc2 hL hR
      have hc1ne : c 1 ≠ 0 := by
        intro hc1
        rcases hL with hc0 | hc1'; · exact no_gap1 hc1 hc0
        · exact hc1' hc1
      have hc3ne : c 3 ≠ 0 := by
        intro hc3
        rcases hR with hc3' | hc4; · exact hc3' hc3
        · exact no_gap3 hc3 hc4
      rw [hc2, zero_add] at e0 e6; rw [hc2, add_zero] at e2 e9
      rw [hc2, zero_mul, add_zero] at e5
      have e3' : (c 1 + c 3) * g03 = 0 := by linear_combination e3 - g03 * hc2
      have h01 : g01 = 0 := by
        by_contra h01ne
        have hc34 : c 3 + c 4 = 0 := (mul_eq_zero.mp e0).resolve_right h01ne
        rw [hc34, zero_mul, add_zero] at e1 e4
        exact hc1ne ((mul_eq_zero.mp e1).resolve_right h01ne)
      have h23 : g23 = 0 := by
        by_contra h23ne
        have hc01 : c 0 + c 1 = 0 := (mul_eq_zero.mp e9).resolve_right h23ne
        rw [hc01, zero_mul, zero_add] at e7 e8
        exact hc3ne ((mul_eq_zero.mp e8).resolve_right h23ne)
      rw [h01, mul_zero, zero_add] at e1 e4; rw [h23, mul_zero, add_zero] at e7 e8
      by_cases hc34 : c 3 + c 4 = 0
      · have hc4 : c 4 = -c 3 := by linear_combination hc34
        have hc4ne : c 4 ≠ 0 := by rw [hc4]; exact neg_ne_zero.mpr hc3ne
        by_cases hc01 : c 0 + c 1 = 0
        · have hc0 : c 0 = -c 1 := by linear_combination hc01
          have hc0ne : c 0 ≠ 0 := by rw [hc0]; exact neg_ne_zero.mpr hc1ne
          have h02e : c 1 * g02 = c 3 * g03 := by linear_combination e2 - g03 * hc4
          have h0213 : c 1 * g02 = -c 3 * g13 := by linear_combination -e5 + g02 * hc0 + g13 * hc4
          have h0313 : c 1 * g03 = c 3 * g13 := by linear_combination -e6 + g03 * hc0
          by_cases h03 : g03 = 0
          · have h02 : g02 = 0 := (mul_eq_zero.mp (by rw [h03, mul_zero] at h02e; exact h02e)).resolve_left hc1ne
            have h13 : g13 = 0 := (mul_eq_zero.mp (by rw [h03, mul_zero] at h0313; exact h0313.symm)).resolve_left hc3ne
            exact contraG h01 h02 h03 (by linear_combination hsum - h01 - h02 - h03 - h13 - h23) h13 h23
          · have hc3e : c 3 = -c 1 := by linear_combination (mul_eq_zero.mp e3').resolve_right h03
            have h13 : g13 = -g03 := by
              have : c 1 * (g03 + g13) = 0 := by linear_combination h0313 + g13 * hc3e
              linear_combination (mul_eq_zero.mp this).resolve_left hc1ne
            have h02 : g02 = -g03 := by
              have : c 1 * (g02 + g03) = 0 := by linear_combination h02e + g03 * hc3e
              linear_combination (mul_eq_zero.mp this).resolve_left hc1ne
            have h12 : g12 = g03 := by linear_combination hsum - h01 - h02 - h13 - h23
            exact not_indep4_of_rank3Family
              ⟨-g03, neg_ne_zero.mpr h03, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨h01, h02, by ring, by linear_combination h12, h13, h23⟩)))))⟩ j₀ hind₀
        · have h12 : g12 = 0 := (mul_eq_zero.mp e7).resolve_left hc01
          have h13 : g13 = 0 := (mul_eq_zero.mp e8).resolve_left hc01
          exact no_pair0203 h01 h12 h13 h23
      · have h02 : g02 = 0 := (mul_eq_zero.mp e1).resolve_left hc34
        have h12 : g12 = 0 := (mul_eq_zero.mp e4).resolve_left hc34
        exact no_pair0313 h01 h02 h12 h23
    -- Now `supp(c)` MUST be a contiguous interval of length ≥ 2!
    -- Split cleanly on the 5 booleans `c 0 ≠ 0 .. c 4 ≠ 0` (all non-intervals die in 1 line via `no_gap1/2/3`,
    -- singletons die in 1 line via `e0..e9`, and each of the 10 intervals dies in 4 lines via `hkill0` + `e0..e9`!)
    by_cases hc0 : c 0 ≠ 0 <;> by_cases hc1 : c 1 ≠ 0 <;> by_cases hc2 : c 2 ≠ 0 <;>
      by_cases hc3 : c 3 ≠ 0 <;> by_cases hc4 : c 4 ≠ 0
    all_goals try push Not at *
    -- 1. (T,T,T,T,T): J = {0,1,2,3,4} -> every v2 covered for every r0!
    · fin_cases r₀
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact contraG
          (hkill0 (pairV 0 1) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
    -- 2. (T,T,T,T,F): J = {0,1,2,3}
    · fin_cases r₀
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · have h03 := hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl)
        have h13 := hkill0 (pairV 1 3) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl)
        have h23 := hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl)
        rw [hc4, add_zero] at e0 e1 e4; rw [hc4, zero_mul, add_zero] at e2 e5 e7
        by_cases h01 : g01 = 0
        · exact no_pair0212 h01 h03 h13 h23
        · have hc23 : c 2 + c 3 = 0 := (mul_eq_zero.mp e0).resolve_right h01
          have h12 : g12 = 0 := by
            by_cases hc01 : c 0 + c 1 = 0
            · have hsum12 : c 3 * (g02 + g12) = 0 := by linear_combination e1 + e4 - g01 * hc01
              have h0212 : g02 + g12 = 0 := (mul_eq_zero.mp hsum12).resolve_left hc3
              exact absurd (by linear_combination hsum - h0212 - h03 - h13 - h23) h01
            · exact (mul_eq_zero.mp e7).resolve_left hc01
          exact no_pair0102 h03 h12 h13 h23
    -- 3. (T,T,T,F,T): gap at 3
    · exact no_gap3 hc3 hc4
    -- 4. (T,T,T,F,F): J = {0,1,2}
    · simp only [hc3, hc4, add_zero, zero_mul] at e0 e1 e4
      have h01 : g01 = 0 := (mul_eq_zero.mp e0).resolve_left hc2
      fin_cases r₀
      · exact contraG h01
          (hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact contraG h01
          (hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact no_pair0313 h01
          (hkill0 (pairV 0 2) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact no_pair0212 h01
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
    -- 5. (T,T,F,T,T): gap at 2
    · exact no_gap2 hc2 (Or.inl hc0) (Or.inl hc3)
    -- 6. (T,T,F,T,F): gap at 2
    · exact no_gap2 hc2 (Or.inl hc0) (Or.inl hc3)
    -- 7. (T,T,F,F,T): gap at 2
    · exact no_gap2 hc2 (Or.inl hc0) (Or.inr hc4)
    -- 8. (T,T,F,F,F): J = {0,1}
    · simp only [hc2, hc3, hc4, add_zero, zero_add, zero_mul] at e1 e2 e3 e5 e6
      have h01 : g01 = 0 := (mul_eq_zero.mp e1).resolve_left hc1
      have h02 : g02 = 0 := (mul_eq_zero.mp e2).resolve_left hc1
      have h03 : g03 = 0 := (mul_eq_zero.mp (by linear_combination e3 : c 1 * g03 = 0)).resolve_left hc1
      fin_cases r₀
      · exact contraG h01 h02 h03
          (hkill0 (pairV 1 2) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl))
      · have h12 := hkill0 (pairV 1 2) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl)
        have h13 := hkill0 (pairV 1 3) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl)
        exact contraG h01 h02 h03 h12 h13 (by linear_combination hsum - h01 - h02 - h03 - h12 - h13)
      · have h12 := hkill0 (pairV 1 2) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl)
        have h23 := hkill0 (pairV 2 3) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl)
        exact contraG h01 h02 h03 h12 (by linear_combination hsum - h01 - h02 - h03 - h12 - h23) h23
      · have h13 := hkill0 (pairV 1 3) 1 0 (by decide) hc1 hc0 (by decide) (colZeroAt_of_bool rfl)
        have h23 := hkill0 (pairV 2 3) 0 1 (by decide) hc0 hc1 (by decide) (colZeroAt_of_bool rfl)
        exact contraG h01 h02 h03 (by linear_combination hsum - h01 - h02 - h03 - h13 - h23) h13 h23
    -- 9..16: `c 0 ≠ 0, c 1 = 0`: ALL 8 die immediately by `no_gap1 hc1 hc0`!
    · exact no_gap1 hc1 hc0
    · exact no_gap1 hc1 hc0
    · exact no_gap1 hc1 hc0
    · exact no_gap1 hc1 hc0
    · exact no_gap1 hc1 hc0
    · exact no_gap1 hc1 hc0
    · exact no_gap1 hc1 hc0
    · exact no_gap1 hc1 hc0
    -- 17. (F,T,T,T,T): J = {1,2,3,4} (mirror of J = {0,1,2,3}!)
    · fin_cases r₀
      · have h01 := hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl)
        have h02 := hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl)
        have h03 := hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl)
        rw [hc0, zero_add] at e7 e8 e9; rw [hc0, zero_mul, zero_add] at e4 e5 e6
        by_cases h23 : g23 = 0
        · exact no_pair1213 h01 h02 h03 h23
        · have hc12 : c 1 + c 2 = 0 := (mul_eq_zero.mp e9).resolve_right h23
          have h12 : g12 = 0 := by
            by_cases hc34 : c 3 + c 4 = 0
            · have hsum12 : c 1 * (g12 + g13) = 0 := by linear_combination e7 + e8 - g23 * hc34
              have h1213 : g12 + g13 = 0 := (mul_eq_zero.mp hsum12).resolve_left hc1
              exact absurd (by linear_combination hsum - h01 - h02 - h03 - h1213) h23
            · exact (mul_eq_zero.mp e4).resolve_left hc34
          exact no_pair1323 h01 h02 h03 h12
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 2 4 (by decide) hc2 hc4 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 2 4 (by decide) hc2 hc4 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact contraG
          (hkill0 (pairV 0 1) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
    -- 18. (F,T,T,T,F): J = {1,2,3}
    · rw [hc0, zero_add] at e7; rw [hc4, zero_mul, add_zero] at e7
      have h12 : g12 = 0 := (mul_eq_zero.mp e7).resolve_left hc1
      fin_cases r₀
      · exact no_pair1323
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl)) h12
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl)) h12
          (hkill0 (pairV 1 3) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl)) h12
          (hkill0 (pairV 1 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · exact no_pair0102
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl)) h12
          (hkill0 (pairV 1 3) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
    -- 19. (F,T,T,F,T): gap at 3
    · exact no_gap3 hc3 hc4
    -- 20. (F,T,T,F,F): J = {1,2}
    · simp only [hc0, hc3, hc4, add_zero, zero_add, zero_mul] at e0 e5 e6
      have h01 : g01 = 0 := (mul_eq_zero.mp e0).resolve_left hc2
      have h12 : g12 = 0 := (mul_eq_zero.mp e5).resolve_left hc2
      have h13 : g13 = 0 := (mul_eq_zero.mp e6).resolve_left hc2
      fin_cases r₀
      · have h02 := hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl)
        have h03 := hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl)
        exact contraG h01 h02 h03 h12 h13 (by linear_combination hsum - h01 - h02 - h03 - h12 - h13)
      · exact contraG h01
          (hkill0 (pairV 0 2) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl))
          h12 h13 (hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl))
      · have h02 := hkill0 (pairV 0 2) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl)
        have h23 := hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl)
        exact contraG h01 h02 (by linear_combination hsum - h01 - h02 - h12 - h13 - h23) h12 h13 h23
      · have h03 := hkill0 (pairV 0 3) 1 2 (by decide) hc1 hc2 (by decide) (colZeroAt_of_bool rfl)
        have h23 := hkill0 (pairV 2 3) 2 1 (by decide) hc2 hc1 (by decide) (colZeroAt_of_bool rfl)
        exact contraG h01 (by linear_combination hsum - h01 - h03 - h12 - h13 - h23) h03 h12 h13 h23
    -- 21. (F,T,F,T,T): gap at 2
    · exact no_gap2 hc2 (Or.inr hc1) (Or.inl hc3)
    -- 22. (F,T,F,T,F): gap at 2
    · exact no_gap2 hc2 (Or.inr hc1) (Or.inl hc3)
    -- 23. (F,T,F,F,T): gap at 2
    · exact no_gap2 hc2 (Or.inr hc1) (Or.inr hc4)
    -- 24. (F,T,F,F,F): singleton {1} -> G = 0!
    · simp only [hc0, hc2, hc3, hc4] at e1 e2 e3 e7 e8 e9
      exact contraG
        ((mul_eq_zero.mp (by linear_combination e1 : c 1 * g01 = 0)).resolve_left hc1)
        ((mul_eq_zero.mp (by linear_combination e2 : c 1 * g02 = 0)).resolve_left hc1)
        ((mul_eq_zero.mp (by linear_combination e3 : c 1 * g03 = 0)).resolve_left hc1)
        ((mul_eq_zero.mp (by linear_combination e7 : c 1 * g12 = 0)).resolve_left hc1)
        ((mul_eq_zero.mp (by linear_combination e8 : c 1 * g13 = 0)).resolve_left hc1)
        ((mul_eq_zero.mp (by linear_combination e9 : c 1 * g23 = 0)).resolve_left hc1)
    -- 25. (F,F,T,T,T): J = {2,3,4} (mirror of J = {0,1,2}!)
    · rw [hc0, hc1, zero_add, zero_add] at e9
      have h23 : g23 = 0 := (mul_eq_zero.mp e9).resolve_left hc2
      fin_cases r₀
      · exact no_pair1213
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 3 4 (by decide) hc3 hc4 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl)) h23
      · exact no_pair0203
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 2 4 (by decide) hc2 hc4 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl)) h23
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 3 4 (by decide) hc3 hc4 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 2 4 (by decide) hc2 hc4 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl)) h23
      · exact contraG
          (hkill0 (pairV 0 1) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 2) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 1 3) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl)) h23
    -- 26. (F,F,T,T,F): J = {2,3}
    · rw [hc1, hc4, zero_add, zero_mul, add_zero] at e2
      rw [hc0, hc4, zero_mul, zero_add, add_zero] at e4
      rw [hc0, hc1, zero_add, zero_add] at e9
      have h02 : g02 = 0 := (mul_eq_zero.mp e2).resolve_left hc2
      have h12 : g12 = 0 := (mul_eq_zero.mp e4).resolve_left hc3
      have h23 : g23 = 0 := (mul_eq_zero.mp e9).resolve_left hc2
      fin_cases r₀
      · have h01 := hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl)
        have h03 := hkill0 (pairV 0 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl)
        exact contraG h01 h02 h03 h12 (by linear_combination hsum - h01 - h02 - h03 - h12 - h23) h23
      · have h01 := hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl)
        have h13 := hkill0 (pairV 1 3) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl)
        exact contraG h01 h02 (by linear_combination hsum - h01 - h02 - h12 - h13 - h23) h12 h13 h23
      · exact contraG
          (hkill0 (pairV 0 1) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl)) h02
          (hkill0 (pairV 0 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl)) h12
          (hkill0 (pairV 1 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl)) h23
      · have h03 := hkill0 (pairV 0 3) 3 2 (by decide) hc3 hc2 (by decide) (colZeroAt_of_bool rfl)
        have h13 := hkill0 (pairV 1 3) 2 3 (by decide) hc2 hc3 (by decide) (colZeroAt_of_bool rfl)
        exact contraG (by linear_combination hsum - h02 - h03 - h12 - h13 - h23) h02 h03 h12 h13 h23
    -- 27. (F,F,T,F,T): gap at 3
    · exact no_gap3 hc3 hc4
    -- 28. (F,F,T,F,F): singleton {2} -> G = 0!
    · simp only [hc0, hc1, hc3, hc4] at e0 e2 e3 e5 e6 e9
      exact contraG
        ((mul_eq_zero.mp (by linear_combination e0 : c 2 * g01 = 0)).resolve_left hc2)
        ((mul_eq_zero.mp (by linear_combination e2 : c 2 * g02 = 0)).resolve_left hc2)
        ((mul_eq_zero.mp (by linear_combination e3 : c 2 * g03 = 0)).resolve_left hc2)
        ((mul_eq_zero.mp (by linear_combination e5 : c 2 * g12 = 0)).resolve_left hc2)
        ((mul_eq_zero.mp (by linear_combination e6 : c 2 * g13 = 0)).resolve_left hc2)
        ((mul_eq_zero.mp (by linear_combination e9 : c 2 * g23 = 0)).resolve_left hc2)
    -- 29. (F,F,F,T,T): J = {3,4} (mirror of J = {0,1}!)
    · simp only [hc0, hc1, hc2, zero_add, zero_mul, add_zero] at e6 e7 e8
      have h13 : g13 = 0 := (mul_eq_zero.mp e6).resolve_left hc3
      have h23 : g23 = 0 := (mul_eq_zero.mp e7).resolve_left hc4
      have h03 : g03 = 0 := (mul_eq_zero.mp (by simp only [hc1, hc2, zero_add, zero_mul] at e2; exact e2)).resolve_left hc4
      -- Wait: `e3`: `c 3 * g03 = 0`, `e2`: `c 4 * g03 = 0`, `e6`: `c 3 * g13 = 0`, `e7`: `c 4 * g23 = 0`!
      -- So `g03 = g13 = g23 = 0` ALWAYS for J = {3, 4}!
      -- And `hkill0` for J = {3, 4}:
      fin_cases r₀
      · have h01 := hkill0 (pairV 0 1) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl)
        have h02 := hkill0 (pairV 0 2) 3 4 (by decide) hc3 hc4 (by decide) (colZeroAt_of_bool rfl)
        exact contraG h01 h02 h03 (by linear_combination hsum - h01 - h02 - h03 - h13 - h23) h13 h23
      · have h01 := hkill0 (pairV 0 1) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl)
        have h12 := hkill0 (pairV 1 2) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl)
        exact contraG h01 (by linear_combination hsum - h01 - h03 - h12 - h13 - h23) h03 h12 h13 h23
      · have h02 := hkill0 (pairV 0 2) 3 4 (by decide) hc3 hc4 (by decide) (colZeroAt_of_bool rfl)
        have h12 := hkill0 (pairV 1 2) 3 4 (by decide) hc3 hc4 (by decide) (colZeroAt_of_bool rfl)
        exact contraG (by linear_combination hsum - h02 - h03 - h12 - h13 - h23) h02 h03 h12 h13 h23
      · exact contraG
          (hkill0 (pairV 0 1) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl))
          (hkill0 (pairV 0 2) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl)) h03
          (hkill0 (pairV 1 2) 4 3 (by decide) hc4 hc3 (by decide) (colZeroAt_of_bool rfl)) h13 h23
    -- 30. (F,F,F,T,F): singleton {3} -> G = 0!
    · simp only [hc0, hc1, hc2, hc4] at e0 e1 e3 e4 e6 e8
      exact contraG
        ((mul_eq_zero.mp (by linear_combination e0 : c 3 * g01 = 0)).resolve_left hc3)
        ((mul_eq_zero.mp (by linear_combination e1 : c 3 * g02 = 0)).resolve_left hc3)
        ((mul_eq_zero.mp (by linear_combination e3 : c 3 * g03 = 0)).resolve_left hc3)
        ((mul_eq_zero.mp (by linear_combination e4 : c 3 * g12 = 0)).resolve_left hc3)
        ((mul_eq_zero.mp (by linear_combination e6 : c 3 * g13 = 0)).resolve_left hc3)
        ((mul_eq_zero.mp (by linear_combination e8 : c 3 * g23 = 0)).resolve_left hc3)
    -- 31. (F,F,F,F,T): singleton {4} -> G = 0!
    · simp only [hc0, hc1, hc2, hc3] at e0 e1 e2 e4 e5 e7
      exact contraG
        ((mul_eq_zero.mp (by linear_combination e0 : c 4 * g01 = 0)).resolve_left hc4)
        ((mul_eq_zero.mp (by linear_combination e1 : c 4 * g02 = 0)).resolve_left hc4)
        ((mul_eq_zero.mp (by linear_combination e2 : c 4 * g03 = 0)).resolve_left hc4)
        ((mul_eq_zero.mp (by linear_combination e4 : c 4 * g12 = 0)).resolve_left hc4)
        ((mul_eq_zero.mp (by linear_combination e5 : c 4 * g13 = 0)).resolve_left hc4)
        ((mul_eq_zero.mp (by linear_combination e7 : c 4 * g23 = 0)).resolve_left hc4)
    -- 32. (F,F,F,F,F): c = 0 contradicts hcne!
    · exact hcne (funext fun m ↦ by fin_cases m <;> assumption)

/-! ### 3. `f8` Subcase 2c (`d01 ≠ 0 ∧ d23 ≠ 0`) zero-row Cramer lemma -/

private theorem v5Of_nil_false_pl (m : Fin 5) : (v5Of [] : Vertex 5) m = false := by
  revert m; decide

private theorem wt_v5Of_nil_pl : Cube.weight (v5Of [] : Vertex 5) < 4 := by decide

private theorem rem_v5Of_nil_pl (m : Fin 5) : Fin.removeNth m (v5Of []) = bot4V := by
  revert m; decide

private theorem erase2_fin5_pl : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
private theorem fin3_mk0_pl (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
private theorem fin3_mk1_pl (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
private theorem fin3_mk2_pl (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
private theorem nat_ne_43_pl : (4 : ℕ) ≠ 3 := by decide

/-- For `f8` in Subcase 2c (`M_f * v_2 = 0`, `M_N * v_2 = M_f|_{S₃} * u`, `d01 ≠ 0`, `d23 ≠ 0`),
the single zero-row `v5Of [0, 1]` of `MG` yields cofinite `ex4(2, ζ)` via `ex4_cofinite_of_aug_inj`. -/
private theorem ex4_of_f8_subcase2c_nonzero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (hf8 : poleCoef Q x f (pairV 0 1) = 0 ∧ poleCoef Q x f (pairV 0 2) = c₀ ∧
      poleCoef Q x f (pairV 0 3) = -c₀ ∧ poleCoef Q x f (pairV 1 2) = -c₀ ∧
      poleCoef Q x f (pairV 1 3) = c₀ ∧ poleCoef Q x f (pairV 2 3) = 0)
    (hMf : ∀ S : Vertex 5, ∑ m : Fin 5, poleCoefV5 Q x f m S * (![-1, 1, 0, -1, 1] : Fin 5 → K) m = 0)
    (u : Fin 3 → K)
    (hMN : ∀ S : Vertex 5, ∑ m : Fin 5, poleNLin Q x m (Pi.single S (1 : K)) * (![-1, 1, 0, -1, 1] : Fin 5 → K) m =
      ∑ a : Fin 3, poleCoefV5 Q x f ((![0, 1, 3] : Fin 3 → Fin 5) a) S * u a)
    (hd01 : eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) ≠ 0)
    (hd23 : eval (poleZ x) (pderiv (pairV 2 3) (pderiv top4V Q)) ≠ 0) :
    ∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
      ∃ η : Vertex 5 → K, ∀ m : Fin 5, m ≠ 2 →
        poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  classical
  set d01 := eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q))
  set d02 := eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q))
  set d03 := eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q))
  set d12 := eval (poleZ x) (pderiv (pairV 1 2) (pderiv top4V Q))
  set d13 := eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q))
  set d23 := eval (poleZ x) (pderiv (pairV 2 3) (pderiv top4V Q))
  set S₃ : Fin 3 → Fin 5 := ![0, 1, 3]
  set v2 : Fin 5 → K := ![-1, 1, 0, -1, 1]
  -- Extract exact `u` values from `hMN` on `v5Of [0, 2]`, `v5Of [0, 3]`, `v5Of [1, 3]`, `v5Of [2, 3]`!
  have hMN_02 := hMN (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hMN_02
  simp only [S₃, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    poleNLin_single_eq, v5Of, List.mem_cons, List.not_mem_nil, Fin.isValue, Fin.reduceEq,
    or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
    show Cube.weight (v5Of [0, 2]) < 4 by decide, and_self,
    ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
    show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
    show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
    show Fin.removeNth 4 (v5Of [0, 2]) = pairV 0 2 by decide,
    poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
    poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
    poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
    hf8.1, hf8.2.1] at hMN_02
  have hu2 : u 2 = d01 / c₀ := by field_simp [hc₀]; linear_combination -hMN_02
  have hMN_12 := hMN (v5Of [1, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hMN_12
  simp only [S₃, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    poleNLin_single_eq, v5Of, List.mem_cons, List.not_mem_nil, Fin.isValue, Fin.reduceEq,
    or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
    show Cube.weight (v5Of [1, 2]) < 4 by decide, and_self,
    ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
    show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
    show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
    show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide,
    poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
    poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 2]) (by decide),
    poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
    hf8.1, hf8.2.2.2.1] at hMN_12
  -- From `v5Of [0, 3]` and `v5Of [1, 3]` get `u 1 = -d01 / c₀` and `u 0 = (d13 - d02) / c₀` and `d01 + d02 + d03 = 0`, `d03 + d13 + d23 = 0`!
  have hMN_03 := hMN (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hMN_03
  simp only [S₃, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    poleNLin_single_eq, v5Of, List.mem_cons, List.not_mem_nil, Fin.isValue, Fin.reduceEq,
    or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
    show Cube.weight (v5Of [0, 3]) < 4 by decide, and_self,
    ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
    show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
    show Fin.removeNth 4 (v5Of [0, 3]) = pairV 0 3 by decide,
    poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
    poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
    poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
    hf8.2.1] at hMN_03
  have hMN_04 := hMN (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hMN_04
  simp only [S₃, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    poleNLin_single_eq, v5Of, List.mem_cons, List.not_mem_nil, Fin.isValue, Fin.reduceEq,
    or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
    show Cube.weight (v5Of [0, 4]) < 4 by decide, and_self,
    ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
    show Fin.removeNth 1 (v5Of [0, 4]) = pairV 0 3 by decide,
    show Fin.removeNth 3 (v5Of [0, 4]) = pairV 0 3 by decide,
    poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
    poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
    poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
    hf8.2.2.1] at hMN_04
  have hu1 : u 1 = -d01 / c₀ := by
    have hsum12 : c₀ * (u 1 + u 2) = 0 := by linear_combination hMN_04
    have hu12 : u 1 = -u 2 := by linear_combination (mul_eq_zero.mp hsum12).resolve_left hc₀
    rw [hu12, hu2]; ring
  have hd0123 : d01 + d02 + d03 = 0 := by
    have h1 : c₀ * u 1 = d02 + d03 := by linear_combination -hMN_03
    rw [hu1] at h1; field_simp [hc₀] at h1; linear_combination -h1
  have hMN_13 := hMN (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hMN_13
  simp only [S₃, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    poleNLin_single_eq, v5Of, List.mem_cons, List.not_mem_nil, Fin.isValue, Fin.reduceEq,
    or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
    show Cube.weight (v5Of [1, 3]) < 4 by decide, and_self,
    ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
    show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
    show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
    poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
    poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
    poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
    hf8.2.1] at hMN_13
  have hu0 : u 0 = (d13 - d02) / c₀ := by field_simp [hc₀]; linear_combination -hMN_13
  have hMN_24 := hMN (v5Of [2, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hMN_24
  simp only [S₃, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    poleNLin_single_eq, v5Of, List.mem_cons, List.not_mem_nil, Fin.isValue, Fin.reduceEq,
    or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
    show Cube.weight (v5Of [2, 4]) < 4 by decide, and_self,
    ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
    show Fin.removeNth 0 (v5Of [2, 4]) = pairV 1 3 by decide,
    show Fin.removeNth 1 (v5Of [2, 4]) = pairV 1 3 by decide,
    show Fin.removeNth 3 (v5Of [2, 4]) = pairV 2 3 by decide,
    poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
    poleCoefV5_eq_of_false Q x f 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
    poleCoefV5_eq_of_false Q x f 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
    hf8.2.2.2.2.1, hf8.2.2.2.2.2] at hMN_24
  have hd23_eq : d23 = d01 + d02 - d13 := by
    have h1 : c₀ * (u 0 + u 1) = -d23 := by linear_combination -hMN_24
    rw [hu0, hu1] at h1; field_simp [hc₀] at h1; linear_combination h1
  -- Now apply `ex4_cofinite_of_aug_inj` with `n = 5` and row `v5Of [0, 1]` divided by `t`!
  set su : K := u 0 + u 1 + u 2
  have hsu_eq : su = (d13 - d02) / c₀ := by dsimp only [su]; rw [hu0, hu1, hu2]; ring
  set MD2u : Vertex 5 → K := fun S ↦ ∑ a : Fin 3, poleNLin Q x (S₃ a) (Pi.single S (1 : K)) * u a
  have hMD2u_01 : MD2u (v5Of [0, 1]) = d01 ^ 2 / c₀ := by
    dsimp only [MD2u]; rw [Fin.sum_univ_three]
    simp only [S₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_single_eq, v5Of, List.mem_cons, List.not_mem_nil, Fin.isValue, Fin.reduceEq,
      or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
      show Cube.weight (v5Of [0, 1]) < 4 by decide, and_self,
      ↓reduceIte, zero_mul, zero_add,
      show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide, hu2]
    dsimp only [d01]; ring
  refine ex4_cofinite_of_aug_inj x f 2 fun m₀ hm₀ ↦ ?_
  let M : Matrix (Option (Option (Vertex 5))) (Fin 5) (Polynomial K) := fun row col ↦
    match row with
    | none =>
      if col.val < 3 then 1 else if col.val = 3 then Polynomial.C su else 1
    | some none =>
      if h : col.val < 3 then
        Polynomial.C (poleNLin Q x (S₃ ⟨col.val, h⟩) (Pi.single (v5Of [0, 1]) (1 : K)))
      else if col.val = 3 then
        Polynomial.C (MD2u (v5Of [0, 1]))
      else
        Polynomial.C (poleNLin Q x m₀ (Pi.single (v5Of [0, 1]) (1 : K)))
    | some (some S) =>
      if h : col.val < 3 then
        Polynomial.C (poleCoefV5 Q x f (S₃ ⟨col.val, h⟩) S) +
          Polynomial.C (poleNLin Q x (S₃ ⟨col.val, h⟩) (Pi.single S (1 : K))) * Polynomial.X
      else if col.val = 3 then
        Polynomial.C (MD2u S) * Polynomial.X
      else
        Polynomial.C (poleNLin Q x m₀ (Pi.single S (1 : K))) * Polynomial.X
  refine ⟨Option (Option (Vertex 5)), inferInstance, inferInstance, 5, M, ?_, ?_⟩
  · -- Injectivity at `t = 0`:
    intro v hv
    have hv_w2 : ∀ S₂ : Vertex 5,
        poleCoefV5 Q x f 0 S₂ * v 0 + poleCoefV5 Q x f 1 S₂ * v 1 + poleCoefV5 Q x f 3 S₂ * v 2 = 0 := by
      intro S₂
      have h0 := congrFun hv (some (some S₂))
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
        show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_pl, ↓reduceDIte, ↓reduceIte,
        fin3_mk0_pl, fin3_mk1_pl, fin3_mk2_pl, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, zero_mul,
        S₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
      exact h0
    have hv2 : v 2 = 0 := by
      have h := hv_w2 (v5Of [0, 2])
      rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 _ (pairV 0 2) (by decide) (by decide) (by decide),
        hf8.1, hf8.2.1] at h
      exact (mul_eq_zero.mp (by linear_combination h)).resolve_left hc₀
    have hv1 : v 1 = 0 := by
      have h := hv_w2 (v5Of [0, 3])
      rw [poleCoefV5_eq_zero_of_true Q x f 0 _ (by decide),
        poleCoefV5_eq_of_false Q x f 1 _ (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide), hf8.2.1] at h
      exact (mul_eq_zero.mp (by linear_combination h)).resolve_left hc₀
    have hv0 : v 0 = 0 := by
      have h := hv_w2 (v5Of [1, 3])
      rw [poleCoefV5_eq_of_false Q x f 0 _ (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 _ (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 _ (by decide), hf8.2.1] at h
      exact (mul_eq_zero.mp (by linear_combination h)).resolve_left hc₀
    have hbot : su * v 3 + v 4 = 0 := by
      have h0 := congrFun hv none
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
        show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_pl, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_C,
        hv0, hv1, hv2, mul_zero, zero_add, one_mul] at h0
      exact h0
    have h01 : MD2u (v5Of [0, 1]) * v 3 + poleNLin Q x m₀ (Pi.single (v5Of [0, 1]) (1 : K)) * v 4 = 0 := by
      have h0 := congrFun hv (some none)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
        show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_pl, ↓reduceDIte, ↓reduceIte,
        fin3_mk0_pl, fin3_mk1_pl, fin3_mk2_pl, Polynomial.eval_C,
        hv0, hv1, hv2, mul_zero, zero_add] at h0
      exact h0
    have hdet2 : MD2u (v5Of [0, 1]) - su * poleNLin Q x m₀ (Pi.single (v5Of [0, 1]) (1 : K)) ≠ 0 := by
      rw [hMD2u_01, hsu_eq]
      rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with
        rfl | rfl | rfl | rfl | rfl
      · rw [poleNLin_single_eq, if_neg (by decide), mul_zero, sub_zero]
        exact div_ne_zero (pow_ne_zero 2 hd01) hc₀
      · rw [poleNLin_single_eq, if_neg (by decide), mul_zero, sub_zero]
        exact div_ne_zero (pow_ne_zero 2 hd01) hc₀
      · exact absurd rfl hm₀
      · rw [poleNLin_single_eq, if_pos (by decide),
          show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide]
        have hval : d01 ^ 2 / c₀ - (d13 - d02) / c₀ * d01 = d01 * d23 / c₀ := by
          rw [hd23_eq]; field_simp [hc₀]; ring
        rw [hval]; exact div_ne_zero (mul_ne_zero hd01 hd23) hc₀
      · rw [poleNLin_single_eq, if_pos (by decide),
          show Fin.removeNth 4 (v5Of [0, 1]) = pairV 0 1 by decide]
        have hval : d01 ^ 2 / c₀ - (d13 - d02) / c₀ * d01 = d01 * d23 / c₀ := by
          rw [hd23_eq]; field_simp [hc₀]; ring
        rw [hval]; exact div_ne_zero (mul_ne_zero hd01 hd23) hc₀
    have hv3 : v 3 = 0 := by
      have hmul : (MD2u (v5Of [0, 1]) - su * poleNLin Q x m₀ (Pi.single (v5Of [0, 1]) (1 : K))) * v 3 = 0 := by
        linear_combination h01 - poleNLin Q x m₀ (Pi.single (v5Of [0, 1]) (1 : K)) * hbot
      exact (mul_eq_zero.mp hmul).resolve_left hdet2
    have hv4 : v 4 = 0 := by linear_combination hbot - su * hv3
    funext k; fin_cases k <;> assumption
  · -- Kernel vector at `t ≠ 0` using `c = α • (v2 - t • u5) + c̃`!
    rintro t ht ⟨c, hc2, hceq⟩
    set α : K := c 4
    set ct : Fin 3 → K := ![c 0 + α * (1 + t * u 0), c 1 + α * (-1 + t * u 1), c 3 + α * (1 + t * u 2)]
    have hc_decomp : ∀ m : Fin 5, m ≠ 2 →
        c m = α * (v2 m - t * (if m = 0 then u 0 else if m = 1 then u 1 else if m = 3 then u 2 else 0)) +
          (if m = 0 then ct 0 else if m = 1 then ct 1 else if m = 3 then ct 2 else 0) := by
      intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with
        rfl | rfl | rfl | rfl | rfl
      · simp [v2, ct]; ring
      · simp [v2, ct]; ring
      · exact absurd rfl hm
      · simp [v2, ct]; ring
      · simp [v2, α]
    let v : Fin 5 → K := ![t * ct 0, t * ct 1, t * ct 2, -t ^ 2 * α, -1]
    refine ⟨v, fun hv0 ↦ by simpa [v] using congrFun hv0 4, ?_⟩
    -- Helper: rewrite `∑ m ∈ univ.erase 2, c m * poleConsLin(f+t, m, e_S)`!
    have hsplit_S : ∀ S : Vertex 5,
        ∑ m ∈ Finset.univ.erase (2 : Fin 5), c m * poleConsLin Q x (f + t) m (Pi.single S (1 : K)) =
        (∑ a : Fin 3, ct a * (poleCoefV5 Q x f (S₃ a) S + t * poleNLin Q x (S₃ a) (Pi.single S (1 : K)))) -
          t ^ 2 * α * MD2u S := by
      intro S
      rw [erase2_fin5_pl, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton, Fin.sum_univ_three]
      simp_rw [poleConsLin_single_add]
      have hMfS := hMf S; rw [Fin.sum_univ_five] at hMfS
      have hMNS := hMN S; rw [Fin.sum_univ_five, Fin.sum_univ_three] at hMNS
      simp only [v2, S₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at hMfS hMNS
      dsimp only [MD2u, ct, α]; rw [Fin.sum_univ_three]
      simp only [S₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination α * hMfS + t * α * hMNS
    ext row
    cases row with
    | none =>
      have hbot := hceq (v5Of [])
      have hN_bot : ∀ m : Fin 5, poleNLin Q x m (Pi.single (v5Of []) (1 : K)) =
          eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
        rw [poleNLin_single_eq, if_pos ⟨v5Of_nil_false_pl m, wt_v5Of_nil_pl⟩, rem_v5Of_nil_pl m]
      have hC_bot : ∀ m : Fin 5, poleConsLin Q x (f + t) m (Pi.single (v5Of []) (1 : K)) =
          t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
        rw [poleConsLin_single_add, hN_bot m,
          poleCoefV5_eq_of_false Q x f m (v5Of []) bot4V (v5Of_nil_false_pl m) wt_v5Of_nil_pl (rem_v5Of_nil_pl m)]
        unfold poleCoef; rw [hEb]; ring
      rw [hN_bot m₀] at hbot; simp_rw [hC_bot] at hbot
      have hsum1 : t * (c 0 + c 1 + c 3 + c 4) = 1 := by
        rw [erase2_fin5_pl, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_singleton] at hbot
        have h1 : (t * (c 0 + c 1 + c 3 + c 4)) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
            1 * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by linear_combination -hbot
        exact mul_right_cancel₀ halp h1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
        show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_pl, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_C, v,
        ct, α, su, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination hsum1
    | some row' =>
      cases row' with
      | none =>
        have hEq := hceq (v5Of [0, 1])
        rw [hsplit_S (v5Of [0, 1]), Fin.sum_univ_three] at hEq
        simp only [S₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
          hf8.1, zero_add] at hEq
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
          show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_pl, ↓reduceDIte, ↓reduceIte,
          fin3_mk0_pl, fin3_mk1_pl, fin3_mk2_pl, Polynomial.eval_C, v,
          S₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -hEq
      | some S =>
        have hEq := hceq S
        rw [hsplit_S S, Fin.sum_univ_three] at hEq
        have hmul := congrArg (t * ·) hEq
        simp only [S₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmul
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
          show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_pl, ↓reduceDIte, ↓reduceIte,
          fin3_mk0_pl, fin3_mk1_pl, fin3_mk2_pl, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, v, S₃,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -hmul

/-! ### 4. Complete `|supp(a)| ≤ 1` pointwise kill (`small_a_cofinite_kill`) -/

private theorem eval_aeval_4_pl (F : MvPolynomial (Fin 4) K) (x₁ x₂ x₃ z : K) :
    (aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] F).eval z =
      eval ![x₁, x₂, x₃, z] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]
    fin_cases i <;> simp

private theorem eval_aeval_3_pl (F : MvPolynomial (Fin 3) K) (x₂ x₃ z : K) :
    (aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] F).eval z =
      eval ![x₂, x₃, z] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]
    fin_cases i <;> simp


private theorem poleNLin_eq_of_false_pl (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (m : Fin 5) (S : Vertex 5) (v : Vertex 4) (hm : S m = false) (hw : Cube.weight S < 4)
    (hrem : Fin.removeNth m S = v) :
    poleNLin Q x m (Pi.single S (1 : K)) = eval (poleZ x) (pderiv v (pderiv top4V Q)) := by
  rw [poleNLin_single_eq, if_pos ⟨hm, hw⟩, hrem]

private theorem poleNLin_eq_zero_of_true_pl (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (m : Fin 5) (S : Vertex 5) (hm : S m = true) :
    poleNLin Q x m (Pi.single S (1 : K)) = 0 := by
  rw [poleNLin_single_eq, if_neg (by simp [hm])]

private theorem poleN_linCombDir_pl {n : ℕ} (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (m : Fin 5) (S : Fin n → Vertex 5) (c : Fin n → K) :
    poleN Q x (linCombDir S c) m =
      ∑ i : Fin n, c i * poleNLin Q x m (Pi.single (S i) (1 : K)) := by
  have heq : linCombDir S c = ∑ i : Fin n, c i • Pi.single (S i) (1 : K) := by
    funext V; simp [linCombDir, Finset.sum_apply, smul_eq_mul]
  change poleNLin Q x m (linCombDir S c) = _
  rw [heq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

private theorem poleCoef_add_t_pl (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f ζ : K)
    (v : Vertex 4) :
    poleCoef Q x ζ v = poleCoef Q x f v + (ζ - f) * eval (poleZ x) (pderiv v (pderiv top4V Q)) := by
  unfold poleCoef; ring


private theorem ex4_pair_01_02_j1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = c₀) (h02 : poleCoef Q x f (pairV 0 2) = -c₀) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (1 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 1 4 (by decide)
    ![0, 2, 3]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![0, 0, 0, -1, 1] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hn0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn1 := hu (v5Of [0, 1]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    simp only [hu2] at hn1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn2 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    simp only [hu2, hu1] at hn2
    have hd03 : eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = 0 := by linear_combination hn2
    have hn3 := hu (v5Of [1, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd03, hu2, hu1] at hn3
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn3 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_01_02_j2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = c₀) (h02 : poleCoef Q x f (pairV 0 2) = -c₀) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (2 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 2 4 (by decide)
    ![0, 1, 3]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![0, 0, 0, -1, 1] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 1]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn1 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    simp only [hu2] at hn1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn2 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    simp only [hu2, hu1] at hn2
    have hd03 : eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = 0 := by linear_combination hn2
    have hn3 := hu (v5Of [1, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd03, hu2, hu1] at hn3
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn3 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_02_03_j3 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = c₀) (h03 : poleCoef Q x f (pairV 0 3) = -c₀) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (3 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 3 2 (by decide)
    ![0, 1, 4]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![0, -1, 1, 0, 0] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 1]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hd01 : eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = 0 := by linear_combination hn0
    have hn1 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    simp only [hd01] at hn1
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn1 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn2 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    simp only [hd01, hu2] at hn2
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn2 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn3 := hu (v5Of [2, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [2, 3]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [2, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd01, hu2, hu1] at hn3
    have hd12 : eval (poleZ x) (pderiv (pairV 1 2) (pderiv top4V Q)) = 0 := by linear_combination -hn3
    have hn4 := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd01, hd12, hu2, hu1] at hn4
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_02_03_j4 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = c₀) (h03 : poleCoef Q x f (pairV 0 3) = -c₀) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (4 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 4 2 (by decide)
    ![0, 1, 3]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![0, -1, 1, 0, 0] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 1]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [0, 1]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hd01 : eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = 0 := by linear_combination hn0
    have hn1 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    simp only [hd01] at hn1
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn1 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn2 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    simp only [hd01, hu2] at hn2
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn2 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn3 := hu (v5Of [2, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [2, 3]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [2, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [2, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd01, hu2, hu1] at hn3
    have hd12 : eval (poleZ x) (pderiv (pairV 1 2) (pderiv top4V Q)) = 0 := by linear_combination -hn3
    have hn4 := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd01, hd12, hu2, hu1] at hn4
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_02_12_j0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = c₀) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = -c₀) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (0 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 0 4 (by decide)
    ![1, 2, 3]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![0, 0, 0, -1, 1] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn1 := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    simp only [hu2] at hn1
    have hd03 : eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = 0 := by linear_combination -hn1
    have hn2 := hu (v5Of [1, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    simp only [hd03, hu2] at hn2
    have hd13 : eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q)) = 0 := by linear_combination -hn2
    have hn3 := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd03, hd13, hu2] at hn3
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hn3 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn4 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd03, hd13, hu2, hu1] at hn4
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_02_12_j1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = c₀) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = -c₀) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (1 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 1 4 (by decide)
    ![0, 2, 3]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![0, 0, 0, -1, 1] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn1 := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    simp only [hu2] at hn1
    have hd03 : eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = 0 := by linear_combination -hn1
    have hn2 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    simp only [hd03, hu2] at hn2
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn2 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn3 := hu (v5Of [1, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 4]) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd03, hu2, hu1] at hn3
    have hd13 : eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q)) = 0 := by linear_combination -hn3
    have hn4 := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd03, hd13, hu2, hu1] at hn4
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_02_12_j2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = c₀) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = -c₀) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (2 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 2 4 (by decide)
    ![0, 1, 3]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![0, 0, 0, -1, 1] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn1 := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    simp only [hu2] at hn1
    have hd03 : eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = 0 := by linear_combination -hn1
    have hn2 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    simp only [hd03, hu2] at hn2
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn2 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn3 := hu (v5Of [1, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 4]) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd03, hu2, hu1] at hn3
    have hd13 : eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q)) = 0 := by linear_combination -hn3
    have hn4 := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd03, hd13, hu2, hu1] at hn4
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_03_13_j0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = c₀) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = -c₀) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (0 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 0 3 (by decide)
    ![1, 2, 4]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![0, 0, -1, 1, 0] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [0, 4]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hd02 : eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = 0 := by linear_combination hn0
    have hn1 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    simp only [hd02] at hn1
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn1 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn2 := hu (v5Of [1, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    simp only [hd02, hu2] at hn2
    have hd12 : eval (poleZ x) (pderiv (pairV 1 2) (pderiv top4V Q)) = 0 := by linear_combination hn2
    have hn3 := hu (v5Of [1, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd02, hd12, hu2] at hn3
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hn3 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn4 := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd02, hd12, hu2, hu1] at hn4
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_03_13_j1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = c₀) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = -c₀) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (1 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 1 3 (by decide)
    ![0, 2, 4]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![0, 0, -1, 1, 0] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [0, 4]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hd02 : eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = 0 := by linear_combination hn0
    have hn1 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    simp only [hd02] at hn1
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn1 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn2 := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    simp only [hd02, hu2] at hn2
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn2 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn3 := hu (v5Of [1, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd02, hu2, hu1] at hn3
    have hd12 : eval (poleZ x) (pderiv (pairV 1 2) (pderiv top4V Q)) = 0 := by linear_combination hn3
    have hn4 := hu (v5Of [1, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 4]) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd02, hd12, hu2, hu1] at hn4
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_12_13_j2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = c₀) (h13 : poleCoef Q x f (pairV 1 3) = -c₀) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (2 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 2 1 (by decide)
    ![0, 3, 4]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![-1, 1, 0, 0, 0] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [2, 3]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [2, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hd01 : eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = 0 := by linear_combination hn0
    have hn1 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    have hd02 : eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = 0 := by linear_combination hn1
    have hn2 := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    have hd03 : eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = 0 := by linear_combination hn2
    have hn3 := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd01, hd02, hd03] at hn3
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hn3 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn4 := hu (v5Of [1, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd01, hd02, hd03, hu2] at hn4
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn5 := hu (v5Of [2, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [2, 3]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [2, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [2, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn5
    simp only [hd01, hd02, hd03, hu2, hu1] at hn5
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn5 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_12_13_j3 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = c₀) (h13 : poleCoef Q x f (pairV 1 3) = -c₀) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (3 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 3 1 (by decide)
    ![0, 2, 4]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![-1, 1, 0, 0, 0] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [2, 3]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hd01 : eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = 0 := by linear_combination hn0
    have hn1 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    have hd02 : eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = 0 := by linear_combination hn1
    have hn2 := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    have hd03 : eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = 0 := by linear_combination hn2
    have hn3 := hu (v5Of [1, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd01, hd02, hd03] at hn3
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn3 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn4 := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd01, hd02, hd03, hu2] at hn4
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn5 := hu (v5Of [2, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [2, 3]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [2, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn5
    simp only [hd01, hd02, hd03, hu2, hu1] at hn5
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn5 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_12_13_j4 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = c₀) (h13 : poleCoef Q x f (pairV 1 3) = -c₀) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (4 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 4 1 (by decide)
    ![0, 2, 3]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![-1, 1, 0, 0, 0] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [2, 3]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 3]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [2, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hd01 : eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = 0 := by linear_combination hn0
    have hn1 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    have hd02 : eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = 0 := by linear_combination hn1
    have hn2 := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    have hd03 : eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = 0 := by linear_combination hn2
    have hn3 := hu (v5Of [1, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd01, hd02, hd03] at hn3
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn3 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn4 := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd01, hd02, hd03, hu2] at hn4
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn5 := hu (v5Of [2, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [2, 3]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [2, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 3]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [2, 3]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn5
    simp only [hd01, hd02, hd03, hu2, hu1] at hn5
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn5 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_13_23_j2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = c₀) (h23 : poleCoef Q x f (pairV 2 3) = -c₀) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (2 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 2 1 (by decide)
    ![0, 3, 4]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![-1, 1, 0, 0, 0] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [2, 4]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [2, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hd01 : eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = 0 := by linear_combination hn0
    have hn1 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    have hd02 : eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = 0 := by linear_combination hn1
    have hn2 := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    have hd03 : eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = 0 := by linear_combination hn2
    have hn3 := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd01, hd02, hd03] at hn3
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn3 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn4 := hu (v5Of [1, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 4]) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd01, hd02, hd03, hu2] at hn4
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn5 := hu (v5Of [2, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [2, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [2, 4]) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [2, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn5
    simp only [hd01, hd02, hd03, hu2, hu1] at hn5
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn5 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_13_23_j3 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = c₀) (h23 : poleCoef Q x f (pairV 2 3) = -c₀) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (3 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_rank3_zeroSumKer x f halp hEb 3 1 (by decide)
    ![0, 2, 4]
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide)
    ![-1, 1, 0, 0, 0] (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_five]; norm_num) ?_ ?_ ?_
  · exact check_MG_eq_zero_pl _ (by simp [h01]) (by simp [h01, h02]) (by simp [h02, h03])
      (by simp [h03]) (by simp [h01, h12]) (by simp [h02, h12, h13]) (by simp [h03, h13])
      (by simp [h12, h23]) (by simp [h13, h23]) (by simp [h23])
  · intro u hu
    have hi0 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hi0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
    have hi1 := hu (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_three] at hi1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi1
    rw [hu2] at hi1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
    have hi2 := hu (v5Of [2, 4]) (by decide); rw [Fin.sum_univ_three] at hi2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 4]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [2, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hi2
    rw [hu2, hu1] at hi2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
    funext a; fin_cases a <;> assumption
  · intro _ u hu
    have hn0 := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn0
    have hd01 : eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = 0 := by linear_combination hn0
    have hn1 := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn1
    have hd02 : eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = 0 := by linear_combination hn1
    have hn2 := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn2
    have hd03 : eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = 0 := by linear_combination hn2
    have hn3 := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
      h01, h02, h03, h12, h13, h23] at hn3
    simp only [hd01, hd02, hd03] at hn3
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -hn3 : c₀ * u 2 = 0)).resolve_left hc₀
    have hn4 := hu (v5Of [1, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 4]) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn4
    simp only [hd01, hd02, hd03, hu2] at hn4
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination -hn4 : c₀ * u 1 = 0)).resolve_left hc₀
    have hn5 := hu (v5Of [2, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at hn5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      poleNLin_eq_of_false_pl Q x 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [2, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [2, 4]) (by decide),
      poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 4]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [2, 4]) (by decide),
      h01, h02, h03, h12, h13, h23] at hn5
    simp only [hd01, hd02, hd03, hu2, hu1] at hn5
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -hn5 : c₀ * u 0 = 0)).resolve_left hc₀
    have hu0 : u = 0 := by funext a; fin_cases a <;> assumption
    intro S; rw [hu S, hu0]; simp

private theorem ex4_pair_01_02_w3_j3 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (3 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = c₀) (h02 : poleCoef Q x f (pairV 0 2) = -c₀) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (3 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 3 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 2 + w 3 + w 4 = 0 := by
    have h := hw2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 1]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [0, 1]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 2 + w 3 + w 4) = 0)).resolve_left hc₀
  have he1 : w 1 - w 3 - w 4 = 0 := by
    have h := hw2 (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 1 - w 3 - w 4) = 0)).resolve_left hc₀
  have he2 : w 0 = 0 := by
    have h := hw2 (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0) = 0)).resolve_left hc₀
  have hw0_s : w 0 = 0 := by linear_combination he2
  have hw1_s : w 1 = -s := by linear_combination - he0 - he2 + hbot
  have hw2_s : w 2 = s := by linear_combination (2) * he0 + he1 + he2 - hbot
  have hw3_s : w 3 = 0 := by linear_combination hwj
  have hw4_s : w 4 = -s := by linear_combination - he0 - he1 - he2 - hwj + hbot
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · have h := hw3 (v5Of [0, 1, 2]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 2]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 2]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · exact absurd rfl hm₀
    · have h := hw3 (v5Of [0, 1, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 3]) (lagW3 2) (by decide) (by decide) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_01_02_w3_j4 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (3 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = c₀) (h02 : poleCoef Q x f (pairV 0 2) = -c₀) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (4 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 4 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 2 + w 3 + w 4 = 0 := by
    have h := hw2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 1]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [0, 1]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 2 + w 3 + w 4) = 0)).resolve_left hc₀
  have he1 : w 1 - w 3 - w 4 = 0 := by
    have h := hw2 (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 1 - w 3 - w 4) = 0)).resolve_left hc₀
  have he2 : w 0 = 0 := by
    have h := hw2 (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0) = 0)).resolve_left hc₀
  have hw0_s : w 0 = 0 := by linear_combination he2
  have hw1_s : w 1 = -s := by linear_combination - he0 - he2 + hbot
  have hw2_s : w 2 = s := by linear_combination (2) * he0 + he1 + he2 - hbot
  have hw3_s : w 3 = -s := by linear_combination - he0 - he1 - he2 - hwj + hbot
  have hw4_s : w 4 = 0 := by linear_combination hwj
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · have h := hw3 (v5Of [0, 1, 2]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 2]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 2]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 3]) (lagW3 2) (by decide) (by decide) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · exact absurd rfl hm₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_02_03_w3_j1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (1 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = c₀) (h03 : poleCoef Q x f (pairV 0 3) = -c₀) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (1 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 1 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 3 + w 4 = 0 := by
    have h := hw2 (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 3 + w 4) = 0)).resolve_left hc₀
  have he1 : w 1 + w 2 - w 4 = 0 := by
    have h := hw2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 1 + w 2 - w 4) = 0)).resolve_left hc₀
  have he2 : w 0 = 0 := by
    have h := hw2 (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0) = 0)).resolve_left hc₀
  have hw0_s : w 0 = 0 := by linear_combination he2
  have hw1_s : w 1 = 0 := by linear_combination hwj
  have hw2_s : w 2 = -s := by linear_combination - he0 - he2 - hwj + hbot
  have hw3_s : w 3 = s := by linear_combination (2) * he0 + he1 + he2 - hbot
  have hw4_s : w 4 = -s := by linear_combination - he0 - he1 - he2 + hbot
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · have h := hw3 (v5Of [0, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2, 3]) (lagW3 1) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · exact absurd rfl hm₀
    · have h := hw3 (v5Of [0, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2, 3]) (lagW3 1) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2, 3]) (lagW3 1) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2, 4]) (lagW3 1) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 2, 4]) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) * s = 0)).resolve_left har₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_02_03_w3_j2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (1 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = c₀) (h03 : poleCoef Q x f (pairV 0 3) = -c₀) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (2 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 2 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 3 + w 4 = 0 := by
    have h := hw2 (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 3 + w 4) = 0)).resolve_left hc₀
  have he1 : w 1 + w 2 - w 4 = 0 := by
    have h := hw2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 1 + w 2 - w 4) = 0)).resolve_left hc₀
  have he2 : w 0 = 0 := by
    have h := hw2 (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0) = 0)).resolve_left hc₀
  have hw0_s : w 0 = 0 := by linear_combination he2
  have hw1_s : w 1 = -s := by linear_combination - he0 - he2 - hwj + hbot
  have hw2_s : w 2 = 0 := by linear_combination hwj
  have hw3_s : w 3 = s := by linear_combination (2) * he0 + he1 + he2 - hbot
  have hw4_s : w 4 = -s := by linear_combination - he0 - he1 - he2 + hbot
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · have h := hw3 (v5Of [0, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2, 3]) (lagW3 1) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2, 3]) (lagW3 1) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · exact absurd rfl hm₀
    · have h := hw3 (v5Of [0, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2, 3]) (lagW3 1) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2, 4]) (lagW3 1) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 2, 4]) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) * s = 0)).resolve_left har₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_02_12_w3_j3 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (3 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = c₀) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = -c₀) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (3 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 3 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 3 + w 4 = 0 := by
    have h := hw2 (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 3 + w 4) = 0)).resolve_left hc₀
  have he1 : w 1 + w 2 = 0 := by
    have h := hw2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 1 + w 2) = 0)).resolve_left hc₀
  have he2 : w 0 - w 2 = 0 := by
    have h := hw2 (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0 - w 2) = 0)).resolve_left hc₀
  have hw0_s : w 0 = -s := by linear_combination - he0 - he1 + hbot
  have hw1_s : w 1 = s := by linear_combination he0 + (2) * he1 + he2 - hbot
  have hw2_s : w 2 = -s := by linear_combination - he0 - he1 - he2 + hbot
  have hw3_s : w 3 = 0 := by linear_combination hwj
  have hw4_s : w 4 = 0 := by linear_combination he0 - hwj
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · have h := hw3 (v5Of [0, 1, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 3]) (lagW3 2) (by decide) (by decide) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 3]) (lagW3 2) (by decide) (by decide) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2, 3]) (lagW3 1) (by decide) (by decide) (by decide), ha0 1 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · exact absurd rfl hm₀
    · have h := hw3 (v5Of [0, 1, 2]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_02_12_w3_j4 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (3 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = c₀) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = -c₀) (h13 : poleCoef Q x f (pairV 1 3) = 0) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (4 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 4 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 3 + w 4 = 0 := by
    have h := hw2 (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 3 + w 4) = 0)).resolve_left hc₀
  have he1 : w 1 + w 2 = 0 := by
    have h := hw2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 1 + w 2) = 0)).resolve_left hc₀
  have he2 : w 0 - w 2 = 0 := by
    have h := hw2 (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0 - w 2) = 0)).resolve_left hc₀
  have hw0_s : w 0 = -s := by linear_combination - he0 - he1 + hbot
  have hw1_s : w 1 = s := by linear_combination he0 + (2) * he1 + he2 - hbot
  have hw2_s : w 2 = -s := by linear_combination - he0 - he1 - he2 + hbot
  have hw3_s : w 3 = 0 := by linear_combination he0 - hwj
  have hw4_s : w 4 = 0 := by linear_combination hwj
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · have h := hw3 (v5Of [0, 1, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 3]) (lagW3 2) (by decide) (by decide) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 3]) (lagW3 2) (by decide) (by decide) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2, 3]) (lagW3 1) (by decide) (by decide) (by decide), ha0 1 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 2]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 1, 2]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · exact absurd rfl hm₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_03_13_w3_j2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (2 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = c₀) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = -c₀) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (2 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 2 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 4 = 0 := by
    have h := hw2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 4) = 0)).resolve_left hc₀
  have he1 : w 1 + w 2 + w 3 = 0 := by
    have h := hw2 (v5Of [0, 4]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 1 + w 2 + w 3) = 0)).resolve_left hc₀
  have he2 : w 0 - w 2 - w 3 = 0 := by
    have h := hw2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 4]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0 - w 2 - w 3) = 0)).resolve_left hc₀
  have hw0_s : w 0 = -s := by linear_combination - he0 - he1 + hbot
  have hw1_s : w 1 = s := by linear_combination he0 + (2) * he1 + he2 - hbot
  have hw2_s : w 2 = 0 := by linear_combination hwj
  have hw3_s : w 3 = -s := by linear_combination - he0 - he1 - he2 - hwj + hbot
  have hw4_s : w 4 = 0 := by linear_combination he0
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · have h := hw3 (v5Of [0, 1, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 1, 4]) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 1, 4]) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · exact absurd rfl hm₀
    · have h := hw3 (v5Of [0, 2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2, 4]) (lagW3 1) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 2, 4]) (by decide), ha0 1 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 3]) (lagW3 2) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) * s = 0)).resolve_left har₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_03_13_w3_j3 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (2 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = c₀) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = -c₀) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (3 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 3 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 4 = 0 := by
    have h := hw2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 4) = 0)).resolve_left hc₀
  have he1 : w 1 + w 2 + w 3 = 0 := by
    have h := hw2 (v5Of [0, 4]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [0, 4]) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 1 + w 2 + w 3) = 0)).resolve_left hc₀
  have he2 : w 0 - w 2 - w 3 = 0 := by
    have h := hw2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 4]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0 - w 2 - w 3) = 0)).resolve_left hc₀
  have hw0_s : w 0 = -s := by linear_combination - he0 - he1 + hbot
  have hw1_s : w 1 = s := by linear_combination he0 + (2) * he1 + he2 - hbot
  have hw2_s : w 2 = -s := by linear_combination - he0 - he1 - he2 - hwj + hbot
  have hw3_s : w 3 = 0 := by linear_combination hwj
  have hw4_s : w 4 = 0 := by linear_combination he0
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · have h := hw3 (v5Of [0, 1, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 1, 4]) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 1, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 1, 4]) (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [0, 2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2, 4]) (lagW3 1) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 2, 4]) (by decide), ha0 1 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · exact absurd rfl hm₀
    · have h := hw3 (v5Of [0, 1, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 1, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1, 3]) (lagW3 2) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) * s = 0)).resolve_left har₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_12_13_w3_j0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (0 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = c₀) (h13 : poleCoef Q x f (pairV 1 3) = -c₀) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (0 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 0 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 3 + w 4 = 0 := by
    have h := hw2 (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 3 + w 4) = 0)).resolve_left hc₀
  have he1 : w 2 - w 4 = 0 := by
    have h := hw2 (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 2 - w 4) = 0)).resolve_left hc₀
  have he2 : w 0 + w 1 = 0 := by
    have h := hw2 (v5Of [2, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [2, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0 + w 1) = 0)).resolve_left hc₀
  have hw0_s : w 0 = 0 := by linear_combination hwj
  have hw1_s : w 1 = 0 := by linear_combination he2 - hwj
  have hw2_s : w 2 = -s := by linear_combination - he0 - he2 + hbot
  have hw3_s : w 3 = s := by linear_combination (2) * he0 + he1 + he2 - hbot
  have hw4_s : w 4 = -s := by linear_combination - he0 - he1 - he2 + hbot
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hm₀
    · have h := hw3 (v5Of [1, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [1, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [1, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [1, 2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2, 4]) (lagW3 0) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 2, 4]) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_12_13_w3_j1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (0 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = c₀) (h13 : poleCoef Q x f (pairV 1 3) = -c₀) (h23 : poleCoef Q x f (pairV 2 3) = 0) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (1 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 1 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 3 + w 4 = 0 := by
    have h := hw2 (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 3 + w 4) = 0)).resolve_left hc₀
  have he1 : w 2 - w 4 = 0 := by
    have h := hw2 (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 2 - w 4) = 0)).resolve_left hc₀
  have he2 : w 0 + w 1 = 0 := by
    have h := hw2 (v5Of [2, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [2, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0 + w 1) = 0)).resolve_left hc₀
  have hw0_s : w 0 = 0 := by linear_combination he2 - hwj
  have hw1_s : w 1 = 0 := by linear_combination hwj
  have hw2_s : w 2 = -s := by linear_combination - he0 - he2 + hbot
  have hw3_s : w 3 = s := by linear_combination (2) * he0 + he1 + he2 - hbot
  have hw4_s : w 4 = -s := by linear_combination - he0 - he1 - he2 + hbot
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · have h := hw3 (v5Of [1, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · exact absurd rfl hm₀
    · have h := hw3 (v5Of [1, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [1, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [1, 2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2, 4]) (lagW3 0) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 2, 4]) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_13_23_w3_j0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (0 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = c₀) (h23 : poleCoef Q x f (pairV 2 3) = -c₀) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (0 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 0 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 4 = 0 := by
    have h := hw2 (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 4) = 0)).resolve_left hc₀
  have he1 : w 2 + w 3 = 0 := by
    have h := hw2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 4]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 2 + w 3) = 0)).resolve_left hc₀
  have he2 : w 0 + w 1 - w 3 = 0 := by
    have h := hw2 (v5Of [2, 4]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [2, 4]) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0 + w 1 - w 3) = 0)).resolve_left hc₀
  have hw0_s : w 0 = 0 := by linear_combination hwj
  have hw1_s : w 1 = -s := by linear_combination - he0 - he1 - hwj + hbot
  have hw2_s : w 2 = s := by linear_combination he0 + (2) * he1 + he2 - hbot
  have hw3_s : w 3 = -s := by linear_combination - he0 - he1 - he2 + hbot
  have hw4_s : w 4 = 0 := by linear_combination he0
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hm₀
    · have h := hw3 (v5Of [1, 2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2, 4]) (lagW3 0) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 2, 4]) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [1, 2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2, 4]) (lagW3 0) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 2, 4]) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [1, 3, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3, 4]) (lagW3 1) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3, 4]) (lagW3 0) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 3, 4]) (by decide), ha0 1 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [1, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

private theorem ex4_pair_13_23_w3_j1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ha0 : ∀ r : Fin 4, r ≠ (0 : Fin 4) → eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) = 0)
    (har₀ : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = 0) (h03 : poleCoef Q x f (pairV 0 3) = 0) (h12 : poleCoef Q x f (pairV 1 2) = 0) (h13 : poleCoef Q x f (pairV 1 3) = c₀) (h23 : poleCoef Q x f (pairV 2 3) = -c₀) :
    ∃ bad : Finset K, ∀ ζ ∉ bad, ∃ η : Vertex 5 → K, ∀ m ≠ (1 : Fin 5),
      poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  refine ex4_of_w3_inconsistent x f halp hEb hE3 1 fun m₀ hm₀ w s hwj hbot hw2 hw3 ↦ ?_
  rw [Fin.sum_univ_five] at hbot
  have he0 : w 4 = 0 := by
    have h := hw2 (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 4) = 0)).resolve_left hc₀
  have he1 : w 2 + w 3 = 0 := by
    have h := hw2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 4]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [1, 4]) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 2 + w 3) = 0)).resolve_left hc₀
  have he2 : w 0 + w 1 - w 3 = 0 := by
    have h := hw2 (v5Of [2, 4]) (by decide); rw [Fin.sum_univ_five] at h
    simp only [poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 4 (v5Of [2, 4]) (by decide), h01, h02, h03, h12, h13, h23] at h
    exact (mul_eq_zero.mp (by linear_combination h : c₀ * (w 0 + w 1 - w 3) = 0)).resolve_left hc₀
  have hw0_s : w 0 = -s := by linear_combination - he0 - he1 - hwj + hbot
  have hw1_s : w 1 = 0 := by linear_combination hwj
  have hw2_s : w 2 = s := by linear_combination he0 + (2) * he1 + he2 - hbot
  have hw3_s : w 3 = -s := by linear_combination - he0 - he1 - he2 + hbot
  have hw4_s : w 4 = 0 := by linear_combination he0
  have hs0 : s = 0 := by
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · have h := hw3 (v5Of [1, 2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2, 4]) (lagW3 0) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 2, 4]) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · exact absurd rfl hm₀
    · have h := hw3 (v5Of [1, 2, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 2, 4]) (lagW3 0) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 2, 4]) (by decide), ha0 2 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination -h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [1, 3, 4]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3, 4]) (lagW3 1) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3, 4]) (by decide),
          poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3, 4]) (lagW3 0) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3, 4]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 3, 4]) (by decide), ha0 1 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
    · have h := hw3 (v5Of [1, 2, 3]) (by decide); rw [Fin.sum_univ_five] at h
      simp only [poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 2, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide), ha0 3 (by decide)] at h
      rw [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s] at h
      exact (mul_eq_zero.mp (by linear_combination h : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) * s = 0)).resolve_left har₀
  refine ⟨funext fun m ↦ ?_, hs0⟩
  fin_cases m <;> simp [hw0_s, hw1_s, hw2_s, hw3_s, hw4_s, hs0]

set_option maxHeartbeats 800000 in
/-- **Complete Family 7 (`f8`) kill from `clearLag4_g(2, v₂) = 0`:**
handles ALL cases of `f8`:
- Not Subcase 2c → `ex4_of_rank3_zeroSumKer` gives cofinite `ex4(2, ζ)`.
- Subcase 2c with `d01 ≠ 0 ∧ d23 ≠ 0` → `ex4_of_f8_subcase2c_nonzero` gives cofinite `ex4(2, ζ)`.
- Subcase 2c with `d01 = 0` → Twin 1 explicit limit vectors `(η₀, η₁)` via `eval_pG2Poly_eq_zero_of_clearLag4_of_limit`.
- Subcase 2c with `d23 = 0` → Twin 2 explicit limit vectors `(η₀, η₁)` via `eval_pG2Poly_eq_zero_of_clearLag4_of_limit`. -/
private theorem kill_f8_of_clearLag4_g [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x₀ x₁ x₂ x₃ : K}
    (x : Fin 4 → K) (hxdef : x = ![x₀, x₁, x₂, x₃])
    (f c : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hc_const : ∀ ζ : K, eval ![x₂, x₃, ζ] (allDegBeta Q) + c * eval ![x₂, x₃, ζ] (allDegAlpha Q) = 0)
    (bad0 : Finset K)
    (hgood0 : ∀ ζ ∉ bad0, ζ ≠ f ∧ eval ![x₁, x₂, x₃, ζ] (allDegA Q) ≠ 0 ∧
      eval ![x₂, x₃, ζ] (allDegAlpha Q) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (h01 : poleCoef Q x f (pairV 0 1) = 0) (h02 : poleCoef Q x f (pairV 0 2) = c₀)
    (h03 : poleCoef Q x f (pairV 0 3) = -c₀) (h12 : poleCoef Q x f (pairV 1 2) = -c₀)
    (h13 : poleCoef Q x f (pairV 1 3) = c₀) (h23 : poleCoef Q x f (pairV 2 3) = 0)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (hgv₂ : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hG0 : clearLag4 Q x 2 (pderiv v₂ (topAt c Q)) = 0) :
    PointKill Q x₀ x₁ x₂ x₃ := by
  classical
  have hx123 : ∀ ζ : K, ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := fun ζ ↦ by
    rw [hxdef]; funext i; fin_cases i <;> rfl
  have hx23 : ∀ ζ : K, ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := fun ζ ↦ by
    rw [hxdef]; funext i; fin_cases i <;> rfl
  let v2k : Fin 5 → K := ![-1, 1, 0, -1, 1]
  let S3 : Fin 3 → Fin 5 := ![0, 1, 3]
  by_cases h2c : (∀ S : Vertex 5, ∑ m : Fin 5, poleCoefV5 Q x f m S * v2k m = 0) ∧
      (∃ u : Fin 3 → K, ∀ S : Vertex 5,
        ∑ m : Fin 5, poleNLin Q x m (Pi.single S (1 : K)) * v2k m =
          ∑ a : Fin 3, poleCoefV5 Q x f (S3 a) S * u a) ∧
      (∃ S₁ : Vertex 5, ∑ m : Fin 5, poleNLin Q x m (Pi.single S₁ (1 : K)) * v2k m ≠ 0)
  · -- Subcase 2c: extract the exact `D₂` relations from `hu` on wt-2 rows!
    obtain ⟨hMf, ⟨u, hu⟩, ⟨S₁, hS₁⟩⟩ := h2c
    set d01 := eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q))
    set d02 := eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q))
    set d03 := eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q))
    set d12 := eval (poleZ x) (pderiv (pairV 1 2) (pderiv top4V Q))
    set d13 := eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q))
    set d23 := eval (poleZ x) (pderiv (pairV 2 3) (pderiv top4V Q))
    have e02 : d01 = c₀ * u 2 := by
      have h := hu (v5Of [0, 2]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at h
      simp only [v2k, S3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [0, 2]) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        h01, h02] at h
      linear_combination h
    have e04 : u 1 + u 2 = 0 := by
      have h := hu (v5Of [0, 4]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at h
      simp only [v2k, S3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 4]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [0, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 4]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        h03] at h
      exact (mul_eq_zero.mp (by linear_combination h : c₀ * (u 1 + u 2) = 0)).resolve_left hc₀
    have e03 : d02 + d03 = c₀ * u 1 := by
      have h := hu (v5Of [0, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at h
      simp only [v2k, S3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
        h02] at h
      linear_combination h
    have e13 : -d02 + d13 = c₀ * u 0 := by
      have h := hu (v5Of [1, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at h
      simp only [v2k, S3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
        h02] at h
      linear_combination h
    have e23 : d23 = -c₀ * (u 0 + u 1) := by
      have h := hu (v5Of [2, 3]); rw [Fin.sum_univ_five, Fin.sum_univ_three] at h
      simp only [v2k, S3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        poleNLin_eq_of_false_pl Q x 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_of_false_pl Q x 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 2 (v5Of [2, 3]) (by decide),
        poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [2, 3]) (by decide),
        poleNLin_eq_of_false_pl Q x 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [2, 3]) (by decide),
        h12] at h
      linear_combination h
    have hd03_eq : d03 = -d01 - d02 := by linear_combination e03 + e02 + c₀ * e04
    have hd23_eq : d23 = d01 + d02 - d13 := by linear_combination e23 + e13 - e02 - c₀ * e04
    have hu_ne : u ≠ 0 := fun hu0 ↦ hS₁ (by rw [hu S₁, hu0]; simp)
    by_cases hd01 : d01 = 0
    · -- **Twin 1 (`d01 = 0`):** `d02 ≠ d13`, explicit 3-coord `(η₀, η₁)` kills EVERY `ζ ∉ bad0`!
      have hdiff : d02 - d13 ≠ 0 := by
        intro h0
        apply hu_ne; funext a
        have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -e02 + hd01 : c₀ * u 2 = 0)).resolve_left hc₀
        have hu1 : u 1 = 0 := by linear_combination e04 - hu2
        have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -e13 - h0 : c₀ * u 0 = 0)).resolve_left hc₀
        fin_cases a <;> assumption
      have hd03' : d03 = -d02 := by linear_combination hd03_eq - hd01
      have hd23' : d23 = d02 - d13 := by linear_combination hd23_eq + hd01
      refine ⟨bad0, fun ζ hζ ↦ Or.inl ⟨v₂, hv₂, hgv₂, ?_⟩⟩
      have hαζ : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact (hgood0 ζ hζ).2.2
      set t : K := ζ - f
      set DAb : K := eval (poleZ x) (pderiv bot4V (pderiv top4V Q))
      let η₁ := linCombDir ![v5Of [0, 2], v5Of [1, 3], v5Of [1, 4]]
        ![(c₀ + d13 * t) / (c₀ * (d02 - d13)), -(c₀ + d02 * t) / (c₀ * (d02 - d13)),
          -(c₀ + d02 * t) / (c₀ * (d02 - d13))]
      let η₀ := linCombDir ![v5Of [], v5Of [0, 3], v5Of [1, 3]]
        ![(c₀ + d02 * t) / (c₀ * DAb), -t / c₀, -t / c₀]
      rw [← hx123]
      refine eval_pG2Poly_eq_zero_of_clearLag4_of_limit hMA x c ζ hαζ (by rw [hx23]; exact hc_const ζ)
        v₂ hv₂ 2 hG0 η₀ η₁ fun r ↦ ?_
      have hN1_0 : poleN Q x η₁ 0 = 0 := by
        dsimp only [η₁]; rw [poleN_linCombDir_pl, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 2]) (by decide),
          poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl,
          show eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = d03 from rfl, hd03']
        field_simp [hc₀, hdiff]; ring
      have hC1_0 : poleM Q x η₁ 0 + ζ * poleN Q x η₁ 0 = 0 := by
        dsimp only [η₁]; rw [poleCons_linCombDir, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
          poleCoef_add_t_pl Q x f ζ, h02, h03,
          show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl,
          show eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = d03 from rfl, hd03']
        field_simp [hc₀, hdiff]; dsimp only [t]; ring
      have hN1_1 : poleN Q x η₁ 1 = 0 := by
        dsimp only [η₁]; rw [poleN_linCombDir_pl, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 4]) (by decide),
          show eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = d01 from rfl, hd01]
        ring
      have hC1_1 : poleM Q x η₁ 1 + ζ * poleN Q x η₁ 1 = 0 := by
        dsimp only [η₁]; rw [poleCons_linCombDir, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 4]) (by decide),
          poleCoef_add_t_pl Q x f ζ, h01,
          show eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = d01 from rfl, hd01]
        ring
      have hN1_3 : poleN Q x η₁ 3 = 1 := by
        dsimp only [η₁]; rw [poleN_linCombDir_pl, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl,
          show eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q)) = d13 from rfl]
        field_simp [hc₀, hdiff]; ring
      have hC1_3 : poleM Q x η₁ 3 + ζ * poleN Q x η₁ 3 = 0 := by
        dsimp only [η₁]; rw [poleCons_linCombDir, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_of_false Q x ζ 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoef_add_t_pl Q x f ζ, h02, h13,
          show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl,
          show eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q)) = d13 from rfl]
        field_simp [hc₀, hdiff]; dsimp only [t]; ring
      have hN1_4 : poleN Q x η₁ 4 = 1 := by
        dsimp only [η₁]; rw [poleN_linCombDir_pl, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 4 (v5Of [1, 4]) (by decide),
          show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl,
          show eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q)) = d13 from rfl]
        field_simp [hc₀, hdiff]; ring
      have hC1_4 : poleM Q x η₁ 4 + ζ * poleN Q x η₁ 4 = 0 := by
        dsimp only [η₁]; rw [poleCons_linCombDir, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x ζ 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [1, 4]) (by decide),
          poleCoef_add_t_pl Q x f ζ, h02, h13,
          show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl,
          show eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q)) = d13 from rfl]
        field_simp [hc₀, hdiff]; dsimp only [t]; ring
      have hbot_f : poleCoef Q x f bot4V = 0 := by unfold poleCoef; rw [hEb]; ring
      have hN0_0 : poleN Q x η₀ 0 = 1 := by
        dsimp only [η₀]; rw [poleN_linCombDir_pl, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleNLin_eq_of_false_pl Q x 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
          poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
          show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
        field_simp [hc₀, halp]; ring
      have hC0_0 : poleM Q x η₀ 0 + ζ * poleN Q x η₀ 0 = 0 := by
        dsimp only [η₀]; rw [poleCons_linCombDir, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleCoefV5_eq_of_false Q x ζ 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoef_add_t_pl Q x f ζ, hbot_f, h02,
          show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
          show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
        field_simp [hc₀, halp]; dsimp only [t]; ring
      have hN0_1 : poleN Q x η₀ 1 = 1 := by
        dsimp only [η₀]; rw [poleN_linCombDir_pl, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleNLin_eq_of_false_pl Q x 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
          poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
          show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
          show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
        field_simp [hc₀, halp]; ring
      have hC0_1 : poleM Q x η₀ 1 + ζ * poleN Q x η₀ 1 = 0 := by
        dsimp only [η₀]; rw [poleCons_linCombDir, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleCoefV5_eq_of_false Q x ζ 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 3]) (by decide),
          poleCoef_add_t_pl Q x f ζ, hbot_f, h02,
          show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
          show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
        field_simp [hc₀, halp]; dsimp only [t]; ring
      have hsa0 : Fin.succAbove (2 : Fin 5) 0 = 0 := by decide
      have hsa1 : Fin.succAbove (2 : Fin 5) 1 = 1 := by decide
      have hsa2 : Fin.succAbove (2 : Fin 5) 2 = 3 := by decide
      have hsa3 : Fin.succAbove (2 : Fin 5) 3 = 4 := by decide
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by fin_cases r <;> simp) with rfl | rfl | rfl | rfl
      · rw [hsa0]; right; refine ⟨hN1_0, by linear_combination hC1_0 - ζ * hN1_0, by rw [hN0_0]; exact one_ne_zero, hC0_0⟩
      · rw [hsa1]; right; refine ⟨hN1_1, by linear_combination hC1_1 - ζ * hN1_1, by rw [hN0_1]; exact one_ne_zero, hC0_1⟩
      · rw [hsa2]; left; exact ⟨by rw [hN1_3]; exact one_ne_zero, hC1_3⟩
      · rw [hsa3]; left; exact ⟨by rw [hN1_4]; exact one_ne_zero, hC1_4⟩
    · by_cases hd23 : d23 = 0
      · -- **Twin 2 (`d23 = 0`):** `d02 ≠ d13`, explicit 4-coord `(η₀, η₁)` kills EVERY `ζ ∉ bad0`!
        have hdiff : d02 - d13 ≠ 0 := by
          intro h0
          apply hu_ne; funext a
          have hd01z : d01 = 0 := by linear_combination -hd23_eq + hd23 - h0
          have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination -e02 + hd01z : c₀ * u 2 = 0)).resolve_left hc₀
          have hu1 : u 1 = 0 := by linear_combination e04 - hu2
          have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination -e13 - h0 : c₀ * u 0 = 0)).resolve_left hc₀
          fin_cases a <;> assumption
        have hd01' : d01 = d13 - d02 := by linear_combination -hd23_eq + hd23
        have hd03' : d03 = -d13 := by linear_combination hd03_eq - hd01'
        refine ⟨bad0, fun ζ hζ ↦ Or.inl ⟨v₂, hv₂, hgv₂, ?_⟩⟩
        have hαζ : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact (hgood0 ζ hζ).2.2
        set t : K := ζ - f
        set DAb : K := eval (poleZ x) (pderiv bot4V (pderiv top4V Q))
        let η₁ := linCombDir ![v5Of [], v5Of [0, 1], v5Of [0, 3], v5Of [1, 3]]
          ![(c₀ + d02 * t) / (c₀ * DAb), (c₀ + d02 * t) / (c₀ * (d02 - d13)), -t / c₀, -t / c₀]
        let η₀ := linCombDir ![v5Of [], v5Of [0, 2]]
          ![(c₀ + d02 * t) / (c₀ * DAb), -t / c₀]
        rw [← hx123]
        refine eval_pG2Poly_eq_zero_of_clearLag4_of_limit hMA x c ζ hαζ (by rw [hx23]; exact hc_const ζ)
          v₂ hv₂ 2 hG0 η₀ η₁ fun r ↦ ?_
        have hbot_f : poleCoef Q x f bot4V = 0 := by unfold poleCoef; rw [hEb]; ring
        have hN1_0 : poleN Q x η₁ 0 = 1 := by
          dsimp only [η₁]; rw [poleN_linCombDir_pl, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            poleNLin_eq_of_false_pl Q x 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 1]) (by decide),
            poleNLin_eq_zero_of_true_pl Q x 0 (v5Of [0, 3]) (by decide),
            poleNLin_eq_of_false_pl Q x 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
          field_simp [hc₀, halp]; ring
        have hC1_0 : poleM Q x η₁ 0 + ζ * poleN Q x η₁ 0 = 0 := by
          dsimp only [η₁]; rw [poleCons_linCombDir, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            poleCoefV5_eq_of_false Q x ζ 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 3]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
            poleCoef_add_t_pl Q x f ζ, hbot_f, h02,
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
          field_simp [hc₀, halp]; dsimp only [t]; ring
        have hN1_1 : poleN Q x η₁ 1 = 1 := by
          dsimp only [η₁]; rw [poleN_linCombDir_pl, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            poleNLin_eq_of_false_pl Q x 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [0, 1]) (by decide),
            poleNLin_eq_of_false_pl Q x 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
            poleNLin_eq_zero_of_true_pl Q x 1 (v5Of [1, 3]) (by decide),
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
          field_simp [hc₀, halp]; ring
        have hC1_1 : poleM Q x η₁ 1 + ζ * poleN Q x η₁ 1 = 0 := by
          dsimp only [η₁]; rw [poleCons_linCombDir, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            poleCoefV5_eq_of_false Q x ζ 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 3]) (by decide),
            poleCoef_add_t_pl Q x f ζ, hbot_f, h02,
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
          field_simp [hc₀, halp]; dsimp only [t]; ring
        have hN1_3 : poleN Q x η₁ 3 = 0 := by
          dsimp only [η₁]; rw [poleN_linCombDir_pl, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            poleNLin_eq_of_false_pl Q x 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
            poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [0, 3]) (by decide),
            poleNLin_eq_zero_of_true_pl Q x 3 (v5Of [1, 3]) (by decide),
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = d01 from rfl, hd01']
          field_simp [hc₀, halp, hdiff]; ring
        have hC1_3 : poleM Q x η₁ 3 + ζ * poleN Q x η₁ 3 = 0 := by
          dsimp only [η₁]; rw [poleCons_linCombDir, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            poleCoefV5_eq_of_false Q x ζ 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [0, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [1, 3]) (by decide),
            poleCoef_add_t_pl Q x f ζ, hbot_f, h01,
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = d01 from rfl, hd01']
          field_simp [hc₀, halp, hdiff]; dsimp only [t]; ring
        have hN1_4 : poleN Q x η₁ 4 = 0 := by
          dsimp only [η₁]; rw [poleN_linCombDir_pl, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            poleNLin_eq_of_false_pl Q x 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
            poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
            poleNLin_eq_of_false_pl Q x 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = d01 from rfl,
            show eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = d03 from rfl,
            show eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q)) = d13 from rfl, hd01', hd03']
          field_simp [hc₀, halp, hdiff]; ring
        have hC1_4 : poleM Q x η₁ 4 + ζ * poleN Q x η₁ 4 = 0 := by
          dsimp only [η₁]; rw [poleCons_linCombDir, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            poleCoefV5_eq_of_false Q x ζ 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
            poleCoef_add_t_pl Q x f ζ, hbot_f, h01, h03, h13,
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) = d01 from rfl,
            show eval (poleZ x) (pderiv (pairV 0 3) (pderiv top4V Q)) = d03 from rfl,
            show eval (poleZ x) (pderiv (pairV 1 3) (pderiv top4V Q)) = d13 from rfl, hd01', hd03']
          field_simp [hc₀, halp, hdiff]; dsimp only [t]; ring
        have hN0_3 : poleN Q x η₀ 3 = 1 := by
          dsimp only [η₀]; rw [poleN_linCombDir_pl, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            poleNLin_eq_of_false_pl Q x 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleNLin_eq_of_false_pl Q x 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
          field_simp [hc₀, halp]; ring
        have hC0_3 : poleM Q x η₀ 3 + ζ * poleN Q x η₀ 3 = 0 := by
          dsimp only [η₀]; rw [poleCons_linCombDir, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            poleCoefV5_eq_of_false Q x ζ 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
            poleCoef_add_t_pl Q x f ζ, hbot_f, h02,
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
          field_simp [hc₀, halp]; dsimp only [t]; ring
        have hN0_4 : poleN Q x η₀ 4 = 1 := by
          dsimp only [η₀]; rw [poleN_linCombDir_pl, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            poleNLin_eq_of_false_pl Q x 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleNLin_eq_of_false_pl Q x 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
          field_simp [hc₀, halp]; ring
        have hC0_4 : poleM Q x η₀ 4 + ζ * poleN Q x η₀ 4 = 0 := by
          dsimp only [η₀]; rw [poleCons_linCombDir, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            poleCoefV5_eq_of_false Q x ζ 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
            poleCoef_add_t_pl Q x f ζ, hbot_f, h02,
            show eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = DAb from rfl,
            show eval (poleZ x) (pderiv (pairV 0 2) (pderiv top4V Q)) = d02 from rfl]
          field_simp [hc₀, halp]; dsimp only [t]; ring
        have hsa0 : Fin.succAbove (2 : Fin 5) 0 = 0 := by decide
        have hsa1 : Fin.succAbove (2 : Fin 5) 1 = 1 := by decide
        have hsa2 : Fin.succAbove (2 : Fin 5) 2 = 3 := by decide
        have hsa3 : Fin.succAbove (2 : Fin 5) 3 = 4 := by decide
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by fin_cases r <;> simp) with rfl | rfl | rfl | rfl
        · rw [hsa0]; left; exact ⟨by rw [hN1_0]; exact one_ne_zero, hC1_0⟩
        · rw [hsa1]; left; exact ⟨by rw [hN1_1]; exact one_ne_zero, hC1_1⟩
        · rw [hsa2]; right; refine ⟨hN1_3, by linear_combination hC1_3 - ζ * hN1_3, by rw [hN0_3]; exact one_ne_zero, hC0_3⟩
        · rw [hsa3]; right; refine ⟨hN1_4, by linear_combination hC1_4 - ζ * hN1_4, by rw [hN0_4]; exact one_ne_zero, hC0_4⟩
      · -- Subcase 2c with `d01 ≠ 0 ∧ d23 ≠ 0`: `ex4_of_f8_subcase2c_nonzero` gives cofinite `ex4(2, ζ)`!
        obtain ⟨bad2, hex2⟩ := ex4_of_f8_subcase2c_nonzero x f halp hEb hc₀
          ⟨h01, h02, h03, h12, h13, h23⟩ hMf u hu hd01 hd23
        refine ⟨bad0 ∪ bad2, fun ζ hζ ↦ Or.inl ⟨v₂, hv₂, hgv₂, ?_⟩⟩
        have hαζ : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by
          rw [hx23]; exact (hgood0 ζ (fun h ↦ hζ (Finset.mem_union_left _ h))).2.2
        obtain ⟨η, hη⟩ := hex2 ζ (fun h ↦ hζ (Finset.mem_union_right _ h))
        rw [← hx123]
        exact eval_pG2Poly_eq_zero_of_clearLag4_of_ex4 hMA x c ζ hαζ (by rw [hx23]; exact hc_const ζ)
          v₂ hv₂ 2 hG0 η (fun m hm ↦ (hη m hm).1) (fun m hm ↦ (hη m hm).2)
  · -- Not Subcase 2c: `ex4_of_rank3_zeroSumKer` gives cofinite `ex4(2, ζ)` directly!
    have hex2 : ∃ bad2 : Finset K, ∀ ζ ∉ bad2, ∃ η : Vertex 5 → K, ∀ m ≠ (2 : Fin 5),
        poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
      refine ex4_of_rank3_zeroSumKer x f halp hEb 2 4 (by decide) S3
        (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [S3])
        (by intro a; fin_cases a <;> simp [S3]) (by intro a; fin_cases a <;> simp [S3])
        v2k (by norm_num [v2k]) (by norm_num [v2k]) (by rw [Fin.sum_univ_five]; norm_num [v2k]) ?_ ?_ ?_
      · exact check_MG_eq_zero_pl _ (by simp [v2k, h01]) (by simp [v2k, h01, h02]) (by simp [v2k, h02, h03])
          (by simp [v2k, h03]) (by simp [v2k, h01, h12]) (by simp [v2k, h02, h12, h13]) (by simp [v2k, h03, h13])
          (by simp [v2k, h12, h23]) (by simp [v2k, h13, h23]) (by simp [v2k, h23])
      · intro u hu
        have hi0 := hu (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_three] at hi0
        have hi1 := hu (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_three] at hi1
        have hi2 := hu (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_three] at hi2
        simp only [S3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
          poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
          poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
          poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
          h01, h02] at hi0 hi1 hi2
        have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hi0 : c₀ * u 2 = 0)).resolve_left hc₀
        have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hi1 : c₀ * u 1 = 0)).resolve_left hc₀
        have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hi2 : c₀ * u 0 = 0)).resolve_left hc₀
        funext a; fin_cases a <;> assumption
      · intro hMf u hu S
        by_contra hne
        exact h2c ⟨hMf, ⟨u, hu⟩, ⟨S, hne⟩⟩
    obtain ⟨bad2, hbad2⟩ := hex2
    refine ⟨bad0 ∪ bad2, fun ζ hζ ↦ Or.inl ⟨v₂, hv₂, hgv₂, ?_⟩⟩
    have hαζ : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by
      rw [hx23]; exact (hgood0 ζ (fun h ↦ hζ (Finset.mem_union_left _ h))).2.2
    obtain ⟨η, hη⟩ := hbad2 ζ (fun h ↦ hζ (Finset.mem_union_right _ h))
    rw [← hx123]
    exact eval_pG2Poly_eq_zero_of_clearLag4_of_ex4 hMA x c ζ hαζ (by rw [hx23]; exact hc_const ζ)
      v₂ hv₂ 2 hG0 η (fun m hm ↦ (hη m hm).1) (fun m hm ↦ (hη m hm).2)


set_option maxHeartbeats 800000 in
/-- **Complete `|supp(a)| ≤ 1` pointwise kill:** at ANY generic pole point `(x₀, x₁, x₂, x₃)` with
`DA bot ≠ 0`, `g₂ ≠ 0`, non-degenerate `(x₁, x₂, x₃)`, `wronskian2 Q = 0`, and AT MOST ONE nonzero
weight-3 `∇A` derivative (`∃ r₀, ∀ r ≠ r₀, a r = 0`), `PointKill Q x₀ x₁ x₂ x₃` holds unconditionally! -/
theorem small_a_cofinite_kill [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r) (hW2 : wronskian2 Q = 0)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hg_ex : ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hgoodζ : ∃ ζ₀ : K, eval ![x₁, x₂, x₃, ζ₀] (allDegA Q) ≠ 0 ∧
      eval ![x₂, x₃, ζ₀] (allDegAlpha Q) ≠ 0)
    (hsmall : ∃ r₀ : Fin 4, ∀ r : Fin 4, r ≠ r₀ →
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 r) (pderiv top4V Q)) = 0) :
    PointKill Q x₀ x₁ x₂ x₃ := by
  classical
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃] with hxdef
  set DAb := layeredGradA Q x₀ x₁ x₂ x₃ bot4V with hDAb
  set DBb := layeredGradB Q x₀ x₁ x₂ x₃ bot4V with hDBb
  set f : K := -DBb / DAb with hfdef
  have halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0 := by
    rw [hxdef, eval_poleZ_layeredGradA]; exact hDA
  obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  have hA0 : eval (poleZ x) (pderiv top4V Q) = 0 := by rw [hxdef, eval_poleZ_pderiv_top hMA]; exact hA0'
  have hB0 : eval (poleZ x) (killVarBT top4V Q) = 0 := by rw [hxdef, eval_poleZ_killVar hMA]; exact hB0'
  have hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
    rw [hxdef, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (by decide),
      ← hDAb, ← hDBb, hfdef]; field_simp [hDA]
  have hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) :=
    fun r ↦ poleGradE_lagW3_eq_neg_f hMA hΔ hW0R hT hgen x₃ hDA r
  obtain ⟨ζ₀, hζ₀A, hζ₀α⟩ := hgoodζ
  set c : K := -eval ![x₂, x₃, ζ₀] (allDegBeta Q) / eval ![x₂, x₃, ζ₀] (allDegAlpha Q)
  have hc_const : ∀ ζ : K, eval ![x₂, x₃, ζ] (allDegBeta Q) + c * eval ![x₂, x₃, ζ] (allDegAlpha Q) = 0 :=
    beta_div_alpha_const_of_wronskian2 hW2 x₂ x₃ ζ₀ hζ₀α
  have hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0 := fun P h1 h2 ↦ by
    have hcx : c = -eval ![x 2, x 3, ζ₀] (allDegBeta Q) / eval ![x 2, x 3, ζ₀] (allDegAlpha Q) := rfl
    rw [hcx]
    exact topAt_eq_zero_of_topPropAt hMA hΔ (fun b ↦ hT b (x 2) (x 3)) hζ₀α P h1 h2
  let qA : Polynomial K := aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegA Q)
  let qα : Polynomial K := aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegAlpha Q)
  have hqA_eval : ∀ z : K, qA.eval z = eval ![x₁, x₂, x₃, z] (allDegA Q) := eval_aeval_4_pl (allDegA Q) x₁ x₂ x₃
  have hqα_eval : ∀ z : K, qα.eval z = eval ![x₂, x₃, z] (allDegAlpha Q) := eval_aeval_3_pl (allDegAlpha Q) x₂ x₃
  have hqA0 : qA ≠ 0 := fun h ↦ hζ₀A (by rw [← hqA_eval, h, Polynomial.eval_zero])
  have hqα0 : qα ≠ 0 := fun h ↦ hζ₀α (by rw [← hqα_eval, h, Polynomial.eval_zero])
  set bad0 : Finset K := insert f (qA.roots.toFinset ∪ qα.roots.toFinset)
  have hgood0 : ∀ ζ : K, ζ ∉ bad0 →
      ζ ≠ f ∧ eval ![x₁, x₂, x₃, ζ] (allDegA Q) ≠ 0 ∧ eval ![x₂, x₃, ζ] (allDegAlpha Q) ≠ 0 := by
    intro ζ hζ
    refine ⟨fun h ↦ hζ (by rw [h]; exact Finset.mem_insert_self _ _), fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · exact hζ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqA0).mpr (by change qA.eval ζ = 0; rw [hqA_eval]; exact h0)))))
    · exact hζ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqα0).mpr (by change qα.eval ζ = 0; rw [hqα_eval]; exact h0)))))
  have hx123 : ∀ ζ : K, ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := fun ζ ↦ by funext i; fin_cases i <;> rfl
  have hx23 : ∀ ζ : K, ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := fun ζ ↦ by funext i; fin_cases i <;> rfl
  have hG_rel : ∀ v : Vertex 4, v ≠ top4V →
      DAb * poleCoef Q x f v =
        DAb * layeredGradB Q x₀ x₁ x₂ x₃ v - DBb * layeredGradA Q x₀ x₁ x₂ x₃ v := by
    intro v hvt
    unfold poleCoef
    rw [hxdef, eval_poleZ_layeredGradB hMA _ _ _ _ _ hvt, eval_poleZ_layeredGradA, hfdef]
    field_simp [hDA]; ring
  have hg_of_G : ∀ v : Vertex 4, Cube.weight v = 2 → poleCoef Q x f v ≠ 0 →
      DAb * layeredGradB Q x₀ x₁ x₂ x₃ v - DBb * layeredGradA Q x₀ x₁ x₂ x₃ v ≠ 0 := by
    intro v hv hGv
    have hvt : v ≠ top4V := fun h ↦ by rw [h] at hv; exact absurd hv (by decide)
    rw [← hG_rel v hvt]; exact mul_ne_zero hDA hGv
  have hsumG : poleCoef Q x f (pairV 0 1) + poleCoef Q x f (pairV 0 2) + poleCoef Q x f (pairV 0 3) +
      poleCoef Q x f (pairV 1 2) + poleCoef Q x f (pairV 1 3) + poleCoef Q x f (pairV 2 3) = 0 := by
    have hs := sum_g2_eq_zero_of_genericPole hMA hΔ hW0R hgen x₃ hDA
    rw [filt_wt2_v4_pl, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hs
    have hmul : DAb * (poleCoef Q x f (pairV 0 1) + poleCoef Q x f (pairV 0 2) +
        poleCoef Q x f (pairV 0 3) + poleCoef Q x f (pairV 1 2) +
        poleCoef Q x f (pairV 1 3) + poleCoef Q x f (pairV 2 3)) = 0 := by
      rw [mul_add, mul_add, mul_add, mul_add, mul_add,
        hG_rel (pairV 0 1) (by decide), hG_rel (pairV 0 2) (by decide),
        hG_rel (pairV 0 3) (by decide), hG_rel (pairV 1 2) (by decide),
        hG_rel (pairV 1 3) (by decide), hG_rel (pairV 2 3) (by decide)]
      linear_combination hs
    exact (mul_eq_zero.mp hmul).resolve_left hDA
  obtain ⟨v₂0, hv₂0, hgv₂0⟩ := hg_ex
  have hG_ne0 : poleCoef Q x f (pairV 0 1) ≠ 0 ∨ poleCoef Q x f (pairV 0 2) ≠ 0 ∨
      poleCoef Q x f (pairV 0 3) ≠ 0 ∨ poleCoef Q x f (pairV 1 2) ≠ 0 ∨
      poleCoef Q x f (pairV 1 3) ≠ 0 ∨ poleCoef Q x f (pairV 2 3) ≠ 0 := by
    by_contra hall; push Not at hall
    have hG0 : poleCoef Q x f v₂0 = 0 := by
      rcases wt2_v4_cases_pl v₂0 hv₂0 with h | h | h | h | h | h
      · rw [h]; exact hall.1
      · rw [h]; exact hall.2.1
      · rw [h]; exact hall.2.2.1
      · rw [h]; exact hall.2.2.2.1
      · rw [h]; exact hall.2.2.2.2.1
      · rw [h]; exact hall.2.2.2.2.2
    have hvt : v₂0 ≠ top4V := fun h ↦ by rw [h] at hv₂0; exact absurd hv₂0 (by decide)
    apply hgv₂0; rw [← hG_rel v₂0 hvt, hG0, mul_zero]
  obtain ⟨r₀, ha0⟩ := hsmall
  have kill_from_ex4_pair : ∀ (v₂ : Vertex 4) (j l : Fin 5), Cube.weight v₂ = 2 →
      poleCoef Q x f v₂ ≠ 0 →
      (Fin.insertNth j true v₂ : Vertex 5) l = false →
      (∀ (m : Fin 5) (z : K), poleCoefV5 Q x z m (Fin.insertNth j true v₂) = 0) →
      (∃ badj : Finset K, ∀ ζ ∉ badj, ∃ η, ∀ m ≠ j, poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ) →
      (∃ badl : Finset K, ∀ ζ ∉ badl, ∃ η, ∀ m ≠ l, poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ) →
      PointKill Q x₀ x₁ x₂ x₃ := by
    intro v₂ j l hv₂ hGv hlS hcol0 ⟨badj, hexj⟩ ⟨badl, hexl⟩
    obtain ⟨ζ₁, hζ₁⟩ := Infinite.exists_notMem_finset (bad0 ∪ badl)
    have hAζ₁ : eval ![x 1, x 2, x 3, ζ₁] (allDegA Q) ≠ 0 := by
      rw [hx123]; exact (hgood0 ζ₁ (fun h ↦ hζ₁ (Finset.mem_union_left _ h))).2.1
    obtain ⟨ηl, hηl⟩ := hexl ζ₁ (fun h ↦ hζ₁ (Finset.mem_union_right _ h))
    have hSne : clearLag4 Q x l (pderiv top4V Q) ≠ 0 :=
      clearLag4_top_ne_zero_of_ex4 hMA x ζ₁ hAζ₁ l ηl (fun m hm ↦ (hηl m hm).1) (fun m hm ↦ (hηl m hm).2)
    have hG0 : clearLag4 Q x j (pderiv v₂ (topAt c Q)) = 0 :=
      (clearLag4_g_eq_zero_or_s_eq_zero hMA hcross x halp hA0 hB0 c hprof v₂ hv₂ j l hlS hcol0).resolve_right hSne
    refine ⟨bad0 ∪ badj, fun ζ hζ ↦ Or.inl ⟨v₂, hv₂, hg_of_G v₂ hv₂ hGv, ?_⟩⟩
    have hαζ : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by
      rw [hx23]; exact (hgood0 ζ (fun h ↦ hζ (Finset.mem_union_left _ h))).2.2
    obtain ⟨ηj, hηj⟩ := hexj ζ (fun h ↦ hζ (Finset.mem_union_right _ h))
    rw [← hx123]
    exact eval_pG2Poly_eq_zero_of_clearLag4_of_ex4 hMA x c ζ hαζ (by rw [hx23]; exact hc_const ζ)
      v₂ hv₂ j hG0 ηj (fun m hm ↦ (hηj m hm).1) (fun m hm ↦ (hηj m hm).2)
  by_cases hrank4 : ∃ j₀ : Fin 5, Indep4MG Q x f j₀
  · obtain ⟨j₀, hind₀⟩ := hrank4
    obtain ⟨v₂, j, l, hv₂, hGv, hindj, hindl, hlS, hcz⟩ :=
      exists_kill_of_exists_indep4_MG hsumG hG_ne0 hind₀ r₀
    exact kill_from_ex4_pair v₂ j l hv₂ hGv hlS
      (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl j v₂ hv₂) hcz)
      (ex4_of_indep4_MG x f halp hEb j hindj)
      (ex4_of_indep4_MG x f halp hEb l hindl)
  · push Not at hrank4
    have hfam := rank3_classification_MG hsumG hG_ne0 hrank4
    have col0_of_a_all0 : eval (poleZ x) (pderiv (lagW3 r₀) (pderiv top4V Q)) = 0 →
        ∀ (S₀ : Vertex 5), Cube.weight S₀ = 3 → ∀ m z, poleCoefV5 Q x z m S₀ = 0 := by
      intro har₀ S₀ hS₀ m z
      unfold poleCoefV5; split_ifs with h
      · obtain ⟨r, hr⟩ := wt3_eq_lagW3_pl _ (wt3_rem_pl m S₀ hS₀ h.1)
        rw [hr]; unfold poleCoef; rw [hE3 r]
        by_cases hrr : r = r₀
        · subst hrr; rw [har₀]; ring
        · rw [ha0 r hrr]; ring
      · rfl
    obtain ⟨c₀, hc₀, hcases⟩ := hfam
    rcases hcases with ⟨h01, h02, h03, h12, h13, h23⟩ | ⟨h01, h02, h03, h12, h13, h23⟩ |
      ⟨h01, h02, h03, h12, h13, h23⟩ | ⟨h01, h02, h03, h12, h13, h23⟩ |
      ⟨h01, h02, h03, h12, h13, h23⟩ | ⟨h01, h02, h03, h12, h13, h23⟩ |
      ⟨h01, h02, h03, h12, h13, h23⟩
    · -- FAMILY 1: `pair_01_02`
      have e1 := ex4_pair_01_02_j1 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have e2 := ex4_pair_01_02_j2 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have hG02 : poleCoef Q x f (pairV 0 2) ≠ 0 := by rw [h02]; exact neg_ne_zero.mpr hc₀
      rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 by fin_cases r₀ <;> simp) with rfl | rfl | rfl | rfl
      · exact kill_from_ex4_pair (pairV 0 2) 1 2 (by decide) hG02 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 1 _ (by decide)) (colZeroAt_of_bool rfl)) e1 e2
      · exact kill_from_ex4_pair (pairV 0 2) 1 2 (by decide) hG02 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 1 _ (by decide)) (colZeroAt_of_bool rfl)) e1 e2
      · exact kill_from_ex4_pair (pairV 0 2) 2 1 (by decide) hG02 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 2 _ (by decide)) (colZeroAt_of_bool rfl)) e2 e1
      · by_cases har : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) = 0
        · exact kill_from_ex4_pair (pairV 0 2) 1 2 (by decide) hG02 (by decide)
            (col0_of_a_all0 har _ (wt3_ins_pl 1 _ (by decide))) e1 e2
        · exact kill_from_ex4_pair (pairV 0 2) 4 3 (by decide) hG02 (by decide)
            (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 4 _ (by decide)) (colZeroAt_of_bool rfl))
            (ex4_pair_01_02_w3_j4 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
            (ex4_pair_01_02_w3_j3 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
    · -- FAMILY 2: `pair_02_03`
      have e3 := ex4_pair_02_03_j3 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have e4 := ex4_pair_02_03_j4 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have hG02 : poleCoef Q x f (pairV 0 2) ≠ 0 := by rw [h02]; exact hc₀
      rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 by fin_cases r₀ <;> simp) with rfl | rfl | rfl | rfl
      · exact kill_from_ex4_pair (pairV 0 2) 3 4 (by decide) hG02 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 3 _ (by decide)) (colZeroAt_of_bool rfl)) e3 e4
      · by_cases har : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) = 0
        · exact kill_from_ex4_pair (pairV 0 2) 3 4 (by decide) hG02 (by decide)
            (col0_of_a_all0 har _ (wt3_ins_pl 3 _ (by decide))) e3 e4
        · exact kill_from_ex4_pair (pairV 0 2) 1 2 (by decide) hG02 (by decide)
            (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 1 _ (by decide)) (colZeroAt_of_bool rfl))
            (ex4_pair_02_03_w3_j1 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
            (ex4_pair_02_03_w3_j2 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
      · exact kill_from_ex4_pair (pairV 0 2) 3 4 (by decide) hG02 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 3 _ (by decide)) (colZeroAt_of_bool rfl)) e3 e4
      · exact kill_from_ex4_pair (pairV 0 2) 4 3 (by decide) hG02 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 4 _ (by decide)) (colZeroAt_of_bool rfl)) e4 e3
    · -- FAMILY 3: `pair_02_12`
      have e1 := ex4_pair_02_12_j1 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have e2 := ex4_pair_02_12_j2 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have hG02 : poleCoef Q x f (pairV 0 2) ≠ 0 := by rw [h02]; exact hc₀
      rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 by fin_cases r₀ <;> simp) with rfl | rfl | rfl | rfl
      · exact kill_from_ex4_pair (pairV 0 2) 1 2 (by decide) hG02 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 1 _ (by decide)) (colZeroAt_of_bool rfl)) e1 e2
      · exact kill_from_ex4_pair (pairV 0 2) 1 2 (by decide) hG02 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 1 _ (by decide)) (colZeroAt_of_bool rfl)) e1 e2
      · exact kill_from_ex4_pair (pairV 0 2) 2 1 (by decide) hG02 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 2 _ (by decide)) (colZeroAt_of_bool rfl)) e2 e1
      · by_cases har : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) = 0
        · exact kill_from_ex4_pair (pairV 0 2) 1 2 (by decide) hG02 (by decide)
            (col0_of_a_all0 har _ (wt3_ins_pl 1 _ (by decide))) e1 e2
        · exact kill_from_ex4_pair (pairV 0 2) 4 3 (by decide) hG02 (by decide)
            (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 4 _ (by decide)) (colZeroAt_of_bool rfl))
            (ex4_pair_02_12_w3_j4 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
            (ex4_pair_02_12_w3_j3 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
    · -- FAMILY 4: `pair_03_13`
      have e0 := ex4_pair_03_13_j0 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have e1 := ex4_pair_03_13_j1 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have hG13 : poleCoef Q x f (pairV 1 3) ≠ 0 := by rw [h13]; exact neg_ne_zero.mpr hc₀
      have hG03 : poleCoef Q x f (pairV 0 3) ≠ 0 := by rw [h03]; exact hc₀
      rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 by fin_cases r₀ <;> simp) with rfl | rfl | rfl | rfl
      · exact kill_from_ex4_pair (pairV 1 3) 0 1 (by decide) hG13 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 0 _ (by decide)) (colZeroAt_of_bool rfl)) e0 e1
      · exact kill_from_ex4_pair (pairV 1 3) 1 0 (by decide) hG13 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 1 _ (by decide)) (colZeroAt_of_bool rfl)) e1 e0
      · by_cases har : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) = 0
        · exact kill_from_ex4_pair (pairV 1 3) 0 1 (by decide) hG13 (by decide)
            (col0_of_a_all0 har _ (wt3_ins_pl 0 _ (by decide))) e0 e1
        · exact kill_from_ex4_pair (pairV 0 3) 3 2 (by decide) hG03 (by decide)
            (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 3 _ (by decide)) (colZeroAt_of_bool rfl))
            (ex4_pair_03_13_w3_j3 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
            (ex4_pair_03_13_w3_j2 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
      · exact kill_from_ex4_pair (pairV 1 3) 0 1 (by decide) hG13 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 0 _ (by decide)) (colZeroAt_of_bool rfl)) e0 e1
    · -- FAMILY 5: `pair_12_13`
      have e2 := ex4_pair_12_13_j2 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have e3 := ex4_pair_12_13_j3 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have e4 := ex4_pair_12_13_j4 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have hG12 : poleCoef Q x f (pairV 1 2) ≠ 0 := by rw [h12]; exact hc₀
      rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 by fin_cases r₀ <;> simp) with rfl | rfl | rfl | rfl
      · by_cases har : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) = 0
        · exact kill_from_ex4_pair (pairV 1 2) 2 4 (by decide) hG12 (by decide)
            (col0_of_a_all0 har _ (wt3_ins_pl 2 _ (by decide))) e2 e4
        · exact kill_from_ex4_pair (pairV 1 2) 0 1 (by decide) hG12 (by decide)
            (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 0 _ (by decide)) (colZeroAt_of_bool rfl))
            (ex4_pair_12_13_w3_j0 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
            (ex4_pair_12_13_w3_j1 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
      · exact kill_from_ex4_pair (pairV 1 2) 2 4 (by decide) hG12 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 2 _ (by decide)) (colZeroAt_of_bool rfl)) e2 e4
      · exact kill_from_ex4_pair (pairV 1 2) 2 4 (by decide) hG12 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 2 _ (by decide)) (colZeroAt_of_bool rfl)) e2 e4
      · exact kill_from_ex4_pair (pairV 1 2) 4 3 (by decide) hG12 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 4 _ (by decide)) (colZeroAt_of_bool rfl)) e4 e3
    · -- FAMILY 6: `pair_13_23`
      have e2 := ex4_pair_13_23_j2 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have e3 := ex4_pair_13_23_j3 x f halp hEb hc₀ h01 h02 h03 h12 h13 h23
      have hG13 : poleCoef Q x f (pairV 1 3) ≠ 0 := by rw [h13]; exact hc₀
      rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 by fin_cases r₀ <;> simp) with rfl | rfl | rfl | rfl
      · by_cases har : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) = 0
        · exact kill_from_ex4_pair (pairV 1 3) 2 3 (by decide) hG13 (by decide)
            (col0_of_a_all0 har _ (wt3_ins_pl 2 _ (by decide))) e2 e3
        · exact kill_from_ex4_pair (pairV 1 3) 0 1 (by decide) hG13 (by decide)
            (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 0 _ (by decide)) (colZeroAt_of_bool rfl))
            (ex4_pair_13_23_w3_j0 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
            (ex4_pair_13_23_w3_j1 x f halp hEb hE3 ha0 har hc₀ h01 h02 h03 h12 h13 h23)
      · exact kill_from_ex4_pair (pairV 1 3) 2 3 (by decide) hG13 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 2 _ (by decide)) (colZeroAt_of_bool rfl)) e2 e3
      · exact kill_from_ex4_pair (pairV 1 3) 3 2 (by decide) hG13 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 3 _ (by decide)) (colZeroAt_of_bool rfl)) e3 e2
      · exact kill_from_ex4_pair (pairV 1 3) 2 3 (by decide) hG13 (by decide)
          (colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 2 _ (by decide)) (colZeroAt_of_bool rfl)) e2 e3
    · -- FAMILY 7: `f8` (`[0, c₀, -c₀, -c₀, c₀, 0]`)
      have hA_ex : ∃ ζ' : K, eval ![x 1, x 2, x 3, ζ'] (allDegA Q) ≠ 0 :=
        ⟨ζ₀, by rw [hx123]; exact hζ₀A⟩
      have hf8 : poleCoef Q x f (pairV 0 1) = 0 ∧ poleCoef Q x f (pairV 0 2) = c₀ ∧
          poleCoef Q x f (pairV 0 3) = -c₀ ∧ poleCoef Q x f (pairV 1 2) = -c₀ ∧
          poleCoef Q x f (pairV 1 3) = c₀ ∧ poleCoef Q x f (pairV 2 3) = 0 :=
        ⟨h01, h02, h03, h12, h13, h23⟩
      have kill_f8_triple : ∀ (v₂ : Vertex 4) (l₁ l₂ : Fin 5), Cube.weight v₂ = 2 →
          poleCoef Q x f v₂ ≠ 0 → (l₁ = 0 ∨ l₁ = 1) → (l₂ = 3 ∨ l₂ = 4) →
          (Fin.insertNth 2 true v₂ : Vertex 5) l₁ = false →
          (Fin.insertNth 2 true v₂ : Vertex 5) l₂ = false →
          ColZeroAt (Fin.insertNth 2 true v₂) r₀ →
          PointKill Q x₀ x₁ x₂ x₃ := by
        intro v₂ l₁ l₂ hv₂ hGv hl₁ hl₂ hfl₁ hfl₂ hcz
        have hcol0 := colZeroAt_imp_poleCoefV5_eq_zero hE3 ha0 (wt3_ins_pl 2 v₂ hv₂) hcz
        have hG0 : clearLag4 Q x 2 (pderiv v₂ (topAt c Q)) = 0 := by
          rcases clearLag4_top_ne_zero_or_of_f8 hMA x f halp hEb hA_ex hc₀ hf8 hl₁ hl₂ with h1 | h2
          · exact (clearLag4_g_eq_zero_or_s_eq_zero hMA hcross x halp hA0 hB0 c hprof v₂ hv₂ 2 l₁ hfl₁ hcol0).resolve_right h1
          · exact (clearLag4_g_eq_zero_or_s_eq_zero hMA hcross x halp hA0 hB0 c hprof v₂ hv₂ 2 l₂ hfl₂ hcol0).resolve_right h2
        exact kill_f8_of_clearLag4_g hMA x hxdef f c halp hEb hc_const bad0 hgood0
          hc₀ h01 h02 h03 h12 h13 h23 v₂ hv₂ (hg_of_G v₂ hv₂ hGv) hG0
      rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 by fin_cases r₀ <;> simp) with rfl | rfl | rfl | rfl
      · exact kill_f8_triple (pairV 0 3) 1 3 (by decide) (by rw [h03]; exact neg_ne_zero.mpr hc₀)
          (Or.inr rfl) (Or.inl rfl) (by decide) (by decide) (colZeroAt_of_bool rfl)
      · exact kill_f8_triple (pairV 1 3) 0 3 (by decide) (by rw [h13]; exact hc₀)
          (Or.inl rfl) (Or.inl rfl) (by decide) (by decide) (colZeroAt_of_bool rfl)
      · exact kill_f8_triple (pairV 0 2) 1 4 (by decide) (by rw [h02]; exact hc₀)
          (Or.inr rfl) (Or.inr rfl) (by decide) (by decide) (colZeroAt_of_bool rfl)
      · exact kill_f8_triple (pairV 0 3) 1 3 (by decide) (by rw [h03]; exact neg_ne_zero.mpr hc₀)
          (Or.inr rfl) (Or.inl rfl) (by decide) (by decide) (colZeroAt_of_bool rfl)

/-! ### 5. Final closure of `HypWorldIIS2FifthTopPoleLine` and `HypWorldIIS2FifthTop` -/

/-- **Unconditional closure of `HypWorldIIS2FifthTopPoleLine K`** over any `[Field K] [IsAlgClosed K] [CharZero K]`:
combines `two_nz_a_cofinite_kill` (`|supp(a)| ≥ 2`) and `small_a_cofinite_kill` (`|supp(a)| ≤ 1`)
into `false_of_cofinite_pointwise_kill`. Note that `hSingLine` is not even needed! -/
theorem hypWorldIIS2FifthTopPoleLine_close [IsAlgClosed K] [CharZero K] :
    HypWorldIIS2FifthTopPoleLine K := by
  intro Q hQ hα hΔ hW0 hW0R _hα1 _hA1 _hB1 hT hW2 hNonSing _hSingLine
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 :=
    fun i j ↦ crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i j
  refine false_of_cofinite_pointwise_kill hMA hα hΔ hW0R hNonSing fun x₀ x₁ x₂ x₃ hgen hDA hg_ex hgoodζ ↦ ?_
  by_cases htwo : ∃ r₁ r₂ : Fin 4, r₁ ≠ r₂ ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 r₁) (pderiv top4V Q)) ≠ 0 ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 r₂) (pderiv top4V Q)) ≠ 0
  · exact two_nz_a_cofinite_kill hMA hcross hΔ hW0 hW0R hT hC hgen hDA hg_ex hgoodζ htwo
  · have hsmall : ∃ r₀ : Fin 4, ∀ r : Fin 4, r ≠ r₀ →
        eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 r) (pderiv top4V Q)) = 0 := by
      by_cases hex1 : ∃ r₀ : Fin 4, eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 r₀) (pderiv top4V Q)) ≠ 0
      · obtain ⟨r₀, hr₀⟩ := hex1
        refine ⟨r₀, fun r hne ↦ ?_⟩
        by_contra hne0
        exact htwo ⟨r₀, r, hne.symm, hr₀, hne0⟩
      · push Not at hex1
        exact ⟨0, fun r _ ↦ hex1 r⟩
    exact small_a_cofinite_kill hMA hcross hΔ hW0R hT hW2 hgen hDA hg_ex hgoodζ hsmall

/-- **Direct reduction `HypWorldIIS2FifthSing K → HypWorldIIS2FifthTop K`:**
immediately discharges `HypWorldIIS2FifthTopPoleLine K` via `hypWorldIIS2FifthTopPoleLine_close`. -/
theorem hypWorldIIS2FifthTop_of_sing_direct [IsAlgClosed K] [CharZero K]
    (hSing : HypWorldIIS2FifthSing K) :
    HypWorldIIS2FifthTop K :=
  hypWorldIIS2FifthTop_of_sing_of_poleLine hSing hypWorldIIS2FifthTopPoleLine_close

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
