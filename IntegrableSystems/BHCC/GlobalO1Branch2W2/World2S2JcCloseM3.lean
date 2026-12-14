module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcOrderKill
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcBridge

/-!
# World II, Subcase S2, `G ≡ 0`: Unconditional Closure of `M₃ = Fin 4` (`w3Deg(B) ≥ 2 ∧ topB ≠ 0`) (`World2S2JcCloseM3`)

Unconditionally eliminates the entire `M₃ = Fin 4` (`w3Deg(B) ≥ 2`) stratum with `topB Q ≠ 0`
inside normalized World II Subcase S2 + `G ≡ 0` (`φ ≡ 0`, `allDegBeta Q = 0`,
`clearedAlpha1 Q = clearedA1 Q = 0`, `B` vanishing to order `≥ 2` on `W_low`) over any field `K`
of characteristic `0` (`[Field K] [CharZero K]`):

1. **Universal 2D `topB` Form (`topB_eq_topBForm_of_B_vanish_Wlow`):**
   Diagonal order `≥ 2` vanishing of `B = killVarBT top4V Q` on `W_low` forces `topB Q x₀ x₁ x₂`
   into the exact 2D quadratic Klein-4 form
   `topBForm c₁ c₂ y := c₁ (y 0 y 1 + y 2 y 3) + c₂ (y 0 y 2 + y 1 y 3) - (c₁ + c₂) (y 0 y 3 + y 1 y 2)`
   with polynomial coefficients `c₁ = topBC1Poly Q (x₀, x₁, x₂)`, `c₂ = topBC2Poly Q (x₀, x₁, x₂)`.
2. **Weighted `(w2 + 2 w3)` Power-Series Extraction (`coeff_eval₂_wPart`):**
   Along any pure weight-3 perturbation `layB x₀ x₁ x₂ u + ε η`, every lower face satisfies
   `offQB Q b η m = C (topBForm c₁ c₂ (η_L m)) * X²` identically, so `z_m(ε) = ε² ζ_m + O(ε³)`
   with `ζ_m = -topBForm c₁ c₂ (η_L m) / s`. Under `restrictW23` and `wPart k` (`w2Deg + 2 * w3Deg = k`),
   whenever `∀ r < k, wPart r P₀ = 0`, all higher-order `[z_m]_{≥3}` terms cancel automatically and
   `coeff k (eval₂ C (f_i) F) = eval (upVec23 η ζ i) (wPart k P₀)`!
3. **Center-Face `i = 2` Decoupled 4-Star Parametrization (`wPart_step_zero_or_prop`):**
   Splitting the 10 weight-3 5-cube vertices into the 6 non-star vertices (`2 ∈ S`, the exact
   weight-2 inputs of `U_2`) and the 4 star vertices (`2 ∉ S`, decoupled 1-per-face in `L_0, L_1, L_3, L_4`),
   all four slots `(a, b, b, b)` (and permutations) plus a 2D null vector on `U_2` kill `w3Deg ∈ {0, 1, 3, 4}`
   and force `w3Deg = 2` to be `L(e) * topBForm c'₁ c'₂ y` for EVERY `(c₁, c₂) ≠ 0` and `(c'₁, c'₂) ≠ 0`!
   For `k ≠ 4`, comparing `U_2` with `U_j` (`j ∈ {0, 1, 3, 4}`) forces `L = 0`, hence `wPart k = 0`!
4. **Main Closure Theorem (`false_of_w3Deg_ge2_topB_ne_zero`):**
   Steps `k = 0..4` on `A` give a scalar `c₀ : K` with `wPart 4 P_A = C c₀ * wPart 4 P_B`.
   Setting `R := A - C c₀ * B` kills `wPart k P_R` for ALL `k : ℕ`, hence `restrictW23 (shiftPolyBT U R) = 0`,
   hence `x₁ α(x₂, u, x₃) + γ(x₂, u, x₃) = 0` on a nonempty Zariski-open locus, contradicting `allDegAlpha Q ≠ 0`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep hiding lagW3Idx
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

/-! ### 0. Computable 4-Cube & 5-Cube Vertex Indexing (for `decide`) -/

/-- The weight-3 5-cube vertex missing coordinates `a` and `b` (`a ≠ b`). -/
def miss2Vert (a b : Fin 5) : Vertex 5 := fun j ↦ decide (j ≠ a ∧ j ≠ b)

/-- The 6 non-star weight-3 vertices (`2 ∈ S`), matching the 6 weight-2 vertices of `U_2`. -/
def nsVert : Fin 6 → Vertex 5
  | 0 => miss2Vert 3 4
  | 1 => miss2Vert 1 4
  | 2 => miss2Vert 1 3
  | 3 => miss2Vert 0 4
  | 4 => miss2Vert 0 3
  | 5 => miss2Vert 0 1

/-- The 4 star weight-3 vertices (`2 ∉ S`), indexed by `q : Fin 4` (`2.succAbove q ∈ {0, 1, 3, 4}`). -/
def stVert (q : Fin 4) : Vertex 5 := miss2Vert 2 (Fin.succAbove 2 q)

/-- The 6 weight-2 vertices of `Vertex 4` in lexicographic order matching `nsVert 0..5` on `U_2`. -/
def w2Vert4 : Fin 6 → Vertex 4
  | 0 => pairV 0 1
  | 1 => pairV 0 2
  | 2 => pairV 0 3
  | 3 => pairV 1 2
  | 4 => pairV 1 3
  | 5 => pairV 2 3

/-- Index in `Fin 6` of a weight-2 vertex of `Vertex 4`. -/
def w2Idx4 (v : Vertex 4) : Fin 6 :=
  if v = w2Vert4 0 then 0
  else if v = w2Vert4 1 then 1
  else if v = w2Vert4 2 then 2
  else if v = w2Vert4 3 then 3
  else if v = w2Vert4 4 then 4
  else 5

private theorem wt_top4V_m3 : Cube.weight (top4V : Vertex 4) = 4 := by decide

private theorem eq_top4V_of_wt4_m3 (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem lagW3_lagW3Idx_m3 (v : Vertex 4) (h : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by revert v h; decide

private theorem lagW3Idx_lagW3_m3 (q : Fin 4) : lagW3Idx (lagW3 q) = q := by revert q; decide

private theorem wt_lagW3_m3 (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by revert q; decide

private theorem lagW3_ne_top4V_m3 (q : Fin 4) : lagW3 q ≠ top4V := by revert q; decide

private theorem wt_ins_false_m3 (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by revert m v; decide

private theorem wt_ins_true_m3 (i : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by revert i v; decide

private theorem missCoord_ins_true_wt3_m3 (i : Fin 5) (v : Vertex 4) (h : Cube.weight v = 3) :
    missCoord (Fin.insertNth i true v : Vertex 5) = i.succAbove (lagW3Idx v) := by
  revert i v h; decide

private theorem wt_miss2Vert_m3 {a b : Fin 5} (hab : a ≠ b) :
    Cube.weight (miss2Vert a b) = 3 := by revert a b hab; decide

private theorem ins_false_lagW3_eq_miss2Vert (m : Fin 5) (q : Fin 4) :
    (Fin.insertNth m false (lagW3 q) : Vertex 5) = miss2Vert m (m.succAbove q) := by
  revert m q; decide

private theorem miss2Vert_comm (a b : Fin 5) : miss2Vert a b = miss2Vert b a := by
  funext j; simp [miss2Vert, and_comm]

private theorem wt_nsVert_m3 (i : Fin 6) : Cube.weight (nsVert i) = 3 := by revert i; decide

private theorem wt_stVert_m3 (q : Fin 4) : Cube.weight (stVert q) = 3 := by revert q; decide

private theorem nsVert_inj_m3 (i j : Fin 6) : nsVert i = nsVert j ↔ i = j := by revert i j; decide

private theorem stVert_inj_m3 (i j : Fin 4) : stVert i = stVert j ↔ i = j := by revert i j; decide

private theorem stVert_ne_nsVert_m3 (q : Fin 4) (i : Fin 6) : stVert q ≠ nsVert i := by
  revert q i; decide

private theorem w2Vert4_w2Idx4 (v : Vertex 4) (hv : Cube.weight v = 2) :
    w2Vert4 (w2Idx4 v) = v := by revert v hv; decide

private theorem w2Idx4_w2Vert4 (r : Fin 6) : w2Idx4 (w2Vert4 r) = r := by revert r; decide

private theorem wt_w2Vert4 (r : Fin 6) : Cube.weight (w2Vert4 r) = 2 := by revert r; decide

private theorem ins_true_2_w2Vert4 (r : Fin 6) :
    (Fin.insertNth 2 true (w2Vert4 r) : Vertex 5) = nsVert r := by revert r; decide

/-- Every non-star vertex `nsVert r` is missed by some face `j ∈ {0, 1, 3, 4}` (i.e. `j ≠ 2`),
so changing `e r` leaves `faceW2 (starEta e 0) j` completely unchanged! -/
private theorem exists_face_missing_nsVert (r : Fin 6) :
    ∃ j : Fin 5, j ≠ 2 ∧ ∀ r' : Fin 6, (Fin.insertNth j true (w2Vert4 r') : Vertex 5) ≠ nsVert r := by
  revert r; decide

noncomputable section

section CloseM3

variable {K : Type*} [Field K]

/-! ### 1. Basic Combinatorics & Universal 2D `topBForm` -/

private def poleLowerSer (A B : PowerSeries K) : PowerSeries K := -B * A⁻¹

private theorem poleLowerSer_mul_eq (A B : PowerSeries K) (hA : PowerSeries.constantCoeff A ≠ 0) :
    A * poleLowerSer A B = -B := by
  unfold poleLowerSer
  linear_combination -B * PowerSeries.mul_inv_cancel A hA

private theorem degreeOf_shiftPolyBT_le_m3 (U : Vertex 4 → K) (v : Vertex 4)
    (P : MvPolynomial (Vertex 4) K) :
    (shiftPolyBT U P).degreeOf v ≤ P.degreeOf v := by
  unfold shiftPolyBT
  conv_lhs => rw [P.as_sum, eval₂_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [eval₂_monomial, Finsupp.prod]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le v _ _).trans ?_
  have hterm : ∀ u ∈ d.support, ((X u + C (U u) : MvPolynomial (Vertex 4) K) ^ d u).degreeOf v ≤
      if u = v then d v else 0 := fun u _ ↦ by
    refine (degreeOf_pow_le v _ _).trans ?_
    refine (Nat.mul_le_mul_left _ (degreeOf_add_le v _ _)).trans ?_
    by_cases huv : u = v
    · subst huv; simp [degreeOf_X, degreeOf_C]
    · simp [degreeOf_X, degreeOf_C, huv, Ne.symm huv]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact monomial_le_degreeOf v hd
  · exact Nat.zero_le _

private theorem lower4_top_m3 (σ : InitialData 4 K) (j : Fin 5) : lower4 σ j top4V = 0 := by
  have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide
  simp [lower4, ext0, hw4]

private theorem layB_lower4_m3 (x₀ x₁ x₂ x₃ : K) (l : Fin 5) :
    lower4 (layB x₀ x₁ x₂ x₃) l = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv; rw [lower4_top_m3, topProfile_top4V]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ l hv]; simp

private theorem layB_upLimB_zero_m3 (x₀ x₁ x₂ x₃ : K) (i : Fin 5) :
    upLimB (layB x₀ x₁ x₂ x₃) (fun _ ↦ 0) i = topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0 := by
  funext v
  unfold upLimB layB w3PerturbInit topProfile
  have hweq := wt_ins_true_m3 i v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h]
  · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]

private theorem poleUpSer_layB_le2_m3 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K)
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η) (offQA Q (layB x₀ x₁ x₂ x₃) η)
        (offQB Q (layB x₀ x₁ x₂ x₃) η) i v =
      PowerSeries.C (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0 v) +
        PowerSeries.C (upVel η i v) * PowerSeries.X := by
  have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
    rw [wt_ins_true_m3]; omega
  unfold poleUpSer offPath upVel
  rw [dite_eq_left hlt, ite_eq_left hlt]
  congr 2
  have hlim := congrFun (layB_upLimB_zero_m3 x₀ x₁ x₂ x₃ i) v
  unfold upLimB at hlim
  rw [dite_eq_left hlt] at hlim
  exact hlim

private theorem poleUpSer_w3_m3 (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
    poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i v =
      poleLowerSer (offQA Q b η (i.succAbove (lagW3Idx v)))
        (offQB Q b η (i.succAbove (lagW3Idx v))) := by
  have h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by rw [wt_ins_true_m3, hv]
  unfold poleUpSer poleLowerSer
  rw [dite_eq_right (by omega), ite_eq_left h4, missCoord_ins_true_wt3_m3 i v hv]

private theorem poleUpSer_top4V_m3 (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) :
    poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i top4V = 0 := by
  have h5 : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
    rw [wt_ins_true_m3, wt_top4V_m3]
  unfold poleUpSer
  rw [dite_eq_right (by omega), ite_eq_right (by omega)]

/-- The canonical 2D Klein-4 quadratic form in 4 variables:
`c₁ (y 0 y 1 + y 2 y 3) + c₂ (y 0 y 2 + y 1 y 3) - (c₁ + c₂) (y 0 y 3 + y 1 y 2)`. -/
def topBForm (c₁ c₂ : K) (y : Fin 4 → K) : K :=
  c₁ * (y 0 * y 1 + y 2 * y 3) + c₂ * (y 0 * y 2 + y 1 * y 3) +
    (-(c₁ + c₂)) * (y 0 * y 3 + y 1 * y 2)

theorem topBForm_translate (c₁ c₂ u : K) (y : Fin 4 → K) :
    topBForm c₁ c₂ (fun q ↦ u + y q) = topBForm c₁ c₂ y := by
  unfold topBForm; ring

theorem topBForm_smul (c₁ c₂ t : K) (y : Fin 4 → K) :
    topBForm c₁ c₂ (fun q ↦ t * y q) = t ^ 2 * topBForm c₁ c₂ y := by
  unfold topBForm; ring

theorem topBForm_three_eq (c₁ c₂ a b : K) (slot : Fin 4) :
    topBForm c₁ c₂ (update (fun _ : Fin 4 ↦ b) slot a) = 0 := by
  fin_cases slot <;> simp [topBForm, update] <;> ring

/-- Polynomial in `(x₀, x₁, x₂)` giving the `c₁` coefficient of `topB Q x₀ x₁ x₂`. -/
def topBC1Poly (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  eval₂ C (fun v : Vertex 4 ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then
      if lagW3Idx v = 0 ∨ lagW3Idx v = 1 then 1 else 0
    else 0) (killVarBT top4V Q)

/-- Polynomial in `(x₀, x₁, x₂)` giving the `c₂` coefficient of `topB Q x₀ x₁ x₂`. -/
def topBC2Poly (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  eval₂ C (fun v : Vertex 4 ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then
      if lagW3Idx v = 0 ∨ lagW3Idx v = 2 then 1 else 0
    else 0) (killVarBT top4V Q)

theorem eval_topBC1Poly (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) :
    eval ![x₀, x₁, x₂] (topBC1Poly Q) =
      eval (topProfile x₀ x₁ x₂ ![1, 1, 0, 0] 0) (killVarBT top4V Q) := by
  unfold topBC1Poly
  induction (killVarBT top4V Q) using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, ih, eval_X]
    congr 1; unfold topProfile
    have hle := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp only [h, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega,
        show ¬ (3 = 2) by omega, ↓reduceIte]
      generalize lagW3Idx v = q
      fin_cases q <;> simp
    · simp [h]

theorem eval_topBC2Poly (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) :
    eval ![x₀, x₁, x₂] (topBC2Poly Q) =
      eval (topProfile x₀ x₁ x₂ ![1, 0, 1, 0] 0) (killVarBT top4V Q) := by
  unfold topBC2Poly
  induction (killVarBT top4V Q) using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, ih, eval_X]
    congr 1; unfold topProfile
    have hle := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp only [h, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega,
        show ¬ (3 = 2) by omega, ↓reduceIte]
      generalize lagW3Idx v = q
      fin_cases q <;> simp
    · simp [h]

private theorem multiaffine4_as_sum (f : MvPolynomial (Fin 4) K)
    (hf : ∀ i : Fin 4, f.degreeOf i ≤ 1) :
    ∃ (c : Bool → Bool → Bool → Bool → K), ∀ y : Fin 4 → K,
      eval y f =
        c false false false false +
        c true false false false * y 0 + c false true false false * y 1 +
        c false false true false * y 2 + c false false false true * y 3 +
        c true true false false * (y 0 * y 1) + c true false true false * (y 0 * y 2) +
        c true false false true * (y 0 * y 3) + c false true true false * (y 1 * y 2) +
        c false true false true * (y 1 * y 3) + c false false true true * (y 2 * y 3) +
        c true true true false * (y 0 * y 1 * y 2) + c true true false true * (y 0 * y 1 * y 3) +
        c true false true true * (y 0 * y 2 * y 3) + c false true true true * (y 1 * y 2 * y 3) +
        c true true true true * (y 0 * y 1 * y 2 * y 3) := by
  classical
  let mon (m : Fin 4 → Bool) : Fin 4 →₀ ℕ :=
    ∑ i : Fin 4, if m i then Finsupp.single i 1 else 0
  have hmon_apply (m : Fin 4 → Bool) (i : Fin 4) : mon m i = if m i then 1 else 0 := by
    dsimp only [mon]; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · split_ifs <;> simp
    · intro j _ hji; split_ifs <;> simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsupp_in (s : Fin 4 →₀ ℕ) (hs : s ∈ f.support) : s = mon (fun i ↦ decide (s i = 1)) := by
    ext i; rw [hmon_apply]
    have hle : s i ≤ 1 := (monomial_le_degreeOf i hs).trans (hf i)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨fun b0 b1 b2 b3 ↦ f.coeff (mon ![b0, b1, b2, b3]), fun y ↦ ?_⟩
  have h1 : f = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
      monomial (mon ![b0, b1, b2, b3]) (f.coeff (mon ![b0, b1, b2, b3])) := by
    ext s
    rw [coeff_sum]; simp_rw [coeff_sum, coeff_monomial]
    by_cases hs : s ∈ f.support
    · have heq := hsupp_in s hs
      obtain ⟨a0, ha0⟩ : ∃ b, b = decide (s 0 = 1) := ⟨_, rfl⟩
      obtain ⟨a1, ha1⟩ : ∃ b, b = decide (s 1 = 1) := ⟨_, rfl⟩
      obtain ⟨a2, ha2⟩ : ∃ b, b = decide (s 2 = 1) := ⟨_, rfl⟩
      obtain ⟨a3, ha3⟩ : ∃ b, b = decide (s 3 = 1) := ⟨_, rfl⟩
      have hm : mon ![a0, a1, a2, a3] = s := by
        rw [heq]; congr 1; funext i; fin_cases i <;> simp [ha0, ha1, ha2, ha3]
      have huniq (b0 b1 b2 b3 : Bool) :
          mon ![b0, b1, b2, b3] = s ↔ b0 = a0 ∧ b1 = a1 ∧ b2 = a2 ∧ b3 = a3 := by
        rw [← hm]; constructor
        · intro h
          have hi (i : Fin 4) := congrArg (fun g : Fin 4 →₀ ℕ ↦ g i) h
          simp only [hmon_apply] at hi
          refine ⟨?_, ?_, ?_, ?_⟩
          · have h0 := hi 0; cases b0 <;> cases a0 <;> simp at h0 ⊢
          · have h1 := hi 1; cases b1 <;> cases a1 <;> simp at h1 ⊢
          · have h2 := hi 2; cases b2 <;> cases a2 <;> simp at h2 ⊢
          · have h3 := hi 3; cases b3 <;> cases a3 <;> simp at h3 ⊢
        · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
      simp only [huniq, Fintype.sum_bool]
      cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> simp [hm]
    · have hcz : f.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hcz]; symm
      refine Finset.sum_eq_zero fun b0 _ ↦ Finset.sum_eq_zero fun b1 _ ↦
        Finset.sum_eq_zero fun b2 _ ↦ Finset.sum_eq_zero fun b3 _ ↦ ?_
      split_ifs with h
      · rw [← h] at hcz; exact hcz
      · rfl
  conv_lhs => rw [h1]
  simp only [Fintype.sum_bool, map_add, eval_monomial]
  have hprod_eval (b0 b1 b2 b3 : Bool) :
      (mon ![b0, b1, b2, b3]).prod (fun i e ↦ y i ^ e) =
        (if b0 then y 0 else 1) * (if b1 then y 1 else 1) *
        (if b2 then y 2 else 1) * (if b3 then y 3 else 1) := by
    rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)]
    · rw [Fin.prod_univ_four]; simp only [hmon_apply]
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp
    · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
  simp only [hprod_eval, Bool.false_eq_true, ↓reduceIte]; ring

private theorem poly4_eq_zero_of_eval_zero [CharZero K] {a0 a1 a2 a3 a4 : K}
    (h : ∀ t : K, a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := by
  have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3; have e4 := h 4
  have ha0 : a0 = 0 := by linear_combination e0
  subst ha0
  have ha4 : (24 : K) * a4 = 0 := by linear_combination e4 - 4 * e3 + 6 * e2 - 4 * e1
  have ha4' : a4 = 0 := (mul_eq_zero.mp ha4).resolve_left (by norm_num)
  subst ha4'
  have ha3 : (6 : K) * a3 = 0 := by linear_combination e3 - 3 * e2 + 3 * e1
  have ha3' : a3 = 0 := (mul_eq_zero.mp ha3).resolve_left (by norm_num)
  subst ha3'
  have ha2 : (2 : K) * a2 = 0 := by linear_combination e2 - 2 * e1
  have ha2' : a2 = 0 := (mul_eq_zero.mp ha2).resolve_left (by norm_num)
  subst ha2'
  exact ⟨rfl, by linear_combination e1, rfl, rfl, rfl⟩

/-- Any multiaffine polynomial `f ∈ K[y₀, y₁, y₂, y₃]` that vanishes on all four lines
`update (fun _ ↦ b) slot a` (`slot : Fin 4`) MUST equal `topBForm c₁ c₂`! -/
theorem multiaffine4_eq_topBForm_of_three_eq [CharZero K] {f : MvPolynomial (Fin 4) K}
    (hf : ∀ i : Fin 4, f.degreeOf i ≤ 1)
    (h3 : ∀ (slot : Fin 4) (a b : K), eval (update (fun _ : Fin 4 ↦ b) slot a) f = 0) :
    ∃ c₁ c₂ : K, ∀ y : Fin 4 → K, eval y f = topBForm c₁ c₂ y := by
  obtain ⟨c, hf_sum⟩ := multiaffine4_as_sum f hf
  have hdiag0 (t : K) : eval (fun _ : Fin 4 ↦ t) f = 0 := by
    have h := h3 0 t t
    have heq : update (fun _ : Fin 4 ↦ t) 0 t = fun _ ↦ t := by funext i; fin_cases i <;> rfl
    rwa [heq] at h
  have hpd_ev (i : Fin 4) (y : Fin 4 → K) :
      eval y (pderiv i f) = eval (update y i 1) f - eval (update y i 0) f := by
    have h1 := eval_update_of_degreeOf_le_one (hf i) y 1
    linear_combination -h1
  have hdiag1 (t : K) (i : Fin 4) : eval (fun _ : Fin 4 ↦ t) (pderiv i f) = 0 := by
    rw [hpd_ev, h3 i 1 t, h3 i 0 t, sub_zero]
  have hd0 := poly4_eq_zero_of_eval_zero (a0 := c false false false false)
    (a1 := c true false false false + c false true false false + c false false true false + c false false false true)
    (a2 := c true true false false + c true false true false + c true false false true +
      c false true true false + c false true false true + c false false true true)
    (a3 := c true true true false + c true true false true + c true false true true + c false true true true)
    (a4 := c true true true true) fun t ↦ by have h := hdiag0 t; rw [hf_sum] at h; linear_combination h
  have hd_p0 := poly4_eq_zero_of_eval_zero (a4 := 0)
    (a0 := c true false false false)
    (a1 := c true true false false + c true false true false + c true false false true)
    (a2 := c true true true false + c true true false true + c true false true true)
    (a3 := c true true true true) fun t ↦ by
      have h1 := hdiag1 t 0; rw [hpd_ev, hf_sum, hf_sum] at h1
      simp only [update_self, update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0)] at h1
      linear_combination h1
  have hd_p1 := poly4_eq_zero_of_eval_zero (a4 := 0)
    (a0 := c false true false false)
    (a1 := c true true false false + c false true true false + c false true false true)
    (a2 := c true true true false + c true true false true + c false true true true)
    (a3 := c true true true true) fun t ↦ by
      have h1 := hdiag1 t 1; rw [hpd_ev, hf_sum, hf_sum] at h1
      simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        update_of_ne (by decide : (2 : Fin 4) ≠ 1), update_of_ne (by decide : (3 : Fin 4) ≠ 1)] at h1
      linear_combination h1
  have hd_p2 := poly4_eq_zero_of_eval_zero (a4 := 0)
    (a0 := c false false true false)
    (a1 := c true false true false + c false true true false + c false false true true)
    (a2 := c true true true false + c true false true true + c false true true true)
    (a3 := c true true true true) fun t ↦ by
      have h1 := hdiag1 t 2; rw [hpd_ev, hf_sum, hf_sum] at h1
      simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        update_of_ne (by decide : (1 : Fin 4) ≠ 2), update_of_ne (by decide : (3 : Fin 4) ≠ 2)] at h1
      linear_combination h1
  have hd_p3 := poly4_eq_zero_of_eval_zero (a4 := 0)
    (a0 := c false false false true)
    (a1 := c true false false true + c false true false true + c false false true true)
    (a2 := c true true false true + c true false true true + c false true true true)
    (a3 := c true true true true) fun t ↦ by
      have h1 := hdiag1 t 3; rw [hpd_ev, hf_sum, hf_sum] at h1
      simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 3),
        update_of_ne (by decide : (1 : Fin 4) ≠ 3), update_of_ne (by decide : (2 : Fin 4) ≠ 3)] at h1
      linear_combination h1
  have h0111 : c false true true true = 0 := by linear_combination hd0.2.2.2.1 - hd_p0.2.2.1
  have h1011 : c true false true true = 0 := by linear_combination hd0.2.2.2.1 - hd_p1.2.2.1
  have h1101 : c true true false true = 0 := by linear_combination hd0.2.2.2.1 - hd_p2.2.2.1
  have h1110 : c true true true false = 0 := by linear_combination hd0.2.2.2.1 - hd_p3.2.2.1
  have hsym01 : c true true false false = c false false true true :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * (c true true false false - c false false true true) = 0 by
      linear_combination hd_p0.2.1 + hd_p1.2.1 - hd_p2.2.1 - hd_p3.2.1)).resolve_left (by norm_num))
  have hsym02 : c true false true false = c false true false true :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * (c true false true false - c false true false true) = 0 by
      linear_combination hd_p0.2.1 + hd_p2.2.1 - hd_p1.2.1 - hd_p3.2.1)).resolve_left (by norm_num))
  have hsym03 : c true false false true = c false true true false :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * (c true false false true - c false true true false) = 0 by
      linear_combination hd_p0.2.1 + hd_p3.2.1 - hd_p1.2.1 - hd_p2.2.1)).resolve_left (by norm_num))
  have hsum0 : c true false false true = -(c true true false false + c true false true false) := by
    linear_combination hd_p0.2.1
  refine ⟨c true true false false, c true false true false, fun y ↦ ?_⟩
  rw [hf_sum, hd0.1, hd_p0.1, hd_p1.1, hd_p2.1, hd_p3.1, hd0.2.2.2.2,
    h0111, h1011, h1101, h1110, ← hsym01, ← hsym02, ← hsym03, hsum0]
  unfold topBForm; ring

/-- The top-profile form uses only the value and weight-3 first partials. -/
theorem topB_eq_topBForm_of_B_vanish_Wlow23 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hB_Wlow : BVanishWlow23 Q)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) =
      topBForm (eval ![x₀, x₁, x₂] (topBC1Poly Q)) (eval ![x₀, x₁, x₂] (topBC2Poly Q)) y := by
  let subY : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then C x₀
    else if Cube.weight v = 1 then C x₁
    else if Cube.weight v = 2 then C x₂
    else if Cube.weight v = 3 then X (lagW3Idx v)
    else 0
  let f : MvPolynomial (Fin 4) K := eval₂ C subY (killVarBT top4V Q)
  have hev_f (w : Fin 4 → K) : eval w f = eval (topProfile x₀ x₁ x₂ w 0) (killVarBT top4V Q) := by
    dsimp only [f]
    induction (killVarBT top4V Q) using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p v ih =>
      simp only [eval₂_mul, eval₂_X, map_mul, ih, eval_X]
      congr 1; dsimp only [subY, topProfile]
      have hle := Cube.CountingCompletion.weight_le v
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
      rcases hcases with h | h | h | h | h <;> simp [h]
  have hf_ma (i : Fin 4) : f.degreeOf i ≤ 1 := by
    have hmaB : IsMultiAffine (killVarBT top4V Q) := fun u ↦
      (degreeOf_killVarBT_le top4V u Q).trans (hMA u)
    dsimp only [f]
    conv_lhs => rw [(killVarBT top4V Q).as_sum, eval₂_sum]
    refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    rw [eval₂_monomial, Finsupp.prod]
    refine (degreeOf_mul_le i _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_prod_le i _ _).trans ?_
    have hterm : ∀ u ∈ d.support, (subY u ^ d u).degreeOf i ≤ if u = lagW3 i then d (lagW3 i) else 0 := fun u _ ↦ by
      refine (degreeOf_pow_le i _ _).trans ?_
      dsimp only [subY]
      by_cases h3 : Cube.weight u = 3
      · rw [ite_eq_right (by omega : Cube.weight u ≠ 0), ite_eq_right (by omega : Cube.weight u ≠ 1),
          ite_eq_right (by omega : Cube.weight u ≠ 2), ite_eq_left h3, degreeOf_X]
        by_cases hi : i = lagW3Idx u
        · subst hi
          have hu : u = lagW3 (lagW3Idx u) := (lagW3_lagW3Idx_m3 u h3).symm
          rw [ite_eq_left rfl, ite_eq_left hu, mul_one, ← hu]
        · have hu : u ≠ lagW3 i := fun h ↦ hi (by subst h; exact (lagW3Idx_lagW3_m3 i).symm)
          rw [ite_eq_right hi, ite_eq_right hu, mul_zero]
      · have hdeg0 : (if Cube.weight u = 0 then (C x₀ : MvPolynomial (Fin 4) K)
            else if Cube.weight u = 1 then C x₁
            else if Cube.weight u = 2 then C x₂
            else if Cube.weight u = 3 then X (lagW3Idx u)
            else 0).degreeOf i = 0 := by
          split_ifs <;> first | exact absurd ‹_› h3 | simp [degreeOf_C, degreeOf_zero]
        rw [hdeg0, mul_zero]; exact Nat.zero_le _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact (monomial_le_degreeOf (lagW3 i) hd).trans (hmaB (lagW3 i))
    · exact Nat.zero_le 1
  have hdiag0 (t : K) : eval (fun _ : Fin 4 ↦ t) f = 0 := by
    rw [hev_f]
    exact hB_Wlow.1 x₀ x₁ x₂ t
  have hdiag1 (t : K) (i : Fin 4) : eval (fun _ : Fin 4 ↦ t) (pderiv i f) = 0 := by
    have h1 := hB_Wlow.2 x₀ x₁ x₂ t (lagW3 i) (Or.inr (wt_lagW3_m3 i))
    have hpd_f : eval (fun _ : Fin 4 ↦ t) (pderiv i f) =
        eval (update (fun _ : Fin 4 ↦ t) i 1) f - eval (update (fun _ : Fin 4 ↦ t) i 0) f := by
      have ha := eval_update_of_degreeOf_le_one (hf_ma i) (fun _ : Fin 4 ↦ t) 1
      linear_combination -ha
    have hpd_B : eval (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (pderiv (lagW3 i) (killVarBT top4V Q)) =
        eval (update (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (lagW3 i) 1) (killVarBT top4V Q) -
        eval (update (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (lagW3 i) 0) (killVarBT top4V Q) := by
      have hmaB := (degreeOf_killVarBT_le top4V (lagW3 i) Q).trans (hMA (lagW3 i))
      have ha := eval_update_of_degreeOf_le_one hmaB (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) 1
      linear_combination -ha
    have hupd (c : K) : topProfile x₀ x₁ x₂ (update (fun _ : Fin 4 ↦ t) i c) 0 =
        update (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (lagW3 i) c := by
      funext v; unfold topProfile
      by_cases hv : v = lagW3 i
      · subst hv; simp [wt_lagW3_m3, lagW3Idx_lagW3_m3]
      · rw [update_of_ne hv]
        by_cases h3 : Cube.weight v = 3
        · have hne : lagW3Idx v ≠ i := fun h ↦ hv (by rw [← lagW3_lagW3Idx_m3 v h3, h])
          simp [h3, update_of_ne hne]
        · split_ifs <;> rfl
    rw [hpd_f, hev_f, hev_f, hupd 1, hupd 0, ← hpd_B]
    exact h1
  have h3 (slot : Fin 4) (a b : K) : eval (update (fun _ : Fin 4 ↦ b) slot a) f = 0 := by
    have hlin_a := eval_update_of_degreeOf_le_one (hf_ma slot) (fun _ : Fin 4 ↦ b) a
    have hlin_b := eval_update_of_degreeOf_le_one (hf_ma slot) (fun _ : Fin 4 ↦ b) b
    have hupd_b : update (fun _ : Fin 4 ↦ b) slot b = fun _ ↦ b := by funext j; by_cases h : j = slot <;> simp [h]
    rw [hupd_b, hdiag0 b, hdiag1 b slot] at hlin_b
    rw [hdiag1 b slot] at hlin_a
    linear_combination hlin_a - hlin_b
  obtain ⟨c₁, c₂, hform⟩ := multiaffine4_eq_topBForm_of_three_eq hf_ma h3
  have hc1 : eval ![x₀, x₁, x₂] (topBC1Poly Q) = c₁ := by
    rw [eval_topBC1Poly, ← hev_f, hform]; simp [topBForm]
  have hc2 : eval ![x₀, x₁, x₂] (topBC2Poly Q) = c₂ := by
    rw [eval_topBC2Poly, ← hev_f, hform]; simp [topBForm]
  rw [hc1, hc2, ← hev_f, hform]

/-- Universal 2D `topBForm` theorem for `B = killVarBT top4V Q` under diagonal order-2 vanishing
on `W_low` (`[CharZero K]`). -/
theorem topB_eq_topBForm_of_B_vanish_Wlow [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hB_Wlow : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) =
      topBForm (eval ![x₀, x₁, x₂] (topBC1Poly Q)) (eval ![x₀, x₁, x₂] (topBC2Poly Q)) y :=
  topB_eq_topBForm_of_B_vanish_Wlow23 hMA (bVanishWlow23_of_homog hB_Wlow) x₀ x₁ x₂ y

/-! ### 2. Weighted `(w2 + 2 w3)` Decomposition & Exact Power-Series Extraction -/

/-- Weight-2 degree of a monomial `s : Vertex 4 →₀ ℕ`. -/
def w2Deg (s : Vertex 4 →₀ ℕ) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u = 2), s v

/-- Weighted degree `w2Deg s + 2 * w3Deg s` of a monomial `s : Vertex 4 →₀ ℕ`. -/
def wDeg23 (s : Vertex 4 →₀ ℕ) : ℕ := w2Deg s + 2 * w3Deg s

/-- Kill all variables of weight `0, 1, 4` (`bot4V`, `singV`, `top4V`), keeping only weight 2 and 3. -/
def restrictW23 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  eval₂ C (fun v : Vertex 4 ↦ if Cube.weight v = 2 ∨ Cube.weight v = 3 then X v else 0) P

theorem eval_restrictW23 (P : MvPolynomial (Vertex 4) K) (x : Vertex 4 → K) :
    eval x (restrictW23 P) =
      eval (fun v ↦ if Cube.weight v = 2 ∨ Cube.weight v = 3 then x v else 0) P := by
  unfold restrictW23
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, ih]
    by_cases hv : Cube.weight v = 2 ∨ Cube.weight v = 3 <;> simp [hv]

theorem coeff_restrictW23 (P : MvPolynomial (Vertex 4) K) (s : Vertex 4 →₀ ℕ) :
    (restrictW23 P).coeff s =
      if ∀ v ∈ s.support, Cube.weight v = 2 ∨ Cube.weight v = 3 then P.coeff s else 0 := by
  classical
  unfold restrictW23
  conv_lhs => rw [P.as_sum, eval₂_sum, coeff_sum]
  have hterm (d : Vertex 4 →₀ ℕ) :
      (eval₂ C (fun v : Vertex 4 ↦ if Cube.weight v = 2 ∨ Cube.weight v = 3 then
          (X v : MvPolynomial (Vertex 4) K) else 0) (monomial d (P.coeff d))).coeff s =
        if (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ d = s then P.coeff d else 0 := by
    rw [eval₂_monomial, Finsupp.prod]
    by_cases hall : ∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3
    · have hprod : (∏ v ∈ d.support,
          (if Cube.weight v = 2 ∨ Cube.weight v = 3 then (X v : MvPolynomial (Vertex 4) K) else 0) ^ d v) =
          ∏ v ∈ d.support, (X v : MvPolynomial (Vertex 4) K) ^ d v :=
        Finset.prod_congr rfl fun v hv ↦ by rw [ite_eq_left (hall v hv)]
      rw [hprod, show C (P.coeff d) * (∏ v ∈ d.support, (X v : MvPolynomial (Vertex 4) K) ^ d v) =
          monomial d (P.coeff d) by rw [monomial_eq, Finsupp.prod], coeff_monomial]
      by_cases hds : d = s
      · rw [ite_eq_left hds, ite_eq_left ⟨hall, hds⟩]
      · rw [ite_eq_right hds, ite_eq_right (fun h ↦ hds h.2)]
    · push Not at hall
      obtain ⟨v, hv, hv2, hv3⟩ := hall
      have hdv : d v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hzero : (∏ u ∈ d.support,
          (if Cube.weight u = 2 ∨ Cube.weight u = 3 then (X u : MvPolynomial (Vertex 4) K) else 0) ^ d u) = 0 :=
        Finset.prod_eq_zero hv (by rw [ite_eq_right (by tauto), zero_pow hdv])
      rw [hzero, mul_zero, ite_eq_right (fun h ↦ by rcases h.1 v hv with h2 | h3 <;> [exact hv2 h2; exact hv3 h3])]
      rfl
  simp_rw [hterm]
  by_cases hs23 : ∀ v ∈ s.support, Cube.weight v = 2 ∨ Cube.weight v = 3
  · rw [ite_eq_left hs23]
    by_cases hs : s ∈ P.support
    · rw [Finset.sum_eq_single s]
      · rw [ite_eq_left ⟨hs23, rfl⟩]
      · intro d _ hds; rw [ite_eq_right (fun h ↦ hds h.2)]
      · intro h; exact absurd hs h
    · rw [MvPolynomial.notMem_support_iff.mp hs]
      exact Finset.sum_eq_zero fun d hd ↦ by
        rw [ite_eq_right (fun (h : (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ d = s) ↦ hs (h.2 ▸ hd))]
  · rw [ite_eq_right hs23]
    exact Finset.sum_eq_zero fun d _ ↦ by
      rw [ite_eq_right (fun (h : (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ d = s) ↦ hs23 (h.2 ▸ h.1))]

theorem degreeOf_restrictW23_le (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (restrictW23 P).degreeOf v ≤ P.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  have hne := mem_support_iff.mp hs
  rw [coeff_restrictW23] at hne
  have hsp : s ∈ P.support := by
    rw [mem_support_iff]; split_ifs at hne
    · exact hne
    · exact absurd rfl hne
  exact monomial_le_degreeOf v hsp

theorem support_restrictW23_only_w23 (P : MvPolynomial (Vertex 4) K) {s : Vertex 4 →₀ ℕ}
    (hs : s ∈ (restrictW23 P).support) (v : Vertex 4) (hv : v ∈ s.support) :
    Cube.weight v = 2 ∨ Cube.weight v = 3 := by
  have hne := mem_support_iff.mp hs
  rw [coeff_restrictW23] at hne
  by_contra hnot
  exact hne (ite_eq_right (fun hall ↦ hnot (hall v hv)))

/-- Weighted homogeneous component of `P` of `wDeg23 = k` (`w2Deg s + 2 * w3Deg s = k`). -/
def wPart (k : ℕ) (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  ∑ s ∈ P.support, if wDeg23 s = k then monomial s (P.coeff s) else 0

theorem coeff_wPart (k : ℕ) (P : MvPolynomial (Vertex 4) K) (s : Vertex 4 →₀ ℕ) :
    (wPart k P).coeff s = if wDeg23 s = k then P.coeff s else 0 := by
  classical
  unfold wPart
  rw [coeff_sum]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s]
    · split_ifs with h <;> simp [h]
    · intro d _ hds; split_ifs <;> simp [coeff_monomial, hds]
    · intro h; exact absurd hs h
  · rw [MvPolynomial.notMem_support_iff.mp hs, ite_self]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hds : d ≠ s := fun h ↦ hs (h ▸ hd)
    split_ifs <;> simp [coeff_monomial, hds]

theorem eq_zero_of_all_wPart_eq_zero {P : MvPolynomial (Vertex 4) K}
    (h : ∀ k : ℕ, wPart k P = 0) : P = 0 := by
  ext s
  have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) (h (wDeg23 s))
  rw [coeff_wPart, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact hc

theorem degreeOf_wPart_le (k : ℕ) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (wPart k P).degreeOf v ≤ P.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  have hne := mem_support_iff.mp hs
  rw [coeff_wPart] at hne
  have hsp : s ∈ P.support := by
    rw [mem_support_iff]; split_ifs at hne
    · exact hne
    · exact absurd rfl hne
  exact monomial_le_degreeOf v hsp

private theorem eval₂_shiftPolyBT_restrictW23 {U : Vertex 4 → K}
    {f : Vertex 4 → PowerSeries K} (hf01 : ∀ v : Vertex 4, Cube.weight v ≤ 1 → f v = PowerSeries.C (U v))
    (hftop : f top4V = 0) (hUtop : U top4V = 0) (F : MvPolynomial (Vertex 4) K) :
    eval₂ PowerSeries.C f F =
      eval₂ PowerSeries.C (fun v ↦ f v - PowerSeries.C (U v)) (restrictW23 (shiftPolyBT U F)) := by
  have hsh : eval₂ PowerSeries.C (fun v ↦ f v - PowerSeries.C (U v)) (shiftPolyBT U F) =
      eval₂ PowerSeries.C f F := by
    unfold shiftPolyBT
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, hp, hq]
    | mul_X p v ih => simp only [eval₂_mul, eval₂_X, eval₂_add, eval₂_C, ih, sub_add_cancel]
  rw [← hsh]
  unfold restrictW23
  induction (shiftPolyBT U F) using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, ih]
    congr 1
    by_cases hv : Cube.weight v = 2 ∨ Cube.weight v = 3
    · rw [ite_eq_left hv, eval₂_X]
    · rw [ite_eq_right hv, eval₂_zero]
      have hle := Cube.CountingCompletion.weight_le v
      by_cases h4 : Cube.weight v = 4
      · have hvt : v = top4V := eq_top4V_of_wt4_m3 v h4
        subst hvt; rw [hftop, hUtop, map_zero, sub_zero]
      · have h1 : Cube.weight v ≤ 1 := by omega
        rw [hf01 v h1, sub_self]

private theorem coeff_pow_eq_of_vanish_lt2 {g : PowerSeries K}
    (hg0 : PowerSeries.coeff 0 g = 0) (hg1 : PowerSeries.coeff 1 g = 0) (e : ℕ) :
    (∀ r < 2 * e, PowerSeries.coeff r (g ^ e) = 0) ∧
      PowerSeries.coeff (2 * e) (g ^ e) = (PowerSeries.coeff 2 g) ^ e := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    constructor
    · intro r hr
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
      rcases lt_or_ge x.1 (2 * n) with h1 | h1
      · rw [ih.1 x.1 h1, zero_mul]
      · have h2 : x.2 = 0 ∨ x.2 = 1 := by omega
        rcases h2 with h0 | h0 <;> rw [h0]
        · rw [hg0, mul_zero]
        · rw [hg1, mul_zero]
    · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (2 * n, 2)]
      · rw [ih.2, pow_succ]
      · rintro ⟨p, q⟩ hpq hne
        have hsum : p + q = 2 * n + 2 := Finset.mem_antidiagonal.mp hpq
        rcases lt_or_ge p (2 * n) with hp | hp
        · rw [ih.1 p hp, zero_mul]
        · have hq : q = 0 ∨ q = 1 := by
            by_contra h
            have : q ≥ 2 := by omega
            apply hne; simp only [Prod.mk.injEq]; omega
          rcases hq with h0 | h0 <;> rw [h0]
          · rw [hg0, mul_zero]
          · rw [hg1, mul_zero]
      · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)

private theorem coeff_prod_w3_eq_of_vanish_lt2 (T : Finset (Vertex 4))
    (s : Vertex 4 →₀ ℕ) (δ : Vertex 4 → PowerSeries K) (z : Vertex 4 → K)
    (h0 : ∀ v ∈ T, PowerSeries.coeff 0 (δ v) = 0)
    (h1 : ∀ v ∈ T, PowerSeries.coeff 1 (δ v) = 0)
    (h2 : ∀ v ∈ T, PowerSeries.coeff 2 (δ v) = z v) :
    (∀ r < 2 * ∑ v ∈ T, s v, PowerSeries.coeff r (∏ v ∈ T, δ v ^ s v) = 0) ∧
      PowerSeries.coeff (2 * ∑ v ∈ T, s v) (∏ v ∈ T, δ v ^ s v) = ∏ v ∈ T, z v ^ s v := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ha2 := h2 a (Finset.mem_insert_self a t)
    have ht := ih (fun v hv ↦ h0 v (Finset.mem_insert_of_mem hv))
      (fun v hv ↦ h1 v (Finset.mem_insert_of_mem hv))
      (fun v hv ↦ h2 v (Finset.mem_insert_of_mem hv))
    have ha := coeff_pow_eq_of_vanish_lt2 ha0 ha1 (s a)
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.sum_insert hat, mul_add]
    constructor
    · intro r hr
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
      rcases lt_or_ge x.1 (2 * s a) with hlt | hge
      · rw [ha.1 x.1 hlt, zero_mul]
      · rw [ht.1 x.2 (by omega), mul_zero]
    · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (2 * s a, 2 * ∑ v ∈ t, s v)]
      · rw [ha.2, ha2, ht.2]
      · rintro ⟨p, q⟩ hpq hne
        have hsum : p + q = 2 * s a + 2 * ∑ v ∈ t, s v := Finset.mem_antidiagonal.mp hpq
        rcases lt_or_ge p (2 * s a) with hp | hp
        · rw [ha.1 p hp, zero_mul]
        · have hq : q < 2 * ∑ v ∈ t, s v := by
            by_contra h; apply hne; simp only [Prod.mk.injEq]; omega
          rw [ht.1 q hq, mul_zero]
      · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)

/-- **Master Weighted Power-Series Extraction (`coeff_eval₂_wPart`):**
If `P₀ := restrictW23 (shiftPolyBT U F)` satisfies `∀ r < k, wPart r P₀ = 0`, and `f` matches `U`
at weight `≤ 1`, perturbs weight 2 by `C (u v) * X`, and has `coeff 0 = coeff 1 = 0`, `coeff 2 = z v`
at weight 3, then `coeff r (eval₂ C f F) = 0` for all `r < k` and
`coeff k (eval₂ C f F) = eval u_vec (wPart k P₀)`! -/
theorem coeff_eval₂_wPart {U : Vertex 4 → K} (hU3 : ∀ v : Vertex 4, Cube.weight v = 3 → U v = 0)
    (hUtop : U top4V = 0) {F : MvPolynomial (Vertex 4) K}
    {f : Vertex 4 → PowerSeries K} {u z : Vertex 4 → K}
    (hf01 : ∀ v : Vertex 4, Cube.weight v ≤ 1 → f v = PowerSeries.C (U v))
    (hf2 : ∀ v : Vertex 4, Cube.weight v = 2 → f v = PowerSeries.C (U v) + PowerSeries.C (u v) * PowerSeries.X)
    (hf3_0 : ∀ v : Vertex 4, Cube.weight v = 3 → PowerSeries.coeff 0 (f v) = 0)
    (hf3_1 : ∀ v : Vertex 4, Cube.weight v = 3 → PowerSeries.coeff 1 (f v) = 0)
    (hf3_2 : ∀ v : Vertex 4, Cube.weight v = 3 → PowerSeries.coeff 2 (f v) = z v)
    (hftop : f top4V = 0)
    {k : ℕ} (hlt : ∀ r < k, wPart r (restrictW23 (shiftPolyBT U F)) = 0) :
    (∀ r < k, PowerSeries.coeff r (eval₂ PowerSeries.C f F) = 0) ∧
      PowerSeries.coeff k (eval₂ PowerSeries.C f F) =
        eval (fun v ↦ if Cube.weight v = 2 then u v else if Cube.weight v = 3 then z v else 0)
          (wPart k (restrictW23 (shiftPolyBT U F))) := by
  classical
  set P₀ := restrictW23 (shiftPolyBT U F)
  set δ : Vertex 4 → PowerSeries K := fun v ↦ f v - PowerSeries.C (U v)
  set wvec : Vertex 4 → K := fun v ↦ if Cube.weight v = 2 then u v else if Cube.weight v = 3 then z v else 0
  have hδ2 (v : Vertex 4) (hv : Cube.weight v = 2) : δ v = PowerSeries.C (u v) * PowerSeries.X := by
    simp [δ, hf2 v hv]
  have hδ3 (v : Vertex 4) (hv : Cube.weight v = 3) : δ v = f v := by
    simp [δ, hU3 v hv]
  have hmon_coeff (s : Vertex 4 →₀ ℕ) (hs : s ∈ P₀.support) (m : ℕ) (hm : m ≤ k) :
      PowerSeries.coeff m (eval₂ PowerSeries.C δ (monomial s (P₀.coeff s))) =
        if wDeg23 s = m then eval wvec (monomial s (P₀.coeff s)) else 0 := by
    have hge_k : k ≤ wDeg23 s := by
      by_contra hlt_s
      push Not at hlt_s
      have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) (hlt (wDeg23 s) hlt_s)
      rw [coeff_wPart, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact mem_support_iff.mp hs hc
    set S2 := s.support.filter (fun v ↦ Cube.weight v = 2)
    set S3 := s.support.filter (fun v ↦ Cube.weight v = 3)
    have hdisj : Disjoint S2 S3 := Finset.disjoint_filter.mpr fun v _ h2 h3 ↦ by omega
    have hunion : S2 ∪ S3 = s.support := by
      ext v; simp only [S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; rcases support_restrictW23_only_w23 (shiftPolyBT U F) hs v hv with h2 | h3
        · exact Or.inl ⟨hv, h2⟩
        · exact Or.inr ⟨hv, h3⟩
    have hd2 : ∑ v ∈ S2, s v = w2Deg s := by
      unfold w2Deg
      refine Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩)
        (fun v hv hnot ↦ ?_)
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, (Finset.mem_filter.mp hv).2⟩)
    have hd3 : ∑ v ∈ S3, s v = w3Deg s := by
      unfold w3Deg
      refine Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩)
        (fun v hv hnot ↦ ?_)
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, (Finset.mem_filter.mp hv).2⟩)
    have hprod2 : (∏ v ∈ S2, δ v ^ s v) = PowerSeries.C (∏ v ∈ S2, u v ^ s v) * PowerSeries.X ^ w2Deg s := by
      have h1 : (∏ v ∈ S2, δ v ^ s v) = ∏ v ∈ S2, (PowerSeries.C (u v) * PowerSeries.X) ^ s v :=
        Finset.prod_congr rfl fun v hv ↦ by rw [hδ2 v (Finset.mem_filter.mp hv).2]
      rw [h1]
      simp_rw [mul_pow, ← map_pow]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, hd2]
    have hprod3 := coeff_prod_w3_eq_of_vanish_lt2 S3 s δ z
      (fun v hv ↦ by have h3 := (Finset.mem_filter.mp hv).2; rw [hδ3 v h3]; exact hf3_0 v h3)
      (fun v hv ↦ by have h3 := (Finset.mem_filter.mp hv).2; rw [hδ3 v h3]; exact hf3_1 v h3)
      (fun v hv ↦ by have h3 := (Finset.mem_filter.mp hv).2; rw [hδ3 v h3]; exact hf3_2 v h3)
    rw [hd3] at hprod3
    rw [eval₂_monomial, Finsupp.prod, ← hunion, Finset.prod_union hdisj, hprod2]
    rw [show PowerSeries.C (P₀.coeff s) * (PowerSeries.C (∏ v ∈ S2, u v ^ s v) *
        PowerSeries.X ^ w2Deg s * ∏ v ∈ S3, δ v ^ s v) =
        PowerSeries.X ^ w2Deg s * (PowerSeries.C (P₀.coeff s * ∏ v ∈ S2, u v ^ s v) *
          ∏ v ∈ S3, δ v ^ s v) by rw [map_mul]; ring]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hwm : wDeg23 s = m
    · have hle2 : w2Deg s ≤ m := by unfold wDeg23 at hwm; omega
      have hsub : m - w2Deg s = 2 * w3Deg s := by unfold wDeg23 at hwm; omega
      rw [ite_eq_left hle2, ite_eq_left hwm, PowerSeries.coeff_C_mul, hsub, hprod3.2]
      rw [eval_monomial, Finsupp.prod, ← hunion, Finset.prod_union hdisj]
      have hw2_prod : (∏ v ∈ S2, wvec v ^ s v) = ∏ v ∈ S2, u v ^ s v :=
        Finset.prod_congr rfl fun v hv ↦ by simp [wvec, (Finset.mem_filter.mp hv).2]
      have hw3_prod : (∏ v ∈ S3, wvec v ^ s v) = ∏ v ∈ S3, z v ^ s v :=
        Finset.prod_congr rfl fun v hv ↦ by
          have h3 := (Finset.mem_filter.mp hv).2
          simp [wvec, h3]
      rw [hw2_prod, hw3_prod]; ring
    · rw [ite_eq_right hwm]
      by_cases hle2 : w2Deg s ≤ m
      · rw [ite_eq_left hle2, PowerSeries.coeff_C_mul]
        have hlt3 : m - w2Deg s < 2 * w3Deg s := by unfold wDeg23 at hwm hge_k; omega
        rw [hprod3.1 (m - w2Deg s) hlt3, mul_zero]
      · rw [ite_eq_right hle2]
  have hev_all (m : ℕ) (hm : m ≤ k) :
      PowerSeries.coeff m (eval₂ PowerSeries.C f F) = eval wvec (wPart m P₀) := by
    rw [eval₂_shiftPolyBT_restrictW23 hf01 hftop hUtop]
    change PowerSeries.coeff m (eval₂ PowerSeries.C δ P₀) = eval wvec (wPart m P₀)
    conv_lhs => rw [P₀.as_sum, eval₂_sum, map_sum]
    unfold wPart; rw [map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hmon_coeff s hs m hm]
    split_ifs <;> simp
  exact ⟨fun r hr ↦ by rw [hev_all r (le_of_lt hr), hlt r hr, map_zero], hev_all k le_rfl⟩

/-! ### 3. Pure Weight-3 Perturbation `layB + ε η` & Exact `offQB` / `poleLowerSer` -/

private theorem offSB_w3Perturb_eq [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hB_Wlow : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (x₀ x₁ x₂ u : K) {η : Vertex 5 → K} (hη : ∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0)
    (m : Fin 5) :
    offSB Q (layB x₀ x₁ x₂ u) η m =
      PowerSeries.C (topBForm (eval ![x₀, x₁, x₂] (topBC1Poly Q))
        (eval ![x₀, x₁, x₂] (topBC2Poly Q)) (fun q ↦ η (miss2Vert m (m.succAbove q)))) *
        PowerSeries.X ^ 2 := by
  set c₁ := eval ![x₀, x₁, x₂] (topBC1Poly Q)
  set c₂ := eval ![x₀, x₁, x₂] (topBC2Poly Q)
  set yη : Fin 4 → K := fun q ↦ η (miss2Vert m (m.succAbove q))
  let pPoly : Polynomial K :=
    eval₂ Polynomial.C (fun v : Vertex 4 ↦
      Polynomial.C (lower4 (layB x₀ x₁ x₂ u) m v) +
        Polynomial.C (lowEta η m v) * Polynomial.X) (killVarBT top4V Q)
  have hp_lift : offSB Q (layB x₀ x₁ x₂ u) η m = (pPoly : PowerSeries K) := by
    unfold offSB linSer pPoly
    have hcoe : ∀ P : MvPolynomial (Vertex 4) K,
        ((eval₂ Polynomial.C (fun v : Vertex 4 ↦
          Polynomial.C (lower4 (layB x₀ x₁ x₂ u) m v) +
            Polynomial.C (lowEta η m v) * Polynomial.X) P : Polynomial K) : PowerSeries K) =
        eval₂ PowerSeries.C (fun v : Vertex 4 ↦
          PowerSeries.C (lower4 (layB x₀ x₁ x₂ u) m v) +
            PowerSeries.C (lowEta η m v) * PowerSeries.X) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, Polynomial.coe_add, hp, hq]
      | mul_X p v ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.coe_mul, Polynomial.coe_add,
          Polynomial.coe_C, Polynomial.coe_X, ih]
    exact (hcoe (killVarBT top4V Q)).symm
  have hp_eval (t : K) : pPoly.eval t = topBForm c₁ c₂ yη * t ^ 2 := by
    have hev : pPoly.eval t = eval (fun v ↦ lower4 (layB x₀ x₁ x₂ u) m v + lowEta η m v * t)
        (killVarBT top4V Q) := by
      dsimp only [pPoly]
      induction (killVarBT top4V Q) using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
      | mul_X p v ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, ih]
    rw [hev]
    have hprof : (fun v ↦ lower4 (layB x₀ x₁ x₂ u) m v + lowEta η m v * t) =
        topProfile x₀ x₁ x₂ (fun q ↦ u + t * yη q) 0 := by
      funext v
      rw [layB_lower4_m3]
      unfold lowEta
      by_cases h3 : Cube.weight v = 3
      · have hne_top : v ≠ top4V := fun h ↦ by rw [h, wt_top4V_m3] at h3; omega
        rw [ite_eq_right hne_top]
        have hv : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx_m3 v h3).symm
        rw [hv, ins_false_lagW3_eq_miss2Vert]
        simp only [topProfile, wt_lagW3_m3, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega,
          show ¬ (3 = 2) by omega, ↓reduceIte, lagW3Idx_lagW3_m3, yη]
        ring
      · by_cases htop : v = top4V
        · subst htop; simp [topProfile, wt_top4V_m3]
        · rw [ite_eq_right htop]
          have hne3 : Cube.weight (Fin.insertNth m false v : Vertex 5) ≠ 3 := by
            rw [wt_ins_false_m3]; exact h3
          rw [hη _ hne3, zero_mul, add_zero]
          unfold topProfile
          split_ifs <;> first | exact absurd ‹_› h3 | rfl
    rw [hprof, topB_eq_topBForm_of_B_vanish_Wlow hMA hB_Wlow, topBForm_translate, topBForm_smul]
    ring
  have hp_eq : pPoly = Polynomial.C (topBForm c₁ c₂ yη) * Polynomial.X ^ 2 := by
    refine Polynomial.funext fun t ↦ ?_
    rw [hp_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hp_lift, hp_eq]
  simp

private theorem coeff_poleLowerSer_w3Perturb [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hB_Wlow : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (x₀ x₁ x₂ u : K)
    (hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) ≠ 0)
    {η : Vertex 5 → K} (hη : ∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) (m : Fin 5) :
    PowerSeries.coeff 0 (poleLowerSer (offQA Q (layB x₀ x₁ x₂ u) η m) (offQB Q (layB x₀ x₁ x₂ u) η m)) = 0 ∧
    PowerSeries.coeff 1 (poleLowerSer (offQA Q (layB x₀ x₁ x₂ u) η m) (offQB Q (layB x₀ x₁ x₂ u) η m)) = 0 ∧
    PowerSeries.coeff 2 (poleLowerSer (offQA Q (layB x₀ x₁ x₂ u) η m) (offQB Q (layB x₀ x₁ x₂ u) η m)) =
      -(topBForm (eval ![x₀, x₁, x₂] (topBC1Poly Q)) (eval ![x₀, x₁, x₂] (topBC2Poly Q))
          (fun q ↦ η (miss2Vert m (m.succAbove q)))) /
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) := by
  set b := layB x₀ x₁ x₂ u
  set A_ser := offQA Q b η m
  set B_ser := offQB Q b η m
  set z_ser := poleLowerSer A_ser B_ser
  set s := eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q)
  set val := topBForm (eval ![x₀, x₁, x₂] (topBC1Poly Q)) (eval ![x₀, x₁, x₂] (topBC2Poly Q))
    (fun q ↦ η (miss2Vert m (m.succAbove q)))
  have hnotInd : ¬ offInd Q b m := by
    unfold offInd; rw [layB_lower4_m3]; exact hA_reg
  have hA0_c : PowerSeries.coeff 0 A_ser = s := by
    dsimp only [A_ser]
    rw [coeff_zero_offQA, ite_eq_right hnotInd, layB_lower4_m3]
  have hA0 : PowerSeries.constantCoeff A_ser = s := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hA_ne : PowerSeries.constantCoeff A_ser ≠ 0 := hA0 ▸ hA_reg
  have hmul : A_ser * z_ser = -B_ser := poleLowerSer_mul_eq A_ser B_ser hA_ne
  have hB_eq : B_ser = PowerSeries.C val * PowerSeries.X ^ 2 := by
    dsimp only [B_ser]; unfold offQB; rw [ite_eq_right hnotInd]
    exact offSB_w3Perturb_eq hMA hB_Wlow x₀ x₁ x₂ u hη m
  have hB0 : PowerSeries.coeff 0 B_ser = 0 := by rw [hB_eq, mul_comm, PowerSeries.coeff_X_pow_mul']; simp
  have hB1 : PowerSeries.coeff 1 B_ser = 0 := by rw [hB_eq, mul_comm, PowerSeries.coeff_X_pow_mul']; simp
  have hB2 : PowerSeries.coeff 2 B_ser = val := by rw [hB_eq, mul_comm, PowerSeries.coeff_X_pow_mul']; simp
  have hc0 : PowerSeries.coeff 0 (A_ser * z_ser) = 0 := by rw [hmul, map_neg, hB0, neg_zero]
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide,
    Finset.sum_singleton, hA0_c] at hc0
  have hz0 : PowerSeries.coeff 0 z_ser = 0 := (mul_eq_zero.mp hc0).resolve_left hA_reg
  have hc1 : PowerSeries.coeff 1 (A_ser * z_ser) = 0 := by rw [hmul, map_neg, hB1, neg_zero]
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide), hA0_c, hz0, mul_zero, add_zero] at hc1
  have hz1 : PowerSeries.coeff 1 z_ser = 0 := (mul_eq_zero.mp hc1).resolve_left hA_reg
  have hc2 : PowerSeries.coeff 2 (A_ser * z_ser) = -val := by rw [hmul, map_neg, hB2]
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide] at hc2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Nat.reduceEqDiff, and_self, or_self, not_false_eq_true, Finset.sum_singleton] at hc2
  rw [hA0_c, hz0, hz1, mul_zero, mul_zero, add_zero, add_zero] at hc2
  have hz2 : PowerSeries.coeff 2 z_ser = -val / s := by
    rw [eq_div_iff hA_reg]; linear_combination hc2
  exact ⟨hz0, hz1, hz2⟩

/-! ### 4. Center-Face `i = 2` Decoupled 4-Star Parametrization & Nonvanishing Lemmas -/

/-- Build a pure weight-3 perturbation `η : Vertex 5 → K` from 6 non-star values `e : Fin 6 → K`
and 4 star values `t : Fin 4 → K`. -/
def starEta (e : Fin 6 → K) (t : Fin 4 → K) : Vertex 5 → K := fun w ↦
  if w = nsVert 0 then e 0
  else if w = nsVert 1 then e 1
  else if w = nsVert 2 then e 2
  else if w = nsVert 3 then e 3
  else if w = nsVert 4 then e 4
  else if w = nsVert 5 then e 5
  else if w = stVert 0 then t 0
  else if w = stVert 1 then t 1
  else if w = stVert 2 then t 2
  else if w = stVert 3 then t 3
  else 0

private theorem starEta_w3 (e : Fin 6 → K) (t : Fin 4 → K) (w : Vertex 5) (hw : Cube.weight w ≠ 3) :
    starEta e t w = 0 := by
  have h1 : ∀ i : Fin 6, w ≠ nsVert i := fun i h ↦ hw (h ▸ wt_nsVert_m3 i)
  have h2 : ∀ q : Fin 4, w ≠ stVert q := fun q h ↦ hw (h ▸ wt_stVert_m3 q)
  simp only [starEta, ite_eq_right (h1 0), ite_eq_right (h1 1),
    ite_eq_right (h1 2), ite_eq_right (h1 3),
    ite_eq_right (h1 4), ite_eq_right (h1 5),
    ite_eq_right (h2 0), ite_eq_right (h2 1),
    ite_eq_right (h2 2), ite_eq_right (h2 3)]

private theorem starEta_ns (e : Fin 6 → K) (t : Fin 4 → K) (i : Fin 6) :
    starEta e t (nsVert i) = e i := by
  fin_cases i <;> simp [starEta, nsVert_inj_m3]

private theorem starEta_st (e : Fin 6 → K) (t : Fin 4 → K) (q : Fin 4) :
    starEta e t (stVert q) = t q := by
  fin_cases q <;> simp [starEta, stVert_ne_nsVert_m3, stVert_inj_m3]

/-- The 4 decoupled linear star coefficients `L_q(e)` (`q : Fin 4`, corresponding to faces `0, 1, 3, 4`). -/
def starLPoly (c₁ c₂ : K) : Fin 4 → MvPolynomial (Fin 6) K
  | 0 => C c₁ * (X 5 - X 4) + C c₂ * (X 3 - X 4)
  | 1 => C c₁ * (X 5 - X 2) + C c₂ * (X 1 - X 2)
  | 2 => C c₁ * (X 0 - X 2) + C c₂ * (X 4 - X 2)
  | 3 => C c₁ * (X 0 - X 1) + C c₂ * (X 3 - X 1)

/-- The 4 decoupled affine star constants `C_q(e)` (`q : Fin 4`, corresponding to faces `0, 1, 3, 4`). -/
def starCPoly (c₁ c₂ : K) : Fin 4 → MvPolynomial (Fin 6) K
  | 0 => C c₁ * X 4 * X 3 + C c₂ * X 5 * X 4 + C (-(c₁ + c₂)) * X 5 * X 3
  | 1 => C c₁ * X 2 * X 1 + C c₂ * X 5 * X 2 + C (-(c₁ + c₂)) * X 5 * X 1
  | 2 => C c₁ * X 4 * X 2 + C c₂ * X 2 * X 0 + C (-(c₁ + c₂)) * X 4 * X 0
  | 3 => C c₁ * X 3 * X 1 + C c₂ * X 1 * X 0 + C (-(c₁ + c₂)) * X 3 * X 0

private theorem star_face_Z_eval (c₁ c₂ : K) (e : Fin 6 → K) (t : Fin 4 → K) :
    topBForm c₁ c₂ (fun q ↦ starEta e t (miss2Vert 0 ((0 : Fin 5).succAbove q))) =
      eval e (starLPoly c₁ c₂ 0) * t 0 + eval e (starCPoly c₁ c₂ 0) ∧
    topBForm c₁ c₂ (fun q ↦ starEta e t (miss2Vert 1 ((1 : Fin 5).succAbove q))) =
      eval e (starLPoly c₁ c₂ 1) * t 1 + eval e (starCPoly c₁ c₂ 1) ∧
    topBForm c₁ c₂ (fun q ↦ starEta e t (miss2Vert 2 ((2 : Fin 5).succAbove q))) =
      topBForm c₁ c₂ t ∧
    topBForm c₁ c₂ (fun q ↦ starEta e t (miss2Vert 3 ((3 : Fin 5).succAbove q))) =
      eval e (starLPoly c₁ c₂ 2) * t 2 + eval e (starCPoly c₁ c₂ 2) ∧
    topBForm c₁ c₂ (fun q ↦ starEta e t (miss2Vert 4 ((4 : Fin 5).succAbove q))) =
      eval e (starLPoly c₁ c₂ 3) * t 3 + eval e (starCPoly c₁ c₂ 3) := by
  have h00 : miss2Vert 0 ((0 : Fin 5).succAbove 0) = nsVert 5 := by decide
  have h01 : miss2Vert 0 ((0 : Fin 5).succAbove 1) = stVert 0 := by decide
  have h02 : miss2Vert 0 ((0 : Fin 5).succAbove 2) = nsVert 4 := by decide
  have h03 : miss2Vert 0 ((0 : Fin 5).succAbove 3) = nsVert 3 := by decide
  have h10 : miss2Vert 1 ((1 : Fin 5).succAbove 0) = nsVert 5 := by decide
  have h11 : miss2Vert 1 ((1 : Fin 5).succAbove 1) = stVert 1 := by decide
  have h12 : miss2Vert 1 ((1 : Fin 5).succAbove 2) = nsVert 2 := by decide
  have h13 : miss2Vert 1 ((1 : Fin 5).succAbove 3) = nsVert 1 := by decide
  have h20 : miss2Vert 2 ((2 : Fin 5).succAbove 0) = stVert 0 := by decide
  have h21 : miss2Vert 2 ((2 : Fin 5).succAbove 1) = stVert 1 := by decide
  have h22 : miss2Vert 2 ((2 : Fin 5).succAbove 2) = stVert 2 := by decide
  have h23 : miss2Vert 2 ((2 : Fin 5).succAbove 3) = stVert 3 := by decide
  have h30 : miss2Vert 3 ((3 : Fin 5).succAbove 0) = nsVert 4 := by decide
  have h31 : miss2Vert 3 ((3 : Fin 5).succAbove 1) = nsVert 2 := by decide
  have h32 : miss2Vert 3 ((3 : Fin 5).succAbove 2) = stVert 2 := by decide
  have h33 : miss2Vert 3 ((3 : Fin 5).succAbove 3) = nsVert 0 := by decide
  have h40 : miss2Vert 4 ((4 : Fin 5).succAbove 0) = nsVert 3 := by decide
  have h41 : miss2Vert 4 ((4 : Fin 5).succAbove 1) = nsVert 1 := by decide
  have h42 : miss2Vert 4 ((4 : Fin 5).succAbove 2) = stVert 3 := by decide
  have h43 : miss2Vert 4 ((4 : Fin 5).succAbove 3) = nsVert 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold topBForm; dsimp only; rw [h00, h01, h02, h03, starEta_ns, starEta_st, starEta_ns, starEta_ns]
    simp [starLPoly, starCPoly]; ring
  · unfold topBForm; dsimp only; rw [h10, h11, h12, h13, starEta_ns, starEta_st, starEta_ns, starEta_ns]
    simp [starLPoly, starCPoly]; ring
  · unfold topBForm; dsimp only; rw [h20, h21, h22, h23, starEta_st, starEta_st, starEta_st, starEta_st]
  · unfold topBForm; dsimp only; rw [h30, h31, h32, h33, starEta_ns, starEta_ns, starEta_st, starEta_ns]
    simp [starLPoly, starCPoly]; ring
  · unfold topBForm; dsimp only; rw [h40, h41, h42, h43, starEta_ns, starEta_ns, starEta_st, starEta_ns]
    simp [starLPoly, starCPoly]; ring

private theorem starLPoly_ne_zero {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (q : Fin 4) :
    starLPoly c₁ c₂ q ≠ 0 := by
  intro h0
  fin_cases q
  · have h5 := congrArg (eval ![0, 0, 0, 0, 0, 1]) h0
    have h3 := congrArg (eval ![0, 0, 0, 1, 0, 0]) h0
    simp [starLPoly] at h5 h3; exact hc.elim (fun h ↦ h h5) (fun h ↦ h h3)
  · have h5 := congrArg (eval ![0, 0, 0, 0, 0, 1]) h0
    have h1 := congrArg (eval ![0, 1, 0, 0, 0, 0]) h0
    simp [starLPoly] at h5 h1; exact hc.elim (fun h ↦ h h5) (fun h ↦ h h1)
  · have h0' := congrArg (eval ![1, 0, 0, 0, 0, 0]) h0
    have h4 := congrArg (eval ![0, 0, 0, 0, 1, 0]) h0
    simp [starLPoly] at h0' h4; exact hc.elim (fun h ↦ h h0') (fun h ↦ h h4)
  · have h0' := congrArg (eval ![1, 0, 0, 0, 0, 0]) h0
    have h3 := congrArg (eval ![0, 0, 0, 1, 0, 0]) h0
    simp [starLPoly] at h0' h3; exact hc.elim (fun h ↦ h h0') (fun h ↦ h h3)

/-- Cleared quadratic `a * b` discriminant of `Z[2](z₀, z₁, z₃, z₄)` at `z = update (fun _ ↦ b) slot a`,
ensuring `Z[2](a, b, b, b)` is not identically `b` (as a polynomial in `a, b`) on the open locus. -/
def slotDiscPoly (c₁ c₂ : K) : Fin 4 → MvPolynomial (Fin 6) K
  | 0 => C c₁ * starLPoly c₁ c₂ 2 * starLPoly c₁ c₂ 3 +
         C c₂ * starLPoly c₁ c₂ 1 * starLPoly c₁ c₂ 3 +
         C (-(c₁ + c₂)) * starLPoly c₁ c₂ 1 * starLPoly c₁ c₂ 2
  | 1 => C c₁ * starLPoly c₁ c₂ 2 * starLPoly c₁ c₂ 3 +
         C c₂ * starLPoly c₁ c₂ 0 * starLPoly c₁ c₂ 2 +
         C (-(c₁ + c₂)) * starLPoly c₁ c₂ 0 * starLPoly c₁ c₂ 3
  | 2 => C c₁ * starLPoly c₁ c₂ 0 * starLPoly c₁ c₂ 1 +
         C c₂ * starLPoly c₁ c₂ 1 * starLPoly c₁ c₂ 3 +
         C (-(c₁ + c₂)) * starLPoly c₁ c₂ 0 * starLPoly c₁ c₂ 3
  | 3 => C c₁ * starLPoly c₁ c₂ 0 * starLPoly c₁ c₂ 1 +
         C c₂ * starLPoly c₁ c₂ 0 * starLPoly c₁ c₂ 2 +
         C (-(c₁ + c₂)) * starLPoly c₁ c₂ 1 * starLPoly c₁ c₂ 2

private theorem slotDiscPoly_ne_zero {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (slot : Fin 4) :
    slotDiscPoly c₁ c₂ slot ≠ 0 := by
  intro h0
  fin_cases slot
  · have e0 := congrArg (eval ![1, 0, 0, 0, 0, 0]) h0
    have e2 := congrArg (eval ![0, 0, 1, 0, 0, 0]) h0
    simp [slotDiscPoly, starLPoly] at e0 e2
    by_cases h1 : c₁ = 0
    · subst h1; simp at e2
      exact hc.elim (fun h ↦ h rfl) (fun h2 ↦ h2 e2)
    · exact h1 e0
  · have e0 := congrArg (eval ![1, 0, 0, 0, 0, 0]) h0
    have e4 := congrArg (eval ![0, 0, 0, 0, 1, 0]) h0
    simp [slotDiscPoly, starLPoly] at e0 e4
    by_cases h1 : c₁ = 0
    · subst h1; simp at e4
      exact hc.elim (fun h ↦ h rfl) (fun h2 ↦ h2 e4)
    · exact h1 e0
  · have e5 := congrArg (eval ![0, 0, 0, 0, 0, 1]) h0
    have e1 := congrArg (eval ![0, 1, 0, 0, 0, 0]) h0
    simp [slotDiscPoly, starLPoly] at e5 e1
    by_cases h1 : c₁ = 0
    · subst h1; simp at e1
      exact hc.elim (fun h ↦ h rfl) (fun h2 ↦ h2 e1)
    · exact h1 e5
  · have e5 := congrArg (eval ![0, 0, 0, 0, 0, 1]) h0
    have e4 := congrArg (eval ![0, 0, 0, 0, 1, 0]) h0
    simp [slotDiscPoly, starLPoly] at e5 e4
    by_cases h1 : c₁ = 0
    · subst h1; simp at e4
      exact hc.elim (fun h ↦ h rfl) (fun h2 ↦ h2 e4)
    · exact h1 e5

open Classical in
/-- Explicit 2D null vector of `topBForm d₁ d₂` with `v 1, v 2, v 3` all nonzero that separates
`topBForm d₁ d₂` inside the 2D `topBForm` space! -/
def nullVec2D [CharZero K] (d₁ d₂ : K) : Fin 4 → K :=
  if d₁ + d₂ = 0 then
    ![1, 2, 3, 1]
  else if d₁ + 2 * d₂ ≠ 0 then
    ![0, 2, 1, 2 * (d₁ + d₂) / (d₁ + 2 * d₂)]
  else
    ![0, 3, 1, -3]

private theorem nullVec2D_props [CharZero K] {d₁ d₂ : K} (hd : d₁ ≠ 0 ∨ d₂ ≠ 0) :
    topBForm d₁ d₂ (nullVec2D d₁ d₂) = 0 ∧
    (topBForm 1 0 (nullVec2D d₁ d₂) ≠ 0 ∨ topBForm 0 1 (nullVec2D d₁ d₂) ≠ 0) ∧
    (nullVec2D d₁ d₂ 1 ≠ 0 ∧ nullVec2D d₁ d₂ 2 ≠ 0 ∧ nullVec2D d₁ d₂ 3 ≠ 0) ∧
    (∃ j : Fin 4,
      let allZ (z2 : K) : Fin 5 → K := ![nullVec2D d₁ d₂ 0, nullVec2D d₁ d₂ 1, z2,
        nullVec2D d₁ d₂ 2, nullVec2D d₁ d₂ 3]
      let p (z2 : K) := topBForm d₁ d₂ (fun q ↦ allZ z2 ((Fin.succAbove 2 j).succAbove q))
      p 1 - p 0 ≠ 0) := by
  have h20 : (Fin.succAbove (2 : Fin 5) 0 : Fin 5) = 0 := by decide
  have h23 : (Fin.succAbove (2 : Fin 5) 3 : Fin 5) = 4 := by decide
  have hs00 : (Fin.succAbove (0 : Fin 5) 0 : Fin 5) = 1 := by decide
  have hs01 : (Fin.succAbove (0 : Fin 5) 1 : Fin 5) = 2 := by decide
  have hs02 : (Fin.succAbove (0 : Fin 5) 2 : Fin 5) = 3 := by decide
  have hs03 : (Fin.succAbove (0 : Fin 5) 3 : Fin 5) = 4 := by decide
  have hs40 : (Fin.succAbove (4 : Fin 5) 0 : Fin 5) = 0 := by decide
  have hs41 : (Fin.succAbove (4 : Fin 5) 1 : Fin 5) = 1 := by decide
  have hs42 : (Fin.succAbove (4 : Fin 5) 2 : Fin 5) = 2 := by decide
  have hs43 : (Fin.succAbove (4 : Fin 5) 3 : Fin 5) = 3 := by decide
  by_cases hsum : d₁ + d₂ = 0
  · have hd1 : d₁ ≠ 0 := fun h1 ↦ by
      have h2 : d₂ = 0 := by linear_combination hsum - h1
      exact hd.elim (· h1) (· h2)
    have hd2 : d₂ = -d₁ := by linear_combination hsum
    have hnv : nullVec2D d₁ d₂ = ![1, 2, 3, 1] := by simp [nullVec2D, hsum]
    refine ⟨?_, ?_, ?_, ⟨0, ?_⟩⟩
    · rw [hnv, hd2]; simp only [topBForm, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    · rw [hnv]; left
      simp only [topBForm, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; norm_num
    · rw [hnv]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    · rw [hnv, hd2]
      dsimp only; unfold topBForm; dsimp only
      rw [h20, hs00, hs01, hs02, hs03]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      intro h0
      apply hd1
      linear_combination h0
  · by_cases hden : d₁ + 2 * d₂ ≠ 0
    · set w : K := 2 * (d₁ + d₂) / (d₁ + 2 * d₂)
      have hmul : (d₁ + 2 * d₂) * w = 2 * (d₁ + d₂) := mul_div_cancel₀ _ hden
      have hw_ne : w ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hsum) hden
      have hnv : nullVec2D d₁ d₂ = ![0, 2, 1, w] := by simp [nullVec2D, hsum, hden, w]
      refine ⟨?_, ?_, ?_, ⟨3, ?_⟩⟩
      · rw [hnv]; simp only [topBForm, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination hmul
      · rw [hnv]; simp only [topBForm, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        by_contra hboth
        push Not at hboth
        have h1 : w = 2 := by linear_combination hboth.1
        have h2 : 2 * w = 2 := by linear_combination hboth.2
        have : (2 : K) = 0 := by linear_combination h2 - 2 * h1
        norm_num at this
      · rw [hnv]; exact ⟨by norm_num, by norm_num, hw_ne⟩
      · rw [hnv]
        dsimp only; unfold topBForm; dsimp only
        rw [h23, hs40, hs41, hs42, hs43]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
        intro h0
        apply hden
        linear_combination -h0
    · push Not at hden
      have hd2_ne : d₂ ≠ 0 := fun h2 ↦ by
        subst h2; simp at hden; exact hd.elim (fun h1 ↦ h1 hden) (· rfl)
      have hden3 : d₁ + 3 * d₂ ≠ 0 := by
        have : d₁ + 3 * d₂ = d₂ := by linear_combination hden
        rwa [this]
      have hnv : nullVec2D d₁ d₂ = ![0, 3, 1, -3] := by simp [nullVec2D, hsum, hden]
      refine ⟨?_, ?_, ?_, ⟨3, ?_⟩⟩
      · rw [hnv]; simp only [topBForm, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination -6 * hden
      · rw [hnv]; left
        simp only [topBForm, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; norm_num
      · rw [hnv]; exact ⟨by norm_num, by norm_num, by norm_num⟩
      · rw [hnv]
        dsimp only; unfold topBForm; dsimp only
        rw [h23, hs40, hs41, hs42, hs43]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
        intro h0
        apply hd2_ne
        linear_combination 2 * hden + h0

/-- Cleared quadratic `t²` coefficient of `Z[2](t • nullVec2D d₁ d₂)`, unconditionally nonzero on `K⁶`. -/
def nullDiscPoly [CharZero K] (c₁ c₂ d₁ d₂ : K) : MvPolynomial (Fin 6) K :=
  let v := nullVec2D d₁ d₂
  C (c₁ * v 0 * v 1) * starLPoly c₁ c₂ 2 * starLPoly c₁ c₂ 3 +
  C (c₁ * v 2 * v 3) * starLPoly c₁ c₂ 0 * starLPoly c₁ c₂ 1 +
  C (c₂ * v 0 * v 2) * starLPoly c₁ c₂ 1 * starLPoly c₁ c₂ 3 +
  C (c₂ * v 1 * v 3) * starLPoly c₁ c₂ 0 * starLPoly c₁ c₂ 2 +
  C ((-(c₁ + c₂)) * v 0 * v 3) * starLPoly c₁ c₂ 1 * starLPoly c₁ c₂ 2 +
  C ((-(c₁ + c₂)) * v 1 * v 2) * starLPoly c₁ c₂ 0 * starLPoly c₁ c₂ 3

private theorem nullDiscPoly_ne_zero [CharZero K] {c₁ c₂ d₁ d₂ : K}
    (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hd : d₁ ≠ 0 ∨ d₂ ≠ 0) :
    nullDiscPoly c₁ c₂ d₁ d₂ ≠ 0 := by
  intro h0
  obtain ⟨_, _, ⟨hv1, hv2, hv3⟩, _⟩ := nullVec2D_props hd
  by_cases hc1 : c₁ ≠ 0
  · have e5 := congrArg (eval ![0, 0, 0, 0, 0, 1]) h0
    simp only [nullDiscPoly, starLPoly, map_add, map_mul, map_sub, eval_C, eval_X, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      show (![0, 0, 0, 0, 0, (1 : K)] : Fin 6 → K) 5 = 1 by rfl] at e5
    have heq : c₁ ^ 3 * (nullVec2D d₁ d₂ 2 * nullVec2D d₁ d₂ 3) = 0 := by linear_combination e5
    exact mul_ne_zero (pow_ne_zero 3 hc1) (mul_ne_zero hv2 hv3) heq
  · push Not at hc1
    subst hc1
    have hc2 : c₂ ≠ 0 := hc.resolve_left (· rfl)
    have e3 := congrArg (eval ![0, 0, 0, 1, 0, 0]) h0
    simp only [nullDiscPoly, starLPoly, map_add, map_mul, map_sub, eval_C, eval_X, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      show (![0, 0, 0, (1 : K), 0, 0] : Fin 6 → K) 5 = 0 by rfl] at e3
    have heq : -(c₂ ^ 3 * (nullVec2D d₁ d₂ 1 * nullVec2D d₁ d₂ 2)) = 0 := by linear_combination e3
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 hc2) (mul_ne_zero hv1 hv2)) heq

/-! ### 5. Weight-2/Weight-3 Face Indexing & Master Inductive Step (`wPart_step_zero_or_prop`) -/

/-- Build the `Vertex 4 → K` evaluation vector from 6 weight-2 coords `e` and 4 weight-3 coords `y`. -/
def vec23 (e : Fin 6 → K) (y : Fin 4 → K) : Vertex 4 → K := fun v ↦
  if Cube.weight v = 2 then e (w2Idx4 v)
  else if Cube.weight v = 3 then y (lagW3Idx v)
  else 0

/-- Extract the 6 weight-2 coords seen by upper face `U_i` from `η : Vertex 5 → K`. -/
def faceW2 (η : Vertex 5 → K) (i : Fin 5) : Fin 6 → K := fun r ↦
  η (Fin.insertNth i true (w2Vert4 r))

private theorem upVec23_eq_vec23 (η : Vertex 5 → K) (ζ : Fin 5 → K) (i : Fin 5) :
    (fun v : Vertex 4 ↦ if Cube.weight v = 2 then upVel η i v
      else if Cube.weight v = 3 then ζ (i.succAbove (lagW3Idx v)) else 0) =
    vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q)) := by
  funext v
  unfold vec23 faceW2
  by_cases h2 : Cube.weight v = 2
  · rw [ite_eq_left h2, ite_eq_left h2, w2Vert4_w2Idx4 v h2]
    unfold upVel
    have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by rw [wt_ins_true_m3, h2]; omega
    rw [ite_eq_left hlt]
  · rw [ite_eq_right h2, ite_eq_right h2]

private theorem faceW2_starEta_2 (e : Fin 6 → K) (t : Fin 4 → K) :
    faceW2 (starEta e t) 2 = e := by
  funext r
  unfold faceW2
  rw [ins_true_2_w2Vert4 r, starEta_ns]

private theorem w3Deg_ge2_shiftPolyBT_restrictW23 {U : Vertex 4 → K}
    (hU3 : ∀ v : Vertex 4, Cube.weight v = 3 → U v = 0)
    {B : MvPolynomial (Vertex 4) K}
    (hw3 : ∀ d ∈ B.support, 2 ≤ w3Deg d) :
    ∀ d ∈ (restrictW23 (shiftPolyBT U B)).support, 2 ≤ w3Deg d := by
  -- Prove `shiftPolyBT U B` has `∀ d ∈ support, 2 ≤ w3Deg d` by induction on monomials of `B`.
  have hsh : ∀ d ∈ (shiftPolyBT U B).support, 2 ≤ w3Deg d := by
    have hmon (s : Vertex 4 →₀ ℕ) (hs : 2 ≤ w3Deg s) (a : K) :
        ∀ d ∈ (shiftPolyBT U (monomial s a)).support, 2 ≤ w3Deg d := by
      unfold shiftPolyBT
      rw [eval₂_monomial, Finsupp.prod]
      -- Split `s.support` into `weight = 3` (stays `X v`) and `weight ≠ 3`.
      classical
      set S3 := s.support.filter (fun v ↦ Cube.weight v = 3)
      set Snot := s.support.filter (fun v ↦ Cube.weight v ≠ 3)
      have hdisj : Disjoint S3 Snot := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : S3 ∪ Snot = s.support := by
        ext v; simp only [S3, Snot, Finset.mem_union, Finset.mem_filter]
        by_cases h : Cube.weight v = 3 <;> tauto
      rw [← hunion, Finset.prod_union hdisj]
      have hprod3 : (∏ v ∈ S3, (X v + C (U v) : MvPolynomial (Vertex 4) K) ^ s v) =
          monomial (Finsupp.filter (fun v ↦ Cube.weight v = 3) s) 1 := by
        have h1 : (∏ v ∈ S3, (X v + C (U v) : MvPolynomial (Vertex 4) K) ^ s v) =
            ∏ v ∈ S3, (X v : MvPolynomial (Vertex 4) K) ^ s v :=
          Finset.prod_congr rfl fun v hv ↦ by rw [hU3 v (Finset.mem_filter.mp hv).2, map_zero, add_zero]
        rw [h1, monomial_eq, map_one, one_mul, Finsupp.prod]
        refine Finset.prod_congr ?_ fun v hv ↦ ?_
        · ext v; simp only [S3, Finset.mem_filter, Finsupp.mem_support_iff, Finsupp.filter_apply]
          by_cases h3 : Cube.weight v = 3 <;> simp [h3]
        · have h3 : Cube.weight v = 3 := (Finset.mem_filter.mp hv).2
          simp [Finsupp.filter_apply, h3]
      set s3 := Finsupp.filter (fun v ↦ Cube.weight v = 3) s
      have hs3_deg : w3Deg s3 = w3Deg s := by
        unfold w3Deg
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp [s3, Finsupp.filter_apply, (Finset.mem_filter.mp hv).2]
      rw [hprod3]
      intro d hd
      rw [show C a * (monomial s3 1 * ∏ v ∈ Snot, (X v + C (U v)) ^ s v) =
          monomial s3 1 * (C a * ∏ v ∈ Snot, (X v + C (U v)) ^ s v) by ring] at hd
      set Qrest := C a * ∏ v ∈ Snot, (X v + C (U v) : MvPolynomial (Vertex 4) K) ^ s v
      have hcoeff : (monomial s3 1 * Qrest).coeff d ≠ 0 := mem_support_iff.mp hd
      rw [coeff_monomial_mul'] at hcoeff
      have hle : s3 ≤ d := by
        by_contra hnot
        exact hcoeff (ite_eq_right hnot)
      have hdeg_le : w3Deg s3 ≤ w3Deg d :=
        Finset.sum_le_sum fun v _ ↦ hle v
      omega
    intro d hd
    have hne := mem_support_iff.mp hd
    have hsum_sh : shiftPolyBT U B = ∑ x ∈ B.support, shiftPolyBT U (monomial x (B.coeff x)) := by
      conv_lhs => rw [B.as_sum]
      unfold shiftPolyBT; rw [eval₂_sum]
    rw [hsum_sh, coeff_sum] at hne
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hmon s (hw3 s hs) (B.coeff s) d (mem_support_iff.mpr hcs)
  intro d hd
  have hne := mem_support_iff.mp hd
  rw [coeff_restrictW23] at hne
  have hd_sh : d ∈ (shiftPolyBT U B).support := by
    rw [mem_support_iff]; split_ifs at hne
    · exact hne
    · exact absurd rfl hne
  exact hsh d hd_sh

private theorem wPart_B_lt4_and_eq4 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hB_Wlow : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (hw3B2 : ∀ d ∈ (killVarBT top4V Q).support, 2 ≤ w3Deg d)
    (x₁ x₂ u : K) :
    let U := topProfile x₁ x₂ u (fun _ ↦ 0) 0
    let PB := restrictW23 (shiftPolyBT U (killVarBT top4V Q))
    (∀ r < 4, wPart r PB = 0) ∧
    (∀ e : Fin 6 → K, ∀ y : Fin 4 → K,
      eval (vec23 e y) (wPart 4 PB) =
        topBForm (eval ![x₁, x₂, u] (topBC1Poly Q)) (eval ![x₁, x₂, u] (topBC2Poly Q)) y) := by
  intro U PB
  have hU3 : ∀ v : Vertex 4, Cube.weight v = 3 → U v = 0 := fun v hv ↦ by simp [U, topProfile, hv]
  have hge2 : ∀ d ∈ PB.support, 2 ≤ w3Deg d := w3Deg_ge2_shiftPolyBT_restrictW23 hU3 hw3B2
  constructor
  · intro r hr
    ext d
    rw [coeff_wPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hwd
    · by_contra hne
      have hd : d ∈ PB.support := mem_support_iff.mpr hne
      have h2 := hge2 d hd
      unfold wDeg23 at hwd; omega
    · rfl
  · intro e y
    -- On `wPart 4 PB`, every `d` in support has `w2Deg d = 0 ∧ w3Deg d = 2`, so `vec23 e y` = `vec23 0 y`!
    have hzero_e : eval (vec23 e y) (wPart 4 PB) = eval (vec23 0 y) (wPart 4 PB) := by
      unfold wPart; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      split_ifs with hwd
      · have h2 := hge2 d hd
        have hw2 : w2Deg d = 0 := by unfold wDeg23 at hwd; omega
        rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
        congr 1
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        rcases support_restrictW23_only_w23 _ hd v hv with hv2 | hv3
        · exfalso
          have hpos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hle : d v ≤ w2Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)
          omega
        · simp [vec23, hv3]
      · simp
    rw [hzero_e]
    -- Now evaluate `PB` at `vec23 0 (t • y)` vs `wPart 4 PB` at `vec23 0 y`:
    -- At `vec23 0 y`, EVERY monomial `d` in `PB` with `w2Deg d > 0` vanishes!
    -- And `eval (vec23 0 y) PB = eval (topProfile x₁ x₂ u y 0) B = topBForm d₁ d₂ y`!
    -- Since `topBForm d₁ d₂ (t • y) = t² * topBForm d₁ d₂ y`, only `w3Deg d = 2` (i.e. `wDeg23 d = 4`) survives!
    have hev_PB (w : Fin 4 → K) : eval (vec23 0 w) PB =
        topBForm (eval ![x₁, x₂, u] (topBC1Poly Q)) (eval ![x₁, x₂, u] (topBC2Poly Q)) w := by
      have hsh_ev (v0 : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
          eval v0 (shiftPolyBT U P) = eval (fun v ↦ v0 v + U v) P := by
        unfold shiftPolyBT
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
        | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]
      rw [eval_restrictW23, hsh_ev]
      have hprof : (fun v ↦ (if Cube.weight v = 2 ∨ Cube.weight v = 3 then vec23 0 w v else 0) + U v) =
          topProfile x₁ x₂ u w 0 := by
        funext v
        have hle := Cube.CountingCompletion.weight_le v
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
            Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
        rcases hcases with h | h | h | h | h <;> simp [U, vec23, topProfile, h]
      rw [hprof, topB_eq_topBForm_of_B_vanish_Wlow hMA hB_Wlow]
    -- Compare coefficients of `t²` in `t ↦ eval (vec23 0 (t • y)) PB`!
    have hpoly_t (t : K) : eval (vec23 0 (fun q ↦ t * y q)) PB =
        t ^ 2 * eval (vec23 0 y) (wPart 4 PB) +
        t ^ 3 * eval (vec23 0 y) (wPart 6 PB) +
        t ^ 4 * eval (vec23 0 y) (wPart 8 PB) := by
      -- Every `d ∈ PB.support` with `w2Deg d = 0` has `w3Deg d ∈ {2, 3, 4}` (since `B` is multiaffine)!
      have hma_PB : IsMultiAffine PB := fun v ↦
        (degreeOf_restrictW23_le _ v).trans
          ((degreeOf_shiftPolyBT_le_m3 U v _).trans
            ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)))
      conv_lhs => rw [PB.as_sum, map_sum]
      unfold wPart; simp only [map_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      by_cases hw2 : w2Deg d = 0
      · have h3_ge : 2 ≤ w3Deg d := hge2 d hd
        have h3_le : w3Deg d ≤ 4 := by
          unfold w3Deg
          calc ∑ v ∈ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u = 3), d v
              ≤ ∑ _v ∈ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u = 3), 1 :=
                Finset.sum_le_sum fun v _ ↦ (monomial_le_degreeOf v hd).trans (hma_PB v)
            _ = (Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u = 3)).card := by simp
            _ = 4 := by decide
        have hmon_scale (r : ℕ) (hr : w3Deg d = r) :
            eval (vec23 0 (fun q ↦ t * y q)) (monomial d (PB.coeff d)) =
              t ^ r * eval (vec23 0 y) (monomial d (PB.coeff d)) := by
          rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
          have hfac : ∀ v ∈ d.support, (vec23 0 (fun q ↦ t * y q) v) ^ d v =
              t ^ d v * (vec23 0 y v) ^ d v := fun v hv ↦ by
            rcases support_restrictW23_only_w23 _ hd v hv with hv2 | hv3
            · exfalso
              have hpos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
              have hle : d v ≤ w2Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)
              omega
            · simp [vec23, hv3, mul_pow]
          rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          have hsum_eq : ∑ v ∈ d.support, d v = w3Deg d := by
            unfold w3Deg
            refine Finset.sum_subset_zero_on_sdiff (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
            · rcases support_restrictW23_only_w23 _ hd v hv with hv2 | hv3
              · exfalso
                have hpos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
                have hle : d v ≤ w2Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)
                omega
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩
            · simp only [Finset.mem_sdiff] at hv
              exact Finsupp.notMem_support_iff.mp hv.2
          rw [hsum_eq, hr]; ring
        have hcases : w3Deg d = 2 ∨ w3Deg d = 3 ∨ w3Deg d = 4 := by omega
        rcases hcases with h | h | h
        · have hwd : wDeg23 d = 4 := by unfold wDeg23; omega
          rw [hmon_scale 2 h, ite_eq_left hwd, ite_eq_right (by omega : wDeg23 d ≠ 6),
            ite_eq_right (by omega : wDeg23 d ≠ 8)]; simp
        · have hwd : wDeg23 d = 6 := by unfold wDeg23; omega
          rw [hmon_scale 3 h, ite_eq_right (by omega : wDeg23 d ≠ 4), ite_eq_left hwd,
            ite_eq_right (by omega : wDeg23 d ≠ 8)]; simp
        · have hwd : wDeg23 d = 8 := by unfold wDeg23; omega
          rw [hmon_scale 4 h, ite_eq_right (by omega : wDeg23 d ≠ 4),
            ite_eq_right (by omega : wDeg23 d ≠ 6), ite_eq_left hwd]; simp
      · -- `w2Deg d > 0`, so some weight-2 variable has `d v > 0`, killing `eval (vec23 0 _) (monomial d _)`!
        have hex : ∃ v ∈ d.support, Cube.weight v = 2 := by
          by_contra hno; push Not at hno; apply hw2
          unfold w2Deg
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          by_cases hvs : v ∈ d.support
          · exact absurd (Finset.mem_filter.mp hv).2 (hno v hvs)
          · exact Finsupp.notMem_support_iff.mp hvs
        obtain ⟨v, hv, hv2⟩ := hex
        have hdv : d v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have hzero_mon (w : Fin 4 → K) : eval (vec23 0 w) (monomial d (PB.coeff d)) = 0 := by
          rw [eval_monomial, Finsupp.prod, Finset.prod_eq_zero hv (by simp [vec23, hv2, zero_pow hdv]), mul_zero]
        rw [hzero_mon]
        split_ifs <;> simp [hzero_mon]
    have hcoeff := poly4_eq_zero_of_eval_zero (a0 := 0) (a1 := 0)
      (a2 := eval (vec23 0 y) (wPart 4 PB) - topBForm (eval ![x₁, x₂, u] (topBC1Poly Q))
        (eval ![x₁, x₂, u] (topBC2Poly Q)) y)
      (a3 := eval (vec23 0 y) (wPart 6 PB))
      (a4 := eval (vec23 0 y) (wPart 8 PB)) fun t ↦ by
        have h1 := hpoly_t t
        rw [hev_PB, topBForm_smul] at h1
        linear_combination -h1
    linear_combination hcoeff.2.2.1

set_option maxHeartbeats 1200000 in
/-- **Master Inductive Step (`wPart_step_zero_or_prop`):**
Under `w3Deg(B) ≥ 2` and `(c₁, c₂) ≠ 0`, `(d₁, d₂) ≠ 0`, `s ≠ 0`, if `R` satisfies the upper-face
cross identity against `B` and `∀ r < k, wPart r P_R = 0`, then:
- for `k ≠ 4`: `wPart k P_R = 0`;
- for `k = 4`: `∃ c₀ : K, wPart 4 P_R = C c₀ * wPart 4 P_B`! -/
private theorem wPart_step_zero_or_prop [CharZero K] {Q R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hB_Wlow : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (hw3B2 : ∀ d ∈ (killVarBT top4V Q).support, 2 ≤ w3Deg d)
    (hR_ma : IsMultiAffine R) (hR_top : R.degreeOf top4V = 0)
    {x₀ x₁ x₂ u : K}
    (hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) ≠ 0)
    (hc : eval ![x₀, x₁, x₂] (topBC1Poly Q) ≠ 0 ∨ eval ![x₀, x₁, x₂] (topBC2Poly Q) ≠ 0)
    (hd : eval ![x₁, x₂, u] (topBC1Poly Q) ≠ 0 ∨ eval ![x₁, x₂, u] (topBC2Poly Q) ≠ 0)
    (hcrossR : ∀ (η : Vertex 5 → K) (i j : Fin 5),
      eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) R =
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) R)
    {k : ℕ}
    (hlt : ∀ r < k, wPart r (restrictW23 (shiftPolyBT (topProfile x₁ x₂ u (fun _ ↦ 0) 0) R)) = 0) :
    let U := topProfile x₁ x₂ u (fun _ ↦ 0) 0
    if k = 4 then
      ∃ c₀ : K, wPart 4 (restrictW23 (shiftPolyBT U R)) =
        C c₀ * wPart 4 (restrictW23 (shiftPolyBT U (killVarBT top4V Q)))
    else
      wPart k (restrictW23 (shiftPolyBT U R)) = 0 := by
  intro U
  classical
  set c₁ := eval ![x₀, x₁, x₂] (topBC1Poly Q)
  set c₂ := eval ![x₀, x₁, x₂] (topBC2Poly Q)
  set d₁ := eval ![x₁, x₂, u] (topBC1Poly Q)
  set d₂ := eval ![x₁, x₂, u] (topBC2Poly Q)
  set s := eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q)
  set PB := restrictW23 (shiftPolyBT U (killVarBT top4V Q))
  set PR := restrictW23 (shiftPolyBT U R)
  set W := wPart k PR
  have hPB := wPart_B_lt4_and_eq4 hMA hB_Wlow hw3B2 x₁ x₂ u
  have hU3 : ∀ v : Vertex 4, Cube.weight v = 3 → U v = 0 := fun v hv ↦ by simp [U, topProfile, hv]
  have hUtop : U top4V = 0 := by simp [U, topProfile, wt_top4V_m3]
  -- Extract the exact `(4 + k)`-th cross identity for EVERY pure weight-3 `η`!
  have hW_cross (η : Vertex 5 → K) (hη : ∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0)
      (i j : Fin 5) :
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
      topBForm d₁ d₂ (fun q ↦ ζ (i.succAbove q)) * eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W =
      topBForm d₁ d₂ (fun q ↦ ζ (j.succAbove q)) * eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W := by
    intro ζ
    let f (l : Fin 5) := poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
      (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) l
    have hf01 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 1) : f l v = PowerSeries.C (U v) := by
      dsimp only [f]; rw [poleUpSer_layB_le2_m3 Q x₀ x₁ x₂ u η l v (by omega)]
      have hup0 : upVel η l v = 0 := by
        unfold upVel
        have hlt4 : Cube.weight (Fin.insertNth l true v : Vertex 5) < 4 := by rw [wt_ins_true_m3]; omega
        rw [ite_eq_left hlt4]
        exact hη _ (by rw [wt_ins_true_m3]; omega)
      rw [hup0, map_zero, zero_mul, add_zero]
    have hf2 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2) :
        f l v = PowerSeries.C (U v) + PowerSeries.C (upVel η l v) * PowerSeries.X :=
      poleUpSer_layB_le2_m3 Q x₀ x₁ x₂ u η l v (by omega)
    have hf3 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
        PowerSeries.coeff 0 (f l v) = 0 ∧ PowerSeries.coeff 1 (f l v) = 0 ∧
        PowerSeries.coeff 2 (f l v) = ζ (l.succAbove (lagW3Idx v)) := by
      dsimp only [f]; rw [poleUpSer_w3_m3 Q _ η l v hv]
      exact coeff_poleLowerSer_w3Perturb hMA hB_Wlow x₀ x₁ x₂ u hA_reg hη (l.succAbove (lagW3Idx v))
    have hftop (l : Fin 5) : f l top4V = 0 := poleUpSer_top4V_m3 Q _ η l
    have hB_ex (l : Fin 5) := coeff_eval₂_wPart hU3 hUtop (F := killVarBT top4V Q)
      (hf01 l) (hf2 l) (fun v hv ↦ (hf3 l v hv).1) (fun v hv ↦ (hf3 l v hv).2.1)
      (fun v hv ↦ (hf3 l v hv).2.2) (hftop l) hPB.1
    have hR_ex (l : Fin 5) := coeff_eval₂_wPart hU3 hUtop (F := R)
      (hf01 l) (hf2 l) (fun v hv ↦ (hf3 l v hv).1) (fun v hv ↦ (hf3 l v hv).2.1)
      (fun v hv ↦ (hf3 l v hv).2.2) (hftop l) hlt
    have hextract (l₁ l₂ : Fin 5) :
        PowerSeries.coeff (4 + k) (eval₂ PowerSeries.C (f l₁) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (f l₂) R) =
          topBForm d₁ d₂ (fun q ↦ ζ (l₁.succAbove q)) *
            eval (vec23 (faceW2 η l₂) (fun q ↦ ζ (l₂.succAbove q))) W := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (4, k)]
      · rw [(hB_ex l₁).2, (hR_ex l₂).2, upVec23_eq_vec23, upVec23_eq_vec23, hPB.2]
      · rintro ⟨p, q⟩ hpq hne
        have hsum : p + q = 4 + k := Finset.mem_antidiagonal.mp hpq
        rcases lt_or_ge p 4 with hp | hp
        · rw [(hB_ex l₁).1 p hp, zero_mul]
        · have hq : q < k := by by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
          rw [(hR_ex l₂).1 q hq, mul_zero]
      · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)
    have hc := congrArg (PowerSeries.coeff (4 + k)) (hcrossR η i j)
    rw [hextract i j, hextract j i] at hc
    exact hc
  -- Define the open locus polynomial `openPoly ∈ MvPolynomial (Fin 6) K`:
  let openPoly : MvPolynomial (Fin 6) K :=
    (∏ q : Fin 4, starLPoly c₁ c₂ q) * (∏ slot : Fin 4, slotDiscPoly c₁ c₂ slot) *
      nullDiscPoly c₁ c₂ d₁ d₂
  have hopen_ne : openPoly ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (nullDiscPoly_ne_zero hc hd)
    · exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ starLPoly_ne_zero hc q
    · exact Finset.prod_ne_zero_iff.mpr fun slot _ ↦ slotDiscPoly_ne_zero hc slot
  -- For any fixed `e : Fin 6 → K`, package `y ↦ eval (vec23 e y) W` as a multiaffine `MvPolynomial (Fin 4) K`!
  let sliceW (e : Fin 6 → K) : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v : Vertex 4 ↦
      if Cube.weight v = 2 then C (e (w2Idx4 v))
      else if Cube.weight v = 3 then X (lagW3Idx v)
      else 0) W
  have hev_sliceW (e : Fin 6 → K) (y : Fin 4 → K) : eval y (sliceW e) = eval (vec23 e y) W := by
    dsimp only [sliceW]
    induction W using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p v ih =>
      simp only [eval₂_mul, eval₂_X, map_mul, ih, eval_X]
      congr 1; unfold vec23
      split_ifs <;> simp
  have hma_W : IsMultiAffine W := fun v ↦
    (degreeOf_wPart_le k _ v).trans
      ((degreeOf_restrictW23_le _ v).trans
        ((degreeOf_shiftPolyBT_le_m3 U v _).trans (hR_ma v)))
  have hma_sliceW (e : Fin 6 → K) (i : Fin 4) : (sliceW e).degreeOf i ≤ 1 := by
    dsimp only [sliceW]
    conv_lhs => rw [W.as_sum, eval₂_sum]
    refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    rw [eval₂_monomial, Finsupp.prod]
    refine (degreeOf_mul_le i _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_prod_le i _ _).trans ?_
    have hterm : ∀ v ∈ d.support,
        ((if Cube.weight v = 2 then (C (e (w2Idx4 v)) : MvPolynomial (Fin 4) K)
          else if Cube.weight v = 3 then X (lagW3Idx v) else 0) ^ d v).degreeOf i ≤
          if v = lagW3 i then d (lagW3 i) else 0 := fun v _ ↦ by
      refine (degreeOf_pow_le i _ _).trans ?_
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_right (by omega : Cube.weight v ≠ 2), ite_eq_left h3, degreeOf_X]
        by_cases hi : i = lagW3Idx v
        · subst hi
          have hv : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx_m3 v h3).symm
          rw [ite_eq_left rfl, ite_eq_left hv, mul_one, ← hv]
        · have hv : v ≠ lagW3 i := fun h ↦ hi (by subst h; exact (lagW3Idx_lagW3_m3 i).symm)
          rw [ite_eq_right hi, ite_eq_right hv, mul_zero]
      · have hdeg0 : (if Cube.weight v = 2 then (C (e (w2Idx4 v)) : MvPolynomial (Fin 4) K)
            else if Cube.weight v = 3 then X (lagW3Idx v) else 0).degreeOf i = 0 := by
          split_ifs <;> first | exact absurd ‹_› h3 | simp [degreeOf_C, degreeOf_zero]
        rw [hdeg0, mul_zero]; exact Nat.zero_le _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact (monomial_le_degreeOf (lagW3 i) hd).trans (hma_W (lagW3 i))
    · exact Nat.zero_le 1
  -- Define the candidate scalar-factor polynomial `Lpoly : MvPolynomial (Fin 6) K`:
  let evalYPoly (y : Fin 4 → K) : MvPolynomial (Fin 6) K :=
    eval₂ C (fun v : Vertex 4 ↦
      if Cube.weight v = 2 then X (w2Idx4 v)
      else if Cube.weight v = 3 then C (y (lagW3Idx v))
      else 0) W
  have hev_evalYPoly (y : Fin 4 → K) (e : Fin 6 → K) :
      eval e (evalYPoly y) = eval (vec23 e y) W := by
    dsimp only [evalYPoly]
    induction W using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p v ih =>
      simp only [eval₂_mul, eval₂_X, map_mul, ih, eval_X]
      congr 1; unfold vec23
      split_ifs <;> simp
  let Lpoly : MvPolynomial (Fin 6) K :=
    if d₁ ≠ 0 then C d₁⁻¹ * evalYPoly ![1, 1, 0, 0] else C d₂⁻¹ * evalYPoly ![1, 0, 1, 0]
  -- Core Step A + B: for every `e` with `eval e openPoly ≠ 0`, `∀ y, eval (vec23 e y) W = eval e Lpoly * topBForm d₁ d₂ y`!
  have hfactor_open (e : Fin 6 → K) (he : eval e openPoly ≠ 0) (y : Fin 4 → K) :
      eval (vec23 e y) W = eval e Lpoly * topBForm d₁ d₂ y := by
    simp only [openPoly, map_mul, map_prod] at he
    have hL_ne : ∀ q : Fin 4, eval e (starLPoly c₁ c₂ q) ≠ 0 :=
      fun q ↦ Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul he)) q (Finset.mem_univ _)
    have hSD_ne : ∀ slot : Fin 4, eval e (slotDiscPoly c₁ c₂ slot) ≠ 0 :=
      fun slot ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul he)) slot (Finset.mem_univ _)
    have hND_ne : eval e (nullDiscPoly c₁ c₂ d₁ d₂) ≠ 0 := right_ne_zero_of_mul he
    -- Helper: given any target `z : Fin 4 → K`, solve star variables `t_sol z` so `ζ^{(2)} = z`!
    let t_sol (z : Fin 4 → K) : Fin 4 → K := fun q ↦
      (-s * z q - eval e (starCPoly c₁ c₂ q)) / eval e (starLPoly c₁ c₂ q)
    let ζ_sol (z : Fin 4 → K) : Fin 5 → K := fun m ↦
      -topBForm c₁ c₂ (fun q ↦ starEta e (t_sol z) (miss2Vert m (m.succAbove q))) / s
    have hζ_val (z : Fin 4 → K) :
        ζ_sol z 0 = z 0 ∧ ζ_sol z 1 = z 1 ∧
        ζ_sol z 2 = -topBForm c₁ c₂ (t_sol z) / s ∧
        ζ_sol z 3 = z 2 ∧ ζ_sol z 4 = z 3 := by
      have hZ := star_face_Z_eval c₁ c₂ e (t_sol z)
      have hsolve (q : Fin 4) : eval e (starLPoly c₁ c₂ q) * t_sol z q + eval e (starCPoly c₁ c₂ q) =
          -s * z q := by
        dsimp only [t_sol]
        rw [mul_div_cancel₀ _ (hL_ne q)]; ring
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [ζ_sol]; rw [hZ.1, hsolve 0]; field_simp [hA_reg]
      · dsimp only [ζ_sol]; rw [hZ.2.1, hsolve 1]; field_simp [hA_reg]
      · dsimp only [ζ_sol]; rw [hZ.2.2.1]
      · dsimp only [ζ_sol]; rw [hZ.2.2.2.1, hsolve 2]; field_simp [hA_reg]
      · dsimp only [ζ_sol]; rw [hZ.2.2.2.2, hsolve 3]; field_simp [hA_reg]
    have hζ2_eq (z : Fin 4 → K) : (fun q : Fin 4 ↦ ζ_sol z ((2 : Fin 5).succAbove q)) = z := by
      funext q; fin_cases q <;> simp [Fin.succAbove, Fin.lt_def, hζ_val]
    -- Consequence of `hW_cross`: if `topBForm d₁ d₂ z = 0` and `∃ j, topBForm d₁ d₂ (ζ_sol z ∘ j.succAbove) ≠ 0`,
    -- then `eval (vec23 e z) W = 0`!
    have hkill_z (z : Fin 4 → K) (hz0 : topBForm d₁ d₂ z = 0)
        (j : Fin 5) (hj_ne : topBForm d₁ d₂ (fun q ↦ ζ_sol z (j.succAbove q)) ≠ 0) :
        eval (vec23 e z) W = 0 := by
      have hcr := hW_cross (starEta e (t_sol z)) (starEta_w3 e (t_sol z)) j 2
      dsimp only at hcr
      change topBForm d₁ d₂ (fun q ↦ ζ_sol z (j.succAbove q)) *
          eval (vec23 (faceW2 (starEta e (t_sol z)) 2) (fun q ↦ ζ_sol z ((2 : Fin 5).succAbove q))) W =
        topBForm d₁ d₂ (fun q ↦ ζ_sol z ((2 : Fin 5).succAbove q)) *
          eval (vec23 (faceW2 (starEta e (t_sol z)) j) (fun q ↦ ζ_sol z (j.succAbove q))) W at hcr
      rw [hζ2_eq, faceW2_starEta_2, hz0, zero_mul] at hcr
      exact (mul_eq_zero.mp hcr).resolve_left hj_ne
    -- Step A: prove `eval (update (fun _ ↦ b) slot a) (sliceW e) = 0` for all `slot, a, b`!
    have hstepA (slot : Fin 4) (a b : K) : eval (update (fun _ : Fin 4 ↦ b) slot a) (sliceW e) = 0 := by
      -- For fixed `slot`, pick `j ∈ {0, 1, 3, 4}` whose coefficient `d_coeff` is nonzero!
      have hex_j : ∃ (j : Fin 5) (d_coeff : K), d_coeff ≠ 0 ∧
          ∀ (a' b' z2 : K),
            let z' := update (fun _ : Fin 4 ↦ b') slot a'
            let allZ : Fin 5 → K := ![z' 0, z' 1, z2, z' 2, z' 3]
            topBForm d₁ d₂ (fun q ↦ allZ (j.succAbove q)) = d_coeff * (z2 - b') * (a' - b') := by
        fin_cases slot
        · by_cases h1 : d₁ ≠ 0
          · refine ⟨1, d₁, h1, fun a' b' z2 ↦ ?_⟩
            simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
          · push Not at h1
            refine ⟨3, d₂, hd.resolve_left (by simp [h1]), fun a' b' z2 ↦ ?_⟩
            simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
        · by_cases h1 : d₁ ≠ 0
          · refine ⟨0, d₁, h1, fun a' b' z2 ↦ ?_⟩
            simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
          · push Not at h1
            have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [h1])
            refine ⟨3, -(d₁ + d₂), by rw [h1, zero_add]; exact neg_ne_zero.mpr hd2, fun a' b' z2 ↦ ?_⟩
            simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
        · by_cases h1 : d₁ ≠ 0
          · refine ⟨4, d₁, h1, fun a' b' z2 ↦ ?_⟩
            simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
          · push Not at h1
            have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [h1])
            refine ⟨0, -(d₁ + d₂), by rw [h1, zero_add]; exact neg_ne_zero.mpr hd2, fun a' b' z2 ↦ ?_⟩
            simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
        · by_cases h2 : d₂ ≠ 0
          · refine ⟨0, d₂, h2, fun a' b' z2 ↦ ?_⟩
            simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
          · push Not at h2
            have hd1 : d₁ ≠ 0 := hd.resolve_right (by simp [h2])
            refine ⟨3, d₁, hd1, fun a' b' z2 ↦ ?_⟩
            simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
      obtain ⟨j, d_coeff, hd_coeff, hj_form⟩ := hex_j
      -- Notice `a' ↦ eval (update (fun _ ↦ b') slot a') (sliceW e)` is AFFINE LINEAR in `a'` (deg ≤ 1)!
      -- And `a' ↦ ζ_sol (update (fun _ ↦ b') slot a') 2 - b'` is AFFINE LINEAR in `a'` too!!
      -- WAIT: `t_sol (update b' slot a')` depends on `a'` ONLY AT INDEX `slot`, AND `topBForm` is MULTIAFFINE!
      -- SO `a' ↦ ζ_sol (update b' slot a') 2 - b'` IS AFFINE LINEAR IN `a'`, WITH SLOPE IN `a'` EQUAL TO:
      -- `A_lin(b') := (-s / (L₀ L₁ L₂ L₃)) * eval e (slotDiscPoly c₁ c₂ slot) * b' + const`!!
      -- Since `(-s / prodL) * eval e (slotDiscPoly c₁ c₂ slot) ≠ 0`, `A_lin(b')` vanishes for AT MOST ONE `b'`!
      -- Whenever `A_lin(b') ≠ 0`, `a' ↦ ζ_sol(...) 2 - b'` vanishes for AT MOST ONE `a'`!
      -- So picking 2 values of `a'` ≠ `b'` and ≠ that root kills the affine-linear function of `a'` for ALL `a'`!
      -- And then varying `b'` over 5 values (since degree in `b'` ≤ 4!) kills it for ALL `b'`!
      let L0 := eval e (starLPoly c₁ c₂ 0); let L1 := eval e (starLPoly c₁ c₂ 1)
      let L2 := eval e (starLPoly c₁ c₂ 2); let L3 := eval e (starLPoly c₁ c₂ 3)
      have hprodL : L0 * L1 * L2 * L3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hL_ne 0) (hL_ne 1)) (hL_ne 2)) (hL_ne 3)
      -- Compute `ζ2(a', b') - ζ2(0, b')` uniformly in `(a', b')` using `slotDiscPoly`:
      let slope0 : K := -(s * eval e (slotDiscPoly c₁ c₂ slot) / (L0 * L1 * L2 * L3))
      have hslope0_ne : slope0 ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hA_reg (hSD_ne slot)) hprodL)
      have hdiff_ζ2 :
          ∃ C_c : K, ∀ a' b' : K,
            ζ_sol (update (fun _ : Fin 4 ↦ b') slot a') 2 =
              ζ_sol (update (fun _ : Fin 4 ↦ b') slot 0) 2 + a' * (slope0 * b' + C_c) := by
        let C0 := eval e (starCPoly c₁ c₂ 0); let C1 := eval e (starCPoly c₁ c₂ 1)
        let C2 := eval e (starCPoly c₁ c₂ 2); let C3 := eval e (starCPoly c₁ c₂ 3)
        have hL0 : eval e (starLPoly c₁ c₂ 0) ≠ 0 := hL_ne 0
        have hL1 : eval e (starLPoly c₁ c₂ 1) ≠ 0 := hL_ne 1
        have hL2 : eval e (starLPoly c₁ c₂ 2) ≠ 0 := hL_ne 2
        have hL3 : eval e (starLPoly c₁ c₂ 3) ≠ 0 := hL_ne 3
        have hslot_cases : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 :=
          (show ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by decide) slot
        rcases hslot_cases with rfl | rfl | rfl | rfl
        · refine ⟨-(c₁ * C1 / (L0 * L1) + c₂ * C2 / (L0 * L2) + (-(c₁ + c₂)) * C3 / (L0 * L3)), fun a' b' ↦ ?_⟩
          rw [(hζ_val _).2.2.1, (hζ_val _).2.2.1]
          dsimp only [t_sol, topBForm, slope0, slotDiscPoly, L0, L1, L2, L3, C0, C1, C2, C3]
          simp only [update_self, update_of_ne (by decide : (1 : Fin 4) ≠ 0),
            update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0),
            map_add, map_mul, eval_C]
          field_simp [hA_reg, hL0, hL1, hL2, hL3]; ring
        · refine ⟨-(c₁ * C0 / (L0 * L1) + c₂ * C3 / (L1 * L3) + (-(c₁ + c₂)) * C2 / (L1 * L2)), fun a' b' ↦ ?_⟩
          rw [(hζ_val _).2.2.1, (hζ_val _).2.2.1]
          dsimp only [t_sol, topBForm, slope0, slotDiscPoly, L0, L1, L2, L3, C0, C1, C2, C3]
          simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 1),
            update_of_ne (by decide : (2 : Fin 4) ≠ 1), update_of_ne (by decide : (3 : Fin 4) ≠ 1),
            map_add, map_mul, eval_C]
          field_simp [hA_reg, hL0, hL1, hL2, hL3]; ring
        · refine ⟨-(c₁ * C3 / (L2 * L3) + c₂ * C0 / (L0 * L2) + (-(c₁ + c₂)) * C1 / (L1 * L2)), fun a' b' ↦ ?_⟩
          rw [(hζ_val _).2.2.1, (hζ_val _).2.2.1]
          dsimp only [t_sol, topBForm, slope0, slotDiscPoly, L0, L1, L2, L3, C0, C1, C2, C3]
          simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 2),
            update_of_ne (by decide : (1 : Fin 4) ≠ 2), update_of_ne (by decide : (3 : Fin 4) ≠ 2),
            map_add, map_mul, eval_C]
          field_simp [hA_reg, hL0, hL1, hL2, hL3]; ring
        · refine ⟨-(c₁ * C2 / (L2 * L3) + c₂ * C1 / (L1 * L3) + (-(c₁ + c₂)) * C0 / (L0 * L3)), fun a' b' ↦ ?_⟩
          rw [(hζ_val _).2.2.1, (hζ_val _).2.2.1]
          dsimp only [t_sol, topBForm, slope0, slotDiscPoly, L0, L1, L2, L3, C0, C1, C2, C3]
          simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 3),
            update_of_ne (by decide : (1 : Fin 4) ≠ 3), update_of_ne (by decide : (2 : Fin 4) ≠ 3),
            map_add, map_mul, eval_C]
          field_simp [hA_reg, hL0, hL1, hL2, hL3]; ring
      obtain ⟨C_c, hlin_ζ2⟩ := hdiff_ζ2
      -- For every `b'` with `slope0 * b' + C_c ≠ 0`, `a' ↦ ζ2(a', b') - b'` has at most 1 root!
      have hvan_good_b (b' : K) (hb' : slope0 * b' + C_c ≠ 0) (a' : K) :
          eval (update (fun _ : Fin 4 ↦ b') slot a') (sliceW e) = 0 := by
        set r_bad : K := (b' - ζ_sol (update (fun _ : Fin 4 ↦ b') slot 0) 2) / (slope0 * b' + C_c)
        have hvan_good_a (a'' : K) (ha1 : a'' ≠ b') (ha2 : a'' ≠ r_bad) :
            eval (update (fun _ : Fin 4 ↦ b') slot a'') (sliceW e) = 0 := by
          rw [hev_sliceW]
          refine hkill_z _ (topBForm_three_eq d₁ d₂ a'' b' slot) j ?_
          have hvec : (fun q : Fin 4 ↦ ζ_sol (update (fun _ : Fin 4 ↦ b') slot a'') (j.succAbove q)) =
              (fun q : Fin 4 ↦ (![(update (fun _ : Fin 4 ↦ b') slot a'') 0,
                (update (fun _ : Fin 4 ↦ b') slot a'') 1,
                ζ_sol (update (fun _ : Fin 4 ↦ b') slot a'') 2,
                (update (fun _ : Fin 4 ↦ b') slot a'') 2,
                (update (fun _ : Fin 4 ↦ b') slot a'') 3] : Fin 5 → K) (j.succAbove q)) := by
            funext q
            have hval := hζ_val (update (fun _ : Fin 4 ↦ b') slot a'')
            generalize j.succAbove q = m
            fin_cases m <;> simp [hval]
          rw [hvec, hj_form]
          refine mul_ne_zero (mul_ne_zero hd_coeff ?_) (sub_ne_zero.mpr ha1)
          rw [hlin_ζ2]
          intro h0
          apply ha2
          rw [eq_div_iff hb']; linear_combination h0
        -- Pick two distinct values `a₁ ≠ a₂` outside `{b', r_bad}`!
        obtain ⟨a₁, ha₁⟩ := Infinite.exists_notMem_finset ({b', r_bad} : Finset K)
        obtain ⟨a₂, ha₂⟩ := Infinite.exists_notMem_finset ({b', r_bad, a₁} : Finset K)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₁ ha₂
        have h1 := hvan_good_a a₁ ha₁.1 ha₁.2
        have h2 := hvan_good_a a₂ ha₂.1 ha₂.2.1
        have hlin1 := eval_update_of_degreeOf_le_one (hma_sliceW e slot) (fun _ : Fin 4 ↦ b') a₁
        have hlin2 := eval_update_of_degreeOf_le_one (hma_sliceW e slot) (fun _ : Fin 4 ↦ b') a₂
        have hlinA := eval_update_of_degreeOf_le_one (hma_sliceW e slot) (fun _ : Fin 4 ↦ b') a'
        rw [h1] at hlin1; rw [h2] at hlin2
        have hpd0 : eval (fun _ : Fin 4 ↦ b') (pderiv slot (sliceW e)) = 0 := by
          have hmul : (a₁ - a₂) * eval (fun _ : Fin 4 ↦ b') (pderiv slot (sliceW e)) = 0 := by
            linear_combination hlin2 - hlin1
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm ha₂.2.2))
        have h00 : eval (update (fun _ : Fin 4 ↦ b') slot 0) (sliceW e) = 0 := by
          linear_combination -hlin1 - a₁ * hpd0
        linear_combination hlinA + a' * hpd0 + h00
      -- Now eliminate the single bad value `b' = -C_c / slope0` using univariate polynomial in `b'`!
      let pB : Polynomial K :=
        eval₂ Polynomial.C (fun i : Fin 4 ↦ if i = slot then Polynomial.C a else Polynomial.X) (sliceW e)
      have hpB_eval (b' : K) : pB.eval b' = eval (update (fun _ : Fin 4 ↦ b') slot a) (sliceW e) := by
        dsimp only [pB]
        induction (sliceW e) using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
        | mul_X p i ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
          congr 1; by_cases hi : i = slot <;> simp [hi, update]
      have hpB0 : pB = 0 := by
        by_contra hne
        have hfin : (pB.roots.toFinset ∪ {-C_c / slope0}).Nonempty ∨ True := Or.inr trivial
        obtain ⟨b', hb'⟩ := Infinite.exists_notMem_finset (pB.roots.toFinset ∪ {-C_c / slope0})
        simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hne,
          Finset.mem_singleton, not_or] at hb'
        have hgood : slope0 * b' + C_c ≠ 0 := fun h0 ↦ hb'.2 (by rw [eq_div_iff hslope0_ne]; linear_combination h0)
        exact hb'.1 (by rw [Polynomial.IsRoot.def, hpB_eval, hvan_good_b b' hgood a])
      have := congrArg (Polynomial.eval b) hpB0
      rwa [hpB_eval, Polynomial.eval_zero] at this
    -- By `multiaffine4_eq_topBForm_of_three_eq`, `sliceW e` is a `topBForm α₁ α₂`!
    obtain ⟨α₁, α₂, hα_form⟩ := multiaffine4_eq_topBForm_of_three_eq (hma_sliceW e) hstepA
    -- Step B: apply the 2D null vector `t • nullVec2D d₁ d₂` to prove `α₁ * d₂ = α₂ * d₁`!
    obtain ⟨hnv0, hnv_sep, _, j_nv, hj_nv⟩ := nullVec2D_props hd
    set v_nv := nullVec2D d₁ d₂
    let pNV : Polynomial K :=
      let L0 := eval e (starLPoly c₁ c₂ 0); let L1 := eval e (starLPoly c₁ c₂ 1)
      let L2 := eval e (starLPoly c₁ c₂ 2); let L3 := eval e (starLPoly c₁ c₂ 3)
      let C0 := eval e (starCPoly c₁ c₂ 0); let C1 := eval e (starCPoly c₁ c₂ 1)
      let C2 := eval e (starCPoly c₁ c₂ 2); let C3 := eval e (starCPoly c₁ c₂ 3)
      let tP : Fin 4 → Polynomial K := fun q ↦
        Polynomial.C (-s * v_nv q / eval e (starLPoly c₁ c₂ q)) * Polynomial.X -
          Polynomial.C (eval e (starCPoly c₁ c₂ q) / eval e (starLPoly c₁ c₂ q))
      let z2P : Polynomial K :=
        Polynomial.C (-s⁻¹) * (Polynomial.C c₁ * (tP 0 * tP 1 + tP 2 * tP 3) +
          Polynomial.C c₂ * (tP 0 * tP 2 + tP 1 * tP 3) +
          Polynomial.C (-(c₁ + c₂)) * (tP 0 * tP 3 + tP 1 * tP 2))
      let allZP : Fin 5 → Polynomial K :=
        ![Polynomial.C (v_nv 0) * Polynomial.X, Polynomial.C (v_nv 1) * Polynomial.X, z2P,
          Polynomial.C (v_nv 2) * Polynomial.X, Polynomial.C (v_nv 3) * Polynomial.X]
      let fP (q : Fin 4) := allZP ((Fin.succAbove 2 j_nv).succAbove q)
      Polynomial.C d₁ * (fP 0 * fP 1 + fP 2 * fP 3) +
        Polynomial.C d₂ * (fP 0 * fP 2 + fP 1 * fP 3) +
        Polynomial.C (-(d₁ + d₂)) * (fP 0 * fP 3 + fP 1 * fP 2)
    have hpNV_eval (t : K) :
        pNV.eval t = topBForm d₁ d₂ (fun q ↦ ζ_sol (fun r ↦ t * v_nv r) ((Fin.succAbove 2 j_nv).succAbove q)) := by
      have hval := hζ_val (fun r ↦ t * v_nv r)
      have ht_eval (q : Fin 4) :
          (Polynomial.C (-s * v_nv q / eval e (starLPoly c₁ c₂ q)) * Polynomial.X -
            Polynomial.C (eval e (starCPoly c₁ c₂ q) / eval e (starLPoly c₁ c₂ q))).eval t =
            t_sol (fun r ↦ t * v_nv r) q := by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, t_sol]
        have hLq := hL_ne q
        field_simp [hLq]
      have hz2_eval :
          (Polynomial.C (-s⁻¹) * (Polynomial.C c₁ *
            ((Polynomial.C (-s * v_nv 0 / eval e (starLPoly c₁ c₂ 0)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 0) / eval e (starLPoly c₁ c₂ 0))) *
             (Polynomial.C (-s * v_nv 1 / eval e (starLPoly c₁ c₂ 1)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 1) / eval e (starLPoly c₁ c₂ 1))) +
             (Polynomial.C (-s * v_nv 2 / eval e (starLPoly c₁ c₂ 2)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 2) / eval e (starLPoly c₁ c₂ 2))) *
             (Polynomial.C (-s * v_nv 3 / eval e (starLPoly c₁ c₂ 3)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 3) / eval e (starLPoly c₁ c₂ 3)))) +
            Polynomial.C c₂ *
            ((Polynomial.C (-s * v_nv 0 / eval e (starLPoly c₁ c₂ 0)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 0) / eval e (starLPoly c₁ c₂ 0))) *
             (Polynomial.C (-s * v_nv 2 / eval e (starLPoly c₁ c₂ 2)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 2) / eval e (starLPoly c₁ c₂ 2))) +
             (Polynomial.C (-s * v_nv 1 / eval e (starLPoly c₁ c₂ 1)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 1) / eval e (starLPoly c₁ c₂ 1))) *
             (Polynomial.C (-s * v_nv 3 / eval e (starLPoly c₁ c₂ 3)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 3) / eval e (starLPoly c₁ c₂ 3)))) +
            Polynomial.C (-(c₁ + c₂)) *
            ((Polynomial.C (-s * v_nv 0 / eval e (starLPoly c₁ c₂ 0)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 0) / eval e (starLPoly c₁ c₂ 0))) *
             (Polynomial.C (-s * v_nv 3 / eval e (starLPoly c₁ c₂ 3)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 3) / eval e (starLPoly c₁ c₂ 3))) +
             (Polynomial.C (-s * v_nv 1 / eval e (starLPoly c₁ c₂ 1)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 1) / eval e (starLPoly c₁ c₂ 1))) *
             (Polynomial.C (-s * v_nv 2 / eval e (starLPoly c₁ c₂ 2)) * Polynomial.X -
              Polynomial.C (eval e (starCPoly c₁ c₂ 2) / eval e (starLPoly c₁ c₂ 2)))))).eval t =
            ζ_sol (fun r ↦ t * v_nv r) 2 := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ht_eval]
        rw [hval.2.2.1]; unfold topBForm; field_simp [hA_reg]
      dsimp only [pNV]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      unfold topBForm
      have hcoord (q : Fin 4) :
          Polynomial.eval t ((![Polynomial.C (v_nv 0) * Polynomial.X, Polynomial.C (v_nv 1) * Polynomial.X,
             Polynomial.C (-s⁻¹) * (Polynomial.C c₁ *
               ((Polynomial.C (-s * v_nv 0 / eval e (starLPoly c₁ c₂ 0)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 0) / eval e (starLPoly c₁ c₂ 0))) *
                (Polynomial.C (-s * v_nv 1 / eval e (starLPoly c₁ c₂ 1)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 1) / eval e (starLPoly c₁ c₂ 1))) +
                (Polynomial.C (-s * v_nv 2 / eval e (starLPoly c₁ c₂ 2)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 2) / eval e (starLPoly c₁ c₂ 2))) *
                (Polynomial.C (-s * v_nv 3 / eval e (starLPoly c₁ c₂ 3)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 3) / eval e (starLPoly c₁ c₂ 3)))) +
               Polynomial.C c₂ *
               ((Polynomial.C (-s * v_nv 0 / eval e (starLPoly c₁ c₂ 0)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 0) / eval e (starLPoly c₁ c₂ 0))) *
                (Polynomial.C (-s * v_nv 2 / eval e (starLPoly c₁ c₂ 2)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 2) / eval e (starLPoly c₁ c₂ 2))) +
                (Polynomial.C (-s * v_nv 1 / eval e (starLPoly c₁ c₂ 1)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 1) / eval e (starLPoly c₁ c₂ 1))) *
                (Polynomial.C (-s * v_nv 3 / eval e (starLPoly c₁ c₂ 3)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 3) / eval e (starLPoly c₁ c₂ 3)))) +
               Polynomial.C (-(c₁ + c₂)) *
               ((Polynomial.C (-s * v_nv 0 / eval e (starLPoly c₁ c₂ 0)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 0) / eval e (starLPoly c₁ c₂ 0))) *
                (Polynomial.C (-s * v_nv 3 / eval e (starLPoly c₁ c₂ 3)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 3) / eval e (starLPoly c₁ c₂ 3))) +
                (Polynomial.C (-s * v_nv 1 / eval e (starLPoly c₁ c₂ 1)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 1) / eval e (starLPoly c₁ c₂ 1))) *
                (Polynomial.C (-s * v_nv 2 / eval e (starLPoly c₁ c₂ 2)) * Polynomial.X -
                 Polynomial.C (eval e (starCPoly c₁ c₂ 2) / eval e (starLPoly c₁ c₂ 2))))),
             Polynomial.C (v_nv 2) * Polynomial.X, Polynomial.C (v_nv 3) * Polynomial.X] :
            Fin 5 → Polynomial K) ((Fin.succAbove 2 j_nv).succAbove q)) =
            ζ_sol (fun r ↦ t * v_nv r) ((Fin.succAbove 2 j_nv).succAbove q) := by
        generalize (Fin.succAbove 2 j_nv).succAbove q = m
        have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by revert m; decide
        rcases hm_cases with rfl | rfl | rfl | rfl | rfl
        · simp only [Matrix.cons_val_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hval.1]; ring
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hval.2.1]; ring
        · exact hz2_eval
        · simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hval.2.2.2.1]; ring
        · simp only [Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hval.2.2.2.2]; ring
      rw [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
    -- Show `pNV ≠ 0` by checking its `coeff 3`!
    have hpNV_ne : pNV ≠ 0 := by
      intro hp0
      have hc3 := congrArg (fun p : Polynomial K ↦ p.coeff 3) hp0
      rw [Polynomial.coeff_zero] at hc3
      -- Compute `pNV.coeff 3 = (p_nv 1 - p_nv 0) * (-s * eval e (nullDiscPoly c₁ c₂ d₁ d₂) / (L0 L1 L2 L3))`!
      set L0 := eval e (starLPoly c₁ c₂ 0); set L1 := eval e (starLPoly c₁ c₂ 1)
      set L2 := eval e (starLPoly c₁ c₂ 2); set L3 := eval e (starLPoly c₁ c₂ 3)
      have hprodL : L0 * L1 * L2 * L3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hL_ne 0) (hL_ne 1)) (hL_ne 2)) (hL_ne 3)
      have hquad : (-s * eval e (nullDiscPoly c₁ c₂ d₁ d₂) / (L0 * L1 * L2 * L3)) ≠ 0 :=
        div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA_reg) hND_ne) hprodL
      -- Extract `coeff 3` by evaluating `pNV` at `t = 0, 1, 2, 3` (since `deg pNV ≤ 3`)!
      -- Wait: `pNV.coeff 3 = (pNV.eval 3 - 3 * pNV.eval 2 + 3 * pNV.eval 1 - pNV.eval 0) / 6`!
      -- Even simpler: `Polynomial.coeff` directly via `fin_cases j_nv` + `ring`!
      have hc3_eq : pNV.coeff 3 =
          ((let allZ (z2 : K) : Fin 5 → K := ![v_nv 0, v_nv 1, z2, v_nv 2, v_nv 3]
            topBForm d₁ d₂ (fun q ↦ allZ 1 ((Fin.succAbove 2 j_nv).succAbove q)) -
            topBForm d₁ d₂ (fun q ↦ allZ 0 ((Fin.succAbove 2 j_nv).succAbove q))) *
            (-s * eval e (nullDiscPoly c₁ c₂ d₁ d₂) / (L0 * L1 * L2 * L3))) := by
        -- Use `z2P`'s `coeff 2` = `-s * eval e (nullDiscPoly c₁ c₂ d₁ d₂) / (L0 * L1 * L2 * L3)`!
        have hlin_c2 (a1 b1 a2 b2 : K) :
            ((Polynomial.C a1 * Polynomial.X - Polynomial.C b1) *
              (Polynomial.C a2 * Polynomial.X - Polynomial.C b2)).coeff 2 = a1 * a2 := by
          rw [show (Polynomial.C a1 * Polynomial.X - Polynomial.C b1) *
              (Polynomial.C a2 * Polynomial.X - Polynomial.C b2) =
              Polynomial.C (a1 * a2) * Polynomial.X ^ 2 +
              Polynomial.C (-(a1 * b2 + b1 * a2)) * Polynomial.X +
              Polynomial.C (b1 * b2) by simp only [map_mul, map_neg, map_add]; ring]
          rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
          simp
        have hmul_X_c3 (a : K) (p : Polynomial K) :
            (Polynomial.C a * Polynomial.X * p).coeff 3 = a * p.coeff 2 := by
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        have hmul_X_c3' (a : K) (p : Polynomial K) :
            (p * (Polynomial.C a * Polynomial.X)).coeff 3 = a * p.coeff 2 := by
          rw [mul_comm]; exact hmul_X_c3 a p
        have hmul_XX_c3 (a b : K) :
            ((Polynomial.C a * Polynomial.X) * (Polynomial.C b * Polynomial.X)).coeff 3 = 0 := by
          rw [show (Polynomial.C a * Polynomial.X) * (Polynomial.C b * Polynomial.X) =
              Polynomial.C (a * b) * Polynomial.X ^ 2 by simp only [map_mul]; ring]
          rw [Polynomial.coeff_C_mul_X_pow]; simp
        have hX2 : (Polynomial.X : Polynomial K).coeff 2 = 0 := by rw [Polynomial.coeff_X]; simp
        have hL0 : eval e (starLPoly c₁ c₂ 0) ≠ 0 := hL_ne 0
        have hL1 : eval e (starLPoly c₁ c₂ 1) ≠ 0 := hL_ne 1
        have hL2 : eval e (starLPoly c₁ c₂ 2) ≠ 0 := hL_ne 2
        have hL3 : eval e (starLPoly c₁ c₂ 3) ≠ 0 := hL_ne 3
        have hj_cases : j_nv = 0 ∨ j_nv = 1 ∨ j_nv = 2 ∨ j_nv = 3 :=
          (show ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by decide) j_nv
        rcases hj_cases with rfl | rfl | rfl | rfl
        · have hs0 : (Fin.succAbove 2 (0 : Fin 4)).succAbove 0 = 1 := by decide
          have hs1 : (Fin.succAbove 2 (0 : Fin 4)).succAbove 1 = 2 := by decide
          have hs2 : (Fin.succAbove 2 (0 : Fin 4)).succAbove 2 = 3 := by decide
          have hs3 : (Fin.succAbove 2 (0 : Fin 4)).succAbove 3 = 4 := by decide
          dsimp only [pNV, L0, L1, L2, L3, v_nv]
          simp only [hs0, hs1, hs2, hs3, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
            Polynomial.coeff_add, Polynomial.coeff_C_mul, hmul_X_c3, hmul_X_c3', hmul_XX_c3,
            hlin_c2, hX2, mul_zero, add_zero, zero_add, topBForm, nullDiscPoly, map_add, map_mul, eval_C]
          field_simp [hA_reg, hL0, hL1, hL2, hL3]; ring
        · have hs0 : (Fin.succAbove 2 (1 : Fin 4)).succAbove 0 = 0 := by decide
          have hs1 : (Fin.succAbove 2 (1 : Fin 4)).succAbove 1 = 2 := by decide
          have hs2 : (Fin.succAbove 2 (1 : Fin 4)).succAbove 2 = 3 := by decide
          have hs3 : (Fin.succAbove 2 (1 : Fin 4)).succAbove 3 = 4 := by decide
          dsimp only [pNV, L0, L1, L2, L3, v_nv]
          simp only [hs0, hs1, hs2, hs3, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
            Polynomial.coeff_add, Polynomial.coeff_C_mul, hmul_X_c3, hmul_X_c3', hmul_XX_c3,
            hlin_c2, hX2, mul_zero, add_zero, zero_add, topBForm, nullDiscPoly, map_add, map_mul, eval_C]
          field_simp [hA_reg, hL0, hL1, hL2, hL3]; ring
        · have hs0 : (Fin.succAbove 2 (2 : Fin 4)).succAbove 0 = 0 := by decide
          have hs1 : (Fin.succAbove 2 (2 : Fin 4)).succAbove 1 = 1 := by decide
          have hs2 : (Fin.succAbove 2 (2 : Fin 4)).succAbove 2 = 2 := by decide
          have hs3 : (Fin.succAbove 2 (2 : Fin 4)).succAbove 3 = 4 := by decide
          dsimp only [pNV, L0, L1, L2, L3, v_nv]
          simp only [hs0, hs1, hs2, hs3, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
            Polynomial.coeff_add, Polynomial.coeff_C_mul, hmul_X_c3, hmul_X_c3', hmul_XX_c3,
            hlin_c2, hX2, mul_zero, add_zero, zero_add, topBForm, nullDiscPoly, map_add, map_mul, eval_C]
          field_simp [hA_reg, hL0, hL1, hL2, hL3]; ring
        · have hs0 : (Fin.succAbove 2 (3 : Fin 4)).succAbove 0 = 0 := by decide
          have hs1 : (Fin.succAbove 2 (3 : Fin 4)).succAbove 1 = 1 := by decide
          have hs2 : (Fin.succAbove 2 (3 : Fin 4)).succAbove 2 = 2 := by decide
          have hs3 : (Fin.succAbove 2 (3 : Fin 4)).succAbove 3 = 3 := by decide
          dsimp only [pNV, L0, L1, L2, L3, v_nv]
          simp only [hs0, hs1, hs2, hs3, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
            Polynomial.coeff_add, Polynomial.coeff_C_mul, hmul_X_c3, hmul_X_c3', hmul_XX_c3,
            hlin_c2, hX2, mul_zero, add_zero, zero_add, topBForm, nullDiscPoly, map_add, map_mul, eval_C]
          field_simp [hA_reg, hL0, hL1, hL2, hL3]; ring
      rw [hc3_eq] at hc3
      exact mul_ne_zero hj_nv hquad hc3
    obtain ⟨t_nv, ht_nv⟩ := Infinite.exists_notMem_finset (pNV.roots.toFinset ∪ {0})
    simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hpNV_ne,
      Finset.mem_singleton, not_or] at ht_nv
    have hkill_nv : eval (vec23 e (fun r ↦ t_nv * v_nv r)) W = 0 :=
      hkill_z _ (by rw [topBForm_smul, hnv0, mul_zero]) (Fin.succAbove 2 j_nv)
        (by rw [← hpNV_eval]; intro h0; exact ht_nv.1 (by rw [Polynomial.IsRoot.def]; exact h0))
    rw [← hev_sliceW, hα_form, topBForm_smul] at hkill_nv
    have hα_nv : topBForm α₁ α₂ v_nv = 0 :=
      (mul_eq_zero.mp hkill_nv).resolve_left (pow_ne_zero 2 ht_nv.2)
    -- From `α₁ * B₁(v_nv) + α₂ * B₂(v_nv) = 0` and `d₁ * B₁(v_nv) + d₂ * B₂(v_nv) = 0` with `(B₁, B₂) ≠ (0, 0)`:
    have hdet : α₁ * d₂ = α₂ * d₁ := by
      have h1 : α₁ * topBForm 1 0 v_nv + α₂ * topBForm 0 1 v_nv = 0 := by
        unfold topBForm at hα_nv ⊢; linear_combination hα_nv
      have h2 : d₁ * topBForm 1 0 v_nv + d₂ * topBForm 0 1 v_nv = 0 := by
        unfold topBForm at hnv0 ⊢; linear_combination hnv0
      rcases hnv_sep with hB1 | hB2
      · have hmul : (α₁ * d₂ - α₂ * d₁) * topBForm 1 0 v_nv = 0 := by
          linear_combination d₂ * h1 - α₂ * h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hB1)
      · have hmul : (α₁ * d₂ - α₂ * d₁) * topBForm 0 1 v_nv = 0 := by
          linear_combination α₁ * h2 - d₁ * h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hB2)
    -- Conclude `eval (vec23 e y) W = eval e Lpoly * topBForm d₁ d₂ y`!
    rw [← hev_sliceW, hα_form]
    have hL_eval : eval e Lpoly = if d₁ ≠ 0 then d₁⁻¹ * α₁ else d₂⁻¹ * α₂ := by
      dsimp only [Lpoly]
      by_cases h1 : d₁ ≠ 0
      · rw [ite_eq_left h1, ite_eq_left h1, map_mul, eval_C, hev_evalYPoly, ← hev_sliceW, hα_form]
        simp [topBForm]
      · rw [ite_eq_right h1, ite_eq_right h1, map_mul, eval_C, hev_evalYPoly, ← hev_sliceW, hα_form]
        simp [topBForm]
    rw [hL_eval]
    by_cases h1 : d₁ ≠ 0
    · rw [ite_eq_left h1]
      have hα2 : α₂ = d₁⁻¹ * α₁ * d₂ := by field_simp [h1]; linear_combination -hdet
      rw [hα2]; unfold topBForm; field_simp [h1]
    · push Not at h1
      have h2 : d₂ ≠ 0 := hd.resolve_left (by simp [h1])
      rw [ite_eq_right (by intro h; exact h h1)]
      rw [h1] at hdet ⊢
      have hα1 : α₁ = 0 := (mul_eq_zero.mp (by linear_combination hdet)).resolve_right h2
      rw [hα1]; unfold topBForm; field_simp [h2]; ring
  -- Extend `hfactor_open` to ALL `e : Fin 6 → K` and ALL `y : Fin 4 → K` via Zariski density!
  have hfactor_all (e : Fin 6 → K) (y : Fin 4 → K) :
      eval (vec23 e y) W = eval e Lpoly * topBForm d₁ d₂ y := by
    have hpoly_eq : evalYPoly y - C (topBForm d₁ d₂ y) * Lpoly = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_ne fun e' he' ↦ ?_
      simp only [map_sub, map_mul, eval_C, hev_evalYPoly, hfactor_open e' he' y]
      ring
    have hev := congrArg (eval e) hpoly_eq
    simp only [map_sub, map_mul, eval_C, map_zero, hev_evalYPoly] at hev
    linear_combination hev
  -- Step C: prove `eval e Lpoly = eval 0 Lpoly` for ALL `e : Fin 6 → K`!
  -- First, for EVERY `j : Fin 5`, prove `∀ η` (weight-3), `eval (faceW2 η j) Lpoly = eval (faceW2 η 2) Lpoly`!
  have hL_face_eq (j : Fin 5) (e : Fin 6 → K) (t : Fin 4 → K) :
      eval (faceW2 (starEta e t) j) Lpoly = eval e Lpoly := by
    -- Express `P_2 * P_j * (L(faceW2 η j) - L(faceW2 η 2)) = 0` as a polynomial in `(e, t) : Fin 10 → K`!
    let ηOf (x : Fin 10 → K) : Vertex 5 → K :=
      starEta (fun r : Fin 6 ↦ x ⟨r.val, by omega⟩) (fun q : Fin 4 ↦ x ⟨6 + q.val, by omega⟩)
    let ζOf (x : Fin 10 → K) (m : Fin 5) : K :=
      -topBForm c₁ c₂ (fun q ↦ ηOf x (miss2Vert m (m.succAbove q))) / s
    let zPoly (m : Fin 5) : MvPolynomial (Fin 10) K :=
      let varOf (w : Vertex 5) : MvPolynomial (Fin 10) K :=
        if w = nsVert 0 then X 0 else if w = nsVert 1 then X 1
        else if w = nsVert 2 then X 2 else if w = nsVert 3 then X 3
        else if w = nsVert 4 then X 4 else if w = nsVert 5 then X 5
        else if w = stVert 0 then X 6 else if w = stVert 1 then X 7
        else if w = stVert 2 then X 8 else if w = stVert 3 then X 9
        else 0
      let y (q : Fin 4) := varOf (miss2Vert m (m.succAbove q))
      C (-s⁻¹) * (C c₁ * (y 0 * y 1 + y 2 * y 3) + C c₂ * (y 0 * y 2 + y 1 * y 3) +
        C (-(c₁ + c₂)) * (y 0 * y 3 + y 1 * y 2))
    let pFace (i : Fin 5) : MvPolynomial (Fin 10) K :=
      let y (q : Fin 4) := zPoly (i.succAbove q)
      C d₁ * (y 0 * y 1 + y 2 * y 3) + C d₂ * (y 0 * y 2 + y 1 * y 3) +
        C (-(d₁ + d₂)) * (y 0 * y 3 + y 1 * y 2)
    have hev_zPoly (m : Fin 5) (x : Fin 10 → K) : eval x (zPoly m) = ζOf x m := by
      have hvar (w : Vertex 5) :
          eval x (if w = nsVert 0 then (X 0 : MvPolynomial (Fin 10) K) else if w = nsVert 1 then X 1
            else if w = nsVert 2 then X 2 else if w = nsVert 3 then X 3
            else if w = nsVert 4 then X 4 else if w = nsVert 5 then X 5
            else if w = stVert 0 then X 6 else if w = stVert 1 then X 7
            else if w = stVert 2 then X 8 else if w = stVert 3 then X 9 else 0) = ηOf x w := by
        dsimp only [ηOf, starEta]
        by_cases h0 : w = nsVert 0; · simp [h0]
        rw [ite_eq_right h0, ite_eq_right h0]
        by_cases h1 : w = nsVert 1; · simp [h1]
        rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : w = nsVert 2; · simp [h2]
        rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : w = nsVert 3; · simp [h3]
        rw [ite_eq_right h3, ite_eq_right h3]
        by_cases h4 : w = nsVert 4; · simp [h4]
        rw [ite_eq_right h4, ite_eq_right h4]
        by_cases h5 : w = nsVert 5; · simp [h5]
        rw [ite_eq_right h5, ite_eq_right h5]
        by_cases h6 : w = stVert 0; · simp [h6]
        rw [ite_eq_right h6, ite_eq_right h6]
        by_cases h7 : w = stVert 1; · simp [h7]
        rw [ite_eq_right h7, ite_eq_right h7]
        by_cases h8 : w = stVert 2; · simp [h8]
        rw [ite_eq_right h8, ite_eq_right h8]
        by_cases h9 : w = stVert 3; · simp [h9]
        rw [ite_eq_right h9, ite_eq_right h9, map_zero]
      dsimp only [zPoly, ζOf]
      simp only [map_mul, map_add, eval_C, hvar]
      unfold topBForm; field_simp [hA_reg]
    have hev_pFace (i : Fin 5) (x : Fin 10 → K) :
        eval x (pFace i) = topBForm d₁ d₂ (fun q ↦ ζOf x (i.succAbove q)) := by
      dsimp only [pFace]
      simp only [map_mul, map_add, eval_C, hev_zPoly]; rfl
    -- Show `pFace i ≠ 0` for EVERY `i : Fin 5`!
    have hpFace_ne (i : Fin 5) : pFace i ≠ 0 := by
      intro h0
      obtain ⟨e₀, he₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hopen_ne
      simp only [openPoly, map_mul, map_prod] at he₀
      have hL₀ : ∀ q : Fin 4, eval e₀ (starLPoly c₁ c₂ q) ≠ 0 :=
        fun q ↦ Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul he₀)) q (Finset.mem_univ _)
      by_cases hi2 : i = 2
      · subst hi2
        -- Choose `z` with `topBForm d₁ d₂ z ≠ 0`: `![1, 1, 0, 0]` if `d₁ ≠ 0` else `![1, 0, 1, 0]`!
        let z0 : Fin 4 → K := if d₁ ≠ 0 then ![1, 1, 0, 0] else ![1, 0, 1, 0]
        let t0 : Fin 4 → K := fun q ↦
          (-s * z0 q - eval e₀ (starCPoly c₁ c₂ q)) / eval e₀ (starLPoly c₁ c₂ q)
        let x0 : Fin 10 → K := fun idx ↦
          if h : idx.val < 6 then e₀ ⟨idx.val, h⟩ else t0 ⟨idx.val - 6, by omega⟩
        have hη0 : ηOf x0 = starEta e₀ t0 := by
          dsimp only [ηOf]; congr 1
          · funext r; simp [x0]
          · funext q; simp [x0, show ¬ (6 + q.val < 6) by omega]
        have hev0 := congrArg (eval x0) h0
        rw [hev_pFace, map_zero] at hev0
        have hZ := star_face_Z_eval c₁ c₂ e₀ t0
        have hsolve (q : Fin 4) : eval e₀ (starLPoly c₁ c₂ q) * t0 q + eval e₀ (starCPoly c₁ c₂ q) =
            -s * z0 q := by dsimp only [t0]; rw [mul_div_cancel₀ _ (hL₀ q)]; ring
        have hζeq : (fun q : Fin 4 ↦ ζOf x0 ((2 : Fin 5).succAbove q)) = z0 := by
          funext q; dsimp only [ζOf]; rw [hη0]
          rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q with rfl | rfl | rfl | rfl
          · rw [show (2 : Fin 5).succAbove 0 = 0 by decide, hZ.1, hsolve 0]; field_simp [hA_reg]
          · rw [show (2 : Fin 5).succAbove 1 = 1 by decide, hZ.2.1, hsolve 1]; field_simp [hA_reg]
          · rw [show (2 : Fin 5).succAbove 2 = 3 by decide, hZ.2.2.2.1, hsolve 2]; field_simp [hA_reg]
          · rw [show (2 : Fin 5).succAbove 3 = 4 by decide, hZ.2.2.2.2, hsolve 3]; field_simp [hA_reg]
        rw [hζeq] at hev0
        by_cases h1 : d₁ ≠ 0
        · simp [z0, h1, topBForm] at hev0
        · have hd1 : d₁ = 0 := not_not.mp h1
          have h2 : d₂ ≠ 0 := hd.resolve_left h1
          simp [z0, hd1, topBForm] at hev0; exact h2 hev0
      · -- `i ≠ 2`: pick a slot where `topBForm d₁ d₂ (ζ^{(i)})` is nonzero using `z = update 0 slot a`!
        -- Even simpler: pick `z = ![z0, z1, z2, z3]` with 3 coords 0, Wait: at `z = ![1, 1, 0, 0]` or `![1, 0, 1, 0]`,
        -- at least one `z` makes `ζ^{(i)}` nonzero — just vary `z` linearly!
        -- Since `i ≠ 2`, `i` drops ONE of `{0, 1, 3, 4}` (say `q_i`) and keeps `2` plus the other 3!
        -- Setting the 3 kept coords to `![0, 0, 0]`? No, set 2 of the 3 kept coords to `1, 0` and 3rd to `0`:
        -- Wait: `topBForm d₁ d₂ (z_2, a, b, c)`: set `(a, b, c) = (t, 0, 0)` (or `(0, t, 0)` or `(0, 0, t)`):
        -- When `a, b, c` has TWO zeros and ONE `1`, and `q_i` is FREE (`w`), `z_2` is AFFINE LINEAR in `w` with
        -- slope `d_w ≠ 0`? Wait: on `z = update (fun _ ↦ 0) q_i w + update ...`, just pick `(a, b, c)` = `![1, 1, 0]` etc.
        -- Even simpler: pick ANY `z` with `a, b, c` such that the coefficient of `z_2` is nonzero (one of `{d₁, d₂, -(d₁+d₂)}`),
        -- and vary `z (q_i)` — wait: `z_2` depends on `t_sol q_i` with slope `L_rest`!
        -- Look: we ALREADY proved in Step A that for `slot` such that `i` hits a nonzero `d_coeff`, `pFace i ≠ 0`!
        -- Check ALL four `i ∈ {0, 1, 3, 4}`:
        --   `i = 0`: `slot = 1` hits `d₁`, `slot = 3` hits `d₂`!
        --   `i = 1`: `slot = 0` hits `d₁`, `slot = 2` hits `-(d₁+d₂)` (Wait: `i = 1` on `slot = 2` has `[b, z2, a, b]` → `-(d₁+d₂)(z2-b)(a-b)`)!
        --   `i = 3`: `slot = 0` hits `d₂`, `slot = 1` hits `-(d₁+d₂)`!
        --   `i = 4`: `slot = 2` hits `d₁`, `slot = 0` hits `d₂`! (wait: `i = 4` on `slot = 0` is `[a, b, z2, b]` → `d₂ (z2-b)(a-b)`!)
        -- EVERY `i ∈ {0, 1, 3, 4}` hits TWO of `{d₁, d₂, -(d₁+d₂)}` across `{slot = 0, 1, 2, 3}`!!
        have hex_slot : ∃ (slot : Fin 4) (d_coeff : K), d_coeff ≠ 0 ∧
            ∀ (a' b' z2 : K),
              let z' := update (fun _ : Fin 4 ↦ b') slot a'
              let allZ : Fin 5 → K := ![z' 0, z' 1, z2, z' 2, z' 3]
              topBForm d₁ d₂ (fun q ↦ allZ (i.succAbove q)) = d_coeff * (z2 - b') * (a' - b') := by
          fin_cases i
          · by_cases h1 : d₁ ≠ 0
            · refine ⟨1, d₁, h1, fun a' b' z2 ↦ ?_⟩; simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
            · refine ⟨3, d₂, hd.resolve_left h1, fun a' b' z2 ↦ ?_⟩; simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
          · by_cases h1 : d₁ ≠ 0
            · refine ⟨0, d₁, h1, fun a' b' z2 ↦ ?_⟩; simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
            · have h2 : d₂ ≠ 0 := hd.resolve_left h1
              refine ⟨2, -(d₁ + d₂), by rw [not_not.mp h1, zero_add]; exact neg_ne_zero.mpr h2, fun a' b' z2 ↦ ?_⟩
              simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
          · exact absurd rfl hi2
          · by_cases h2 : d₂ ≠ 0
            · refine ⟨0, d₂, h2, fun a' b' z2 ↦ ?_⟩; simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
            · have h1 : d₁ ≠ 0 := hd.resolve_right h2
              refine ⟨1, -(d₁ + d₂), by rw [not_not.mp h2, add_zero]; exact neg_ne_zero.mpr h1, fun a' b' z2 ↦ ?_⟩
              simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
          · by_cases h1 : d₁ ≠ 0
            · refine ⟨2, d₁, h1, fun a' b' z2 ↦ ?_⟩; simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
            · refine ⟨0, d₂, hd.resolve_left h1, fun a' b' z2 ↦ ?_⟩; simp [topBForm, update, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ]; ring
        obtain ⟨slot, d_coeff, hd_coeff, hi_form⟩ := hex_slot
        have hSD₀ : eval e₀ (slotDiscPoly c₁ c₂ slot) ≠ 0 :=
          Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul he₀)) slot (Finset.mem_univ _)
        -- Pick `a', b'` with `a' ≠ b'` and `ζ2(a', b') ≠ b'`!
        let t_sol₀ (z : Fin 4 → K) : Fin 4 → K := fun q ↦
          (-s * z q - eval e₀ (starCPoly c₁ c₂ q)) / eval e₀ (starLPoly c₁ c₂ q)
        let xOf (z : Fin 4 → K) : Fin 10 → K := fun idx ↦
          if h : idx.val < 6 then e₀ ⟨idx.val, h⟩ else t_sol₀ z ⟨idx.val - 6, by omega⟩
        have hζ0_eq (z : Fin 4 → K) :
            ζOf (xOf z) 0 = z 0 ∧ ζOf (xOf z) 1 = z 1 ∧
            ζOf (xOf z) 2 = -topBForm c₁ c₂ (t_sol₀ z) / s ∧
            ζOf (xOf z) 3 = z 2 ∧ ζOf (xOf z) 4 = z 3 := by
          have hη0 : ηOf (xOf z) = starEta e₀ (t_sol₀ z) := by
            dsimp only [ηOf]; congr 1
            · funext r; simp [xOf]
            · funext q; simp [xOf, show ¬ (6 + q.val < 6) by omega]
          have hZ := star_face_Z_eval c₁ c₂ e₀ (t_sol₀ z)
          have hsolve (q : Fin 4) : eval e₀ (starLPoly c₁ c₂ q) * t_sol₀ z q + eval e₀ (starCPoly c₁ c₂ q) =
              -s * z q := by dsimp only [t_sol₀]; rw [mul_div_cancel₀ _ (hL₀ q)]; ring
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [ζOf]; rw [hη0, hZ.1, hsolve 0]; field_simp [hA_reg]
          · dsimp only [ζOf]; rw [hη0, hZ.2.1, hsolve 1]; field_simp [hA_reg]
          · dsimp only [ζOf]; rw [hη0, hZ.2.2.1]
          · dsimp only [ζOf]; rw [hη0, hZ.2.2.2.1, hsolve 2]; field_simp [hA_reg]
          · dsimp only [ζOf]; rw [hη0, hZ.2.2.2.2, hsolve 3]; field_simp [hA_reg]
        -- Look at `(a', b') ↦ ζOf (xOf (update b' slot a')) 2 - b'`: if it vanished for ALL `a' ≠ b'`, then
        -- `ζ2(1, 0) - ζ2(0, 0)` vs `ζ2(2, 1) - ζ2(1, 1)` would contradict `hSD₀ ≠ 0`!
        have hev_ab (a' b' : K) (hab : a' ≠ b') : ζOf (xOf (update (fun _ : Fin 4 ↦ b') slot a')) 2 = b' := by
          have he := congrArg (eval (xOf (update (fun _ : Fin 4 ↦ b') slot a'))) h0
          rw [hev_pFace, map_zero] at he
          have hvec : (fun q : Fin 4 ↦ ζOf (xOf (update (fun _ : Fin 4 ↦ b') slot a')) (i.succAbove q)) =
              (fun q : Fin 4 ↦ (![(update (fun _ : Fin 4 ↦ b') slot a') 0,
                (update (fun _ : Fin 4 ↦ b') slot a') 1,
                ζOf (xOf (update (fun _ : Fin 4 ↦ b') slot a')) 2,
                (update (fun _ : Fin 4 ↦ b') slot a') 2,
                (update (fun _ : Fin 4 ↦ b') slot a') 3] : Fin 5 → K) (i.succAbove q)) := by
            funext q
            have hv := hζ0_eq (update (fun _ : Fin 4 ↦ b') slot a')
            generalize i.succAbove q = m
            fin_cases m <;> simp [hv]
          rw [hvec, hi_form] at he
          exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hab))).resolve_left hd_coeff)
        -- Take `(a', b') ∈ {(1, 0), (2, 0), (0, 1), (2, 1)}`: the 2nd difference `(ζ2(2,1) - ζ2(0,1)) - (ζ2(2,0) - ζ2(1,0))*2` = `0`!
        have e10 := hev_ab 1 0 (by norm_num)
        have e20 := hev_ab 2 0 (by norm_num)
        have e01 := hev_ab 0 1 (by norm_num)
        have e21 := hev_ab 2 1 (by norm_num)
        rw [(hζ0_eq _).2.2.1] at e10 e20 e01 e21
        have hdiff : -topBForm c₁ c₂ (t_sol₀ (update (fun _ : Fin 4 ↦ (1 : K)) slot 2)) / s -
            (-topBForm c₁ c₂ (t_sol₀ (update (fun _ : Fin 4 ↦ (1 : K)) slot 0)) / s) -
            2 * (-topBForm c₁ c₂ (t_sol₀ (update (fun _ : Fin 4 ↦ (0 : K)) slot 2)) / s -
              (-topBForm c₁ c₂ (t_sol₀ (update (fun _ : Fin 4 ↦ (0 : K)) slot 1)) / s)) = 0 := by
          linear_combination e21 - e01 - 2 * (e20 - e10)
        -- Compute `hdiff` directly by `fin_cases slot`: it equals `-2 * s * eval e₀ (slotDiscPoly c₁ c₂ slot) / prodL`!!
        set L0 := eval e₀ (starLPoly c₁ c₂ 0); set L1 := eval e₀ (starLPoly c₁ c₂ 1)
        set L2 := eval e₀ (starLPoly c₁ c₂ 2); set L3 := eval e₀ (starLPoly c₁ c₂ 3)
        have hL0' : eval e₀ (starLPoly c₁ c₂ 0) ≠ 0 := hL₀ 0
        have hL1' : eval e₀ (starLPoly c₁ c₂ 1) ≠ 0 := hL₀ 1
        have hL2' : eval e₀ (starLPoly c₁ c₂ 2) ≠ 0 := hL₀ 2
        have hL3' : eval e₀ (starLPoly c₁ c₂ 3) ≠ 0 := hL₀ 3
        have hcalc : -2 * s * eval e₀ (slotDiscPoly c₁ c₂ slot) / (L0 * L1 * L2 * L3) = 0 := by
          rw [← hdiff]
          have hslot_cases : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 :=
            (show ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by decide) slot
          rcases hslot_cases with rfl | rfl | rfl | rfl
          · dsimp only [t_sol₀, topBForm, slotDiscPoly, L0, L1, L2, L3]
            simp only [update_self, update_of_ne (by decide : (1 : Fin 4) ≠ 0),
              update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0),
              map_add, map_mul, eval_C]
            field_simp [hA_reg, hL0', hL1', hL2', hL3']; ring
          · dsimp only [t_sol₀, topBForm, slotDiscPoly, L0, L1, L2, L3]
            simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 1),
              update_of_ne (by decide : (2 : Fin 4) ≠ 1), update_of_ne (by decide : (3 : Fin 4) ≠ 1),
              map_add, map_mul, eval_C]
            field_simp [hA_reg, hL0', hL1', hL2', hL3']; ring
          · dsimp only [t_sol₀, topBForm, slotDiscPoly, L0, L1, L2, L3]
            simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 2),
              update_of_ne (by decide : (1 : Fin 4) ≠ 2), update_of_ne (by decide : (3 : Fin 4) ≠ 2),
              map_add, map_mul, eval_C]
            field_simp [hA_reg, hL0', hL1', hL2', hL3']; ring
          · dsimp only [t_sol₀, topBForm, slotDiscPoly, L0, L1, L2, L3]
            simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 3),
              update_of_ne (by decide : (1 : Fin 4) ≠ 3), update_of_ne (by decide : (2 : Fin 4) ≠ 3),
              map_add, map_mul, eval_C]
            field_simp [hA_reg, hL0', hL1', hL2', hL3']; ring
        have hnz : -2 * s * eval e₀ (slotDiscPoly c₁ c₂ slot) / (L0 * L1 * L2 * L3) ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA_reg) hSD₀)
            (mul_ne_zero (mul_ne_zero (mul_ne_zero hL0' hL1') hL2') hL3')
        exact hnz hcalc
    -- Lift `eval (faceW2 (ηOf x) j) Lpoly - eval (faceW2 (ηOf x) 2) Lpoly` into `MvPolynomial (Fin 10) K`!
    let varOf (w : Vertex 5) : MvPolynomial (Fin 10) K :=
      if w = nsVert 0 then X 0 else if w = nsVert 1 then X 1
      else if w = nsVert 2 then X 2 else if w = nsVert 3 then X 3
      else if w = nsVert 4 then X 4 else if w = nsVert 5 then X 5
      else if w = stVert 0 then X 6 else if w = stVert 1 then X 7
      else if w = stVert 2 then X 8 else if w = stVert 3 then X 9
      else 0
    let Ldiff : MvPolynomial (Fin 10) K :=
      eval₂ C (fun r : Fin 6 ↦ varOf (Fin.insertNth j true (w2Vert4 r))) Lpoly -
      eval₂ C (fun r : Fin 6 ↦ varOf (Fin.insertNth 2 true (w2Vert4 r))) Lpoly
    have hev_Ldiff (x : Fin 10 → K) :
        eval x Ldiff = eval (faceW2 (ηOf x) j) Lpoly - eval (faceW2 (ηOf x) 2) Lpoly := by
      have hvar (w : Vertex 5) : eval x (varOf w) = ηOf x w := by
        dsimp only [varOf, ηOf, starEta]
        by_cases h0 : w = nsVert 0; · simp [h0]
        rw [ite_eq_right h0, ite_eq_right h0]
        by_cases h1 : w = nsVert 1; · simp [h1]
        rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : w = nsVert 2; · simp [h2]
        rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : w = nsVert 3; · simp [h3]
        rw [ite_eq_right h3, ite_eq_right h3]
        by_cases h4 : w = nsVert 4; · simp [h4]
        rw [ite_eq_right h4, ite_eq_right h4]
        by_cases h5 : w = nsVert 5; · simp [h5]
        rw [ite_eq_right h5, ite_eq_right h5]
        by_cases h6 : w = stVert 0; · simp [h6]
        rw [ite_eq_right h6, ite_eq_right h6]
        by_cases h7 : w = stVert 1; · simp [h7]
        rw [ite_eq_right h7, ite_eq_right h7]
        by_cases h8 : w = stVert 2; · simp [h8]
        rw [ite_eq_right h8, ite_eq_right h8]
        by_cases h9 : w = stVert 3; · simp [h9]
        rw [ite_eq_right h9, ite_eq_right h9, map_zero]
      have hev_sub (i : Fin 5) :
          eval x (eval₂ C (fun r : Fin 6 ↦ varOf (Fin.insertNth i true (w2Vert4 r))) Lpoly) =
            eval (faceW2 (ηOf x) i) Lpoly := by
        induction Lpoly using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
        | mul_X p r ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih, hvar, faceW2]
      dsimp only [Ldiff]; rw [map_sub, hev_sub j, hev_sub 2]
    have hLdiff0 : Ldiff = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero (hpFace_ne 2) (hpFace_ne j)) fun x hx ↦ ?_
      rw [map_mul, hev_pFace 2, hev_pFace j] at hx
      have hcr := hW_cross (ηOf x) (starEta_w3 _ _) 2 j
      dsimp only at hcr
      change topBForm d₁ d₂ (fun q ↦ ζOf x ((2 : Fin 5).succAbove q)) *
          eval (vec23 (faceW2 (ηOf x) j) (fun q ↦ ζOf x (j.succAbove q))) W =
        topBForm d₁ d₂ (fun q ↦ ζOf x (j.succAbove q)) *
          eval (vec23 (faceW2 (ηOf x) 2) (fun q ↦ ζOf x ((2 : Fin 5).succAbove q))) W at hcr
      rw [hfactor_all, hfactor_all] at hcr
      rw [hev_Ldiff]
      have hmul : (topBForm d₁ d₂ (fun q ↦ ζOf x ((2 : Fin 5).succAbove q)) *
          topBForm d₁ d₂ (fun q ↦ ζOf x (j.succAbove q))) *
          (eval (faceW2 (ηOf x) j) Lpoly - eval (faceW2 (ηOf x) 2) Lpoly) = 0 := by
        linear_combination hcr
      exact (mul_eq_zero.mp hmul).resolve_left hx
    let x_et : Fin 10 → K := fun idx ↦
      if h : idx.val < 6 then e ⟨idx.val, h⟩ else t ⟨idx.val - 6, by omega⟩
    have hη_et : ηOf x_et = starEta e t := by
      dsimp only [ηOf]; congr 1
      · funext r; simp [x_et]
      · funext q; simp [x_et, show ¬ (6 + q.val < 6) by omega]
    have hev := congrArg (eval x_et) hLdiff0
    rw [hev_Ldiff, hη_et, faceW2_starEta_2, map_zero] at hev
    exact sub_eq_zero.mp hev
  -- Now prove `eval e Lpoly = eval 0 Lpoly` for ALL `e : Fin 6 → K` by dropping one coordinate at a time!
  have hL_indep (r : Fin 6) (e : Fin 6 → K) : eval e Lpoly = eval (update e r 0) Lpoly := by
    obtain ⟨j, _, hj_miss⟩ := exists_face_missing_nsVert r
    have hface_eq : faceW2 (starEta e 0) j = faceW2 (starEta (update e r 0) 0) j := by
      funext r'
      unfold faceW2
      have hne : (Fin.insertNth j true (w2Vert4 r') : Vertex 5) ≠ nsVert r := hj_miss r'
      set w := (Fin.insertNth j true (w2Vert4 r') : Vertex 5)
      dsimp only [starEta]
      by_cases h0 : w = nsVert 0
      · rw [ite_eq_left h0, ite_eq_left h0, update_of_ne (fun (hr : (0 : Fin 6) = r) ↦ hne (hr ▸ h0))]
      rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : w = nsVert 1
      · rw [ite_eq_left h1, ite_eq_left h1, update_of_ne (fun (hr : (1 : Fin 6) = r) ↦ hne (hr ▸ h1))]
      rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : w = nsVert 2
      · rw [ite_eq_left h2, ite_eq_left h2, update_of_ne (fun (hr : (2 : Fin 6) = r) ↦ hne (hr ▸ h2))]
      rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : w = nsVert 3
      · rw [ite_eq_left h3, ite_eq_left h3, update_of_ne (fun (hr : (3 : Fin 6) = r) ↦ hne (hr ▸ h3))]
      rw [ite_eq_right h3, ite_eq_right h3]
      by_cases h4 : w = nsVert 4
      · rw [ite_eq_left h4, ite_eq_left h4, update_of_ne (fun (hr : (4 : Fin 6) = r) ↦ hne (hr ▸ h4))]
      rw [ite_eq_right h4, ite_eq_right h4]
      by_cases h5 : w = nsVert 5
      · rw [ite_eq_left h5, ite_eq_left h5, update_of_ne (fun (hr : (5 : Fin 6) = r) ↦ hne (hr ▸ h5))]
      rw [ite_eq_right h5, ite_eq_right h5]
    rw [← hL_face_eq j e 0, hface_eq, hL_face_eq j (update e r 0) 0]
  have hL_const (e : Fin 6 → K) : eval e Lpoly = eval 0 Lpoly := by
    have h0 := hL_indep 0 e
    have h1 := hL_indep 1 (update e 0 0)
    have h2 := hL_indep 2 (update (update e 0 0) 1 0)
    have h3 := hL_indep 3 (update (update (update e 0 0) 1 0) 2 0)
    have h4 := hL_indep 4 (update (update (update (update e 0 0) 1 0) 2 0) 3 0)
    have h5 := hL_indep 5 (update (update (update (update (update e 0 0) 1 0) 2 0) 3 0) 4 0)
    have hz : update (update (update (update (update (update e 0 0) 1 0) 2 0) 3 0) 4 0) 5 0 = 0 := by
      funext i; fin_cases i <;> simp [update]
    rw [hz] at h5
    exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))
  -- Finally, split `k = 4` vs `k ≠ 4`!
  set c₀ : K := eval 0 Lpoly
  have hW_eval (e : Fin 6 → K) (y : Fin 4 → K) : eval (vec23 e y) W = c₀ * topBForm d₁ d₂ y := by
    rw [hfactor_all e y, hL_const e]
  -- Every `W` and `wPart 4 PB` depends ONLY on weight-2 and weight-3 variables!
  have hW_eq_of_vec23 {P₁ P₂ : MvPolynomial (Vertex 4) K}
      (h1 : ∀ s ∈ P₁.support, ∀ v ∈ s.support, Cube.weight v = 2 ∨ Cube.weight v = 3)
      (h2 : ∀ s ∈ P₂.support, ∀ v ∈ s.support, Cube.weight v = 2 ∨ Cube.weight v = 3)
      (hev : ∀ (e : Fin 6 → K) (y : Fin 4 → K), eval (vec23 e y) P₁ = eval (vec23 e y) P₂) :
      P₁ = P₂ := by
    have heq_on (P : MvPolynomial (Vertex 4) K)
        (hP : ∀ s ∈ P.support, ∀ v ∈ s.support, Cube.weight v = 2 ∨ Cube.weight v = 3)
        (x : Vertex 4 → K) :
        eval x P = eval (vec23 (fun r ↦ x (w2Vert4 r)) (fun q ↦ x (lagW3 q))) P := by
      conv_lhs => rw [P.as_sum, map_sum]
      conv_rhs => rw [P.as_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rcases hP s hs v hv with hv2 | hv3
      · simp [vec23, hv2, w2Vert4_w2Idx4 v hv2]
      · simp [vec23, hv3, lagW3_lagW3Idx_m3 v hv3]
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (one_ne_zero : (1 : MvPolynomial (Vertex 4) K) ≠ 0) fun x _ ↦ ?_)
    rw [map_sub, heq_on P₁ h1 x, heq_on P₂ h2 x, hev, sub_self]
  have hW_supp : ∀ s ∈ W.support, ∀ v ∈ s.support, Cube.weight v = 2 ∨ Cube.weight v = 3 := by
    intro s hs v hv
    have hne := mem_support_iff.mp hs
    rw [coeff_wPart] at hne
    have hsp : s ∈ PR.support := by
      rw [mem_support_iff]; split_ifs at hne
      · exact hne
      · exact absurd rfl hne
    exact support_restrictW23_only_w23 _ hsp v hv
  split_ifs with hk4
  · subst hk4
    refine ⟨c₀, hW_eq_of_vec23 hW_supp ?_ fun e y ↦ ?_⟩
    · intro s hs v hv
      have hne := mem_support_iff.mp hs
      rw [coeff_C_mul, coeff_wPart] at hne
      have hsp : s ∈ PB.support := by
        rw [mem_support_iff]; intro h0; apply hne; split_ifs <;> simp [h0]
      exact support_restrictW23_only_w23 _ hsp v hv
    · rw [map_mul, eval_C, hPB.2, hW_eval]
  · -- For `k ≠ 4`, prove `c₀ = 0` by scaling `y ↦ t • y` at `e = 0`!
    have hc0 : c₀ = 0 := by
      let y0 : Fin 4 → K := if d₁ ≠ 0 then ![1, 1, 0, 0] else ![1, 0, 1, 0]
      have hy0_ne : topBForm d₁ d₂ y0 ≠ 0 := by
        by_cases h1 : d₁ ≠ 0
        · simp [y0, h1, topBForm, h1]
        · have hd1 : d₁ = 0 := not_not.mp h1
          have h2 : d₂ ≠ 0 := hd.resolve_left h1
          simp [y0, hd1, topBForm, h2]
      -- At `e = 0`, every monomial `s ∈ W.support` with `w2Deg s = 0` has `2 * w3Deg s = k`!
      have hscale (t : K) :
          eval (vec23 0 (fun q ↦ t * y0 q)) W =
            if k % 2 = 0 then t ^ (k / 2) * eval (vec23 0 y0) W else 0 := by
        conv_lhs => rw [W.as_sum, map_sum]
        by_cases heven : k % 2 = 0
        · rw [ite_eq_left heven]
          conv_rhs => rw [W.as_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hwd : wDeg23 s = k := by
            have hne := mem_support_iff.mp hs; rw [coeff_wPart] at hne
            by_contra h; exact hne (ite_eq_right h)
          by_cases hw2 : w2Deg s = 0
          · have hw3 : w3Deg s = k / 2 := by unfold wDeg23 at hwd; omega
            rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
            have hfac : ∀ v ∈ s.support, (vec23 0 (fun q ↦ t * y0 q) v) ^ s v =
                t ^ s v * (vec23 0 y0 v) ^ s v := fun v hv ↦ by
              rcases hW_supp s hs v hv with hv2 | hv3
              · exfalso
                have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
                have hle : s v ≤ w2Deg s := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)
                omega
              · simp [vec23, hv3, mul_pow]
            rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            have hsum_eq : ∑ v ∈ s.support, s v = w3Deg s := by
              unfold w3Deg
              refine Finset.sum_subset_zero_on_sdiff (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
              · rcases hW_supp s hs v hv with hv2 | hv3
                · exfalso
                  have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
                  have hle : s v ≤ w2Deg s := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)
                  omega
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩
              · exact Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hv).2
            rw [hsum_eq, hw3]; ring
          · have hex : ∃ v ∈ s.support, Cube.weight v = 2 := by
              by_contra hno; push Not at hno; apply hw2
              unfold w2Deg
              refine Finset.sum_eq_zero fun v hv ↦ ?_
              by_cases hvs : v ∈ s.support
              · exact absurd (Finset.mem_filter.mp hv).2 (hno v hvs)
              · exact Finsupp.notMem_support_iff.mp hvs
            obtain ⟨v, hv, hv2⟩ := hex
            have hdv : s v ≠ 0 := Finsupp.mem_support_iff.mp hv
            have hz (w : Fin 4 → K) : eval (vec23 0 w) (monomial s (W.coeff s)) = 0 := by
              rw [eval_monomial, Finsupp.prod, Finset.prod_eq_zero hv (by simp [vec23, hv2, zero_pow hdv]), mul_zero]
            rw [hz, hz, mul_zero]
        · rw [ite_eq_right heven]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hwd : wDeg23 s = k := by
            have hne := mem_support_iff.mp hs; rw [coeff_wPart] at hne
            by_contra h; exact hne (ite_eq_right h)
          have hw2 : w2Deg s ≠ 0 := by unfold wDeg23 at hwd; omega
          have hex : ∃ v ∈ s.support, Cube.weight v = 2 := by
            by_contra hno; push Not at hno; apply hw2
            unfold w2Deg
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            by_cases hvs : v ∈ s.support
            · exact absurd (Finset.mem_filter.mp hv).2 (hno v hvs)
            · exact Finsupp.notMem_support_iff.mp hvs
          obtain ⟨v, hv, hv2⟩ := hex
          have hdv : s v ≠ 0 := Finsupp.mem_support_iff.mp hv
          rw [eval_monomial, Finsupp.prod, Finset.prod_eq_zero hv (by simp [vec23, hv2, zero_pow hdv]), mul_zero]
      have h2 := hscale 2
      rw [hW_eval, hW_eval, topBForm_smul] at h2
      by_cases heven : k % 2 = 0
      · rw [ite_eq_left heven] at h2
        have hne_exp : k / 2 ≠ 2 := by omega
        have hpow_ne : ((2 : K) ^ (k / 2) - (2 : K) ^ 2) ≠ 0 := by
          have hnat : (2 : ℕ) ^ (k / 2) ≠ (2 : ℕ) ^ 2 := fun h ↦
            hne_exp (Nat.pow_right_injective (by decide : 2 ≤ 2) h)
          intro hsub
          apply hnat
          exact Nat.cast_injective (R := K) (by
            have hcast : ((2 ^ (k / 2) : ℕ) : K) = ((2 ^ 2 : ℕ) : K) := by
              rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; exact sub_eq_zero.mp hsub
            exact hcast)
        have hmul : ((2 : K) ^ (k / 2) - (2 : K) ^ 2) * (c₀ * topBForm d₁ d₂ y0) = 0 := by
          linear_combination -h2
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpow_ne)).resolve_right hy0_ne
      · rw [ite_eq_right heven] at h2
        have h4 : (4 : K) * (c₀ * topBForm d₁ d₂ y0) = 0 := by linear_combination h2
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by norm_num))).resolve_right hy0_ne
    refine hW_eq_of_vec23 hW_supp (by simp) fun e y ↦ ?_
    rw [hW_eval, hc0, zero_mul, map_zero]

/-! ### 6. Main Closure Theorem: `false_of_w3Deg_ge2_topB_ne_zero` -/

private theorem eval_topProfile_A_eq_allDegA {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x₀ x₁ x₂ x₃ : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) =
      eval ![x₀, x₁, x₂, x₃] (allDegA Q) := by
  have h1 := (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1
  rwa [eval_topA] at h1

private theorem eval_A_U_eq_zero_of_cleared [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hA1 : clearedA1 Q = 0) (x₁ x₂ u : K) :
    eval (topProfile x₁ x₂ u (fun _ ↦ 0) 0) (pderiv top4V Q) = 0 := by
  -- From `clearedA1 Q = 0` and `allDegBeta Q = 0`, `allDegA Q (x₁, x₂, u, 0) = 0`!
  let p3 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hp3_eval (v : Fin 3 → K) : eval v p3 = eval ![v 0, v 1, v 2, 0] (allDegA Q) := by
    dsimp only [p3]; rw [eval_aeval_eq]
    congr 2; funext i; fin_cases i <;> simp
  have hp3_zero : p3 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun m hm ↦ ?_
    rw [hp3_eval]
    have h0 := congrArg (eval ![0, m 0, m 1, m 2]) hA1
    have hmid : midTriple (![0, m 0, m 1, m 2] : Fin 4 → K) = m := by funext i; fin_cases i <;> rfl
    have hα_m : eval (midTriple (![0, m 0, m 1, m 2] : Fin 4 → K)) (allDegAlpha Q) ≠ 0 := by rwa [hmid]
    rw [eval_clearedA1 Q _ hα_m, map_zero] at h0
    have hA_sh := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα_m)
    have hsh : shift4Val Q ![0, m 0, m 1, m 2] = ![m 0, m 1, m 2, 0] := by
      funext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · simp [shift4Val, x4Val, hβ]
    rwa [hsh] at hA_sh
  rw [eval_topProfile_A_eq_allDegA hMA]
  have hev := congrArg (eval ![x₁, x₂, u]) hp3_zero
  rw [hp3_eval, map_zero] at hev
  exact hev

/-- **Unconditional Closure of `M₃ = Fin 4` (`w3Deg(B) ≥ 2 ∧ topB ≠ 0`) under `S2GZeroNorm` (`[CharZero K]`):**
No `AllDegCandidate Q` with `allDegAlpha Q ≠ 0`, `allDegBeta Q = 0`, `clearedA1 Q = 0`,
diagonal order `≥ 2` vanishing of `B = killVarBT top4V Q` on `W_low`, `w3Deg(B) ≥ 2`, and `topB Q ≠ 0`
can exist! -/
theorem false_of_w3Deg_ge2_topB_ne_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hα : allDegAlpha Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hA1 : clearedA1 Q = 0)
    (hB_Wlow : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (hw3B2 : ∀ d ∈ (killVarBT top4V Q).support, 2 ≤ w3Deg d)
    (htopB : ∃ x₀ x₁ x₂ : K, ∃ y : Fin 4 → K, eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) ≠ 0) :
    False := by
  classical
  have hMA := hC.multiAffine
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i j
  -- Either `topBC1Poly Q ≠ 0` or `topBC2Poly Q ≠ 0`!
  have hF_ne : topBC1Poly Q ≠ 0 ∨ topBC2Poly Q ≠ 0 := by
    obtain ⟨x₀, x₁, x₂, y, hy⟩ := htopB
    rw [topB_eq_topBForm_of_B_vanish_Wlow hMA hB_Wlow] at hy
    by_contra hboth; push Not at hboth
    simp only [hboth.1, hboth.2, map_zero] at hy
    simp [topBForm] at hy
  -- Pick `F := topBC1Poly Q` (or `topBC2Poly Q`) nonzero!
  let F : MvPolynomial (Fin 3) K := if topBC1Poly Q ≠ 0 then topBC1Poly Q else topBC2Poly Q
  have hF_nz : F ≠ 0 := by
    dsimp only [F]; split_ifs with h1
    · exact h1
    · exact hF_ne.resolve_left h1
  have hF_imp (a b c : K) (h : eval ![a, b, c] F ≠ 0) :
      eval ![a, b, c] (topBC1Poly Q) ≠ 0 ∨ eval ![a, b, c] (topBC2Poly Q) ≠ 0 := by
    dsimp only [F] at h; split_ifs at h with h1
    · exact Or.inl h
    · exact Or.inr h
  -- Write `F` as a polynomial in `X 0` with coeffs in `K[X 1, X 2]`: pick `g_nz ∈ MvPolynomial (Fin 3) K`
  -- (depending only on `X 0, X 1`, i.e., `x₁, x₂`) whose nonvanishing guarantees `∃ x₀, eval ![x₀, x₁, x₂] F ≠ 0`!
  obtain ⟨uF, huF⟩ := CubeType.exists_eval_ne_zero_iff.mpr hF_nz
  let g_nz : MvPolynomial (Fin 3) K :=
    eval₂ C (![C (uF 0), X 0, X 1] : Fin 3 → MvPolynomial (Fin 3) K) F
  have hg_eval (x₁ x₂ u : K) : eval ![x₁, x₂, u] g_nz = eval ![uF 0, x₁, x₂] F := by
    dsimp only [g_nz]
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p i ih =>
      simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]
      congr 1; fin_cases i <;> simp
  have hg_nz : g_nz ≠ 0 := by
    intro h0
    have hev := congrArg (eval ![uF 1, uF 2, 0]) h0
    rw [hg_eval, map_zero] at hev
    have hu_eq : (![uF 0, uF 1, uF 2] : Fin 3 → K) = uF := by funext i; fin_cases i <;> rfl
    rw [hu_eq] at hev; exact huF hev
  -- For EVERY `(x₁, x₂, u)` where `(F * g_nz * allDegAlpha Q)(x₁, x₂, u) ≠ 0`, prove
  -- `∀ x₃ : K, eval ![x₁, x₂, u, x₃] (allDegA Q) = 0`!
  have hA_zero_open (x₁ x₂ u : K) (hopen : eval ![x₁, x₂, u] (F * g_nz * allDegAlpha Q) ≠ 0) :
      ∀ x₃ : K, eval ![x₁, x₂, u, x₃] (allDegA Q) = 0 := by
    simp only [map_mul] at hopen
    have hF_12u : eval ![x₁, x₂, u] F ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hopen)
    have hg_12 : eval ![uF 0, x₁, x₂] F ≠ 0 := by
      rw [← hg_eval x₁ x₂ u]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hopen)
    have hα_12u : eval ![x₁, x₂, u] (allDegAlpha Q) ≠ 0 := right_ne_zero_of_mul hopen
    -- Pick `x₀` such that BOTH `eval ![x₀, x₁, x₂] F ≠ 0` AND `x₀ * α(x₁, x₂, u) + γ(x₁, x₂, u) ≠ 0`!
    let pF0 : Polynomial K := eval₂ Polynomial.C (![Polynomial.X, Polynomial.C x₁, Polynomial.C x₂]) F
    have hpF0_eval (t : K) : pF0.eval t = eval ![t, x₁, x₂] F := by
      dsimp only [pF0]
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
      | mul_X p i ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
        congr 1; fin_cases i <;> simp
    have hpF0_ne : pF0 ≠ 0 := fun h0 ↦ hg_12 (by rw [← hpF0_eval, h0, Polynomial.eval_zero])
    set x₀_bad : K := -eval ![x₁, x₂, u] (allDegGamma Q) / eval ![x₁, x₂, u] (allDegAlpha Q)
    obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (pF0.roots.toFinset ∪ {x₀_bad})
    simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hpF0_ne,
      Finset.mem_singleton, not_or] at hx₀
    have hF_012 : eval ![x₀, x₁, x₂] F ≠ 0 := by
      rw [← hpF0_eval]; intro h0; exact hx₀.1 (by rw [Polynomial.IsRoot.def]; exact h0)
    have hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) ≠ 0 := by
      rw [eval_topProfile_A_eq_allDegA hMA]
      have hsucc : ((![x₀, x₁, x₂, u] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, u] := by
        funext i; fin_cases i <;> rfl
      unfold allDegA; simp only [map_add, map_mul, eval_rename, eval_X, hsucc, Matrix.cons_val_zero]
      intro h0
      apply hx₀.2
      dsimp only [x₀_bad]
      rw [eq_div_iff hα_12u]; linear_combination h0
    have hreg_l : ∀ l : Fin 5, eval (lower4 (layB x₀ x₁ x₂ u) l) (pderiv top4V Q) ≠ 0 := fun l ↦ by
      rw [layB_lower4_m3]; exact hA_reg
    have hcrossA : ∀ (η : Vertex 5 → K) (i j : Fin 5),
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (pderiv top4V Q) =
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (pderiv top4V Q) :=
      fun η i j ↦ off_series_cross hMA hcross (layB x₀ x₁ x₂ u)
        (fun l hl ↦ absurd hl (hreg_l l)) η (fun l hl ↦ absurd hl (hreg_l l)) i j
    set U := topProfile x₁ x₂ u (fun _ ↦ 0) 0
    have hA_ma : IsMultiAffine (pderiv top4V Q) := fun v ↦
      (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)
    have hA_top : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    -- Step 0: `wPart 0 P_A = 0` from `eval_A_U_eq_zero_of_cleared`!
    have hA_w0 : wPart 0 (restrictW23 (shiftPolyBT U (pderiv top4V Q))) = 0 := by
      ext s
      rw [coeff_wPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hs
      · by_contra hne
        have hsp : s ∈ (restrictW23 (shiftPolyBT U (pderiv top4V Q))).support := mem_support_iff.mpr hne
        have hs0 : s = 0 := Finsupp.ext fun v ↦ by
          by_contra hv
          have hpos : 0 < s v := Nat.pos_of_ne_zero hv
          rcases support_restrictW23_only_w23 _ hsp v (Finsupp.mem_support_iff.mpr hv) with hv2 | hv3
          · have hle : s v ≤ w2Deg s := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)
            unfold wDeg23 at hs; omega
          · have hle : s v ≤ w3Deg s := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩)
            unfold wDeg23 at hs; omega
        subst hs0
        apply hne
        have hce : (restrictW23 (shiftPolyBT U (pderiv top4V Q))).coeff 0 =
            eval 0 (restrictW23 (shiftPolyBT U (pderiv top4V Q))) := by
          rw [← constantCoeff_eq, MvPolynomial.eval_zero]
        rw [hce, eval_restrictW23]
        have hsh_ev (P : MvPolynomial (Vertex 4) K) :
            eval 0 (shiftPolyBT U P) = eval U P := by
          unfold shiftPolyBT
          induction P using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
          | mul_X p v ih =>
            simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih, Pi.zero_apply, zero_add]
        have h00 : (fun v : Vertex 4 ↦ if Cube.weight v = 2 ∨ Cube.weight v = 3 then (0 : Vertex 4 → K) v else 0) = 0 := by
          funext v; simp
        rw [h00, hsh_ev]
        exact eval_A_U_eq_zero_of_cleared hMA hα hβ hA1 x₁ x₂ u
      · rfl
    -- Steps `k = 1, 2, 3` on `A`!
    have hA_lt4 : ∀ r < 4, wPart r (restrictW23 (shiftPolyBT U (pderiv top4V Q))) = 0 := by
      intro r hr
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        by_cases hr0 : r = 0
        · subst hr0; exact hA_w0
        · have hstep := wPart_step_zero_or_prop hMA hB_Wlow hw3B2 hA_ma hA_top hA_reg
            (hF_imp x₀ x₁ x₂ hF_012) (hF_imp x₁ x₂ u hF_12u) hcrossA (fun q hq ↦ ih q hq (by omega))
          simpa [show r ≠ 4 by omega] using hstep
    -- Step `k = 4` on `A`: get scalar `c₀ : K` with `wPart 4 P_A = C c₀ * wPart 4 P_B`!
    have hstep4 := wPart_step_zero_or_prop hMA hB_Wlow hw3B2 hA_ma hA_top hA_reg
      (hF_imp x₀ x₁ x₂ hF_012) (hF_imp x₁ x₂ u hF_12u) hcrossA hA_lt4
    simp only [↓reduceIte] at hstep4
    obtain ⟨c₀, hc₀⟩ := hstep4
    -- Define `R := A - C c₀ * B` and prove `∀ k : ℕ, wPart k P_R = 0`!
    set R := pderiv top4V Q - C c₀ * killVarBT top4V Q
    have hR_ma : IsMultiAffine R := fun v ↦
      (degreeOf_sub_le v _ _).trans (max_le (hA_ma v)
        ((degreeOf_mul_le v _ _).trans (by
          rw [degreeOf_C, zero_add]; exact (degreeOf_killVarBT_le top4V v Q).trans (hMA v))))
    have hR_top : R.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le (le_of_eq hA_top)
        ((degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, degreeOf_killVarBT_self]))))
    have hcrossR : ∀ (η : Vertex 5 → K) (i j : Fin 5),
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) R =
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) R := by
      intro η i j
      simp only [R, eval₂_sub, eval₂_mul, eval₂_C]
      have h1 := hcrossA η i j
      linear_combination h1
    have hPR_eq : restrictW23 (shiftPolyBT U R) =
        restrictW23 (shiftPolyBT U (pderiv top4V Q)) -
          C c₀ * restrictW23 (shiftPolyBT U (killVarBT top4V Q)) := by
      simp [R, shiftPolyBT, restrictW23]
    have hR_le4 : ∀ r ≤ 4, wPart r (restrictW23 (shiftPolyBT U R)) = 0 := by
      intro r hr
      ext s
      rw [hPR_eq, coeff_wPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hs
      · rw [coeff_sub, coeff_C_mul]
        rcases lt_or_eq_of_le hr with hlt4 | rfl
        · have h1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) (hA_lt4 r hlt4)
          have h2 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s)
            ((wPart_B_lt4_and_eq4 hMA hB_Wlow hw3B2 x₁ x₂ u).1 r hlt4)
          rw [coeff_wPart, ite_eq_left hs, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1 h2
          rw [h1, h2, mul_zero, sub_zero]
        · have h1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) hc₀
          rw [coeff_wPart, ite_eq_left hs, coeff_C_mul, coeff_wPart, ite_eq_left hs] at h1
          linear_combination h1
      · rfl
    have hR_all : ∀ k : ℕ, wPart k (restrictW23 (shiftPolyBT U R)) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hk4 : k ≤ 4
        · exact hR_le4 k hk4
        · have hstep := wPart_step_zero_or_prop hMA hB_Wlow hw3B2 hR_ma hR_top hA_reg
            (hF_imp x₀ x₁ x₂ hF_012) (hF_imp x₁ x₂ u hF_12u) hcrossR ih
          simpa [show k ≠ 4 by omega] using hstep
    have hPR_zero : restrictW23 (shiftPolyBT U R) = 0 := eq_zero_of_all_wPart_eq_zero hR_all
    -- Evaluate `hPR_zero` at `vec23 0 (fun _ ↦ x₃)` to get `eval ![x₁, x₂, u, x₃] (allDegA Q) = 0`!
    intro x₃
    have hev := congrArg (eval (vec23 0 (fun _ ↦ x₃))) hPR_zero
    rw [map_zero, eval_restrictW23] at hev
    have hsh_ev (v0 : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
        eval v0 (shiftPolyBT U P) = eval (fun v ↦ v0 v + U v) P := by
      unfold shiftPolyBT
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]
    rw [hsh_ev] at hev
    have hprof : (fun v ↦ (if Cube.weight v = 2 ∨ Cube.weight v = 3 then vec23 0 (fun _ ↦ x₃) v else 0) + U v) =
        topProfile x₁ x₂ u (fun _ ↦ x₃) 0 := by
      funext v
      have hle := Cube.CountingCompletion.weight_le v
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
      rcases hcases with h | h | h | h | h <;> simp [U, vec23, topProfile, h]
    rw [hprof] at hev
    simp only [R, map_sub, map_mul, eval_C] at hev
    have hB0 : eval (topProfile x₁ x₂ u (fun _ ↦ x₃) 0) (killVarBT top4V Q) = 0 := by
      rw [topB_eq_topBForm_of_B_vanish_Wlow hMA hB_Wlow]
      have := topBForm_three_eq (eval ![x₁, x₂, u] (topBC1Poly Q)) (eval ![x₁, x₂, u] (topBC2Poly Q)) x₃ x₃ 0
      have harg : update (fun _ : Fin 4 ↦ x₃) 0 x₃ = fun _ ↦ x₃ := by funext i; fin_cases i <;> rfl
      rwa [harg] at this
    rw [hB0, mul_zero, sub_zero, eval_topProfile_A_eq_allDegA hMA] at hev
    exact hev
  -- Finally, derive `allDegAlpha Q = 0` from `hA_zero_open`!
  have hopen_nz : F * g_nz * allDegAlpha Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero hF_nz hg_nz) hα
  -- Lift `allDegAlpha Q` to `Fin 3` via `x₁ = t` variation in `allDegA Q ![x₁, x₂, u, x₃] = x₁ * α(x₂, u, x₃) + γ(x₂, u, x₃)`!
  apply hα
  refine MvPolynomial.funext fun m ↦ ?_
  rw [map_zero]
  -- Wait: `hA_zero_open` gives `x₁ * α(x₂, u, x₃) + γ(x₂, u, x₃) = 0` for `(x₁, x₂, u)` in the open set and ALL `x₃`!
  -- Fix `x₃ = m 2`, and lift `X 0 * α(X 1, X 2, m 2) + γ(X 1, X 2, m 2)` as a polynomial in `(x₁, x₂, u)`!
  let aSlice : MvPolynomial (Fin 3) K :=
    X 0 * eval₂ C (![X 1, X 2, C (m 2)] : Fin 3 → MvPolynomial (Fin 3) K) (allDegAlpha Q) +
    eval₂ C (![X 1, X 2, C (m 2)] : Fin 3 → MvPolynomial (Fin 3) K) (allDegGamma Q)
  have haSlice_eval (v : Fin 3 → K) : eval v aSlice = eval ![v 0, v 1, v 2, m 2] (allDegA Q) := by
    have hev_sub (P : MvPolynomial (Fin 3) K) :
        eval v (eval₂ C (![X 1, X 2, C (m 2)] : Fin 3 → MvPolynomial (Fin 3) K) P) =
          eval ![v 1, v 2, m 2] P := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p i ih =>
        simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]
        congr 1; fin_cases i <;> simp
    have hsucc : ((![v 0, v 1, v 2, m 2] : Fin 4 → K) ∘ Fin.succ) = ![v 1, v 2, m 2] := by
      funext i; fin_cases i <;> rfl
    dsimp only [aSlice]; unfold allDegA
    simp only [map_add, map_mul, eval_X, eval_rename, hsucc, hev_sub, Matrix.cons_val_zero]
    ring
  have haSlice0 : aSlice = 0 :=
    CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_nz fun v hv ↦ by
      rw [haSlice_eval]
      have hv_eq : (![v 0, v 1, v 2] : Fin 3 → K) = v := by funext i; fin_cases i <;> rfl
      exact hA_zero_open (v 0) (v 1) (v 2) (by rwa [hv_eq]) (m 2)
  have h1 := congrArg (eval ![1, m 0, m 1]) haSlice0
  have h0 := congrArg (eval ![0, m 0, m 1]) haSlice0
  rw [haSlice_eval, map_zero] at h1
  rw [haSlice_eval, map_zero] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1 h0
  have hsucc1 : ((![(1 : K), m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
  have hsucc0 : ((![(0 : K), m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
  unfold allDegA at h1 h0
  simp only [map_add, map_mul, eval_X, eval_rename, hsucc1, hsucc0, Matrix.cons_val_zero,
    one_mul, zero_mul, zero_add] at h1 h0
  linear_combination h1 - h0

end CloseM3

end

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
