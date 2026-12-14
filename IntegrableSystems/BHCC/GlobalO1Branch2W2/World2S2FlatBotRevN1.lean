module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2RevDuality

/-!
# World II, Subcase S2, `FlatPropBotPoleVanish`: `REV` Pole-Vanishing & `|N(REV Q)| = 1` Facet Collapse (`World2S2FlatBotRevN1`)

Establishes the exact algebraic consequences of `topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0` on
`GenericPoleTriple Q` for the reversed polynomial `R := complementPoly Q`, both unconditionally
(applying to BOTH `RevS2` and `RevN1`) and specifically inside `HypWorldIIS2FifthFlatPropBotPoleVanishRevN1`:

1. **`revPoleProf` & `eval_revPoleProf_eq_zero_of_flatPropBotPoleVanish`:**
   For EVERY `x : Fin 4 → K` with `eval (midTriple x) (allDegAlpha R) ≠ 0`, EVERY `z : K`, and
   EVERY `y : Fin 4 → K`:
   $$R\bigl(z;\; y;\; (x\; 2)^6;\; (x\; 3)^4;\; \mathrm{x4Val}\; R\; x\bigr) = 0.$$
2. **Weight-1 & Bottom Gradient Vanishing (`eval_revPoleProf_pderiv_w1_eq_zero`,
   `eval_splitProfX_pderiv_singV_eq_zero`):**
   Differentiating in `z` and `y_m` (`m : Fin 4`) immediately forces
   `∂_{bot4V} R = 0` and `∂_{singV m} R = 0` along all of `revPoleProf z y (x 2) (x 3) (x4Val R x)`.
   In particular, in `FlatPropBotPoleVanishRevS2`, the layered gradient `G_R` vanishes identically on
   all four weight-1 vertices (`G_R[W1] = 0`, immediately cutting the S2Z support space from 12,287 to
   at most 147 supports of size `≤ 4`).
3. **Full `{v : v n₀ = true}` Facet Vanishing inside `FlatPropBotPoleVanishRevN1`
   (`eval_revPoleProf_pderiv_bit_true_eq_zero_of_revN1` & dual `eval_topProfile_pderiv_bit_false_eq_zero_of_revN1`):**
   When `splitRegPoly R ≠ 0` and `N(R) = {n₀}`, applying `firstOrder_of_series_cross` at the
   non-layered 5-cube basepoint `revPoleBase z y₅ x₂ x₃` (where all five lower faces solve to the
   exact constant `x4Val R x` and all five upper faces land on `splitProfY R`) with single-vertex
   perturbations `η = Pi.single S 1` proves:
   - For EVERY `v : Vertex 4` with `v n₀ = true` and `v ≠ top4V`,
     `eval (revPoleProf z y (x 2) (x 3) (x4Val R x)) (pderiv v R) = 0` for all `z, y`!
   - Dually for `Q`: at EVERY `GenericPoleTriple Q x₀ x₁ x₂`, EVERY `y : Fin 4 → K`, EVERY `z : K`,
     and EVERY `w : Vertex 4` with `w n₀ = false` and `w ≠ bot4V`:
     `eval (topProfile x₀ x₁ x₂ y z) (pderiv w Q) = 0`!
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
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### 1. Reversed Pole Profile `revPoleProf` & Universal `FlatPropBotPoleVanish` Identity -/

/-- The unique `Fin 4` index of a weight-1 vertex (`singV (singVIdx v) = v` when `weight v = 1`). -/
def singVIdx (v : Vertex 4) : Fin 4 :=
  lagW3Idx (vertexComplement v)

private theorem singV_singVIdx_of_weight_one (v : Vertex 4) (h : Cube.weight v = 1) :
    singV (singVIdx v) = v := by
  revert v h; decide

private theorem singVIdx_singV (m : Fin 4) : singVIdx (singV m) = m := by
  revert m; decide

private theorem weight_singV_rn1 (m : Fin 4) : Cube.weight (singV m) = 1 := by
  revert m; decide

private theorem vertexComplement_singV (m : Fin 4) :
    vertexComplement (singV m) = lagW3 m := by
  revert m; decide

private theorem vertexComplement_lagW3 (m : Fin 4) :
    vertexComplement (lagW3 m) = singV m := by
  revert m; decide

private theorem vertexComplement_involutive_rn1 (v : Vertex 4) :
    vertexComplement (vertexComplement v) = v := by
  revert v; decide

private theorem weight_vertexComplement_rn1 (v : Vertex 4) :
    Cube.weight (vertexComplement v) = 4 - Cube.weight v := by
  revert v; decide

/-- The reversed pole profile on `Vertex 4`: `bot4V ↦ z`, weight-1 `singV m ↦ y m`, weight-2 `↦ x₂`,
weight-3 `↦ x₃`, `top4V ↦ φ`. -/
def revPoleProf (z : K) (y : Fin 4 → K) (x₂ x₃ φ : K) : Vertex 4 → K := fun v ↦
  if Cube.weight v = 0 then z
  else if Cube.weight v = 1 then y (singVIdx v)
  else if Cube.weight v = 2 then x₂
  else if Cube.weight v = 3 then x₃
  else φ

private theorem revPoleProf_comp_vertexComplement (z : K) (y : Fin 4 → K) (x₂ x₃ φ : K) :
    revPoleProf z y x₂ x₃ φ ∘ vertexComplement = topProfile φ x₃ x₂ y z := by
  funext v
  simp only [Function.comp_apply, revPoleProf, topProfile]
  have hwc := weight_vertexComplement_rn1 v
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hwc4 : Cube.weight (vertexComplement v) = 4 := by omega
    simp [h0, hwc4]
  · have hwc3 : Cube.weight (vertexComplement v) = 3 := by omega
    simp [h1, hwc3]
  · have hwc2 : Cube.weight (vertexComplement v) = 2 := by omega
    simp [h2, hwc2]
  · have hwc1 : Cube.weight (vertexComplement v) = 1 := by omega
    have hidx : singVIdx (vertexComplement v) = lagW3Idx v := by
      unfold singVIdx; rw [vertexComplement_involutive_rn1]
    simp [h3, hwc1, hidx]
  · have hwc0 : Cube.weight (vertexComplement v) = 0 := by omega
    simp [h4, hwc0]

private theorem revPoleProf_update_top4V (z : K) (y : Fin 4 → K) (x₂ x₃ φ φ' : K) :
    update (revPoleProf z y x₂ x₃ φ) top4V φ' = revPoleProf z y x₂ x₃ φ' := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp [revPoleProf, show Cube.weight top4V = 4 by decide]
  · rw [update_of_ne hv]
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (by revert v h4; decide)
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [revPoleProf, h]

private theorem revPoleProf_update_singV (z : K) (y : Fin 4 → K) (x₂ x₃ φ : K) (m : Fin 4) (t : K) :
    update (revPoleProf z y x₂ x₃ φ) (singV m) t = revPoleProf z (update y m t) x₂ x₃ φ := by
  funext v
  by_cases hv : v = singV m
  · subst hv; simp [revPoleProf, weight_singV_rn1, singVIdx_singV]
  · rw [update_of_ne hv]
    by_cases h1 : Cube.weight v = 1
    · have hne : singVIdx v ≠ m := fun h ↦ hv (by rw [← singV_singVIdx_of_weight_one v h1, h])
      simp [revPoleProf, h1, update_of_ne hne]
    · simp [revPoleProf, h1]

private theorem revPoleProf_update_bot4V (z : K) (y : Fin 4 → K) (x₂ x₃ φ z' : K) :
    update (revPoleProf z y x₂ x₃ φ) bot4V z' = revPoleProf z' y x₂ x₃ φ := by
  funext v
  by_cases hv : v = bot4V
  · subst hv; simp [revPoleProf, show Cube.weight bot4V = 0 by decide]
  · rw [update_of_ne hv]
    have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hv (by revert v h0; decide)
    simp [revPoleProf, hne0]

/-- **Universal `REV` Pole-Vanishing Identity:**
If `Q` is multiaffine and `topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0` at every
`GenericPoleTriple Q x₀ x₁ x₂`, then `R := complementPoly Q` vanishes identically at
`revPoleProf z y (x 2) (x 3) (x4Val R x)` for every `x` with `α_R(midTriple x) ≠ 0`, every `z : K`,
and every `y : Fin 4 → K`! -/
theorem eval_revPoleProf_eq_zero_of_flatPropBotPoleVanish
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (z : K) (y : Fin 4 → K) :
    eval (revPoleProf z y (x 2) (x 3) (x4Val (complementPoly Q) x)) (complementPoly Q) = 0 := by
  let R := complementPoly Q
  have hrev_mid : midTriple x ∘ Fin.rev = ![x 3, x 2, x 1] := by funext i; fin_cases i <;> rfl
  have hαQ : eval ![x 3, x 2, x 1] (allDegAlpha Q) ≠ 0 := by
    rw [allDegAlpha_complementPoly, eval_rename, hrev_mid] at hαR
    exact hαR
  have hγQ : eval ![x 3, x 2, x 1] (allDegGamma Q) = eval (midTriple x) (allDegBeta R) := by
    rw [allDegBeta_complementPoly, eval_rename, hrev_mid]
  have hαeq : eval ![x 3, x 2, x 1] (allDegAlpha Q) = eval (midTriple x) (allDegAlpha R) := by
    rw [allDegAlpha_complementPoly, eval_rename, hrev_mid]
  set φ : K := x4Val R x
  have hgen : GenericPoleTriple Q φ (x 3) (x 2) := by
    refine ⟨x 1, hαQ, ?_⟩
    rw [hγQ, hαeq]
    dsimp only [φ, x4Val]
    rw [div_mul_cancel₀ _ hαR]
    ring
  obtain ⟨hA0, hB0⟩ := hvan φ (x 3) (x 2) hgen
  show eval (revPoleProf z y (x 2) (x 3) φ) (rename vertexComplement Q) = 0
  rw [eval_rename, revPoleProf_comp_vertexComplement, eval_topProfile_eq hMA, hA0, hB0,
    map_zero, mul_zero, add_zero]

/-- Differentiating `eval_revPoleProf_eq_zero_of_flatPropBotPoleVanish` in `y_m` kills every
weight-1 partial derivative of `R` along `revPoleProf` (and hence along `splitProfX R`)! -/
theorem eval_revPoleProf_pderiv_singV_eq_zero
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (z : K) (y : Fin 4 → K) (m : Fin 4) :
    eval (revPoleProf z y (x 2) (x 3) (x4Val (complementPoly Q) x))
      (pderiv (singV m) (complementPoly Q)) = 0 := by
  let R := complementPoly Q
  have hMAR : IsMultiAffine R := isMultiAffine_complementPoly hMA
  have h0 := eval_revPoleProf_eq_zero_of_flatPropBotPoleVanish hMA hvan hαR z (update y m 0)
  have h1 := eval_revPoleProf_eq_zero_of_flatPropBotPoleVanish hMA hvan hαR z (update y m 1)
  have hlin1 := eval_update_of_degreeOf_le_one (hMAR (singV m))
    (revPoleProf z y (x 2) (x 3) (x4Val R x)) 1
  rw [revPoleProf_update_singV, revPoleProf_update_singV, h1, h0] at hlin1
  linear_combination -hlin1

/-- Differentiating `eval_revPoleProf_eq_zero_of_flatPropBotPoleVanish` in `z` kills `pderiv bot4V R`
along `revPoleProf`! -/
theorem eval_revPoleProf_pderiv_bot4V_eq_zero
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (z : K) (y : Fin 4 → K) :
    eval (revPoleProf z y (x 2) (x 3) (x4Val (complementPoly Q) x))
      (pderiv bot4V (complementPoly Q)) = 0 := by
  let R := complementPoly Q
  have hMAR : IsMultiAffine R := isMultiAffine_complementPoly hMA
  have h0 := eval_revPoleProf_eq_zero_of_flatPropBotPoleVanish hMA hvan hαR 0 y
  have h1 := eval_revPoleProf_eq_zero_of_flatPropBotPoleVanish hMA hvan hαR 1 y
  have hlin1 := eval_update_of_degreeOf_le_one (hMAR bot4V)
    (revPoleProf z y (x 2) (x 3) (x4Val R x)) 1
  rw [revPoleProf_update_bot4V, revPoleProf_update_bot4V, h1, h0] at hlin1
  linear_combination -hlin1

/-- Specialization to `splitProfX (complementPoly Q) x`: every weight-1 partial derivative of `REV Q`
vanishes along the layered lower locus (in particular `G_R[W1] = 0` in `FlatPropBotPoleVanishRevS2`)! -/
theorem eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (m : Fin 4) :
    eval (splitProfX (complementPoly Q) x) (pderiv (singV m) (complementPoly Q)) = 0 := by
  have heq : splitProfX (complementPoly Q) x =
      revPoleProf (x 0) (fun _ ↦ x 1) (x 2) (x 3) (x4Val (complementPoly Q) x) := by
    rw [splitProfX_eq_weightFin5]
    funext v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext h; simp [revPoleProf, hw, h]
  rw [heq]
  exact eval_revPoleProf_pderiv_singV_eq_zero hMA hvan hαR (x 0) (fun _ ↦ x 1) m

/-! ### 2. Full `{v : v n₀ = true}` Facet Vanishing inside `FlatPropBotPoleVanishRevN1` -/

/-- The non-layered 5-cube initial data `(z; y₅; x₂¹⁰; x₃¹⁰)` for `R = complementPoly Q`. -/
def revPoleBase (z : K) (y₅ : Fin 5 → K) (x₂ x₃ : K) : InitialData 4 K := fun M ↦
  if Cube.weight M.1 = 0 then z
  else if Cube.weight M.1 = 1 then
    ∑ k : Fin 5, if M.1 k = true then y₅ k else 0
  else if Cube.weight M.1 = 2 then x₂
  else x₃

private theorem sum_single_true_eq (m : Fin 5) (r : Fin 4) (y₅ : Fin 5 → K) :
    (∑ k : Fin 5, if (Fin.insertNth m false (singV r) : Vertex 5) k = true then y₅ k else 0) =
      y₅ (m.succAbove r) := by
  rw [Finset.sum_eq_single (m.succAbove r)]
  · have ht : (Fin.insertNth m false (singV r) : Vertex 5) (m.succAbove r) = true := by
      revert m r; decide
    rw [if_pos ht]
  · intro k _ hk
    have hf : (Fin.insertNth m false (singV r) : Vertex 5) k = false := by
      revert m r k hk; decide
    rw [hf]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem sum_single_true_up_eq (k : Fin 5) (y₅ : Fin 5 → K) :
    (∑ j : Fin 5, if (Fin.insertNth k true bot4V : Vertex 5) j = true then y₅ j else 0) =
      y₅ k := by
  rw [Finset.sum_eq_single k]
  · have ht : (Fin.insertNth k true bot4V : Vertex 5) k = true := by revert k; decide
    rw [if_pos ht]
  · intro j _ hj
    have hf : (Fin.insertNth k true bot4V : Vertex 5) j = false := by revert k j hj; decide
    rw [hf]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem eq_bot4V_of_weight_zero (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_weight_four (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem weight_le_three_of_ne_top4V (v : Vertex 4) (h : v ≠ top4V) : Cube.weight v ≤ 3 := by
  revert v h; decide

private theorem lagW3_ne_top4V_rn1 (q : Fin 4) : lagW3 q ≠ top4V := by
  revert q; decide

private theorem weight_insertNth_true_lagW3_rn1 (k : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth k true (lagW3 q) : Vertex 5) = 4 := by
  revert k q; decide

private theorem weight_insertNth_true_lt_four_rn1 (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by
  revert k v hv; decide

private theorem lower4_revPoleBase (z : K) (y₅ : Fin 5 → K) (x₂ x₃ : K) (m : Fin 5) :
    lower4 (revPoleBase z y₅ x₂ x₃) m = revPoleProf z (y₅ ∘ m.succAbove) x₂ x₃ 0 := by
  funext v
  unfold lower4 ext0 revPoleBase revPoleProf
  by_cases hv : v = top4V
  · subst hv
    have h4 : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    rw [dite_eq_right h4]
    simp [show Cube.weight top4V = 4 by decide]
  · have hlt : Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 := by revert m v hv; decide
    have hweq : Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by revert m v; decide
    rw [dite_eq_left hlt]
    simp only [hweq]
    have hle : Cube.weight v ≤ 3 := weight_le_three_of_ne_top4V v hv
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · simp [h0]
    · simp only [h1, show ¬ (1 = 0) by omega, ↓reduceIte, Function.comp_apply]
      change (∑ x : Fin 5, if (Fin.insertNth m false v : Vertex 5) x = true then y₅ x else 0) =
        y₅ (m.succAbove (singVIdx v))
      conv_lhs => rw [← singV_singVIdx_of_weight_one v h1]
      exact sum_single_true_eq m (singVIdx v) y₅
    · simp [h2]
    · simp [h3]

private theorem upLimB_revPoleBase_const (z : K) (y₅ : Fin 5 → K) (x₂ x₃ φ : K) (k : Fin 5) :
    upLimB (revPoleBase z y₅ x₂ x₃) (fun _ ↦ φ) k =
      fun v ↦ (![y₅ k, x₂, x₃, φ, 0] : Fin 5 → K) (weightFin5 v) := by
  funext v
  unfold upLimB revPoleBase
  have hweq : Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by revert k v; decide
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hv0 : v = bot4V := eq_bot4V_of_weight_zero v h0
    subst hv0
    have hwf : weightFin5 bot4V = 0 := by decide
    rw [dite_eq_left (by omega), hwf]
    simp only [hweq, h0, show ¬ (0 + 1 = 0) by omega, show (0 + 1 = 1) by omega, ↓reduceIte]
    exact sum_single_true_up_eq k y₅
  · have hwf : weightFin5 v = 1 := Fin.ext h1
    rw [dite_eq_left (by omega), hwf]; simp [hweq, h1]
  · have hwf : weightFin5 v = 2 := Fin.ext h2
    rw [dite_eq_left (by omega), hwf]; simp [hweq, h2]
  · have hwf : weightFin5 v = 3 := Fin.ext h3
    rw [dite_eq_right (by omega), ite_eq_left (by omega), hwf]; simp
  · have hwf : weightFin5 v = 4 := Fin.ext h4
    rw [dite_eq_right (by omega), ite_eq_right (by omega), hwf]; simp

private theorem eval_pderiv_topAt_eq_eval_update {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {U : Vertex 4 → K} (hUtop : U top4V = 0)
    (c : K) {v : Vertex 4} (hv : v ≠ top4V) :
    eval U (pderiv v (topAt c P)) = eval (update U top4V c) (pderiv v P) := by
  have hpd_kill : pderiv v (killVarBT top4V P) = killVarBT top4V (pderiv v P) := by
    ext s
    rw [coeff_pderiv, coeff_killVarBT, coeff_killVarBT, coeff_pderiv]
    have htop : (s + Finsupp.single v 1 : Vertex 4 →₀ ℕ) top4V = s top4V := by
      simp [Finsupp.single_eq_of_ne hv.symm]
    rw [htop]
    split_ifs <;> simp
  have hpd_comm : pderiv v (pderiv top4V P) = pderiv top4V (pderiv v P) := by
    ext s; simp only [coeff_pderiv]
    have hadd : s + Finsupp.single v 1 + Finsupp.single top4V 1 =
        s + Finsupp.single top4V 1 + Finsupp.single v 1 := by abel
    rw [hadd]
    have h1 : (s + Finsupp.single v 1 : Vertex 4 →₀ ℕ) top4V = s top4V := by
      simp [Finsupp.single_eq_of_ne hv.symm]
    have h2 : (s + Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) v = s v := by
      simp [Finsupp.single_eq_of_ne hv]
    rw [h1, h2]; ring
  have hdeg : (pderiv v P).degreeOf top4V ≤ 1 := (pderiv_degreeOf_le_bt v top4V P).trans (hMA top4V)
  have hdecomp := eq_killVarBT_add_X_mul_pderiv hdeg
  have htopAt : pderiv v (topAt c P) = killVarBT top4V (pderiv v P) + C c * pderiv top4V (pderiv v P) := by
    unfold topAt
    rw [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      hpd_kill, hpd_comm]
  rw [htopAt, map_add, map_mul, eval_C]
  conv_rhs => rw [hdecomp]
  rw [map_add, map_mul, eval_X, update_self]
  have hagree (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
      eval (update U top4V c) F = eval U F := by
    refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF (fun w hw ↦ update_of_ne hw c U)
  rw [hagree _ (degreeOf_killVarBT_self top4V _),
    hagree _ (degreeOf_pderiv_self_eq_zero_bt hdeg)]

/-- Pure combinatorial witness for `|N(R)| = 1` facet vanishing: for EVERY `n₀ : Fin 4` and EVERY
`v : Vertex 4` with `v n₀ = true` and `Cube.weight v ∈ {2, 3}`, there exist `m_t, u_hit, u_zero`
such that `S := Fin.insertNth m_t false v` misses both `u_hit` and `u_zero`, `u_hit.succAbove n₀ = m_t`,
and `S (u_zero.succAbove n₀) = true`. -/
private theorem exists_revN1_witness (n₀ : Fin 4) (v : Vertex 4) (hvn₀ : v n₀ = true)
    (hwt : Cube.weight v = 2 ∨ Cube.weight v = 3) :
    ∃ (m_t u_hit u_zero : Fin 5),
      let S : Vertex 5 := Fin.insertNth m_t false v
      S u_hit = false ∧ S u_zero = false ∧
      u_hit.succAbove n₀ = m_t ∧ S (u_zero.succAbove n₀) = true := by
  revert n₀ v hvn₀ hwt; decide

private theorem tauUp_single_of_false {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Vertex 5} {k : Fin 5} (hk : S k = false) (v : Vertex 4)
    (hv : Cube.weight v ≤ 2) :
    tauUp Q b (Pi.single S (1 : K)) k v = 0 := by
  have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 :=
    weight_insertNth_true_lt_four_rn1 k v hv
  unfold tauUp
  rw [ite_eq_left hlt]
  have hne : Fin.insertNth k true v ≠ S := by
    intro heq
    have h1 := congrFun heq k
    simp only [Fin.insertNth_apply_same] at h1
    rw [hk] at h1
    exact Bool.noConfusion h1
  exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne (1 : K)

private theorem lowEta_single_of_true {S : Vertex 5} {m : Fin 5} (hm : S m = true) :
    lowEta (Pi.single S (1 : K)) m = 0 := by
  funext v
  unfold lowEta
  by_cases hv : v = top4V
  · rw [ite_eq_left hv]; rfl
  · rw [ite_eq_right hv]
    have hne : Fin.insertNth m false v ≠ S := by
      intro heq
      have h1 := congrFun heq m
      simp only [Fin.insertNth_apply_same] at h1
      rw [hm] at h1
      exact Bool.noConfusion h1
    exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne (1 : K)

private theorem lowEta_single_insertNth_false {m : Fin 5} {v : Vertex 4} (hv : v ≠ top4V) :
    lowEta (Pi.single (Fin.insertNth m false v : Vertex 5) (1 : K)) m = Pi.single v (1 : K) := by
  funext w
  unfold lowEta
  by_cases hw : w = top4V
  · rw [ite_eq_left hw, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (hw ▸ hv.symm)]
  · rw [ite_eq_right hw]
    by_cases hwv : w = v
    · subst hwv; simp
    · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hwv]
      refine Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) ?_ (1 : K)
      intro heq
      have hrem := congrArg (Fin.removeNth m) heq
      simp only [Fin.removeNth_insertNth] at hrem
      exact hwv hrem

private theorem missCoord_insertNth_true_lagW3 (k : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 q) : Vertex 5) = k.succAbove q := by
  revert k q; decide

private theorem eq_lagW3_of_weight_three_rn1 (v : Vertex 4) (h3 : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by
  revert v h3; decide

/-- **Full `{v : v n₀ = true}` Facet Vanishing inside `FlatPropBotPoleVanishRevN1`:**
If `Q` is an `IsBHCCPoly` in World II with `topA = topB = 0` on `GenericPoleTriple Q`, and
`R := complementPoly Q` has `splitRegPoly R ≠ 0` and `N(R) = {n₀}`, then for EVERY
`x : Fin 4 → K` with `IsSplitRegular R x` and `eval (splitProfY R x) (pderiv (lagW3 n₀) R) ≠ 0`,
EVERY `z : K`, EVERY `y : Fin 4 → K`, and EVERY `v : Vertex 4` with `v n₀ = true` and `v ≠ top4V`:
`eval (revPoleProf z y (x 2) (x 3) (x4Val R x)) (pderiv v R) = 0`! -/
theorem eval_revPoleProf_pderiv_bit_true_eq_zero_of_revN1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular (complementPoly Q) x)
    (hgn0 : eval (splitProfY (complementPoly Q) x) (pderiv (lagW3 n₀) (complementPoly Q)) ≠ 0)
    (z : K) (y : Fin 4 → K) (v : Vertex 4) (hvn₀ : v n₀ = true) (hvtop : v ≠ top4V) :
    eval (revPoleProf z y (x 2) (x 3) (x4Val (complementPoly Q) x))
      (pderiv v (complementPoly Q)) = 0 := by
  let R := complementPoly Q
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hR).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hΔR : allDegDisc R = 0 := by
    unfold allDegDisc at hΔ ⊢
    rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
      allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
    have hcomm : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
      linear_combination hΔ
    rw [hcomm, map_zero]
  have hcrossR : ∀ i l : Fin 5, crossPoly4 (polyFn R) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMAR) hCR.consistent i l
  have hwt_pos : 1 ≤ Cube.weight v := by
    have h0 : Cube.weight v ≠ 0 := by
      intro h0
      have hv0 : v = bot4V := eq_bot4V_of_weight_zero v h0
      rw [hv0] at hvn₀; simp [bot4V] at hvn₀
    omega
  have hwt_le3 : Cube.weight v ≤ 3 := by
    have hle := Cube.CountingCompletion.weight_le v
    have h4 : Cube.weight v ≠ 4 := fun h4 ↦ hvtop (eq_top4V_of_weight_four v h4)
    omega
  by_cases hwt1 : Cube.weight v = 1
  · rw [← singV_singVIdx_of_weight_one v hwt1]
    exact eval_revPoleProf_pderiv_singV_eq_zero hCQ.multiAffine hvan hsr.1 z y (singVIdx v)
  · have hwt23 : Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    obtain ⟨m_t, u_hit, u_zero, hS_hit, hS_zero, hhit_eq, hzero_true⟩ :=
      exists_revN1_witness n₀ v hvn₀ hwt23
    set S : Vertex 5 := Fin.insertNth m_t false v
    set φ : K := x4Val R x
    set φ₂ : K := x5Val R x
    let y5Of (u : Fin 5 → K) : Fin 5 → K := Fin.insertNth m_t (x 1) (fun r : Fin 4 ↦ u r.succ)
    have hy5_comp (u : Fin 5 → K) : y5Of u ∘ m_t.succAbove = fun r : Fin 4 ↦ u r.succ := by
      funext r
      simp only [Function.comp_apply, y5Of, Fin.insertNth_apply_succAbove]
    let y5Poly : Fin 5 → MvPolynomial (Fin 5) K :=
      Fin.insertNth m_t (C (x 1)) (fun r : Fin 4 ↦ X r.succ)
    have eval_y5Poly (u : Fin 5 → K) (k : Fin 5) : eval u (y5Poly k) = y5Of u k := by
      refine Fin.succAboveCases m_t ?_ ?_ k
      · simp [y5Poly, y5Of]
      · intro r; simp [y5Poly, y5Of]
    let profPoly (m : Fin 5) (φ' : K) : Vertex 4 → MvPolynomial (Fin 5) K := fun w ↦
      if Cube.weight w = 0 then X 0
      else if Cube.weight w = 1 then y5Poly (m.succAbove (singVIdx w))
      else if Cube.weight w = 2 then C (x 2)
      else if Cube.weight w = 3 then C (x 3)
      else C φ'
    have eval_profPoly (u : Fin 5 → K) (m : Fin 5) (φ' : K) (F : MvPolynomial (Vertex 4) K) :
        eval u (aeval (profPoly m φ') F) =
          eval (revPoleProf (u 0) (y5Of u ∘ m.succAbove) (x 2) (x 3) φ') F := by
      rw [eval_aeval_eq]
      congr 2; funext w
      dsimp only [profPoly, revPoleProf]
      split_ifs <;> simp [eval_y5Poly]
    let targetP : MvPolynomial (Fin 5) K := aeval (profPoly m_t φ) (pderiv v R)
    let srPoly (k : Fin 5) : MvPolynomial (Fin 5) K :=
      aeval (![C (x 0), y5Poly k, C (x 2), C (x 3)] : Fin 4 → MvPolynomial (Fin 5) K) (splitRegPoly R)
    let gn0Poly : MvPolynomial (Fin 5) K :=
      aeval (![C (x 0), y5Poly u_hit, C (x 2), C (x 3)] : Fin 4 → MvPolynomial (Fin 5) K)
        (clearedGradY R (lagW3 n₀))
    let lowAPoly (m : Fin 5) : MvPolynomial (Fin 5) K := aeval (profPoly m 0) (pderiv top4V R)
    let Gnz : MvPolynomial (Fin 5) K :=
      (∏ m : Fin 5, lowAPoly m) * (∏ k : Fin 5, srPoly k) * gn0Poly
    let u₀ : Fin 5 → K := fun j ↦ if j = 0 then x 0 else x 1
    have hy5_u0 (k : Fin 5) : y5Of u₀ k = x 1 := by
      refine Fin.succAboveCases m_t ?_ ?_ k
      · simp [y5Of]
      · intro r; simp [y5Of, u₀, Fin.succ_ne_zero]
    have hx_eq_vec : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by funext i; fin_cases i <;> rfl
    have hGnz_ne : Gnz ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval u₀) h0
      rw [map_zero] at hev
      dsimp only [Gnz] at hev
      simp only [map_mul, map_prod] at hev
      have hlow_ne : ∀ m : Fin 5, eval u₀ (lowAPoly m) ≠ 0 := fun m ↦ by
        dsimp only [lowAPoly]
        rw [eval_profPoly]
        have hcomp : y5Of u₀ ∘ m.succAbove = fun _ ↦ x 1 := funext fun r ↦ hy5_u0 _
        rw [hcomp]
        have heq : revPoleProf (u₀ 0) (fun _ ↦ x 1) (x 2) (x 3) 0 =
            update (splitProfX R x) top4V 0 := by
          rw [splitProfX_eq_weightFin5]
          funext w
          by_cases hw : w = top4V
          · subst hw; simp [revPoleProf, show Cube.weight top4V = 4 by decide]
          · rw [update_of_ne hw]
            have hle : Cube.weight w ≤ 4 := Cube.CountingCompletion.weight_le w
            have hne4 : Cube.weight w ≠ 4 := fun h4 ↦ hw (eq_top4V_of_weight_four w h4)
            have hcases : Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 := by omega
            rcases hcases with h | h | h | h
            · have hwf : weightFin5 w = 0 := Fin.ext h; simp [revPoleProf, u₀, hwf, h]
            · have hwf : weightFin5 w = 1 := Fin.ext h; simp [revPoleProf, hwf, h]
            · have hwf : weightFin5 w = 2 := Fin.ext h; simp [revPoleProf, hwf, h]
            · have hwf : weightFin5 w = 3 := Fin.ext h; simp [revPoleProf, hwf, h]
        have hupd : eval (update (splitProfX R x) top4V 0) (pderiv top4V R) =
            eval (splitProfX R x) (pderiv top4V R) :=
          eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
            (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)) (fun w hw ↦ update_of_ne hw 0 _)
        rw [heq, hupd, eval_pderiv_top4V_splitProfX hMAR x]
        exact hsr.2.2.1
      have hsr_ne : ∀ k : Fin 5, eval u₀ (srPoly k) ≠ 0 := fun k ↦ by
        dsimp only [srPoly]
        rw [eval_aeval_eq]
        have hfun : (fun i : Fin 4 ↦ eval u₀ (![C (x 0), y5Poly k, C (x 2), C (x 3)] i)) = x := by
          funext i; fin_cases i <;> simp [eval_y5Poly, hy5_u0]
        rw [hfun, eval_splitRegPoly_ne_zero_iff]
        exact hsr
      have hgn_ne : eval u₀ gn0Poly ≠ 0 := by
        dsimp only [gn0Poly]
        rw [eval_aeval_eq]
        have hfun : (fun i : Fin 4 ↦ eval u₀ (![C (x 0), y5Poly u_hit, C (x 2), C (x 3)] i)) = x := by
          funext i; fin_cases i <;> simp [eval_y5Poly, hy5_u0]
        rw [hfun, eval_clearedGradY R (lagW3 n₀) x hsr.1 hsr.2.1]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsr.1) (pow_ne_zero _ hsr.2.1)) hgn0
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_ne m)
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hsr_ne k)) hgn_ne hev
    have htarget0 : targetP = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGnz_ne fun u hu ↦ ?_
      dsimp only [Gnz] at hu
      simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hu
      set b₀ : InitialData 4 K := revPoleBase (u 0) (y5Of u) (x 2) (x 3)
      have hreg_b : ∀ m : Fin 5, eval (lower4 b₀ m) (pderiv top4V R) ≠ 0 := fun m ↦ by
        have h1 := hu.1.1 m (Finset.mem_univ m)
        dsimp only [lowAPoly] at h1
        rw [eval_profPoly] at h1
        rwa [lower4_revPoleBase]
      have hsr_k : ∀ k : Fin 5, IsSplitRegular R ![x 0, y5Of u k, x 2, x 3] := fun k ↦ by
        have h1 := hu.1.2 k (Finset.mem_univ k)
        dsimp only [srPoly] at h1
        rw [eval_aeval_eq] at h1
        have hfun : (fun i : Fin 4 ↦ eval u (![C (x 0), y5Poly k, C (x 2), C (x 3)] i)) =
            ![x 0, y5Of u k, x 2, x 3] := by
          funext i; fin_cases i <;> simp [eval_y5Poly]
        rw [hfun, eval_splitRegPoly_ne_zero_iff] at h1
        exact h1
      have hx4_k : ∀ k : Fin 5, x4Val R ![x 0, y5Of u k, x 2, x 3] = φ := fun k ↦ by
        have hmx : midTriple x = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
        have hmk : midTriple (![x 0, y5Of u k, x 2, x 3] : Fin 4 → K) = ![y5Of u k, x 2, x 3] := by
          funext i; fin_cases i <;> rfl
        have hαk : eval ![y5Of u k, x 2, x 3] (allDegAlpha R) ≠ 0 := by rw [← hmk]; exact (hsr_k k).1
        have hαx : eval ![x 1, x 2, x 3] (allDegAlpha R) ≠ 0 := by rw [← hmx]; exact hsr.1
        have h1 := x4Val_indep_x1_of_wronskian0_zero hW0R (x 0) (x 0) (y5Of u k) (x 1) (x 2) (x 3) hαk hαx
        rwa [hx_eq_vec] at h1
      have hx5_k : ∀ k : Fin 5, x5Val R ![x 0, y5Of u k, x 2, x 3] = φ₂ := fun k ↦ by
        unfold x5Val shift4Val
        rw [hx4_k k]
        unfold x4Val
        have hmid_eq :
            midTriple (![(![x 0, y5Of u k, x 2, x 3] : Fin 4 → K) 1,
              (![x 0, y5Of u k, x 2, x 3] : Fin 4 → K) 2,
              (![x 0, y5Of u k, x 2, x 3] : Fin 4 → K) 3, φ] : Fin 4 → K) =
              midTriple (shift4Val R x) := by
          funext i; fin_cases i <;> rfl
        rw [hmid_eq]; rfl
      have hlow_val : lowVal R b₀ = fun _ ↦ φ := by
        funext m
        unfold lowVal
        rw [lower4_revPoleBase]
        have hR0 := eval_revPoleProf_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine hvan hsr.1
          (u 0) (y5Of u ∘ m.succAbove)
        have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMAR top4V)
        have hev := congrArg (MvPolynomial.eval (revPoleProf (u 0) (y5Of u ∘ m.succAbove) (x 2) (x 3) φ)) hdecomp
        rw [hR0, map_add, map_mul, eval_X] at hev
        have htop_val : revPoleProf (u 0) (y5Of u ∘ m.succAbove) (x 2) (x 3) φ top4V = φ := by
          simp [revPoleProf, show Cube.weight top4V = 4 by decide]
        rw [htop_val] at hev
        have hagree (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
            eval (revPoleProf (u 0) (y5Of u ∘ m.succAbove) (x 2) (x 3) φ) F =
              eval (revPoleProf (u 0) (y5Of u ∘ m.succAbove) (x 2) (x 3) 0) F := by
          refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF (fun w hw ↦ ?_)
          have hne4 : Cube.weight w ≠ 4 := fun h4 ↦ hw (eq_top4V_of_weight_four w h4)
          have hle : Cube.weight w ≤ 4 := Cube.CountingCompletion.weight_le w
          have hcases : Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 := by omega
          rcases hcases with h | h | h | h <;> simp [revPoleProf, h]
        rw [hagree _ (degreeOf_killVarBT_self top4V R),
          hagree _ (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))] at hev
        have hA_ne : eval (revPoleProf (u 0) (y5Of u ∘ m.succAbove) (x 2) (x 3) 0) (pderiv top4V R) ≠ 0 := by
          have := hreg_b m; rwa [lower4_revPoleBase] at this
        rw [div_eq_iff hA_ne]
        linear_combination hev
      have hU_upd (k : Fin 5) :
          update (upLimB b₀ (fun _ ↦ φ) k) top4V φ₂ =
            splitProfY R ![x 0, y5Of u k, x 2, x 3] := by
        rw [upLimB_revPoleBase_const, splitProfY_eq_weightFin5, hx4_k k, hx5_k k]
        funext w
        by_cases hw : w = top4V
        · subst hw; simp [show weightFin5 top4V = 4 by decide]
        · rw [update_of_ne hw]
          have hle : Cube.weight w ≤ 4 := Cube.CountingCompletion.weight_le w
          have hne4 : Cube.weight w ≠ 4 := fun h4 ↦ hw (eq_top4V_of_weight_four w h4)
          have hcases : Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 := by omega
          rcases hcases with h | h | h | h
          · have hwf : weightFin5 w = 0 := Fin.ext h; simp [hwf]
          · have hwf : weightFin5 w = 1 := Fin.ext h; simp [hwf]
          · have hwf : weightFin5 w = 2 := Fin.ext h; simp [hwf]
          · have hwf : weightFin5 w = 3 := Fin.ext h; simp [hwf]
      have hU_top0 (k : Fin 5) : upLimB b₀ (fun _ ↦ φ) k top4V = 0 := by
        rw [upLimB_revPoleBase_const]; simp [show weightFin5 top4V = 4 by decide]
      have hU_topAt0 (k : Fin 5) : eval (upLimB b₀ (fun _ ↦ φ) k) (topAt φ₂ R) = 0 := by
        have h0 := eval_splitProfY_eq_zero hMAR hΔR (hsr_k k).2.1
        rw [← hU_upd k] at h0
        have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMAR top4V)
        have hev := congrArg (MvPolynomial.eval (update (upLimB b₀ (fun _ ↦ φ) k) top4V φ₂)) hdecomp
        rw [h0, map_add, map_mul, eval_X, update_self] at hev
        have hagree (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
            eval (update (upLimB b₀ (fun _ ↦ φ) k) top4V φ₂) F = eval (upLimB b₀ (fun _ ↦ φ) k) F :=
          eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF (fun w hw ↦ update_of_ne hw _ _)
        rw [hagree _ (degreeOf_killVarBT_self top4V R),
          hagree _ (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))] at hev
        unfold topAt
        rw [map_add, map_mul, eval_C]
        exact hev.symm
      have hU_A_ne (k : Fin 5) : eval (upLimB b₀ (fun _ ↦ φ) k) (pderiv top4V R) ≠ 0 := by
        have hagree : eval (upLimB b₀ (fun _ ↦ φ) k) (pderiv top4V R) =
            eval (splitProfY R ![x 0, y5Of u k, x 2, x 3]) (pderiv top4V R) := by
          rw [← hU_upd k]
          exact (eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
            (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)) (fun w hw ↦ update_of_ne hw _ _)).symm
        rw [hagree, eval_pderiv_top4V_splitProfY hMAR]
        exact (hsr_k k).2.2.2
      -- Apply `firstOrder_of_series_cross` with `η := Pi.single S 1` and faces `u_hit`, `u_zero`!
      let η : Vertex 5 → K := Pi.single S 1
      let f : Fin 5 → Vertex 4 → PowerSeries K :=
        fun k ↦ poleUpSer (offPath b₀ η) (offQA R b₀ η) (offQB R b₀ η) k
      have hf0 (k : Fin 5) : (fun w ↦ PowerSeries.coeff 0 (f k w)) = upLimB b₀ (fun _ ↦ φ) k := by
        have hlim : offLim R b₀ η = fun _ ↦ φ := by
          funext m; unfold offLim
          rw [if_neg (show ¬ offInd R b₀ m from hreg_b m)]
          exact congrFun hlow_val m
        rw [coeff_zero_offUpSer, hlim]
      have hf1 (k : Fin 5) (w : Vertex 4) : PowerSeries.coeff 1 (f k w) = tauUp R b₀ η k w :=
        coeff_one_upSer R b₀ hreg_b η k w
      have hser := off_series_cross hMAR hcrossR b₀ (fun m hm ↦ absurd hm (hreg_b m)) η
        (fun m hm ↦ absurd hm (hreg_b m)) u_hit u_zero
      have hfo := firstOrder_of_series_cross R φ₂ (f u_hit) (f u_zero) hser
        (by rw [hf0]; exact hU_topAt0 u_hit) (by rw [hf0]; exact hU_topAt0 u_zero)
      simp only [hf0, hf1] at hfo
      -- Evaluate the sums for `u_hit` and `u_zero`: every `w ≠ lagW3 n₀` vanishes!
      have hsum_reduce (k : Fin 5) (hSk : S k = false) :
          (∑ w : Vertex 4, eval (upLimB b₀ (fun _ ↦ φ) k) (pderiv w (topAt φ₂ R)) * tauUp R b₀ η k w) =
            eval (splitProfY R ![x 0, y5Of u k, x 2, x 3]) (pderiv (lagW3 n₀) R) *
              tauUp R b₀ η k (lagW3 n₀) := by
        rw [Finset.sum_eq_single (lagW3 n₀)]
        · rw [eval_pderiv_topAt_eq_eval_update hMAR (hU_top0 k) φ₂ (lagW3_ne_top4V_rn1 n₀), hU_upd k]
        · intro w _ hw_ne
          by_cases hwtop : w = top4V
          · subst hwtop; rw [tauUp_top, mul_zero]
          · by_cases hw3 : Cube.weight w = 3
            · have hq_ne : lagW3Idx w ≠ n₀ := fun h ↦ hw_ne (by rw [← eq_lagW3_of_weight_three_rn1 w hw3, h])
              rw [eval_pderiv_topAt_eq_eval_update hMAR (hU_top0 k) φ₂ hwtop, hU_upd k,
                ← eq_lagW3_of_weight_three_rn1 w hw3]
              have h0 := (clearedGradY_eq_zero_iff_eval_split hregR (lagW3 (lagW3Idx w))).mp
                (hother (lagW3Idx w) hq_ne) ![x 0, y5Of u k, x 2, x 3] (hsr_k k)
              rw [h0, zero_mul]
            · have hwle2 : Cube.weight w ≤ 2 := by
                have hle := Cube.CountingCompletion.weight_le w
                have h4 : Cube.weight w ≠ 4 := fun h4 ↦ hwtop (eq_top4V_of_weight_four w h4)
                omega
              rw [tauUp_single_of_false hSk w hwle2, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_reduce u_hit hS_hit, hsum_reduce u_zero hS_zero] at hfo
      have htau_zero : tauUp R b₀ η u_zero (lagW3 n₀) = 0 := by
        have h4 : Cube.weight (Fin.insertNth u_zero true (lagW3 n₀) : Vertex 5) = 4 :=
          weight_insertNth_true_lagW3_rn1 u_zero n₀
        unfold tauUp offM offN
        rw [ite_eq_right (by omega), ite_eq_left h4, missCoord_insertNth_true_lagW3,
          lowEta_single_of_true hzero_true]
        simp
      rw [htau_zero, mul_zero, zero_mul] at hfo
      have hgn0_hit : eval (splitProfY R ![x 0, y5Of u u_hit, x 2, x 3]) (pderiv (lagW3 n₀) R) ≠ 0 := by
        have h1 := hu.2
        dsimp only [gn0Poly] at h1
        rw [eval_aeval_eq] at h1
        have hfun : (fun i : Fin 4 ↦ eval u (![C (x 0), y5Poly u_hit, C (x 2), C (x 3)] i)) =
            ![x 0, y5Of u u_hit, x 2, x 3] := by
          funext i; fin_cases i <;> simp [eval_y5Poly]
        rw [hfun, eval_clearedGradY R (lagW3 n₀) _ (hsr_k u_hit).1 (hsr_k u_hit).2.1] at h1
        exact right_ne_zero_of_mul h1
      have htau_hit0 : tauUp R b₀ η u_hit (lagW3 n₀) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hfo).resolve_right (hU_A_ne u_zero))).resolve_left hgn0_hit
      have h4h : Cube.weight (Fin.insertNth u_hit true (lagW3 n₀) : Vertex 5) = 4 :=
        weight_insertNth_true_lagW3_rn1 u_hit n₀
      unfold tauUp offM offN at htau_hit0
      rw [ite_eq_right (by omega), ite_eq_left h4h, missCoord_insertNth_true_lagW3, hhit_eq,
        lowEta_single_insertNth_false hvtop] at htau_hit0
      have hsum_single (F : MvPolynomial (Vertex 4) K) :
          (∑ w : Vertex 4, MvPolynomial.eval (lower4 b₀ m_t) (pderiv w F) *
            (Pi.single v (1 : K) : Vertex 4 → K) w) =
            MvPolynomial.eval (lower4 b₀ m_t) (pderiv v F) := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hne; rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_single, hsum_single] at htau_hit0
      have hA_mt_ne : eval (lower4 b₀ m_t) (pderiv top4V R) ≠ 0 := hreg_b m_t
      have hB_mt_eq : eval (lower4 b₀ m_t) (killVarBT top4V R) =
          -(φ * eval (lower4 b₀ m_t) (pderiv top4V R)) := by
        have h1 := congrFun hlow_val m_t
        unfold lowVal at h1
        rw [div_eq_iff hA_mt_ne] at h1
        linear_combination -h1
      have hnum0 : eval (lower4 b₀ m_t) (pderiv v (killVarBT top4V R)) +
          φ * eval (lower4 b₀ m_t) (pderiv v (pderiv top4V R)) = 0 := by
        have hmul := (div_eq_zero_iff.mp htau_hit0).resolve_right (pow_ne_zero 2 hA_mt_ne)
        rw [hB_mt_eq] at hmul
        have hfac : eval (lower4 b₀ m_t) (pderiv top4V R) *
            (eval (lower4 b₀ m_t) (pderiv v (killVarBT top4V R)) +
              φ * eval (lower4 b₀ m_t) (pderiv v (pderiv top4V R))) = 0 := by
          linear_combination -hmul
        exact (mul_eq_zero.mp hfac).resolve_left hA_mt_ne
      have htop_low0 : lower4 b₀ m_t top4V = 0 := by
        rw [lower4_revPoleBase]; simp [revPoleProf, show Cube.weight top4V = 4 by decide]
      have hpd_eq : eval (lower4 b₀ m_t) (pderiv v (killVarBT top4V R)) +
          φ * eval (lower4 b₀ m_t) (pderiv v (pderiv top4V R)) =
            eval (revPoleProf (u 0) (y5Of u ∘ m_t.succAbove) (x 2) (x 3) φ) (pderiv v R) := by
        have h1 := eval_pderiv_topAt_eq_eval_update hMAR htop_low0 φ hvtop
        rw [lower4_revPoleBase, revPoleProf_update_top4V] at h1
        rw [← h1]
        unfold topAt
        rw [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
          map_add, map_mul, eval_C, lower4_revPoleBase]
      rw [hpd_eq] at hnum0
      dsimp only [targetP]
      rw [eval_profPoly]
      exact hnum0
    -- Specialize `targetP = 0` at `u := Fin.cons z y`!
    let u_zy : Fin 5 → K := Fin.cons z y
    have hev := congrArg (MvPolynomial.eval u_zy) htarget0
    dsimp only [targetP] at hev
    rw [eval_profPoly, map_zero, hy5_comp] at hev
    have hu0 : u_zy 0 = z := rfl
    have hus : (fun r : Fin 4 ↦ u_zy r.succ) = y := by funext r; rfl
    rw [hu0, hus] at hev
    exact hev

/-! ### 3. Dual Statement for `Q`: Full `{w : w n₀ = false}` Facet Vanishing on `topProfile` -/

private theorem pderiv_rename_vertexComplement_rn1 (v : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    pderiv v (rename vertexComplement P) = rename vertexComplement (pderiv (vertexComplement v) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add,
      Pi.single_apply]
    have hiff : vertexComplement w = v ↔ w = vertexComplement v :=
      ⟨fun h ↦ by rw [← vertexComplement_involutive_rn1 w, h],
       fun h ↦ by rw [h, vertexComplement_involutive_rn1]⟩
    by_cases hw : w = vertexComplement v
    · subst hw; rw [vertexComplement_involutive_rn1]; simp
    · have hcw : vertexComplement w ≠ v := fun h ↦ hw (hiff.mp h)
      simp [hw, hcw]

/-- **Dual `Q`-Facet Vanishing inside `FlatPropBotPoleVanishRevN1`:**
at EVERY `x : Fin 4 → K` with `IsSplitRegular (complementPoly Q) x` and `eval (splitProfY R x) (pderiv (lagW3 n₀) R) ≠ 0`,
for EVERY `w : Vertex 4` with `w n₀ = false` and `w ≠ bot4V`, EVERY `y : Fin 4 → K`, and EVERY `z : K`:
`eval (topProfile (x4Val (complementPoly Q) x) (x 3) (x 2) y z) (pderiv w Q) = 0`! -/
theorem eval_topProfile_pderiv_bit_false_eq_zero_of_revN1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular (complementPoly Q) x)
    (hgn0 : eval (splitProfY (complementPoly Q) x) (pderiv (lagW3 n₀) (complementPoly Q)) ≠ 0)
    (z : K) (y : Fin 4 → K) (w : Vertex 4) (hwn₀ : w n₀ = false) (hwbot : w ≠ bot4V) :
    eval (topProfile (x4Val (complementPoly Q) x) (x 3) (x 2) y z) (pderiv w Q) = 0 := by
  have hcw_true : (vertexComplement w) n₀ = true := by simp [vertexComplement, hwn₀]
  have hcw_top : vertexComplement w ≠ top4V := fun h ↦ hwbot (by
    have := congrArg vertexComplement h
    rw [vertexComplement_involutive_rn1] at this
    exact this)
  have h0 := eval_revPoleProf_pderiv_bit_true_eq_zero_of_revN1 hQ hΔ hW0R hvan hregR hother hsr
    hgn0 z y (vertexComplement w) hcw_true hcw_top
  unfold complementPoly at h0
  rw [pderiv_rename_vertexComplement_rn1, vertexComplement_involutive_rn1, eval_rename,
    revPoleProf_comp_vertexComplement] at h0
  exact h0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

