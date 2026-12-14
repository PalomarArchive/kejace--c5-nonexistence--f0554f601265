module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3Two02R1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlotW2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3Zero

/-!
# World II (`S₂`, `flatBot`, `revS₂`) `DegW3` — `Tg = {0, 2}` Orbit `r = 1` Main Closure

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`) closure of the `r = 1`
global minimal-order branch on the `|supp(G_R[W₃])| = 2` orbit `Tg = {0, 2}`
(`two_le_globalMinOrderBT_of_g02_ne_zero`).

Combines:
- **Case A** (`a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0`): `S03 = {0, 3}`, `U_same = {lagW3 3}`, block-diagonal
  `V8 = V6 ⊕ V2` transfer operator `T30_vec`, 6 explicit linear seeds `s0..s5`, and 7 triangular
  back-substitution `Fin 8` determinant proofs (`1a, 1b, 1c, 2a, 2b, 2c, 2d`) yielding all 14 basis
  vectors off `{top4V, lagW3 3}` in `kerImgClosure S03 R b` ⇒ `false_of_kerImgClosure_sameLift`.
- **Case B** (`a 2 = a 4 = a 5 = 0`, `a 1 ≠ 0, a 3 ≠ 0`): `kerImgClosure_caseB_02` + `surj_tau2_g02`
  on `S02 = {0, 2}`, `U_same = {w2V 5, lagW3 2, lagW3 3}` ⇒ `false_of_kerImgClosure_sameLift`.
- **Case C** (`a 2 = a 3 = a 4 = a 5 = 0`, `a 0 ≠ 0`): `S013 = {0, 1, 3}`, `U_same = {lagW3 3}`,
  choosing `s* ≠ 0` so `w ∈ Im(tau_3(s*))` with `eval w L ≠ 0` and `a₀(s*) ≠ 0`, fed into
  `false_of_caseC_02_of_L3_ne`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 0: Small Local Helpers -/

private theorem tauUp_add_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η₁ η₂ : Vertex 5 → K) (i : Fin 5) :
    tauUp R b (η₁ + η₂) i = tauUp R b η₁ i + tauUp R b η₂ i := by
  funext v
  have h := tauUp_lin R b η₁ η₂ 1 i v
  have heq : (fun S ↦ η₁ S + 1 * η₂ S) = η₁ + η₂ := by funext S; simp
  rw [heq, one_mul] at h; exact h

private theorem tauUp_smul_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : K) (η : Vertex 5 → K) (i : Fin 5) :
    tauUp R b (c • η) i = c • tauUp R b η i := by
  funext v
  have h := tauUp_lin R b (fun _ ↦ 0) η c i v
  have heq : (fun S ↦ (0 : K) + c * η S) = c • η := by funext S; simp
  rw [heq, tauUp_zero, zero_add] at h; exact h

private theorem vec8_0 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 0 = x0 := rfl
private theorem vec8_1 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 1 = x1 := rfl
private theorem vec8_2 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 2 = x2 := rfl
private theorem vec8_3 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 3 = x3 := rfl
private theorem vec8_4 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 4 = x4 := rfl
private theorem vec8_5 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 5 = x5 := rfl
private theorem vec8_6 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 6 = x6 := rfl
private theorem vec8_7 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 7 = x7 := rfl
private theorem vec6_0 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 0 = x0 := rfl
private theorem vec6_1 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 1 = x1 := rfl
private theorem vec6_2 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 2 = x2 := rfl
private theorem vec6_3 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 3 = x3 := rfl
private theorem vec6_4 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 4 = x4 := rfl
private theorem vec6_5 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 5 = x5 := rfl

private theorem sum_w2V_layeredGradG_eq_zero [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R) (hΔ : allDegDisc R = 0)
    (x₀ x₁ x₂ x₃ : K)
    (hA0 : topA R x₀ x₁ x₂ = 0) (hB0 : topB R x₀ x₁ x₂ = 0) :
    ∑ r : Fin 6, layeredGradG R x₀ x₁ x₂ x₃ (w2V r) = 0 := by
  have hsum := sum_weight2_layeredGradG_eq_zero hMA hΔ x₀ x₁ x₂ x₃
    (by rw [hA0, map_zero]) (by rw [hB0, map_zero])
  have hfilt : (∑ v : Vertex 4, (if Cube.weight v = 2 then (1 : K) else 0) * layeredGradG R x₀ x₁ x₂ x₃ v) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), layeredGradG R x₀ x₁ x₂ x₃ v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  rw [hfilt] at hsum
  have hset : (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = 2) =
      Finset.univ.image w2V := by decide
  rw [hset, Finset.sum_image (fun _ _ _ _ heq ↦ (show Function.Injective w2V by decide) heq)] at hsum
  exact hsum

private theorem tauUp_sub_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η₁ η₂ : Vertex 5 → K) (i : Fin 5) :
    tauUp R b (η₁ - η₂) i = tauUp R b η₁ i - tauUp R b η₂ i := by
  rw [sub_eq_add_neg, ← neg_one_smul K η₂, tauUp_add_02, tauUp_smul_02, neg_one_smul, ← sub_eq_add_neg]

private theorem weight_insertNth_true_02 (i : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by
  revert i v; decide

private theorem allDegAlpha_rev_ne_02 {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_02 {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

private theorem eval_allDegA_02_main (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA Q) =
      eval ![x₁, x₂, t] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, t] (allDegGamma Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_allDegA_xShift0_02 (R : MvPolynomial (Vertex 4) K) (m : Fin 3 → K)
    (hα : eval m (allDegAlpha R) ≠ 0) (s : K) :
    let x₀_star : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
    eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) = eval m (allDegAlpha R) * s := by
  intro x₀_star
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  rw [eval_allDegA_02_main, hm']
  dsimp only [x₀_star]; field_simp [hα]; ring

private theorem genericPoleTriple_of_alpha_ne_02_main (R : MvPolynomial (Vertex 4) K)
    (m : Fin 3 → K) (hα : eval m (allDegAlpha R) ≠ 0) :
    GenericPoleTriple R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) := by
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  refine ⟨m 2, by rw [hm']; exact hα, ?_⟩
  rw [hm', div_mul_cancel₀ _ hα]; ring

/-! ### Section 1: `V8` Block-Diagonal `T30` Engine & 6 Linear Seeds (`S03 = {0, 3}`) -/

private def S03 : Finset (Fin 5) := {0, 3}

private def v8V : Fin 8 → Vertex 4 :=
  ![w2V 0, w2V 1, lagW3 0, w2V 3, lagW3 1, lagW3 2, w2V 2, w2V 4]

private def embed8 (y : Fin 8 → K) : Vertex 4 → K :=
  ∑ k : Fin 8, y k • Pi.single (v8V k) 1

private def e8 (k : Fin 8) : Fin 8 → K := Pi.single k 1

private theorem embed8_add (y₁ y₂ : Fin 8 → K) :
    embed8 (y₁ + y₂) = embed8 y₁ + embed8 y₂ := by
  funext v
  simp only [embed8, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]

private theorem embed8_smul (c : K) (y : Fin 8 → K) :
    embed8 (c • y) = c • embed8 y := by
  funext v
  simp only [embed8, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem embed8_e8 (k : Fin 8) : embed8 (e8 k : Fin 8 → K) = Pi.single (v8V k) 1 := by
  unfold embed8 e8
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private theorem embed8_eq_sum_e8 (y : Fin 8 → K) :
    embed8 y = ∑ k : Fin 8, y k • embed8 (e8 k) := by
  simp only [embed8_e8]; rfl

/-- The exact `8 × 8` block-diagonal (`V6 ⊕ V2`) linear action of `T30 = tau_3 ∘ R0_02` on `V8`
(modulo `e(1100)`). -/
private def T30_vec (g₀ g₂ : K) (y : Fin 8 → K) : Fin 8 → K :=
  ![-(g₂ / g₀) * y 1 + (1 / g₀) * y 2,
    -(g₂ / g₀) * y 3 + (1 / g₀) * y 4,
    -g₂ * y 1 + y 2 - (g₂ ^ 2 / g₀) * y 3 + (g₂ / g₀) * y 5,
    y 0,
    y 2,
    y 4,
    -(g₂ / g₀) * y 7,
    y 6]

private theorem T30_vec_linear (g₀ g₂ s : K) (u v : Fin 8 → K) :
    T30_vec g₀ g₂ (s • u + v) = s • T30_vec g₀ g₂ u + T30_vec g₀ g₂ v := by
  funext k; fin_cases k <;> simp [T30_vec] <;> ring

private theorem T30_vec_iter_linear (g₀ g₂ : K) (n : ℕ) (s : K) (u v : Fin 8 → K) :
    (T30_vec g₀ g₂)^[n] (s • u + v) =
      s • (T30_vec g₀ g₂)^[n] u + (T30_vec g₀ g₂)^[n] v := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, T30_vec_linear]

/-- The 6 explicit `V8` seed vectors (all linear in `a`, zero off-`V8` spill modulo `e(1100)`). -/
private def seedV8 (g₀ g₂ : K) (a : Fin 6 → K) : Fin 6 → Fin 8 → K :=
  ![![-a 1 / g₀, 0, -a 0 * g₂ / g₀, 0, 0, 0, 0, 0],
    ![0, -a 1 / g₀, -a 1 * g₂ / g₀ + a 3, 0, 0, 0, 0, 0],
    ![0, 0, -a 2 * g₂ / g₀ + a 5, 0, 0, 0, -a 2 / g₀, 0],
    ![(a 0 * g₂ - a 3 * g₀) / g₀ ^ 2, -a 3 / g₀, (a 0 * g₂ - a 3 * g₀ - a 3 * g₂) / g₀,
      -a 0 / g₀, 0, 0, 0, 0],
    ![a 4 * (-g₀ + g₂) / g₀ ^ 2, (a 2 * g₂ - a 5 * g₀) / g₀ ^ 2,
      (-a 4 * g₀ * (g₀ - g₂) + g₂ * (a 2 * g₂ - a 5 * g₀)) / g₀ ^ 2,
      -a 4 / g₀, -a 4, 0, (a 0 * g₂ - a 5 * g₀) / g₀ ^ 2, -a 3 / g₀],
    ![(a 2 * g₂ + g₀ * (a 4 - a 5)) / g₀ ^ 2, 0, (a 2 * g₂ - a 4 * g₂ + g₀ * (a 4 - a 5)) / g₀,
      0, a 4, 0, -a 4 / g₀, -a 1 / g₀]]

private theorem seedV8_linear (g₀ g₂ s : K) (u v : Fin 6 → K) (i : Fin 6) :
    seedV8 g₀ g₂ (s • u + v) i = s • seedV8 g₀ g₂ u i + seedV8 g₀ g₂ v i := by
  fin_cases i <;> funext k <;> fin_cases k <;> simp [seedV8] <;> ring

private theorem R0_02_add_main (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (g₀ : K) (w₁ w₂ : Vertex 4 → K) :
    R0_02 R b g₀ (w₁ + w₂) = R0_02 R b g₀ w₁ + R0_02 R b g₀ w₂ := by
  unfold R0_02; dsimp only
  have hη : (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then (w₁ + w₂) (Fin.removeNth 0 u₅) else 0) =
      (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then w₁ (Fin.removeNth 0 u₅) else 0) +
      (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then w₂ (Fin.removeNth 0 u₅) else 0) := by
    funext u₅; simp only [Pi.add_apply]; split_ifs <;> ring
  rw [hη, tauUp_add_02]
  funext u₅; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem R0_02_smul_main (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (g₀ c : K) (w : Vertex 4 → K) :
    R0_02 R b g₀ (c • w) = c • R0_02 R b g₀ w := by
  unfold R0_02; dsimp only
  have hη : (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then (c • w) (Fin.removeNth 0 u₅) else 0) =
      c • (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 0 u₅) else 0) := by
    funext u₅; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  rw [hη, tauUp_smul_02]
  funext u₅; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem R0_02_sum_main {ι : Type*} (s : Finset ι) (R : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) (g₀ : K) (f : ι → Vertex 4 → K) :
    R0_02 R b g₀ (∑ i ∈ s, f i) = ∑ i ∈ s, R0_02 R b g₀ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := R0_02_smul_main R b g₀ 0 0
    simpa using h0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, R0_02_add_main, ih]

private theorem tauUp_sum_main {ι : Type*} (s : Finset ι) (R : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) (f : ι → Vertex 5 → K) (i : Fin 5) :
    tauUp R b (∑ j ∈ s, f j) i = ∑ j ∈ s, tauUp R b (f j) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext v; exact tauUp_zero R b i v
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, tauUp_add_02, ih]

private theorem tauUp_lt4_single_true_main (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {u₅ : Vertex 5} {i : Fin 5} (hui : u₅ i = true) (_hwt : Cube.weight u₅ < 4)
    {v : Vertex 4} (hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4) :
    tauUp R b (Pi.single u₅ (1 : K)) i v =
      (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) v := by
  simp only [tauUp, hlt, ↓reduceIte]
  by_cases hv : v = Fin.removeNth i u₅
  · subst hv
    have heq : Fin.insertNth i true (Fin.removeNth i u₅) = u₅ := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [hui]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [Fin.removeNth]
    rw [heq, Pi.single_eq_same, Pi.single_eq_same]
  · have hne : Fin.insertNth i true v ≠ u₅ := fun h ↦ hv (by
      have := congrArg (Fin.removeNth i) h; rwa [Fin.removeNth_insertNth] at this)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hv]

private theorem tauUp_lt4_single_false_main (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {u₅ : Vertex 5} {i : Fin 5} (hui : u₅ i = false)
    {v : Vertex 4} (hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4) :
    tauUp R b (Pi.single u₅ (1 : K)) i v = 0 := by
  simp only [tauUp, hlt, ↓reduceIte]
  have hne : Fin.insertNth i true v ≠ u₅ := fun h ↦ by
    have := congrFun h i; simp [hui] at this
  exact Pi.single_eq_of_ne hne 1

private theorem v4_ge4_cases_main (i : Fin 5) (v : Vertex 4)
    (hge : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4) (hnt : v ≠ top4V) :
    ∃ q : Fin 4, v = lagW3 q := by
  revert i v hge hnt; decide

private theorem sum_w2_single_eq_zero_main {a : Fin 6 → K} {i : Fin 5} {q : Fin 4} {u₅ : Vertex 5}
    (h : ∀ r : Fin 6, Fin.insertNth (i.succAbove q) false (w2V r) ≠ u₅) :
    (∑ r : Fin 6, a r * (Pi.single u₅ (1 : K) : Vertex 5 → K)
      (Fin.insertNth (i.succAbove q) false (w2V r))) = 0 :=
  Finset.sum_eq_zero fun r _ ↦ by rw [Pi.single_eq_of_ne (h r), mul_zero]

private theorem sum_w2_single_eq_single_main {a : Fin 6 → K} {i : Fin 5} {q : Fin 4} {u₅ : Vertex 5}
    (r₀ : Fin 6) (heq : Fin.insertNth (i.succAbove q) false (w2V r₀) = u₅)
    (hne : ∀ r : Fin 6, r ≠ r₀ → Fin.insertNth (i.succAbove q) false (w2V r) ≠ u₅) :
    (∑ r : Fin 6, a r * (Pi.single u₅ (1 : K) : Vertex 5 → K)
      (Fin.insertNth (i.succAbove q) false (w2V r))) = a r₀ := by
  rw [Finset.sum_eq_single r₀]
  · rw [heq, Pi.single_eq_same, mul_one]
  · intro r _ hr; rw [Pi.single_eq_of_ne (hne r hr), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ r₀) hnot

private theorem sum_w3_single_eq_zero_main {g₀ g₂ : K} {i : Fin 5} {q : Fin 4} {u₅ : Vertex 5}
    (h : ∀ p : Fin 4, p = 0 ∨ p = 2 → Fin.insertNth (i.succAbove q) false (lagW3 p) ≠ u₅) :
    (∑ p : Fin 4, g02 g₀ g₂ p * (Pi.single u₅ (1 : K) : Vertex 5 → K)
      (Fin.insertNth (i.succAbove q) false (lagW3 p))) = 0 :=
  Finset.sum_eq_zero fun p _ ↦ by
    rcases (show ∀ p' : Fin 4, p' = 0 ∨ p' = 1 ∨ p' = 2 ∨ p' = 3 from by decide) p with rfl | rfl | rfl | rfl
    · rw [Pi.single_eq_of_ne (h 0 (Or.inl rfl)), mul_zero]
    · simp [g02]
    · rw [Pi.single_eq_of_ne (h 2 (Or.inr rfl)), mul_zero]
    · simp [g02]

private theorem sum_w3_single_eq_single_main {g₀ g₂ : K} {i : Fin 5} {q : Fin 4} {u₅ : Vertex 5}
    (p₀ : Fin 4) (heq : Fin.insertNth (i.succAbove q) false (lagW3 p₀) = u₅)
    (hne : ∀ p : Fin 4, p ≠ p₀ → p = 0 ∨ p = 2 → Fin.insertNth (i.succAbove q) false (lagW3 p) ≠ u₅) :
    (∑ p : Fin 4, g02 g₀ g₂ p * (Pi.single u₅ (1 : K) : Vertex 5 → K)
      (Fin.insertNth (i.succAbove q) false (lagW3 p))) = g02 g₀ g₂ p₀ := by
  rw [Finset.sum_eq_single p₀]
  · rw [heq, Pi.single_eq_same, mul_one]
  · intro p _ hp
    rcases (show ∀ p' : Fin 4, p' = 0 ∨ p' = 1 ∨ p' = 2 ∨ p' = 3 from by decide) p with rfl | rfl | rfl | rfl
    · rw [Pi.single_eq_of_ne (hne 0 hp (Or.inl rfl)), mul_zero]
    · simp [g02]
    · rw [Pi.single_eq_of_ne (hne 2 hp (Or.inr rfl)), mul_zero]
    · simp [g02]
  · intro hnot; exact absurd (Finset.mem_univ p₀) hnot

private theorem e1100_mem_kerImgClosure_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (Pi.single (w2V 5) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S03 R b := by
  let u₅ : Vertex 5 := ![true, true, true, false, false]
  have hk3 : tauUp R b (Pi.single u₅ (1 : K)) 3 = 0 := by
    funext v; rw [Pi.zero_apply]
    by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
    · exact tauUp_lt4_single_false_main R b (by decide) hlt
    · by_cases htop : v = top4V
      · subst htop; exact tauUp_top R b _ 3
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
        rw [hW23]; fin_cases q <;>
          rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
  have ht0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = Pi.single (w2V 5) 1 := by
    funext v
    by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
        show Fin.removeNth (0 : Fin 5) u₅ = w2V 5 by decide]
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ w2V 5)]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 0 v hlt htop
        rw [hW23]
        refine Eq.trans ?_ (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ w2V 5) (1 : K)).symm
        fin_cases q <;>
          rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
  rw [← ht0]
  exact seed_kerI_mem_kerImgClosure_02 R b S03 (by decide) (by decide) hk3

/-- Helper: evaluate `R0_02` on a basis vector `Pi.single v 1` of weight `≤ 2` (`v = Fin.removeNth 0 u₅`). -/
private theorem R0_02_single_le2_main (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (g₀ : K) (u₅ : Vertex 5) (hu0 : u₅ 0 = true) (hwt : Cube.weight u₅ < 4) :
    let v := Fin.removeNth (0 : Fin 5) u₅
    R0_02 R b g₀ (Pi.single v 1) =
      Pi.single u₅ 1 +
      (-tauUp R b (Pi.single u₅ 1) 0 (lagW3 0) / g₀) • Pi.single ![false, false, true, true, true] 1 +
      (-tauUp R b (Pi.single u₅ 1) 0 (lagW3 1) / g₀) • Pi.single ![false, true, false, true, true] 1 +
      (-tauUp R b (Pi.single u₅ 1) 0 (lagW3 2) / g₀) • Pi.single ![false, true, true, false, true] 1 +
      (-tauUp R b (Pi.single u₅ 1) 0 (lagW3 3) / g₀) • Pi.single ![false, true, true, true, false] 1 := by
  intro v
  unfold R0_02; dsimp only
  have hη : (fun w₅ : Vertex 5 ↦ if w₅ 0 = true ∧ Cube.weight w₅ < 4 then
      (Pi.single v (1 : K) : Vertex 4 → K) (Fin.removeNth 0 w₅) else 0) = Pi.single u₅ 1 := by
    funext w₅
    by_cases h : w₅ = u₅
    · subst h; rw [Pi.single_eq_same, ite_eq_left ⟨hu0, hwt⟩, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]; split_ifs with hc
      · have hne : Fin.removeNth (0 : Fin 5) w₅ ≠ v := fun heq ↦ h (by
          funext k; by_cases hk : k = 0
          · subst hk; exact hc.1.trans hu0.symm
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
            have := congrFun heq j; exact this)
        exact Pi.single_eq_of_ne hne 1
      · rfl
  rw [hη]
  have h0 (q : Fin 4) : (Pi.single v (1 : K) : Vertex 4 → K) (lagW3 q) = 0 := by
    refine Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (fun heq ↦ ?_) (1 : K)
    have hwtv : Cube.weight u₅ = Cube.weight v + 1 := by
      have h1 := weight_insertNth_true_02 (0 : Fin 5) v
      have h2 : Fin.insertNth (0 : Fin 5) true v = u₅ := by
        funext k; by_cases hk : k = 0
        · subst hk; simp [hu0]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; rfl
      rw [h2] at h1; exact h1
    have h3 : Cube.weight (lagW3 q) = 3 := (show ∀ q' : Fin 4, Cube.weight (lagW3 q') = 3 from by decide) q
    rw [heq] at h3; omega
  simp only [h0, zero_sub]

/-- Helper: evaluate `R0_02` on a `lagW3 q` basis vector! -/
private theorem R0_02_single_lagW3_main (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (g₀ : K) (q : Fin 4) :
    R0_02 R b g₀ (Pi.single (lagW3 q) 1) =
      (1 / g₀) • Pi.single (Fin.insertNth (0 : Fin 5) false (lagW3 q)) 1 := by
  unfold R0_02; dsimp only
  have hη : (fun w₅ : Vertex 5 ↦ if w₅ 0 = true ∧ Cube.weight w₅ < 4 then
      (Pi.single (lagW3 q) (1 : K) : Vertex 4 → K) (Fin.removeNth 0 w₅) else 0) = 0 := by
    funext w₅; rw [Pi.zero_apply]; split_ifs with hc
    · refine Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (fun heq ↦ ?_) (1 : K)
      have hwtv : Cube.weight w₅ = Cube.weight (Fin.removeNth (0 : Fin 5) w₅) + 1 := by
        have h1 := weight_insertNth_true_02 (0 : Fin 5) (Fin.removeNth 0 w₅)
        have h2 : Fin.insertNth (0 : Fin 5) true (Fin.removeNth 0 w₅) = w₅ := by
          funext k; by_cases hk : k = 0
          · subst hk; simp [hc.1]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; rfl
        rw [h2] at h1; exact h1
      have h3 : Cube.weight (lagW3 q) = 3 := (show ∀ q' : Fin 4, Cube.weight (lagW3 q') = 3 from by decide) q
      rw [← heq] at h3; omega
    · rfl
  rw [hη]
  have hz (p : Fin 4) : tauUp R b (0 : Vertex 5 → K) 0 (lagW3 p) = 0 := tauUp_zero R b 0 (lagW3 p)
  simp only [hz, sub_zero, zero_add]
  rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 0),
      Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 0),
      Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 0),
      zero_div, zero_smul, add_zero]
    rw [show (Fin.insertNth (0 : Fin 5) false (lagW3 0) : Vertex 5) = ![false, false, true, true, true] by decide]
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 1),
      Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 1),
      Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 1),
      zero_div, zero_smul, zero_add, add_zero]
    rw [show (Fin.insertNth (0 : Fin 5) false (lagW3 1) : Vertex 5) = ![false, true, false, true, true] by decide]
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 2),
      Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 2),
      Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 2),
      zero_div, zero_smul, zero_add, add_zero]
    rw [show (Fin.insertNth (0 : Fin 5) false (lagW3 2) : Vertex 5) = ![false, true, true, false, true] by decide]
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 3),
      zero_div, zero_smul, zero_add]
    rw [show (Fin.insertNth (0 : Fin 5) false (lagW3 3) : Vertex 5) = ![false, true, true, true, false] by decide]

/-- Compute `tauUp · 3` on a single weight-3 vertex `u₅` (zero `a`-dependence!). -/
private theorem tauUp3_w3_00111 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    tauUp R b (Pi.single ![false, false, true, true, true] (1 : K)) 3 =
      Pi.single (w2V 0) 1 + g₀ • Pi.single (lagW3 0) 1 + g₀ • Pi.single (lagW3 1) 1 := by
  funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
  · rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
      show Fin.removeNth (3 : Fin 5) ![false, false, true, true, true] = w2V 0 by decide]
    have h0 : v ≠ lagW3 0 := fun h ↦ absurd (h ▸ hlt) (by decide)
    have h1 : v ≠ lagW3 1 := fun h ↦ absurd (h ▸ hlt) (by decide)
    rw [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]; ring
  · by_cases htop : v = top4V
    · subst htop
      rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ w2V 0),
        Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 0),
        Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 1)]; ring
    · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
      rw [hW23, Pi.single_eq_of_ne (by revert q; decide : lagW3 q ≠ w2V 0)]
      rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 0 (by decide) (by decide),
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 1)]; simp [g02]
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 0 (by decide) (by decide),
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 0)]; simp [g02]
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 0),
          Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 1)]; ring
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 0),
          Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 1)]; ring

private theorem tauUp3_w3_01011 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    tauUp R b (Pi.single ![false, true, false, true, true] (1 : K)) 3 =
      Pi.single (w2V 1) 1 + g₀ • Pi.single (lagW3 2) 1 := by
  funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
  · rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
      show Fin.removeNth (3 : Fin 5) ![false, true, false, true, true] = w2V 1 by decide]
    have h2 : v ≠ lagW3 2 := fun h ↦ absurd (h ▸ hlt) (by decide)
    rw [Pi.single_eq_of_ne h2]; ring
  · by_cases htop : v = top4V
    · subst htop
      rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ w2V 1),
        Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 2)]; ring
    · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
      rw [hW23, Pi.single_eq_of_ne (by revert q; decide : lagW3 q ≠ w2V 1)]
      rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 2)]; ring
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 2)]; ring
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 0 (by decide) (by decide),
          Pi.single_eq_same]; simp [g02]
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 2)]; ring

private theorem tauUp3_w3_01101 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    tauUp R b (Pi.single ![false, true, true, false, true] (1 : K)) 3 =
      g₂ • Pi.single (lagW3 0) 1 := by
  funext v; simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
  · rw [tauUp_lt4_single_false_main R b (by decide) hlt]
    have h0 : v ≠ lagW3 0 := fun h ↦ absurd (h ▸ hlt) (by decide)
    rw [Pi.single_eq_of_ne h0, mul_zero]
  · by_cases htop : v = top4V
    · subst htop; rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 0), mul_zero]
    · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
      rw [hW23]; rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 2 (by decide) (by decide),
          Pi.single_eq_same]; simp [g02]
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 0)]; ring
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 0)]; ring
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 0)]; ring

private theorem tauUp3_w3_01110 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    tauUp R b (Pi.single ![false, true, true, true, false] (1 : K)) 3 =
      Pi.single (w2V 2) 1 + g₀ • Pi.single (lagW3 3) 1 := by
  funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
  · rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
      show Fin.removeNth (3 : Fin 5) ![false, true, true, true, false] = w2V 2 by decide]
    have h3 : v ≠ lagW3 3 := fun h ↦ absurd (h ▸ hlt) (by decide)
    rw [Pi.single_eq_of_ne h3]; ring
  · by_cases htop : v = top4V
    · subst htop
      rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ w2V 2),
        Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 3)]; ring
    · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
      rw [hW23, Pi.single_eq_of_ne (by revert q; decide : lagW3 q ≠ w2V 2)]
      rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 3)]; ring
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 3)]; ring
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
          Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 3)]; ring
      · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 0 (by decide) (by decide),
          Pi.single_eq_same]; simp [g02]

set_option maxHeartbeats 800000 in
/-- **Exact `T30` action on `V8`:**
`tauUp R b (R0_02 R b g₀ (embed8 y)) 3 = embed8 (T30_vec g₀ g₂ y) + y 7 • Pi.single (w2V 5) 1`. -/
private theorem tauUp3_R0_embed8_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (y : Fin 8 → K) :
    tauUp R b (R0_02 R b g₀ (embed8 y)) 3 =
      embed8 (T30_vec g₀ g₂ y) + y 7 • Pi.single (w2V 5) 1 := by
  have hc0 := tauUp3_w3_00111 R b a hW23
  have hc1 := tauUp3_w3_01011 R b a hW23
  have hc2 := tauUp3_w3_01101 R b a hW23
  have hc3 := tauUp3_w3_01110 R b a hW23
  -- Compute `T30` on each of the 8 basis vectors `v8V k`:
  have hbasis : ∀ k : Fin 8,
      tauUp R b (R0_02 R b g₀ (Pi.single (v8V k) 1)) 3 =
        embed8 (T30_vec g₀ g₂ (e8 k)) + (if k = 7 then (1 : K) else 0) • Pi.single (w2V 5) 1 := by
    intro k
    have h0_zero (u₅ : Vertex 5)
        (h : ∀ q : Fin 4, (∀ r : Fin 6, Fin.insertNth ((0 : Fin 5).succAbove q) false (w2V r) ≠ u₅) ∧
          (∀ p : Fin 4, p = 0 ∨ p = 2 → Fin.insertNth ((0 : Fin 5).succAbove q) false (lagW3 p) ≠ u₅)) :
        ∀ q : Fin 4, tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 q) = 0 := fun q ↦ by
      rw [hW23, sum_w2_single_eq_zero_main (h q).1, sum_w3_single_eq_zero_main (h q).2, add_zero]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by revert k; decide) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- k = 0: v8V 0 = w2V 0 = 0011 -> u₅ = 10011
      have hR := R0_02_single_le2_main R b g₀ ![true, false, false, true, true] (by decide) (by decide)
      have hrem : Fin.removeNth (0 : Fin 5) ![true, false, false, true, true] = v8V 0 := by decide
      rw [hrem] at hR
      have ht0 := h0_zero ![true, false, false, true, true] (by decide)
      simp only [ht0, neg_zero, zero_div, zero_smul, add_zero] at hR
      rw [hR]
      have h3 : tauUp R b (Pi.single ![true, false, false, true, true] (1 : K)) 3 = Pi.single (v8V 3) 1 := by
        funext v
        by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
        · rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
            show Fin.removeNth (3 : Fin 5) ![true, false, false, true, true] = v8V 3 by decide]
        · by_cases htop : v = top4V
          · subst htop; rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ v8V 3)]
          · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
            rw [hW23]
            refine Eq.trans ?_ (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ v8V 3) (1 : K)).symm
            fin_cases q <;>
              rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
      rw [h3]; funext v; simp [embed8, T30_vec, e8, Fin.sum_univ_succ]
    · -- k = 1: v8V 1 = w2V 1 = 0101 -> u₅ = 10101
      have hR := R0_02_single_le2_main R b g₀ ![true, false, true, false, true] (by decide) (by decide)
      have hrem : Fin.removeNth (0 : Fin 5) ![true, false, true, false, true] = v8V 1 := by decide
      rw [hrem] at hR
      have ht0_0 : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 0 (lagW3 0) = g₂ := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide),
          sum_w3_single_eq_single_main 2 (by decide) (by decide)]; simp [g02]
      have ht0_1 : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 0 (lagW3 1) = 0 := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
      have ht0_2 : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 0 (lagW3 2) = 0 := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
      have ht0_3 : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 0 (lagW3 3) = 0 := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
      simp only [ht0_0, ht0_1, ht0_2, ht0_3, neg_zero, zero_div, zero_smul, add_zero] at hR
      have h3u : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 3 = g₂ • Pi.single (lagW3 1) 1 := by
        funext v; simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
        · rw [tauUp_lt4_single_false_main R b (by decide) hlt,
            Pi.single_eq_of_ne (fun h ↦ absurd (h ▸ hlt) (by decide)), mul_zero]
        · by_cases htop : v = top4V
          · subst htop; rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 1), mul_zero]
          · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
            rw [hW23]; rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
                Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 1)]; ring
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 2 (by decide) (by decide),
                Pi.single_eq_same]; simp [g02]
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
                Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 1)]; ring
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
                Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 1)]; ring
      rw [hR, tauUp_add_02, tauUp_smul_02, h3u, hc0]
      funext v
      simp [embed8, T30_vec, e8, v8V, Fin.sum_univ_succ]; field_simp [hg0]; ring
    · -- k = 2: v8V 2 = lagW3 0 -> (1/g₀) * c0
      have hR := R0_02_single_lagW3_main R b g₀ 0
      rw [show Fin.insertNth (0 : Fin 5) false (lagW3 0) = ![false, false, true, true, true] by decide] at hR
      change tauUp R b (R0_02 R b g₀ (Pi.single (lagW3 0) 1)) 3 = _
      rw [hR, tauUp_smul_02, hc0]
      funext v
      simp [embed8, T30_vec, e8, v8V, Fin.sum_univ_succ]; field_simp [hg0]; ring
    · -- k = 3: v8V 3 = w2V 3 = 1001 -> u₅ = 11001
      have hR := R0_02_single_le2_main R b g₀ ![true, true, false, false, true] (by decide) (by decide)
      have hrem : Fin.removeNth (0 : Fin 5) ![true, true, false, false, true] = v8V 3 := by decide
      rw [hrem] at hR
      have ht0_0 : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 0 (lagW3 0) = 0 := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
      have ht0_1 : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 0 (lagW3 1) = g₂ := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide),
          sum_w3_single_eq_single_main 2 (by decide) (by decide)]; simp [g02]
      have ht0_2 : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 0 (lagW3 2) = g₂ := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide),
          sum_w3_single_eq_single_main 2 (by decide) (by decide)]; simp [g02]
      have ht0_3 : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 0 (lagW3 3) = 0 := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
      simp only [ht0_0, ht0_1, ht0_2, ht0_3, neg_zero, zero_div, zero_smul, add_zero] at hR
      have h3u : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 3 = g₂ • Pi.single (lagW3 2) 1 := by
        funext v; simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
        · rw [tauUp_lt4_single_false_main R b (by decide) hlt,
            Pi.single_eq_of_ne (fun h ↦ absurd (h ▸ hlt) (by decide)), mul_zero]
        · by_cases htop : v = top4V
          · subst htop; rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 2), mul_zero]
          · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
            rw [hW23]; rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
                Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 2)]; ring
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
                Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 2)]; ring
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 2 (by decide) (by decide),
                Pi.single_eq_same]; simp [g02]
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
                Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 2)]; ring
      rw [hR, tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, h3u, hc1, hc2]
      funext v
      simp [embed8, T30_vec, e8, v8V, Fin.sum_univ_succ]; field_simp [hg0]; ring
    · -- k = 4: v8V 4 = lagW3 1 -> (1/g₀) * c1
      have hR := R0_02_single_lagW3_main R b g₀ 1
      rw [show Fin.insertNth (0 : Fin 5) false (lagW3 1) = ![false, true, false, true, true] by decide] at hR
      change tauUp R b (R0_02 R b g₀ (Pi.single (lagW3 1) 1)) 3 = _
      rw [hR, tauUp_smul_02, hc1]
      funext v
      simp [embed8, T30_vec, e8, v8V, Fin.sum_univ_succ]; field_simp [hg0]
    · -- k = 5: v8V 5 = lagW3 2 -> (1/g₀) * c2
      have hR := R0_02_single_lagW3_main R b g₀ 2
      rw [show Fin.insertNth (0 : Fin 5) false (lagW3 2) = ![false, true, true, false, true] by decide] at hR
      change tauUp R b (R0_02 R b g₀ (Pi.single (lagW3 2) 1)) 3 = _
      rw [hR, tauUp_smul_02, hc2]
      funext v
      simp [embed8, T30_vec, e8, v8V, Fin.sum_univ_succ]; field_simp [hg0]
    · -- k = 6: v8V 6 = w2V 2 = 0110 -> u₅ = 10110
      have hR := R0_02_single_le2_main R b g₀ ![true, false, true, true, false] (by decide) (by decide)
      have hrem : Fin.removeNth (0 : Fin 5) ![true, false, true, true, false] = v8V 6 := by decide
      rw [hrem] at hR
      have ht0 := h0_zero ![true, false, true, true, false] (by decide)
      simp only [ht0, neg_zero, zero_div, zero_smul, add_zero] at hR
      rw [hR]
      have h3 : tauUp R b (Pi.single ![true, false, true, true, false] (1 : K)) 3 = Pi.single (v8V 7) 1 := by
        funext v
        by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
        · rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
            show Fin.removeNth (3 : Fin 5) ![true, false, true, true, false] = v8V 7 by decide]
        · by_cases htop : v = top4V
          · subst htop; rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ v8V 7)]
          · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
            rw [hW23]
            refine Eq.trans ?_ (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ v8V 7) (1 : K)).symm
            fin_cases q <;>
              rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
      rw [h3]; funext v; simp [embed8, T30_vec, e8, Fin.sum_univ_succ]
    · -- k = 7: v8V 7 = w2V 4 = 1010 -> u₅ = 11010
      have hR := R0_02_single_le2_main R b g₀ ![true, true, false, true, false] (by decide) (by decide)
      have hrem : Fin.removeNth (0 : Fin 5) ![true, true, false, true, false] = v8V 7 := by decide
      rw [hrem] at hR
      have ht0_0 : tauUp R b (Pi.single ![true, true, false, true, false] (1 : K)) 0 (lagW3 0) = 0 := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
      have ht0_1 : tauUp R b (Pi.single ![true, true, false, true, false] (1 : K)) 0 (lagW3 1) = 0 := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
      have ht0_2 : tauUp R b (Pi.single ![true, true, false, true, false] (1 : K)) 0 (lagW3 2) = 0 := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
      have ht0_3 : tauUp R b (Pi.single ![true, true, false, true, false] (1 : K)) 0 (lagW3 3) = g₂ := by
        rw [hW23, sum_w2_single_eq_zero_main (by decide),
          sum_w3_single_eq_single_main 2 (by decide) (by decide)]; simp [g02]
      simp only [ht0_0, ht0_1, ht0_2, ht0_3, neg_zero, zero_div, zero_smul, add_zero] at hR
      have h3u : tauUp R b (Pi.single ![true, true, false, true, false] (1 : K)) 3 =
          Pi.single (w2V 5) 1 + g₂ • Pi.single (lagW3 3) 1 := by
        funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
        · rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
            show Fin.removeNth (3 : Fin 5) ![true, true, false, true, false] = w2V 5 by decide,
            Pi.single_eq_of_ne (fun h ↦ absurd (h ▸ hlt) (by decide) : v ≠ lagW3 3)]; ring
        · by_cases htop : v = top4V
          · subst htop
            rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ w2V 5),
              Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 3)]; ring
          · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
            rw [hW23, Pi.single_eq_of_ne (by revert q; decide : lagW3 q ≠ w2V 5)]
            rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
                Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 3)]; ring
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
                Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 3)]; ring
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
                Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 3)]; ring
            · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 2 (by decide) (by decide),
                Pi.single_eq_same]; simp [g02]
      rw [hR, tauUp_add_02, tauUp_smul_02, h3u, hc3]
      funext v
      simp [embed8, T30_vec, e8, v8V, Fin.sum_univ_succ]; field_simp [hg0]; ring
  -- Combine by linearity!
  unfold embed8
  rw [R0_02_sum_main, tauUp_sum_main]
  have hterm : ∑ k : Fin 8, tauUp R b (R0_02 R b g₀ (y k • Pi.single (v8V k) 1)) 3 =
      ∑ k : Fin 8, y k • (embed8 (T30_vec g₀ g₂ (e8 k)) +
        (if k = 7 then (1 : K) else 0) • Pi.single (w2V 5) 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [R0_02_smul_main, tauUp_smul_02, hbasis k]
  rw [hterm]
  have hy_lin : T30_vec g₀ g₂ y = ∑ k : Fin 8, y k • T30_vec g₀ g₂ (e8 k) := by
    funext j; fin_cases j <;> simp [T30_vec, e8, Fin.sum_univ_succ] <;> ring
  rw [hy_lin]
  funext v
  simp only [embed8, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
  ring

private theorem T30_iter_embed8_mem_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {y : Fin 8 → K} (hy : embed8 y ∈ kerImgClosure S03 R b) (n : ℕ) :
    embed8 ((T30_vec g₀ g₂)^[n] y) ∈ kerImgClosure S03 R b := by
  have h1100 := e1100_mem_kerImgClosure_02 R b a hW23
  induction n with
  | zero => exact hy
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have htop : embed8 ((T30_vec g₀ g₂)^[n] y) top4V = 0 := by
      simp only [embed8, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert k; decide : top4V ≠ v8V k), mul_zero]
    have hstep := T_step_mem_kerImgClosure_02 R b S03 a hg0 hW23 (i := 3) (by decide) (by decide) htop ih
    rw [tauUp3_R0_embed8_02 R b a hg0 hW23] at hstep
    simpa only [add_sub_cancel_right] using
      (kerImgClosure S03 R b).sub_mem hstep ((kerImgClosure S03 R b).smul_mem ((T30_vec g₀ g₂)^[n] y 7) h1100)

/-- Helper: `ker0(u₅) = tau_3(e_{u₅} - R0_02(tau_0(e_{u₅})))` for weight-2 `u₅` with `u₅ 0 = false`. -/
private theorem ker0_w2_eq_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (u₅ : Vertex 5) (hu0 : u₅ 0 = false) (hwt : Cube.weight u₅ = 2) :
    tauUp R b (Pi.single u₅ 1 - R0_02 R b g₀ (tauUp R b (Pi.single u₅ 1) 0)) 3 =
      tauUp R b (Pi.single u₅ 1) 3 -
      (tauUp R b (Pi.single u₅ 1) 0 (lagW3 0) / g₀) •
        tauUp R b (Pi.single ![false, false, true, true, true] 1) 3 -
      (tauUp R b (Pi.single u₅ 1) 0 (lagW3 1) / g₀) •
        tauUp R b (Pi.single ![false, true, false, true, true] 1) 3 -
      (tauUp R b (Pi.single u₅ 1) 0 (lagW3 2) / g₀) •
        tauUp R b (Pi.single ![false, true, true, false, true] 1) 3 -
      (tauUp R b (Pi.single u₅ 1) 0 (lagW3 3) / g₀) •
        tauUp R b (Pi.single ![false, true, true, true, false] 1) 3 := by
  have hη0 : (fun w₅ : Vertex 5 ↦ if w₅ 0 = true ∧ Cube.weight w₅ < 4 then
      tauUp R b (Pi.single u₅ (1 : K)) 0 (Fin.removeNth 0 w₅) else 0) = 0 := by
    funext w₅; rw [Pi.zero_apply]; split_ifs with hc
    · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true (Fin.removeNth 0 w₅) : Vertex 5) < 4 := by
        have heq : Fin.insertNth (0 : Fin 5) true (Fin.removeNth 0 w₅) = w₅ := by
          funext k; by_cases hk : k = 0
          · subst hk; simp [hc.1]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; rfl
        rw [heq]; exact hc.2
      exact tauUp_lt4_single_false_main R b hu0 hlt
    · rfl
  have hR : R0_02 R b g₀ (tauUp R b (Pi.single u₅ (1 : K)) 0) =
      (tauUp R b (Pi.single u₅ 1) 0 (lagW3 0) / g₀) • Pi.single ![false, false, true, true, true] 1 +
      (tauUp R b (Pi.single u₅ 1) 0 (lagW3 1) / g₀) • Pi.single ![false, true, false, true, true] 1 +
      (tauUp R b (Pi.single u₅ 1) 0 (lagW3 2) / g₀) • Pi.single ![false, true, true, false, true] 1 +
      (tauUp R b (Pi.single u₅ 1) 0 (lagW3 3) / g₀) • Pi.single ![false, true, true, true, false] 1 := by
    unfold R0_02; dsimp only; rw [hη0]
    have hz (q : Fin 4) : tauUp R b (0 : Vertex 5 → K) 0 (lagW3 q) = 0 := tauUp_zero R b 0 (lagW3 q)
    simp only [hz, sub_zero, zero_add]
  rw [hR, tauUp_sub_02, tauUp_add_02, tauUp_add_02, tauUp_add_02,
    tauUp_smul_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02]
  funext v; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

set_option maxHeartbeats 1200000 in
/-- Exact `ker0(u₅)` formulas for the 3 weight-2 `u₅` with `u₅ 3 = false` (`s0, s1, s2`)
and the 3 weight-2 `u₅` with `u₅ 3 = true` (`00011, 00110, 01010`), plus `s3, s4, s5`! -/
private theorem ker0_w2_seeds_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (∀ i : Fin 6, embed8 (seedV8 g₀ g₂ a i) ∈ kerImgClosure S03 R b) ∧
    (Pi.single (singV 3) (1 : K) + (-a 0 / g₀) • Pi.single (w2V 0) 1 +
      (-a 0 / g₀) • Pi.single (w2V 1) 1) ∈ kerImgClosure S03 R b ∧
    (Pi.single (singV 2) (1 : K) + (-a 2 / g₀) • Pi.single (w2V 0) 1 +
      (-a 0 / g₀) • Pi.single (w2V 2) 1) ∈ kerImgClosure S03 R b ∧
    (Pi.single (singV 1) (1 : K) + (-a 2 / g₀) • Pi.single (w2V 1) 1 +
      (-a 1 / g₀) • Pi.single (w2V 2) 1 + a 4 • Pi.single (lagW3 0) 1) ∈ kerImgClosure S03 R b := by
  have hc0 := tauUp3_w3_00111 R b a hW23
  have hc1 := tauUp3_w3_01011 R b a hW23
  have hc2 := tauUp3_w3_01101 R b a hW23
  have hc3 := tauUp3_w3_01110 R b a hW23
  have h1100 := e1100_mem_kerImgClosure_02 R b a hW23
  have hker0 (η : Vertex 5 → K) : tauUp R b (η - R0_02 R b g₀ (tauUp R b η 0)) 3 ∈ kerImgClosure S03 R b :=
    seed_ker0_mem_kerImgClosure_02 R b S03 a hg0 hW23 (i := 3) (by decide) (by decide) η
  have hTstep {w : Vertex 4 → K} (hwtop : w top4V = 0) (hw : w ∈ kerImgClosure S03 R b) :
      tauUp R b (R0_02 R b g₀ w) 3 ∈ kerImgClosure S03 R b :=
    T_step_mem_kerImgClosure_02 R b S03 a hg0 hW23 (i := 3) (by decide) (by decide) hwtop hw
  -- Helper: compute `tauUp · 3` on a weight-2 `u₅` (returns `Pi.single (removeNth 3 u₅) 1` if `u₅ 3 = true`, plus `W3` terms)
  have htau3_w2 (u₅ : Vertex 5) (hwt : Cube.weight u₅ = 2) (v_low : Vertex 4 → K)
      (hlow : ∀ v : Vertex 4, Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4 →
        tauUp R b (Pi.single u₅ (1 : K)) 3 v = v_low v)
      (hv_ge : ∀ v : Vertex 4, ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4 → v_low v = 0)
      (c0 c1 c2 c3 : K)
      (h0 : tauUp R b (Pi.single u₅ (1 : K)) 3 (lagW3 0) = c0)
      (h1 : tauUp R b (Pi.single u₅ (1 : K)) 3 (lagW3 1) = c1)
      (h2 : tauUp R b (Pi.single u₅ (1 : K)) 3 (lagW3 2) = c2)
      (h3 : tauUp R b (Pi.single u₅ (1 : K)) 3 (lagW3 3) = c3) :
      tauUp R b (Pi.single u₅ (1 : K)) 3 =
        v_low + c0 • Pi.single (lagW3 0) 1 + c1 • Pi.single (lagW3 1) 1 +
        c2 • Pi.single (lagW3 2) 1 + c3 • Pi.single (lagW3 3) 1 := by
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
    · rw [hlow v hlt,
        Pi.single_eq_of_ne (fun h ↦ absurd (h ▸ hlt) (by decide)),
        Pi.single_eq_of_ne (fun h ↦ absurd (h ▸ hlt) (by decide)),
        Pi.single_eq_of_ne (fun h ↦ absurd (h ▸ hlt) (by decide)),
        Pi.single_eq_of_ne (fun h ↦ absurd (h ▸ hlt) (by decide))]; ring
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top, hv_ge top4V hlt,
          Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 0),
          Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 1),
          Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 2),
          Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 3)]; ring
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
        rw [hv_ge (lagW3 q) hlt]
        rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
        · rw [h0, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 1),
            Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 2),
            Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 3)]; ring
        · rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 0),
            Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 2),
            Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 3)]; ring
        · rw [h2, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 0),
            Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 1),
            Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 3)]; ring
        · rw [h3, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 0),
            Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 1),
            Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 2)]; ring
  -- 1. `s0 = ker0(00101)`
  have hs0 : embed8 (seedV8 g₀ g₂ a 0) ∈ kerImgClosure S03 R b := by
    let u₅ : Vertex 5 := ![false, false, true, false, true]
    have hm := hker0 (Pi.single u₅ 1)
    rw [ker0_w2_eq_02 R b a hW23 u₅ (by decide) (by decide)] at hm
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = a 1 := by
      rw [hW23, sum_w2_single_eq_single_main 1 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = a 0 := by
      rw [hW23, sum_w2_single_eq_single_main 0 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 = a 1 • Pi.single (lagW3 0) 1 + a 1 • Pi.single (lagW3 1) 1 := by
      have h := htau3_w2 u₅ (by decide) 0 (fun v hlt ↦ tauUp_lt4_single_false_main R b (by decide) hlt)
        (fun _ _ ↦ rfl) (a 1) (a 1) 0 0
        (by rw [hW23, sum_w2_single_eq_single_main 1 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 1 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
      rw [h]; funext v; simp
    have heq : tauUp R b (Pi.single u₅ (1 : K)) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 0) / g₀) • tauUp R b (Pi.single ![false, false, true, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 1) / g₀) • tauUp R b (Pi.single ![false, true, false, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 2) / g₀) • tauUp R b (Pi.single ![false, true, true, false, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 3) / g₀) • tauUp R b (Pi.single ![false, true, true, true, false] 1) 3 =
        embed8 (seedV8 g₀ g₂ a 0) := by
      rw [t0_0, t0_1, t0_2, t0_3, t3, hc0, hc1, hc2, hc3]
      funext v
      simp only [embed8, seedV8, v8V, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_div, zero_smul, zero_mul, mul_zero, add_zero, zero_add]
      field_simp [hg0]; ring
    rwa [heq] at hm
  -- 2. `s1 = ker0(01001)`
  have hs1 : embed8 (seedV8 g₀ g₂ a 1) ∈ kerImgClosure S03 R b := by
    let u₅ : Vertex 5 := ![false, true, false, false, true]
    have hm := hker0 (Pi.single u₅ 1)
    rw [ker0_w2_eq_02 R b a hW23 u₅ (by decide) (by decide)] at hm
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = a 1 := by
      rw [hW23, sum_w2_single_eq_single_main 1 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = a 1 := by
      rw [hW23, sum_w2_single_eq_single_main 1 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 = a 3 • Pi.single (lagW3 0) 1 + a 1 • Pi.single (lagW3 2) 1 := by
      have h := htau3_w2 u₅ (by decide) 0 (fun v hlt ↦ tauUp_lt4_single_false_main R b (by decide) hlt)
        (fun _ _ ↦ rfl) (a 3) 0 (a 1) 0
        (by rw [hW23, sum_w2_single_eq_single_main 3 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 1 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
      rw [h]; funext v; simp
    have heq : tauUp R b (Pi.single u₅ (1 : K)) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 0) / g₀) • tauUp R b (Pi.single ![false, false, true, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 1) / g₀) • tauUp R b (Pi.single ![false, true, false, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 2) / g₀) • tauUp R b (Pi.single ![false, true, true, false, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 3) / g₀) • tauUp R b (Pi.single ![false, true, true, true, false] 1) 3 =
        embed8 (seedV8 g₀ g₂ a 1) := by
      rw [t0_0, t0_1, t0_2, t0_3, t3, hc0, hc1, hc2, hc3]
      funext v
      simp only [embed8, seedV8, v8V, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_div, zero_smul, zero_mul, mul_zero, add_zero, zero_add]
      field_simp [hg0]; ring
    rwa [heq] at hm
  -- 3. `s2 = ker0(01100)`
  have hs2 : embed8 (seedV8 g₀ g₂ a 2) ∈ kerImgClosure S03 R b := by
    let u₅ : Vertex 5 := ![false, true, true, false, false]
    have hm := hker0 (Pi.single u₅ 1)
    rw [ker0_w2_eq_02 R b a hW23 u₅ (by decide) (by decide)] at hm
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = a 2 := by
      rw [hW23, sum_w2_single_eq_single_main 2 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = a 2 := by
      rw [hW23, sum_w2_single_eq_single_main 2 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 = a 5 • Pi.single (lagW3 0) 1 + a 2 • Pi.single (lagW3 3) 1 := by
      have h := htau3_w2 u₅ (by decide) 0 (fun v hlt ↦ tauUp_lt4_single_false_main R b (by decide) hlt)
        (fun _ _ ↦ rfl) (a 5) 0 0 (a 2)
        (by rw [hW23, sum_w2_single_eq_single_main 5 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 2 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
      rw [h]; funext v; simp
    have heq : tauUp R b (Pi.single u₅ (1 : K)) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 0) / g₀) • tauUp R b (Pi.single ![false, false, true, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 1) / g₀) • tauUp R b (Pi.single ![false, true, false, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 2) / g₀) • tauUp R b (Pi.single ![false, true, true, false, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 3) / g₀) • tauUp R b (Pi.single ![false, true, true, true, false] 1) 3 =
        embed8 (seedV8 g₀ g₂ a 2) := by
      rw [t0_0, t0_1, t0_2, t0_3, t3, hc0, hc1, hc2, hc3]
      funext v
      simp only [embed8, seedV8, v8V, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_div, zero_smul, zero_mul, mul_zero, add_zero, zero_add]
      field_simp [hg0]; ring
    rwa [heq] at hm
  -- 4. `ker0(00011)` and `s3 = T30(ker0(00011))`!
  have hk_00011 : (Pi.single (singV 3) (1 : K) + (-a 0 / g₀) • Pi.single (w2V 0) 1 +
      (-a 0 / g₀) • Pi.single (w2V 1) 1) ∈ kerImgClosure S03 R b := by
    let u₅ : Vertex 5 := ![false, false, false, true, true]
    have hm := hker0 (Pi.single u₅ 1)
    rw [ker0_w2_eq_02 R b a hW23 u₅ (by decide) (by decide)] at hm
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = a 0 := by
      rw [hW23, sum_w2_single_eq_single_main 0 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = a 0 := by
      rw [hW23, sum_w2_single_eq_single_main 0 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 =
        Pi.single (singV 3) 1 + a 0 • Pi.single (lagW3 0) 1 + a 0 • Pi.single (lagW3 1) 1 +
        a 0 • Pi.single (lagW3 2) 1 := by
      have h := htau3_w2 u₅ (by decide) (Pi.single (singV 3) 1)
        (fun v hlt ↦ by
          rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
            show Fin.removeNth (3 : Fin 5) u₅ = singV 3 by decide])
        (fun v hge ↦ Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (fun h ↦ hge (by rw [h]; decide)) (1 : K))
        (a 0) (a 0) (a 0) 0
        (by rw [hW23, sum_w2_single_eq_single_main 0 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 0 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 0 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
      rw [h]; funext v; simp
    have heq : tauUp R b (Pi.single u₅ (1 : K)) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 0) / g₀) • tauUp R b (Pi.single ![false, false, true, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 1) / g₀) • tauUp R b (Pi.single ![false, true, false, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 2) / g₀) • tauUp R b (Pi.single ![false, true, true, false, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 3) / g₀) • tauUp R b (Pi.single ![false, true, true, true, false] 1) 3 =
        Pi.single (singV 3) 1 + (-a 0 / g₀) • Pi.single (w2V 0) 1 + (-a 0 / g₀) • Pi.single (w2V 1) 1 := by
      rw [t0_0, t0_1, t0_2, t0_3, t3, hc0, hc1, hc2, hc3]
      funext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_div, zero_smul, add_zero, sub_zero]; field_simp [hg0]; ring
    rwa [heq] at hm
  -- `T30(singV 3)`!
  have hT30_sing3 : tauUp R b (R0_02 R b g₀ (Pi.single (singV 3) 1)) 3 =
      (-a 3 / g₀) • Pi.single (w2V 0) 1 + (-a 3 / g₀) • Pi.single (w2V 1) 1 +
      (-a 3 - a 3 * g₂ / g₀) • Pi.single (lagW3 0) 1 := by
    let u₅ : Vertex 5 := ![true, false, false, false, true]
    have hR := R0_02_single_le2_main R b g₀ u₅ (by decide) (by decide)
    rw [show Fin.removeNth (0 : Fin 5) u₅ = singV 3 by decide] at hR
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = a 3 := by
      rw [hW23, sum_w2_single_eq_single_main 3 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = a 3 := by
      rw [hW23, sum_w2_single_eq_single_main 3 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = a 3 := by
      rw [hW23, sum_w2_single_eq_single_main 3 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 =
        a 3 • Pi.single (lagW3 1) 1 + a 3 • Pi.single (lagW3 2) 1 := by
      have h := htau3_w2 u₅ (by decide) 0 (fun v hlt ↦ tauUp_lt4_single_false_main R b (by decide) hlt)
        (fun _ _ ↦ rfl) 0 (a 3) (a 3) 0
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 3 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 3 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
      rw [h]; funext v; simp
    rw [hR, t0_0, t0_1, t0_2, t0_3]
    simp only [neg_zero, zero_div, zero_smul, add_zero]
    rw [tauUp_add_02, tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02,
      t3, hc0, hc1, hc2]
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
  have hs3 : embed8 (seedV8 g₀ g₂ a 3) ∈ kerImgClosure S03 R b := by
    have htop : (Pi.single (singV 3) (1 : K) + (-a 0 / g₀) • Pi.single (w2V 0) 1 +
        (-a 0 / g₀) • Pi.single (w2V 1) 1 : Vertex 4 → K) top4V = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by decide : top4V ≠ singV 3),
        Pi.single_eq_of_ne (by decide : top4V ≠ w2V 0),
        Pi.single_eq_of_ne (by decide : top4V ≠ w2V 1)]; ring
    have hstep := hTstep htop hk_00011
    have h01 : (-a 0 / g₀) • Pi.single (w2V 0) (1 : K) + (-a 0 / g₀) • Pi.single (w2V 1) 1 =
        embed8 ![-a 0 / g₀, -a 0 / g₀, 0, 0, 0, 0, 0, 0] := by
      funext v; simp [embed8, v8V, Fin.sum_univ_succ]
    rw [add_assoc, h01, R0_02_add_main, tauUp_add_02, hT30_sing3,
      tauUp3_R0_embed8_02 R b a hg0 hW23] at hstep
    have heq : ((-a 3 / g₀) • Pi.single (w2V 0) 1 + (-a 3 / g₀) • Pi.single (w2V 1) 1 +
        (-a 3 - a 3 * g₂ / g₀) • Pi.single (lagW3 0) 1 +
        (embed8 (T30_vec g₀ g₂ ![-a 0 / g₀, -a 0 / g₀, 0, 0, 0, 0, 0, 0]) +
          (![-a 0 / g₀, -a 0 / g₀, 0, 0, 0, 0, 0, 0] : Fin 8 → K) 7 • Pi.single (w2V 5) 1)) =
        embed8 (seedV8 g₀ g₂ a 3) := by
      funext v
      simp only [embed8, T30_vec, seedV8, v8V, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_mul, mul_zero, add_zero, zero_add]
      field_simp [hg0]; ring
    rwa [heq] at hstep
  -- 5. `ker0(00110)` and `s4 = T30^2(ker0(00110)) + (a 0 / g₀) • e1100`!
  have hk_00110 : (Pi.single (singV 2) (1 : K) + (-a 2 / g₀) • Pi.single (w2V 0) 1 +
      (-a 0 / g₀) • Pi.single (w2V 2) 1) ∈ kerImgClosure S03 R b := by
    let u₅ : Vertex 5 := ![false, false, true, true, false]
    have hm := hker0 (Pi.single u₅ 1)
    rw [ker0_w2_eq_02 R b a hW23 u₅ (by decide) (by decide)] at hm
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = a 2 := by
      rw [hW23, sum_w2_single_eq_single_main 2 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = a 0 := by
      rw [hW23, sum_w2_single_eq_single_main 0 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 =
        Pi.single (singV 2) 1 + a 2 • Pi.single (lagW3 0) 1 + a 2 • Pi.single (lagW3 1) 1 +
        a 0 • Pi.single (lagW3 3) 1 := by
      have h := htau3_w2 u₅ (by decide) (Pi.single (singV 2) 1)
        (fun v hlt ↦ by
          rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
            show Fin.removeNth (3 : Fin 5) u₅ = singV 2 by decide])
        (fun v hge ↦ Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (fun h ↦ hge (by rw [h]; decide)) (1 : K))
        (a 2) (a 2) 0 (a 0)
        (by rw [hW23, sum_w2_single_eq_single_main 2 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 2 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 0 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
      rw [h]; funext v; simp
    have heq : tauUp R b (Pi.single u₅ (1 : K)) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 0) / g₀) • tauUp R b (Pi.single ![false, false, true, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 1) / g₀) • tauUp R b (Pi.single ![false, true, false, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 2) / g₀) • tauUp R b (Pi.single ![false, true, true, false, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 3) / g₀) • tauUp R b (Pi.single ![false, true, true, true, false] 1) 3 =
        Pi.single (singV 2) 1 + (-a 2 / g₀) • Pi.single (w2V 0) 1 + (-a 0 / g₀) • Pi.single (w2V 2) 1 := by
      rw [t0_0, t0_1, t0_2, t0_3, t3, hc0, hc1, hc2, hc3]
      funext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_div, zero_smul, add_zero, sub_zero]; field_simp [hg0]; ring
    rwa [heq] at hm
  -- `T30(singV 2)` and `T30(singV 0)`!
  have hT30_sing2 : tauUp R b (R0_02 R b g₀ (Pi.single (singV 2) 1)) 3 =
      Pi.single (singV 0) 1 + (-a 4 / g₀) • Pi.single (w2V 0) 1 + (-a 4 / g₀) • Pi.single (w2V 1) 1 +
      (-a 3 / g₀) • Pi.single (w2V 2) 1 + (-a 4) • Pi.single (lagW3 0) 1 := by
    let u₅ : Vertex 5 := ![true, false, false, true, false]
    have hR := R0_02_single_le2_main R b g₀ u₅ (by decide) (by decide)
    rw [show Fin.removeNth (0 : Fin 5) u₅ = singV 2 by decide] at hR
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = a 4 := by
      rw [hW23, sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = a 4 := by
      rw [hW23, sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = a 3 := by
      rw [hW23, sum_w2_single_eq_single_main 3 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 =
        Pi.single (singV 0) 1 + a 4 • Pi.single (lagW3 1) 1 + a 4 • Pi.single (lagW3 2) 1 +
        a 3 • Pi.single (lagW3 3) 1 := by
      have h := htau3_w2 u₅ (by decide) (Pi.single (singV 0) 1)
        (fun v hlt ↦ by
          rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
            show Fin.removeNth (3 : Fin 5) u₅ = singV 0 by decide])
        (fun v hge ↦ Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (fun h ↦ hge (by rw [h]; decide)) (1 : K))
        0 (a 4) (a 4) (a 3)
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 3 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
      rw [h]; funext v; simp
    rw [hR, t0_0, t0_1, t0_2, t0_3]
    simp only [neg_zero, zero_div, zero_smul, add_zero]
    rw [tauUp_add_02, tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02,
      t3, hc0, hc1, hc3]
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
  have hT30_sing0 : tauUp R b (R0_02 R b g₀ (Pi.single (singV 0) 1)) 3 =
      (-a 5 / g₀) • Pi.single (w2V 1) 1 + (-a 5 / g₀) • Pi.single (w2V 2) 1 +
      (-a 5 * g₂ / g₀) • Pi.single (lagW3 0) 1 := by
    let u₅ : Vertex 5 := ![true, true, false, false, false]
    have hR := R0_02_single_le2_main R b g₀ u₅ (by decide) (by decide)
    rw [show Fin.removeNth (0 : Fin 5) u₅ = singV 0 by decide] at hR
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = a 5 := by
      rw [hW23, sum_w2_single_eq_single_main 5 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = a 5 := by
      rw [hW23, sum_w2_single_eq_single_main 5 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = a 5 := by
      rw [hW23, sum_w2_single_eq_single_main 5 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 =
        a 5 • Pi.single (lagW3 2) 1 + a 5 • Pi.single (lagW3 3) 1 := by
      have h := htau3_w2 u₅ (by decide) 0 (fun v hlt ↦ tauUp_lt4_single_false_main R b (by decide) hlt)
        (fun _ _ ↦ rfl) 0 0 (a 5) (a 5)
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 5 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 5 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
      rw [h]; funext v; simp
    rw [hR, t0_0, t0_1, t0_2, t0_3]
    simp only [neg_zero, zero_div, zero_smul, add_zero]
    rw [tauUp_add_02, tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02,
      t3, hc1, hc2, hc3]
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
  have hs4 : embed8 (seedV8 g₀ g₂ a 4) ∈ kerImgClosure S03 R b := by
    have htop1 : (Pi.single (singV 2) (1 : K) + (-a 2 / g₀) • Pi.single (w2V 0) 1 +
        (-a 0 / g₀) • Pi.single (w2V 2) 1 : Vertex 4 → K) top4V = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by decide : top4V ≠ singV 2),
        Pi.single_eq_of_ne (by decide : top4V ≠ w2V 0),
        Pi.single_eq_of_ne (by decide : top4V ≠ w2V 2)]; ring
    have hstep1 := hTstep htop1 hk_00110
    have h02 : (-a 2 / g₀) • Pi.single (w2V 0) (1 : K) + (-a 0 / g₀) • Pi.single (w2V 2) 1 =
        embed8 ![-a 2 / g₀, 0, 0, 0, 0, 0, -a 0 / g₀, 0] := by
      funext v; simp [embed8, v8V, Fin.sum_univ_succ]
    rw [add_assoc, h02, R0_02_add_main, tauUp_add_02, hT30_sing2,
      tauUp3_R0_embed8_02 R b a hg0 hW23] at hstep1
    set y1 : Fin 8 → K := ![-a 4 / g₀, -a 4 / g₀, -a 4, -a 2 / g₀, 0, 0, -a 3 / g₀, -a 0 / g₀]
    have hstep1_eq : (Pi.single (singV 0) 1 + (-a 4 / g₀) • Pi.single (w2V 0) 1 +
        (-a 4 / g₀) • Pi.single (w2V 1) 1 + (-a 3 / g₀) • Pi.single (w2V 2) 1 +
        (-a 4) • Pi.single (lagW3 0) 1 +
        (embed8 (T30_vec g₀ g₂ ![-a 2 / g₀, 0, 0, 0, 0, 0, -a 0 / g₀, 0]) +
          (![-a 2 / g₀, 0, 0, 0, 0, 0, -a 0 / g₀, 0] : Fin 8 → K) 7 • Pi.single (w2V 5) 1)) =
        Pi.single (singV 0) 1 + embed8 y1 := by
      funext v
      simp only [embed8, T30_vec, y1, v8V, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_mul, mul_zero, add_zero, zero_add]
      ring
    rw [hstep1_eq] at hstep1
    have htop2 : (Pi.single (singV 0) (1 : K) + embed8 y1 : Vertex 4 → K) top4V = 0 := by
      simp only [Pi.add_apply, embed8, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by decide : top4V ≠ singV 0), zero_add]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert k; decide : top4V ≠ v8V k), mul_zero]
    have hstep2 := hTstep htop2 hstep1
    rw [R0_02_add_main, tauUp_add_02, hT30_sing0, tauUp3_R0_embed8_02 R b a hg0 hW23] at hstep2
    have hsub := (kerImgClosure S03 R b).sub_mem hstep2 ((kerImgClosure S03 R b).smul_mem (y1 7) h1100)
    have heq : ((-a 5 / g₀) • Pi.single (w2V 1) 1 + (-a 5 / g₀) • Pi.single (w2V 2) 1 +
        (-a 5 * g₂ / g₀) • Pi.single (lagW3 0) 1 +
        (embed8 (T30_vec g₀ g₂ y1) + y1 7 • Pi.single (w2V 5) 1) - y1 7 • Pi.single (w2V 5) 1) =
        embed8 (seedV8 g₀ g₂ a 4) := by
      funext v
      simp only [embed8, T30_vec, y1, seedV8, v8V, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_mul, mul_zero, add_zero, zero_add]
      field_simp [hg0]; ring
    rwa [heq] at hsub
  -- 6. `ker0(01010)` and `s5 = T30(ker0(01010))`!
  have hk_01010 : (Pi.single (singV 1) (1 : K) + (-a 2 / g₀) • Pi.single (w2V 1) 1 +
      (-a 1 / g₀) • Pi.single (w2V 2) 1 + a 4 • Pi.single (lagW3 0) 1) ∈ kerImgClosure S03 R b := by
    let u₅ : Vertex 5 := ![false, true, false, true, false]
    have hm := hker0 (Pi.single u₅ 1)
    rw [ker0_w2_eq_02 R b a hW23 u₅ (by decide) (by decide)] at hm
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = a 2 := by
      rw [hW23, sum_w2_single_eq_single_main 2 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = a 1 := by
      rw [hW23, sum_w2_single_eq_single_main 1 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 =
        Pi.single (singV 1) 1 + a 4 • Pi.single (lagW3 0) 1 + a 2 • Pi.single (lagW3 2) 1 +
        a 1 • Pi.single (lagW3 3) 1 := by
      have h := htau3_w2 u₅ (by decide) (Pi.single (singV 1) 1)
        (fun v hlt ↦ by
          rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
            show Fin.removeNth (3 : Fin 5) u₅ = singV 1 by decide])
        (fun v hge ↦ Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (fun h ↦ hge (by rw [h]; decide)) (1 : K))
        (a 4) 0 (a 2) (a 1)
        (by rw [hW23, sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 2 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 1 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
      rw [h]; funext v; simp
    have heq : tauUp R b (Pi.single u₅ (1 : K)) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 0) / g₀) • tauUp R b (Pi.single ![false, false, true, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 1) / g₀) • tauUp R b (Pi.single ![false, true, false, true, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 2) / g₀) • tauUp R b (Pi.single ![false, true, true, false, true] 1) 3 -
        (tauUp R b (Pi.single u₅ 1) 0 (lagW3 3) / g₀) • tauUp R b (Pi.single ![false, true, true, true, false] 1) 3 =
        Pi.single (singV 1) 1 + (-a 2 / g₀) • Pi.single (w2V 1) 1 +
          (-a 1 / g₀) • Pi.single (w2V 2) 1 + a 4 • Pi.single (lagW3 0) 1 := by
      rw [t0_0, t0_1, t0_2, t0_3, t3, hc0, hc1, hc2, hc3]
      funext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_div, zero_smul, add_zero, sub_zero]; field_simp [hg0]; ring
    rwa [heq] at hm
  -- `T30(singV 1)`!
  have hT30_sing1 : tauUp R b (R0_02 R b g₀ (Pi.single (singV 1) 1)) 3 =
      (-a 5 / g₀) • Pi.single (w2V 0) 1 + (-a 4 / g₀) • Pi.single (w2V 2) 1 +
      (-a 5 - a 4 * g₂ / g₀) • Pi.single (lagW3 0) 1 := by
    let u₅ : Vertex 5 := ![true, false, true, false, false]
    have hR := R0_02_single_le2_main R b g₀ u₅ (by decide) (by decide)
    rw [show Fin.removeNth (0 : Fin 5) u₅ = singV 1 by decide] at hR
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = a 5 := by
      rw [hW23, sum_w2_single_eq_single_main 5 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = a 4 := by
      rw [hW23, sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = a 4 := by
      rw [hW23, sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 =
        a 5 • Pi.single (lagW3 1) 1 + a 4 • Pi.single (lagW3 3) 1 := by
      have h := htau3_w2 u₅ (by decide) 0 (fun v hlt ↦ tauUp_lt4_single_false_main R b (by decide) hlt)
        (fun _ _ ↦ rfl) 0 (a 5) 0 (a 4)
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 5 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
        (by rw [hW23, sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero])
      rw [h]; funext v; simp
    rw [hR, t0_0, t0_1, t0_2, t0_3]
    simp only [neg_zero, zero_div, zero_smul, add_zero]
    rw [tauUp_add_02, tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02,
      t3, hc0, hc2, hc3]
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
  have hs5 : embed8 (seedV8 g₀ g₂ a 5) ∈ kerImgClosure S03 R b := by
    have htop : (Pi.single (singV 1) (1 : K) + (-a 2 / g₀) • Pi.single (w2V 1) 1 +
        (-a 1 / g₀) • Pi.single (w2V 2) 1 + a 4 • Pi.single (lagW3 0) 1 : Vertex 4 → K) top4V = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by decide : top4V ≠ singV 1),
        Pi.single_eq_of_ne (by decide : top4V ≠ w2V 1),
        Pi.single_eq_of_ne (by decide : top4V ≠ w2V 2),
        Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 0)]; ring
    have hstep := hTstep htop hk_01010
    have hrest : (-a 2 / g₀) • Pi.single (w2V 1) (1 : K) + (-a 1 / g₀) • Pi.single (w2V 2) 1 +
        a 4 • Pi.single (lagW3 0) 1 = embed8 ![0, -a 2 / g₀, a 4, 0, 0, 0, -a 1 / g₀, 0] := by
      funext v; simp [embed8, v8V, Fin.sum_univ_succ]; ring
    have hreassoc : Pi.single (singV 1) (1 : K) + (-a 2 / g₀) • Pi.single (w2V 1) 1 +
        (-a 1 / g₀) • Pi.single (w2V 2) 1 + a 4 • Pi.single (lagW3 0) 1 =
        Pi.single (singV 1) 1 + embed8 ![0, -a 2 / g₀, a 4, 0, 0, 0, -a 1 / g₀, 0] := by
      rw [← hrest]; abel
    rw [hreassoc, R0_02_add_main, tauUp_add_02, hT30_sing1,
      tauUp3_R0_embed8_02 R b a hg0 hW23] at hstep
    have heq : ((-a 5 / g₀) • Pi.single (w2V 0) 1 + (-a 4 / g₀) • Pi.single (w2V 2) 1 +
        (-a 5 - a 4 * g₂ / g₀) • Pi.single (lagW3 0) 1 +
        (embed8 (T30_vec g₀ g₂ ![0, -a 2 / g₀, a 4, 0, 0, 0, -a 1 / g₀, 0]) +
          (![0, -a 2 / g₀, a 4, 0, 0, 0, -a 1 / g₀, 0] : Fin 8 → K) 7 • Pi.single (w2V 5) 1)) =
        embed8 (seedV8 g₀ g₂ a 5) := by
      funext v
      simp only [embed8, T30_vec, seedV8, v8V, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_mul, mul_zero, add_zero, zero_add]
      field_simp [hg0]; ring
    rwa [heq] at hstep
  refine ⟨fun i ↦ ?_, hk_00011, hk_00110, hk_01010⟩
  fin_cases i
  · exact hs0
  · exact hs1
  · exact hs2
  · exact hs3
  · exact hs4
  · exact hs5

/-! ### Section 2: `V8` Full-Span ⇒ Full-14 Closure ⇒ Case A Kill -/

private theorem e8_mem_of_det_ne_zero_02 {U : Submodule K (Vertex 4 → K)}
    {M : Matrix (Fin 8) (Fin 8) K} (hdet : M.det ≠ 0)
    (hrows : ∀ j : Fin 8, embed8 (M j) ∈ U) (k : Fin 8) :
    Pi.single (v8V k) (1 : K) ∈ U := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let v : Fin 8 → K := fun j ↦ M⁻¹ k j
  have hcomb : ∑ j : Fin 8, v j • M j = e8 k := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, e8]
    have hmul : (M⁻¹ * M) k l = (1 : Matrix (Fin 8) (Fin 8) K) k l := by
      rw [Matrix.nonsing_inv_mul _ hunit]
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [hmul, Pi.single_apply]
    by_cases hkl : l = k
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  have hmem : embed8 (∑ j : Fin 8, v j • M j) ∈ U := by
    have heq : embed8 (∑ j : Fin 8, v j • M j) = ∑ j : Fin 8, v j • embed8 (M j) := by
      have hlin : ∀ s : Finset (Fin 8),
          embed8 (∑ j ∈ s, v j • M j) = ∑ j ∈ s, v j • embed8 (M j) := by
        intro s; induction s using Finset.induction_on with
        | empty => funext u; simp [embed8]
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, embed8_add, embed8_smul, ih]
      exact hlin Finset.univ
    rw [heq]
    exact U.sum_mem fun j _ ↦ U.smul_mem _ (hrows j)
  rw [hcomb, embed8_e8] at hmem
  exact hmem

/-- **Full-14 Closure from `V8`:** once all 8 basis vectors of `V8` lie in `kerImgClosure S03 R b`,
EVERY `w` with `w top4V = 0 ∧ w (lagW3 3) = 0` lies in `kerImgClosure S03 R b`! -/
private theorem kerImgClosure_full14_of_v8_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hv8 : ∀ k : Fin 8, Pi.single (v8V k) (1 : K) ∈ kerImgClosure S03 R b) :
    ∀ w : Vertex 4 → K, w top4V = 0 → w (lagW3 3) = 0 → w ∈ kerImgClosure S03 R b := by
  set U := kerImgClosure S03 R b
  have h1100 : (Pi.single (w2V 5) (1 : K) : Vertex 4 → K) ∈ U :=
    e1100_mem_kerImgClosure_02 R b a hW23
  obtain ⟨_, hk_00011, hk_00110, hk_01010⟩ := ker0_w2_seeds_02 R b a hg0 hW23
  have hw2_0 : Pi.single (w2V 0) (1 : K) ∈ U := hv8 0
  have hw2_1 : Pi.single (w2V 1) (1 : K) ∈ U := hv8 1
  have hlag0 : Pi.single (lagW3 0) (1 : K) ∈ U := hv8 2
  have hw2_3 : Pi.single (w2V 3) (1 : K) ∈ U := hv8 3
  have hlag1 : Pi.single (lagW3 1) (1 : K) ∈ U := hv8 4
  have hlag2 : Pi.single (lagW3 2) (1 : K) ∈ U := hv8 5
  have hw2_2 : Pi.single (w2V 2) (1 : K) ∈ U := hv8 6
  have hw2_4 : Pi.single (w2V 4) (1 : K) ∈ U := hv8 7
  -- `singV 3`, `singV 2`, `singV 1` immediately by subtracting `V8` terms from `hk_00011/00110/01010`!
  have hsing3 : Pi.single (singV 3) (1 : K) ∈ U := by
    have h1 := U.sub_mem hk_00011 (U.smul_mem (-a 0 / g₀) hw2_1)
    have h2 := U.sub_mem h1 (U.smul_mem (-a 0 / g₀) hw2_0)
    simpa only [add_sub_cancel_right] using h2
  have hsing2 : Pi.single (singV 2) (1 : K) ∈ U := by
    have h1 := U.sub_mem hk_00110 (U.smul_mem (-a 0 / g₀) hw2_2)
    have h2 := U.sub_mem h1 (U.smul_mem (-a 2 / g₀) hw2_0)
    simpa only [add_sub_cancel_right] using h2
  have hsing1 : Pi.single (singV 1) (1 : K) ∈ U := by
    have h1 := U.sub_mem hk_01010 (U.smul_mem (a 4) hlag0)
    have h2 := U.sub_mem h1 (U.smul_mem (-a 1 / g₀) hw2_2)
    have h3 := U.sub_mem h2 (U.smul_mem (-a 2 / g₀) hw2_1)
    simpa only [add_sub_cancel_right] using h3
  -- `singV 0` from `T30(singV 2)`!
  have hsing0 : Pi.single (singV 0) (1 : K) ∈ U := by
    have hstep := T_step_mem_kerImgClosure_02 R b S03 a hg0 hW23 (i := 3) (by decide) (by decide)
      (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : top4V ≠ singV 2) (1 : K)) hsing2
    -- Use the exact formula for `T30(singV 2)`:
    let u₅ : Vertex 5 := ![true, false, false, true, false]
    have hR := R0_02_single_le2_main R b g₀ u₅ (by decide) (by decide)
    rw [show Fin.removeNth (0 : Fin 5) u₅ = singV 2 by decide] at hR
    have hc0 := tauUp3_w3_00111 R b a hW23
    have hc1 := tauUp3_w3_01011 R b a hW23
    have hc3 := tauUp3_w3_01110 R b a hW23
    have t0_0 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 0) = a 4 := by
      rw [hW23, sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_1 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 1) = a 4 := by
      rw [hW23, sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_2 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 2) = 0 := by
      rw [hW23, sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t0_3 : tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 3) = a 3 := by
      rw [hW23, sum_w2_single_eq_single_main 3 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have t3 : tauUp R b (Pi.single u₅ (1 : K)) 3 =
        Pi.single (singV 0) 1 + a 4 • Pi.single (lagW3 1) 1 + a 4 • Pi.single (lagW3 2) 1 +
        a 3 • Pi.single (lagW3 3) 1 := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
          show Fin.removeNth (3 : Fin 5) u₅ = singV 0 by decide,
          Pi.single_eq_of_ne (fun h ↦ absurd (h ▸ hlt) (by decide) : v ≠ lagW3 1),
          Pi.single_eq_of_ne (fun h ↦ absurd (h ▸ hlt) (by decide) : v ≠ lagW3 2),
          Pi.single_eq_of_ne (fun h ↦ absurd (h ▸ hlt) (by decide) : v ≠ lagW3 3)]; ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top,
            Pi.single_eq_of_ne (by decide : top4V ≠ singV 0),
            Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 1),
            Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 2),
            Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 3)]; ring
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
          rw [hW23, Pi.single_eq_of_ne (by revert q; decide : lagW3 q ≠ singV 0)]
          rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide),
              Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 1),
              Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 2),
              Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 3)]; ring
          · rw [sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide),
              Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 2),
              Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 3)]; ring
          · rw [sum_w2_single_eq_single_main 4 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide),
              Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 1),
              Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 3)]; ring
          · rw [sum_w2_single_eq_single_main 3 (by decide) (by decide), sum_w3_single_eq_zero_main (by decide),
              Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 1),
              Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 2)]; ring
    rw [hR, t0_0, t0_1, t0_2, t0_3] at hstep
    simp only [neg_zero, zero_div, zero_smul, add_zero] at hstep
    rw [tauUp_add_02, tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02,
      t3, hc0, hc1, hc3] at hstep
    have heq : (Pi.single (singV 0) (1 : K) + a 4 • Pi.single (lagW3 1) 1 +
        a 4 • Pi.single (lagW3 2) 1 + a 3 • Pi.single (lagW3 3) 1 +
        (-a 4 / g₀) • (Pi.single (w2V 0) 1 + g₀ • Pi.single (lagW3 0) 1 + g₀ • Pi.single (lagW3 1) 1) +
        (-a 4 / g₀) • (Pi.single (w2V 1) 1 + g₀ • Pi.single (lagW3 2) 1) +
        (-a 3 / g₀) • (Pi.single (w2V 2) 1 + g₀ • Pi.single (lagW3 3) 1)) =
        Pi.single (singV 0) 1 + (-a 4 / g₀) • Pi.single (w2V 0) 1 + (-a 4 / g₀) • Pi.single (w2V 1) 1 +
        (-a 3 / g₀) • Pi.single (w2V 2) 1 + (-a 4) • Pi.single (lagW3 0) 1 := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    rw [heq] at hstep
    have h1 := U.sub_mem hstep (U.smul_mem (-a 4) hlag0)
    have h2 := U.sub_mem h1 (U.smul_mem (-a 3 / g₀) hw2_2)
    have h3 := U.sub_mem h2 (U.smul_mem (-a 4 / g₀) hw2_1)
    have h4 := U.sub_mem h3 (U.smul_mem (-a 4 / g₀) hw2_0)
    simpa only [add_sub_cancel_right] using h4
  -- `bot4V` from `tau_0(e_{00010}) = 0` and `tau_3(e_{00010}) = e(bot4V)`!
  have hbot : Pi.single bot4V (1 : K) ∈ U := by
    let u₅ : Vertex 5 := ![false, false, false, true, false]
    have hk0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = 0 := by
      funext v; rw [Pi.zero_apply]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · exact tauUp_lt4_single_false_main R b (by decide) hlt
      · by_cases htop : v = top4V
        · subst htop; exact tauUp_top R b _ 0
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 0 v hlt htop
          rw [hW23]; fin_cases q <;>
            rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have ht3 : tauUp R b (Pi.single u₅ (1 : K)) 3 = Pi.single bot4V 1 := by
      funext v
      by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_main R b (by decide) (by decide) hlt,
          show Fin.removeNth (3 : Fin 5) u₅ = bot4V by decide]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top, Pi.single_eq_of_ne (by decide : top4V ≠ bot4V)]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 v hlt htop
          rw [hW23]
          refine Eq.trans ?_ (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ bot4V) (1 : K)).symm
          fin_cases q <;>
            rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide), add_zero]
    have hm := seed_ker0_mem_kerImgClosure_02 R b S03 a hg0 hW23 (i := 3) (by decide) (by decide) (Pi.single u₅ 1)
    have hR0 : R0_02 R b g₀ 0 = 0 := by have := R0_02_smul_main R b g₀ 0 0; simpa using this
    rw [hk0, hR0, sub_zero, ht3] at hm; exact hm
  -- Now EVERY `w` with `w top4V = 0 ∧ w (lagW3 3) = 0` is a linear combination of the 14 basis vectors!
  intro w hwtop hw3
  have hw_eq : w = ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ v ≠ top4V ∧ v ≠ lagW3 3),
      w v • Pi.single v 1 := by
    funext u; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : u ≠ top4V ∧ u ≠ lagW3 3
    · rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; rw [Pi.single_eq_of_ne (Ne.symm hvu), mul_zero]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) hnot
    · have hwu : w u = 0 := by
        by_cases ht : u = top4V
        · subst ht; exact hwtop
        · have h3 : u = lagW3 3 := by by_contra hne; exact hu ⟨ht, hne⟩
          subst h3; exact hw3
      rw [hwu]; symm; refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hne : u ≠ v := fun heq ↦ hu (heq ▸ (Finset.mem_filter.mp hv).2)
      rw [Pi.single_eq_of_ne hne, mul_zero]
  rw [hw_eq]
  refine U.sum_mem fun v hv ↦ U.smul_mem _ ?_
  obtain ⟨hnt, hn3⟩ := (Finset.mem_filter.mp hv).2
  have h14 : v = bot4V ∨ v = singV 0 ∨ v = singV 1 ∨ v = singV 2 ∨ v = singV 3 ∨
      v = w2V 0 ∨ v = w2V 1 ∨ v = w2V 2 ∨ v = w2V 3 ∨ v = w2V 4 ∨ v = w2V 5 ∨
      v = lagW3 0 ∨ v = lagW3 1 ∨ v = lagW3 2 := by
    revert v hnt hn3; decide
  rcases h14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hbot
  · exact hsing0
  · exact hsing1
  · exact hsing2
  · exact hsing3
  · exact hw2_0
  · exact hw2_1
  · exact hw2_2
  · exact hw2_3
  · exact hw2_4
  · exact h1100
  · exact hlag0
  · exact hlag1
  · exact hlag2

/-- **Univariate Matrix + Linear-Form Nonvanishing:** given `M_u, M_v : Matrix (Fin 8) (Fin 8) K`
with `M_u.det ≠ 0` and `(u_r, v_r) ≠ (0, 0)`, over any infinite field `K` there exists `s ≠ 0`
such that `(s⁻¹ • M_u + M_v).det ≠ 0` AND `s⁻¹ * u_r + v_r ≠ 0`! -/
private theorem exists_ne_zero_det_and_lin_02 [Infinite K] {n : ℕ}
    (M_u M_v : Matrix (Fin n) (Fin n) K) (hdet : M_u.det ≠ 0)
    {u_r v_r : K} (huv : u_r ≠ 0 ∨ v_r ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ (s⁻¹ • M_u + M_v).det ≠ 0 ∧ s⁻¹ * u_r + v_r ≠ 0 := by
  classical
  let Pdet : Polynomial K :=
    ((Polynomial.X : Polynomial K) • M_u.map (Polynomial.C : K →+* Polynomial K) +
      M_v.map (Polynomial.C : K →+* Polynomial K)).det
  let Plin : Polynomial K := Polynomial.C u_r * Polynomial.X + Polynomial.C v_r
  let Q : Polynomial K := Polynomial.X * Pdet * Plin
  have hPdet_eval (t : K) : Pdet.eval t = (t • M_u + M_v).det := by
    change (Polynomial.evalRingHom t)
      ((Polynomial.X : Polynomial K) • M_u.map (Polynomial.C : K →+* Polynomial K) +
        M_v.map (Polynomial.C : K →+* Polynomial K)).det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [map_add, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
  have hPdet_ne : Pdet ≠ 0 := by
    intro h0
    obtain ⟨s, _, _, hds⟩ := exists_ne_zero_det_smul_add_fin M_u M_v hdet ∅
    have hev := congrArg (Polynomial.eval s⁻¹) h0
    rw [Polynomial.eval_zero, hPdet_eval] at hev
    exact hds hev
  have hPlin_ne : Plin ≠ 0 := by
    intro h0
    rcases huv with hu | hv
    · have h1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
      simp [Plin] at h1; exact hu h1
    · have h0' := congrArg (Polynomial.eval 0) h0
      simp [Plin] at h0'; exact hv h0'
  have hQ_ne : Q ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hPdet_ne) hPlin_ne
  obtain ⟨t, ht⟩ : ∃ t : K, Q.eval t ≠ 0 := by
    by_contra hall; push Not at hall
    have hfin : {t : K | Q.eval t = 0}.Finite := by
      simpa [Polynomial.IsRoot] using Q.roots.toFinset.finite_toSet.subset
        (fun t ht' ↦ by rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]; exact ht')
    exact Set.infinite_univ (hfin.subset fun t _ ↦ hall t)
  simp only [Q, Plin, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    mul_ne_zero_iff] at ht
  rcases ht with ⟨⟨ht0, hdet_t⟩, hlin_t⟩
  refine ⟨t⁻¹, inv_ne_zero ht0, ?_, ?_⟩
  · rw [inv_inv, ← hPdet_eval]; exact hdet_t
  · rw [inv_inv, mul_comm]; exact hlin_t

/-- Generic `Fin 8` row-matrix builder from a list of `(seedIndex, T30_power)` pairs. -/
private def makeV8Matrix (g₀ g₂ : K) (spec : Fin 8 → Fin 6 × ℕ) (a : Fin 6 → K) :
    Matrix (Fin 8) (Fin 8) K :=
  Matrix.of fun i ↦ (T30_vec g₀ g₂)^[(spec i).2] (seedV8 g₀ g₂ a (spec i).1)

private theorem makeV8Matrix_linear (g₀ g₂ : K) (spec : Fin 8 → Fin 6 × ℕ)
    (s : K) (u v : Fin 6 → K) :
    makeV8Matrix g₀ g₂ spec (s • u + v) =
      s • makeV8Matrix g₀ g₂ spec u + makeV8Matrix g₀ g₂ spec v := by
  ext i j
  simp only [makeV8Matrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply]
  rw [seedV8_linear, T30_vec_iter_linear]
  rfl

private theorem makeV8Matrix_mem (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (spec : Fin 8 → Fin 6 × ℕ)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (j : Fin 8) :
    embed8 (makeV8Matrix g₀ g₂ spec a j) ∈ kerImgClosure S03 R b := by
  have hseeds := (ker0_w2_seeds_02 R b a hg0 hW23).1
  exact T30_iter_embed8_mem_02 R b a hg0 hW23 (hseeds (spec j).1) (spec j).2

/-- **Universal Case A Kill:** given `m` (`eval m (allDegAlpha R) ≠ 0`), `g = g02 g₀ g₂`
(`g₀ ≠ 0, g₂ ≠ 0`), a `spec : Fin 8 → Fin 6 × ℕ` with `(makeV8Matrix g₀ g₂ spec u).det ≠ 0`, and
at least one of `{2, 4, 5}` where `u r ≠ 0 ∨ v r ≠ 0`, we derive `False` via `S03 = {0, 3}` and
`false_of_kerImgClosure_sameLift`! -/
private theorem false_of_caseA_02 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (hαm : eval m (allDegAlpha (complementPoly Q)) ≠ 0)
    {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    (hg_eq : let R := complementPoly Q
      let α := eval m (allDegAlpha R)
      let x₀_star := -eval m (allDegGamma R) / α
      (fun p : Fin 4 ↦
        -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) R)) / α) =
        g02 g₀ g₂)
    (spec : Fin 8 → Fin 6 × ℕ)
    (hdet : let R := complementPoly Q
      let α := eval m (allDegAlpha R)
      let x₀_star := -eval m (allDegGamma R) / α
      let u : Fin 6 → K := fun r ↦ -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv (w2V r) R) / α
      (makeV8Matrix g₀ g₂ spec u).det ≠ 0)
    (ha245 : let R := complementPoly Q
      let α := eval m (allDegAlpha R)
      let x₀_star := -eval m (allDegGamma R) / α
      let u : Fin 6 → K := fun r ↦ -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv (w2V r) R) / α
      let v : Fin 6 → K := fun r ↦ -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (w2V r) R)) / α
      (u 2 ≠ 0 ∨ v 2 ≠ 0) ∨ (u 4 ≠ 0 ∨ v 4 ≠ 0) ∨ (u 5 ≠ 0 ∨ v 5 ≠ 0)) :
    False := by
  set R := complementPoly Q
  set α := eval m (allDegAlpha R)
  set x₀_star := -eval m (allDegGamma R) / α
  set x_pole : Fin 4 → K := ![x₀_star, m 0, m 1, m 2]
  set u : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv (w2V r) R) / α
  set v : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (w2V r) R)) / α
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_02 h.hΔ
  obtain ⟨_, _, htau⟩ := tauUp_layB_xShift0_w23_02 h m hαm
  have hs_ex : ∃ s : K, s ≠ 0 ∧ (makeV8Matrix g₀ g₂ spec (s⁻¹ • u + v)).det ≠ 0 ∧
      ((s⁻¹ • u + v) 2 ≠ 0 ∨ (s⁻¹ • u + v) 4 ≠ 0 ∨ (s⁻¹ • u + v) 5 ≠ 0) := by
    rcases ha245 with h2 | h4 | h5
    · obtain ⟨s, hs, hd, hl⟩ := exists_ne_zero_det_and_lin_02
        (makeV8Matrix g₀ g₂ spec u) (makeV8Matrix g₀ g₂ spec v) hdet h2
      rw [← makeV8Matrix_linear g₀ g₂ spec s⁻¹ u v] at hd
      exact ⟨s, hs, hd, Or.inl hl⟩
    · obtain ⟨s, hs, hd, hl⟩ := exists_ne_zero_det_and_lin_02
        (makeV8Matrix g₀ g₂ spec u) (makeV8Matrix g₀ g₂ spec v) hdet h4
      rw [← makeV8Matrix_linear g₀ g₂ spec s⁻¹ u v] at hd
      exact ⟨s, hs, hd, Or.inr (Or.inl hl)⟩
    · obtain ⟨s, hs, hd, hl⟩ := exists_ne_zero_det_and_lin_02
        (makeV8Matrix g₀ g₂ spec u) (makeV8Matrix g₀ g₂ spec v) hdet h5
      rw [← makeV8Matrix_linear g₀ g₂ spec s⁻¹ u v] at hd
      exact ⟨s, hs, hd, Or.inr (Or.inr hl)⟩
  obtain ⟨s, hs, hdet_s, h245_s⟩ := hs_ex
  set a : Fin 6 → K := s⁻¹ • u + v
  set b := layB (x₀_star + s) (m 0) (m 1) (m 2)
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
    intro η i q; rw [htau s hs η i q, hg_eq]; rfl
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hAs : eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) ≠ 0 := by
    have h1 := eval_allDegA_xShift0_02 R m hαm s
    dsimp only at h1; rw [h1]; exact mul_ne_zero hαm hs
  obtain ⟨hreg, hU, hAU, hBU⟩ := s2_layered_setup_02 hCR hΔR h.hA1R h.hB1R
    (by rw [hm']; exact hαm) hAs
  have hSURJ : ∀ i ∈ S03, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ w', w' ≠ top4V → tauUp R b η i w' = w w' := by
    intro i hi w
    have hc : i = 0 ∨ i = 3 := by simp only [S03, Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
    rcases hc with rfl | rfl
    · exact surj_tau0_g02 R b a hg0 hW23 w
    · exact surj_tau3_g02 R b a hg2 h245_s hW23 w
  have hv8 : ∀ k : Fin 8, Pi.single (v8V k) (1 : K) ∈ kerImgClosure S03 R b :=
    e8_mem_of_det_ne_zero_02 hdet_s (makeV8Matrix_mem R b a hg0 spec hW23)
  have h14 := kerImgClosure_full14_of_v8_02 R b a hg0 hW23 hv8
  let U_same : Finset (Vertex 4) := {lagW3 3}
  exact false_of_kerImgClosure_sameLift hCR b hreg (layU R (x₀_star + s) (m 0) (m 1) (m 2))
    (fun i _ ↦ hU i) hAU hBU hSURJ U_same
    (fun u' hu' ↦ by have heq : u' = lagW3 3 := (by simpa [U_same] using hu'); rw [heq]; decide)
    bot4V (by decide) (by decide)
    (fun u' hu' i hi j hj ↦ by
      have : u' = lagW3 3 := by simpa [U_same] using hu'
      subst this; revert i j hi hj; decide)
    (fun w hwtop hwsame ↦ h14 w hwtop (hwsame (lagW3 3) (by simp [U_same])))

/-! ### Section 3: Seven Triangular Back-Substitution `Fin 8` Determinant Proofs (`1a..2d`) -/

/-- Row-span determinant criterion (zero `8!` expansion): if `M *ᵥ f = 0 → f = 0`, then `M.det ≠ 0`. -/
private theorem det_ne_zero_of_row_span_02 {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hspan : ∀ f : Fin n → K, (∀ i : Fin n, ∑ j : Fin n, M i j * f j = 0) → ∀ j : Fin n, f j = 0) :
    M.det ≠ 0 := by
  intro hdet0
  obtain ⟨f, hf_ne, hMf⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  apply hf_ne; funext j
  exact hspan f (fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congrFun hMf i) j

private def spec1a : Fin 8 → Fin 6 × ℕ :=
  ![(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (2, 2), (5, 0), (5, 1)]

private def spec1b : Fin 8 → Fin 6 × ℕ :=
  ![(2, 0), (2, 1), (2, 2), (2, 3), (4, 0), (4, 1), (4, 2), (4, 3)]

private def spec1c : Fin 8 → Fin 6 × ℕ :=
  ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (5, 0), (5, 1)]

private def spec2a : Fin 8 → Fin 6 × ℕ :=
  ![(1, 0), (1, 1), (3, 0), (3, 1), (3, 2), (3, 3), (2, 0), (2, 1)]

private def spec2b : Fin 8 → Fin 6 × ℕ :=
  ![(2, 0), (2, 1), (2, 2), (2, 3), (5, 0), (5, 1), (5, 2), (5, 3)]

private def spec2c : Fin 8 → Fin 6 × ℕ :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (5, 0), (5, 1), (2, 0), (2, 1)]

private def spec2d : Fin 8 → Fin 6 × ℕ :=
  ![(0, 0), (0, 1), (0, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1)]

private theorem det_1a_02 {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    {u : Fin 6 → K} (hu0 : u 0 = 0) (hu1 : u 1 = -(u 3 + u 5)) (hu2 : u 2 = 0) (hu4 : u 4 = 0)
    (hu5 : u 5 ≠ 0) (h35 : u 3 + u 5 ≠ 0) :
    (makeV8Matrix g₀ g₂ spec1a u).det ≠ 0 := by
  refine det_ne_zero_of_row_span_02 fun f hf ↦ ?_
  have r0 := hf 0; have r1 := hf 1; have r2 := hf 2; have r3 := hf 3
  have r4 := hf 4; have r5 := hf 5; have r6 := hf 6; have r7 := hf 7
  simp only [makeV8Matrix, spec1a, seedV8, T30_vec, hu0, hu1, hu2, hu4,
    Matrix.of_apply, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
    Function.iterate_zero_apply, Function.iterate_succ_apply'] at r0 r1 r2 r3 r4 r5 r6 r7
  have hf0 : f 0 = 0 := by
    have h : (u 3 + u 5) / g₀ * f 0 = 0 := by linear_combination r0
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero h35 hg0)
  have hf3 : f 3 = 0 := by
    have h : (u 3 + u 5) / g₀ * f 3 = 0 := by linear_combination r1
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero h35 hg0)
  have hf2 : f 2 = 0 := by
    have h : u 5 * f 2 = 0 := by linear_combination r3
    exact (mul_eq_zero.mp h).resolve_left hu5
  have hf1 : f 1 = 0 := by
    have h : -(g₂ * (u 3 + u 5)) / g₀ ^ 2 * f 1 = 0 := by
      rw [hf2] at r2; field_simp [hg0] at r2 ⊢; linear_combination r2
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hg2 h35)) (pow_ne_zero 2 hg0))
  have hf4 : f 4 = 0 := by
    have h : u 5 * f 4 = 0 := by rw [hf0, hf2] at r4; linear_combination r4
    exact (mul_eq_zero.mp h).resolve_left hu5
  have hf5 : f 5 = 0 := by
    have h : u 5 * f 5 = 0 := by rw [hf0, hf1, hf2, hf3, hf4] at r5; linear_combination r5
    exact (mul_eq_zero.mp h).resolve_left hu5
  have hf7 : f 7 = 0 := by
    have h : (u 3 + u 5) / g₀ * f 7 = 0 := by rw [hf0, hf2] at r6; linear_combination r6
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero h35 hg0)
  have hf6 : f 6 = 0 := by
    have h : -(g₂ * (u 3 + u 5)) / g₀ ^ 2 * f 6 = 0 := by
      rw [hf0, hf2, hf3, hf4] at r7; field_simp [hg0] at r7 ⊢; linear_combination r7
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hg2 h35)) (pow_ne_zero 2 hg0))
  intro j; fin_cases j <;> assumption

private theorem eq_zero_of_lin1 {a b c : K} (ha : a = 0) (h : b = c * a) : b = 0 := by
  rw [h, ha, mul_zero]

private theorem eq_zero_of_lin2 {a₁ a₂ b c₁ c₂ : K} (h₁ : a₁ = 0) (h₂ : a₂ = 0)
    (h : b = c₁ * a₁ + c₂ * a₂) : b = 0 := by
  rw [h, h₁, h₂, mul_zero, mul_zero, add_zero]

private theorem eq_zero_of_lin3 {a₁ a₂ a₃ b c₁ c₂ c₃ : K}
    (h₁ : a₁ = 0) (h₂ : a₂ = 0) (h₃ : a₃ = 0)
    (h : b = c₁ * a₁ + c₂ * a₂ + c₃ * a₃) : b = 0 := by
  rw [h, h₁, h₂, h₃, mul_zero, mul_zero, mul_zero, add_zero, add_zero]

private theorem det_1b_02 [CharZero K] {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    (hsumg : g₀ + g₂ ≠ 0) {u : Fin 6 → K}
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hu2 : u 2 = 0) (hu3 : u 3 = -u 5) (hu4 : u 4 = 0)
    (hu5 : u 5 ≠ 0) :
    (makeV8Matrix g₀ g₂ spec1b u).det ≠ 0 := by
  refine det_ne_zero_of_row_span_02 fun f hf ↦ ?_
  have r0 := hf 0; have r1 := hf 1; have r2 := hf 2; have r3 := hf 3
  have r4 := hf 4; have r5 := hf 5; have r6 := hf 6; have r7 := hf 7
  simp only [makeV8Matrix, spec1b, seedV8, T30_vec, hu0, hu1, hu2, hu3, hu4,
    Matrix.of_apply, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
    Function.iterate_zero_apply, Function.iterate_succ_apply'] at r0 r1 r2 r3 r4 r5 r6 r7
  have hf2 : f 2 = 0 := by
    have h : u 5 * f 2 = 0 := eq_zero_of_lin1 r0 (c := 1) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left hu5
  have h4eq : f 0 + g₀ * f 4 = 0 := by
    rw [hf2] at r1
    have h : u 5 * (f 0 + g₀ * f 4) = 0 := eq_zero_of_lin1 r1 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left hu5
  have h7eq : g₀ * f 7 + g₂ * f 6 + g₀ * g₂ * f 4 = 0 := by
    have h : -u 5 * (g₀ * f 7 + g₂ * f 6 + g₀ * g₂ * f 4) = 0 :=
      eq_zero_of_lin1 r5 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hu5)
  have h7eq2 : g₂ * (f 0 + f 6) + g₀ * f 7 = 0 := by
    have h : g₂ * u 5 * (g₂ * (f 0 + f 6) + g₀ * f 7) = 0 :=
      eq_zero_of_lin1 r7 (c := g₀ ^ 3) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg2 hu5)
  have hf0 : f 0 = 0 := by
    have h : (2 : K) * g₂ * f 0 = 0 := by linear_combination h7eq2 - h7eq + g₂ * h4eq
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hg2)
  have hf4 : f 4 = 0 := by
    rw [hf0, zero_add] at h4eq; exact (mul_eq_zero.mp h4eq).resolve_left hg0
  have h76 : g₀ * f 7 = -(g₂ * f 6) := by rw [hf0] at h7eq2; linear_combination h7eq2
  have hf1 : f 1 = 0 := by
    rw [hf0, hf2, hf4] at r2 r3
    have h : g₂ * u 5 * f 1 = 0 :=
      eq_zero_of_lin2 r2 r3 (c₁ := g₀ ^ 2) (c₂ := -(g₀ ^ 2)) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg2 hu5)
  have hf6 : f 6 = 0 := by
    rw [hf1, hf2] at r4
    have h : -u 5 * (f 6 - f 7) = 0 := eq_zero_of_lin1 r4 (c := g₀) (by field_simp [hg0]; ring)
    have h7eq6 : f 7 = f 6 := (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hu5))).symm
    rw [h7eq6] at h76
    have hsum : (g₀ + g₂) * f 6 = 0 := by linear_combination h76
    exact (mul_eq_zero.mp hsum).resolve_left hsumg
  have hf7 : f 7 = 0 := by
    rw [hf6, mul_zero, neg_zero] at h76; exact (mul_eq_zero.mp h76).resolve_left hg0
  have hf5 : f 5 = 0 := by
    rw [hf1, hf6, hf7] at r6
    have h : -g₂ * u 5 * g₀ * f 5 = 0 := eq_zero_of_lin1 r6 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hg2) hu5) hg0)
  have hf3 : f 3 = 0 := by
    rw [hf0, hf1, hf2, hf4, hf5] at r2
    have h : u 5 * f 3 = 0 := eq_zero_of_lin1 r2 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left hu5
  intro j; fin_cases j <;> assumption

private theorem det_1c_02 {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    (hsumg : g₀ + g₂ ≠ 0) {u : Fin 6 → K}
    (hu0 : u 0 = 0) (hu1 : u 1 = -u 3) (hu2 : u 2 = 0) (hu4 : u 4 = 0) (hu5 : u 5 = 0)
    (hu3 : u 3 ≠ 0) :
    (makeV8Matrix g₀ g₂ spec1c u).det ≠ 0 := by
  refine det_ne_zero_of_row_span_02 fun f hf ↦ ?_
  have r0 := hf 0; have r1 := hf 1; have r2 := hf 2; have r3 := hf 3
  have r4 := hf 4; have r5 := hf 5; have r6 := hf 6; have r7 := hf 7
  simp only [makeV8Matrix, spec1c, seedV8, T30_vec, hu0, hu1, hu2, hu4, hu5,
    Matrix.of_apply, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
    Function.iterate_zero_apply, Function.iterate_succ_apply'] at r0 r1 r2 r3 r4 r5 r6 r7
  have hf0 : f 0 = 0 := by
    have h : u 3 * f 0 = 0 := eq_zero_of_lin1 r0 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left hu3
  have hf3 : f 3 = 0 := by
    have h : u 3 * f 3 = 0 := eq_zero_of_lin1 r1 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left hu3
  have hf7 : f 7 = 0 := by
    have h : u 3 * f 7 = 0 := eq_zero_of_lin1 r6 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left hu3
  have hf6 : f 6 = 0 := by
    have h : -g₂ * u 3 * f 6 = 0 := eq_zero_of_lin1 r7 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (neg_ne_zero.mpr hg2) hu3)
  have hf2 : f 2 = 0 := by
    have h : g₀ * g₂ * u 3 * f 2 = 0 :=
      eq_zero_of_lin2 r2 r3 (c₁ := g₀ ^ 2) (c₂ := g₀ * g₂) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hg0 hg2) hu3)
  have hf1 : f 1 = 0 := by
    rw [hf2] at r3
    have h : u 3 * f 1 = 0 := eq_zero_of_lin1 r3 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left hu3
  have hf4 : f 4 = 0 := by
    rw [hf0, hf2] at r4
    have h : (g₀ + g₂) * u 3 * f 4 = 0 := eq_zero_of_lin1 r4 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hsumg hu3)
  have hf5 : f 5 = 0 := by
    rw [hf0, hf1, hf2, hf3, hf4] at r5
    have h : g₀ * (g₀ + g₂) * u 3 * f 5 = 0 := eq_zero_of_lin1 r5 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hg0 hsumg) hu3)
  intro j; fin_cases j <;> assumption

private theorem det_2a_02 {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    (hsumg : g₀ + g₂ ≠ 0) {u : Fin 6 → K}
    (hu1 : u 1 = -(u 0 + u 2)) (hu3 : u 3 = 0) (hu4 : u 4 = 0) (hu5 : u 5 = 0)
    (hu0 : u 0 ≠ 0) (hu2 : u 2 ≠ 0) (h02 : u 0 + u 2 ≠ 0) :
    (makeV8Matrix g₀ g₂ spec2a u).det ≠ 0 := by
  refine det_ne_zero_of_row_span_02 fun f hf ↦ ?_
  have r0 := hf 0; have r1 := hf 1; have r2 := hf 2; have r3 := hf 3
  have r4 := hf 4; have r5 := hf 5; have r6 := hf 6; have r7 := hf 7
  simp only [makeV8Matrix, spec2a, seedV8, T30_vec, hu1, hu3, hu4, hu5,
    Matrix.of_apply, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
    Function.iterate_zero_apply, Function.iterate_succ_apply'] at r0 r1 r2 r3 r4 r5 r6 r7
  have hf4 : f 4 = 0 := by
    have h : g₂ * (u 0 + u 2) * f 4 = 0 := eq_zero_of_lin1 r1 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg2 h02)
  have hf1eq : f 1 = -(g₂ * f 2) := by
    have h : (u 0 + u 2) * (f 1 + g₂ * f 2) = 0 := eq_zero_of_lin1 r0 (c := g₀) (by field_simp [hg0]; ring)
    linear_combination (mul_eq_zero.mp h).resolve_left h02
  have hf3 : f 3 = 0 := by
    rw [hf4, hf1eq] at r2 r3
    have h : u 0 * (g₀ + g₂) * f 3 = 0 :=
      eq_zero_of_lin2 r3 r2 (c₁ := g₀ ^ 2) (c₂ := -(g₀ ^ 2)) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hu0 hsumg)
  have hf0eq : f 0 = -(g₀ * f 2) := by
    rw [hf3] at r2
    have h : g₂ * u 0 * (f 0 + g₀ * f 2) = 0 := eq_zero_of_lin1 r2 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    linear_combination (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg2 hu0)
  have hr4' : g₂ * f 2 - g₀ * f 5 = 0 := by
    rw [hf4, hf3, hf1eq, hf0eq] at r4
    have h : -g₀ * g₂ * u 0 * (g₂ * f 2 - g₀ * f 5) = 0 :=
      eq_zero_of_lin1 r4 (c := g₀ ^ 3) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hg0) hg2) hu0)
  have hf5 : f 5 = 0 := by
    rw [hf4, hf3, hf1eq, hf0eq] at r5
    have h : g₂ * u 0 * g₀ ^ 2 * f 5 = 0 :=
      eq_zero_of_lin2 r5 hr4' (c₁ := g₀ ^ 3) (c₂ := g₂ ^ 2 * u 0) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hg2 hu0) (pow_ne_zero 2 hg0))
  have hf2 : f 2 = 0 := by
    rw [hf5, mul_zero, sub_zero] at hr4'; exact (mul_eq_zero.mp hr4').resolve_left hg2
  have hf0 : f 0 = 0 := by rw [hf2, mul_zero, neg_zero] at hf0eq; exact hf0eq
  have hf1 : f 1 = 0 := by rw [hf2, mul_zero, neg_zero] at hf1eq; exact hf1eq
  have hf6 : f 6 = 0 := by
    rw [hf2] at r6
    have h : -u 2 * f 6 = 0 := eq_zero_of_lin1 r6 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hu2)
  have hf7 : f 7 = 0 := by
    rw [hf0, hf2, hf4] at r7
    have h : -u 2 * g₀ * f 7 = 0 := eq_zero_of_lin1 r7 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (neg_ne_zero.mpr hu2) hg0)
  intro j; fin_cases j <;> assumption

private theorem det_2b_02 {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    (hsumg : g₀ + g₂ ≠ 0) {u : Fin 6 → K}
    (hu0 : u 0 = 0) (hu1 : u 1 = -u 2) (hu3 : u 3 = 0) (hu4 : u 4 = 0) (hu5 : u 5 = 0)
    (hu2 : u 2 ≠ 0) :
    (makeV8Matrix g₀ g₂ spec2b u).det ≠ 0 := by
  refine det_ne_zero_of_row_span_02 fun f hf ↦ ?_
  have r0 := hf 0; have r1 := hf 1; have r2 := hf 2; have r3 := hf 3
  have r4 := hf 4; have r5 := hf 5; have r6 := hf 6; have r7 := hf 7
  simp only [makeV8Matrix, spec2b, seedV8, T30_vec, hu0, hu1, hu3, hu4, hu5,
    Matrix.of_apply, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
    Function.iterate_zero_apply, Function.iterate_succ_apply'] at r0 r1 r2 r3 r4 r5 r6 r7
  have hf6eq : f 6 = -(g₂ * f 2) := by
    have h : -u 2 * (f 6 + g₂ * f 2) = 0 := eq_zero_of_lin1 r0 (c := g₀) (by field_simp [hg0]; ring)
    linear_combination (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hu2)
  have hf4 : f 4 = 0 := by
    have h : -g₂ * u 2 * g₀ * f 4 = 0 :=
      eq_zero_of_lin2 r1 r4 (c₁ := g₀ ^ 2) (c₂ := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hg2) hu2) hg0)
  have hf7z : g₀ * f 7 + g₂ * f 0 + g₀ * g₂ * f 2 = 0 := by
    have h : u 2 * (g₀ * f 7 + g₂ * f 0 + g₀ * g₂ * f 2) = 0 :=
      eq_zero_of_lin1 r4 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left hu2
  have hf0eq : f 0 = -((g₀ + g₂) * f 2) := by
    rw [hf4, hf6eq] at r3 r7
    have h : -g₂ ^ 2 * u 2 * (f 0 + (g₀ + g₂) * f 2) = 0 :=
      eq_zero_of_lin3 r3 r7 hf7z (c₁ := g₀ ^ 3) (c₂ := g₀ ^ 3) (c₃ := -(g₂ * u 2))
        (by field_simp [hg0]; ring)
    linear_combination (mul_eq_zero.mp h).resolve_left (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hg2)) hu2)
  have hf3 : f 3 = 0 := by
    rw [hf4, hf6eq, hf0eq] at r5
    have h : g₂ * u 2 * f 3 = 0 := eq_zero_of_lin1 r5 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg2 hu2)
  have hf7z' : g₀ * f 7 + g₂ * -((g₀ + g₂) * f 2) + g₀ * g₂ * f 2 = 0 := by rw [← hf0eq]; exact hf7z
  have hf1eq : f 1 = -((g₀ + 2 * g₂) * f 2) := by
    rw [hf4, hf6eq, hf0eq, hf3] at r2 r6
    have h : -g₂ ^ 2 * u 2 * (f 1 + (g₀ + 2 * g₂) * f 2) = 0 :=
      eq_zero_of_lin3 r2 r6 hf7z' (c₁ := g₀ ^ 3) (c₂ := g₀ ^ 3) (c₃ := g₂ * u 2)
        (by field_simp [hg0]; ring)
    linear_combination (mul_eq_zero.mp h).resolve_left (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hg2)) hu2)
  have hf5z : g₀ * f 5 - (g₀ + 2 * g₂) * f 2 = 0 := by
    rw [hf4, hf6eq, hf0eq, hf3, hf1eq] at r2
    have h : -g₂ * u 2 * (g₀ * f 5 - (g₀ + 2 * g₂) * f 2) = 0 :=
      eq_zero_of_lin1 r2 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (neg_ne_zero.mpr hg2) hu2)
  have hf2 : f 2 = 0 := by
    rw [hf4, hf6eq, hf0eq, hf3, hf1eq] at r3
    have h : -g₂ ^ 2 * u 2 * (g₀ + g₂) * f 2 = 0 :=
      eq_zero_of_lin3 r3 hf5z hf7z' (c₁ := g₀ ^ 3) (c₂ := g₂ * u 2 * g₀) (c₃ := -(g₂ * u 2))
        (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hg2)) hu2) hsumg)
  have hf0 : f 0 = 0 := by rw [hf2, mul_zero, neg_zero] at hf0eq; exact hf0eq
  have hf1 : f 1 = 0 := by rw [hf2, mul_zero, neg_zero] at hf1eq; exact hf1eq
  have hf5 : f 5 = 0 := by rw [hf2, mul_zero, sub_zero] at hf5z; exact (mul_eq_zero.mp hf5z).resolve_left hg0
  have hf6 : f 6 = 0 := by rw [hf2, mul_zero, neg_zero] at hf6eq; exact hf6eq
  have hf7 : f 7 = 0 := by
    rw [hf0, hf2, mul_zero, mul_zero, add_zero, add_zero] at hf7z
    exact (mul_eq_zero.mp hf7z).resolve_left hg0
  intro j; fin_cases j <;> assumption

private theorem det_2c_02 {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    {u : Fin 6 → K}
    (hu0 : u 0 = -u 2) (hu1 : u 1 = 0) (hu3 : u 3 = 0) (hu4 : u 4 = 0) (hu5 : u 5 = 0)
    (hu2 : u 2 ≠ 0) :
    (makeV8Matrix g₀ g₂ spec2c u).det ≠ 0 := by
  refine det_ne_zero_of_row_span_02 fun f hf ↦ ?_
  have r0 := hf 0; have r1 := hf 1; have r2 := hf 2; have r3 := hf 3
  have r4 := hf 4; have r5 := hf 5; have r6 := hf 6; have r7 := hf 7
  simp only [makeV8Matrix, spec2c, seedV8, T30_vec, hu0, hu1, hu3, hu4, hu5,
    Matrix.of_apply, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
    Function.iterate_zero_apply, Function.iterate_succ_apply'] at r0 r1 r2 r3 r4 r5 r6 r7
  have hf2 : f 2 = 0 := by
    have h : g₂ * u 2 * f 2 = 0 := eq_zero_of_lin1 r0 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg2 hu2)
  have hf0 : f 0 = 0 := by
    rw [hf2] at r4
    have h : g₂ * u 2 * f 0 = 0 := eq_zero_of_lin1 r4 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg2 hu2)
  have hf4 : f 4 = 0 := by
    rw [hf0, hf2] at r1
    have h : g₂ * u 2 * g₀ * f 4 = 0 := eq_zero_of_lin1 r1 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hg2 hu2) hg0)
  have hf3 : f 3 = 0 := by
    rw [hf0, hf2, hf4] at r5
    have h : g₂ * u 2 * f 3 = 0 := eq_zero_of_lin1 r5 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg2 hu2)
  have hf6 : f 6 = 0 := by
    rw [hf2] at r6
    have h : -u 2 * f 6 = 0 := eq_zero_of_lin1 r6 (c := g₀) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hu2)
  have hf7 : f 7 = 0 := by
    rw [hf0, hf2, hf4] at r7
    have h : -u 2 * g₀ * f 7 = 0 := eq_zero_of_lin1 r7 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (neg_ne_zero.mpr hu2) hg0)
  have hf1 : f 1 = 0 := by
    rw [hf0, hf2, hf3, hf4] at r2 r3
    have h : g₂ ^ 2 * u 2 * f 1 = 0 :=
      eq_zero_of_lin2 r2 r3 (c₁ := g₀ ^ 3) (c₂ := -(g₀ ^ 3)) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero 2 hg2) hu2)
  have hf5 : f 5 = 0 := by
    rw [hf0, hf1, hf2, hf3, hf4] at r2
    have h : g₂ * u 2 * g₀ * f 5 = 0 := eq_zero_of_lin1 r2 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hg2 hu2) hg0)
  intro j; fin_cases j <;> assumption

private theorem det_2d_02 {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    (hsumg : g₀ + g₂ ≠ 0) {u : Fin 6 → K}
    (hu1 : u 1 = -u 0) (hu2 : u 2 = 0) (hu3 : u 3 = 0) (hu4 : u 4 = 0) (hu5 : u 5 = 0)
    (hu0 : u 0 ≠ 0) :
    (makeV8Matrix g₀ g₂ spec2d u).det ≠ 0 := by
  refine det_ne_zero_of_row_span_02 fun f hf ↦ ?_
  have r0 := hf 0; have r1 := hf 1; have r2 := hf 2; have r3 := hf 3
  have r4 := hf 4; have r5 := hf 5; have r6 := hf 6; have r7 := hf 7
  simp only [makeV8Matrix, spec2d, seedV8, T30_vec, hu1, hu2, hu3, hu4, hu5,
    Matrix.of_apply, Fin.sum_univ_eight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
    Function.iterate_zero_apply, Function.iterate_succ_apply'] at r0 r1 r2 r3 r4 r5 r6 r7
  have hf6 : f 6 = 0 := by
    have h : g₂ * u 0 * f 6 = 0 := eq_zero_of_lin1 r6 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg2 hu0)
  have hf7 : f 7 = 0 := by
    have h : g₂ * u 0 * f 7 = 0 := eq_zero_of_lin1 r7 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg2 hu0)
  have hf4 : f 4 = 0 := by
    have h : -g₂ * u 0 * g₀ * f 4 = 0 :=
      eq_zero_of_lin2 r1 r3 (c₁ := g₀ ^ 2) (c₂ := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hg2) hu0) hg0)
  have hf0eq : f 0 = g₂ * f 2 := by
    have h : u 0 * (f 0 - g₂ * f 2) = 0 := eq_zero_of_lin1 r0 (c := g₀) (by field_simp [hg0]; ring)
    linear_combination (mul_eq_zero.mp h).resolve_left hu0
  have hf3z : g₂ * (g₀ + g₂) * f 2 - g₀ * f 3 = 0 := by
    rw [hf0eq] at r3
    have h : u 0 * (g₂ * (g₀ + g₂) * f 2 - g₀ * f 3) = 0 :=
      eq_zero_of_lin1 r3 (c := g₀ ^ 2) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left hu0
  have hf15 : f 1 = -(g₀ * f 5) := by
    rw [hf4, hf0eq] at r2 r4
    have h : -g₂ * u 0 * (f 1 + g₀ * f 5) = 0 :=
      eq_zero_of_lin2 r2 r4 (c₁ := g₀ ^ 2) (c₂ := g₀ ^ 2) (by field_simp [hg0]; ring)
    linear_combination (mul_eq_zero.mp h).resolve_left (mul_ne_zero (neg_ne_zero.mpr hg2) hu0)
  have hf52z : g₀ * f 5 - g₂ * f 2 = 0 := by
    rw [hf4, hf0eq, hf15] at r4 r5
    have h : g₂ * u 0 * (g₀ + g₂) * (g₀ * f 5 - g₂ * f 2) = 0 :=
      eq_zero_of_lin2 r5 r4 (c₁ := g₀ ^ 3) (c₂ := -(g₀ ^ 3)) (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hg2 hu0) hsumg)
  have hf2 : f 2 = 0 := by
    rw [hf4, hf0eq, hf15] at r4
    have h : g₂ * u 0 * (g₀ + g₂) ^ 2 * f 2 = 0 :=
      eq_zero_of_lin3 r4 hf52z hf3z (c₁ := g₀ ^ 3) (c₂ := g₂ * u 0 * g₀) (c₃ := g₂ * u 0)
        (by field_simp [hg0]; ring)
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hg2 hu0) (pow_ne_zero 2 hsumg))
  have hf0 : f 0 = 0 := by rw [hf2, mul_zero] at hf0eq; exact hf0eq
  have hf3 : f 3 = 0 := by
    rw [hf2, mul_zero, zero_sub, neg_eq_zero] at hf3z
    exact (mul_eq_zero.mp hf3z).resolve_left hg0
  have hf5 : f 5 = 0 := by
    rw [hf2, mul_zero, sub_zero] at hf52z
    exact (mul_eq_zero.mp hf52z).resolve_left hg0
  have hf1 : f 1 = 0 := by rw [hf5, mul_zero, neg_zero] at hf15; exact hf15
  intro j; fin_cases j <;> assumption

/-! ### Section 4: `pick_g02_point`, Case B/C Wrappers & Full `Tg = {0, 2}` `r = 1` Closure -/

private theorem eval_aeval_02_main {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (g : τ → K) (p : MvPolynomial σ K) :
    eval g (aeval f p) = eval (fun v ↦ eval g (f v)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p v ih => rw [map_mul, aeval_X, map_mul, ih, map_mul, eval_X]

private theorem xShift0_eq_vec_02_main (R : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) (s : K) :
    let x₀_star : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
    xShift0 R (![x₀_star, m 0, m 1, m 2] : Fin 4 → K) s = ![x₀_star + s, m 0, m 1, m 2] := by
  intro x₀_star
  have hmid : midTriple (![x₀_star, m 0, m 1, m 2] : Fin 4 → K) = m := by
    funext j; fin_cases j <;> rfl
  funext i; fin_cases i
  · simp only [xShift0, hmid, Fin.mk_zero, Function.update_self, Matrix.cons_val_zero]; dsimp only [x₀_star]; ring
  · rfl
  · rfl
  · rfl

private theorem eval_splitProfX_pderiv_affine_s_02_main {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (x : Fin 4 → K) (s : K) (v : Vertex 4) :
    eval (splitProfX R (xShift0 R x s)) (pderiv v R) =
      eval (poleW0 R x) (pderiv v R) +
      s * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
  have hdeg : (pderiv v R).degreeOf bot4V ≤ 1 :=
    (pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)
  rw [splitProfX_xShift0]
  have h1 := eval_update_of_degreeOf_le_one hdeg (poleW0 R x) (poleW0 R x bot4V + s)
  have h0 := eval_update_of_degreeOf_le_one hdeg (poleW0 R x) (poleW0 R x bot4V)
  rw [update_eq_self] at h0
  linear_combination h1 - h0

private def w2MidPoly_02 (R : MvPolynomial (Vertex 4) K) (r : Fin 6) : MvPolynomial (Fin 3) K :=
  aeval (fun v : Vertex 4 ↦ (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (weightFin5 v))
    (pderiv (w2V r) (botTopDisc R))

private theorem eval_w2MidPoly_02 (R : MvPolynomial (Vertex 4) K) (r : Fin 6) (m : Fin 3 → K) :
    eval m (w2MidPoly_02 R r) = eval (midProf m) (pderiv (w2V r) (botTopDisc R)) := by
  unfold w2MidPoly_02
  rw [eval_aeval_02_main]
  refine congrArg (fun f ↦ MvPolynomial.eval f (pderiv (w2V r) (botTopDisc R))) (funext fun v ↦ ?_)
  dsimp only [midProf]
  generalize weightFin5 v = k
  fin_cases k <;> simp

private theorem eval_w2MidPoly_eq_layeredGradG_02 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (hα : eval m (allDegAlpha (complementPoly Q)) ≠ 0) (r : Fin 6) :
    let R := complementPoly Q
    let x₀_star := -eval m (allDegGamma R) / eval m (allDegAlpha R)
    eval m (w2MidPoly_02 R r) = layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) := by
  intro R x₀_star
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
    genericPoleTriple_of_alpha_ne_02_main R m hα
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀_star (m 0) (m 1) hgen
  have hA0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V R) = 0 := by
    rw [← eval_topA, hA0_top, map_zero]
  have hB0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) R = 0 := by
    rw [← eval_topB, hB0_top, map_zero]
  rw [eval_w2MidPoly_02]
  have h1 := layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCR.multiAffine
    x₀_star (m 0) (m 1) (m 2) hA0 hB0 (w2V r)
  rw [hm'] at h1
  exact h1.symm

private theorem two_le_globalMinOrderBT_of_w2MidPoly_zero_02 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hw2 : ∀ r : Fin 6, w2MidPoly_02 (complementPoly Q) r = 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 := by
  set R := complementPoly Q
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hG_w2 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 → layeredGradG R x₀ x₁ x₂ x₃ v = 0 := by
    intro x₀ x₁ x₂ x₃ hgen v hv2
    obtain ⟨r, rfl⟩ := (show ∀ w : Vertex 4, Cube.weight w = 2 → ∃ r : Fin 6, w = w2V r from by decide) v hv2
    obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀ x₁ x₂ hgen
    have hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V R) = 0 := by
      rw [← eval_topA, hA0_top, map_zero]
    have hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) R = 0 := by
      rw [← eval_topB, hB0_top, map_zero]
    rw [layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCR.multiAffine x₀ x₁ x₂ x₃ hA0 hB0 (w2V r),
      ← eval_w2MidPoly_02, hw2 r, map_zero]
  exact two_le_globalMinOrderBT_of_layeredGradG_w2_zero h hG_w2

/-- Generic point picker for `Tg = {0, 2}`, also guaranteeing **`g 0 + g 2 ≠ 0`** via
`sum_w3_pderiv_splitProfX_eq_wronskian2` and `h.hW2R : wronskian2 R ≠ 0`! -/
private theorem pick_g02_point [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q ({0, 2} : Finset (Fin 4)))
    (P_extra : MvPolynomial (Fin 4) K) (hP_ne : P_extra ≠ 0) :
    ∃ x : Fin 4 → K,
      let R := complementPoly Q
      let m := midTriple x
      let α := eval m (allDegAlpha R)
      let x₀_star := -eval m (allDegGamma R) / α
      let g : Fin 4 → K := fun p ↦
        -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) R)) / α
      eval m (allDegAlpha R) ≠ 0 ∧
      eval x (allDegA R) ≠ 0 ∧
      eval x P_extra ≠ 0 ∧
      g 0 ≠ 0 ∧ g 2 ≠ 0 ∧ g 0 + g 2 ≠ 0 ∧ g = g02 (g 0) (g 2) := by
  set R := complementPoly Q
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_02 h.hα
  have hαR4 : rename Fin.succ (allDegAlpha R) ≠ 0 := fun h0 ↦
    hαR (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hW2R4 : rename Fin.succ (wronskian2 R) ≠ 0 := fun h0 ↦
    h.hW2R (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hAR_ne : allDegA R ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hαR
    have h1 := eval_allDegA_xShift0_02 R m hm 1
    dsimp only at h1; rw [h0, map_zero, mul_one] at h1; exact hm h1.symm
  have hcg0 : clearedGradX R (lagW3 0) ≠ 0 := (hT 0).mpr (by decide)
  have hcg1 : clearedGradX R (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hcg2 : clearedGradX R (lagW3 2) ≠ 0 := (hT 2).mpr (by decide)
  have hcg3 : clearedGradX R (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hT 3).mp hne) (by decide)
  have hprod : rename Fin.succ (allDegAlpha R) * allDegA R * rename Fin.succ (wronskian2 R) *
      clearedGradX R (lagW3 0) * clearedGradX R (lagW3 2) * P_extra ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hαR4 hAR_ne) hW2R4) hcg0) hcg2) hP_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod
  simp only [map_mul, mul_ne_zero_iff, eval_rename] at hx
  rcases hx with ⟨⟨⟨⟨⟨hαx, hAx⟩, hW2x⟩, h0x⟩, h2x⟩, hPx⟩
  have hmid : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
  rw [hmid] at hαx hW2x
  set m := midTriple x
  set α := eval m (allDegAlpha R)
  set x₀_star := -eval m (allDegGamma R) / α
  set g : Fin 4 → K := fun p ↦
    -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) R)) / α
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_02 h.hΔ
  have hs0 : x 0 - x₀_star ≠ 0 := by
    intro hs0_eq
    have hx_eq : x = ![x₀_star + 0, m 0, m 1, m 2] := by
      funext k; fin_cases k
      · dsimp; linear_combination hs0_eq
      · rfl
      · rfl
      · rfl
    have hA0 := eval_allDegA_xShift0_02 R m hαx 0
    dsimp only at hA0; rw [← hx_eq, mul_zero] at hA0; exact hAx hA0
  have hpderiv_formula (p : Fin 4) :
      eval (splitProfX R x) (pderiv (lagW3 p) R) = -(α * (x 0 - x₀_star)) * g p := by
    have hx_eq : x = xShift0 R ![x₀_star, m 0, m 1, m 2] (x 0 - x₀_star) := by
      rw [xShift0_eq_vec_02_main R m (x 0 - x₀_star)]
      funext k; fin_cases k
      · dsimp; ring
      · rfl
      · rfl
      · rfl
    have hsp_aff := eval_splitProfX_pderiv_affine_s_02_main hCR.multiAffine ![x₀_star, m 0, m 1, m 2]
      (x 0 - x₀_star) (lagW3 p)
    rw [← hx_eq] at hsp_aff
    have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
    have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
      genericPoleTriple_of_alpha_ne_02_main R m hαx
    obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀_star (m 0) (m 1) hgen
    have hA0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V R) = 0 := by
      rw [← eval_topA, hA0_top, map_zero]
    have hB0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) R = 0 := by
      rw [← eval_topB, hB0_top, map_zero]
    have hsp0 : eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv (lagW3 p) R) = 0 := by
      have hmid0 : midTriple (![x₀_star, m 0, m 1, m 2] : Fin 4 → K) = m := by
        funext i; fin_cases i <;> rfl
      have h1 := alpha_mul_pderiv_W0 hCR.multiAffine hΔR (by rw [hmid0]; exact hαx) (lagW3 p)
      have h2 := layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCR.multiAffine
        x₀_star (m 0) (m 1) (m 2) hA0 hB0 (lagW3 p)
      rw [hmid0] at h1; rw [hm'] at h2
      have hG0 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (lagW3 p) = 0 := by
        unfold layeredGradG
        rw [layeredGradA_lagW3 hCR.multiAffine, layeredGradB_lagW3 hCR.multiAffine, hA0_top, hB0_top]
        simp [diagTaylor1Vec]
      rw [h2.symm, hG0] at h1
      exact (mul_eq_zero.mp h1).resolve_left hαx
    rw [hsp0, zero_add] at hsp_aff
    rw [hsp_aff]
    dsimp only [R, g]
    have hα_ne : α ≠ 0 := hαx
    field_simp [hα_ne]
  have hcg_formula (p : Fin 4) :
      eval x (clearedGradX R (lagW3 p)) =
        -(α ^ ((allDegLayerGrad R (lagW3 p)).totalDegree + 1) * g p) * (x 0 - x₀_star) := by
    rw [eval_clearedGradX R (lagW3 p) x hαx, hpderiv_formula p, pow_succ]
    ring
  have hg0 : g 0 ≠ 0 := by
    intro h0; have := hcg_formula 0; rw [h0, mul_zero, neg_zero, zero_mul] at this; exact h0x this
  have hg2 : g 2 ≠ 0 := by
    intro h0; have := hcg_formula 2; rw [h0, mul_zero, neg_zero, zero_mul] at this; exact h2x this
  have hg1 : g 1 = 0 := by
    have := hcg_formula 1; rw [hcg1, map_zero] at this
    have h1 := (mul_eq_zero.mp this.symm).resolve_right hs0
    exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left (pow_ne_zero _ hαx)
  have hg3 : g 3 = 0 := by
    have := hcg_formula 3; rw [hcg3, map_zero] at this
    have h1 := (mul_eq_zero.mp this.symm).resolve_right hs0
    exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left (pow_ne_zero _ hαx)
  have hg_eq : g = g02 (g 0) (g 2) := by
    funext p; fin_cases p <;> simp [g02, hg1, hg3]
  have hsumg : g 0 + g 2 ≠ 0 := by
    intro hsum0
    have hw := sum_w3_pderiv_splitProfX_eq_wronskian2 hCR.multiAffine hΔR hαx
    have hsum_zero : ∑ q : Fin 4, eval (splitProfX R x) (pderiv (lagW3 q) R) = 0 := by
      simp_rw [hpderiv_formula]
      rw [Fin.sum_univ_four, hg1, hg3]
      linear_combination -(α * (x 0 - x₀_star)) * hsum0
    rw [hsum_zero, mul_zero] at hw
    exact mul_ne_zero hAx hW2x hw.symm
  exact ⟨x, hαx, hAx, hPx, hg0, hg2, hsumg, hg_eq⟩

/-- **Case B (`s`-wrapper):** given `m`, `g = g02 g₀ g₂` (`g₀ ≠ 0, g₂ ≠ 0, g₀ + g₂ ≠ 0`),
`u 2 = v 2 = u 4 = v 4 = u 5 = v 5 = 0`, `u 1 ≠ 0 ∨ v 1 ≠ 0`, and `u 3 ≠ 0 ∨ v 3 ≠ 0`, pick
`s ≠ 0` so `a(s) 1 ≠ 0 ∧ a(s) 3 ≠ 0`, and close via `kerImgClosure_caseB_02` +
`false_of_kerImgClosure_sameLift` on `S02 = {0, 2}`! -/
private theorem false_of_caseB_s_02 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (hαm : eval m (allDegAlpha (complementPoly Q)) ≠ 0)
    {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0) (hsumg : g₀ + g₂ ≠ 0)
    (hg_eq : let R := complementPoly Q
      let α := eval m (allDegAlpha R)
      let x₀_star := -eval m (allDegGamma R) / α
      (fun p : Fin 4 ↦
        -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) R)) / α) =
        g02 g₀ g₂)
    (h1 : let R := complementPoly Q
      let α := eval m (allDegAlpha R)
      let x_pole : Fin 4 → K := ![-eval m (allDegGamma R) / α, m 0, m 1, m 2]
      (-eval (poleW0 R x_pole) (pderiv (w2V 1) R) / α ≠ 0 ∨
        -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (w2V 1) R)) / α ≠ 0))
    (h3 : let R := complementPoly Q
      let α := eval m (allDegAlpha R)
      let x_pole : Fin 4 → K := ![-eval m (allDegGamma R) / α, m 0, m 1, m 2]
      (-eval (poleW0 R x_pole) (pderiv (w2V 3) R) / α ≠ 0 ∨
        -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (w2V 3) R)) / α ≠ 0))
    (h245 : let R := complementPoly Q
      let α := eval m (allDegAlpha R)
      let x_pole : Fin 4 → K := ![-eval m (allDegGamma R) / α, m 0, m 1, m 2]
      let u : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv (w2V r) R) / α
      let v : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (w2V r) R)) / α
      u 2 = 0 ∧ v 2 = 0 ∧ u 4 = 0 ∧ v 4 = 0 ∧ u 5 = 0 ∧ v 5 = 0) :
    False := by
  set R := complementPoly Q
  set α := eval m (allDegAlpha R)
  set x₀_star := -eval m (allDegGamma R) / α
  set x_pole : Fin 4 → K := ![x₀_star, m 0, m 1, m 2]
  set u : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv (w2V r) R) / α
  set v : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (w2V r) R)) / α
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_02 h.hΔ
  obtain ⟨_, _, htau⟩ := tauUp_layB_xShift0_w23_02 h m hαm
  -- Pick `s ≠ 0` such that `s⁻¹ * u 1 + v 1 ≠ 0` and `s⁻¹ * u 3 + v 3 ≠ 0`!
  let p1 : Polynomial K := Polynomial.C (u 1) * Polynomial.X + Polynomial.C (v 1)
  let p3 : Polynomial K := Polynomial.C (u 3) * Polynomial.X + Polynomial.C (v 3)
  let q : Polynomial K := Polynomial.X * p1 * p3
  have hp_ne (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) :
      Polynomial.C a * Polynomial.X + Polynomial.C b ≠ 0 := by
    intro h0; rcases hab with ha | hb
    · have := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0; simp at this; exact ha this
    · have := congrArg (Polynomial.eval 0) h0; simp at this; exact hb this
  have hq_ne : q ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (hp_ne (u 1) (v 1) h1)) (hp_ne (u 3) (v 3) h3)
  obtain ⟨t, ht⟩ : ∃ t : K, q.eval t ≠ 0 := by
    classical
    by_contra hall; push Not at hall
    have hfin : {t : K | q.eval t = 0}.Finite := by
      simpa [Polynomial.IsRoot] using q.roots.toFinset.finite_toSet.subset
        (fun t ht' ↦ by rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]; exact ht')
    exact Set.infinite_univ (hfin.subset fun t _ ↦ hall t)
  simp only [q, p1, p3, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, mul_ne_zero_iff] at ht
  rcases ht with ⟨⟨ht0, ht1⟩, ht3⟩
  set s : K := t⁻¹
  have hs : s ≠ 0 := inv_ne_zero ht0
  set a : Fin 6 → K := s⁻¹ • u + v
  have ha1 : a 1 ≠ 0 := by
    change s⁻¹ * u 1 + v 1 ≠ 0; rw [inv_inv, mul_comm]; exact ht1
  have ha3 : a 3 ≠ 0 := by
    change s⁻¹ * u 3 + v 3 ≠ 0; rw [inv_inv, mul_comm]; exact ht3
  have h245' : u 2 = 0 ∧ v 2 = 0 ∧ u 4 = 0 ∧ v 4 = 0 ∧ u 5 = 0 ∧ v 5 = 0 := h245
  have ha2 : a 2 = 0 := by change s⁻¹ * u 2 + v 2 = 0; rw [h245'.1, h245'.2.1]; ring
  have ha4 : a 4 = 0 := by change s⁻¹ * u 4 + v 4 = 0; rw [h245'.2.2.1, h245'.2.2.2.1]; ring
  have ha5 : a 5 = 0 := by change s⁻¹ * u 5 + v 5 = 0; rw [h245'.2.2.2.2.1, h245'.2.2.2.2.2]; ring
  set b := layB (x₀_star + s) (m 0) (m 1) (m 2)
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
    intro η i q; rw [htau s hs η i q, hg_eq]; rfl
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hAs : eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) ≠ 0 := by
    have h1' := eval_allDegA_xShift0_02 R m hαm s
    dsimp only at h1'; rw [h1']; exact mul_ne_zero hαm hs
  obtain ⟨hreg, hU, hAU, hBU⟩ := s2_layered_setup_02 hCR hΔR h.hA1R h.hB1R
    (by rw [hm']; exact hαm) hAs
  let S02 : Finset (Fin 5) := {0, 2}
  let U_B : Finset (Vertex 4) := {w2V 5, lagW3 2, lagW3 3}
  have hSURJ : ∀ i ∈ S02, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ w', w' ≠ top4V → tauUp R b η i w' = w w' := by
    intro i hi w
    have hc : i = 0 ∨ i = 2 := by simp only [S02, Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
    rcases hc with rfl | rfl
    · exact surj_tau0_g02 R b a hg0 hW23 w
    · exact surj_tau2_g02 R b a hg2 ha3 hW23 w
  have hclosure := kerImgClosure_caseB_02 R b a hg0 hg2 hsumg ha1 ha2 ha3 ha4 ha5 hW23
  exact false_of_kerImgClosure_sameLift hCR b hreg (layU R (x₀_star + s) (m 0) (m 1) (m 2))
    (fun i _ ↦ hU i) hAU hBU hSURJ U_B
    (fun u' hu' ↦ by
      have hu_cases : u' = w2V 5 ∨ u' = lagW3 2 ∨ u' = lagW3 3 := by
        simp only [U_B, Finset.mem_insert, Finset.mem_singleton] at hu'; exact hu'
      rcases hu_cases with rfl | rfl | rfl <;> decide)
    bot4V (by decide) (by decide)
    (fun u' hu' i hi j hj ↦ by
      have hu_cases : u' = w2V 5 ∨ u' = lagW3 2 ∨ u' = lagW3 3 := by
        simp only [U_B, Finset.mem_insert, Finset.mem_singleton] at hu'; exact hu'
      rcases hu_cases with rfl | rfl | rfl <;> revert i j hi hj <;> decide)
    hclosure

set_option maxHeartbeats 1200000 in
/-- **Case C (`s*` hyperplane wrapper):** given `m`, `g = g02 g₀ g₂` (`g₀ ≠ 0, g₂ ≠ 0`),
`u 0 ≠ 0, u 1 = -u 0`, and `u 2 = v 2 = u 3 = v 3 = u 4 = v 4 = u 5 = v 5 = 0`, chooses `s* ≠ 0`
so an explicit `w` with `eval w L ≠ 0` lies in `Im(tau_3(s*))` AND `a₀(s*) ≠ 0`, then closes
unconditionally via `false_of_caseC_02_of_L3_ne`! -/
private theorem false_of_caseC_s_02 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (hαm : eval m (allDegAlpha (complementPoly Q)) ≠ 0)
    {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    (hg_eq : let R := complementPoly Q
      let α := eval m (allDegAlpha R)
      let x₀_star := -eval m (allDegGamma R) / α
      (fun p : Fin 4 ↦
        -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) R)) / α) =
        g02 g₀ g₂)
    (hC : let R := complementPoly Q
      let α := eval m (allDegAlpha R)
      let x_pole : Fin 4 → K := ![-eval m (allDegGamma R) / α, m 0, m 1, m 2]
      let u : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv (w2V r) R) / α
      let v : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (w2V r) R)) / α
      u 0 ≠ 0 ∧ u 1 = -u 0 ∧ u 2 = 0 ∧ v 2 = 0 ∧ u 3 = 0 ∧ v 3 = 0 ∧
      u 4 = 0 ∧ v 4 = 0 ∧ u 5 = 0 ∧ v 5 = 0) :
    False := by
  set R := complementPoly Q
  set α := eval m (allDegAlpha R)
  set x₀_star := -eval m (allDegGamma R) / α
  set x_pole : Fin 4 → K := ![x₀_star, m 0, m 1, m 2]
  set u : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv (w2V r) R) / α
  set v : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (w2V r) R)) / α
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_02 h.hΔ
  obtain ⟨_, _, htau⟩ := tauUp_layB_xShift0_w23_02 h m hαm
  -- `U := layU R (x₀_star + s) (m 0) (m 1) (m 2)` is INDEPENDENT of `s`!
  set U : Vertex 4 → K := layU R (x₀_star + 1) (m 0) (m 1) (m 2)
  have hU_indep (s : K) : layU R (x₀_star + s) (m 0) (m 1) (m 2) = U := by
    unfold U layU x4Val
    have hmid_eq : midTriple (![x₀_star + s, m 0, m 1, m 2] : Fin 4 → K) =
        midTriple (![x₀_star + 1, m 0, m 1, m 2] : Fin 4 → K) := by
      funext i; fin_cases i <;> rfl
    rw [hmid_eq]
  -- Define the `s`-independent leading polynomial `L` of `shiftPolyBT U (pderiv top4V R)`:
  have hP_ne : pderiv top4V R ≠ 0 := by
    intro h0
    have h1 := eval_allDegA_xShift0_02 R m hαm 1
    dsimp only at h1
    have h2 : eval (topProfile (x₀_star + 1) (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V R) =
        eval ![x₀_star + 1, m 0, m 1, m 2] (allDegA R) := by
      have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
      have hAs : eval ![x₀_star + 1, m 0, m 1, m 2] (allDegA R) ≠ 0 := by
        rw [h1]; exact mul_ne_zero hαm one_ne_zero
      obtain ⟨hreg, _, _, _⟩ := s2_layered_setup_02 hCR hΔR h.hA1R h.hB1R
        (by rw [hm']; exact hαm) hAs
      exfalso; exact hreg 0 (by rw [h0, map_zero])
    rw [h0, map_zero, h1, mul_one] at h2
    exact hαm h2.symm
  set Ps : MvPolynomial (Vertex 4) K := shiftPolyBT U (pderiv top4V R)
  have hex : ∃ d : ℕ, homogPartBT d Ps ≠ 0 := exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hP_ne)
  set ord : ℕ := @Nat.find _ (Classical.decPred _) hex
  set L : MvPolynomial (Vertex 4) K := homogPartBT ord Ps
  have hL_ne : L ≠ 0 := @Nat.find_spec _ (Classical.decPred _) hex
  have hL_top : L.degreeOf top4V = 0 := by
    have hP_top : (pderiv top4V R).degreeOf top4V = 0 :=
      degreeOf_pderiv_self_eq_zero_bt (hCR.multiAffine top4V)
    have hPs_top : Ps.degreeOf top4V = 0 := by
      have hk : killVarBT top4V Ps = Ps := MvPolynomial.funext fun w ↦ by
        rw [eval_killVarBT]
        have hev (y : Vertex 4 → K) : eval y Ps = eval (fun v ↦ y v + U v) (pderiv top4V R) := by
          dsimp only [Ps]
          induction pderiv top4V R using MvPolynomial.induction_on with
          | C a => simp [shiftPolyBT]
          | add p q hp hq => simp only [shiftPolyBT, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
          | mul_X p v ih => simp only [shiftPolyBT, eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C] at ih ⊢; rw [ih]
        rw [hev, hev]
        have hP0 : killVarBT top4V (pderiv top4V R) = pderiv top4V R := by
          ext μ; rw [coeff_killVarBT]; split_ifs with hμ
          · rfl
          · by_contra hne
            have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))
            omega
        rw [← hP0, eval_killVarBT, eval_killVarBT]
        exact congrArg (fun f ↦ eval f (pderiv top4V R)) (funext fun u ↦ by by_cases hu : u = top4V <;> simp [hu])
      rw [← hk, degreeOf_killVarBT_self]
    exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le ord top4V Ps).trans_eq hPs_top)
  -- Define the 3 auxiliary linear forms `D, C₀, C₁` and pick `w` off their zero locus!
  set D : MvPolynomial (Vertex 4) K := X (singV 2) - X (singV 1)
  set C₀ : MvPolynomial (Vertex 4) K :=
    X (lagW3 3) - C g₀ * X (w2V 2) - C g₂ * X (w2V 5) - C (v 0) * X (singV 2) - C (v 1) * X (singV 1)
  set C₁ : MvPolynomial (Vertex 4) K := C₀ + C (v 0) * D
  have hD_ne : D ≠ 0 := by
    intro h0
    have := congrArg (eval (Pi.single (singV 2) (1 : K))) h0
    simp only [D, map_sub, eval_X, map_zero, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : singV 1 ≠ singV 2), sub_zero] at this
    exact one_ne_zero this
  have hC0_ne : C₀ ≠ 0 := by
    intro h0
    have := congrArg (eval (Pi.single (lagW3 3) (1 : K))) h0
    simp only [C₀, map_sub, map_mul, eval_C, eval_X, map_zero, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : w2V 2 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : w2V 5 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : singV 2 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : singV 1 ≠ lagW3 3), mul_zero, sub_zero] at this
    exact one_ne_zero this
  have hC1_ne : C₁ ≠ 0 := by
    intro h0
    have := congrArg (eval (Pi.single (lagW3 3) (1 : K))) h0
    simp only [C₁, C₀, D, map_add, map_sub, map_mul, eval_C, eval_X, map_zero, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : w2V 2 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : w2V 5 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : singV 2 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : singV 1 ≠ lagW3 3), mul_zero, sub_zero, add_zero] at this
    exact one_ne_zero this
  obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hL_ne hD_ne) hC0_ne) hC1_ne)
  simp only [map_mul, mul_ne_zero_iff] at hw₀
  rcases hw₀ with ⟨⟨⟨hLw₀, hDw₀⟩, hC0w₀⟩, hC1w₀⟩
  set w : Vertex 4 → K := update w₀ top4V 0
  have hLw : eval w L ≠ 0 := by
    have hk : killVarBT top4V L = L := by
      ext μ; rw [coeff_killVarBT]; split_ifs with hμ
      · rfl
      · by_contra hne
        have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))
        omega
    have heq : eval w L = eval w₀ L := by
      rw [← hk, eval_killVarBT, eval_killVarBT]
      exact congrArg (fun f ↦ eval f L) (funext fun x ↦ by by_cases hx : x = top4V <;> simp [w, hx])
    rwa [heq]
  have hw_eq (z : Vertex 4) (hz : z ≠ top4V) : w z = w₀ z := update_of_ne hz _ _
  have hDw : eval w D ≠ 0 := by
    have : eval w D = eval w₀ D := by
      simp only [D, map_sub, eval_X, hw_eq (singV 2) (by decide), hw_eq (singV 1) (by decide)]
    rwa [this]
  have hC0w : eval w C₀ ≠ 0 := by
    have : eval w C₀ = eval w₀ C₀ := by
      simp only [C₀, map_sub, map_mul, eval_C, eval_X, hw_eq (lagW3 3) (by decide),
        hw_eq (w2V 2) (by decide), hw_eq (w2V 5) (by decide),
        hw_eq (singV 2) (by decide), hw_eq (singV 1) (by decide)]
    rwa [this]
  have hC1w : eval w C₁ ≠ 0 := by
    have : eval w C₁ = eval w₀ C₁ := by
      simp only [C₁, C₀, D, map_add, map_sub, map_mul, eval_C, eval_X, hw_eq (lagW3 3) (by decide),
        hw_eq (w2V 2) (by decide), hw_eq (w2V 5) (by decide),
        hw_eq (singV 2) (by decide), hw_eq (singV 1) (by decide)]
    rwa [this]
  -- Choose **`s* = u 0 * eval w D / eval w C₀ ≠ 0`**!
  have hC' : u 0 ≠ 0 ∧ u 1 = -u 0 ∧ u 2 = 0 ∧ v 2 = 0 ∧ u 3 = 0 ∧ v 3 = 0 ∧
      u 4 = 0 ∧ v 4 = 0 ∧ u 5 = 0 ∧ v 5 = 0 := hC
  set s : K := u 0 * eval w D / eval w C₀
  have hs : s ≠ 0 := div_ne_zero (mul_ne_zero hC'.1 hDw) hC0w
  set a : Fin 6 → K := s⁻¹ • u + v
  have ha0 : a 0 ≠ 0 := by
    have heq : a 0 = eval w C₁ / eval w D := by
      change s⁻¹ * u 0 + v 0 = eval w C₁ / eval w D
      dsimp only [s, C₁, C₀, D] at hDw hC0w ⊢
      simp only [map_add, map_sub, map_mul, eval_C, eval_X] at hDw hC0w ⊢
      have hu0' : u 0 ≠ 0 := hC'.1
      field_simp [hu0', hDw, hC0w]
    rw [heq]; exact div_ne_zero hC1w hDw
  have ha2 : a 2 = 0 := by change s⁻¹ * u 2 + v 2 = 0; rw [hC'.2.2.1, hC'.2.2.2.1]; ring
  have ha3 : a 3 = 0 := by change s⁻¹ * u 3 + v 3 = 0; rw [hC'.2.2.2.2.1, hC'.2.2.2.2.2.1]; ring
  have ha4 : a 4 = 0 := by change s⁻¹ * u 4 + v 4 = 0; rw [hC'.2.2.2.2.2.2.1, hC'.2.2.2.2.2.2.2.1]; ring
  have ha5 : a 5 = 0 := by change s⁻¹ * u 5 + v 5 = 0; rw [hC'.2.2.2.2.2.2.2.2.1, hC'.2.2.2.2.2.2.2.2.2]; ring
  have he1_zero : a 0 * w (singV 2) + a 1 * w (singV 1) + g₀ * w (w2V 2) + g₂ * w (w2V 5) = w (lagW3 3) := by
    change (s⁻¹ * u 0 + v 0) * w (singV 2) + (s⁻¹ * u 1 + v 1) * w (singV 1) +
      g₀ * w (w2V 2) + g₂ * w (w2V 5) = w (lagW3 3)
    rw [hC'.2.1]
    dsimp only [s, C₀, D] at hDw hC0w ⊢
    simp only [map_sub, map_mul, eval_C, eval_X] at hDw hC0w ⊢
    have hu0' : u 0 ≠ 0 := hC'.1
    field_simp [hu0', hDw, hC0w]; ring
  set b := layB (x₀_star + s) (m 0) (m 1) (m 2)
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
    intro η i q; rw [htau s hs η i q, hg_eq]; rfl
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hAs : eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) ≠ 0 := by
    have h1' := eval_allDegA_xShift0_02 R m hαm s
    dsimp only at h1'; rw [h1']; exact mul_ne_zero hαm hs
  obtain ⟨hreg, hU, hAU, hBU⟩ := s2_layered_setup_02 hCR hΔR h.hA1R h.hB1R
    (by rw [hm']; exact hαm) hAs
  rw [hU_indep s] at hU hAU hBU
  -- Construct the explicit preimage `η` with `tauUp R b η 3 = w`!
  let η₀ : Vertex 5 → K := fun u₅ ↦
    if u₅ 3 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 3 u₅) else 0
  let η : Vertex 5 → K := η₀ +
    ((w (lagW3 0) - tauUp R b η₀ 3 (lagW3 0)) / g₂) • Pi.single ![false, true, true, false, true] 1 +
    ((w (lagW3 1) - tauUp R b η₀ 3 (lagW3 1)) / g₂) • Pi.single ![true, false, true, false, true] 1 +
    ((w (lagW3 2) - tauUp R b η₀ 3 (lagW3 2)) / g₂) • Pi.single ![true, true, false, false, true] 1
  have htau3_η : tauUp R b η 3 = w := by
    funext z
    dsimp only [η]
    rw [tauUp_add_02, tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true z : Vertex 5) < 4
    · rw [tauUp_lt4_single_false_main R b (by decide) hlt,
        tauUp_lt4_single_false_main R b (by decide) hlt,
        tauUp_lt4_single_false_main R b (by decide) hlt]
      simp only [mul_zero, add_zero, tauUp, hlt, ↓reduceIte, η₀, Fin.insertNth_apply_same, true_and,
        Fin.removeNth_insertNth]
    · by_cases htop : z = top4V
      · subst htop
        rw [tauUp_top, tauUp_top, tauUp_top, tauUp_top]
        simp [w]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_main 3 z hlt htop
        have hp0 (q : Fin 4) : tauUp R b (Pi.single ![false, true, true, false, true] (1 : K)) 3 (lagW3 q) =
            if q = 0 then g₂ else 0 := by
          rw [hW23]; rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 2 (by decide) (by decide)]; simp [g02]
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide)]; simp
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide)]; simp
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide)]; simp
        have hp1 (q : Fin 4) : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 3 (lagW3 q) =
            if q = 1 then g₂ else 0 := by
          rw [hW23]; rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide)]; simp
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 2 (by decide) (by decide)]; simp [g02]
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide)]; simp
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide)]; simp
        have hp2 (q : Fin 4) : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 3 (lagW3 q) =
            if q = 2 then g₂ else 0 := by
          rw [hW23]; rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide)]; simp
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide)]; simp
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_single_main 2 (by decide) (by decide)]; simp [g02]
          · rw [sum_w2_single_eq_zero_main (by decide), sum_w3_single_eq_zero_main (by decide)]; simp
        rw [hp0 q, hp1 q, hp2 q]
        rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 from by decide) q with rfl | rfl | rfl | rfl
        · simp; field_simp [hg2]; ring
        · simp; field_simp [hg2]; ring
        · simp; field_simp [hg2]; ring
        · simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
          rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four]
          simp only [ha2, ha3, ha4, ha5, g02, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, zero_mul, add_zero, zero_add]
          dsimp only [η₀]
          have h0_eq : (Fin.insertNth ((3 : Fin 5).succAbove 3) false (w2V 0) : Vertex 5) = ![false, false, true, true, false] := by decide
          have h1_eq : (Fin.insertNth ((3 : Fin 5).succAbove 3) false (w2V 1) : Vertex 5) = ![false, true, false, true, false] := by decide
          have hg0_eq : (Fin.insertNth ((3 : Fin 5).succAbove 3) false (lagW3 0) : Vertex 5) = ![false, true, true, true, false] := by decide
          have hg2_eq : (Fin.insertNth ((3 : Fin 5).succAbove 3) false (lagW3 2) : Vertex 5) = ![true, true, false, true, false] := by decide
          rw [h0_eq, h1_eq, hg0_eq, hg2_eq]
          rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
          rw [show Fin.removeNth (3 : Fin 5) ![false, false, true, true, false] = singV 2 by decide,
            show Fin.removeNth (3 : Fin 5) ![false, true, false, true, false] = singV 1 by decide,
            show Fin.removeNth (3 : Fin 5) ![false, true, true, true, false] = w2V 2 by decide,
            show Fin.removeNth (3 : Fin 5) ![true, true, false, true, false] = w2V 5 by decide]
          linear_combination he1_zero
  -- Feed directly into `false_of_caseC_02_of_L3_ne`!
  refine false_of_caseC_02_of_L3_ne hCR b hreg U hU hAU hBU a hg0 hg2 ha0 ha2 ha3 ha4 ha5 hW23 ?_
  exact ⟨η, by rw [htau3_η]; exact hLw⟩

/-- **`Tg = {0, 2}` `star2` closure:** `v 2 = true ⇒ layeredGradG v = 0` forces `2 ≤ globalMinOrderBT`. -/
private theorem two_le_globalMinOrderBT_of_g02_star2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q ({0, 2} : Finset (Fin 4)))
    (hZ2 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 → v 2 = true →
        layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v = 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 := by
  set R := complementPoly Q
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_02 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_02 h.hΔ
  have hvan_open (p : MvPolynomial (Fin 3) K)
      (hp : ∀ m : Fin 3 → K, eval m (allDegAlpha R) ≠ 0 → eval m p = 0) : p = 0 := by
    have hmul : allDegAlpha R * p = 0 := MvPolynomial.funext fun m ↦ by
      rw [map_zero, map_mul]
      by_cases hm : eval m (allDegAlpha R) = 0
      · rw [hm, zero_mul]
      · rw [hp m hm, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hαR
  have hw2_0 : w2MidPoly_02 R 0 = 0 := hvan_open _ fun m hαm ↦ by
    rw [eval_w2MidPoly_eq_layeredGradG_02 h m hαm 0]
    exact hZ2 _ _ _ _ (genericPoleTriple_of_alpha_ne_02_main R m hαm) (w2V 0) (by decide) (by decide)
  have hw2_2 : w2MidPoly_02 R 2 = 0 := hvan_open _ fun m hαm ↦ by
    rw [eval_w2MidPoly_eq_layeredGradG_02 h m hαm 2]
    exact hZ2 _ _ _ _ (genericPoleTriple_of_alpha_ne_02_main R m hαm) (w2V 2) (by decide) (by decide)
  have hw2_4 : w2MidPoly_02 R 4 = 0 := hvan_open _ fun m hαm ↦ by
    rw [eval_w2MidPoly_eq_layeredGradG_02 h m hαm 4]
    exact hZ2 _ _ _ _ (genericPoleTriple_of_alpha_ne_02_main R m hαm) (w2V 4) (by decide) (by decide)
  have hu_rels (m : Fin 3 → K) (hαm : eval m (allDegAlpha R) ≠ 0) :
      let α := eval m (allDegAlpha R)
      let x₀_star := -eval m (allDegGamma R) / α
      let x_pole : Fin 4 → K := ![x₀_star, m 0, m 1, m 2]
      let u : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv (w2V r) R) / α
      (∀ r : Fin 6, u r = -eval m (w2MidPoly_02 R r) / α ^ 2) ∧
      u 0 = 0 ∧ u 2 = 0 ∧ u 4 = 0 ∧ u 1 = -(u 3 + u 5) := by
    intro α x₀_star x_pole u
    obtain ⟨hG_rel, _, _⟩ := tauUp_layB_xShift0_w23_02 h m hαm
    have hu_eq (r : Fin 6) : u r = -eval m (w2MidPoly_02 R r) / α ^ 2 := by
      dsimp only [u, α, x₀_star, x_pole, R]; rw [hG_rel r, ← eval_w2MidPoly_eq_layeredGradG_02 h m hαm r]
      field_simp [hαm]
    have hgen := genericPoleTriple_of_alpha_ne_02_main R m hαm
    obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀_star (m 0) (m 1) hgen
    have hsumG := sum_w2V_layeredGradG_eq_zero hCR.multiAffine hΔR x₀_star (m 0) (m 1) (m 2) hA0_top hB0_top
    simp only [Fin.sum_univ_six] at hsumG
    have h0 : u 0 = 0 := by rw [hu_eq 0, hw2_0, map_zero, neg_zero, zero_div]
    have h2 : u 2 = 0 := by rw [hu_eq 2, hw2_2, map_zero, neg_zero, zero_div]
    have h4 : u 4 = 0 := by rw [hu_eq 4, hw2_4, map_zero, neg_zero, zero_div]
    have h1 : u 1 = -(u 3 + u 5) := by
      rw [hu_eq 1, hu_eq 3, hu_eq 5,
        eval_w2MidPoly_eq_layeredGradG_02 h m hαm 1,
        eval_w2MidPoly_eq_layeredGradG_02 h m hαm 3,
        eval_w2MidPoly_eq_layeredGradG_02 h m hαm 5]
      have g0 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 0) = 0 :=
        hZ2 _ _ _ _ hgen (w2V 0) (by decide) (by decide)
      have g2 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 2) = 0 :=
        hZ2 _ _ _ _ hgen (w2V 2) (by decide) (by decide)
      have g4 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 4) = 0 :=
        hZ2 _ _ _ _ hgen (w2V 4) (by decide) (by decide)
      linear_combination (-hsumG + g0 + g2 + g4) / α ^ 2
    exact ⟨hu_eq, h0, h2, h4, h1⟩
  have hren_ne {p : MvPolynomial (Fin 3) K} (hp : p ≠ 0) : rename Fin.succ p ≠ 0 := fun h0 ↦
    hp (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  by_cases h5 : w2MidPoly_02 R 5 ≠ 0
  · exfalso
    by_cases h35 : w2MidPoly_02 R 3 + w2MidPoly_02 R 5 ≠ 0
    · obtain ⟨x, hαx, _, hPx, hg0, hg2, _, hg_eq⟩ := pick_g02_point h hT
        (rename Fin.succ (w2MidPoly_02 R 5 * (w2MidPoly_02 R 3 + w2MidPoly_02 R 5)))
        (hren_ne (mul_ne_zero h5 h35))
      have hmid : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid, map_mul, map_add, mul_ne_zero_iff] at hPx
      obtain ⟨hu_eq, hu0, hu2, hu4, hu1⟩ := hu_rels (midTriple x) hαx
      dsimp only at hu_eq hu0 hu2 hu4 hu1
      have hu5 : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 5) R) / eval (midTriple x) (allDegAlpha R)) ≠ 0 := by
        rw [hu_eq 5]; exact div_ne_zero (neg_ne_zero.mpr hPx.1) (pow_ne_zero 2 hαx)
      have hu35 : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 3) R) / eval (midTriple x) (allDegAlpha R)) +
          (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 5) R) / eval (midTriple x) (allDegAlpha R)) ≠ 0 := by
        rw [hu_eq 3, hu_eq 5]
        have : -eval (midTriple x) (w2MidPoly_02 R 3) / eval (midTriple x) (allDegAlpha R) ^ 2 +
            -eval (midTriple x) (w2MidPoly_02 R 5) / eval (midTriple x) (allDegAlpha R) ^ 2 =
            -(eval (midTriple x) (w2MidPoly_02 R 3) + eval (midTriple x) (w2MidPoly_02 R 5)) /
              eval (midTriple x) (allDegAlpha R) ^ 2 := by ring
        rw [this]; exact div_ne_zero (neg_ne_zero.mpr hPx.2) (pow_ne_zero 2 hαx)
      exact false_of_caseA_02 h (midTriple x) hαx hg0 hg2 hg_eq spec1a
        (det_1a_02 hg0 hg2 hu0 hu1 hu2 hu4 hu5 hu35) (Or.inr (Or.inr (Or.inl hu5)))
    · push Not at h35
      obtain ⟨x, hαx, _, hPx, hg0, hg2, hsumg, hg_eq⟩ := pick_g02_point h hT
        (rename Fin.succ (w2MidPoly_02 R 5)) (hren_ne h5)
      have hmid : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid] at hPx
      obtain ⟨hu_eq, hu0, hu2, hu4, hu1⟩ := hu_rels (midTriple x) hαx
      dsimp only at hu_eq hu0 hu2 hu4 hu1
      have hu5 : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 5) R) / eval (midTriple x) (allDegAlpha R)) ≠ 0 := by
        rw [hu_eq 5]; exact div_ne_zero (neg_ne_zero.mpr hPx) (pow_ne_zero 2 hαx)
      have hu3 : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 3) R) / eval (midTriple x) (allDegAlpha R)) =
          -(-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 5) R) / eval (midTriple x) (allDegAlpha R)) := by
        rw [hu_eq 3, hu_eq 5]
        have h35_ev : eval (midTriple x) (w2MidPoly_02 R 3) + eval (midTriple x) (w2MidPoly_02 R 5) = 0 := by
          rw [← map_add, h35, map_zero]
        linear_combination -h35_ev / eval (midTriple x) (allDegAlpha R) ^ 2
      have hu1' : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 1) R) / eval (midTriple x) (allDegAlpha R)) = 0 := by
        rw [hu1, hu3]; ring
      exact false_of_caseA_02 h (midTriple x) hαx hg0 hg2 hg_eq spec1b
        (det_1b_02 hg0 hg2 hsumg hu0 hu1' hu2 hu3 hu4 hu5) (Or.inr (Or.inr (Or.inl hu5)))
  · push Not at h5
    by_cases h3 : w2MidPoly_02 R 3 ≠ 0
    · exfalso
      obtain ⟨x, hαx, _, hPx, hg0, hg2, hsumg, hg_eq⟩ := pick_g02_point h hT
        (rename Fin.succ (w2MidPoly_02 R 3)) (hren_ne h3)
      have hmid : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid] at hPx
      obtain ⟨hu_eq, hu0, hu2, hu4, hu1⟩ := hu_rels (midTriple x) hαx
      dsimp only at hu_eq hu0 hu2 hu4 hu1
      set m := midTriple x
      set α := eval m (allDegAlpha R)
      set x_pole : Fin 4 → K := ![-eval m (allDegGamma R) / α, m 0, m 1, m 2]
      set u : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv (w2V r) R) / α
      set v : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (w2V r) R)) / α
      have hu5 : u 5 = 0 := by dsimp only [u]; rw [hu_eq 5, h5, map_zero, neg_zero, zero_div]
      have hu3 : u 3 ≠ 0 := by dsimp only [u]; rw [hu_eq 3]; exact div_ne_zero (neg_ne_zero.mpr hPx) (pow_ne_zero 2 hαx)
      have hu1' : u 1 = -u 3 := by change u 1 = -(u 3 + u 5) at hu1; rw [hu1, hu5, add_zero]
      by_cases hv245 : v 2 ≠ 0 ∨ v 4 ≠ 0 ∨ v 5 ≠ 0
      · exact false_of_caseA_02 h m hαx hg0 hg2 hg_eq spec1c
          (det_1c_02 hg0 hg2 hsumg hu0 hu1' hu2 hu4 hu5 hu3)
          (by rcases hv245 with h' | h' | h'
              · exact Or.inl (Or.inr h')
              · exact Or.inr (Or.inl (Or.inr h'))
              · exact Or.inr (Or.inr (Or.inr h')))
      · push Not at hv245
        exact false_of_caseB_s_02 h m hαx hg0 hg2 hsumg hg_eq
          (show u 1 ≠ 0 ∨ v 1 ≠ 0 from Or.inl (by rw [hu1']; exact neg_ne_zero.mpr hu3))
          (show u 3 ≠ 0 ∨ v 3 ≠ 0 from Or.inl hu3)
          ⟨hu2, hv245.1, hu4, hv245.2.1, hu5, hv245.2.2⟩
    · push Not at h3
      refine two_le_globalMinOrderBT_of_w2MidPoly_zero_02 h fun r ↦ ?_
      fin_cases r
      · exact hw2_0
      · refine hvan_open _ fun m hαm ↦ ?_
        obtain ⟨hu_eq, _, _, _, hu1⟩ := hu_rels m hαm
        have h10 := hu_eq 1
        rw [hu1, hu_eq 3, hu_eq 5, h3, h5, map_zero, neg_zero, zero_div, add_zero, neg_zero] at h10
        have := (div_eq_zero_iff.mp h10.symm).resolve_right (pow_ne_zero 2 hαm)
        exact neg_eq_zero.mp this
      · exact hw2_2
      · exact h3
      · exact hw2_4
      · exact h5

/-- **`Tg = {0, 2}` `star0` closure:** `v 0 = true ⇒ layeredGradG v = 0` forces `2 ≤ globalMinOrderBT`. -/
private theorem two_le_globalMinOrderBT_of_g02_star0 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q ({0, 2} : Finset (Fin 4)))
    (hZ0 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 → v 0 = true →
        layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v = 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 := by
  set R := complementPoly Q
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_02 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_02 h.hΔ
  have hvan_open (p : MvPolynomial (Fin 3) K)
      (hp : ∀ m : Fin 3 → K, eval m (allDegAlpha R) ≠ 0 → eval m p = 0) : p = 0 := by
    have hmul : allDegAlpha R * p = 0 := MvPolynomial.funext fun m ↦ by
      rw [map_zero, map_mul]
      by_cases hm : eval m (allDegAlpha R) = 0
      · rw [hm, zero_mul]
      · rw [hp m hm, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hαR
  have hw2_3 : w2MidPoly_02 R 3 = 0 := hvan_open _ fun m hαm ↦ by
    rw [eval_w2MidPoly_eq_layeredGradG_02 h m hαm 3]
    exact hZ0 _ _ _ _ (genericPoleTriple_of_alpha_ne_02_main R m hαm) (w2V 3) (by decide) (by decide)
  have hw2_4 : w2MidPoly_02 R 4 = 0 := hvan_open _ fun m hαm ↦ by
    rw [eval_w2MidPoly_eq_layeredGradG_02 h m hαm 4]
    exact hZ0 _ _ _ _ (genericPoleTriple_of_alpha_ne_02_main R m hαm) (w2V 4) (by decide) (by decide)
  have hw2_5 : w2MidPoly_02 R 5 = 0 := hvan_open _ fun m hαm ↦ by
    rw [eval_w2MidPoly_eq_layeredGradG_02 h m hαm 5]
    exact hZ0 _ _ _ _ (genericPoleTriple_of_alpha_ne_02_main R m hαm) (w2V 5) (by decide) (by decide)
  have hu_rels (m : Fin 3 → K) (hαm : eval m (allDegAlpha R) ≠ 0) :
      let α := eval m (allDegAlpha R)
      let x₀_star := -eval m (allDegGamma R) / α
      let x_pole : Fin 4 → K := ![x₀_star, m 0, m 1, m 2]
      let u : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv (w2V r) R) / α
      (∀ r : Fin 6, u r = -eval m (w2MidPoly_02 R r) / α ^ 2) ∧
      u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0 ∧ u 1 = -(u 0 + u 2) := by
    intro α x₀_star x_pole u
    obtain ⟨hG_rel, _, _⟩ := tauUp_layB_xShift0_w23_02 h m hαm
    have hu_eq (r : Fin 6) : u r = -eval m (w2MidPoly_02 R r) / α ^ 2 := by
      dsimp only [u, α, x₀_star, x_pole, R]; rw [hG_rel r, ← eval_w2MidPoly_eq_layeredGradG_02 h m hαm r]
      field_simp [hαm]
    have hgen := genericPoleTriple_of_alpha_ne_02_main R m hαm
    obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀_star (m 0) (m 1) hgen
    have hsumG := sum_w2V_layeredGradG_eq_zero hCR.multiAffine hΔR x₀_star (m 0) (m 1) (m 2) hA0_top hB0_top
    simp only [Fin.sum_univ_six] at hsumG
    have h3 : u 3 = 0 := by rw [hu_eq 3, hw2_3, map_zero, neg_zero, zero_div]
    have h4 : u 4 = 0 := by rw [hu_eq 4, hw2_4, map_zero, neg_zero, zero_div]
    have h5 : u 5 = 0 := by rw [hu_eq 5, hw2_5, map_zero, neg_zero, zero_div]
    have h1 : u 1 = -(u 0 + u 2) := by
      rw [hu_eq 1, hu_eq 0, hu_eq 2,
        eval_w2MidPoly_eq_layeredGradG_02 h m hαm 1,
        eval_w2MidPoly_eq_layeredGradG_02 h m hαm 0,
        eval_w2MidPoly_eq_layeredGradG_02 h m hαm 2]
      have g3 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 3) = 0 :=
        hZ0 _ _ _ _ hgen (w2V 3) (by decide) (by decide)
      have g4 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 4) = 0 :=
        hZ0 _ _ _ _ hgen (w2V 4) (by decide) (by decide)
      have g5 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 5) = 0 :=
        hZ0 _ _ _ _ hgen (w2V 5) (by decide) (by decide)
      linear_combination (-hsumG + g3 + g4 + g5) / α ^ 2
    exact ⟨hu_eq, h3, h4, h5, h1⟩
  have hren_ne {p : MvPolynomial (Fin 3) K} (hp : p ≠ 0) : rename Fin.succ p ≠ 0 := fun h0 ↦
    hp (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  by_cases h2 : w2MidPoly_02 R 2 ≠ 0
  · exfalso
    by_cases h0 : w2MidPoly_02 R 0 ≠ 0
    · by_cases h02 : w2MidPoly_02 R 0 + w2MidPoly_02 R 2 ≠ 0
      · obtain ⟨x, hαx, _, hPx, hg0, hg2, hsumg, hg_eq⟩ := pick_g02_point h hT
          (rename Fin.succ (w2MidPoly_02 R 0 * w2MidPoly_02 R 2 * (w2MidPoly_02 R 0 + w2MidPoly_02 R 2)))
          (hren_ne (mul_ne_zero (mul_ne_zero h0 h2) h02))
        have hmid : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
        rw [eval_rename, hmid, map_mul, map_mul, map_add, mul_ne_zero_iff, mul_ne_zero_iff] at hPx
        obtain ⟨hu_eq, hu3, hu4, hu5, hu1⟩ := hu_rels (midTriple x) hαx
        dsimp only at hu_eq hu3 hu4 hu5 hu1
        have hu0 : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
            midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 0) R) / eval (midTriple x) (allDegAlpha R)) ≠ 0 := by
          rw [hu_eq 0]; exact div_ne_zero (neg_ne_zero.mpr hPx.1.1) (pow_ne_zero 2 hαx)
        have hu2 : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
            midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 2) R) / eval (midTriple x) (allDegAlpha R)) ≠ 0 := by
          rw [hu_eq 2]; exact div_ne_zero (neg_ne_zero.mpr hPx.1.2) (pow_ne_zero 2 hαx)
        have hu02 : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
            midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 0) R) / eval (midTriple x) (allDegAlpha R)) +
            (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
            midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 2) R) / eval (midTriple x) (allDegAlpha R)) ≠ 0 := by
          rw [hu_eq 0, hu_eq 2]
          have : -eval (midTriple x) (w2MidPoly_02 R 0) / eval (midTriple x) (allDegAlpha R) ^ 2 +
              -eval (midTriple x) (w2MidPoly_02 R 2) / eval (midTriple x) (allDegAlpha R) ^ 2 =
              -(eval (midTriple x) (w2MidPoly_02 R 0) + eval (midTriple x) (w2MidPoly_02 R 2)) /
                eval (midTriple x) (allDegAlpha R) ^ 2 := by ring
          rw [this]; exact div_ne_zero (neg_ne_zero.mpr hPx.2) (pow_ne_zero 2 hαx)
        exact false_of_caseA_02 h (midTriple x) hαx hg0 hg2 hg_eq spec2a
          (det_2a_02 hg0 hg2 hsumg hu1 hu3 hu4 hu5 hu0 hu2 hu02) (Or.inl (Or.inl hu2))
      · push Not at h02
        obtain ⟨x, hαx, _, hPx, hg0, hg2, _, hg_eq⟩ := pick_g02_point h hT
          (rename Fin.succ (w2MidPoly_02 R 2)) (hren_ne h2)
        have hmid : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
        rw [eval_rename, hmid] at hPx
        obtain ⟨hu_eq, hu3, hu4, hu5, hu1⟩ := hu_rels (midTriple x) hαx
        dsimp only at hu_eq hu3 hu4 hu5 hu1
        have hu2 : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
            midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 2) R) / eval (midTriple x) (allDegAlpha R)) ≠ 0 := by
          rw [hu_eq 2]; exact div_ne_zero (neg_ne_zero.mpr hPx) (pow_ne_zero 2 hαx)
        have hu0' : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
            midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 0) R) / eval (midTriple x) (allDegAlpha R)) =
            -(-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
            midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 2) R) / eval (midTriple x) (allDegAlpha R)) := by
          rw [hu_eq 0, hu_eq 2]
          have h02_ev : eval (midTriple x) (w2MidPoly_02 R 0) + eval (midTriple x) (w2MidPoly_02 R 2) = 0 := by
            rw [← map_add, h02, map_zero]
          linear_combination -h02_ev / eval (midTriple x) (allDegAlpha R) ^ 2
        have hu1' : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
            midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 1) R) / eval (midTriple x) (allDegAlpha R)) = 0 := by
          rw [hu1, hu0']; ring
        exact false_of_caseA_02 h (midTriple x) hαx hg0 hg2 hg_eq spec2c
          (det_2c_02 hg0 hg2 hu0' hu1' hu3 hu4 hu5 hu2) (Or.inl (Or.inl hu2))
    · push Not at h0
      obtain ⟨x, hαx, _, hPx, hg0, hg2, hsumg, hg_eq⟩ := pick_g02_point h hT
        (rename Fin.succ (w2MidPoly_02 R 2)) (hren_ne h2)
      have hmid : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid] at hPx
      obtain ⟨hu_eq, hu3, hu4, hu5, hu1⟩ := hu_rels (midTriple x) hαx
      dsimp only at hu_eq hu3 hu4 hu5 hu1
      have hu0' : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 0) R) / eval (midTriple x) (allDegAlpha R)) = 0 := by
        rw [hu_eq 0, h0, map_zero, neg_zero, zero_div]
      have hu2 : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 2) R) / eval (midTriple x) (allDegAlpha R)) ≠ 0 := by
        rw [hu_eq 2]; exact div_ne_zero (neg_ne_zero.mpr hPx) (pow_ne_zero 2 hαx)
      have hu1' : (-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 1) R) / eval (midTriple x) (allDegAlpha R)) =
          -(-eval (poleW0 R ![-eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R),
          midTriple x 0, midTriple x 1, midTriple x 2]) (pderiv (w2V 2) R) / eval (midTriple x) (allDegAlpha R)) := by
        rw [hu1, hu0', zero_add]
      exact false_of_caseA_02 h (midTriple x) hαx hg0 hg2 hg_eq spec2b
        (det_2b_02 hg0 hg2 hsumg hu0' hu1' hu3 hu4 hu5 hu2) (Or.inl (Or.inl hu2))
  · push Not at h2
    by_cases h0 : w2MidPoly_02 R 0 ≠ 0
    · exfalso
      obtain ⟨x, hαx, _, hPx, hg0, hg2, hsumg, hg_eq⟩ := pick_g02_point h hT
        (rename Fin.succ (w2MidPoly_02 R 0)) (hren_ne h0)
      have hmid : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid] at hPx
      obtain ⟨hu_eq, hu3, hu4, hu5, hu1⟩ := hu_rels (midTriple x) hαx
      dsimp only at hu_eq hu3 hu4 hu5 hu1
      set m := midTriple x
      set α := eval m (allDegAlpha R)
      set x_pole : Fin 4 → K := ![-eval m (allDegGamma R) / α, m 0, m 1, m 2]
      set u : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv (w2V r) R) / α
      set v : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (w2V r) R)) / α
      have hu2 : u 2 = 0 := by dsimp only [u]; rw [hu_eq 2, h2, map_zero, neg_zero, zero_div]
      have hu0 : u 0 ≠ 0 := by dsimp only [u]; rw [hu_eq 0]; exact div_ne_zero (neg_ne_zero.mpr hPx) (pow_ne_zero 2 hαx)
      have hu1' : u 1 = -u 0 := by change u 1 = -(u 0 + u 2) at hu1; rw [hu1, hu2, add_zero]
      by_cases hv245 : v 2 ≠ 0 ∨ v 4 ≠ 0 ∨ v 5 ≠ 0
      · exact false_of_caseA_02 h m hαx hg0 hg2 hg_eq spec2d
          (det_2d_02 hg0 hg2 hsumg hu1' hu2 hu3 hu4 hu5 hu0)
          (by rcases hv245 with h' | h' | h'
              · exact Or.inl (Or.inr h')
              · exact Or.inr (Or.inl (Or.inr h'))
              · exact Or.inr (Or.inr (Or.inr h')))
      · push Not at hv245
        by_cases hv3 : v 3 ≠ 0
        · exact false_of_caseB_s_02 h m hαx hg0 hg2 hsumg hg_eq
            (show u 1 ≠ 0 ∨ v 1 ≠ 0 from Or.inl (by rw [hu1']; exact neg_ne_zero.mpr hu0))
            (show u 3 ≠ 0 ∨ v 3 ≠ 0 from Or.inr hv3)
            ⟨hu2, hv245.1, hu4, hv245.2.1, hu5, hv245.2.2⟩
        · push Not at hv3
          exact false_of_caseC_s_02 h m hαx hg0 hg2 hg_eq
            ⟨hu0, hu1', hu2, hv245.1, hu3, hv3, hu4, hv245.2.1, hu5, hv245.2.2⟩
    · push Not at h0
      refine two_le_globalMinOrderBT_of_w2MidPoly_zero_02 h fun r ↦ ?_
      fin_cases r
      · exact h0
      · refine hvan_open _ fun m hαm ↦ ?_
        obtain ⟨hu_eq, _, _, _, hu1⟩ := hu_rels m hαm
        have h10 := hu_eq 1
        rw [hu1, hu_eq 0, hu_eq 2, h0, h2, map_zero, neg_zero, zero_div, add_zero, neg_zero] at h10
        have := (div_eq_zero_iff.mp h10.symm).resolve_right (pow_ne_zero 2 hαm)
        exact neg_eq_zero.mp this
      · exact h2
      · exact hw2_3
      · exact hw2_4
      · exact hw2_5

/-- **Main Theorem (`Tg = {0, 2}` `r = 1` closure):**
inside `DoublePoleVanishData Q` with `W3SuppEq Q {0, 2}`, `2 ≤ globalMinOrderBT hCR` holds
unconditionally! -/
theorem two_le_globalMinOrderBT_of_g02_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q ({0, 2} : Finset (Fin 4))) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 := by
  set R := complementPoly Q
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_02 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_02 h.hΔ
  have hcrossR : ∀ i j : Fin 5, crossPoly4 (polyFn R) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent i j
  have hW0RR : wronskian0 (complementPoly R) = 0 := by rw [complementPoly_involutive]; exact h.hW0
  have hcg2 : clearedGradX R (lagW3 2) ≠ 0 := (hT 2).mpr (by decide)
  have hslot2 := topSlotPropAt_two_all_or_weight2_support hCR.multiAffine hcrossR hΔR hW0RR
  have h2' := hslot2.resolve_left fun hall ↦
    hcg2 (clearedGradX_lagW3_eq_zero_of_topSlotPropAt_of_alpha hCR.multiAffine hαR hΔR 2 hall)
  rcases h2' with hZ2 | hZ0
  · exact two_le_globalMinOrderBT_of_g02_star2 h hT hZ2
  · exact two_le_globalMinOrderBT_of_g02_star0 h hT hZ0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
