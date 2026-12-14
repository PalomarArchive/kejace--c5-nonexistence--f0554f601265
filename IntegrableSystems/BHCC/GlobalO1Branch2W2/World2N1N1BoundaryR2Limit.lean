module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Path
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR1

/-!
# World II, stratum `(1,1)`: second-order limit values (lane N11H, step 2)

§15.2 of `docs/conjectures/o1-branch2-world2.md`, case `r = 2`, in Lean. At a layered zero
`W = (x₀, x₁, x₂, x₃)` of the top pair at which `G = layeredGradG P` vanishes at every vertex
(`layeredGradG_eq_zero_of_degHyp`), take the path of initial data `a₀ + ε σ + ε² τ`.

* `secondOrder_pair_cross` (kernel-checked): the cross identity of any two upper faces holds at
  the limit values
  `z j = φ` if the first-order slope `DA · σ⁽ʲ⁾` of lower face `j` is nonzero, and
  `z j = φ − D₂(σ⁽ʲ⁾) / (α κ j)` if it vanishes, where `φ = −DB bot / DA bot`, `α = DA bot`,
  `D₂ = homogPartBT 2 (shiftPolyBT (midProf (x₁, x₂, x₃)) (botTopDisc P))` and
  `κ j = [ε²] (∂_top P)(W + ε σ⁽ʲ⁾ + ε² τ⁽ʲ⁾) ≠ 0` (hypothesis for the faces that blow up).
  With `homogPart_two_eq_sq` (`D₂ = c (X v₁ − X v₂)²`) this is the formula
  `z j = φ − c N_j² / (α κ j)` of §15.2.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Limit

variable {K : Type*} [Field K]

private theorem wt_ins_true_succ_l (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by
  revert k v; decide

private theorem wt_ins_true_four_iff_l (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = 4 ↔ Cube.weight v = 3 := by
  revert k v; decide

private theorem missCoord_ins_true_lagW3_l (k : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 m)) = k.succAbove m := by
  revert k m; decide

private theorem wt_ins_true_top4V_l (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by
  revert k; decide

private theorem limitUpper4_layered_l (x₀ x₁ x₂ x₃ : K) (z : Fin 5 → K) (k : Fin 5) (c : K) :
    limitUpper4 (w3PerturbInit x₀ x₁ x₂ x₃ (0 : Edge5 → K) 0) z k c =
      topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) c := by
  funext v
  unfold limitUpper4
  rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
  · have hv_w := wt_ins_true_succ_l k v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
    rcases hcases with h | h | h <;> simp [w3PerturbInit, topProfile, hv_w, h]
  · have hv3 : Cube.weight v = 3 := (wt_ins_true_four_iff_l k v).mp hw4
    have hmiss : missCoord (Fin.insertNth k true v) = k.succAbove (lagW3Idx v) := by
      conv_lhs => rw [(lagW3_lagW3Idx hv3).symm]
      exact missCoord_ins_true_lagW3_l k (lagW3Idx v)
    simp [hw4, hmiss, topProfile, hv3]
  · have hvT : v = top4V := ((insertNth_eq_top5_iff k true v).mp hw5).2
    subst hvT
    simp [wt_ins_true_top4V_l k, topProfile_top4V]

/-- A polynomial with vanishing constant term is `X` times its quotient. -/
private theorem eval_eq_mul_divX_l (p : Polynomial K) (h0 : p.coeff 0 = 0) (ε : K) :
    p.eval ε = ε ^ 1 * (p.divX).eval ε := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add p]
  simp [h0]

private theorem eval_eq_mul_divX_divX_l (p : Polynomial K) (h0 : p.coeff 0 = 0)
    (h1 : p.coeff 1 = 0) (ε : K) :
    p.eval ε = ε ^ 2 * (p.divX.divX).eval ε := by
  rw [eval_eq_mul_divX_l p h0, eval_eq_mul_divX_l p.divX (by rw [Polynomial.coeff_divX]; exact h1)]
  ring

private theorem eval_zero_divX_l (p : Polynomial K) : p.divX.eval 0 = p.coeff 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]

private theorem eval_zero_divX_divX_l (p : Polynomial K) : p.divX.divX.eval 0 = p.coeff 2 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, Polynomial.coeff_divX]

private theorem lower4_top_l (σ : InitialData 4 K) (j : Fin 5) : lower4 σ j top4V = 0 := by
  have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide
  simp [lower4, ext0, hw4]

/-- The path at top value `φ` is the path at top value `0` plus `φ` times the path of the slope,
for directions without a top component. -/
private theorem path2R2_top_l [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (W s : Vertex 4 → K) (hWt : W top4V = 0) (hst : s top4V = 0) (φ : K) :
    path2R2 P (update W top4V φ) s 0 =
      path2R2 P W s 0 + Polynomial.C φ * path2R2 (pderiv top4V P) W s 0 := by
  apply Polynomial.funext
  intro ε
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_path2R2,
    Pi.zero_apply, mul_zero, add_zero]
  have hpt : (fun v ↦ update W top4V φ v + ε * s v) =
      update (fun v ↦ W v + ε * s v) top4V φ := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [hst]
    · simp [update_of_ne hv]
  have h0 : update (fun v ↦ W v + ε * s v) top4V 0 = fun v ↦ W v + ε * s v := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [hst, hWt]
    · simp [update_of_ne hv]
  rw [hpt, eval_update_of_degreeOf_le_one (hMA top4V), h0]
  ring

open Classical in
/-- **Second-order blow-up at a layered zero (§15.2, `r = 2`).** At a layered zero of the top pair
with `G = layeredGradG P` zero at every vertex and `α = DA bot ≠ 0`, take the path
`a₀ + ε σ + ε² τ` of initial data. Faces with nonzero first-order slope have limit value `φ`; a face
whose first-order slope vanishes blows up at order two (`κ j ≠ 0`) and has limit value
`φ − D₂(σ⁽ʲ⁾) / (α κ j)`. These limit values satisfy the cross identity of the upper faces `i`,
`i₀`. -/
theorem secondOrder_pair_cross [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hG : ∀ v, layeredGradG P x₀ x₁ x₂ x₃ v = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (i i₀ : Fin 5) (hcross : crossPoly4 (polyFn P) i i₀ = 0) (σ τ : InitialData 4 K)
    (hκ : ∀ j : Fin 5, layeredSlopeForm P x₀ x₁ x₂ x₃ σ j = 0 →
      (path2R2 (pderiv top4V P) (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (lower4 σ j)
        (lower4 τ j)).coeff 2 ≠ 0) :
    let φ : K := -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V
    let z : Fin 5 → K := fun j ↦
      if layeredSlopeForm P x₀ x₁ x₂ x₃ σ j = 0 then
        φ - eval (lower4 σ j)
            (homogPartBT 2 (shiftPolyBT (midProf ![x₁, x₂, x₃]) (botTopDisc P))) /
          (layeredGradA P x₀ x₁ x₂ x₃ bot4V *
            (path2R2 (pderiv top4V P) (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (lower4 σ j)
              (lower4 τ j)).coeff 2)
      else φ
    eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i₀.succAbove m)) (topA P x₁ x₂ x₃) =
    eval (fun m ↦ z (i₀.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
  classical
  intro φ z
  set W : Vertex 4 → K := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 with hW
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  set a₀ : InitialData 4 K := w3PerturbInit x₀ x₁ x₂ x₃ (0 : Edge5 → K) 0 with ha₀
  have hQ : MultiAffine4 (polyFn P) := multiAffine4_polyFn hMA
  have hWt : W top4V = 0 := by rw [hW, topProfile_top4V]
  have hprof (j : Fin 5) (v : Vertex 4) : lower4 a₀ j v = W v := by
    by_cases hv : v = top4V
    · subst hv; rw [lower4_top_l, hWt]
    · rw [ha₀, lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ x₃ 0 0 j hv, hW]
      simp
  let aP : InitialVertex 4 → Polynomial K := fun w ↦
    Polynomial.C (a₀ w) + Polynomial.C (σ w) * Polynomial.X + Polynomial.C (τ w) * Polynomial.X ^ 2
  have hlow (j : Fin 5) (ε : K) : lower4 (fun w ↦ (aP w).eval ε) j =
      fun v ↦ W v + ε * lower4 σ j v + ε ^ 2 * lower4 τ j v := by
    funext v
    rw [← hprof j v]
    simp only [lower4, ext0, aP]
    split_ifs
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      ring
    · ring
  have hslope (x : Vertex 4 → K) : slope4 (polyFn P) x = eval x (pderiv top4V P) := by
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) x 1
    unfold slope4 polyFn
    linear_combination h1
  -- the path polynomials of the five lower faces
  let pA : Fin 5 → Polynomial K := fun j ↦ path2R2 (pderiv top4V P) W (lower4 σ j) (lower4 τ j)
  let pB : Fin 5 → Polynomial K := fun j ↦ path2R2 P W (lower4 σ j) (lower4 τ j)
  have hpA0 (j : Fin 5) : (pA j).coeff 0 = 0 := by
    rw [(coeff_zero_one_path2R2 _ _ _ _).1]; exact hA0
  have hpB0 (j : Fin 5) : (pB j).coeff 0 = 0 := by
    rw [(coeff_zero_one_path2R2 _ _ _ _).1]; exact hB0
  have hpA1 (j : Fin 5) : (pA j).coeff 1 = layeredSlopeForm P x₀ x₁ x₂ x₃ σ j := by
    rw [(coeff_zero_one_path2R2 _ _ _ _).2]; rfl
  have hpB1 (j : Fin 5) : (pB j).coeff 1 = layeredConstForm P x₀ x₁ x₂ x₃ σ j := by
    rw [(coeff_zero_one_path2R2 _ _ _ _).2]; rfl
  -- `G = 0`: the constant form is `−φ` times the slope form
  have hDB (v : Vertex 4) : layeredGradB P x₀ x₁ x₂ x₃ v = -φ * layeredGradA P x₀ x₁ x₂ x₃ v := by
    have hGv := hG v
    unfold layeredGradG at hGv
    show _ = -(-layeredGradB P x₀ x₁ x₂ x₃ bot4V / α) * _
    field_simp
    linear_combination hGv
  have hconst (j : Fin 5) : layeredConstForm P x₀ x₁ x₂ x₃ σ j =
      -φ * layeredSlopeForm P x₀ x₁ x₂ x₃ σ j := by
    unfold layeredConstForm layeredSlopeForm
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hDB]; ring
  let r : Fin 5 → ℕ := fun j ↦ if layeredSlopeForm P x₀ x₁ x₂ x₃ σ j = 0 then 2 else 1
  let qA : Fin 5 → Polynomial K := fun j ↦
    if layeredSlopeForm P x₀ x₁ x₂ x₃ σ j = 0 then (pA j).divX.divX else (pA j).divX
  let qB : Fin 5 → Polynomial K := fun j ↦
    if layeredSlopeForm P x₀ x₁ x₂ x₃ σ j = 0 then (pB j).divX.divX else (pB j).divX
  have hA_ev (j : Fin 5) (ε : K) :
      eval (fun w ↦ (aP w).eval ε) (lowerA4 (polyFn P) j) = ε ^ r j * (qA j).eval ε := by
    rw [eval_lowerA4 hQ, hslope, hlow]
    change eval _ (pderiv top4V P) = _
    have he : eval (fun v ↦ W v + ε * lower4 σ j v + ε ^ 2 * lower4 τ j v) (pderiv top4V P) =
        (pA j).eval ε := (eval_path2R2 _ _ _ _ ε).symm
    rw [he]
    simp only [r, qA]
    split_ifs with hs
    · exact eval_eq_mul_divX_divX_l _ (hpA0 j) (by rw [hpA1, hs]) ε
    · exact eval_eq_mul_divX_l _ (hpA0 j) ε
  have hB_ev (j : Fin 5) (ε : K) :
      eval (fun w ↦ (aP w).eval ε) (lowerB4 (polyFn P) j) = ε ^ r j * (qB j).eval ε := by
    rw [eval_lowerB4 hQ, hlow]
    change eval (fun v ↦ W v + ε * lower4 σ j v + ε ^ 2 * lower4 τ j v) P = _
    rw [← eval_path2R2]
    simp only [r, qB]
    split_ifs with hs
    · exact eval_eq_mul_divX_divX_l _ (hpB0 j) (by rw [hpB1, hconst, hs, mul_zero]) ε
    · exact eval_eq_mul_divX_l _ (hpB0 j) ε
  have hqA0 (j : Fin 5) : (qA j).eval 0 ≠ 0 := by
    simp only [qA]
    split_ifs with hs
    · rw [eval_zero_divX_divX_l]; exact hκ j hs
    · rw [eval_zero_divX_l, hpA1]; exact hs
  have hlim := crossPoly4_path_limit_pair hQ i i₀ hcross aP r qA qB hA_ev hB_ev hqA0
  have ha₀' : (fun w ↦ (aP w).eval 0) = a₀ := by
    funext w; simp [aP]
  -- the limit values
  have hz' : (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) = z := by
    funext j
    simp only [qA, qB, z]
    split_ifs with hs
    · rw [eval_zero_divX_divX_l, eval_zero_divX_divX_l]
      have hκj := hκ j hs
      -- `[ε²] P(W_φ + ε σ⁽ʲ⁾) = [ε²] B + φ [ε²] A` and the Hessian identity
      have hσt : lower4 σ j top4V = 0 := lower4_top_l σ j
      have hpt := congrArg (fun p ↦ p.coeff 2) (path2R2_top_l hMA W (lower4 σ j) hWt hσt φ)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul] at hpt
      have hhess := layered_hessian_identity hMA x₀ x₁ x₂ x₃ hA0 hB0 hG hα (lower4 σ j)
        hσt hs
      have h2B := coeff_two_path2R2 P W (lower4 σ j) (lower4 τ j)
      have h2A := coeff_two_path2R2 (pderiv top4V P) W (lower4 σ j) (lower4 τ j)
      have hτ : ∑ v, lower4 τ j v * eval W (pderiv v P) =
          -φ * ∑ v, lower4 τ j v * eval W (pderiv v (pderiv top4V P)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by
          have := hDB v; unfold layeredGradB layeredGradA at this; rw [this]; ring
      change -(pB j).coeff 2 / (pA j).coeff 2 = _
      change (pA j).coeff 2 ≠ 0 at hκj
      have hB2 : (pB j).coeff 2 = -φ * (pA j).coeff 2 +
          (path2R2 P (update W top4V φ) (lower4 σ j) 0).coeff 2 := by
        simp only [pA, pB]
        rw [h2B, h2A, hpt, hτ]
        ring
      have hα' : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0 := hα
      have hH : (path2R2 P (update W top4V φ) (lower4 σ j) 0).coeff 2 =
          eval (lower4 σ j)
            (homogPartBT 2 (shiftPolyBT (midProf ![x₁, x₂, x₃]) (botTopDisc P))) /
            layeredGradA P x₀ x₁ x₂ x₃ bot4V := by
        rw [eq_div_iff hα', mul_comm]; exact hhess
      have hκ' : (path2R2 (pderiv top4V P) (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (lower4 σ j)
          (lower4 τ j)).coeff 2 ≠ 0 := hκ j hs
      rw [hB2, hH]
      change _ = φ - _ / (_ * (pA j).coeff 2)
      field_simp
      ring
    · rw [eval_zero_divX_l, eval_zero_divX_l, hpA1, hpB1, hconst]
      field_simp
  rw [ha₀', hz'] at hlim
  simp only [ha₀, limitUpper4_layered_l] at hlim
  have hev (k : Fin 5) (c : K) :
      polyFn P (topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) c) =
        c * eval (fun m ↦ z (k.succAbove m)) (topA P x₁ x₂ x₃) +
          eval (fun m ↦ z (k.succAbove m)) (topB P x₁ x₂ x₃) :=
    eval_topProfile_eq hMA x₁ x₂ x₃ _ c
  rw [hev, hev, hev, hev] at hlim
  linear_combination hlim

end R2Limit

end IntegrableSystems.BHCC.GlobalO1Branch2W2
