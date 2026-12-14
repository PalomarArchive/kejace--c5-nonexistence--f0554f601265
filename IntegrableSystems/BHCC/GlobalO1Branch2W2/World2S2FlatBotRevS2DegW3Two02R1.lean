module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoDualDr
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3Zero
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1R1N0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSameLift

/-!
# World II, Subcase S2, `DoublePoleVanish`: Unconditional `r ≥ 2` on `Tg = {0, 2}` (`World2S2FlatBotRevS2DegW3Two02R1`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`) closure of the `r = 1`
(`layeredGradG[W₂] ≠ 0`) stratum on the `Tg = {0, 2}` orbit (`W3SuppEq Q {0, 2}`) inside
`HypWorldIIS2DoublePoleVanish K`:

1. **Universal `xShift0` `tauUp` Decomposition & `Fin 8` `s`-Domination (`Section 1`):**
   - `tauUp_layB_xShift0_w23_02`: `a(s) = s⁻¹ • u + v` and `s`-independent `g` along `x₀_star + s`.
   - `det_ne_zero_of_col_span_02` & `exists_ne_zero_det_smul_add_fin`: general `Fin n` column-span
     determinant criterion and `s`-domination without expanding `n!`.
2. **Universal Singleton-`U_same` Coupled-Closure Kill (`Section 2`):**
   - `InvSub H L` + `mem_invSub_of_tau_mem`: exact shift-invariance transfer from any face `j`
     with `L ∘ τ_j ≠ 0` into a surjective face `i₀`.
   - `false_of_singleton_sameLift_invSub`: elementary 3-term multiaffine relation
     `(c₁ - c₂ X) * Rs = (c₀ c₁ + (c₁² - c₀ c₂) X) * Ps` forcing `botTopDisc R = 0` whenever
     `InvSub H L` contains `{w | w top4V = 0 ∧ w u₀ = 0}` on a same-lift subset `S` for `u₀ ≠ top4V, bot4V`.
3. **Exact `Tg = {0, 2}` Surjectivity & Rank-14 Annihilator (`Section 3`):**
   - `surj_tau0_g02` (all `a`), `surj_tau1_g02` (`a 0 ≠ 0`), `surj_tau2_g02` (`a 2 = a 4 = a 5 = 0, a 3 ≠ 0`),
     `surj_tau3_g02` (`a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0`), and exact `ann_tau3_g02` (`a 2 = a 4 = a 5 = 0`).
4. **Cases A (`S = {0, 3}`), B (`S = {0, 2}`), and C (`{0, 1, 3}`) (`Sections 4–5`):**
   - Uses `g 0 + g 2 ≠ 0` from `World2S2FlatBotRevS2DegW3Zero` to eliminate ALL `g 0 = g 2` special cases!
5. **Main Theorem (`Section 6`):**
   - `two_le_globalMinOrderBT_of_g02_ne_zero`: unconditional `2 ≤ globalMinOrderBT hCR` on `Tg = {0, 2}`.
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
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Universal `xShift0` Decomposition & General `Fin n` `s`-Domination -/

private theorem eval_allDegA_02 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA Q) =
      eval ![x₁, x₂, t] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, t] (allDegGamma Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_allDegB_02 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB Q) =
      eval ![x₁, x₂, t] (allDegBeta Q) * x₀ + eval ![x₁, x₂, t] (allDegDelta Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl

theorem pderiv_top4V_ne_zero_02 {P : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate P) :
    pderiv top4V P ≠ 0 := by
  intro h0
  have h1 : botTopC11 P = 0 := by unfold botTopC11; rw [h0, map_zero]
  have h2 : botTopC01 P = 0 := by
    unfold botTopC01; rw [h0]; ext μ; simp [coeff_killVarBT]
  exact botTopDisc_ne_zero hC (by unfold botTopDisc; rw [h1, h2]; ring)

private theorem weight_insertNth_true_02 (i : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by
  revert i v; decide

private theorem genericPoleTriple_of_alpha_ne_02 (R : MvPolynomial (Vertex 4) K)
    (m : Fin 3 → K) (hα : eval m (allDegAlpha R) ≠ 0) :
    GenericPoleTriple R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) := by
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  refine ⟨m 2, by rw [hm']; exact hα, ?_⟩
  rw [hm', div_mul_cancel₀ _ hα]; ring

private theorem eval₂_PS_shiftPolyBT_sub_02 (U : Vertex 4 → K)
    (f : Vertex 4 → PowerSeries K) (F : MvPolynomial (Vertex 4) K) :
    eval₂ PowerSeries.C (fun v ↦ f v - PowerSeries.C (U v)) (shiftPolyBT U F) =
      eval₂ PowerSeries.C f F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [shiftPolyBT]
  | add p q hp hq =>
    simp only [shiftPolyBT, map_add, eval₂_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p v ih =>
    simp only [shiftPolyBT, map_mul, aeval_X, eval₂_mul, eval₂_add, eval₂_X, eval₂_C] at ih ⊢
    rw [ih]; ring

private theorem pderiv_degreeOf_self_le_02 {σ : Type*} [DecidableEq σ]
    (v : σ) (P : MvPolynomial σ K) :
    (pderiv v P).degreeOf v ≤ P.degreeOf v - 1 := by
  rw [degreeOf_eq_sup, Finset.sup_le_iff]
  intro μ hμ
  rw [mem_support_iff, coeff_pderiv] at hμ
  have hnz : P.coeff (μ + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hμ (by rw [h0, zero_mul])
  have hle := MvPolynomial.le_degreeOf_of_mem_support v (mem_support_iff.mpr hnz)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega

private theorem degreeOf_shiftPolyBT_le_02 {σ : Type*} [DecidableEq σ]
    (U : σ → K) {F : MvPolynomial σ K} {v : σ} {d : ℕ} (hF : F.degreeOf v ≤ d) :
    (shiftPolyBT U F).degreeOf v ≤ d :=
  (degreeOf_shiftPolyBT_le U F v).trans hF

private theorem tauUp_add_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η₁ η₂ : Vertex 5 → K) (i : Fin 5) :
    tauUp R b (η₁ + η₂) i = tauUp R b η₁ i + tauUp R b η₂ i := by
  funext v
  have h := tauUp_lin R b η₁ η₂ 1 i v
  have heq : (fun S ↦ η₁ S + 1 * η₂ S) = η₁ + η₂ := by funext S; simp
  rw [heq, one_mul] at h; exact h

private theorem tauUp_sub_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η₁ η₂ : Vertex 5 → K) (i : Fin 5) :
    tauUp R b (η₁ - η₂) i = tauUp R b η₁ i - tauUp R b η₂ i := by
  funext v
  have h := tauUp_lin R b η₁ η₂ (-1) i v
  have heq : (fun S ↦ η₁ S + (-1) * η₂ S) = η₁ - η₂ := by funext S; simp [sub_eq_add_neg]
  rw [heq] at h; simp only [Pi.sub_apply]; linear_combination h

private theorem tauUp_smul_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : K) (η₁ : Vertex 5 → K) (i : Fin 5) :
    tauUp R b (c • η₁) i = c • tauUp R b η₁ i := by
  funext v
  have h := tauUp_lin R b (fun _ ↦ 0) η₁ c i v
  have heq : (fun S ↦ (0 : K) + c * η₁ S) = c • η₁ := by funext S; simp
  rw [heq, tauUp_zero, zero_add] at h; exact h

private theorem tauUp_sum_single_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) :
    tauUp R b η i = ∑ u : Vertex 5, η u • tauUp R b (Pi.single u 1) i := by
  have hη : η = ∑ u : Vertex 5, η u • (Pi.single u (1 : K) : Vertex 5 → K) := by
    funext w; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hne; rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ w) hnot
  have hlin : ∀ (s : Finset (Vertex 5)) (f : Vertex 5 → Vertex 5 → K),
      tauUp R b (∑ u ∈ s, f u) i = ∑ u ∈ s, tauUp R b (f u) i := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      funext v; exact tauUp_zero R b i v
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, tauUp_add_02, ih]
  conv_lhs => rw [hη]
  rw [hlin]
  refine Finset.sum_congr rfl fun u _ ↦ tauUp_smul_02 R b (η u) (Pi.single u 1) i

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

private theorem eval_splitProfX_pderiv_bot4V_eq_zero_02
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0) :
    eval (splitProfX (complementPoly Q) x) (pderiv bot4V (complementPoly Q)) = 0 := by
  have heq : splitProfX (complementPoly Q) x =
      revPoleProf (x 0) (fun _ ↦ x 1) (x 2) (x 3) (x4Val (complementPoly Q) x) := by
    rw [splitProfX_eq_weightFin5]
    funext v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext h; simp [revPoleProf, hw, h]
  rw [heq]
  exact eval_revPoleProf_pderiv_bot4V_eq_zero hMA hvanQ hαR (x 0) (fun _ ↦ x 1)

private theorem eval_allDegA_xShift0_02 (R : MvPolynomial (Vertex 4) K) (m : Fin 3 → K)
    (hα : eval m (allDegAlpha R) ≠ 0) (s : K) :
    let x₀_star : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
    eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) = eval m (allDegAlpha R) * s := by
  intro x₀_star
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  rw [eval_allDegA_02, hm']
  dsimp only [x₀_star]; field_simp [hα]; ring

private theorem xShift0_eq_vec_02 (R : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) (s : K) :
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

private theorem eval_splitProfX_pderiv_affine_s_02 {R : MvPolynomial (Vertex 4) K}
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

private theorem v4_cases_02 :
    ∀ v : Vertex 4, v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ r : Fin 6, v = w2V r) ∨
      (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
  decide

/-- Universal `xShift0` `tauUp` decomposition: along `x₀ = x₀_star + s`, `tauUp` has exact `hW23`
form with `a(s) = s⁻¹ • u + v` and `s`-independent `g`. -/
theorem tauUp_layB_xShift0_w23_02 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (hαm : eval m (allDegAlpha (complementPoly Q)) ≠ 0) :
    let R := complementPoly Q
    let α := eval m (allDegAlpha R)
    let x₀_star := -eval m (allDegGamma R) / α
    let x_pole : Fin 4 → K := ![x₀_star, m 0, m 1, m 2]
    let u : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv (w2V r) R) / α
    let v : Fin 6 → K := fun r ↦ -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (w2V r) R)) / α
    let g : Fin 4 → K := fun p ↦ -eval (poleW0 R x_pole) (pderiv bot4V (pderiv (lagW3 p) R)) / α
    (∀ r : Fin 6, eval (poleW0 R x_pole) (pderiv (w2V r) R) =
      layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) / α) ∧
    (∀ p : Fin 4, eval ![x₀_star + 1, m 0, m 1, m 2] (clearedGradX R (lagW3 p)) =
      -(α ^ ((allDegLayerGrad R (lagW3 p)).totalDegree + 1) * g p)) ∧
    (∀ s : K, s ≠ 0 →
      ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
        tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i (lagW3 q) =
          ∑ r : Fin 6, (s⁻¹ * u r + v r) * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
          ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) := by
  intro R α x₀_star x_pole u v g
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_02 h.hΔ
  have hmid_pole : midTriple x_pole = m := by funext i; fin_cases i <;> rfl
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hα_pole : eval (midTriple x_pole) (allDegAlpha R) ≠ 0 := by rwa [hmid_pole]
  have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
    genericPoleTriple_of_alpha_ne_02 R m hαm
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀_star (m 0) (m 1) hgen
  have hA0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V R) = 0 := by
    rw [← eval_topA, hA0_top, map_zero]
  have hB0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) R = 0 := by
    rw [← eval_topB, hB0_top, map_zero]
  have hsp0_eq (w : Vertex 4) :
      α * eval (poleW0 R x_pole) (pderiv w R) = layeredGradG R x₀_star (m 0) (m 1) (m 2) w := by
    have h1 := alpha_mul_pderiv_W0 hMAR hΔR hα_pole w
    have h2 := layeredGradG_eq_eval_pderiv_botTopDisc_midProf hMAR x₀_star (m 0) (m 1) (m 2) hA0 hB0 w
    rw [hmid_pole] at h1; rw [hm'] at h2
    exact h1.trans h2.symm
  have hsp0_w3 (p : Fin 4) : eval (poleW0 R x_pole) (pderiv (lagW3 p) R) = 0 := by
    have h1 := hsp0_eq (lagW3 p)
    have hG0 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (lagW3 p) = 0 := by
      unfold layeredGradG
      rw [layeredGradA_lagW3 hMAR, layeredGradB_lagW3 hMAR, hA0_top, hB0_top]
      simp [diagTaylor1Vec]
    rw [hG0] at h1
    exact (mul_eq_zero.mp h1).resolve_left hαm
  have hsp_w2 (s : K) (hs : s ≠ 0) (r : Fin 6) :
      -eval (splitProfX R ![x₀_star + s, m 0, m 1, m 2]) (pderiv (w2V r) R) / (α * s) =
        s⁻¹ * u r + v r := by
    rw [← xShift0_eq_vec_02 R m s, eval_splitProfX_pderiv_affine_s_02 hMAR x_pole s (w2V r)]
    dsimp only [u, v]
    field_simp [hαm, hs]; ring
  have hsp_w3 (s : K) (hs : s ≠ 0) (p : Fin 4) :
      -eval (splitProfX R ![x₀_star + s, m 0, m 1, m 2]) (pderiv (lagW3 p) R) / (α * s) = g p := by
    rw [← xShift0_eq_vec_02 R m s, eval_splitProfX_pderiv_affine_s_02 hMAR x_pole s (lagW3 p),
      hsp0_w3 p, zero_add]
    dsimp only [g]
    field_simp [hαm, hs]
  refine ⟨fun r ↦ ?_, fun p ↦ ?_, fun s hs η i q ↦ ?_⟩
  · rw [eq_div_iff hαm, mul_comm]; exact hsp0_eq (w2V r)
  · set x1 : Fin 4 → K := ![x₀_star + 1, m 0, m 1, m 2]
    have hmid1 : midTriple x1 = m := by funext k; fin_cases k <;> rfl
    have hα1 : eval (midTriple x1) (allDegAlpha R) ≠ 0 := by rw [hmid1]; exact hαm
    rw [eval_clearedGradX R (lagW3 p) x1 hα1, hmid1]
    have hsp1 := hsp_w3 1 one_ne_zero p
    rw [mul_one] at hsp1
    have hpd : eval (splitProfX R x1) (pderiv (lagW3 p) R) = -(α * g p) := by
      rw [div_eq_iff hαm] at hsp1
      linear_combination -hsp1
    rw [hpd, pow_succ]; ring
  · have hAs : eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) = α * s :=
      eval_allDegA_xShift0_02 R m hαm s
    set xs : Fin 4 → K := ![x₀_star + s, m 0, m 1, m 2]
    have hmid_xs : midTriple xs = m := by funext k; fin_cases k <;> rfl
    have hα_xs : eval (midTriple xs) (allDegAlpha R) ≠ 0 := by rw [hmid_xs]; exact hαm
    have hA_xs : eval xs (allDegA R) ≠ 0 := by rw [hAs]; exact mul_ne_zero hαm hs
    rw [show layB (x₀_star + s) (m 0) (m 1) (m 2) = layB (xs 0) (xs 1) (xs 2) (xs 3) from rfl]
    rw [tauUp_layB_lagW3_eq_sum_splitProfX hMAR hΔR hα_xs hA_xs η i q]
    have hbot0 : eval (splitProfX R xs) (pderiv bot4V R) = 0 :=
      eval_splitProfX_pderiv_bot4V_eq_zero_02 hCQ.multiAffine h.hvanQ hα_xs
    have hsing0 (p : Fin 4) : eval (splitProfX R xs) (pderiv (singV p) R) = 0 :=
      eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine h.hvanQ hα_xs p
    have hzero_other (w : Vertex 4) (h2 : ∀ r : Fin 6, w ≠ w2V r) (h3 : ∀ p : Fin 4, w ≠ lagW3 p) :
        (if w = top4V then (0 : K) else
          (-eval (splitProfX R xs) (pderiv w R) / eval xs (allDegA R)) *
            η (Fin.insertNth (i.succAbove q) false w)) = 0 := by
      rcases v4_cases_02 w with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩ | rfl
      · simp [hbot0]
      · simp [hsing0 p]
      · exact absurd rfl (h2 r)
      · exact absurd rfl (h3 p)
      · simp
    let S2 : Finset (Vertex 4) := Finset.univ.image w2V
    let S3 : Finset (Vertex 4) := Finset.univ.image lagW3
    have hdisj : Disjoint S2 S3 := by decide
    have hinj2 : Function.Injective w2V := by decide
    have hinj3 : Function.Injective lagW3 := by decide
    rw [← Finset.sum_subset (Finset.subset_univ (S2 ∪ S3))]
    · rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ heq ↦ hinj2 heq),
        Finset.sum_image (fun _ _ _ _ heq ↦ hinj3 heq)]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hnt : w2V r ≠ top4V := (show ∀ t : Fin 6, w2V t ≠ top4V from by decide) r
        rw [ite_eq_right hnt, hAs, hsp_w2 s hs r]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hnt : lagW3 p ≠ top4V := (show ∀ t : Fin 4, lagW3 t ≠ top4V from by decide) p
        rw [ite_eq_right hnt, hAs, hsp_w3 s hs p]
    · intro w _ hnot
      simp only [S2, S3, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists] at hnot
      exact hzero_other w (fun r hr ↦ hnot.1 r hr.symm) (fun p hp ↦ hnot.2 p hp.symm)

/-- **Column-span determinant criterion (zero `n!` expansion):** if every `f : Fin n → K` orthogonal
to every column `j ↦ M i j` is `0`, then `M.det ≠ 0`. -/
theorem det_ne_zero_of_col_span_02 {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hspan : ∀ f : Fin n → K, (∀ j : Fin n, ∑ i : Fin n, f i * M i j = 0) → ∀ i : Fin n, f i = 0) :
    M.det ≠ 0 := by
  intro hdet0
  have hdetT : M.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨f, hf_ne, hMf⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  apply hf_ne
  funext i
  refine hspan f (fun j ↦ ?_) i
  have hj := congrFun hMf j
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hj
  simpa only [Matrix.transpose_apply, mul_comm] using hj

/-- **General `Fin n` `s`-Domination Lemma:** if `M_u.det ≠ 0`, then over any infinite field `K`
there exists `s ≠ 0` such that `(s⁻¹ • M_u + M_v).det ≠ 0` (avoiding any finite bad set `B`). -/
theorem exists_ne_zero_det_smul_add_fin [Infinite K] {n : ℕ}
    (M_u M_v : Matrix (Fin n) (Fin n) K) (hdet : M_u.det ≠ 0) (B : Finset K) :
    ∃ s : K, s ≠ 0 ∧ s ∉ B ∧ (s⁻¹ • M_u + M_v).det ≠ 0 := by
  classical
  let P : Polynomial K :=
    (M_u.map (Polynomial.C : K →+* Polynomial K) +
      (Polynomial.X : Polynomial K) • M_v.map (Polynomial.C : K →+* Polynomial K)).det
  have hP_eval (s : K) : P.eval s = (M_u + s • M_v).det := by
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h0' := hP_eval 0
    rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at h0'
    exact hdet h0'.symm
  have hfin : ((B ∪ {0} ∪ P.roots.toFinset : Finset K) : Set K).Finite := Finset.finite_toSet _
  obtain ⟨s, hs⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
    Finset.mem_singleton, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
    Polynomial.IsRoot, not_or] at hs
  obtain ⟨⟨hsB, hs0⟩, hPs⟩ := hs
  refine ⟨s, hs0, hsB, ?_⟩
  have hsmul : s⁻¹ • M_u + M_v = s⁻¹ • (M_u + s • M_v) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hs0]
  rw [hsmul, Matrix.det_smul, Fintype.card_fin, ← hP_eval s]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs0)) hPs

/-! ### Section 2: Universal Singleton-`U_same` Coupled-Closure Kill -/

/-- The shift-invariance predicate for a polynomial pair `(H, L)` off `top4V`:
`u ∈ InvSub H L` iff `u top4V = 0` and `H(w + u) * L(w) = H(w) * L(w + u)` for all `w`. -/
def InvSub (H L : MvPolynomial (Vertex 4) K) (u : Vertex 4 → K) : Prop :=
  u top4V = 0 ∧ ∀ w : Vertex 4 → K, eval (w + u) H * eval w L = eval w H * eval (w + u) L

theorem invSub_zero (H L : MvPolynomial (Vertex 4) K) : InvSub H L 0 :=
  ⟨rfl, fun w ↦ by simp⟩

theorem invSub_add [Infinite K] {H L : MvPolynomial (Vertex 4) K} (hL : L ≠ 0)
    {u₁ u₂ : Vertex 4 → K} (h₁ : InvSub H L u₁) (h₂ : InvSub H L u₂) :
    InvSub H L (u₁ + u₂) := by
  refine ⟨by simp [h₁.1, h₂.1], ?_⟩
  set P : MvPolynomial (Vertex 4) K :=
    shiftPolyBT (u₁ + u₂) H * L - H * shiftPolyBT (u₁ + u₂) L
  have hP_eval (w : Vertex 4 → K) :
      eval w P = eval (w + (u₁ + u₂)) H * eval w L - eval w H * eval (w + (u₁ + u₂)) L := by
    simp only [P, map_sub, map_mul, eval_shiftPolyBT]
    have hwa : (fun v ↦ w v + (u₁ + u₂) v) = w + (u₁ + u₂) := rfl
    rw [hwa]
  have hP_mul : P * shiftPolyBT u₁ L = 0 := by
    refine MvPolynomial.funext fun w ↦ ?_
    rw [map_mul, map_zero, hP_eval, eval_shiftPolyBT]
    have h1 := h₁.2 w
    have h2 := h₂.2 (w + u₁)
    have hwa : (fun v ↦ w v + u₁ v) = w + u₁ := rfl
    rw [hwa]
    have hassoc : w + (u₁ + u₂) = (w + u₁) + u₂ := (add_assoc w u₁ u₂).symm
    rw [hassoc]
    linear_combination eval w L * h2 + eval ((w + u₁) + u₂) L * h1
  have hL1_ne : shiftPolyBT u₁ L ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL
    intro h0
    have hev := congrArg (MvPolynomial.eval (w₀ - u₁)) h0
    rw [map_zero, eval_shiftPolyBT] at hev
    have hfe : (fun v ↦ (w₀ - u₁) v + u₁ v) = w₀ := by funext v; simp
    rw [hfe] at hev; exact hw₀ hev
  have hP0 : P = 0 := (mul_eq_zero.mp hP_mul).resolve_right hL1_ne
  intro w
  have hev := congrArg (MvPolynomial.eval w) hP0
  rw [map_zero, hP_eval] at hev
  exact sub_eq_zero.mp hev

theorem invSub_neg {H L : MvPolynomial (Vertex 4) K}
    {u : Vertex 4 → K} (hu : InvSub H L u) : InvSub H L (-u) := by
  refine ⟨by simp [hu.1], fun w ↦ ?_⟩
  have h1 := hu.2 (w + -u)
  have heq : w + -u + u = w := by funext v; simp
  rw [heq] at h1
  exact h1.symm

theorem invSub_smul [Infinite K] {H L : MvPolynomial (Vertex 4) K}
    (hH_homog : ∀ μ ∈ H.support, μ.sum (fun _ e ↦ e) = k)
    (hL_homog : ∀ μ ∈ L.support, μ.sum (fun _ e ↦ e) = a)
    {u : Vertex 4 → K} (hu : InvSub H L u) (c : K) :
    InvSub H L (c • u) := by
  refine ⟨by simp [hu.1], fun w ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; simp
  · have hhom (F : MvPolynomial (Vertex 4) K) (d : ℕ)
        (hF : ∀ μ ∈ F.support, μ.sum (fun _ e ↦ e) = d) (t : K) (x : Vertex 4 → K) :
        eval (t • x) F = t ^ d * eval x F := by
      rw [F.as_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial, eval_monomial]
      have hprod : (μ.prod fun v e ↦ (t • x) v ^ e) = t ^ d * μ.prod fun v e ↦ x v ^ e := by
        rw [← hF μ hμ, Finsupp.prod, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        simp [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [hprod]; ring
    have h1 := hu.2 (c⁻¹ • w)
    have hsum : c • (c⁻¹ • w + u) = w + c • u := by
      funext v; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; field_simp [hc]
    have hcw : c • (c⁻¹ • w) = w := by
      funext v; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc]
    have hL1 := hhom L a hL_homog c (c⁻¹ • w)
    have hL2 := hhom L a hL_homog c (c⁻¹ • w + u)
    have hH1 := hhom H k hH_homog c (c⁻¹ • w)
    have hH2 := hhom H k hH_homog c (c⁻¹ • w + u)
    rw [hcw] at hL1 hH1; rw [hsum] at hL2 hH2
    rw [hH2, hL1, hH1, hL2]
    linear_combination c ^ k * c ^ a * h1

/-- **Coupled Face Transfer Lemma:** if `tauUp i₀` is surjective off `top4V`, `L ∘ tauUp j ≠ 0`,
and `(H, L)` satisfies the `(i₀, j)` cross identity, then for ANY `η₁ : Vertex 5 → K`:
if `update (tauUp j η₁) top4V 0 ∈ InvSub H L`, then `update (tauUp i₀ η₁) top4V 0 ∈ InvSub H L`! -/
theorem mem_invSub_of_tau_mem [Infinite K]
    (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {H L : MvPolynomial (Vertex 4) K}
    (hH_top : H.degreeOf top4V = 0) (hL_top : L.degreeOf top4V = 0)
    {i₀ j : Fin 5}
    (hsurj_i₀ : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp R b η i₀ v = w v)
    (hLj_ne : ∃ η₀ : Vertex 5 → K, eval (tauUp R b η₀ j) L ≠ 0)
    (hcross_ij : ∀ η : Vertex 5 → K,
      eval (tauUp R b η i₀) H * eval (tauUp R b η j) L =
        eval (tauUp R b η j) H * eval (tauUp R b η i₀) L)
    (η₁ : Vertex 5 → K)
    (hmem_j : InvSub H L (update (tauUp R b η₁ j) top4V 0)) :
    InvSub H L (update (tauUp R b η₁ i₀) top4V 0) := by
  have hev_upd (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) (w : Vertex 4 → K) :
      eval (update w top4V 0) F = eval w F := by
    rw [F.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    have hne : v ≠ top4V := by
      intro heq; subst v
      have hle := MvPolynomial.le_degreeOf_of_mem_support top4V hμ
      rw [hF] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
    rw [update_of_ne hne]
  have hev_add_upd (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0)
      (w u : Vertex 4 → K) :
      eval (w + update u top4V 0) F = eval (w + u) F := by
    rw [← hev_upd F hF (w + update u top4V 0), ← hev_upd F hF (w + u)]
    exact congrArg (fun g ↦ MvPolynomial.eval g F)
      (funext fun v ↦ by by_cases hv : v = top4V <;> simp [hv])
  set u₀ := update (tauUp R b η₁ i₀) top4V 0
  set uⱼ := update (tauUp R b η₁ j) top4V 0
  refine ⟨by simp [u₀], fun w ↦ ?_⟩
  let pull (m : Fin 5) (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 5) K :=
    aeval (fun v ↦ ∑ u : Vertex 5, C (tauUp R b (Pi.single u 1) m v) * X u) F
  have hpull_eval (m : Fin 5) (F : MvPolynomial (Vertex 4) K) (η : Vertex 5 → K) :
      eval η (pull m F) = eval (tauUp R b η m) F := by
    induction F using MvPolynomial.induction_on with
    | C c => simp [pull]
    | add p q hp hq => simp only [pull, map_add, hp, hq]
    | mul_X p v ih =>
      simp only [pull, map_mul, aeval_X, eval_X, ih, map_sum, eval_C]
      congr 1
      rw [tauUp_sum_single_02 R b η m, Finset.sum_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  set P₀ : MvPolynomial (Vertex 5) K :=
    pull i₀ (shiftPolyBT u₀ H * L - H * shiftPolyBT u₀ L)
  have hP₀_mul_exact : P₀ * pull j L * pull j (shiftPolyBT uⱼ L) = 0 := by
    refine MvPolynomial.funext fun η ↦ ?_
    simp only [P₀, map_mul, map_zero, map_sub, hpull_eval, eval_shiftPolyBT]
    have hwa₀ : (fun v ↦ tauUp R b η i₀ v + u₀ v) = tauUp R b η i₀ + u₀ := rfl
    have hwaⱼ : (fun v ↦ tauUp R b η j v + uⱼ v) = tauUp R b η j + uⱼ := rfl
    rw [hwa₀, hwaⱼ, hev_add_upd H hH_top, hev_add_upd L hL_top, hev_add_upd L hL_top]
    have hcr1 := hcross_ij η
    have hcr2 := hcross_ij (η + η₁)
    rw [tauUp_add_02, tauUp_add_02] at hcr2
    have hinv := hmem_j.2 (tauUp R b η j)
    rw [hev_add_upd H hH_top, hev_add_upd L hL_top] at hinv
    linear_combination
      eval (tauUp R b η i₀) L * eval (tauUp R b η j) L * hcr2 -
      eval (tauUp R b η i₀ + tauUp R b η₁ i₀) L * eval (tauUp R b η j + tauUp R b η₁ j) L * hcr1 +
      eval (tauUp R b η i₀) L * eval (tauUp R b η i₀ + tauUp R b η₁ i₀) L * hinv
  obtain ⟨η₀, hη₀⟩ := hLj_ne
  have hpj_ne : pull j L ≠ 0 := fun h0 ↦ hη₀ (by
    have := congrArg (MvPolynomial.eval η₀) h0; rwa [map_zero, hpull_eval] at this)
  have hpj_sh_ne : pull j (shiftPolyBT uⱼ L) ≠ 0 := fun h0 ↦ hη₀ (by
    have := congrArg (MvPolynomial.eval (η₀ - η₁)) h0
    rw [map_zero, hpull_eval, eval_shiftPolyBT] at this
    have hwa : (fun v ↦ tauUp R b (η₀ - η₁) j v + uⱼ v) = tauUp R b (η₀ - η₁) j + uⱼ := rfl
    rw [hwa, hev_add_upd L hL_top, ← tauUp_add_02, sub_add_cancel] at this
    exact this)
  have hP₀_zero : P₀ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hP₀_mul_exact).resolve_right hpj_sh_ne)).resolve_right hpj_ne
  obtain ⟨ηw, hηw⟩ := hsurj_i₀ w
  have hw_eq : update (tauUp R b ηw i₀) top4V 0 = update w top4V 0 := by
    funext v; by_cases hv : v = top4V <;> simp [hv, hηw]
  have hev := congrArg (MvPolynomial.eval ηw) hP₀_zero
  simp only [P₀, map_zero, map_sub, map_mul, hpull_eval, eval_shiftPolyBT] at hev
  have hwa : (fun v ↦ tauUp R b ηw i₀ v + u₀ v) = tauUp R b ηw i₀ + u₀ := rfl
  rw [hwa] at hev
  have h1 : eval (tauUp R b ηw i₀ + u₀) H = eval (w + u₀) H := by
    rw [← hev_upd H hH_top (tauUp R b ηw i₀ + u₀), ← hev_upd H hH_top (w + u₀)]
    exact congrArg (fun g ↦ MvPolynomial.eval g H)
      (funext fun v ↦ by by_cases hv : v = top4V <;> simp [hv, hηw])
  have h2 : eval (tauUp R b ηw i₀) L = eval w L := by
    rw [← hev_upd L hL_top (tauUp R b ηw i₀), ← hev_upd L hL_top w, hw_eq]
  have h3 : eval (tauUp R b ηw i₀) H = eval w H := by
    rw [← hev_upd H hH_top (tauUp R b ηw i₀), ← hev_upd H hH_top w, hw_eq]
  have h4 : eval (tauUp R b ηw i₀ + u₀) L = eval (w + u₀) L := by
    rw [← hev_upd L hL_top (tauUp R b ηw i₀ + u₀), ← hev_upd L hL_top (w + u₀)]
    exact congrArg (fun g ↦ MvPolynomial.eval g L)
      (funext fun v ↦ by by_cases hv : v = top4V <;> simp [hv, hηw])
  rw [h1, h2, h3, h4] at hev
  exact sub_eq_zero.mp hev

/-- Helper: every homogeneous polynomial `H` of degree `k ≥ a` such that `InvSub H L` contains all
vectors off `{top4V, u₀}` is of the form `C λ * (X u₀) ^ (k - a) * L`! -/
private theorem eq_C_mul_X_pow_mul_of_singleton_invSub [Infinite K]
    {u₀ : Vertex 4} (hu₀_top : u₀ ≠ top4V)
    {H L : MvPolynomial (Vertex 4) K} {k a : ℕ} (hak : a ≤ k)
    (hL_ne : L ≠ 0) (hL_top : L.degreeOf top4V = 0) (hH_top : H.degreeOf top4V = 0)
    (hL_ma : L.degreeOf u₀ ≤ 1)
    (hH_homog : ∀ μ ∈ H.support, μ.sum (fun _ e ↦ e) = k)
    (hL_homog : ∀ μ ∈ L.support, μ.sum (fun _ e ↦ e) = a)
    (hinv : ∀ e : Vertex 4 → K, e top4V = 0 → e u₀ = 0 → InvSub H L e) :
    ∃ c : K, H = C c * (X u₀) ^ (k - a) * L := by
  -- Write `L = L₁ * X u₀ + L₀` where `L₀ = killVarBT u₀ L`, `L₁ = pderiv u₀ L`
  set L₀ := killVarBT u₀ L
  set L₁ := pderiv u₀ L
  have hL_split : L = L₁ * X u₀ + L₀ := by
    have := eq_killVarBT_add_X_mul_pderiv hL_ma
    linear_combination this
  have hL₀_deg : L₀.degreeOf u₀ = 0 := degreeOf_killVarBT_self u₀ L
  have hL₁_deg : L₁.degreeOf u₀ = 0 := by
    have h1 := pderiv_degreeOf_self_le_02 u₀ L
    dsimp only [L₁]; omega
  -- Helper: evaluate a homogeneous polynomial on `t • Y + x u₀ • e_{u₀}` as a univariate poly in `t`
  let mix (Y : Vertex 4 → K) (x : Vertex 4 → K) (t : K) : Vertex 4 → K :=
    fun v ↦ if v = u₀ then x u₀ else t * Y v
  have hinv_mix (Y : Vertex 4 → K) (hY_top : Y top4V = 0) (x : Vertex 4 → K) (t : K) :
      eval x H * eval (mix Y x t) L = eval (mix Y x t) H * eval x L := by
    let e : Vertex 4 → K := fun v ↦ if v = u₀ ∨ v = top4V then 0 else x v - t * Y v
    have he_top : e top4V = 0 := by simp [e]
    have he_u₀ : e u₀ = 0 := by simp [e]
    have h1 := (hinv e he_top he_u₀).2 (mix Y x t)
    have hsum : mix Y x t + e = update x top4V 0 := by
      funext v
      by_cases hvt : v = top4V
      · subst hvt; simp [mix, e, hu₀_top.symm, hY_top]
      · by_cases hvu : v = u₀
        · subst hvu; simp [mix, e, hvt]
        · simp [mix, e, hvt, hvu]
    have hev_upd (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
        eval (update x top4V 0) F = eval x F := by
      rw [F.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hne : v ≠ top4V := by
        intro heq; subst heq
        have hle := MvPolynomial.le_degreeOf_of_mem_support top4V hμ
        rw [hF] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      rw [update_of_ne hne]
    rw [hsum, hev_upd H hH_top, hev_upd L hL_top] at h1
    exact h1
  -- Evaluate homogeneous `F` (deg `d`) at `mix Y x t` as `∑ j ≤ d, coeff_j(F, Y) * (x u₀)^j * t^(d-j)`
  have heval_mix (F : MvPolynomial (Vertex 4) K) (d : ℕ)
      (hF : ∀ μ ∈ F.support, μ.sum (fun _ e ↦ e) = d)
      (Y : Vertex 4 → K) (x : Vertex 4 → K) (t : K) :
      eval (mix Y x t) F =
        ∑ j ∈ Finset.range (d + 1),
          (∑ μ ∈ F.support.filter (fun μ ↦ μ u₀ = j),
            F.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)) *
          (x u₀) ^ j * t ^ (d - j) := by
    nth_rw 1 [F.as_sum]
    rw [map_sum]
    have hpart : F.support =
        (Finset.range (d + 1)).biUnion (fun j ↦ F.support.filter (fun μ ↦ μ u₀ = j)) := by
      ext μ; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hμ
        refine ⟨μ u₀, ?_, hμ, rfl⟩
        by_cases h0 : μ u₀ = 0
        · omega
        · have hle : μ u₀ ≤ μ.sum (fun _ e ↦ e) :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
          rw [hF μ hμ] at hle; omega
      · rintro ⟨_, _, hμ, _⟩; exact hμ
    nth_rw 1 [hpart]
    rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦
      Finset.disjoint_filter.mpr fun μ _ h1 h2 ↦ hne (h1.symm.trans h2))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    obtain ⟨hμs, hμj⟩ := Finset.mem_filter.mp hμ
    rw [eval_monomial]
    have hprod : (μ.prod fun v e ↦ mix Y x t v ^ e) =
        (μ.erase u₀).prod (fun v e ↦ Y v ^ e) * (x u₀) ^ j * t ^ (d - j) := by
      have hsum_er : (μ.erase u₀).sum (fun _ e ↦ e) = d - j := by
        have hsupp : (μ.erase u₀).support = μ.support.erase u₀ := Finsupp.support_erase
        have hadd : (μ.erase u₀).sum (fun _ e ↦ e) + μ u₀ = μ.sum (fun _ e ↦ e) := by
          simp only [Finsupp.sum, hsupp]
          have hc : ∑ x ∈ μ.support.erase u₀, (μ.erase u₀) x = ∑ x ∈ μ.support.erase u₀, μ x :=
            Finset.sum_congr rfl fun x hx ↦ Finsupp.erase_ne (Finset.ne_of_mem_erase hx)
          rw [hc]
          by_cases hu : u₀ ∈ μ.support
          · exact Finset.sum_erase_add _ _ hu
          · rw [Finset.erase_eq_of_notMem hu, Finsupp.notMem_support_iff.mp hu, add_zero]
        rw [hF μ hμs, hμj] at hadd; omega
      have h1 : (μ.prod fun v e ↦ mix Y x t v ^ e) =
          (μ.erase u₀).prod (fun v e ↦ mix Y x t v ^ e) * mix Y x t u₀ ^ μ u₀ := by
        simp only [Finsupp.prod, Finsupp.support_erase]
        have hc : ∏ v ∈ μ.support.erase u₀, mix Y x t v ^ (μ.erase u₀) v =
            ∏ v ∈ μ.support.erase u₀, mix Y x t v ^ μ v :=
          Finset.prod_congr rfl fun v hv ↦ by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hv)]
        rw [hc]
        by_cases hu : u₀ ∈ μ.support
        · rw [mul_comm]; exact (Finset.mul_prod_erase _ _ hu).symm
        · rw [Finset.erase_eq_of_notMem hu, Finsupp.notMem_support_iff.mp hu, pow_zero, mul_one]
      rw [h1, show mix Y x t u₀ = x u₀ by simp [mix], hμj]
      have h2 : (μ.erase u₀).prod (fun v e ↦ mix Y x t v ^ e) =
          (μ.erase u₀).prod (fun v e ↦ Y v ^ e) * t ^ (d - j) := by
        rw [← hsum_er, Finsupp.prod, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne : v ≠ u₀ := (Finsupp.mem_support_iff.mp hv |> fun h ↦ by
          intro heq; subst v; simp at h)
        simp [mix, hne, mul_pow, mul_comm]
      rw [h2]; ring
    rw [hprod]; ring
  -- Helper: extract leading `t^m` coefficient of a polynomial equality on `t : K`
  have extract_coeff (Y : Vertex 4 → K) (hY_top : Y top4V = 0)
      (m : ℕ) (hm : m ≤ a) :
      let cL (j : ℕ) : K :=
        ∑ μ ∈ L.support.filter (fun μ ↦ μ u₀ = j),
          L.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)
      let cH (j : ℕ) : K :=
        ∑ μ ∈ H.support.filter (fun μ ↦ μ u₀ = j),
          H.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)
      C (cL (a - m)) * (X u₀) ^ (a - m) * H =
        C (cH (k - m)) * (X u₀) ^ (k - m) * L := by
    intro cL cH
    refine MvPolynomial.funext fun x ↦ ?_
    let q₁ : Polynomial K :=
      ∑ j ∈ Finset.range (a + 1),
        Polynomial.C (eval x H * cL j * (x u₀) ^ j) * Polynomial.X ^ (a - j)
    let q₂ : Polynomial K :=
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (cH j * (x u₀) ^ j * eval x L) * Polynomial.X ^ (k - j)
    have hq_eq : q₁ = q₂ := by
      refine Polynomial.funext fun t ↦ ?_
      simp only [q₁, q₂, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h1 := hinv_mix Y hY_top x t
      rw [heval_mix L a hL_homog Y x t, heval_mix H k hH_homog Y x t,
        Finset.mul_sum, Finset.sum_mul] at h1
      have hl : (∑ j ∈ Finset.range (a + 1),
          eval x H * (cL j * (x u₀) ^ j * t ^ (a - j))) =
          ∑ j ∈ Finset.range (a + 1), eval x H * cL j * (x u₀) ^ j * t ^ (a - j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      have hr : (∑ j ∈ Finset.range (k + 1),
          cH j * (x u₀) ^ j * t ^ (k - j) * eval x L) =
          ∑ j ∈ Finset.range (k + 1), cH j * (x u₀) ^ j * eval x L * t ^ (k - j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← hl, ← hr]; exact h1
    have hcm := congrArg (fun q : Polynomial K ↦ q.coeff m) hq_eq
    have hcoeff_sum (d : ℕ) (f : ℕ → K) (hmd : m ≤ d) :
        (∑ j ∈ Finset.range (d + 1), Polynomial.C (f j) * Polynomial.X ^ (d - j)).coeff m =
          f (d - m) := by
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (d - m)]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left (by omega)]
      · intro j hj hne
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
        have hj' := Finset.mem_range.mp hj; omega
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hcoeff_sum a _ hm, hcoeff_sum k _ (le_trans hm hak)] at hcm
    simp only [map_mul, eval_C, eval_pow, eval_X]
    linear_combination hcm
  -- Now split on `L₀ ≠ 0` vs `L₀ = 0`!
  by_cases hL₀ : L₀ ≠ 0
  · obtain ⟨z₀, hz₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL₀
    let Y : Vertex 4 → K := update (update z₀ u₀ 0) top4V 0
    have hY_top : Y top4V = 0 := by simp [Y]
    have hY_u₀ : Y u₀ = 0 := by simp [Y, hu₀_top]
    have hL₀_top : L₀.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le u₀ top4V L).trans_eq hL_top)
    have hY_L₀ : eval Y L₀ = eval z₀ L₀ := by
      rw [L₀.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hnt : v ≠ top4V := by
        intro heq; subst v
        have hle := MvPolynomial.le_degreeOf_of_mem_support top4V hμ
        rw [hL₀_top] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      have hnu : v ≠ u₀ := by
        intro heq; subst v
        have hle := MvPolynomial.le_degreeOf_of_mem_support u₀ hμ
        rw [hL₀_deg] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      simp [Y, hnt, hnu]
    have hcL0_eq :
        (∑ μ ∈ L.support.filter (fun μ ↦ μ u₀ = 0),
          L.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)) = eval z₀ L₀ := by
      rw [← hY_L₀, eval_killVarBT]
      have hupd : update Y u₀ 0 = Y := by
        funext v; by_cases hv : v = u₀ <;> simp [hv, hY_u₀]
      rw [hupd]
      conv_rhs => rw [L.as_sum]
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial]
      by_cases h0 : μ u₀ = 0
      · rw [ite_eq_left h0]; congr 1
        have her : μ.erase u₀ = μ := Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr h0)
        rw [her]
      · rw [ite_eq_right h0]
        have hzero : (μ.prod fun v e ↦ Y v ^ e) = 0 := by
          have hmem : u₀ ∈ μ.support := Finsupp.mem_support_iff.mpr h0
          rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem, hY_u₀, zero_pow h0, zero_mul]
        rw [hzero, mul_zero]
    have hrel := extract_coeff Y hY_top a le_rfl
    dsimp only at hrel
    rw [Nat.sub_self, pow_zero, mul_one, hcL0_eq] at hrel
    set cH0 : K := ∑ μ ∈ H.support.filter (fun μ ↦ μ u₀ = k - a),
      H.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)
    refine ⟨cH0 / eval z₀ L₀, ?_⟩
    have hmul : C (eval z₀ L₀) * H = C (eval z₀ L₀) * (C (cH0 / eval z₀ L₀) * (X u₀) ^ (k - a) * L) := by
      rw [hrel, ← mul_assoc, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hz₀]
    exact mul_left_cancel₀ (C_ne_zero.mpr hz₀) hmul
  · -- `L₀ = 0`, so `L = L₁ * X u₀` with `L₁ ≠ 0`, hence `1 ≤ a`!
    push Not at hL₀
    rw [hL₀, add_zero] at hL_split
    have hL₁_ne : L₁ ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_split, h0, zero_mul])
    have ha_pos : 1 ≤ a := by
      obtain ⟨μ₀, hμ₀⟩ := MvPolynomial.support_nonempty.mpr hL_ne
      have h1 : μ₀ u₀ = 1 := by
        have hle := MvPolynomial.le_degreeOf_of_mem_support u₀ hμ₀
        have hge : 1 ≤ μ₀ u₀ := by
          by_contra hlt; have hz : μ₀ u₀ = 0 := by omega
          have hcz := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff μ₀) hL_split
          rw [mul_comm, coeff_X_mul'] at hcz
          have h0' : L.coeff μ₀ = 0 := by
            rw [hcz]; simp [hz]
          exact (MvPolynomial.mem_support_iff.mp hμ₀) h0'
        omega
      have hle : μ₀ u₀ ≤ μ₀.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (f := fun v ↦ μ₀ v) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr (by omega : μ₀ u₀ ≠ 0))
      rw [hL_homog μ₀ hμ₀] at hle; omega
    obtain ⟨z₀, hz₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL₁_ne
    let Y : Vertex 4 → K := update (update z₀ u₀ 0) top4V 0
    have hY_top : Y top4V = 0 := by simp [Y]
    have hY_u₀ : Y u₀ = 0 := by simp [Y, hu₀_top]
    have hL₁_top : L₁.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u₀ top4V L).trans_eq hL_top)
    have hY_L₁ : eval Y L₁ = eval z₀ L₁ := by
      rw [L₁.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hnt : v ≠ top4V := by
        intro heq; subst v
        have hle := MvPolynomial.le_degreeOf_of_mem_support top4V hμ
        rw [hL₁_top] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      have hnu : v ≠ u₀ := by
        intro heq; subst v
        have hle := MvPolynomial.le_degreeOf_of_mem_support u₀ hμ
        rw [hL₁_deg] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      simp [Y, hnt, hnu]
    have hcL1_eq :
        (∑ μ ∈ L.support.filter (fun μ ↦ μ u₀ = 1),
          L.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)) = eval z₀ L₁ := by
      rw [← hY_L₁]
      have hev1 : eval (update Y u₀ 1) L = eval Y L₁ := by
        rw [hL_split, map_mul, eval_X, update_self, mul_one]
        rw [L₁.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        rw [eval_monomial, eval_monomial]; congr 1
        refine Finsupp.prod_congr fun v hv ↦ ?_
        have hnu : v ≠ u₀ := by
          intro heq; subst v
          have hle := MvPolynomial.le_degreeOf_of_mem_support u₀ hμ
          rw [hL₁_deg] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
        rw [update_of_ne hnu]
      rw [← hev1]
      conv_rhs => rw [L.as_sum]
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hle1 : μ u₀ ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support u₀ hμ).trans hL_ma
      have hne0 : μ u₀ ≠ 0 := by
        intro hz
        have hcz := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff μ) hL_split
        rw [mul_comm, coeff_X_mul'] at hcz
        have h0' : L.coeff μ = 0 := by rw [hcz]; simp [hz]
        exact (MvPolynomial.mem_support_iff.mp hμ) h0'
      have h1 : μ u₀ = 1 := by omega
      rw [ite_eq_left h1, eval_monomial]; congr 1
      have h1' : (μ.prod fun v e ↦ update Y u₀ 1 v ^ e) =
          (μ.erase u₀).prod (fun v e ↦ update Y u₀ 1 v ^ e) * update Y u₀ 1 u₀ ^ μ u₀ := by
        simp only [Finsupp.prod, Finsupp.support_erase]
        have hc : ∏ v ∈ μ.support.erase u₀, update Y u₀ 1 v ^ (μ.erase u₀) v =
            ∏ v ∈ μ.support.erase u₀, update Y u₀ 1 v ^ μ v :=
          Finset.prod_congr rfl fun v hv ↦ by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hv)]
        rw [hc]
        by_cases hu : u₀ ∈ μ.support
        · rw [mul_comm]; exact (Finset.mul_prod_erase _ _ hu).symm
        · rw [Finset.erase_eq_of_notMem hu, Finsupp.notMem_support_iff.mp hu, pow_zero, mul_one]
      rw [h1', update_self, h1, pow_one, mul_one]
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hnu : v ≠ u₀ := fun heq ↦ by subst v; simp at hv
      rw [update_of_ne hnu]
    have hrel := extract_coeff Y hY_top (a - 1) (by omega)
    dsimp only at hrel
    have hsub1 : a - (a - 1) = 1 := by omega
    have hsub2 : k - (a - 1) = k - a + 1 := by omega
    rw [hsub1, hsub2, pow_one, pow_succ, hcL1_eq] at hrel
    set cH1 : K := ∑ μ ∈ H.support.filter (fun μ ↦ μ u₀ = k - a + 1),
      H.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)
    refine ⟨cH1 / MvPolynomial.eval z₀ L₁, ?_⟩
    have hX_ne : (X u₀ : MvPolynomial (Vertex 4) K) ≠ 0 := MvPolynomial.X_ne_zero u₀
    have hmul : C (MvPolynomial.eval z₀ L₁) * X u₀ * H =
        C (MvPolynomial.eval z₀ L₁) * X u₀ * (C (cH1 / MvPolynomial.eval z₀ L₁) * (X u₀) ^ (k - a) * L) := by
      rw [hrel]
      have hdiv : (C (MvPolynomial.eval z₀ L₁) * C (cH1 / MvPolynomial.eval z₀ L₁) :
          MvPolynomial (Vertex 4) K) = C cH1 := by
        rw [← map_mul, mul_div_cancel₀ _ hz₀]
      calc C cH1 * ((X u₀) ^ (k - a) * X u₀) * L
          = (C (MvPolynomial.eval z₀ L₁) * C (cH1 / MvPolynomial.eval z₀ L₁)) * ((X u₀) ^ (k - a) * X u₀) * L := by rw [hdiv]
        _ = C (MvPolynomial.eval z₀ L₁) * X u₀ * (C (cH1 / MvPolynomial.eval z₀ L₁) * (X u₀) ^ (k - a) * L) := by ring
    exact mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hz₀) hX_ne) hmul

/-- Companion to `eq_C_mul_X_pow_mul_of_singleton_invSub`: if `k + 1 < a`, then any homogeneous
degree-`k` polynomial `H` whose `InvSub H L` contains `{e | e top4V = 0 ∧ e u₀ = 0}` is `0`. -/
private theorem eq_zero_of_succ_lt_singleton_invSub [Infinite K]
    {u₀ : Vertex 4} (hu₀_top : u₀ ≠ top4V)
    {H L : MvPolynomial (Vertex 4) K} {k a : ℕ} (hka : k + 1 < a)
    (hL_ne : L ≠ 0) (hL_top : L.degreeOf top4V = 0) (hH_top : H.degreeOf top4V = 0)
    (hL_ma : L.degreeOf u₀ ≤ 1)
    (hH_homog : ∀ μ ∈ H.support, μ.sum (fun _ e ↦ e) = k)
    (hL_homog : ∀ μ ∈ L.support, μ.sum (fun _ e ↦ e) = a)
    (hinv : ∀ e : Vertex 4 → K, e top4V = 0 → e u₀ = 0 → InvSub H L e) :
    H = 0 := by
  set L₀ := killVarBT u₀ L
  set L₁ := pderiv u₀ L
  have hL_split : L = L₁ * X u₀ + L₀ := by
    have := eq_killVarBT_add_X_mul_pderiv hL_ma
    linear_combination this
  have hL₀_deg : L₀.degreeOf u₀ = 0 := degreeOf_killVarBT_self u₀ L
  have hL₁_deg : L₁.degreeOf u₀ = 0 := by
    have h1 := pderiv_degreeOf_self_le_02 u₀ L; dsimp only [L₁]; omega
  let mix (Y : Vertex 4 → K) (x : Vertex 4 → K) (t : K) : Vertex 4 → K :=
    fun v ↦ if v = u₀ then x u₀ else t * Y v
  have hinv_mix (Y : Vertex 4 → K) (hY_top : Y top4V = 0) (x : Vertex 4 → K) (t : K) :
      eval x H * eval (mix Y x t) L = eval (mix Y x t) H * eval x L := by
    let e : Vertex 4 → K := fun v ↦ if v = u₀ ∨ v = top4V then 0 else x v - t * Y v
    have h1 := (hinv e (by simp [e]) (by simp [e])).2 (mix Y x t)
    have hsum : mix Y x t + e = update x top4V 0 := by
      funext v
      by_cases hvt : v = top4V
      · subst hvt; simp [mix, e, hu₀_top.symm, hY_top]
      · by_cases hvu : v = u₀
        · subst hvu; simp [mix, e, hvt]
        · simp [mix, e, hvt, hvu]
    have hev_upd (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
        eval (update x top4V 0) F = eval x F := by
      rw [F.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hne : v ≠ top4V := by
        intro heq; subst heq
        have hle := MvPolynomial.le_degreeOf_of_mem_support top4V hμ
        rw [hF] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      rw [update_of_ne hne]
    rw [hsum, hev_upd H hH_top, hev_upd L hL_top] at h1
    exact h1
  have heval_mix (F : MvPolynomial (Vertex 4) K) (d : ℕ)
      (hF : ∀ μ ∈ F.support, μ.sum (fun _ e ↦ e) = d)
      (Y : Vertex 4 → K) (x : Vertex 4 → K) (t : K) :
      eval (mix Y x t) F =
        ∑ j ∈ Finset.range (d + 1),
          (∑ μ ∈ F.support.filter (fun μ ↦ μ u₀ = j),
            F.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)) *
          (x u₀) ^ j * t ^ (d - j) := by
    nth_rw 1 [F.as_sum]
    rw [map_sum]
    have hpart : F.support =
        (Finset.range (d + 1)).biUnion (fun j ↦ F.support.filter (fun μ ↦ μ u₀ = j)) := by
      ext μ; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hμ
        refine ⟨μ u₀, ?_, hμ, rfl⟩
        by_cases h0 : μ u₀ = 0
        · omega
        · have hle : μ u₀ ≤ μ.sum (fun _ e ↦ e) :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
          rw [hF μ hμ] at hle; omega
      · rintro ⟨_, _, hμ, _⟩; exact hμ
    nth_rw 1 [hpart]
    rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦
      Finset.disjoint_filter.mpr fun μ _ h1 h2 ↦ hne (h1.symm.trans h2))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    obtain ⟨hμs, hμj⟩ := Finset.mem_filter.mp hμ
    rw [eval_monomial]
    have hprod : (μ.prod fun v e ↦ mix Y x t v ^ e) =
        (μ.erase u₀).prod (fun v e ↦ Y v ^ e) * (x u₀) ^ j * t ^ (d - j) := by
      have hsum_er : (μ.erase u₀).sum (fun _ e ↦ e) = d - j := by
        have hsupp : (μ.erase u₀).support = μ.support.erase u₀ := Finsupp.support_erase
        have hadd : (μ.erase u₀).sum (fun _ e ↦ e) + μ u₀ = μ.sum (fun _ e ↦ e) := by
          simp only [Finsupp.sum, hsupp]
          have hc : ∑ x ∈ μ.support.erase u₀, (μ.erase u₀) x = ∑ x ∈ μ.support.erase u₀, μ x :=
            Finset.sum_congr rfl fun x hx ↦ Finsupp.erase_ne (Finset.ne_of_mem_erase hx)
          rw [hc]
          by_cases hu : u₀ ∈ μ.support
          · exact Finset.sum_erase_add _ _ hu
          · rw [Finset.erase_eq_of_notMem hu, Finsupp.notMem_support_iff.mp hu, add_zero]
        rw [hF μ hμs, hμj] at hadd; omega
      have h1 : (μ.prod fun v e ↦ mix Y x t v ^ e) =
          (μ.erase u₀).prod (fun v e ↦ mix Y x t v ^ e) * mix Y x t u₀ ^ μ u₀ := by
        simp only [Finsupp.prod, Finsupp.support_erase]
        have hc : ∏ v ∈ μ.support.erase u₀, mix Y x t v ^ (μ.erase u₀) v =
            ∏ v ∈ μ.support.erase u₀, mix Y x t v ^ μ v :=
          Finset.prod_congr rfl fun v hv ↦ by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hv)]
        rw [hc]
        by_cases hu : u₀ ∈ μ.support
        · rw [mul_comm]; exact (Finset.mul_prod_erase _ _ hu).symm
        · rw [Finset.erase_eq_of_notMem hu, Finsupp.notMem_support_iff.mp hu, pow_zero, mul_one]
      rw [h1, show mix Y x t u₀ = x u₀ by simp [mix], hμj]
      have h2 : (μ.erase u₀).prod (fun v e ↦ mix Y x t v ^ e) =
          (μ.erase u₀).prod (fun v e ↦ Y v ^ e) * t ^ (d - j) := by
        rw [← hsum_er, Finsupp.prod, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne : v ≠ u₀ := fun heq ↦ by subst v; simp at hv
        simp [mix, hne, mul_pow, mul_comm]
      rw [h2]; ring
    rw [hprod]; ring
  have extract_zero (Y : Vertex 4 → K) (hY_top : Y top4V = 0)
      (m : ℕ) (hma : m ≤ a) (hkm : k < m) :
      C (∑ μ ∈ L.support.filter (fun μ ↦ μ u₀ = a - m),
          L.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)) *
        (X u₀) ^ (a - m) * H = 0 := by
    let cL (j : ℕ) : K :=
      ∑ μ ∈ L.support.filter (fun μ ↦ μ u₀ = j),
        L.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)
    let cH (j : ℕ) : K :=
      ∑ μ ∈ H.support.filter (fun μ ↦ μ u₀ = j),
        H.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)
    refine MvPolynomial.funext fun x ↦ ?_
    let q₁ : Polynomial K :=
      ∑ j ∈ Finset.range (a + 1),
        Polynomial.C (eval x H * cL j * (x u₀) ^ j) * Polynomial.X ^ (a - j)
    let q₂ : Polynomial K :=
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (cH j * (x u₀) ^ j * eval x L) * Polynomial.X ^ (k - j)
    have hq_eq : q₁ = q₂ := by
      refine Polynomial.funext fun t ↦ ?_
      simp only [q₁, q₂, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h1 := hinv_mix Y hY_top x t
      rw [heval_mix L a hL_homog Y x t, heval_mix H k hH_homog Y x t,
        Finset.mul_sum, Finset.sum_mul] at h1
      have hl : (∑ j ∈ Finset.range (a + 1),
          eval x H * (cL j * (x u₀) ^ j * t ^ (a - j))) =
          ∑ j ∈ Finset.range (a + 1), eval x H * cL j * (x u₀) ^ j * t ^ (a - j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      have hr : (∑ j ∈ Finset.range (k + 1),
          cH j * (x u₀) ^ j * t ^ (k - j) * eval x L) =
          ∑ j ∈ Finset.range (k + 1), cH j * (x u₀) ^ j * eval x L * t ^ (k - j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← hl, ← hr]; exact h1
    have hcm := congrArg (fun q : Polynomial K ↦ q.coeff m) hq_eq
    have hq1 : q₁.coeff m = eval x H * cL (a - m) * (x u₀) ^ (a - m) := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (a - m)]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left (by omega)]
      · intro j hj hne
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
        have hj' := Finset.mem_range.mp hj; omega
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hq2 : q₂.coeff m = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    rw [hq1, hq2] at hcm
    simp only [map_mul, eval_C, eval_pow, eval_X, map_zero]
    linear_combination hcm
  by_cases hL₀ : L₀ ≠ 0
  · obtain ⟨z₀, hz₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL₀
    let Y : Vertex 4 → K := update (update z₀ u₀ 0) top4V 0
    have hY_top : Y top4V = 0 := by simp [Y]
    have hY_u₀ : Y u₀ = 0 := by simp [Y, hu₀_top]
    have hL₀_top : L₀.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le u₀ top4V L).trans_eq hL_top)
    have hY_L₀ : eval Y L₀ = eval z₀ L₀ := by
      rw [L₀.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hnt : v ≠ top4V := by
        intro heq; subst v
        have hle := MvPolynomial.le_degreeOf_of_mem_support top4V hμ
        rw [hL₀_top] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      have hnu : v ≠ u₀ := by
        intro heq; subst v
        have hle := MvPolynomial.le_degreeOf_of_mem_support u₀ hμ
        rw [hL₀_deg] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      simp [Y, hnt, hnu]
    have hcL0_eq :
        (∑ μ ∈ L.support.filter (fun μ ↦ μ u₀ = 0),
          L.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)) = eval z₀ L₀ := by
      rw [← hY_L₀, eval_killVarBT]
      have hupd : update Y u₀ 0 = Y := by
        funext v; by_cases hv : v = u₀ <;> simp [hv, hY_u₀]
      rw [hupd]
      conv_rhs => rw [L.as_sum]
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial]
      by_cases h0 : μ u₀ = 0
      · rw [ite_eq_left h0]; congr 1
        rw [Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr h0)]
      · rw [ite_eq_right h0]
        have hzero : (μ.prod fun v e ↦ Y v ^ e) = 0 := by
          rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr h0),
            hY_u₀, zero_pow h0, zero_mul]
        rw [hzero, mul_zero]
    have hrel := extract_zero Y hY_top a le_rfl (by omega)
    rw [Nat.sub_self, pow_zero, mul_one, hcL0_eq] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (C_ne_zero.mpr hz₀)
  · push Not at hL₀
    rw [hL₀, add_zero] at hL_split
    have hL₁_ne : L₁ ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_split, h0, zero_mul])
    obtain ⟨z₀, hz₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL₁_ne
    let Y : Vertex 4 → K := update (update z₀ u₀ 0) top4V 0
    have hY_top : Y top4V = 0 := by simp [Y]
    have hY_u₀ : Y u₀ = 0 := by simp [Y, hu₀_top]
    have hL₁_top : L₁.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u₀ top4V L).trans_eq hL_top)
    have hY_L₁ : eval Y L₁ = eval z₀ L₁ := by
      rw [L₁.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hnt : v ≠ top4V := by
        intro heq; subst v
        have hle := MvPolynomial.le_degreeOf_of_mem_support top4V hμ
        rw [hL₁_top] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      have hnu : v ≠ u₀ := by
        intro heq; subst v
        have hle := MvPolynomial.le_degreeOf_of_mem_support u₀ hμ
        rw [hL₁_deg] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      simp [Y, hnt, hnu]
    have hcL1_eq :
        (∑ μ ∈ L.support.filter (fun μ ↦ μ u₀ = 1),
          L.coeff μ * (μ.erase u₀).prod (fun v e ↦ Y v ^ e)) = eval z₀ L₁ := by
      rw [← hY_L₁]
      have hev1 : eval (update Y u₀ 1) L = eval Y L₁ := by
        rw [hL_split, map_mul, eval_X, update_self, mul_one, L₁.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        rw [eval_monomial, eval_monomial]; congr 1
        refine Finsupp.prod_congr fun v hv ↦ ?_
        have hnu : v ≠ u₀ := by
          intro heq; subst v
          have hle := MvPolynomial.le_degreeOf_of_mem_support u₀ hμ
          rw [hL₁_deg] at hle; exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
        rw [update_of_ne hnu]
      rw [← hev1]
      conv_rhs => rw [L.as_sum]
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hle1 : μ u₀ ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support u₀ hμ).trans hL_ma
      have hne0 : μ u₀ ≠ 0 := fun hz ↦ by
        have hcz := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff μ) hL_split
        rw [mul_comm, coeff_X_mul'] at hcz
        exact (MvPolynomial.mem_support_iff.mp hμ) (by rw [hcz]; simp [hz])
      have h1 : μ u₀ = 1 := by omega
      rw [ite_eq_left h1, eval_monomial]; congr 1
      have h1' : (μ.prod fun v e ↦ update Y u₀ 1 v ^ e) =
          (μ.erase u₀).prod (fun v e ↦ update Y u₀ 1 v ^ e) * update Y u₀ 1 u₀ ^ μ u₀ := by
        simp only [Finsupp.prod, Finsupp.support_erase]
        have hc : ∏ v ∈ μ.support.erase u₀, update Y u₀ 1 v ^ (μ.erase u₀) v =
            ∏ v ∈ μ.support.erase u₀, update Y u₀ 1 v ^ μ v :=
          Finset.prod_congr rfl fun v hv ↦ by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hv)]
        rw [hc]
        by_cases hu : u₀ ∈ μ.support
        · rw [mul_comm]; exact (Finset.mul_prod_erase _ _ hu).symm
        · rw [Finset.erase_eq_of_notMem hu, Finsupp.notMem_support_iff.mp hu, pow_zero, mul_one]
      rw [h1', update_self, h1, pow_one, mul_one]
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hnu : v ≠ u₀ := fun heq ↦ by subst v; simp at hv
      rw [update_of_ne hnu]
    have hrel := extract_zero Y hY_top (a - 1) (by omega) (by omega)
    have hsub1 : a - (a - 1) = 1 := by omega
    rw [hsub1, pow_one, hcL1_eq] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (mul_ne_zero (C_ne_zero.mpr hz₀) (MvPolynomial.X_ne_zero u₀))

private theorem lowestPart_cross_of_minOrder
    {Fs Ps : MvPolynomial (Vertex 4) K} {k a : ℕ}
    (hk : ∀ m < k, homogPartBT m Fs = 0)
    (ha : ∀ m < a, homogPartBT m Ps = 0)
    (df dg : Vertex 4 → PowerSeries K)
    (hdf0 : ∀ v, PowerSeries.coeff 0 (df v) = 0)
    (hdg0 : ∀ v, PowerSeries.coeff 0 (dg v) = 0)
    (hcross : eval₂ PowerSeries.C df Fs * eval₂ PowerSeries.C dg Ps =
      eval₂ PowerSeries.C dg Fs * eval₂ PowerSeries.C df Ps) :
    eval (fun v ↦ PowerSeries.coeff 1 (df v)) (homogPartBT k Fs) *
      eval (fun v ↦ PowerSeries.coeff 1 (dg v)) (homogPartBT a Ps) =
    eval (fun v ↦ PowerSeries.coeff 1 (dg v)) (homogPartBT k Fs) *
      eval (fun v ↦ PowerSeries.coeff 1 (df v)) (homogPartBT a Ps) := by
  have hkey (x y : Vertex 4 → PowerSeries K)
      (hx0 : ∀ v, PowerSeries.coeff 0 (x v) = 0) (hy0 : ∀ v, PowerSeries.coeff 0 (y v) = 0) :
      PowerSeries.coeff (k + a) (eval₂ PowerSeries.C x Fs * eval₂ PowerSeries.C y Ps) =
        eval (fun v ↦ PowerSeries.coeff 1 (x v)) (homogPartBT k Fs) *
          eval (fun v ↦ PowerSeries.coeff 1 (y v)) (homogPartBT a Ps) := by
    obtain ⟨hlowF, hkF⟩ := coeff_eval₂_PS_of_minOrder hk hx0
    obtain ⟨hlowP, haP⟩ := coeff_eval₂_PS_of_minOrder ha hy0
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, a)]
    · rw [hkF, haP]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases Nat.lt_or_ge i k with hi | hi
      · rw [hlowF i hi, zero_mul]
      · have hj : j < a := by
          by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
        rw [hlowP j hj, mul_zero]
    · intro hnot; exact absurd (by simp : (k, a) ∈ Finset.antidiagonal (k + a)) hnot
  have h1 := congrArg (PowerSeries.coeff (k + a)) hcross
  rw [hkey df dg hdf0 hdg0, hkey dg df hdg0 hdf0] at h1
  exact h1

private theorem homogPartBT_C_mul (r : ℕ) (c : K) (F : MvPolynomial (Vertex 4) K) :
    homogPartBT r (C c * F) = C c * homogPartBT r F := by
  ext μ
  rw [coeff_homogPartBT, coeff_C_mul, coeff_C_mul, coeff_homogPartBT]
  split_ifs <;> simp

private theorem homogPartBT_X_mul_zero (u₀ : Vertex 4) (F : MvPolynomial (Vertex 4) K) :
    homogPartBT 0 (X u₀ * F) = 0 := by
  ext μ
  rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero]
  split_ifs with h
  · rw [coeff_X_mul']
    have h0 : μ u₀ = 0 := by
      by_contra hne
      have hle : μ u₀ ≤ μ.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
      rw [h] at hle; omega
    simp [h0]
  · rfl

private theorem homogPartBT_X_mul_succ (u₀ : Vertex 4) (r : ℕ) (F : MvPolynomial (Vertex 4) K) :
    homogPartBT (r + 1) (X u₀ * F) = X u₀ * homogPartBT r F := by
  ext μ
  rw [coeff_homogPartBT, coeff_X_mul', coeff_X_mul']
  by_cases h0 : μ u₀ = 0
  · simp [h0]
  · have hmem : u₀ ∈ μ.support := Finsupp.mem_support_iff.mpr h0
    have hpos : 1 ≤ μ u₀ := by omega
    have hle : Finsupp.single u₀ 1 ≤ μ := fun v ↦ by
      by_cases hv : v = u₀
      · subst hv; simpa using hpos
      · rw [Finsupp.single_eq_of_ne hv]; exact Nat.zero_le _
    have hsum : (μ - Finsupp.single u₀ 1).sum (fun _ e ↦ e) + 1 = μ.sum (fun _ e ↦ e) := by
      have hadd : (μ - Finsupp.single u₀ 1) + Finsupp.single u₀ 1 = μ := tsub_add_cancel_of_le hle
      have hs := Finsupp.sum_add_index' (f := μ - Finsupp.single u₀ 1) (g := Finsupp.single u₀ 1)
        (h := fun (_ : Vertex 4) (e : ℕ) ↦ e) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [hadd, Finsupp.sum_single_index rfl] at hs
      exact hs.symm
    rw [ite_eq_left hmem, ite_eq_left hmem, coeff_homogPartBT]
    by_cases hr : μ.sum (fun _ e ↦ e) = r + 1
    · rw [ite_eq_left hr, ite_eq_left (by omega)]
    · rw [ite_eq_right hr, ite_eq_right (by omega)]

private theorem homogPartBT_X_pow_mul (u₀ : Vertex 4) (j r : ℕ) (F : MvPolynomial (Vertex 4) K) :
    homogPartBT r ((X u₀) ^ j * F) =
      if j ≤ r then (X u₀) ^ j * homogPartBT (r - j) F else 0 := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    cases r with
    | zero =>
      rw [homogPartBT_X_mul_zero, ite_eq_right (by omega)]
    | succ r =>
      rw [homogPartBT_X_mul_succ, ih r]
      by_cases h : j ≤ r
      · rw [ite_eq_left h, ite_eq_left (by omega)]
        have : r + 1 - (j + 1) = r - j := by omega
        rw [this, ← mul_assoc]
      · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

private theorem coeff_mul_X_pow_add_single {u₀ : Vertex 4} {F : MvPolynomial (Vertex 4) K}
    (hF : F.degreeOf u₀ = 0) {ν : Vertex 4 →₀ ℕ} (hν : ν u₀ = 0) (j m : ℕ) :
    (F * (X u₀) ^ j).coeff (ν + Finsupp.single u₀ m) = if m = j then F.coeff ν else 0 := by
  have hmon : F * (X u₀) ^ j = F * monomial (Finsupp.single u₀ j) (1 : K) := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hmon]
  nth_rw 1 [F.as_sum]
  rw [Finset.sum_mul, coeff_sum]
  by_cases hmj : m = j
  · subst hmj
    rw [ite_eq_left rfl]
    by_cases hmem : ν ∈ F.support
    · rw [Finset.sum_eq_single ν]
      · rw [monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
      · intro σ _ hne
        rw [monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
        intro heq; exact hne (add_right_cancel heq)
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      rw [monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
      intro heq; exact hmem (add_right_cancel heq ▸ hσ)
  · rw [ite_eq_right hmj]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
    intro heq
    have hσ0 : σ u₀ = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support u₀ hσ).trans_eq hF)
    have hat := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f u₀) heq
    simp [hσ0, hν] at hat
    exact hmj hat.symm

private theorem sum_le_15_of_ma_off_top {F : MvPolynomial (Vertex 4) K}
    (hF_top : F.degreeOf top4V = 0) (hF_ma : ∀ v, F.degreeOf v ≤ 1)
    {μ : Vertex 4 →₀ ℕ} (hμ : μ ∈ F.support) :
    μ.sum (fun _ e ↦ e) ≤ 15 := by
  have hle_ind : μ.sum (fun _ e ↦ e) ≤ ∑ _v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, 1 := by
    rw [Finsupp.sum]
    refine le_trans (Finset.sum_le_sum_of_subset
      (t := (Finset.univ : Finset (Vertex 4)).erase top4V) fun v hv ↦ ?_) ?_
    · rw [Finset.mem_erase]
      refine ⟨fun htop ↦ ?_, Finset.mem_univ v⟩
      subst htop
      have hle := MvPolynomial.le_degreeOf_of_mem_support top4V hμ
      rw [hF_top] at hle
      exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
    · refine Finset.sum_le_sum fun v _ ↦ (MvPolynomial.le_degreeOf_of_mem_support v hμ).trans (hF_ma v)
  have hcard : (∑ _v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, (1 : ℕ)) = 15 := by decide
  omega

/-- **Universal Singleton-`U_same` Coupled-Closure Kill:**
if `S : Finset (Fin 5)` makes `u₀` (`u₀ ≠ top4V, u₀ ≠ bot4V`) same-lift, AND every homogeneous
pair `(H, L)` (`L = homogPartBT a (shiftPolyBT U (pderiv top4V R))`) satisfying the `S`-cross
identity has `{e | e top4V = 0 ∧ e u₀ = 0} ⊆ InvSub H L`, then `botTopDisc R = 0` — contradicting
`botTopDisc_ne_zero hCR` (`False`)! -/
theorem false_of_singleton_sameLift_invSub [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hCR : AllDegCandidate R)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V R) ≠ 0)
    (S : Finset (Fin 5)) (U : Vertex 4 → K)
    (hU : ∀ i ∈ S, upLimB b (lowVal R b) i = U)
    (u₀ : Vertex 4) (hu₀_top : u₀ ≠ top4V) (hu₀_bot : u₀ ≠ bot4V)
    (hu₀_same : ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true u₀ : Vertex 5) = (Fin.insertNth j true u₀ : Vertex 5))
    (hinv_S : ∀ (H : MvPolynomial (Vertex 4) K) (k : ℕ),
      let Ps := shiftPolyBT U (pderiv top4V R)
      let a := @Nat.find _ (Classical.decPred _)
        (exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_02 hCR)))
      let L := homogPartBT a Ps
      H.degreeOf top4V = 0 →
      (∀ μ ∈ H.support, μ.sum (fun _ e ↦ e) = k) →
      (∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
        eval (tauUp R b η i) H * eval (tauUp R b η j) L =
          eval (tauUp R b η j) H * eval (tauUp R b η i) L) →
      ∀ e : Vertex 4 → K, e top4V = 0 → e u₀ = 0 → InvSub H L e) :
    False := by
  classical
  set P := pderiv top4V R
  set Q₀ := killVarBT top4V R
  have hP_ne : P ≠ 0 := pderiv_top4V_ne_zero_02 hCR
  have hP_top : P.degreeOf top4V = 0 := by
    have h1 := pderiv_degreeOf_self_le_02 top4V R
    have h2 := hCR.multiAffine top4V; dsimp only [P]; omega
  have hQ₀_top : Q₀.degreeOf top4V = 0 := degreeOf_killVarBT_self top4V R
  have hP_ma : ∀ v, P.degreeOf v ≤ 1 := fun v ↦ (pderiv_degreeOf_le_bt top4V v R).trans (hCR.multiAffine v)
  have hQ₀_ma : ∀ v, Q₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_killVarBT_le top4V v R).trans (hCR.multiAffine v)
  set Ps := shiftPolyBT U P
  set Rs := shiftPolyBT U Q₀
  have hPs_ne : Ps ≠ 0 := shiftPolyBT_ne_zero U hP_ne
  have hPs_top : Ps.degreeOf top4V = 0 := degreeOf_shiftPolyBT_eq_zero U hP_top
  have hRs_top : Rs.degreeOf top4V = 0 := degreeOf_shiftPolyBT_eq_zero U hQ₀_top
  have hPs_ma : ∀ v, Ps.degreeOf v ≤ 1 := fun v ↦ degreeOf_shiftPolyBT_le_02 U (hP_ma v)
  have hRs_ma : ∀ v, Rs.degreeOf v ≤ 1 := fun v ↦ degreeOf_shiftPolyBT_le_02 U (hQ₀_ma v)
  have hexP : ∃ k : ℕ, homogPartBT k Ps ≠ 0 := exists_homogPartBT_ne_zero hPs_ne
  set a : ℕ := @Nat.find _ (Classical.decPred _) hexP
  have hL_ne : homogPartBT a Ps ≠ 0 := @Nat.find_spec _ (Classical.decPred _) hexP
  have hPmin : ∀ k < a, homogPartBT k Ps = 0 := fun k hk ↦ by
    by_contra hne; exact @Nat.find_min _ (Classical.decPred _) hexP _ hk hne
  set L := homogPartBT a Ps
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a top4V Ps).trans_eq hPs_top)
  have hL_ma : L.degreeOf u₀ ≤ 1 := (degreeOf_homogPartBT_le a u₀ Ps).trans (hPs_ma u₀)
  have hL_homog : ∀ μ ∈ L.support, μ.sum (fun _ e ↦ e) = a := fun μ hμ ↦ by
    rw [mem_support_iff, coeff_homogPartBT] at hμ
    split_ifs at hμ with h
    · exact h
    · exact absurd rfl hμ
  -- Power series setup on `S`
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA R b η) (offQB R b η) i
  have hlim : ∀ η, offLim R b η = lowVal R b := fun η ↦ by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd R b m from hreg m)]
  have hf0 : ∀ η, ∀ i ∈ S, ∀ v, PowerSeries.coeff 0 (f η i v) = U v := fun η i hi v ↦ by
    have h := congrFun (coeff_zero_offUpSer R b η i) v
    simpa only [f, hlim, hU i hi] using h
  have hf1 : ∀ η i, (fun v ↦ PowerSeries.coeff 1 (f η i v)) = tauUp R b η i := fun η i ↦ by
    funext v; exact coeff_one_upSer R b hreg η i v
  have hf_same : ∀ η, ∀ i ∈ S, ∀ j ∈ S, f η i u₀ = f η j u₀ := fun η i hi j hj ↦ by
    dsimp only [f]; unfold poleUpSer; rw [hu₀_same i hi j hj]
  set df : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i v ↦ f η i v - PowerSeries.C (U v)
  have hdf0 : ∀ η, ∀ i ∈ S, ∀ v, PowerSeries.coeff 0 (df η i v) = 0 := fun η i hi v ↦ by
    simp only [df, map_sub, PowerSeries.coeff_C, ite_true, hf0 η i hi v, sub_self]
  have hdf1 : ∀ η i, (fun v ↦ PowerSeries.coeff 1 (df η i v)) = tauUp R b η i := fun η i ↦ by
    funext v
    simp only [df, map_sub, PowerSeries.coeff_C, one_ne_zero, ite_false, sub_zero]
    exact congrFun (hf1 η i) v
  have hdf_same : ∀ η, ∀ i ∈ S, ∀ j ∈ S, df η i u₀ = df η j u₀ := fun η i hi j hj ↦ by
    simp only [df, hf_same η i hi j hj]
  have hcross_PQ : ∀ η, ∀ i ∈ S, ∀ j ∈ S,
      eval₂ PowerSeries.C (df η i) Rs * eval₂ PowerSeries.C (df η j) Ps =
        eval₂ PowerSeries.C (df η j) Rs * eval₂ PowerSeries.C (df η i) Ps := by
    intro η i _ j _
    have hsh (F : MvPolynomial (Vertex 4) K) (m : Fin 5) :
        eval₂ PowerSeries.C (df η m) (shiftPolyBT U F) = eval₂ PowerSeries.C (f η m) F :=
      eval₂_PS_shiftPolyBT_sub_02 U (f η m) F
    rw [hsh Q₀ i, hsh P j, hsh Q₀ j, hsh P i]
    have hcross : ∀ a b' : Fin 5, crossPoly4 (polyFn R) a b' = 0 := fun a b' ↦
      crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent a b'
    exact off_series_cross hCR.multiAffine hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i j
  -- Step 1: `∀ k, k + 1 < a → homogPartBT k Rs = 0` by strong induction on `k`.
  have hRmin_lt : ∀ k : ℕ, k + 1 < a → homogPartBT k Rs = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hka
      have hbelow : ∀ m < k, homogPartBT m Rs = 0 := fun m hm ↦ ih m hm (by omega)
      have hH_top : (homogPartBT k Rs).degreeOf top4V = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V Rs).trans_eq hRs_top)
      have hH_homog : ∀ μ ∈ (homogPartBT k Rs).support, μ.sum (fun _ e ↦ e) = k := fun μ hμ ↦ by
        rw [mem_support_iff, coeff_homogPartBT] at hμ
        split_ifs at hμ with h
        · exact h
        · exact absurd rfl hμ
      have hH_cross : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
          eval (tauUp R b η i) (homogPartBT k Rs) * eval (tauUp R b η j) L =
            eval (tauUp R b η j) (homogPartBT k Rs) * eval (tauUp R b η i) L := by
        intro i hi j hj η
        have h1 := lowestPart_cross_of_minOrder hbelow hPmin (df η i) (df η j)
          (hdf0 η i hi) (hdf0 η j hj) (hcross_PQ η i hi j hj)
        rwa [hdf1 η i, hdf1 η j] at h1
      exact eq_zero_of_succ_lt_singleton_invSub hu₀_top hka hL_ne hL_top hH_top hL_ma
        hH_homog hL_homog (hinv_S (homogPartBT k Rs) k hH_top hH_homog hH_cross)
  -- Step 2: By induction on `n`, construct `c : ℕ → K` such that
  -- `F n := X u₀ * Rs - (∑ j ∈ Finset.range n, C (c j) * (X u₀) ^ j) * Ps` vanishes below `a + n`.
  have hstep : ∀ n : ℕ, ∃ c : Fin n → K,
      ∀ r < a + n,
        homogPartBT r (X u₀ * Rs - (∑ j : Fin n, C (c j) * (X u₀) ^ j.1) * Ps) = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨Fin.elim0, fun r hr ↦ ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, sub_zero]
      cases r with
      | zero => exact homogPartBT_X_mul_zero u₀ Rs
      | succ r => rw [homogPartBT_X_mul_succ, hRmin_lt r (by omega), mul_zero]
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      set qPoly : MvPolynomial (Vertex 4) K := ∑ j : Fin n, C (c j) * (X u₀) ^ j.1
      set Fn : MvPolynomial (Vertex 4) K := X u₀ * Rs - qPoly * Ps
      have hFn_top : Fn.degreeOf top4V = 0 := by
        have hX_top : (X u₀ : MvPolynomial (Vertex 4) K).degreeOf top4V = 0 :=
          MvPolynomial.degreeOf_X_of_ne hu₀_top.symm
        have hq_top : qPoly.degreeOf top4V = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le _ _ _).trans ?_)
          rw [Finset.sup_le_iff]
          intro j _
          refine (degreeOf_mul_le _ _ _).trans ?_
          rw [degreeOf_C, zero_add]
          exact (degreeOf_pow_le _ _ _).trans (by rw [hX_top, mul_zero])
        refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le ?_ ?_))
        · exact (degreeOf_mul_le _ _ _).trans (by rw [hX_top, hRs_top])
        · exact (degreeOf_mul_le _ _ _).trans (by rw [hq_top, hPs_top])
      have hH_top : (homogPartBT (a + n) Fn).degreeOf top4V = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le (a + n) top4V Fn).trans_eq hFn_top)
      have hH_homog : ∀ μ ∈ (homogPartBT (a + n) Fn).support, μ.sum (fun _ e ↦ e) = a + n := by
        intro μ hμ; rw [mem_support_iff, coeff_homogPartBT] at hμ
        split_ifs at hμ with h
        · exact h
        · exact absurd rfl hμ
      have hFn_cross : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
          eval₂ PowerSeries.C (df η i) Fn * eval₂ PowerSeries.C (df η j) Ps =
            eval₂ PowerSeries.C (df η j) Fn * eval₂ PowerSeries.C (df η i) Ps := by
        intro i hi j hj η
        have hq_eq : eval₂ PowerSeries.C (df η i) qPoly = eval₂ PowerSeries.C (df η j) qPoly := by
          simp only [qPoly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, hdf_same η i hi j hj]
        simp only [Fn, eval₂_sub, eval₂_mul, eval₂_X]
        rw [hdf_same η i hi j hj, hq_eq]
        linear_combination df η j u₀ * hcross_PQ η i hi j hj
      have hH_cross : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
          eval (tauUp R b η i) (homogPartBT (a + n) Fn) * eval (tauUp R b η j) L =
            eval (tauUp R b η j) (homogPartBT (a + n) Fn) * eval (tauUp R b η i) L := by
        intro i hi j hj η
        have h1 := lowestPart_cross_of_minOrder hc hPmin (df η i) (df η j)
          (hdf0 η i hi) (hdf0 η j hj) (hFn_cross i hi j hj η)
        rwa [hdf1 η i, hdf1 η j] at h1
      obtain ⟨cn, hcn⟩ := eq_C_mul_X_pow_mul_of_singleton_invSub hu₀_top (by omega : a ≤ a + n)
        hL_ne hL_top hH_top hL_ma hH_homog hL_homog
        (hinv_S (homogPartBT (a + n) Fn) (a + n) hH_top hH_homog hH_cross)
      have hsub_n : a + n - a = n := by omega
      rw [hsub_n] at hcn
      refine ⟨Fin.snoc c cn, fun r hr ↦ ?_⟩
      have hsum_snoc :
          (∑ j : Fin (n + 1), C (Fin.snoc c cn j) * (X u₀) ^ j.1) =
            qPoly + C cn * (X u₀) ^ n := by
        rw [Fin.sum_univ_castSucc]
        simp [qPoly, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsum_snoc, add_mul, sub_add_eq_sub_sub]
      have hsub_homog : homogPartBT r (Fn - C cn * (X u₀) ^ n * Ps) =
          homogPartBT r Fn - homogPartBT r (C cn * (X u₀) ^ n * Ps) := by
        ext μ; simp only [coeff_homogPartBT, coeff_sub]; split_ifs <;> ring
      rw [hsub_homog, mul_assoc, homogPartBT_C_mul, homogPartBT_X_pow_mul]
      by_cases hlt : r < a + n
      · rw [hc r hlt, zero_sub]
        split_ifs with hnr
        · rw [hPmin (r - n) (by omega), mul_zero, mul_zero, neg_zero]
        · rw [mul_zero, neg_zero]
      · have heq : r = a + n := by omega
        subst heq
        rw [ite_eq_left (by omega), hcn]
        have : a + n - n = a := by omega
        rw [this, ← mul_assoc, sub_self]
  -- Step 3: Take `n = 19` and extract the `u₀`-degrees `0, 1, 2, 3` of `F_19`!
  obtain ⟨c, hc19⟩ := hstep 19
  set F19 : MvPolynomial (Vertex 4) K :=
    X u₀ * Rs - (∑ j : Fin 19, C (c j) * (X u₀) ^ j.1) * Ps
  set R₀ := killVarBT u₀ Rs
  set R₁ := pderiv u₀ Rs
  set P₀ := killVarBT u₀ Ps
  set P₁ := pderiv u₀ Ps
  have hRs_split : Rs = R₁ * X u₀ + R₀ := by
    have := eq_killVarBT_add_X_mul_pderiv (hRs_ma u₀)
    linear_combination this
  have hPs_split : Ps = P₁ * X u₀ + P₀ := by
    have := eq_killVarBT_add_X_mul_pderiv (hPs_ma u₀)
    linear_combination this
  have hR₀_u₀ : R₀.degreeOf u₀ = 0 := degreeOf_killVarBT_self u₀ Rs
  have hR₁_u₀ : R₁.degreeOf u₀ = 0 := by dsimp only [R₁]; have := pderiv_degreeOf_self_le_02 u₀ Rs; have := hRs_ma u₀; omega
  have hP₀_u₀ : P₀.degreeOf u₀ = 0 := degreeOf_killVarBT_self u₀ Ps
  have hP₁_u₀ : P₁.degreeOf u₀ = 0 := by dsimp only [P₁]; have := pderiv_degreeOf_self_le_02 u₀ Ps; have := hPs_ma u₀; omega
  have hR₀_top : R₀.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le u₀ top4V Rs).trans_eq hRs_top)
  have hR₁_top : R₁.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u₀ top4V Rs).trans_eq hRs_top)
  have hP₀_top : P₀.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le u₀ top4V Ps).trans_eq hPs_top)
  have hP₁_top : P₁.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u₀ top4V Ps).trans_eq hPs_top)
  have hR₀_ma : ∀ v, R₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_killVarBT_le u₀ v Rs).trans (hRs_ma v)
  have hR₁_ma : ∀ v, R₁.degreeOf v ≤ 1 := fun v ↦ (pderiv_degreeOf_le_bt u₀ v Rs).trans (hRs_ma v)
  have hP₀_ma : ∀ v, P₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_killVarBT_le u₀ v Ps).trans (hPs_ma v)
  have hP₁_ma : ∀ v, P₁.degreeOf v ≤ 1 := fun v ↦ (pderiv_degreeOf_le_bt u₀ v Ps).trans (hPs_ma v)
  have hF19_coeff_zero (μ : Vertex 4 →₀ ℕ) (hμ : μ.sum (fun _ e ↦ e) < 19) : F19.coeff μ = 0 := by
    have h0 := congrArg (fun q : MvPolynomial (Vertex 4) K ↦ q.coeff μ)
      (hc19 (μ.sum (fun _ e ↦ e)) (by omega))
    rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at h0
    exact h0
  have hF19_slice (m : ℕ) (hm : m ≤ 3) (ν : Vertex 4 →₀ ℕ) (hν : ν u₀ = 0)
      (hν_deg : ν.sum (fun _ e ↦ e) ≤ 15) :
      F19.coeff (ν + Finsupp.single u₀ m) = 0 := by
    refine hF19_coeff_zero _ ?_
    have hsum : (ν + Finsupp.single u₀ m).sum (fun _ e ↦ e) = ν.sum (fun _ e ↦ e) + m := by
      have hs := Finsupp.sum_add_index' (f := ν) (g := Finsupp.single u₀ m)
        (h := fun (_ : Vertex 4) (e : ℕ) ↦ e) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [Finsupp.sum_single_index rfl] at hs; exact hs
    omega
  have hF19_expand (m : ℕ) (ν : Vertex 4 →₀ ℕ) (hν : ν u₀ = 0) :
      F19.coeff (ν + Finsupp.single u₀ m) =
        (if m = 1 then R₀.coeff ν else 0) + (if m = 2 then R₁.coeff ν else 0) -
        ∑ j : Fin 19, c j *
          ((if m = j.1 + 1 then P₁.coeff ν else 0) + (if m = j.1 then P₀.coeff ν else 0)) := by
    have hXRs : X u₀ * Rs = R₀ * (X u₀) ^ 1 + R₁ * (X u₀) ^ 2 := by
      rw [hRs_split]; ring
    have hqPs : (∑ j : Fin 19, C (c j) * (X u₀) ^ j.1) * Ps =
        ∑ j : Fin 19, (C (c j) * (P₁ * (X u₀) ^ (j.1 + 1) + P₀ * (X u₀) ^ j.1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hPs_split, pow_succ]; ring
    dsimp only [F19]
    rw [hXRs, hqPs, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_mul_X_pow_add_single hR₀_u₀ hν 1 m,
      coeff_mul_X_pow_add_single hR₁_u₀ hν 2 m, coeff_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_mul_X_pow_add_single hP₁_u₀ hν (j.1 + 1) m,
      coeff_mul_X_pow_add_single hP₀_u₀ hν j.1 m]
  -- Extract the 4 exact polynomial identities from `m = 0, 1, 2, 3`!
  have hsum_j (m : ℕ) (hm : m ≤ 3) (ν : Vertex 4 →₀ ℕ) :
      (∑ j : Fin 19, c j *
        ((if m = j.1 + 1 then P₁.coeff ν else 0) + (if m = j.1 then P₀.coeff ν else 0))) =
      (if m = 0 then c 0 * P₀.coeff ν
       else if m = 1 then c 0 * P₁.coeff ν + c 1 * P₀.coeff ν
       else if m = 2 then c 1 * P₁.coeff ν + c 2 * P₀.coeff ν
       else c 2 * P₁.coeff ν + c 3 * P₀.coeff ν) := by
    have hsum_split :
        (∑ j : Fin 19, c j *
          ((if m = j.1 + 1 then P₁.coeff ν else 0) + (if m = j.1 then P₀.coeff ν else 0))) =
        (∑ j : Fin 19, if m = j.1 + 1 then c j * P₁.coeff ν else 0) +
        (∑ j : Fin 19, if m = j.1 then c j * P₀.coeff ν else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsum_split]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl
    · have h1 : (∑ j : Fin 19, if (0 : ℕ) = j.1 + 1 then c j * P₁.coeff ν else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
      have h2 : (∑ j : Fin 19, if (0 : ℕ) = j.1 then c j * P₀.coeff ν else 0) = c 0 * P₀.coeff ν := by
        rw [Finset.sum_eq_single (0 : Fin 19)]
        · simp
        · intro j _ hne; exact ite_eq_right (fun h ↦ hne (Fin.ext h.symm))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [h1, h2]; simp
    · have h1 : (∑ j : Fin 19, if (1 : ℕ) = j.1 + 1 then c j * P₁.coeff ν else 0) = c 0 * P₁.coeff ν := by
        rw [Finset.sum_eq_single (0 : Fin 19)]
        · simp
        · intro j _ hne; exact ite_eq_right (fun h ↦ hne (Fin.ext (by omega)))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h2 : (∑ j : Fin 19, if (1 : ℕ) = j.1 then c j * P₀.coeff ν else 0) = c 1 * P₀.coeff ν := by
        rw [Finset.sum_eq_single (1 : Fin 19)]
        · simp
        · intro j _ hne; exact ite_eq_right (fun h ↦ hne (Fin.ext (by omega)))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [h1, h2]; simp
    · have h1 : (∑ j : Fin 19, if (2 : ℕ) = j.1 + 1 then c j * P₁.coeff ν else 0) = c 1 * P₁.coeff ν := by
        rw [Finset.sum_eq_single (1 : Fin 19)]
        · simp
        · intro j _ hne; exact ite_eq_right (fun h ↦ hne (Fin.ext (by omega)))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h2 : (∑ j : Fin 19, if (2 : ℕ) = j.1 then c j * P₀.coeff ν else 0) = c 2 * P₀.coeff ν := by
        rw [Finset.sum_eq_single (2 : Fin 19)]
        · simp
        · intro j _ hne; exact ite_eq_right (fun h ↦ hne (Fin.ext (by omega)))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [h1, h2]; simp
    · have h1 : (∑ j : Fin 19, if (3 : ℕ) = j.1 + 1 then c j * P₁.coeff ν else 0) = c 2 * P₁.coeff ν := by
        rw [Finset.sum_eq_single (2 : Fin 19)]
        · simp
        · intro j _ hne; exact ite_eq_right (fun h ↦ hne (Fin.ext (by omega)))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h2 : (∑ j : Fin 19, if (3 : ℕ) = j.1 then c j * P₀.coeff ν else 0) = c 3 * P₀.coeff ν := by
        rw [Finset.sum_eq_single (3 : Fin 19)]
        · simp
        · intro j _ hne; exact ite_eq_right (fun h ↦ hne (Fin.ext (by omega)))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [h1, h2]; simp
  have hcoeff_high_zero {F : MvPolynomial (Vertex 4) K}
      (hFt : F.degreeOf top4V = 0) (hFma : ∀ v, F.degreeOf v ≤ 1)
      (ν : Vertex 4 →₀ ℕ) (hgt : ¬ ν.sum (fun _ e ↦ e) ≤ 15) : F.coeff ν = 0 := by
    by_contra hne
    exact hgt (sum_le_15_of_ma_off_top hFt hFma (MvPolynomial.mem_support_iff.mpr hne))
  have hcoeff_u0_pos_zero {F : MvPolynomial (Vertex 4) K} (hFu : F.degreeOf u₀ = 0)
      (ν : Vertex 4 →₀ ℕ) (hpos : ν u₀ ≠ 0) : F.coeff ν = 0 := by
    by_contra hne
    have hle := (MvPolynomial.le_degreeOf_of_mem_support u₀ (MvPolynomial.mem_support_iff.mpr hne)).trans_eq hFu
    omega
  have heq0 : C (c 0) * P₀ = 0 := by
    refine MvPolynomial.ext _ _ fun ν ↦ ?_
    rw [coeff_C_mul, show (0 : MvPolynomial (Vertex 4) K).coeff ν = 0 from rfl]
    by_cases hν0 : ν u₀ = 0
    · by_cases hdeg : ν.sum (fun _ e ↦ e) ≤ 15
      · have h := hF19_slice 0 (by omega) ν hν0 hdeg
        rw [hF19_expand 0 ν hν0, hsum_j 0 (by omega) ν] at h
        simp only [OfNat.zero_ne_ofNat, ↓reduceIte, add_zero, zero_sub, neg_eq_zero,
          show ((0 : ℕ) = 1) ↔ False by decide, ite_false, zero_add] at h
        exact h
      · rw [hcoeff_high_zero hP₀_top hP₀_ma ν hdeg, mul_zero]
    · rw [hcoeff_u0_pos_zero hP₀_u₀ ν hν0, mul_zero]
  have heq1 : R₀ = C (c 0) * P₁ + C (c 1) * P₀ := by
    refine MvPolynomial.ext _ _ fun ν ↦ ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul]
    by_cases hν0 : ν u₀ = 0
    · by_cases hdeg : ν.sum (fun _ e ↦ e) ≤ 15
      · have h := hF19_slice 1 (by omega) ν hν0 hdeg
        rw [hF19_expand 1 ν hν0, hsum_j 1 (by omega) ν] at h
        simp only [↓reduceIte, OfNat.one_ne_ofNat, add_zero, one_ne_zero] at h
        exact sub_eq_zero.mp h
      · rw [hcoeff_high_zero hR₀_top hR₀_ma ν hdeg, hcoeff_high_zero hP₁_top hP₁_ma ν hdeg,
          hcoeff_high_zero hP₀_top hP₀_ma ν hdeg]; ring
    · rw [hcoeff_u0_pos_zero hR₀_u₀ ν hν0, hcoeff_u0_pos_zero hP₁_u₀ ν hν0,
        hcoeff_u0_pos_zero hP₀_u₀ ν hν0]; ring
  have heq2 : R₁ = C (c 1) * P₁ + C (c 2) * P₀ := by
    refine MvPolynomial.ext _ _ fun ν ↦ ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul]
    by_cases hν0 : ν u₀ = 0
    · by_cases hdeg : ν.sum (fun _ e ↦ e) ≤ 15
      · have h := hF19_slice 2 (by omega) ν hν0 hdeg
        rw [hF19_expand 2 ν hν0, hsum_j 2 (by omega) ν] at h
        simp only [OfNat.ofNat_ne_one, ↓reduceIte, zero_add, OfNat.ofNat_ne_zero] at h
        exact sub_eq_zero.mp h
      · rw [hcoeff_high_zero hR₁_top hR₁_ma ν hdeg, hcoeff_high_zero hP₁_top hP₁_ma ν hdeg,
          hcoeff_high_zero hP₀_top hP₀_ma ν hdeg]; ring
    · rw [hcoeff_u0_pos_zero hR₁_u₀ ν hν0, hcoeff_u0_pos_zero hP₁_u₀ ν hν0,
        hcoeff_u0_pos_zero hP₀_u₀ ν hν0]; ring
  have heq3 : C (c 2) * P₁ + C (c 3) * P₀ = 0 := by
    refine MvPolynomial.ext _ _ fun ν ↦ ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul,
      show (0 : MvPolynomial (Vertex 4) K).coeff ν = 0 from rfl]
    by_cases hν0 : ν u₀ = 0
    · by_cases hdeg : ν.sum (fun _ e ↦ e) ≤ 15
      · have h := hF19_slice 3 (by omega) ν hν0 hdeg
        rw [hF19_expand 3 ν hν0, hsum_j 3 (by omega) ν] at h
        simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_sub,
          OfNat.ofNat_ne_zero, neg_eq_zero] at h
        exact h
      · rw [hcoeff_high_zero hP₁_top hP₁_ma ν hdeg, hcoeff_high_zero hP₀_top hP₀_ma ν hdeg]; ring
    · rw [hcoeff_u0_pos_zero hP₁_u₀ ν hν0, hcoeff_u0_pos_zero hP₀_u₀ ν hν0]; ring
  -- Step 4: Produce `(p, r)` supported ONLY in `{u₀}` with `p ≠ 0` and `p * Rs = r * Ps`!
  have hrel_pr : ∃ p r : MvPolynomial (Vertex 4) K,
      p ≠ 0 ∧ p.degreeOf bot4V = 0 ∧ r.degreeOf bot4V = 0 ∧ p * Rs = r * Ps := by
    have hX_bot : (X u₀ : MvPolynomial (Vertex 4) K).degreeOf bot4V = 0 :=
      MvPolynomial.degreeOf_X_of_ne hu₀_bot.symm
    have hlin_bot (α β : K) : (C α + C β * X u₀ : MvPolynomial (Vertex 4) K).degreeOf bot4V = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
      · rw [degreeOf_C]
      · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, hX_bot])
    by_cases hP₀ : P₀ = 0
    · refine ⟨X u₀, C (c 0) + C (c 1) * X u₀, MvPolynomial.X_ne_zero u₀, hX_bot, hlin_bot _ _, ?_⟩
      rw [hRs_split, hPs_split, heq1, heq2, hP₀]; ring
    · have hc0 : c 0 = 0 := by
        have := (mul_eq_zero.mp heq0).resolve_right hP₀
        exact C_eq_zero.mp this
      by_cases hc2 : c 2 = 0
      · refine ⟨1, C (c 1), one_ne_zero, by rw [← C_1, degreeOf_C], degreeOf_C _ _, ?_⟩
        rw [hRs_split, hPs_split, heq1, heq2, hc0, hc2, map_zero]; ring
      · refine ⟨C (c 2) + C (-c 3) * X u₀,
          C (c 1 * c 2) + C (c 2 ^ 2 - c 1 * c 3) * X u₀, ?_, hlin_bot _ _, hlin_bot _ _, ?_⟩
        · intro h0
          have hc0' := congrArg (fun q : MvPolynomial (Vertex 4) K ↦ q.coeff 0) h0
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, ite_eq_left rfl, coeff_C_mul,
            coeff_X, show (0 : MvPolynomial (Vertex 4) K).coeff 0 = 0 from rfl] at hc0'
          have hne0 : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single u₀ 1 := fun h ↦ by
            have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f u₀) h; simp at this
          rw [ite_eq_right hne0.symm, mul_zero, add_zero] at hc0'
          exact hc2 hc0'
        · rw [hRs_split, hPs_split, heq1, heq2, hc0, map_zero]
          simp only [map_neg, map_mul, map_sub, map_pow]
          linear_combination -C (c 2) * X u₀ ^ 2 * heq3
  -- Step 5: Shift back by `-U` and kill `botTopDisc R`!
  obtain ⟨p, r, hp_ne, hp_bot, hr_bot, hpr⟩ := hrel_pr
  set p' := shiftPolyBT (-U) p
  set r' := shiftPolyBT (-U) r
  have hsh_inv (F : MvPolynomial (Vertex 4) K) : shiftPolyBT (-U) (shiftPolyBT U F) = F := by
    refine MvPolynomial.funext fun w ↦ ?_
    rw [eval_shiftPolyBT, eval_shiftPolyBT]
    exact congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun v ↦ by simp)
  have hsh_mul (A B : MvPolynomial (Vertex 4) K) :
      shiftPolyBT (-U) (A * B) = shiftPolyBT (-U) A * shiftPolyBT (-U) B := by
    refine MvPolynomial.funext fun w ↦ ?_
    simp only [map_mul, eval_shiftPolyBT]
  have hpr' : p' * Q₀ = r' * P := by
    have h1 := congrArg (shiftPolyBT (-U)) hpr
    rw [hsh_mul, hsh_mul, hsh_inv Q₀, hsh_inv P] at h1
    exact h1
  have hp'_ne : p' ≠ 0 := shiftPolyBT_ne_zero (-U) hp_ne
  have hp'_bot : p'.degreeOf bot4V = 0 := degreeOf_shiftPolyBT_eq_zero (-U) hp_bot
  have hr'_bot : r'.degreeOf bot4V = 0 := degreeOf_shiftPolyBT_eq_zero (-U) hr_bot
  have hpderiv_bot_zero {F : MvPolynomial (Vertex 4) K} (hF : F.degreeOf bot4V = 0) :
      pderiv bot4V F = 0 := by
    refine MvPolynomial.ext _ _ fun μ ↦ ?_
    rw [coeff_pderiv, show (0 : MvPolynomial (Vertex 4) K).coeff μ = 0 from rfl]
    by_contra hne
    have hcz : F.coeff (μ + Finsupp.single bot4V 1) ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul])
    have hdeg := (MvPolynomial.le_degreeOf_of_mem_support bot4V (MvPolynomial.mem_support_iff.mpr hcz)).trans_eq hF
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hdeg
    omega
  have hkill_mul_eq {A B : MvPolynomial (Vertex 4) K} (hA : A.degreeOf bot4V = 0) :
      killVarBT bot4V (A * B) = A * killVarBT bot4V B := by
    refine MvPolynomial.funext fun w ↦ ?_
    rw [eval_killVarBT, map_mul, map_mul, eval_killVarBT]
    congr 1
    rw [A.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    have hne : v ≠ bot4V := fun heq ↦ by
      subst heq
      have hle := (MvPolynomial.le_degreeOf_of_mem_support bot4V hμ).trans_eq hA
      exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
    rw [update_of_ne hne]
  have hC0 : p' * botTopC00 R = r' * botTopC01 R := by
    have h1 := congrArg (killVarBT bot4V) hpr'
    rw [hkill_mul_eq hp'_bot, hkill_mul_eq hr'_bot] at h1
    exact h1
  have hC1 : p' * botTopC10 R = r' * botTopC11 R := by
    have h1 := congrArg (pderiv bot4V) hpr'
    rw [Derivation.leibniz, Derivation.leibniz, hpderiv_bot_zero hp'_bot, hpderiv_bot_zero hr'_bot,
      smul_zero, smul_zero, add_zero, add_zero, smul_eq_mul, smul_eq_mul] at h1
    exact h1
  have hdisc0 : p' * botTopDisc R = 0 := by
    unfold botTopDisc
    linear_combination botTopC11 R * hC0 - botTopC01 R * hC1
  exact botTopDisc_ne_zero hCR ((mul_eq_zero.mp hdisc0).resolve_left hp'_ne)

/-! ### Section 3: `Tg = {0, 2}` Surjectivity, `R0_02` Right Inverse, & Automatic `L ∘ τ₃ ≠ 0` -/

/-- `g`-vector with support `{0, 2}`: `g02 g₀ g₂ = ![g₀, 0, g₂, 0]`. -/
def g02 (g₀ g₂ : K) : Fin 4 → K := ![g₀, 0, g₂, 0]

private theorem sum_w2_single_eq_zero_02 {a : Fin 6 → K} {m : Fin 5} {u₅ : Vertex 5}
    (h : ∀ r : Fin 6, (Fin.insertNth m false (w2V r) : Vertex 5) ≠ u₅) :
    ∑ r : Fin 6, a r * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (w2V r)) = 0 :=
  Finset.sum_eq_zero fun r _ ↦ by rw [Pi.single_eq_of_ne (h r), mul_zero]

private theorem sum_w2_single_eq_single_02 {a : Fin 6 → K} {m : Fin 5} {u₅ : Vertex 5} (r₀ : Fin 6)
    (heq : (Fin.insertNth m false (w2V r₀) : Vertex 5) = u₅)
    (hne : ∀ r : Fin 6, r ≠ r₀ → (Fin.insertNth m false (w2V r) : Vertex 5) ≠ u₅) :
    ∑ r : Fin 6, a r * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (w2V r)) = a r₀ := by
  rw [Finset.sum_eq_single r₀]
  · rw [heq, Pi.single_eq_same, mul_one]
  · intro r _ hr; rw [Pi.single_eq_of_ne (hne r hr), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ r₀) hnot

private theorem sum_w3_single_eq_zero_02 {g₀ g₂ : K} {m : Fin 5} {u₅ : Vertex 5}
    (h : (Fin.insertNth m false (lagW3 0) : Vertex 5) ≠ u₅ ∧
         (Fin.insertNth m false (lagW3 2) : Vertex 5) ≠ u₅) :
    ∑ p : Fin 4, g02 g₀ g₂ p * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (lagW3 p)) = 0 := by
  rw [Fin.sum_univ_four]
  simp only [g02, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_mul, add_zero, Pi.single_eq_of_ne h.1, Pi.single_eq_of_ne h.2, mul_zero]

private theorem sum_w3_single_eq_single_02 {g : Fin 4 → K} {m : Fin 5} {u₅ : Vertex 5} (p₀ : Fin 4)
    (heq : (Fin.insertNth m false (lagW3 p₀) : Vertex 5) = u₅)
    (hne : ∀ p : Fin 4, p ≠ p₀ → (Fin.insertNth m false (lagW3 p) : Vertex 5) ≠ u₅) :
    ∑ p : Fin 4, g p * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (lagW3 p)) = g p₀ := by
  rw [Finset.sum_eq_single p₀]
  · rw [heq, Pi.single_eq_same, mul_one]
  · intro p _ hp; rw [Pi.single_eq_of_ne (hne p hp), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ p₀) hnot

private theorem tauUp_lt4_single_false_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {i : Fin 5} {u₅ : Vertex 5} (hu : u₅ i = false) {v : Vertex 4}
    (hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4) :
    tauUp R b (Pi.single u₅ (1 : K)) i v = 0 := by
  simp only [tauUp, hlt, ↓reduceIte]
  have hne : (Fin.insertNth i true v : Vertex 5) ≠ u₅ := fun h ↦ by
    have hi := congrFun h i; simp [hu] at hi
  exact Pi.single_eq_of_ne hne 1

private theorem tauUp_lt4_single_true_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {i : Fin 5} {u₅ : Vertex 5} (hu : u₅ i = true) (_hwt : Cube.weight u₅ < 4) {v : Vertex 4}
    (hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4) :
    tauUp R b (Pi.single u₅ (1 : K)) i v =
      (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) v := by
  simp only [tauUp, hlt, ↓reduceIte]
  by_cases hv : v = Fin.removeNth i u₅
  · subst hv
    have heq : Fin.insertNth i true (Fin.removeNth i u₅) = u₅ := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [hu]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [Fin.removeNth]
    rw [heq, Pi.single_eq_same, Pi.single_eq_same]
  · have hne : (Fin.insertNth i true v : Vertex 5) ≠ u₅ := fun h ↦
      hv (by have := congrArg (Fin.removeNth i) h; simpa using this)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hv]

private theorem v4_ge4_cases_02 (i : Fin 5) (v : Vertex 4)
    (hge : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4) (htop : v ≠ top4V) :
    ∃ q : Fin 4, v = lagW3 q := by
  revert i v hge htop; decide

/-- Explicit right inverse of `tauUp R b · 0` off `top4V` when `g = g02 g₀ g₂`, `g₀ ≠ 0`. -/
def R0_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (g₀ : K) (w : Vertex 4 → K) :
    Vertex 5 → K :=
  let η₀ : Vertex 5 → K := fun u₅ ↦
    if u₅ 0 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 0 u₅) else 0
  η₀ +
    ((w (lagW3 0) - tauUp R b η₀ 0 (lagW3 0)) / g₀) • Pi.single ![false, false, true, true, true] 1 +
    ((w (lagW3 1) - tauUp R b η₀ 0 (lagW3 1)) / g₀) • Pi.single ![false, true, false, true, true] 1 +
    ((w (lagW3 2) - tauUp R b η₀ 0 (lagW3 2)) / g₀) • Pi.single ![false, true, true, false, true] 1 +
    ((w (lagW3 3) - tauUp R b η₀ 0 (lagW3 3)) / g₀) • Pi.single ![false, true, true, true, false] 1

/-- `tauUp · 0` is ALWAYS surjective off `top4V` for `g = g02 g₀ g₂`, `g₀ ≠ 0` (via `R0_02`). -/
theorem tauUp_R0_02_eq (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (w : Vertex 4 → K) {v : Vertex 4} (hv : v ≠ top4V) :
    tauUp R b (R0_02 R b g₀ w) 0 v = w v := by
  dsimp only [R0_02]
  set η₀ : Vertex 5 → K := fun u₅ ↦
    if u₅ 0 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 0 u₅) else 0
  rw [tauUp_add_02, tauUp_add_02, tauUp_add_02, tauUp_add_02,
    tauUp_smul_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
  · rw [tauUp_lt4_single_false_02 R b (by decide) hlt,
      tauUp_lt4_single_false_02 R b (by decide) hlt,
      tauUp_lt4_single_false_02 R b (by decide) hlt,
      tauUp_lt4_single_false_02 R b (by decide) hlt]
    simp only [mul_zero, add_zero, tauUp, hlt, ↓reduceIte, η₀, Fin.insertNth_apply_same, true_and,
      Fin.removeNth_insertNth]
  · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt hv
    have hc0 (q : Fin 4) : tauUp R b (Pi.single ![false, false, true, true, true] (1 : K)) 0 (lagW3 q) =
        if q = 0 then g₀ else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]; simp [g02]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    have hc1 (q : Fin 4) : tauUp R b (Pi.single ![false, true, false, true, true] (1 : K)) 0 (lagW3 q) =
        if q = 1 then g₀ else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]; simp [g02]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    have hc2 (q : Fin 4) : tauUp R b (Pi.single ![false, true, true, false, true] (1 : K)) 0 (lagW3 q) =
        if q = 2 then g₀ else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]; simp [g02]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    have hc3 (q : Fin 4) : tauUp R b (Pi.single ![false, true, true, true, false] (1 : K)) 0 (lagW3 q) =
        if q = 3 then g₀ else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]; simp [g02]
    rw [hc0 q, hc1 q, hc2 q, hc3 q]
    fin_cases q <;> simp <;> field_simp [hg0] <;> ring

theorem surj_tau0_g02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp R b η 0 v = w v :=
  fun w ↦ ⟨R0_02 R b g₀ w, fun _ hv ↦ tauUp_R0_02_eq R b a hg0 hW23 w hv⟩

/-- `tauUp · 1` is surjective off `top4V` whenever `g₀ ≠ 0 ∧ a 0 ≠ 0`. -/
theorem surj_tau1_g02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (ha0 : a 0 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp R b η 1 v = w v := by
  intro w
  let η₀ : Vertex 5 → K := fun u₅ ↦
    if u₅ 1 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 1 u₅) else 0
  let y1 : K := (w (lagW3 1) - tauUp R b η₀ 1 (lagW3 1)) / a 0
  let y2 : K := (w (lagW3 2) - tauUp R b η₀ 1 (lagW3 2)) / a 0
  let y3 : K := (w (lagW3 3) - tauUp R b η₀ 1 (lagW3 3)) / a 0
  let y0 : K := (w (lagW3 0) - tauUp R b η₀ 1 (lagW3 0) - a 0 * y1 - a 1 * y2 - a 2 * y3) / g₀
  let η : Vertex 5 → K :=
    η₀ + y0 • Pi.single ![false, false, true, true, true] 1 +
      y1 • Pi.single ![false, false, false, true, true] 1 +
      y2 • Pi.single ![false, false, true, false, true] 1 +
      y3 • Pi.single ![false, false, true, true, false] 1
  refine ⟨η, fun v hv ↦ ?_⟩
  dsimp only [η]
  rw [tauUp_add_02, tauUp_add_02, tauUp_add_02, tauUp_add_02,
    tauUp_smul_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true v : Vertex 5) < 4
  · rw [tauUp_lt4_single_false_02 R b (by decide) hlt,
      tauUp_lt4_single_false_02 R b (by decide) hlt,
      tauUp_lt4_single_false_02 R b (by decide) hlt,
      tauUp_lt4_single_false_02 R b (by decide) hlt]
    simp only [mul_zero, add_zero, tauUp, hlt, ↓reduceIte, η₀, Fin.insertNth_apply_same, true_and,
      Fin.removeNth_insertNth]
  · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 1 v hlt hv
    have hc0 (q : Fin 4) : tauUp R b (Pi.single ![false, false, true, true, true] (1 : K)) 1 (lagW3 q) =
        if q = 0 then g₀ else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]; simp [g02]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    have hc1 (q : Fin 4) : tauUp R b (Pi.single ![false, false, false, true, true] (1 : K)) 1 (lagW3 q) =
        if q = 0 ∨ q = 1 then a 0 else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_single_02 0 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_single_02 0 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    have hc2 (q : Fin 4) : tauUp R b (Pi.single ![false, false, true, false, true] (1 : K)) 1 (lagW3 q) =
        if q = 0 then a 1 else if q = 2 then a 0 else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_single_02 0 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    have hc3 (q : Fin 4) : tauUp R b (Pi.single ![false, false, true, true, false] (1 : K)) 1 (lagW3 q) =
        if q = 0 then a 2 else if q = 3 then a 0 else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_single_02 2 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_single_02 0 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    rw [hc0 q, hc1 q, hc2 q, hc3 q]
    fin_cases q <;> dsimp [y0, y1, y2, y3] <;> field_simp [hg0, ha0] <;> ring

/-- `tauUp · 2` is surjective off `top4V` whenever `g₂ ≠ 0 ∧ a 3 ≠ 0`. -/
theorem surj_tau2_g02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg2 : g₂ ≠ 0) (ha3 : a 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp R b η 2 v = w v := by
  intro w
  let η₀ : Vertex 5 → K := fun u₅ ↦
    if u₅ 2 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 2 u₅) else 0
  let y0 : K := (w (lagW3 0) - tauUp R b η₀ 2 (lagW3 0)) / a 3
  let y1 : K := (w (lagW3 1) - tauUp R b η₀ 2 (lagW3 1)) / a 3
  let y2 : K := (w (lagW3 2) - tauUp R b η₀ 2 (lagW3 2) - a 1 * y0 - a 3 * y1) / g₂
  let y3 : K := (w (lagW3 3) - tauUp R b η₀ 2 (lagW3 3)) / g₂
  let η : Vertex 5 → K :=
    η₀ + y0 • Pi.single ![false, true, false, false, true] 1 +
      y1 • Pi.single ![true, false, false, false, true] 1 +
      y2 • Pi.single ![true, true, false, false, true] 1 +
      y3 • Pi.single ![true, true, false, true, false] 1
  refine ⟨η, fun v hv ↦ ?_⟩
  dsimp only [η]
  rw [tauUp_add_02, tauUp_add_02, tauUp_add_02, tauUp_add_02,
    tauUp_smul_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
  · rw [tauUp_lt4_single_false_02 R b (by decide) hlt,
      tauUp_lt4_single_false_02 R b (by decide) hlt,
      tauUp_lt4_single_false_02 R b (by decide) hlt,
      tauUp_lt4_single_false_02 R b (by decide) hlt]
    simp only [mul_zero, add_zero, tauUp, hlt, ↓reduceIte, η₀, Fin.insertNth_apply_same, true_and,
      Fin.removeNth_insertNth]
  · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt hv
    have hc0 (q : Fin 4) : tauUp R b (Pi.single ![false, true, false, false, true] (1 : K)) 2 (lagW3 q) =
        if q = 0 then a 3 else if q = 2 then a 1 else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    have hc1 (q : Fin 4) : tauUp R b (Pi.single ![true, false, false, false, true] (1 : K)) 2 (lagW3 q) =
        if q = 1 ∨ q = 2 then a 3 else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    have hc2 (q : Fin 4) : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 2 (lagW3 q) =
        if q = 2 then g₂ else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    have hc3 (q : Fin 4) : tauUp R b (Pi.single ![true, true, false, true, false] (1 : K)) 2 (lagW3 q) =
        if q = 3 then g₂ else 0 := by
      rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02]
    rw [hc0 q, hc1 q, hc2 q, hc3 q]
    fin_cases q <;> dsimp [y0, y1, y2, y3] <;> field_simp [hg2, ha3] <;> ring

/-- `tauUp · 3` is surjective off `top4V` whenever `g₂ ≠ 0` and `a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0`. -/
theorem surj_tau3_g02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg2 : g₂ ≠ 0)
    (ha245 : a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp R b η 3 v = w v := by
  intro w
  let η₀ : Vertex 5 → K := fun u₅ ↦
    if u₅ 3 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 3 u₅) else 0
  have hc0 (q : Fin 4) : tauUp R b (Pi.single ![false, true, true, false, true] (1 : K)) 3 (lagW3 q) =
      if q = 0 then g₂ else 0 := by
    rw [hW23]; fin_cases q
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02]
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
  have hc1 (q : Fin 4) : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 3 (lagW3 q) =
      if q = 1 then g₂ else 0 := by
    rw [hW23]; fin_cases q
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02]
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
  have hc2 (q : Fin 4) : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 3 (lagW3 q) =
      if q = 2 then g₂ else 0 := by
    rw [hW23]; fin_cases q
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02]
    · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
  -- Helper: given any `u3` with `u3 3 = false` and `tau_3(u3)(lagW3 3) = d ≠ 0`, finish surjectivity!
  have finish_of_u3 (u3 : Vertex 5) (hu3 : u3 3 = false) (d : K) (hd : d ≠ 0)
      (hu3_3 : tauUp R b (Pi.single u3 (1 : K)) 3 (lagW3 3) = d) :
      ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp R b η 3 v = w v := by
    let y3 : K := (w (lagW3 3) - tauUp R b η₀ 3 (lagW3 3)) / d
    let η₁ : Vertex 5 → K := η₀ + y3 • Pi.single u3 1
    let y0 : K := (w (lagW3 0) - tauUp R b η₁ 3 (lagW3 0)) / g₂
    let y1 : K := (w (lagW3 1) - tauUp R b η₁ 3 (lagW3 1)) / g₂
    let y2 : K := (w (lagW3 2) - tauUp R b η₁ 3 (lagW3 2)) / g₂
    let η : Vertex 5 → K :=
      η₁ + y0 • Pi.single ![false, true, true, false, true] 1 +
        y1 • Pi.single ![true, false, true, false, true] 1 +
        y2 • Pi.single ![true, true, false, false, true] 1
    refine ⟨η, fun v hv ↦ ?_⟩
    dsimp only [η]
    rw [tauUp_add_02, tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_false_02 R b (by decide) hlt,
        tauUp_lt4_single_false_02 R b (by decide) hlt,
        tauUp_lt4_single_false_02 R b (by decide) hlt]
      dsimp only [η₁]
      rw [tauUp_add_02, tauUp_smul_02]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        tauUp_lt4_single_false_02 R b hu3 hlt, mul_zero, add_zero]
      unfold tauUp
      rw [ite_eq_left hlt]
      dsimp only [η₀]
      rw [ite_eq_left ⟨Fin.insertNth_apply_same _ _ _, hlt⟩, Fin.removeNth_insertNth]
    · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt hv
      rw [hc0 q, hc1 q, hc2 q]
      fin_cases q
      · dsimp [y0]; field_simp [hg2]; ring
      · dsimp [y1]; field_simp [hg2]; ring
      · dsimp [y2]; field_simp [hg2]; ring
      · dsimp only
        rw [ite_eq_right (by decide : (⟨3, by decide⟩ : Fin 4) ≠ 0),
          ite_eq_right (by decide : (⟨3, by decide⟩ : Fin 4) ≠ 1),
          ite_eq_right (by decide : (⟨3, by decide⟩ : Fin 4) ≠ 2)]
        simp only [mul_zero, add_zero]
        dsimp only [η₁]
        rw [tauUp_add_02, tauUp_smul_02]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change tauUp R b η₀ 3 (lagW3 3) + y3 * tauUp R b (Pi.single u3 1) 3 (lagW3 3) = w (lagW3 3)
        rw [hu3_3]
        dsimp only [y3]; field_simp [hd]; ring
  rcases ha245 with ha2 | ha4 | ha5
  · exact finish_of_u3 ![false, true, true, false, false] (by decide) (a 2) ha2 (by
      rw [hW23, sum_w2_single_eq_single_02 2 (by decide) (by decide),
        sum_w3_single_eq_zero_02 (by decide), add_zero])
  · exact finish_of_u3 ![true, false, true, false, false] (by decide) (a 4) ha4 (by
      rw [hW23, sum_w2_single_eq_single_02 4 (by decide) (by decide),
        sum_w3_single_eq_zero_02 (by decide), add_zero])
  · exact finish_of_u3 ![true, true, false, false, false] (by decide) (a 5) ha5 (by
      rw [hW23, sum_w2_single_eq_single_02 5 (by decide) (by decide),
        sum_w3_single_eq_zero_02 (by decide), add_zero])

/-- Standard layered setup (`hreg, hU, hAU, hBU`) at `(x₀, x₁, x₂, x₃)` with `α ≠ 0, allDegA ≠ 0`. -/
theorem s2_layered_setup_02 {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    (∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0) ∧
    (∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i = layU Q x₀ x₁ x₂ x₃) ∧
    eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 ∧
    eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  have hlow4 (m : Fin 5) : lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      have hw4 : Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 :=
        (show ∀ j : Fin 5, Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 from by decide) m
      simp [lower4, ext0, hw4, topProfile_top4V]
    · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]; simp
  have hA_lay : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) = eval x (allDegA Q) := by
    rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1
  have hB_lay : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q) = eval x (allDegB Q) := by
    rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
    exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).2
  have hreg : ∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    intro m; rw [hlow4 m, hA_lay]; exact hN
  have hlow : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m; unfold lowVal
    rw [hlow4 m, hA_lay, hB_lay]
    have hN' := hN; rw [eval_allDegA_02] at hN' ⊢; rw [eval_allDegB_02]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    show _ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q)
    rw [div_eq_div_iff hN' hα]; linear_combination (-1 : K) * hd
  have hU : ∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    intro i; funext v; unfold upLimB; rw [hlow]
    by_cases hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4
    · rw [dite_eq_left hlt]
      have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 :=
        weight_insertNth_true_02 i v
      have hle : Cube.weight v ≤ 2 := by omega
      unfold layU topProfile layB w3PerturbInit
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 by omega) with
        h0 | h1 | h2
      · simp [hwt, h0]
      · simp [hwt, h1]
      · simp [hwt, h2]
    · rw [dite_eq_right hlt]
      have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 :=
        weight_insertNth_true_02 i v
      by_cases h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4
      · rw [ite_eq_left h4]; unfold layU topProfile
        have h3 : Cube.weight v = 3 := by omega
        simp [h3, φ, x]
      · rw [ite_eq_right h4]; unfold layU topProfile
        have h4v : Cube.weight v = 4 := by
          have := Cube.CountingCompletion.weight_le v; omega
        simp [h4v]
  have hA_lay' (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (pderiv top4V Q) =
      eval ![a, b, c, t] (allDegA Q) := by
    rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).1
  have hB_lay' (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (killVarBT top4V Q) =
      eval ![a, b, c, t] (allDegB Q) := by
    rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
    exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).2
  have hmid : midTriple x = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hαm : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hα
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαm
    rw [hA1, map_zero] at h
    unfold layU; rw [hA_lay']
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαm
    rw [hB1, map_zero] at h
    unfold layU; rw [hB_lay']
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  exact ⟨hreg, hU, hAU, hBU⟩

/-- **Automatic `L ∘ tau_3 ≠ 0` Theorem on `Tg = {0, 2}`:**
for ANY `s ≠ 0` with `g₀ ≠ 0, g₂ ≠ 0`, `L = homogPartBT a (shiftPolyBT U (pderiv top4V R))` CANNOT
vanish identically on the image of `tau_3`, because `H₁ = homogPartBT 1 (shiftPolyBT U (topAt x4 R))`
has `H₁(tau_3(e_{01101})) = g₂ * (-α g₀ s) ≠ 0`, forcing `pull 3 L ≠ 0` by the `(0, 3)` cross identity! -/
theorem exists_eval_tau3_L_ne_zero_of_g02 [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hCR : AllDegCandidate R)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V R) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal R b) i = U)
    (hAU : eval U (pderiv top4V R) = 0) (hBU : eval U (killVarBT top4V R) = 0)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hgrad0 : eval U (pderiv (lagW3 0) R) ≠ 0) :
    let Ps := shiftPolyBT U (pderiv top4V R)
    let ord := @Nat.find _ (Classical.decPred _)
      (exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_02 hCR)))
    ∃ η₀ : Vertex 5 → K, eval (tauUp R b η₀ 3) (homogPartBT ord Ps) ≠ 0 := by
  classical
  intro Ps ord
  set L := homogPartBT ord Ps
  have hP_ne : pderiv top4V R ≠ 0 := pderiv_top4V_ne_zero_02 hCR
  have hPs_ne : Ps ≠ 0 := shiftPolyBT_ne_zero U hP_ne
  have hL_ne : L ≠ 0 := @Nat.find_spec _ (Classical.decPred _) (exists_homogPartBT_ne_zero hPs_ne)
  have hPmin : ∀ k < ord, homogPartBT k Ps = 0 := fun k hk ↦ by
    by_contra hne; exact @Nat.find_min _ (Classical.decPred _) (exists_homogPartBT_ne_zero hPs_ne) _ hk hne
  have hP_top : (pderiv top4V R).degreeOf top4V = 0 := by
    have h1 := pderiv_degreeOf_self_le_02 top4V R; have h2 := hCR.multiAffine top4V; omega
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le ord top4V Ps).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U hP_top))
  -- Define `F := topAt (U top4V) R = killVarBT top4V R + C (U top4V) * pderiv top4V R`
  set F : MvPolynomial (Vertex 4) K := topAt (U top4V) R
  set Fs : MvPolynomial (Vertex 4) K := shiftPolyBT U F
  set H₁ : MvPolynomial (Vertex 4) K := homogPartBT 1 Fs
  have hFs0 : homogPartBT 0 Fs = 0 :=
    homogPart_zero_shift_eq_zero F U (by
      simp only [F, topAt, map_add, map_mul, eval_C, hBU, hAU, mul_zero, add_zero])
  have hFmin : ∀ m < 1, homogPartBT m Fs = 0 := fun m hm ↦ by
    have : m = 0 := by omega
    subst this; exact hFs0
  -- Evaluate `H₁` on `tauUp R b (Pi.single ![false, true, true, false, true] 1) 3 = g₂ • Pi.single (lagW3 0) 1`!
  let η₃ : Vertex 5 → K := Pi.single ![false, true, true, false, true] 1
  have htau3_η₃ : tauUp R b η₃ 3 = g₂ • Pi.single (lagW3 0) 1 := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
      have hne : v ≠ lagW3 0 := by
        intro heq; subst heq
        exact absurd hlt (by decide)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top, Pi.single_eq_of_ne (by decide), mul_zero]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
        rw [hW23]
        fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]
          simp [g02]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide),
            Pi.single_eq_of_ne (by decide)]; ring
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide),
            Pi.single_eq_of_ne (by decide)]; ring
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide),
            Pi.single_eq_of_ne (by decide)]; ring
  have hH1_η₃ : eval (tauUp R b η₃ 3) H₁ ≠ 0 := by
    rw [htau3_η₃]
    have hev_single : eval (g₂ • Pi.single (lagW3 0) (1 : K)) H₁ =
        g₂ * Fs.coeff (Finsupp.single (lagW3 0) 1) := by
      rw [H₁.as_sum, map_sum]
      by_cases hmem : Finsupp.single (lagW3 0) 1 ∈ H₁.support
      · rw [Finset.sum_eq_single (Finsupp.single (lagW3 0) 1)]
        · rw [eval_monomial, Finsupp.prod_single_index (by simp), coeff_homogPartBT,
            ite_eq_left (by simp)]
          simp [mul_comm]
        · intro μ hμ hne
          rw [eval_monomial]
          have hsum1 : μ.sum (fun _ e ↦ e) = 1 := by
            rw [mem_support_iff, coeff_homogPartBT] at hμ
            split_ifs at hμ with h
            · exact h
            · exact absurd rfl hμ
          obtain ⟨v, rfl⟩ : ∃ v : Vertex 4, μ = Finsupp.single v 1 := by
            have hne0 : μ ≠ 0 := fun h0 ↦ by rw [h0] at hsum1; simp at hsum1
            obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne0
            have hvpos : 0 < μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hvle : μ v ≤ 1 := by
              rw [← hsum1, Finsupp.sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
            refine ⟨v, Finsupp.ext fun w ↦ ?_⟩
            by_cases hw : w = v
            · subst hw; rw [Finsupp.single_eq_same]; omega
            · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hw)]
              by_contra hwn
              have hsub : ({v, w} : Finset (Vertex 4)) ⊆ μ.support := by
                intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
                · exact hv
                · rw [Finset.mem_singleton.mp hy]; exact Finsupp.mem_support_iff.mpr hwn
              have h2 := Finset.sum_le_sum_of_subset (f := fun y ↦ μ y) hsub
              rw [Finset.sum_pair (Ne.symm hw)] at h2
              have : μ.sum (fun _ e ↦ e) = ∑ y ∈ μ.support, μ y := rfl
              omega
          have hvne : v ≠ lagW3 0 := fun h ↦ hne (by rw [h])
          rw [Finsupp.prod_single_index (by simp), Pi.smul_apply, Pi.single_eq_of_ne hvne,
            smul_zero, zero_pow one_ne_zero, mul_zero]
        · intro hnot; exact absurd hmem hnot
      · have hcz : Fs.coeff (Finsupp.single (lagW3 0) 1) = 0 := by
          have h0 := MvPolynomial.notMem_support_iff.mp hmem
          rwa [coeff_homogPartBT, ite_eq_left (by simp)] at h0
        rw [hcz, mul_zero]
        refine Finset.sum_eq_zero fun μ hμ ↦ ?_
        rw [eval_monomial]
        have hne : μ ≠ Finsupp.single (lagW3 0) 1 := fun h ↦ hmem (h ▸ hμ)
        have hsum1 : μ.sum (fun _ e ↦ e) = 1 := by
          rw [mem_support_iff, coeff_homogPartBT] at hμ
          split_ifs at hμ with h
          · exact h
          · exact absurd rfl hμ
        obtain ⟨v, rfl⟩ : ∃ v : Vertex 4, μ = Finsupp.single v 1 := by
          have hne0 : μ ≠ 0 := fun h0 ↦ by rw [h0] at hsum1; simp at hsum1
          obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne0
          have hvpos : 0 < μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hvle : μ v ≤ 1 := by
            rw [← hsum1, Finsupp.sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
          refine ⟨v, Finsupp.ext fun w ↦ ?_⟩
          by_cases hw : w = v
          · subst hw; rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hw)]
            by_contra hwn
            have hsub : ({v, w} : Finset (Vertex 4)) ⊆ μ.support := by
              intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
              · exact hv
              · rw [Finset.mem_singleton.mp hy]; exact Finsupp.mem_support_iff.mpr hwn
            have h2 := Finset.sum_le_sum_of_subset (f := fun y ↦ μ y) hsub
            rw [Finset.sum_pair (Ne.symm hw)] at h2
            have : μ.sum (fun _ e ↦ e) = ∑ y ∈ μ.support, μ y := rfl
            omega
        have hvne : v ≠ lagW3 0 := fun h ↦ hne (by rw [h])
        rw [Finsupp.prod_single_index (by simp), Pi.smul_apply, Pi.single_eq_of_ne hvne,
          smul_zero, zero_pow one_ne_zero, mul_zero]
    rw [hev_single]
    -- Show `Fs.coeff (Finsupp.single (lagW3 0) 1) = eval U (pderiv (lagW3 0) R)`!
    have hcoeff_eq : Fs.coeff (Finsupp.single (lagW3 0) 1) = eval U (pderiv (lagW3 0) R) := by
      have hp1 : (pderiv (lagW3 0) Fs).coeff 0 = Fs.coeff (Finsupp.single (lagW3 0) 1) := by
        rw [coeff_pderiv]; simp
      have hp2 : (pderiv (lagW3 0) Fs).coeff 0 = eval 0 (pderiv (lagW3 0) Fs) := by
        conv_rhs => rw [(pderiv (lagW3 0) Fs).as_sum]
        rw [map_sum]
        by_cases h0 : (0 : Vertex 4 →₀ ℕ) ∈ (pderiv (lagW3 0) Fs).support
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro σ _ hne
            rw [eval_monomial]
            obtain ⟨v, hv⟩ : ∃ v, σ v ≠ 0 := by
              by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
            have hz : (σ.prod fun n e ↦ (0 : Vertex 4 → K) n ^ e) = 0 := by
              rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr hv),
                Pi.zero_apply, zero_pow hv, zero_mul]
            rw [hz, mul_zero]
          · intro hnot; exact absurd h0 hnot
        · rw [MvPolynomial.notMem_support_iff.mp h0]
          symm; refine Finset.sum_eq_zero fun σ hσ ↦ ?_
          have hne : σ ≠ 0 := fun h ↦ h0 (h ▸ hσ)
          rw [eval_monomial]
          obtain ⟨v, hv⟩ : ∃ v, σ v ≠ 0 := by
            by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
          have hz : (σ.prod fun n e ↦ (0 : Vertex 4 → K) n ^ e) = 0 := by
            rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr hv),
              Pi.zero_apply, zero_pow hv, zero_mul]
          rw [hz, mul_zero]
      have hp3 : pderiv (lagW3 0) Fs = shiftPolyBT U (pderiv (lagW3 0) F) :=
        pderiv_shiftPolyBT U F (lagW3 0)
      rw [← hp1, hp2, hp3, eval_shiftPolyBT]
      have h0U : (fun v ↦ (0 : Vertex 4 → K) v + U v) = U := by funext v; simp
      rw [h0U]
      have hR_eq : R = killVarBT top4V R + X top4V * pderiv top4V R :=
        eq_killVarBT_add_X_mul_pderiv (hCR.multiAffine top4V)
      have hpR : pderiv (lagW3 0) R = pderiv (lagW3 0) (killVarBT top4V R) +
          X top4V * pderiv (lagW3 0) (pderiv top4V R) := by
        nth_rw 1 [hR_eq]
        rw [map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : lagW3 0 ≠ top4V),
          smul_zero, add_zero, smul_eq_mul]
      have hpF : pderiv (lagW3 0) F = pderiv (lagW3 0) (killVarBT top4V R) +
          C (U top4V) * pderiv (lagW3 0) (pderiv top4V R) := by
        dsimp only [F, topAt]
        rw [map_add, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
      rw [hpF, hpR]; simp
    rw [hcoeff_eq]
    exact mul_ne_zero hg2 hgrad0
  -- Cross identity `(0, 3)` between `H₁` and `L`
  have hcross_03 : ∀ η : Vertex 5 → K,
      eval (tauUp R b η 0) H₁ * eval (tauUp R b η 3) L =
        eval (tauUp R b η 3) H₁ * eval (tauUp R b η 0) L := by
    intro η
    set f : Fin 5 → Vertex 4 → PowerSeries K :=
      fun i ↦ poleUpSer (offPath b η) (offQA R b η) (offQB R b η) i
    have hlim : offLim R b η = lowVal R b := by
      funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd R b m from hreg m)]
    have hf0 (i : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (f i v) = U v := by
      have h := congrFun (coeff_zero_offUpSer R b η i) v
      simpa only [f, hlim, hU i] using h
    have hf1 (i : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (f i v)) = tauUp R b η i := by
      funext v; exact coeff_one_upSer R b hreg η i v
    set df : Fin 5 → Vertex 4 → PowerSeries K := fun i v ↦ f i v - PowerSeries.C (U v)
    have hdf0 (i : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (df i v) = 0 := by
      simp only [df, map_sub, PowerSeries.coeff_C, ite_true, hf0 i v, sub_self]
    have hdf1 (i : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (df i v)) = tauUp R b η i := by
      funext v; simp only [df, map_sub, PowerSeries.coeff_C, one_ne_zero, ite_false, sub_zero]
      exact congrFun (hf1 i) v
    have hcr : eval₂ PowerSeries.C (df 0) Fs * eval₂ PowerSeries.C (df 3) Ps =
        eval₂ PowerSeries.C (df 3) Fs * eval₂ PowerSeries.C (df 0) Ps := by
      have hsh (G : MvPolynomial (Vertex 4) K) (i : Fin 5) :
          eval₂ PowerSeries.C (df i) (shiftPolyBT U G) = eval₂ PowerSeries.C (f i) G :=
        eval₂_PS_shiftPolyBT_sub_02 U (f i) G
      rw [hsh F 0, hsh _ 3, hsh F 3, hsh _ 0]
      have hcross : ∀ a b' : Fin 5, crossPoly4 (polyFn R) a b' = 0 := fun a b' ↦
        crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent a b'
      have hbase := off_series_cross hCR.multiAffine hcross b (fun m hm ↦ absurd hm (hreg m)) η
        (fun m hm ↦ absurd hm (hreg m)) 0 3
      dsimp only [F, topAt]
      simp only [eval₂_add, eval₂_mul, eval₂_C]
      linear_combination hbase
    have h1 := lowestPart_cross_of_minOrder hFmin hPmin (df 0) (df 3) (hdf0 0) (hdf0 3) hcr
    rwa [hdf1 0, hdf1 3] at h1
  -- Pull back to `MvPolynomial (Vertex 5) K` and use integral domain!
  let pull (m : Fin 5) (G : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 5) K :=
    aeval (fun v ↦ ∑ u : Vertex 5, C (tauUp R b (Pi.single u 1) m v) * X u) G
  have hpull_eval (m : Fin 5) (G : MvPolynomial (Vertex 4) K) (η : Vertex 5 → K) :
      eval η (pull m G) = eval (tauUp R b η m) G := by
    induction G using MvPolynomial.induction_on with
    | C c => simp [pull]
    | add p q hp hq => simp only [pull, map_add, hp, hq]
    | mul_X p v ih =>
      simp only [pull, map_mul, aeval_X, eval_X, ih, map_sum, eval_C]
      congr 1
      rw [tauUp_sum_single_02 R b η m, Finset.sum_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  have hpeq : pull 0 H₁ * pull 3 L = pull 3 H₁ * pull 0 L := by
    refine MvPolynomial.funext fun η ↦ ?_
    simp only [map_mul, hpull_eval]; exact hcross_03 η
  have hp3H_ne : pull 3 H₁ ≠ 0 := fun h0 ↦ hH1_η₃ (by
    have := congrArg (MvPolynomial.eval η₃) h0; rwa [map_zero, hpull_eval] at this)
  have hp0L_ne : pull 0 L ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL_ne
    obtain ⟨η₀, hη₀⟩ := surj_tau0_g02 R b a hg0 hW23 w₀
    intro h0
    have hev := congrArg (MvPolynomial.eval η₀) h0
    rw [map_zero, hpull_eval] at hev
    have heq : eval (tauUp R b η₀ 0) L = eval w₀ L := by
      rw [L.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hnt : v ≠ top4V := fun h ↦ by
        subst h
        have hle := (MvPolynomial.le_degreeOf_of_mem_support top4V hμ).trans_eq hL_top
        exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      rw [hη₀ v hnt]
    exact hw₀ (heq.symm.trans hev)
  have hp3L_ne : pull 3 L ≠ 0 := fun h0 ↦
    mul_ne_zero hp3H_ne hp0L_ne (by rw [← hpeq, h0, mul_zero])
  obtain ⟨η₀, hη₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hp3L_ne
  exact ⟨η₀, by rwa [hpull_eval] at hη₀⟩

/-! ### Section 4: Complete Closures of Case B (`S = {0, 2}`) and Case C (`{0, 1, 3}`) -/

/-- General `S`-closure step via `R0_02`: if `0 ∈ S, i ∈ S`, `w ∈ kerImgClosure S R b`, and
`w top4V = 0`, then `tauUp R b (R0_02 R b g₀ w) i ∈ kerImgClosure S R b`. -/
theorem T_step_mem_kerImgClosure_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (S : Finset (Fin 5)) (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {i : Fin 5} (h0S : (0 : Fin 5) ∈ S) (hiS : i ∈ S)
    {w : Vertex 4 → K} (hw_top : w top4V = 0) (hw : w ∈ kerImgClosure S R b) :
    tauUp R b (R0_02 R b g₀ w) i ∈ kerImgClosure S R b := by
  rw [mem_kerImgClosure_iff] at hw ⊢
  obtain ⟨n, hn⟩ := hw
  refine ⟨n + 1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, tauUp R b (R0_02 R b g₀ w) i, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiS ?_)
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem h0S ?_)
  refine ⟨R0_02 R b g₀ w, ?_, rfl⟩
  change tauUp R b (R0_02 R b g₀ w) 0 ∈ kerImgStep S R b n
  have heq : tauUp R b (R0_02 R b g₀ w) 0 = w := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [hw_top]; exact tauUp_top R b _ 0
    · exact tauUp_R0_02_eq R b a hg0 hW23 w hv
  rwa [heq]

/-- General `ker(tau_0) → tau_i` seed in `kerImgClosure S R b`: for ANY `η : Vertex 5 → K`,
`tauUp R b (η - R0_02 R b g₀ (tauUp R b η 0)) i ∈ kerImgClosure S R b`. -/
theorem seed_ker0_mem_kerImgClosure_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (S : Finset (Fin 5)) (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {i : Fin 5} (h0S : (0 : Fin 5) ∈ S) (hiS : i ∈ S) (η : Vertex 5 → K) :
    tauUp R b (η - R0_02 R b g₀ (tauUp R b η 0)) i ∈ kerImgClosure S R b := by
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, tauUp R b (η - R0_02 R b g₀ (tauUp R b η 0)) i, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiS ?_)
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem h0S ?_)
  refine ⟨η - R0_02 R b g₀ (tauUp R b η 0), ?_, rfl⟩
  change tauUp R b (η - R0_02 R b g₀ (tauUp R b η 0)) 0 ∈ kerImgStep S R b 0
  rw [kerImgStep, Submodule.mem_bot]
  funext v
  rw [tauUp_sub_02, Pi.sub_apply, Pi.zero_apply]
  by_cases hv : v = top4V
  · subst hv; rw [tauUp_top, tauUp_top, sub_self]
  · rw [tauUp_R0_02_eq R b a hg0 hW23 (tauUp R b η 0) hv, sub_self]

/-- General `ker(tau_i) → tau_0` seed in `kerImgClosure S R b`. -/
theorem seed_kerI_mem_kerImgClosure_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (S : Finset (Fin 5)) {i : Fin 5} (h0S : (0 : Fin 5) ∈ S) (hiS : i ∈ S)
    {η : Vertex 5 → K} (hker : tauUp R b η i = 0) :
    tauUp R b η 0 ∈ kerImgClosure S R b := by
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, tauUp R b η 0, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem h0S ?_)
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiS ?_)
  exact ⟨η, by simp [kerImgStep]; exact hker, rfl⟩

set_option maxHeartbeats 1200000 in
/-- **Case B (`S = {0, 2}`, `a 2 = a 4 = a 5 = 0`, `a 1 ≠ 0, a 3 ≠ 0, g₀ + g₂ ≠ 0`):**
12 explicit one-line eliminations put ALL 12 basis vectors off `U_same = {1100, 1101, 1110}` into
`kerImgClosure {0, 2} R b`! -/
theorem kerImgClosure_caseB_02 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0) (hsumg : g₀ + g₂ ≠ 0)
    (ha1 : a 1 ≠ 0) (ha2 : a 2 = 0) (ha3 : a 3 ≠ 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    let S02 : Finset (Fin 5) := {0, 2}
    let U_B : Finset (Vertex 4) := {w2V 5, lagW3 2, lagW3 3}
    ∀ w : Vertex 4 → K, w top4V = 0 → (∀ u ∈ U_B, w u = 0) → w ∈ kerImgClosure S02 R b := by
  intro S02 U_B
  set U := kerImgClosure S02 R b
  have h0S : (0 : Fin 5) ∈ S02 := by decide
  have h2S : (2 : Fin 5) ∈ S02 := by decide
  have hTstep {w : Vertex 4 → K} (hwt : w top4V = 0) (hw : w ∈ U) :
      tauUp R b (R0_02 R b g₀ w) 2 ∈ U :=
    T_step_mem_kerImgClosure_02 R b S02 a hg0 hW23 h0S h2S hwt hw
  have hker0 (η : Vertex 5 → K) : tauUp R b (η - R0_02 R b g₀ (tauUp R b η 0)) 2 ∈ U :=
    seed_ker0_mem_kerImgClosure_02 R b S02 a hg0 hW23 h0S h2S η
  have hker2 {η : Vertex 5 → K} (hk : tauUp R b η 2 = 0) : tauUp R b η 0 ∈ U :=
    seed_kerI_mem_kerImgClosure_02 R b S02 h0S h2S hk
  -- Concrete vertex abbreviations
  let e : Vertex 4 → Vertex 4 → K := fun u ↦ Pi.single u 1
  -- Direct `tau_2(u₅) = 0` witnesses: `(1,0,0,0,0) → e0000`, `(1,0,0,1,1) → e0011`, `(1,1,0,0,0) → e1000`
  have h_0000 : e ![false, false, false, false] ∈ U := by
    let u₅ : Vertex 5 := ![true, false, false, false, false]
    have hk : tauUp R b (Pi.single u₅ (1 : K)) 2 = 0 := by
      funext v; rw [Pi.zero_apply]
      by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
      · exact tauUp_lt4_single_false_02 R b (by decide) hlt
      · by_cases htop : v = top4V
        · subst htop; exact tauUp_top R b _ 2
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
          rw [hW23]; fin_cases q <;>
            rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
    have ht0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = e ![false, false, false, false] := by
      funext v
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]; rfl
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q <;>
            (rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero];
             simp [e, Pi.single_apply, lagW3, _root_.funext_iff, Fin.forall_fin_succ])
    rw [← ht0]; exact hker2 hk
  have h_0011 : e ![false, false, true, true] ∈ U := by
    let u₅ : Vertex 5 := ![true, false, false, true, true]
    have hk : tauUp R b (Pi.single u₅ (1 : K)) 2 = 0 := by
      funext v; rw [Pi.zero_apply]
      by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
      · exact tauUp_lt4_single_false_02 R b (by decide) hlt
      · by_cases htop : v = top4V
        · subst htop; exact tauUp_top R b _ 2
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
          rw [hW23]; fin_cases q <;>
            rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
    have ht0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = e ![false, false, true, true] := by
      funext v
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]; rfl
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q <;>
            (rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero];
             simp [e, Pi.single_apply, lagW3, _root_.funext_iff, Fin.forall_fin_succ])
    rw [← ht0]; exact hker2 hk
  have h_1000 : e ![true, false, false, false] ∈ U := by
    let u₅ : Vertex 5 := ![true, true, false, false, false]
    have hk : tauUp R b (Pi.single u₅ (1 : K)) 2 = 0 := by
      funext v; rw [Pi.zero_apply]
      by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
      · exact tauUp_lt4_single_false_02 R b (by decide) hlt
      · by_cases htop : v = top4V
        · subst htop; exact tauUp_top R b _ 2
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
    have ht0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = e ![true, false, false, false] := by
      funext v
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]; rfl
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; dsimp only [e]
          refine Eq.trans ?_ (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ ![true, false, false, false]) (1 : K)).symm
          fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
    rw [← ht0]; exact hker2 hk
  -- Helper: compute `tauUp · 2` on the 4 `R0_02` W3 pivots (`c0..c3`)!
  have hT2_c0 : tauUp R b (Pi.single ![false, false, true, true, true] (1 : K)) 2 =
      e ![false, false, true, true] + g₀ • e (lagW3 0) + g₀ • e (lagW3 1) := by
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
      have hrem : Fin.removeNth (2 : Fin 5) ![false, false, true, true, true] = ![false, false, true, true] := by decide
      have hne0 : v ≠ lagW3 0 := fun h ↦ absurd (h ▸ hlt) (by decide)
      have hne1 : v ≠ lagW3 1 := fun h ↦ absurd (h ▸ hlt) (by decide)
      dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]; simp [e]
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]
          simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]
          simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
  have hT2_c1 : tauUp R b (Pi.single ![false, true, false, true, true] (1 : K)) 2 = 0 := by
    funext v; rw [Pi.zero_apply]
    by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
    · exact tauUp_lt4_single_false_02 R b (by decide) hlt
    · by_cases htop : v = top4V
      · subst htop; exact tauUp_top R b _ 2
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
        rw [hW23]; fin_cases q <;>
          rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
  have hT2_c2 : tauUp R b (Pi.single ![false, true, true, false, true] (1 : K)) 2 =
      e ![false, true, false, true] + g₂ • e (lagW3 0) + g₀ • e (lagW3 2) := by
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
      have hrem : Fin.removeNth (2 : Fin 5) ![false, true, true, false, true] = ![false, true, false, true] := by decide
      have hne0 : v ≠ lagW3 0 := fun h ↦ absurd (h ▸ hlt) (by decide)
      have hne2 : v ≠ lagW3 2 := fun h ↦ absurd (h ▸ hlt) (by decide)
      dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne2]; simp [e]
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]
          simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]
          simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
  have hT2_c3 : tauUp R b (Pi.single ![false, true, true, true, false] (1 : K)) 2 =
      e ![false, true, true, false] + g₀ • e (lagW3 3) := by
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
      have hrem : Fin.removeNth (2 : Fin 5) ![false, true, true, true, false] = ![false, true, true, false] := by decide
      have hne3 : v ≠ lagW3 3 := fun h ↦ absurd (h ▸ hlt) (by decide)
      dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne3]; simp [e]
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]
          simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
  -- Helper: linearity of `R0_02`
  have hR0_add (w₁ w₂ : Vertex 4 → K) : R0_02 R b g₀ (w₁ + w₂) = R0_02 R b g₀ w₁ + R0_02 R b g₀ w₂ := by
    unfold R0_02; dsimp only
    have hη : (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then (w₁ + w₂) (Fin.removeNth 0 u₅) else 0) =
        (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then w₁ (Fin.removeNth 0 u₅) else 0) +
        (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then w₂ (Fin.removeNth 0 u₅) else 0) := by
      funext u₅; simp only [Pi.add_apply]; split_ifs <;> ring
    rw [hη, tauUp_add_02]
    funext u₅; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hR0_smul (c : K) (w : Vertex 4 → K) : R0_02 R b g₀ (c • w) = c • R0_02 R b g₀ w := by
    unfold R0_02; dsimp only
    have hη : (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then (c • w) (Fin.removeNth 0 u₅) else 0) =
        c • (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 0 u₅) else 0) := by
      funext u₅; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    rw [hη, tauUp_smul_02]
    funext u₅; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- Helper: evaluate `R0_02` on ANY pure-`W₃` vector `w` (`w v = 0` for `weight v ≤ 2`)!
  have hR0_w3 (w : Vertex 4 → K) (hwle2 : ∀ v, Cube.weight v ≤ 2 → w v = 0) :
      R0_02 R b g₀ w =
        (w (lagW3 0) / g₀) • Pi.single ![false, false, true, true, true] 1 +
        (w (lagW3 1) / g₀) • Pi.single ![false, true, false, true, true] 1 +
        (w (lagW3 2) / g₀) • Pi.single ![false, true, true, false, true] 1 +
        (w (lagW3 3) / g₀) • Pi.single ![false, true, true, true, false] 1 := by
    unfold R0_02
    have hη0 : (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 0 u₅) else 0) = 0 := by
      funext u₅; rw [Pi.zero_apply]
      split_ifs with h
      · refine hwle2 _ ?_
        have hwt : Cube.weight u₅ = Cube.weight (Fin.removeNth (0 : Fin 5) u₅) + 1 := by
          have := weight_insertNth_true_02 (0 : Fin 5) (Fin.removeNth 0 u₅)
          have heq : Fin.insertNth (0 : Fin 5) true (Fin.removeNth 0 u₅) = u₅ := by
            funext k; by_cases hk : k = 0
            · subst hk; simp [h.1]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; rfl
          rw [heq] at this; exact this
        omega
      · rfl
    rw [hη0]
    have hz (q : Fin 4) : tauUp R b (0 : Vertex 5 → K) 0 (lagW3 q) = 0 :=
      tauUp_zero R b 0 (lagW3 q)
    simp only [hz, sub_zero, zero_add]
  -- Explicit `T20` on `0110, 0101, 0111, 1001, 1011, 0011`:
  have hT20_0011 : tauUp R b (R0_02 R b g₀ (e ![false, false, true, true])) 2 = 0 := by
    have hR : R0_02 R b g₀ (e ![false, false, true, true]) = Pi.single ![true, false, false, true, true] 1 := by
      unfold R0_02
      have hη : (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then
          e ![false, false, true, true] (Fin.removeNth 0 u₅) else 0) =
          Pi.single ![true, false, false, true, true] 1 := by
        funext u₅; by_cases h : u₅ = ![true, false, false, true, true]
        · subst h; rw [Pi.single_eq_same, ite_eq_left (by decide)]; rfl
        · rw [Pi.single_eq_of_ne h]; split_ifs with hc
          · have hne : Fin.removeNth (0 : Fin 5) u₅ ≠ ![false, false, true, true] := fun heq ↦ h (by
              funext k; by_cases hk : k = 0
              · subst hk; exact hc.1
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
                have := congrFun heq j; simpa [Fin.removeNth] using this)
            exact Pi.single_eq_of_ne hne 1
          · rfl
      rw [hη]
      have htau0 (q : Fin 4) : tauUp R b (Pi.single ![true, false, false, true, true] (1 : K)) 0 (lagW3 q) = 0 := by
        rw [hW23]; fin_cases q <;>
          rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
      have heq0 (q : Fin 4) : e ![false, false, true, true] (lagW3 q) = 0 :=
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ ![false, false, true, true]) (1 : K)
      simp only [htau0, heq0, sub_zero, zero_div, zero_smul, add_zero]
    rw [hR]; funext v; rw [Pi.zero_apply]
    by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
    · exact tauUp_lt4_single_false_02 R b (by decide) hlt
    · by_cases htop : v = top4V
      · subst htop; exact tauUp_top R b _ 2
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
        rw [hW23]; fin_cases q <;>
          rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
  have hT20_0110 : tauUp R b (R0_02 R b g₀ (e ![false, true, true, false])) 2 =
      e ![true, false, true, false] := by
    have hR : R0_02 R b g₀ (e ![false, true, true, false]) = Pi.single ![true, false, true, true, false] 1 := by
      unfold R0_02
      have hη : (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then
          e ![false, true, true, false] (Fin.removeNth 0 u₅) else 0) =
          Pi.single ![true, false, true, true, false] 1 := by
        funext u₅; by_cases h : u₅ = ![true, false, true, true, false]
        · subst h; rw [Pi.single_eq_same, ite_eq_left (by decide)]; rfl
        · rw [Pi.single_eq_of_ne h]; split_ifs with hc
          · have hne : Fin.removeNth (0 : Fin 5) u₅ ≠ ![false, true, true, false] := fun heq ↦ h (by
              funext k; by_cases hk : k = 0
              · subst hk; exact hc.1
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
                have := congrFun heq j; simpa [Fin.removeNth] using this)
            exact Pi.single_eq_of_ne hne 1
          · rfl
      rw [hη]
      have htau0 (q : Fin 4) : tauUp R b (Pi.single ![true, false, true, true, false] (1 : K)) 0 (lagW3 q) = 0 := by
        rw [hW23]; fin_cases q <;>
          rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
      have heq0 (q : Fin 4) : e ![false, true, true, false] (lagW3 q) = 0 :=
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ ![false, true, true, false]) (1 : K)
      simp only [htau0, heq0, sub_zero, zero_div, zero_smul, add_zero]
    rw [hR]; funext v
    by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt,
        show Fin.removeNth (2 : Fin 5) ![true, false, true, true, false] = ![true, false, true, false] by decide]
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
        rw [hW23]; dsimp only [e]
        refine Eq.trans ?_ (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ ![true, false, true, false]) (1 : K)).symm
        fin_cases q <;>
          rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
  have hT20_0101 : tauUp R b (R0_02 R b g₀ (e ![false, true, false, true])) 2 =
      (-g₂ / g₀) • e ![false, false, true, true] + (-g₂) • e (lagW3 0) + e ![true, false, false, true] := by
    have hR : R0_02 R b g₀ (e ![false, true, false, true]) =
        Pi.single ![true, false, true, false, true] 1 +
          (-g₂ / g₀) • Pi.single ![false, false, true, true, true] 1 := by
      unfold R0_02
      have hη : (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then
          e ![false, true, false, true] (Fin.removeNth 0 u₅) else 0) =
          Pi.single ![true, false, true, false, true] 1 := by
        funext u₅; by_cases h : u₅ = ![true, false, true, false, true]
        · subst h; rw [Pi.single_eq_same, ite_eq_left (by decide)]; rfl
        · rw [Pi.single_eq_of_ne h]; split_ifs with hc
          · have hne : Fin.removeNth (0 : Fin 5) u₅ ≠ ![false, true, false, true] := fun heq ↦ h (by
              funext k; by_cases hk : k = 0
              · subst hk; exact hc.1
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
                have := congrFun heq j; simpa [Fin.removeNth] using this)
            exact Pi.single_eq_of_ne hne 1
          · rfl
      rw [hη]
      have htau0 (q : Fin 4) : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 0 (lagW3 q) =
          if q = 0 then g₂ else 0 := by
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      have heq0 (q : Fin 4) : e ![false, true, false, true] (lagW3 q) = 0 :=
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ ![false, true, false, true]) (1 : K)
      simp only [htau0, heq0, ↓reduceIte, Fin.reduceEq, zero_sub, sub_zero, zero_div, zero_smul, add_zero]
    have hT2_u : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 2 =
        e ![true, false, false, true] + g₂ • e (lagW3 1) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
        have hrem : Fin.removeNth (2 : Fin 5) ![true, false, true, false, true] = ![true, false, false, true] := by decide
        have hne1 : v ≠ lagW3 1 := fun h ↦ absurd (h ▸ hlt) (by decide)
        dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne1]; simp [e]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]
            simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    rw [hR, tauUp_add_02, tauUp_smul_02, hT2_u, hT2_c0]
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
  have hT20_0111 : tauUp R b (R0_02 R b g₀ (e (lagW3 0))) 2 =
      (1 / g₀) • e ![false, false, true, true] + e (lagW3 0) + e (lagW3 1) := by
    rw [hR0_w3 (e (lagW3 0)) (fun v hv ↦ Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by intro h; subst h; exact absurd hv (by decide) : v ≠ lagW3 0) (1 : K))]
    simp only [e, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 0),
      Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 0),
      Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 0), zero_div, zero_smul, add_zero]
    rw [tauUp_smul_02, hT2_c0]
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
  have hT20_1011 : tauUp R b (R0_02 R b g₀ (e (lagW3 1))) 2 = 0 := by
    rw [hR0_w3 (e (lagW3 1)) (fun v hv ↦ Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by intro h; subst h; exact absurd hv (by decide) : v ≠ lagW3 1) (1 : K))]
    simp only [e, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 1),
      Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 1),
      Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 1), zero_div, zero_smul, zero_add, add_zero]
    rw [tauUp_smul_02, hT2_c1, smul_zero]
  have hT20_1001 : tauUp R b (R0_02 R b g₀ (e ![true, false, false, true])) 2 =
      (-g₂ / g₀) • e ![false, true, false, true] + (-g₂ ^ 2 / g₀) • e (lagW3 0) := by
    have hR : R0_02 R b g₀ (e ![true, false, false, true]) =
        Pi.single ![true, true, false, false, true] 1 +
          (-g₂ / g₀) • Pi.single ![false, true, false, true, true] 1 +
          (-g₂ / g₀) • Pi.single ![false, true, true, false, true] 1 := by
      unfold R0_02
      have hη : (fun u₅ : Vertex 5 ↦ if u₅ 0 = true ∧ Cube.weight u₅ < 4 then
          e ![true, false, false, true] (Fin.removeNth 0 u₅) else 0) =
          Pi.single ![true, true, false, false, true] 1 := by
        funext u₅; by_cases h : u₅ = ![true, true, false, false, true]
        · subst h; rw [Pi.single_eq_same, ite_eq_left (by decide)]; rfl
        · rw [Pi.single_eq_of_ne h]; split_ifs with hc
          · have hne : Fin.removeNth (0 : Fin 5) u₅ ≠ ![true, false, false, true] := fun heq ↦ h (by
              funext k; by_cases hk : k = 0
              · subst hk; exact hc.1
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
                have := congrFun heq j; simpa [Fin.removeNth] using this)
            exact Pi.single_eq_of_ne hne 1
          · rfl
      rw [hη]
      have htau0 (q : Fin 4) : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 0 (lagW3 q) =
          if q = 1 ∨ q = 2 then g₂ else 0 := by
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp
      have heq0 (q : Fin 4) : e ![true, false, false, true] (lagW3 q) = 0 :=
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ ![true, false, false, true]) (1 : K)
      simp only [htau0, heq0, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte, zero_sub, sub_zero,
        zero_div, zero_smul, add_zero]
    have hT2_u : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 2 = g₂ • e (lagW3 2) := by
      funext v; simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs with h <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]
            simp [g02, e]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    rw [hR, tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, hT2_u, hT2_c1, hT2_c2]
    funext v; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; field_simp [hg0]; ring
  -- `seed2(u₅) ∈ U` for the 5 `u₅` with `u₅ 0 = false`!
  have h_0100 : e ![false, true, false, false] ∈ U := by
    let u₅ : Vertex 5 := ![false, true, true, false, false]
    have h0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = 0 := by
      funext v; rw [Pi.zero_apply]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · exact tauUp_lt4_single_false_02 R b (by decide) hlt
      · by_cases htop : v = top4V
        · subst htop; exact tauUp_top R b _ 0
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
          · rw [sum_w2_single_eq_single_02 2 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha2, add_zero]
          · rw [sum_w2_single_eq_single_02 2 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha2, add_zero]
    have h2 : tauUp R b (Pi.single u₅ (1 : K)) 2 = e ![false, true, false, false] := by
      funext v
      by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt,
          show Fin.removeNth (2 : Fin 5) ![false, true, true, false, false] = ![false, true, false, false] by decide]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
          rw [hW23]; dsimp only [e]
          refine Eq.trans ?_ (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ ![false, true, false, false]) (1 : K)).symm
          fin_cases q
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
          · rw [sum_w2_single_eq_single_02 2 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha2, add_zero]
          · rw [sum_w2_single_eq_single_02 2 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha2, add_zero]
    have hm := hker0 (Pi.single u₅ 1)
    have hR0 : R0_02 R b g₀ 0 = 0 := by
      have := hR0_smul (0 : K) 0; simpa using this
    rw [h0, hR0, sub_zero, h2] at hm; exact hm
  have h_0110 : e ![false, true, true, false] ∈ U := by
    let u₅ : Vertex 5 := ![false, true, false, true, false]
    have h0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = a 1 • e (lagW3 3) := by
      funext v; simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs with h <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 2 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha2]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e]
    have h2 : tauUp R b (Pi.single u₅ (1 : K)) 2 = a 1 • e (lagW3 3) := by
      funext v; simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs with h <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_single_02 4 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha4]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e]
    have hm := hker0 (Pi.single u₅ 1)
    rw [tauUp_sub_02, h0, h2, hR0_w3 _ (fun v hv ↦ by
      simp only [e, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by intro h; subst h; exact absurd hv (by decide) : v ≠ lagW3 3), mul_zero])] at hm
    simp only [e, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 3),
      mul_zero, mul_one, zero_div, zero_smul, zero_add] at hm
    rw [tauUp_smul_02, hT2_c3] at hm
    have heq : a 1 • e (lagW3 3) - (a 1 / g₀) • (e ![false, true, true, false] + g₀ • e (lagW3 3)) =
        (-a 1 / g₀) • e ![false, true, true, false] := by
      funext v; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    rw [heq] at hm
    have hc : -a 1 / g₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha1) hg0
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using U.smul_mem (-a 1 / g₀)⁻¹ hm
  have h_1010 : e ![true, false, true, false] ∈ U := by
    have h1 := hTstep (by simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]) h_0110
    rwa [hT20_0110] at h1
  have h_0010 : e ![false, false, true, false] ∈ U := by
    let u₅ : Vertex 5 := ![false, false, true, true, false]
    have h0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = a 0 • e (lagW3 3) := by
      funext v; simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs with h <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_single_02 2 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha2]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 0 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e]
    have h2 : tauUp R b (Pi.single u₅ (1 : K)) 2 = e ![false, false, true, false] + a 0 • e (lagW3 3) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
        have hrem : Fin.removeNth (2 : Fin 5) u₅ = ![false, false, true, false] := by decide
        have hne3 : v ≠ lagW3 3 := fun h ↦ absurd (h ▸ hlt) (by decide)
        dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne3]; simp [e]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_single_02 2 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha2]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 2 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha2]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 0 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have hm := hker0 (Pi.single u₅ 1)
    rw [tauUp_sub_02, h0, h2, hR0_w3 _ (fun v hv ↦ by
      simp only [e, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by intro h; subst h; exact absurd hv (by decide) : v ≠ lagW3 3), mul_zero])] at hm
    simp only [e, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 3),
      Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 3),
      mul_zero, mul_one, zero_div, zero_smul, zero_add] at hm
    rw [tauUp_smul_02, hT2_c3] at hm
    have heq : (e ![false, false, true, false] + a 0 • e (lagW3 3)) -
        (a 0 / g₀) • (e ![false, true, true, false] + g₀ • e (lagW3 3)) =
        e ![false, false, true, false] + (-a 0 / g₀) • e ![false, true, true, false] := by
      funext v; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    rw [heq] at hm
    have hadd := U.add_mem hm (U.smul_mem (a 0 / g₀) h_0110)
    have hcl : (e ![false, false, true, false] + (-a 0 / g₀) • e ![false, true, true, false]) +
        (a 0 / g₀) • e ![false, true, true, false] = e ![false, false, true, false] := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rwa [hcl] at hadd
  -- Now the 5-step elimination on `{0001, 0101, 0111, 1001, 1011}` using `w1 = seed2(0,1,0,0,1)`!
  set w1 : Vertex 4 → K := (-a 1 / g₀) • e ![false, true, false, true] + (a 3 - a 1 * g₂ / g₀) • e (lagW3 0)
  have hw1_mem : w1 ∈ U := by
    let u₅ : Vertex 5 := ![false, true, false, false, true]
    have h0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = a 1 • e (lagW3 1) + a 1 • e (lagW3 2) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have h2 : tauUp R b (Pi.single u₅ (1 : K)) 2 = a 3 • e (lagW3 0) + a 1 • e (lagW3 2) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have hm := hker0 (Pi.single u₅ 1)
    rw [tauUp_sub_02, h0, h2, hR0_w3 _ (fun v hv ↦ by
      simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by intro h; subst h; exact absurd hv (by decide) : v ≠ lagW3 1),
        Pi.single_eq_of_ne (by intro h; subst h; exact absurd hv (by decide) : v ≠ lagW3 2),
        mul_zero, add_zero])] at hm
    simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 1),
      Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 2),
      Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 2),
      Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 1),
      Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 1),
      Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 2),
      mul_zero, mul_one, add_zero, zero_add, zero_div, zero_smul] at hm
    rw [tauUp_add_02, tauUp_smul_02, tauUp_smul_02, hT2_c1, hT2_c2, smul_zero, zero_add] at hm
    have heq : (a 3 • e (lagW3 0) + a 1 • e (lagW3 2)) -
        (a 1 / g₀) • (e ![false, true, false, true] + g₂ • e (lagW3 0) + g₀ • e (lagW3 2)) = w1 := by
      funext v; simp only [w1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    rwa [heq] at hm
  -- `T20(w1), T20²(w1), T20³(w1)` (mod `e0011`, which is ALREADY in `U`!):
  set t1 : Vertex 4 → K :=
    a 3 • e (lagW3 0) + (-a 1 / g₀) • e ![true, false, false, true] + (a 3 - a 1 * g₂ / g₀) • e (lagW3 1)
  have ht1_mem : t1 ∈ U := by
    have hstep1 := hTstep (by simp [w1, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]) hw1_mem
    have hcalc : tauUp R b (R0_02 R b g₀ w1) 2 =
        (a 3 / g₀) • e ![false, false, true, true] + t1 := by
      dsimp only [w1]
      rw [hR0_add, hR0_smul, hR0_smul, tauUp_add_02, tauUp_smul_02, tauUp_smul_02,
        hT20_0101, hT20_0111]
      funext v; simp only [t1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    rw [hcalc] at hstep1
    have hsub := U.sub_mem hstep1 (U.smul_mem (a 3 / g₀) h_0011)
    have hcl : ((a 3 / g₀) • e ![false, false, true, true] + t1) - (a 3 / g₀) • e ![false, false, true, true] = t1 := by
      funext v; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rwa [hcl] at hsub
  set t2 : Vertex 4 → K :=
    (a 1 * g₂ / g₀ ^ 2) • e ![false, true, false, true] +
    (a 3 + a 1 * g₂ ^ 2 / g₀ ^ 2) • e (lagW3 0) + a 3 • e (lagW3 1)
  have ht2_mem : t2 ∈ U := by
    have hstep2 := hTstep (by simp [t1, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]) ht1_mem
    have hcalc : tauUp R b (R0_02 R b g₀ t1) 2 =
        (a 3 / g₀) • e ![false, false, true, true] + t2 := by
      dsimp only [t1]
      rw [hR0_add, hR0_add, hR0_smul, hR0_smul, hR0_smul,
        tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02,
        hT20_0111, hT20_1001, hT20_1011, smul_zero, add_zero]
      funext v; simp only [t2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    rw [hcalc] at hstep2
    have hsub := U.sub_mem hstep2 (U.smul_mem (a 3 / g₀) h_0011)
    have hcl : ((a 3 / g₀) • e ![false, false, true, true] + t2) - (a 3 / g₀) • e ![false, false, true, true] = t2 := by
      funext v; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rwa [hcl] at hsub
  set t3 : Vertex 4 → K :=
    a 3 • e (lagW3 0) + (a 1 * g₂ / g₀ ^ 2) • e ![true, false, false, true] +
    (a 3 + a 1 * g₂ ^ 2 / g₀ ^ 2) • e (lagW3 1)
  have ht3_mem : t3 ∈ U := by
    have hstep3 := hTstep (by simp [t2, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]) ht2_mem
    have hcalc : tauUp R b (R0_02 R b g₀ t2) 2 =
        (a 3 / g₀) • e ![false, false, true, true] + t3 := by
      dsimp only [t2]
      rw [hR0_add, hR0_add, hR0_smul, hR0_smul, hR0_smul,
        tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02, tauUp_smul_02,
        hT20_0101, hT20_0111, hT20_1011, smul_zero, add_zero]
      funext v; simp only [t3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    rw [hcalc] at hstep3
    have hsub := U.sub_mem hstep3 (U.smul_mem (a 3 / g₀) h_0011)
    have hcl : ((a 3 / g₀) • e ![false, false, true, true] + t3) - (a 3 / g₀) • e ![false, false, true, true] = t3 := by
      funext v; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rwa [hcl] at hsub
  -- `t3 - t1 = (a₁(g₀ + g₂)/g₀²) • (e1001 + g₂ e1011)` ⇒ `vA = e1001 + g₂ e1011 ∈ U`!
  set vA : Vertex 4 → K := e ![true, false, false, true] + g₂ • e (lagW3 1)
  have hvA_mem : vA ∈ U := by
    have hdiff := U.sub_mem ht3_mem ht1_mem
    have hcoeff : a 1 * (g₀ + g₂) / g₀ ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero ha1 hsumg) (pow_ne_zero 2 hg0)
    have heq : t3 - t1 = (a 1 * (g₀ + g₂) / g₀ ^ 2) • vA := by
      funext v; simp only [t3, t1, vA, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hg0]; ring
    rw [heq] at hdiff
    have hm := U.smul_mem (a 1 * (g₀ + g₂) / g₀ ^ 2)⁻¹ hdiff
    rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hm
    exact hm
  -- `T20(vA) = (-g₂/g₀) • (e0101 + g₂ e0111)` ⇒ `vB = e0101 + g₂ e0111 ∈ U`!
  set vB : Vertex 4 → K := e ![false, true, false, true] + g₂ • e (lagW3 0)
  have hvB_mem : vB ∈ U := by
    have hst := hTstep (by simp [vA, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]) hvA_mem
    have hcalc : tauUp R b (R0_02 R b g₀ vA) 2 = (-g₂ / g₀) • vB := by
      dsimp only [vA]
      rw [hR0_add, hR0_smul, tauUp_add_02, tauUp_smul_02, hT20_1001, hT20_1011, smul_zero, add_zero]
      funext v; simp only [vB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    rw [hcalc] at hst
    have hc : -g₂ / g₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg2) hg0
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using U.smul_mem (-g₂ / g₀)⁻¹ hst
  -- `w1 + (a₁/g₀) • vB = a₃ • e0111` ⇒ `e0111, e0101, e1011, e1001, e0001 ∈ U`!
  have h_0111 : e (lagW3 0) ∈ U := by
    have hadd := U.add_mem hw1_mem (U.smul_mem (a 1 / g₀) hvB_mem)
    have heq : w1 + (a 1 / g₀) • vB = a 3 • e (lagW3 0) := by
      funext v; simp only [w1, vB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    rw [heq] at hadd
    simpa [smul_smul, inv_mul_cancel₀ ha3] using U.smul_mem (a 3)⁻¹ hadd
  have h_0101 : e ![false, true, false, true] ∈ U := by
    have hsub := U.sub_mem hvB_mem (U.smul_mem g₂ h_0111)
    have heq : vB - g₂ • e (lagW3 0) = e ![false, true, false, true] := by
      funext v; simp only [vB, Pi.sub_apply, Pi.add_apply]; ring
    rwa [heq] at hsub
  have h_1011 : e (lagW3 1) ∈ U := by
    have hst := hTstep (by simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]) h_0111
    rw [hT20_0111] at hst
    have hsub := U.sub_mem (U.sub_mem hst (U.smul_mem (1 / g₀) h_0011)) h_0111
    have heq : ((1 / g₀) • e ![false, false, true, true] + e (lagW3 0) + e (lagW3 1)) -
        (1 / g₀) • e ![false, false, true, true] - e (lagW3 0) = e (lagW3 1) := by
      funext v; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rwa [heq] at hsub
  have h_1001 : e ![true, false, false, true] ∈ U := by
    have hsub := U.sub_mem hvA_mem (U.smul_mem g₂ h_1011)
    have heq : vA - g₂ • e (lagW3 1) = e ![true, false, false, true] := by
      funext v; simp only [vA, Pi.sub_apply, Pi.add_apply]; ring
    rwa [heq] at hsub
  have h_0001 : e ![false, false, false, true] ∈ U := by
    let u₅ : Vertex 5 := ![false, false, true, false, true]
    have h0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = a 1 • e (lagW3 0) + a 0 • e (lagW3 2) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 0 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have h2 : tauUp R b (Pi.single u₅ (1 : K)) 2 =
        e ![false, false, false, true] + a 1 • e (lagW3 0) + a 1 • e (lagW3 1) + a 0 • e (lagW3 2) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
        have hrem : Fin.removeNth (2 : Fin 5) u₅ = ![false, false, false, true] := by decide
        have hne0 : v ≠ lagW3 0 := fun h ↦ absurd (h ▸ hlt) (by decide)
        have hne1 : v ≠ lagW3 1 := fun h ↦ absurd (h ▸ hlt) (by decide)
        have hne2 : v ≠ lagW3 2 := fun h ↦ absurd (h ▸ hlt) (by decide)
        dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]; simp [e]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 2 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 0 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have hm := hker0 (Pi.single u₅ 1)
    rw [tauUp_sub_02, h0, h2, hR0_w3 _ (fun v hv ↦ by
      simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by intro h; subst h; exact absurd hv (by decide) : v ≠ lagW3 0),
        Pi.single_eq_of_ne (by intro h; subst h; exact absurd hv (by decide) : v ≠ lagW3 2),
        mul_zero, add_zero])] at hm
    simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : lagW3 0 ≠ lagW3 2),
      Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 0),
      Pi.single_eq_of_ne (by decide : lagW3 1 ≠ lagW3 2),
      Pi.single_eq_of_ne (by decide : lagW3 2 ≠ lagW3 0),
      Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 0),
      Pi.single_eq_of_ne (by decide : lagW3 3 ≠ lagW3 2),
      mul_zero, mul_one, add_zero, zero_add, zero_div, zero_smul] at hm
    rw [tauUp_add_02, tauUp_smul_02, tauUp_smul_02, hT2_c0, hT2_c2] at hm
    have heq : (e ![false, false, false, true] + a 1 • e (lagW3 0) + a 1 • e (lagW3 1) + a 0 • e (lagW3 2)) -
        ((a 1 / g₀) • (e ![false, false, true, true] + g₀ • e (lagW3 0) + g₀ • e (lagW3 1)) +
         (a 0 / g₀) • (e ![false, true, false, true] + g₂ • e (lagW3 0) + g₀ • e (lagW3 2))) =
        e ![false, false, false, true] + (-a 1 / g₀) • e ![false, false, true, true] +
          (-a 0 / g₀) • e ![false, true, false, true] + (-a 0 * g₂ / g₀) • e (lagW3 0) := by
      funext v; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    rw [heq] at hm
    have hfin := U.add_mem (U.add_mem (U.add_mem hm (U.smul_mem (a 1 / g₀) h_0011))
      (U.smul_mem (a 0 / g₀) h_0101)) (U.smul_mem (a 0 * g₂ / g₀) h_0111)
    have hcl : ((e ![false, false, false, true] + (-a 1 / g₀) • e ![false, false, true, true] +
        (-a 0 / g₀) • e ![false, true, false, true] + (-a 0 * g₂ / g₀) • e (lagW3 0)) +
        (a 1 / g₀) • e ![false, false, true, true] + (a 0 / g₀) • e ![false, true, false, true]) +
        (a 0 * g₂ / g₀) • e (lagW3 0) = e ![false, false, false, true] := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rwa [hcl] at hfin
  -- Assemble all 12 basis vectors off `U_B ∪ {top4V}`!
  have hsingle (u : Vertex 4) (hut : u ≠ top4V) (huB : u ∉ U_B) : e u ∈ U := by
    have hcases :
        u = ![false, false, false, false] ∨ u = ![false, false, false, true] ∨
        u = ![false, false, true, false] ∨ u = ![false, false, true, true] ∨
        u = ![false, true, false, false] ∨ u = ![false, true, false, true] ∨
        u = ![false, true, true, false] ∨ u = lagW3 0 ∨
        u = ![true, false, false, false] ∨ u = ![true, false, false, true] ∨
        u = ![true, false, true, false] ∨ u = lagW3 1 :=
      (show ∀ v : Vertex 4, v ≠ top4V → v ∉ ({w2V 5, lagW3 2, lagW3 3} : Finset (Vertex 4)) →
        v = ![false, false, false, false] ∨ v = ![false, false, false, true] ∨
        v = ![false, false, true, false] ∨ v = ![false, false, true, true] ∨
        v = ![false, true, false, false] ∨ v = ![false, true, false, true] ∨
        v = ![false, true, true, false] ∨ v = lagW3 0 ∨
        v = ![true, false, false, false] ∨ v = ![true, false, false, true] ∨
        v = ![true, false, true, false] ∨ v = lagW3 1 from by decide) u hut huB
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h_0000
    · exact h_0001
    · exact h_0010
    · exact h_0011
    · exact h_0100
    · exact h_0101
    · exact h_0110
    · exact h_0111
    · exact h_1000
    · exact h_1001
    · exact h_1010
    · exact h_1011
  intro w hwtop hwB
  classical
  have hw_sum : w = ∑ u ∈ (Finset.univ.erase top4V) \ U_B, w u • e u := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
    by_cases hvt : v = top4V
    · subst hvt; rw [hwtop]; symm
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Pi.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hu).1)), mul_zero]
    · by_cases hvB : v ∈ U_B
      · rw [hwB v hvB]; symm
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hne : u ≠ v := fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hvB)
        rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; rw [Pi.single_eq_of_ne (Ne.symm huv), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvt, Finset.mem_univ v⟩, hvB⟩) hnot
  rw [hw_sum]
  refine U.sum_mem fun u hu ↦ U.smul_mem _ ?_
  have hsd := Finset.mem_sdiff.mp hu
  exact hsingle u (Finset.ne_of_mem_erase hsd.1) hsd.2

set_option maxHeartbeats 1200000 in
/-- **Case C (`a 2 = a 3 = a 4 = a 5 = 0`, `a 0 ≠ 0`, `S = {0, 1, 3}`, `u₀ = lagW3 3`):**
given `∃ η₀, eval (tauUp R b η₀ 3) L ≠ 0`, uses `surj_tau0_g02`, `surj_tau1_g02`, and 14 explicit
witnesses to put ALL 14 basis vectors off `{top4V, lagW3 3}` into `InvSub H L`, then kills the
stratum via `false_of_singleton_sameLift_invSub`! -/
theorem false_of_caseC_02_of_L3_ne [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hCR : AllDegCandidate R)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V R) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal R b) i = U)
    (hAU : eval U (pderiv top4V R) = 0) (hBU : eval U (killVarBT top4V R) = 0)
    (a : Fin 6 → K) {g₀ g₂ : K} (hg0 : g₀ ≠ 0) (hg2 : g₂ ≠ 0)
    (ha0 : a 0 ≠ 0) (ha2 : a 2 = 0) (ha3 : a 3 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g02 g₀ g₂ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hL3_ne :
      let Ps := shiftPolyBT U (pderiv top4V R)
      let ord := @Nat.find _ (Classical.decPred _)
        (exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_02 hCR)))
      ∃ η₀ : Vertex 5 → K, eval (tauUp R b η₀ 3) (homogPartBT ord Ps) ≠ 0) :
    False := by
  let S013 : Finset (Fin 5) := {0, 1, 3}
  have hsurj0 := surj_tau0_g02 R b a hg0 hW23
  have hsurj1 := surj_tau1_g02 R b a hg0 ha0 hW23
  refine false_of_singleton_sameLift_invSub hCR b hreg S013 U (fun i _ ↦ hU i)
    (lagW3 3) (by decide) (by decide)
    (show ∀ i ∈ S013, ∀ j ∈ S013,
      (Fin.insertNth i true (lagW3 3) : Vertex 5) = Fin.insertNth j true (lagW3 3) by decide) ?_
  intro H k Ps ord L hH_top hH_homog hcross
  have hP_ne : pderiv top4V R ≠ 0 := pderiv_top4V_ne_zero_02 hCR
  have hL_ne : L ≠ 0 := @Nat.find_spec _ (Classical.decPred _)
    (exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hP_ne))
  have hP_top : (pderiv top4V R).degreeOf top4V = 0 := by
    have h1 := pderiv_degreeOf_self_le_02 top4V R; have h2 := hCR.multiAffine top4V; omega
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le ord top4V Ps).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U hP_top))
  have hL_homog : ∀ μ ∈ L.support, μ.sum (fun _ e ↦ e) = ord := fun μ hμ ↦ by
    rw [mem_support_iff, coeff_homogPartBT] at hμ
    split_ifs at hμ with h
    · exact h
    · exact absurd rfl hμ
  have hL1_ne : ∃ η₀ : Vertex 5 → K, eval (tauUp R b η₀ 1) L ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL_ne
    obtain ⟨η₀, hη₀⟩ := hsurj1 w₀
    refine ⟨η₀, ?_⟩
    have heq : eval (tauUp R b η₀ 1) L = eval w₀ L := by
      rw [L.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hnt : v ≠ top4V := fun h ↦ by
        subst h
        have hle := (MvPolynomial.le_degreeOf_of_mem_support top4V hμ).trans_eq hL_top
        exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
      rw [hη₀ v hnt]
    rwa [heq]
  have htrans1 (η₁ : Vertex 5 → K) (h1 : InvSub H L (tauUp R b η₁ 1)) :
      InvSub H L (tauUp R b η₁ 0) := by
    have hu1 : update (tauUp R b η₁ 1) top4V 0 = tauUp R b η₁ 1 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, tauUp_top]
    have hu0 : update (tauUp R b η₁ 0) top4V 0 = tauUp R b η₁ 0 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, tauUp_top]
    have hres := mem_invSub_of_tau_mem R b hH_top hL_top hsurj0 hL1_ne
      (hcross 0 (by decide) 1 (by decide)) η₁ (by rwa [hu1])
    rwa [hu0] at hres
  have htrans3 (η₁ : Vertex 5 → K) (h3 : InvSub H L (tauUp R b η₁ 3)) :
      InvSub H L (tauUp R b η₁ 0) := by
    have hu3 : update (tauUp R b η₁ 3) top4V 0 = tauUp R b η₁ 3 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, tauUp_top]
    have hu0 : update (tauUp R b η₁ 0) top4V 0 = tauUp R b η₁ 0 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, tauUp_top]
    have hres := mem_invSub_of_tau_mem R b hH_top hL_top hsurj0 hL3_ne
      (hcross 0 (by decide) 3 (by decide)) η₁ (by rwa [hu3])
    rwa [hu0] at hres
  have hadd {u₁ u₂} (h₁ : InvSub H L u₁) (h₂ : InvSub H L u₂) : InvSub H L (u₁ + u₂) :=
    invSub_add hL_ne h₁ h₂
  have hsub {u₁ u₂} (h₁ : InvSub H L u₁) (h₂ : InvSub H L u₂) : InvSub H L (u₁ - u₂) := by
    rw [sub_eq_add_neg]; exact invSub_add hL_ne h₁ (invSub_neg h₂)
  have hsmul (c : K) {u} (hu : InvSub H L u) : InvSub H L (c • u) :=
    invSub_smul hH_homog hL_homog hu c
  let e : Vertex 4 → Vertex 4 → K := fun u ↦ Pi.single u 1
  -- Witnesses [0..5]: `u₅` with `u₅ 0 = true, u₅ 1 = false` and `tau_1 = 0, tau_0 = e v`!
  have h_w0_5 (u₅ : Vertex 5) (hu0 : u₅ 0 = true) (hu1 : u₅ 1 = false) (hwt : Cube.weight u₅ < 4)
      (h1w3 : ∀ q : Fin 4, tauUp R b (Pi.single u₅ (1 : K)) 1 (lagW3 q) = 0)
      (h0w3 : ∀ q : Fin 4, tauUp R b (Pi.single u₅ (1 : K)) 0 (lagW3 q) = 0) :
      InvSub H L (e (Fin.removeNth 0 u₅)) := by
    have hk1 : tauUp R b (Pi.single u₅ (1 : K)) 1 = 0 := by
      funext v; rw [Pi.zero_apply]
      by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true v : Vertex 5) < 4
      · exact tauUp_lt4_single_false_02 R b hu1 hlt
      · by_cases htop : v = top4V
        · subst htop; exact tauUp_top R b _ 1
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 1 v hlt htop; exact h1w3 q
    have ht0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = e (Fin.removeNth 0 u₅) := by
      funext v
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · exact tauUp_lt4_single_true_02 R b hu0 hwt hlt
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]
          have hne : top4V ≠ Fin.removeNth 0 u₅ := fun h ↦ by
            have := weight_insertNth_true_02 (0 : Fin 5) top4V
            have hwt4 : Cube.weight (Fin.removeNth (0 : Fin 5) u₅) ≤ 2 := by
              have h1 := weight_insertNth_true_02 (0 : Fin 5) (Fin.removeNth 0 u₅)
              have heq : Fin.insertNth (0 : Fin 5) true (Fin.removeNth 0 u₅) = u₅ := by
                funext j; by_cases hj : j = 0
                · subst hj; simp [hu0]
                · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj; rfl
              rw [heq] at h1; omega
            have ht4 : Cube.weight (top4V : Vertex 4) = 4 := by decide
            rw [h] at ht4; omega
          dsimp only [e]; exact (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne (1 : K)).symm
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [h0w3 q]
          have hne : lagW3 q ≠ Fin.removeNth 0 u₅ := fun h ↦ by
            have hwt3 : Cube.weight (lagW3 q) = 3 := (show ∀ p : Fin 4, Cube.weight (lagW3 p) = 3 from by decide) q
            have h1 := weight_insertNth_true_02 (0 : Fin 5) (Fin.removeNth 0 u₅)
            have heq : Fin.insertNth (0 : Fin 5) true (Fin.removeNth 0 u₅) = u₅ := by
              funext j; by_cases hj : j = 0
              · subst hj; simp [hu0]
              · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj; rfl
            rw [heq] at h1; rw [← h, hwt3] at h1; omega
          dsimp only [e]; exact (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne (1 : K)).symm
    have htr := htrans1 (Pi.single u₅ 1) (by rw [hk1]; exact invSub_zero H L)
    rwa [ht0] at htr
  have h_0000 : InvSub H L (e ![false, false, false, false]) :=
    h_w0_5 ![true, false, false, false, false] (by decide) (by decide) (by decide)
      (fun q ↦ by rw [hW23]; fin_cases q <;> rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero])
      (fun q ↦ by rw [hW23]; fin_cases q <;> rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero])
  have h_0001 : InvSub H L (e ![false, false, false, true]) := by
    refine h_w0_5 ![true, false, false, false, true] (by decide) (by decide) (by decide) ?_ ?_
    · intro q; rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
      · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha3, add_zero]
      · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha3, add_zero]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
    · intro q; rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha3, add_zero]
      · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha3, add_zero]
      · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha3, add_zero]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
  have h_0010 : InvSub H L (e ![false, false, true, false]) := by
    refine h_w0_5 ![true, false, false, true, false] (by decide) (by decide) (by decide) ?_ ?_
    · intro q; rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
      · rw [sum_w2_single_eq_single_02 4 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha4, add_zero]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
      · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha3, add_zero]
    · intro q; rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_single_02 4 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha4, add_zero]
      · rw [sum_w2_single_eq_single_02 4 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha4, add_zero]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
      · rw [sum_w2_single_eq_single_02 3 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha3, add_zero]
  have h_0011 : InvSub H L (e ![false, false, true, true]) :=
    h_w0_5 ![true, false, false, true, true] (by decide) (by decide) (by decide)
      (fun q ↦ by rw [hW23]; fin_cases q <;> rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero])
      (fun q ↦ by rw [hW23]; fin_cases q <;> rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero])
  have h_0100 : InvSub H L (e ![false, true, false, false]) := by
    refine h_w0_5 ![true, false, true, false, false] (by decide) (by decide) (by decide) ?_ ?_
    · intro q; rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
      · rw [sum_w2_single_eq_single_02 4 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha4, add_zero]
      · rw [sum_w2_single_eq_single_02 4 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha4, add_zero]
    · intro q; rw [hW23]; fin_cases q
      · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
      · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
      · rw [sum_w2_single_eq_single_02 4 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha4, add_zero]
      · rw [sum_w2_single_eq_single_02 4 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha4, add_zero]
  have h_0110 : InvSub H L (e ![false, true, true, false]) :=
    h_w0_5 ![true, false, true, true, false] (by decide) (by decide) (by decide)
      (fun q ↦ by rw [hW23]; fin_cases q <;> rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero])
      (fun q ↦ by rw [hW23]; fin_cases q <;> rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero])
  -- Witness [6]: `(1,0,1,0,1)` has `tau_1 = 0`, `tau_0 = e0101 + g₂ e0111`!
  have h_w6 : InvSub H L (e ![false, true, false, true] + g₂ • e (lagW3 0)) := by
    let u₅ : Vertex 5 := ![true, false, true, false, true]
    have hk1 : tauUp R b (Pi.single u₅ (1 : K)) 1 = 0 := by
      funext v; rw [Pi.zero_apply]
      by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true v : Vertex 5) < 4
      · exact tauUp_lt4_single_false_02 R b (by decide) hlt
      · by_cases htop : v = top4V
        · subst htop; exact tauUp_top R b _ 1
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 1 v hlt htop
          rw [hW23]; fin_cases q <;>
            rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
    have ht0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = e ![false, true, false, true] + g₂ • e (lagW3 0) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
        have hrem : Fin.removeNth (0 : Fin 5) u₅ = ![false, true, false, true] := by decide
        have hne0 : v ≠ lagW3 0 := fun h ↦ absurd (h ▸ hlt) (by decide)
        dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne0]; simp [e]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]
            simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have htr := htrans1 (Pi.single u₅ 1) (by rw [hk1]; exact invSub_zero H L)
    rwa [ht0] at htr
  -- Witnesses [7..8]: `tau_3 = 0` gives `e1000, e1100`!
  have h_1000 : InvSub H L (e ![true, false, false, false]) := by
    let u₅ : Vertex 5 := ![true, true, false, false, false]
    have hk3 : tauUp R b (Pi.single u₅ (1 : K)) 3 = 0 := by
      funext v; rw [Pi.zero_apply]
      by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
      · exact tauUp_lt4_single_false_02 R b (by decide) hlt
      · by_cases htop : v = top4V
        · subst htop; exact tauUp_top R b _ 3
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
    have ht0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = e ![true, false, false, false] := by
      funext v
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]; rfl
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; dsimp only [e]
          refine Eq.trans ?_ (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by revert q; decide : lagW3 q ≠ ![true, false, false, false]) (1 : K)).symm
          fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
          · rw [sum_w2_single_eq_single_02 5 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide), ha5, add_zero]
    have htr := htrans3 (Pi.single u₅ 1) (by rw [hk3]; exact invSub_zero H L)
    rwa [ht0] at htr
  have h_1100 : InvSub H L (e ![true, true, false, false]) := by
    let u₅ : Vertex 5 := ![true, true, true, false, false]
    have hk3 : tauUp R b (Pi.single u₅ (1 : K)) 3 = 0 := by
      funext v; rw [Pi.zero_apply]
      by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
      · exact tauUp_lt4_single_false_02 R b (by decide) hlt
      · by_cases htop : v = top4V
        · subst htop; exact tauUp_top R b _ 3
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
          rw [hW23]; fin_cases q <;>
            rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero]
    have ht0 : tauUp R b (Pi.single u₅ (1 : K)) 0 = e ![true, true, false, false] := by
      funext v
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]; rfl
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q <;>
            (rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide), add_zero];
             simp [e, Pi.single_apply, lagW3, _root_.funext_iff, Fin.forall_fin_succ])
    have htr := htrans3 (Pi.single u₅ 1) (by rw [hk3]; exact invSub_zero H L)
    rwa [ht0] at htr
  -- Helpers for `tau_0` and `tau_3` on `01101, 10101, 00111, 00101, 01011, 11001, 11010, 01110`:
  have ht3_01101 : tauUp R b (Pi.single ![false, true, true, false, true] (1 : K)) 3 = g₂ • e (lagW3 0) := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
      simp only [e, Pi.single_apply]; split_ifs with h <;>
        first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02, e]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
  have ht3_10101 : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 3 = g₂ • e (lagW3 1) := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
      simp only [e, Pi.single_apply]; split_ifs with h <;>
        first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02, e]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
  have ht0_01101 : tauUp R b (Pi.single ![false, true, true, false, true] (1 : K)) 0 = g₀ • e (lagW3 2) := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
      simp only [e, Pi.single_apply]; split_ifs with h <;>
        first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]; simp [g02, e]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
  have ht0_10101 : tauUp R b (Pi.single ![true, false, true, false, true] (1 : K)) 0 =
      e ![false, true, false, true] + g₂ • e (lagW3 0) := by
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
      have hrem : Fin.removeNth (0 : Fin 5) ![true, false, true, false, true] = ![false, true, false, true] := by decide
      have hne0 : v ≠ lagW3 0 := fun h ↦ absurd (h ▸ hlt) (by decide)
      dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne0]; simp [e]
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]
          simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
  -- Witness [10]: `η = 00111 - (g₀/g₂) 01101 - (g₀/g₂) 10101` has `tau_3 = e0011 ∈ InvSub`!
  -- Its `tau_0 = (-g₀/g₂)(e0101 + g₀ e1101)` ⇒ `vP := e0101 + g₀ e1101 ∈ InvSub`!
  have h_vP : InvSub H L (e ![false, true, false, true] + g₀ • e (lagW3 2)) := by
    let η : Vertex 5 → K :=
      Pi.single ![false, false, true, true, true] 1 +
      (-g₀ / g₂) • Pi.single ![false, true, true, false, true] 1 +
      (-g₀ / g₂) • Pi.single ![true, false, true, false, true] 1
    have ht3_00111 : tauUp R b (Pi.single ![false, false, true, true, true] (1 : K)) 3 =
        e ![false, false, true, true] + g₀ • e (lagW3 0) + g₀ • e (lagW3 1) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
        have hrem : Fin.removeNth (3 : Fin 5) ![false, false, true, true, true] = ![false, false, true, true] := by decide
        have hne0 : v ≠ lagW3 0 := fun h ↦ absurd (h ▸ hlt) (by decide)
        have hne1 : v ≠ lagW3 1 := fun h ↦ absurd (h ▸ hlt) (by decide)
        dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]; simp [e]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]
            simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]
            simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have ht0_00111 : tauUp R b (Pi.single ![false, false, true, true, true] (1 : K)) 0 = g₀ • e (lagW3 0) := by
      funext v; simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs with h <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]; simp [g02, e]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have ht3 : tauUp R b η 3 = e ![false, false, true, true] := by
      dsimp only [η]; rw [tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02,
        ht3_00111, ht3_01101, ht3_10101]
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg2]; ring
    have ht0 : tauUp R b η 0 = (-g₀ / g₂) • (e ![false, true, false, true] + g₀ • e (lagW3 2)) := by
      dsimp only [η]; rw [tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02,
        ht0_00111, ht0_01101, ht0_10101]
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg2]; ring
    have htr := htrans3 η (by rw [ht3]; exact h_0011)
    rw [ht0] at htr
    have hc : -g₀ / g₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg0) hg2
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hsmul (-g₀ / g₂)⁻¹ htr
  -- Witness [9]: `η = 00101 - (a₁/g₂) 01101 - (a₁/g₂) 10101` has `tau_3 = 0`!
  -- Its `tau_0 = (-a₁/g₂)(e0101 + g₀ e1101) + a₀ e1101` ⇒ `e1101 ∈ InvSub`, `e0101 ∈ InvSub`, `e0111 ∈ InvSub`!
  have h_1101 : InvSub H L (e (lagW3 2)) := by
    let η : Vertex 5 → K :=
      Pi.single ![false, false, true, false, true] 1 +
      (-a 1 / g₂) • Pi.single ![false, true, true, false, true] 1 +
      (-a 1 / g₂) • Pi.single ![true, false, true, false, true] 1
    have ht3_00101 : tauUp R b (Pi.single ![false, false, true, false, true] (1 : K)) 3 =
        a 1 • e (lagW3 0) + a 1 • e (lagW3 1) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have ht0_00101 : tauUp R b (Pi.single ![false, false, true, false, true] (1 : K)) 0 =
        a 1 • e (lagW3 0) + a 0 • e (lagW3 2) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_single_02 1 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_single_02 0 (by decide) (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have ht3 : tauUp R b η 3 = 0 := by
      dsimp only [η]; rw [tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02,
        ht3_00101, ht3_01101, ht3_10101]
      funext v; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; field_simp [hg2]; ring
    have ht0 : tauUp R b η 0 =
        (-a 1 / g₂) • (e ![false, true, false, true] + g₀ • e (lagW3 2)) + a 0 • e (lagW3 2) := by
      dsimp only [η]; rw [tauUp_add_02, tauUp_add_02, tauUp_smul_02, tauUp_smul_02,
        ht0_00101, ht0_01101, ht0_10101]
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg2]; ring
    have htr := htrans3 η (by rw [ht3]; exact invSub_zero H L)
    rw [ht0] at htr
    have hclean := hadd htr (hsmul (a 1 / g₂) h_vP)
    have heq : ((-a 1 / g₂) • (e ![false, true, false, true] + g₀ • e (lagW3 2)) + a 0 • e (lagW3 2)) +
        (a 1 / g₂) • (e ![false, true, false, true] + g₀ • e (lagW3 2)) = a 0 • e (lagW3 2) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq] at hclean
    simpa [smul_smul, inv_mul_cancel₀ ha0] using hsmul (a 0)⁻¹ hclean
  have h_0101 : InvSub H L (e ![false, true, false, true]) := by
    have hs := hsub h_vP (hsmul g₀ h_1101)
    have heq : (e ![false, true, false, true] + g₀ • e (lagW3 2)) - g₀ • e (lagW3 2) =
        e ![false, true, false, true] := by funext v; simp
    rwa [heq] at hs
  have h_0111 : InvSub H L (e (lagW3 0)) := by
    have hs := hsub h_w6 h_0101
    have heq : (e ![false, true, false, true] + g₂ • e (lagW3 0)) - e ![false, true, false, true] =
        g₂ • e (lagW3 0) := by funext v; simp
    rw [heq] at hs
    simpa [smul_smul, inv_mul_cancel₀ hg2] using hsmul g₂⁻¹ hs
  -- Witness [11]: `η = 01011 + 01101 - (g₀/g₂) 11001` has `tau_3 = e0101 + g₂ e0111 ∈ InvSub`, `tau_0 = (-g₀/g₂) e1001`!
  have ht3_11001 : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 3 = g₂ • e (lagW3 2) := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
      simp only [e, Pi.single_apply]; split_ifs with h <;>
        first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]; simp [g02, e]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
  have ht0_11001 : tauUp R b (Pi.single ![true, true, false, false, true] (1 : K)) 0 =
      e ![true, false, false, true] + g₂ • e (lagW3 1) + g₂ • e (lagW3 2) := by
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
    · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
      have hrem : Fin.removeNth (0 : Fin 5) ![true, true, false, false, true] = ![true, false, false, true] := by decide
      have hne1 : v ≠ lagW3 1 := fun h ↦ absurd (h ▸ hlt) (by decide)
      have hne2 : v ≠ lagW3 2 := fun h ↦ absurd (h ▸ hlt) (by decide)
      dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]; simp [e]
    · by_cases htop : v = top4V
      · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
      · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
        rw [hW23]; fin_cases q
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]
          simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]
          simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
          simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
  have h_1001 : InvSub H L (e ![true, false, false, true]) := by
    let η : Vertex 5 → K :=
      Pi.single ![false, true, false, true, true] 1 +
      Pi.single ![false, true, true, false, true] 1 +
      (-g₀ / g₂) • Pi.single ![true, true, false, false, true] 1
    have ht3_01011 : tauUp R b (Pi.single ![false, true, false, true, true] (1 : K)) 3 =
        e ![false, true, false, true] + g₀ • e (lagW3 2) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
        have hrem : Fin.removeNth (3 : Fin 5) ![false, true, false, true, true] = ![false, true, false, true] := by decide
        have hne2 : v ≠ lagW3 2 := fun h ↦ absurd (h ▸ hlt) (by decide)
        dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne2]; simp [e]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]
            simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have ht0_01011 : tauUp R b (Pi.single ![false, true, false, true, true] (1 : K)) 0 = g₀ • e (lagW3 1) := by
      funext v; simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs with h <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]; simp [g02, e]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have ht3 : tauUp R b η 3 = e ![false, true, false, true] + g₂ • e (lagW3 0) := by
      dsimp only [η]; rw [tauUp_add_02, tauUp_add_02, tauUp_smul_02, ht3_01011, ht3_01101, ht3_11001]
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg2]; ring
    have ht0 : tauUp R b η 0 = (-g₀ / g₂) • e ![true, false, false, true] := by
      dsimp only [η]; rw [tauUp_add_02, tauUp_add_02, tauUp_smul_02, ht0_01011, ht0_01101, ht0_11001]
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg2]; ring
    have htr := htrans3 η (by rw [ht3]; exact h_w6)
    rw [ht0] at htr
    have hc : -g₀ / g₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg0) hg2
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hsmul (-g₀ / g₂)⁻¹ htr
  -- Witness [12]: `11001` has `tau_3 = g₂ e1101 ∈ InvSub`, `tau_0 = e1001 + g₂ e1011 + g₂ e1101` ⇒ `e1011 ∈ InvSub`!
  have h_1011 : InvSub H L (e (lagW3 1)) := by
    have htr := htrans3 (Pi.single ![true, true, false, false, true] 1)
      (by rw [ht3_11001]; exact hsmul g₂ h_1101)
    rw [ht0_11001] at htr
    have hs := hsub (hsub htr h_1001) (hsmul g₂ h_1101)
    have heq : (e ![true, false, false, true] + g₂ • e (lagW3 1) + g₂ • e (lagW3 2)) -
        e ![true, false, false, true] - g₂ • e (lagW3 2) = g₂ • e (lagW3 1) := by
      funext v; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [heq] at hs
    simpa [smul_smul, inv_mul_cancel₀ hg2] using hsmul g₂⁻¹ hs
  -- Witness [13]: `η = 11010 - (g₂/g₀) 01110` has `tau_3 = (-g₂/g₀) e0110 + e1100 ∈ InvSub`, `tau_0 = e1010`!
  have h_1010 : InvSub H L (e ![true, false, true, false]) := by
    let η : Vertex 5 → K :=
      Pi.single ![true, true, false, true, false] 1 +
      (-g₂ / g₀) • Pi.single ![false, true, true, true, false] 1
    have ht3_11010 : tauUp R b (Pi.single ![true, true, false, true, false] (1 : K)) 3 =
        e ![true, true, false, false] + g₂ • e (lagW3 3) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
        have hrem : Fin.removeNth (3 : Fin 5) ![true, true, false, true, false] = ![true, true, false, false] := by decide
        have hne3 : v ≠ lagW3 3 := fun h ↦ absurd (h ▸ hlt) (by decide)
        dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne3]; simp [e]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]
            simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have ht3_01110 : tauUp R b (Pi.single ![false, true, true, true, false] (1 : K)) 3 =
        e ![false, true, true, false] + g₀ • e (lagW3 3) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
        have hrem : Fin.removeNth (3 : Fin 5) ![false, true, true, true, false] = ![false, true, true, false] := by decide
        have hne3 : v ≠ lagW3 3 := fun h ↦ absurd (h ▸ hlt) (by decide)
        dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne3]; simp [e]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 3 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]
            simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have ht0_11010 : tauUp R b (Pi.single ![true, true, false, true, false] (1 : K)) 0 =
        e ![true, false, true, false] + g₂ • e (lagW3 3) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_true_02 R b (by decide) (by decide) hlt]
        have hrem : Fin.removeNth (0 : Fin 5) ![true, true, false, true, false] = ![true, false, true, false] := by decide
        have hne3 : v ≠ lagW3 3 := fun h ↦ absurd (h ▸ hlt) (by decide)
        dsimp only [e]; rw [hrem, Pi.single_eq_of_ne hne3]; simp [e]
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]
            simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 2 (by decide) (by decide)]
            simp [g02, e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
    have ht0_01110 : tauUp R b (Pi.single ![false, true, true, true, false] (1 : K)) 0 = g₀ • e (lagW3 3) := by
      funext v; simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) < 4
      · rw [tauUp_lt4_single_false_02 R b (by decide) hlt]
        simp only [e, Pi.single_apply]; split_ifs with h <;>
          first | (exfalso; subst v; exact absurd hlt (by decide)) | ring
      · by_cases htop : v = top4V
        · subst htop; rw [tauUp_top]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
        · obtain ⟨q, rfl⟩ := v4_ge4_cases_02 0 v hlt htop
          rw [hW23]; fin_cases q
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_zero_02 (by decide)]; simp [e, Pi.single_apply, lagW3, top4V, w2V, _root_.funext_iff, Fin.forall_fin_succ]
          · rw [sum_w2_single_eq_zero_02 (by decide), sum_w3_single_eq_single_02 0 (by decide) (by decide)]; simp [g02, e]
    have ht3 : tauUp R b η 3 = e ![true, true, false, false] + (-g₂ / g₀) • e ![false, true, true, false] := by
      dsimp only [η]; rw [tauUp_add_02, tauUp_smul_02, ht3_11010, ht3_01110]
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    have ht0 : tauUp R b η 0 = e ![true, false, true, false] := by
      dsimp only [η]; rw [tauUp_add_02, tauUp_smul_02, ht0_11010, ht0_01110]
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hg0]; ring
    have htr := htrans3 η (by rw [ht3]; exact hadd h_1100 (hsmul (-g₂ / g₀) h_0110))
    rwa [ht0] at htr
  -- All 14 basis vectors off `{top4V, lagW3 3}` are in `InvSub H L`!
  have hsingle (u : Vertex 4) (hut : u ≠ top4V) (hu3 : u ≠ lagW3 3) : InvSub H L (e u) := by
    have hcases :
        u = ![false, false, false, false] ∨ u = ![false, false, false, true] ∨
        u = ![false, false, true, false] ∨ u = ![false, false, true, true] ∨
        u = ![false, true, false, false] ∨ u = ![false, true, false, true] ∨
        u = ![false, true, true, false] ∨ u = lagW3 0 ∨
        u = ![true, false, false, false] ∨ u = ![true, false, false, true] ∨
        u = ![true, false, true, false] ∨ u = lagW3 1 ∨
        u = ![true, true, false, false] ∨ u = lagW3 2 :=
      (show ∀ v : Vertex 4, v ≠ top4V → v ≠ lagW3 3 →
        v = ![false, false, false, false] ∨ v = ![false, false, false, true] ∨
        v = ![false, false, true, false] ∨ v = ![false, false, true, true] ∨
        v = ![false, true, false, false] ∨ v = ![false, true, false, true] ∨
        v = ![false, true, true, false] ∨ v = lagW3 0 ∨
        v = ![true, false, false, false] ∨ v = ![true, false, false, true] ∨
        v = ![true, false, true, false] ∨ v = lagW3 1 ∨
        v = ![true, true, false, false] ∨ v = lagW3 2 from by decide) u hut hu3
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h_0000
    · exact h_0001
    · exact h_0010
    · exact h_0011
    · exact h_0100
    · exact h_0101
    · exact h_0110
    · exact h_0111
    · exact h_1000
    · exact h_1001
    · exact h_1010
    · exact h_1011
    · exact h_1100
    · exact h_1101
  intro w hwtop hw3
  classical
  have hsum_mem : ∀ (s : Finset (Vertex 4)),
      (∀ u ∈ s, u ≠ top4V ∧ u ≠ lagW3 3) → InvSub H L (∑ u ∈ s, w u • e u) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp [invSub_zero]
    | cons x s' hx ih =>
      rw [Finset.sum_cons]
      have hx' := hs x (Finset.mem_cons_self x s')
      exact hadd (hsmul (w x) (hsingle x hx'.1 hx'.2))
        (ih fun u hu ↦ hs u (Finset.mem_cons_of_mem hu))
  have hw_eq : w = ∑ u ∈ (Finset.univ.erase top4V).erase (lagW3 3), w u • e u := by
    funext v; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
    by_cases hvt : v = top4V
    · subst hvt; rw [hwtop]; symm
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Pi.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu))), mul_zero]
    · by_cases hv3 : v = lagW3 3
      · subst hv3; rw [hw3]; symm
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [Pi.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase hu)), mul_zero]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; rw [Pi.single_eq_of_ne (Ne.symm huv), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_erase.mpr ⟨hv3, Finset.mem_erase.mpr ⟨hvt, Finset.mem_univ v⟩⟩) hnot
  rw [hw_eq]
  exact hsum_mem _ fun u hu ↦
    ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu), Finset.ne_of_mem_erase hu⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
