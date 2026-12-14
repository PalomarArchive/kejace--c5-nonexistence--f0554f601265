module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcOrderKill
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcZeroMobius
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcS4Tail

/-!
# World II, Subcase S2, `G ≡ 0`: Normalization, `zeroMobiusPoly` Gauge & `Jc` Bridge (`World2S2JcBridge`)

Establishes the pure-kernel bridge from World II Subcase S2 with vanishing lower gradient
(`G ≡ 0`, i.e., `∀ v ≠ top4V, clearedGradX Q v = 0`) into the `Q ∈ J_c` elimination framework:

1. **Normalized `G ≡ 0` Structure (`S2GZeroNorm Q`) & Translation Bridge (`exists_s2GZeroNorm_of_G_zero`):**
   Using `const_phi_of_G_zero` (`World2S2JcFiveVar`) and `commonTranslatePoly c` (`World2S2JcPolarity`),
   any World II S2 `AllDegCandidate Q` with `G ≡ 0` translates to `Q' = commonTranslatePoly c Q`
   satisfying `S2GZeroNorm Q'`:
   - `AllDegCandidate Q'`, `allDegAlpha Q' ≠ 0`, `allDegBeta Q' = 0`, `allDegDelta Q' = 0`,
     `allDegDisc Q' = 0`, `wronskian0 (complementPoly Q') = 0`,
     `clearedAlpha1 Q' = 0`, `clearedA1 Q' = 0`, and
   - `B' = killVarBT top4V Q'` vanishes to order `≥ 2` on the entire 4-parameter layered family
     `W_low(x₀, x₁, x₂, x₃) = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0`!
2. **Zero-Preserving Möbius Gauge (`zeroMobiusPoly lam`) Commutation & Nondegeneracy:**
   - `complementPoly_zeroMobiusPoly`: `complementPoly (zeroMobiusPoly lam P) = zeroMobiusPoly lam (complementPoly P)`.
   - `eval_killVarBT_top4V_zeroMobiusPoly` & `eval_pderiv_top4V_zeroMobiusPoly`: exact cleared
     evaluation formulas for `B_{P_lam}` and `A_{P_lam}` (showing `A_{P_lam}(w) = (∏_{v ≠ top4V} (1 + lam w_v)) * (A_P(y) + lam * B_P(y))`).
   - `zeroMobiusPoly_preserves_vanish` & `exists_zeroMobius_A_ne_on_loci`: simultaneously avoids
     vanishing of `pderiv top4V (zeroMobiusPoly lam P)` on any finite list of coordinate-zeroing
     loci where `P` does not vanish identically, while preserving all zeroing loci and keeping
     `allDegAlpha (zeroMobiusPoly lam Q') ≠ 0`!
   - `s2GZeroNorm_zeroMobiusPoly`: `zeroMobiusPoly lam` preserves `S2GZeroNorm Q'` for every `lam`
     outside the at-most-1 bad value where `allDegAlpha Q' + C lam * allDegGamma Q' = 0`.
3. **Exact `topB = 0` Theorems under `S2GZeroNorm Q'` (`[CharZero K]`):**
   - `topB_eq_zero_of_vanish_lagW3_single`: vanishing of `B'` on ANY single `{lagW3 r = 0}` forces
     `topB Q' = 0` identically on `K⁷`.
   - `topB_eq_zero_of_twin1`, `topB_eq_zero_of_twin2`, and `topB_eq_zero_of_w3Deg_ge3`: both
     surviving `s = 2` twin strata (`{(0,2),(1,2)}` and `{(1,2),(1,3)}`) and the `w3Deg ≥ 3`
     stratum force `topB Q' = 0` identically on `K⁷`!
4. **`killW3` ↔ `complementPoly` Vanishing Equivalences & `invertPoly`-Linear Exclusion:**
   - `vanish_bot_all_singV_iff_killW3_B_zero` and `vanish_all_singV_iff_killW3_Q_zero`.
   - `allDegDisc_invertPoly_linear_ne_zero`: any `invertPoly (C d + ∑ c_v X_v)` with
     `c bot4V ≠ 0` and `c top4V ≠ 0` (including the canonical `s = 2` candidate
     `invertPoly (∑ (-1)^|v| X_v)`) has `allDegDisc ≠ 0`, confirming it lies outside World II S2.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Function Cube
open scoped Classical
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

section Bridge

variable {K : Type*} [Field K]

/-! ### 1. Basic Combinatorial & Shift Helpers -/

private theorem weightFin5_eq_four_iff_br (v : Vertex 4) : weightFin5 v = 4 ↔ v = top4V := by
  revert v; decide

private theorem weightFin5_eq_zero_iff_br (v : Vertex 4) : weightFin5 v = 0 ↔ v = bot4V := by
  revert v; decide

private theorem vertexComplement_invol_br (v : Vertex 4) :
    vertexComplement (vertexComplement v) = v := by
  revert v; decide

private theorem vertexComplement_top4V_br : vertexComplement (top4V : Vertex 4) = bot4V := by decide

private theorem vertexComplement_bot4V_br : vertexComplement (bot4V : Vertex 4) = top4V := by decide

private theorem vertexComplement_lagW3_br (q : Fin 4) :
    vertexComplement (lagW3 q) = singV q := by
  revert q; decide

private theorem vertexComplement_singV_br (q : Fin 4) :
    vertexComplement (singV q) = lagW3 q := by
  revert q; decide

private theorem weight_vertexComplement_br (v : Vertex 4) :
    Cube.weight (vertexComplement v) = 4 - Cube.weight v := by
  revert v; decide

private theorem lagW3_lagW3Idx_br (v : Vertex 4) (h : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by
  revert v h; decide

theorem weight_lagW3_br (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by
  revert q; decide

theorem lagW3Idx_lagW3_br (q : Fin 4) : lagW3Idx (lagW3 q) = q := by
  revert q; decide

private theorem topProfile_eq_weightFin5_br (x₀ x₁ x₂ x₃ x₄ : K) (v : Vertex 4) :
    topProfile x₀ x₁ x₂ (fun _ ↦ x₃) x₄ v = (![x₀, x₁, x₂, x₃, x₄] : Fin 5 → K) (weightFin5 v) := by
  revert v
  intro v
  fin_cases v <;> rfl

private theorem update_topProfile_top4V_br (x₀ x₁ x₂ x₃ e₁ e₂ : K) :
    update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) e₁) top4V e₂ =
      fun v ↦ (![x₀, x₁, x₂, x₃, e₂] : Fin 5 → K) (weightFin5 v) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    rw [update_self, show weightFin5 (top4V : Vertex 4) = 4 by decide]
    rfl
  · rw [update_of_ne hv, topProfile_eq_weightFin5_br]
    have hne : weightFin5 v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff_br v).mp h4)
    generalize weightFin5 v = k at hne ⊢
    fin_cases k <;> simp_all

private theorem prod_univ_weight_br (f : Fin 5 → K) :
    (∏ v : Vertex 4, f (weightFin5 v)) = f 0 * f 1 ^ 4 * f 2 ^ 6 * f 3 ^ 4 * f 4 := by
  have hfib := (Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Vertex 4)))
    (t := (Finset.univ : Finset (Fin 5))) (g := weightFin5) (fun _ _ ↦ Finset.mem_univ _)
    (fun v ↦ f (weightFin5 v))).symm
  rw [hfib, Fin.prod_univ_five]
  have hcard : ∀ k : Fin 5, (Finset.univ.filter fun v : Vertex 4 ↦ weightFin5 v = k).card =
      (![1, 4, 6, 4, 1] : Fin 5 → ℕ) k := by decide
  have hterm (k : Fin 5) :
      (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k), f (weightFin5 v)) =
        f k ^ ((![1, 4, 6, 4, 1] : Fin 5 → ℕ) k) := by
    rw [Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2], Finset.prod_const, hcard k]
  simp only [hterm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, pow_one]

private theorem prod_erase_top4V_weight_br (f : Fin 5 → K) :
    (∏ v ∈ Finset.univ.erase top4V, f (weightFin5 v)) = f 0 * f 1 ^ 4 * f 2 ^ 6 * f 3 ^ 4 := by
  have hfib := (Finset.prod_fiberwise_of_maps_to (s := (Finset.univ.erase top4V : Finset (Vertex 4)))
    (t := (Finset.univ : Finset (Fin 5))) (g := weightFin5) (fun _ _ ↦ Finset.mem_univ _)
    (fun v ↦ f (weightFin5 v))).symm
  rw [hfib, Fin.prod_univ_five]
  have hcard : ∀ k : Fin 5, ((Finset.univ.erase top4V).filter fun v : Vertex 4 ↦ weightFin5 v = k).card =
      (![1, 4, 6, 4, 0] : Fin 5 → ℕ) k := by decide
  have hterm (k : Fin 5) :
      (∏ v ∈ (Finset.univ.erase top4V).filter (fun v : Vertex 4 ↦ weightFin5 v = k), f (weightFin5 v)) =
        f k ^ ((![1, 4, 6, 4, 0] : Fin 5 → ℕ) k) := by
    rw [Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2], Finset.prod_const, hcard k]
  simp only [hterm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
    pow_one, pow_zero, mul_one]

private theorem eval_layerPoly_eq_bilinear {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ x₄ : K) :
    eval ![x₀, x₁, x₂, x₃, x₄] (layerPoly P) =
      x₀ * x₄ * eval ![x₁, x₂, x₃] (allDegAlpha P) +
      x₀ * eval ![x₁, x₂, x₃] (allDegBeta P) +
      x₄ * eval ![x₁, x₂, x₃] (allDegGamma P) +
      eval ![x₁, x₂, x₃] (allDegDelta P) := by
  have h := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, x₃, x₄]) (layerPoly_eq_allDegDecomp hMA)
  simp only [map_add, map_mul, eval_X, eval_rename, Matrix.cons_val_zero, Matrix.cons_val_four,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at h
  have hmid : ((![x₀, x₁, x₂, x₃, x₄] : Fin 5 → K) ∘ midToFin5) = ![x₁, x₂, x₃] := by
    funext i; fin_cases i <;> rfl
  rw [hmid] at h
  linear_combination h

private theorem pderiv_eq_zero_of_degreeOf_zero_bt {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {v : σ} (h : P.degreeOf v = 0) : pderiv v P = 0 := by
  ext s
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have h0 : P.coeff (s + Finsupp.single v 1) = 0 := by
    by_contra hne
    have hle := monomial_le_degreeOf v (mem_support_iff.mpr hne)
    rw [h, Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  rw [h0, zero_mul]

private theorem eval_zero_eq_coeff_zero {σ : Type*} (P : MvPolynomial σ K) :
    eval (0 : σ → K) P = P.coeff 0 := by
  have h := congrArg (fun f : MvPolynomial σ K →+* K ↦ f P) (MvPolynomial.eval_zero (R := K) (σ := σ))
  exact h.trans (MvPolynomial.constantCoeff_eq P)

private theorem eval_shiftPolyBT_br {σ : Type*} [DecidableEq σ] (base : σ → K)
    (x : σ → K) (G : MvPolynomial σ K) :
    eval x (shiftPolyBT base G) = eval (fun u ↦ x u + base u) G := by
  unfold shiftPolyBT
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p u ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

private theorem pderiv_shiftPolyBT_br {σ : Type*} [DecidableEq σ] (base : σ → K)
    (v : σ) (G : MvPolynomial σ K) :
    pderiv v (shiftPolyBT base G) = shiftPolyBT base (pderiv v G) := by
  unfold shiftPolyBT
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p u ih =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, map_add,
      pderiv_X, pderiv_C, add_zero, eval₂_add]
    rw [ih]
    by_cases huv : u = v
    · subst huv; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne huv]

private theorem eval_eval₂_C_br {σ τ : Type*} (g : σ → MvPolynomial τ K)
    (u : τ → K) (F : MvPolynomial σ K) :
    eval u (eval₂ C g F) = eval (fun i ↦ eval u (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p i ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]

/-- Evaluation of `pderiv v (commonTranslatePoly c Q)` equals `(pderiv v Q)` evaluated at `x + c`. -/
theorem eval_pderiv_commonTranslatePoly {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (c : K) (v : Vertex 4) (x : Vertex 4 → K) :
    eval x (pderiv v (commonTranslatePoly c Q)) = eval (fun u ↦ x u + c) (pderiv v Q) := by
  have hdeg' : (commonTranslatePoly c Q).degreeOf v ≤ 1 := by
    unfold commonTranslatePoly AffineCubeConjugacy.substitute
    conv_lhs => rw [Q.as_sum, map_sum]
    refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    rw [monomial_eq, map_mul, bind₁_C_right, Finsupp.prod, map_prod]
    refine (degreeOf_mul_le v _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_prod_le v _ _).trans ?_
    have hterm : ∀ u ∈ d.support,
        (bind₁ (fun w ↦ C ((fun _ ↦ (1 : K)) w) * X w + C ((fun _ ↦ c) w)) ((X u : MvPolynomial (Vertex 4) K) ^ d u)).degreeOf v ≤
        if u = v then d v else 0 := fun u _ ↦ by
      rw [map_pow, bind₁_X_right, map_one, one_mul]
      refine (degreeOf_pow_le v _ _).trans ?_
      have h1 : (X u + C c : MvPolynomial (Vertex 4) K).degreeOf v ≤ if u = v then 1 else 0 := by
        refine (degreeOf_add_le v _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
        rw [degreeOf_X]
        by_cases h : u = v
        · subst h; simp
        · simp [h, Ne.symm h]
      calc d u * (X u + C c : MvPolynomial (Vertex 4) K).degreeOf v
          ≤ d u * (if u = v then 1 else 0) := Nat.mul_le_mul_left _ h1
        _ = if u = v then d v else 0 := by by_cases h : u = v <;> simp [h]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact (monomial_le_degreeOf v hd).trans (hMA v)
    · exact Nat.zero_le 1
  have h1 := eval_update_of_degreeOf_le_one hdeg' x (x v + 1)
  have h0 := eval_update_of_degreeOf_le_one hdeg' x (x v)
  rw [update_eq_self] at h0
  have h1' := eval_update_of_degreeOf_le_one (hMA v) (fun u ↦ x u + c) (x v + c + 1)
  have h0' := eval_update_of_degreeOf_le_one (hMA v) (fun u ↦ x u + c) (x v + c)
  have hself' : update (fun u ↦ x u + c) v (x v + c) = fun u ↦ x u + c := update_eq_self v (fun u ↦ x u + c)
  rw [hself'] at h0'
  rw [eval_commonTranslatePoly] at h1 h0
  have harg : (fun u ↦ update x v (x v + 1) u + c) = update (fun u ↦ x u + c) v (x v + c + 1) := by
    funext u; by_cases hu : u = v
    · subst hu; simp; ring
    · simp [hu]
  rw [harg] at h1
  linear_combination (h1' - h0') - (h1 - h0)

/-- Evaluation of `allDegAlpha/Beta/Gamma/Delta` on `commonTranslatePoly c Q`! -/
theorem eval_allDegDelta_commonTranslatePoly {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (c : K) (m : Fin 3 → K) :
    eval m (allDegDelta (commonTranslatePoly c Q)) =
      c * c * eval (fun i ↦ m i + c) (allDegAlpha Q) +
      c * eval (fun i ↦ m i + c) (allDegBeta Q) +
      c * eval (fun i ↦ m i + c) (allDegGamma Q) +
      eval (fun i ↦ m i + c) (allDegDelta Q) := by
  rw [eval_allDegDelta, eval_layerPoly, eval_commonTranslatePoly]
  have harg : (fun v : Vertex 4 ↦ (![0, m 0, m 1, m 2, 0] : Fin 5 → K) (weightFin5 v) + c) =
      fun v : Vertex 4 ↦ (![c, m 0 + c, m 1 + c, m 2 + c, c] : Fin 5 → K) (weightFin5 v) := by
    funext v; generalize weightFin5 v = k; fin_cases k <;> simp
  rw [harg, ← eval_layerPoly, eval_layerPoly_eq_bilinear hMA]
  have hm : (fun i : Fin 3 ↦ m i + c) = ![m 0 + c, m 1 + c, m 2 + c] := by
    funext i; fin_cases i <;> rfl
  rw [hm]

theorem eval_allDegBeta_commonTranslatePoly {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (c : K) (m : Fin 3 → K) :
    eval m (allDegBeta (commonTranslatePoly c Q)) =
      c * eval (fun i ↦ m i + c) (allDegAlpha Q) + eval (fun i ↦ m i + c) (allDegBeta Q) := by
  rw [eval_allDegBeta, eval_layerPoly, eval_layerPoly, eval_commonTranslatePoly, eval_commonTranslatePoly]
  have h1 : (fun v : Vertex 4 ↦ (![1, m 0, m 1, m 2, 0] : Fin 5 → K) (weightFin5 v) + c) =
      fun v : Vertex 4 ↦ (![1 + c, m 0 + c, m 1 + c, m 2 + c, c] : Fin 5 → K) (weightFin5 v) := by
    funext v; generalize weightFin5 v = k; fin_cases k <;> simp
  have h0 : (fun v : Vertex 4 ↦ (![0, m 0, m 1, m 2, 0] : Fin 5 → K) (weightFin5 v) + c) =
      fun v : Vertex 4 ↦ (![c, m 0 + c, m 1 + c, m 2 + c, c] : Fin 5 → K) (weightFin5 v) := by
    funext v; generalize weightFin5 v = k; fin_cases k <;> simp
  rw [h1, h0, ← eval_layerPoly, ← eval_layerPoly, eval_layerPoly_eq_bilinear hMA, eval_layerPoly_eq_bilinear hMA]
  have hm : (fun i : Fin 3 ↦ m i + c) = ![m 0 + c, m 1 + c, m 2 + c] := by
    funext i; fin_cases i <;> rfl
  rw [hm]; ring

theorem eval_allDegGamma_commonTranslatePoly {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (c : K) (m : Fin 3 → K) :
    eval m (allDegGamma (commonTranslatePoly c Q)) =
      c * eval (fun i ↦ m i + c) (allDegAlpha Q) + eval (fun i ↦ m i + c) (allDegGamma Q) := by
  rw [eval_allDegGamma, eval_layerPoly, eval_layerPoly, eval_commonTranslatePoly, eval_commonTranslatePoly]
  have h1 : (fun v : Vertex 4 ↦ (![0, m 0, m 1, m 2, 1] : Fin 5 → K) (weightFin5 v) + c) =
      fun v : Vertex 4 ↦ (![c, m 0 + c, m 1 + c, m 2 + c, 1 + c] : Fin 5 → K) (weightFin5 v) := by
    funext v; generalize weightFin5 v = k; fin_cases k <;> simp
  have h0 : (fun v : Vertex 4 ↦ (![0, m 0, m 1, m 2, 0] : Fin 5 → K) (weightFin5 v) + c) =
      fun v : Vertex 4 ↦ (![c, m 0 + c, m 1 + c, m 2 + c, c] : Fin 5 → K) (weightFin5 v) := by
    funext v; generalize weightFin5 v = k; fin_cases k <;> simp
  rw [h1, h0, ← eval_layerPoly, ← eval_layerPoly, eval_layerPoly_eq_bilinear hMA, eval_layerPoly_eq_bilinear hMA]
  have hm : (fun i : Fin 3 ↦ m i + c) = ![m 0 + c, m 1 + c, m 2 + c] := by
    funext i; fin_cases i <;> rfl
  rw [hm]; ring

theorem eval_allDegAlpha_commonTranslatePoly {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (c : K) (m : Fin 3 → K) :
    eval m (allDegAlpha (commonTranslatePoly c Q)) =
      eval (fun i ↦ m i + c) (allDegAlpha Q) := by
  rw [eval_allDegAlpha, eval_layerPoly, eval_layerPoly, eval_layerPoly, eval_layerPoly,
    eval_commonTranslatePoly, eval_commonTranslatePoly, eval_commonTranslatePoly, eval_commonTranslatePoly]
  have h11 : (fun v : Vertex 4 ↦ (![1, m 0, m 1, m 2, 1] : Fin 5 → K) (weightFin5 v) + c) =
      fun v : Vertex 4 ↦ (![1 + c, m 0 + c, m 1 + c, m 2 + c, 1 + c] : Fin 5 → K) (weightFin5 v) := by
    funext v; generalize weightFin5 v = k; fin_cases k <;> simp
  have h10 : (fun v : Vertex 4 ↦ (![1, m 0, m 1, m 2, 0] : Fin 5 → K) (weightFin5 v) + c) =
      fun v : Vertex 4 ↦ (![1 + c, m 0 + c, m 1 + c, m 2 + c, c] : Fin 5 → K) (weightFin5 v) := by
    funext v; generalize weightFin5 v = k; fin_cases k <;> simp
  have h01 : (fun v : Vertex 4 ↦ (![0, m 0, m 1, m 2, 1] : Fin 5 → K) (weightFin5 v) + c) =
      fun v : Vertex 4 ↦ (![c, m 0 + c, m 1 + c, m 2 + c, 1 + c] : Fin 5 → K) (weightFin5 v) := by
    funext v; generalize weightFin5 v = k; fin_cases k <;> simp
  have h00 : (fun v : Vertex 4 ↦ (![0, m 0, m 1, m 2, 0] : Fin 5 → K) (weightFin5 v) + c) =
      fun v : Vertex 4 ↦ (![c, m 0 + c, m 1 + c, m 2 + c, c] : Fin 5 → K) (weightFin5 v) := by
    funext v; generalize weightFin5 v = k; fin_cases k <;> simp
  rw [h11, h10, h01, h00, ← eval_layerPoly, ← eval_layerPoly, ← eval_layerPoly, ← eval_layerPoly,
    eval_layerPoly_eq_bilinear hMA, eval_layerPoly_eq_bilinear hMA,
    eval_layerPoly_eq_bilinear hMA, eval_layerPoly_eq_bilinear hMA]
  have hm : (fun i : Fin 3 ↦ m i + c) = ![m 0 + c, m 1 + c, m 2 + c] := by
    funext i; fin_cases i <;> rfl
  rw [hm]; ring

/-- Order `≥ 2` vanishing criterion for `shiftPolyBT`: `eval base F = 0` and all first partials
`eval base (pderiv v F) = 0` imply `homogPartBT r (shiftPolyBT base F) = 0` for all `r < 2`. -/
theorem homogPartBT_lt_two_eq_zero_of_eval_and_pderiv {σ : Type*} [DecidableEq σ] [Fintype σ]
    (base : σ → K) {F : MvPolynomial σ K}
    (h0 : eval base F = 0) (h1 : ∀ v : σ, eval base (pderiv v F) = 0) :
    ∀ r < 2, homogPartBT r (shiftPolyBT base F) = 0 := by
  have hcoeff0 : (shiftPolyBT base F).coeff 0 = 0 := by
    have h := eval_zero_eq_coeff_zero (shiftPolyBT base F)
    rw [eval_shiftPolyBT_br] at h
    have harg : (fun u ↦ (0 : σ → K) u + base u) = base := funext fun u ↦ zero_add (base u)
    rw [harg, h0] at h
    exact h.symm
  have hcoeff1 (v : σ) : (shiftPolyBT base F).coeff (Finsupp.single v 1) = 0 := by
    have h := eval_zero_eq_coeff_zero (pderiv v (shiftPolyBT base F))
    have hc : (pderiv v (shiftPolyBT base F)).coeff 0 = (shiftPolyBT base F).coeff (Finsupp.single v 1) := by
      rw [coeff_pderiv]; simp
    rw [hc, pderiv_shiftPolyBT_br, eval_shiftPolyBT_br] at h
    have harg : (fun u ↦ (0 : σ → K) u + base u) = base := funext fun u ↦ zero_add (base u)
    rw [harg, h1 v] at h
    exact h.symm
  intro r hr
  ext s
  rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hs
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · have hs0 : s = 0 := Finsupp.ext fun u ↦ by
        by_contra hu
        have hpos : 0 < s u := Nat.pos_of_ne_zero hu
        have hmem : u ∈ s.support := Finsupp.mem_support_iff.mpr hu
        have hle : s u ≤ s.sum (fun _ e ↦ e) := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hmem
        omega
      rw [hs0]; exact hcoeff0
    · have hne : s.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : s.sum (fun _ e ↦ e) = 0 := by rw [Finsupp.sum, hempty, Finset.sum_empty]
        omega
      obtain ⟨v, hv⟩ := hne
      have hsv : 1 ≤ s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hle : s v ≤ s.sum (fun _ e ↦ e) := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hv
      have hsv1 : s v = 1 := by omega
      have hs_eq : s = Finsupp.single v 1 := Finsupp.ext fun u ↦ by
        by_cases huv : u = v
        · subst huv; simp [hsv1]
        · rw [Finsupp.single_eq_of_ne huv]
          by_contra hu
          have hmem : u ∈ s.support := Finsupp.mem_support_iff.mpr hu
          have hpair : s v + s u ≤ s.sum (fun _ e ↦ e) := by
            have hsub : ({v, u} : Finset σ) ⊆ s.support := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun w ↦ s w) (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm huv)] at h1
          have hpos : 1 ≤ s u := Nat.pos_of_ne_zero hu
          omega
      rw [hs_eq]; exact hcoeff1 v
  · rfl

/-! ### 2. Normalized World II S2 + `G ≡ 0` Structure & Translation Bridge -/

/-- **Normalized World II Subcase S2 + `G ≡ 0` predicate (`φ ≡ 0`):**
holds after `commonTranslatePoly c` from `const_phi_of_G_zero`! -/
structure S2GZeroNorm (Q : MvPolynomial (Vertex 4) K) : Prop where
  cand : AllDegCandidate Q
  alpha_ne : allDegAlpha Q ≠ 0
  beta_eq : allDegBeta Q = 0
  delta_eq : allDegDelta Q = 0
  disc_eq : allDegDisc Q = 0
  wronskian0_rev : wronskian0 (complementPoly Q) = 0
  clearedAlpha1_eq : clearedAlpha1 Q = 0
  clearedA1_eq : clearedA1 Q = 0
  B_vanish_Wlow : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
    homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0

/-- Value and the weight-2 and weight-3 first partials of `B` vanish on `W_low`. -/
def BVanishWlow23 (Q : MvPolynomial (Vertex 4) K) : Prop :=
  (∀ x₀ x₁ x₂ x₃ : K,
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q) = 0) ∧
  (∀ x₀ x₁ x₂ x₃ : K, ∀ v : Vertex 4, Cube.weight v = 2 ∨ Cube.weight v = 3 →
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (killVarBT top4V Q)) = 0)

/-- Strong diagonal order-two vanishing implies the restricted first-jet predicate. -/
theorem bVanishWlow23_of_homog {Q : MvPolynomial (Vertex 4) K}
    (hB : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
        (killVarBT top4V Q)) = 0) : BVanishWlow23 Q := by
  constructor
  · intro x₀ x₁ x₂ x₃
    have h0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff 0)
      (hB x₀ x₁ x₂ x₃ 0 (by decide))
    rw [coeff_homogPartBT, ite_eq_left (by simp), AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at h0
    have he := eval_zero_eq_coeff_zero
      (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q))
    rw [h0, eval_shiftPolyBT_br] at he
    simpa [zero_add] using he
  · intro x₀ x₁ x₂ x₃ v _
    have h1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦
      p.coeff (Finsupp.single v 1)) (hB x₀ x₁ x₂ x₃ 1 (by decide))
    rw [coeff_homogPartBT, ite_eq_left (by simp), AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at h1
    have hc : (pderiv v (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
        (killVarBT top4V Q))).coeff 0 = 0 := by
      rw [coeff_pderiv]
      simp [h1]
    have he := eval_zero_eq_coeff_zero
      (pderiv v (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)))
    rw [hc, pderiv_shiftPolyBT_br, eval_shiftPolyBT_br] at he
    simpa [zero_add] using he

/-- The constant coefficient of the shifted polynomial is its value at the base. -/
theorem BVanishWlow23.coeff_zero {Q : MvPolynomial (Vertex 4) K}
    (hB : BVanishWlow23 Q) (x₀ x₁ x₂ x₃ : K) :
    (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)).coeff 0 = 0 := by
  have he := eval_zero_eq_coeff_zero
    (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q))
  rw [eval_shiftPolyBT_br] at he
  have harg : (fun u ↦ (0 : Vertex 4 → K) u +
      topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 u) =
      topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := funext fun _ ↦ zero_add _
  rw [harg, hB.1 x₀ x₁ x₂ x₃] at he
  exact he.symm

/-- Only the selected weight-2 and weight-3 linear coefficients are asserted zero. -/
theorem BVanishWlow23.coeff_single {Q : MvPolynomial (Vertex 4) K}
    (hB : BVanishWlow23 Q) (x₀ x₁ x₂ x₃ : K) (v : Vertex 4)
    (hv : Cube.weight v = 2 ∨ Cube.weight v = 3) :
    (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
      (killVarBT top4V Q)).coeff (Finsupp.single v 1) = 0 := by
  have he := eval_zero_eq_coeff_zero
    (pderiv v (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)))
  have hc : (pderiv v (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
      (killVarBT top4V Q))).coeff 0 =
      (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
        (killVarBT top4V Q)).coeff (Finsupp.single v 1) := by
    rw [coeff_pderiv]
    simp
  rw [hc, pderiv_shiftPolyBT_br, eval_shiftPolyBT_br] at he
  have harg : (fun u ↦ (0 : Vertex 4 → K) u +
      topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 u) =
      topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := funext fun _ ↦ zero_add _
  rw [harg, hB.2 x₀ x₁ x₂ x₃ v hv] at he
  exact he.symm

/-- Degree below two requires only the value and the supported first partials. -/
theorem BVanishWlow23.coeff_of_tot_lt_two {Q : MvPolynomial (Vertex 4) K}
    (hB : BVanishWlow23 Q) (x₀ x₁ x₂ x₃ : K) (s : Vertex 4 →₀ ℕ)
    (hs : s.sum (fun _ n ↦ n) < 2)
    (h23 : ∀ v ∈ s.support, Cube.weight v = 2 ∨ Cube.weight v = 3) :
    (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)).coeff s = 0 := by
  rcases (by omega : s.sum (fun _ n ↦ n) = 0 ∨ s.sum (fun _ n ↦ n) = 1) with hs0 | hs1
  · have hz : s = 0 := Finsupp.ext fun v ↦ by
      by_contra hv
      have hpos : 0 < s v := Nat.pos_of_ne_zero hv
      have hmem : v ∈ s.support := Finsupp.mem_support_iff.mpr hv
      have hle : s v ≤ s.sum (fun _ n ↦ n) :=
        Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    rw [hz]
    exact hB.coeff_zero x₀ x₁ x₂ x₃
  · obtain ⟨v, hv⟩ := (Finsupp.sum_eq_one_iff s).mp hs1
    have hmem : v ∈ s.support := by rw [hv]; simp
    rw [hv]
    exact hB.coeff_single x₀ x₁ x₂ x₃ v (h23 v hmem)

/-- The five fields consumed by the two normalized closure links. -/
structure S2GZeroNorm23 (Q : MvPolynomial (Vertex 4) K) : Prop where
  cand : AllDegCandidate Q
  alpha_ne : allDegAlpha Q ≠ 0
  beta_eq : allDegBeta Q = 0
  clearedA1_eq : clearedA1 Q = 0
  B_vanish_Wlow23 : BVanishWlow23 Q

/-- Compatibility with the original, stronger normalization bundle. -/
theorem S2GZeroNorm.to23 {Q : MvPolynomial (Vertex 4) K}
    (h : S2GZeroNorm Q) : S2GZeroNorm23 Q :=
  ⟨h.cand, h.alpha_ne, h.beta_eq, h.clearedA1_eq,
    bVanishWlow23_of_homog h.B_vanish_Wlow⟩

set_option maxHeartbeats 400000 in
/-- **World II S2 + `G ≡ 0` Normalization Bridge (`[CharZero K]`):**
Given any World II S2 `AllDegCandidate Q` whose lower gradient `clearedGradX Q v` vanishes for
all `v ≠ top4V` (`G ≡ 0`), there exists `c : K` such that `Q' := commonTranslatePoly c Q`
satisfies `S2GZeroNorm Q'`! -/
theorem exists_s2GZeroNorm_of_G_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0)
    (hG0 : ∀ v : Vertex 4, v ≠ top4V → clearedGradX Q v = 0) :
    ∃ c : K, S2GZeroNorm (commonTranslatePoly c Q) := by
  have hMA := hC.multiAffine
  have hG0_eval : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      eval x (allDegA Q) ≠ 0 → ∀ v : Vertex 4, v ≠ top4V →
        eval (splitProfX Q x) (pderiv v Q) = 0 := fun x hαx _ v hv ↦ by
    have h1 := eval_clearedGradX Q v x hαx
    rw [hG0 v hv, map_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
  obtain ⟨c, hβc, hδc⟩ := const_phi_of_G_zero hMA hα hΔ hW0 hG0_eval
  refine ⟨c, ?_⟩
  set Q' := commonTranslatePoly c Q
  have hC' : AllDegCandidate Q' := allDegCandidate_commonTranslatePoly hC c
  have hMA' : IsMultiAffine Q' := hC'.multiAffine
  have hα' : allDegAlpha Q' ≠ 0 := by
    obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hα
    intro h0
    have he := congrArg (MvPolynomial.eval (fun i : Fin 3 ↦ m i - c)) h0
    rw [map_zero, eval_allDegAlpha_commonTranslatePoly hMA c] at he
    have harg : (fun i : Fin 3 ↦ m i - c + c) = m := funext fun i ↦ sub_add_cancel (m i) c
    rw [harg] at he; exact hm he
  have hβ' : allDegBeta Q' = 0 := MvPolynomial.funext fun m ↦ by
    rw [map_zero, eval_allDegBeta_commonTranslatePoly hMA c, hβc, map_mul, map_neg, eval_C]
    ring
  have hδ' : allDegDelta Q' = 0 := MvPolynomial.funext fun m ↦ by
    rw [map_zero, eval_allDegDelta_commonTranslatePoly hMA c, hβc, hδc]
    simp only [map_mul, map_neg, eval_C]; ring
  have hΔ' : allDegDisc Q' = 0 := by unfold allDegDisc; rw [hβ', hδ']; ring
  -- `wronskian0 (complementPoly Q') = 0` from `wronskian0 (complementPoly Q) = 0`:
  have hW0R' : wronskian0 (complementPoly Q') = 0 := by
    have hsh3 (F : MvPolynomial (Fin 3) K) (G : MvPolynomial (Fin 3) K)
        (hFG : ∀ m : Fin 3 → K, eval m G = eval (fun i ↦ m i + c) F) (k : Fin 3) (m : Fin 3 → K) :
        eval m (pderiv k G) = eval (fun i ↦ m i + c) (pderiv k F) := by
      have hG_eq : G = shiftPolyBT (fun _ : Fin 3 ↦ c) F := MvPolynomial.funext fun u ↦ by
        rw [hFG u, eval_shiftPolyBT_br]
      rw [hG_eq, pderiv_shiftPolyBT_br, eval_shiftPolyBT_br]
    have hαR_ev (m : Fin 3 → K) : eval m (allDegAlpha (complementPoly Q')) =
        eval (fun i ↦ m i + c) (allDegAlpha (complementPoly Q)) := by
      rw [allDegAlpha_complementPoly, allDegAlpha_complementPoly, eval_rename, eval_rename,
        eval_allDegAlpha_commonTranslatePoly hMA c]
      rfl
    have hβR_ev (m : Fin 3 → K) : eval m (allDegBeta (complementPoly Q')) =
        eval (fun i ↦ m i + c) (allDegBeta (complementPoly Q)) +
        c * eval (fun i ↦ m i + c) (allDegAlpha (complementPoly Q)) := by
      rw [allDegBeta_complementPoly, allDegBeta_complementPoly, allDegAlpha_complementPoly,
        eval_rename, eval_rename, eval_rename, eval_allDegGamma_commonTranslatePoly hMA c]
      change c * eval ((fun i ↦ m i + c) ∘ Fin.rev) (allDegAlpha Q) +
          eval ((fun i ↦ m i + c) ∘ Fin.rev) (allDegGamma Q) = _
      ring
    have hpd_αR (m : Fin 3 → K) := hsh3 _ _ hαR_ev 0 m
    have hpd_βR (m : Fin 3 → K) : eval m (pderiv 0 (allDegBeta (complementPoly Q'))) =
        eval (fun i ↦ m i + c) (pderiv 0 (allDegBeta (complementPoly Q))) +
        c * eval (fun i ↦ m i + c) (pderiv 0 (allDegAlpha (complementPoly Q))) := by
      have h1 := hsh3 (allDegBeta (complementPoly Q) + C c * allDegAlpha (complementPoly Q))
        (allDegBeta (complementPoly Q'))
        (fun u ↦ by rw [hβR_ev u, map_add, map_mul, eval_C]) 0 m
      rw [h1, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, map_mul, eval_C]
    refine MvPolynomial.funext fun m ↦ ?_
    rw [map_zero]; unfold wronskian0
    rw [map_sub, map_mul, map_mul, hαR_ev m, hβR_ev m, hpd_αR m, hpd_βR m]
    have h0 := congrArg (MvPolynomial.eval (fun i ↦ m i + c)) hW0R
    rw [map_zero] at h0; unfold wronskian0 at h0
    rw [map_sub, map_mul, map_mul] at h0
    linear_combination h0
  have hmid_add (x : Fin 4 → K) : midTriple (fun i ↦ x i + c) = fun i ↦ midTriple x i + c := by
    funext i; fin_cases i <;> rfl
  -- Helper: `shift4Val Q (fun i ↦ x i + c) = fun i ↦ shift4Val Q' x i + c`!
  have hshift_eq (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q') ≠ 0) :
      shift4Val Q (fun i ↦ x i + c) = fun i ↦ shift4Val Q' x i + c := by
    have hαx_Q : eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) ≠ 0 := by
      rw [hmid_add]; rwa [eval_allDegAlpha_commonTranslatePoly hMA c] at hαx
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change -eval (midTriple (fun i ↦ x i + c)) (allDegBeta Q) /
          eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) =
        -eval (midTriple x) (allDegBeta Q') / eval (midTriple x) (allDegAlpha Q') + c
      have hβx : eval (midTriple x) (allDegBeta Q') = 0 := by rw [hβ', map_zero]
      have hβQ : eval (midTriple (fun i ↦ x i + c)) (allDegBeta Q) =
          -c * eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) := by
        rw [hβc, map_mul, map_neg, eval_C]
      rw [hβx, hβQ]; field_simp [hαx, hαx_Q]; ring
  have hα4_ne : rename Fin.succ (allDegAlpha Q') ≠ 0 := fun h0 ↦
    hα' (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hα1' : clearedAlpha1 Q' = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4_ne fun x hx ↦ ?_
    have hmid : (x ∘ Fin.succ) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    rw [eval_rename, hmid] at hx
    have hαx_Q : eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) ≠ 0 := by
      rw [hmid_add]; rwa [eval_allDegAlpha_commonTranslatePoly hMA c] at hx
    rw [eval_clearedAlpha1 Q' x hx]
    have h0 := congrArg (MvPolynomial.eval (fun i ↦ x i + c)) hα1
    rw [map_zero, eval_clearedAlpha1 Q _ hαx_Q] at h0
    have h0' := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx_Q)
    rw [hshift_eq x hx] at h0'
    have hmid_sh : midTriple (fun i ↦ shift4Val Q' x i + c) = fun i ↦ midTriple (shift4Val Q' x) i + c := by
      funext i; fin_cases i <;> rfl
    rw [hmid_sh, ← eval_allDegAlpha_commonTranslatePoly hMA c] at h0'
    rw [h0', mul_zero]
  have hA1' : clearedA1 Q' = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4_ne fun x hx ↦ ?_
    have hmid : (x ∘ Fin.succ) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    rw [eval_rename, hmid] at hx
    have hαx_Q : eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) ≠ 0 := by
      rw [hmid_add]; rwa [eval_allDegAlpha_commonTranslatePoly hMA c] at hx
    rw [eval_clearedA1 Q' x hx]
    have h0 := congrArg (MvPolynomial.eval (fun i ↦ x i + c)) hA1
    rw [map_zero, eval_clearedA1 Q _ hαx_Q] at h0
    have h0' := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx_Q)
    rw [hshift_eq x hx] at h0'
    have hA_eq : eval (shift4Val Q' x) (allDegA Q') = eval (fun i ↦ shift4Val Q' x i + c) (allDegA Q) := by
      unfold allDegA
      simp only [map_add, map_mul, eval_rename, eval_X]
      have hs1 : (shift4Val Q' x ∘ Fin.succ) = midTriple (shift4Val Q' x) := funext fun i ↦ by fin_cases i <;> rfl
      have hs2 : ((fun i ↦ shift4Val Q' x i + c) ∘ Fin.succ) = fun i ↦ midTriple (shift4Val Q' x) i + c :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hs1, hs2, eval_allDegAlpha_commonTranslatePoly hMA c, eval_allDegGamma_commonTranslatePoly hMA c]
      ring
    rw [hA_eq, h0', mul_zero]
  -- `B' = killVarBT top4V Q'` vanishes to order `≥ 2` on `W_low(x₀, x₁, x₂, x₃)`!
  have hB_vanish : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q')) = 0 := by
    have hB0 (x₀ x₁ x₂ x₃ : K) :
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q') = 0 := by
      rw [eval_killVarBT]
      have hupd : update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) top4V 0 =
          topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
        rw [update_eq_iff]; refine ⟨by simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide], fun _ _ ↦ rfl⟩
      rw [hupd]
      have harg : topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 =
          fun v : Vertex 4 ↦ (![x₀, x₁, x₂, x₃, 0] : Fin 5 → K) (weightFin5 v) :=
        funext (topProfile_eq_weightFin5_br x₀ x₁ x₂ x₃ 0)
      rw [harg, ← eval_layerPoly, eval_layerPoly_eq_bilinear hMA']
      rw [hβ', hδ']; simp
    have hB1 (v : Vertex 4) (x₀ x₁ x₂ x₃ : K) :
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (killVarBT top4V Q')) = 0 := by
      by_cases hv : v = top4V
      · subst hv
        have hpd0 : pderiv top4V (killVarBT top4V Q') = 0 :=
          pderiv_eq_zero_of_degreeOf_zero_bt (degreeOf_killVarBT_self top4V Q')
        rw [hpd0, map_zero]
      · have hpd_eq (x : Fin 4 → K) :
            eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v (killVarBT top4V Q')) =
              eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v Q') := by
          have h1 := eval_update_of_degreeOf_le_one (hMA' v) (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0)
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 v + 1)
          have h0 := eval_update_of_degreeOf_le_one (hMA' v) (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0)
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 v)
          have h1' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le top4V v Q').trans (hMA' v))
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0)
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 v + 1)
          have h0' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le top4V v Q').trans (hMA' v))
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0)
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 v)
          have htop0 : topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 top4V = 0 := by
            simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide]
          have hupd_k (t : K) :
              update (update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) v t) top4V 0 =
                update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) v t := by
            rw [update_eq_iff]; refine ⟨by rw [update_of_ne (Ne.symm hv), htop0], fun _ _ ↦ rfl⟩
          rw [eval_killVarBT, eval_killVarBT, hupd_k, hupd_k] at h1' h0'
          linear_combination (h1 - h0) - (h1' - h0')
        let P4 : MvPolynomial (Fin 4) K :=
          eval₂ C (fun u : Vertex 4 ↦
            if weightFin5 u = 0 then X 0
            else if weightFin5 u = 1 then X 1
            else if weightFin5 u = 2 then X 2
            else if weightFin5 u = 3 then X 3
            else 0) (pderiv v Q')
        have hev_P4 (x : Fin 4 → K) :
            eval x P4 = eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v Q') := by
          dsimp only [P4]
          rw [eval_eval₂_C_br]
          refine congrArg (fun f ↦ eval f (pderiv v Q')) (funext fun u ↦ ?_)
          rw [topProfile_eq_weightFin5_br]
          generalize weightFin5 u = k; fin_cases k <;> simp
        have hP4_zero : P4 = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4_ne fun x hx ↦ ?_
          have hmid : (x ∘ Fin.succ) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
          rw [eval_rename, hmid] at hx
          have hαx_Q : eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) ≠ 0 := by
            rw [hmid_add]; rwa [eval_allDegAlpha_commonTranslatePoly hMA c] at hx
          rw [hev_P4 x, eval_pderiv_commonTranslatePoly hMA c v]
          have hprof : (fun u ↦ topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 u + c) =
              splitProfX Q (fun i ↦ x i + c) := by
            funext u
            rw [splitProfX_eq_weightFin5, topProfile_eq_weightFin5_br]
            dsimp only
            have hβQ : eval (midTriple (fun i ↦ x i + c)) (allDegBeta Q) =
                -c * eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) := by
              rw [hβc, map_mul, map_neg, eval_C]
            have h4 : x4Val Q (fun i ↦ x i + c) = c := by
              dsimp only [x4Val]; rw [hβQ]; field_simp [hαx_Q]
            have hcases : weightFin5 u = 0 ∨ weightFin5 u = 1 ∨ weightFin5 u = 2 ∨
                weightFin5 u = 3 ∨ weightFin5 u = 4 := by
              generalize weightFin5 u = k; fin_cases k <;> simp
            rcases hcases with h | h | h | h | h <;>
              rw [h, h4] <;>
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail,
                Function.comp_apply, Matrix.cons_val_succ, zero_add]
          rw [hprof]
          have hg := eval_clearedGradX Q v (fun i ↦ x i + c) hαx_Q
          rw [hG0 v hv, map_zero] at hg
          exact (mul_eq_zero.mp hg.symm).resolve_left (pow_ne_zero _ hαx_Q)
        have he := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, x₃]) hP4_zero
        rw [map_zero, hev_P4] at he
        have hpd := hpd_eq ![x₀, x₁, x₂, x₃]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at hpd he
        rw [hpd]; exact he
    intro x₀ x₁ x₂ x₃
    exact homogPartBT_lt_two_eq_zero_of_eval_and_pderiv
      (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (hB0 x₀ x₁ x₂ x₃) (fun v ↦ hB1 v x₀ x₁ x₂ x₃)
  exact ⟨hC', hα', hβ', hδ', hΔ', hW0R', hα1', hA1', hB_vanish⟩

set_option maxHeartbeats 400000 in
/-- Normalize using only the gradients on weights 2 and 3. -/
theorem exists_s2GZeroNorm23_of_G23_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0)
    (hA1 : clearedA1 Q = 0)
    (hG0 : ∀ v : Vertex 4, Cube.weight v = 2 ∨ Cube.weight v = 3 → clearedGradX Q v = 0) :
    ∃ c : K, S2GZeroNorm23 (commonTranslatePoly c Q) := by
  have hMA := hC.multiAffine
  have hG0_eval : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      eval x (allDegA Q) ≠ 0 → ∀ v : Vertex 4, Cube.weight v = 2 ∨ Cube.weight v = 3 →
        eval (splitProfX Q x) (pderiv v Q) = 0 := fun x hαx _ v hv ↦ by
    have h1 := eval_clearedGradX Q v x hαx
    rw [hG0 v hv, map_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
  obtain ⟨c, hβc, hδc⟩ := const_phi_of_G23_zero hMA hα hΔ hW0 hG0_eval
  refine ⟨c, ?_⟩
  set Q' := commonTranslatePoly c Q
  have hC' : AllDegCandidate Q' := allDegCandidate_commonTranslatePoly hC c
  have hMA' : IsMultiAffine Q' := hC'.multiAffine
  have hα' : allDegAlpha Q' ≠ 0 := by
    obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hα
    intro h0
    have he := congrArg (MvPolynomial.eval (fun i : Fin 3 ↦ m i - c)) h0
    rw [map_zero, eval_allDegAlpha_commonTranslatePoly hMA c] at he
    have harg : (fun i : Fin 3 ↦ m i - c + c) = m := funext fun i ↦ sub_add_cancel (m i) c
    rw [harg] at he; exact hm he
  have hβ' : allDegBeta Q' = 0 := MvPolynomial.funext fun m ↦ by
    rw [map_zero, eval_allDegBeta_commonTranslatePoly hMA c, hβc, map_mul, map_neg, eval_C]
    ring
  have hδ' : allDegDelta Q' = 0 := MvPolynomial.funext fun m ↦ by
    rw [map_zero, eval_allDegDelta_commonTranslatePoly hMA c, hβc, hδc]
    simp only [map_mul, map_neg, eval_C]; ring
  have hΔ' : allDegDisc Q' = 0 := by unfold allDegDisc; rw [hβ', hδ']; ring
  have hmid_add (x : Fin 4 → K) : midTriple (fun i ↦ x i + c) = fun i ↦ midTriple x i + c := by
    funext i; fin_cases i <;> rfl
  -- Helper: `shift4Val Q (fun i ↦ x i + c) = fun i ↦ shift4Val Q' x i + c`!
  have hshift_eq (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q') ≠ 0) :
      shift4Val Q (fun i ↦ x i + c) = fun i ↦ shift4Val Q' x i + c := by
    have hαx_Q : eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) ≠ 0 := by
      rw [hmid_add]; rwa [eval_allDegAlpha_commonTranslatePoly hMA c] at hαx
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change -eval (midTriple (fun i ↦ x i + c)) (allDegBeta Q) /
          eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) =
        -eval (midTriple x) (allDegBeta Q') / eval (midTriple x) (allDegAlpha Q') + c
      have hβx : eval (midTriple x) (allDegBeta Q') = 0 := by rw [hβ', map_zero]
      have hβQ : eval (midTriple (fun i ↦ x i + c)) (allDegBeta Q) =
          -c * eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) := by
        rw [hβc, map_mul, map_neg, eval_C]
      rw [hβx, hβQ]; field_simp [hαx, hαx_Q]; ring
  have hα4_ne : rename Fin.succ (allDegAlpha Q') ≠ 0 := fun h0 ↦
    hα' (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hA1' : clearedA1 Q' = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4_ne fun x hx ↦ ?_
    have hmid : (x ∘ Fin.succ) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    rw [eval_rename, hmid] at hx
    have hαx_Q : eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) ≠ 0 := by
      rw [hmid_add]; rwa [eval_allDegAlpha_commonTranslatePoly hMA c] at hx
    rw [eval_clearedA1 Q' x hx]
    have h0 := congrArg (MvPolynomial.eval (fun i ↦ x i + c)) hA1
    rw [map_zero, eval_clearedA1 Q _ hαx_Q] at h0
    have h0' := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx_Q)
    rw [hshift_eq x hx] at h0'
    have hA_eq : eval (shift4Val Q' x) (allDegA Q') = eval (fun i ↦ shift4Val Q' x i + c) (allDegA Q) := by
      unfold allDegA
      simp only [map_add, map_mul, eval_rename, eval_X]
      have hs1 : (shift4Val Q' x ∘ Fin.succ) = midTriple (shift4Val Q' x) := funext fun i ↦ by fin_cases i <;> rfl
      have hs2 : ((fun i ↦ shift4Val Q' x i + c) ∘ Fin.succ) = fun i ↦ midTriple (shift4Val Q' x) i + c :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hs1, hs2, eval_allDegAlpha_commonTranslatePoly hMA c, eval_allDegGamma_commonTranslatePoly hMA c]
      ring
    rw [hA_eq, h0', mul_zero]
  have hB_vanish : BVanishWlow23 Q' := by
    have hB0 (x₀ x₁ x₂ x₃ : K) :
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q') = 0 := by
      rw [eval_killVarBT]
      have hupd : update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) top4V 0 =
          topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
        rw [update_eq_iff]; refine ⟨by simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide], fun _ _ ↦ rfl⟩
      rw [hupd]
      have harg : topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 =
          fun v : Vertex 4 ↦ (![x₀, x₁, x₂, x₃, 0] : Fin 5 → K) (weightFin5 v) :=
        funext (topProfile_eq_weightFin5_br x₀ x₁ x₂ x₃ 0)
      rw [harg, ← eval_layerPoly, eval_layerPoly_eq_bilinear hMA']
      rw [hβ', hδ']; simp
    have hB1 (v : Vertex 4) (hv23 : Cube.weight v = 2 ∨ Cube.weight v = 3)
        (x₀ x₁ x₂ x₃ : K) :
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (killVarBT top4V Q')) = 0 := by
      by_cases hv : v = top4V
      · subst hv
        have hpd0 : pderiv top4V (killVarBT top4V Q') = 0 :=
          pderiv_eq_zero_of_degreeOf_zero_bt (degreeOf_killVarBT_self top4V Q')
        rw [hpd0, map_zero]
      · have hpd_eq (x : Fin 4 → K) :
            eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v (killVarBT top4V Q')) =
              eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v Q') := by
          have h1 := eval_update_of_degreeOf_le_one (hMA' v) (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0)
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 v + 1)
          have h0 := eval_update_of_degreeOf_le_one (hMA' v) (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0)
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 v)
          have h1' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le top4V v Q').trans (hMA' v))
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0)
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 v + 1)
          have h0' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le top4V v Q').trans (hMA' v))
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0)
            (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 v)
          have htop0 : topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 top4V = 0 := by
            simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide]
          have hupd_k (t : K) :
              update (update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) v t) top4V 0 =
                update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) v t := by
            rw [update_eq_iff]; refine ⟨by rw [update_of_ne (Ne.symm hv), htop0], fun _ _ ↦ rfl⟩
          rw [eval_killVarBT, eval_killVarBT, hupd_k, hupd_k] at h1' h0'
          linear_combination (h1 - h0) - (h1' - h0')
        let P4 : MvPolynomial (Fin 4) K :=
          eval₂ C (fun u : Vertex 4 ↦
            if weightFin5 u = 0 then X 0
            else if weightFin5 u = 1 then X 1
            else if weightFin5 u = 2 then X 2
            else if weightFin5 u = 3 then X 3
            else 0) (pderiv v Q')
        have hev_P4 (x : Fin 4 → K) :
            eval x P4 = eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v Q') := by
          dsimp only [P4]
          rw [eval_eval₂_C_br]
          refine congrArg (fun f ↦ eval f (pderiv v Q')) (funext fun u ↦ ?_)
          rw [topProfile_eq_weightFin5_br]
          generalize weightFin5 u = k; fin_cases k <;> simp
        have hP4_zero : P4 = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4_ne fun x hx ↦ ?_
          have hmid : (x ∘ Fin.succ) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
          rw [eval_rename, hmid] at hx
          have hαx_Q : eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) ≠ 0 := by
            rw [hmid_add]; rwa [eval_allDegAlpha_commonTranslatePoly hMA c] at hx
          rw [hev_P4 x, eval_pderiv_commonTranslatePoly hMA c v]
          have hprof : (fun u ↦ topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 u + c) =
              splitProfX Q (fun i ↦ x i + c) := by
            funext u
            rw [splitProfX_eq_weightFin5, topProfile_eq_weightFin5_br]
            dsimp only
            have hβQ : eval (midTriple (fun i ↦ x i + c)) (allDegBeta Q) =
                -c * eval (midTriple (fun i ↦ x i + c)) (allDegAlpha Q) := by
              rw [hβc, map_mul, map_neg, eval_C]
            have h4 : x4Val Q (fun i ↦ x i + c) = c := by
              dsimp only [x4Val]; rw [hβQ]; field_simp [hαx_Q]
            have hcases : weightFin5 u = 0 ∨ weightFin5 u = 1 ∨ weightFin5 u = 2 ∨
                weightFin5 u = 3 ∨ weightFin5 u = 4 := by
              generalize weightFin5 u = k; fin_cases k <;> simp
            rcases hcases with h | h | h | h | h <;>
              rw [h, h4] <;>
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail,
                Function.comp_apply, Matrix.cons_val_succ, zero_add]
          rw [hprof]
          have hg := eval_clearedGradX Q v (fun i ↦ x i + c) hαx_Q
          rw [hG0 v hv23, map_zero] at hg
          exact (mul_eq_zero.mp hg.symm).resolve_left (pow_ne_zero _ hαx_Q)
        have he := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, x₃]) hP4_zero
        rw [map_zero, hev_P4] at he
        have hpd := hpd_eq ![x₀, x₁, x₂, x₃]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at hpd he
        rw [hpd]; exact he
    exact ⟨hB0, fun x₀ x₁ x₂ x₃ v hv ↦ hB1 v hv x₀ x₁ x₂ x₃⟩
  exact ⟨hC', hα', hβ', hA1', hB_vanish⟩

/-! ### 3. `zeroMobiusPoly lam` Commutation, Nondegeneracy & `S2GZeroNorm` Preservation -/

/-- `complementPoly` commutes with `zeroMobiusPoly lam` over every infinite field `K`. -/
theorem complementPoly_zeroMobiusPoly [Infinite K] (lam : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    complementPoly (zeroMobiusPoly lam P) = zeroMobiusPoly lam (complementPoly P) := by
  let nz : MvPolynomial (Vertex 4) K := ∏ v : Vertex 4, (1 + C lam * X v)
  have hnz_ne : nz ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ by
    have h1 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) h0
    simp at h1
  rw [← sub_eq_zero]
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz_ne fun y hy ↦ ?_
  dsimp only [nz] at hy
  simp only [map_prod, map_add, map_one, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff] at hy
  have hy1 : ∀ v : Vertex 4, 1 + lam * y v ≠ 0 := fun v ↦ hy v (Finset.mem_univ v)
  have hy1c : ∀ v : Vertex 4, 1 + lam * y (vertexComplement v) ≠ 0 := fun v ↦ hy1 (vertexComplement v)
  rw [map_sub, sub_eq_zero, eval_complementPoly, eval_zeroMobiusPoly lam hMA hy1c,
    eval_zeroMobiusPoly lam (isMultiAffine_complementPoly hMA) hy1, eval_complementPoly]
  have hprod : (∏ v : Vertex 4, (1 + lam * y (vertexComplement v))) =
      ∏ v : Vertex 4, (1 + lam * y v) := by
    refine Fintype.prod_equiv (Function.Involutive.toPerm vertexComplement vertexComplement_invol_br) _ _ fun v ↦ rfl
  rw [hprod]

/-- Exact cleared evaluation of `killVarBT top4V (zeroMobiusPoly lam P)` at any `w` with
`∀ v, v ≠ top4V → 1 + lam * w v ≠ 0`. -/
theorem eval_killVarBT_top4V_zeroMobiusPoly [Infinite K] (lam : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {w : Vertex 4 → K} (hw : ∀ v : Vertex 4, v ≠ top4V → 1 + lam * w v ≠ 0) :
    eval w (killVarBT top4V (zeroMobiusPoly lam P)) =
      (∏ v ∈ Finset.univ.erase top4V, (1 + lam * w v)) *
        eval (fun v ↦ if v = top4V then 0 else w v / (1 + lam * w v)) (killVarBT top4V P) := by
  have hw0 : ∀ v : Vertex 4, 1 + lam * update w top4V 0 v ≠ 0 := fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; simp
    · rw [update_of_ne hv]; exact hw v hv
  rw [eval_killVarBT, eval_zeroMobiusPoly lam hMA hw0]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), update_self, mul_zero, add_zero, one_mul]
  have hprod : (∏ v ∈ Finset.univ.erase top4V, (1 + lam * update w top4V 0 v)) =
      ∏ v ∈ Finset.univ.erase top4V, (1 + lam * w v) :=
    Finset.prod_congr rfl fun v hv ↦ by rw [update_of_ne (Finset.mem_erase.mp hv).1]
  rw [hprod, eval_killVarBT]
  congr 1
  refine congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)
  by_cases hv : v = top4V
  · subst hv; simp
  · simp [hv]

/-- `zeroMobiusPoly lam` preserves vanishing on ANY coordinate-zeroing subspace `{∀ v ∈ S, w v = 0}`! -/
theorem zeroMobiusPoly_preserves_vanish [Infinite K] (lam : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (S : Finset (Vertex 4))
    (hvan : ∀ w : Vertex 4 → K, (∀ v ∈ S, w v = 0) → eval w P = 0) :
    ∀ w : Vertex 4 → K, (∀ v ∈ S, w v = 0) → eval w (zeroMobiusPoly lam P) = 0 := by
  let subS : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ if v ∈ S then 0 else X v
  let zeroS (w : Vertex 4 → K) : Vertex 4 → K := fun v ↦ if v ∈ S then 0 else w v
  have hev_sub (w : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) :
      eval w (aeval subS F) = eval (zeroS w) F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, aeval_X, eval_X, ih]; congr 1
      dsimp only [subS, zeroS]; by_cases hv : v ∈ S <;> simp [hv]
  let nz : MvPolynomial (Vertex 4) K := ∏ v : Vertex 4, (1 + C lam * subS v)
  have hnz_ne : nz ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ by
    have h1 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) h0
    dsimp only [subS] at h1; by_cases hv : v ∈ S <;> simp [hv] at h1
  have hsub0 : aeval subS (zeroMobiusPoly lam P) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz_ne fun w hw ↦ ?_
    dsimp only [nz] at hw
    simp only [map_prod, map_add, map_one, map_mul, eval_C, Finset.prod_ne_zero_iff] at hw
    have hw1 : ∀ v : Vertex 4, 1 + lam * zeroS w v ≠ 0 := fun v ↦ by
      have h1 := hw v (Finset.mem_univ v)
      dsimp only [subS, zeroS] at h1 ⊢
      by_cases hv : v ∈ S <;> simpa [hv] using h1
    rw [hev_sub, eval_zeroMobiusPoly lam hMA hw1]
    have hvan_y : eval (fun v ↦ zeroS w v / (1 + lam * zeroS w v)) P = 0 :=
      hvan _ fun v hv ↦ by simp [zeroS, hv]
    rw [hvan_y, mul_zero]
  intro w hw
  have hzero_eq : zeroS w = w := funext fun v ↦ by
    dsimp only [zeroS]; by_cases hv : v ∈ S
    · simp [hv, hw v hv]
    · simp [hv]
  have he := congrArg (MvPolynomial.eval w) hsub0
  rw [map_zero, hev_sub, hzero_eq] at he
  exact he

/-- **Simultaneous `zeroMobiusPoly` Nondegeneracy Lemma (`[Infinite K]`):**
Given ANY finite list of coordinate-zeroing sets `Ls : List (Finset (Vertex 4))` (each not containing `top4V`)
such that `P` does NOT vanish identically on `{∀ v ∈ S, w v = 0}` for any `S ∈ Ls`, and any finite set
`badLam : Finset K`, there exists `lam ∉ badLam` such that `pderiv top4V (zeroMobiusPoly lam P)` does NOT
vanish identically on `{∀ v ∈ S, w v = 0}` for EVERY `S ∈ Ls`! -/
theorem exists_zeroMobius_pderiv_ne_on_loci [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (Ls : List (Finset (Vertex 4)))
    (hL_ne : ∀ S ∈ Ls, ∃ w : Vertex 4 → K, (∀ v ∈ S, w v = 0) ∧ eval w P ≠ 0)
    (badLam : Finset K) :
    ∃ lam : K, lam ∉ badLam ∧
      ∀ S ∈ Ls, ∃ w : Vertex 4 → K, (∀ v ∈ S, w v = 0) ∧
        eval w (pderiv top4V (zeroMobiusPoly lam P)) ≠ 0 := by
  classical
  -- For each `S ∈ Ls`, pick a witness `y_S` where `A_P(y_S) ≠ 0 ∨ B_P(y_S) ≠ 0`, which excludes at most 1 value of `lam`!
  have hex_one (S : Finset (Vertex 4)) (hS : ∃ w : Vertex 4 → K, (∀ v ∈ S, w v = 0) ∧ eval w P ≠ 0) :
      ∃ y : Vertex 4 → K, (∀ v ∈ S, y v = 0) ∧ y top4V = 0 ∧
        (eval y (pderiv top4V P) ≠ 0 ∨ eval y (killVarBT top4V P) ≠ 0) := by
    obtain ⟨w, hwS, hwP⟩ := hS
    refine ⟨update w top4V 0, fun v hv ↦ by
      by_cases hvt : v = top4V
      · subst hvt; simp
      · rw [update_of_ne hvt]; exact hwS v hv, update_self _ _ _, ?_⟩
    by_contra hboth; push Not at hboth
    have hdec := eval_update_of_degreeOf_le_one (hMA top4V) (update w top4V 0) (w top4V)
    rw [update_idem, update_eq_self, update_idem] at hdec
    have hB0 : eval (update w top4V 0) P = 0 := by
      have h2 := hboth.2; rwa [eval_killVarBT, update_idem] at h2
    rw [hboth.1, hB0, mul_zero, add_zero] at hdec
    exact hwP hdec
  -- Collect a finite set of forbidden `lam` values (at most `1 + 16` per `S ∈ Ls`):
  have hfin : ∃ F : Finset K, ∀ lam : K, lam ∉ F →
      ∀ S ∈ Ls, ∃ w : Vertex 4 → K, (∀ v ∈ S, w v = 0) ∧
        eval w (pderiv top4V (zeroMobiusPoly lam P)) ≠ 0 := by
    induction Ls with
    | nil => exact ⟨∅, fun _ _ _ h ↦ by simp at h⟩
    | cons S rest ih =>
      obtain ⟨Frest, hrest⟩ := ih (fun S' hS' ↦ hL_ne S' (List.mem_cons_of_mem S hS'))
      obtain ⟨y, hyS, hytop, hyAB⟩ := hex_one S (hL_ne S List.mem_cons_self)
      -- `lam` is good for `S` if: (1) `∀ v, 1 - lam * y v ≠ 0`, and (2) `eval y A + lam * eval y B ≠ 0`!
      let F_y : Finset K := Finset.univ.image (fun v : Vertex 4 ↦ (y v)⁻¹)
      let F_ab : Finset K :=
        if eval y (killVarBT top4V P) = 0 then ∅
        else {-(eval y (pderiv top4V P)) / eval y (killVarBT top4V P)}
      refine ⟨Frest ∪ F_y ∪ F_ab, fun lam hlam S' hS' ↦ ?_⟩
      have hlam_rest : lam ∉ Frest := fun h ↦ hlam (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hlam_y : lam ∉ F_y := fun h ↦ hlam (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hlam_ab : lam ∉ F_ab := fun h ↦ hlam (Finset.mem_union_right _ h)
      rcases List.mem_cons.mp hS' with rfl | hmem
      · have hden (v : Vertex 4) : 1 - lam * y v ≠ 0 := fun h0 ↦ by
          by_cases hyv : y v = 0
          · rw [hyv, mul_zero, sub_zero] at h0; exact one_ne_zero h0
          · apply hlam_y; refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
            have h1 : lam * y v = 1 := by linear_combination -h0
            rw [inv_eq_one_div]; field_simp [hyv]; linear_combination h1.symm
        let w : Vertex 4 → K := fun v ↦ y v / (1 - lam * y v)
        have hw1 (v : Vertex 4) : 1 + lam * w v ≠ 0 := by
          dsimp only [w]
          have h1 : 1 + lam * (y v / (1 - lam * y v)) = 1 / (1 - lam * y v) := by
            field_simp [hden v]; ring
          rw [h1]; exact div_ne_zero one_ne_zero (hden v)
        have hwy (v : Vertex 4) : w v / (1 + lam * w v) = y v := by
          dsimp only [w]
          have h1 : 1 + lam * (y v / (1 - lam * y v)) = 1 / (1 - lam * y v) := by
            field_simp [hden v]; ring
          rw [h1, div_div_div_cancel_right₀ (hden v), div_one]
        refine ⟨w, fun v hv ↦ by simp [w, hyS v hv], ?_⟩
        rw [eval_pderiv_top4V_zeroMobiusPoly lam hMA (fun v _ ↦ hw1 v)]
        have harg : (fun v ↦ w v / (1 + lam * w v)) = y := funext fun v ↦ hwy v
        rw [harg]
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hw1 v) ?_
        by_cases hB0 : eval y (killVarBT top4V P) = 0
        · rw [hB0, mul_zero, add_zero]; exact hyAB.resolve_right (not_not.mpr hB0)
        · intro h0; apply hlam_ab
          dsimp only [F_ab]; rw [ite_eq_right hB0, Finset.mem_singleton]
          field_simp [hB0]; linear_combination h0
      · exact hrest lam hlam_rest S' hmem
  obtain ⟨F, hF⟩ := hfin
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset (badLam ∪ F)
  exact ⟨lam, fun h ↦ hlam (Finset.mem_union_left _ h),
    hF lam (fun h ↦ hlam (Finset.mem_union_right _ h))⟩

set_option maxHeartbeats 600000 in
/-- Helper: `wronskian0 (complementPoly Ql) = 0` from Möbius transformation of `(α_R, β_R)`. -/
private theorem wronskian0_rev_zeroMobiusPoly [Infinite K] {Q Ql : MvPolynomial (Vertex 4) K} (lam : K)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα_ev : ∀ m : Fin 3 → K, (∀ i : Fin 3, 1 + lam * m i ≠ 0) →
      eval m (allDegAlpha Ql) =
        ((1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) *
          (eval (fun i ↦ m i / (1 + lam * m i)) (allDegAlpha Q) +
           lam * eval (fun i ↦ m i / (1 + lam * m i)) (allDegGamma Q)))
    (hγ_ev : ∀ m : Fin 3 → K, (∀ i : Fin 3, 1 + lam * m i ≠ 0) →
      eval m (allDegGamma Ql) =
        ((1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) *
          eval (fun i ↦ m i / (1 + lam * m i)) (allDegGamma Q)) :
    wronskian0 (complementPoly Ql) = 0 := by
  let nz3 : MvPolynomial (Fin 3) K := ∏ i : Fin 3, (1 + C lam * X i)
  have hnz3_ne : nz3 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
    have h1 := congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h0; simp at h1
  let W3 : MvPolynomial (Fin 3) K := (1 + C lam * X 0) ^ 4 * (1 + C lam * X 1) ^ 6 * (1 + C lam * X 2) ^ 4
  have hW_ev (m : Fin 3 → K) : eval m W3 =
      (1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4 := by
    dsimp only [W3]; simp
  have hαR_ev (m : Fin 3 → K) (hm1 : ∀ i : Fin 3, 1 + lam * m i ≠ 0) :
      eval m (allDegAlpha (complementPoly Ql)) =
        eval m W3 * (eval (fun i ↦ m i / (1 + lam * m i)) (allDegAlpha (complementPoly Q)) +
          lam * eval (fun i ↦ m i / (1 + lam * m i)) (allDegBeta (complementPoly Q))) := by
    rw [allDegAlpha_complementPoly, eval_rename, hα_ev (m ∘ Fin.rev) (fun i ↦ hm1 (Fin.rev i)),
      allDegAlpha_complementPoly, allDegBeta_complementPoly, eval_rename, eval_rename, hW_ev]
    dsimp only [Function.comp_apply]
    have hsym : (1 + lam * m (Fin.rev 0)) ^ 4 * (1 + lam * m (Fin.rev 1)) ^ 6 * (1 + lam * m (Fin.rev 2)) ^ 4 =
        (1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4 := by
      have h0 : Fin.rev (0 : Fin 3) = 2 := by decide
      have h1 : Fin.rev (1 : Fin 3) = 1 := by decide
      have h2 : Fin.rev (2 : Fin 3) = 0 := by decide
      rw [h0, h1, h2]; ring
    rw [hsym]; rfl
  have hβR_ev (m : Fin 3 → K) (hm1 : ∀ i : Fin 3, 1 + lam * m i ≠ 0) :
      eval m (allDegBeta (complementPoly Ql)) =
        eval m W3 * eval (fun i ↦ m i / (1 + lam * m i)) (allDegBeta (complementPoly Q)) := by
    rw [allDegBeta_complementPoly, eval_rename, hγ_ev (m ∘ Fin.rev) (fun i ↦ hm1 (Fin.rev i)),
      allDegBeta_complementPoly, eval_rename, hW_ev]
    dsimp only [Function.comp_apply]
    have hsym : (1 + lam * m (Fin.rev 0)) ^ 4 * (1 + lam * m (Fin.rev 1)) ^ 6 * (1 + lam * m (Fin.rev 2)) ^ 4 =
        (1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4 := by
      have h0 : Fin.rev (0 : Fin 3) = 2 := by decide
      have h1 : Fin.rev (1 : Fin 3) = 1 := by decide
      have h2 : Fin.rev (2 : Fin 3) = 0 := by decide
      rw [h0, h1, h2]; ring
    rw [hsym]; rfl
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz3_ne fun m hm ↦ ?_
  dsimp only [nz3] at hm
  simp only [map_prod, map_add, map_one, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff] at hm
  have hm1 (i : Fin 3) : 1 + lam * m i ≠ 0 := hm i (Finset.mem_univ i)
  let toU (F : MvPolynomial (Fin 3) K) : Polynomial K :=
    eval₂ Polynomial.C (fun i : Fin 3 ↦ if i = 0 then Polynomial.X else Polynomial.C (m i)) F
  have hev_toU (F : MvPolynomial (Fin 3) K) (t : K) :
      (toU F).eval t = eval (update m 0 t) F := by
    dsimp only [toU]
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
    | mul_X p i ih =>
      simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, ih, eval_X]
      congr 1; by_cases hi : i = 0
      · subst hi; simp
      · simp [hi, update_of_ne hi]
  have hderiv_toU (F : MvPolynomial (Fin 3) K) :
      Polynomial.derivative (toU F) = toU (pderiv 0 F) := by
    dsimp only [toU]
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p i ih =>
      simp only [eval₂_mul, eval₂_X, Polynomial.derivative_mul, Derivation.leibniz, smul_eq_mul, pderiv_X, eval₂_add]
      rw [ih]
      by_cases hi : i = 0
      · subst hi; simp [Pi.single_eq_same, Polynomial.derivative_X, eval₂_one]; ring
      · simp [hi, Pi.single_eq_of_ne hi, Polynomial.derivative_C, eval₂_zero]; ring
  let A0 : Polynomial K := toU (allDegAlpha (complementPoly Ql))
  let B0 : Polynomial K := toU (allDegBeta (complementPoly Ql))
  let y1 : K := m 1 / (1 + lam * m 1)
  let y2 : K := m 2 / (1 + lam * m 2)
  let toUy (F : MvPolynomial (Fin 3) K) : Polynomial K :=
    eval₂ Polynomial.C (fun i : Fin 3 ↦ if i = 0 then Polynomial.X else if i = 1 then Polynomial.C y1 else Polynomial.C y2) F
  have hev_toUy (F : MvPolynomial (Fin 3) K) (s : K) :
      (toUy F).eval s = eval ![s, y1, y2] F := by
    dsimp only [toUy]
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
    | mul_X p i ih =>
      simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, ih, eval_X]
      congr 1; fin_cases i <;> simp
  have hderiv_toUy (F : MvPolynomial (Fin 3) K) :
      Polynomial.derivative (toUy F) = toUy (pderiv 0 F) := by
    dsimp only [toUy]
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p i ih =>
      simp only [eval₂_mul, eval₂_X, Polynomial.derivative_mul, Derivation.leibniz, smul_eq_mul, pderiv_X, eval₂_add]
      rw [ih]
      by_cases hi : i = 0
      · subst hi; simp [Pi.single_eq_same, Polynomial.derivative_X, eval₂_one]; ring
      · by_cases hi1 : i = 1
        · subst hi1; simp [Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), Polynomial.derivative_C, eval₂_zero]; ring
        · simp [hi, hi1, Pi.single_eq_of_ne hi, Polynomial.derivative_C, eval₂_zero]; ring
  let aQ := toUy (allDegAlpha (complementPoly Q))
  let bQ := toUy (allDegBeta (complementPoly Q))
  have hwrQ : aQ * Polynomial.derivative bQ - bQ * Polynomial.derivative aQ = 0 := by
    refine Polynomial.funext fun s ↦ ?_
    rw [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      hderiv_toUy, hderiv_toUy, hev_toUy, hev_toUy, hev_toUy, hev_toUy]
    have h0 := congrArg (MvPolynomial.eval ![s, y1, y2]) hW0R
    rw [map_zero] at h0; unfold wronskian0 at h0
    rwa [map_sub, map_mul, map_mul] at h0
  let L : Polynomial K := 1 + Polynomial.C lam * Polynomial.X
  let c12 : K := (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4
  let d : ℕ := max aQ.natDegree bQ.natDegree + 4
  let mob (p : Polynomial K) : Polynomial K :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k * L ^ (d - k)
  have hev_mob (p : Polynomial K) (hp : p.natDegree ≤ d) (t : K) (ht : 1 + lam * t ≠ 0) :
      (mob p).eval t = (1 + lam * t) ^ d * p.eval (t / (1 + lam * t)) := by
    dsimp only [mob, L]
    rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, div_pow]
    have hpow : (1 + lam * t) ^ d = (1 + lam * t) ^ (d - k) * (1 + lam * t) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkd]
    rw [hpow]; field_simp [pow_ne_zero k ht]
  have hderiv_mob (p : Polynomial K) (hp : p.natDegree ≤ d) :
      L ^ 2 * Polynomial.derivative (mob p) =
        Polynomial.C (d : K) * Polynomial.C lam * L * mob p + mob (Polynomial.derivative p) := by
    dsimp only [mob]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    have hL' : Polynomial.derivative L = Polynomial.C lam := by dsimp only [L]; simp
    have hsum1 : ∑ x ∈ Finset.range (d + 1),
        L ^ 2 * Polynomial.derivative (Polynomial.C (p.coeff x) * Polynomial.X ^ x * L ^ (d - x)) =
        ∑ x ∈ Finset.range (d + 1),
          (Polynomial.C (p.coeff x) * (Polynomial.C (x : K) * Polynomial.X ^ (x - 1) * L ^ (d - x + 2) +
            Polynomial.C ((d - x : ℕ) : K) * Polynomial.C lam * Polynomial.X ^ x * L ^ (d - x + 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc, Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_X, mul_one, Polynomial.derivative_pow, hL']
      by_cases hkd0 : d - k = 0
      · rw [hkd0, Nat.zero_sub]
        simp only [Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero, zero_add, pow_zero, mul_one]
        ring
      · have h1 : L ^ 2 * (L ^ (d - k - 1)) = L ^ (d - k + 1) := by
          rw [← pow_add]; congr 1; omega
        have h2 : L ^ 2 * L ^ (d - k) = L ^ (d - k + 2) := by
          rw [← pow_add]; congr 1; omega
        linear_combination Polynomial.C (p.coeff k) * Polynomial.C (k : K) * Polynomial.X ^ (k - 1) * h2 +
          Polynomial.C (p.coeff k) * Polynomial.X ^ k * Polynomial.C ((d - k : ℕ) : K) * Polynomial.C lam * h1
    rw [hsum1]
    have hpart (k : ℕ) (hk : k ≤ d) :
        Polynomial.C (p.coeff k) * (Polynomial.C (k : K) * Polynomial.X ^ (k - 1) * L ^ (d - k + 2) +
          Polynomial.C ((d - k : ℕ) : K) * Polynomial.C lam * Polynomial.X ^ k * L ^ (d - k + 1)) =
        Polynomial.C (d : K) * Polynomial.C lam * L * (Polynomial.C (p.coeff k) * Polynomial.X ^ k * L ^ (d - k)) +
        Polynomial.C (p.coeff k) * Polynomial.C (k : K) * Polynomial.X ^ (k - 1) * L ^ (d - k + 1) := by
      have hcast : ((d - k : ℕ) : K) + (k : K) = (d : K) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hk]
      have hL_split : L ^ (d - k + 2) = (1 + Polynomial.C lam * Polynomial.X) * L ^ (d - k + 1) := by
        rw [pow_succ, mul_comm]
      rw [hL_split]
      by_cases hk0 : k = 0
      · subst hk0
        have hL1 : L ^ (d + 1) = L * L ^ d := by rw [pow_succ, mul_comm]
        simp only [Nat.sub_zero, Nat.zero_sub 1, Nat.cast_zero, map_zero, zero_mul, mul_zero, zero_add, add_zero,
          pow_zero, mul_one, hL1]
        ring
      · have hx : (Polynomial.X : Polynomial K) * Polynomial.X ^ (k - 1) = Polynomial.X ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
        have hL1 : L ^ (d - k + 1) = L * L ^ (d - k) := by rw [pow_succ, mul_comm]
        have hcast' : Polynomial.C ((d - k : ℕ) : K) + Polynomial.C (k : K) = Polynomial.C (d : K) := by
          rw [← map_add, hcast]
        calc Polynomial.C (p.coeff k) * (Polynomial.C (k : K) * Polynomial.X ^ (k - 1) *
                ((1 + Polynomial.C lam * Polynomial.X) * L ^ (d - k + 1)) +
              Polynomial.C ((d - k : ℕ) : K) * Polynomial.C lam * Polynomial.X ^ k * L ^ (d - k + 1))
            = Polynomial.C (p.coeff k) * Polynomial.C (k : K) * Polynomial.X ^ (k - 1) * L ^ (d - k + 1) +
              Polynomial.C (p.coeff k) * Polynomial.C lam * L ^ (d - k + 1) *
                (Polynomial.C (k : K) * (Polynomial.X * Polynomial.X ^ (k - 1)) +
                 Polynomial.C ((d - k : ℕ) : K) * Polynomial.X ^ k) := by ring
          _ = Polynomial.C (p.coeff k) * Polynomial.C (k : K) * Polynomial.X ^ (k - 1) * L ^ (d - k + 1) +
              Polynomial.C (p.coeff k) * Polynomial.C lam * (L * L ^ (d - k)) *
                ((Polynomial.C ((d - k : ℕ) : K) + Polynomial.C (k : K)) * Polynomial.X ^ k) := by
              rw [hx, hL1]; ring
          _ = Polynomial.C (d : K) * Polynomial.C lam * L * (Polynomial.C (p.coeff k) * Polynomial.X ^ k * L ^ (d - k)) +
              Polynomial.C (p.coeff k) * Polynomial.C (k : K) * Polynomial.X ^ (k - 1) * L ^ (d - k + 1) := by
              rw [hcast']; ring
    rw [Finset.sum_congr rfl fun k hk ↦ hpart k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring) ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, map_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have hlast : Polynomial.C ((Polynomial.derivative p).coeff d) * Polynomial.X ^ d * L ^ (d - d) = 0 := by
      rw [Polynomial.coeff_derivative]
      have hgt : d + 1 > p.natDegree := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; simp
    conv_rhs => rw [Finset.sum_range_succ, hlast, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k < d := Finset.mem_range.mp hk
    rw [Polynomial.coeff_derivative, map_mul]
    have hsub : d - (k + 1) + 1 = d - k := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
  have hA0_eq : L ^ (d - 4) * A0 = Polynomial.C c12 * (mob aQ + Polynomial.C lam * mob bQ) := by
    by_contra hne
    have hsub_ne : L ^ (d - 4) * A0 - Polynomial.C c12 * (mob aQ + Polynomial.C lam * mob bQ) ≠ 0 :=
      sub_ne_zero.mpr hne
    let bad : Finset K := (L ^ (d - 4) * A0 - Polynomial.C c12 * (mob aQ + Polynomial.C lam * mob bQ)).roots.toFinset ∪
      (if lam = 0 then ∅ else {-lam⁻¹})
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    have ht1 : 1 + lam * t ≠ 0 := fun h0 ↦ ht (Finset.mem_union_right _ (by
      by_cases hl : lam = 0
      · rw [hl, zero_mul, add_zero] at h0; exact absurd h0 one_ne_zero
      · rw [ite_eq_right hl, Finset.mem_singleton, inv_eq_one_div]; field_simp [hl]; linear_combination h0))
    have ht_root : (L ^ (d - 4) * A0 - Polynomial.C c12 * (mob aQ + Polynomial.C lam * mob bQ)).eval t = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, L, A0, hev_toU]
      rw [hαR_ev (update m 0 t) (fun i ↦ by fin_cases i <;> simp [ht1, hm1 1, hm1 2]),
        hev_mob aQ (by omega) t ht1, hev_mob bQ (by omega) t ht1, hW_ev]
      have harg : (fun i : Fin 3 ↦ update m 0 t i / (1 + lam * update m 0 t i)) =
          ![t / (1 + lam * t), y1, y2] := by
        funext i; fin_cases i <;> simp [y1, y2]
      rw [harg, ← hev_toUy, ← hev_toUy]
      have hpow : (1 + lam * t) ^ (d - 4) * (1 + lam * t) ^ 4 = (1 + lam * t) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      dsimp only [c12]; simp only [update_self, update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      linear_combination (aQ.eval (t / (1 + lam * t)) + lam * bQ.eval (t / (1 + lam * t))) *
        ((1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) * hpow
    exact ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr ht_root)))
  have hB0_eq : L ^ (d - 4) * B0 = Polynomial.C c12 * mob bQ := by
    by_contra hne
    have hsub_ne : L ^ (d - 4) * B0 - Polynomial.C c12 * mob bQ ≠ 0 := sub_ne_zero.mpr hne
    let bad : Finset K := (L ^ (d - 4) * B0 - Polynomial.C c12 * mob bQ).roots.toFinset ∪
      (if lam = 0 then ∅ else {-lam⁻¹})
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    have ht1 : 1 + lam * t ≠ 0 := fun h0 ↦ ht (Finset.mem_union_right _ (by
      by_cases hl : lam = 0
      · rw [hl, zero_mul, add_zero] at h0; exact absurd h0 one_ne_zero
      · rw [ite_eq_right hl, Finset.mem_singleton, inv_eq_one_div]; field_simp [hl]; linear_combination h0))
    have ht_root : (L ^ (d - 4) * B0 - Polynomial.C c12 * mob bQ).eval t = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, L, B0, hev_toU]
      rw [hβR_ev (update m 0 t) (fun i ↦ by fin_cases i <;> simp [ht1, hm1 1, hm1 2]),
        hev_mob bQ (by omega) t ht1, hW_ev]
      have harg : (fun i : Fin 3 ↦ update m 0 t i / (1 + lam * update m 0 t i)) =
          ![t / (1 + lam * t), y1, y2] := by
        funext i; fin_cases i <;> simp [y1, y2]
      rw [harg, ← hev_toUy]
      have hpow : (1 + lam * t) ^ (d - 4) * (1 + lam * t) ^ 4 = (1 + lam * t) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      dsimp only [c12]; simp only [update_self, update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      linear_combination bQ.eval (t / (1 + lam * t)) *
        ((1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) * hpow
    exact ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr ht_root)))
  have hmob_wr : mob aQ * mob (Polynomial.derivative bQ) - mob bQ * mob (Polynomial.derivative aQ) = 0 := by
    by_contra hne
    let bad : Finset K := (mob aQ * mob (Polynomial.derivative bQ) - mob bQ * mob (Polynomial.derivative aQ)).roots.toFinset ∪
      (if lam = 0 then ∅ else {-lam⁻¹})
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    have ht1 : 1 + lam * t ≠ 0 := fun h0 ↦ ht (Finset.mem_union_right _ (by
      by_cases hl : lam = 0
      · rw [hl, zero_mul, add_zero] at h0; exact absurd h0 one_ne_zero
      · rw [ite_eq_right hl, Finset.mem_singleton, inv_eq_one_div]; field_simp [hl]; linear_combination h0))
    have ht_root : (mob aQ * mob (Polynomial.derivative bQ) - mob bQ * mob (Polynomial.derivative aQ)).eval t = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        hev_mob aQ (by omega) t ht1, hev_mob bQ (by omega) t ht1,
        hev_mob (Polynomial.derivative bQ) ((Polynomial.natDegree_derivative_le bQ).trans (by omega)) t ht1,
        hev_mob (Polynomial.derivative aQ) ((Polynomial.natDegree_derivative_le aQ).trans (by omega)) t ht1]
      have he := congrArg (Polynomial.eval (t / (1 + lam * t))) hwrQ
      rw [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul] at he
      linear_combination (1 + lam * t) ^ d * (1 + lam * t) ^ d * he
    exact ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ht_root)))
  have hwr_prod : L ^ (2 * (d - 4) + 2) * (A0 * Polynomial.derivative B0 - B0 * Polynomial.derivative A0) = 0 := by
    have h1 : L ^ (d - 4) * A0 * (L ^ 2 * Polynomial.derivative (L ^ (d - 4) * B0)) -
        L ^ (d - 4) * B0 * (L ^ 2 * Polynomial.derivative (L ^ (d - 4) * A0)) =
        L ^ (2 * (d - 4) + 2) * (A0 * Polynomial.derivative B0 - B0 * Polynomial.derivative A0) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
      have hp : L ^ (d - 4) * L ^ (d - 4) * L ^ 2 = L ^ (2 * (d - 4) + 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination (A0 * Polynomial.derivative B0 - B0 * Polynomial.derivative A0) * hp
    have hdA' : L ^ 2 * Polynomial.derivative (Polynomial.C c12 * (mob aQ + Polynomial.C lam * mob bQ)) =
        Polynomial.C c12 * (Polynomial.C (d : K) * Polynomial.C lam * L * (mob aQ + Polynomial.C lam * mob bQ) +
          mob (Polynomial.derivative aQ) + Polynomial.C lam * mob (Polynomial.derivative bQ)) := by
      rw [Polynomial.derivative_C_mul, map_add, Polynomial.derivative_C_mul]
      linear_combination Polynomial.C c12 * hderiv_mob aQ (by omega) +
        Polynomial.C c12 * Polynomial.C lam * hderiv_mob bQ (by omega)
    have hdB' : L ^ 2 * Polynomial.derivative (Polynomial.C c12 * mob bQ) =
        Polynomial.C c12 * (Polynomial.C (d : K) * Polynomial.C lam * L * mob bQ +
          mob (Polynomial.derivative bQ)) := by
      rw [Polynomial.derivative_C_mul]
      linear_combination Polynomial.C c12 * hderiv_mob bQ (by omega)
    rw [← h1, hA0_eq, hB0_eq, hdA', hdB']
    linear_combination Polynomial.C c12 * Polynomial.C c12 * hmob_wr
  have he := congrArg (Polynomial.eval (m 0)) hwr_prod
  rw [Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_mul] at he
  have hLm : L.eval (m 0) = 1 + lam * m 0 := by dsimp only [L]; simp
  rw [hLm] at he
  have hwr0 := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (hm1 0))
  unfold wronskian0
  rw [map_sub, map_mul, map_mul]
  have hm_upd : update m 0 (m 0) = m := update_eq_self _ _
  have hA_ev : A0.eval (m 0) = eval m (allDegAlpha (complementPoly Ql)) := by
    dsimp only [A0]; rw [hev_toU, hm_upd]
  have hB_ev : B0.eval (m 0) = eval m (allDegBeta (complementPoly Ql)) := by
    dsimp only [B0]; rw [hev_toU, hm_upd]
  have hA'_ev : (Polynomial.derivative A0).eval (m 0) = eval m (pderiv 0 (allDegAlpha (complementPoly Ql))) := by
    dsimp only [A0]; rw [hderiv_toU, hev_toU, hm_upd]
  have hB'_ev : (Polynomial.derivative B0).eval (m 0) = eval m (pderiv 0 (allDegBeta (complementPoly Ql))) := by
    dsimp only [B0]; rw [hderiv_toU, hev_toU, hm_upd]
  rw [← hA_ev, ← hB_ev, ← hA'_ev, ← hB'_ev]; exact hwr0

set_option maxHeartbeats 600000 in
/-- **`zeroMobiusPoly` Preserves `S2GZeroNorm`:** for any `S2GZeroNorm Q` and any `lam : K` with
`allDegAlpha Q + C lam * allDegGamma Q ≠ 0` (all `lam` except at most one!),
`S2GZeroNorm (zeroMobiusPoly lam Q)` holds! -/
theorem s2GZeroNorm_zeroMobiusPoly [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm Q) {lam : K} (hlam : allDegAlpha Q + C lam * allDegGamma Q ≠ 0) :
    S2GZeroNorm (zeroMobiusPoly lam Q) := by
  have hMA := hN.cand.multiAffine
  set Ql := zeroMobiusPoly lam Q
  have hC' : AllDegCandidate Ql := allDegCandidate_zeroMobiusPoly hN.cand lam
  have hMA' : IsMultiAffine Ql := hC'.multiAffine
  -- Helper: `eval (W_low x₀ x₁ x₂ x₃) B = 0` and `eval (W_low x₀ x₁ x₂ x₃) (pderiv v B) = 0` from `hN.B_vanish_Wlow`!
  have hB_Wlow0 (x₀ x₁ x₂ x₃ : K) :
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q) = 0 := by
    have h0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff 0) (hN.B_vanish_Wlow x₀ x₁ x₂ x₃ 0 (by decide))
    rw [coeff_homogPartBT, ite_eq_left (by simp), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    have he := eval_zero_eq_coeff_zero (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q))
    rw [h0, eval_shiftPolyBT_br] at he; simpa [zero_add] using he
  have hB_Wlow1 (x₀ x₁ x₂ x₃ : K) (v : Vertex 4) :
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (killVarBT top4V Q)) = 0 := by
    have h1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single v 1))
      (hN.B_vanish_Wlow x₀ x₁ x₂ x₃ 1 (by decide))
    rw [coeff_homogPartBT, ite_eq_left (by simp), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    have hc : (pderiv v (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q))).coeff 0 = 0 := by
      rw [coeff_pderiv]; simp [h1]
    have he := eval_zero_eq_coeff_zero (pderiv v (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)))
    rw [hc, pderiv_shiftPolyBT_br, eval_shiftPolyBT_br] at he; simpa [zero_add] using he
  -- Exact evaluation of `layerPoly Ql` at `(x₀, x₁, x₂, x₃, x₄)` when `1 + lam * x_k ≠ 0`:
  have hlayer_ev (x : Fin 5 → K) (hx : ∀ k : Fin 5, 1 + lam * x k ≠ 0) :
      eval x (layerPoly Ql) =
        (∏ v : Vertex 4, (1 + lam * x (weightFin5 v))) *
          eval (fun k ↦ x k / (1 + lam * x k)) (layerPoly Q) := by
    rw [eval_layerPoly, eval_zeroMobiusPoly lam hMA (fun v ↦ hx (weightFin5 v)), eval_layerPoly]
  -- Exact formulas for `α, β, γ, δ` of `Ql` on the Zariski-open `∏ (1 + lam * m_i) ≠ 0` locus!
  let nz3 : MvPolynomial (Fin 3) K := ∏ i : Fin 3, (1 + C lam * X i)
  have hnz3_ne : nz3 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
    have h1 := congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h0; simp at h1
  have hβ' : allDegBeta Ql = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz3_ne fun m hm ↦ ?_
    dsimp only [nz3] at hm
    simp only [map_prod, map_add, map_one, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff] at hm
    have hm1 (i : Fin 3) : 1 + lam * m i ≠ 0 := hm i (Finset.mem_univ i)
    -- Pick `t ≠ 0` with `1 + lam * t ≠ 0`
    have hex_t : ∃ t : K, t ≠ 0 ∧ 1 + lam * t ≠ 0 := by
      by_cases hl : lam = 0
      · exact ⟨1, one_ne_zero, by simp [hl]⟩
      · obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, -lam⁻¹} : Finset K)
        exact ⟨t, fun h ↦ ht (h ▸ Finset.mem_insert_self _ _), fun h ↦ ht (Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (by rw [inv_eq_one_div]; field_simp [hl]; linear_combination h)))⟩
    obtain ⟨t, ht0, ht1⟩ := hex_t
    have h1 := eval_layerPoly_eq_bilinear hMA' t (m 0) (m 1) (m 2) 0
    have h0 := eval_layerPoly_eq_bilinear hMA' 0 (m 0) (m 1) (m 2) 0
    have hx_t : ∀ k : Fin 5, 1 + lam * (![t, m 0, m 1, m 2, 0] : Fin 5 → K) k ≠ 0 := fun k ↦ by
      fin_cases k <;> simp [ht1, hm1 0, hm1 1, hm1 2]
    have hx_0 : ∀ k : Fin 5, 1 + lam * (![0, m 0, m 1, m 2, 0] : Fin 5 → K) k ≠ 0 := fun k ↦ by
      fin_cases k <;> simp [hm1 0, hm1 1, hm1 2]
    rw [hlayer_ev _ hx_t] at h1; rw [hlayer_ev _ hx_0] at h0
    have hQ0 (a : K) (ha : 1 + lam * a ≠ 0) :
        eval (fun k ↦ (![a, m 0, m 1, m 2, 0] : Fin 5 → K) k / (1 + lam * (![a, m 0, m 1, m 2, 0] : Fin 5 → K) k))
          (layerPoly Q) = 0 := by
      have harg : (fun k : Fin 5 ↦ (![a, m 0, m 1, m 2, 0] : Fin 5 → K) k /
            (1 + lam * (![a, m 0, m 1, m 2, 0] : Fin 5 → K) k)) =
          ![a / (1 + lam * a), m 0 / (1 + lam * m 0), m 1 / (1 + lam * m 1), m 2 / (1 + lam * m 2), 0] := by
        funext k; fin_cases k <;> simp
      rw [harg, eval_layerPoly_eq_bilinear hMA, hN.beta_eq, hN.delta_eq]; simp
    rw [hQ0 t ht1, mul_zero] at h1; rw [hQ0 0 (by simp), mul_zero] at h0
    have hm' : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
    rw [hm'] at h1 h0
    have hmul : t * eval m (allDegBeta Ql) = 0 := by linear_combination h0 - h1
    exact (mul_eq_zero.mp hmul).resolve_left ht0
  have hδ' : allDegDelta Ql = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz3_ne fun m hm ↦ ?_
    dsimp only [nz3] at hm
    simp only [map_prod, map_add, map_one, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff] at hm
    have hm1 (i : Fin 3) : 1 + lam * m i ≠ 0 := hm i (Finset.mem_univ i)
    rw [eval_allDegDelta]
    have hx_0 : ∀ k : Fin 5, 1 + lam * (![0, m 0, m 1, m 2, 0] : Fin 5 → K) k ≠ 0 := fun k ↦ by
      fin_cases k <;> simp [hm1 0, hm1 1, hm1 2]
    rw [hlayer_ev _ hx_0]
    have harg : (fun k : Fin 5 ↦ (![0, m 0, m 1, m 2, 0] : Fin 5 → K) k /
          (1 + lam * (![0, m 0, m 1, m 2, 0] : Fin 5 → K) k)) =
        ![0, m 0 / (1 + lam * m 0), m 1 / (1 + lam * m 1), m 2 / (1 + lam * m 2), 0] := by
      funext k; fin_cases k <;> simp
    rw [harg, eval_layerPoly_eq_bilinear hMA, hN.beta_eq, hN.delta_eq]; simp
  have hΔ' : allDegDisc Ql = 0 := by unfold allDegDisc; rw [hβ', hδ']; ring
  -- Exact formulas for `allDegGamma Ql` and `allDegAlpha Ql` on `nz3 ≠ 0`:
  have hγ_ev (m : Fin 3 → K) (hm1 : ∀ i : Fin 3, 1 + lam * m i ≠ 0) :
      eval m (allDegGamma Ql) =
        ((1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) *
          eval (fun i ↦ m i / (1 + lam * m i)) (allDegGamma Q) := by
    have h1 := eval_pderiv_top4V_zeroMobiusPoly lam hMA (y := topProfile 0 (m 0) (m 1) (fun _ ↦ m 2) 0) (fun v _ ↦ by
      rw [topProfile_eq_weightFin5_br]; generalize weightFin5 v = k; fin_cases k <;> simp [hm1 0, hm1 1, hm1 2])
    have hL : eval (topProfile 0 (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V Ql) = eval m (allDegGamma Ql) := by
      have hdec := eval_update_of_degreeOf_le_one (hMA' top4V) (topProfile 0 (m 0) (m 1) (fun _ ↦ m 2) 0) 1
      rw [update_topProfile_top4V_br, update_topProfile_top4V_br, ← eval_layerPoly, ← eval_layerPoly,
        eval_layerPoly_eq_bilinear hMA', eval_layerPoly_eq_bilinear hMA', hδ'] at hdec
      simp only [zero_mul, one_mul, zero_add, add_zero, map_zero] at hdec
      have hm' : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
      rw [hm'] at hdec; exact hdec.symm
    set ym : Fin 3 → K := fun i ↦ m i / (1 + lam * m i)
    have harg : (fun v ↦ topProfile 0 (m 0) (m 1) (fun _ ↦ m 2) 0 v /
          (1 + lam * topProfile 0 (m 0) (m 1) (fun _ ↦ m 2) 0 v)) =
        topProfile 0 (ym 0) (ym 1) (fun _ ↦ ym 2) 0 := by
      funext v; rw [topProfile_eq_weightFin5_br, topProfile_eq_weightFin5_br]
      generalize weightFin5 v = k; fin_cases k <;> simp [ym]
    have hR_B : eval (topProfile 0 (ym 0) (ym 1) (fun _ ↦ ym 2) 0) (killVarBT top4V Q) = 0 :=
      hB_Wlow0 _ _ _ _
    have hR_A : eval (topProfile 0 (ym 0) (ym 1) (fun _ ↦ ym 2) 0) (pderiv top4V Q) =
        eval ym (allDegGamma Q) := by
      have hdec := eval_update_of_degreeOf_le_one (hMA top4V) (topProfile 0 (ym 0) (ym 1) (fun _ ↦ ym 2) 0) 1
      rw [update_topProfile_top4V_br, update_topProfile_top4V_br, ← eval_layerPoly, ← eval_layerPoly,
        eval_layerPoly_eq_bilinear hMA, eval_layerPoly_eq_bilinear hMA, hN.delta_eq] at hdec
      simp only [zero_mul, one_mul, zero_add, add_zero, map_zero] at hdec
      have hym : ![ym 0, ym 1, ym 2] = ym := by funext i; fin_cases i <;> rfl
      rw [hym] at hdec; exact hdec.symm
    have hpr : (∏ v ∈ Finset.univ.erase top4V, (1 + lam * topProfile 0 (m 0) (m 1) (fun _ ↦ m 2) 0 v)) =
        (1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4 := by
      have hrw : (∏ v ∈ Finset.univ.erase top4V, (1 + lam * topProfile 0 (m 0) (m 1) (fun _ ↦ m 2) 0 v)) =
          ∏ v ∈ Finset.univ.erase top4V, (fun k : Fin 5 ↦ 1 + lam * (![0, m 0, m 1, m 2, 0] : Fin 5 → K) k) (weightFin5 v) :=
        Finset.prod_congr rfl fun v _ ↦ by rw [topProfile_eq_weightFin5_br]
      rw [hrw, prod_erase_top4V_weight_br (fun k : Fin 5 ↦ 1 + lam * (![0, m 0, m 1, m 2, 0] : Fin 5 → K) k)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, mul_zero, add_zero, one_mul]
    rw [hL, harg, hR_B, hR_A, hpr, mul_zero, add_zero] at h1
    exact h1
  have hα_ev (m : Fin 3 → K) (hm1 : ∀ i : Fin 3, 1 + lam * m i ≠ 0) :
      eval m (allDegAlpha Ql) =
        ((1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) *
          (eval (fun i ↦ m i / (1 + lam * m i)) (allDegAlpha Q) +
           lam * eval (fun i ↦ m i / (1 + lam * m i)) (allDegGamma Q)) := by
    have hex_t : ∃ t : K, t ≠ 0 ∧ 1 + lam * t ≠ 0 := by
      by_cases hl : lam = 0
      · exact ⟨1, one_ne_zero, by simp [hl]⟩
      · obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, -lam⁻¹} : Finset K)
        exact ⟨t, fun h ↦ ht (h ▸ Finset.mem_insert_self _ _), fun h ↦ ht (Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (by rw [inv_eq_one_div]; field_simp [hl]; linear_combination h)))⟩
    obtain ⟨t, ht0, ht1⟩ := hex_t
    have h1 := eval_pderiv_top4V_zeroMobiusPoly lam hMA (y := topProfile t (m 0) (m 1) (fun _ ↦ m 2) 0) (fun v _ ↦ by
      rw [topProfile_eq_weightFin5_br]; generalize weightFin5 v = k; fin_cases k <;> simp [ht1, hm1 0, hm1 1, hm1 2])
    have hL : eval (topProfile t (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V Ql) =
        t * eval m (allDegAlpha Ql) + eval m (allDegGamma Ql) := by
      have hdec := eval_update_of_degreeOf_le_one (hMA' top4V) (topProfile t (m 0) (m 1) (fun _ ↦ m 2) 0) 1
      rw [update_topProfile_top4V_br, update_topProfile_top4V_br, ← eval_layerPoly, ← eval_layerPoly,
        eval_layerPoly_eq_bilinear hMA', eval_layerPoly_eq_bilinear hMA', hβ', hδ'] at hdec
      simp only [zero_mul, one_mul, zero_add, add_zero, map_zero] at hdec
      have hm' : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
      rw [hm'] at hdec; linear_combination -hdec
    set ym : Fin 3 → K := fun i ↦ m i / (1 + lam * m i)
    have harg : (fun v ↦ topProfile t (m 0) (m 1) (fun _ ↦ m 2) 0 v /
          (1 + lam * topProfile t (m 0) (m 1) (fun _ ↦ m 2) 0 v)) =
        topProfile (t / (1 + lam * t)) (ym 0) (ym 1) (fun _ ↦ ym 2) 0 := by
      funext v; rw [topProfile_eq_weightFin5_br, topProfile_eq_weightFin5_br]
      generalize weightFin5 v = k; fin_cases k <;> simp [ym]
    have hR_B : eval (topProfile (t / (1 + lam * t)) (ym 0) (ym 1) (fun _ ↦ ym 2) 0) (killVarBT top4V Q) = 0 :=
      hB_Wlow0 _ _ _ _
    have hR_A : eval (topProfile (t / (1 + lam * t)) (ym 0) (ym 1) (fun _ ↦ ym 2) 0) (pderiv top4V Q) =
        (t / (1 + lam * t)) * eval ym (allDegAlpha Q) + eval ym (allDegGamma Q) := by
      have hdec := eval_update_of_degreeOf_le_one (hMA top4V)
        (topProfile (t / (1 + lam * t)) (ym 0) (ym 1) (fun _ ↦ ym 2) 0) 1
      rw [update_topProfile_top4V_br, update_topProfile_top4V_br, ← eval_layerPoly, ← eval_layerPoly,
        eval_layerPoly_eq_bilinear hMA, eval_layerPoly_eq_bilinear hMA, hN.beta_eq, hN.delta_eq] at hdec
      simp only [zero_mul, one_mul, zero_add, add_zero, map_zero] at hdec
      have hym : ![ym 0, ym 1, ym 2] = ym := by funext i; fin_cases i <;> rfl
      rw [hym] at hdec; linear_combination -hdec
    have hpr : (∏ v ∈ Finset.univ.erase top4V, (1 + lam * topProfile t (m 0) (m 1) (fun _ ↦ m 2) 0 v)) =
        (1 + lam * t) * ((1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) := by
      have hrw : (∏ v ∈ Finset.univ.erase top4V, (1 + lam * topProfile t (m 0) (m 1) (fun _ ↦ m 2) 0 v)) =
          ∏ v ∈ Finset.univ.erase top4V, (fun k : Fin 5 ↦ 1 + lam * (![t, m 0, m 1, m 2, 0] : Fin 5 → K) k) (weightFin5 v) :=
        Finset.prod_congr rfl fun v _ ↦ by rw [topProfile_eq_weightFin5_br]
      rw [hrw, prod_erase_top4V_weight_br (fun k : Fin 5 ↦ 1 + lam * (![t, m 0, m 1, m 2, 0] : Fin 5 → K) k)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
      ring
    rw [hL, harg, hR_B, hR_A, hpr, mul_zero, add_zero, hγ_ev m hm1] at h1
    have hsimp : (1 + lam * t) * ((1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) *
          (t / (1 + lam * t) * eval ym (allDegAlpha Q) + eval ym (allDegGamma Q)) =
        t * (((1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) *
            (eval ym (allDegAlpha Q) + lam * eval ym (allDegGamma Q))) +
          ((1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) * eval ym (allDegGamma Q) := by
      field_simp [ht1]; ring
    rw [hsimp] at h1
    have ht_eq : t * (eval m (allDegAlpha Ql) -
        ((1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4) *
          (eval ym (allDegAlpha Q) + lam * eval ym (allDegGamma Q))) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht_eq).resolve_left ht0)
  -- `allDegAlpha Ql ≠ 0` from `hlam`:
  have hα' : allDegAlpha Ql ≠ 0 := by
    let nz_neg : MvPolynomial (Fin 3) K := ∏ i : Fin 3, (1 - C lam * X i)
    have hnz_neg_ne : nz_neg ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
      have h1 := congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h0; simp at h1
    obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hlam hnz_neg_ne)
    rw [map_mul] at hy
    have hy_nz : ∀ i : Fin 3, 1 - lam * y i ≠ 0 := fun i ↦ by
      have h1 := right_ne_zero_of_mul hy; dsimp only [nz_neg] at h1
      simp only [map_prod, map_sub, map_one, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff] at h1
      exact h1 i (Finset.mem_univ i)
    let m : Fin 3 → K := fun i ↦ y i / (1 - lam * y i)
    have hm1 (i : Fin 3) : 1 + lam * m i ≠ 0 := by
      dsimp only [m]
      have h1 : 1 + lam * (y i / (1 - lam * y i)) = 1 / (1 - lam * y i) := by
        field_simp [hy_nz i]; ring
      rw [h1]; exact div_ne_zero one_ne_zero (hy_nz i)
    have hmy : (fun i ↦ m i / (1 + lam * m i)) = y := funext fun i ↦ by
      dsimp only [m]
      have h1 : 1 + lam * (y i / (1 - lam * y i)) = 1 / (1 - lam * y i) := by
        field_simp [hy_nz i]; ring
      rw [h1, div_div_div_cancel_right₀ (hy_nz i), div_one]
    intro h0
    have he := congrArg (MvPolynomial.eval m) h0
    rw [map_zero, hα_ev m hm1, hmy] at he
    have hfac : (1 + lam * m 0) ^ 4 * (1 + lam * m 1) ^ 6 * (1 + lam * m 2) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (hm1 0)) (pow_ne_zero 6 (hm1 1))) (pow_ne_zero 4 (hm1 2))
    have h2 := (mul_eq_zero.mp he).resolve_left hfac
    have h3 := left_ne_zero_of_mul hy; simp only [map_add, map_mul, eval_C] at h3
    exact h3 h2
  -- `clearedAlpha1 Ql = 0` and `clearedA1 Ql = 0` (i.e. `α_{Ql}(x₂, x₃, 0) = γ_{Ql}(x₂, x₃, 0) = 0`)!
  have hQ_m2_zero (a b : K) :
      eval ![a, b, 0] (allDegAlpha Q) = 0 ∧ eval ![a, b, 0] (allDegGamma Q) = 0 := by
    -- Pick `x₀, x₁` so `eval ![x₁, a, b] (allDegAlpha Q) ≠ 0`? Easier: prove `X 2` divides `allDegAlpha Q` & `allDegGamma Q`!
    have hsub2 (F : MvPolynomial (Fin 3) K)
        (hF : ∀ u₀ u₁ : K, eval ![u₀, u₁, 0] F = 0) : eval ![a, b, 0] F = 0 := hF a b
    -- From `hN.clearedAlpha1_eq` and `hN.clearedA1_eq`, on `allDegAlpha Q ≠ 0` (`![x₁, x₂, x₃]`), `shift4Val Q x = ![x₁, x₂, x₃, 0]`!
    let e2 : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 4) K :=
      eval₂Hom C (fun i : Fin 2 ↦ if i = 0 then X 2 else X 3)
    have hα_zero : eval₂ C (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) K) (allDegAlpha Q) = 0 := by
      -- Pull back along `x = ![0, x₁, x₂, x₃]` where `midTriple x = ![x₁, x₂, x₃]`!
      have hα_s : rename (fun i : Fin 3 ↦ (⟨i.val + 1, by omega⟩ : Fin 4)) (allDegAlpha Q) ≠ 0 := fun h0 ↦
        hN.alpha_ne (MvPolynomial.rename_injective (fun i : Fin 3 ↦ (⟨i.val + 1, by omega⟩ : Fin 4))
          (fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)) (h0.trans (map_zero _).symm))
      have h4 : eval₂ C (![X 2, X 3, 0] : Fin 3 → MvPolynomial (Fin 4) K) (allDegAlpha Q) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα_s fun x hx ↦ ?_
        have hmid : (x ∘ fun i : Fin 3 ↦ (⟨i.val + 1, by omega⟩ : Fin 4)) = midTriple x := by
          funext i; fin_cases i <;> rfl
        rw [eval_rename, hmid] at hx
        have h0 := congrArg (MvPolynomial.eval x) hN.clearedAlpha1_eq
        rw [map_zero, eval_clearedAlpha1 Q x hx] at h0
        have h1 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx)
        have hsh : midTriple (shift4Val Q x) = ![x 2, x 3, 0] := by
          funext i; fin_cases i
          · rfl
          · rfl
          · dsimp only [midTriple, shift4Val, x4Val]; rw [hN.beta_eq, map_zero]; simp
        rw [hsh] at h1
        rw [eval_eval₂_C_br]
        exact (congrArg (fun f ↦ eval f (allDegAlpha Q)) (funext fun i ↦ by fin_cases i <;> simp)).trans h1
      refine MvPolynomial.funext fun u ↦ ?_
      rw [map_zero]
      have he := congrArg (MvPolynomial.eval ![0, 0, u 0, u 1]) h4
      rw [map_zero, eval_eval₂_C_br] at he; rw [eval_eval₂_C_br]
      exact (congrArg (fun f ↦ eval f (allDegAlpha Q)) (funext fun i ↦ by fin_cases i <;> simp)).trans he
    have hγ_zero : eval₂ C (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) K) (allDegGamma Q) = 0 := by
      have hα_s : rename (fun i : Fin 3 ↦ (⟨i.val + 1, by omega⟩ : Fin 4)) (allDegAlpha Q) ≠ 0 := fun h0 ↦
        hN.alpha_ne (MvPolynomial.rename_injective (fun i : Fin 3 ↦ (⟨i.val + 1, by omega⟩ : Fin 4))
          (fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)) (h0.trans (map_zero _).symm))
      have h4 : eval₂ C (![X 2, X 3, 0] : Fin 3 → MvPolynomial (Fin 4) K) (allDegGamma Q) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα_s fun x hx ↦ ?_
        have hmid : (x ∘ fun i : Fin 3 ↦ (⟨i.val + 1, by omega⟩ : Fin 4)) = midTriple x := by
          funext i; fin_cases i <;> rfl
        rw [eval_rename, hmid] at hx
        have h0 := congrArg (MvPolynomial.eval x) hN.clearedA1_eq
        rw [map_zero, eval_clearedA1 Q x hx] at h0
        have h1 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx)
        have hsh : shift4Val Q x = ![x 1, x 2, x 3, 0] := by
          funext i; fin_cases i <;> dsimp only [shift4Val, x4Val] <;> simp [hN.beta_eq]
        rw [hsh] at h1
        unfold allDegA at h1
        rw [map_add, map_mul, eval_rename, eval_rename, eval_X] at h1
        have hs : ((![x 1, x 2, x 3, 0] : Fin 4 → K) ∘ Fin.succ) = ![x 2, x 3, 0] := by
          funext i; fin_cases i <;> rfl
        rw [hs] at h1
        have hα0 := congrArg (MvPolynomial.eval ![x 2, x 3]) hα_zero
        rw [map_zero, eval_eval₂_C_br] at hα0
        have hα0' : eval ![x 2, x 3, 0] (allDegAlpha Q) = 0 :=
          (congrArg (fun f ↦ eval f (allDegAlpha Q)) (funext fun i ↦ by fin_cases i <;> simp)).trans hα0
        rw [hα0', zero_mul, zero_add] at h1
        rw [eval_eval₂_C_br]
        exact (congrArg (fun f ↦ eval f (allDegGamma Q)) (funext fun i ↦ by fin_cases i <;> simp)).trans h1
      refine MvPolynomial.funext fun u ↦ ?_
      rw [map_zero]
      have he := congrArg (MvPolynomial.eval ![0, 0, u 0, u 1]) h4
      rw [map_zero, eval_eval₂_C_br] at he; rw [eval_eval₂_C_br]
      exact (congrArg (fun f ↦ eval f (allDegGamma Q)) (funext fun i ↦ by fin_cases i <;> simp)).trans he
    have h1 := congrArg (MvPolynomial.eval ![a, b]) hα_zero
    have h2 := congrArg (MvPolynomial.eval ![a, b]) hγ_zero
    rw [map_zero, eval_eval₂_C_br] at h1 h2
    refine ⟨?_, ?_⟩
    · exact (congrArg (fun f ↦ eval f (allDegAlpha Q)) (funext fun i ↦ by fin_cases i <;> simp)).trans h1
    · exact (congrArg (fun f ↦ eval f (allDegGamma Q)) (funext fun i ↦ by fin_cases i <;> simp)).trans h2
  have hα4_ne : rename Fin.succ (allDegAlpha Ql) ≠ 0 := fun h0 ↦
    hα' (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  let nz4 : MvPolynomial (Fin 4) K := ∏ i : Fin 4, (1 + C lam * X i)
  have hnz4_ne : nz4 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
    have h1 := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) h0; simp at h1
  have hα1' : clearedAlpha1 Ql = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hα4_ne hnz4_ne) fun x hx ↦ ?_
    rw [map_mul] at hx
    have hmid : (x ∘ Fin.succ) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    have hαx : eval (midTriple x) (allDegAlpha Ql) ≠ 0 := by
      simpa [eval_rename, hmid] using left_ne_zero_of_mul hx
    have hx1 : ∀ i : Fin 4, 1 + lam * x i ≠ 0 := fun i ↦ by
      have h1 := right_ne_zero_of_mul hx; dsimp only [nz4] at h1
      simp only [map_prod, map_add, map_one, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff] at h1
      exact h1 i (Finset.mem_univ i)
    rw [eval_clearedAlpha1 Ql x hαx]
    have hsh : midTriple (shift4Val Ql x) = ![x 2, x 3, 0] := by
      funext i; fin_cases i
      · rfl
      · rfl
      · dsimp only [midTriple, shift4Val, x4Val]; rw [hβ', map_zero]; simp
    rw [hsh, hα_ev ![x 2, x 3, 0] (fun i ↦ by fin_cases i <;> simp [hx1 2, hx1 3])]
    have harg : (fun i : Fin 3 ↦ (![x 2, x 3, 0] : Fin 3 → K) i / (1 + lam * (![x 2, x 3, 0] : Fin 3 → K) i)) =
        ![x 2 / (1 + lam * x 2), x 3 / (1 + lam * x 3), 0] := by
      funext i; fin_cases i <;> simp
    rw [harg, (hQ_m2_zero _ _).1, (hQ_m2_zero _ _).2]; simp
  have hA1' : clearedA1 Ql = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hα4_ne hnz4_ne) fun x hx ↦ ?_
    rw [map_mul] at hx
    have hmid : (x ∘ Fin.succ) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    have hαx : eval (midTriple x) (allDegAlpha Ql) ≠ 0 := by
      simpa [eval_rename, hmid] using left_ne_zero_of_mul hx
    have hx1 : ∀ i : Fin 4, 1 + lam * x i ≠ 0 := fun i ↦ by
      have h1 := right_ne_zero_of_mul hx; dsimp only [nz4] at h1
      simp only [map_prod, map_add, map_one, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff] at h1
      exact h1 i (Finset.mem_univ i)
    rw [eval_clearedA1 Ql x hαx]
    have hsh : shift4Val Ql x = ![x 1, x 2, x 3, 0] := by
      funext i; fin_cases i <;> dsimp only [shift4Val, x4Val] <;> simp [hβ']
    have hA_ev : eval ![x 1, x 2, x 3, 0] (allDegA Ql) = 0 := by
      unfold allDegA
      rw [map_add, map_mul, eval_rename, eval_rename, eval_X]
      have hs : ((![x 1, x 2, x 3, 0] : Fin 4 → K) ∘ Fin.succ) = ![x 2, x 3, 0] := by
        funext i; fin_cases i <;> rfl
      rw [hs, hα_ev ![x 2, x 3, 0] (fun i ↦ by fin_cases i <;> simp [hx1 2, hx1 3]),
        hγ_ev ![x 2, x 3, 0] (fun i ↦ by fin_cases i <;> simp [hx1 2, hx1 3])]
      have harg : (fun i : Fin 3 ↦ (![x 2, x 3, 0] : Fin 3 → K) i / (1 + lam * (![x 2, x 3, 0] : Fin 3 → K) i)) =
          ![x 2 / (1 + lam * x 2), x 3 / (1 + lam * x 3), 0] := by
        funext i; fin_cases i <;> simp
      rw [harg, (hQ_m2_zero _ _).1, (hQ_m2_zero _ _).2]; simp
    rw [hsh, hA_ev, mul_zero]
  have hW0R' : wronskian0 (complementPoly Ql) = 0 :=
    wronskian0_rev_zeroMobiusPoly lam hN.wronskian0_rev hα_ev hγ_ev
  -- Finally, `B' = killVarBT top4V Ql` vanishes to order `≥ 2` on `W_low(x₀, x₁, x₂, x₃)`!
  have hB_vanish' : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Ql)) = 0 := by
    have hBl0 (x₀ x₁ x₂ x₃ : K) :
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Ql) = 0 := by
      rw [eval_killVarBT, update_topProfile_top4V_br, ← eval_layerPoly, eval_layerPoly_eq_bilinear hMA', hβ', hδ']; simp
    have hBl1 (v : Vertex 4) (x₀ x₁ x₂ x₃ : K) :
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (killVarBT top4V Ql)) = 0 := by
      by_cases hv : v = top4V
      · subst hv
        rw [pderiv_eq_zero_of_degreeOf_zero_bt (degreeOf_killVarBT_self top4V Ql), map_zero]
      · -- Express as a polynomial in `Fin 4` and vanish on `nz4 ≠ 0`!
        let P4 : MvPolynomial (Fin 4) K :=
          eval₂ C (fun u : Vertex 4 ↦
            if weightFin5 u = 0 then X 0
            else if weightFin5 u = 1 then X 1
            else if weightFin5 u = 2 then X 2
            else if weightFin5 u = 3 then X 3
            else 0) (pderiv v (killVarBT top4V Ql))
        have hev_P4 (x : Fin 4 → K) :
            eval x P4 = eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v (killVarBT top4V Ql)) := by
          dsimp only [P4]
          induction (pderiv v (killVarBT top4V Ql)) using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
          | mul_X p u ih =>
            simp only [eval₂_mul, eval₂_X, map_mul, ih, eval_X]
            congr 1; rw [topProfile_eq_weightFin5_br]
            generalize weightFin5 u = k; fin_cases k <;> simp
        have hP4_zero : P4 = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz4_ne fun x hx ↦ ?_
          have hx1 : ∀ i : Fin 4, 1 + lam * x i ≠ 0 := fun i ↦ by
            dsimp only [nz4] at hx
            simp only [map_prod, map_add, map_one, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff] at hx
            exact hx i (Finset.mem_univ i)
          rw [hev_P4 x]
          set W := topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0
          have hW1 (u : Vertex 4) (_ : u ≠ top4V) : 1 + lam * W u ≠ 0 := by
            dsimp only [W]; rw [topProfile_eq_weightFin5_br]
            generalize weightFin5 u = k; fin_cases k <;> simp [hx1 0, hx1 1, hx1 2, hx1 3]
          -- Pick `t ≠ W v` with `1 + lam * t ≠ 0`!
          have hex_t : ∃ t : K, t ≠ W v ∧ 1 + lam * t ≠ 0 := by
            by_cases hl : lam = 0
            · exact ⟨W v + 1, by simp, by simp [hl]⟩
            · obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({W v, -lam⁻¹} : Finset K)
              exact ⟨t, fun h ↦ ht (h ▸ Finset.mem_insert_self _ _), fun h ↦ ht (Finset.mem_insert_of_mem
                (Finset.mem_singleton.mpr (by rw [inv_eq_one_div]; field_simp [hl]; linear_combination h)))⟩
          obtain ⟨t, ht_ne, ht1⟩ := hex_t
          have hmaB : IsMultiAffine (killVarBT top4V Ql) := fun u ↦
            (degreeOf_killVarBT_le top4V u Ql).trans (hMA' u)
          have hlin := eval_update_of_degreeOf_le_one (hmaB v) W t
          have hlin0 := eval_update_of_degreeOf_le_one (hmaB v) W (W v)
          rw [update_eq_self, hBl0 (x 0) (x 1) (x 2) (x 3)] at hlin0
          -- Compute `eval (update W v t) (killVarBT top4V Ql)` via `eval_killVarBT_top4V_zeroMobiusPoly`:
          have hWt : eval (update W v t) (killVarBT top4V Ql) = 0 := by
            rw [eval_killVarBT_top4V_zeroMobiusPoly lam hMA (fun u hu ↦ by
              by_cases huv : u = v
              · subst huv; simpa using ht1
              · rw [update_of_ne huv]; exact hW1 u hu)]
            set Y := topProfile (x 0 / (1 + lam * x 0)) (x 1 / (1 + lam * x 1))
              (x 2 / (1 + lam * x 2)) (fun _ ↦ x 3 / (1 + lam * x 3)) 0
            have harg : (fun u ↦ if u = top4V then (0 : K) else update W v t u / (1 + lam * update W v t u)) =
                update Y v (t / (1 + lam * t)) := by
              funext u
              by_cases hut : u = top4V
              · subst hut
                rw [ite_eq_left rfl, update_of_ne (Ne.symm hv)]
                simp [Y, topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide]
              · by_cases huv : u = v
                · subst huv; simp [hut]
                · simp only [hut, ↓reduceIte, update_of_ne huv]
                  dsimp only [W, Y]; rw [topProfile_eq_weightFin5_br, topProfile_eq_weightFin5_br]
                  generalize weightFin5 u = k; fin_cases k <;> simp
            rw [harg]
            have hmaBQ : IsMultiAffine (killVarBT top4V Q) := fun u ↦
              (degreeOf_killVarBT_le top4V u Q).trans (hMA u)
            have hQlin := eval_update_of_degreeOf_le_one (hmaBQ v) Y (t / (1 + lam * t))
            have hQlin0 := eval_update_of_degreeOf_le_one (hmaBQ v) Y (Y v)
            rw [update_eq_self, hB_Wlow0, hB_Wlow1] at hQlin0
            rw [hB_Wlow1] at hQlin
            have hQ0 : eval (update Y v (t / (1 + lam * t))) (killVarBT top4V Q) = 0 := by
              linear_combination hQlin - hQlin0
            rw [hQ0, mul_zero]
          rw [hWt] at hlin
          have hmul : (t - W v) * eval W (pderiv v (killVarBT top4V Ql)) = 0 := by
            linear_combination hlin0 - hlin
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht_ne)
        have he := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, x₃]) hP4_zero
        rw [map_zero, hev_P4] at he; exact he
    intro x₀ x₁ x₂ x₃
    exact homogPartBT_lt_two_eq_zero_of_eval_and_pderiv
      (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (hBl0 x₀ x₁ x₂ x₃) (fun v ↦ hBl1 v x₀ x₁ x₂ x₃)
  exact ⟨hC', hα', hβ', hδ', hΔ', hW0R', hα1', hA1', hB_vanish'⟩

/-! ### 4. Exact `topB = 0` Classification under `S2GZeroNorm Q` (`[CharZero K]`) -/

set_option maxHeartbeats 400000 in
/-- Helper: a multiaffine 4-variable polynomial `f : MvPolynomial (Fin 4) K` vanishing to order `≥ 2`
along the diagonal `(t, t, t, t)` (`∀ t, f(t,t,t,t) = 0 ∧ ∀ r, ∂_r f(t,t,t,t) = 0`) that ALSO vanishes
on `{y_a = 0}` for some `a`, OR on BOTH `{y_0 = y_2 = 0}` and `{y_1 = y_2 = 0}`, OR on BOTH
`{y_1 = y_2 = 0}` and `{y_1 = y_3 = 0}`, OR on all 6 pairs `{y_a = y_b = 0}`, is IDENTICALLY ZERO! -/
private theorem multiaffine4_eq_zero_of_diag_order2 [CharZero K] {f : MvPolynomial (Fin 4) K}
    (hf : ∀ i : Fin 4, f.degreeOf i ≤ 1)
    (hdiag0 : ∀ t : K, eval (fun _ : Fin 4 ↦ t) f = 0)
    (hdiag1 : ∀ t : K, ∀ i : Fin 4, eval (fun _ : Fin 4 ↦ t) (pderiv i f) = 0)
    (hcase :
      (∃ r : Fin 4, ∀ y : Fin 4 → K, y r = 0 → eval y f = 0) ∨
      ((∀ y : Fin 4 → K, y 0 = 0 → y 2 = 0 → eval y f = 0) ∧
       (∀ y : Fin 4 → K, y 1 = 0 → y 2 = 0 → eval y f = 0)) ∨
      ((∀ y : Fin 4 → K, y 1 = 0 → y 2 = 0 → eval y f = 0) ∧
       (∀ y : Fin 4 → K, y 1 = 0 → y 3 = 0 → eval y f = 0)) ∨
      (∀ a b : Fin 4, a ≠ b → ∀ y : Fin 4 → K, y a = 0 → y b = 0 → eval y f = 0)) :
    f = 0 := by
  classical
  -- Represent each of the 16 multiaffine monomials by its indicator mask `m : Fin 4 → Bool`!
  let mon (m : Fin 4 → Bool) : Fin 4 →₀ ℕ :=
    ∑ i : Fin 4, if m i then Finsupp.single i 1 else 0
  have hmon_apply (m : Fin 4 → Bool) (i : Fin 4) : mon m i = if m i then 1 else 0 := by
    dsimp only [mon]; rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single i]
    · split_ifs <;> simp
    · intro j _ hji; split_ifs <;> simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsupp_in (s : Fin 4 →₀ ℕ) (hs : s ∈ f.support) : s = mon (fun i ↦ decide (s i = 1)) := by
    ext i; rw [hmon_apply]
    have hle : s i ≤ 1 := (monomial_le_degreeOf i hs).trans (hf i)
    rcases (by omega : s i = 0 ∨ s i = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  -- Extract the 16 coefficients `c b0 b1 b2 b3 := f.coeff (mon ![b0, b1, b2, b3])`!
  let c (b0 b1 b2 b3 : Bool) : K := f.coeff (mon ![b0, b1, b2, b3])
  have hf_sum (y : Fin 4 → K) :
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
    have h1 : f = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        monomial (mon ![b0, b1, b2, b3]) (c b0 b1 b2 b3) := by
      ext s
      rw [coeff_sum]; simp_rw [coeff_sum, coeff_monomial]
      by_cases hs : s ∈ f.support
      · have heq := hsupp_in s hs
        obtain ⟨a0, ha0⟩ : ∃ a0, decide (s 0 = 1) = a0 := ⟨_, rfl⟩
        obtain ⟨a1, ha1⟩ : ∃ a1, decide (s 1 = 1) = a1 := ⟨_, rfl⟩
        obtain ⟨a2, ha2⟩ : ∃ a2, decide (s 2 = 1) = a2 := ⟨_, rfl⟩
        obtain ⟨a3, ha3⟩ : ∃ a3, decide (s 3 = 1) = a3 := ⟨_, rfl⟩
        have hm : mon ![a0, a1, a2, a3] = s := by
          rw [heq]; congr 1; funext i; fin_cases i
          · exact ha0.symm
          · exact ha1.symm
          · exact ha2.symm
          · exact ha3.symm
        have huniq (b0 b1 b2 b3 : Bool) : mon ![b0, b1, b2, b3] = s ↔ b0 = a0 ∧ b1 = a1 ∧ b2 = a2 ∧ b3 = a3 := by
          rw [← hm]; constructor
          · intro h
            have hi (i : Fin 4) := congrArg (fun g : Fin 4 →₀ ℕ ↦ g i) h
            simp only [hmon_apply] at hi
            refine ⟨?_, ?_, ?_, ?_⟩
            · have := hi 0
              simp only [Matrix.cons_val_zero] at this
              cases b0 <;> cases a0 <;> simp at this ⊢
            · have := hi 1
              simp only [Matrix.cons_val_one] at this
              cases b1 <;> cases a1 <;> simp at this ⊢
            · have := hi 2
              simp only [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at this
              cases b2 <;> cases a2 <;> simp at this ⊢
            · have := hi 3
              simp only [Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at this
              cases b3 <;> cases a3 <;> simp at this ⊢
          · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
        simp only [huniq, Fintype.sum_bool]
        cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> simp [c, ← hm]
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
          (if b0 then y 0 else 1) * (if b1 then y 1 else 1) * (if b2 then y 2 else 1) * (if b3 then y 3 else 1) := by
      rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)]
      · rw [Fin.prod_univ_four]; simp only [hmon_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Matrix.cons_val_succ]
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp
      · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
    simp only [hprod_eval, Bool.false_eq_true, ↓reduceIte]; ring
  -- Helper: evaluate `pderiv i f` using multiaffinity `f(update y i 1) - f(update y i 0)`!
  have hpd_ev (i : Fin 4) (y : Fin 4 → K) :
      eval y (pderiv i f) = eval (update y i 1) f - eval (update y i 0) f := by
    have h1 := eval_update_of_degreeOf_le_one (hf i) y 1
    linear_combination -h1
  -- Extract univariate polynomial vanishing in `t` at `t = 0, 1, 2, 3, 4` (`[CharZero K]` → Vandermonde invertible!)
  have hpoly4 {a0 a1 a2 a3 a4 : K}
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
  -- Extract diagonal order-0 and order-1 equations on the 16 coefficients!
  have hd0 : c false false false false = 0 ∧
      c true false false false + c false true false false + c false false true false + c false false false true = 0 ∧
      c true true false false + c true false true false + c true false false true +
        c false true true false + c false true false true + c false false true true = 0 ∧
      c true true true false + c true true false true + c true false true true + c false true true true = 0 ∧
      c true true true true = 0 :=
    hpoly4 fun t ↦ by have h := hdiag0 t; rw [hf_sum] at h; linear_combination h
  have hd_p0 : c true false false false = 0 ∧
      c true true false false + c true false true false + c true false false true = 0 ∧
      c true true true false + c true true false true + c true false true true = 0 ∧
      c true true true true = 0 := by
    have h := hpoly4 (a0 := c true false false false)
      (a1 := c true true false false + c true false true false + c true false false true)
      (a2 := c true true true false + c true true false true + c true false true true)
      (a3 := c true true true true) (a4 := 0) fun t ↦ by
      have h1 := hdiag1 t 0; rw [hpd_ev, hf_sum, hf_sum] at h1
      simp only [update_self, update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0)] at h1
      linear_combination h1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hd_p1 : c false true false false = 0 ∧
      c true true false false + c false true true false + c false true false true = 0 ∧
      c true true true false + c true true false true + c false true true true = 0 ∧
      c true true true true = 0 := by
    have h := hpoly4 (a0 := c false true false false)
      (a1 := c true true false false + c false true true false + c false true false true)
      (a2 := c true true true false + c true true false true + c false true true true)
      (a3 := c true true true true) (a4 := 0) fun t ↦ by
      have h1 := hdiag1 t 1; rw [hpd_ev, hf_sum, hf_sum] at h1
      simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        update_of_ne (by decide : (2 : Fin 4) ≠ 1), update_of_ne (by decide : (3 : Fin 4) ≠ 1)] at h1
      linear_combination h1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hd_p2 : c false false true false = 0 ∧
      c true false true false + c false true true false + c false false true true = 0 ∧
      c true true true false + c true false true true + c false true true true = 0 ∧
      c true true true true = 0 := by
    have h := hpoly4 (a0 := c false false true false)
      (a1 := c true false true false + c false true true false + c false false true true)
      (a2 := c true true true false + c true false true true + c false true true true)
      (a3 := c true true true true) (a4 := 0) fun t ↦ by
      have h1 := hdiag1 t 2; rw [hpd_ev, hf_sum, hf_sum] at h1
      simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        update_of_ne (by decide : (1 : Fin 4) ≠ 2), update_of_ne (by decide : (3 : Fin 4) ≠ 2)] at h1
      linear_combination h1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hd_p3 : c false false false true = 0 ∧
      c true false false true + c false true false true + c false false true true = 0 ∧
      c true true false true + c true false true true + c false true true true = 0 ∧
      c true true true true = 0 := by
    have h := hpoly4 (a0 := c false false false true)
      (a1 := c true false false true + c false true false true + c false false true true)
      (a2 := c true true false true + c true false true true + c false true true true)
      (a3 := c true true true true) (a4 := 0) fun t ↦ by
      have h1 := hdiag1 t 3; rw [hpd_ev, hf_sum, hf_sum] at h1
      simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 3),
        update_of_ne (by decide : (1 : Fin 4) ≠ 3), update_of_ne (by decide : (2 : Fin 4) ≠ 3)] at h1
      linear_combination h1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  -- From `hd0` + `hd_p0..3`, ALL weight-0, weight-1, weight-3, AND weight-4 coefficients vanish AUTOMATICALLY!
  have h0000 : c false false false false = 0 := hd0.1
  have h1000 : c true false false false = 0 := hd_p0.1
  have h0100 : c false true false false = 0 := hd_p1.1
  have h0010 : c false false true false = 0 := hd_p2.1
  have h0001 : c false false false true = 0 := hd_p3.1
  have h1111 : c true true true true = 0 := hd0.2.2.2.2
  have h0111 : c false true true true = 0 := by linear_combination hd0.2.2.2.1 - hd_p0.2.2.1
  have h1011 : c true false true true = 0 := by linear_combination hd0.2.2.2.1 - hd_p1.2.2.1
  have h1101 : c true true false true = 0 := by linear_combination hd0.2.2.2.1 - hd_p2.2.2.1
  have h1110 : c true true true false = 0 := by linear_combination hd0.2.2.2.1 - hd_p3.2.2.1
  -- So `f` ONLY has the 6 quadratic terms `c1100, c1010, c1001, c0110, c0101, c0011`!
  -- And the 4 linear equations force opposite pairs equal (`c1100 = c0011`, `c1010 = c0101`, `c1001 = c0110`)
  -- with `c1100 + c1010 + c1001 = 0`!
  have h2_01 : (2 : K) * (c true true false false - c false false true true) = 0 := by
    linear_combination hd_p0.2.1 + hd_p1.2.1 - hd_p2.2.1 - hd_p3.2.1
  have h2_02 : (2 : K) * (c true false true false - c false true false true) = 0 := by
    linear_combination hd_p0.2.1 + hd_p2.2.1 - hd_p1.2.1 - hd_p3.2.1
  have h2_03 : (2 : K) * (c true false false true - c false true true false) = 0 := by
    linear_combination hd_p0.2.1 + hd_p3.2.1 - hd_p1.2.1 - hd_p2.2.1
  have hsym01 : c true true false false = c false false true true :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2_01).resolve_left (by norm_num))
  have hsym02 : c true false true false = c false true false true :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2_02).resolve_left (by norm_num))
  have hsym03 : c true false false true = c false true true false :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2_03).resolve_left (by norm_num))
  -- Now prove all 6 quadratic coefficients vanish in EVERY one of the 4 cases!
  have hquad : c true true false false = 0 ∧ c true false true false = 0 ∧ c true false false true = 0 := by
    have hev_pair (a b : Fin 4) (hab : a ≠ b) (y : Fin 4 → K) :
        eval y f =
          c true true false false * (y 0 * y 1 + y 2 * y 3) +
          c true false true false * (y 0 * y 2 + y 1 * y 3) +
          c true false false true * (y 0 * y 3 + y 1 * y 2) := by
      rw [hf_sum, h0000, h1000, h0100, h0010, h0001, h1110, h1101, h1011, h0111, h1111,
        ← hsym01, ← hsym02, ← hsym03]; ring
    rcases hcase with ⟨r, hr⟩ | ⟨h02, h12⟩ | ⟨h12, h13⟩ | hall
    · fin_cases r
      · have e1 := hr ![0, 1, 1, 0] rfl; rw [hev_pair 0 1 (by decide)] at e1
        have e2 := hr ![0, 1, 0, 1] rfl; rw [hev_pair 0 1 (by decide)] at e2
        have e3 := hr ![0, 0, 1, 1] rfl; rw [hev_pair 0 1 (by decide)] at e3
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at e1 e2 e3
        exact ⟨by linear_combination e3, by linear_combination e2, by linear_combination e1⟩
      · have e1 := hr ![1, 0, 1, 0] rfl; rw [hev_pair 0 1 (by decide)] at e1
        have e2 := hr ![1, 0, 0, 1] rfl; rw [hev_pair 0 1 (by decide)] at e2
        have e3 := hr ![0, 0, 1, 1] rfl; rw [hev_pair 0 1 (by decide)] at e3
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at e1 e2 e3
        exact ⟨by linear_combination e3, by linear_combination e1, by linear_combination e2⟩
      · have e1 := hr ![1, 1, 0, 0] rfl; rw [hev_pair 0 1 (by decide)] at e1
        have e2 := hr ![1, 0, 0, 1] rfl; rw [hev_pair 0 1 (by decide)] at e2
        have e3 := hr ![0, 1, 0, 1] rfl; rw [hev_pair 0 1 (by decide)] at e3
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at e1 e2 e3
        exact ⟨by linear_combination e1, by linear_combination e3, by linear_combination e2⟩
      · have e1 := hr ![1, 1, 0, 0] rfl; rw [hev_pair 0 1 (by decide)] at e1
        have e2 := hr ![1, 0, 1, 0] rfl; rw [hev_pair 0 1 (by decide)] at e2
        have e3 := hr ![0, 1, 1, 0] rfl; rw [hev_pair 0 1 (by decide)] at e3
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at e1 e2 e3
        exact ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3⟩
    · have e1 := h02 ![0, 1, 0, 1] rfl rfl; rw [hev_pair 0 1 (by decide)] at e1
      have e2 := h12 ![1, 0, 0, 1] rfl rfl; rw [hev_pair 0 1 (by decide)] at e2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at e1 e2
      have hc02 : c true false true false = 0 := by linear_combination e1
      have hc03 : c true false false true = 0 := by linear_combination e2
      exact ⟨by linear_combination hd_p0.2.1 - hc02 - hc03, hc02, hc03⟩
    · have e1 := h12 ![1, 0, 0, 1] rfl rfl; rw [hev_pair 0 1 (by decide)] at e1
      have e2 := h13 ![1, 0, 1, 0] rfl rfl; rw [hev_pair 0 1 (by decide)] at e2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at e1 e2
      have hc03 : c true false false true = 0 := by linear_combination e1
      have hc02 : c true false true false = 0 := by linear_combination e2
      exact ⟨by linear_combination hd_p0.2.1 - hc02 - hc03, hc02, hc03⟩
    · have e1 := hall 0 1 (by decide) ![0, 0, 1, 1] rfl rfl; rw [hev_pair 0 1 (by decide)] at e1
      have e2 := hall 0 2 (by decide) ![0, 1, 0, 1] rfl rfl; rw [hev_pair 0 1 (by decide)] at e2
      have e3 := hall 0 3 (by decide) ![0, 1, 1, 0] rfl rfl; rw [hev_pair 0 1 (by decide)] at e3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at e1 e2 e3
      exact ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3⟩
  refine MvPolynomial.funext fun y ↦ ?_
  rw [map_zero, hf_sum, h0000, h1000, h0100, h0010, h0001, h1110, h1101, h1011, h0111, h1111,
    ← hsym01, ← hsym02, ← hsym03, hquad.1, hquad.2.1, hquad.2.2]
  ring

/-- Helper converting `S2GZeroNorm Q` into diagonal order `≥ 2` vanishing of the 4-variable
weight-3 slice `B(x₀; x₁⁴; x₂⁶; y₀, y₁, y₂, y₃)`. -/
theorem topB_slice_eq_zero_of_S2GZeroNorm [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm Q) (x₀ x₁ x₂ : K)
    (hcase :
      (∃ r : Fin 4, ∀ y : Fin 4 → K, y r = 0 → eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0) ∨
      ((∀ y : Fin 4 → K, y 0 = 0 → y 2 = 0 → eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0) ∧
       (∀ y : Fin 4 → K, y 1 = 0 → y 2 = 0 → eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0)) ∨
      ((∀ y : Fin 4 → K, y 1 = 0 → y 2 = 0 → eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0) ∧
       (∀ y : Fin 4 → K, y 1 = 0 → y 3 = 0 → eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0)) ∨
      (∀ a b : Fin 4, a ≠ b → ∀ y : Fin 4 → K, y a = 0 → y b = 0 →
        eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0)) :
    ∀ y : Fin 4 → K, eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0 := by
  let subY : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then C x₀
    else if Cube.weight v = 1 then C x₁
    else if Cube.weight v = 2 then C x₂
    else if Cube.weight v = 3 then X (lagW3Idx v)
    else 0
  let f : MvPolynomial (Fin 4) K := eval₂ C subY (killVarBT top4V Q)
  have hev_f (y : Fin 4 → K) : eval y f = eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) := by
    dsimp only [f]
    induction (killVarBT top4V Q) using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p v ih =>
      simp only [eval₂_mul, eval₂_X, map_mul, ih, eval_X]
      congr 1; dsimp only [subY, topProfile]
      split_ifs <;> simp
  have hf_ma (i : Fin 4) : f.degreeOf i ≤ 1 := by
    have hmaB : IsMultiAffine (killVarBT top4V Q) := fun u ↦
      (degreeOf_killVarBT_le top4V u Q).trans (hN.cand.multiAffine u)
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
      · have h0 : Cube.weight u ≠ 0 := by omega
        have h1 : Cube.weight u ≠ 1 := by omega
        have h2 : Cube.weight u ≠ 2 := by omega
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, degreeOf_X]
        by_cases hi : i = lagW3Idx u
        · subst hi
          have hu : u = lagW3 (lagW3Idx u) := (lagW3_lagW3Idx_br u h3).symm
          rw [ite_eq_left rfl, ite_eq_left hu, mul_one, ← hu]
        · have hu : u ≠ lagW3 i := fun h ↦ hi (by subst h; exact (lagW3Idx_lagW3_br i).symm)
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
    have h0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff 0) (hN.B_vanish_Wlow x₀ x₁ x₂ t 0 (by decide))
    rw [coeff_homogPartBT, ite_eq_left (by simp), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    have he := eval_zero_eq_coeff_zero (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (killVarBT top4V Q))
    rw [h0, eval_shiftPolyBT_br] at he; simpa [zero_add] using he
  have hdiag1 (t : K) (i : Fin 4) : eval (fun _ : Fin 4 ↦ t) (pderiv i f) = 0 := by
    have h1 := eval_update_of_degreeOf_le_one (hf_ma i) (fun _ : Fin 4 ↦ t) (t + 1)
    have h0 := eval_update_of_degreeOf_le_one (hf_ma i) (fun _ : Fin 4 ↦ t) t
    rw [update_eq_self] at h0
    rw [hev_f, hev_f] at h0 h1
    have harg : topProfile x₀ x₁ x₂ (update (fun _ : Fin 4 ↦ t) i (t + 1)) 0 =
        update (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (lagW3 i) (t + 1) := by
      funext u
      by_cases hu : u = lagW3 i
      · subst hu
        simp [topProfile, weight_lagW3_br i, lagW3Idx_lagW3_br i]
      · rw [update_of_ne hu]
        unfold topProfile
        split_ifs with h0 h1 h2 h3
        · rfl
        · rfl
        · rfl
        · have hne : lagW3Idx u ≠ i := fun h ↦ hu (by rw [← h]; exact (lagW3_lagW3Idx_br u h3).symm)
          rw [update_of_ne hne]
        · rfl
    rw [harg] at h1
    have hmaB : IsMultiAffine (killVarBT top4V Q) := fun u ↦
      (degreeOf_killVarBT_le top4V u Q).trans (hN.cand.multiAffine u)
    have hQ1 := eval_update_of_degreeOf_le_one (hmaB (lagW3 i)) (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (t + 1)
    have hQ0 := eval_update_of_degreeOf_le_one (hmaB (lagW3 i)) (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) t
    have hself : update (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (lagW3 i) t =
        topProfile x₀ x₁ x₂ (fun _ ↦ t) 0 := by
      rw [update_eq_iff]; exact ⟨by simp [topProfile, weight_lagW3_br i], fun _ _ ↦ rfl⟩
    rw [hself] at hQ0
    -- Extract `eval (W_low) (pderiv (lagW3 i) B) = 0` from `hN.B_vanish_Wlow x₀ x₁ x₂ t 1`!
    have hpdB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (pderiv (lagW3 i) (killVarBT top4V Q)) = 0 := by
      have hc1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single (lagW3 i) 1))
        (hN.B_vanish_Wlow x₀ x₁ x₂ t 1 (by decide))
      rw [coeff_homogPartBT, ite_eq_left (by simp), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc1
      have hc0 : (pderiv (lagW3 i) (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (killVarBT top4V Q))).coeff 0 = 0 := by
        rw [coeff_pderiv]; simp [hc1]
      have he := eval_zero_eq_coeff_zero (pderiv (lagW3 i) (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) (killVarBT top4V Q)))
      rw [hc0, pderiv_shiftPolyBT_br, eval_shiftPolyBT_br] at he; simpa [zero_add] using he
    linear_combination -(h1 - h0) + (hQ1 - hQ0) + hpdB0
  have hf_zero : f = 0 := by
    refine multiaffine4_eq_zero_of_diag_order2 hf_ma hdiag0 hdiag1 ?_
    rcases hcase with ⟨r, hr⟩ | ⟨h02, h12⟩ | ⟨h12, h13⟩ | hall
    · exact Or.inl ⟨r, fun y hy ↦ by rw [hev_f]; exact hr y hy⟩
    · exact Or.inr (Or.inl ⟨fun y h0 h2 ↦ by rw [hev_f]; exact h02 y h0 h2,
        fun y h1 h2 ↦ by rw [hev_f]; exact h12 y h1 h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨fun y h1 h2 ↦ by rw [hev_f]; exact h12 y h1 h2,
        fun y h1 h3 ↦ by rw [hev_f]; exact h13 y h1 h3⟩))
    · exact Or.inr (Or.inr (Or.inr fun a b hab y ha hb ↦ by rw [hev_f]; exact hall a b hab y ha hb))
  intro y
  rw [← hev_f y, hf_zero, map_zero]

/-- If `S2GZeroNorm Q` and `B = killVarBT top4V Q` vanishes on `{lagW3 r = 0}` for ANY single `r : Fin 4`,
then `B(x₀; x₁⁴; x₂⁶; y) = 0` identically for all `x₀, x₁, x₂, y`! -/
theorem topB_eq_zero_of_vanish_lagW3_single [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm Q) (r : Fin 4)
    (hvan : ∀ w : Vertex 4 → K, w (lagW3 r) = 0 → eval w (killVarBT top4V Q) = 0) :
    ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K, eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0 :=
  fun x₀ x₁ x₂ ↦ topB_slice_eq_zero_of_S2GZeroNorm hN x₀ x₁ x₂ (Or.inl ⟨r, fun y hy ↦
    hvan _ (by simp [topProfile, weight_lagW3_br r, lagW3Idx_lagW3_br r, hy])⟩)

/-- **Twin 1 `topB = 0` Theorem (`[CharZero K]`):** under `S2GZeroNorm Q`, if `B = killVarBT top4V Q`
vanishes on `{lagW3 0 = 0, lagW3 2 = 0}` and `{lagW3 1 = 0, lagW3 2 = 0}`, then `B(x₀; x₁⁴; x₂⁶; y) = 0`
identically for all `x₀, x₁, x₂, y`! -/
theorem topB_eq_zero_of_twin1 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm Q)
    (h02 : ∀ w : Vertex 4 → K, w (lagW3 0) = 0 → w (lagW3 2) = 0 → eval w (killVarBT top4V Q) = 0)
    (h12 : ∀ w : Vertex 4 → K, w (lagW3 1) = 0 → w (lagW3 2) = 0 → eval w (killVarBT top4V Q) = 0) :
    ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K, eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0 :=
  fun x₀ x₁ x₂ ↦ topB_slice_eq_zero_of_S2GZeroNorm hN x₀ x₁ x₂ (Or.inr (Or.inl
    ⟨fun y h0 h2 ↦ h02 _ (by simp [topProfile, show Cube.weight (lagW3 0) = 3 by decide,
        show lagW3Idx (lagW3 0) = 0 by decide, h0])
      (by simp [topProfile, show Cube.weight (lagW3 2) = 3 by decide,
        show lagW3Idx (lagW3 2) = 2 by decide, h2]),
     fun y h1 h2 ↦ h12 _ (by simp [topProfile, show Cube.weight (lagW3 1) = 3 by decide,
        show lagW3Idx (lagW3 1) = 1 by decide, h1])
      (by simp [topProfile, show Cube.weight (lagW3 2) = 3 by decide,
        show lagW3Idx (lagW3 2) = 2 by decide, h2])⟩))

/-- **Twin 2 `topB = 0` Theorem (`[CharZero K]`):** under `S2GZeroNorm Q`, if `B = killVarBT top4V Q`
vanishes on `{lagW3 1 = 0, lagW3 2 = 0}` and `{lagW3 1 = 0, lagW3 3 = 0}`, then `B(x₀; x₁⁴; x₂⁶; y) = 0`
identically for all `x₀, x₁, x₂, y`! -/
theorem topB_eq_zero_of_twin2 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm Q)
    (h12 : ∀ w : Vertex 4 → K, w (lagW3 1) = 0 → w (lagW3 2) = 0 → eval w (killVarBT top4V Q) = 0)
    (h13 : ∀ w : Vertex 4 → K, w (lagW3 1) = 0 → w (lagW3 3) = 0 → eval w (killVarBT top4V Q) = 0) :
    ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K, eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0 :=
  fun x₀ x₁ x₂ ↦ topB_slice_eq_zero_of_S2GZeroNorm hN x₀ x₁ x₂ (Or.inr (Or.inr (Or.inl
    ⟨fun y h1 h2 ↦ h12 _ (by simp [topProfile, show Cube.weight (lagW3 1) = 3 by decide,
        show lagW3Idx (lagW3 1) = 1 by decide, h1])
      (by simp [topProfile, show Cube.weight (lagW3 2) = 3 by decide,
        show lagW3Idx (lagW3 2) = 2 by decide, h2]),
     fun y h1 h3 ↦ h13 _ (by simp [topProfile, show Cube.weight (lagW3 1) = 3 by decide,
        show lagW3Idx (lagW3 1) = 1 by decide, h1])
      (by simp [topProfile, show Cube.weight (lagW3 3) = 3 by decide,
        show lagW3Idx (lagW3 3) = 3 by decide, h3])⟩)))

/-- **`w3Deg ≥ 3` `topB = 0` Theorem (`[CharZero K]`):** under `S2GZeroNorm Q`, if `B = killVarBT top4V Q`
vanishes on every pair `{lagW3 a = 0, lagW3 b = 0}` (`a ≠ b`), then `B(x₀; x₁⁴; x₂⁶; y) = 0`
identically for all `x₀, x₁, x₂, y`! -/
theorem topB_eq_zero_of_w3Deg_ge3 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm Q)
    (hall : ∀ a b : Fin 4, a ≠ b → ∀ w : Vertex 4 → K, w (lagW3 a) = 0 → w (lagW3 b) = 0 →
      eval w (killVarBT top4V Q) = 0) :
    ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K, eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0 :=
  fun x₀ x₁ x₂ ↦ topB_slice_eq_zero_of_S2GZeroNorm hN x₀ x₁ x₂ (Or.inr (Or.inr (Or.inr
    fun a b hab y ha hb ↦ hall a b hab _
      (by simp [topProfile, weight_lagW3_br a, lagW3Idx_lagW3_br a, ha])
      (by simp [topProfile, weight_lagW3_br b, lagW3Idx_lagW3_br b, hb]))))

/-! ### 5. `killW3` ↔ `complementPoly` Vanishing Equivalences & `invertPoly`-Linear Exclusion -/

/-- `killW3 (killVarBT top4V Q) = 0` holds iff `complementPoly Q` vanishes identically on
`{bot4V = 0, ∀ r : Fin 4, singV r = 0}`! -/
theorem vanish_bot_all_singV_iff_killW3_B_zero [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    killW3 (killVarBT top4V Q) = 0 ↔
      ∀ w : Vertex 4 → K, w bot4V = 0 → (∀ r : Fin 4, w (singV r) = 0) →
        eval w (complementPoly Q) = 0 := by
  constructor
  · intro h0 w hbot hsing
    have he := congrArg (MvPolynomial.eval (fun v ↦ w (vertexComplement v))) h0
    rw [map_zero, eval_killW3, eval_killVarBT] at he
    rw [eval_complementPoly]
    have harg : update (fun v ↦ if Cube.weight v = 3 then (0 : K) else w (vertexComplement v)) top4V 0 =
        fun v ↦ w (vertexComplement v) := by
      funext v
      by_cases hvt : v = top4V
      · subst hvt; simp [hbot]
      · rw [update_of_ne hvt]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3]
          have hv : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx_br v h3).symm
          rw [hv, vertexComplement_lagW3_br, hsing (lagW3Idx v)]
        · rw [ite_eq_right h3]
    rwa [harg] at he
  · intro hvan
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_zero, eval_killW3, eval_killVarBT]
    let w : Vertex 4 → K := fun u ↦
      update (fun v ↦ if Cube.weight v = 3 then 0 else x v) top4V 0 (vertexComplement u)
    have h1 := hvan w
      (by dsimp only [w]; rw [vertexComplement_bot4V_br, update_self])
      (fun r ↦ by
        dsimp only [w]; rw [vertexComplement_singV_br]
        have hne : lagW3 r ≠ top4V := (show ∀ q : Fin 4, lagW3 q ≠ top4V by decide) r
        rw [update_of_ne hne, ite_eq_left (weight_lagW3_br r)])
    rw [eval_complementPoly] at h1
    have harg : (fun v ↦ w (vertexComplement v)) =
        update (fun v ↦ if Cube.weight v = 3 then 0 else x v) top4V 0 := by
      funext v; dsimp only [w]; rw [vertexComplement_invol_br]
    rwa [harg] at h1

/-- `killW3 Q = 0` holds iff `complementPoly Q` vanishes identically on `{∀ r : Fin 4, singV r = 0}`! -/
theorem vanish_all_singV_iff_killW3_Q_zero [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    killW3 Q = 0 ↔
      ∀ w : Vertex 4 → K, (∀ r : Fin 4, w (singV r) = 0) → eval w (complementPoly Q) = 0 := by
  constructor
  · intro h0 w hsing
    have he := congrArg (MvPolynomial.eval (fun v ↦ w (vertexComplement v))) h0
    rw [map_zero, eval_killW3] at he
    rw [eval_complementPoly]
    have harg : (fun v ↦ if Cube.weight v = 3 then (0 : K) else w (vertexComplement v)) =
        fun v ↦ w (vertexComplement v) := by
      funext v
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3]
        have hv : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx_br v h3).symm
        rw [hv, vertexComplement_lagW3_br, hsing (lagW3Idx v)]
      · rw [ite_eq_right h3]
    rwa [harg] at he
  · intro hvan
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_zero, eval_killW3]
    let w : Vertex 4 → K := fun u ↦ if Cube.weight (vertexComplement u) = 3 then 0 else x (vertexComplement u)
    have h1 := hvan w fun r ↦ by
      dsimp only [w]; rw [vertexComplement_singV_br, ite_eq_left (weight_lagW3_br r)]
    rw [eval_complementPoly] at h1
    have harg : (fun v ↦ w (vertexComplement v)) = fun v ↦ if Cube.weight v = 3 then 0 else x v := by
      funext v; dsimp only [w]; rw [vertexComplement_invol_br]
    rwa [harg] at h1

/-- **Exclusion of `invertPoly`-Linear Candidates from World II S2 (`allDegDisc ≠ 0`):**
For ANY linear polynomial `L = C d + ∑ v, C (c v) * X v` with `c bot4V ≠ 0` and `c top4V ≠ 0`
(including `P_ex = invertPoly (∑ (-1)^|v| X_v)`), `allDegDisc (invertPoly L) ≠ 0`! -/
theorem allDegDisc_invertPoly_linear_ne_zero [Infinite K] (d : K) (c : Vertex 4 → K)
    (hbot : c bot4V ≠ 0) (htop : c top4V ≠ 0) :
    allDegDisc (invertPoly (C d + ∑ v : Vertex 4, C (c v) * X v : MvPolynomial (Vertex 4) K)) ≠ 0 := by
  set L : MvPolynomial (Vertex 4) K := C d + ∑ v : Vertex 4, C (c v) * X v
  have hMA_L : IsMultiAffine L := fun u ↦ by
    dsimp only [L]
    refine (degreeOf_add_le u _ _).trans (max_le (by rw [degreeOf_C]; exact Nat.zero_le 1) ?_)
    refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun v _ ↦ ?_)
    refine (degreeOf_mul_le u _ _).trans ?_
    rw [degreeOf_C, zero_add, degreeOf_X]; split_ifs <;> omega
  set P := invertPoly L
  have hMA_P : IsMultiAffine P := isMultiAffine_invertPoly L
  -- Evaluate `allDegDisc P` at `m = ![1, 1, 1]`!
  -- Wait: for `m = ![1, 1, 1]` and any `x₀, x₄ ≠ 0`:
  -- `eval ![x₀, 1, 1, 1, x₄] (layerPoly P) = x₀ * x₄ * (d + c bot / x₀ + c top / x₄ + S_mid)`
  -- `= (d + S_mid) * x₀ * x₄ + c top * x₀ + c bot * x₄ + 0`!
  -- So at `m = ![1, 1, 1]`: `α = d + S_mid`, `β = c top`, `γ = c bot`, `δ = 0` → `Δ = -c top * c bot ≠ 0`!!
  let m : Fin 3 → K := ![1, 1, 1]
  have hP_ev (x₀ x₄ : K) (hx₀ : x₀ ≠ 0) (hx₄ : x₄ ≠ 0) :
      eval ![x₀, 1, 1, 1, x₄] (layerPoly P) =
        x₀ * x₄ * (d + ∑ v ∈ (Finset.univ.erase bot4V).erase top4V, c v) +
        x₀ * c top4V + x₄ * c bot4V := by
    rw [eval_layerPoly, eval_invertPoly hMA_L _ (fun v ↦ by
      generalize weightFin5 v = k; fin_cases k <;> simp [hx₀, hx₄])]
    have hprod : (∏ v : Vertex 4, (![x₀, 1, 1, 1, x₄] : Fin 5 → K) (weightFin5 v)) = x₀ * x₄ := by
      rw [prod_univ_weight_br]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
        one_pow, mul_one]
    rw [hprod]
    dsimp only [L]
    simp only [map_add, eval_C, map_sum, map_mul, eval_X]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ top4V),
      ← Finset.add_sum_erase (Finset.univ.erase top4V) _ (by decide : bot4V ∈ Finset.univ.erase top4V)]
    have hsum_mid : (∑ v ∈ (Finset.univ.erase top4V).erase bot4V,
        c v * ((![x₀, 1, 1, 1, x₄] : Fin 5 → K) (weightFin5 v))⁻¹) =
        ∑ v ∈ (Finset.univ.erase bot4V).erase top4V, c v := by
      have hset : (Finset.univ.erase (top4V : Vertex 4)).erase bot4V =
          (Finset.univ.erase bot4V).erase top4V := by decide
      rw [hset]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne_top : v ≠ top4V := (Finset.mem_erase.mp hv).1
      have hne_bot : v ≠ bot4V := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      have hw : (![x₀, 1, 1, 1, x₄] : Fin 5 → K) (weightFin5 v) = 1 := by
        have hmid : weightFin5 v = 1 ∨ weightFin5 v = 2 ∨ weightFin5 v = 3 := by
          have : ∀ w : Vertex 4, w ≠ top4V → w ≠ bot4V →
              weightFin5 w = 1 ∨ weightFin5 w = 2 ∨ weightFin5 w = 3 := by decide
          exact this v hne_top hne_bot
        rcases hmid with h | h | h <;> simp [h]
      rw [hw, inv_one, mul_one]
    rw [hsum_mid, show weightFin5 (top4V : Vertex 4) = 4 by decide,
      show weightFin5 (bot4V : Vertex 4) = 0 by decide]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ]
    field_simp [hx₀, hx₄]; ring
  -- Since `K` is infinite, `eval ![x₀, 1, 1, 1, x₄] (layerPoly P)` is bilinear in `(x₀, x₄)` and agrees with
  -- `(d + S_mid) * x₀ * x₄ + c top4V * x₀ + c bot4V * x₄` for ALL `x₀, x₄ ≠ 0`!
  -- Evaluate at `(1, 1), (1, 2), (2, 1), (2, 2)`?Wait: in char 2, `2 = 0`! So pick `a ≠ 0, 1` (since `K` is infinite!)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ Finset.mem_insert_self _ _)
  have ha1 : a ≠ 1 := fun h ↦ ha (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
  have h11 := (eval_layerPoly_eq_bilinear hMA_P 1 1 1 1 1).symm.trans (hP_ev 1 1 one_ne_zero one_ne_zero)
  have h1a := (eval_layerPoly_eq_bilinear hMA_P 1 1 1 1 a).symm.trans (hP_ev 1 a one_ne_zero ha0)
  have ha1' := (eval_layerPoly_eq_bilinear hMA_P a 1 1 1 1).symm.trans (hP_ev a 1 ha0 one_ne_zero)
  have haa := (eval_layerPoly_eq_bilinear hMA_P a 1 1 1 a).symm.trans (hP_ev a a ha0 ha0)
  set α := eval m (allDegAlpha P); set β := eval m (allDegBeta P)
  set γ := eval m (allDegGamma P); set δ := eval m (allDegDelta P)
  set S := d + ∑ v ∈ (Finset.univ.erase bot4V).erase top4V, c v
  have hα_eq : (a - 1) * (a - 1) * (α - S) = 0 := by linear_combination haa - ha1' - h1a + h11
  have hαS : α = S := sub_eq_zero.mp ((mul_eq_zero.mp hα_eq).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr ha1) (sub_ne_zero.mpr ha1)))
  have hβ_eq : (a - 1) * (β - c top4V) = 0 := by linear_combination (ha1' - h11) - (a - 1) * hαS
  have hβc : β = c top4V := sub_eq_zero.mp ((mul_eq_zero.mp hβ_eq).resolve_left (sub_ne_zero.mpr ha1))
  have hγ_eq : (a - 1) * (γ - c bot4V) = 0 := by linear_combination (h1a - h11) - (a - 1) * hαS
  have hγc : γ = c bot4V := sub_eq_zero.mp ((mul_eq_zero.mp hγ_eq).resolve_left (sub_ne_zero.mpr ha1))
  have hδ0 : δ = 0 := by linear_combination h11 - hαS - hβc - hγc
  intro hdisc0
  have he := congrArg (MvPolynomial.eval m) hdisc0
  rw [map_zero] at he; unfold allDegDisc at he
  rw [map_sub, map_mul, map_mul] at he
  change α * δ - β * γ = 0 at he
  rw [hδ0, mul_zero, zero_sub, neg_eq_zero, hβc, hγc] at he
  exact mul_ne_zero htop hbot he

end Bridge

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
