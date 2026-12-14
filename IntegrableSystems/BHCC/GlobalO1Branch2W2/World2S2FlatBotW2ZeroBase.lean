module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VPoleLineClose
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotDichotomy
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2RevDuality
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorRev
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1GradY
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PureLagTheta

/-!
# World II, Subcase S2, `FlatPropBotW2Zero`: Base Exclusions & `botTopDisc` Core (`World2S2FlatBotW2ZeroBase`)

Establishes four unconditional pure-kernel theorems inside `HypWorldIIS2FifthFlatPropBotW2Zero K`:

1. **`not_rev_N2_of_flatPropBot` (Section 1):**
   Using only `hflat` (`layeredGradA = layeredGradB = 0` on `lagW3 0..3`) and multiaffinity of
   `topA`, `topB`, BOTH `topA` and `topB` vanish on every single-coordinate weight-3 perturbation
   `update (fun _ ↦ x₃) k (x₃ + t)` at every `GenericPoleTriple`. Hence `botTopDisc (REV Q)`
   vanishes along every single-coordinate weight-1 line `midProf m + t · e_{singV k}`, so
   `eval (Pi.single (singV k) 1) D_r = 0` for all `k : Fin 4`. Whenever `|N(REV Q)| = 2`,
   `D_r` depends ONLY on the two complementary weight-1 vertices `{singV m₀, singV m₁}` and
   satisfies `∂_{singV m₀} D_r + ∂_{singV m₁} D_r = 0`, forcing `D_r = 0` — contradiction!
   This kills `|N(REV Q)| = 2` across ALL of `FlatPropBot` (both `topA = 0` and `topA ≠ 0`).

2. **`sing_of_flatPropBotW2Zero_of_topA_ne_zero` (Section 2):**
   Whenever `topA Q x₀ x₁ x₂ ≠ 0` at some `GenericPoleTriple` AND `G_pole[W₂] ≠ 0` (`¬Sing`),
   the order-2 weight-2/weight-3 blow-up `(x₀; x₁⁵; x₂ + ε² σ₂; x₃ + ε u)` via
   `crossPoly4_path_limit` and row-scaled `det_wit1`/`det_wit2` yields `∀ p q r, TopPropAt Q p q r`.
   Combining `hypWorldIIS2FifthTopPoleLine_close` (`World2S2VPoleLineClose`) with
   `false_of_caseT_of_g2_ne_zero_of_noPoleLine_of_weight1` (`World2S2TCorMain`) derives `False`
   unconditionally! Hence every `Q` in `W2Zero` with `topA ≠ 0` MUST satisfy `Sing(Q)` (`G_pole[W₂] = 0`).

3. **`two_le_globalMinOrderBT_of_flatPropBot_of_sing` & `eval_splitProfX_rev_pderiv_w1_eq_zero_of_flat` (Section 3):**
   - `Sing(Q)` + `hflat` + `weight1_fact_of_rev` force ALL 15 non-top first derivatives of
     `topAt φ Q` to vanish at every generic pole point, whence all 14 first derivatives of
     `botTopDisc Q` vanish at every `midProf m`, giving `2 ≤ globalMinOrderBT hQ = globalMinOrderBT hR`.
   - Unconditionally from `hflat` alone, `∂_{singV n} (REV Q) (splitProfX (REV Q) x) = 0` for all `n : Fin 4`.

4. **`eval_wt1_homogPartBT_botTopDisc_rev_eq_zero_of_revN1_w2Zero` (Section 4):**
   Inside `W2Zero` with `|N(REV Q)| = 1` (`N(R) = {n₀}`), `botTopDisc R(r₁⁴ + w; r₂⁶; r₃⁴) =
   a_R(r₁⁴ + w) · topA_Q(r₁⁴ + w)`. Since `topA_Q = p_A b₁ + q_A b₂` has `degreeOf n₀ = 1`
   whenever `(p_A, q_A) ≠ (0, 0)`, its product with any nonzero polynomial has `degreeOf n₀ ≥ 1`,
   whereas `D_r` has `degreeOf (singV n₀) = 0`. Therefore `D_r` vanishes identically on all
   purely weight-1 perturbations (`hDr_w2`), for BOTH `topA = 0` and `topA ≠ 0`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV pairV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Common combinatorics & basic `REV` helpers -/

private theorem allDegAlpha_rev_ne_w2z {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0) :
    allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_w2z {Q : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc Q = 0) :
    allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

private theorem weight_vertexComplement_w2z (v : Vertex 4) :
    Cube.weight (vertexComplement v) = 4 - Cube.weight v := by
  revert v; decide

private theorem lagW3_lagW3Idx_w2z (v : Vertex 4) (h : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by
  revert v h; decide

private theorem vertexComplement_lagW3_w2z (k : Fin 4) :
    vertexComplement (lagW3 k) = singV k := by
  revert k; decide

private theorem vertexComplement_singV_w2z (k : Fin 4) :
    vertexComplement (singV k) = lagW3 k := by
  revert k; decide

private theorem vertexComplement_invol_w2z (v : Vertex 4) :
    vertexComplement (vertexComplement v) = v := by
  revert v; decide

private theorem eq_bot4V_of_weight_zero_w2z {v : Vertex 4} (h : Cube.weight v = 0) :
    v = bot4V := by revert v h; decide

private theorem eq_singV_singVIdx_of_weight_one_w2z {v : Vertex 4} (h : Cube.weight v = 1) :
    v = singV (singVIdx v) := by revert v h; decide

private theorem eq_top4V_of_weight_four_w2z {v : Vertex 4} (h : Cube.weight v = 4) :
    v = top4V := by revert v h; decide

private theorem singVIdx_vertexComplement_of_weight_three_w2z {v : Vertex 4} (h : Cube.weight v = 3) :
    singVIdx (vertexComplement v) = lagW3Idx v := by revert v h; decide

private theorem lagW3_ne_top4V_w2z (m : Fin 4) : lagW3 m ≠ top4V := by revert m; decide

private theorem weight_singV_w2z (k : Fin 4) : Cube.weight (singV k) = 1 := by revert k; decide

private theorem lagW3Idx_lagW3_w2z (k : Fin 4) : lagW3Idx (lagW3 k) = k := by revert k; decide

private theorem not_weight_ins_false_top4V_lt4_w2z (j : Fin 5) :
    ¬ (Cube.weight (Fin.insertNth j false top4V : Vertex 5) < 4) := by revert j; decide

private theorem singV_bit_self_w2z (n : Fin 4) : singV n n = true := by revert n; decide

private theorem topProfile_update_top4V_w2z (x₀ x₁ x₂ : K) (y : Fin 4 → K) (c : K) :
    update (topProfile x₀ x₁ x₂ y 0) top4V c = topProfile x₀ x₁ x₂ y c := by
  funext w
  by_cases hw : w = top4V
  · subst hw; simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide]
  · have hle := Cube.CountingCompletion.weight_le w
    have hne4 : Cube.weight w ≠ 4 := fun h4 ↦ hw (eq_top4V_of_weight_four_w2z h4)
    have hcases : Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [update_of_ne hw, topProfile, h]

private theorem topProfile_update_top4V_zero_w2z (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    update (topProfile x₀ x₁ x₂ y 0) top4V 0 = topProfile x₀ x₁ x₂ y 0 :=
  topProfile_update_top4V_w2z x₀ x₁ x₂ y 0

private theorem eq_singV_of_wt1_ne_pair (n₀ n₁ : Fin 4) (hlt : n₀ < n₁) :
    ∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧ m₀ ≠ n₀ ∧ m₀ ≠ n₁ ∧ m₁ ≠ n₀ ∧ m₁ ≠ n₁ ∧
      ∀ v : Vertex 4, Cube.weight v = 1 → v n₀ = false → v n₁ = false →
        v = singV m₀ ∨ v = singV m₁ := by
  revert n₀ n₁ hlt; decide

private theorem singV_bit_false_of_ne (m n : Fin 4) (h : m ≠ n) : (singV m) n = false := by
  revert m n h; decide

private theorem singV_ne_of_ne_w2z (m₀ m₁ : Fin 4) (h : m₀ ≠ m₁) : singV m₀ ≠ singV m₁ := by
  revert m₀ m₁ h; decide

private theorem succAbove_cast_eq_succ_w2z (n n' : Fin 4) (h : n ≠ n') :
    n.castSucc.succAbove n' = n.succ.succAbove n' := by
  revert n n' h; decide

private theorem succAbove_cast_self_w2z (n : Fin 4) : n.castSucc.succAbove n = n.succ := by
  revert n; decide

private theorem succAbove_succ_self_w2z (n : Fin 4) : n.succ.succAbove n = n.castSucc := by
  revert n; decide

private theorem lower4_of_ne_top_w2z (m : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 := by
  revert m v hv; decide

private theorem eval_shiftPolyBT_w2z {σ : Type*} [DecidableEq σ]
    (base : σ → K) (F : MvPolynomial σ K) (w : σ → K) :
    eval w (shiftPolyBT base F) = eval (fun v ↦ w v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

private theorem eval_eq_of_degreeOf_zero_outside_w2z {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {P : σ → Prop}
    (hdeg : ∀ v, ¬ P v → F.degreeOf v = 0) {f g : σ → K}
    (hfg : ∀ v, P v → f v = g v) :
    eval f F = eval g F := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  by_cases hPv : P v
  · rw [hfg v hPv]
  · exfalso
    have hle := monomial_le_degreeOf v hs
    rw [hdeg v hPv] at hle
    exact Finsupp.mem_support_iff.mp hv (Nat.eq_zero_of_le_zero hle)

private theorem eval_homogPartBT_eq_zero_of_eval_smul_eq_zero_w2z [Infinite K]
    {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} {w : σ → K}
    (hsmul : ∀ t : K, eval (fun v ↦ t * w v) F = 0) (d : ℕ) :
    eval w (homogPartBT d F) = 0 := by
  classical
  let p : Polynomial K := aeval (fun v ↦ Polynomial.C (w v) * Polynomial.X) F
  have hp_eval (t : K) : p.eval t = eval (fun v ↦ t * w v) F := by
    dsimp only [p]; clear hsmul p
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
    | mul_X f v ih =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_X, ih]
      ring
  have hp0 : p = 0 := Polynomial.funext fun t ↦ by rw [hp_eval, hsmul t, Polynomial.eval_zero]
  have hcoeff : p.coeff d = eval w (homogPartBT d F) := by
    dsimp only [p]
    conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff]
    unfold homogPartBT
    rw [map_sum]
    have hterm (s : σ →₀ ℕ) :
        (aeval (fun v ↦ Polynomial.C (w v) * Polynomial.X) (monomial s (F.coeff s))).coeff d =
          if s.sum (fun _ e ↦ e) = d then eval w (monomial s (F.coeff s)) else 0 := by
      rw [aeval_monomial, Polynomial.algebraMap_eq, eval_monomial, Finsupp.prod, Finsupp.prod]
      have hprod : (∏ x ∈ s.support, (Polynomial.C (w x) * Polynomial.X) ^ s x) =
          Polynomial.C (∏ x ∈ s.support, w x ^ s x) * Polynomial.X ^ s.sum (fun _ e ↦ e) := by
        simp_rw [mul_pow, ← map_pow]
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
        rfl
      rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hsd : s.sum (fun _ e ↦ e) = d
      · rw [ite_eq_left hsd, ite_eq_left hsd.symm]
      · rw [ite_eq_right hsd, ite_eq_right (Ne.symm hsd)]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [← hcoeff, hp0, Polynomial.coeff_zero]

/-! ### Section 1: Universal `|N(REV Q)| = 2` Kill from `hflat` alone -/

/-- If `F` is multiaffine on `Fin 4` and vanishes along the diagonal `(x₃, x₃, x₃, x₃)` together
with `pderiv k F` at `(x₃, x₃, x₃, x₃)`, then `F` vanishes on `update (fun _ ↦ x₃) k (x₃ + t)`
for every `t : K`. -/
private theorem eval_update_diag_eq_zero_of_flat {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1) {x₃ : K}
    (h0 : eval (fun _ ↦ x₃) F = 0)
    (k : Fin 4) (h1 : eval (fun _ ↦ x₃) (pderiv k F) = 0) (t : K) :
    eval (update (fun _ ↦ x₃) k (x₃ + t)) F = 0 := by
  have hdec := eq_killVarBT_add_X_mul_pderiv (hMA k)
  have hkill_upd : eval (update (fun _ ↦ x₃) k (x₃ + t)) (killVarBT k F) =
      eval (fun _ ↦ x₃) (killVarBT k F) :=
    eval_eq_of_degreeOf_zero_outside_w2z (P := fun i ↦ i ≠ k)
      (fun i hi ↦ by rw [not_not] at hi; subst i; exact degreeOf_killVarBT_self k F)
      (fun i hi ↦ update_of_ne hi _ _)
  have hpd_upd : eval (update (fun _ ↦ x₃) k (x₃ + t)) (pderiv k F) =
      eval (fun _ ↦ x₃) (pderiv k F) :=
    eval_eq_of_degreeOf_zero_outside_w2z (P := fun i ↦ i ≠ k)
      (fun i hi ↦ by rw [not_not] at hi; subst i; exact degreeOf_pderiv_self_eq_zero_bt (hMA k))
      (fun i hi ↦ update_of_ne hi _ _)
  have hbase := congrArg (MvPolynomial.eval (fun _ ↦ x₃)) hdec
  have hupd := congrArg (MvPolynomial.eval (update (fun _ ↦ x₃) k (x₃ + t))) hdec
  simp only [map_add, map_mul, eval_X, update_self] at hbase hupd
  rw [h0, h1, mul_zero, add_zero] at hbase
  rw [hkill_upd, hpd_upd, h1, mul_zero, add_zero, ← hbase] at hupd
  exact hupd

/-- Along any single-coordinate weight-3 perturbation `update (fun _ ↦ x₃) k (x₃ + t)`, `botTopDisc Q`
vanishes identically under `hflat` alone! -/
theorem eval_topProfile_update_diag_botTopDisc_eq_zero [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (x₁ x₂ x₃ t : K) (k : Fin 4) :
    eval (topProfile 0 x₁ x₂ (update (fun _ ↦ x₃) k (x₃ + t)) 0) (botTopDisc Q) = 0 := by
  let poly3 : MvPolynomial (Fin 3) K :=
    aeval (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then (0 : MvPolynomial (Fin 3) K)
      else if Cube.weight v = 1 then X 0
      else if Cube.weight v = 2 then X 1
      else if Cube.weight v = 3 then
        if lagW3Idx v = k then X 2 + C t else X 2
      else 0) (botTopDisc Q)
  have hpoly_eval (u : Fin 3 → K) :
      eval u poly3 = eval (topProfile 0 (u 0) (u 1) (update (fun _ ↦ u 2) k (u 2 + t)) 0) (botTopDisc Q) := by
    dsimp only [poly3]
    rw [eval_aeval_eq]
    refine congrArg (fun f ↦ eval f (botTopDisc Q)) (funext fun v ↦ ?_)
    unfold topProfile
    split_ifs with h0 h1 h2 h3 hk
    · simp
    · simp
    · simp
    · simp [hk, update_self]
    · simp [update_of_ne hk]
    · simp
  have hpoly0 : poly3 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun u hu ↦ ?_
    rw [hpoly_eval]
    have hu_eq : (![u 0, u 1, u 2] : Fin 3 → K) = u := by funext i; fin_cases i <;> rfl
    have hu' : eval ![u 0, u 1, u 2] (allDegAlpha Q) ≠ 0 := by rwa [hu_eq]
    set x₀ : K := -eval ![u 0, u 1, u 2] (allDegGamma Q) / eval ![u 0, u 1, u 2] (allDegAlpha Q)
    have hgen : GenericPoleTriple Q x₀ (u 0) (u 1) := by
      refine ⟨u 2, hu', ?_⟩
      dsimp only [x₀]; rw [div_mul_cancel₀ _ hu']; ring
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen
    obtain ⟨hA1, hB1⟩ := diagTaylor1Vec_eq_zero_of_flat hMA (hflat x₀ (u 0) (u 1) · hgen)
    have hA_pderiv : eval (fun _ ↦ u 2) (pderiv k (topA Q x₀ (u 0) (u 1))) = 0 := by
      have h := hA1 (u 2) k
      simpa [diagTaylor1Vec] using h
    have hB_pderiv : eval (fun _ ↦ u 2) (pderiv k (topB Q x₀ (u 0) (u 1))) = 0 := by
      have h := hB1 (u 2) k
      simpa [diagTaylor1Vec] using h
    have hA0 := eval_update_diag_eq_zero_of_flat (isMultiAffine_topA hMA x₀ (u 0) (u 1))
      (hpole.1 (u 2)) k hA_pderiv t
    have hB0 := eval_update_diag_eq_zero_of_flat (isMultiAffine_topB hMA x₀ (u 0) (u 1))
      (hpole.2 (u 2)) k hB_pderiv t
    have hgid := congrArg (MvPolynomial.eval (topProfile x₀ (u 0) (u 1) (update (fun _ ↦ u 2) k (u 2 + t)) 0))
      (botTop_grand_identity hMA)
    simp only [map_mul, map_add] at hgid
    have hQ0 : eval (topProfile x₀ (u 0) (u 1) (update (fun _ ↦ u 2) k (u 2 + t)) 0) Q = 0 := by
      rw [← eval_topB]; exact hB0
    have hA0' : eval (topProfile x₀ (u 0) (u 1) (update (fun _ ↦ u 2) k (u 2 + t)) 0) (pderiv top4V Q) = 0 := by
      rw [← eval_topA]; exact hA0
    rw [hQ0, hA0', mul_zero, zero_mul, zero_add] at hgid
    have hdeg := (botTopDisc_deg_bot_top hMA).1
    have hagree : eval (topProfile 0 (u 0) (u 1) (update (fun _ ↦ u 2) k (u 2 + t)) 0) (botTopDisc Q) =
        eval (topProfile x₀ (u 0) (u 1) (update (fun _ ↦ u 2) k (u 2 + t)) 0) (botTopDisc Q) :=
      eval_eq_of_degreeOf_zero_outside_w2z (P := fun v ↦ v ≠ bot4V)
        (fun v hv ↦ by rw [not_not] at hv; subst hv; exact hdeg)
        (fun v hv ↦ by
          have hw0 : Cube.weight v ≠ 0 := fun h0 ↦ hv (eq_bot4V_of_weight_zero_w2z h0)
          unfold topProfile; rw [ite_eq_right hw0, ite_eq_right hw0])
    rw [hagree, ← hgid]
  have hev := congrArg (MvPolynomial.eval ![x₁, x₂, x₃]) hpoly0
  rw [hpoly_eval, map_zero] at hev
  exact hev

/-- Under `REV` (`R := complementPoly Q`), `eval_topProfile_update_diag_botTopDisc_eq_zero` implies
that every homogeneous part `homogPartBT d (shiftPolyBT (midProf m) (botTopDisc R))` vanishes at
every weight-1 basis vector `Pi.single (singV k) 1`! -/
theorem eval_single_wt1_homogPartBT_botTopDisc_rev_eq_zero [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (m : Fin 3 → K) (k : Fin 4) (d : ℕ) :
    eval (Pi.single (M := fun _ ↦ K) (singV k) (1 : K))
      (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))) = 0 := by
  refine eval_homogPartBT_eq_zero_of_eval_smul_eq_zero_w2z (fun t ↦ ?_) d
  rw [eval_shiftPolyBT_w2z, botTopDisc_complementPoly, eval_rename]
  have hprof : (fun v ↦ t * Pi.single (M := fun _ ↦ K) (singV k) (1 : K) v + midProf m v) ∘ vertexComplement =
      topProfile 0 (m 2) (m 1) (update (fun _ ↦ m 0) k (m 0 + t)) 0 := by
    funext v
    simp only [Function.comp_apply]
    have hwc := weight_vertexComplement_w2z v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · have hne : vertexComplement v ≠ singV k := fun h ↦ by
        have := congrArg Cube.weight h; rw [hwc, h0, weight_singV_w2z] at this; omega
      rw [Pi.single_eq_of_ne hne, mul_zero, zero_add]
      have hwf : weightFin5 (vertexComplement v) = 4 := Fin.ext (by simp [weightFin5, hwc, h0])
      simp [midProf, hwf, topProfile, h0]
    · have hne : vertexComplement v ≠ singV k := fun h ↦ by
        have := congrArg Cube.weight h; rw [hwc, h1, weight_singV_w2z] at this; omega
      rw [Pi.single_eq_of_ne hne, mul_zero, zero_add]
      have hwf : weightFin5 (vertexComplement v) = 3 := Fin.ext (by simp [weightFin5, hwc, h1])
      simp [midProf, hwf, topProfile, h1]
    · have hne : vertexComplement v ≠ singV k := fun h ↦ by
        have := congrArg Cube.weight h; rw [hwc, h2, weight_singV_w2z] at this; omega
      rw [Pi.single_eq_of_ne hne, mul_zero, zero_add]
      have hwf : weightFin5 (vertexComplement v) = 2 := Fin.ext (by simp [weightFin5, hwc, h2])
      simp [midProf, hwf, topProfile, h2]
    · have hwf : weightFin5 (vertexComplement v) = 1 := Fin.ext (by simp [weightFin5, hwc, h3])
      have hmid : midProf m (vertexComplement v) = m 0 := by simp [midProf, hwf]
      rw [hmid]
      simp only [topProfile, h3, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega,
        show ¬ (3 = 2) by omega, ↓reduceIte]
      by_cases hidx : lagW3Idx v = k
      · have hvc : vertexComplement v = singV k := by
          rw [← lagW3_lagW3Idx_w2z v h3, hidx, vertexComplement_lagW3_w2z]
        rw [hvc, Pi.single_eq_same, hidx, update_self]; ring
      · have hne : vertexComplement v ≠ singV k := fun h ↦ hidx (by
          have h1' := congrArg vertexComplement h
          rw [vertexComplement_invol_w2z, vertexComplement_singV_w2z] at h1'
          rw [h1', lagW3Idx_lagW3_w2z])
        rw [Pi.single_eq_of_ne hne, mul_zero, zero_add, update_of_ne hidx]
    · have hne : vertexComplement v ≠ singV k := fun h ↦ by
        have := congrArg Cube.weight h; rw [hwc, h4, weight_singV_w2z] at this; omega
      rw [Pi.single_eq_of_ne hne, mul_zero, zero_add]
      have hwf : weightFin5 (vertexComplement v) = 0 := Fin.ext (by simp [weightFin5, hwc, h4])
      simp [midProf, hwf, topProfile, h4]
  rw [hprof]
  exact eval_topProfile_update_diag_botTopDisc_eq_zero hMA hα hΔ hW0R hflat (m 2) (m 1) (m 0) t k

/-- A homogeneous polynomial `F` of degree `d` in two variables `u ≠ v` satisfying
`pderiv u F + pderiv v F = 0` and `eval (Pi.single u 1) F = 0` MUST be `0`! -/
private theorem eq_zero_of_twoVar_homog_layerSum_and_single [CharZero K]
    {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} {u v : σ} (huv : u ≠ v)
    {d : ℕ} (hhom : F.IsHomogeneous d)
    (hdeg : ∀ w : σ, w ≠ u → w ≠ v → F.degreeOf w = 0)
    (hsum : pderiv u F + pderiv v F = 0)
    (hsingle : eval (Pi.single u (1 : K)) F = 0) : F = 0 := by
  classical
  -- Every monomial `s` in `F.support` is `k • single u 1 + (d - k) • single v 1`!
  -- By `pderiv u F + pderiv v F = 0`, `((k+1) : K) * coeff (k+1, d-k-1) + ((d-k) : K) * coeff (k, d-k) = 0`,
  -- so every coefficient is an explicit rational multiple of `coeff (d, 0) = eval (Pi.single u 1) F = 0`!
  let mon (k : ℕ) : σ →₀ ℕ := Finsupp.single u k + Finsupp.single v (d - k)
  have hmon_d : F.coeff (mon d) = 0 := by
    have hev : eval (Pi.single (M := fun _ ↦ K) u (1 : K)) F = F.coeff (mon d) := by
      conv_lhs => rw [F.as_sum]
      rw [map_sum]
      have hterm (s : σ →₀ ℕ) (hs : s ∈ F.support) :
          eval (Pi.single (M := fun _ ↦ K) u (1 : K)) (monomial s (F.coeff s)) =
            if s = mon d then F.coeff (mon d) else 0 := by
        rw [eval_monomial, Finsupp.prod]
        by_cases hsd : s = mon d
        · subst hsd
          rw [ite_eq_left rfl]
          have hprod : (∏ w ∈ (mon d).support, (Pi.single (M := fun _ ↦ K) u (1 : K) w) ^ (mon d w)) = 1 := by
            refine Finset.prod_eq_one fun w hw ↦ ?_
            have hwu : w = u := by
              by_contra hne
              have h0 : mon d w = 0 := by
                simp [mon, Finsupp.single_apply, Ne.symm hne, Nat.sub_self]
              exact Finsupp.mem_support_iff.mp hw h0
            subst hwu; simp
          rw [hprod, mul_one]
        · rw [ite_eq_right hsd]
          have hex : ∃ w ∈ s.support, w ≠ u := by
            by_contra hall
            push Not at hall
            apply hsd; ext w
            by_cases hwu : w = u
            · subst w
              have htot : s.sum (fun _ e ↦ e) = d := by
                simpa [Finsupp.weight_apply, Finsupp.degree_apply] using hhom (mem_support_iff.mp hs)
              rw [Finsupp.sum, Finset.sum_eq_single u] at htot
              · simp [mon, Nat.sub_self, htot]
              · intro x hx hxu; exact absurd (hall x hx) hxu
              · intro hu_not
                have hs0 : s u = 0 := Finsupp.notMem_support_iff.mp hu_not
                have hzero : s = 0 := by
                  ext x; by_cases hx : x = u
                  · subst x; exact hs0
                  · by_contra hne; exact hx (hall x (Finsupp.mem_support_iff.mpr hne))
                subst hzero; simp [mon, Nat.sub_self] at htot ⊢
            · have hsw : s w = 0 := by
                by_contra hne; exact hwu (hall w (Finsupp.mem_support_iff.mpr hne))
              simp [mon, hsw, Finsupp.single_apply, Ne.symm hwu, Nat.sub_self]
          obtain ⟨w, hw, hwu⟩ := hex
          have h0 : (∏ x ∈ s.support, (Pi.single (M := fun _ ↦ K) u (1 : K) x) ^ (s x)) = 0 := by
            refine Finset.prod_eq_zero hw ?_
            rw [Pi.single_eq_of_ne hwu]
            exact zero_pow (Finsupp.mem_support_iff.mp hw)
          rw [h0, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      by_cases hm : mon d ∈ F.support
      · rw [Finset.sum_ite_eq', ite_eq_left hm]
      · rw [Finset.sum_ite_eq', ite_eq_right hm]
        exact (notMem_support_iff.mp hm).symm
    rw [← hev]; exact hsingle
  have hmon_zero : ∀ j ≤ d, F.coeff (mon (d - j)) = 0 := by
    intro j
    induction j with
    | zero => intro _; simpa using hmon_d
    | succ j ih =>
      intro hj
      set k := d - (j + 1) with hkdef
      have hk1 : k + 1 = d - j := by omega
      have hprev : F.coeff (mon (k + 1)) = 0 := by rw [hk1]; exact ih (by omega)
      set s₀ : σ →₀ ℕ := Finsupp.single u k + Finsupp.single v (d - k - 1)
      have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff s₀) hsum
      rw [MvPolynomial.coeff_add, coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
      have hs_u : s₀ + Finsupp.single u 1 = mon (k + 1) := by
        ext w; dsimp only [s₀, mon]
        by_cases hwu : w = u
        · subst w; simp [Finsupp.single_apply, huv]
        · by_cases hwv : w = v
          · subst w; simp [Finsupp.single_apply, huv.symm]; omega
          · simp [Finsupp.single_apply, Ne.symm hwu, Ne.symm hwv]
      have hs_v : s₀ + Finsupp.single v 1 = mon k := by
        ext w; dsimp only [s₀, mon]
        by_cases hwu : w = u
        · subst w; simp [Finsupp.single_apply, huv]
        · by_cases hwv : w = v
          · subst w; simp [Finsupp.single_apply, huv.symm]; omega
          · simp [Finsupp.single_apply, Ne.symm hwu, Ne.symm hwv]
      rw [hs_u, hs_v, hprev, zero_mul, zero_add] at hc
      have hnat : ((s₀ v : K) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (s₀ v)
      exact (mul_eq_zero.mp hc).resolve_right hnat
  ext s
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hs_mem : s ∈ F.support := mem_support_iff.mpr hne
  have htot : s.sum (fun _ e ↦ e) = d := by
    simpa [Finsupp.weight_apply, Finsupp.degree_apply] using hhom hne
  have hsupp_sub : ∀ w ∈ s.support, w = u ∨ w = v := by
    intro w hw
    by_contra hnot; push Not at hnot
    have hle := monomial_le_degreeOf w hs_mem
    rw [hdeg w hnot.1 hnot.2] at hle
    exact Finsupp.mem_support_iff.mp hw (Nat.eq_zero_of_le_zero hle)
  have hsu_le : s u ≤ d := by
    rw [← htot]
    by_cases hu : u ∈ s.support
    · exact Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) hu
    · rw [Finsupp.notMem_support_iff.mp hu]; omega
  have hsum_uv : s u + s v = d := by
    rw [← htot, Finsupp.sum]
    have hsub : s.support ⊆ {u, v} := fun w hw ↦ by
      rcases hsupp_sub w hw with rfl | rfl <;> simp
    have hsub_eq := Finset.sum_subset hsub (fun w _ hw ↦ Finsupp.notMem_support_iff.mp hw)
    rw [hsub_eq, Finset.sum_pair huv]
  have hs_eq : s = mon (d - (d - s u)) := by
    ext w; dsimp only [mon]
    by_cases hwu : w = u
    · subst w; simp [Finsupp.single_apply, huv]; omega
    · by_cases hwv : w = v
      · subst w; simp [Finsupp.single_apply, huv.symm]; omega
      · have h0 : s w = 0 := by
          by_contra hwne; rcases hsupp_sub w (Finsupp.mem_support_iff.mpr hwne) with rfl | rfl
          · exact hwu rfl
          · exact hwv rfl
        simp [h0, Finsupp.single_apply, Ne.symm hwu, Ne.symm hwv]
  rw [hs_eq] at hne
  exact hne (hmon_zero (d - s u) (by omega))

/-- **Universal `|N(REV Q)| = 2` Kill inside `FlatPropBot` (needs ONLY `hflat` — works for BOTH
`topA = 0` and `topA ≠ 0`, BOTH `Sing` and `¬Sing`!):** -/
theorem not_rev_N2_of_flatPropBot [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ n₁ : Fin 4} (hlt : n₀ < n₁)
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hn₁ : clearedGradY (complementPoly Q) (lagW3 n₁) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY (complementPoly Q) (lagW3 n) = 0) :
    False := by
  classical
  let R := complementPoly Q
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hR).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_w2z hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_w2z hΔ
  obtain ⟨DBT, hDBT_ne, hDBT_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  have hDBT4_ne : rename (Fin.succ : Fin 3 → Fin 4) DBT ≠ 0 := fun h0 ↦
    hDBT_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (h0.trans (map_zero _).symm))
  have hprod_ne : splitRegPoly R * clearedGradY R (lagW3 n₀) * clearedGradY R (lagW3 n₁) *
      rename (Fin.succ : Fin 3 → Fin 4) DBT ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hregR hn₀) hn₁) hDBT4_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  have hsr : IsSplitRegular R x := (eval_splitRegPoly_ne_zero_iff R x).mp hx.1.1.1
  have hgn0 : eval (splitProfY R x) (pderiv (lagW3 n₀) R) ≠ 0 := by
    have h1 := hx.1.1.2
    rw [eval_clearedGradY R (lagW3 n₀) x hsr.1 hsr.2.1] at h1
    exact right_ne_zero_of_mul h1
  have hgn1 : eval (splitProfY R x) (pderiv (lagW3 n₁) R) ≠ 0 := by
    have h1 := hx.1.2
    rw [eval_clearedGradY R (lagW3 n₁) x hsr.1 hsr.2.1] at h1
    exact right_ne_zero_of_mul h1
  set r := globalMinOrderBT hCR
  set D_r := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  have hDr_ne : D_r ≠ 0 := hDBT_spec (midTriple x) hx.2
  have hDr_wt1 : ∀ v : Vertex 4, Cube.weight v ≠ 1 → D_r.degreeOf v = 0 :=
    botTopDisc_degreeOf_eq_zero_of_N2 hCR hαR hΔR hregR hlt hother hsr hgn0 hgn1
  have hD_top : D_r.degreeOf top4V = 0 := hDr_wt1 top4V (by decide)
  have hother_ev (n : Fin 4) (h0 : n ≠ n₀) (h1 : n ≠ n₁) :
      eval (splitProfY R x) (pderiv (lagW3 n) R) = 0 :=
    (clearedGradY_eq_zero_iff_eval_split hregR (lagW3 n)).mp (hother n h0 h1) x hsr
  have hkill_bit (n n' : Fin 4) (hne : n ≠ n')
      (hgn : eval (splitProfY R x) (pderiv (lagW3 n) R) ≠ 0)
      (hrest : ∀ q : Fin 4, q ≠ n → q ≠ n' → eval (splitProfY R x) (pderiv (lagW3 q) R) = 0) :
      ∀ v : Vertex 4, v n = true → D_r.degreeOf v = 0 := by
    refine degreeOf_eq_zero_of_lower_adj_eq hD_top n fun u₁ ↦ ?_
    have heq := botTopDisc_sum_eq_of_splitReg hCR hαR hΔR hsr u₁ n.castSucc n.succ
    dsimp only at heq
    have hred (f : Fin 5) :
        (∑ q : Fin 4, eval (splitProfY R x) (pderiv (lagW3 q) R) *
          eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth (f.succAbove q) false v, lower4_of_ne_top_w2z (f.succAbove q) hv⟩ else 0) D_r) =
        eval (splitProfY R x) (pderiv (lagW3 n) R) *
          eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth (f.succAbove n) false v, lower4_of_ne_top_w2z (f.succAbove n) hv⟩ else 0) D_r +
        eval (splitProfY R x) (pderiv (lagW3 n') R) *
          eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth (f.succAbove n') false v, lower4_of_ne_top_w2z (f.succAbove n') hv⟩ else 0) D_r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ n'⟩)]
      have h0 : ∑ q ∈ (Finset.univ.erase n).erase n',
          eval (splitProfY R x) (pderiv (lagW3 q) R) *
            eval (fun v : Vertex 4 ↦
              if hv : v ≠ top4V then u₁ ⟨Fin.insertNth (f.succAbove q) false v, lower4_of_ne_top_w2z (f.succAbove q) hv⟩ else 0) D_r = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        rw [hrest q (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq), zero_mul]
      rw [h0, add_zero]
    rw [hred n.castSucc, hred n.succ, succAbove_cast_eq_succ_w2z n n' hne,
      succAbove_cast_self_w2z n, succAbove_succ_self_w2z n] at heq
    have hmul : eval (splitProfY R x) (pderiv (lagW3 n) R) *
        (eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth n.castSucc false v, lower4_of_ne_top_w2z n.castSucc hv⟩ else 0) D_r -
         eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth n.succ false v, lower4_of_ne_top_w2z n.succ hv⟩ else 0) D_r) = 0 := by
      linear_combination -heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hgn)
  have hbit0 := hkill_bit n₀ n₁ (ne_of_lt hlt) hgn0 hother_ev
  have hbit1 := hkill_bit n₁ n₀ (ne_of_lt hlt).symm hgn1 (fun q h1 h0 ↦ hother_ev q h0 h1)
  obtain ⟨m₀, m₁, hmne, hm00, hm01, hm10, hm11, hcases⟩ := eq_singV_of_wt1_ne_pair n₀ n₁ hlt
  have hdeg_out : ∀ v : Vertex 4, v ≠ singV m₀ → v ≠ singV m₁ → D_r.degreeOf v = 0 := by
    intro v hv0 hv1
    by_cases hwt1 : Cube.weight v = 1
    · by_cases hb0 : v n₀ = true
      · exact hbit0 v hb0
      · by_cases hb1 : v n₁ = true
        · exact hbit1 v hb1
        · rcases hcases v hwt1 (Bool.eq_false_iff.mpr hb0) (Bool.eq_false_iff.mpr hb1) with rfl | rfl
          · exact absurd rfl hv0
          · exact absurd rfl hv1
    · exact hDr_wt1 v hwt1
  have hlayer1 := homogPartBT_globalMinOrder_layer_deriv_zero hCR hαR hΔR (0 : Fin 3) (midTriple x)
  have hsum_m01 : pderiv (singV m₀) D_r + pderiv (singV m₁) D_r = 0 := by
    have hfilt : (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = (0 : Fin 3).val + 1)) =
        {singV 0, singV 1, singV 2, singV 3} := by decide
    have hm0_mem : singV m₀ ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = (0 : Fin 3).val + 1) := by
      rw [hfilt]; fin_cases m₀ <;> simp
    have hm1_mem : singV m₁ ∈ (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = (0 : Fin 3).val + 1)).erase (singV m₀) := by
      refine Finset.mem_erase.mpr ⟨singV_ne_of_ne_w2z m₁ m₀ hmne.symm, ?_⟩
      rw [hfilt]; fin_cases m₁ <;> simp
    rw [← Finset.add_sum_erase _ _ hm0_mem, ← Finset.add_sum_erase _ _ hm1_mem] at hlayer1
    have hrest : ∑ v ∈ ((Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = (0 : Fin 3).val + 1)).erase (singV m₀)).erase (singV m₁),
        pderiv v D_r = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
      exact (mem_vars_iff_degreeOf_ne_zero.mp hmem)
        (hdeg_out v (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv))
    rw [hrest, add_zero] at hlayer1
    exact hlayer1
  have hhom : D_r.IsHomogeneous r := homogPartBT_isHomogeneous r _
  have hsingle := eval_single_wt1_homogPartBT_botTopDisc_rev_eq_zero hCQ.multiAffine hα hΔ hW0R hflat
    (midTriple x) m₀ r
  exact hDr_ne (eq_zero_of_twoVar_homog_layerSum_and_single (singV_ne_of_ne_w2z m₀ m₁ hmne)
    hhom hdeg_out hsum_m01 hsingle)

/-! ### Section 2: `topA ≠ 0 ∧ G_pole[W₂] ≠ 0` Kill via Weight-2 `ε²` Blow-up -/

private theorem faceQuad_eq_zero_w2z {p q ρ : K} {j : Fin 5}
    (h : (C p * b1Face j + C q * b2Face j + C ρ : MvPolynomial Edge5 K) = 0) :
    p = 0 ∧ q = 0 ∧ ρ = 0 := by
  have hev : ∀ u : Edge5 → K,
      p * ((u (edge5Of j 0) - u (edge5Of j 1)) * (u (edge5Of j 2) - u (edge5Of j 3))) +
        q * ((u (edge5Of j 0) - u (edge5Of j 2)) * (u (edge5Of j 1) - u (edge5Of j 3))) +
        ρ = 0 := fun u ↦ by
    have h' := congrArg (MvPolynomial.eval u) h
    simp only [map_add, map_mul, eval_C, eval_b1Face, eval_b2Face, map_zero,
      b1Poly, b2Poly, map_sub, eval_X] at h'
    exact h'
  have h0 := hev (fun _ ↦ 0)
  simp only [sub_self, mul_zero, zero_add] at h0
  have h1 := hev (fun e ↦ if e = edge5Of j 0 ∨ e = edge5Of j 2 then 1 else 0)
  have h2 := hev (fun e ↦ if e = edge5Of j 0 ∨ e = edge5Of j 1 then 1 else 0)
  have hne : ∀ (j' : Fin 5) (a b : Fin 4), a ≠ b → edge5Of j' a ≠ edge5Of j' b := by decide
  simp only [true_or, or_true, ↓reduceIte, hne j 1 0 (by decide), hne j 1 2 (by decide),
    hne j 3 0 (by decide), hne j 3 2 (by decide), hne j 2 0 (by decide), hne j 2 1 (by decide),
    hne j 3 1 (by decide), or_self, h0] at h1 h2
  refine ⟨by linear_combination h1, by linear_combination h2, h0⟩

private def d1Int_w2z (v : Edge5 → ℤ) (i : Fin 5) (e : Edge5) : ℤ :=
  (if e = edge5Of i 0 then v (edge5Of i 2) - v (edge5Of i 3) else 0) +
  (if e = edge5Of i 1 then -(v (edge5Of i 2) - v (edge5Of i 3)) else 0) +
  (if e = edge5Of i 2 then v (edge5Of i 0) - v (edge5Of i 1) else 0) +
  (if e = edge5Of i 3 then -(v (edge5Of i 0) - v (edge5Of i 1)) else 0)

private def d2Int_w2z (v : Edge5 → ℤ) (i : Fin 5) (e : Edge5) : ℤ :=
  (if e = edge5Of i 0 then v (edge5Of i 1) - v (edge5Of i 3) else 0) +
  (if e = edge5Of i 1 then v (edge5Of i 0) - v (edge5Of i 2) else 0) +
  (if e = edge5Of i 2 then -(v (edge5Of i 1) - v (edge5Of i 3)) else 0) +
  (if e = edge5Of i 3 then -(v (edge5Of i 0) - v (edge5Of i 2)) else 0)

private def wit2_w2z (e : Edge5) : ℤ :=
  match e.1.1.val, e.1.2.val with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 1
  | 1, 2 => 2 | 1, 3 => 0 | 1, 4 => 2
  | 2, 3 => 2 | 2, 4 => 1
  | _, _ => 2

private def cols2_w2z : Fin 5 → Edge5
  | 0 => ⟨(0, 4), by decide⟩
  | 1 => ⟨(1, 2), by decide⟩
  | 2 => ⟨(1, 3), by decide⟩
  | 3 => ⟨(2, 3), by decide⟩
  | 4 => ⟨(2, 4), by decide⟩

private theorem d1_wit1_w2z : (Matrix.of fun i k ↦ d1Int_w2z w3WitnessInt i (w3WitnessCols k)) =
    !![1, -1, -2, 2, 0; 4, 0, 0, 0, -4; 0, -3, 0, 0, 3; 0, 0, -2, 0, 0; 0, 0, 0, 1, 0] := by
  decide

private theorem d2_wit1_w2z : (Matrix.of fun i k ↦ d2Int_w2z w3WitnessInt i (w3WitnessCols k)) =
    !![1, -2, -1, 2, 0; 3, 0, 0, 0, -4; 0, -1, 0, 0, 1; 0, 0, 1, 0, 0; 0, 0, 0, -3, 0] := by
  decide

private theorem d1_wit2_w2z : (Matrix.of fun i k ↦ d1Int_w2z wit2_w2z i (cols2_w2z k)) =
    !![1, 0, 0, 0, 0; 0, 2, -2, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0; -1, 0, 0, 0, -1] := by
  decide

private theorem d2_wit2_w2z : (Matrix.of fun i k ↦ d2Int_w2z wit2_w2z i (cols2_w2z k)) =
    !![2, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0; 0, 0, 0, 0, 0] := by
  decide

private theorem eval_pderiv_b1Face_w2z (i : Fin 5) (e : Edge5) (u : Edge5 → K) :
    eval u (pderiv e (b1Face i)) =
      (if e = edge5Of i 0 then u (edge5Of i 2) - u (edge5Of i 3) else 0) +
      (if e = edge5Of i 1 then -(u (edge5Of i 2) - u (edge5Of i 3)) else 0) +
      (if e = edge5Of i 2 then u (edge5Of i 0) - u (edge5Of i 1) else 0) +
      (if e = edge5Of i 3 then -(u (edge5Of i 0) - u (edge5Of i 1)) else 0) := by
  simp only [b1Face, Derivation.leibniz, map_sub, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
  have hpi (m : Fin 4) : eval u (Pi.single (M := fun _ ↦ MvPolynomial Edge5 K) e 1 (edge5Of i m)) =
      if e = edge5Of i m then 1 else 0 := by
    by_cases he : e = edge5Of i m
    · subst he; simp
    · simp [Ne.symm he, he]
  rw [hpi 0, hpi 1, hpi 2, hpi 3]; split_ifs <;> ring

private theorem eval_pderiv_b2Face_w2z (i : Fin 5) (e : Edge5) (u : Edge5 → K) :
    eval u (pderiv e (b2Face i)) =
      (if e = edge5Of i 0 then u (edge5Of i 1) - u (edge5Of i 3) else 0) +
      (if e = edge5Of i 1 then u (edge5Of i 0) - u (edge5Of i 2) else 0) +
      (if e = edge5Of i 2 then -(u (edge5Of i 1) - u (edge5Of i 3)) else 0) +
      (if e = edge5Of i 3 then -(u (edge5Of i 0) - u (edge5Of i 2)) else 0) := by
  simp only [b2Face, Derivation.leibniz, map_sub, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
  have hpi (m : Fin 4) : eval u (Pi.single (M := fun _ ↦ MvPolynomial Edge5 K) e 1 (edge5Of i m)) =
      if e = edge5Of i m then 1 else 0 := by
    by_cases he : e = edge5Of i m
    · subst he; simp
    · simp [Ne.symm he, he]
  rw [hpi 0, hpi 1, hpi 2, hpi 3]; split_ifs <;> ring

private theorem det_wit1_w2z (p q : K) :
    (Matrix.of fun i k : Fin 5 ↦
      -(p * ((!![1, -1, -2, 2, 0; 4, 0, 0, 0, -4; 0, -3, 0, 0, 3; 0, 0, -2, 0, 0;
          0, 0, 0, 1, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K) +
        q * ((!![1, -2, -1, 2, 0; 3, 0, 0, 0, -4; 0, -1, 0, 0, 1; 0, 0, 1, 0, 0;
          0, 0, 0, -3, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K))).det =
      q * (p - 3 * q) * (2 * p - q) * (3 * p + q) * (3 * p + 2 * q) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

private theorem det_wit2_w2z (p q : K) :
    (Matrix.of fun i k : Fin 5 ↦
      -(p * ((!![1, 0, 0, 0, 0; 0, 2, -2, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0;
          -1, 0, 0, 0, -1] : Matrix (Fin 5) (Fin 5) ℤ) i k : K) +
        q * ((!![2, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0;
          0, 0, 0, 0, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K))).det =
      -4 * p ^ 2 * (p + q) ^ 2 * (p + 2 * q) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **Row-scaled algebraic independence** for the weight-2 `ε²` blow-up: when `pB = -f * pA`,
`qB = -f * qA`, `(pA, qA) ≠ (0, 0)`, and `L_B j + f * L_A j ≠ 0` for all `j : Fin 5`, the five
ratios `-(pB b₁ + qB b₂ + L_B j) / (pA b₁ + qA b₂ + L_A j)` are algebraically independent over `K`! -/
private theorem algIndep_order2_w2 [CharZero K] {pA qA f : K} {LA LB : Fin 5 → K}
    (hpq : pA ≠ 0 ∨ qA ≠ 0)
    (hN : ∀ j : Fin 5, LB j + f * LA j ≠ 0) :
    Function.Injective
      (aeval (fun j : Fin 5 ↦
        -(algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K))
            (C (-f * pA) * b1Face j + C (-f * qA) * b2Face j + C (LB j))) /
          algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K))
            (C pA * b1Face j + C qA * b2Face j + C (LA j))) :
        MvPolynomial (Fin 5) K →ₐ[K] FractionRing (MvPolynomial Edge5 K)) := by
  classical
  set s : Fin 5 → K := fun j ↦ LB j + f * LA j
  have hs_prod : (∏ j : Fin 5, s j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hN j
  have hpa_ne : ∀ j : Fin 5,
      (C pA * b1Face j + C qA * b2Face j + C (LA j) : MvPolynomial Edge5 K) ≠ 0 := by
    intro j h0
    obtain ⟨h1, h2, _⟩ := faceQuad_eq_zero_w2z h0
    rcases hpq with h | h
    · exact h h1
    · exact h h2
  have hentry : ∀ (v : Edge5 → K) (i : Fin 5) (e : Edge5),
      eval v ((C pA * b1Face i + C qA * b2Face i + C (LA i)) *
          pderiv e (C (-f * pA) * b1Face i + C (-f * qA) * b2Face i + C (LB i)) -
        (C (-f * pA) * b1Face i + C (-f * qA) * b2Face i + C (LB i)) *
          pderiv e (C pA * b1Face i + C qA * b2Face i + C (LA i))) =
      s i * (-(pA * eval v (pderiv e (b1Face i)) + qA * eval v (pderiv e (b2Face i)))) := by
    intro v i e
    simp only [map_add, pderiv_C_mul, pderiv_C, add_zero]
    simp only [map_sub, map_add, map_mul, eval_C]
    dsimp only [s]; ring
  have hdet_scale (M : Matrix (Fin 5) (Fin 5) K) :
      (Matrix.of fun i k : Fin 5 ↦ s i * M i k).det = (∏ i : Fin 5, s i) * M.det := by
    have hmul : (Matrix.of fun i k : Fin 5 ↦ s i * M i k) = Matrix.diagonal s * M := by
      ext i k; simp [Matrix.diagonal_mul]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
  by_cases h1 : qA * (pA - 3 * qA) * (2 * pA - qA) * (3 * pA + qA) * (3 * pA + 2 * qA) ≠ 0
  · refine algIndep_neg_div_poly_of_jacobian _ _ hpa_ne (fun e ↦ (w3WitnessInt e : K))
      w3WitnessCols ?_
    let M1 : Matrix (Fin 5) (Fin 5) K := Matrix.of fun i k : Fin 5 ↦
      -(pA * ((!![1, -1, -2, 2, 0; 4, 0, 0, 0, -4; 0, -3, 0, 0, 3; 0, 0, -2, 0, 0;
          0, 0, 0, 1, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K) +
        qA * ((!![1, -2, -1, 2, 0; 3, 0, 0, 0, -4; 0, -1, 0, 0, 1; 0, 0, 1, 0, 0;
          0, 0, 0, -3, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K))
    have hmat : (Matrix.of fun i k : Fin 5 ↦ MvPolynomial.eval (fun e ↦ (w3WitnessInt e : K))
        ((C pA * b1Face i + C qA * b2Face i + C (LA i)) *
          pderiv (w3WitnessCols k) (C (-f * pA) * b1Face i + C (-f * qA) * b2Face i + C (LB i)) -
        (C (-f * pA) * b1Face i + C (-f * qA) * b2Face i + C (LB i)) *
          pderiv (w3WitnessCols k) (C pA * b1Face i + C qA * b2Face i + C (LA i)))) =
        Matrix.of fun i k : Fin 5 ↦ s i * M1 i k := by
      ext i k
      have e1 := congrFun (congrFun d1_wit1_w2z i) k
      have e2 := congrFun (congrFun d2_wit1_w2z i) k
      simp only [Matrix.of_apply, M1] at e1 e2 ⊢
      rw [hentry, eval_pderiv_b1Face_w2z, eval_pderiv_b2Face_w2z]
      have h1' : (if w3WitnessCols k = edge5Of i 0 then (w3WitnessInt (edge5Of i 2) : K) - (w3WitnessInt (edge5Of i 3) : K) else 0) +
          (if w3WitnessCols k = edge5Of i 1 then -((w3WitnessInt (edge5Of i 2) : K) - (w3WitnessInt (edge5Of i 3) : K)) else 0) +
          (if w3WitnessCols k = edge5Of i 2 then (w3WitnessInt (edge5Of i 0) : K) - (w3WitnessInt (edge5Of i 1) : K) else 0) +
          (if w3WitnessCols k = edge5Of i 3 then -((w3WitnessInt (edge5Of i 0) : K) - (w3WitnessInt (edge5Of i 1) : K)) else 0) =
          (d1Int_w2z w3WitnessInt i (w3WitnessCols k) : K) := by
        dsimp only [d1Int_w2z]; push_cast; rfl
      have h2' : (if w3WitnessCols k = edge5Of i 0 then (w3WitnessInt (edge5Of i 1) : K) - (w3WitnessInt (edge5Of i 3) : K) else 0) +
          (if w3WitnessCols k = edge5Of i 1 then (w3WitnessInt (edge5Of i 0) : K) - (w3WitnessInt (edge5Of i 2) : K) else 0) +
          (if w3WitnessCols k = edge5Of i 2 then -((w3WitnessInt (edge5Of i 1) : K) - (w3WitnessInt (edge5Of i 3) : K)) else 0) +
          (if w3WitnessCols k = edge5Of i 3 then -((w3WitnessInt (edge5Of i 0) : K) - (w3WitnessInt (edge5Of i 2) : K)) else 0) =
          (d2Int_w2z w3WitnessInt i (w3WitnessCols k) : K) := by
        dsimp only [d2Int_w2z]; push_cast; rfl
      rw [h1', h2', e1, e2]
    rw [hmat, hdet_scale, det_wit1_w2z]
    exact mul_ne_zero hs_prod h1
  · push Not at h1
    refine algIndep_neg_div_poly_of_jacobian _ _ hpa_ne (fun e ↦ (wit2_w2z e : K)) cols2_w2z ?_
    let M2 : Matrix (Fin 5) (Fin 5) K := Matrix.of fun i k : Fin 5 ↦
      -(pA * ((!![1, 0, 0, 0, 0; 0, 2, -2, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0;
          -1, 0, 0, 0, -1] : Matrix (Fin 5) (Fin 5) ℤ) i k : K) +
        qA * ((!![2, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0;
          0, 0, 0, 0, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K))
    have hmat : (Matrix.of fun i k : Fin 5 ↦ MvPolynomial.eval (fun e ↦ (wit2_w2z e : K))
        ((C pA * b1Face i + C qA * b2Face i + C (LA i)) *
          pderiv (cols2_w2z k) (C (-f * pA) * b1Face i + C (-f * qA) * b2Face i + C (LB i)) -
        (C (-f * pA) * b1Face i + C (-f * qA) * b2Face i + C (LB i)) *
          pderiv (cols2_w2z k) (C pA * b1Face i + C qA * b2Face i + C (LA i)))) =
        Matrix.of fun i k : Fin 5 ↦ s i * M2 i k := by
      ext i k
      have e1 := congrFun (congrFun d1_wit2_w2z i) k
      have e2 := congrFun (congrFun d2_wit2_w2z i) k
      simp only [Matrix.of_apply, M2] at e1 e2 ⊢
      rw [hentry, eval_pderiv_b1Face_w2z, eval_pderiv_b2Face_w2z]
      have h1' : (if cols2_w2z k = edge5Of i 0 then (wit2_w2z (edge5Of i 2) : K) - (wit2_w2z (edge5Of i 3) : K) else 0) +
          (if cols2_w2z k = edge5Of i 1 then -((wit2_w2z (edge5Of i 2) : K) - (wit2_w2z (edge5Of i 3) : K)) else 0) +
          (if cols2_w2z k = edge5Of i 2 then (wit2_w2z (edge5Of i 0) : K) - (wit2_w2z (edge5Of i 1) : K) else 0) +
          (if cols2_w2z k = edge5Of i 3 then -((wit2_w2z (edge5Of i 0) : K) - (wit2_w2z (edge5Of i 1) : K)) else 0) =
          (d1Int_w2z wit2_w2z i (cols2_w2z k) : K) := by
        dsimp only [d1Int_w2z]; push_cast; rfl
      have h2' : (if cols2_w2z k = edge5Of i 0 then (wit2_w2z (edge5Of i 1) : K) - (wit2_w2z (edge5Of i 3) : K) else 0) +
          (if cols2_w2z k = edge5Of i 1 then (wit2_w2z (edge5Of i 0) : K) - (wit2_w2z (edge5Of i 2) : K) else 0) +
          (if cols2_w2z k = edge5Of i 2 then -((wit2_w2z (edge5Of i 1) : K) - (wit2_w2z (edge5Of i 3) : K)) else 0) +
          (if cols2_w2z k = edge5Of i 3 then -((wit2_w2z (edge5Of i 0) : K) - (wit2_w2z (edge5Of i 2) : K)) else 0) =
          (d2Int_w2z wit2_w2z i (cols2_w2z k) : K) := by
        dsimp only [d2Int_w2z]; push_cast; rfl
      rw [h1', h2', e1, e2]
    rw [hmat, hdet_scale, det_wit2_w2z]
    refine mul_ne_zero hs_prod fun h2 ↦ ?_
    have hq0 : qA = 0 := by
      have hc : pA = 0 ∨ pA + qA = 0 ∨ pA + 2 * qA = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · rcases mul_eq_zero.mp h with h | h
          · left; exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (by norm_num))
          · right; left; exact eq_zero_of_pow_eq_zero h
        · right; right; exact h
      rcases hc with h | h | h
      · rw [h] at h1
        have : 6 * qA ^ 5 = 0 := by linear_combination h1
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by norm_num))
      · have h' : pA = -qA := by linear_combination h
        rw [h'] at h1
        have : 24 * qA ^ 5 = 0 := by linear_combination h1
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by norm_num))
      · have h' : pA = -2 * qA := by linear_combination h
        rw [h'] at h1
        have : 500 * qA ^ 5 = 0 := by linear_combination h1
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by norm_num))
    have hp0 : pA = 0 := by
      rw [hq0] at h2
      have : -4 * pA ^ 5 = 0 := by linear_combination h2
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by norm_num))
    rcases hpq with h | h
    · exact h hp0
    · exact h hq0

/-- Polynomial evaluation identity for `aeval` into `Polynomial K`. -/
private theorem eval_aeval_poly_w2z {σ : Type*} (f : σ → Polynomial K) (F : MvPolynomial σ K)
    (ε : K) : (aeval f F).eval ε = eval (fun v ↦ (f v).eval ε) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v ih => simp [ih]

/-- Divisibility of a polynomial `f` by `X ^ 2` with explicit quotient value `f.coeff 2` at `0`. -/
private theorem exists_mul_X_sq_of_coeff01_zero (f : Polynomial K)
    (h0 : f.coeff 0 = 0) (h1 : f.coeff 1 = 0) :
    ∃ q : Polynomial K, q.eval 0 = f.coeff 2 ∧ ∀ ε : K, f.eval ε = ε ^ 2 * q.eval ε := by
  let q : Polynomial K := f.divX.divX
  have hdiv : f = Polynomial.X ^ 2 * q := by
    have h1' : f = Polynomial.X * f.divX := by
      have := Polynomial.X_mul_divX_add f
      rw [h0, map_zero, add_zero] at this
      exact this.symm
    have h2' : f.divX = Polynomial.X * q := by
      have := Polynomial.X_mul_divX_add f.divX
      rw [Polynomial.coeff_divX, h1, map_zero, add_zero] at this
      exact this.symm
    rw [h1', h2']; ring
  refine ⟨q, ?_, fun ε ↦ by conv_lhs => rw [hdiv]; simp⟩
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  simp [q, Polynomial.coeff_divX]

/-- Exact `coeff 0`, `coeff 1`, `coeff 2` of `aeval (fun v ↦ C (a v) + C (b v) * X + C (c v) * X^2) F`
for ANY polynomial `F`! -/
private theorem coeff012_aeval_quad {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a b c : σ → K) (F : MvPolynomial σ K) :
    let g := aeval (fun v ↦ Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X +
      Polynomial.C (c v) * Polynomial.X ^ 2) F
    g.coeff 0 = eval a F ∧
    g.coeff 1 = ∑ v : σ, b v * eval a (pderiv v F) ∧
    g.coeff 2 = (aeval (fun v ↦ Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X) F).coeff 2 +
      ∑ v : σ, c v * eval a (pderiv v F) := by
  classical
  have hant1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  induction F using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C, Polynomial.algebraMap_eq, Polynomial.coeff_C, ↓reduceIte, eval_C,
      pderiv_C, map_zero, mul_zero, Finset.sum_const_zero, add_zero, show (1 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 0 by omega, and_self]
  | add p q hp hq =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_add, Polynomial.coeff_add, hp.1, hq.1]
    · simp only [map_add, Polynomial.coeff_add, hp.2.1, hq.2.1, mul_add, Finset.sum_add_distrib]
    · simp only [map_add, Polynomial.coeff_add, hp.2.2, hq.2.2, mul_add, Finset.sum_add_distrib]
      ring
  | mul_X p u ih =>
    set gp := aeval (fun v ↦ Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X +
      Polynomial.C (c v) * Polynomial.X ^ 2) p
    set gpL := aeval (fun v ↦ Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X) p
    set lu : Polynomial K := Polynomial.C (a u) + Polynomial.C (b u) * Polynomial.X +
      Polynomial.C (c u) * Polynomial.X ^ 2
    set luL : Polynomial K := Polynomial.C (a u) + Polynomial.C (b u) * Polynomial.X
    have hlu0 : lu.coeff 0 = a u := by simp [lu]
    have hlu1 : lu.coeff 1 = b u := by simp [lu]
    have hlu2 : lu.coeff 2 = c u := by simp [lu]
    have hluL0 : luL.coeff 0 = a u := by simp [luL]
    have hluL1 : luL.coeff 1 = b u := by simp [luL]
    have hluL2 : luL.coeff 2 = 0 := by simp [luL]
    have hgpL0 : gpL.coeff 0 = eval a p := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_aeval_poly_w2z]
      refine congrArg (fun f ↦ eval f p) (funext fun v ↦ by simp)
    have hgpL1 : gpL.coeff 1 = gp.coeff 1 := by
      have h0 : (aeval (fun v ↦ Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X) p).coeff 1 =
          ∑ v : σ, b v * eval a (pderiv v p) := by
        clear gp lu hlu0 hlu1 hlu2 gpL luL hluL0 hluL1 hluL2 hgpL0 ih
        induction p using MvPolynomial.induction_on with
        | C r => simp
        | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg, mul_add, Finset.sum_add_distrib]
        | mul_X f w iwf =>
          have hf0 : (aeval (fun v ↦ Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X) f).coeff 0 = eval a f := by
            rw [Polynomial.coeff_zero_eq_eval_zero, eval_aeval_poly_w2z]
            refine congrArg (fun g ↦ eval g f) (funext fun v ↦ by simp)
          simp only [map_mul, aeval_X, Polynomial.coeff_mul, hant1,
            Finset.sum_pair (show ((0, 1) : ℕ × ℕ) ≠ (1, 0) by decide),
            show Finset.antidiagonal 0 = {(0, 0)} by decide, Finset.sum_singleton,
            Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
            ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, show (1 : ℕ) ≠ 0 by omega,
            Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, iwf, hf0]
          have hpi : ∑ v : σ, b v * (MvPolynomial.eval a f *
              MvPolynomial.eval a (Pi.single (M := fun _ ↦ MvPolynomial σ K) v 1 w)) =
              b w * MvPolynomial.eval a f := by
            rw [Finset.sum_eq_single w]
            · simp only [Pi.single_eq_same, map_one, mul_one]
            · intro v _ hvw; rw [Pi.single_eq_of_ne (Ne.symm hvw), map_zero, mul_zero, mul_zero]
            · intro hw; exact absurd (Finset.mem_univ w) hw
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [hpi]
          have hsum_a : ∑ v : σ, b v * (a w * eval a (pderiv v f)) =
              a w * ∑ v : σ, b v * eval a (pderiv v f) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
          rw [hsum_a]; ring
      rw [h0, ih.2.1]
    have hpd_sum (d : σ → K) :
        ∑ v : σ, d v * eval a (pderiv v (p * X u)) =
          a u * (∑ v : σ, d v * eval a (pderiv v p)) + d u * eval a p := by
      have hterm (v : σ) : d v * eval a (pderiv v (p * X u)) =
          a u * (d v * eval a (pderiv v p)) + (if v = u then d u * eval a p else 0) := by
        simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
        by_cases hvu : v = u
        · subst hvu; simp; ring
        · rw [Pi.single_eq_of_ne (Ne.symm hvu), map_zero, mul_zero, zero_add, ite_eq_right hvu]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ u)]
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_mul, aeval_X, eval_X, Polynomial.mul_coeff_zero]
      change gp.coeff 0 * lu.coeff 0 = eval a p * a u
      rw [ih.1, hlu0]
    · simp only [map_mul, aeval_X]
      change (gp * lu).coeff 1 = _
      rw [Polynomial.coeff_mul, hant1,
        Finset.sum_pair (show ((0, 1) : ℕ × ℕ) ≠ (1, 0) by decide),
        ih.1, ih.2.1, hlu0, hlu1, hpd_sum b]
      ring
    · simp only [map_mul, aeval_X]
      change (gp * lu).coeff 2 = (gpL * luL).coeff 2 + _
      have hant2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul, hant2,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        ih.1, ih.2.2, hlu0, hlu1, hlu2, hgpL0, hgpL1, hluL0, hluL1, hluL2, hpd_sum c]
      ring

private theorem weight_insertNth_false_w2z (j : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth j false v : Vertex 5) = Cube.weight v := by
  revert j v; decide

private def w2Ins (j : Fin 5) (v : Vertex 4) : InitialVertex 4 :=
  if hv : Cube.weight (Fin.insertNth j false v : Vertex 5) < 4
  then ⟨Fin.insertNth j false v, hv⟩
  else ⟨fun _ ↦ false, by decide⟩

private theorem w2Ins_val_of_lt {j : Fin 5} {v : Vertex 4} (hv : Cube.weight v < 4) :
    (w2Ins j v).1 = Fin.insertNth j false v := by
  have hlt : Cube.weight (Fin.insertNth j false v : Vertex 5) < 4 := by
    rw [weight_insertNth_false_w2z]; exact hv
  simp [w2Ins, hlt]

private theorem w2Ins_eq_mk_of_lt {j : Fin 5} {v : Vertex 4} (hv : Cube.weight (Fin.insertNth j false v : Vertex 5) < 4) :
    w2Ins j v = ⟨Fin.insertNth j false v, hv⟩ := by
  simp [w2Ins, hv]

private theorem weight_insertNth_true_w2z (j : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth j true v : Vertex 5) = Cube.weight v + 1 := by
  revert j v; decide

private theorem edge5OfW3_ins_false_lagW3_w2z (j : Fin 5) (m : Fin 4) :
    edge5OfW3 ⟨Fin.insertNth j false (lagW3 m), by revert j m; decide⟩ = edge5Of j m := by
  revert j m; decide

private theorem exists_w2_shift_nonzero [Infinite K]
    (G : Vertex 4 → K) {v₂ : Vertex 4} (hv₂ : Cube.weight v₂ = 2) (hGv₂ : G v₂ ≠ 0) :
    ∃ σ₂ : InitialVertex 4 → K, ∀ j : Fin 5,
      (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2),
        σ₂ (w2Ins j v) * G v) ≠ 0 := by
  classical
  let L : Fin 5 → MvPolynomial (InitialVertex 4) K := fun j ↦
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2),
      C (G v) * X (w2Ins j v)
  have hL_ne (j : Fin 5) : L j ≠ 0 := by
    let wj : InitialVertex 4 := w2Ins j v₂
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single (M := fun _ ↦ K) wj (1 : K))) h0
    rw [map_zero] at hev
    dsimp only [L] at hev
    rw [map_sum] at hev
    have hmem : v₂ ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩
    rw [Finset.sum_eq_single v₂] at hev
    · simp only [map_mul, eval_C, eval_X] at hev
      change G v₂ * Pi.single (M := fun _ ↦ K) wj (1 : K) wj = 0 at hev
      rw [Pi.single_eq_same, mul_one] at hev
      exact hGv₂ hev
    · intro v hv hvne
      have hv_wt : Cube.weight v = 2 := (Finset.mem_filter.mp hv).2
      simp only [map_mul, eval_C, eval_X]
      have hne : w2Ins j v ≠ wj := by
        intro heq
        have h1 := congrArg (fun z : InitialVertex 4 ↦ Fin.removeNth j z.1) heq
        simp only [wj, w2Ins_val_of_lt (by omega : Cube.weight v < 4),
          w2Ins_val_of_lt (by omega : Cube.weight v₂ < 4), Fin.removeNth_insertNth] at h1
        exact hvne h1
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hnot; exact absurd hmem hnot
  have hprod_ne : (∏ j : Fin 5, L j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hL_ne j
  obtain ⟨σ₂, hσ₂⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  rw [map_prod, Finset.prod_ne_zero_iff] at hσ₂
  refine ⟨σ₂, fun j ↦ ?_⟩
  have hj := hσ₂ j (Finset.mem_univ j)
  dsimp only [L] at hj
  rw [map_sum] at hj
  have hsum_eq : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2),
      σ₂ (w2Ins j v) * G v) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2),
        MvPolynomial.eval σ₂ (C (G v) * X (w2Ins j v)) := by
    refine Finset.sum_congr rfl fun v _ ↦ by simp [mul_comm]
  rwa [hsum_eq]

/-- **Pointwise weight-2 `ε²` blow-up:** at a generic pole point `(x₀, x₁, x₂, x₃)` with `hflat`,
`hbot`, `DA(bot) ≠ 0`, `topA ≠ 0`, and `G_pole(v₂) ≠ 0` for some weight-2 vertex `v₂`,
`TopPropAt Q x₁ x₂ x₃` holds! -/
theorem topPropAt_of_poleTriple_of_order2_w2 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn Q) i 0 = 0)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hflat : ∀ t : K, ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ t (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ t (lagW3 n) = 0)
    (hbot : ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (htopA : topA Q x₀ x₁ x₂ ≠ 0)
    {v₂ : Vertex 4} (hv₂ : Cube.weight v₂ = 2)
    (hGv₂ : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0) :
    TopPropAt Q x₁ x₂ x₃ := by
  classical
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen
  obtain ⟨hA1, hB1⟩ := diagTaylor1Vec_eq_zero_of_flat hMA hflat
  have hA_span : topA Q x₀ x₁ x₂ =
      C ((topA Q x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topA Q x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA x₀ x₁ x₂) hpole.1 hA1
  have hB_span : topB Q x₀ x₁ x₂ =
      C ((topB Q x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topB Q x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topB hMA x₀ x₁ x₂) hpole.2 hB1
  set pA := (topA Q x₀ x₁ x₂).coeff (sqExp4 {0, 2})
  set qA := (topA Q x₀ x₁ x₂).coeff (sqExp4 {0, 1})
  have hpq : pA ≠ 0 ∨ qA ≠ 0 := by
    by_contra h0; push Not at h0
    apply htopA; rw [hA_span, h0.1, h0.2]; simp
  obtain ⟨hDAe, hDBe⟩ := layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen x₃
  set DAb := layeredGradA Q x₀ x₁ x₂ x₃ bot4V
  set DBb := layeredGradB Q x₀ x₁ x₂ x₃ bot4V
  set f : K := -DBb / DAb
  have hα_ne : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 := by rwa [← hDAe]
  have hB_eq_fA : topB Q x₀ x₁ x₂ = C (-f) * topA Q x₀ x₁ x₂ := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_mul, eval_C]
    have hb := hbot y
    rw [← hDAe, ← hDBe] at hb
    have hDAb_ne : DAb ≠ 0 := hDA
    dsimp only [f]
    field_simp [hDAb_ne]
    linear_combination -hb
  have hB_span' : topB Q x₀ x₁ x₂ = C (-f * pA) * b1Poly + C (-f * qA) * b2Poly := by
    rw [hB_eq_fA, hA_span]; simp only [mul_add, ← mul_assoc, ← map_mul]
  let G : Vertex 4 → K := fun v ↦ layeredGradB Q x₀ x₁ x₂ x₃ v + f * layeredGradA Q x₀ x₁ x₂ x₃ v
  have hGv₂' : G v₂ ≠ 0 := by
    intro h0
    apply hGv₂
    have hDAb_ne : DAb ≠ 0 := hDA
    have hmul : DAb * G v₂ = DAb * layeredGradB Q x₀ x₁ x₂ x₃ v₂ - DBb * layeredGradA Q x₀ x₁ x₂ x₃ v₂ := by
      dsimp only [G, f]; field_simp [hDAb_ne]; ring
    rw [← hmul, h0, mul_zero]
  obtain ⟨σ₂, hσ₂⟩ := exists_w2_shift_nonzero G hv₂ hGv₂'
  let LA : Fin 5 → K := fun j ↦
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2),
      σ₂ (w2Ins j v) * layeredGradA Q x₀ x₁ x₂ x₃ v
  let LB : Fin 5 → K := fun j ↦
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2),
      σ₂ (w2Ins j v) * layeredGradB Q x₀ x₁ x₂ x₃ v
  have hN : ∀ j : Fin 5, LB j + f * LA j ≠ 0 := fun j ↦ by
    have heq : LB j + f * LA j =
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2),
          σ₂ (w2Ins j v) * G v := by
      dsimp only [LA, LB, G]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [heq]; exact hσ₂ j
  let pa : Fin 5 → MvPolynomial Edge5 K := fun j ↦ C pA * b1Face j + C qA * b2Face j + C (LA j)
  let pb : Fin 5 → MvPolynomial Edge5 K := fun j ↦ C (-f * pA) * b1Face j + C (-f * qA) * b2Face j + C (LB j)
  have hpa_ne : ∀ j : Fin 5, pa j ≠ 0 := by
    intro j h0
    obtain ⟨h1, h2, _⟩ := faceQuad_eq_zero_w2z h0
    rcases hpq with h | h
    · exact h h1
    · exact h h2
  have hind := algIndep_order2_w2 hpq hN
  unfold TopPropAt
  refine proportional_of_algIndep_cross hpa_ne hind fun u hu ↦ ?_
  -- Build polynomial path `aP : InitialVertex 4 → Polynomial K`:
  -- wt 0 ↦ x₀, wt 1 ↦ x₁, wt 2 ↦ x₂ + σ₂ w * X^2, wt 3 ↦ x₃ + u (edge5OfW3 w) * X!
  let aP : InitialVertex 4 → Polynomial K := fun w ↦
    if Cube.weight w.1 = 0 then Polynomial.C x₀
    else if Cube.weight w.1 = 1 then Polynomial.C x₁
    else if Cube.weight w.1 = 2 then Polynomial.C x₂ + Polynomial.C (σ₂ w) * Polynomial.X ^ 2
    else Polynomial.C x₃ + Polynomial.C (u (edge5OfW3 w)) * Polynomial.X
  -- Helper: expand `eval (lower4 (aP ε) j) F` to order `X^2` for `F ∈ {pderiv top4V Q, killVarBT top4V Q}`!
  have hexp_F (F : MvPolynomial (Vertex 4) K) (hFtop : F.degreeOf top4V = 0)
      (pF qF : K) (LF : Fin 5 → K)
      (hF0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) F = 0)
      (hF1 : ∀ n : Fin 4, eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv (lagW3 n) F) = 0)
      (hFspan : ∀ y : Fin 4 → K, eval (topProfile x₀ x₁ x₂ y 0) F =
        pF * ((y 0 - y 1) * (y 2 - y 3)) + qF * ((y 0 - y 2) * (y 1 - y 3)))
      (hLF : ∀ j : Fin 5, LF j = ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2),
        σ₂ (w2Ins j v) *
          eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v F))
      (j : Fin 5) :
      ∃ qF' : Polynomial K,
        qF'.eval 0 = eval u (C pF * b1Face j + C qF * b2Face j + C (LF j)) ∧
        ∀ ε : K, eval (fun v ↦ if hv : Cube.weight (Fin.insertNth j false v : Vertex 5) < 4
            then (aP ⟨Fin.insertNth j false v, hv⟩).eval ε else 0) F =
          ε ^ 2 * qF'.eval ε := by
    let a0 : Vertex 4 → K := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0
    let b0 : Vertex 4 → K := fun v ↦
      if Cube.weight v = 3 then u (edge5Of j (lagW3Idx v)) else 0
    let c0 : Vertex 4 → K := fun v ↦
      if Cube.weight v = 2 then σ₂ (w2Ins j v) else 0
    let g : Polynomial K := aeval (fun v ↦ Polynomial.C (a0 v) + Polynomial.C (b0 v) * Polynomial.X +
      Polynomial.C (c0 v) * Polynomial.X ^ 2) F
    have hg_ev (ε : K) : g.eval ε =
        eval (fun v ↦ if hv : Cube.weight (Fin.insertNth j false v : Vertex 5) < 4
            then (aP ⟨Fin.insertNth j false v, hv⟩).eval ε else 0) F := by
      dsimp only [g]; rw [eval_aeval_poly_w2z]
      refine eval_eq_of_degreeOf_zero_outside_w2z (P := fun v ↦ v ≠ top4V)
        (fun v hv ↦ by rw [not_not] at hv; subst hv; exact hFtop) fun v hv ↦ ?_
      have hlt4 : Cube.weight (Fin.insertNth j false v : Vertex 5) < 4 := lower4_of_ne_top_w2z j hv
      have hwt : Cube.weight (Fin.insertNth j false v : Vertex 5) = Cube.weight v :=
        weight_insertNth_false_w2z j v
      rw [dite_eq_left hlt4]
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by
        have := Cube.CountingCompletion.weight_le v; omega
      rcases hcases with h | h | h | h
      · simp [a0, b0, c0, aP, topProfile, hwt, h]
      · simp [a0, b0, c0, aP, topProfile, hwt, h]
      · simp [a0, b0, c0, aP, topProfile, hwt, h, w2Ins_eq_mk_of_lt hlt4]
      · have hlag : lagW3 (lagW3Idx v) = v := lagW3_lagW3Idx_w2z v h
        have hedge : edge5OfW3 ⟨Fin.insertNth j false v, hlt4⟩ = edge5Of j (lagW3Idx v) := by
          have := edge5OfW3_ins_false_lagW3_w2z j (lagW3Idx v)
          simpa [hlag] using this
        simp [a0, b0, c0, aP, topProfile, hwt, h, hedge]
    obtain ⟨hg0, hg1, hg2⟩ := coeff012_aeval_quad a0 b0 c0 F
    have hc0 : g.coeff 0 = 0 := by rw [hg0]; exact hF0
    have hc1 : g.coeff 1 = 0 := by
      rw [hg1]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp only [b0]
      split_ifs with hv3
      · rw [← lagW3_lagW3Idx_w2z v hv3, hF1, mul_zero]
      · rw [zero_mul]
    have hLpart : (aeval (fun v ↦ Polynomial.C (a0 v) + Polynomial.C (b0 v) * Polynomial.X) F).coeff 2 =
        MvPolynomial.eval u (C pF * b1Face j + C qF * b2Face j) := by
      set gL := aeval (fun v ↦ Polynomial.C (a0 v) + Polynomial.C (b0 v) * Polynomial.X) F
      have hgL_ev (ε : K) : gL.eval ε =
          ε ^ 2 * MvPolynomial.eval u (C pF * b1Face j + C qF * b2Face j) := by
        dsimp only [gL]; rw [eval_aeval_poly_w2z]
        have hprof : (fun v ↦ (Polynomial.C (a0 v) + Polynomial.C (b0 v) * Polynomial.X).eval ε) =
            topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0 := by
          funext v
          have hle := Cube.CountingCompletion.weight_le v
          have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
              Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
          rcases hcases with h | h | h | h | h
          · simp [a0, b0, topProfile, h]
          · simp [a0, b0, topProfile, h]
          · simp [a0, b0, topProfile, h]
          · simp [a0, b0, topProfile, h]; ring
          · simp [a0, b0, topProfile, h]
        rw [hprof, hFspan]
        simp only [map_add, map_mul, eval_C, eval_b1Face, eval_b2Face, b1Poly, b2Poly, map_sub, eval_X]
        ring
      have hpoly_eq : gL = Polynomial.C (MvPolynomial.eval u (C pF * b1Face j + C qF * b2Face j)) * Polynomial.X ^ 2 := by
        refine Polynomial.funext fun ε ↦ ?_
        rw [hgL_ev]; simp [mul_comm]
      rw [hpoly_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    have hCpart : (∑ v : Vertex 4, c0 v * eval a0 (pderiv v F)) = LF j := by
      rw [hLF j, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ by
        dsimp only [c0, a0]; split_ifs <;> ring
    obtain ⟨qF', hq0, hqev⟩ := exists_mul_X_sq_of_coeff01_zero g hc0 hc1
    refine ⟨qF', ?_, fun ε ↦ by rw [← hg_ev ε, hqev ε]⟩
    rw [hq0, hg2, hLpart, hCpart]
    simp only [map_add, eval_C]
  have hA_exp : ∀ j : Fin 5, ∃ qA' : Polynomial K, qA'.eval 0 = eval u (pa j) ∧
      ∀ ε : K, eval (fun w ↦ (aP w).eval ε) (lowerA4 (polyFn Q) j) = ε ^ 2 * qA'.eval ε := by
    intro j
    obtain ⟨qA', hq0, hqev⟩ := hexp_F (pderiv top4V Q) (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
      pA qA LA (by rw [← eval_topA]; exact hpole.1 x₃)
      (fun n ↦ by simpa [layeredGradA] using (hflat x₃ n).1)
      (fun y ↦ by rw [← eval_topA, hA_span]; simp [b1Poly, b2Poly])
      (fun j' ↦ by rfl) j
    refine ⟨qA', hq0, fun ε ↦ ?_⟩
    rw [← hqev ε, eval_lowerA4 (multiAffine4_polyFn hMA), slope4]
    change eval (update (lower4 (fun w ↦ (aP w).eval ε) j) top4V 1) Q -
        eval (update (lower4 (fun w ↦ (aP w).eval ε) j) top4V 0) Q = _
    rw [eval_update_of_degreeOf_le_one (hMA top4V) _ 1,
      eval_update_of_degreeOf_le_one (hMA top4V) _ 0]
    simp only [zero_mul, zero_add, one_mul, add_sub_cancel_right]
    refine eval_eq_of_degreeOf_zero_outside_w2z (P := fun v ↦ v ≠ top4V)
      (fun v hv ↦ by rw [not_not] at hv; subst hv; exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
      fun v hv ↦ by
        have hlt4 := lower4_of_ne_top_w2z j hv
        simp [lower4, ext0, hlt4]
  have hkill_comm (w : Vertex 4) (hwt : w ≠ top4V) :
      pderiv w (killVarBT top4V Q) = killVarBT top4V (pderiv w Q) := by
    ext s; rw [coeff_pderiv, coeff_killVarBT, coeff_killVarBT, coeff_pderiv]
    by_cases hs : s top4V = 0
    · have hs' : (s + Finsupp.single w (1 : ℕ)) top4V = 0 := by
        simp [hs, Finsupp.single_apply, hwt]
      rw [ite_eq_left hs, ite_eq_left hs']
    · have hs' : (s + Finsupp.single w (1 : ℕ)) top4V ≠ 0 := by
        simp [Finsupp.single_apply, hwt, hs]
      rw [ite_eq_right hs, ite_eq_right hs', zero_mul]
  have heval_kill_top0 (F : MvPolynomial (Vertex 4) K) (hFma : F.degreeOf top4V ≤ 1)
      (z : Vertex 4 → K) (hz0 : z top4V = 0) :
      eval z (killVarBT top4V F) = eval z F := by
    have hk := congrArg (MvPolynomial.eval z) (eq_killVarBT_add_X_mul_pderiv hFma)
    simp only [map_add, map_mul, eval_X, hz0, zero_mul, add_zero] at hk
    exact hk.symm
  have hB_exp : ∀ j : Fin 5, ∃ qB' : Polynomial K, qB'.eval 0 = eval u (pb j) ∧
      ∀ ε : K, eval (fun w ↦ (aP w).eval ε) (lowerB4 (polyFn Q) j) = ε ^ 2 * qB'.eval ε := by
    intro j
    have htop0 (y : Fin 4 → K) : topProfile x₀ x₁ x₂ y 0 top4V = 0 := by
      simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide]
    obtain ⟨qB', hq0, hqev⟩ := hexp_F (killVarBT top4V Q) (degreeOf_killVarBT_self top4V Q)
      (-f * pA) (-f * qA) LB
      (by rw [heval_kill_top0 Q (hMA top4V) _ (htop0 _), ← eval_topB]; exact hpole.2 x₃)
      (fun n ↦ by
        rw [hkill_comm (lagW3 n) (lagW3_ne_top4V_w2z n),
          heval_kill_top0 _ ((pderiv_degreeOf_le_bt (lagW3 n) top4V Q).trans (hMA top4V)) _ (htop0 _)]
        exact (hflat x₃ n).2)
      (fun y ↦ by rw [heval_kill_top0 Q (hMA top4V) _ (htop0 y), ← eval_topB, hB_span']; simp [b1Poly, b2Poly])
      (fun j' ↦ by
        dsimp only [LB]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvt : v ≠ top4V := fun h ↦ by
          have hv2 := (Finset.mem_filter.mp hv).2; rw [h] at hv2; exact absurd hv2 (by decide)
        congr 1
        rw [hkill_comm v hvt,
          heval_kill_top0 _ ((pderiv_degreeOf_le_bt v top4V Q).trans (hMA top4V)) _ (htop0 _)]
        rfl) j
    refine ⟨qB', hq0, fun ε ↦ ?_⟩
    rw [← hqev ε, eval_lowerB4 (multiAffine4_polyFn hMA)]
    change eval (lower4 (fun w ↦ (aP w).eval ε) j) Q = _
    have hlt_top0 : lower4 (fun w ↦ (aP w).eval ε) j top4V = 0 := by
      simp [lower4, ext0, not_weight_ins_false_top4V_lt4_w2z j]
    rw [← heval_kill_top0 Q (hMA top4V) _ hlt_top0]
    refine eval_eq_of_degreeOf_zero_outside_w2z (P := fun v ↦ v ≠ top4V)
      (fun v hv ↦ by rw [not_not] at hv; subst hv; exact degreeOf_killVarBT_self top4V Q)
      fun v hv ↦ by
        have hlt4 := lower4_of_ne_top_w2z j hv
        simp [lower4, ext0, hlt4]
  choose qA' hqA0 hqAev using hA_exp
  choose qB' hqB0 hqBev using hB_exp
  have hlim := crossPoly4_path_limit (multiAffine4_polyFn hMA) hcross aP (fun _ ↦ 2) qA' qB'
    hqAev hqBev (fun j ↦ by rw [hqA0]; exact hu j) 4
  have hmiss_all : ∀ (k : Fin 5) (m : Fin 4),
      missCoord (Fin.insertNth k true (lagW3 m)) = k.succAbove m := by decide
  have hprof_eq (k : Fin 5) (c : K) :
      limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB' j).eval 0 / (qA' j).eval 0) k c =
        topProfile x₁ x₂ x₃ (fun m ↦ -eval u (pb (k.succAbove m)) / eval u (pa (k.succAbove m))) c := by
    funext v
    unfold limitUpper4 topProfile
    have hwt := weight_insertNth_true_w2z k v
    have hle := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with h | h | h | h | h
    · have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
      simp [hlt, aP, hwt, h]
    · have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
      simp [hlt, aP, hwt, h]
    · have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
      simp [hlt, aP, hwt, h]
    · have h4 : Cube.weight (Fin.insertNth k true v : Vertex 5) = 4 := by omega
      have hmiss : missCoord (Fin.insertNth k true v) = k.succAbove (lagW3Idx v) := by
        conv_lhs => rw [← lagW3_lagW3Idx_w2z v h]
        exact hmiss_all k (lagW3Idx v)
      simp [h4, h, hmiss, hqA0, hqB0]
    · have h5 : Cube.weight (Fin.insertNth k true v : Vertex 5) = 5 := by omega
      simp [h5, h]
  simp only [hprof_eq, polyFn] at hlim
  simp only [eval_topProfile_eq hMA, one_mul, zero_mul, zero_add, add_sub_cancel_right] at hlim
  exact hlim

/-- **Global `topA ≠ 0` Forces `Sing(Q)` (`G_pole[W₂] = 0`) inside `W2Zero`:**
combining `topPropAt_of_poleTriple_of_order2_w2`, `topSlotPropAt_all_of_genericPole`,
`hypWorldIIS2FifthTopPoleLine_close`, and `false_of_caseT_of_g2_ne_zero_of_noPoleLine_of_weight1`! -/
theorem sing_of_flatPropBotW2Zero_of_topA_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hW2 : wronskian2 Q = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (htopA_ex : ∃ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ ∧ topA Q x₀ x₁ x₂ ≠ 0) :
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0 := by
  classical
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  by_contra hNonSing
  have hNonSing' := hNonSing
  push Not at hNonSing'
  obtain ⟨y₀, y₁, y₂, y₃, hgeny, v₂, hv₂, hGy⟩ := hNonSing'
  obtain ⟨a₀, a₁, a₂, hgena, htopAa⟩ := htopA_ex
  -- Build polynomial witnesses `MA` (nonzero coefficient of `b₁` or `b₂` in `topA`),
  -- `MG` (`G_pole(v₂)`), and `Mbot` (`DA(bot)`), all nonzero on `GenericPoleTriple`!
  let cs : MvPolynomial (Fin 3) K → MvPolynomial (Fin 4) K := rename Fin.castSucc
  have hcs (F : MvPolynomial (Fin 3) K) (z₀ z₁ z₂ z₃ : K) :
      eval ![z₀, z₁, z₂, z₃] (cs F) = eval ![z₀, z₁, z₂] F := by
    have hc : ((![z₀, z₁, z₂, z₃] : Fin 4 → K) ∘ Fin.castSucc) = ![z₀, z₁, z₂] := by
      funext i; fin_cases i <;> rfl
    simp only [cs, eval_rename, hc]
  have hMA_ex : ∃ MA : MvPolynomial (Fin 4) K,
      (∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] MA ≠ 0 →
        topA Q z₀ z₁ z₂ ≠ 0) ∧
      ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] MA = 0 := by
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgena
    obtain ⟨hA1a, _⟩ := diagTaylor1Vec_eq_zero_of_flat hMA (hflat a₀ a₁ a₂ · hgena)
    have hsp := eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA a₀ a₁ a₂) hpole.1 hA1a
    by_cases hp1 : (topA Q a₀ a₁ a₂).coeff (sqExp4 {0, 2}) ≠ 0
    · refine ⟨cs (topAB1CoeffPoly Q), fun z₀ z₁ z₂ z₃ _ hne h0 ↦ hne ?_, fun hall ↦ hp1 ?_⟩
      · rw [hcs, eval_topAB1CoeffPoly hMA]; simp [h0]
      · have h := hall a₀ a₁ a₂ 0 hgena; rw [hcs, eval_topAB1CoeffPoly hMA] at h; simpa using h
    · push Not at hp1
      have hq1 : (topA Q a₀ a₁ a₂).coeff (sqExp4 {0, 1}) ≠ 0 := fun hq0 ↦
        htopAa (by rw [hsp, hp1, hq0]; simp)
      refine ⟨cs (topAB2CoeffPoly Q), fun z₀ z₁ z₂ z₃ _ hne h0 ↦ hne ?_, fun hall ↦ hq1 ?_⟩
      · rw [hcs, eval_topAB2CoeffPoly hMA]; simp [h0]
      · have h := hall a₀ a₁ a₂ 0 hgena; rw [hcs, eval_topAB2CoeffPoly hMA] at h; simpa using h
  obtain ⟨MA, hMA_imp, hMA_ne⟩ := hMA_ex
  set MG : MvPolynomial (Fin 4) K := layeredGradAPoly Q bot4V * layeredGradBPoly Q v₂ -
    layeredGradBPoly Q bot4V * layeredGradAPoly Q v₂
  set Mbot : MvPolynomial (Fin 4) K := layeredGradAPoly Q bot4V
  have hMG_ne : ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] MG = 0 := by
    intro hall; apply hGy
    have h := hall y₀ y₁ y₂ y₃ hgeny
    simpa [MG, eval_layeredGradAPoly, eval_layeredGradBPoly] using h
  have hMbot_ne : ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] Mbot = 0 := by
    intro hall
    obtain ⟨t₀, ht₀⟩ := exists_layeredGradA_bot_ne_zero_of_genericPoleTriple hMA hΔ hW0R hgeny
    exact ht₀ (by have h := hall y₀ y₁ y₂ t₀ hgeny; rwa [eval_layeredGradAPoly] at h)
  have hM_ne := genericPole_mul_not_forall_eq_zero (P := Q) (MA * MG) Mbot
    (genericPole_mul_not_forall_eq_zero (P := Q) MA MG hMA_ne hMG_ne) hMbot_ne
  push Not at hM_ne
  obtain ⟨z₀, z₁, z₂, z₃, hgenz, hMz⟩ := hM_ne
  have hTop : ∀ p q r : K, TopPropAt Q p q r := fun p q r ↦ by
    refine topPropAt_of_topSlotPropAt fun m ↦ ?_
    refine topSlotPropAt_all_of_genericPole m (MA * MG * Mbot) (fun w₀ w₁ w₂ w₃ hgw hMw ↦ ?_) hgenz hMz p q r
    simp only [map_mul, mul_ne_zero_iff] at hMw
    have hGw : layeredGradA Q w₀ w₁ w₂ w₃ bot4V * layeredGradB Q w₀ w₁ w₂ w₃ v₂ -
        layeredGradB Q w₀ w₁ w₂ w₃ bot4V * layeredGradA Q w₀ w₁ w₂ w₃ v₂ ≠ 0 := by
      simpa [MG, eval_layeredGradAPoly, eval_layeredGradBPoly] using hMw.1.2
    have hDAw : layeredGradA Q w₀ w₁ w₂ w₃ bot4V ≠ 0 := by
      simpa [Mbot, eval_layeredGradAPoly] using hMw.2
    exact (topPropAt_of_poleTriple_of_order2_w2 hMA (fun i ↦ hcross i 0) hΔ hW0R hgw
      (fun t n ↦ hflat w₀ w₁ w₂ t hgw n) (hbot w₀ w₁ w₂ w₃ hgw) hDAw
      (hMA_imp w₀ w₁ w₂ w₃ hgw hMw.1.1) hv₂ hGw).topSlotPropAt m
  -- Now `hTop` + `hW2` + `hNonSing` contradicts `World2S2VPoleLineClose` + `World2S2TCorMain`!
  by_cases hline : ∃ n : Fin 4, ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0
  · exact hypWorldIIS2FifthTopPoleLine_close Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hTop hW2 hNonSing hline
  · push Not at hline
    have hMδ_ne (n : Fin 4) : ¬ ∀ w₀ w₁ w₂ w₃ : K, GenericPoleTriple Q w₀ w₁ w₂ →
        eval ![w₀, w₁, w₂, w₃] (layeredGradAPoly Q (singV n)) = 0 := by
      intro hall
      obtain ⟨u₀, u₁, u₂, u₃, hgu, hne⟩ := hline n
      exact hne (by have h := hall u₀ u₁ u₂ u₃ hgu; rwa [eval_layeredGradAPoly] at h)
    have hprod_ne :=
      genericPole_mul_not_forall_eq_zero (P := Q) _ _
        (genericPole_mul_not_forall_eq_zero (P := Q) _ _
          (genericPole_mul_not_forall_eq_zero (P := Q) _ _
            (genericPole_mul_not_forall_eq_zero (P := Q) MG (layeredGradAPoly Q (singV 0)) hMG_ne (hMδ_ne 0))
            (hMδ_ne 1)) (hMδ_ne 2)) (hMδ_ne 3)
    push Not at hprod_ne
    obtain ⟨w₀, w₁, w₂, w₃, hgw, hprod⟩ := hprod_ne
    simp only [map_mul, mul_ne_zero_iff, eval_layeredGradAPoly, eval_layeredGradBPoly, MG] at hprod
    have hδ : ∀ n : Fin 4, layeredGradA Q w₀ w₁ w₂ w₃ (singV n) ≠ 0 := fun n ↦ by
      fin_cases n
      · exact hprod.1.1.1.2
      · exact hprod.1.1.2
      · exact hprod.1.2
      · exact hprod.2
    have hGw : layeredGradA Q w₀ w₁ w₂ w₃ bot4V * layeredGradB Q w₀ w₁ w₂ w₃ v₂ -
        layeredGradB Q w₀ w₁ w₂ w₃ bot4V * layeredGradA Q w₀ w₁ w₂ w₃ v₂ ≠ 0 := by
      simpa [map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly] using hprod.1.1.1.1
    exact false_of_caseT_of_g2_ne_zero_of_noPoleLine_of_weight1 hC hα hΔ hW0 hW0R hTop
      (fun u₀ u₁ u₂ u₃ hg hDAu n ↦ weight1_fact_of_rev hC hΔ hW0 hW0R hg u₃ hDAu n)
      hgw v₂ hv₂ hGw hδ

/-! ### Section 3: `2 ≤ globalMinOrderBT` under `Sing`, and `G_R[W₁] = 0` from `hflat` -/

/-- Under `Sing(Q)` + `hflat` + `weight1_fact_of_rev`, ALL 14 first derivatives of `botTopDisc Q`
vanish at every `midProf m`, hence `2 ≤ globalMinOrderBT hQ` and `2 ≤ globalMinOrderBT hR`! -/
theorem two_le_globalMinOrderBT_of_flatPropBot_of_sing [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1 := by
  classical
  have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA := hCQ.multiAffine
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  rw [globalMinOrderBT_complementPoly hCQ hR]
  have hpos := globalMinOrderBT_pos hCQ hα hΔ
  by_contra hlt
  have hr1 : globalMinOrderBT hCQ = 1 := by omega
  obtain ⟨m, hm⟩ := globalMinOrderBT_spec hCQ
  rw [hr1] at hm
  apply hm
  ext s
  rw [coeff_homogPartBT]
  change (if s.sum (fun _ e ↦ e) = 1 then (shiftPolyBT (midProf m) (botTopDisc Q)).coeff s else 0) = 0
  split_ifs with hs
  swap; · rfl
  -- Since `s.sum = 1`, `s = Finsupp.single v 1` for some `v : Vertex 4`!
  have hex_v : ∃ v : Vertex 4, s = Finsupp.single v 1 := by
    have hne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; simp at hs
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hsv : 1 ≤ s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    refine ⟨v, ?_⟩
    ext w
    by_cases hw : w = v
    · subst w
      have hle : s v ≤ s.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) hv
      simp; omega
    · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hw)]
      by_contra hne0
      have hw_mem : w ∈ s.support := Finsupp.mem_support_iff.mpr hne0
      have hsum_ge : s v + s w ≤ s.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum]
        have hsub : ({v, w} : Finset (Vertex 4)) ⊆ s.support := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv
          · rw [Finset.mem_singleton.mp hx']; exact hw_mem
        calc s v + s w = ∑ x ∈ ({v, w} : Finset (Vertex 4)), s x := (Finset.sum_pair (Ne.symm hw)).symm
          _ ≤ ∑ x ∈ s.support, s x := Finset.sum_le_sum_of_subset hsub
      omega
  obtain ⟨v, rfl⟩ := hex_v
  -- Coefficient of `Finsupp.single v 1` in `shiftPolyBT (midProf m) (botTopDisc Q)` is `eval (midProf m) (pderiv v (botTopDisc Q))`!
  have hcoeff_pd : ∀ m' : Fin 3 → K,
      (shiftPolyBT (midProf m') (botTopDisc Q)).coeff (Finsupp.single v 1) =
        eval (midProf m') (pderiv v (botTopDisc Q)) := fun m' ↦ by
    clear hm hr1 hpos hlt m
    have hne0 : (Finsupp.single v (1 : ℕ)) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hant1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    induction botTopDisc Q using MvPolynomial.induction_on with
    | C a =>
      simp only [shiftPolyBT, eval₂_C, coeff_C, pderiv_C, map_zero]
      exact ite_eq_right hne0.symm
    | add p q hp hq =>
      simp only [shiftPolyBT, eval₂_add, MvPolynomial.coeff_add, map_add]
      exact congrArg₂ (· + ·) hp hq
    | mul_X p w ih =>
      have hp0 : (shiftPolyBT (midProf m') p).coeff 0 = eval (midProf m') p := by
        rw [← constantCoeff_eq, ← MvPolynomial.eval_zero, eval_shiftPolyBT_w2z]; simp
      have hmul : shiftPolyBT (midProf m') (p * X w) =
          shiftPolyBT (midProf m') p * (X w + C (midProf m' w)) := by
        simp [shiftPolyBT]
      rw [hmul, coeff_mul, Finsupp.antidiagonal_single, hant1, Finset.sum_map,
        Finset.sum_pair (show ((0, 1) : ℕ × ℕ) ≠ (1, 0) by decide)]
      change (shiftPolyBT (midProf m') p).coeff (Finsupp.single v 0) *
          (X w + C (midProf m' w)).coeff (Finsupp.single v 1) +
        (shiftPolyBT (midProf m') p).coeff (Finsupp.single v 1) *
          (X w + C (midProf m' w)).coeff (Finsupp.single v 0) = _
      rw [Finsupp.single_zero, hp0, ih]
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
        MvPolynomial.coeff_add, coeff_X', coeff_C, hne0.symm, ↓reduceIte, add_zero]
      by_cases hwv : w = v
      · subst w
        simp [hne0.symm]
        ring
      · have hne_s : Finsupp.single w (1 : ℕ) ≠ Finsupp.single v 1 := fun h ↦
          hwv (by have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f w) h; simp [Finsupp.single_apply, Ne.symm hwv] at this)
        simp [hne_s, hne0.symm, Pi.single_eq_of_ne hwv]
        ring
  rw [hcoeff_pd m]
  -- Prove `eval (midProf m') (pderiv v (botTopDisc Q)) = 0` for all `m'` via Zariski density on `allDegAlpha Q ≠ 0`!
  let D : MvPolynomial (Fin 3) K :=
    aeval (fun w : Vertex 4 ↦
      if Cube.weight w = 1 then (X 0 : MvPolynomial (Fin 3) K)
      else if Cube.weight w = 2 then X 1
      else if Cube.weight w = 3 then X 2
      else 0) (pderiv v (botTopDisc Q))
  have hD_ev (u : Fin 3 → K) : eval u D = eval (midProf u) (pderiv v (botTopDisc Q)) := by
    dsimp only [D]; rw [eval_aeval_eq]
    refine congrArg (fun f ↦ eval f (pderiv v (botTopDisc Q))) (funext fun w ↦ ?_)
    have hle := Cube.CountingCompletion.weight_le w
    have hcases : Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨
        Cube.weight w = 3 ∨ Cube.weight w = 4 := by omega
    rcases hcases with h | h | h | h | h
    · have hwf : weightFin5 w = 0 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf, h]
    · have hwf : weightFin5 w = 1 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf, h]
    · have hwf : weightFin5 w = 2 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf, h]
    · have hwf : weightFin5 w = 3 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf, h]
    · have hwf : weightFin5 w = 4 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf, h]
  rw [← hD_ev m]
  suffices hD0 : D = 0 by rw [hD0, map_zero]
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun u hu ↦ ?_
  rw [hD_ev u]
  have hu_eq : (![u 0, u 1, u 2] : Fin 3 → K) = u := by funext i; fin_cases i <;> rfl
  have hαu : eval ![u 0, u 1, u 2] (allDegAlpha Q) ≠ 0 := by rwa [hu_eq]
  set x₀ : K := -eval ![u 0, u 1, u 2] (allDegGamma Q) / eval ![u 0, u 1, u 2] (allDegAlpha Q)
  have hgen : GenericPoleTriple Q x₀ (u 0) (u 1) := by
    refine ⟨u 2, hαu, ?_⟩; dsimp only [x₀]; rw [div_mul_cancel₀ _ hαu]; ring
  have hDA_bot : layeredGradA Q x₀ (u 0) (u 1) (u 2) bot4V ≠ 0 := by
    rw [(layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).1]; exact hαu
  -- Show `eval (poleW0 Q ![x₀, u 0, u 1, u 2]) (pderiv v Q) = 0` for ALL `v : Vertex 4`!
  have hmid_x : midTriple ![x₀, u 0, u 1, u 2] = u := by funext i; fin_cases i <;> rfl
  rw [← hmid_x, ← alpha_mul_pderiv_W0 hMA hΔ (by rw [hmid_x]; exact hu) v]
  have hxsh_eq : xShift0 Q ![x₀, u 0, u 1, u 2] 0 = ![x₀, u 0, u 1, u 2] := by
    funext i; fin_cases i
    · dsimp only [xShift0]; rw [hmid_x]; simp [x₀, hu_eq]; ring
    · simp [xShift0]
    · simp [xShift0]
    · simp [xShift0]
  have hW0_eq : poleW0 Q ![x₀, u 0, u 1, u 2] =
      topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) (-eval u (allDegBeta Q) / eval u (allDegAlpha Q)) := by
    funext w
    rw [poleW0, hxsh_eq, splitProfX_eq_weightFin5]
    have hle := Cube.CountingCompletion.weight_le w
    have hcases : Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨
        Cube.weight w = 3 ∨ Cube.weight w = 4 := by omega
    rcases hcases with h | h | h | h | h
    · have hwf : weightFin5 w = 0 := Fin.ext (by simp [weightFin5, h]); simp [hwf, topProfile, h]
    · have hwf : weightFin5 w = 1 := Fin.ext (by simp [weightFin5, h]); simp [hwf, topProfile, h]
    · have hwf : weightFin5 w = 2 := Fin.ext (by simp [weightFin5, h]); simp [hwf, topProfile, h]
    · have hwf : weightFin5 w = 3 := Fin.ext (by simp [weightFin5, h]); simp [hwf, topProfile, h]
    · have hwf : weightFin5 w = 4 := Fin.ext (by simp [weightFin5, h]); simp [hwf, topProfile, h, x4Val, hmid_x]
  have hpd_W0 : eval (poleW0 Q ![x₀, u 0, u 1, u 2]) (pderiv v Q) = 0 := by
    rw [hW0_eq]
    set f : K := -eval u (allDegBeta Q) / eval u (allDegAlpha Q)
    have hle := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with h | h | h | h | h
    · have hvb : v = bot4V := eq_bot4V_of_weight_zero_w2z h
      subst hvb
      have hupd := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt bot4V top4V Q).trans (hMA top4V))
        (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) f
      rw [topProfile_update_top4V_w2z, topProfile_update_top4V_zero_w2z] at hupd
      rw [hupd]
      have h0 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv bot4V Q) =
          layeredGradB Q x₀ (u 0) (u 1) (u 2) bot4V := rfl
      have h1 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv top4V (pderiv bot4V Q)) =
          layeredGradA Q x₀ (u 0) (u 1) (u 2) bot4V := by
        rw [pderiv_comm_bt]; rfl
      rw [h0, h1, (layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).1,
        (layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).2, hu_eq]
      dsimp only [f]; field_simp [hu]; ring
    · have hvs : v = singV (singVIdx v) := eq_singV_singVIdx_of_weight_one_w2z h
      rw [hvs]
      have hupd := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt (singV (singVIdx v)) top4V Q).trans (hMA top4V))
        (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) f
      rw [topProfile_update_top4V_w2z, topProfile_update_top4V_zero_w2z] at hupd
      rw [hupd]
      have h0 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv (singV (singVIdx v)) Q) =
          layeredGradB Q x₀ (u 0) (u 1) (u 2) (singV (singVIdx v)) := rfl
      have h1 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv top4V (pderiv (singV (singVIdx v)) Q)) =
          layeredGradA Q x₀ (u 0) (u 1) (u 2) (singV (singVIdx v)) := by
        rw [pderiv_comm_bt]; rfl
      rw [h0, h1]
      have hw1 := weight1_fact_of_rev hCQ hΔ hW0 hW0R hgen (u 2) hDA_bot (singVIdx v)
      rw [(layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).1,
        (layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).2, hu_eq] at hw1
      dsimp only [f]; field_simp [hu]; linear_combination hw1
    · have hupd := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt v top4V Q).trans (hMA top4V))
        (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) f
      rw [topProfile_update_top4V_w2z, topProfile_update_top4V_zero_w2z] at hupd
      rw [hupd]
      have h0 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv v Q) =
          layeredGradB Q x₀ (u 0) (u 1) (u 2) v := rfl
      have h1 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv top4V (pderiv v Q)) =
          layeredGradA Q x₀ (u 0) (u 1) (u 2) v := by
        rw [pderiv_comm_bt]; rfl
      rw [h0, h1]
      have hs2 := hSing x₀ (u 0) (u 1) (u 2) hgen v h
      rw [(layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).1,
        (layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).2, hu_eq] at hs2
      dsimp only [f]; field_simp [hu]; linear_combination hs2
    · have hvl : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx_w2z v h).symm
      rw [hvl]
      have hupd := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt (lagW3 (lagW3Idx v)) top4V Q).trans (hMA top4V))
        (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) f
      rw [topProfile_update_top4V_w2z, topProfile_update_top4V_zero_w2z] at hupd
      rw [hupd]
      have h0 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv (lagW3 (lagW3Idx v)) Q) =
          layeredGradB Q x₀ (u 0) (u 1) (u 2) (lagW3 (lagW3Idx v)) := rfl
      have h1 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv top4V (pderiv (lagW3 (lagW3Idx v)) Q)) =
          layeredGradA Q x₀ (u 0) (u 1) (u 2) (lagW3 (lagW3Idx v)) := by
        rw [pderiv_comm_bt]; rfl
      rw [h0, h1, (hflat x₀ (u 0) (u 1) (u 2) hgen (lagW3Idx v)).1,
        (hflat x₀ (u 0) (u 1) (u 2) hgen (lagW3Idx v)).2]; ring
    · have hvt : v = top4V := eq_top4V_of_weight_four_w2z h
      subst hvt
      have htop_indep : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) f) (pderiv top4V Q) =
          eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv top4V Q) :=
        eval_eq_of_degreeOf_zero_outside_w2z (P := fun w ↦ w ≠ top4V)
          (fun w hw ↦ by rw [not_not] at hw; subst hw; exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
          (fun w hw ↦ by
            have hle' := Cube.CountingCompletion.weight_le w
            have hw4 : Cube.weight w ≠ 4 := fun h4 ↦ hw (eq_top4V_of_weight_four_w2z h4)
            have hc' : Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 := by omega
            rcases hc' with h' | h' | h' | h' <;> simp [topProfile, h'])
      rw [htop_indep, ← eval_topA]
      exact (poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen).1 (u 2)
  rw [hpd_W0, mul_zero]

/-- **Unconditional `G_R[W₁] = 0` from `hflat` alone:**
at EVERY `x : Fin 4 → K` with `eval (midTriple x) (allDegAlpha (REV Q)) ≠ 0`,
`∂_{singV n} (REV Q) (splitProfX (REV Q) x) = 0` for all `n : Fin 4`! -/
theorem eval_splitProfX_rev_pderiv_w1_eq_zero_of_flat
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    {x : Fin 4 → K} (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (n : Fin 4) :
    eval (splitProfX (complementPoly Q) x) (pderiv (singV n) (complementPoly Q)) = 0 := by
  have hrev_mid : (midTriple x ∘ Fin.rev) = ![x 3, x 2, x 1] := by
    funext i; fin_cases i <;> rfl
  have hαQ : eval ![x 3, x 2, x 1] (allDegAlpha Q) ≠ 0 := by
    rw [allDegAlpha_complementPoly, eval_rename, hrev_mid] at hαR; exact hαR
  set x₀Q : K := x4Val (complementPoly Q) x
  have hgenQ : GenericPoleTriple Q x₀Q (x 3) (x 2) := by
    refine ⟨x 1, hαQ, ?_⟩
    dsimp only [x₀Q, x4Val]
    rw [allDegBeta_complementPoly, allDegAlpha_complementPoly, eval_rename, eval_rename, hrev_mid]
    rw [div_mul_cancel₀ _ hαQ]; ring
  -- Rewrite `eval (splitProfX (REV Q) x) (pderiv (singV n) (REV Q))` in terms of `Q`!
  have hpd_comp : pderiv (singV n) (complementPoly Q) =
      rename vertexComplement (pderiv (lagW3 n) Q) := by
    unfold complementPoly
    have hinj := vertexComplement_invol_w2z
    have hcomp := MvPolynomial.pderiv_rename (f := vertexComplement) (fun a b h ↦ by
      have := congrArg vertexComplement h; rwa [hinj, hinj] at this) (lagW3 n) Q
    rw [vertexComplement_lagW3_w2z] at hcomp
    exact hcomp
  rw [hpd_comp, eval_rename]
  have hprof : (splitProfX (complementPoly Q) x ∘ vertexComplement) =
      topProfile x₀Q (x 3) (x 2) (fun _ ↦ x 1) (x 0) := by
    funext v
    simp only [Function.comp_apply]
    rw [splitProfX_eq_weightFin5]
    have hwc := weight_vertexComplement_w2z v
    have hle := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with h | h | h | h | h
    · have hwf : weightFin5 (vertexComplement v) = 4 := Fin.ext (by simp [weightFin5, hwc, h])
      simp [hwf, topProfile, h, x₀Q]
    · have hwf : weightFin5 (vertexComplement v) = 3 := Fin.ext (by simp [weightFin5, hwc, h])
      simp [hwf, topProfile, h]
    · have hwf : weightFin5 (vertexComplement v) = 2 := Fin.ext (by simp [weightFin5, hwc, h])
      simp [hwf, topProfile, h]
    · have hwf : weightFin5 (vertexComplement v) = 1 := Fin.ext (by simp [weightFin5, hwc, h])
      simp [hwf, topProfile, h]
    · have hwf : weightFin5 (vertexComplement v) = 0 := Fin.ext (by simp [weightFin5, hwc, h])
      simp [hwf, topProfile, h]
  rw [hprof]
  have hupd := eval_update_of_degreeOf_le_one
    ((pderiv_degreeOf_le_bt (lagW3 n) top4V Q).trans (hMA top4V))
    (topProfile x₀Q (x 3) (x 2) (fun _ ↦ x 1) 0) (x 0)
  rw [topProfile_update_top4V_w2z, topProfile_update_top4V_zero_w2z] at hupd
  rw [hupd]
  have h0 : eval (topProfile x₀Q (x 3) (x 2) (fun _ ↦ x 1) 0) (pderiv (lagW3 n) Q) =
      layeredGradB Q x₀Q (x 3) (x 2) (x 1) (lagW3 n) := rfl
  have h1 : eval (topProfile x₀Q (x 3) (x 2) (fun _ ↦ x 1) 0) (pderiv top4V (pderiv (lagW3 n) Q)) =
      layeredGradA Q x₀Q (x 3) (x 2) (x 1) (lagW3 n) := by
    rw [pderiv_comm_bt]; rfl
  rw [h0, h1, (hflat x₀Q (x 3) (x 2) (x 1) hgenQ n).1,
    (hflat x₀Q (x 3) (x 2) (x 1) hgenQ n).2]; ring

/-! ### Section 4: `hDr_w2` (`D_r` vanishes on purely weight-1 perturbations) in `W2Zero ∧ |N(REV Q)| = 1` -/

/-- Any nonzero linear combination `p * b₁ + q * b₂` has nonzero partial derivative in EVERY
coordinate `n₀ : Fin 4`! -/
private theorem pderiv_span_b1_b2_ne_zero {p q : K} (hpq : p ≠ 0 ∨ q ≠ 0) (n₀ : Fin 4) :
    pderiv n₀ (C p * b1Poly + C q * b2Poly : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h0
  fin_cases n₀
  · have h1 := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) h0
    have h2 := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h0
    simp [b1Poly, b2Poly, Derivation.leibniz, pderiv_X] at h1 h2
    rcases hpq with h | h <;> [exact h h1; exact h h2]
  · have h1 := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) h0
    have h2 := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h0
    simp [b1Poly, b2Poly, Derivation.leibniz, pderiv_X] at h1 h2
    rcases hpq with h | h
    · exact h (by linear_combination -h1 - h2)
    · exact h h2
  · have h1 := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h0
    have h2 := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h0
    simp [b1Poly, b2Poly, Derivation.leibniz, pderiv_X] at h1 h2
    rcases hpq with h | h
    · exact h h1
    · exact h (by linear_combination -h1 - h2)
  · have h1 := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h0
    have h2 := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h0
    simp [b1Poly, b2Poly, Derivation.leibniz, pderiv_X] at h1 h2
    rcases hpq with h | h
    · exact h h2
    · exact h (by linear_combination -h1 - h2)

/-- If a nonzero polynomial `P` has `P.degreeOf v ≥ 1` and `L ≠ 0`,
then `(L * P).degreeOf v ≥ 1`! -/
private theorem degreeOf_mul_pos_of_ne_zero {σ : Type*} [DecidableEq σ]
    {L P : MvPolynomial σ K} (hL : L ≠ 0) (v : σ) (hP : 1 ≤ P.degreeOf v) :
    1 ≤ (L * P).degreeOf v := by
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, degreeOf_zero] at hP; omega
  rw [degreeOf_mul_eq hL hP_ne]; omega

private def wt1Restrict : MvPolynomial (Vertex 4) K →+* MvPolynomial (Fin 4) K :=
  eval₂Hom C (fun v ↦ if Cube.weight v = 1 then X (singVIdx v) else 0)

private def liftWt1Exp (t : Fin 4 →₀ ℕ) : Vertex 4 →₀ ℕ :=
  ∑ k : Fin 4, Finsupp.single (singV k) (t k)

private theorem liftWt1Exp_singV (t : Fin 4 →₀ ℕ) (k : Fin 4) :
    liftWt1Exp t (singV k) = t k := by
  have hne : ∀ m n : Fin 4, m ≠ n → singV m ≠ singV n := by decide
  simp only [liftWt1Exp, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hm; exact ite_eq_right (hne m k hm)
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem liftWt1Exp_of_ne_wt1 (t : Fin 4 →₀ ℕ) {v : Vertex 4} (hv : Cube.weight v ≠ 1) :
    liftWt1Exp t v = 0 := by
  have hwt1 : ∀ k : Fin 4, Cube.weight (singV k) = 1 := by decide
  simp only [liftWt1Exp, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hv ?_
  rw [← h]; exact hwt1 k

private theorem liftWt1Exp_sum (t : Fin 4 →₀ ℕ) :
    (liftWt1Exp t).sum (fun _ e ↦ e) = t.sum (fun _ e ↦ e) := by
  classical
  have h1 : (liftWt1Exp t).sum (fun _ e ↦ e) = ∑ v : Vertex 4, liftWt1Exp t v :=
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
  have h2 : t.sum (fun _ e ↦ e) = ∑ k : Fin 4, t k :=
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
  rw [h1, h2]
  have hpart : (∑ v : Vertex 4, liftWt1Exp t v) =
      ∑ v ∈ ({singV 0, singV 1, singV 2, singV 3} : Finset (Vertex 4)), liftWt1Exp t v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    refine liftWt1Exp_of_ne_wt1 t fun h1 ↦ hv ?_
    have : ∀ w : Vertex 4, Cube.weight w = 1 →
        w ∈ ({singV 0, singV 1, singV 2, singV 3} : Finset (Vertex 4)) := by decide
    exact this v h1
  rw [hpart]
  simp only [Finset.sum_insert (by decide : singV (0 : Fin 4) ∉ ({singV 1, singV 2, singV 3} : Finset _)),
    Finset.sum_insert (by decide : singV (1 : Fin 4) ∉ ({singV 2, singV 3} : Finset _)),
    Finset.sum_insert (by decide : singV (2 : Fin 4) ∉ ({singV 3} : Finset _)),
    Finset.sum_singleton, liftWt1Exp_singV, Fin.sum_univ_four]
  omega

private theorem coeff_wt1Restrict (F : MvPolynomial (Vertex 4) K) (t : Fin 4 →₀ ℕ) :
    (wt1Restrict F).coeff t = F.coeff (liftWt1Exp t) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial s c =>
    have hmon : wt1Restrict (monomial s c : MvPolynomial (Vertex 4) K) =
        C c * ∏ v ∈ s.support, (if Cube.weight v = 1 then (X (singVIdx v) : MvPolynomial (Fin 4) K) else 0) ^ (s v) := by
      rw [wt1Restrict, eval₂Hom_monomial, Finsupp.prod]
    by_cases hall : ∀ v : Vertex 4, Cube.weight v ≠ 1 → s v = 0
    · set t' : Fin 4 →₀ ℕ := ∑ k : Fin 4, Finsupp.single k (s (singV k))
      have ht'_apply (k : Fin 4) : t' k = s (singV k) := by
        simp only [t', Finsupp.finsetSum_apply, Finsupp.single_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hm; exact ite_eq_right hm
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hs_eq : s = liftWt1Exp t' := by
        ext v
        by_cases hw : Cube.weight v = 1
        · have hv : v = singV (singVIdx v) := eq_singV_singVIdx_of_weight_one_w2z hw
          rw [hv, liftWt1Exp_singV, ht'_apply]
        · rw [hall v hw, liftWt1Exp_of_ne_wt1 t' hw]
      have hprod : wt1Restrict (monomial s c : MvPolynomial (Vertex 4) K) = monomial t' c := by
        rw [hmon, monomial_eq]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        have hsub : (∏ v ∈ s.support, (if Cube.weight v = 1 then (X (singVIdx v) : MvPolynomial (Fin 4) K) else 0) ^ (s v)) =
            ∏ v ∈ ({singV 0, singV 1, singV 2, singV 3} : Finset (Vertex 4)),
              (if Cube.weight v = 1 then (X (singVIdx v) : MvPolynomial (Fin 4) K) else 0) ^ (s v) := by
          refine Finset.prod_subset (fun v hv ↦ ?_) (fun v _ hv ↦ ?_)
          · have hw : Cube.weight v = 1 := by
              by_contra hne; exact Finsupp.mem_support_iff.mp hv (hall v hne)
            have : ∀ w : Vertex 4, Cube.weight w = 1 →
                w ∈ ({singV 0, singV 1, singV 2, singV 3} : Finset (Vertex 4)) := by decide
            exact this v hw
          · rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
        rw [hsub]
        simp only [Finset.prod_insert (by decide : singV (0 : Fin 4) ∉ ({singV 1, singV 2, singV 3} : Finset _)),
          Finset.prod_insert (by decide : singV (1 : Fin 4) ∉ ({singV 2, singV 3} : Finset _)),
          Finset.prod_insert (by decide : singV (2 : Fin 4) ∉ ({singV 3} : Finset _)),
          Finset.prod_singleton,
          show Cube.weight (singV (0 : Fin 4)) = 1 by decide,
          show Cube.weight (singV (1 : Fin 4)) = 1 by decide,
          show Cube.weight (singV (2 : Fin 4)) = 1 by decide,
          show Cube.weight (singV (3 : Fin 4)) = 1 by decide,
          show singVIdx (singV (0 : Fin 4)) = 0 by decide,
          show singVIdx (singV (1 : Fin 4)) = 1 by decide,
          show singVIdx (singV (2 : Fin 4)) = 2 by decide,
          show singVIdx (singV (3 : Fin 4)) = 3 by decide,
          ↓reduceIte, Fin.prod_univ_four, ht'_apply]
        ring
      rw [hprod, coeff_monomial, hs_eq, coeff_monomial]
      have hinj : liftWt1Exp t' = liftWt1Exp t ↔ t' = t :=
        ⟨fun h ↦ by ext k; have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (singV k)) h; rwa [liftWt1Exp_singV, liftWt1Exp_singV] at this,
         fun h ↦ congrArg liftWt1Exp h⟩
      by_cases ht : t' = t
      · rw [ite_eq_left ht, ite_eq_left (hinj.mpr ht)]
      · rw [ite_eq_right ht, ite_eq_right (fun h ↦ ht (hinj.mp h))]
    · push Not at hall
      obtain ⟨v, hw, hsv⟩ := hall
      have hv_mem : v ∈ s.support := Finsupp.mem_support_iff.mpr hsv
      have hzero : wt1Restrict (monomial s c : MvPolynomial (Vertex 4) K) = 0 := by
        rw [hmon, ← Finset.mul_prod_erase _ _ hv_mem]
        simp [hw, zero_pow hsv]
      have hne_exp : s ≠ liftWt1Exp t := fun hEq ↦ by
        have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) hEq
        rw [liftWt1Exp_of_ne_wt1 t hw] at this
        exact hsv this
      rw [hzero, coeff_monomial, ite_eq_right hne_exp]
      rfl
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

private theorem wt1Restrict_homogPartBT (r : ℕ) (F : MvPolynomial (Vertex 4) K) :
    wt1Restrict (homogPartBT r F) = homogPartBT r (wt1Restrict F) := by
  ext t
  rw [coeff_wt1Restrict, coeff_homogPartBT, coeff_homogPartBT, coeff_wt1Restrict, liftWt1Exp_sum]

private theorem degreeOf_wt1Restrict_le (F : MvPolynomial (Vertex 4) K) (n₀ : Fin 4) :
    (wt1Restrict F).degreeOf n₀ ≤ F.degreeOf (singV n₀) := by
  rw [degreeOf_le_iff]
  intro t ht
  have hne : F.coeff (liftWt1Exp t) ≠ 0 := by
    rw [← coeff_wt1Restrict]; exact mem_support_iff.mp ht
  have hmem : liftWt1Exp t ∈ F.support := mem_support_iff.mpr hne
  have hle := monomial_le_degreeOf (singV n₀) hmem
  rwa [liftWt1Exp_singV] at hle

private theorem eval_wt1Restrict (F : MvPolynomial (Vertex 4) K) (w : Fin 4 → K) :
    eval w (wt1Restrict F) = eval (fun v ↦ if Cube.weight v = 1 then w (singVIdx v) else 0) F := by
  unfold wt1Restrict
  rw [coe_eval₂Hom, eval_eval₂]
  have hcomp : (MvPolynomial.eval w).comp (C : K →+* MvPolynomial (Fin 4) K) = RingHom.id K := by
    ext a; simp
  rw [hcomp]
  change eval₂ (RingHom.id K) _ F = eval₂ (RingHom.id K) _ F
  congr 1; funext v; split_ifs <;> simp

private theorem b1_b2_span_isHomogeneous (p q : K) :
    (C p * b1Poly + C q * b2Poly : MvPolynomial (Fin 4) K).IsHomogeneous 2 := by
  have hb1 : (b1Poly : MvPolynomial (Fin 4) K).IsHomogeneous 2 := by
    unfold b1Poly
    have hx (i : Fin 4) : (X i : MvPolynomial (Fin 4) K).IsHomogeneous 1 := isHomogeneous_X K i
    exact ((hx 0).sub (hx 1)).mul ((hx 2).sub (hx 3))
  have hb2 : (b2Poly : MvPolynomial (Fin 4) K).IsHomogeneous 2 := by
    unfold b2Poly
    have hx (i : Fin 4) : (X i : MvPolynomial (Fin 4) K).IsHomogeneous 1 := isHomogeneous_X K i
    exact ((hx 0).sub (hx 2)).mul ((hx 1).sub (hx 3))
  exact ((isHomogeneous_C (Fin 4) p).mul hb1).add ((isHomogeneous_C (Fin 4) q).mul hb2)

private theorem homogPartBT_mul_homog2_lt {σ : Type*} [DecidableEq σ] {r : ℕ} (hr : r < 2)
    (A B : MvPolynomial σ K) (hB : B.IsHomogeneous 2) :
    homogPartBT r (A * B) = 0 := by
  classical
  ext t
  rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero]
  split_ifs with ht
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hbx : B.coeff x.2 = 0
    · rw [hbx, mul_zero]
    · have h2 : x.2.sum (fun _ e ↦ e) = 2 := by
        simpa [Finsupp.weight_apply, Finsupp.degree_apply] using hB hbx
      have hadd : (x.1 + x.2).sum (fun _ e ↦ e) = x.1.sum (fun _ e ↦ e) + x.2.sum (fun _ e ↦ e) :=
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [Finset.mem_antidiagonal.mp hx] at hadd
      omega
  · rfl

private theorem homogPartBT_mul_homog2_ge {σ : Type*} [DecidableEq σ] {r : ℕ} (hr : 2 ≤ r)
    (A B : MvPolynomial σ K) (hB : B.IsHomogeneous 2) :
    homogPartBT r (A * B) = homogPartBT (r - 2) A * B := by
  classical
  ext t
  rw [coeff_homogPartBT, coeff_mul, coeff_mul]
  split_ifs with ht
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hbx : B.coeff x.2 = 0
    · rw [hbx, mul_zero, mul_zero]
    · have h2 : x.2.sum (fun _ e ↦ e) = 2 := by
        simpa [Finsupp.weight_apply, Finsupp.degree_apply] using hB hbx
      have hadd : (x.1 + x.2).sum (fun _ e ↦ e) = x.1.sum (fun _ e ↦ e) + x.2.sum (fun _ e ↦ e) :=
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [Finset.mem_antidiagonal.mp hx] at hadd
      have h1 : x.1.sum (fun _ e ↦ e) = r - 2 := by omega
      rw [coeff_homogPartBT, ite_eq_left h1]
  · symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hbx : B.coeff x.2 = 0
    · rw [hbx, mul_zero]
    · rw [coeff_homogPartBT]
      split_ifs with h1
      · exfalso
        have h2 : x.2.sum (fun _ e ↦ e) = 2 := by
          simpa [Finsupp.weight_apply, Finsupp.degree_apply] using hB hbx
        have hadd : (x.1 + x.2).sum (fun _ e ↦ e) = x.1.sum (fun _ e ↦ e) + x.2.sum (fun _ e ↦ e) :=
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        rw [Finset.mem_antidiagonal.mp hx] at hadd
        omega
      · rw [zero_mul]

/-- **Section 4 Main Theorem (`hDr_w2` across ALL of `W2Zero ∧ |N(REV Q)| = 1`):**
for `R := complementPoly Q` at any `m : Fin 3 → K` with `eval m (allDegAlpha R) ≠ 0`,
if `D_r := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))` satisfies `hDr_deg`
(independent of `singV n₀`, all weight-3 vertices, `bot4V`, and `top4V`), then `D_r` vanishes on
every purely weight-1 vector (`∀ v, Cube.weight v = 2 → y v = 0 → eval y D_r = 0`), for BOTH
`topA = 0` and `topA ≠ 0`! -/
theorem eval_wt1_homogPartBT_botTopDisc_rev_eq_zero_of_revN1_w2Zero [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    {m : Fin 3 → K} (hαR : eval m (allDegAlpha (complementPoly Q)) ≠ 0)
    (r : ℕ) (n₀ : Fin 4)
    (hDr_deg : ∀ v : Vertex 4,
      v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V →
        (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))).degreeOf v = 0)
    (y : Vertex 4 → K) (hy2 : ∀ v : Vertex 4, Cube.weight v = 2 → y v = 0) :
    eval y (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))) = 0 := by
  set R : MvPolynomial (Vertex 4) K := complementPoly Q
  set Dr : MvPolynomial (Vertex 4) K := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))
  -- Step 1: Since `Dr` only depends on weight-1 and weight-2 vertices and `hy2` kills weight-2,
  -- `eval y Dr = eval (fun k ↦ y (singV k)) (wt1Restrict Dr)`.
  have hev_Dr : eval y Dr = eval (fun k ↦ y (singV k)) (wt1Restrict Dr) := by
    rw [eval_wt1Restrict]
    refine eval_eq_of_degreeOf_zero_outside_w2z (P := fun v ↦ Cube.weight v = 1 ∨ Cube.weight v = 2)
      (fun v hv ↦ by
        refine hDr_deg v ?_
        have hle := Cube.CountingCompletion.weight_le v
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
            Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
        rcases hcases with h | h | h | h | h
        · right; right; left; exact eq_bot4V_of_weight_zero_w2z h
        · exact absurd (Or.inl h) hv
        · exact absurd (Or.inr h) hv
        · right; left; exact h
        · right; right; right; exact eq_top4V_of_weight_four_w2z h)
      (fun v hv ↦ by
        rcases hv with h1 | h2
        · have hv1 : v = singV (singVIdx v) := eq_singV_singVIdx_of_weight_one_w2z h1
          simp [h1, ← hv1]
        · simp [h2, hy2 v h2])
  rw [hev_Dr]
  -- Step 2: Express `wt1Restrict (shiftPolyBT (midProf m) (botTopDisc R))` as `(-A_R) * (C pA * b1Poly + C qA * b2Poly)`.
  set x₁ : K := m 2
  set x₂ : K := m 1
  set x₃ : K := m 0
  have hrev_m : (m ∘ Fin.rev) = ![x₁, x₂, x₃] := by
    funext i; fin_cases i <;> rfl
  have hαQ : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 := by
    rw [allDegAlpha_complementPoly, eval_rename, hrev_m] at hαR; exact hαR
  set φ : K := -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q)
  set ψ : K := -eval ![x₁, x₂, x₃] (allDegGamma Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q)
  have hgen : GenericPoleTriple Q ψ x₁ x₂ := by
    refine ⟨x₃, hαQ, ?_⟩
    dsimp only [ψ]; rw [div_mul_cancel₀ _ hαQ]; ring
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen
  obtain ⟨hA1, _⟩ := diagTaylor1Vec_eq_zero_of_flat hMA (hflat ψ x₁ x₂ · hgen)
  set pA : K := (topA Q ψ x₁ x₂).coeff (sqExp4 {0, 2})
  set qA : K := (topA Q ψ x₁ x₂).coeff (sqExp4 {0, 1})
  have hA_span : topA Q ψ x₁ x₂ = C pA * b1Poly + C qA * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA ψ x₁ x₂) hpole.1 hA1
  set B : MvPolynomial (Fin 4) K := C pA * b1Poly + C qA * b2Poly
  let A_R : MvPolynomial (Fin 4) K :=
    eval₂Hom C (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then C ψ
      else if Cube.weight v = 1 then C x₁
      else if Cube.weight v = 2 then C x₂
      else if Cube.weight v = 3 then C x₃ + X (lagW3Idx v)
      else C φ) (pderiv bot4V Q)
  have hprod_eq : wt1Restrict (shiftPolyBT (midProf m) (botTopDisc R)) = (-A_R) * B := by
    refine MvPolynomial.funext fun w ↦ ?_
    rw [eval_wt1Restrict, eval_shiftPolyBT_w2z, botTopDisc_complementPoly, eval_rename]
    set yQ : Vertex 4 → K := topProfile ψ x₁ x₂ (fun k ↦ x₃ + w k) φ
    have hagree : eval ((fun v ↦ (if Cube.weight v = 1 then w (singVIdx v) else 0) + midProf m v) ∘
        vertexComplement) (botTopDisc Q) = eval yQ (botTopDisc Q) := by
      refine eval_eq_of_degreeOf_zero_outside_w2z (P := fun v ↦ v ≠ bot4V ∧ v ≠ top4V)
        (fun v hv ↦ by
          by_cases hb : v = bot4V
          · subst hb; exact (botTopDisc_deg_bot_top hMA).1
          · by_cases ht : v = top4V
            · subst ht; exact (botTopDisc_deg_bot_top hMA).2
            · exact absurd ⟨hb, ht⟩ hv)
        (fun v hv ↦ by
          have hwc := weight_vertexComplement_w2z v
          have hle := Cube.CountingCompletion.weight_le v
          have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hv.1 (eq_bot4V_of_weight_zero_w2z h0)
          have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv.2 (eq_top4V_of_weight_four_w2z h4)
          have hcases : Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
          rcases hcases with h | h | h
          · have hwf : weightFin5 (vertexComplement v) = 3 := Fin.ext (by simp [weightFin5, hwc, h])
            simp [yQ, topProfile, midProf, hwf, h, hwc, x₁]
          · have hwf : weightFin5 (vertexComplement v) = 2 := Fin.ext (by simp [weightFin5, hwc, h])
            simp [yQ, topProfile, midProf, hwf, h, hwc, x₂]
          · have hwf : weightFin5 (vertexComplement v) = 1 := Fin.ext (by simp [weightFin5, hwc, h])
            have hidx : singVIdx (vertexComplement v) = lagW3Idx v :=
              singVIdx_vertexComplement_of_weight_three_w2z h
            simp [yQ, topProfile, midProf, hwf, h, hwc, hidx, x₃]; ring)
    rw [hagree, map_mul, map_neg]
    have hgid := congrArg (MvPolynomial.eval yQ) (botTop_grand_identity hMA)
    simp only [map_add, map_mul] at hgid
    have hQ0 : eval yQ Q = 0 := by
      rw [eval_topProfile_eq hMA]
      have hb := hbot ψ x₁ x₂ x₃ hgen (fun k ↦ x₃ + w k)
      dsimp only [φ]
      field_simp [hαQ]
      linear_combination -hb
    have htopA_ev : eval yQ (pderiv top4V Q) = eval w B := by
      have hupd : eval yQ (pderiv top4V Q) = eval (fun k ↦ x₃ + w k) (topA Q ψ x₁ x₂) := by
        have h0 : eval yQ (pderiv top4V Q) =
            eval (topProfile ψ x₁ x₂ (fun k ↦ x₃ + w k) 0) (pderiv top4V Q) :=
          eval_eq_of_degreeOf_zero_outside_w2z (P := fun v ↦ v ≠ top4V)
            (fun v hv ↦ by rw [not_not] at hv; subst hv; exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
            (fun v hv ↦ by
              have hle := Cube.CountingCompletion.weight_le v
              have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_weight_four_w2z h4)
              have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
              rcases hc with h | h | h | h <;> simp [yQ, topProfile, h])
        rw [h0, ← eval_topA]
      rw [hupd, hA_span]
      simp only [B, map_add, map_mul, eval_C, b1Poly, b2Poly, map_sub, eval_X]
      ring
    have hAR_ev : eval w A_R = eval yQ (pderiv bot4V Q) := by
      dsimp only [A_R]
      rw [coe_eval₂Hom, eval_eval₂]
      have hcomp : (MvPolynomial.eval w).comp (C : K →+* MvPolynomial (Fin 4) K) = RingHom.id K := by
        ext a; simp
      rw [hcomp]
      change eval₂ (RingHom.id K) _ (pderiv bot4V Q) = eval₂ (RingHom.id K) _ (pderiv bot4V Q)
      congr 1; funext v
      have hle := Cube.CountingCompletion.weight_le v
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
      rcases hcases with h | h | h | h | h <;> simp [yQ, topProfile, h]
    rw [hQ0, mul_zero, htopA_ev, ← hAR_ev] at hgid
    linear_combination -hgid
  -- Step 3: Prove `wt1Restrict Dr = 0`!
  have hwt1_zero : wt1Restrict Dr = 0 := by
    dsimp only [Dr]
    rw [wt1Restrict_homogPartBT, hprod_eq]
    by_cases hpq : pA = 0 ∧ qA = 0
    · have hB0 : B = 0 := by simp [B, hpq.1, hpq.2]
      rw [hB0, mul_zero]
      ext t; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero]; split_ifs <;> rfl
    · have hpq' : pA ≠ 0 ∨ qA ≠ 0 := not_and_or.mp hpq
      by_cases hr : r < 2
      · exact homogPartBT_mul_homog2_lt hr (-A_R) B (b1_b2_span_isHomogeneous pA qA)
      · push Not at hr
        rw [homogPartBT_mul_homog2_ge hr (-A_R) B (b1_b2_span_isHomogeneous pA qA)]
        by_contra hne
        have hL : homogPartBT (r - 2) (-A_R) ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul])
        have hB_pd : pderiv n₀ B ≠ 0 := pderiv_span_b1_b2_ne_zero hpq' n₀
        have hB_deg : 1 ≤ B.degreeOf n₀ := by
          by_contra h0; push Not at h0
          have hd0 : B.degreeOf n₀ = 0 := by omega
          exact hB_pd (pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) hd0))
        have hpos : 1 ≤ (homogPartBT (r - 2) (-A_R) * B).degreeOf n₀ :=
          degreeOf_mul_pos_of_ne_zero hL n₀ hB_deg
        have hzero_deg : (homogPartBT (r - 2) (-A_R) * B).degreeOf n₀ = 0 := by
          rw [← homogPartBT_mul_homog2_ge hr (-A_R) B (b1_b2_span_isHomogeneous pA qA),
            ← hprod_eq, ← wt1Restrict_homogPartBT]
          exact Nat.eq_zero_of_le_zero ((degreeOf_wt1Restrict_le Dr n₀).trans_eq
            (hDr_deg (singV n₀) (Or.inl (singV_bit_self_w2z n₀))))
        omega
  rw [hwt1_zero, map_zero]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
