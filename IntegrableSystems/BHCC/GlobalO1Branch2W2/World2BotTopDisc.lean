module

public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepBotTopDiscAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2SmallNSetup

/-!
# Bottom-Top Discriminant `REV`-Duality Exclusions for World II (`|N| ∈ {1, 2}`, All Degrees `d ≤ 16`)

Using Track G-II's `OneStepBotTopDiscAllDeg` (`botTopDisc P ≠ 0` and exact `s → ∞` lower-face
pole expansion), this module proves the universal `botTopDisc` support classification for
`|N| = 2` and `|N| = 1`, together with immediate `REV`-duality (`complementPoly`) contradictions:

1. **`botTopDisc_complementPoly`**:
   `botTopDisc (complementPoly P) = rename complementVertex (botTopDisc P)`, and at reversed
   middle coordinates `m ∘ Fin.rev`, `homogPartBT r` transforms by `rename complementVertex`
   (swapping weight 1 ↔ weight 3 and fixing weight 2).
2. **Global minimal vanishing order `globalMinOrderBT P`** (`1 ≤ r`):
   - `homogPartBT_globalMinOrder_layer_deriv_zero`: for every `j : Fin 3` and every `m : Fin 3 → K`,
     `∑ v with weight v = j.val + 1, pderiv v Δ_m = 0`.
   - `exists_nonzero_poly_homogPartBT_globalMinOrder`: `Δ_m ≠ 0` on a nonempty Zariski-open locus of `m`.
3. **Exact `s → ∞` upper-face pole identity (`botTopDisc_sum_eq_of_splitReg`)**:
   At any split-regular `x`,
   `∑ q : Fin 4, GY[lagW3 q] * eval (u_low (i.succAbove q)) Δ = ∑ q, GY[lagW3 q] * eval (u_low (l.succAbove q)) Δ`.
4. **Support theorems (`botTopDisc_degreeOf_eq_zero_of_N2`, `botTopDisc_degreeOf_eq_zero_of_N1`)**:
   - For `|N(P)| = 2` (`N = {n₀, n₁}`, `notN = {m₀, m₁}`): `Δ_P` is supported **strictly on weight 1**
     (`{singV m₀, singV m₁}`)!
   - For `|N(P)| = 1` (`N = {n₀}`): `Δ_P` is supported on `{v : v n₀ = false ∧ weight v ≤ 2}`
     (**zero weight-3 vertices**)!
5. **Instant `REV`-duality closures (zero orbit splits, all degrees `d ≤ 16`):**
   - `not_N2_and_rev_N2`: `¬ (|N(P)| = 2 ∧ |N(REV P)| = 2)` (weight 1 vs weight 3);
   - `not_N2_and_rev_N1`: `¬ (|N(P)| = 2 ∧ |N(REV P)| = 1)` (weight ≤ 2 vs weight 3);
   - `not_N1_and_rev_N2`: `¬ (|N(P)| = 1 ∧ |N(REV P)| = 2)` (symmetric);
   - `botTopDisc_weight2_pair_of_N1_and_rev_N1`: if `|N(P)| = 1` (`n₀`) and `|N(REV P)| = 1` (`n₀'`),
     then `n₀ ≠ n₀'` and `Δ_P` is supported strictly on the 2 weight-2 vertices
     `{v : weight v = 2 ∧ v n₀ = false ∧ v n₀' = true}`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section BotTopRevDuality

variable {K : Type*} [Field K]

private theorem vertexComplement_involutive_w2 (v : Vertex 4) :
    vertexComplement (vertexComplement v) = v := by
  revert v; decide

private theorem vertexComplement_injective_w2 :
    Function.Injective (vertexComplement : Vertex 4 → Vertex 4) :=
  Function.LeftInverse.injective vertexComplement_involutive_w2

private theorem vertexComplement_bot4V_w2 : vertexComplement bot4V = top4V := by decide
private theorem vertexComplement_top4V_w2 : vertexComplement top4V = bot4V := by decide

private theorem weight_vertexComplement_w2 (v : Vertex 4) :
    weight (vertexComplement v) = 4 - weight v := by
  revert v; decide

private theorem weight_insertNth_true_w2 (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by
  revert i v; decide

private theorem hins_false_cast_w2 (n : Fin 4) (v : Vertex 4) (hvn : v n = false) :
    (Fin.insertNth (α := fun _ ↦ Bool) n.succ false v) n.castSucc = false ∧
    Fin.removeNth n.castSucc (Fin.insertNth (α := fun _ ↦ Bool) n.succ false v) = v := by
  revert n v hvn; decide

private theorem hins_true_cast_w2 (n : Fin 4) (v : Vertex 4) (hvn : v n = true) :
    (Fin.insertNth (α := fun _ ↦ Bool) n.succ false v) n.castSucc = true := by
  revert n v hvn; decide

private theorem succAbove_cast_eq_succ_w2 (n n' : Fin 4) (hne : n ≠ n') :
    n.castSucc.succAbove n' = n.succ.succAbove n' := by
  revert n n' hne; decide

private theorem succAbove_cast_self_w2 (n : Fin 4) : n.castSucc.succAbove n = n.succ := by
  revert n; decide

private theorem succAbove_succ_self_w2 (n : Fin 4) : n.succ.succAbove n = n.castSucc := by
  revert n; decide

private theorem weight_v00N2_w2 (n₀ n₁ : Fin 4) (hlt : n₀ < n₁) : weight (v00N2 n₀ n₁) = 2 := by
  revert n₀ n₁ hlt; decide

private theorem v_bit_true_of_wt2_ne_v00_w2 (n₀ n₁ : Fin 4) (hlt : n₀ < n₁)
    (v : Vertex 4) (hvwt : weight v = 2) (hvne : v ≠ v00N2 n₀ n₁) :
    v n₀ = true ∨ v n₁ = true := by
  revert n₀ n₁ hlt v hvwt hvne; decide

private theorem v_bit_true_of_not_wt1_w2 (n₀ n₁ : Fin 4) (hlt : n₀ < n₁)
    (v : Vertex 4) (hwt1 : weight v ≠ 1) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) (hv00 : v ≠ v00N2 n₀ n₁) :
    v n₀ = true ∨ v n₁ = true := by
  revert n₀ n₁ hlt v hwt1 hvb hvt hv00; decide

private theorem weight_lagW3_w2 (n₀ : Fin 4) : weight (lagW3 n₀) = 3 := by
  revert n₀; decide

private theorem v_bit_true_of_wt3_ne_lagW3_w2 (n₀ : Fin 4) (v : Vertex 4)
    (hvwt : weight v = 3) (hvne : v ≠ lagW3 n₀) : v n₀ = true := by
  revert n₀ v hvwt hvne; decide

private theorem eq_bot4V_of_weight_zero_w2 (v : Vertex 4) (h0 : weight v = 0) : v = bot4V := by
  revert v h0; decide

private theorem eq_top4V_of_weight_four_w2 (v : Vertex 4) (h4 : weight v = 4) : v = top4V := by
  revert v h4; decide

private theorem pderiv_rename_vertexComplement (v : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    pderiv v (rename vertexComplement P) = rename vertexComplement (pderiv (vertexComplement v) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add,
      Pi.single_apply]
    have hiff : vertexComplement w = v ↔ w = vertexComplement v :=
      ⟨fun h ↦ by rw [← vertexComplement_involutive_w2 w, h],
       fun h ↦ by rw [h, vertexComplement_involutive_w2]⟩
    by_cases hw : w = vertexComplement v
    · subst hw; rw [vertexComplement_involutive_w2]; simp
    · have hcw : vertexComplement w ≠ v := fun h ↦ hw (hiff.mp h)
      simp [hw, hcw]

private theorem killVarBT_rename_vertexComplement (v : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    killVarBT v (rename vertexComplement P) = rename vertexComplement (killVarBT (vertexComplement v) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [killVarBT]
  | add p q hp hq =>
    simp only [killVarBT, map_add, eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p w ih =>
    simp only [map_mul, rename_X, killVarBT, eval₂_mul, eval₂_X, Function.update] at ih ⊢
    rw [ih]
    have hiff : vertexComplement w = v ↔ w = vertexComplement v :=
      ⟨fun h ↦ by rw [← vertexComplement_involutive_w2 w, h],
       fun h ↦ by rw [h, vertexComplement_involutive_w2]⟩
    by_cases hw : w = vertexComplement v
    · subst hw; rw [vertexComplement_involutive_w2]; simp
    · have hcw : vertexComplement w ≠ v := fun h ↦ hw (hiff.mp h)
      simp [hw, hcw]

private theorem killVarBT_comm_w2 (u v : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    killVarBT u (killVarBT v P) = killVarBT v (killVarBT u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [killVarBT]
  | add p q hp hq => simp only [killVarBT, eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p w ih =>
    simp only [killVarBT, eval₂_mul, eval₂_X] at ih ⊢
    rw [ih]
    by_cases hwu : w = u <;> by_cases hwv : w = v
    · subst hwu; subst hwv; simp
    · subst hwu; simp [hwv]
    · subst hwv; simp [hwu]
    · simp [hwu, hwv]

private theorem killVarBT_pderiv_comm_w2 (u v : Vertex 4) (huv : u ≠ v) (P : MvPolynomial (Vertex 4) K) :
    killVarBT u (pderiv v P) = pderiv v (killVarBT u P) := by
  ext m
  rw [coeff_killVarBT, coeff_pderiv, coeff_pderiv, coeff_killVarBT]
  have hval : (m + Finsupp.single v 1 : Vertex 4 →₀ ℕ) u = m u := by
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne huv, add_zero]
  rw [hval]
  split_ifs <;> simp

/-- **`botTopDisc` Transforms Covariantly Under `complementPoly` (`REV`):**
`botTopDisc (complementPoly P) = rename vertexComplement (botTopDisc P)`. -/
theorem botTopDisc_complementPoly (P : MvPolynomial (Vertex 4) K) :
    botTopDisc (complementPoly P) = rename vertexComplement (botTopDisc P) := by
  unfold botTopDisc complementPoly
  have h11 : botTopC11 (rename vertexComplement P) = rename vertexComplement (botTopC11 P) := by
    unfold botTopC11
    rw [pderiv_rename_vertexComplement, pderiv_rename_vertexComplement,
      vertexComplement_top4V_w2, vertexComplement_bot4V_w2, pderiv_comm_bt]
  have h00 : botTopC00 (rename vertexComplement P) = rename vertexComplement (botTopC00 P) := by
    unfold botTopC00
    rw [killVarBT_rename_vertexComplement, killVarBT_rename_vertexComplement,
      vertexComplement_top4V_w2, vertexComplement_bot4V_w2, killVarBT_comm_w2]
  have h10 : botTopC10 (rename vertexComplement P) = rename vertexComplement (botTopC01 P) := by
    unfold botTopC10 botTopC01
    rw [killVarBT_rename_vertexComplement, pderiv_rename_vertexComplement,
      vertexComplement_top4V_w2, vertexComplement_bot4V_w2,
      killVarBT_pderiv_comm_w2 bot4V top4V (by decide)]
  have h01 : botTopC01 (rename vertexComplement P) = rename vertexComplement (botTopC10 P) := by
    unfold botTopC01 botTopC10
    rw [pderiv_rename_vertexComplement, killVarBT_rename_vertexComplement,
      vertexComplement_top4V_w2, vertexComplement_bot4V_w2,
      killVarBT_pderiv_comm_w2 top4V bot4V (by decide)]
  rw [h11, h00, h10, h01, ← map_mul, ← map_mul, ← map_sub]
  congr 1; ring

private theorem midProf_rev_comp_vertexComplement (m : Fin 3 → K) (v : Vertex 4) :
    midProf (m ∘ Fin.rev) (vertexComplement v) = midProf m v := by
  unfold midProf
  have hw := weight_vertexComplement_w2 v
  have hle : weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  change (![0, m 2, m 1, m 0, 0] : Fin 5 → K) (weightFin5 (vertexComplement v)) =
    (![0, m 0, m 1, m 2, 0] : Fin 5 → K) (weightFin5 v)
  have hval : (weightFin5 (vertexComplement v)).val = 4 - (weightFin5 v).val := hw
  generalize hk : weightFin5 v = k at hval
  have hk' : weightFin5 (vertexComplement v) = ⟨4 - k.val, by omega⟩ := Fin.ext hval
  rw [hk']
  fin_cases k <;> rfl

theorem shiftPolyBT_vertexComplement (m : Fin 3 → K) (Q : MvPolynomial (Vertex 4) K) :
    shiftPolyBT (midProf (m ∘ Fin.rev)) (rename vertexComplement Q) =
      rename vertexComplement (shiftPolyBT (midProf m) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [shiftPolyBT]
  | add p q hp hq =>
    simp only [shiftPolyBT, map_add, eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [shiftPolyBT, map_mul, rename_X, eval₂_mul, eval₂_X, map_add, rename_C] at ih ⊢
    rw [ih, midProf_rev_comp_vertexComplement]

private theorem coeff_rename_vertexComplement' (Q : MvPolynomial (Vertex 4) K) (s : Vertex 4 →₀ ℕ) :
    (rename vertexComplement Q).coeff s = Q.coeff (s.mapDomain vertexComplement) := by
  classical
  have hmap_inv (t : Vertex 4 →₀ ℕ) :
      t.mapDomain vertexComplement = s ↔ t = s.mapDomain vertexComplement := by
    constructor
    · intro h
      have := congrArg (Finsupp.mapDomain vertexComplement) h
      rw [← Finsupp.mapDomain_comp, show vertexComplement ∘ vertexComplement = id from
        funext vertexComplement_involutive_w2, Finsupp.mapDomain_id] at this
      exact this
    · intro h
      rw [h, ← Finsupp.mapDomain_comp, show vertexComplement ∘ vertexComplement = id from
        funext vertexComplement_involutive_w2, Finsupp.mapDomain_id]
  conv_lhs => rw [Q.as_sum, map_sum, coeff_sum]
  have hterm (t : Vertex 4 →₀ ℕ) :
      (rename vertexComplement (monomial t (Q.coeff t))).coeff s =
        if t.mapDomain vertexComplement = s then Q.coeff t else 0 := by
    rw [rename_monomial, coeff_monomial]
  simp_rw [hterm]
  by_cases hmem : s.mapDomain vertexComplement ∈ Q.support
  · rw [Finset.sum_eq_single (s.mapDomain vertexComplement)]
    · exact ite_eq_left ((hmap_inv _).mpr rfl)
    · intro t _ hne; exact ite_eq_right (fun h ↦ hne ((hmap_inv t).mp h))
    · intro h; exact absurd hmem h
  · rw [show Q.coeff (s.mapDomain vertexComplement) = 0 from
      Classical.not_not.mp (by simpa [mem_support_iff] using hmem)]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    exact ite_eq_right (fun h ↦ hmem ((hmap_inv t).mp h ▸ ht))

theorem homogPartBT_rename_vertexComplement (d : ℕ) (Q : MvPolynomial (Vertex 4) K) :
    homogPartBT d (rename vertexComplement Q) = rename vertexComplement (homogPartBT d Q) := by
  ext s
  rw [coeff_homogPartBT, coeff_rename_vertexComplement', coeff_rename_vertexComplement',
    coeff_homogPartBT]
  have hsum : (s.mapDomain vertexComplement).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  rw [hsum]

/-! ## 2. Global Minimal Vanishing Order `globalMinOrderBT` & Layer-Sum Derivatives -/

theorem eval_midProf_botTopDisc_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (m : Fin 3 → K) :
    MvPolynomial.eval (midProf m) (botTopDisc P) = 0 := by
  let poly3 : MvPolynomial (Fin 3) K :=
    aeval (fun v : Vertex 4 ↦ (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (weightFin5 v))
      (botTopDisc P)
  have hpoly_eval (u : Fin 3 → K) : MvPolynomial.eval u poly3 = MvPolynomial.eval (midProf u) (botTopDisc P) := by
    dsimp only [poly3]
    induction botTopDisc P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, aeval_X, eval_X, ih]
      congr 1; unfold midProf
      generalize weightFin5 v = k
      fin_cases k <;> simp
  have hpoly0 : poly3 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun u hu ↦ ?_
    rw [hpoly_eval]
    let x : Fin 4 → K := ![0, u 0, u 1, u 2]
    have hmid : midTriple x = u := by funext i; fin_cases i <;> rfl
    have hαx : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0 := by rwa [hmid]
    have hagree : ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V → splitProfX P x v = midProf u v := fun v hb ht ↦ by
      rw [splitProfX_eq_midProf_of_ne P x hb ht, hmid]
    have hdeg := botTopDisc_deg_bot_top hMA
    have heq : MvPolynomial.eval (splitProfX P x) (botTopDisc P) = MvPolynomial.eval (midProf u) (botTopDisc P) := by
      have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg.1
        (f := splitProfX P x) (g := update (splitProfX P x) bot4V (midProf u bot4V))
        (fun v hv ↦ by rw [update_of_ne hv])
      have h2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg.2
        (f := update (splitProfX P x) bot4V (midProf u bot4V)) (g := midProf u)
        (fun v hv ↦ by
          by_cases hvb : v = bot4V
          · subst hvb; simp
          · rw [update_of_ne hvb, hagree v hvb hv])
      exact h1.trans h2
    rw [← heq]
    exact eval_botTopDisc_splitProfX hMA hΔ hαx
  rw [← hpoly_eval, hpoly0, map_zero]

theorem exists_globalMinOrderBT {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    ∃ d : ℕ, ∃ m : Fin 3 → K, homogPartBT d (shiftPolyBT (midProf m) (botTopDisc P)) ≠ 0 := by
  have h0 : shiftPolyBT (midProf (0 : Fin 3 → K)) (botTopDisc P) ≠ 0 :=
    shiftPolyBT_ne_zero _ (botTopDisc_ne_zero h)
  obtain ⟨d, hd⟩ := exists_homogPartBT_ne_zero h0
  exact ⟨d, 0, hd⟩

/-- Global minimal vanishing order of `botTopDisc P` along the middle-layer family `midProf m`. -/
def globalMinOrderBT {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) : ℕ :=
  open Classical in Nat.find (exists_globalMinOrderBT h)

theorem globalMinOrderBT_spec {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    ∃ m : Fin 3 → K, homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf m) (botTopDisc P)) ≠ 0 := by
  classical exact Nat.find_spec (exists_globalMinOrderBT h)

theorem homogPartBT_lt_globalMinOrderBT_eq_zero {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {k : ℕ} (hk : k < globalMinOrderBT h) (m : Fin 3 → K) :
    homogPartBT k (shiftPolyBT (midProf m) (botTopDisc P)) = 0 := by
  classical
  by_contra hne
  exact Nat.find_min (exists_globalMinOrderBT h) hk ⟨m, hne⟩

theorem globalMinOrderBT_pos [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) :
    1 ≤ globalMinOrderBT h := by
  by_contra hlt
  have h0 : globalMinOrderBT h = 0 := by omega
  obtain ⟨m, hm⟩ := globalMinOrderBT_spec h
  rw [h0] at hm
  apply hm
  ext s
  rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero]
  split_ifs with hs
  · have hs0 : s = 0 := by
      ext v
      have hle : s v ≤ s.sum (fun _ e ↦ e) := by
        by_cases hv : v ∈ s.support
        · exact Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _) hv
        · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
      exact Nat.eq_zero_of_le_zero (hle.trans_eq hs)
    subst hs0
    have hc0 : (shiftPolyBT (midProf m) (botTopDisc P)).coeff 0 =
        MvPolynomial.eval (0 : Vertex 4 → K) (shiftPolyBT (midProf m) (botTopDisc P)) := by
      have hgen (R : MvPolynomial (Vertex 4) K) : R.coeff 0 = MvPolynomial.eval (0 : Vertex 4 → K) R := by
        induction R using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq]
        | mul_X p v ih =>
          rw [map_mul, eval_X, Pi.zero_apply, mul_zero, coeff_mul_X', ite_eq_right (by simp)]
      exact hgen _
    rw [hc0, shiftPolyBT]
    have hev : MvPolynomial.eval (0 : Vertex 4 → K)
        (eval₂ C (fun v ↦ X v + C (midProf m v)) (botTopDisc P)) =
        MvPolynomial.eval (midProf m) (botTopDisc P) := by
      have hgen (R : MvPolynomial (Vertex 4) K) :
          MvPolynomial.eval (0 : Vertex 4 → K) (eval₂ C (fun v ↦ X v + C (midProf m v)) R) =
            MvPolynomial.eval (midProf m) R := by
        induction R using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
        | mul_X p v ih =>
          rw [eval₂_mul, eval₂_X, map_mul, ih, map_add, eval_X, eval_C, Pi.zero_apply, zero_add,
            map_mul, eval_X]
      exact hgen (botTopDisc P)
    rw [hev]
    exact eval_midProf_botTopDisc_eq_zero h.multiAffine hα hΔ m
  · rfl

theorem globalMinOrderBT_complementPoly {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hR : AllDegCandidate (complementPoly P)) :
    globalMinOrderBT hR = globalMinOrderBT h := by
  classical
  have hequiv (d : ℕ) :
      (∃ m : Fin 3 → K, homogPartBT d (shiftPolyBT (midProf m) (botTopDisc (complementPoly P))) ≠ 0) ↔
      (∃ m : Fin 3 → K, homogPartBT d (shiftPolyBT (midProf m) (botTopDisc P)) ≠ 0) := by
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m ∘ Fin.rev, fun h0 ↦ hm ?_⟩
      have hrev : (m ∘ Fin.rev) ∘ Fin.rev = m := by funext i; fin_cases i <;> rfl
      rw [botTopDisc_complementPoly, ← hrev, shiftPolyBT_vertexComplement,
        homogPartBT_rename_vertexComplement, h0, map_zero]
    · rintro ⟨m, hm⟩
      refine ⟨m ∘ Fin.rev, fun h0 ↦ hm ?_⟩
      rw [botTopDisc_complementPoly, shiftPolyBT_vertexComplement,
        homogPartBT_rename_vertexComplement] at h0
      exact MvPolynomial.rename_injective vertexComplement vertexComplement_injective_w2
        (h0.trans (map_zero _).symm)
  unfold globalMinOrderBT
  apply le_antisymm
  · exact Nat.find_min' _ ((hequiv _).mpr (Nat.find_spec (exists_globalMinOrderBT h)))
  · exact Nat.find_min' _ ((hequiv _).mp (Nat.find_spec (exists_globalMinOrderBT hR)))

/-- There exists a nonzero polynomial `D : MvPolynomial (Fin 3) K` on whose nonzero locus
`homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf m) (botTopDisc P)) ≠ 0`. -/
theorem exists_nonzero_poly_homogPartBT_globalMinOrder {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    ∃ D : MvPolynomial (Fin 3) K, D ≠ 0 ∧
      ∀ m : Fin 3 → K, MvPolynomial.eval m D ≠ 0 →
        homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf m) (botTopDisc P)) ≠ 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := globalMinOrderBT_spec h
  obtain ⟨mon, hmon⟩ := MvPolynomial.support_nonempty.mpr hm₀
  have hcoeff_ne : (homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf m₀) (botTopDisc P))).coeff mon ≠ 0 :=
    mem_support_iff.mp hmon
  rw [coeff_homogPartBT] at hcoeff_ne
  have hdeg : mon.sum (fun _ e ↦ e) = globalMinOrderBT h := by
    by_contra hne; exact hcoeff_ne (ite_eq_right hne)
  have hex_poly (Q : MvPolynomial (Vertex 4) K) :
      ∀ s : Vertex 4 →₀ ℕ, ∃ D : MvPolynomial (Fin 3) K,
        ∀ m : Fin 3 → K, (shiftPolyBT (midProf m) Q).coeff s = MvPolynomial.eval m D := by
    induction Q using MvPolynomial.induction_on with
    | C a =>
      intro s
      refine ⟨if s = 0 then C a else 0, fun m ↦ ?_⟩
      by_cases hs : s = 0
      · subst hs; simp [shiftPolyBT]
      · simp [shiftPolyBT, coeff_C, hs, Ne.symm hs]
    | add p q hp hq =>
      intro s
      obtain ⟨Dp, hDp⟩ := hp s; obtain ⟨Dq, hDq⟩ := hq s
      refine ⟨Dp + Dq, fun m ↦ ?_⟩
      rw [shiftPolyBT, eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
      exact congrArg₂ (· + ·) (hDp m) (hDq m)
    | mul_X p v ih =>
      intro s
      obtain ⟨D0, hD0⟩ := ih s
      let mv : MvPolynomial (Fin 3) K :=
        (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (weightFin5 v)
      have hmv (m : Fin 3 → K) : MvPolynomial.eval m mv = midProf m v := by
        dsimp only [mv]; unfold midProf
        generalize weightFin5 v = k; fin_cases k <;> simp
      by_cases hsv : v ∈ s.support
      · obtain ⟨D1, hD1⟩ := ih (s - Finsupp.single v 1)
        refine ⟨D1 + mv * D0, fun m ↦ ?_⟩
        rw [shiftPolyBT, eval₂_mul, eval₂_X, mul_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, coeff_mul_X', ite_eq_left hsv, mul_comm _ (C (midProf m v)),
          coeff_C_mul, map_add, map_mul, hmv m]
        exact congrArg₂ (· + ·) (hD1 m) (congrArg (midProf m v * ·) (hD0 m))
      · refine ⟨mv * D0, fun m ↦ ?_⟩
        rw [shiftPolyBT, eval₂_mul, eval₂_X, mul_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, coeff_mul_X', ite_eq_right hsv, zero_add, mul_comm _ (C (midProf m v)),
          coeff_C_mul, map_mul, hmv m]
        exact congrArg (midProf m v * ·) (hD0 m)
  obtain ⟨D, hD⟩ := hex_poly (botTopDisc P) mon
  refine ⟨D, fun h0 ↦ ?_, fun m hm hzero ↦ hm ?_⟩
  · rw [ite_eq_left hdeg, hD m₀, h0, map_zero] at hcoeff_ne; exact hcoeff_ne rfl
  · have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff mon) hzero
    rw [coeff_homogPartBT, ite_eq_left hdeg, hD m, AddMonoidAlgebra.coeff_zero] at hc
    exact hc

/-- **Universal Layer-Sum Derivative Identity for `homogPartBT (globalMinOrderBT h)`:**
for EVERY `j : Fin 3` (weight `j.val + 1 ∈ {1, 2, 3}`) and EVERY `m : Fin 3 → K`,
`∑ v with weight v = j.val + 1, pderiv v (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))) = 0`! -/
theorem homogPartBT_globalMinOrder_layer_deriv_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (j : Fin 3) (m : Fin 3 → K) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = j.val + 1),
      pderiv v (homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf m) (botTopDisc P))) = 0 := by
  classical
  let r := globalMinOrderBT h
  have hr : 1 ≤ r := globalMinOrderBT_pos h hα hΔ
  let Q := shiftPolyBT (midProf m) (botTopDisc P)
  let ej : Vertex 4 → K := fun v ↦ if weight v = j.val + 1 then 1 else 0
  -- For any `u : Vertex 4 → K` and `t : K`, define the formal curve `f_t(v) = C (t * ej v) + X * C (u v)`:
  -- Wait: simpler! Define `g_u(v) = C (u v) * T + C (ej v) * ...` — NO, even simpler:
  -- For fixed `t : K`, `shiftPolyBT (midProf (update m j (m j + t))) (botTopDisc P) = shiftPolyBT (fun v ↦ t * ej v) Q`!
  have hshift_upd (t : K) :
      shiftPolyBT (midProf (update m j (m j + t))) (botTopDisc P) =
        shiftPolyBT (fun v ↦ t * ej v) Q := by
    have hmid_eq (v : Vertex 4) : midProf (update m j (m j + t)) v = midProf m v + t * ej v := by
      unfold midProf
      dsimp only [ej]
      have hle : weight v ≤ 4 := Cube.CountingCompletion.weight_le v
      change (![0, update m j (m j + t) 0, update m j (m j + t) 1, update m j (m j + t) 2, 0] : Fin 5 → K)
          (weightFin5 v) =
        (![0, m 0, m 1, m 2, 0] : Fin 5 → K) (weightFin5 v) + t * if weight v = j.val + 1 then 1 else 0
      have hw : weight v = (weightFin5 v).val := rfl
      rw [hw]
      generalize weightFin5 v = k
      fin_cases j <;> fin_cases k <;> simp [update]
    dsimp only [Q]
    induction botTopDisc P using MvPolynomial.induction_on with
    | C a => simp [shiftPolyBT]
    | add p q hp hq => simp only [shiftPolyBT, eval₂_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p v ih =>
      simp only [shiftPolyBT, eval₂_mul, eval₂_X, eval₂_add, eval₂_C] at ih ⊢
      rw [ih, hmid_eq v, map_add]; ring
  -- Now for EVERY `u : Vertex 4 → K`, let `F(t) := coeff (r - 1)` of `eval₂ C (fun v ↦ C (t * ej v) + C (u v) * X) Q`!
  -- Wait: `eval₂ C (fun v ↦ C (t * ej v) + C (u v) * X) Q = eval₂ C (fun v ↦ C (u v) * X) (shiftPolyBT (t • ej) Q)`!
  -- And since `homogPartBT (r - 1) (shiftPolyBT (t • ej) Q) = 0` for ALL `t : K`, `F(t) = 0` for ALL `t : K`!
  -- On the other hand, compute `F(t)` as a polynomial in `t` via `PowerSeries.coeff 1` in `t`!
  -- Even cleaner: take `f : Vertex 4 → PowerSeries K := fun v ↦ C (u v) * ...` — NO,
  -- just prove directly at the monomial level for EVERY `s : Vertex 4 →₀ ℕ` with `s.sum = r - 1`:
  -- `(shiftPolyBT (fun v ↦ t * ej v) Q).coeff s = 0` for ALL `t : K`!
  have hcoeff_zero_all_t (s : Vertex 4 →₀ ℕ) (hs : s.sum (fun _ e ↦ e) = r - 1) (t : K) :
      (shiftPolyBT (fun v ↦ t * ej v) Q).coeff s = 0 := by
    rw [← hshift_upd t]
    have h0 := homogPartBT_lt_globalMinOrderBT_eq_zero h (k := r - 1) (by omega) (update m j (m j + t))
    have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) h0
    rw [coeff_homogPartBT, ite_eq_left hs, AddMonoidAlgebra.coeff_zero] at hc
    exact hc
  -- Now expand `shiftPolyBT (fun v ↦ Polynomial.C (ej v) * Polynomial.X) Q` (replacing `t` by `Polynomial.X`!):
  -- For any `R : MvPolynomial (Vertex 4) K`, `eval₂ (MvPolynomial.C.comp Polynomial.C) (fun v ↦ X v + C (Polynomial.C (ej v) * Polynomial.X)) R`:
  -- Actually even simpler: apply `MvPolynomial.funext`!
  refine MvPolynomial.funext fun u ↦ ?_
  rw [map_zero, map_sum]
  -- Define univariate polynomial `p(T) : Polynomial K` = coefficient of `s^{r-1}` in `Q(t * ej + s * u)`:
  -- Let `G : MvPolynomial (Fin 2) K` be `aeval (fun v ↦ C (ej v) * X 0 + C (u v) * X 1) Q`.
  -- Wait: for any `t : K`, `eval ![t, s]` of `G` is `eval (t • ej + s • u) Q = eval (s • u) (shiftPolyBT (t • ej) Q)`.
  -- Even simpler: compute `coeff (Finsupp.single 0 1 + Finsupp.single 1 (r - 1)) G` in TWO ways!!
  let G : MvPolynomial (Fin 2) K :=
    aeval (fun v : Vertex 4 ↦ C (ej v) * X (0 : Fin 2) + C (u v) * X (1 : Fin 2)) Q
  -- Way 1: for every `t : K`, the `X 1 ^ (r - 1)`-coefficient of `G(t, X 1)` is `0`!
  -- Define `q_poly : Polynomial K := aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0) (coeff ...)` ->
  -- Let's evaluate `G` at `![t, y]` as a polynomial in `y` for fixed `t`:
  have hG_coeff_zero : ∀ k : ℕ, G.coeff (Finsupp.single 0 k + Finsupp.single 1 (r - 1)) = 0 := by
    -- Define `P_coeff : Polynomial K := ∑ k ∈ ..., C (G.coeff (single 0 k + single 1 (r-1))) * X^k`:
    let polyT : Polynomial K :=
      ∑ d ∈ G.support.filter (fun d : Fin 2 →₀ ℕ ↦ d 1 = r - 1),
        Polynomial.C (G.coeff d) * Polynomial.X ^ (d 0)
    have hpolyT_eval (t : K) : polyT.eval t = 0 := by
      -- Compare with `coeff (r - 1)` of `y ↦ eval ![t, y] G`!
      let py : Polynomial K := aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.C t else Polynomial.X) G
      have hpy_eq : py = aeval (fun v : Vertex 4 ↦ Polynomial.C (u v) * Polynomial.X)
          (shiftPolyBT (fun v ↦ t * ej v) Q) := by
        have hgen (R : MvPolynomial (Vertex 4) K) :
            aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.C t else Polynomial.X)
              (aeval (fun v : Vertex 4 ↦ C (ej v) * X (0 : Fin 2) + C (u v) * X (1 : Fin 2)) R) =
            aeval (fun v : Vertex 4 ↦ Polynomial.C (u v) * Polynomial.X)
              (shiftPolyBT (fun v ↦ t * ej v) R) := by
          induction R using MvPolynomial.induction_on with
          | C a => simp [shiftPolyBT]
          | add a b ha hb => simp only [shiftPolyBT, eval₂_add, map_add] at ha hb ⊢; rw [ha, hb]
          | mul_X a v ih =>
            simp only [shiftPolyBT, eval₂_mul, eval₂_X, map_mul, aeval_X, map_add, aeval_C] at ih ⊢
            rw [ih, Polynomial.algebraMap_eq]
            simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
            ring
        exact hgen Q
      have hpy_coeff : py.coeff (r - 1) = 0 := by
        rw [hpy_eq]
        set R := shiftPolyBT (fun v ↦ t * ej v) Q
        conv_lhs => rw [R.as_sum, map_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [aeval_monomial, Polynomial.algebraMap_eq]
        have hprod : (s.prod fun v n ↦ (Polynomial.C (u v) * Polynomial.X) ^ n) =
            Polynomial.C (s.prod fun v n ↦ u v ^ n) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
          rw [Finsupp.prod, Finsupp.prod, Finsupp.sum]
          induction s.support using Finset.induction_on with
          | empty => simp
          | @insert a T ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
              mul_pow, ← map_pow, pow_add, map_mul]; ring
        rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hsum
        · rw [hcoeff_zero_all_t s hsum.symm t, zero_mul]
        · rfl
      have hpy_coeff2 : py.coeff (r - 1) = polyT.eval t := by
        dsimp only [py, polyT]
        conv_lhs => rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff]
        rw [Polynomial.eval_finsetSum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [aeval_monomial, Polynomial.algebraMap_eq]
        have h2 : (d.prod fun i n ↦ (if i = 0 then Polynomial.C t else Polynomial.X) ^ n) =
            Polynomial.C (t ^ d 0) * Polynomial.X ^ d 1 := by
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simp [map_pow]
        rw [h2, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases h1 : d 1 = r - 1
        · simp [h1]
        · simp [h1, Ne.symm h1]
      rw [← hpy_coeff2, hpy_coeff]
    have hpolyT0 : polyT = 0 := Polynomial.eq_zero_of_infinite_isRoot polyT
      (Set.infinite_univ.mono fun t _ ↦ by simpa [Polynomial.IsRoot] using hpolyT_eval t)
    intro k
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff k) hpolyT0
    rw [Polynomial.coeff_zero] at hc
    dsimp only [polyT] at hc
    rw [Polynomial.finsetSum_coeff] at hc
    let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (r - 1)
    by_cases hmem : d₀ ∈ G.support
    · have hfilt : d₀ ∈ G.support.filter (fun d : Fin 2 →₀ ℕ ↦ d 1 = r - 1) :=
        Finset.mem_filter.mpr ⟨hmem, by simp [d₀]⟩
      rw [Finset.sum_eq_single d₀] at hc
      · simpa [d₀, Polynomial.coeff_C_mul_X_pow] using hc
      · intro d hd hne
        have hd1 : d 1 = r - 1 := (Finset.mem_filter.mp hd).2
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with hk0
        · exfalso; apply hne; ext i; fin_cases i
          · simp [d₀, hk0]
          · simp [d₀, hd1]
        · rfl
      · intro hm; exact absurd hfilt hm
    · exact Classical.not_not.mp (by simpa [d₀, mem_support_iff] using hmem)
  -- Way 2: compute `G.coeff (Finsupp.single 0 1 + Finsupp.single 1 (r - 1))` directly as the layer-sum derivative!
  have hG_way2 : G.coeff (Finsupp.single 0 1 + Finsupp.single 1 (r - 1)) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = j.val + 1),
        MvPolynomial.eval u (pderiv v (homogPartBT r Q)) := by
    have hcoeff_gen (R : MvPolynomial (Vertex 4) K) :
        (aeval (fun v : Vertex 4 ↦ C (ej v) * X (0 : Fin 2) + C (u v) * X (1 : Fin 2)) R).coeff
          (Finsupp.single 0 1 + Finsupp.single 1 (r - 1)) =
        ∑ v : Vertex 4, ej v * MvPolynomial.eval u (pderiv v (homogPartBT r R)) := by
      -- Both sides are linear in `R`; check on a single monomial `monomial s c`!
      conv_lhs => rw [R.as_sum, map_sum, coeff_sum]
      have hhom_sum : homogPartBT r R = ∑ s ∈ R.support, homogPartBT r (monomial s (R.coeff s)) := by
        ext m; rw [coeff_homogPartBT, coeff_sum]
        have hterm (s : Vertex 4 →₀ ℕ) :
            (homogPartBT r (monomial s (R.coeff s))).coeff m =
              if m.sum (fun _ e ↦ e) = r then (monomial s (R.coeff s)).coeff m else 0 :=
          coeff_homogPartBT r _ m
        simp_rw [hterm]
        split_ifs with hmr
        · rw [← coeff_sum, ← R.as_sum]
        · simp
      rw [hhom_sum]
      simp only [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      -- Single monomial `monomial s c`!
      have hLHS :
          (aeval (fun v : Vertex 4 ↦ C (ej v) * X (0 : Fin 2) + C (u v) * X (1 : Fin 2))
            (monomial s (R.coeff s))).coeff (Finsupp.single 0 1 + Finsupp.single 1 (r - 1)) =
          if s.sum (fun _ e ↦ e) = r then
            R.coeff s * ∑ v ∈ s.support, (s v : K) * ej v *
              (u v ^ (s v - 1) * ∏ w ∈ s.support.erase v, u w ^ s w)
          else 0 := by
        rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
        -- Homogeneity of `s.prod (fun v n ↦ (C (ej v) * X 0 + C (u v) * X 1) ^ n)`: degree is `s.sum`!
        let P_s : MvPolynomial (Fin 2) K :=
          ∏ v ∈ s.support, (C (ej v) * X (0 : Fin 2) + C (u v) * X (1 : Fin 2)) ^ s v
        have hP_hom : P_s.IsHomogeneous (s.sum fun _ e ↦ e) := by
          dsimp only [P_s]; rw [Finsupp.sum]
          refine IsHomogeneous.prod s.support _ (fun v ↦ s v) fun v _ ↦ ?_
          have hlin : (C (ej v) * X (0 : Fin 2) + C (u v) * X (1 : Fin 2) : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
            (isHomogeneous_C _ _ |>.mul (isHomogeneous_X _ _)).add
              (isHomogeneous_C _ _ |>.mul (isHomogeneous_X _ _))
          simpa using hlin.pow (s v)
        have hd_tot : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) (r - 1)).sum (fun _ e ↦ e) = r := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
            Finsupp.sum_single_index rfl]; omega
        by_cases hsr : s.sum (fun _ e ↦ e) = r
        · rw [ite_eq_left hsr]
          -- Compute the `X 0 ^ 1 * X 1 ^ (r - 1)` coefficient of `P_s` by `pderiv 0` at `X 0 = 0, X 1 = 1`!
          have hc1 : P_s.coeff (Finsupp.single 0 1 + Finsupp.single 1 (r - 1)) =
              MvPolynomial.eval ![0, 1] (pderiv (0 : Fin 2) P_s) := by
            -- Since `P_s` is homogeneous of degree `r`, `pderiv 0 P_s` is homogeneous of degree `r - 1`,
            -- so evaluating at `![0, 1]` picks out the unique monomial `single 1 (r - 1)`!
            have hp_hom : (pderiv (0 : Fin 2) P_s).IsHomogeneous (r - 1) := by
              intro m hm
              rw [coeff_pderiv] at hm
              have hne : P_s.coeff (m + Finsupp.single 0 1) ≠ 0 := left_ne_zero_of_mul hm
              have hdegm := hP_hom hne
              have hw_eq (d : Fin 2 →₀ ℕ) : (Finsupp.weight 1) d = d.sum (fun _ e ↦ e) := by
                rw [Finsupp.weight_apply]
                exact Finsupp.sum_congr fun _ _ ↦ by simp
              rw [hw_eq] at hdegm ⊢
              rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hdegm
              omega
            rw [eval_eq']
            rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) (r - 1))]
            · rw [coeff_pderiv, add_comm, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                Fin.prod_univ_two]
              simp
            · intro m hm hne
              by_cases hm0 : m 0 = 0
              · exfalso; apply hne
                have hdegm := hp_hom (mem_support_iff.mp hm)
                have hw_eq : (Finsupp.weight 1) m = m.sum (fun _ e ↦ e) := by
                  rw [Finsupp.weight_apply]
                  exact Finsupp.sum_congr fun _ _ ↦ by simp
                rw [hw_eq, Finsupp.sum_of_support_subset _ (Finset.subset_univ m.support) _ (fun _ _ ↦ rfl),
                  Fin.sum_univ_two, hm0, zero_add] at hdegm
                ext i; fin_cases i
                · simp [hm0]
                · simp [hdegm]
              · rw [Fin.prod_univ_two]
                simp [zero_pow hm0]
            · intro hnot
              have h0 : (pderiv (0 : Fin 2) P_s).coeff (Finsupp.single 1 (r - 1)) = 0 :=
                Classical.not_not.mp (by simpa [mem_support_iff] using hnot)
              rw [h0, zero_mul]
          show R.coeff s * P_s.coeff _ = _
          rw [hc1]; congr 1
          dsimp only [P_s]
          have hderiv_prod (T : Finset (Vertex 4)) :
              MvPolynomial.eval ![0, 1]
                (pderiv (0 : Fin 2) (∏ v ∈ T, (C (ej v) * X (0 : Fin 2) + C (u v) * X (1 : Fin 2)) ^ s v)) =
              ∑ v ∈ T, (s v : K) * ej v * (u v ^ (s v - 1) * ∏ w ∈ T.erase v, u w ^ s w) := by
            induction T using Finset.induction_on with
            | empty => simp
            | @insert a T ha ih =>
              rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
                map_add, map_mul, map_mul, ih]
              have hpa : MvPolynomial.eval ![0, 1]
                  (pderiv (0 : Fin 2) ((C (ej a) * X (0 : Fin 2) + C (u a) * X (1 : Fin 2)) ^ s a)) =
                  (s a : K) * ej a * u a ^ (s a - 1) := by
                rw [Derivation.leibniz_pow]
                simp [map_add, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_pow]
                ring
              have hea : MvPolynomial.eval ![0, 1]
                  ((C (ej a) * X (0 : Fin 2) + C (u a) * X (1 : Fin 2)) ^ s a) = u a ^ s a := by
                simp [map_pow]
              have hprodT : MvPolynomial.eval ![0, 1]
                  (∏ w ∈ T, (C (ej w) * X (0 : Fin 2) + C (u w) * X (1 : Fin 2)) ^ s w) =
                  ∏ w ∈ T, u w ^ s w := by
                rw [map_prod]
                refine Finset.prod_congr rfl fun w _ ↦ by simp [map_pow]
              rw [hpa, hea, hprodT, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_comm]
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun v hv ↦ ?_
                have hva : v ≠ a := fun h ↦ ha (h ▸ hv)
                have hnot : a ∉ T.erase v := fun h ↦ ha (Finset.mem_of_mem_erase h)
                rw [Finset.erase_insert_of_ne hva.symm, Finset.prod_insert hnot]; ring
          exact hderiv_prod s.support
        · rw [ite_eq_right hsr]
          have h0 : P_s.coeff (Finsupp.single 0 1 + Finsupp.single 1 (r - 1)) = 0 := by
            by_contra hne
            have hdegm := hP_hom hne
            have hw_eq : (Finsupp.weight 1) (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) (r - 1)) =
                (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) (r - 1)).sum (fun _ e ↦ e) := by
              rw [Finsupp.weight_apply]
              exact Finsupp.sum_congr fun _ _ ↦ by simp
            rw [hw_eq, hd_tot] at hdegm; exact hsr hdegm.symm
          show R.coeff s * P_s.coeff _ = 0
          rw [h0, mul_zero]
      rw [hLHS]
      by_cases hsr : s.sum (fun _ e ↦ e) = r
      · rw [ite_eq_left hsr]
        have hhom_m : homogPartBT r (monomial s (R.coeff s)) = monomial s (R.coeff s) := by
          ext m; rw [coeff_homogPartBT, coeff_monomial]
          by_cases hms : s = m
          · subst hms; rw [ite_eq_left rfl, ite_eq_left hsr]
          · rw [ite_eq_right hms]; split_ifs <;> rfl
        rw [hhom_m, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ s.support)]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [pderiv_monomial, eval_monomial]
          have hprod : ((s - Finsupp.single v 1).prod fun w n ↦ u w ^ n) =
              u v ^ (s v - 1) * ∏ w ∈ s.support.erase v, u w ^ s w := by
            have hsub_supp : (s - Finsupp.single v 1).support ⊆ s.support := fun w hw ↦ by
              have hne := Finsupp.mem_support_iff.mp hw
              rw [Finsupp.tsub_apply] at hne
              exact Finsupp.mem_support_iff.mpr (by omega)
            rw [Finsupp.prod_of_support_subset _ hsub_supp _ (fun _ _ ↦ pow_zero _),
              ← Finset.mul_prod_erase _ _ hv]
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
            congr 1
            refine Finset.prod_congr rfl fun w hw ↦ ?_
            rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hw), Nat.sub_zero]
          rw [hprod]; ring
        · intro v _ hv
          rw [pderiv_monomial, Finsupp.notMem_support_iff.mp hv, Nat.cast_zero, mul_zero,
            map_zero, map_zero, mul_zero]
      · rw [ite_eq_right hsr]
        have hhom_m : homogPartBT r (monomial s (R.coeff s)) = 0 := by
          ext m; rw [coeff_homogPartBT, coeff_monomial, AddMonoidAlgebra.coeff_zero]
          split_ifs with h1 h2
          · exfalso; exact hsr (h2.symm ▸ h1)
          · rfl
          · rfl
        rw [hhom_m]
        simp
    rw [hcoeff_gen Q, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [ej]; split_ifs <;> simp
  rw [← hG_way2]
  exact hG_coeff_zero 1

/-! ## 3. Exact `s → ∞` Pole Identity at Split-Regular `x` (`botTopDisc_sum_eq_of_splitReg`) -/

/-- Exact order-`r` pole formula for `genUpBSer` at `c = x5Val P x` (split-regular `Y`). -/
theorem coeff_genUpBSer_xShift0_le_r_split [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    {r : ℕ} (hr : 1 ≤ r)
    (hvan : ∀ k < r, homogPartBT k (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    {s : K} (hs : s ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (i : Fin 5) :
    let D_r := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
    let gY : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfY P x) (pderiv v P)
    let u_low (j : Fin 5) : Vertex 4 → K := fun v ↦
      if hv : v ≠ top4V then PowerSeries.coeff 1 (u ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) else 0
    (∀ n < r, PowerSeries.coeff n (genUpBSer P (xShift0 P x s) u i (x5Val P x)) =
      PowerSeries.coeff n (infUpBSer P x u i (x5Val P x))) ∧
    PowerSeries.coeff r (genUpBSer P (xShift0 P x s) u i (x5Val P x)) =
      PowerSeries.coeff r (infUpBSer P x u i (x5Val P x)) -
        s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
          ∑ q : Fin 4, gY (lagW3 q) * MvPolynomial.eval (u_low (i.succAbove q)) D_r := by
  intro D_r gY u_low
  let f := genUpSer P (xShift0 P x s) u i (x5Val P x)
  let g := infUpSer P x u i (x5Val P x)
  have hwt_true : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
  have hfg_lt (v : Vertex 4) (n : ℕ) (hn : n < r) :
      PowerSeries.coeff n (f v) = PowerSeries.coeff n (g v) := by
    dsimp only [f, g, genUpSer, infUpSer]
    split_ifs with hlt4 heq4
    · have hne0 : weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by rw [hwt_true i v]; omega
      rw [oneStepBg5_xShift0_eq P x s ⟨Fin.insertNth i true v, hlt4⟩ hne0]
    · exact (coeff_genLowerZ_xShift0_le_r hMA hα hvan hs hu0 _).1 n hn
    · rfl
  have hfg_r (v : Vertex 4) :
      PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v) =
        if hw : weight v = 3 then
          -(s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
            MvPolynomial.eval (u_low (missCoord (Fin.insertNth i true v))) D_r)
        else 0 := by
    dsimp only [f, g, genUpSer, infUpSer]
    have hwt := hwt_true i v
    by_cases hw3 : weight v = 3
    · have hlt4 : ¬ weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
      have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
      rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4, dite_eq_left hw3]
      have hcr := (coeff_genLowerZ_xShift0_le_r hMA hα hvan hs hu0 (missCoord (Fin.insertNth i true v))).2
      linear_combination hcr
    · rw [dite_eq_right hw3]
      have hle4 : weight v ≤ 4 := Cube.CountingCompletion.weight_le v
      by_cases hlt4 : weight (Fin.insertNth i true v : Vertex 5) < 4
      · have hne0 : weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by omega
        rw [dite_eq_left hlt4, dite_eq_left hlt4,
          oneStepBg5_xShift0_eq P x s ⟨Fin.insertNth i true v, hlt4⟩ hne0, sub_self]
      · have heq4 : weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by omega
        rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_right heq4, ite_eq_right heq4, sub_self]
  have hg0 : (fun w ↦ PowerSeries.coeff 0 (g w)) = splitProfY P x := by
    funext w
    dsimp only [g, infUpSer]
    have hwt := hwt_true i w
    rw [congrFun (splitProfY_eq_weightFin5 P x) w]
    split_ifs with hlt4 heq4
    · rw [map_add, PowerSeries.coeff_zero_C, hu0, add_zero, oneStepBg5]
      have hwlt3 : weight w < 3 := by omega
      interval_cases hw : weight w
      · have h1' : (⟨weight (Fin.insertNth i true w : Vertex 5), by omega⟩ : Fin 5) = 1 := Fin.ext (by simp [hwt])
        have h2' : weightFin5 w = 0 := Fin.ext hw
        rw [h1', h2']; rfl
      · have h1' : (⟨weight (Fin.insertNth i true w : Vertex 5), by omega⟩ : Fin 5) = 2 := Fin.ext (by simp [hwt])
        have h2' : weightFin5 w = 1 := Fin.ext hw
        rw [h1', h2']; rfl
      · have h1' : (⟨weight (Fin.insertNth i true w : Vertex 5), by omega⟩ : Fin 5) = 3 := Fin.ext (by simp [hwt])
        have h2' : weightFin5 w = 2 := Fin.ext hw
        rw [h1', h2']; rfl
    · rw [coeff_zero_infLowerZ hMA hΔ hα hu0]
      have hw3 : weightFin5 w = 3 := Fin.ext (show weight w = 3 by omega)
      rw [hw3]; rfl
    · rw [PowerSeries.coeff_zero_C]
      have hle4 : weight w ≤ 4 := Cube.CountingCompletion.weight_le w
      have hw4 : weightFin5 w = 4 := Fin.ext (show weight w = 4 by omega)
      rw [hw4]; rfl
  obtain ⟨hB_lt, hB_r⟩ := coeff_eval₂_PS_diff_le_r P hr hfg_lt
  constructor
  · exact hB_lt
  · rw [hg0] at hB_r
    have hmiss_all : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
    have hsum_w3 :
        (∑ v : Vertex 4, gY v * (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v))) =
        -(s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
          ∑ q : Fin 4, gY (lagW3 q) * MvPolynomial.eval (u_low (i.succAbove q)) D_r) := by
      have hfilt : (∑ v : Vertex 4, gY v * (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v))) =
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 3),
            gY v * (-(s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
              MvPolynomial.eval (u_low (missCoord (Fin.insertNth i true v))) D_r)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hfg_r v]; split_ifs <;> simp
      rw [hfilt]
      have hset : Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 3) =
          Finset.image lagW3 Finset.univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        revert v; decide
      have hinj : Function.Injective lagW3 := by decide
      rw [hset, Finset.sum_image (fun a _ b _ hab ↦ hinj hab), Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hmiss_all i q]; ring
    change PowerSeries.coeff r (eval₂ PowerSeries.C f P) =
      PowerSeries.coeff r (eval₂ PowerSeries.C g P) - _
    linear_combination hB_r + hsum_w3

/-- **Master `s → ∞` Leading-Pole Identity for Split-Regular `x` (`d ≤ 16`, `CharZero K`):**
for EVERY `AllDegCandidate P` with `allDegDisc P = 0`, at EVERY split-regular `x : Fin 4 → K`,
setting `r := globalMinOrderBT h` and `D_r := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))`:
`∑ q : Fin 4, GY[lagW3 q] * D_r(u_low (i.succAbove q))` is INDEPENDENT of `i : Fin 5` for ALL `u₁`! -/
theorem botTopDisc_sum_eq_of_splitReg [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hα_ne : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular P x)
    (u₁ : Cube.InitialVertex 4 → K) (i l : Fin 5) :
    let D_r := homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
    let u_low (j : Fin 5) : Vertex 4 → K := fun v ↦
      if hv : v ≠ top4V then u₁ ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0
    (∑ q : Fin 4, MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 q) P) *
      MvPolynomial.eval (u_low (i.succAbove q)) D_r) =
    (∑ q : Fin 4, MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 q) P) *
      MvPolynomial.eval (u_low (l.succAbove q)) D_r) := by
  intro D_r u_low
  let r := globalMinOrderBT h
  have hr : 1 ≤ r := globalMinOrderBT_pos h hα_ne hΔ
  have hvan : ∀ k < r, homogPartBT k (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0 :=
    fun k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero h hk (midTriple x)
  let u : Cube.InitialVertex 4 → PowerSeries K := fun M ↦ PowerSeries.C (u₁ M) * PowerSeries.X
  have hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0 := fun M ↦ by simp [u]
  have hu1 : ∀ M, PowerSeries.coeff 1 (u M) = u₁ M := fun M ↦ by simp [u]
  have hu_low_eq (j : Fin 5) :
      (fun v : Vertex 4 ↦ if hv : v ≠ top4V then
        PowerSeries.coeff 1 (u ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) else 0) = u_low j := by
    funext v; dsimp only [u_low]; split_ifs <;> simp [hu1]
  -- Compute `coeff 0 (infUpBSer)` = 0 and `coeff 0 (infUpASer)` = `A_Y ≠ 0`!
  have hB0 (f : Fin 5) : PowerSeries.coeff 0 (infUpBSer P x u f (x5Val P x)) = 0 := by
    unfold infUpBSer
    rw [coeff_zero_eval₂_PS_bt]
    have h0 : (fun w ↦ PowerSeries.coeff 0 (infUpSer P x u f (x5Val P x) w)) = splitProfY P x := by
      funext w
      dsimp only [infUpSer]
      rw [congrFun (splitProfY_eq_weightFin5 P x) w]
      have hwt : weight (Fin.insertNth f true w : Vertex 5) = weight w + 1 := weight_insertNth_true_w2 f w
      split_ifs with hlt4 heq4
      · rw [map_add, PowerSeries.coeff_zero_C, hu0, add_zero, oneStepBg5]
        have hwlt3 : weight w < 3 := by omega
        interval_cases hw : weight w
        · have h1' : (⟨weight (Fin.insertNth f true w : Vertex 5), by omega⟩ : Fin 5) = 1 := Fin.ext (by simp [hwt])
          have h2' : weightFin5 w = 0 := Fin.ext hw
          rw [h1', h2']; rfl
        · have h1' : (⟨weight (Fin.insertNth f true w : Vertex 5), by omega⟩ : Fin 5) = 2 := Fin.ext (by simp [hwt])
          have h2' : weightFin5 w = 1 := Fin.ext hw
          rw [h1', h2']; rfl
        · have h1' : (⟨weight (Fin.insertNth f true w : Vertex 5), by omega⟩ : Fin 5) = 3 := Fin.ext (by simp [hwt])
          have h2' : weightFin5 w = 2 := Fin.ext hw
          rw [h1', h2']; rfl
      · rw [coeff_zero_infLowerZ h.multiAffine hΔ hsr.1 hu0]
        have hw3 : weightFin5 w = 3 := Fin.ext (show weight w = 3 by omega)
        rw [hw3]; rfl
      · rw [PowerSeries.coeff_zero_C]
        have hle4 : weight w ≤ 4 := Cube.CountingCompletion.weight_le w
        have hw4 : weightFin5 w = 4 := Fin.ext (show weight w = 4 by omega)
        rw [hw4]; rfl
    rw [h0]
    exact eval_splitProfY_eq_zero h.multiAffine hΔ hsr.2.1
  have hA0 (f : Fin 5) : PowerSeries.coeff 0 (infUpASer P x u f) = MvPolynomial.eval (shift4Val P x) (allDegA P) := by
    unfold infUpASer
    rw [coeff_zero_eval₂_PS_bt]
    have h0 : (fun w ↦ PowerSeries.coeff 0 (infUpSer P x u f 0 w)) = oneStepProfY P x 0 := by
      funext w
      dsimp only [infUpSer]
      rw [congrFun (oneStepProfY_eq_weightFin5_bt P x 0) w]
      have hwt : weight (Fin.insertNth f true w : Vertex 5) = weight w + 1 := weight_insertNth_true_w2 f w
      split_ifs with hlt4 heq4
      · rw [map_add, PowerSeries.coeff_zero_C, hu0, add_zero, oneStepBg5]
        have hwlt3 : weight w < 3 := by omega
        interval_cases hw : weight w
        · have h1' : (⟨weight (Fin.insertNth f true w : Vertex 5), by omega⟩ : Fin 5) = 1 := Fin.ext (by simp [hwt])
          have h2' : weightFin5 w = 0 := Fin.ext hw
          rw [h1', h2']; rfl
        · have h1' : (⟨weight (Fin.insertNth f true w : Vertex 5), by omega⟩ : Fin 5) = 2 := Fin.ext (by simp [hwt])
          have h2' : weightFin5 w = 1 := Fin.ext hw
          rw [h1', h2']; rfl
        · have h1' : (⟨weight (Fin.insertNth f true w : Vertex 5), by omega⟩ : Fin 5) = 3 := Fin.ext (by simp [hwt])
          have h2' : weightFin5 w = 2 := Fin.ext hw
          rw [h1', h2']; rfl
      · rw [coeff_zero_infLowerZ h.multiAffine hΔ hsr.1 hu0]
        have hw3 : weightFin5 w = 3 := Fin.ext (show weight w = 3 by omega)
        rw [hw3]; rfl
      · rw [PowerSeries.coeff_zero_C]
        have hle4 : weight w ≤ 4 := Cube.CountingCompletion.weight_le w
        have hw4 : weightFin5 w = 4 := Fin.ext (show weight w = 4 by omega)
        rw [hw4]; rfl
    rw [h0, eval_pderiv_top4V_oneStepProfY h.multiAffine]
  -- Extract `coeff r` of the cross identity at any `s ≠ 0`:
  let S_i : K := ∑ q : Fin 4, MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 q) P) *
    MvPolynomial.eval (u_low (i.succAbove q)) D_r
  let S_l : K := ∑ q : Fin 4, MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 q) P) *
    MvPolynomial.eval (u_low (l.succAbove q)) D_r
  let C_inf : K :=
    PowerSeries.coeff r (infUpBSer P x u i (x5Val P x) * infUpASer P x u l) -
    PowerSeries.coeff r (infUpBSer P x u l (x5Val P x) * infUpASer P x u i)
  have hcross_s (s : K) (hs : s ≠ 0) :
      C_inf - s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
        MvPolynomial.eval (shift4Val P x) (allDegA P) * (S_i - S_l) = 0 := by
    have hAs : MvPolynomial.eval (xShift0 P x s) (allDegA P) ≠ 0 := by
      rw [eval_allDegA_xShift0 P hsr.1 s]; exact mul_ne_zero hsr.1 hs
    have hcr := congrArg (PowerSeries.coeff r)
      (allDeg_oneStep_general_series_cross_eq h.multiAffine h.consistent hAs u hu0 i l (x5Val P x))
    have hmul_r (a b : Fin 5) :
        PowerSeries.coeff r (genUpBSer P (xShift0 P x s) u a (x5Val P x) * genUpASer P (xShift0 P x s) u b) =
        PowerSeries.coeff r (infUpBSer P x u a (x5Val P x) * infUpASer P x u b) -
          s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
            MvPolynomial.eval (shift4Val P x) (allDegA P) *
            (∑ q : Fin 4, MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 q) P) *
              MvPolynomial.eval (u_low (a.succAbove q)) D_r) := by
      have hBa := coeff_genUpBSer_xShift0_le_r_split h.multiAffine hΔ hsr.1 hr hvan hs hu0 a
      have hAb := coeff_genUpASer_xShift0_le_r h.multiAffine hΔ hsr.1 hr hvan hs hu0 b
      simp only [hu_low_eq] at hBa
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hmem1 : (r, 0) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (add_zero r)
      have hmem2 : (0, r) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (zero_add r)
      have hne12 : (0, r) ≠ (r, 0) := fun h' ↦ by have := congrArg Prod.fst h'; dsimp at this; omega
      rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12, hmem2⟩),
        ← Finset.add_sum_erase (f := fun p : ℕ × ℕ ↦ PowerSeries.coeff p.1 (infUpBSer P x u a (x5Val P x)) *
          PowerSeries.coeff p.2 (infUpASer P x u b)) _ hmem1,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12, hmem2⟩)]
      have hmid :
          ∑ p ∈ ((Finset.antidiagonal r).erase (r, 0)).erase (0, r),
            PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x s) u a (x5Val P x)) *
            PowerSeries.coeff p.2 (genUpASer P (xShift0 P x s) u b) =
          ∑ p ∈ ((Finset.antidiagonal r).erase (r, 0)).erase (0, r),
            PowerSeries.coeff p.1 (infUpBSer P x u a (x5Val P x)) *
            PowerSeries.coeff p.2 (infUpASer P x u b) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp2 := Finset.ne_of_mem_erase hp
        have hp1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
        have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        rcases p with ⟨p1, p2⟩
        simp only [ne_eq, Prod.mk.injEq, not_and] at hp1 hp2
        rw [hBa.1 p1 (by omega), hAb.1 p2 (by omega)]
      dsimp only
      rw [hmid, hBa.1 0 (by omega), hB0 a, zero_mul, zero_add,
        hAb.1 0 (by omega), hA0 b, hBa.2]
      ring
    rw [hmul_r i l, hmul_r l i] at hcr
    dsimp only [C_inf, S_i, S_l]
    linear_combination hcr
  have h1 := hcross_s 1 one_ne_zero
  have h2 := hcross_s 2 (by norm_num)
  have hdiff : ((1 : K)⁻¹ - (2 : K)⁻¹) *
      (((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
        MvPolynomial.eval (shift4Val P x) (allDegA P)) * (S_i - S_l) = 0 := by
    linear_combination h2 - h1
  have hhalf_ne : ((1 : K)⁻¹ - (2 : K)⁻¹) ≠ 0 := by norm_num
  have hfac_ne : ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
      MvPolynomial.eval (shift4Val P x) (allDegA P) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hsr.1)) hsr.2.2.2
  have hsub0 : S_i - S_l = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hhalf_ne hfac_ne)
  exact sub_eq_zero.mp hsub0

/-! ## 4. Support Classification for `|N| = 2` and `|N| = 1`, and Instant `REV` Exclusions -/

/-- **8-Line Adjacent Lower-Face Annihilation:**
if `Δ : MvPolynomial (Vertex 4) K` has `Δ.degreeOf top4V = 0` and
`eval (u_low n.castSucc) Δ = eval (u_low n.succ) Δ` for all `u₁ : InitialVertex 4 → K`,
then `Δ.degreeOf v = 0` for EVERY `v : Vertex 4` with `v n = true`! -/
theorem degreeOf_eq_zero_of_lower_adj_eq [Infinite K]
    {Δ : MvPolynomial (Vertex 4) K} (htop : Δ.degreeOf top4V = 0) (n : Fin 4)
    (heq : ∀ u₁ : Cube.InitialVertex 4 → K,
      MvPolynomial.eval (fun v : Vertex 4 ↦
        if hv : v ≠ top4V then u₁ ⟨Fin.insertNth n.castSucc false v, lower4_of_ne_top n.castSucc hv⟩ else 0) Δ =
      MvPolynomial.eval (fun v : Vertex 4 ↦
        if hv : v ≠ top4V then u₁ ⟨Fin.insertNth n.succ false v, lower4_of_ne_top n.succ hv⟩ else 0) Δ) :
    ∀ v : Vertex 4, v n = true → Δ.degreeOf v = 0 := by
  let proj : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval (fun v : Vertex 4 ↦ if v n = false then X v else 0)
  have hproj_eq : Δ = proj Δ := by
    refine MvPolynomial.funext fun f ↦ ?_
    let u₁ : Cube.InitialVertex 4 → K := fun M ↦
      if M.val n.castSucc = false then f (Fin.removeNth n.castSucc M.val) else 0
    have h1 := heq u₁
    have hL : (fun v : Vertex 4 ↦
        if hv : v ≠ top4V then u₁ ⟨Fin.insertNth n.castSucc false v, lower4_of_ne_top n.castSucc hv⟩ else 0) =
        update f top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp
      · rw [dite_eq_left hv, update_of_ne hv]
        dsimp only [u₁]
        simp
    have hR : (fun v : Vertex 4 ↦
        if hv : v ≠ top4V then u₁ ⟨Fin.insertNth n.succ false v, lower4_of_ne_top n.succ hv⟩ else 0) =
        fun v : Vertex 4 ↦ if v n = false then f v else 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [top4V]
      · rw [dite_eq_left hv]
        dsimp only [u₁]
        cases hvn : v n
        · obtain ⟨h0, hrem⟩ := hins_false_cast_w2 n v hvn
          simp [h0, hrem]
        · have h1' := hins_true_cast_w2 n v hvn
          simp [h1']
    rw [hL, hR] at h1
    have hf_upd : MvPolynomial.eval f Δ = MvPolynomial.eval (update f top4V 0) Δ :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) htop (fun v hv ↦ by rw [update_of_ne hv])
    have hproj_ev : MvPolynomial.eval f (proj Δ) =
        MvPolynomial.eval (fun v : Vertex 4 ↦ if v n = false then f v else 0) Δ := by
      have hgen (R : MvPolynomial (Vertex 4) K) : MvPolynomial.eval f (proj R) =
          MvPolynomial.eval (fun v : Vertex 4 ↦ if v n = false then f v else 0) R := by
        dsimp only [proj]
        induction R using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
        | mul_X p v ih =>
          simp only [map_mul, aeval_X, eval_X] at ih ⊢
          rw [ih]
          split_ifs <;> simp
      exact hgen Δ
    rw [hf_upd, h1, ← hproj_ev]
  intro v hvn
  rw [hproj_eq]
  have hdeg_proj (R : MvPolynomial (Vertex 4) K) : (proj R).degreeOf v = 0 := by
    induction R using MvPolynomial.induction_on with
    | C a => simp [proj]
    | add p q hp hq =>
      rw [map_add]
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le (le_of_eq hp) (le_of_eq hq)))
    | mul_X p w ih =>
      rw [map_mul]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans ?_)
      rw [ih, zero_add]
      dsimp only [proj]; rw [aeval_X]
      split_ifs with hwn
      · have hne : v ≠ w := fun h ↦ by rw [← h, hvn] at hwn; exact Bool.noConfusion hwn
        rw [degreeOf_X, ite_eq_right hne]
      · simp
  exact hdeg_proj Δ

/-- **Universal `|N| = 2` Weight-1 Support Theorem (`d ≤ 16`, `CharZero K`, ZERO orbit splits!):**
for ANY `AllDegCandidate P` with `allDegDisc P = 0`, `splitRegPoly P ≠ 0`, and `N(P) = {n₀, n₁}`:
at EVERY split-regular `x` with `GY[lagW3 n₀] ≠ 0 ∧ GY[lagW3 n₁] ≠ 0`,
`D_r := homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))`
satisfies `D_r.degreeOf v = 0` for EVERY `v : Vertex 4` with **`weight v ≠ 1`**! -/
theorem botTopDisc_degreeOf_eq_zero_of_N2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hα_ne : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hreg : splitRegPoly P ≠ 0)
    {n₀ n₁ : Fin 4} (hlt : n₀ < n₁)
    (hother : ∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY P (lagW3 n) = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular P x)
    (hgn0 : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₀) P) ≠ 0)
    (hgn1 : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₁) P) ≠ 0) :
    let D_r := homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
    ∀ v : Vertex 4, weight v ≠ 1 → D_r.degreeOf v = 0 := by
  intro D_r
  have hdeg_bt := botTopDisc_deg_bot_top h.multiAffine
  have hD_bot : D_r.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le _ bot4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ hdeg_bt.1))
  have hD_top : D_r.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le _ top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ hdeg_bt.2))
  have hother_ev (n : Fin 4) (h0 : n ≠ n₀) (h1 : n ≠ n₁) :
      MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n) P) = 0 :=
    (clearedGradY_eq_zero_iff_eval_split hreg (lagW3 n)).mp (hother n h0 h1) x hsr
  -- Helper: for `n ∈ {n₀, n₁}`, comparing `i = n.castSucc` and `l = n.succ` kills `v n = true`!
  have hkill_bit (n n' : Fin 4) (hne : n ≠ n')
      (hgn : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n) P) ≠ 0)
      (hrest : ∀ q : Fin 4, q ≠ n → q ≠ n' → MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 q) P) = 0) :
      ∀ v : Vertex 4, v n = true → D_r.degreeOf v = 0 := by
    refine degreeOf_eq_zero_of_lower_adj_eq hD_top n fun u₁ ↦ ?_
    have heq := botTopDisc_sum_eq_of_splitReg h hα_ne hΔ hsr u₁ n.castSucc n.succ
    dsimp only at heq
    have hsucc_same : n.castSucc.succAbove n' = n.succ.succAbove n' := succAbove_cast_eq_succ_w2 n n' hne
    have hsucc_cast : n.castSucc.succAbove n = n.succ := succAbove_cast_self_w2 n
    have hsucc_succ : n.succ.succAbove n = n.castSucc := succAbove_succ_self_w2 n
    -- Clean 2-term sum reduction:
    have hred (f : Fin 5) :
        (∑ q : Fin 4, MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 q) P) *
          MvPolynomial.eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth (f.succAbove q) false v, lower4_of_ne_top (f.succAbove q) hv⟩ else 0) D_r) =
        MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n) P) *
          MvPolynomial.eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth (f.succAbove n) false v, lower4_of_ne_top (f.succAbove n) hv⟩ else 0) D_r +
        MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n') P) *
          MvPolynomial.eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth (f.succAbove n') false v, lower4_of_ne_top (f.succAbove n') hv⟩ else 0) D_r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ n'⟩)]
      have h0 : ∑ q ∈ (Finset.univ.erase n).erase n',
          MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 q) P) *
            MvPolynomial.eval (fun v : Vertex 4 ↦
              if hv : v ≠ top4V then u₁ ⟨Fin.insertNth (f.succAbove q) false v, lower4_of_ne_top (f.succAbove q) hv⟩ else 0) D_r = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        rw [hrest q (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq), zero_mul]
      rw [h0, add_zero]
    rw [hred n.castSucc, hred n.succ, hsucc_same, hsucc_cast, hsucc_succ] at heq
    have hmul : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n) P) *
        (MvPolynomial.eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth n.castSucc false v, lower4_of_ne_top n.castSucc hv⟩ else 0) D_r -
         MvPolynomial.eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth n.succ false v, lower4_of_ne_top n.succ hv⟩ else 0) D_r) = 0 := by
      linear_combination -heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hgn)
  have hbit0 := hkill_bit n₀ n₁ (ne_of_lt hlt) hgn0 hother_ev
  have hbit1 := hkill_bit n₁ n₀ (ne_of_lt hlt).symm hgn1 (fun q h1 h0 ↦ hother_ev q h0 h1)
  -- Now kill `v00N2 n₀ n₁` (the unique weight-2 vertex with `v n₀ = false ∧ v n₁ = false`) via layer-sum `(2)`!
  have hv00_deg : D_r.degreeOf (v00N2 n₀ n₁) = 0 := by
    have hsum2 := homogPartBT_globalMinOrder_layer_deriv_zero h hα_ne hΔ (1 : Fin 3) (midTriple x)
    have hmem : v00N2 n₀ n₁ ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = (1 : Fin 3).val + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact weight_v00N2_w2 n₀ n₁ hlt
    rw [← Finset.add_sum_erase _ _ hmem] at hsum2
    have hrest : ∑ v ∈ (Finset.univ.filter (fun v : Vertex 4 ↦ weight v = (1 : Fin 3).val + 1)).erase (v00N2 n₀ n₁),
        pderiv v D_r = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvne := Finset.ne_of_mem_erase hv
      have hvwt : weight v = 2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      have hex : v n₀ = true ∨ v n₁ = true := v_bit_true_of_wt2_ne_v00_w2 n₀ n₁ hlt v hvwt hvne
      refine pderiv_eq_zero_of_notMem_vars (fun hmemv ↦ ?_)
      have hne0 := mem_vars_iff_degreeOf_ne_zero.mp hmemv
      rcases hex with h0 | h1
      · exact hne0 (hbit0 v h0)
      · exact hne0 (hbit1 v h1)
    rw [hrest, add_zero] at hsum2
    classical
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    by_contra hpos
    have h1 : 1 ≤ m (v00N2 n₀ n₁) := by omega
    have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (m - Finsupp.single (v00N2 n₀ n₁) 1)) hsum2
    rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
    have hadd : m - Finsupp.single (v00N2 n₀ n₁) 1 + Finsupp.single (v00N2 n₀ n₁) 1 = m := by
      ext w; by_cases hw : w = v00N2 n₀ n₁
      · subst hw; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hw,
          Nat.sub_zero, add_zero]
    rw [hadd] at hc
    have hnat : (↑((m - Finsupp.single (v00N2 n₀ n₁) (1 : ℕ)) (v00N2 n₀ n₁)) : K) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero ((m - Finsupp.single (v00N2 n₀ n₁) (1 : ℕ)) (v00N2 n₀ n₁))
    exact mem_support_iff.mp hm ((mul_eq_zero.mp hc).resolve_right hnat)
  intro v hwt1
  by_cases hvb : v = bot4V
  · subst hvb; exact hD_bot
  · by_cases hvt : v = top4V
    · subst hvt; exact hD_top
    · by_cases hv00 : v = v00N2 n₀ n₁
      · subst hv00; exact hv00_deg
      · have hex : v n₀ = true ∨ v n₁ = true := v_bit_true_of_not_wt1_w2 n₀ n₁ hlt v hwt1 hvb hvt hv00
        rcases hex with h0 | h1
        · exact hbit0 v h0
        · exact hbit1 v h1

/-- **Universal `|N| = 1` Weight-≤-2 Support Theorem (`d ≤ 16`, `CharZero K`):**
for ANY `AllDegCandidate P` with `allDegDisc P = 0`, `splitRegPoly P ≠ 0`, and `N(P) = {n₀}`:
at EVERY split-regular `x` with `GY[lagW3 n₀] ≠ 0`,
`D_r := homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))`
satisfies `D_r.degreeOf v = 0` for EVERY `v : Vertex 4` with **`v n₀ = true ∨ weight v = 3`**! -/
theorem botTopDisc_degreeOf_eq_zero_of_N1 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hα_ne : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hreg : splitRegPoly P ≠ 0)
    {n₀ : Fin 4}
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular P x)
    (hgn0 : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₀) P) ≠ 0) :
    let D_r := homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
    ∀ v : Vertex 4, (v n₀ = true ∨ weight v = 3 ∨ v = bot4V ∨ v = top4V) → D_r.degreeOf v = 0 := by
  intro D_r
  have hdeg_bt := botTopDisc_deg_bot_top h.multiAffine
  have hD_bot : D_r.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le _ bot4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ hdeg_bt.1))
  have hD_top : D_r.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le _ top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ hdeg_bt.2))
  have hother_ev (n : Fin 4) (h0 : n ≠ n₀) :
      MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n) P) = 0 :=
    (clearedGradY_eq_zero_iff_eval_split hreg (lagW3 n)).mp (hother n h0) x hsr
  have hbit0 : ∀ v : Vertex 4, v n₀ = true → D_r.degreeOf v = 0 := by
    refine degreeOf_eq_zero_of_lower_adj_eq hD_top n₀ fun u₁ ↦ ?_
    have heq := botTopDisc_sum_eq_of_splitReg h hα_ne hΔ hsr u₁ n₀.castSucc n₀.succ
    dsimp only at heq
    have hsucc_cast : n₀.castSucc.succAbove n₀ = n₀.succ := succAbove_cast_self_w2 n₀
    have hsucc_succ : n₀.succ.succAbove n₀ = n₀.castSucc := succAbove_succ_self_w2 n₀
    have hred (f : Fin 5) :
        (∑ q : Fin 4, MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 q) P) *
          MvPolynomial.eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth (f.succAbove q) false v, lower4_of_ne_top (f.succAbove q) hv⟩ else 0) D_r) =
        MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₀) P) *
          MvPolynomial.eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth (f.succAbove n₀) false v, lower4_of_ne_top (f.succAbove n₀) hv⟩ else 0) D_r := by
      rw [Finset.sum_eq_single n₀]
      · intro q _ hq; rw [hother_ev q hq, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ n₀) hm
    rw [hred n₀.castSucc, hred n₀.succ, hsucc_cast, hsucc_succ] at heq
    have hmul : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₀) P) *
        (MvPolynomial.eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth n₀.castSucc false v, lower4_of_ne_top n₀.castSucc hv⟩ else 0) D_r -
         MvPolynomial.eval (fun v : Vertex 4 ↦
            if hv : v ≠ top4V then u₁ ⟨Fin.insertNth n₀.succ false v, lower4_of_ne_top n₀.succ hv⟩ else 0) D_r) = 0 := by
      linear_combination -heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hgn0)
  -- Kill `lagW3 n₀` (the unique weight-3 vertex with `v n₀ = false`) via layer-sum `(3)`!
  have hlag_deg : D_r.degreeOf (lagW3 n₀) = 0 := by
    have hsum3 := homogPartBT_globalMinOrder_layer_deriv_zero h hα_ne hΔ (2 : Fin 3) (midTriple x)
    have hmem : lagW3 n₀ ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = (2 : Fin 3).val + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact weight_lagW3_w2 n₀
    rw [← Finset.add_sum_erase _ _ hmem] at hsum3
    have hrest : ∑ v ∈ (Finset.univ.filter (fun v : Vertex 4 ↦ weight v = (2 : Fin 3).val + 1)).erase (lagW3 n₀),
        pderiv v D_r = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvne := Finset.ne_of_mem_erase hv
      have hvwt : weight v = 3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      have hvtrue : v n₀ = true := v_bit_true_of_wt3_ne_lagW3_w2 n₀ v hvwt hvne
      exact pderiv_eq_zero_of_notMem_vars (fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm (hbit0 v hvtrue))
    rw [hrest, add_zero] at hsum3
    classical
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    by_contra hpos
    have h1 : 1 ≤ m (lagW3 n₀) := by omega
    have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (m - Finsupp.single (lagW3 n₀) 1)) hsum3
    rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
    have hadd : m - Finsupp.single (lagW3 n₀) 1 + Finsupp.single (lagW3 n₀) 1 = m := by
      ext w; by_cases hw : w = lagW3 n₀
      · subst hw; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hw,
          Nat.sub_zero, add_zero]
    rw [hadd] at hc
    have hnat : (↑((m - Finsupp.single (lagW3 n₀) (1 : ℕ)) (lagW3 n₀)) : K) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero ((m - Finsupp.single (lagW3 n₀) (1 : ℕ)) (lagW3 n₀))
    exact mem_support_iff.mp hm ((mul_eq_zero.mp hc).resolve_right hnat)
  intro v hv
  rcases hv with htrue | hwt3 | rfl | rfl
  · exact hbit0 v htrue
  · by_cases hvl : v = lagW3 n₀
    · subst hvl; exact hlag_deg
    · exact hbit0 v (v_bit_true_of_wt3_ne_lagW3_w2 n₀ v hwt3 hvl)
  · exact hD_bot
  · exact hD_top

/-- Helper: pick a simultaneous split-regular pair `(x, xR)` with `midTriple xR = midTriple x ∘ Fin.rev`
such that `D_P ≠ 0`, `G_P ≠ 0`, and `G_R ≠ 0`! -/
private theorem exists_simultaneous_rev_splitReg [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hregP : splitRegPoly P ≠ 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {GP GR : MvPolynomial (Fin 4) K} (hGP : GP ≠ 0) (hGR : GR ≠ 0) :
    ∃ x xR : Fin 4 → K,
      midTriple xR = midTriple x ∘ Fin.rev ∧
      IsSplitRegular P x ∧ IsSplitRegular (complementPoly P) xR ∧
      MvPolynomial.eval x GP ≠ 0 ∧ MvPolynomial.eval xR GR ≠ 0 ∧
      homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) ≠ 0 := by
  obtain ⟨DBT, hDBT_ne, hDBT_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder h
  -- Embed `(x 0, xR 0, m 0, m 1, m 2) : Fin 5 → K`:
  let embP : Fin 4 → Fin 5 := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4
  let embR : Fin 4 → Fin 5 := fun i ↦ match i with | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 2
  let embM : Fin 3 → Fin 5 := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 4
  have hembP : Function.Injective embP := fun a b h' ↦ by fin_cases a <;> fin_cases b <;> simp [embP] at h' ⊢
  have hembR : Function.Injective embR := fun a b h' ↦ by fin_cases a <;> fin_cases b <;> simp [embR] at h' ⊢
  have hembM : Function.Injective embM := fun a b h' ↦ by fin_cases a <;> fin_cases b <;> simp [embM] at h' ⊢
  have h1 : rename embP (splitRegPoly P * GP) ≠ 0 := fun h0 ↦
    mul_ne_zero hregP hGP (MvPolynomial.rename_injective embP hembP (h0.trans (map_zero _).symm))
  have h2 : rename embR (splitRegPoly (complementPoly P) * GR) ≠ 0 := fun h0 ↦
    mul_ne_zero hregR hGR (MvPolynomial.rename_injective embR hembR (h0.trans (map_zero _).symm))
  have h3 : rename embM DBT ≠ 0 := fun h0 ↦
    hDBT_ne (MvPolynomial.rename_injective embM hembM (h0.trans (map_zero _).symm))
  obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)
  simp only [map_mul, eval_rename, mul_ne_zero_iff] at hz
  refine ⟨z ∘ embP, z ∘ embR, ?_, ?_, ?_, hz.1.1.2, hz.1.2.2, ?_⟩
  · funext i; fin_cases i <;> rfl
  · exact (eval_splitRegPoly_ne_zero_iff P (z ∘ embP)).mp hz.1.1.1
  · exact (eval_splitRegPoly_ne_zero_iff (complementPoly P) (z ∘ embR)).mp hz.1.2.1
  · have hm : midTriple (z ∘ embP) = z ∘ embM := by funext i; fin_cases i <;> rfl
    rw [hm]; exact hDBT_spec (z ∘ embM) hz.2

private theorem mapDomain_vertexComplement_apply_w2 (s : Vertex 4 →₀ ℕ) (v : Vertex 4) :
    (s.mapDomain vertexComplement) (vertexComplement v) = s v := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hv : v ∈ s.support
  · rw [Finset.sum_eq_single v]
    · simp
    · intro a _ hav
      exact Finsupp.single_eq_of_ne (fun h ↦ hav (vertexComplement_injective_w2 h.symm))
    · intro h; exact absurd hv h
  · rw [Finsupp.notMem_support_iff.mp hv]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hav : a ≠ v := fun h ↦ hv (h ▸ ha)
    exact Finsupp.single_eq_of_ne (fun h ↦ hav (vertexComplement_injective_w2 h.symm))

private theorem degreeOf_rename_vertexComplement_eq (Q : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (rename vertexComplement Q).degreeOf v = Q.degreeOf (vertexComplement v) := by
  classical
  have hiff (s : Vertex 4 →₀ ℕ) :
      s ∈ (rename vertexComplement Q).support ↔ s.mapDomain vertexComplement ∈ Q.support := by
    rw [mem_support_iff, mem_support_iff, coeff_rename_vertexComplement']
  apply le_antisymm
  · rw [degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    have hm : s.mapDomain vertexComplement ∈ Q.support := (hiff s).mp hs
    have hle := monomial_le_degreeOf (vertexComplement v) hm
    have hval : (s.mapDomain vertexComplement) (vertexComplement v) = s v :=
      mapDomain_vertexComplement_apply_w2 s v
    rwa [hval] at hle
  · rw [degreeOf_eq_sup]
    refine Finset.sup_le fun t ht ↦ ?_
    have hm : t.mapDomain vertexComplement ∈ (rename vertexComplement Q).support := by
      rw [hiff, ← Finsupp.mapDomain_comp, show vertexComplement ∘ vertexComplement = id from
        funext vertexComplement_involutive_w2, Finsupp.mapDomain_id]
      exact ht
    have hle := monomial_le_degreeOf v hm
    have hval : (t.mapDomain vertexComplement) v = t (vertexComplement v) := by
      have h := mapDomain_vertexComplement_apply_w2 t (vertexComplement v)
      rwa [vertexComplement_involutive_w2] at h
    rwa [hval] at hle

/-- **Instant Global Closure #1: `¬ (|N(P)| = 2 ∧ |N(REV P)| = 2)` (`d ≤ 16`, ZERO orbit splits!)** -/
theorem not_N2_and_rev_N2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hR : AllDegCandidate (complementPoly P))
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hregP : splitRegPoly P ≠ 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {n₀ n₁ : Fin 4} (hlt : n₀ < n₁)
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0) (hn₁ : clearedGradY P (lagW3 n₁) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY P (lagW3 n) = 0)
    {n₀' n₁' : Fin 4} (hlt' : n₀' < n₁')
    (hn₀' : clearedGradY (complementPoly P) (lagW3 n₀') ≠ 0)
    (hn₁' : clearedGradY (complementPoly P) (lagW3 n₁') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → n ≠ n₁' → clearedGradY (complementPoly P) (lagW3 n) = 0) :
    False := by
  have hαR : allDegAlpha (complementPoly P) ≠ 0 := by
    intro h0; rw [allDegAlpha_complementPoly] at h0
    exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  have hΔR : allDegDisc (complementPoly P) = 0 := by
    unfold allDegDisc at hΔ ⊢
    rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
      allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
    have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by linear_combination hΔ
    rw [hcomm, map_zero]
  obtain ⟨x, xR, hmidR, hsrP, hsrR, hGP, hGR, hDP_ne⟩ :=
    exists_simultaneous_rev_splitReg h hregP hregR (mul_ne_zero hn₀ hn₁) (mul_ne_zero hn₀' hn₁')
  rw [map_mul, mul_ne_zero_iff] at hGP hGR
  have hgn0 : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₀) P) ≠ 0 := by
    have h1 := hGP.1; rw [eval_clearedGradY P _ x hsrP.1 hsrP.2.1] at h1; exact right_ne_zero_of_mul h1
  have hgn1 : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₁) P) ≠ 0 := by
    have h1 := hGP.2; rw [eval_clearedGradY P _ x hsrP.1 hsrP.2.1] at h1; exact right_ne_zero_of_mul h1
  have hgn0' : MvPolynomial.eval (splitProfY (complementPoly P) xR) (pderiv (lagW3 n₀') (complementPoly P)) ≠ 0 := by
    have h1 := hGR.1; rw [eval_clearedGradY (complementPoly P) _ xR hsrR.1 hsrR.2.1] at h1; exact right_ne_zero_of_mul h1
  have hgn1' : MvPolynomial.eval (splitProfY (complementPoly P) xR) (pderiv (lagW3 n₁') (complementPoly P)) ≠ 0 := by
    have h1 := hGR.2; rw [eval_clearedGradY (complementPoly P) _ xR hsrR.1 hsrR.2.1] at h1; exact right_ne_zero_of_mul h1
  set DP := homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
  set DR := homogPartBT (globalMinOrderBT hR) (shiftPolyBT (midProf (midTriple xR)) (botTopDisc (complementPoly P)))
  have hDR_eq : DR = rename vertexComplement DP := by
    dsimp only [DR, DP]
    rw [globalMinOrderBT_complementPoly h hR, hmidR, botTopDisc_complementPoly,
      shiftPolyBT_vertexComplement, homogPartBT_rename_vertexComplement]
  have hDP_wt := botTopDisc_degreeOf_eq_zero_of_N2 h hα hΔ hregP hlt hother hsrP hgn0 hgn1
  have hDR_wt := botTopDisc_degreeOf_eq_zero_of_N2 hR hαR hΔR hregR hlt' hother' hsrR hgn0' hgn1'
  have hall0 : ∀ v : Vertex 4, DP.degreeOf v = 0 := fun v ↦ by
    by_cases hw : weight v = 1
    · have hcw : weight (vertexComplement v) ≠ 1 := by rw [weight_vertexComplement_w2, hw]; omega
      have h0 : DR.degreeOf (vertexComplement v) = 0 := hDR_wt (vertexComplement v) hcw
      rw [hDR_eq, degreeOf_rename_vertexComplement_eq, vertexComplement_involutive_w2] at h0
      exact h0
    · exact hDP_wt v hw
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hDP_ne
  have hm_sum : m.sum (fun _ e ↦ e) = globalMinOrderBT h := by
    have hne := mem_support_iff.mp hm
    rw [coeff_homogPartBT] at hne
    by_contra h1; exact hne (ite_eq_right h1)
  have hr : 1 ≤ globalMinOrderBT h := globalMinOrderBT_pos h hα hΔ
  have hm_ne0 : m ≠ 0 := fun h0 ↦ by rw [h0, Finsupp.sum_zero_index] at hm_sum; omega
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm_ne0
  have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hle := monomial_le_degreeOf v hm
  rw [hall0 v] at hle; omega

/-- **Instant Global Closure #2: `¬ (|N(P)| = 2 ∧ |N(REV P)| = 1)` (`d ≤ 16`, ZERO orbit splits!)** -/
theorem not_N2_and_rev_N1 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hR : AllDegCandidate (complementPoly P))
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hregP : splitRegPoly P ≠ 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {n₀ n₁ : Fin 4} (hlt : n₀ < n₁)
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0) (hn₁ : clearedGradY P (lagW3 n₁) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY P (lagW3 n) = 0)
    {n₀' : Fin 4}
    (hn₀' : clearedGradY (complementPoly P) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly P) (lagW3 n) = 0) :
    False := by
  have hαR : allDegAlpha (complementPoly P) ≠ 0 := by
    intro h0; rw [allDegAlpha_complementPoly] at h0
    exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  have hΔR : allDegDisc (complementPoly P) = 0 := by
    unfold allDegDisc at hΔ ⊢
    rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
      allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
    have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by linear_combination hΔ
    rw [hcomm, map_zero]
  obtain ⟨x, xR, hmidR, hsrP, hsrR, hGP, hGR, hDP_ne⟩ :=
    exists_simultaneous_rev_splitReg h hregP hregR (mul_ne_zero hn₀ hn₁) hn₀'
  rw [map_mul, mul_ne_zero_iff] at hGP
  have hgn0 : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₀) P) ≠ 0 := by
    have h1 := hGP.1; rw [eval_clearedGradY P _ x hsrP.1 hsrP.2.1] at h1; exact right_ne_zero_of_mul h1
  have hgn1 : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₁) P) ≠ 0 := by
    have h1 := hGP.2; rw [eval_clearedGradY P _ x hsrP.1 hsrP.2.1] at h1; exact right_ne_zero_of_mul h1
  have hgn0' : MvPolynomial.eval (splitProfY (complementPoly P) xR) (pderiv (lagW3 n₀') (complementPoly P)) ≠ 0 := by
    have h1 := hGR; rw [eval_clearedGradY (complementPoly P) _ xR hsrR.1 hsrR.2.1] at h1; exact right_ne_zero_of_mul h1
  set DP := homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
  set DR := homogPartBT (globalMinOrderBT hR) (shiftPolyBT (midProf (midTriple xR)) (botTopDisc (complementPoly P)))
  have hDR_eq : DR = rename vertexComplement DP := by
    dsimp only [DR, DP]
    rw [globalMinOrderBT_complementPoly h hR, hmidR, botTopDisc_complementPoly,
      shiftPolyBT_vertexComplement, homogPartBT_rename_vertexComplement]
  have hDP_wt := botTopDisc_degreeOf_eq_zero_of_N2 h hα hΔ hregP hlt hother hsrP hgn0 hgn1
  have hDR_wt := botTopDisc_degreeOf_eq_zero_of_N1 hR hαR hΔR hregR hother' hsrR hgn0'
  have hall0 : ∀ v : Vertex 4, DP.degreeOf v = 0 := fun v ↦ by
    by_cases hw : weight v = 1
    · have hcw : weight (vertexComplement v) = 3 := by rw [weight_vertexComplement_w2, hw]
      have h0 : DR.degreeOf (vertexComplement v) = 0 := hDR_wt (vertexComplement v) (Or.inr (Or.inl hcw))
      rw [hDR_eq, degreeOf_rename_vertexComplement_eq, vertexComplement_involutive_w2] at h0
      exact h0
    · exact hDP_wt v hw
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hDP_ne
  have hm_sum : m.sum (fun _ e ↦ e) = globalMinOrderBT h := by
    have hne := mem_support_iff.mp hm; rw [coeff_homogPartBT] at hne
    by_contra h1; exact hne (ite_eq_right h1)
  have hr : 1 ≤ globalMinOrderBT h := globalMinOrderBT_pos h hα hΔ
  have hm_ne0 : m ≠ 0 := fun h0 ↦ by rw [h0, Finsupp.sum_zero_index] at hm_sum; omega
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm_ne0
  have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hle := monomial_le_degreeOf v hm
  rw [hall0 v] at hle; omega

/-- **Instant Global Closure #3: `¬ (|N(P)| = 1 ∧ |N(REV P)| = 2)` (`d ≤ 16`, ZERO orbit splits!)** -/
theorem not_N1_and_rev_N2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hR : AllDegCandidate (complementPoly P))
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hregP : splitRegPoly P ≠ 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0)
    {n₀' n₁' : Fin 4} (hlt' : n₀' < n₁')
    (hn₀' : clearedGradY (complementPoly P) (lagW3 n₀') ≠ 0)
    (hn₁' : clearedGradY (complementPoly P) (lagW3 n₁') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → n ≠ n₁' → clearedGradY (complementPoly P) (lagW3 n) = 0) :
    False := by
  have hαR : allDegAlpha (complementPoly P) ≠ 0 := by
    intro h0; rw [allDegAlpha_complementPoly] at h0
    exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  have hΔR : allDegDisc (complementPoly P) = 0 := by
    unfold allDegDisc at hΔ ⊢
    rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
      allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
    have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by linear_combination hΔ
    rw [hcomm, map_zero]
  have hRR : complementPoly (complementPoly P) = P := by
    unfold complementPoly; rw [rename_rename]
    have : vertexComplement ∘ vertexComplement = id := funext vertexComplement_involutive_w2
    simp [this]
  exact not_N2_and_rev_N1 hR (hRR.symm ▸ h) hαR hΔR hregR (hRR.symm ▸ hregP)
    hlt' hn₀' hn₁' hother' (hRR.symm ▸ hn₀) (fun n hn ↦ hRR.symm ▸ hother n hn)

/-- **Exact `|N(P)| = 1 ∧ |N(REV P)| = 1` Weight-2 Pair Localization (`d ≤ 16`, `CharZero K`):**
if `|N(P)| = 1` (`N(P) = {n₀}`) and `|N(REV P)| = 1` (`N(REV P) = {n₀'}`), then `n₀ ≠ n₀'` and at
simultaneous split-regular `(x, xR)`, `D_P` is supported strictly on the 2 weight-2 vertices
`{v : weight v = 2 ∧ v n₀ = false ∧ v n₀' = true}`! -/
theorem botTopDisc_weight2_pair_of_N1_and_rev_N1 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hR : AllDegCandidate (complementPoly P))
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hregP : splitRegPoly P ≠ 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly P) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly P) (lagW3 n) = 0) :
    n₀ ≠ n₀' ∧
    ∃ x : Fin 4 → K, IsSplitRegular P x ∧
      let D_P := homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
      D_P ≠ 0 ∧
      ∀ v : Vertex 4, ¬ (weight v = 2 ∧ v n₀ = false ∧ v n₀' = true) → D_P.degreeOf v = 0 := by
  have hαR : allDegAlpha (complementPoly P) ≠ 0 := by
    intro h0; rw [allDegAlpha_complementPoly] at h0
    exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  have hΔR : allDegDisc (complementPoly P) = 0 := by
    unfold allDegDisc at hΔ ⊢
    rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
      allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
    have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by linear_combination hΔ
    rw [hcomm, map_zero]
  obtain ⟨x, xR, hmidR, hsrP, hsrR, hGP, hGR, hDP_ne⟩ :=
    exists_simultaneous_rev_splitReg h hregP hregR hn₀ hn₀'
  have hgn0 : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₀) P) ≠ 0 := by
    have h1 := hGP; rw [eval_clearedGradY P _ x hsrP.1 hsrP.2.1] at h1; exact right_ne_zero_of_mul h1
  have hgn0' : MvPolynomial.eval (splitProfY (complementPoly P) xR) (pderiv (lagW3 n₀') (complementPoly P)) ≠ 0 := by
    have h1 := hGR; rw [eval_clearedGradY (complementPoly P) _ xR hsrR.1 hsrR.2.1] at h1; exact right_ne_zero_of_mul h1
  set DP := homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
  set DR := homogPartBT (globalMinOrderBT hR) (shiftPolyBT (midProf (midTriple xR)) (botTopDisc (complementPoly P)))
  have hDR_eq : DR = rename vertexComplement DP := by
    dsimp only [DR, DP]
    rw [globalMinOrderBT_complementPoly h hR, hmidR, botTopDisc_complementPoly,
      shiftPolyBT_vertexComplement, homogPartBT_rename_vertexComplement]
  have hDP_wt := botTopDisc_degreeOf_eq_zero_of_N1 h hα hΔ hregP hother hsrP hgn0
  have hDR_wt := botTopDisc_degreeOf_eq_zero_of_N1 hR hαR hΔR hregR hother' hsrR hgn0'
  have hsupp : ∀ v : Vertex 4, ¬ (weight v = 2 ∧ v n₀ = false ∧ v n₀' = true) → DP.degreeOf v = 0 := by
    intro v hnot
    by_cases h1 : v n₀ = true
    · exact hDP_wt v (Or.inl h1)
    · by_cases h2 : v n₀' = false
      · have hct : (vertexComplement v) n₀' = true := by simp [vertexComplement, h2]
        have h0 : DR.degreeOf (vertexComplement v) = 0 := hDR_wt (vertexComplement v) (Or.inl hct)
        rw [hDR_eq, degreeOf_rename_vertexComplement_eq, vertexComplement_involutive_w2] at h0
        exact h0
      · by_cases hwt3 : weight v = 3
        · exact hDP_wt v (Or.inr (Or.inl hwt3))
        · by_cases hwt1 : weight v = 1
          · have hcw : weight (vertexComplement v) = 3 := by rw [weight_vertexComplement_w2, hwt1]
            have h0 : DR.degreeOf (vertexComplement v) = 0 := hDR_wt (vertexComplement v) (Or.inr (Or.inl hcw))
            rw [hDR_eq, degreeOf_rename_vertexComplement_eq, vertexComplement_involutive_w2] at h0
            exact h0
          · by_cases hvb : v = bot4V
            · exact hDP_wt v (Or.inr (Or.inr (Or.inl hvb)))
            · by_cases hvt : v = top4V
              · exact hDP_wt v (Or.inr (Or.inr (Or.inr hvt)))
              · exfalso; apply hnot
                have hvwt2 : weight v = 2 := by
                  have hle : weight v ≤ 4 := Cube.CountingCompletion.weight_le v
                  have hne0 : weight v ≠ 0 := fun h0 ↦ hvb (eq_bot4V_of_weight_zero_w2 v h0)
                  have hne4 : weight v ≠ 4 := fun h4 ↦ hvt (eq_top4V_of_weight_four_w2 v h4)
                  omega
                refine ⟨hvwt2, ?_, ?_⟩
                · cases h' : v n₀ <;> [rfl; exact absurd h' h1]
                · cases h' : v n₀' <;> [exact absurd h' h2; rfl]
  have hne : n₀ ≠ n₀' := by
    intro heq; subst heq
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hDP_ne
    have hm_sum : m.sum (fun _ e ↦ e) = globalMinOrderBT h := by
      have hne := mem_support_iff.mp hm; rw [coeff_homogPartBT] at hne
      by_contra h1; exact hne (ite_eq_right h1)
    have hr : 1 ≤ globalMinOrderBT h := globalMinOrderBT_pos h hα hΔ
    have hm_ne0 : m ≠ 0 := fun h0 ↦ by rw [h0, Finsupp.sum_zero_index] at hm_sum; omega
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm_ne0
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle := monomial_le_degreeOf v hm
    rw [hsupp v (fun ⟨_, h0, h1⟩ ↦ by rw [h0] at h1; exact Bool.noConfusion h1)] at hle
    omega
  exact ⟨hne, x, hsrP, hDP_ne, hsupp⟩

end BotTopRevDuality

end IntegrableSystems.BHCC.GlobalO1Branch2W2
