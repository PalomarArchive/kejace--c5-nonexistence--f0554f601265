module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcZeroMobius

/-!
# World II, Subcase S2, `Q ∈ J_c`: Step 3 Collapse & `X bot4V ∣ topAt c₀ P` Elimination (`World2S2JcStep3Base`)

Over ANY infinite field `K` (no `[CharZero K]` needed):

1. **`step3_a_empty_w3_collapse`:**
   Whenever `AllDegCandidate P` satisfies `∀ w, w bot4V = 0 → eval w (topAt c₀ P) = 0` (`X bot4V ∣ topAt c₀ P`),
   setting `b bot5V = 0` forces ALL five lower faces to output `c₀`, whence every upper face `U_i`
   has `lagW3 0..3 = c₀` and all 11 remaining coordinates (`W_0 ∪ W_1 ∪ W_2`) free; comparing `U_0`
   against `U_j` (`j ≠ 0`) across all 11 coordinates proves that EITHER
   - `∀ w, (∀ q : Fin 4, w (lagW3 q) = c₀) → eval w (pderiv top4V P) = 0`, OR
   - `∃ d : K, ∀ w, (∀ q : Fin 4, w (lagW3 q) = c₀) → eval w (topAt d P) = 0`.
2. **`step3_kill_div_bot4V_of_Wbot_ne`:**
   Eliminates the Step 3 degenerate subcase (`W_{lagW3 1}|_{singV 0 = 0} = W_{w2(2,3)}|_{singV 0 = 0} = 0`,
   etc.) whenever `mobiusDisc P bot4V` does not vanish identically on `{singV 0 = 0}`:
   - `peel_four_lower_faces` on `Z = {initWt1 0}` with `k_hit = 1, 4, 2` kills all 6 Wronskians
     `W_{lagW3 1}, W_{lagW3 2}, W_{lagW3 3}, W_{w2(1,2)}, W_{w2(1,3)}, W_{w2(2,3)}` on `{singV 0 = 0}`.
   - On `{b (w2Init 0 1) = 0}` (`singV 0 = 0` in BOTH `U_0` and `U_1`), varying `edge(0, 4) = 01110`
     leaves `U_0` constant and moves only `Z_0` (`lagW3 0`) and dead slots in `U_1`, killing
     `W_{lagW3 0}|_{singV 0 = 0} = 0`.
   - Varying `initWt1 0 = 10000` on `{b (w2Init 0 1) = 0}` then leaves `U_1` constant (all 4 `lagW3`
     slots dead!) and moves only `bot4V` in `U_0`, forcing `W_{bot4V}|_{singV 0 = 0} = 0`, contradiction!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-! ### 1. Combinatorial helpers on `Vertex 4` and `InitialVertex 4` -/

private def bot5V : InitialVertex 4 :=
  ⟨fun _ : Fin 5 ↦ false, by decide⟩

def initWt1' (i : Fin 5) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k = i), by revert i; decide⟩

def initWt2' (i j : Fin 5) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k = i ∨ k = j), by revert i j; decide⟩

private def edge5' (i j : Fin 5) (hij : i ≠ j := by decide) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k ≠ i ∧ k ≠ j), by revert i j hij; decide⟩

private theorem wt_ins_true_lt4_s3 (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
  revert i v hv; decide

private theorem exists_other_face_false_s3 (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    ∃ j : Fin 5, j ≠ i ∧ (Fin.insertNth i true v : Vertex 5) j = false := by
  revert i v hv; decide

private theorem ins_true_ne_bot5V (i : Fin 5) (v : Vertex 4) :
    (Fin.insertNth i true v : Vertex 5) ≠ bot5V.1 := by
  revert i v; decide

private theorem ins_false_bot4V_eq_bot5V (m : Fin 5) :
    (Fin.insertNth m false bot4V : Vertex 5) = bot5V.1 := by
  revert m; decide

private theorem lagW3_wt4_ins_s3 (k : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth k true (lagW3 q) : Vertex 5) = 4 := by
  revert k q; decide

private theorem lagW3_missCoord_ins_s3 (k : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 q) : Vertex 5) = k.succAbove q := by
  revert k q; decide

private theorem top4V_wt5_ins_s3 (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V : Vertex 5) = 5 := by
  revert k; decide

private theorem eq_lagW3_of_wt3_s3 (v : Vertex 4) (hv : Cube.weight v = 3) :
    v = lagW3 (lagW3Idx v) := by
  revert v hv; decide

private theorem eq_top4V_of_wt4_s3 (v : Vertex 4) (hv : Cube.weight v = 4) :
    v = top4V := by
  revert v hv; decide

private theorem lagW3_wt_s3 (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by revert q; decide

private theorem not_wt_ins_false_top4V_lt4_s3 (l : Fin 5) :
    ¬ Cube.weight (Fin.insertNth l false top4V : Vertex 5) < 4 := by
  revert l; decide

private theorem ins_false_removeNth_s3 (m : Fin 5) (S : Vertex 5) (h : S m = false) :
    Fin.insertNth m false (Fin.removeNth m S) = S := by
  revert m S h; decide

private theorem ins_true_removeNth_s3 (m : Fin 5) (S : Vertex 5) (h : S m = true) :
    Fin.insertNth m true (Fin.removeNth m S) = S := by
  revert m S h; decide

private theorem v5_ins_same_s3 (i : Fin 5) (b : Bool) (u : Vertex 4) :
    (Fin.insertNth i b u : Vertex 5) i = b := by
  revert i b u; decide

private theorem wt_ins_false_lt4_of_ne_top4V_s3 (l : Fin 5) (u : Vertex 4) (hu : u ≠ top4V) :
    Cube.weight (Fin.insertNth l false u : Vertex 5) < 4 := by
  revert l u hu; decide

private theorem removeNth_bot5V_s3 (l : Fin 5) :
    Fin.removeNth l bot5V.1 = bot4V := by
  revert l; decide

private theorem wt_ins_true_ne4_of_ne3_s3 (i : Fin 5) (u : Vertex 4) (hne3 : Cube.weight u ≠ 3) :
    Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4 := by
  revert i u hne3; decide

private theorem eq_top4V_of_ins_true_ge5_s3 (i : Fin 5) (u : Vertex 4)
    (hlt : ¬ Cube.weight (Fin.insertNth i true u : Vertex 5) < 4)
    (hw4 : Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4) : u = top4V := by
  revert i u hlt hw4; decide

private theorem wt_eq3_of_ins_true_nlt4_ne_top4V_s3 (i : Fin 5) (u : Vertex 4)
    (hut : u ≠ top4V) (hlt : ¬ Cube.weight (Fin.insertNth i true u : Vertex 5) < 4) :
    Cube.weight u = 3 := by
  revert i u hut hlt; decide

private theorem weight_insertNth_s3 (i : Fin 5) (b : Bool) (u : Vertex 4) :
    Cube.weight (Fin.insertNth i b u : Vertex 5) = Cube.weight u + if b then 1 else 0 := by
  revert i b u; decide

private theorem eq_zero_of_eval_eq_zero_s3 [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Q : MvPolynomial σ K} (hQ : ∀ w : σ → K, eval w Q = 0) : Q = 0 :=
  CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial σ K))
    one_ne_zero fun w _ ↦ hQ w

private theorem eval_aeval_s3 {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (Q : MvPolynomial σ K) (x : τ → K) :
    eval x (aeval f Q) = eval (fun v ↦ eval x (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

private def lowSub_s3 (l : Fin 5) : Vertex 4 → MvPolynomial (InitialVertex 4) K :=
  fun v ↦ if hv : Cube.weight (Fin.insertNth l false v : Vertex 5) < 4
    then X ⟨Fin.insertNth l false v, hv⟩ else 0

private theorem eval_lowSub_s3 (b : InitialData 4 K) (l : Fin 5) (Q : MvPolynomial (Vertex 4) K) :
    eval b (aeval (lowSub_s3 l) Q) = eval (lower4 b l) Q := by
  rw [eval_aeval_s3]
  refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
  unfold lowSub_s3 lower4 ext0
  by_cases hv : Cube.weight (Fin.insertNth l false v : Vertex 5) < 4
  · rw [dite_eq_left hv, dite_eq_left hv, eval_X]
  · rw [dite_eq_right hv, dite_eq_right hv, map_zero]

/-! ### 2. `a_∅ = 0` Collapse (`step3_a_empty_w3_collapse`) -/

/-- **`a_∅ = 0` Collapse (`[Infinite K]`):**
Whenever `AllDegCandidate P` satisfies `∀ w, w bot4V = 0 → eval w (topAt c₀ P) = 0` (`X bot4V ∣ topAt c₀ P`),
setting `b bot5V = 0` forces ALL five lower faces to output `c₀`, whence either
`(pderiv top4V P)|_{W_3 = c₀} = 0` or there exists `d : K` such that
`∀ w, (∀ q : Fin 4, w (lagW3 q) = c₀) → eval w (topAt d P) = 0`! -/
theorem step3_a_empty_w3_collapse [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) {c₀ : K}
    (hbot : ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0) :
    (∀ w : Vertex 4 → K, (∀ q : Fin 4, w (lagW3 q) = c₀) → eval w (pderiv top4V P) = 0) ∨
      ∃ d : K, ∀ w : Vertex 4 → K, (∀ q : Fin 4, w (lagW3 q) = c₀) → eval w (topAt d P) = 0 := by
  classical
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn P) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  -- Specialize `W_3 ↦ c₀`, `top4V ↦ 0` in `A = pderiv top4V P` and `B = killVarBT top4V P`!
  let subW3 : Vertex 4 → MvPolynomial (Vertex 4) K :=
    fun v ↦ if Cube.weight v = 3 then C c₀ else if v = top4V then 0 else X v
  set A_c := aeval subW3 (pderiv top4V P)
  set B_c := aeval subW3 (killVarBT top4V P)
  have hev_W3 (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) (w : Vertex 4 → K) :
      eval w (aeval subW3 Q) = eval (fun v ↦ if Cube.weight v = 3 then c₀ else w v) Q := by
    rw [eval_aeval_s3]
    refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQt fun v hv ↦ ?_
    dsimp only [subW3]
    by_cases hw3 : Cube.weight v = 3
    · rw [ite_eq_left hw3, ite_eq_left hw3, eval_C]
    · rw [ite_eq_right hw3, ite_eq_right hw3, ite_eq_right hv, eval_X]
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hAc_eval (w : Vertex 4 → K) : eval w A_c = eval (fun v ↦ if Cube.weight v = 3 then c₀ else w v) (pderiv top4V P) :=
    hev_W3 _ hA_top w
  have hBc_eval (w : Vertex 4 → K) : eval w B_c = eval (fun v ↦ if Cube.weight v = 3 then c₀ else w v) (killVarBT top4V P) :=
    hev_W3 _ hB_top w
  have hW3_agree (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) (w₁ w₂ : Vertex 4 → K)
      (h : ∀ v : Vertex 4, Cube.weight v ≤ 2 → w₁ v = w₂ v) :
      eval w₁ (aeval subW3 Q) = eval w₂ (aeval subW3 Q) := by
    rw [hev_W3 Q hQt w₁, hev_W3 Q hQt w₂]
    refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQt fun v hv ↦ ?_
    have hle := Cube.CountingCompletion.weight_le v
    by_cases hw3 : Cube.weight v = 3
    · rw [ite_eq_left hw3, ite_eq_left hw3]
    · have hv4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_s3 v h4)
      rw [ite_eq_right hw3, ite_eq_right hw3]
      exact h v (by omega)
  by_cases hAc0 : A_c = 0
  · left
    intro w hw3
    have h1 := congrArg (MvPolynomial.eval w) hAc0
    rw [map_zero, hAc_eval] at h1
    have heq : (fun v ↦ if Cube.weight v = 3 then c₀ else w v) = w := funext fun v ↦ by
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3, eq_lagW3_of_wt3_s3 v h3, hw3 (lagW3Idx v)]
      · rw [ite_eq_right h3]
    rwa [heq] at h1
  right
  -- Also check whether `pderiv top4V P` vanishes on `{bot4V = 0}`!
  by_cases hAbot0 : killVarBT bot4V (pderiv top4V P) = 0
  · -- If `pderiv top4V P` vanishes on `{bot4V = 0}`, then BOTH `A` and `B` vanish on `{bot4V = 0}`,
    -- so `X bot4V ∣ P`, contradicting `AllDegCandidate P`!
    exfalso
    have hP_bot : killVarBT bot4V P = 0 := by
      refine eq_zero_of_eval_eq_zero_s3 fun w ↦ ?_
      rw [eval_killVarBT]
      have hA0 : eval (update w bot4V 0) (pderiv top4V P) = 0 := by
        have h1 := congrArg (MvPolynomial.eval w) hAbot0
        rwa [map_zero, eval_killVarBT] at h1
      have htop0 : eval (update w bot4V 0) (topAt c₀ P) = 0 := hbot _ (update_self _ _ _)
      have hB0 : eval (update w bot4V 0) (killVarBT top4V P) = 0 := by
        unfold topAt at htop0
        simp only [map_add, map_mul, eval_C, hA0, mul_zero, add_zero] at htop0
        exact htop0
      have hdec := congrArg (MvPolynomial.eval (update w bot4V 0)) (eq_killVarBT_add_X_mul_pderiv (hMA top4V))
      simp only [map_add, map_mul, eval_X, hA0, hB0, mul_zero, add_zero] at hdec
      exact hdec
    have hXdvd : X bot4V ∣ P := ⟨pderiv bot4V P, by
      have hdec := eq_killVarBT_add_X_mul_pderiv (hMA bot4V)
      rwa [hP_bot, zero_add] at hdec⟩
    rcases hC.irreducible.isUnit_or_isUnit hXdvd.choose_spec with hX_u | hQ_u
    · obtain ⟨k, _, hk⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hX_u
      have hpd := congrArg (pderiv bot4V) hk
      simp [pderiv_X_self] at hpd
    · have hdeg0 : ∀ v ≠ bot4V, P.degreeOf v = 0 := fun v hv ↦ by
        obtain ⟨k, _, hk⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hQ_u
        rw [hXdvd.choose_spec, hk]
        have hle := (degreeOf_mul_le v (X bot4V) (C k)).trans (by rw [degreeOf_X_of_ne hv, degreeOf_C])
        exact Nat.eq_zero_of_le_zero hle
      exact mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport top4V) (hdeg0 top4V (by decide))
  -- Now `A_c ≠ 0` AND `killVarBT bot4V (pderiv top4V P) ≠ 0`!
  obtain ⟨w_base, hw_base⟩ := CubeType.exists_eval_ne_zero_iff.mpr hAc0
  set d : K := -eval w_base B_c / eval w_base A_c
  -- Step 1: For every coordinate `v` with `Cube.weight v ≤ 2`, prove `B_c(update w v t) * A_c(w) = B_c(w) * A_c(update w v t)`!
  have hinv_v (v : Vertex 4) (hv : Cube.weight v ≤ 2) (t : K) (w : Vertex 4 → K) :
      eval (update w v t) B_c * eval w A_c = eval w B_c * eval (update w v t) A_c := by
    obtain ⟨j, hj0, hj_false⟩ := exists_other_face_false_s3 0 v hv
    -- Work on `b : InitialData 4 K` with `b bot5V = 0` (so ALL 5 lower faces have `bot4V = 0` and output `c₀`!)
    let subBot : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
      fun M ↦ if M = bot5V then 0 else X M
    have eval_subBot (b : InitialData 4 K) (Q : MvPolynomial (InitialVertex 4) K) :
        eval b (aeval subBot Q) = eval (update b bot5V 0) Q := by
      rw [eval_aeval_s3]
      refine congrArg (fun f ↦ eval f Q) (funext fun M ↦ ?_)
      dsimp only [subBot]
      by_cases hM : M = bot5V
      · subst hM; simp
      · simp [hM, update_of_ne hM]
    -- Regularity polynomial `∏_{l : Fin 5} (A(L_l)|_{bot5V = 0})` is nonzero because `killVarBT bot4V A ≠ 0`!
    let regPoly (l : Fin 5) : MvPolynomial (InitialVertex 4) K :=
      aeval (R := K) subBot (aeval (R := K) (lowSub_s3 l) (pderiv top4V P))
    have hreg_ne (l : Fin 5) : regPoly l ≠ 0 := by
      obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hAbot0
      rw [eval_killVarBT] at hw₀
      let b₀ : InitialData 4 K := fun M ↦
        if M = bot5V then 0 else w₀ (Fin.removeNth l M.1)
      intro h0
      have hev := congrArg (MvPolynomial.eval b₀) h0
      rw [map_zero, eval_subBot, eval_lowSub_s3] at hev
      have harg : lower4 (update b₀ bot5V 0) l = update (update w₀ bot4V 0) top4V 0 := by
        funext u
        by_cases hut : u = top4V
        · subst hut; rw [update_self]; unfold lower4 ext0; rw [dite_eq_right (not_wt_ins_false_top4V_lt4_s3 l)]
        · rw [update_of_ne hut]
          have hlt : Cube.weight (Fin.insertNth l false u : Vertex 5) < 4 :=
            wt_ins_false_lt4_of_ne_top4V_s3 l u hut
          unfold lower4 ext0; rw [dite_eq_left hlt]
          by_cases hub : u = bot4V
          · subst hub
            have heq : (⟨Fin.insertNth l false bot4V, hlt⟩ : InitialVertex 4) = bot5V :=
              Subtype.ext (ins_false_bot4V_eq_bot5V l)
            rw [heq, update_self, update_self]
          · have hne : (⟨Fin.insertNth l false u, hlt⟩ : InitialVertex 4) ≠ bot5V := fun he ↦
              hub (by
                have h1 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth l x.1) he
                simpa [Fin.removeNth_insertNth, removeNth_bot5V_s3 l] using h1)
            rw [update_of_ne hne, update_of_ne hub]
            dsimp only [b₀]; rw [ite_eq_right hne, Fin.removeNth_insertNth]
      rw [harg] at hev
      have hev2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hA_top
        (f := update (update w₀ bot4V 0) top4V 0) (g := update w₀ bot4V 0) (fun u hu ↦ update_of_ne hu _ _)
      exact hw₀ (hev2.symm.trans hev)
    -- Also `U_j` (`A_c` on `U_j`) is nonzero on `{b bot5V = 0}`!
    let upSub (i : Fin 5) : Vertex 4 → MvPolynomial (InitialVertex 4) K :=
      fun u ↦ if hu : Cube.weight u ≤ 2 then X ⟨Fin.insertNth i true u, wt_ins_true_lt4_s3 i u hu⟩ else C c₀
    have eval_upSub (i : Fin 5) (b : InitialData 4 K) (hlow : ∀ m : Fin 5, lowVal P b m = c₀)
        (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) :
        eval b (aeval (upSub i) Q) = eval (upLimB b (lowVal P b) i) Q := by
      rw [eval_aeval_s3]
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQt fun u hu ↦ ?_
      have hle := Cube.CountingCompletion.weight_le u
      have hne4 : Cube.weight u ≠ 4 := fun h4 ↦ hu (eq_top4V_of_wt4_s3 u h4)
      by_cases hu2 : Cube.weight u ≤ 2
      · dsimp only [upSub]; rw [dite_eq_left hu2, eval_X]
        unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_s3 i u hu2)]
      · have hu3 : Cube.weight u = 3 := by omega
        dsimp only [upSub]; rw [dite_eq_right hu2, eval_C]
        rw [eq_lagW3_of_wt3_s3 u hu3]
        unfold upLimB
        rw [dite_eq_right (by rw [lagW3_wt4_ins_s3]; omega),
          ite_eq_left (lagW3_wt4_ins_s3 i (lagW3Idx u)),
          lagW3_missCoord_ins_s3, hlow]
    have hUj_ne : aeval subBot (aeval (upSub j) (pderiv top4V P)) ≠ 0 := by
      let b₀ : InitialData 4 K := fun M ↦
        if M = bot5V then 0 else w_base (Fin.removeNth j M.1)
      intro h0
      have hev := congrArg (MvPolynomial.eval b₀) h0
      rw [map_zero, eval_subBot, eval_aeval_s3] at hev
      have heq : eval (fun u ↦ eval (update b₀ bot5V 0) (upSub j u)) (pderiv top4V P) = eval w_base A_c := by
        rw [hAc_eval]
        refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hA_top fun u hu ↦ ?_
        have hle := Cube.CountingCompletion.weight_le u
        have hne4 : Cube.weight u ≠ 4 := fun h4 ↦ hu (eq_top4V_of_wt4_s3 u h4)
        by_cases hu2 : Cube.weight u ≤ 2
        · dsimp only [upSub]; rw [dite_eq_left hu2, ite_eq_right (by omega : Cube.weight u ≠ 3), eval_X]
          have hne : (⟨Fin.insertNth j true u, wt_ins_true_lt4_s3 j u hu2⟩ : InitialVertex 4) ≠ bot5V :=
            fun he ↦ ins_true_ne_bot5V j u (congrArg Subtype.val he)
          rw [update_of_ne hne]; dsimp only [b₀]; rw [ite_eq_right hne, Fin.removeNth_insertNth]
        · have hu3 : Cube.weight u = 3 := by omega
          dsimp only [upSub]; rw [dite_eq_right hu2, ite_eq_left hu3, eval_C]
      rw [heq] at hev; exact hw_base hev
    -- Vertex `pv = Fin.insertNth 0 true v` is in `U_0`, NOT in `U_j`, and NOT `bot5V`!
    set pv : InitialVertex 4 := ⟨Fin.insertNth 0 true v, wt_ins_true_lt4_s3 0 v hv⟩
    have hpv_ne_bot : pv ≠ bot5V := fun he ↦ ins_true_ne_bot5V 0 v (congrArg Subtype.val he)
    let upSubT : Vertex 4 → MvPolynomial (InitialVertex 4) K :=
      fun u ↦ if u = v then C t else upSub 0 u
    let Gnz : MvPolynomial (InitialVertex 4) K :=
      (∏ l : Fin 5, regPoly l) * aeval subBot (aeval (upSub j) (pderiv top4V P))
    have hGnz_ne : Gnz ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hreg_ne l) hUj_ne
    let crossPoly : MvPolynomial (InitialVertex 4) K :=
      aeval subBot (aeval upSubT (killVarBT top4V P)) * aeval subBot (aeval (upSub 0) (pderiv top4V P)) -
      aeval subBot (aeval (upSub 0) (killVarBT top4V P)) * aeval subBot (aeval upSubT (pderiv top4V P))
    have hcross0 : crossPoly = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGnz_ne fun b hb ↦ ?_
      set b' := update b bot5V 0
      have hreg_b' (l : Fin 5) : eval (lower4 b' l) (pderiv top4V P) ≠ 0 := by
        have h1 := Finset.prod_ne_zero_iff.mp (show (∏ x : Fin 5, eval b (regPoly x)) ≠ 0 from (by simpa [Gnz] using hb : _ ∧ _).1) l (Finset.mem_univ l)
        dsimp only [regPoly] at h1
        rwa [eval_subBot, eval_lowSub_s3] at h1
      have hlow_b' (m : Fin 5) : lowVal P b' m = c₀ := by
        have hbot_m : lower4 b' m bot4V = 0 := by
          unfold lower4 ext0
          have hlt : Cube.weight (Fin.insertNth m false bot4V : Vertex 5) < 4 := by
            rw [ins_false_bot4V_eq_bot5V]; exact bot5V.2
          rw [dite_eq_left hlt, show (⟨Fin.insertNth m false bot4V, hlt⟩ : InitialVertex 4) = bot5V from
            Subtype.ext (ins_false_bot4V_eq_bot5V m)]
          exact update_self _ _ _
        have htop0 := hbot (lower4 b' m) hbot_m
        unfold topAt at htop0
        simp only [map_add, map_mul, eval_C] at htop0
        unfold lowVal
        have hAm := hreg_b' m
        field_simp [hAm]
        linear_combination -htop0
      have hUj_b' : eval (upLimB b' (lowVal P b') j) (pderiv top4V P) ≠ 0 := by
        have h1 : eval b (aeval subBot (aeval (upSub j) (pderiv top4V P))) ≠ 0 := (by simpa [Gnz] using hb : _ ∧ _).2
        rwa [eval_subBot, eval_upSub j b' hlow_b' _ hA_top] at h1
      -- Univariate polynomial in `s : K`: `s ↦ eval (update (U_0 b') v s) B * eval (U_0 b') A - eval (U_0 b') B * eval (update (U_0 b') v s) A`!
      let qReg : Polynomial K :=
        ∏ l : Fin 5, aeval (R := K) (fun M ↦ if M = pv then Polynomial.X else Polynomial.C (b' M))
          (aeval (lowSub_s3 (K := K) l) (pderiv top4V P))
      have hev_qReg (s : K) : qReg.eval s = ∏ l : Fin 5, eval (lower4 (update b' pv s) l) (pderiv top4V P) := by
        dsimp only [qReg]; rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [← eval_lowSub_s3]
        have haux (Q : MvPolynomial (InitialVertex 4) K) :
            (aeval (R := K) (fun M ↦ if M = pv then Polynomial.X else Polynomial.C (b' M)) Q).eval s =
              eval (update b' pv s) Q := by
          induction Q using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
          | mul_X p₁ M hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hM : M = pv
            · subst hM; simp
            · simp [hM, update_of_ne hM]
        exact haux _
      have hqReg_ne : qReg ≠ 0 := fun h0 ↦ by
        have he := congrArg (Polynomial.eval (b' pv)) h0
        rw [Polynomial.eval_zero, hev_qReg, update_eq_self] at he
        exact Finset.prod_ne_zero_iff.mpr (fun l _ ↦ hreg_b' l) he
      let qCross : Polynomial K :=
        aeval (fun u ↦ if u = v then Polynomial.X else Polynomial.C (upLimB b' (lowVal P b') 0 u)) (killVarBT top4V P) *
          Polynomial.C (eval (upLimB b' (lowVal P b') 0) (pderiv top4V P)) -
        Polynomial.C (eval (upLimB b' (lowVal P b') 0) (killVarBT top4V P)) *
          aeval (fun u ↦ if u = v then Polynomial.X else Polynomial.C (upLimB b' (lowVal P b') 0 u)) (pderiv top4V P)
      have hev_qCross (s : K) : qCross.eval s =
          eval (update (upLimB b' (lowVal P b') 0) v s) (killVarBT top4V P) *
            eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) -
          eval (upLimB b' (lowVal P b') 0) (killVarBT top4V P) *
            eval (update (upLimB b' (lowVal P b') 0) v s) (pderiv top4V P) := by
        have hev_one (Q : MvPolynomial (Vertex 4) K) :
            (aeval (fun u ↦ if u = v then Polynomial.X else Polynomial.C (upLimB b' (lowVal P b') 0 u)) Q).eval s =
              eval (update (upLimB b' (lowVal P b') 0) v s) Q := by
          induction Q using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
          | mul_X p₁ u hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hu : u = v
            · subst hu; simp
            · simp [hu, update_of_ne hu]
        dsimp only [qCross]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hev_one]
      have hqCross0 : qCross = 0 := by
        by_contra hne
        obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (qReg.roots.toFinset ∪ qCross.roots.toFinset)
        have hs_reg : qReg.eval s ≠ 0 := fun h0 ↦
          hs (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqReg_ne).mpr h0)))
        have hs_cr : qCross.eval s ≠ 0 := fun h0 ↦
          hs (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0)))
        rw [hev_qReg] at hs_reg
        have hreg_s (l : Fin 5) : eval (lower4 (update b' pv s) l) (pderiv top4V P) ≠ 0 :=
          Finset.prod_ne_zero_iff.mp hs_reg l (Finset.mem_univ l)
        have hlow_s (m : Fin 5) : lowVal P (update b' pv s) m = c₀ := by
          have hbot_m : lower4 (update b' pv s) m bot4V = 0 := by
            unfold lower4 ext0
            have hlt : Cube.weight (Fin.insertNth m false bot4V : Vertex 5) < 4 := by
              rw [ins_false_bot4V_eq_bot5V]; exact bot5V.2
            rw [dite_eq_left hlt, show (⟨Fin.insertNth m false bot4V, hlt⟩ : InitialVertex 4) = bot5V from
              Subtype.ext (ins_false_bot4V_eq_bot5V m), update_of_ne hpv_ne_bot.symm]
            exact update_self _ _ _
          have htop0 := hbot (lower4 (update b' pv s) m) hbot_m
          unfold topAt at htop0
          simp only [map_add, map_mul, eval_C] at htop0
          unfold lowVal
          have hAm := hreg_s m
          field_simp [hAm]; linear_combination -htop0
        have hUj_eq : upLimB (update b' pv s) (lowVal P (update b' pv s)) j = upLimB b' (lowVal P b') j := by
          funext u
          unfold upLimB
          by_cases hlt : Cube.weight (Fin.insertNth j true u : Vertex 5) < 4
          · rw [dite_eq_left hlt, dite_eq_left hlt]
            refine update_of_ne (fun he ↦ ?_) s b'
            have hb := congrFun (congrArg Subtype.val he) j
            dsimp only at hb
            rw [v5_ins_same_s3] at hb
            exact (fun h ↦ Bool.noConfusion h) (hb.trans hj_false)
          · rw [dite_eq_right hlt, dite_eq_right hlt]
            by_cases hw4 : Cube.weight (Fin.insertNth j true u : Vertex 5) = 4
            · rw [ite_eq_left hw4, ite_eq_left hw4, hlow_s, hlow_b']
            · rw [ite_eq_right hw4, ite_eq_right hw4]
        have hU0_eq : upLimB (update b' pv s) (lowVal P (update b' pv s)) 0 =
            update (upLimB b' (lowVal P b') 0) v s := by
          funext u
          by_cases huv : u = v
          · subst huv; rw [update_self]; unfold upLimB
            rw [dite_eq_left (wt_ins_true_lt4_s3 0 u hv)]; exact update_self pv s b'
          · rw [update_of_ne huv]; unfold upLimB
            by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4
            · rw [dite_eq_left hlt, dite_eq_left hlt]
              refine update_of_ne (fun he ↦ huv ?_) s b'
              have h1 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 0 x.1) he
              simpa [pv, Fin.removeNth_insertNth] using h1
            · rw [dite_eq_right hlt, dite_eq_right hlt]
              by_cases hw4 : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4
              · rw [ite_eq_left hw4, ite_eq_left hw4, hlow_s, hlow_b']
              · rw [ite_eq_right hw4, ite_eq_right hw4]
        have hc1 := upLimB_topAt_cross_eq hMA hcross b' hreg_b' 0 0 j
        have hc2 := upLimB_topAt_cross_eq hMA hcross (update b' pv s) hreg_s 0 0 j
        unfold topAt at hc1 hc2
        simp only [map_add, map_mul, map_zero, zero_mul, add_zero] at hc1 hc2
        rw [hU0_eq, hUj_eq] at hc2
        have hmul : eval (upLimB b' (lowVal P b') j) (pderiv top4V P) * qCross.eval s = 0 := by
          rw [hev_qCross]
          linear_combination
            eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) * hc2 -
            eval (update (upLimB b' (lowVal P b') 0) v s) (pderiv top4V P) * hc1
        exact hs_cr ((mul_eq_zero.mp hmul).resolve_left hUj_b')
      have ht0 := congrArg (Polynomial.eval t) hqCross0
      rw [Polynomial.eval_zero, hev_qCross] at ht0
      dsimp only [crossPoly]
      rw [map_sub, map_mul, map_mul, eval_subBot, eval_subBot, eval_subBot, eval_subBot,
        eval_upSub 0 b' hlow_b' _ hB_top, eval_upSub 0 b' hlow_b' _ hA_top]
      have hev_upT (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) :
          eval b' (aeval upSubT Q) = eval (update (upLimB b' (lowVal P b') 0) v t) Q := by
        rw [eval_aeval_s3]
        refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQt fun u hu ↦ ?_
        by_cases huv : u = v
        · subst huv; simp [upSubT]
        · rw [update_of_ne huv]; dsimp only [upSubT]; rw [ite_eq_right huv]
          have hle := Cube.CountingCompletion.weight_le u
          have hne4 : Cube.weight u ≠ 4 := fun h4 ↦ hu (eq_top4V_of_wt4_s3 u h4)
          by_cases hu2 : Cube.weight u ≤ 2
          · dsimp only [upSub]; rw [dite_eq_left hu2, eval_X]
            unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_s3 0 u hu2)]
          · have hu3 : Cube.weight u = 3 := by omega
            dsimp only [upSub]; rw [dite_eq_right hu2, eval_C]
            rw [eq_lagW3_of_wt3_s3 u hu3]
            unfold upLimB
            rw [dite_eq_right (by rw [lagW3_wt4_ins_s3]; omega),
              ite_eq_left (lagW3_wt4_ins_s3 0 (lagW3Idx u)), lagW3_missCoord_ins_s3, hlow_b']
      rw [hev_upT _ hB_top, hev_upT _ hA_top]
      exact ht0
    -- Evaluate `crossPoly = 0` at `bw M := if M = bot5V then 0 else w (Fin.removeNth 0 M.1)`!
    let bw : InitialData 4 K := fun M ↦ if M = bot5V then 0 else w (Fin.removeNth 0 M.1)
    have hev := congrArg (MvPolynomial.eval bw) hcross0
    dsimp only [crossPoly] at hev
    rw [map_zero, map_sub, map_mul, map_mul, eval_subBot, eval_subBot, eval_subBot, eval_subBot, sub_eq_zero] at hev
    have hbw0 (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) :
        eval (update bw bot5V 0) (aeval (upSub 0) Q) = eval w (aeval subW3 Q) := by
      rw [eval_aeval_s3, hev_W3 Q hQt]
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQt fun u hu ↦ ?_
      have hle := Cube.CountingCompletion.weight_le u
      have hne4 : Cube.weight u ≠ 4 := fun h4 ↦ hu (eq_top4V_of_wt4_s3 u h4)
      by_cases hu2 : Cube.weight u ≤ 2
      · dsimp only [upSub]; rw [dite_eq_left hu2, ite_eq_right (by omega : Cube.weight u ≠ 3), eval_X]
        have hne : (⟨Fin.insertNth 0 true u, wt_ins_true_lt4_s3 0 u hu2⟩ : InitialVertex 4) ≠ bot5V :=
          fun he ↦ ins_true_ne_bot5V 0 u (congrArg Subtype.val he)
        rw [update_of_ne hne]; dsimp only [bw]; rw [ite_eq_right hne, Fin.removeNth_insertNth]
      · have hu3 : Cube.weight u = 3 := by omega
        dsimp only [upSub]; rw [dite_eq_right hu2, ite_eq_left hu3, eval_C]
    have hbwT (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) :
        eval (update bw bot5V 0) (aeval upSubT Q) = eval (update w v t) (aeval subW3 Q) := by
      rw [eval_aeval_s3, hev_W3 Q hQt]
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQt fun u hu ↦ ?_
      by_cases huv : u = v
      · subst huv; dsimp only [upSubT]; rw [ite_eq_left rfl, eval_C, ite_eq_right (by omega : Cube.weight u ≠ 3), update_self]
      · dsimp only [upSubT]; rw [ite_eq_right huv]
        have hle := Cube.CountingCompletion.weight_le u
        have hne4 : Cube.weight u ≠ 4 := fun h4 ↦ hu (eq_top4V_of_wt4_s3 u h4)
        by_cases hu2 : Cube.weight u ≤ 2
        · dsimp only [upSub]; rw [dite_eq_left hu2, ite_eq_right (by omega : Cube.weight u ≠ 3), eval_X, update_of_ne huv]
          have hne : (⟨Fin.insertNth 0 true u, wt_ins_true_lt4_s3 0 u hu2⟩ : InitialVertex 4) ≠ bot5V :=
            fun he ↦ ins_true_ne_bot5V 0 u (congrArg Subtype.val he)
          rw [update_of_ne hne]; dsimp only [bw]; rw [ite_eq_right hne, Fin.removeNth_insertNth]
        · have hu3 : Cube.weight u = 3 := by omega
          dsimp only [upSub]; rw [dite_eq_right hu2, ite_eq_left hu3, eval_C]
    rw [hbwT _ hB_top, hbw0 _ hA_top, hbw0 _ hB_top, hbwT _ hA_top] at hev
    exact hev
  -- Step 2: Chain `hinv_v` across all 11 coordinates `weight v ≤ 2` to prove `B_c(w) * A_c(w_base) = B_c(w_base) * A_c(w)`!
  have hconst : ∀ w : Vertex 4 → K, eval w B_c * eval w_base A_c = eval w_base B_c * eval w A_c := by
    have hchain (s : Finset (Vertex 4)) (hs : ∀ v ∈ s, Cube.weight v ≤ 2) :
        ∀ w : Vertex 4 → K,
          eval (fun u ↦ if u ∈ s then w u else w_base u) B_c * eval w_base A_c =
            eval w_base B_c * eval (fun u ↦ if u ∈ s then w u else w_base u) A_c := by
      induction s using Finset.induction_on with
      | empty => intro w; simp
      | insert a t hat ih =>
        intro w
        let subMid : Vertex 4 → MvPolynomial (Vertex 4) K := fun u ↦ if u ∈ t then X u else C (w_base u)
        let subIns : Vertex 4 → MvPolynomial (Vertex 4) K := fun u ↦ if u ∈ insert a t then X u else C (w_base u)
        have hsubMid_ne : aeval subMid A_c ≠ 0 := fun h0 ↦ hw_base (by
          have he := congrArg (MvPolynomial.eval w_base) h0
          rw [map_zero, eval_aeval_s3] at he
          have harg : (fun u ↦ eval w_base (subMid u)) = w_base := funext fun u ↦ by dsimp only [subMid]; split_ifs <;> simp
          rwa [harg] at he)
        let Qp : MvPolynomial (Vertex 4) K :=
          aeval subIns B_c * C (eval w_base A_c) - C (eval w_base B_c) * aeval subIns A_c
        have hQp0 : Qp = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hsubMid_ne fun x hx ↦ ?_
          rw [eval_aeval_s3] at hx
          have hargM : (fun u ↦ eval x (subMid u)) = fun u ↦ if u ∈ t then x u else w_base u :=
            funext fun u ↦ by dsimp only [subMid]; split_ifs <;> simp
          have hargI : (fun u ↦ eval x (subIns u)) = update (fun u ↦ if u ∈ t then x u else w_base u) a (x a) :=
            funext fun u ↦ by
              dsimp only [subIns]; by_cases hua : u = a
              · subst hua; simp
              · rw [update_of_ne hua]; by_cases hut : u ∈ t <;> simp [hua, hut]
          rw [hargM] at hx
          have h1 := ih (fun u hu ↦ hs u (Finset.mem_insert_of_mem hu)) x
          have h2 := hinv_v a (hs a (Finset.mem_insert_self a t)) (x a) (fun u ↦ if u ∈ t then x u else w_base u)
          dsimp only [Qp]
          have hEB := eval_aeval_s3 subIns B_c x
          have hEA := eval_aeval_s3 subIns A_c x
          rw [map_sub, map_mul, map_mul, eval_C, eval_C, hEB, hEA, hargI, sub_eq_zero]
          refine mul_right_cancel₀ hx ?_
          linear_combination eval w_base A_c * h2 + eval (update (fun u ↦ if u ∈ t then x u else w_base u) a (x a)) A_c * h1
        have hev := congrArg (MvPolynomial.eval w) hQp0
        dsimp only [Qp] at hev
        have hEBw := eval_aeval_s3 subIns B_c w
        have hEAw := eval_aeval_s3 subIns A_c w
        rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C, hEBw, hEAw, sub_eq_zero] at hev
        have hargW : (fun u ↦ eval w (subIns u)) = fun u ↦ if u ∈ insert a t then w u else w_base u :=
          funext fun u ↦ by dsimp only [subIns]; split_ifs <;> simp
        rwa [hargW] at hev
    intro w
    let le2Set : Finset (Vertex 4) := Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≤ 2)
    have h1 := hchain le2Set (fun v hv ↦ (Finset.mem_filter.mp hv).2) w
    have hagree : ∀ v : Vertex 4, Cube.weight v ≤ 2 → (if v ∈ le2Set then w v else w_base v) = w v :=
      fun v hv ↦ ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    rw [hW3_agree _ hB_top _ w hagree, hW3_agree _ hA_top _ w hagree] at h1
    exact h1
  refine ⟨d, fun w hw3 ↦ ?_⟩
  unfold topAt
  simp only [map_add, map_mul, eval_C]
  have heq_w : (fun v ↦ if Cube.weight v = 3 then c₀ else w v) = w := funext fun v ↦ by
    by_cases h3 : Cube.weight v = 3
    · rw [ite_eq_left h3, eq_lagW3_of_wt3_s3 v h3, hw3 (lagW3Idx v)]
    · rw [ite_eq_right h3]
  have hB_eq : eval w (killVarBT top4V P) = eval w B_c := by rw [hBc_eval, heq_w]
  have hA_eq : eval w (pderiv top4V P) = eval w A_c := by rw [hAc_eval, heq_w]
  rw [hB_eq, hA_eq]
  dsimp only [d]
  have hc := hconst w
  field_simp [hw_base]
  linear_combination hc

/-! ### 3. Complete Elimination of the Step 3 Degenerate Subcase (`step3_kill_div_bot4V_of_Wbot_ne`) -/

private def w2V (i j : Fin 4) : Vertex 4 := fun k ↦ decide (k = i ∨ k = j)

private theorem coprime_indep_var_of_wron_zero [Infinite K]
    {a b : MvPolynomial (Vertex 4) K} (ha : a ≠ 0)
    (hcop : ∀ q : MvPolynomial (Vertex 4) K, q ∣ a → q ∣ b → IsUnit q)
    {v : Vertex 4} (ha_deg : a.degreeOf v ≤ 1) (hb_deg : b.degreeOf v ≤ 1)
    (hw : pderiv v b * a - b * pderiv v a = 0) :
    a.degreeOf v = 0 ∧ b.degreeOf v = 0 := by
  classical
  have ha0 : a.degreeOf v = 0 := by
    by_contra hne
    have hpos : 0 < a.degreeOf v := Nat.pos_of_ne_zero hne
    have h1 : a.degreeOf v = 1 := le_antisymm ha_deg hpos
    -- Pick an irreducible factor `q ∣ a` with `q.degreeOf v = 1`!
    obtain ⟨s, hs_prime, hs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha
    have hex : ∃ q ∈ s, q.degreeOf v ≠ 0 := by
      by_contra hall; push Not at hall
      have hprod0 : s.prod.degreeOf v = 0 := by
        clear hs_prime hs_ass
        induction s using Multiset.induction_on with
        | empty => simp
        | cons p t ih =>
          rw [Multiset.prod_cons]
          exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le v p t.prod).trans (by
            rw [hall p (Multiset.mem_cons_self p t), ih (fun q hq ↦ hall q (Multiset.mem_cons_of_mem hq))]))
      obtain ⟨u, hu⟩ := hs_ass
      obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
      have hle : a.degreeOf v ≤ 0 := by
        rw [← hu, hc]; exact (degreeOf_mul_le v s.prod (C c)).trans (by rw [hprod0, degreeOf_C])
      omega
    obtain ⟨q, hq_mem, hq_deg_ne⟩ := hex
    have hq_prime : Prime q := hs_prime q hq_mem
    have hq_dvd_a : q ∣ a := dvd_trans (Multiset.dvd_prod hq_mem) hs_ass.dvd
    have hq_dvd_prod : q ∣ b * pderiv v a := by
      have hmul : b * pderiv v a = pderiv v b * a := by linear_combination -hw
      rw [hmul]; exact dvd_mul_of_dvd_right hq_dvd_a _
    have hq_not_pd : ¬ q ∣ pderiv v a := fun hd ↦ by
      by_cases hp0 : pderiv v a = 0
      · have hdec := eq_killVarBT_add_X_mul_pderiv ha_deg
        rw [hp0, mul_zero, add_zero] at hdec
        have h0 := degreeOf_killVarBT_self v a
        rw [← hdec] at h0; omega
      · obtain ⟨r, hr⟩ := hd
        have hr_ne : r ≠ 0 := fun h0 ↦ hp0 (by rw [hr, h0, mul_zero])
        have hpd0 : (pderiv v a).degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt ha_deg
        rw [hr, MvPolynomial.degreeOf_mul_eq hq_prime.ne_zero hr_ne] at hpd0
        omega
    exact hq_prime.not_unit (hcop q hq_dvd_a ((hq_prime.dvd_or_dvd hq_dvd_prod).resolve_right hq_not_pd))
  have hp_a : pderiv v a = 0 := by
    ext d; rw [coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases h0 : a.coeff (d + Finsupp.single v 1) = 0
    · simp [h0]
    · exfalso
      have hle := monomial_le_degreeOf v (mem_support_iff.mpr h0)
      rw [ha0, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  rw [hp_a, mul_zero, sub_zero] at hw
  have hp_b : pderiv v b = 0 := (mul_eq_zero.mp hw).resolve_right ha
  have hb0 : b.degreeOf v = 0 := by
    have hdec := eq_killVarBT_add_X_mul_pderiv hb_deg
    rw [hp_b, mul_zero, add_zero] at hdec
    rw [hdec]; exact degreeOf_killVarBT_self v b
  exact ⟨ha0, hb0⟩

set_option maxHeartbeats 800000 in
/-- **Complete Elimination of `X bot4V ∣ topAt c₀ P` whenever `mobiusDisc P bot4V` is nonzero on `{singV 0 = 0}`:**
Closes the Step 3 degenerate subcase (`W_{lagW3 1}|_{singV 0 = 0} = W_{w2(2,3)}|_{singV 0 = 0} = 0`, etc.)
unconditionally over every infinite field `K` (`[Field K] [Infinite K]`)! -/
theorem step3_kill_div_bot4V_of_Wbot_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) {c₀ : K}
    (hbot : ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0)
    (hA_sing0 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hWbot_sing0 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (mobiusDisc P bot4V) ≠ 0)
    (hA_U0_bot : ∃ b : InitialData 4 K, b (initWt1' 0) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
    (hU01_w201 : ∃ b : InitialData 4 K, b (initWt2' 0 1) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 1) (pderiv top4V P) ≠ 0) :
    False := by
  classical
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn P) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V v P).trans (hMA v)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun v ↦
    (degreeOf_killVarBT_le top4V v P).trans (hMA v)
  -- `topAt c₀ P` is nonzero (by irreducibility & full support of `P`), multiaffine, and `top4V`-free!
  have htop_ne : topAt c₀ P ≠ 0 := by
    intro h0
    have hB_eq : killVarBT top4V P = -(C c₀ * pderiv top4V P) := by
      unfold topAt at h0; linear_combination h0
    have hP_fac : P = (X top4V - C c₀) * pderiv top4V P := by
      have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
      calc P = killVarBT top4V P + X top4V * pderiv top4V P := hdec
        _ = -(C c₀ * pderiv top4V P) + X top4V * pderiv top4V P := by rw [hB_eq]
        _ = (X top4V - C c₀) * pderiv top4V P := by ring
    rcases hC.irreducible.isUnit_or_isUnit hP_fac with hlin_u | hpd_u
    · have h1 := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hlin_u
      obtain ⟨k, _, hk⟩ := h1
      have hpd := congrArg (pderiv top4V) hk
      simp [pderiv_X_self] at hpd
    · obtain ⟨k, _, hk⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hpd_u
      have hdeg0 : P.degreeOf bot4V = 0 := by
        rw [hP_fac, hk]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le bot4V _ _).trans ?_)
        rw [degreeOf_C, add_zero]
        exact (degreeOf_sub_le bot4V _ _).trans (max_le (by rw [degreeOf_X_of_ne (by decide)]) (by rw [degreeOf_C]))
      exact mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport bot4V) hdeg0
  have htop_ma : IsMultiAffine (topAt c₀ P) := fun v ↦ by
    unfold topAt
    exact (degreeOf_add_le v _ _).trans (max_le (hB_ma v)
      ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact hA_ma v)))
  have htop_deg_top : (topAt c₀ P).degreeOf top4V = 0 := by
    unfold topAt
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le top4V _ _).trans (max_le (by rw [hB_top])
      ((degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, hA_top]))))
  -- Step 1: On `{b (initWt1' 0) = 0}`, `eval (upLimB b (lowVal P b) k) (topAt c₀ P) = 0` for all `k ≠ 0` and ALL regular `b`!
  have hvan_topAt (k_hit : Fin 5) (hk0 : k_hit ≠ 0) (b : InitialData 4 K)
      (hb0 : b (initWt1' 0) = 0) (hreg : ∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) :
      eval (upLimB b (lowVal P b) k_hit) (topAt c₀ P) = 0 := by
    -- Clear denominators on `{b (initWt1' 0) = 0}` via the nonzero locus `eval (U_0 b) A ≠ 0`!
    -- Even simpler: pick a line `b_t := (1 - t) b + t b₀` (or polynomial in `t` on `b + t * (b₀ - b)`)!
    obtain ⟨b₀, hb₀_z, hreg₀, hAU0⟩ := hA_U0_bot
    let path (t : K) : InitialData 4 K := fun M ↦ b M + t * (b₀ M - b M)
    have hpath0 : path 0 = b := funext fun M ↦ by simp [path]
    have hpath1 : path 1 = b₀ := funext fun M ↦ by simp [path]
    have hpath_z (t : K) : path t (initWt1' 0) = 0 := by simp [path, hb0, hb₀_z]
    -- Cleared polynomial `t ↦ eval (upLimB (path t) (lowVal P (path t)) k) Q * (∏ l ≠ k, A(L_l))` is a univariate polynomial in `t`!
    let lowA_t (l : Fin 5) : Polynomial K :=
      aeval (R := K) (fun M ↦ Polynomial.C (b M) + Polynomial.X * Polynomial.C (b₀ M - b M)) (aeval (lowSub_s3 (K := K) l) (pderiv top4V P))
    let lowB_t (l : Fin 5) : Polynomial K :=
      aeval (R := K) (fun M ↦ Polynomial.C (b M) + Polynomial.X * Polynomial.C (b₀ M - b M)) (aeval (lowSub_s3 (K := K) l) (killVarBT top4V P))
    have hev_path_t (Q : MvPolynomial (InitialVertex 4) K) (t : K) :
        (aeval (R := K) (fun M ↦ Polynomial.C (b M) + Polynomial.X * Polynomial.C (b₀ M - b M)) Q).eval t =
          eval (path t) Q := by
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ M hp₁ =>
        simp only [map_mul, Polynomial.eval_mul, aeval_X, eval_X, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, hp₁, path]
    have hev_lowA_t (l : Fin 5) (t : K) : (lowA_t l).eval t = eval (lower4 (path t) l) (pderiv top4V P) := by
      rw [← eval_lowSub_s3]; exact hev_path_t _ t
    have hev_lowB_t (l : Fin 5) (t : K) : (lowB_t l).eval t = eval (lower4 (path t) l) (killVarBT top4V P) := by
      rw [← eval_lowSub_s3]; exact hev_path_t _ t
    let clUp_t (i : Fin 5) (Q : MvPolynomial (Vertex 4) K) : Polynomial K :=
      ∑ d ∈ Q.support, Polynomial.C (Q.coeff d) *
        ∏ u : Vertex 4,
          if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
            (Polynomial.C (b ⟨Fin.insertNth i true u, hw⟩) +
              Polynomial.X * Polynomial.C (b₀ ⟨Fin.insertNth i true u, hw⟩ - b ⟨Fin.insertNth i true u, hw⟩)) ^ d u
          else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
            let m := missCoord (Fin.insertNth i true u : Vertex 5)
            if d u = 0 then lowA_t m else -lowB_t m
          else 1
    have hev_clUp_t (i : Fin 5) {Q : MvPolynomial (Vertex 4) K} (hQma : IsMultiAffine Q)
        (hQtop : Q.degreeOf top4V = 0) (t : K)
        (hreg_t : ∀ l : Fin 5, eval (lower4 (path t) l) (pderiv top4V P) ≠ 0) :
        (clUp_t i Q).eval t =
          (∏ l ∈ Finset.univ.erase i, eval (lower4 (path t) l) (pderiv top4V P)) *
            eval (upLimB (path t) (lowVal P (path t)) i) Q := by
      have hsum : eval (upLimB (path t) (lowVal P (path t)) i) Q =
          ∑ d ∈ Q.support, Q.coeff d * ∏ u : Vertex 4, (upLimB (path t) (lowVal P (path t)) i u) ^ d u := by
        conv_lhs => rw [Q.as_sum, map_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
        congr 1; rw [← Finset.prod_subset (Finset.subset_univ d.support)]
        · exact Finset.prod_congr rfl fun u _ ↦ by rw [map_pow, eval_X]
        · intro u _ hu; simp [Finsupp.notMem_support_iff.mp hu]
      rw [hsum, Finset.mul_sum]; dsimp only [clUp_t]; rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hden : (∏ u : Vertex 4,
          if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
          then eval (lower4 (path t) (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) =
          ∏ l ∈ Finset.univ.erase i, eval (lower4 (path t) l) (pderiv top4V P) := by
        have hsub : (Finset.univ.image (lagW3 : Fin 4 → Vertex 4)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.prod_subset hsub]
        · rw [Finset.prod_image (fun q₁ _ q₂ _ he ↦ by revert q₁ q₂ he; decide)]
          have hbij : (Finset.univ.erase i) = Finset.univ.image i.succAbove := by
            ext l; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
            exact ⟨fun h ↦ Fin.exists_succAbove_eq h, fun ⟨q, hq⟩ ↦ hq ▸ Fin.succAbove_ne i q⟩
          rw [hbij, Finset.prod_image (fun q₁ _ q₂ _ he ↦ Fin.succAbove_right_injective he)]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rw [ite_eq_left (lagW3_wt4_ins_s3 i q), lagW3_missCoord_ins_s3]
        · intro u _ hu
          have hne3 : Cube.weight u ≠ 3 := fun h3 ↦ hu (Finset.mem_image.mpr ⟨lagW3Idx u, Finset.mem_univ _, (eq_lagW3_of_wt3_s3 u h3).symm⟩)
          rw [ite_eq_right (wt_ins_true_ne4_of_ne3_s3 i u hne3)]
      have hpart : (∏ u : Vertex 4,
          (if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
            (Polynomial.C (b ⟨Fin.insertNth i true u, hw⟩) +
              Polynomial.X * Polynomial.C (b₀ ⟨Fin.insertNth i true u, hw⟩ - b ⟨Fin.insertNth i true u, hw⟩)) ^ d u
          else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
            let m := missCoord (Fin.insertNth i true u : Vertex 5)
            if d u = 0 then lowA_t m else -lowB_t m
          else 1).eval t) =
          (∏ u : Vertex 4,
            if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
            then eval (lower4 (path t) (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) *
          (∏ u : Vertex 4, (upLimB (path t) (lowVal P (path t)) i u) ^ d u) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        by_cases hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4
        · rw [dite_eq_left hlt, ite_eq_right (by omega : Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4), one_mul]
          unfold upLimB; rw [dite_eq_left hlt]; simp [path]
        · rw [dite_eq_right hlt]
          by_cases hw4 : Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
          · rw [ite_eq_left hw4, ite_eq_left hw4]
            set m := missCoord (Fin.insertNth i true u : Vertex 5)
            have hdu : d u = 0 ∨ d u = 1 := by have := (monomial_le_degreeOf u hd).trans (hQma u); omega
            unfold upLimB; rw [dite_eq_right hlt, ite_eq_left hw4]
            rcases hdu with hd0 | hd1
            · rw [ite_eq_left hd0, hd0, pow_zero, mul_one, hev_lowA_t]
            · rw [ite_eq_right (by omega : d u ≠ 0), hd1, pow_one, Polynomial.eval_neg, hev_lowB_t]
              unfold lowVal; dsimp only [m] at *; have hAm := hreg_t (missCoord (Fin.insertNth i true u : Vertex 5)); field_simp [hAm]
          · rw [ite_eq_right hw4, ite_eq_right hw4, one_mul, Polynomial.eval_one]
            have hu_top : u = top4V := eq_top4V_of_ins_true_ge5_s3 i u hlt hw4
            subst hu_top
            have hdu0 : d top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hd).trans (le_of_eq hQtop))
            rw [hdu0, pow_zero]
      rw [hpart, hden]; ring
    have hprod_reg_ne : (∏ l : Fin 5, lowA_t l) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l _ h0 ↦ hreg l ?_
      have he := congrArg (Polynomial.eval 0) h0
      rwa [Polynomial.eval_zero, hev_lowA_t, hpath0] at he
    have hclA0_ne : clUp_t 0 (pderiv top4V P) ≠ 0 := fun h0 ↦ by
      have he := congrArg (Polynomial.eval 1) h0
      rw [Polynomial.eval_zero, hev_clUp_t 0 hA_ma hA_top 1 (by simpa [hpath1] using hreg₀), hpath1] at he
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hreg₀ l) hAU0 he
    have hclTop_zero : clUp_t k_hit (topAt c₀ P) = 0 := by
      by_contra hne
      let bad : Finset K := (∏ l : Fin 5, lowA_t l).roots.toFinset ∪
        (clUp_t 0 (pderiv top4V P)).roots.toFinset ∪ (clUp_t k_hit (topAt c₀ P)).roots.toFinset
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht_reg : ∀ l : Fin 5, eval (lower4 (path t) l) (pderiv top4V P) ≠ 0 := fun l ↦ by
        have h1 : (∏ l' : Fin 5, lowA_t l').eval t ≠ 0 := fun h0 ↦
          ht (Finset.mem_union_left _ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_reg_ne).mpr h0))))
        rw [Polynomial.eval_prod] at h1
        have h2 := Finset.prod_ne_zero_iff.mp h1 l (Finset.mem_univ l)
        rwa [hev_lowA_t] at h2
      have ht_A0 : eval (upLimB (path t) (lowVal P (path t)) 0) (pderiv top4V P) ≠ 0 := by
        have h1 : (clUp_t 0 (pderiv top4V P)).eval t ≠ 0 := fun h0 ↦
          ht (Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hclA0_ne).mpr h0))))
        rw [hev_clUp_t 0 hA_ma hA_top t ht_reg] at h1
        exact right_ne_zero_of_mul h1
      have ht_Top : eval (upLimB (path t) (lowVal P (path t)) k_hit) (topAt c₀ P) ≠ 0 := by
        have h1 : (clUp_t k_hit (topAt c₀ P)).eval t ≠ 0 := fun h0 ↦
          ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0)))
        rw [hev_clUp_t k_hit htop_ma htop_deg_top t ht_reg] at h1
        exact right_ne_zero_of_mul h1
      have hU0_bot : upLimB (path t) (lowVal P (path t)) 0 bot4V = 0 := by
        unfold upLimB; rw [dite_eq_left (by decide : Cube.weight (Fin.insertNth (0 : Fin 5) true bot4V : Vertex 5) < 4)]
        have heq : (⟨Fin.insertNth 0 true bot4V, by decide⟩ : InitialVertex 4) = initWt1' 0 := by decide
        rw [heq]; exact hpath_z t
      have hU0_top0 : eval (upLimB (path t) (lowVal P (path t)) 0) (topAt c₀ P) = 0 := hbot _ hU0_bot
      have hcr := upLimB_topAt_cross_eq hMA hcross (path t) ht_reg c₀ 0 k_hit
      rw [hU0_top0, zero_mul] at hcr
      exact mul_ne_zero ht_Top ht_A0 hcr.symm
    have he0 := congrArg (Polynomial.eval 0) hclTop_zero
    rw [Polynomial.eval_zero, hev_clUp_t k_hit htop_ma htop_deg_top 0 (by simpa [hpath0] using hreg), hpath0] at he0
    exact (mul_eq_zero.mp he0).resolve_left (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hreg l)
  -- Step 2: Master `peel_four_lower_faces` killer on `Z = {initWt1' 0}`!
  have hpeel_kill (k_hit : Fin 5) (hk0 : k_hit ≠ 0) (m : Fin 4 → Fin 5)
      (hm_ne : ∀ r, m r ≠ k_hit) (hm_inj : Function.Injective m)
      (S : Fin 4 → InitialVertex 4)
      (hS_miss : ∀ r, (S r).1 k_hit = false) (hS_notZ : ∀ r, S r ≠ initWt1' 0)
      (hS_in : ∀ r, (S r).1 (m r) = false) (hS_tri : ∀ r s : Fin 4, r < s → (S r).1 (m s) = true)
      (hdisc_ne : ∀ r : Fin 4, m r ≠ 0 →
        ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (mobiusDisc P (Fin.removeNth (m r) (S r).1)) ≠ 0) :
      False := by
    apply htop_ne
    refine peel_four_lower_faces hMA htop_ma htop_deg_top k_hit {initWt1' 0}
      (fun z hz ↦ by
        rw [Finset.mem_singleton.mp hz]
        exact (show ∀ k : Fin 5, k ≠ 0 → (initWt1' 0).1 k = false by decide) k_hit hk0)
      m hm_ne hm_inj S hS_miss (fun r hr ↦ hS_notZ r (Finset.mem_singleton.mp hr)) hS_in hS_tri
      (fun r ↦ ?_) (fun b hb hreg ↦ hvan_topAt k_hit hk0 b (hb _ (Finset.mem_singleton_self _)) hreg)
    -- Construct `b₀` with `b₀ (initWt1' 0) = 0`, all 5 lower faces regular, and `mobiusDisc ≠ 0` at `L_{m r}`!
    let subZ : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
      fun M ↦ if M = initWt1' 0 then 0 else X M
    have eval_subZ (b : InitialData 4 K) (Q : MvPolynomial (InitialVertex 4) K) :
        eval b (aeval subZ Q) = eval (update b (initWt1' 0) 0) Q := by
      rw [eval_aeval_s3]; refine congrArg (fun f ↦ eval f Q) (funext fun M ↦ ?_); dsimp only [subZ]
      by_cases hM : M = initWt1' 0
      · subst hM; simp
      · simp [hM, update_of_ne hM]
    have hlow_ne (l : Fin 5) {Q : MvPolynomial (Vertex 4) K} (hQtop : Q.degreeOf top4V = 0)
        (hQ : if l = 0 then Q ≠ 0 else ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w Q ≠ 0) :
        aeval (R := K) subZ (aeval (lowSub_s3 (K := K) l) Q) ≠ 0 := by
      intro h0
      by_cases hl0 : l = 0
      · subst hl0; rw [if_pos rfl] at hQ
        obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQ
        let b₀ : InitialData 4 K := fun M ↦ if M = initWt1' 0 then 0 else w₀ (Fin.removeNth 0 M.1)
        have he := congrArg (MvPolynomial.eval b₀) h0
        rw [map_zero, eval_subZ, eval_lowSub_s3] at he
        have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 (update b₀ (initWt1' 0) 0) 0 u = w₀ u := fun u hu ↦ by
          have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) false u : Vertex 5) < 4 :=
            wt_ins_false_lt4_of_ne_top4V_s3 0 u hu
          unfold lower4 ext0; rw [dite_eq_left hlt]
          have hne : (⟨Fin.insertNth 0 false u, hlt⟩ : InitialVertex 4) ≠ initWt1' 0 := fun h1 ↦ by
            have hb := congrFun (congrArg Subtype.val h1) 0
            dsimp only at hb
            rw [v5_ins_same_s3] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          rw [update_of_ne hne]; dsimp only [b₀]; rw [ite_eq_right hne, Fin.removeNth_insertNth]
        change eval₂ (RingHom.id K) _ Q = 0 at he
        rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQtop harg] at he; exact hw₀ he
      · rw [if_neg hl0] at hQ
        obtain ⟨w₀, hw₀_s, hw₀⟩ := hQ
        let b₀ : InitialData 4 K := fun M ↦ if M = initWt1' 0 then 0 else w₀ (Fin.removeNth l M.1)
        have he := congrArg (MvPolynomial.eval b₀) h0
        rw [map_zero, eval_subZ, eval_lowSub_s3] at he
        have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 (update b₀ (initWt1' 0) 0) l u = w₀ u := fun u hu ↦ by
          have hlt : Cube.weight (Fin.insertNth l false u : Vertex 5) < 4 :=
            wt_ins_false_lt4_of_ne_top4V_s3 l u hu
          unfold lower4 ext0; rw [dite_eq_left hlt]
          by_cases hus : u = singV 0
          · subst hus
            have heq : (⟨Fin.insertNth l false (singV 0), hlt⟩ : InitialVertex 4) = initWt1' 0 :=
              Subtype.ext ((show ∀ l' : Fin 5, l' ≠ 0 → (Fin.insertNth l' false (singV 0) : Vertex 5) = (initWt1' 0).1 by decide) l hl0)
            rw [heq, update_self, hw₀_s]
          · have hne : (⟨Fin.insertNth l false u, hlt⟩ : InitialVertex 4) ≠ initWt1' 0 := fun h1 ↦ hus (by
              have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth l x.1) h1
              have h3 : Fin.removeNth l (initWt1' 0).1 = singV 0 :=
                (show ∀ l' : Fin 5, l' ≠ 0 → Fin.removeNth l' (initWt1' 0).1 = singV 0 by decide) l hl0
              simpa [Fin.removeNth_insertNth, h3] using h2)
            rw [update_of_ne hne]; dsimp only [b₀]; rw [ite_eq_right hne, Fin.removeNth_insertNth]
        change eval₂ (RingHom.id K) _ Q = 0 at he
        rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQtop harg] at he; exact hw₀ he
    have hA_ne : pderiv top4V P ≠ 0 := fun h0 ↦ by
      obtain ⟨w₀, _, hw₀⟩ := hA_sing0; rw [h0, map_zero] at hw₀; exact hw₀ rfl
    have hdisc_top : (mobiusDisc P (Fin.removeNth (m r) (S r).1)).degreeOf top4V = 0 := by
      unfold mobiusDisc
      refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_mul_le top4V _ _).trans (by rw [hA_top, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hB_top))
      · exact (degreeOf_mul_le top4V _ _).trans (by rw [hB_top, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hA_top))
    have hP_prod_ne : (∏ l : Fin 5, aeval (R := K) subZ (aeval (lowSub_s3 (K := K) l) (pderiv top4V P))) *
        aeval (R := K) subZ (aeval (lowSub_s3 (K := K) (m r)) (mobiusDisc P (Fin.removeNth (m r) (S r).1))) ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hlow_ne l hA_top (by split_ifs; exact hA_ne; exact hA_sing0))
        (hlow_ne (m r) hdisc_top ?_)
      split_ifs with hmr0
      · have hne_top : Fin.removeNth (m r) (S r).1 ≠ top4V := fun htop ↦ by
          have hwt := weight_insertNth_s3 (m r) false (Fin.removeNth (m r) (S r).1)
          have hins : Fin.insertNth (m r) false (Fin.removeNth (m r) (S r).1) = (S r).1 :=
            ins_false_removeNth_s3 (m r) (S r).1 (hS_in r)
          rw [hins, htop, show Cube.weight (top4V : Vertex 4) = 4 by decide] at hwt
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hwt
          exact absurd hwt (ne_of_lt (S r).2)
        exact mobiusDisc_ne_zero_of_allDegCandidate hC hne_top
      · exact hdisc_ne r hmr0
    obtain ⟨b₀, hb₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_prod_ne
    rw [map_mul, map_prod] at hb₀
    refine ⟨update b₀ (initWt1' 0) 0, fun z hz ↦ by rw [Finset.mem_singleton.mp hz, update_self], fun l ↦ ?_, ?_⟩
    · have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hb₀) l (Finset.mem_univ l)
      rwa [eval_subZ, eval_lowSub_s3] at h1
    · have h1 := right_ne_zero_of_mul hb₀
      rwa [eval_subZ, eval_lowSub_s3] at h1
  -- Step 3: Kill `W_{lagW3 1}`, `W_{lagW3 2}`, `W_{lagW3 3}`, and `W_{w2V 1 2}` on `{singV 0 = 0}`!
  have hdead_y1 : ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P (lagW3 1)) = 0 := fun w hw ↦ by
    by_contra hne
    exact hpeel_kill 1 (by decide) ![0, 2, 3, 4] (by decide) (by decide)
      ![edge5' 0 1, edge5' 1 2, edge5' 1 3, edge5' 1 4] (by decide) (by decide) (by decide) (by decide) fun r hr ↦ by
        fin_cases r
        · exact absurd rfl hr
        · exact ⟨w, hw, by simpa [show Fin.removeNth (2 : Fin 5) (edge5' 1 2).1 = lagW3 1 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (3 : Fin 5) (edge5' 1 3).1 = lagW3 1 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (4 : Fin 5) (edge5' 1 4).1 = lagW3 1 by decide] using hne⟩
  have hdead_y3 : ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P (lagW3 3)) = 0 := fun w hw ↦ by
    by_contra hne
    exact hpeel_kill 4 (by decide) ![0, 1, 2, 3] (by decide) (by decide)
      ![edge5' 0 4, edge5' 1 4, edge5' 2 4, edge5' 3 4] (by decide) (by decide) (by decide) (by decide) fun r hr ↦ by
        fin_cases r
        · exact absurd rfl hr
        · exact ⟨w, hw, by simpa [show Fin.removeNth (1 : Fin 5) (edge5' 1 4).1 = lagW3 3 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (2 : Fin 5) (edge5' 2 4).1 = lagW3 3 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (3 : Fin 5) (edge5' 3 4).1 = lagW3 3 by decide] using hne⟩
  have hdead_w12 : ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P (w2V 1 2)) = 0 := fun w hw ↦ by
    by_contra hne
    exact hpeel_kill 4 (by decide) ![0, 1, 2, 3] (by decide) (by decide)
      ![edge5' 0 4, initWt2' 2 3, initWt2' 1 3, initWt2' 1 2] (by decide) (by decide) (by decide) (by decide) fun r hr ↦ by
        fin_cases r
        · exact absurd rfl hr
        · exact ⟨w, hw, by simpa [show Fin.removeNth (1 : Fin 5) (initWt2' 2 3).1 = w2V 1 2 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (2 : Fin 5) (initWt2' 1 3).1 = w2V 1 2 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (3 : Fin 5) (initWt2' 1 2).1 = w2V 1 2 by decide] using hne⟩
  have hdead_y2 : ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P (lagW3 2)) = 0 := fun w hw ↦ by
    by_contra hne
    exact hpeel_kill 2 (by decide) ![0, 3, 4, 1] (by decide) (by decide)
      ![edge5' 0 2, edge5' 2 3, edge5' 2 4, bot5V] (by decide) (by decide) (by decide) (by decide) fun r hr ↦ by
        fin_cases r
        · exact absurd rfl hr
        · exact ⟨w, hw, by simpa [show Fin.removeNth (3 : Fin 5) (edge5' 2 3).1 = lagW3 2 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (4 : Fin 5) (edge5' 2 4).1 = lagW3 2 by decide] using hne⟩
        · obtain ⟨wb, hwb0, hwb⟩ := hWbot_sing0
          exact ⟨wb, hwb0, by simpa [show Fin.removeNth (1 : Fin 5) bot5V.1 = bot4V by decide] using hwb⟩
  -- Step 4: Coprime-factor `A_s = killVarBT (singV 0) A = g_s * a_s`, `B_s = killVarBT (singV 0) B = g_s * b_s`!
  set A_s := killVarBT (singV 0) (pderiv top4V P)
  set B_s := killVarBT (singV 0) (killVarBT top4V P)
  have hAs_ne : A_s ≠ 0 := by
    obtain ⟨w, hw0, hwA⟩ := hA_sing0
    intro h0
    have he := congrArg (MvPolynomial.eval w) h0
    rw [map_zero, eval_killVarBT, show update w (singV 0) 0 = w by rw [← hw0, update_eq_self]] at he
    exact hwA he
  let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Vertex 4) K)
  set g_s := gcd A_s B_s
  obtain ⟨a_s, hAs_fac_raw⟩ := gcd_dvd_left A_s B_s
  obtain ⟨b_s, hBs_fac_raw⟩ := gcd_dvd_right A_s B_s
  have hAs_fac : A_s = g_s * a_s := hAs_fac_raw
  have hBs_fac : B_s = g_s * b_s := hBs_fac_raw
  have hgs_ne : g_s ≠ 0 := left_ne_zero_of_mul (hAs_fac ▸ hAs_ne)
  have has_ne : a_s ≠ 0 := right_ne_zero_of_mul (hAs_fac ▸ hAs_ne)
  have hab_cop : ∀ q : MvPolynomial (Vertex 4) K, q ∣ a_s → q ∣ b_s → IsUnit q := fun q hqa hqb ↦ by
    have hgq : g_s * q ∣ g_s := dvd_gcd (hAs_fac ▸ mul_dvd_mul_left g_s hqa) (hBs_fac ▸ mul_dvd_mul_left g_s hqb)
    obtain ⟨r, hr⟩ := hgq
    have hqr : q * r = 1 := mul_left_cancel₀ hgs_ne (by linear_combination -hr)
    exact isUnit_iff_exists_inv.mpr ⟨r, hqr⟩
  have has_deg (v : Vertex 4) : a_s.degreeOf v ≤ 1 := by
    have h1 := MvPolynomial.degreeOf_mul_eq (n := v) hgs_ne has_ne
    rw [← hAs_fac] at h1
    have h2 : A_s.degreeOf v ≤ 1 := (degreeOf_killVarBT_le (singV 0) v _).trans (hA_ma v)
    omega
  have hbs_deg (v : Vertex 4) : b_s.degreeOf v ≤ 1 := by
    by_cases hbs0 : b_s = 0
    · rw [hbs0, degreeOf_zero]; exact Nat.zero_le 1
    · have h1 := MvPolynomial.degreeOf_mul_eq (n := v) hgs_ne hbs0
      rw [← hBs_fac] at h1
      have h2 : B_s.degreeOf v ≤ 1 := (degreeOf_killVarBT_le (singV 0) v _).trans (hB_ma v)
      omega
  have has_sing0 : a_s.degreeOf (singV 0) = 0 := by
    have h1 := MvPolynomial.degreeOf_mul_eq (n := singV 0) hgs_ne has_ne
    rw [← hAs_fac, degreeOf_killVarBT_self] at h1; omega
  have hbs_sing0 : b_s.degreeOf (singV 0) = 0 := by
    by_cases hbs0 : b_s = 0
    · rw [hbs0, degreeOf_zero]
    · have h1 := MvPolynomial.degreeOf_mul_eq (n := singV 0) hgs_ne hbs0
      rw [← hBs_fac, degreeOf_killVarBT_self] at h1; omega
  have has_top : a_s.degreeOf top4V = 0 := by
    have h1 := MvPolynomial.degreeOf_mul_eq (n := top4V) hgs_ne has_ne
    rw [← hAs_fac] at h1
    have h2 : A_s.degreeOf top4V = 0 := Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le (singV 0) top4V _).trans (le_of_eq hA_top))
    omega
  have hbs_top : b_s.degreeOf top4V = 0 := by
    by_cases hbs0 : b_s = 0
    · rw [hbs0, degreeOf_zero]
    · have h1 := MvPolynomial.degreeOf_mul_eq (n := top4V) hgs_ne hbs0
      rw [← hBs_fac] at h1
      have h2 : B_s.degreeOf top4V = 0 := Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le (singV 0) top4V _).trans (le_of_eq hB_top))
      omega
  have hindep_of_dead {v : Vertex 4} (hv_ne : v ≠ singV 0)
      (hdead : ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P v) = 0) :
      a_s.degreeOf v = 0 ∧ b_s.degreeOf v = 0 := by
    refine coprime_indep_var_of_wron_zero has_ne hab_cop (has_deg v) (hbs_deg v) ?_
    have hmul0 : g_s * g_s * (pderiv v b_s * a_s - b_s * pderiv v a_s) = 0 := by
      refine eq_zero_of_eval_eq_zero_s3 fun w ↦ ?_
      have hw0 := hdead (update w (singV 0) 0) (update_self _ _ _)
      have hpd_comm (Q : MvPolynomial (Vertex 4) K) (hQma : IsMultiAffine Q) :
          eval w (pderiv v (killVarBT (singV 0) Q)) = eval (update w (singV 0) 0) (pderiv v Q) := by
        have h1 := eval_update_of_degreeOf_le_one (hQma v) (update w (singV 0) 0) (w v + 1)
        have h0 := eval_update_of_degreeOf_le_one (hQma v) (update w (singV 0) 0) (w v)
        have h1' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le (singV 0) v Q).trans (hQma v)) w (w v + 1)
        have h0' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le (singV 0) v Q).trans (hQma v)) w (w v)
        rw [eval_killVarBT, eval_killVarBT, update_comm hv_ne, update_comm hv_ne] at h1' h0'
        linear_combination (h1 - h0) - (h1' - h0')
      unfold mobiusDisc at hw0
      rw [map_sub, map_mul, map_mul, ← hpd_comm _ hB_ma, ← hpd_comm _ hA_ma,
        ← eval_killVarBT (singV 0) (pderiv top4V P) w, ← eval_killVarBT (singV 0) (killVarBT top4V P) w] at hw0
      change eval w (pderiv v B_s) * eval w A_s - eval w B_s * eval w (pderiv v A_s) = 0 at hw0
      rw [hAs_fac, hBs_fac, Derivation.leibniz, Derivation.leibniz] at hw0
      simp only [smul_eq_mul, map_add, map_mul, map_sub] at hw0 ⊢
      linear_combination hw0
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hgs_ne hgs_ne)
  have hdeg_y1 := hindep_of_dead (by decide) hdead_y1
  have hdeg_y2 := hindep_of_dead (by decide) hdead_y2
  have hdeg_y3 := hindep_of_dead (by decide) hdead_y3
  have hdeg_w12 := hindep_of_dead (by decide) hdead_w12
  -- Step 5: On `{b (initWt2' 0 1) = 0}`, BOTH `U_0` and `U_1` have `singV 0 = 0`, so `b_s(U_0) a_s(U_1) = b_s(U_1) a_s(U_0)`!
  have hU01_cross (b : InitialData 4 K) (hb : b (initWt2' 0 1) = 0)
      (hreg : ∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0)
      (hA0 : eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
      (hA1 : eval (upLimB b (lowVal P b) 1) (pderiv top4V P) ≠ 0) :
      eval (upLimB b (lowVal P b) 0) b_s * eval (upLimB b (lowVal P b) 1) a_s =
        eval (upLimB b (lowVal P b) 1) b_s * eval (upLimB b (lowVal P b) 0) a_s := by
    have hs0 (i : Fin 5) (hi : i = 0 ∨ i = 1) : upLimB b (lowVal P b) i (singV 0) = 0 := by
      rcases hi with rfl | rfl
      · unfold upLimB; rw [dite_eq_left (by decide)]
        rwa [show (⟨Fin.insertNth 0 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2' 0 1 by decide]
      · unfold upLimB; rw [dite_eq_left (by decide)]
        rwa [show (⟨Fin.insertNth 1 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2' 0 1 by decide]
    have hA_eq (i : Fin 5) (hi : i = 0 ∨ i = 1) :
        eval (upLimB b (lowVal P b) i) (pderiv top4V P) =
          eval (upLimB b (lowVal P b) i) g_s * eval (upLimB b (lowVal P b) i) a_s := by
      rw [← map_mul, ← hAs_fac, eval_killVarBT, ← hs0 i hi, update_eq_self]
    have hB_eq (i : Fin 5) (hi : i = 0 ∨ i = 1) :
        eval (upLimB b (lowVal P b) i) (killVarBT top4V P) =
          eval (upLimB b (lowVal P b) i) g_s * eval (upLimB b (lowVal P b) i) b_s := by
      conv_rhs => rw [← map_mul, ← hBs_fac]
      change eval (upLimB b (lowVal P b) i) (killVarBT top4V P) =
        eval (upLimB b (lowVal P b) i) (killVarBT (singV 0) (killVarBT top4V P))
      conv_rhs => rw [eval_killVarBT, ← hs0 i hi, update_eq_self]
    have hg0 : eval (upLimB b (lowVal P b) 0) g_s ≠ 0 := left_ne_zero_of_mul (hA_eq 0 (Or.inl rfl) ▸ hA0)
    have hg1 : eval (upLimB b (lowVal P b) 1) g_s ≠ 0 := left_ne_zero_of_mul (hA_eq 1 (Or.inr rfl) ▸ hA1)
    have hcr := upLimB_topAt_cross_eq hMA hcross b hreg 0 0 1
    unfold topAt at hcr
    simp only [map_add, map_mul, map_zero, zero_mul, add_zero] at hcr
    rw [hA_eq 0 (Or.inl rfl), hA_eq 1 (Or.inr rfl), hB_eq 0 (Or.inl rfl), hB_eq 1 (Or.inr rfl)] at hcr
    have hfac : eval (upLimB b (lowVal P b) 0) g_s * eval (upLimB b (lowVal P b) 1) g_s *
        (eval (upLimB b (lowVal P b) 0) b_s * eval (upLimB b (lowVal P b) 1) a_s -
         eval (upLimB b (lowVal P b) 1) b_s * eval (upLimB b (lowVal P b) 0) a_s) = 0 := by linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hg0 hg1))
  -- Build cleared polynomial `clUp201 i Q` on `{b (initWt2' 0 1) = 0}`!
  let sub201 : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
    fun M ↦ if M = initWt2' 0 1 then 0 else X M
  have eval_sub201 (b : InitialData 4 K) (Q : MvPolynomial (InitialVertex 4) K) :
      eval b (aeval sub201 Q) = eval (update b (initWt2' 0 1) 0) Q := by
    rw [eval_aeval_s3]; refine congrArg (fun f ↦ eval f Q) (funext fun M ↦ ?_); dsimp only [sub201]
    by_cases hM : M = initWt2' 0 1
    · subst hM; simp
    · simp [hM, update_of_ne hM]
  let clUp (i : Fin 5) (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (InitialVertex 4) K :=
    ∑ d ∈ Q.support, C (Q.coeff d) *
      ∏ u : Vertex 4,
        if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
          (X ⟨Fin.insertNth i true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
        else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
          let m := missCoord (Fin.insertNth i true u : Vertex 5)
          if d u = 0 then aeval (lowSub_s3 m) (pderiv top4V P) else -aeval (lowSub_s3 m) (killVarBT top4V P)
        else 1
  have eval_clUp (i : Fin 5) {Q : MvPolynomial (Vertex 4) K} (hQma : IsMultiAffine Q)
      (hQtop : Q.degreeOf top4V = 0) (b : InitialData 4 K)
      (hreg : ∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) :
      eval b (clUp i Q) =
        (∏ l ∈ Finset.univ.erase i, eval (lower4 b l) (pderiv top4V P)) * eval (upLimB b (lowVal P b) i) Q := by
    have hsum : eval (upLimB b (lowVal P b) i) Q =
        ∑ d ∈ Q.support, Q.coeff d * ∏ u : Vertex 4, (upLimB b (lowVal P b) i u) ^ d u := by
      conv_lhs => rw [Q.as_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
      congr 1; rw [← Finset.prod_subset (Finset.subset_univ d.support)]
      · exact Finset.prod_congr rfl fun u _ ↦ by rw [map_pow, eval_X]
      · intro u _ hu; simp [Finsupp.notMem_support_iff.mp hu]
    rw [hsum, Finset.mul_sum]; dsimp only [clUp]; rw [map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [map_mul, eval_C, map_prod]
    have hden : (∏ u : Vertex 4,
        if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
        then eval (lower4 b (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) =
        ∏ l ∈ Finset.univ.erase i, eval (lower4 b l) (pderiv top4V P) := by
      have hsub : (Finset.univ.image (lagW3 : Fin 4 → Vertex 4)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_image (fun q₁ _ q₂ _ he ↦ by revert q₁ q₂ he; decide)]
        have hbij : (Finset.univ.erase i) = Finset.univ.image i.succAbove := by
          ext l; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
          exact ⟨fun h ↦ Fin.exists_succAbove_eq h, fun ⟨q, hq⟩ ↦ hq ▸ Fin.succAbove_ne i q⟩
        rw [hbij, Finset.prod_image (fun q₁ _ q₂ _ he ↦ Fin.succAbove_right_injective he)]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [ite_eq_left (lagW3_wt4_ins_s3 i q), lagW3_missCoord_ins_s3]
      · intro u _ hu
        have hne3 : Cube.weight u ≠ 3 := fun h3 ↦ hu (Finset.mem_image.mpr ⟨lagW3Idx u, Finset.mem_univ _, (eq_lagW3_of_wt3_s3 u h3).symm⟩)
        have hne4 : Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4 := wt_ins_true_ne4_of_ne3_s3 i u hne3
        rw [ite_eq_right hne4]
    have hpart : (∏ u : Vertex 4,
        eval b (if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
          (X ⟨Fin.insertNth i true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
        else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
          let m := missCoord (Fin.insertNth i true u : Vertex 5)
          if d u = 0 then aeval (lowSub_s3 m) (pderiv top4V P) else -aeval (lowSub_s3 m) (killVarBT top4V P)
        else 1)) =
        (∏ u : Vertex 4,
          if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
          then eval (lower4 b (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) *
        (∏ u : Vertex 4, (upLimB b (lowVal P b) i u) ^ d u) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      by_cases hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4
      · rw [dite_eq_left hlt, ite_eq_right (by omega : Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4), one_mul]
        unfold upLimB; rw [dite_eq_left hlt]; simp
      · rw [dite_eq_right hlt]
        by_cases hw4 : Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
        · rw [ite_eq_left hw4, ite_eq_left hw4]
          set m := missCoord (Fin.insertNth i true u : Vertex 5)
          have hdu : d u = 0 ∨ d u = 1 := by have := (monomial_le_degreeOf u hd).trans (hQma u); omega
          unfold upLimB; rw [dite_eq_right hlt, ite_eq_left hw4]
          rcases hdu with hd0 | hd1
          · rw [ite_eq_left hd0, hd0, pow_zero, mul_one, eval_lowSub_s3]
          · rw [ite_eq_right (by omega : d u ≠ 0), hd1, pow_one, map_neg, eval_lowSub_s3]
            unfold lowVal; dsimp only [m] at *; have hAm := hreg (missCoord (Fin.insertNth i true u : Vertex 5)); field_simp [hAm]
        · rw [ite_eq_right hw4, ite_eq_right hw4, one_mul, map_one]
          have hu_top : u = top4V := eq_top4V_of_ins_true_ge5_s3 i u hlt hw4
          subst hu_top
          have hdu0 : d top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hd).trans (le_of_eq hQtop))
          rw [hdu0, pow_zero]
    rw [hpart, hden]; ring
  -- Nonzero guard on `{b (initWt2' 0 1) = 0}`: all 5 lower `A`, `U_0 A`, `U_1 A`, AND `mobiusDisc P (lagW3 3)` on `L_0`!
  let G201 : MvPolynomial (InitialVertex 4) K :=
    (∏ l : Fin 5, aeval (R := K) sub201 (aeval (lowSub_s3 (K := K) l) (pderiv top4V P))) *
    aeval (R := K) sub201 (clUp 0 (pderiv top4V P)) * aeval (R := K) sub201 (clUp 1 (pderiv top4V P)) *
    aeval (R := K) sub201 (aeval (lowSub_s3 (K := K) 0) (mobiusDisc P (lagW3 3)))
  have hG201_ne : G201 ≠ 0 := by
    obtain ⟨b₀, hb₀_z, hreg₀, hA0₀, hA1₀⟩ := hU01_w201
    have hupd_b₀ : update b₀ (initWt2' 0 1) 0 = b₀ := by rw [← hb₀_z, update_eq_self]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ h0 ↦ ?_) ?_) ?_) ?_
    · have he := congrArg (MvPolynomial.eval b₀) h0
      rw [map_zero, eval_sub201, hupd_b₀, eval_lowSub_s3] at he; exact hreg₀ l he
    · intro h0; have he := congrArg (MvPolynomial.eval b₀) h0
      rw [map_zero, eval_sub201, hupd_b₀, eval_clUp 0 hA_ma hA_top b₀ hreg₀] at he
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hreg₀ l) hA0₀ he
    · intro h0; have he := congrArg (MvPolynomial.eval b₀) h0
      rw [map_zero, eval_sub201, hupd_b₀, eval_clUp 1 hA_ma hA_top b₀ hreg₀] at he
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hreg₀ l) hA1₀ he
    · -- `initWt2' 0 1` has `bit 0 = true` (`∉ L_0`), so `mobiusDisc P (lagW3 3)` on `L_0` is nonzero!
      have hmd_ne := mobiusDisc_ne_zero_of_allDegCandidate hC (by decide : lagW3 3 ≠ top4V)
      obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hmd_ne
      let b₁ : InitialData 4 K := fun M ↦ if M = initWt2' 0 1 then 0 else w₀ (Fin.removeNth 0 M.1)
      intro h0; have he := congrArg (MvPolynomial.eval b₁) h0
      rw [map_zero, eval_sub201, eval_lowSub_s3] at he
      have hmd_top : (mobiusDisc P (lagW3 3)).degreeOf top4V = 0 := by
        unfold mobiusDisc
        refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
        · exact (degreeOf_mul_le top4V _ _).trans (by rw [hA_top, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hB_top))
        · exact (degreeOf_mul_le top4V _ _).trans (by rw [hB_top, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hA_top))
      have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 (update b₁ (initWt2' 0 1) 0) 0 u = w₀ u := fun u hu ↦ by
        have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) false u : Vertex 5) < 4 :=
          wt_ins_false_lt4_of_ne_top4V_s3 0 u hu
        unfold lower4 ext0; rw [dite_eq_left hlt]
        have hne : (⟨Fin.insertNth 0 false u, hlt⟩ : InitialVertex 4) ≠ initWt2' 0 1 := fun h1 ↦ by
          have hb := congrFun (congrArg Subtype.val h1) 0
          dsimp only at hb
          rw [v5_ins_same_s3] at hb; exact (fun h ↦ Bool.noConfusion h) hb
        rw [update_of_ne hne]; dsimp only [b₁]; rw [ite_eq_right hne, Fin.removeNth_insertNth]
      change eval₂ (RingHom.id K) _ _ = 0 at he
      rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hmd_top harg] at he; exact hw₀ he
  -- Helper: agreement on all coordinates not in `{singV 0, top4V, lagW3 1, lagW3 2, lagW3 3, w2V 1 2}` preserves `a_s` and `b_s`!
  have hab_congr (Q : MvPolynomial (Vertex 4) K) (hQ_s0 : Q.degreeOf (singV 0) = 0)
      (hQ_top : Q.degreeOf top4V = 0) (hQ_y1 : Q.degreeOf (lagW3 1) = 0)
      (hQ_y2 : Q.degreeOf (lagW3 2) = 0) (hQ_y3 : Q.degreeOf (lagW3 3) = 0)
      (hQ_w12 : Q.degreeOf (w2V 1 2) = 0) {f g : Vertex 4 → K}
      (hfg : ∀ u : Vertex 4, u ≠ singV 0 → u ≠ top4V → u ≠ lagW3 1 → u ≠ lagW3 2 →
        u ≠ lagW3 3 → u ≠ w2V 1 2 → f u = g u) : eval f Q = eval g Q := by
    have hvars : ∀ u ∈ Q.vars, f u = g u := fun u hu ↦ by
      have hne0 : Q.degreeOf u ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hu
      exact hfg u (fun h ↦ hne0 (h ▸ hQ_s0)) (fun h ↦ hne0 (h ▸ hQ_top)) (fun h ↦ hne0 (h ▸ hQ_y1))
        (fun h ↦ hne0 (h ▸ hQ_y2)) (fun h ↦ hne0 (h ▸ hQ_y3)) (fun h ↦ hne0 (h ▸ hQ_w12))
    rw [Q.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
    congr 1; exact Finset.prod_congr rfl fun u hu ↦ by rw [hvars u (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hu⟩)]
  -- Step 6: Kill `lagW3 0` from `a_s, b_s` by varying `p₁ := edge5' 0 4` on `{b (initWt2' 0 1) = 0}`!
  have hdeg_y0 : a_s.degreeOf (lagW3 0) = 0 ∧ b_s.degreeOf (lagW3 0) = 0 := by
    refine coprime_indep_var_of_wron_zero has_ne hab_cop (has_deg (lagW3 0)) (hbs_deg (lagW3 0)) ?_
    set W0 := pderiv (lagW3 0) b_s * a_s - b_s * pderiv (lagW3 0) a_s
    have hW0_zero_at_U1 (b : InitialData 4 K) (hbG : eval b G201 ≠ 0) :
        eval (upLimB (update b (initWt2' 0 1) 0) (lowVal P (update b (initWt2' 0 1) 0)) 1) W0 = 0 := by
      set b' := update b (initWt2' 0 1) 0
      have hbG_split := hbG; dsimp only [G201] at hbG_split
      simp only [map_mul, map_prod] at hbG_split
      have hreg_b' (l : Fin 5) : eval (lower4 b' l) (pderiv top4V P) ≠ 0 := by
        have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG_split))) l (Finset.mem_univ l)
        rwa [eval_sub201, eval_lowSub_s3] at h1
      have hA0_b' : eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG_split))
        rw [eval_sub201, eval_clUp 0 hA_ma hA_top b' hreg_b'] at h1; exact right_ne_zero_of_mul h1
      have hA1_b' : eval (upLimB b' (lowVal P b') 1) (pderiv top4V P) ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hbG_split)
        rw [eval_sub201, eval_clUp 1 hA_ma hA_top b' hreg_b'] at h1; exact right_ne_zero_of_mul h1
      have hdisc0_b' : eval (lower4 b' 0) (mobiusDisc P (lagW3 3)) ≠ 0 := by
        have h1 := right_ne_zero_of_mul hbG_split
        rwa [eval_sub201, eval_lowSub_s3] at h1
      -- Pick `t₁ ≠ t₂` for `p₁ = edge5' 0 4` avoiding roots of `G201(update b' p₁ t)` with `Z_0(t₁) ≠ Z_0(t₂)`!
      set p₁ : InitialVertex 4 := edge5' 0 4
      let qG : Polynomial K := aeval (R := K) (fun M ↦ if M = p₁ then Polynomial.X else Polynomial.C (b' M)) G201
      have hev_qG (t : K) : qG.eval t = eval (update b' p₁ t) G201 := by
        dsimp only [qG]
        generalize G201 = Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p M hp =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp, eval_X]
          by_cases hM : M = p₁
          · subst hM; simp
          · simp [hM, update_of_ne hM]
      have hqG_ne : qG ≠ 0 := fun h0 ↦ hbG (by
        have he := congrArg (Polynomial.eval (b' p₁)) h0
        rw [Polynomial.eval_zero, hev_qG, update_eq_self] at he
        have heq : eval b' G201 = eval b G201 := by
          dsimp only [G201]
          simp only [map_mul, map_prod, eval_sub201, b', update_idem]
        rwa [heq] at he)
      obtain ⟨t₁, t₂, ht₁_bad, ht₂_bad, _, _, hZ_ne⟩ :=
        exists_two_mobius_vals_avoiding (hA_ma (lagW3 3)) (hB_ma (lagW3 3)) hdisc0_b' qG.roots.toFinset
      have hstep_t (t : K) (ht_not : t ∉ qG.roots.toFinset) :
          eval (upLimB b' (lowVal P b') 0) b_s *
            eval (update (upLimB b' (lowVal P b') 1) (lagW3 0)
              (-eval (update (lower4 b' 0) (lagW3 3) t) (killVarBT top4V P) /
                eval (update (lower4 b' 0) (lagW3 3) t) (pderiv top4V P))) a_s =
          eval (update (upLimB b' (lowVal P b') 1) (lagW3 0)
              (-eval (update (lower4 b' 0) (lagW3 3) t) (killVarBT top4V P) /
                eval (update (lower4 b' 0) (lagW3 3) t) (pderiv top4V P))) b_s *
            eval (upLimB b' (lowVal P b') 0) a_s := by
        have htG : eval (update b' p₁ t) G201 ≠ 0 := fun h0 ↦
          ht_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqG_ne).mpr (by rw [Polynomial.IsRoot, hev_qG]; exact h0)))
        set bt := update b' p₁ t
        have hbt_201 : bt (initWt2' 0 1) = 0 := by
          dsimp only [bt, b']
          rw [update_of_ne (show initWt2' 0 1 ≠ p₁ from by dsimp only [p₁]; decide), update_self]
        have hbt_upd : update bt (initWt2' 0 1) 0 = bt := by rw [← hbt_201, update_eq_self]
        have hbt_split := htG; dsimp only [G201] at hbt_split; simp only [map_mul, map_prod] at hbt_split
        have hreg_bt (l : Fin 5) : eval (lower4 bt l) (pderiv top4V P) ≠ 0 := by
          have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbt_split))) l (Finset.mem_univ l)
          rwa [eval_sub201, hbt_upd, eval_lowSub_s3] at h1
        have hA0_bt : eval (upLimB bt (lowVal P bt) 0) (pderiv top4V P) ≠ 0 := by
          have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbt_split))
          rw [eval_sub201, hbt_upd, eval_clUp 0 hA_ma hA_top bt hreg_bt] at h1; exact right_ne_zero_of_mul h1
        have hA1_bt : eval (upLimB bt (lowVal P bt) 1) (pderiv top4V P) ≠ 0 := by
          have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hbt_split)
          rw [eval_sub201, hbt_upd, eval_clUp 1 hA_ma hA_top bt hreg_bt] at h1; exact right_ne_zero_of_mul h1
        have hcr := hU01_cross bt hbt_201 hreg_bt hA0_bt hA1_bt
        have hL0_eq : lower4 bt 0 = update (lower4 b' 0) (lagW3 3) t := by
          funext u
          by_cases hu : u = lagW3 3
          · subst hu; rw [update_self]; unfold lower4 ext0; dsimp only [bt]
            rw [dite_eq_left (by decide), show (⟨Fin.insertNth 0 false (lagW3 3), by decide⟩ : InitialVertex 4) = p₁ from Subtype.ext (by dsimp only [p₁]; decide), update_self]
          · rw [update_of_ne hu]; unfold lower4 ext0
            by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) false u : Vertex 5) < 4
            · rw [dite_eq_left hlt, dite_eq_left hlt]; dsimp only [bt]
              refine update_of_ne (fun h1 ↦ hu ?_) t b'
              have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 0 x.1) h1
              have h3 : Fin.removeNth 0 p₁.1 = lagW3 3 := by dsimp only [p₁]; decide
              simpa [Fin.removeNth_insertNth, h3] using h2
            · rw [dite_eq_right hlt, dite_eq_right hlt]
        have hL1_eq : lower4 bt 1 = lower4 b' 1 := by
          funext u; unfold lower4 ext0
          by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) false u : Vertex 5) < 4
          · rw [dite_eq_left hlt, dite_eq_left hlt]; dsimp only [bt]
            refine update_of_ne (fun h1 ↦ ?_) t b'
            have hb := congrFun (congrArg Subtype.val h1) 1
            dsimp only at hb
            rw [v5_ins_same_s3] at hb; exact (fun h ↦ Bool.noConfusion h) (hb.trans (by dsimp only [p₁]))
          · rw [dite_eq_right hlt, dite_eq_right hlt]
        have hU0_agree (u : Vertex 4) (_ : u ≠ singV 0) (hut : u ≠ top4V) (hu1 : u ≠ lagW3 1)
            (hu2 : u ≠ lagW3 2) (hu3 : u ≠ lagW3 3) (_ : u ≠ w2V 1 2) :
            upLimB bt (lowVal P bt) 0 u = upLimB b' (lowVal P b') 0 u := by
          by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4
          · unfold upLimB; rw [dite_eq_left hlt, dite_eq_left hlt]; dsimp only [bt]
            refine update_of_ne (fun h1 ↦ ?_) t b'
            have hb := congrFun (congrArg Subtype.val h1) 0
            dsimp only at hb
            rw [v5_ins_same_s3] at hb; exact (fun h ↦ Bool.noConfusion h) (hb.trans (by dsimp only [p₁]))
          · have hu0 : u = lagW3 0 := by
              have h3 : Cube.weight u = 3 := wt_eq3_of_ins_true_nlt4_ne_top4V_s3 0 u hut hlt
              have hq := eq_lagW3_of_wt3_s3 u h3
              have hqc : lagW3Idx u = 0 ∨ lagW3Idx u = 1 ∨ lagW3Idx u = 2 ∨ lagW3Idx u = 3 :=
                (show ∀ u' : Vertex 4, lagW3Idx u' = 0 ∨ lagW3Idx u' = 1 ∨ lagW3Idx u' = 2 ∨ lagW3Idx u' = 3 by decide) u
              rcases hqc with h0 | h1 | h2 | h3'
              · rw [h0] at hq; exact hq
              · rw [h1] at hq; exact absurd hq hu1
              · rw [h2] at hq; exact absurd hq hu2
              · rw [h3'] at hq; exact absurd hq hu3
            subst hu0; unfold upLimB
            rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
              show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 0) : Vertex 5) = 1 by decide]
            unfold lowVal; rw [hL1_eq]
        have hU1_agree (u : Vertex 4) (_ : u ≠ singV 0) (hut : u ≠ top4V) (hu1 : u ≠ lagW3 1)
            (hu2 : u ≠ lagW3 2) (hu3 : u ≠ lagW3 3) (huw : u ≠ w2V 1 2) :
            upLimB bt (lowVal P bt) 1 u =
              update (upLimB b' (lowVal P b') 1) (lagW3 0)
                (-eval (update (lower4 b' 0) (lagW3 3) t) (killVarBT top4V P) /
                  eval (update (lower4 b' 0) (lagW3 3) t) (pderiv top4V P)) u := by
          by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true u : Vertex 5) < 4
          · have hu_ne0 : u ≠ lagW3 0 := fun h0 ↦ by subst h0; exact absurd hlt (by decide)
            rw [update_of_ne hu_ne0]; unfold upLimB; rw [dite_eq_left hlt, dite_eq_left hlt]; dsimp only [bt]
            refine update_of_ne (fun h1 ↦ huw ?_) t b'
            have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 1 x.1) h1
            have h3 : Fin.removeNth 1 p₁.1 = w2V 1 2 := by dsimp only [p₁]; decide
            simpa [Fin.removeNth_insertNth, h3] using h2
          · have hu0 : u = lagW3 0 := by
              have h3 : Cube.weight u = 3 := wt_eq3_of_ins_true_nlt4_ne_top4V_s3 1 u hut hlt
              have hq := eq_lagW3_of_wt3_s3 u h3
              have hqc : lagW3Idx u = 0 ∨ lagW3Idx u = 1 ∨ lagW3Idx u = 2 ∨ lagW3Idx u = 3 :=
                (show ∀ u' : Vertex 4, lagW3Idx u' = 0 ∨ lagW3Idx u' = 1 ∨ lagW3Idx u' = 2 ∨ lagW3Idx u' = 3 by decide) u
              rcases hqc with h0 | h1 | h2 | h3'
              · rw [h0] at hq; exact hq
              · rw [h1] at hq; exact absurd hq hu1
              · rw [h2] at hq; exact absurd hq hu2
              · rw [h3'] at hq; exact absurd hq hu3
            subst hu0; rw [update_self]; unfold upLimB
            rw [dite_eq_right (by decide), ite_eq_left (by decide),
              show missCoord (Fin.insertNth (1 : Fin 5) true (lagW3 0) : Vertex 5) = 0 by decide]
            unfold lowVal; rw [hL0_eq]
        rw [hab_congr b_s hbs_sing0 hbs_top hdeg_y1.2 hdeg_y2.2 hdeg_y3.2 hdeg_w12.2 hU0_agree,
          hab_congr a_s has_sing0 has_top hdeg_y1.1 hdeg_y2.1 hdeg_y3.1 hdeg_w12.1 hU0_agree,
          hab_congr b_s hbs_sing0 hbs_top hdeg_y1.2 hdeg_y2.2 hdeg_y3.2 hdeg_w12.2 hU1_agree,
          hab_congr a_s has_sing0 has_top hdeg_y1.1 hdeg_y2.1 hdeg_y3.1 hdeg_w12.1 hU1_agree] at hcr
        exact hcr
      have hc1 := hstep_t t₁ ht₁_bad
      have hc2 := hstep_t t₂ ht₂_bad
      have ha0_ne : eval (upLimB b' (lowVal P b') 0) a_s ≠ 0 := by
        have hs0 : upLimB b' (lowVal P b') 0 (singV 0) = 0 := by
          unfold upLimB; dsimp only [b']; rw [dite_eq_left (by decide)]
          rw [show (⟨Fin.insertNth 0 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2' 0 1 by decide, update_self]
        have h1 : eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) =
            eval (upLimB b' (lowVal P b') 0) g_s * eval (upLimB b' (lowVal P b') 0) a_s := by
          rw [← map_mul, ← hAs_fac, eval_killVarBT, ← hs0, update_eq_self]
        exact right_ne_zero_of_mul (h1 ▸ hA0_b')
      set z₁ := -eval (update (lower4 b' 0) (lagW3 3) t₁) (killVarBT top4V P) /
        eval (update (lower4 b' 0) (lagW3 3) t₁) (pderiv top4V P)
      set z₂ := -eval (update (lower4 b' 0) (lagW3 3) t₂) (killVarBT top4V P) /
        eval (update (lower4 b' 0) (lagW3 3) t₂) (pderiv top4V P)
      set u1 := upLimB b' (lowVal P b') 1
      have hcr12 : eval (update u1 (lagW3 0) z₁) b_s * eval (update u1 (lagW3 0) z₂) a_s =
          eval (update u1 (lagW3 0) z₂) b_s * eval (update u1 (lagW3 0) z₁) a_s := by
        have hmul : eval (upLimB b' (lowVal P b') 0) a_s *
            (eval (update u1 (lagW3 0) z₁) b_s * eval (update u1 (lagW3 0) z₂) a_s -
             eval (update u1 (lagW3 0) z₂) b_s * eval (update u1 (lagW3 0) z₁) a_s) = 0 := by
          linear_combination eval (update u1 (lagW3 0) z₂) a_s * (-hc1) + eval (update u1 (lagW3 0) z₁) a_s * hc2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha0_ne)
      have ha1 := eval_update_of_degreeOf_le_one (has_deg (lagW3 0)) u1 z₁
      have ha2 := eval_update_of_degreeOf_le_one (has_deg (lagW3 0)) u1 z₂
      have hb1 := eval_update_of_degreeOf_le_one (hbs_deg (lagW3 0)) u1 z₁
      have hb2 := eval_update_of_degreeOf_le_one (hbs_deg (lagW3 0)) u1 z₂
      have ha_self := eval_update_of_degreeOf_le_one (has_deg (lagW3 0)) u1 (u1 (lagW3 0))
      have hb_self := eval_update_of_degreeOf_le_one (hbs_deg (lagW3 0)) u1 (u1 (lagW3 0))
      rw [update_eq_self] at ha_self hb_self
      have hfac : (z₁ - z₂) * eval u1 W0 = 0 := by
        dsimp only [W0]; rw [map_sub, map_mul, map_mul]
        rw [ha1, ha2, hb1, hb2] at hcr12
        rw [ha_self, hb_self]
        linear_combination hcr12
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hZ_ne)
    -- Now `W0` only depends on direct coords of `U_1` (`≠ singV 0, w2V 1 2`) and `lagW3 0` (`Z_0`, which is 100% free of `initWt2' 0 1`!),
    -- and `W0.degreeOf (lagW3 0) = 0`! So `W0` ONLY depends on direct coords of `U_1` (`≠ singV 0, w2V 1 2`), hence `W0 = 0`!
    have hW0_deg0 (u : Vertex 4) (hu : u = singV 0 ∨ u = top4V ∨ u = lagW3 0 ∨ u = lagW3 1 ∨ u = lagW3 2 ∨ u = lagW3 3 ∨ u = w2V 1 2) :
        W0.degreeOf u = 0 := by
      have hd_ab : a_s.degreeOf u = 0 ∧ b_s.degreeOf u = 0 ∨ u = lagW3 0 := by
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨has_sing0, hbs_sing0⟩
        · exact Or.inl ⟨has_top, hbs_top⟩
        · exact Or.inr rfl
        · exact Or.inl hdeg_y1
        · exact Or.inl hdeg_y2
        · exact Or.inl hdeg_y3
        · exact Or.inl hdeg_w12
      dsimp only [W0]
      rcases hd_ab with ⟨ha0, hb0⟩ | rfl
      · refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le u _ _).trans (max_le ?_ ?_))
        · exact (degreeOf_mul_le u _ _).trans (by rw [ha0, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hb0))
        · exact (degreeOf_mul_le u _ _).trans (by rw [hb0, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq ha0))
      · -- Rewrite `W0 = pderiv (lagW3 0) b_s * killVarBT (lagW3 0) a_s - killVarBT (lagW3 0) b_s * pderiv (lagW3 0) a_s`!
        have hW0_eq : pderiv (lagW3 0) b_s * a_s - b_s * pderiv (lagW3 0) a_s =
            pderiv (lagW3 0) b_s * killVarBT (lagW3 0) a_s - killVarBT (lagW3 0) b_s * pderiv (lagW3 0) a_s := by
          have ha_d := eq_killVarBT_add_X_mul_pderiv (has_deg (lagW3 0))
          have hb_d := eq_killVarBT_add_X_mul_pderiv (hbs_deg (lagW3 0))
          linear_combination pderiv (lagW3 0) b_s * ha_d - pderiv (lagW3 0) a_s * hb_d
        rw [hW0_eq]
        refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (lagW3 0) _ _).trans (max_le ?_ ?_))
        · exact (degreeOf_mul_le (lagW3 0) _ _).trans (by rw [degreeOf_pderiv_self_eq_zero_bt (hbs_deg _), degreeOf_killVarBT_self])
        · exact (degreeOf_mul_le (lagW3 0) _ _).trans (by rw [degreeOf_killVarBT_self, degreeOf_pderiv_self_eq_zero_bt (has_deg _)])
    -- Since `W0` only depends on direct coords of `U_1` (`≠ singV 0, w2V 1 2`), pull back `G201` to `Vertex 4` via `U_1`!
    obtain ⟨b₀, hb₀G⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG201_ne
    let emb1 (f : Vertex 4 → K) : InitialData 4 K := fun M ↦
      if M.1 1 = true then f (Fin.removeNth 1 M.1) else b₀ M
    let G_on_f : MvPolynomial (Vertex 4) K :=
      aeval (fun M : InitialVertex 4 ↦ if M.1 1 = true then X (Fin.removeNth 1 M.1) else C (b₀ M)) G201
    have hev_Gf (f : Vertex 4 → K) : eval f G_on_f = eval (emb1 f) G201 := by
      rw [eval_aeval_s3]; refine congrArg (fun g ↦ eval g G201) (funext fun M ↦ ?_); dsimp only [emb1]
      by_cases h1 : M.1 1 = true <;> simp [h1]
    have hGf_ne : G_on_f ≠ 0 := fun h0 ↦ hb₀G (by
      let f₀ : Vertex 4 → K := fun u ↦
        if hu : Cube.weight (Fin.insertNth (1 : Fin 5) true u : Vertex 5) < 4 then b₀ ⟨Fin.insertNth 1 true u, hu⟩ else 0
      have he := congrArg (MvPolynomial.eval f₀) h0; rw [map_zero, hev_Gf] at he
      have hemb : emb1 f₀ = b₀ := by
        funext M; dsimp only [emb1, f₀]
        by_cases h1 : M.1 1 = true
        · rw [ite_eq_left h1]
          have hins : Fin.insertNth (1 : Fin 5) true (Fin.removeNth 1 M.1) = M.1 :=
            ins_true_removeNth_s3 1 M.1 h1
          rw [dite_eq_left (by rw [hins]; exact M.2)]; exact congrArg b₀ (Subtype.ext hins)
        · rw [ite_eq_right h1]
      rwa [hemb] at he)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGf_ne fun f hf ↦ ?_
    rw [hev_Gf] at hf
    have h0 := hW0_zero_at_U1 (emb1 f) hf
    rw [← h0]
    have hvars : ∀ u ∈ W0.vars, f u = upLimB (update (emb1 f) (initWt2' 0 1) 0) (lowVal P (update (emb1 f) (initWt2' 0 1) 0)) 1 u := fun u hu ↦ by
      have hne0 : W0.degreeOf u ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hu
      have hus0 : u ≠ singV 0 := fun h ↦ hne0 (h ▸ hW0_deg0 _ (Or.inl rfl))
      have hut : u ≠ top4V := fun h ↦ hne0 (h ▸ hW0_deg0 _ (Or.inr (Or.inl rfl)))
      have hu3 : Cube.weight u ≠ 3 := fun h3 ↦ by
        have hq := eq_lagW3_of_wt3_s3 u h3
        have hqc : lagW3Idx u = 0 ∨ lagW3Idx u = 1 ∨ lagW3Idx u = 2 ∨ lagW3Idx u = 3 :=
          (show ∀ u' : Vertex 4, lagW3Idx u' = 0 ∨ lagW3Idx u' = 1 ∨ lagW3Idx u' = 2 ∨ lagW3Idx u' = 3 by decide) u
        rcases hqc with h0 | h1 | h2 | h3'
        · rw [h0] at hq; exact hne0 (hq ▸ hW0_deg0 _ (Or.inr (Or.inr (Or.inl rfl))))
        · rw [h1] at hq; exact hne0 (hq ▸ hW0_deg0 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · rw [h2] at hq; exact hne0 (hq ▸ hW0_deg0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · rw [h3'] at hq; exact hne0 (hq ▸ hW0_deg0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      have hle := Cube.CountingCompletion.weight_le u
      have hu4 : Cube.weight u ≠ 4 := fun h4 ↦ hut (eq_top4V_of_wt4_s3 u h4)
      have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true u : Vertex 5) < 4 := wt_ins_true_lt4_s3 1 u (by omega)
      unfold upLimB; rw [dite_eq_left hlt]
      have hne201 : (⟨Fin.insertNth 1 true u, hlt⟩ : InitialVertex 4) ≠ initWt2' 0 1 := fun h1 ↦ hus0 (by
        have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 1 x.1) h1
        have h3 : Fin.removeNth 1 (initWt2' 0 1).1 = singV 0 := by decide
        simpa [Fin.removeNth_insertNth, h3] using h2)
      rw [update_of_ne hne201]; dsimp only [emb1]
      rw [ite_eq_left (v5_ins_same_s3 1 true u), Fin.removeNth_insertNth]
    rw [W0.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
    congr 1; exact Finset.prod_congr rfl fun u hu ↦ by rw [hvars u (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hu⟩)]
  -- Step 7: Now ALL FOUR `lagW3 0..3` are dead from `a_s, b_s`!
  -- Vary `p₂ := initWt1' 0` on `{b (initWt2' 0 1) = 0}` to kill `bot4V` from `a_s, b_s`, contradicting `hWbot_sing0`!
  have hdeg_bot : a_s.degreeOf bot4V = 0 ∧ b_s.degreeOf bot4V = 0 := by
    refine coprime_indep_var_of_wron_zero has_ne hab_cop (has_deg bot4V) (hbs_deg bot4V) ?_
    set Wb := pderiv bot4V b_s * a_s - b_s * pderiv bot4V a_s
    have hWb_deg0 (u : Vertex 4) (hu : u = singV 0 ∨ u = top4V ∨ u = bot4V ∨ u = lagW3 0 ∨ u = lagW3 1 ∨ u = lagW3 2 ∨ u = lagW3 3) :
        Wb.degreeOf u = 0 := by
      dsimp only [Wb]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (singV 0) _ _).trans (max_le
          ((degreeOf_mul_le _ _ _).trans (by rw [has_sing0, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hbs_sing0)))
          ((degreeOf_mul_le _ _ _).trans (by rw [hbs_sing0, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq has_sing0)))))
      · refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le
          ((degreeOf_mul_le _ _ _).trans (by rw [has_top, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hbs_top)))
          ((degreeOf_mul_le _ _ _).trans (by rw [hbs_top, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq has_top)))))
      · have hWb_eq : pderiv bot4V b_s * a_s - b_s * pderiv bot4V a_s =
            pderiv bot4V b_s * killVarBT bot4V a_s - killVarBT bot4V b_s * pderiv bot4V a_s := by
          have ha_d := eq_killVarBT_add_X_mul_pderiv (has_deg bot4V)
          have hb_d := eq_killVarBT_add_X_mul_pderiv (hbs_deg bot4V)
          linear_combination pderiv bot4V b_s * ha_d - pderiv bot4V a_s * hb_d
        rw [hWb_eq]
        refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le bot4V _ _).trans (max_le
          ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_pderiv_self_eq_zero_bt (hbs_deg _), degreeOf_killVarBT_self]))
          ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_killVarBT_self, degreeOf_pderiv_self_eq_zero_bt (has_deg _)]))))
      · refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (lagW3 0) _ _).trans (max_le
          ((degreeOf_mul_le _ _ _).trans (by rw [hdeg_y0.1, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hdeg_y0.2)))
          ((degreeOf_mul_le _ _ _).trans (by rw [hdeg_y0.2, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hdeg_y0.1)))))
      · refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (lagW3 1) _ _).trans (max_le
          ((degreeOf_mul_le _ _ _).trans (by rw [hdeg_y1.1, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hdeg_y1.2)))
          ((degreeOf_mul_le _ _ _).trans (by rw [hdeg_y1.2, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hdeg_y1.1)))))
      · refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (lagW3 2) _ _).trans (max_le
          ((degreeOf_mul_le _ _ _).trans (by rw [hdeg_y2.1, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hdeg_y2.2)))
          ((degreeOf_mul_le _ _ _).trans (by rw [hdeg_y2.2, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hdeg_y2.1)))))
      · refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (lagW3 3) _ _).trans (max_le
          ((degreeOf_mul_le _ _ _).trans (by rw [hdeg_y3.1, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hdeg_y3.2)))
          ((degreeOf_mul_le _ _ _).trans (by rw [hdeg_y3.2, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hdeg_y3.1)))))
    have hWb_at_U0 (b : InitialData 4 K) (hbG : eval b G201 ≠ 0) :
        eval (upLimB (update b (initWt2' 0 1) 0) (lowVal P (update b (initWt2' 0 1) 0)) 0) Wb = 0 := by
      set b' := update b (initWt2' 0 1) 0
      set p₂ : InitialVertex 4 := initWt1' 0
      have hbG_split := hbG; dsimp only [G201] at hbG_split; simp only [map_mul, map_prod] at hbG_split
      have hreg_b' (l : Fin 5) : eval (lower4 b' l) (pderiv top4V P) ≠ 0 := by
        have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG_split))) l (Finset.mem_univ l)
        rwa [eval_sub201, eval_lowSub_s3] at h1
      have hA0_b' : eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG_split))
        rw [eval_sub201, eval_clUp 0 hA_ma hA_top b' hreg_b'] at h1; exact right_ne_zero_of_mul h1
      have hA1_b' : eval (upLimB b' (lowVal P b') 1) (pderiv top4V P) ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hbG_split)
        rw [eval_sub201, eval_clUp 1 hA_ma hA_top b' hreg_b'] at h1; exact right_ne_zero_of_mul h1
      have ha1_ne : eval (upLimB b' (lowVal P b') 1) a_s ≠ 0 := by
        have hs0 : upLimB b' (lowVal P b') 1 (singV 0) = 0 := by
          unfold upLimB; dsimp only [b']; rw [dite_eq_left (by decide)]
          rw [show (⟨Fin.insertNth 1 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2' 0 1 by decide, update_self]
        have h1 : eval (upLimB b' (lowVal P b') 1) (pderiv top4V P) =
            eval (upLimB b' (lowVal P b') 1) g_s * eval (upLimB b' (lowVal P b') 1) a_s := by
          rw [← map_mul, ← hAs_fac, eval_killVarBT, ← hs0, update_eq_self]
        exact right_ne_zero_of_mul (h1 ▸ hA1_b')
      let qG : Polynomial K := aeval (R := K) (fun M ↦ if M = p₂ then Polynomial.X else Polynomial.C (b' M)) G201
      have hev_qG (t : K) : qG.eval t = eval (update b' p₂ t) G201 := by
        dsimp only [qG]
        generalize G201 = Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p M hp =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp, eval_X]
          by_cases hM : M = p₂
          · subst hM; simp
          · simp [hM, update_of_ne hM]
      have hqG_ne : qG ≠ 0 := fun h0 ↦ hbG (by
        have he := congrArg (Polynomial.eval (b' p₂)) h0
        rw [Polynomial.eval_zero, hev_qG, update_eq_self] at he
        have heq : eval b' G201 = eval b G201 := by
          dsimp only [G201]; simp only [map_mul, map_prod, eval_sub201, b', update_idem]
        rwa [heq] at he)
      obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset (insert (b' p₂) qG.roots.toFinset)
      have ht_ne : t ≠ b' p₂ := fun h1 ↦ ht_not (h1 ▸ Finset.mem_insert_self _ _)
      have htG : eval (update b' p₂ t) G201 ≠ 0 := fun h0 ↦
        ht_not (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqG_ne).mpr (by rw [Polynomial.IsRoot, hev_qG]; exact h0))))
      set bt := update b' p₂ t
      have hbt_201 : bt (initWt2' 0 1) = 0 := by
        dsimp only [bt, b']
        rw [update_of_ne (show initWt2' 0 1 ≠ p₂ from by dsimp only [p₂]; decide), update_self]
      have hbt_upd : update bt (initWt2' 0 1) 0 = bt := by rw [← hbt_201, update_eq_self]
      have hbt_split := htG; dsimp only [G201] at hbt_split; simp only [map_mul, map_prod] at hbt_split
      have hreg_bt (l : Fin 5) : eval (lower4 bt l) (pderiv top4V P) ≠ 0 := by
        have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbt_split))) l (Finset.mem_univ l)
        rwa [eval_sub201, hbt_upd, eval_lowSub_s3] at h1
      have hA0_bt : eval (upLimB bt (lowVal P bt) 0) (pderiv top4V P) ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbt_split))
        rw [eval_sub201, hbt_upd, eval_clUp 0 hA_ma hA_top bt hreg_bt] at h1; exact right_ne_zero_of_mul h1
      have hA1_bt : eval (upLimB bt (lowVal P bt) 1) (pderiv top4V P) ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hbt_split)
        rw [eval_sub201, hbt_upd, eval_clUp 1 hA_ma hA_top bt hreg_bt] at h1; exact right_ne_zero_of_mul h1
      have hc0 := hU01_cross b' (update_self _ _ _) hreg_b' hA0_b' hA1_b'
      have hct := hU01_cross bt hbt_201 hreg_bt hA0_bt hA1_bt
      -- `a_s, b_s` depend ONLY on weight `≤ 2` coords (`≠ singV 0`)!
      have hcongr_le2 (Q : MvPolynomial (Vertex 4) K) (hQs : Q.degreeOf (singV 0) = 0)
          (hQt : Q.degreeOf top4V = 0) (hQ0 : Q.degreeOf (lagW3 0) = 0) (hQ1 : Q.degreeOf (lagW3 1) = 0)
          (hQ2 : Q.degreeOf (lagW3 2) = 0) (hQ3 : Q.degreeOf (lagW3 3) = 0) {f g : Vertex 4 → K}
          (hfg : ∀ u : Vertex 4, Cube.weight u ≤ 2 → f u = g u) : eval f Q = eval g Q := by
        have hvars : ∀ u ∈ Q.vars, f u = g u := fun u hu ↦ by
          have hne0 : Q.degreeOf u ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hu
          have hle := Cube.CountingCompletion.weight_le u
          have hu4 : Cube.weight u ≠ 4 := fun h4 ↦ hne0 (eq_top4V_of_wt4_s3 u h4 ▸ hQt)
          have hu3 : Cube.weight u ≠ 3 := fun h3 ↦ by
            have hq := eq_lagW3_of_wt3_s3 u h3
            have hqc : lagW3Idx u = 0 ∨ lagW3Idx u = 1 ∨ lagW3Idx u = 2 ∨ lagW3Idx u = 3 :=
              (show ∀ u' : Vertex 4, lagW3Idx u' = 0 ∨ lagW3Idx u' = 1 ∨ lagW3Idx u' = 2 ∨ lagW3Idx u' = 3 by decide) u
            rcases hqc with h0 | h1 | h2 | h3'
            · rw [h0] at hq; exact hne0 (hq ▸ hQ0)
            · rw [h1] at hq; exact hne0 (hq ▸ hQ1)
            · rw [h2] at hq; exact hne0 (hq ▸ hQ2)
            · rw [h3'] at hq; exact hne0 (hq ▸ hQ3)
          exact hfg u (by omega)
        rw [Q.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
        congr 1; exact Finset.prod_congr rfl fun u hu ↦ by rw [hvars u (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hu⟩)]
      have hU1_eq (u : Vertex 4) (hu : Cube.weight u ≤ 2) :
          upLimB bt (lowVal P bt) 1 u = upLimB b' (lowVal P b') 1 u := by
        unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_s3 1 u hu), dite_eq_left (wt_ins_true_lt4_s3 1 u hu)]; dsimp only [bt]
        refine update_of_ne (fun h1 ↦ ?_) t b'
        have hb := congrFun (congrArg Subtype.val h1) 1
        dsimp only at hb
        rw [v5_ins_same_s3] at hb; exact (fun h ↦ Bool.noConfusion h) (hb.trans (by dsimp only [p₂]))
      have hU0_eq (u : Vertex 4) (hu : Cube.weight u ≤ 2) :
          upLimB bt (lowVal P bt) 0 u = update (upLimB b' (lowVal P b') 0) bot4V t u := by
        by_cases hub : u = bot4V
        · subst hub; rw [update_self]; unfold upLimB; dsimp only [bt]; rw [dite_eq_left (wt_ins_true_lt4_s3 0 bot4V hu)]
          rw [show (⟨Fin.insertNth 0 true bot4V, wt_ins_true_lt4_s3 0 bot4V hu⟩ : InitialVertex 4) = p₂ from Subtype.ext (by dsimp only [p₂]; decide), update_self]
        · rw [update_of_ne hub]; unfold upLimB
          rw [dite_eq_left (wt_ins_true_lt4_s3 0 u hu), dite_eq_left (wt_ins_true_lt4_s3 0 u hu)]; dsimp only [bt]
          refine update_of_ne (fun h1 ↦ hub ?_) t b'
          have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 0 x.1) h1
          have h3 : Fin.removeNth 0 p₂.1 = bot4V := by dsimp only [p₂]; decide
          simpa [Fin.removeNth_insertNth, h3] using h2
      rw [hcongr_le2 a_s has_sing0 has_top hdeg_y0.1 hdeg_y1.1 hdeg_y2.1 hdeg_y3.1 hU1_eq,
        hcongr_le2 b_s hbs_sing0 hbs_top hdeg_y0.2 hdeg_y1.2 hdeg_y2.2 hdeg_y3.2 hU1_eq,
        hcongr_le2 a_s has_sing0 has_top hdeg_y0.1 hdeg_y1.1 hdeg_y2.1 hdeg_y3.1 hU0_eq,
        hcongr_le2 b_s hbs_sing0 hbs_top hdeg_y0.2 hdeg_y1.2 hdeg_y2.2 hdeg_y3.2 hU0_eq] at hct
      set u0 := upLimB b' (lowVal P b') 0
      have hcr_bot : eval (update u0 bot4V t) b_s * eval u0 a_s = eval u0 b_s * eval (update u0 bot4V t) a_s := by
        have hmul : eval (upLimB b' (lowVal P b') 1) a_s *
            (eval (update u0 bot4V t) b_s * eval u0 a_s - eval u0 b_s * eval (update u0 bot4V t) a_s) = 0 := by
          linear_combination eval u0 a_s * hct - eval (update u0 bot4V t) a_s * hc0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha1_ne)
      have ha_t := eval_update_of_degreeOf_le_one (has_deg bot4V) u0 t
      have hb_t := eval_update_of_degreeOf_le_one (hbs_deg bot4V) u0 t
      have ha_s := eval_update_of_degreeOf_le_one (has_deg bot4V) u0 (u0 bot4V)
      have hb_s := eval_update_of_degreeOf_le_one (hbs_deg bot4V) u0 (u0 bot4V)
      rw [update_eq_self] at ha_s hb_s
      have hu0_bot : u0 bot4V = b' p₂ := by
        unfold u0 upLimB; rw [dite_eq_left (by decide)]
        exact congrArg b' (Subtype.ext (by dsimp only [p₂]; decide))
      have hfac : (t - b' p₂) * eval u0 Wb = 0 := by
        dsimp only [Wb]; rw [map_sub, map_mul, map_mul]
        rw [ha_t, hb_t] at hcr_bot
        rw [ha_s, hb_s, hu0_bot] at hcr_bot ⊢
        linear_combination hcr_bot
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ht_ne)
    -- Pull back `G201` to `Vertex 4` via `U_0`!
    obtain ⟨b₀, hb₀G⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG201_ne
    let emb0 (f : Vertex 4 → K) : InitialData 4 K := fun M ↦
      if M.1 0 = true then f (Fin.removeNth 0 M.1) else b₀ M
    let G_on_f : MvPolynomial (Vertex 4) K :=
      aeval (fun M : InitialVertex 4 ↦ if M.1 0 = true then X (Fin.removeNth 0 M.1) else C (b₀ M)) G201
    have hev_Gf (f : Vertex 4 → K) : eval f G_on_f = eval (emb0 f) G201 := by
      rw [eval_aeval_s3]; refine congrArg (fun g ↦ eval g G201) (funext fun M ↦ ?_); dsimp only [emb0]
      by_cases h0 : M.1 0 = true <;> simp [h0]
    have hGf_ne : G_on_f ≠ 0 := fun h0 ↦ hb₀G (by
      let f₀ : Vertex 4 → K := fun u ↦
        if hu : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 then b₀ ⟨Fin.insertNth 0 true u, hu⟩ else 0
      have he := congrArg (MvPolynomial.eval f₀) h0; rw [map_zero, hev_Gf] at he
      have hemb : emb0 f₀ = b₀ := by
        funext M; dsimp only [emb0, f₀]
        by_cases h0' : M.1 0 = true
        · rw [ite_eq_left h0']
          have hins : Fin.insertNth (0 : Fin 5) true (Fin.removeNth 0 M.1) = M.1 :=
            ins_true_removeNth_s3 0 M.1 h0'
          rw [dite_eq_left (by rw [hins]; exact M.2)]; exact congrArg b₀ (Subtype.ext hins)
        · rw [ite_eq_right h0']
      rwa [hemb] at he)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGf_ne fun f hf ↦ ?_
    rw [hev_Gf] at hf
    have h0 := hWb_at_U0 (emb0 f) hf
    rw [← h0]
    have hvars : ∀ u ∈ Wb.vars, f u = upLimB (update (emb0 f) (initWt2' 0 1) 0) (lowVal P (update (emb0 f) (initWt2' 0 1) 0)) 0 u := fun u hu ↦ by
      have hne0 : Wb.degreeOf u ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hu
      have hus0 : u ≠ singV 0 := fun h ↦ hne0 (h ▸ hWb_deg0 _ (Or.inl rfl))
      have hut : u ≠ top4V := fun h ↦ hne0 (h ▸ hWb_deg0 _ (Or.inr (Or.inl rfl)))
      have hu3 : Cube.weight u ≠ 3 := fun h3 ↦ by
        have hq := eq_lagW3_of_wt3_s3 u h3
        have hqc : lagW3Idx u = 0 ∨ lagW3Idx u = 1 ∨ lagW3Idx u = 2 ∨ lagW3Idx u = 3 :=
          (show ∀ u' : Vertex 4, lagW3Idx u' = 0 ∨ lagW3Idx u' = 1 ∨ lagW3Idx u' = 2 ∨ lagW3Idx u' = 3 by decide) u
        rcases hqc with h0 | h1 | h2 | h3'
        · rw [h0] at hq; exact hne0 (hq ▸ hWb_deg0 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · rw [h1] at hq; exact hne0 (hq ▸ hWb_deg0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · rw [h2] at hq; exact hne0 (hq ▸ hWb_deg0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · rw [h3'] at hq; exact hne0 (hq ▸ hWb_deg0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      have hle := Cube.CountingCompletion.weight_le u
      have hu4 : Cube.weight u ≠ 4 := fun h4 ↦ hut (eq_top4V_of_wt4_s3 u h4)
      have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 := wt_ins_true_lt4_s3 0 u (by omega)
      unfold upLimB; rw [dite_eq_left hlt]
      have hne201 : (⟨Fin.insertNth 0 true u, hlt⟩ : InitialVertex 4) ≠ initWt2' 0 1 := fun h1 ↦ hus0 (by
        have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 0 x.1) h1
        have h3 : Fin.removeNth 0 (initWt2' 0 1).1 = singV 0 := by decide
        simpa [Fin.removeNth_insertNth, h3] using h2)
      rw [update_of_ne hne201]; dsimp only [emb0]
      rw [ite_eq_left (v5_ins_same_s3 0 true u), Fin.removeNth_insertNth]
    rw [Wb.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
    congr 1; exact Finset.prod_congr rfl fun u hu ↦ by rw [hvars u (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hu⟩)]
  -- Step 8: Contradict `hWbot_sing0`!
  obtain ⟨wb, hwb0, hwb⟩ := hWbot_sing0
  apply hwb
  have hpd_comm (Q : MvPolynomial (Vertex 4) K) (hQma : IsMultiAffine Q) :
      eval wb (pderiv bot4V (killVarBT (singV 0) Q)) = eval wb (pderiv bot4V Q) := by
    have hupd : update wb (singV 0) 0 = wb := by rw [← hwb0, update_eq_self]
    have h1 := eval_update_of_degreeOf_le_one (hQma bot4V) wb (wb bot4V + 1)
    have h0 := eval_update_of_degreeOf_le_one (hQma bot4V) wb (wb bot4V)
    have h1' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le (singV 0) bot4V Q).trans (hQma bot4V)) wb (wb bot4V + 1)
    have h0' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le (singV 0) bot4V Q).trans (hQma bot4V)) wb (wb bot4V)
    rw [eval_killVarBT, eval_killVarBT, update_comm (by decide : bot4V ≠ singV 0),
      update_comm (by decide : bot4V ≠ singV 0), hupd] at h1' h0'
    linear_combination (h1 - h0) - (h1' - h0')
  have hpa0 : pderiv bot4V a_s = 0 := by
    ext d; rw [coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases h0 : a_s.coeff (d + Finsupp.single bot4V 1) = 0
    · simp [h0]
    · exfalso
      have hle := monomial_le_degreeOf bot4V (mem_support_iff.mpr h0)
      rw [hdeg_bot.1, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  have hpb0 : pderiv bot4V b_s = 0 := by
    ext d; rw [coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases h0 : b_s.coeff (d + Finsupp.single bot4V 1) = 0
    · simp [h0]
    · exfalso
      have hle := monomial_le_degreeOf bot4V (mem_support_iff.mpr h0)
      rw [hdeg_bot.2, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  have hupd : update wb (singV 0) 0 = wb := by rw [← hwb0, update_eq_self]
  have hA_wb : eval wb (pderiv top4V P) = eval wb A_s := by
    rw [show A_s = killVarBT (singV 0) (pderiv top4V P) from rfl, eval_killVarBT, hupd]
  have hB_wb : eval wb (killVarBT top4V P) = eval wb B_s := by
    conv_rhs => rw [show B_s = killVarBT (singV 0) (killVarBT top4V P) from rfl, eval_killVarBT, hupd]
  unfold mobiusDisc
  rw [map_sub, map_mul, map_mul, ← hpd_comm _ hB_ma, ← hpd_comm _ hA_ma, hA_wb, hB_wb]
  change eval wb (pderiv bot4V B_s) * eval wb A_s - eval wb B_s * eval wb (pderiv bot4V A_s) = 0
  rw [hAs_fac, hBs_fac, Derivation.leibniz, Derivation.leibniz, hpa0, hpb0]
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero, map_mul]
  ring

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

