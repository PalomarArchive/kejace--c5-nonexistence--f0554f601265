/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegMain
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR1Cert
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR1Rigidity
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR1Final
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR1ClosePart1

/-!
# Unconditional Global R1 Exclusion (`W3 = 0`, `Klein = 0`)

Connects the building-block certificates and slice structures to prove unconditional
`false_of_isGlobalR1` (Astra #8 §§4–7):
1. Hyperplane restriction `restrictR1H P` (`r1HPoly P ∣ F ↔ restrictR1H P F = 0`), pullback bridge
   `pull (tauMat (fun _ ↦ r1Grad P) i) F = pull (r1Mat P i) (restrictR1H P F)`, and `IsGlobalR1`
   transport under `revDirPoly`.
2. Collapse tangent annihilator on `bL0` (`d = 0`) and `bL4` (`d = 4`) via `r1_collapse_annihilator`,
   plus `∂_{l₀} A(U) = ∂_{l₀} B(U) = 0`, `f₁ = 0`, `f2_zero_of_h_dvd` (multiaffinity + `topB_phi_zero`
   + forward & reversed `hS`), and the exact `∂_t` Taylor identity, proving `dA(U) = dB(U) = 0`.
3. Triple-root multiplicity `(l - φ(s))^3 ∣ A_layer` via Case 1 (`f₂ ≠ 0`, degree-4 cross) and
   Case 2 (`f₂ ≡ 0`, degree-5 cross + `∂_t` identity on `f₂`).
4. `nu_zero_of_triple_root` + `false_of_r1_nu_zero` yielding `false_of_isGlobalR1`.
-/

@[expose] public section

set_option maxHeartbeats 1200000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

open MvPolynomial Cube Matrix
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T (offPath offQA offQB offSA offSB upLimB)
open IntegrableSystems.BHCC.RegCascade (Ser linForm)

variable {K : Type*} [Field K]

private theorem eval_eq_of_eq_on_vars_r1 {σ : Type*} {P : MvPolynomial σ K} {f g : σ → K}
    (h : ∀ v ∈ P.vars, f v = g v) : eval f P = eval g P := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  refine Finsupp.prod_congr fun v hv ↦ ?_
  rw [h v (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hv⟩)]

private theorem eval_wLow_phi_zero_r1 {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (x : Fin 4 → K) :
    q.eval (x 2) * eval x (rename wLowCollapse (topBSub Q)) +
      p.eval (x 2) * eval x (rename wLowCollapse (topASub Q)) = 0 := by
  have hMA := hcore.cand.multiAffine
  have hxv : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
  have hA : eval x (rename wLowCollapse (topASub Q)) =
      eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) := by
    conv_lhs => rw [← hxv, eval_rename_wLowCollapse]
    rw [eval_topASub_eq_eval_pderiv]
    refine congrArg (fun f ↦ eval f _) (funext fun v ↦ ?_)
    unfold extTop4 wLowNonTop wLowCollapse topProfile
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight top4V = 4 by decide]
    · simp only [dite_eq_right hv]
      have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h3]
  have hB : eval x (rename wLowCollapse (topBSub Q)) =
      eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (killVarBT top4V Q) := by
    conv_lhs => rw [← hxv, eval_rename_wLowCollapse]
    rw [eval_topBSub_eq_eval_killVarBT]
    refine congrArg (fun f ↦ eval f _) (funext fun v ↦ ?_)
    unfold extTop4 wLowNonTop wLowCollapse topProfile
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight top4V = 4 by decide]
    · simp only [dite_eq_right hv]
      have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h3]
  rw [hA, hB]
  exact hcore.topB_phi_zero (x 0) (x 1) (x 2) (fun _ ↦ x 3)

private theorem wt_v4Low : ∀ r : Fin 15,
    Cube.weight (v4Low r) = (![0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] : Fin 15 → ℕ) r := by
  decide

private theorem v4Low_ne_top_r1 : ∀ r : Fin 15, v4Low r ≠ top4V := by decide

private theorem wLowCollapse_v4Low : ∀ r : Fin 15,
    wLowCollapse ⟨v4Low r, v4Low_ne_top_r1 r⟩ =
      (![0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] : Fin 15 → Fin 4) r := by
  decide

private theorem eval_splitProfX_pderiv_top_r1 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) :
    eval (splitProfX Q x) (pderiv top4V Q) = eval x (allDegA Q) := by
  have hnt : top4V ∉ (pderiv top4V Q).vars := by
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
    exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have h1 : eval (splitProfX Q x) (pderiv top4V Q) =
      eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) := by
    refine eval_eq_of_eq_on_vars_r1 fun v hv ↦ ?_
    have hne : v ≠ top4V := fun h0 ↦ hnt (h0 ▸ hv)
    obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hne
    rw [splitProfX_eq_weightFin5]
    unfold topProfile
    have hwf : ∀ r' : Fin 15, weightFin5 (v4Low r') =
        (![0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] : Fin 15 → Fin 5) r' := by decide
    dsimp only
    rw [hwf r, wt_v4Low r]
    fin_cases r <;> rfl
  have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
  rw [h1, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx]

private theorem eval_extTop4_eq_r1 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
  have hu : extTop4 g t = update (extTop4 g 0) top4V t := by
    funext w; unfold extTop4; by_cases hw : w = top4V <;> simp [hw]
  rw [hu, eval_update_linear (hMA top4V), eval_evalZeroVar, eval_topBSub_eq_eval_killVarBT,
    eval_killVarBT, eval_topASub_eq_eval_pderiv]

/-! ## Section 1: Hyperplane Restriction `restrictR1H`, Pullback Bridge, and Reversal Symmetry -/

/-- The common annihilator linear form `h = P (s0 - s1 + s2 - s3) + l0 - l1 + l2 - l3`. -/
def r1HPoly (P : K) : MvPolynomial (Fin 15) K :=
  linForm (r1H P)

/-- Coordinate substitution restricting `Fin 15` to the 14-dimensional hyperplane `r1HPoly P = 0`
in `r1Rows` order (eliminating `X 11 = l0`). -/
def r1RestrictVal (P : K) : Fin 15 → MvPolynomial (Fin 14) K
  | 0 => X 0
  | 1 => X 1
  | 2 => X 2
  | 3 => X 3
  | 4 => X 4
  | 5 => X 10
  | 6 => X 9
  | 7 => X 8
  | 8 => X 7
  | 9 => X 6
  | 10 => X 5
  | 11 => -C P * (X 1 - X 2 + X 3 - X 4) + X 13 - X 12 + X 11
  | 12 => X 13
  | 13 => X 12
  | 14 => X 11

/-- The algebra homomorphism restricting `MvPolynomial (Fin 15) K` to the hyperplane `r1HPoly P = 0`. -/
def restrictR1H (P : K) : MvPolynomial (Fin 15) K →ₐ[K] MvPolynomial (Fin 14) K :=
  aeval (r1RestrictVal P)

theorem r1HPoly_eq (P : K) :
    r1HPoly P = C P * (X 1 - X 2 + X 3 - X 4) + X 11 - X 12 + X 13 - X 14 := by
  unfold r1HPoly linForm
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, r1H, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons, map_zero, zero_mul, zero_add, add_zero, map_neg, map_one, one_mul, neg_mul]
  ring

theorem restrictR1H_r1HPoly (P : K) : restrictR1H P (r1HPoly P) = 0 := by
  rw [r1HPoly_eq, restrictR1H]
  simp only [map_add, map_sub, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, r1RestrictVal]
  ring

theorem restrictR1H_rename_r1Rows (P : K) (G : MvPolynomial (Fin 14) K) :
    restrictR1H P (rename r1Rows G) = G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [restrictR1H]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q ih =>
    rw [map_mul, map_mul, ih, rename_X, restrictR1H, aeval_X]
    congr 1; fin_cases q <;> rfl

/-- Exact divisibility criterion: `r1HPoly P ∣ F ↔ restrictR1H P F = 0`. -/
theorem r1HPoly_dvd_iff_restrictR1H_eq_zero (P : K) (F : MvPolynomial (Fin 15) K) :
    r1HPoly P ∣ F ↔ restrictR1H P F = 0 := by
  constructor
  · rintro ⟨G, rfl⟩
    rw [map_mul, restrictR1H_r1HPoly, zero_mul]
  · intro h0
    suffices hdvd : ∀ G : MvPolynomial (Fin 15) K, r1HPoly P ∣ G - rename r1Rows (restrictR1H P G) by
      have h1 := hdvd F
      rwa [h0, map_zero, sub_zero] at h1
    intro G
    induction G using MvPolynomial.induction_on with
    | C c => simp [restrictR1H]
    | add p q hp hq =>
      rw [map_add, map_add, show (p + q) - (rename r1Rows (restrictR1H P p) + rename r1Rows (restrictR1H P q)) =
        (p - rename r1Rows (restrictR1H P p)) + (q - rename r1Rows (restrictR1H P q)) by ring]
      exact dvd_add hp hq
    | mul_X p r ih =>
      rw [map_mul, map_mul]
      have hXr : r1HPoly P ∣ X r - rename r1Rows (restrictR1H P (X r)) := by
        rw [restrictR1H, aeval_X]
        fin_cases r
        · simp [r1RestrictVal, show r1Rows 0 = 0 by decide]
        · simp [r1RestrictVal, show r1Rows 1 = 1 by decide]
        · simp [r1RestrictVal, show r1Rows 2 = 2 by decide]
        · simp [r1RestrictVal, show r1Rows 3 = 3 by decide]
        · simp [r1RestrictVal, show r1Rows 4 = 4 by decide]
        · simp [r1RestrictVal, show r1Rows 10 = 5 by decide]
        · simp [r1RestrictVal, show r1Rows 9 = 6 by decide]
        · simp [r1RestrictVal, show r1Rows 8 = 7 by decide]
        · simp [r1RestrictVal, show r1Rows 7 = 8 by decide]
        · simp [r1RestrictVal, show r1Rows 6 = 9 by decide]
        · simp [r1RestrictVal, show r1Rows 5 = 10 by decide]
        · refine ⟨1, ?_⟩
          rw [r1HPoly_eq, mul_one]
          change X 11 - rename r1Rows (-C P * (X 1 - X 2 + X 3 - X 4) + X 13 - X 12 + X 11) = _
          simp only [map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
            show r1Rows 1 = 1 by decide, show r1Rows 2 = 2 by decide, show r1Rows 3 = 3 by decide,
            show r1Rows 4 = 4 by decide, show r1Rows 11 = 14 by decide,
            show r1Rows 12 = 13 by decide, show r1Rows 13 = 12 by decide]
          ring
        · simp [r1RestrictVal, show r1Rows 13 = 12 by decide]
        · simp [r1RestrictVal, show r1Rows 12 = 13 by decide]
        · simp [r1RestrictVal, show r1Rows 11 = 14 by decide]
      have hdecomp : p * X r - rename r1Rows (restrictR1H P p) * rename r1Rows (restrictR1H P (X r)) =
          (p - rename r1Rows (restrictR1H P p)) * X r +
            rename r1Rows (restrictR1H P p) * (X r - rename r1Rows (restrictR1H P (X r))) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hXr _)

theorem isHomogeneous_restrictR1H (P : K) {F : MvPolynomial (Fin 15) K} {d : ℕ}
    (hF : F.IsHomogeneous d) : (restrictR1H P F).IsHomogeneous d := by
  have hXr : ∀ r : Fin 15, (r1RestrictVal P r).IsHomogeneous 1 := fun r ↦ by
    fin_cases r <;> try exact isHomogeneous_X K _
    -- `r = 11`:
    change (-C P * (X 1 - X 2 + X 3 - X 4) + X 13 - X 12 + X 11 : MvPolynomial (Fin 14) K).IsHomogeneous 1
    have hX (j : Fin 14) : (X j : MvPolynomial (Fin 14) K).IsHomogeneous 1 := isHomogeneous_X K j
    have h1 : (C (-P) * (X 1 - X 2 + X 3 - X 4) + X 13 - X 12 + X 11 : MvPolynomial (Fin 14) K).IsHomogeneous 1 :=
      ((((((hX 1).sub (hX 2)).add (hX 3)).sub (hX 4)).C_mul (-P)).add (hX 13)).sub (hX 12) |>.add (hX 11)
    simpa only [map_neg] using h1
  rw [F.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hs_deg : ∑ r : Fin 15, s r = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hF.degree_eq_sum_deg_support hs).symm
  rw [monomial_eq, map_mul, restrictR1H, aeval_C, MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hprod : (∏ r ∈ s.support, (r1RestrictVal P r) ^ s r).IsHomogeneous (∑ r ∈ s.support, s r) := by
    have h1 := MvPolynomial.IsHomogeneous.prod (s.support) (fun r ↦ (r1RestrictVal P r) ^ s r) (fun r ↦ s r)
      fun r _ ↦ by
        have hp := (hXr r).pow (s r)
        simpa only [one_mul] using hp
    exact h1
  have hsum_eq : ∑ r ∈ s.support, s r = d := by
    rw [← hs_deg]
    exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ Finsupp.notMem_support_iff.mp hr
  rw [hsum_eq] at hprod
  simpa only [map_pow, aeval_X] using hprod

/-- Pullback along `tauMat (r1Grad P) i` factors through `restrictR1H P` and `r1Mat P i`. -/
theorem pull_tauMat_eq_pull_r1Mat_restrictR1H [CharZero K] (P : K) (i : Fin 5)
    (F : MvPolynomial (Fin 15) K) :
    RegCascade.pull (tauMat (fun _ ↦ r1Grad P) i) F =
      RegCascade.pull (r1Mat P i) (restrictR1H P F) := by
  refine MvPolynomial.funext fun n ↦ ?_
  have hep1 : eval n (RegCascade.pull (tauMat (fun _ ↦ r1Grad P) i) F) =
      eval (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) F :=
    RegCascade.eval_pull (M := tauMat (fun _ ↦ r1Grad P) i) n F
  have hep2 : eval n (RegCascade.pull (r1Mat P i) (restrictR1H P F)) =
      eval (r1Mat P i *ᵥ n) (restrictR1H P F) :=
    RegCascade.eval_pull (M := r1Mat P i) n (restrictR1H P F)
  rw [hep1, hep2, restrictR1H, RegCascade.eval_aeval_rc]
  refine congrArg (fun f ↦ eval f F) (funext fun r ↦ ?_)
  have hact_eq (q : Fin 14) :
      (r1Mat P i *ᵥ n) q = (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) (r1Rows q) := rfl
  fin_cases r
  · simp [r1RestrictVal, hact_eq, show r1Rows 0 = 0 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 1 = 1 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 2 = 2 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 3 = 3 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 4 = 4 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 10 = 5 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 9 = 6 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 8 = 7 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 7 = 8 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 6 = 9 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 5 = 10 by decide]
  · have hann := r1_annihilator P i n
    change (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) 11 =
      eval (r1Mat P i *ᵥ n) (-C P * (X 1 - X 2 + X 3 - X 4) + X 13 - X 12 + X 11)
    simp only [map_add, map_sub, map_mul, map_neg, eval_C, eval_X, hact_eq,
      show r1Rows 1 = 1 by decide, show r1Rows 2 = 2 by decide, show r1Rows 3 = 3 by decide,
      show r1Rows 4 = 4 by decide, show r1Rows 11 = 14 by decide,
      show r1Rows 12 = 13 by decide, show r1Rows 13 = 12 by decide]
    linear_combination hann
  · simp [r1RestrictVal, hact_eq, show r1Rows 13 = 12 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 12 = 13 by decide]
  · simp [r1RestrictVal, hact_eq, show r1Rows 11 = 14 by decide]

/-- Evaluation of `restrictR1H P G` at `L14` equals evaluation of `G` at `L = ![0,...,0,1,1,1,1]`. -/
def vecL15 : Fin 15 → K := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
def vecL14 : Fin 14 → K := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]

theorem eval_vecL14_restrictR1H (P : K) (G : MvPolynomial (Fin 15) K) :
    eval vecL14 (restrictR1H P G) = eval vecL15 G := by
  rw [restrictR1H, RegCascade.eval_aeval_rc]
  refine congrArg (fun f ↦ eval f G) (funext fun r ↦ ?_)
  fin_cases r <;> simp [r1RestrictVal, vecL14, vecL15]

/-- At a regular layered point under `IsGlobalR1 Q` and `hw3`, `tauUp` matches `tauMat (r1Grad P)`. -/
theorem r1_tauUp_eq_tauMat [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) (hR1 : IsGlobalR1 Q)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) :
    ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ r1Grad (normA Q x 5)) i *ᵥ restrictV5 η := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hc0 : normC Q x = 0 := by
    funext p
    have he := congrArg (eval x) (hR1.1 p)
    rw [map_zero, eval_clearedGradX Q (singV p) x hαx] at he
    have hp0 := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hαx)
    unfold normC; simp [hp0]
  have hg0 : normG Q x = 0 := by
    funext q
    have he := congrArg (eval x) (hw3 q)
    rw [map_zero, eval_clearedGradX Q (lagW3 q) x hαx] at he
    have hp0 := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hαx)
    unfold normG; simp [hp0]
  have hgrad : cagVec (normC Q x) (normA Q x) (normG Q x) = r1Grad (normA Q x 5) := by
    rw [hc0, hg0]
    funext r
    have ha := hR1.2.2 x hαx hAx
    fin_cases r <;> try (simp [cagVec, r1Grad]; done)
    · change normA Q x 0 = normA Q x 5; rw [ha 0]; simp [r1Sign]
    · change normA Q x 1 = -normA Q x 5; rw [ha 1]; simp [r1Sign]
    · change normA Q x 2 = normA Q x 5; rw [ha 2]; simp [r1Sign]
    · change normA Q x 3 = normA Q x 5; rw [ha 3]; simp [r1Sign]
    · change normA Q x 4 = -normA Q x 5; rw [ha 4]; simp [r1Sign]
  intro η i
  have hm := tauUp_eq_tauMat_of_hW123
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx) η i
  change _ = tauMat (fun _ ↦ cagVec (normC Q x) (normA Q x) (normG Q x)) i *ᵥ restrictV5 η at hm
  rwa [hgrad] at hm

/-- Pullback cross identity on `r1Mat P` extracted at arbitrary homogeneous degrees `(dA, dF)`. -/
theorem r1_cross_pull_restrict [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} {U : Vertex 4 → K} {P : K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ r1Grad P) i *ᵥ restrictV5 η)
    (hF0 : ∀ i r, PowerSeries.constantCoeff (regF Q b U i r) = 0)
    (hF1 : ∀ i r, PowerSeries.coeff 1 (regF Q b U i r) = linForm (regM Q b i r))
    {A F : MvPolynomial (Fin 15) K} {dA dF : ℕ}
    (hA : A ∈ idealOfVars (Fin 15) K ^ dA) (hF : F ∈ idealOfVars (Fin 15) K ^ dF)
    (hcross : ∀ i j : Fin 5,
      aeval (regF Q b U i) F * aeval (regF Q b U j) A =
        aeval (regF Q b U j) F * aeval (regF Q b U i) A) :
    ∀ i j : Fin 5,
      RegCascade.pull (r1Mat P i) (restrictR1H P (homogeneousComponent dF F)) *
        RegCascade.pull (r1Mat P j) (restrictR1H P (homogeneousComponent dA A)) =
      RegCascade.pull (r1Mat P j) (restrictR1H P (homogeneousComponent dF F)) *
        RegCascade.pull (r1Mat P i) (restrictR1H P (homogeneousComponent dA A)) := by
  intro i j
  obtain ⟨ρi, hρi, hρic⟩ := RegCascade.aeval_ser_order (hF0 i) hA
  obtain ⟨ρj, hρj, hρjc⟩ := RegCascade.aeval_ser_order (hF0 j) hA
  obtain ⟨si, hsi, hsic⟩ := RegCascade.aeval_ser_order (hF0 i) hF
  obtain ⟨sj, hsj, hsjc⟩ := RegCascade.aeval_ser_order (hF0 j) hF
  have hc := hcross i j
  rw [hsi, hsj, hρi, hρj] at hc
  have hXne : (PowerSeries.X : Ser (Vertex 5) K) ^ (dF + dA) ≠ 0 :=
    pow_ne_zero _ PowerSeries.X_ne_zero
  have hmul : PowerSeries.X ^ (dF + dA) * (si * ρj) = PowerSeries.X ^ (dF + dA) * (sj * ρi) := by
    rw [pow_add]; linear_combination hc
  have heq : si * ρj = sj * ρi := mul_left_cancel₀ hXne hmul
  have hcc := congrArg PowerSeries.constantCoeff heq
  rw [map_mul, map_mul, hsic, hsjc, hρic, hρjc, funext (hF1 i), funext (hF1 j)] at hcc
  change RegCascade.pull (regM Q b i) (homogeneousComponent dF F) *
      RegCascade.pull (regM Q b j) (homogeneousComponent dA A) =
    RegCascade.pull (regM Q b j) (homogeneousComponent dF F) *
      RegCascade.pull (regM Q b i) (homogeneousComponent dA A) at hcc
  rw [← pull_tauMat_eq_pull_r1Mat_restrictR1H, ← pull_tauMat_eq_pull_r1Mat_restrictR1H,
    ← pull_tauMat_eq_pull_r1Mat_restrictR1H, ← pull_tauMat_eq_pull_r1Mat_restrictR1H]
  refine MvPolynomial.funext fun n ↦ ?_
  have hev := congrArg (eval (embedV5 n)) hcc
  simp only [map_mul, RegCascade.eval_pull, regM_embedV5 hG] at hev
  rw [map_mul, map_mul,
    RegCascade.eval_pull (M := tauMat (fun _ ↦ r1Grad P) i),
    RegCascade.eval_pull (M := tauMat (fun _ ↦ r1Grad P) j),
    RegCascade.eval_pull (M := tauMat (fun _ ↦ r1Grad P) j),
    RegCascade.eval_pull (M := tauMat (fun _ ↦ r1Grad P) i)]
  exact hev

/-- Direction reversal preserves `IsGlobalR1` (because `r1Sign` is invariant under `revW2Idx`). -/
theorem isGlobalR1_revDirPoly [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hR1 : IsGlobalR1 Q) :
    IsGlobalR1 (revDirPoly Q) := by
  have hprof (x : Fin 4 → K) : splitProfX (revDirPoly Q) x ∘ revVertex = splitProfX Q x := by
    funext w
    rw [Function.comp_apply, splitProfX_eq_weightFin5, splitProfX_eq_weightFin5]
    dsimp only
    have hwt : weightFin5 (revVertex w) = weightFin5 w :=
      (show ∀ u : Vertex 4, weightFin5 (revVertex u) = weightFin5 u by decide) w
    have hx4 : x4Val (revDirPoly Q) x = x4Val Q x := by
      unfold x4Val; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]
    rw [hwt, hx4]
  have hA_eq (x : Fin 4 → K) : eval x (allDegA (revDirPoly Q)) = eval x (allDegA Q) := by
    unfold allDegA; rw [allDegAlpha_revDirPoly, allDegGamma_revDirPoly]
  have hpd_eq (x : Fin 4 → K) (v : Vertex 4) :
      eval (splitProfX (revDirPoly Q) x) (pderiv v (revDirPoly Q)) =
        eval (splitProfX Q x) (pderiv (revVertex v) Q) := by
    rw [pderiv_revDirPoly]
    change eval (splitProfX (revDirPoly Q) x) (rename revVertex (pderiv (revVertex v) Q)) = _
    rw [eval_rename, hprof]
  let revW2Idx : Fin 6 → Fin 6 := ![5, 4, 2, 3, 1, 0]
  have hnormA_eq (x : Fin 4 → K) (r : Fin 6) :
      normA (revDirPoly Q) x r = normA Q x (revW2Idx r) := by
    unfold normA
    have hrv : revVertex (w2V r) = w2V (revW2Idx r) := by fin_cases r <;> decide
    rw [hpd_eq, hrv, hA_eq]
  refine ⟨fun p ↦ ?_, ?_, fun x hαx hAx r ↦ ?_⟩
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (show rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha (revDirPoly Q)) ≠ 0 from fun h0 ↦ by
        rw [allDegAlpha_revDirPoly] at h0
        exact hα (rename_injective Fin.succ (Fin.succ_injective 3) (h0.trans (map_zero _).symm)))
      fun x hx ↦ ?_
    have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    rw [eval_rename, hmid] at hx
    have hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rwa [allDegAlpha_revDirPoly] at hx
    rw [eval_clearedGradX (revDirPoly Q) (singV p) x hx, hpd_eq]
    have hrv : revVertex (singV p) = singV p.rev := by fin_cases p <;> decide
    rw [hrv]
    have h0 := congrArg (eval x) (hR1.1 p.rev)
    rw [map_zero, eval_clearedGradX Q (singV p.rev) x hαx] at h0
    have hp0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
    rw [hp0, mul_zero]
  · intro h0; apply hR1.2.1
    have hA_ne : allDegA Q ≠ 0 := by
      intro hz; apply hα
      have h1 : pderiv (0 : Fin 4) (allDegA Q) = rename Fin.succ (allDegAlpha Q) := by
        unfold allDegA
        rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
        have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
          induction F using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [map_add, hp, hq, add_zero]
          | mul_X p i ih =>
            rw [map_mul, rename_X, Derivation.leibniz, MvPolynomial.pderiv_X, ih, smul_eq_mul,
              smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]; ring
        rw [hr, hr]; ring
      rw [hz, map_zero] at h1
      exact rename_injective Fin.succ (Fin.succ_injective 3) (h1.symm.trans (map_zero _).symm)
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
      hα (rename_injective Fin.succ (Fin.succ_injective 3) (hz.trans (map_zero _).symm))
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hα4 hA_ne) fun x hx ↦ ?_
    have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    rw [map_mul, eval_rename, hmid] at hx
    obtain ⟨hαx, hAx⟩ := mul_ne_zero_iff.mp hx
    have hαx' : eval (midTriple x) (allDegAlpha (revDirPoly Q)) ≠ 0 := by rwa [allDegAlpha_revDirPoly]
    have he := congrArg (eval x) h0
    rw [map_zero, eval_clearedGradX (revDirPoly Q) (w2V 5) x hαx', hpd_eq,
      show revVertex (w2V 5) = w2V 0 by decide] at he
    have hp0 := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hαx')
    have hna0 : normA Q x 0 = 0 := by unfold normA; simp [hp0]
    have hpt0 := hR1.2.2 x hαx hAx 0
    have hs0 : r1Sign (K := K) 0 = 1 := by simp [r1Sign]
    rw [hs0, one_mul] at hpt0
    have hP5 : normA Q x 5 = 0 := hpt0.symm.trans hna0
    rw [eval_clearedGradX Q (w2V 5) x hαx]
    have hp5 : eval (splitProfX Q x) (pderiv (w2V 5) Q) = 0 := by
      unfold normA at hP5; field_simp [hAx] at hP5; rw [mul_zero] at hP5; exact neg_eq_zero.mp hP5
    rw [hp5, mul_zero]
  · rw [allDegAlpha_revDirPoly] at hαx
    rw [hA_eq] at hAx
    rw [hnormA_eq, hnormA_eq, show revW2Idx 5 = 0 by decide]
    have h1 := hR1.2.2 x hαx hAx (revW2Idx r)
    have h2 := hR1.2.2 x hαx hAx 0
    have hpal : r1Sign (K := K) (revW2Idx r) = r1Sign (K := K) r := by
      fin_cases r <;> simp [revW2Idx, r1Sign]
    have hs0 : r1Sign (K := K) 0 = 1 := by simp [r1Sign]
    rw [hs0, one_mul] at h2
    rw [h1, h2, hpal]

/-! ## Section 2: `bL4` Mirror Collapse, `r1_collapse_annihilator`, `f₂`, and `dA(U) = dB(U) = 0` -/

/-- Reversal of coordinates on 5-cube vertices and initial vertices. -/
def rev5Vert (v : Vertex 5) : Vertex 5 := fun j ↦ v j.rev

theorem weight_rev5Vert (v : Vertex 5) : Cube.weight (rev5Vert v) = Cube.weight v :=
  (show ∀ u : Vertex 5, Cube.weight (rev5Vert u) = Cube.weight u by decide) v

def rev5Init (w : InitialVertex 4) : InitialVertex 4 :=
  ⟨rev5Vert w.1, by rw [weight_rev5Vert]; exact w.2⟩

/-- The `d = 4` mirror collapse on `InitialVertex 4`. -/
def bL4Collapse (w : InitialVertex 4) : InitialVertex 4 :=
  rev5Init (bL0Collapse (rev5Init w))

/-- Transport `collapse_reversed` from `revDirPoly Q` to `bL4Collapse` on `Q` for every `i ≠ 4`. -/
theorem collapse_bL4_of_reversed [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (h : SingData Q)
    (hWy0_rev : rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) ≠ 0)
    (i : Fin 5) (hi : i ≠ 4) :
    rename bL4Collapse (clearedUpperEval Q i (topASub Q)) = 0 ∧
      rename bL4Collapse (clearedUpperEval Q i (topBSub Q)) = 0 := by
  have hMA := hcore.cand.multiAffine
  have hMA_rev := (hcore.revDirPoly h).cand.multiAffine
  have hirev : i.rev ≠ 0 := by fin_cases i <;> simp_all
  have hcoll := collapse_reversed hcore h hWy0_rev i.rev hirev
  -- Open locus `∏ m ≠ i, rename bL4Collapse (lowerA4 (polyFn Q) m) ≠ 0`:
  have hA_ne (m : Fin 5) : rename bL4Collapse (lowerA4 (polyFn Q) m) ≠ 0 := by
    intro h0; apply hcore.wLowA_ne
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hcore.wLowA_ne
    exfalso; apply hx
    let a : InitialData 4 K := layB (x 0) (x 1) (x 2) (x 3)
    have ha_bL4 : a ∘ bL4Collapse = a := by
      funext w; dsimp only [a, Function.comp_apply, layB, w3PerturbInit]
      have hwt : ∀ u : InitialVertex 4, Cube.weight (bL4Collapse u).1 = Cube.weight u.1 := by decide
      simp [hwt w]
    have he := congrArg (eval a) h0
    rw [map_zero, eval_rename, ha_bL4, eval_lowerA4 (multiAffine4_polyFn hMA)] at he
    have hlow : lower4 a m = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0 := by
      funext v; unfold lower4 ext0 extTop4 a layB w3PerturbInit wLowNonTop wLowCollapse
      by_cases hv : v = top4V
      · subst hv
        have hnot : ¬Cube.weight (Fin.insertNth m false top4V) < 4 :=
          (show ∀ r : Fin 5, ¬Cube.weight (Fin.insertNth r false top4V) < 4 by decide) m
        simp [hnot]
      · have hlt : Cube.weight (Fin.insertNth m false v) < 4 :=
          (show ∀ (r : Fin 5) (u : NonTop4), Cube.weight (Fin.insertNth r false u.1) < 4 by decide) m ⟨v, hv⟩
        have hwt : Cube.weight (Fin.insertNth m false v) = Cube.weight v :=
          (show ∀ (r : Fin 5) (u : Vertex 4), Cube.weight (Fin.insertNth r false u) = Cube.weight u by decide) m v
        simp only [dite_eq_left hlt, dite_eq_right hv, hwt, Pi.zero_apply, mul_zero, add_zero]
        have hlt4 : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
        rcases hcases with h0 | h1 | h2 | h3
        · simp [h0]
        · simp [h1]
        · simp [h2]
        · simp [h3]
    have hxvec : x = ![x 0, x 1, x 2, x 3] := by funext j; fin_cases j <;> rfl
    have hslope : slope4 (polyFn Q) (lower4 a m) = eval x (rename wLowCollapse (topASub Q)) := by
      unfold slope4; rw [hxvec, eval_rename_wLowCollapse, hlow]
      have hupd (t : K) : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V t =
          extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) t := by
        funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
      change eval (update (extTop4 _ 0) top4V 1) Q - eval (update (extTop4 _ 0) top4V 0) Q = _
      rw [hupd 1, hupd 0, eval_topASub_eq_eval_pderiv]
      have hlin (t : K) : eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) t) Q =
          eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (evalZeroVar top4V Q) +
            t * eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (pderiv top4V Q) := by
        rw [← hupd t, eval_update_linear (hMA top4V), eval_evalZeroVar]
      rw [hlin 1, hlin 0]; ring
    rwa [hslope] at he
  let Gopen : MvPolynomial (InitialVertex 4) K :=
    ∏ m ∈ Finset.univ.erase i, rename bL4Collapse (lowerA4 (polyFn Q) m)
  have hGopen_ne : Gopen ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m
  have hrel_rev (a : InitialData 4 K) (ha : ∀ m : Fin 5, m ≠ i →
      eval (a ∘ bL4Collapse) (lowerA4 (polyFn Q) m) ≠ 0) :
      eval (upperProf Q (a ∘ bL4Collapse) i) (topASub Q) = 0 ∧
      eval (upperProf Q (a ∘ bL4Collapse) i) (topBSub Q) = 0 := by
    let a' : InitialData 4 K := a ∘ rev5Init
    have hcomp_rev : a' ∘ bL0Collapse = (a ∘ bL4Collapse) ∘ rev5Init := by
      funext w; dsimp only [a', Function.comp_apply, bL4Collapse]
      have hinv : ∀ u : InitialVertex 4, rev5Init (rev5Init u) = u := by decide
      rw [hinv]
    have hlow_rev (m : Fin 5) :
        lower4 (a' ∘ bL0Collapse) m = lower4 (a ∘ bL4Collapse) m.rev ∘ revVertex := by
      funext v; rw [hcomp_rev]; unfold lower4 ext0
      have hins : ∀ (r : Fin 5) (u : Vertex 4),
          rev5Vert (Fin.insertNth r false u) = Fin.insertNth r.rev false (revVertex u) := by decide
      have hwt : Cube.weight (Fin.insertNth m false v) =
          Cube.weight (Fin.insertNth m.rev false (revVertex v)) := by
        rw [← hins, weight_rev5Vert]
      by_cases hlt : Cube.weight (Fin.insertNth m false v) < 4
      · have hlt' : Cube.weight (Fin.insertNth m.rev false (revVertex v)) < 4 := hwt ▸ hlt
        simp only [dite_eq_left hlt, dite_eq_left hlt', Function.comp_apply]
        exact congrArg (a ∘ bL4Collapse) (Subtype.ext (hins m v))
      · have hlt' : ¬Cube.weight (Fin.insertNth m.rev false (revVertex v)) < 4 := hwt ▸ hlt
        simp only [dite_eq_right hlt, dite_eq_right hlt', Function.comp_apply]
    have hLA_rev (m : Fin 5) :
        eval (a' ∘ bL0Collapse) (lowerA4 (polyFn (revDirPoly Q)) m) =
          eval (a ∘ bL4Collapse) (lowerA4 (polyFn Q) m.rev) := by
      rw [eval_lowerA4 (multiAffine4_polyFn hMA_rev), eval_lowerA4 (multiAffine4_polyFn hMA)]
      unfold slope4
      change eval (update (lower4 (a' ∘ bL0Collapse) m) top4V 1) (revDirPoly Q) -
          eval (update (lower4 (a' ∘ bL0Collapse) m) top4V 0) (revDirPoly Q) =
        eval (update (lower4 (a ∘ bL4Collapse) m.rev) top4V 1) Q -
          eval (update (lower4 (a ∘ bL4Collapse) m.rev) top4V 0) Q
      have harg (t : K) : update (lower4 (a' ∘ bL0Collapse) m) top4V t ∘ revVertex =
          update (lower4 (a ∘ bL4Collapse) m.rev) top4V t := by
        funext v; dsimp only [Function.comp_apply]
        by_cases hv : v = top4V
        · subst hv; rw [show revVertex top4V = top4V by decide, update_self, update_self]
        · have hvr : revVertex v ≠ top4V := fun h0 ↦ hv (by
            have := congrArg revVertex h0; rwa [revVertex_involutive, show revVertex top4V = top4V by decide] at this)
          rw [update_of_ne hvr, update_of_ne hv, hlow_rev]
          simp [Function.comp_apply, revVertex_involutive]
      rw [revDirPoly, eval_rename, eval_rename, harg 1, harg 0]
    have hLB_rev (m : Fin 5) :
        eval (a' ∘ bL0Collapse) (lowerB4 (polyFn (revDirPoly Q)) m) =
          eval (a ∘ bL4Collapse) (lowerB4 (polyFn Q) m.rev) := by
      rw [eval_lowerB4 (multiAffine4_polyFn hMA_rev), eval_lowerB4 (multiAffine4_polyFn hMA)]
      change eval (lower4 (a' ∘ bL0Collapse) m) (revDirPoly Q) = eval (lower4 (a ∘ bL4Collapse) m.rev) Q
      have harg : lower4 (a' ∘ bL0Collapse) m ∘ revVertex = lower4 (a ∘ bL4Collapse) m.rev := by
        funext v; rw [Function.comp_apply, hlow_rev]; simp [Function.comp_apply, revVertex_involutive]
      rw [revDirPoly, eval_rename, harg]
    have haA_rev : ∀ m : Fin 5, m ≠ i.rev →
        eval (a' ∘ bL0Collapse) (lowerA4 (polyFn (revDirPoly Q)) m) ≠ 0 := fun m hm ↦ by
      rw [hLA_rev]
      exact ha m.rev (fun heq ↦ hm (by rw [← heq, Fin.rev_rev]))
    have hup_rev : upperProf (revDirPoly Q) (a' ∘ bL0Collapse) i.rev =
        upperProf Q (a ∘ bL4Collapse) i ∘ revNonTop4 := by
      funext u; dsimp only [Function.comp_apply]
      have hins : ∀ (r : Fin 5) (v : NonTop4),
          rev5Vert (Fin.insertNth r.rev true v.1) = Fin.insertNth r true (revNonTop4 v).1 := by decide
      have hwt : Cube.weight (Fin.insertNth i.rev true u.1) =
          Cube.weight (Fin.insertNth i true (revNonTop4 u).1) := by
        rw [← hins, weight_rev5Vert]
      by_cases hlt : Cube.weight (Fin.insertNth i.rev true u.1) < 4
      · have hlt' : Cube.weight (Fin.insertNth i true (revNonTop4 u).1) < 4 := hwt ▸ hlt
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt', hcomp_rev]
        dsimp only [Function.comp_apply]
        exact congrArg (a ∘ bL4Collapse) (Subtype.ext (hins i u))
      · have hlt' : ¬Cube.weight (Fin.insertNth i true (revNonTop4 u).1) < 4 := hwt ▸ hlt
        obtain ⟨heq1, hne1⟩ := eq_upSlot_of_not_lt i.rev u hlt
        obtain ⟨heq2, hne2⟩ := eq_upSlot_of_not_lt i (revNonTop4 u) hlt'
        conv_lhs => rw [heq1, upperProf_upSlot _ _ hne1]
        conv_rhs => rw [heq2, upperProf_upSlot _ _ hne2]
        unfold lowerZ; simp only [Function.comp_id, hLA_rev, hLB_rev]
        have hmc : missCoord (Fin.insertNth i true (revNonTop4 u).1) =
            (missCoord (Fin.insertNth i.rev true u.1)).rev := by
          have hall : ∀ (r : Fin 5) (v : NonTop4), ¬Cube.weight (Fin.insertNth r.rev true v.1) < 4 →
              missCoord (Fin.insertNth r true (revNonTop4 v).1) =
                (missCoord (Fin.insertNth r.rev true v.1)).rev := by decide
          exact hall i u hlt
        rw [hmc]
    have hA_rev0 : eval (upperProf (revDirPoly Q) (a' ∘ bL0Collapse) i.rev) (topASub (revDirPoly Q)) = 0 := by
      have he := congrArg (eval a') hcoll.1
      rw [map_zero, eval_rename, eval_clearedUpperEval i.rev (degreeOf_topASub_le_one hMA_rev)
        (a' ∘ bL0Collapse) haA_rev] at he
      exact (mul_eq_zero.mp he).resolve_left (Finset.prod_ne_zero_iff.mpr fun m hm ↦
        haA_rev m (Finset.mem_erase.mp hm).1)
    have hB_rev0 : eval (upperProf (revDirPoly Q) (a' ∘ bL0Collapse) i.rev) (topBSub (revDirPoly Q)) = 0 := by
      have he := congrArg (eval a') hcoll.2
      rw [map_zero, eval_rename, eval_clearedUpperEval i.rev (degreeOf_topBSub_le_one hMA_rev)
        (a' ∘ bL0Collapse) haA_rev] at he
      exact (mul_eq_zero.mp he).resolve_left (Finset.prod_ne_zero_iff.mpr fun m hm ↦
        haA_rev m (Finset.mem_erase.mp hm).1)
    rw [hup_rev] at hA_rev0 hB_rev0
    have htop_rev : revVertex top4V = top4V := by decide
    have hA_trans : eval (upperProf Q (a ∘ bL4Collapse) i ∘ revNonTop4) (topASub (revDirPoly Q)) =
        eval (upperProf Q (a ∘ bL4Collapse) i) (topASub Q) := by
      rw [eval_topASub_eq_eval_pderiv, eval_topASub_eq_eval_pderiv, pderiv_revDirPoly, htop_rev,
        revDirPoly, eval_rename]
      refine congrArg (fun f ↦ eval f _) (funext fun v ↦ ?_)
      dsimp only [Function.comp_apply, extTop4]
      by_cases hv : v = top4V
      · subst hv; simp [htop_rev]
      · have hvr : revVertex v ≠ top4V := fun h0 ↦ hv (by
          have := congrArg revVertex h0; rwa [revVertex_involutive, htop_rev] at this)
        simp only [dite_eq_right hv, dite_eq_right hvr, Function.comp_apply]
        congr 1; apply Subtype.ext; exact revVertex_involutive v
    have hB_trans : eval (upperProf Q (a ∘ bL4Collapse) i ∘ revNonTop4) (topBSub (revDirPoly Q)) =
        eval (upperProf Q (a ∘ bL4Collapse) i) (topBSub Q) := by
      rw [eval_topBSub_eq_eval_killVarBT, eval_topBSub_eq_eval_killVarBT, eval_killVarBT,
        eval_killVarBT, revDirPoly, eval_rename]
      refine congrArg (fun f ↦ eval f _) (funext fun v ↦ ?_)
      dsimp only [Function.comp_apply]
      by_cases hv : v = top4V
      · subst hv; rw [htop_rev, update_self, update_self]
      · have hvr : revVertex v ≠ top4V := fun h0 ↦ hv (by
          have := congrArg revVertex h0; rwa [revVertex_involutive, htop_rev] at this)
        rw [update_of_ne hvr, update_of_ne hv]
        dsimp only [extTop4]
        simp only [dite_eq_right hv, dite_eq_right hvr, Function.comp_apply]
        congr 1; apply Subtype.ext; exact revVertex_involutive v
    exact ⟨hA_trans.symm.trans hA_rev0, hB_trans.symm.trans hB_rev0⟩
  constructor
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
    simp only [Gopen, map_prod, eval_rename, Finset.prod_ne_zero_iff] at ha
    have haA : ∀ m : Fin 5, m ≠ i → eval (a ∘ bL4Collapse) (lowerA4 (polyFn Q) m) ≠ 0 := fun m hm ↦
      ha m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
    rw [eval_rename, eval_clearedUpperEval i (degreeOf_topASub_le_one hMA) (a ∘ bL4Collapse) haA,
      (hrel_rev a haA).1, mul_zero]
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
    simp only [Gopen, map_prod, eval_rename, Finset.prod_ne_zero_iff] at ha
    have haA : ∀ m : Fin 5, m ≠ i → eval (a ∘ bL4Collapse) (lowerA4 (polyFn Q) m) ≠ 0 := fun m hm ↦
      ha m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
    rw [eval_rename, eval_clearedUpperEval i (degreeOf_topBSub_le_one hMA) (a ∘ bL4Collapse) haA,
      (hrel_rev a haA).2, mul_zero]

private theorem constantCoeff_eval₂_linSer (Z e : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
    PowerSeries.constantCoeff (eval₂ PowerSeries.C (N11Defect.linSer Z e) P) = eval Z P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, N11Defect.linSer,
      map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, add_zero, ih]

/-- Power-series identity along `offPath b η`: `eval₂ PowerSeries.C (offPath b η) (clearedUpperEval Q i G)`
equals `(∏ m ≠ i, offSA Q b η m) * eval₂ PowerSeries.C (offUpSer) G`. -/
private theorem taylor_clearedUpperEval_offPath [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (η : Vertex 5 → K) (r : Fin 5) {G : MvPolynomial NonTop4 K}
    (hG : ∀ u : NonTop4, G.degreeOf u ≤ 1) :
    eval₂ PowerSeries.C (offPath b η) (clearedUpperEval Q r G) =
      (∏ k ∈ Finset.univ.erase r, offSA Q b η k) *
        eval₂ PowerSeries.C
          (fun u : NonTop4 ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) r u.1) G := by
  classical
  have hlowA (k : Fin 5) : eval₂ PowerSeries.C (offPath b η) (lowerA4 (polyFn Q) k) = offSA Q b η k := by
    let φ : InitialVertex 4 → Polynomial K := fun w ↦ Polynomial.C (b w) + Polynomial.C (η w.1) * Polynomial.X
    let ψ : Vertex 4 → Polynomial K := fun v ↦ Polynomial.C (lower4 b k v) + Polynomial.C (N11Defect.lowEta η k v) * Polynomial.X
    have hpoly : aeval φ (lowerA4 (polyFn Q) k) = aeval ψ (pderiv top4V Q) := by
      refine Polynomial.funext fun t ↦ ?_
      have h1 : (aeval φ (lowerA4 (polyFn Q) k)).eval t =
          eval (fun w : InitialVertex 4 ↦ b w + η w.1 * t) (lowerA4 (polyFn Q) k) := by
        induction (lowerA4 (polyFn Q) k) using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
        | mul_X p w ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih, φ,
            Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      have h2 : (aeval ψ (pderiv top4V Q)).eval t =
          eval (fun v : Vertex 4 ↦ lower4 b k v + N11Defect.lowEta η k v * t) (pderiv top4V Q) := by
        induction (pderiv top4V Q) using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
        | mul_X p v ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih, ψ,
            Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      rw [h1, h2, eval_lowerA4 (multiAffine4_polyFn hMA)]
      unfold slope4
      have hlow_eq : lower4 (fun w : InitialVertex 4 ↦ b w + η w.1 * t) k =
          update (fun v : Vertex 4 ↦ lower4 b k v + N11Defect.lowEta η k v * t) top4V 0 := by
        funext v; unfold lower4 ext0 N11Defect.lowEta
        by_cases hv : v = top4V
        · subst hv
          have hnot : ¬Cube.weight (Fin.insertNth k false top4V) < 4 :=
            (show ∀ r0 : Fin 5, ¬Cube.weight (Fin.insertNth r0 false top4V) < 4 by decide) k
          simp [hnot]
        · have hlt : Cube.weight (Fin.insertNth k false v) < 4 :=
            (show ∀ (r0 : Fin 5) (u : NonTop4), Cube.weight (Fin.insertNth r0 false u.1) < 4 by decide) k ⟨v, hv⟩
          simp [hv, hlt]
      change eval (update (lower4 (fun w ↦ b w + η w.1 * t) k) top4V 1) Q -
          eval (update (lower4 (fun w ↦ b w + η w.1 * t) k) top4V 0) Q = _
      rw [hlow_eq, update_idem, update_idem]
      have hlin (s : K) : eval (update (fun v ↦ lower4 b k v + N11Defect.lowEta η k v * t) top4V s) Q =
          eval (fun v ↦ lower4 b k v + N11Defect.lowEta η k v * t) (evalZeroVar top4V Q) +
            s * eval (fun v ↦ lower4 b k v + N11Defect.lowEta η k v * t) (pderiv top4V Q) :=
        eval_update_linear (hMA top4V) _ s
      rw [hlin 1, hlin 0]; ring
    have hcoe (P : MvPolynomial (InitialVertex 4) K) :
        eval₂ PowerSeries.C (offPath b η) P = (aeval φ P : PowerSeries K) := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [MvPolynomial.algebraMap_eq]
      | add p q hp hq => simp only [eval₂_add, map_add, Polynomial.coe_add, hp, hq]
      | mul_X p w ih =>
        simp only [eval₂_mul, eval₂_X, map_mul, aeval_X, Polynomial.coe_mul, ih, offPath, φ,
          Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have hcoe2 (P : MvPolynomial (Vertex 4) K) :
        eval₂ PowerSeries.C (N11Defect.linSer (lower4 b k) (N11Defect.lowEta η k)) P = (aeval ψ P : PowerSeries K) := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [MvPolynomial.algebraMap_eq]
      | add p q hp hq => simp only [eval₂_add, map_add, Polynomial.coe_add, hp, hq]
      | mul_X p v ih =>
        simp only [eval₂_mul, eval₂_X, map_mul, aeval_X, Polynomial.coe_mul, ih, N11Defect.linSer, ψ,
          Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    rw [hcoe, hpoly, ← hcoe2]; rfl
  have hlowB (k : Fin 5) : eval₂ PowerSeries.C (offPath b η) (lowerB4 (polyFn Q) k) = offSB Q b η k := by
    let φ : InitialVertex 4 → Polynomial K := fun w ↦ Polynomial.C (b w) + Polynomial.C (η w.1) * Polynomial.X
    let ψ : Vertex 4 → Polynomial K := fun v ↦ Polynomial.C (lower4 b k v) + Polynomial.C (N11Defect.lowEta η k v) * Polynomial.X
    have hpoly : aeval φ (lowerB4 (polyFn Q) k) = aeval ψ (killVarBT top4V Q) := by
      refine Polynomial.funext fun t ↦ ?_
      have h1 : (aeval φ (lowerB4 (polyFn Q) k)).eval t =
          eval (fun w : InitialVertex 4 ↦ b w + η w.1 * t) (lowerB4 (polyFn Q) k) := by
        induction (lowerB4 (polyFn Q) k) using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
        | mul_X p w ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih, φ,
            Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      have h2 : (aeval ψ (killVarBT top4V Q)).eval t =
          eval (fun v : Vertex 4 ↦ lower4 b k v + N11Defect.lowEta η k v * t) (killVarBT top4V Q) := by
        induction (killVarBT top4V Q) using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
        | mul_X p v ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih, ψ,
            Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      rw [h1, h2, eval_lowerB4 (multiAffine4_polyFn hMA), eval_killVarBT]
      change eval (lower4 (fun w ↦ b w + η w.1 * t) k) Q = _
      refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
      unfold lower4 ext0 N11Defect.lowEta
      by_cases hv : v = top4V
      · subst hv
        have hnot : ¬Cube.weight (Fin.insertNth k false top4V) < 4 :=
          (show ∀ r0 : Fin 5, ¬Cube.weight (Fin.insertNth r0 false top4V) < 4 by decide) k
        simp [hnot]
      · have hlt : Cube.weight (Fin.insertNth k false v) < 4 :=
          (show ∀ (r0 : Fin 5) (u : NonTop4), Cube.weight (Fin.insertNth r0 false u.1) < 4 by decide) k ⟨v, hv⟩
        simp [hv, hlt]
    have hcoe (P : MvPolynomial (InitialVertex 4) K) :
        eval₂ PowerSeries.C (offPath b η) P = (aeval φ P : PowerSeries K) := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [MvPolynomial.algebraMap_eq]
      | add p q hp hq => simp only [eval₂_add, map_add, Polynomial.coe_add, hp, hq]
      | mul_X p w ih =>
        simp only [eval₂_mul, eval₂_X, map_mul, aeval_X, Polynomial.coe_mul, ih, offPath, φ,
          Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have hcoe2 (P : MvPolynomial (Vertex 4) K) :
        eval₂ PowerSeries.C (N11Defect.linSer (lower4 b k) (N11Defect.lowEta η k)) P = (aeval ψ P : PowerSeries K) := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [MvPolynomial.algebraMap_eq]
      | add p q hp hq => simp only [eval₂_add, map_add, Polynomial.coe_add, hp, hq]
      | mul_X p v ih =>
        simp only [eval₂_mul, eval₂_X, map_mul, aeval_X, Polynomial.coe_mul, ih, N11Defect.linSer, ψ,
          Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    rw [hcoe, hpoly, ← hcoe2]; rfl
  -- Now expand `clearedUpperEval Q r G` term by term!
  let upS : NonTop4 → PowerSeries K :=
    fun u ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) r u.1
  have hsum_G : eval₂ PowerSeries.C upS G =
      ∑ d ∈ G.support, PowerSeries.C (G.coeff d) * ∏ u : NonTop4, (upS u) ^ d u := by
    conv_lhs => rw [G.as_sum, eval₂_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [monomial_eq, eval₂_mul, eval₂_C, Finsupp.prod, eval₂_prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ d.support)]
    · exact Finset.prod_congr rfl fun u _ ↦ by rw [eval₂_pow, eval₂_X]
    · intro u _ hu; simp [Finsupp.notMem_support_iff.mp hu]
  rw [hsum_G, Finset.mul_sum]; unfold clearedUpperEval; rw [eval₂_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_prod]
  have hprod_eq : (∏ k ∈ Finset.univ.erase r, offSA Q b η k) =
      ∏ u : NonTop4,
        if Cube.weight (Fin.insertNth r true u.1) < 4 then 1
        else offSA Q b η (missCoord (Fin.insertNth r true u.1)) := by
    have hfilt_eq : Finset.univ.filter (fun u : NonTop4 ↦ ¬Cube.weight (Fin.insertNth r true u.1) < 4) =
        (Finset.univ.erase r).image (upSlot r) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
      constructor
      · intro hnot
        obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hnot
        exact ⟨missCoord (Fin.insertNth r true u.1), ⟨hne, trivial⟩, heq.symm⟩
      · rintro ⟨k, ⟨hkr, _⟩, rfl⟩; exact not_lt_upSlot hkr
    symm
    rw [← Finset.prod_filter_ne_one]
    have hsub : (Finset.univ.filter fun u : NonTop4 ↦
          (if Cube.weight (Fin.insertNth r true u.1) < 4 then (1 : PowerSeries K)
            else offSA Q b η (missCoord (Fin.insertNth r true u.1))) ≠ 1) ⊆
        Finset.univ.filter (fun u : NonTop4 ↦ ¬Cube.weight (Fin.insertNth r true u.1) < 4) := by
      intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro hlt; exact hu (by simp [hlt])
    rw [Finset.prod_subset hsub (fun u _ hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu; exact hu)]
    rw [hfilt_eq, Finset.prod_image (fun k1 hk1 k2 hk2 heq ↦
      upSlot_injective r (Finset.mem_erase.mp hk1).1 (Finset.mem_erase.mp hk2).1 heq)]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
    have hmc : missCoord (Fin.insertNth r true (upSlot r k).1) = k :=
      (show ∀ r0 k0 : Fin 5, k0 ≠ r0 → missCoord (Fin.insertNth r0 true (upSlot r0 k0).1) = k0 by
        decide) r k hkr
    rw [if_neg (not_lt_upSlot hkr), hmc]
  have hsplit : (∏ u : NonTop4,
      eval₂ PowerSeries.C (offPath b η)
        (if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
        else
          let k := missCoord (Fin.insertNth r true u.1)
          if d u = 0 then lowerA4 (polyFn Q) k else -lowerB4 (polyFn Q) k)) =
      (∏ k ∈ Finset.univ.erase r, offSA Q b η k) * (∏ u : NonTop4, (upS u) ^ d u) := by
    rw [hprod_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · simp only [dite_eq_left hw, if_pos hw, one_mul, eval₂_pow, eval₂_X, upS, poleUpSer]
    · simp only [dite_eq_right hw, if_neg hw]
      set k := missCoord (Fin.insertNth r true u.1)
      have hdu_le : d u ≤ 1 := by
        have h1 := hG u; rw [MvPolynomial.degreeOf_eq_sup] at h1
        exact (Finset.le_sup (f := fun m : NonTop4 →₀ ℕ ↦ m u) hd).trans h1
      have hw4 : Cube.weight (Fin.insertNth r true u.1) = 4 :=
        (show ∀ (r0 : Fin 5) (v : NonTop4), ¬Cube.weight (Fin.insertNth r0 true v.1) < 4 →
          Cube.weight (Fin.insertNth r0 true v.1) = 4 by decide) r u hw
      have hupS_eq : upS u = -offSB Q b η k * (offSA Q b η k)⁻¹ := by
        dsimp only [upS]; unfold poleUpSer
        rw [dite_eq_right hw, if_pos hw4]
        have hnot : ¬ S2T.offInd Q b k := hreg k
        have hQA : offQA Q b η k = offSA Q b η k := by unfold offQA; rw [if_neg hnot]
        have hQB : offQB Q b η k = offSB Q b η k := by unfold offQB; rw [if_neg hnot]
        rw [hQA, hQB]
      have hmul_inv : offSA Q b η k * (offSA Q b η k)⁻¹ = 1 := by
        have hc : PowerSeries.constantCoeff (offSA Q b η k) ≠ 0 := by
          unfold offSA; rw [constantCoeff_eval₂_linSer]; exact hreg k
        rw [mul_comm, PowerSeries.inv_mul_cancel _ hc]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdu_le with h0 | h1
      · simp [h0, hlowA]
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte, eval₂_neg, hlowB, pow_one, hupS_eq]
        calc
          -offSB Q b η k = -offSB Q b η k * 1 := (mul_one _).symm
          _ = -offSB Q b η k * (offSA Q b η k * (offSA Q b η k)⁻¹) := by rw [hmul_inv]
          _ = offSA Q b η k * (-offSB Q b η k * (offSA Q b η k)⁻¹) := by ring
  rw [hsplit]; ring

/-- `pderiv r` commutes with `regPsi U` unconditionally for all `P4 : MvPolynomial (Vertex 4) K`. -/
theorem pderiv_regPsi (U : Vertex 4 → K) (r : Fin 15) (P4 : MvPolynomial (Vertex 4) K) :
    pderiv r (regPsi U P4) = regPsi U (pderiv (v4Low r) P4) := by
  induction P4 using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ih, pderiv_X]
    congr 1
    rw [regPsi, aeval_X, map_add, pderiv_C, add_zero]
    by_cases hv : v = top4V
    · subst hv
      rw [regG15_top, map_zero, Pi.single_eq_of_ne (show top4V ≠ v4Low r by fin_cases r <;> decide),
        map_zero, mul_zero]
    · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
      rw [regG15_v4Low, pderiv_X]
      by_cases hrs : s = r
      · subst hrs; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · have hne : v4Low s ≠ v4Low r := fun h ↦ hrs (v4Low_injective h)
        rw [Pi.single_eq_of_ne hrs, Pi.single_eq_of_ne hne, map_zero]

/-- Collapse tangent annihilator: at any regular layered point under `IsGlobalR1 Q`, both
`dA(U)` and `dB(U)` lie in `span(r1H P, r1D)` and vanish on `l0`, hence are multiples of `r1D`. -/
theorem r1_grad_eq_smul_r1D [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (hR1 : IsGlobalR1 Q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (hWy0_rev : rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) ≠ 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (hP : normA Q x 5 ≠ 0) (hqx : q.eval (x 2) ≠ 0) :
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    let A := regPsi U (pderiv top4V Q)
    let B := regPsi U (killVarBT top4V Q)
    (∀ r : Fin 15, eval 0 (pderiv r A) = eval 0 (pderiv 2 A) * r1D r) ∧
    (∀ r : Fin 15, eval 0 (pderiv r B) = eval 0 (pderiv 2 B) * r1D r) := by
  intro U A B
  have hMA := hcore.cand.multiAffine
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set P := normA Q x 5
  have hG := r1_tauUp_eq_tauMat h hw3 hR1 hαx hAx
  have hreg : ∀ m : Fin 5, eval (lower4 b m) (pderiv top4V Q) ≠ 0 := fun m ↦ by
    rw [(eval_layB_A_B hMA x m).1]; exact hAx
  have hU : ∀ i : Fin 5, upLimB b (lowVal Q b) i = U := upLimB_layB_eq_layU hMA h.hΔ hαx hAx
  obtain ⟨_, hA0, hB0, _, _, hF0, hF1, _⟩ := sing_reg_setup h hαx hAx
  have hann_of (G : MvPolynomial NonTop4 K) (P4 : MvPolynomial (Vertex 4) K)
      (hG_deg : ∀ u, G.degreeOf u ≤ 1)
      (hGP4 : ∀ g : NonTop4 → K, eval g G = eval (extTop4 g 0) P4)
      (hU0 : eval 0 (regPsi U P4) = 0)
      (hcoll0 : ∀ i : Fin 5, i ≠ 0 → rename bL0Collapse (clearedUpperEval Q i G) = 0)
      (hcoll4 : ∀ i : Fin 5, i ≠ 4 → rename bL4Collapse (clearedUpperEval Q i G) = 0) :
      ∀ d ∈ ({0, 4} : Finset (Fin 5)), ∀ i : Fin 5, i ≠ d → ∀ n : Fin 26 → K,
        ∑ r : Fin 15, eval 0 (pderiv r (regPsi U P4)) *
          (tauMat (fun _ ↦ r1Grad P) i *ᵥ (fun col ↦ n (r1CollapseRep d col))) r = 0 := by
    intro d hd i hi n
    let n' : Fin 26 → K := fun col ↦ n (r1CollapseRep d col)
    let η : Vertex 5 → K := embedV5 n'
    have hzero_ser : eval₂ PowerSeries.C (offPath b η) (clearedUpperEval Q i G) = 0 := by
      have hinv_b (φ : InitialVertex 4 → InitialVertex 4)
          (hwt : ∀ w : InitialVertex 4, Cube.weight (φ w).1 = Cube.weight w.1) :
          b ∘ φ = b := by
        funext w; dsimp only [b, layB, w3PerturbInit, Function.comp_apply]; simp [hwt w]
      have hfactor (φ : InitialVertex 4 → InitialVertex 4) (hφ_b : b ∘ φ = b)
          (hφ_η : ∀ w : InitialVertex 4, η (φ w).1 = η w.1)
          (hzero : rename φ (clearedUpperEval Q i G) = 0) :
          eval₂ PowerSeries.C (offPath b η) (clearedUpperEval Q i G) = 0 := by
        have hcomp : offPath b η ∘ φ = offPath b η := by
          funext w; dsimp only [offPath, Function.comp_apply]
          rw [show b (φ w) = b w from congrFun hφ_b w, hφ_η w]
        have h1 : eval₂ PowerSeries.C (offPath b η) (rename φ (clearedUpperEval Q i G)) =
            eval₂ PowerSeries.C (offPath b η ∘ φ) (clearedUpperEval Q i G) := by
          rw [eval₂_rename]
        rw [← hcomp, ← h1, hzero, eval₂_zero]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · refine hfactor bL0Collapse (hinv_b bL0Collapse (by decide)) (fun w ↦ ?_) (hcoll0 i hi)
        dsimp only [η, n', embedV5]
        have hrep : ∀ c : Fin 26,
            r1CollapseRep 0 (v5InitIdx (bL0Collapse (v5InitVert c)).1 |>.getD 0) =
              r1CollapseRep 0 c := by decide
        have hw_idx : ∃ c : Fin 26, v5InitVert c = w := by
          obtain ⟨c, hc⟩ := v5Init_of_wt_lt4 w.1 w.2
          exact ⟨c, Subtype.ext hc⟩
        obtain ⟨c, rfl⟩ := hw_idx
        have h1 : v5InitIdx (v5InitVert c).1 = some c := v5InitIdx_v5Init c
        obtain ⟨c', hc'⟩ := v5Init_of_wt_lt4 (bL0Collapse (v5InitVert c)).1 (bL0Collapse (v5InitVert c)).2
        have h2 : v5InitIdx (bL0Collapse (v5InitVert c)).1 = some c' := by rw [← hc', v5InitIdx_v5Init]
        rw [h1, h2]; dsimp only [Option.elim]
        have h3 := hrep c; rw [h2] at h3; dsimp only [Option.getD] at h3; rw [h3]
      · refine hfactor bL4Collapse (hinv_b bL4Collapse (by decide)) (fun w ↦ ?_) (hcoll4 i hi)
        dsimp only [η, n', embedV5]
        have hrep : ∀ c : Fin 26,
            r1CollapseRep 4 (v5InitIdx (bL4Collapse (v5InitVert c)).1 |>.getD 0) =
              r1CollapseRep 4 c := by decide
        have hw_idx : ∃ c : Fin 26, v5InitVert c = w := by
          obtain ⟨c, hc⟩ := v5Init_of_wt_lt4 w.1 w.2
          exact ⟨c, Subtype.ext hc⟩
        obtain ⟨c, rfl⟩ := hw_idx
        have h1 : v5InitIdx (v5InitVert c).1 = some c := v5InitIdx_v5Init c
        obtain ⟨c', hc'⟩ := v5Init_of_wt_lt4 (bL4Collapse (v5InitVert c)).1 (bL4Collapse (v5InitVert c)).2
        have h2 : v5InitIdx (bL4Collapse (v5InitVert c)).1 = some c' := by rw [← hc', v5InitIdx_v5Init]
        rw [h1, h2]; dsimp only [Option.elim]
        have h3 := hrep c; rw [h2] at h3; dsimp only [Option.getD] at h3; rw [h3]
    rw [taylor_clearedUpperEval_offPath hMA b hreg η i hG_deg] at hzero_ser
    have hfac_eq :
        eval₂ PowerSeries.C
            (fun u : NonTop4 ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i u.1) G =
          PowerSeries.map (eval η) (aeval (regF Q b U i) (regPsi U P4)) := by
      have hG_eq : G = aeval (fun v : Vertex 4 ↦ if hv : v = top4V then 0 else X ⟨v, hv⟩) P4 := by
        refine MvPolynomial.funext fun g ↦ ?_
        rw [hGP4 g, RegCascade.eval_aeval_rc]
        refine congrArg (fun f ↦ eval f P4) (funext fun v ↦ ?_)
        unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
      rw [aeval_regF_regPsi hU i P4, hG_eq]
      have hlhs : ∀ R : MvPolynomial (Vertex 4) K, eval₂ PowerSeries.C
            (fun u : NonTop4 ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i u.1)
            (aeval (fun v : Vertex 4 ↦ if hv : v = top4V then 0 else X ⟨v, hv⟩) R) =
          eval₂ PowerSeries.C (fun v : Vertex 4 ↦
            if v = top4V then 0 else poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i v) R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c => simp [MvPolynomial.algebraMap_eq]
        | add p q hp hq => rw [map_add, eval₂_add, eval₂_add, hp, hq]
        | mul_X p v ih =>
          rw [map_mul, eval₂_mul, eval₂_mul, aeval_X, eval₂_X, ih]
          by_cases hv : v = top4V
          · simp only [dite_eq_left hv, if_pos hv, eval₂_zero]
          · simp only [dite_eq_right hv, if_neg hv, eval₂_X]
      rw [hlhs P4]
      have hrhs : ∀ R : MvPolynomial (Vertex 4) K, PowerSeries.map (eval η) (aeval (regUpSer Q b i) R) =
          eval₂ PowerSeries.C (fun v : Vertex 4 ↦
            poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i v) R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c =>
          rw [aeval_C, eval₂_C]
          have halg : algebraMap K (PowerSeries (MvPolynomial (Vertex 5) K)) c =
              PowerSeries.C (C c) := by
            rw [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
          rw [halg, PowerSeries.map_C, eval_C]
        | add p q hp hq => rw [map_add, map_add, eval₂_add, hp, hq]
        | mul_X p v ih =>
          rw [map_mul, map_mul, eval₂_mul, aeval_X, eval₂_X, ih, map_regUpSer Q b hreg η i v]
      rw [hrhs P4]
      have harg_eq : (fun v : Vertex 4 ↦
            if v = top4V then 0 else poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i v) =
          (fun v : Vertex 4 ↦
            poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i v) := by
        funext v
        by_cases hv : v = top4V
        · subst hv
          rw [if_pos rfl]
          have h1 : poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i top4V = 0 := by
            rw [← map_regUpSer Q b hreg η i top4V, regUpSer_top, map_zero]
          exact h1.symm
        · rw [if_neg hv]
      rw [harg_eq]
    rw [hfac_eq] at hzero_ser
    have hunit_c : PowerSeries.constantCoeff (∏ k ∈ Finset.univ.erase i, offSA Q b η k) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro k _
      unfold offSA; rw [constantCoeff_eval₂_linSer]; exact hreg k
    have hser0 : PowerSeries.map (eval η) (aeval (regF Q b U i) (regPsi U P4)) = 0 := by
      have hinv := PowerSeries.inv_mul_cancel _ hunit_c
      calc
        PowerSeries.map (eval η) (aeval (regF Q b U i) (regPsi U P4))
            = 1 * PowerSeries.map (eval η) (aeval (regF Q b U i) (regPsi U P4)) := (one_mul _).symm
        _ = ((∏ k ∈ Finset.univ.erase i, offSA Q b η k)⁻¹ *
              (∏ k ∈ Finset.univ.erase i, offSA Q b η k)) *
              PowerSeries.map (eval η) (aeval (regF Q b U i) (regPsi U P4)) := by rw [hinv]
        _ = (∏ k ∈ Finset.univ.erase i, offSA Q b η k)⁻¹ *
              ((∏ k ∈ Finset.univ.erase i, offSA Q b η k) *
                PowerSeries.map (eval η) (aeval (regF Q b U i) (regPsi U P4))) := mul_assoc _ _ _
        _ = 0 := by rw [hzero_ser, mul_zero]
    have hmem1 : regPsi U P4 ∈ idealOfVars (Fin 15) K ^ 1 := by
      rw [RegCascade.mem_pow_iff_hc]
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [MvPolynomial.homogeneousComponent_zero, ← MvPolynomial.constantCoeff_eq,
        ← MvPolynomial.eval_zero, hU0, map_zero]
    obtain ⟨ρ, hρ, hρc⟩ := RegCascade.aeval_ser_order (hF0 i) hmem1
    rw [pow_one] at hρ
    have hcoeff1 := congrArg (PowerSeries.coeff 1) hser0
    rw [map_zero, PowerSeries.coeff_map, hρ, PowerSeries.coeff_succ_X_mul 0 ρ,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hρc, funext (hF1 i)] at hcoeff1
    change eval η (RegCascade.pull (regM Q b i) (homogeneousComponent 1 (regPsi U P4))) = 0 at hcoeff1
    rw [RegCascade.eval_pull, regM_embedV5 hG n' i] at hcoeff1
    have hhc1 (F : MvPolynomial (Fin 15) K) (w : Fin 15 → K) :
        eval w (homogeneousComponent 1 F) = ∑ r : Fin 15, eval 0 (pderiv r F) * w r := by
      have h1 : homogeneousComponent 1 F = ∑ r : Fin 15, C (eval 0 (pderiv r F)) * X r := by
        ext s
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
        by_cases hdeg : s.degree = 1
        · rw [if_pos hdeg]
          have hex : ∃ r0 : Fin 15, s = Finsupp.single r0 1 := by
            rw [Finsupp.degree_apply] at hdeg
            have hne : s.support.Nonempty := by
              by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
              rw [h0, Finset.sum_empty] at hdeg; omega
            obtain ⟨r0, hr0⟩ := hne
            have hs0 : s r0 ≥ 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr0)
            refine ⟨r0, Finsupp.ext fun r ↦ ?_⟩
            by_cases hr : r = r0
            · subst hr; rw [Finsupp.single_eq_same]
              have hle : s r ≤ ∑ u ∈ s.support, s u := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr0
              omega
            · rw [Finsupp.single_eq_of_ne hr]
              by_contra hpos
              have hmem : r ∈ s.support := Finsupp.mem_support_iff.mpr hpos
              have hpair : s r0 + s r ≤ ∑ u ∈ s.support, s u := by
                have hsub : ({r0, r} : Finset (Fin 15)) ⊆ s.support := by
                  intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl <;> assumption
                calc
                  s r0 + s r = ∑ u ∈ ({r0, r} : Finset (Fin 15)), s u :=
                    (Finset.sum_pair (Ne.symm hr)).symm
                  _ ≤ ∑ u ∈ s.support, s u := Finset.sum_le_sum_of_subset hsub
              omega
          obtain ⟨r0, rfl⟩ := hex
          rw [Finset.sum_eq_single r0]
          · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_pos rfl, mul_one,
              MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
            simp
          · intro r _ hrr0
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (by
              intro heq; apply hrr0
              have := congrArg (fun m : Fin 15 →₀ ℕ ↦ m r) heq; simp [hrr0] at this), mul_zero]
          · intro h0; exact False.elim (h0 (Finset.mem_univ r0))
        · rw [if_neg hdeg]; symm
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (fun heq ↦ hdeg (by
            rw [← heq, Finsupp.degree_single])), mul_zero]
      rw [h1, map_sum]; simp [map_mul, eval_C, eval_X]
    rwa [hhc1] at hcoeff1
  have hAnnA := r1_collapse_annihilator P hP (fun r ↦ eval 0 (pderiv r A))
    (hann_of (topASub Q) (pderiv top4V Q) (degreeOf_topASub_le_one hMA)
      (fun g ↦ eval_topASub_eq_eval_pderiv Q g) hA0
      (fun i hi ↦ (collapse_bL0 hcore hWy0 i hi).1)
      (fun i hi ↦ (collapse_bL4_of_reversed hcore h hWy0_rev i hi).1))
  have hAnnB := r1_collapse_annihilator P hP (fun r ↦ eval 0 (pderiv r B))
    (hann_of (topBSub Q) (killVarBT top4V Q) (degreeOf_topBSub_le_one hMA)
      (fun g ↦ by rw [eval_topBSub_eq_eval_killVarBT]) hB0
      (fun i hi ↦ (collapse_bL0 hcore hWy0 i hi).2)
      (fun i hi ↦ (collapse_bL4_of_reversed hcore h hWy0_rev i hi).2))
  -- Show `eval 0 (pderiv 11 A) = 0` and `eval 0 (pderiv 11 B) = 0` via `hS_vanish_diag_phi`!
  obtain ⟨hS, α, β, _, _, _, hAeq, hBeq, hcop_ab, hα_sub, hβ_sub, hhS_not0, hhS_deg,
    hwLow_hS, hwLow_α⟩ := exists_alive_factorization hcore hWy0
  have hhS_s1 : ∀ u ∈ hS.vars, s1Collapse4 u = u := fun u hu ↦ by
    have h1 : u ∈ (rename s1Collapse4 (topASub Q)).vars := by
      by_contra hnot; exact notMem_vars_of_dvd hcore.s1A_ne ⟨α, hAeq⟩ hnot hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub Q) h1)
    exact (show ∀ v : NonTop4, s1Collapse4 (s1Collapse4 v) = s1Collapse4 v by decide) w
  have hhS_ne : hS ≠ 0 := fun h0 ↦ hcore.s1A_ne (by rw [hAeq, h0, zero_mul])
  have hα_ne : α ≠ 0 := fun h0 ↦ hcore.s1A_ne (by rw [hAeq, h0, mul_zero])
  have hβ_ne : β ≠ 0 := by
    intro hβ0; apply hWy0
    have hB0s : rename s1Collapse4 (topBSub Q) = 0 := by rw [hBeq, hβ0, mul_zero]
    rw [wronskianSub, map_sub, map_mul, map_mul]
    have hpd_c : ∀ P4 : MvPolynomial NonTop4 K,
        pderiv (w3Sub 0) (rename s1Collapse4 P4) = rename s1Collapse4 (pderiv (w3Sub 0) P4) := fun P4 ↦ by
      induction P4 using MvPolynomial.induction_on with
      | C c => simp [MvPolynomial.pderiv_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p u ih =>
        rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, rename_X, ih, pderiv_X, pderiv_X]
        by_cases hu : u = w3Sub 0
        · subst hu; rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide,
            Pi.single_eq_same, map_one]
        · have hne : s1Collapse4 u ≠ w3Sub 0 := fun heq ↦
            hu ((show ∀ v : NonTop4, s1Collapse4 v = w3Sub 0 ↔ v = w3Sub 0 by decide) u |>.mp heq)
          rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne, map_zero]
    rw [← hpd_c (topASub Q), ← hpd_c (topBSub Q), hB0s, map_zero, mul_zero, mul_zero, sub_self]
  obtain ⟨hhS_a1, hhS_a2, hhS_a3⟩ := hS_notMem_a123 hcore h.hα h.hΔ hR1 hhS_ne hα_ne hβ_ne hAeq hBeq
  have hx4 : x4Val Q x = p.eval (x 2) / q.eval (x 2) := by
    have hrel : liftVarR1 (2 : Fin 4) q * rename wLowCollapse (topBSub Q) +
        liftVarR1 (2 : Fin 4) p * rename wLowCollapse (topASub Q) = 0 := hcore.wLow_phi_zero
    have he := congrArg (eval x) hrel
    rw [map_zero, map_add, map_mul, map_mul, eval_liftVarR1, eval_liftVarR1] at he
    have hx : x = ![x 0, x 1, x 2, x 3] := by funext j; fin_cases j <;> rfl
    have hprof : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
      funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
    have hA_low : eval x (rename wLowCollapse (topASub Q)) = eval x (allDegA Q) := by
      conv_lhs => rw [hx, eval_rename_wLowCollapse]
      rw [eval_topASub_eq_eval_pderiv]
      have hnt : top4V ∉ (pderiv top4V Q).vars := by
        rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]; exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
      have h1 : eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (pderiv top4V Q) =
          eval (splitProfX Q x) (pderiv top4V Q) := by
        rw [hprof]; classical
        rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
        refine Finset.sum_congr rfl fun d hd ↦ ?_; congr 1
        refine Finsupp.prod_congr fun v hv ↦ ?_
        have hne : v ≠ top4V := fun h0 ↦ hnt (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, h0 ▸ hv⟩)
        unfold extTop4; simp [hne]
      rw [h1]
      have h3 : eval (splitProfX Q x) (pderiv top4V Q) =
          eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) := by
        classical
        rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
        refine Finset.sum_congr rfl fun d hd ↦ ?_; congr 1
        refine Finsupp.prod_congr fun v hv ↦ ?_
        have hne : v ≠ top4V := fun h0 ↦ hnt (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, h0 ▸ hv⟩)
        rw [splitProfX_eq_weightFin5]; unfold topProfile
        have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hne⟩
        have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
        rcases hc with h0 | h1 | h2 | h3
        · simp [weightFin5, h0]
        · simp [weightFin5, h1]
        · simp [weightFin5, h2]
        · simp [weightFin5, h3]
      rw [h3, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, ← hx]
    have hB_low : eval x (rename wLowCollapse (topBSub Q)) = -x4Val Q x * eval x (allDegA Q) := by
      have hroot := eval_splitProfX_eq_zero hMA h.hΔ hαx
      rw [hprof] at hroot
      have hupd : extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) =
          update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V (x4Val Q x) := by
        funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
      rw [hupd, eval_update_linear (hMA top4V), eval_evalZeroVar, ← eval_killVarBT,
        ← eval_topBSub_eq_eval_killVarBT, ← eval_topASub_eq_eval_pderiv] at hroot
      have hA' : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = eval x (allDegA Q) := by
        rw [← hA_low]; conv_rhs => rw [hx, eval_rename_wLowCollapse]
      conv_lhs => rw [hx, eval_rename_wLowCollapse]
      rw [hA'] at hroot; linear_combination hroot
    rw [hA_low, hB_low] at he
    field_simp [hqx]; apply mul_right_cancel₀ hAx; linear_combination -he
  let gU : NonTop4 → K := wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2))
  have hU_eq : U = extTop4 gU 0 := by
    funext v; unfold U layU topProfile extTop4 gU wLowNonTop wLowCollapse
    have hxvec : x = ![x 0, x 1, x 2, x 3] := by funext j; fin_cases j <;> rfl
    rw [← hxvec, hx4]
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight top4V = 4 by decide]
    · simp only [dite_eq_right hv]
      have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h3]
  have hhS_gU : eval gU hS = 0 := by
    rw [eval_hS_eq_evalS1H hhS_s1 hhS_not0 hhS_a1 hhS_a2 hhS_a3]
    exact hS_vanish_diag_phi hcore h.hα h.hΔ hR1 hWy0 hAeq hBeq hcop_ab hα_sub hβ_sub
      hhS_not0 hhS_deg hwLow_hS hwLow_α (x 1) (x 2) (x 3) hqx
  have hgU_s1 : gU ∘ s1Collapse4 = gU := by
    funext u; dsimp only [gU, Function.comp_apply, wLowNonTop]
    rw [wLowCollapse_comp_s1Collapse4]
  have hpd_s1_comm (F : MvPolynomial NonTop4 K) :
      pderiv (w3Sub 0) (rename s1Collapse4 F) = rename s1Collapse4 (pderiv (w3Sub 0) F) := by
    induction F using MvPolynomial.induction_on with
    | C c => simp [MvPolynomial.pderiv_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p u ih =>
      rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, rename_X, ih, pderiv_X, pderiv_X]
      by_cases hu : u = w3Sub 0
      · subst hu; rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide,
          Pi.single_eq_same, map_one]
      · have hne : s1Collapse4 u ≠ w3Sub 0 := fun heq ↦
          hu ((show ∀ v : NonTop4, s1Collapse4 v = w3Sub 0 ↔ v = w3Sub 0 by decide) u |>.mp heq)
        rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne, map_zero]
  have hpd_ext (G : MvPolynomial NonTop4 K) (P4 : MvPolynomial (Vertex 4) K)
      (hG_deg : G.degreeOf (w3Sub 0) ≤ 1) (hP4_deg : P4.degreeOf (w3Sub 0).1 ≤ 1)
      (hGP4 : ∀ g : NonTop4 → K, eval g G = eval (extTop4 g 0) P4) :
      eval (extTop4 gU 0) (pderiv (w3Sub 0).1 P4) = eval gU (pderiv (w3Sub 0) G) := by
    have hP1 := eval_update_linear hP4_deg (extTop4 gU 0) 1
    have hP0 := eval_update_linear hP4_deg (extTop4 gU 0) 0
    have hG1 := eval_update_linear hG_deg gU 1
    have hG0 := eval_update_linear hG_deg gU 0
    have hupd (t : K) : update (extTop4 gU 0) (w3Sub 0).1 t = extTop4 (update gU (w3Sub 0) t) 0 := by
      funext w; unfold extTop4
      by_cases hw : w = top4V
      · subst hw; rw [update_of_ne (w3Sub 0).2.symm]; simp
      · by_cases hwv : w = (w3Sub 0).1
        · subst hwv; simp [(w3Sub 0).2]
        · have hne : (⟨w, hw⟩ : NonTop4) ≠ w3Sub 0 := fun h' ↦ hwv (congrArg Subtype.val h')
          simp [hw, hwv, hne]
    rw [hupd 1, ← hGP4] at hP1
    rw [hupd 0, ← hGP4] at hP0
    linear_combination (hG1 - hG0) - (hP1 - hP0)
  have hA11 : eval 0 (pderiv 11 A) = 0 := by
    dsimp only [A]; rw [pderiv_regPsi, eval_regPsi, embedV4_zero, zero_add, hU_eq]
    have hv11 : v4Low 11 = (w3Sub 0).1 := by decide
    rw [hv11, hpd_ext (topASub Q) (pderiv top4V Q) (degreeOf_topASub_le_one hMA _)
      ((pderiv_degreeOf_le_bt top4V _ Q).trans (hMA _)) (fun g ↦ eval_topASub_eq_eval_pderiv Q g)]
    have he := congrArg (eval gU) (congrArg (pderiv (w3Sub 0)) hAeq)
    rw [hpd_s1_comm, eval_rename, hgU_s1, Derivation.leibniz,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hhS_not0, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, map_mul, hhS_gU, zero_mul] at he
    exact he
  have hB11 : eval 0 (pderiv 11 B) = 0 := by
    dsimp only [B]; rw [pderiv_regPsi, eval_regPsi, embedV4_zero, zero_add, hU_eq]
    have hv11 : v4Low 11 = (w3Sub 0).1 := by decide
    have hdegB : (killVarBT top4V Q).degreeOf (w3Sub 0).1 ≤ 1 := by
      refine (MvPolynomial.degreeOf_eq_sup _ _).le.trans (Finset.sup_le fun d hd ↦ ?_)
      have hne : (killVarBT top4V Q).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [coeff_killVarBT] at hne
      split_ifs at hne with hd0
      · exact (Finset.le_sup (f := fun m : Vertex 4 →₀ ℕ ↦ m (w3Sub 0).1)
          (MvPolynomial.mem_support_iff.mpr hne)).trans
          ((MvPolynomial.degreeOf_eq_sup _ _).symm.le.trans (hMA _))
      · exact False.elim (hne rfl)
    rw [hv11, hpd_ext (topBSub Q) (killVarBT top4V Q) (degreeOf_topBSub_le_one hMA _)
      hdegB (fun g ↦ by rw [eval_topBSub_eq_eval_killVarBT])]
    have he := congrArg (eval gU) (congrArg (pderiv (w3Sub 0)) hBeq)
    rw [hpd_s1_comm, eval_rename, hgU_s1, Derivation.leibniz,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hhS_not0, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, map_mul, hhS_gU, zero_mul] at he
    exact he
  refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
  · have hr := congrFun hAnnA r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA11, mul_zero, zero_mul, zero_add, add_zero] at hr
    exact hr
  · have hr := congrFun hAnnB r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hB11, mul_zero, zero_mul, zero_add, add_zero] at hr
    exact hr

/-- From `hR1.1 1 : clearedGradX Q (singV 1) = 0`, the degree-1 piece `f₁` of `q(t) B + p(t) A`
vanishes at every regular layered point `U`! -/
theorem r1_f1_eq_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (hR1 : IsGlobalR1 Q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (hWy0_rev : rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) ≠ 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (hP : normA Q x 5 ≠ 0) (hqx : q.eval (x 2) ≠ 0) :
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    let F := C (q.eval (x 3)) * regPsi U (killVarBT top4V Q) +
      C (p.eval (x 3)) * regPsi U (pderiv top4V Q)
    homogeneousComponent 1 F = 0 := by
  intro U F
  have hMA := hcore.cand.multiAffine
  obtain ⟨hgA, hgB⟩ := r1_grad_eq_smul_r1D hcore h hw3 hR1 hWy0 hWy0_rev hαx hAx hP hqx
  -- Global polynomial identity on `W_low` from `hR1.1 1`:
  -- `liftVarR1 2 q * rename wLowCollapse (pderiv (w1Sub 1) (topBSub Q)) + liftVarR1 2 p * rename wLowCollapse (pderiv (w1Sub 1) (topASub Q)) = 0`!
  have hwLow_s1 :
      liftVarR1 (2 : Fin 4) q * rename wLowCollapse (pderiv (w1Sub 1) (topBSub Q)) +
        liftVarR1 (2 : Fin 4) p * rename wLowCollapse (pderiv (w1Sub 1) (topASub Q)) = 0 := by
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
      h.hα (rename_injective Fin.succ (Fin.succ_injective 3) (hz.trans (map_zero _).symm))
    have hq4 : liftVarR1 (2 : Fin 4) q ≠ 0 := by
      intro h0; apply hcore.hq_ne; refine Polynomial.funext fun t ↦ ?_
      have he := congrArg (eval (fun _ : Fin 4 ↦ t)) h0
      rw [eval_liftVarR1, map_zero] at he; rw [he, Polynomial.eval_zero]
    have hA4 : allDegA Q ≠ 0 := by
      intro hz; apply h.hα
      have h1 : pderiv (0 : Fin 4) (allDegA Q) = rename Fin.succ (allDegAlpha Q) := by
        unfold allDegA
        rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
        have hr (G : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ G) = 0 := by
          induction G using MvPolynomial.induction_on with
          | C a => simp [MvPolynomial.pderiv_C]
          | add a b ha hb => simp only [map_add, ha, hb, add_zero]
          | mul_X a i ih =>
            rw [map_mul, rename_X, Derivation.leibniz, MvPolynomial.pderiv_X, ih, smul_eq_mul,
              smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]; ring
        rw [hr, hr]; ring
      rw [hz, map_zero] at h1
      exact rename_injective Fin.succ (Fin.succ_injective 3) (h1.symm.trans (map_zero _).symm)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero hα4 hA4) hq4) fun y hy ↦ ?_
    have hmid : y ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple y := funext fun i ↦ by fin_cases i <;> rfl
    simp only [map_mul, eval_rename, hmid, eval_liftVarR1, mul_ne_zero_iff] at hy
    obtain ⟨⟨hαy, hAy⟩, hqy⟩ := hy
    have h0 := congrArg (eval y) (hR1.1 1)
    rw [map_zero, eval_clearedGradX Q (singV 1) y hαy] at h0
    have hp0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαy)
    have hyvec : y = ![y 0, y 1, y 2, y 3] := by funext i; fin_cases i <;> rfl
    have hprof : splitProfX Q y = extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y) := by
      funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
    have hpd_s1 : eval (splitProfX Q y) (pderiv (w1Sub 1).1 Q) =
        eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w1Sub 1) (topBSub Q)) +
          x4Val Q y * eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w1Sub 1) (topASub Q)) := by
      rw [hprof]
      have hQ1 := eval_update_linear (hMA (w1Sub 1).1) (extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y)) 1
      have hQ0 := eval_update_linear (hMA (w1Sub 1).1) (extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y)) 0
      have hupd (s : K) : update (extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y)) (w1Sub 1).1 s =
          extTop4 (update (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (w1Sub 1) s) (x4Val Q y) := by
        funext w; unfold extTop4
        by_cases hw : w = top4V
        · subst hw; rw [update_of_ne (w1Sub 1).2.symm]; simp
        · by_cases hwv : w = (w1Sub 1).1
          · subst hwv; simp [(w1Sub 1).2]
          · have hne : (⟨w, hw⟩ : NonTop4) ≠ w1Sub 1 := fun h' ↦ hwv (congrArg Subtype.val h')
            simp [hw, hwv, hne]
      have hext (g : NonTop4 → K) (t : K) : eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
        have hu : extTop4 g t = update (extTop4 g 0) top4V t := by
          funext w; unfold extTop4; by_cases hw : w = top4V <;> simp [hw]
        rw [hu, eval_update_linear (hMA top4V), eval_evalZeroVar, eval_topBSub_eq_eval_killVarBT,
          eval_killVarBT, eval_topASub_eq_eval_pderiv]
      rw [hupd 1, hext] at hQ1; rw [hupd 0, hext] at hQ0
      have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA (w1Sub 1)) (wLowNonTop (y 0) (y 1) (y 2) (y 3)) 1
      have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA (w1Sub 1)) (wLowNonTop (y 0) (y 1) (y 2) (y 3)) 0
      have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA (w1Sub 1)) (wLowNonTop (y 0) (y 1) (y 2) (y 3)) 1
      have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA (w1Sub 1)) (wLowNonTop (y 0) (y 1) (y 2) (y 3)) 0
      linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + x4Val Q y * (hA1 - hA0)
    have hrel_y : liftVarR1 (2 : Fin 4) q * rename wLowCollapse (topBSub Q) +
        liftVarR1 (2 : Fin 4) p * rename wLowCollapse (topASub Q) = 0 := hcore.wLow_phi_zero
    have hey := congrArg (eval y) hrel_y
    rw [map_zero, map_add, map_mul, map_mul, eval_liftVarR1, eval_liftVarR1] at hey
    have hA_low : eval y (rename wLowCollapse (topASub Q)) = eval y (allDegA Q) := by
      conv_lhs => rw [hyvec, eval_rename_wLowCollapse]
      rw [eval_topASub_eq_eval_pderiv]
      have hnt : top4V ∉ (pderiv top4V Q).vars := by
        rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]; exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
      have h3 : eval (extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) 0) (pderiv top4V Q) =
          eval (topProfile (y 0) (y 1) (y 2) (fun _ ↦ y 3) 0) (pderiv top4V Q) := by
        refine congrArg (fun f ↦ eval f _) (funext fun v ↦ ?_)
        unfold extTop4 wLowNonTop wLowCollapse topProfile
        by_cases hv : v = top4V
        · subst hv; simp [show Cube.weight top4V = 4 by decide]
        · simp only [dite_eq_right hv]
          have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
          have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
          rcases hc with h0 | h1 | h2 | h3
          · simp [h0]
          · simp [h1]
          · simp [h2]
          · simp [h3]
      rw [h3, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (y 0) (y 1) (y 2) (y 3)).1, ← hyvec]
    have hB_low : eval y (rename wLowCollapse (topBSub Q)) = -x4Val Q y * eval y (allDegA Q) := by
      have hroot := eval_splitProfX_eq_zero hMA h.hΔ hαy
      rw [hprof] at hroot
      have hu : extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y) =
          update (extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) 0) top4V (x4Val Q y) := by
        funext w; unfold extTop4; by_cases hw : w = top4V <;> simp [hw]
      rw [hu, eval_update_linear (hMA top4V), eval_evalZeroVar, ← eval_killVarBT,
        ← eval_topBSub_eq_eval_killVarBT, ← eval_topASub_eq_eval_pderiv] at hroot
      have hA' : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topASub Q) = eval y (allDegA Q) := by
        rw [← hA_low]; conv_rhs => rw [hyvec, eval_rename_wLowCollapse]
      conv_lhs => rw [hyvec, eval_rename_wLowCollapse]
      rw [hA'] at hroot; linear_combination hroot
    have hx4y : x4Val Q y = p.eval (y 2) / q.eval (y 2) := by
      rw [hA_low, hB_low] at hey
      field_simp [hqy]; apply mul_right_cancel₀ hAy; linear_combination -hey
    have hws : (w1Sub 1).1 = singV 1 := by decide
    rw [hws, hp0, hx4y] at hpd_s1
    rw [map_add, map_mul, map_mul, eval_liftVarR1, eval_liftVarR1]
    have hrenB : eval y (rename wLowCollapse (pderiv (w1Sub 1) (topBSub Q))) =
        eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w1Sub 1) (topBSub Q)) := by
      conv_lhs => rw [hyvec, eval_rename_wLowCollapse]
    have hrenA : eval y (rename wLowCollapse (pderiv (w1Sub 1) (topASub Q))) =
        eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w1Sub 1) (topASub Q)) := by
      conv_lhs => rw [hyvec, eval_rename_wLowCollapse]
    rw [hrenB, hrenA]
    field_simp [hqy] at hpd_s1
    linear_combination -hpd_s1
  -- Evaluate `hwLow_s1` at `![x 1, x 2, x 3, x4Val Q x]` (= `U`!) to get `q(x 3) * B_2 + p(x 3) * A_2 = 0`!
  let gU : NonTop4 → K := wLowNonTop (x 1) (x 2) (x 3) (x4Val Q x)
  have hU_eq : U = extTop4 gU 0 := by
    funext v; unfold U layU topProfile extTop4 gU wLowNonTop wLowCollapse
    have hxvec : x = ![x 0, x 1, x 2, x 3] := by funext j; fin_cases j <;> rfl
    rw [← hxvec]
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight top4V = 4 by decide]
    · simp only [dite_eq_right hv]
      have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h3]
  have hev_s1 := congrArg (eval ![x 1, x 2, x 3, x4Val Q x]) hwLow_s1
  rw [map_zero, map_add, map_mul, map_mul, eval_liftVarR1, eval_liftVarR1,
    eval_rename_wLowCollapse, eval_rename_wLowCollapse] at hev_s1
  have hpd_ext (G : MvPolynomial NonTop4 K) (P4 : MvPolynomial (Vertex 4) K)
      (hG_deg : G.degreeOf (w1Sub 1) ≤ 1) (hP4_deg : P4.degreeOf (w1Sub 1).1 ≤ 1)
      (hGP4 : ∀ g : NonTop4 → K, eval g G = eval (extTop4 g 0) P4) :
      eval U (pderiv (w1Sub 1).1 P4) = eval gU (pderiv (w1Sub 1) G) := by
    rw [hU_eq]
    have hP1 := eval_update_linear hP4_deg (extTop4 gU 0) 1
    have hP0 := eval_update_linear hP4_deg (extTop4 gU 0) 0
    have hG1 := eval_update_linear hG_deg gU 1
    have hG0 := eval_update_linear hG_deg gU 0
    have hupd (t : K) : update (extTop4 gU 0) (w1Sub 1).1 t = extTop4 (update gU (w1Sub 1) t) 0 := by
      funext w; unfold extTop4
      by_cases hw : w = top4V
      · subst hw; rw [update_of_ne (w1Sub 1).2.symm]; simp
      · by_cases hwv : w = (w1Sub 1).1
        · subst hwv; simp [(w1Sub 1).2]
        · have hne : (⟨w, hw⟩ : NonTop4) ≠ w1Sub 1 := fun h' ↦ hwv (congrArg Subtype.val h')
          simp [hw, hwv, hne]
    rw [hupd 1, ← hGP4] at hP1; rw [hupd 0, ← hGP4] at hP0
    linear_combination -(hP1 - hP0) + (hG1 - hG0)
  have hv2 : v4Low 2 = (w1Sub 1).1 := by decide
  have hF2 : eval 0 (pderiv 2 F) = 0 := by
    dsimp only [F]
    rw [map_add, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, add_zero,
      map_add, map_mul, map_mul, eval_C, eval_C, pderiv_regPsi, pderiv_regPsi,
      eval_regPsi, eval_regPsi, embedV4_zero, zero_add, hv2]
    have hdegB : (killVarBT top4V Q).degreeOf (w1Sub 1).1 ≤ 1 :=
      (GlobalO1Branch2.degreeOf_killVarBT_le top4V _ Q).trans (hMA _)
    rw [hpd_ext (topBSub Q) (killVarBT top4V Q) (degreeOf_topBSub_le_one hMA _) hdegB
        (fun g ↦ by rw [eval_topBSub_eq_eval_killVarBT]),
      hpd_ext (topASub Q) (pderiv top4V Q) (degreeOf_topASub_le_one hMA _)
        ((pderiv_degreeOf_le_bt top4V _ Q).trans (hMA _)) (fun g ↦ eval_topASub_eq_eval_pderiv Q g)]
    exact hev_s1
  have hFr (r : Fin 15) : eval 0 (pderiv r F) = 0 := by
    dsimp only [F] at hF2 ⊢
    rw [map_add, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, add_zero,
      map_add, map_mul, map_mul, eval_C, eval_C] at hF2 ⊢
    rw [hgB r, hgA r]
    linear_combination r1D r * hF2
  -- Since all first derivatives of `F` at `0` vanish, `homogeneousComponent 1 F = 0`!
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with hdeg
  · have hex : ∃ r0 : Fin 15, s = Finsupp.single r0 1 := by
      have hsum : ∑ u ∈ s.support, s u = 1 := hdeg
      have hne : s.support.Nonempty := by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
        rw [h0, Finset.sum_empty] at hsum; omega
      obtain ⟨r0, hr0⟩ := hne
      have hs0 : s r0 ≥ 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr0)
      refine ⟨r0, Finsupp.ext fun r ↦ ?_⟩
      by_cases hr : r = r0
      · subst hr; rw [Finsupp.single_eq_same]
        have hle : s r ≤ ∑ u ∈ s.support, s u := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr0
        omega
      · rw [Finsupp.single_eq_of_ne hr]
        by_contra hpos
        have hmem : r ∈ s.support := Finsupp.mem_support_iff.mpr hpos
        have hpair : s r0 + s r ≤ ∑ u ∈ s.support, s u := by
          have hsub : ({r0, r} : Finset (Fin 15)) ⊆ s.support := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
          calc
            s r0 + s r = ∑ u ∈ ({r0, r} : Finset (Fin 15)), s u := (Finset.sum_pair (Ne.symm hr)).symm
            _ ≤ ∑ u ∈ s.support, s u := Finset.sum_le_sum_of_subset hsub
        omega
    obtain ⟨r0, rfl⟩ := hex
    have h1 := hFr r0
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv] at h1
    simpa using h1
  · rfl

/-- Exact divisibility kill for `f₂` (used in BOTH §4.3 and §5 Case 1): if `r1HPoly P ∣ f₂`, then
`f₂ = 0`! Uses only multiaffinity, `topB_phi_zero`, and forward + reversed `hS` factorizations. -/
theorem r1_f2_zero_of_h_dvd [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (h : SingData Q)
    (hR1 : IsGlobalR1 Q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (hWy0_rev : rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) ≠ 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) {P : K} (hP : P ≠ 0) (hqx : q.eval (x 2) ≠ 0)
    (hdvd : r1HPoly P ∣ homogeneousComponent 2
      (C (q.eval (x 3)) * regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q) +
        C (p.eval (x 3)) * regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q))) :
    homogeneousComponent 2
      (C (q.eval (x 3)) * regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q) +
        C (p.eval (x 3)) * regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0 := by
  have hMA := hcore.cand.multiAffine
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  set F := C (q.eval (x 3)) * regPsi U (killVarBT top4V Q) +
    C (p.eval (x 3)) * regPsi U (pderiv top4V Q)
  set f2 := homogeneousComponent 2 F
  obtain ⟨g, hg⟩ := hdvd
  by_cases hg0 : g = 0
  · rw [hg, hg0, mul_zero]
  have hh_hom : (r1HPoly P).IsHomogeneous 1 := by
    rw [r1HPoly_eq]
    have hX (r : Fin 15) : (X r : MvPolynomial (Fin 15) K).IsHomogeneous 1 := isHomogeneous_X K r
    exact (((((((hX 1).sub (hX 2)).add (hX 3)).sub (hX 4)).C_mul P).add (hX 11)).sub (hX 12)).add (hX 13) |>.sub (hX 14)
  have hh_ne : r1HPoly P ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (Pi.single (11 : Fin 15) (1 : K))) h0
    rw [r1HPoly_eq, map_zero] at h1
    simp [Pi.single_apply] at h1
  have hg_hom : g.IsHomogeneous 1 := by
    have hmul : (r1HPoly P * g).IsHomogeneous 2 := hg ▸ homogeneousComponent_isHomogeneous 2 F
    obtain ⟨dg, hdg⟩ : ∃ dg, g.IsHomogeneous dg := by
      have h1 := RegCascade.isHomogeneous_of_mul hh_ne hg0 hmul
      obtain ⟨a, b, -, -, hgb⟩ := h1
      exact ⟨b, hgb⟩
    have hadd : (r1HPoly P * g).IsHomogeneous (1 + dg) := hh_hom.mul hdg
    have heq := hadd.inj_right hmul (mul_ne_zero hh_ne hg0)
    have hdg1 : dg = 1 := by omega
    rwa [← hdg1]
  -- Write `g = ∑ r : Fin 15, C (g_r) * X r` with `g_r := g.coeff (Finsupp.single r 1)`.
  let gc (r : Fin 15) : K := g.coeff (Finsupp.single r 1)
  have hg_eq : g = ∑ r : Fin 15, C (gc r) * X r := by
    ext s; rw [MvPolynomial.coeff_sum]
    by_cases hdeg : s.degree = 1
    · have hex : ∃ r0 : Fin 15, s = Finsupp.single r0 1 := by
        have hsum : ∑ u ∈ s.support, s u = 1 := hdeg
        have hne : s.support.Nonempty := by
          by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
          rw [h0, Finset.sum_empty] at hsum; omega
        obtain ⟨r0, hr0⟩ := hne
        have hs0 : s r0 ≥ 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr0)
        refine ⟨r0, Finsupp.ext fun r ↦ ?_⟩
        by_cases hr : r = r0
        · subst hr; rw [Finsupp.single_eq_same]
          have hle : s r ≤ ∑ u ∈ s.support, s u := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr0
          omega
        · rw [Finsupp.single_eq_of_ne hr]
          by_contra hpos
          have hmem : r ∈ s.support := Finsupp.mem_support_iff.mpr hpos
          have hpair : s r0 + s r ≤ ∑ u ∈ s.support, s u := by
            have hsub : ({r0, r} : Finset (Fin 15)) ⊆ s.support := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption
            calc
              s r0 + s r = ∑ u ∈ ({r0, r} : Finset (Fin 15)), s u := (Finset.sum_pair (Ne.symm hr)).symm
              _ ≤ ∑ u ∈ s.support, s u := Finset.sum_le_sum_of_subset hsub
          omega
      obtain ⟨r0, rfl⟩ := hex
      rw [Finset.sum_eq_single r0]
      · simp [gc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
      · intro r _ hrr0
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (by
          intro heq; apply hrr0
          have := congrArg (fun m : Fin 15 →₀ ℕ ↦ m r) heq; simp [hrr0] at this), mul_zero]
      · intro h0; exact False.elim (h0 (Finset.mem_univ r0))
    · have h0 : g.coeff s = 0 := by
        by_contra hne
        have hw := hg_hom hne
        have hsd : s.degree = 1 := by
          simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hw
        exact hdeg hsd
      rw [h0]; symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (fun heq ↦ hdeg (by
        rw [← heq, Finsupp.degree_single])), mul_zero]
  -- Extract coefficients of `f2 = r1HPoly P * g` via `pderiv i (pderiv j f2)` evaluated at `0`!
  have hcoeff_prod (i j : Fin 15) :
      eval 0 (pderiv i (pderiv j f2)) = r1H P i * gc j + r1H P j * gc i := by
    have hpd_lin (u : Fin 15 → K) (k : Fin 15) : pderiv k (linForm u) = C (u k) := by
      unfold linForm; rw [map_sum]
      rw [Finset.sum_eq_single k]
      · rw [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul]
        ring
      · intro r _ hrk
        rw [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_of_ne hrk, smul_eq_mul, smul_eq_mul]
        ring
      · intro h0; exact False.elim (h0 (Finset.mem_univ k))
    have h0_lin (u : Fin 15 → K) : eval 0 (linForm u) = 0 := by
      unfold linForm; simp
    have hg_lin : g = linForm gc := hg_eq
    rw [hg, r1HPoly, hg_lin, Derivation.leibniz, hpd_lin, hpd_lin, smul_eq_mul, smul_eq_mul,
      map_add, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C, hpd_lin, hpd_lin,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [map_add, map_mul, eval_C, mul_zero, zero_mul, add_zero, zero_add, h0_lin]
    ring
  have hpd_f2_eq_F (i j : Fin 15) :
      eval 0 (pderiv i (pderiv j f2)) = eval 0 (pderiv i (pderiv j F)) := by
    have hcoef (G : MvPolynomial (Fin 15) K) :
        eval 0 (pderiv i (pderiv j G)) =
          (if i = j then (2 : K) else 1) * G.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
        MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Finsupp.zero_apply, zero_add, Nat.cast_one, mul_one,
          Finsupp.single_eq_same]; norm_num; ring
      · simp only [if_neg hij, one_mul, Finsupp.zero_apply, zero_add, Nat.cast_one, mul_one,
          Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij), add_comm (Finsupp.single j 1)]
        norm_num
    rw [hcoef f2, hcoef F]
    congr 1
    rw [MvPolynomial.coeff_homogeneousComponent,
      if_pos (by rw [map_add Finsupp.degree, Finsupp.degree_single, Finsupp.degree_single])]
  -- (1) Multiaffinity: `F.degreeOf r ≤ 1` kills `gc r` whenever `r1H P r ≠ 0` (`r = 1,2,3,4,11,12,13,14`)!
  have hF_deg (r : Fin 15) : F.degreeOf r ≤ 1 := by
    have hdA := (sing_reg_setup h hαx hAx).2.2.2.1 r
    have hdB := (sing_reg_setup h hαx hAx).2.2.2.2.1 r
    refine (MvPolynomial.degreeOf_add_le r _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_mul_le r _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hdB)
    · exact (MvPolynomial.degreeOf_mul_le r _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hdA)
  have hkill_sq (r : Fin 15) (hr : r1H P r ≠ 0) : gc r = 0 := by
    have h1 := hcoeff_prod r r
    rw [hpd_f2_eq_F] at h1
    have h0 : pderiv r (pderiv r F) = 0 :=
      MvPolynomial.pderiv_eq_zero_of_notMem_vars
        (by rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]; exact degreeOf_pderiv_self_eq_zero_bt (hF_deg r))
    rw [h0, map_zero] at h1
    have h2 : (2 : K) * r1H P r * gc r = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hr)
  have hg1 : gc 1 = 0 := hkill_sq 1 (by simp [r1H, hP])
  have hg2 : gc 2 = 0 := hkill_sq 2 (by simp [r1H, hP])
  have hg3 : gc 3 = 0 := hkill_sq 3 (by simp [r1H, hP])
  have hg4 : gc 4 = 0 := hkill_sq 4 (by simp [r1H, hP])
  have hg11 : gc 11 = 0 := hkill_sq 11 (by simp [r1H])
  have hg12 : gc 12 = 0 := hkill_sq 12 (by simp [r1H])
  have hg13 : gc 13 = 0 := hkill_sq 13 (by simp [r1H])
  have hg14 : gc 14 = 0 := hkill_sq 14 (by simp [r1H])
  -- (2) `hS_vanish_diag_phi` (with `hhS_not0`) kills `gc 0` via `[X 0 * X 11] f2 = 0`!
  have hg0_coeff : gc 0 = 0 := by
    have h1 := hcoeff_prod 0 11
    rw [hpd_f2_eq_F] at h1
    obtain ⟨hS0, α0, β0, hhS0_ne, hα0_ne, hβ0_ne, hAeq0, hBeq0, hcop0, hα0_sub, hβ0_sub,
      hhS0_not0, hhS0_deg, hwLow_hS0, hwLow_α0⟩ := exists_alive_factorization hcore hWy0
    have hhS0_s1 : ∀ u ∈ hS0.vars, s1Collapse4 u = u := fun u hu ↦ by
      have hmem : u ∈ (rename s1Collapse4 (topASub Q)).vars := by
        by_contra hnot; exact notMem_vars_of_dvd hcore.s1A_ne ⟨α0, hAeq0⟩ hnot hu
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub Q) hmem)
      exact (show ∀ z : NonTop4, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) w
    obtain ⟨ha1, ha2, ha3⟩ := hS_notMem_a123 hcore h.hα h.hΔ hR1 hhS0_ne hα0_ne hβ0_ne hAeq0 hBeq0
    have hx4_eq : x4Val Q ![x 0, x 1, x 2, x 3] = p.eval (x 2) / q.eval (x 2) := by
      have hrel := eval_wLow_phi_zero_r1 hcore x
      have hxv : ![x 0, x 1, x 2, x 3] = x := by funext j; fin_cases j <;> rfl
      have hrenB : eval x (rename wLowCollapse (topBSub Q)) =
          eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) := by
        conv_lhs => rw [← hxv, eval_rename_wLowCollapse]
      have hrenA : eval x (rename wLowCollapse (topASub Q)) =
          eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) := by
        conv_lhs => rw [← hxv, eval_rename_wLowCollapse]
      rw [hrenB, hrenA] at hrel
      have hprof : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
        funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
      have hA_low : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = eval x (allDegA Q) := by
        rw [eval_topASub_eq_eval_pderiv]
        have hnt : top4V ∉ (pderiv top4V Q).vars := by
          rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
          exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
        have h1' : eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (pderiv top4V Q) =
            eval (splitProfX Q x) (pderiv top4V Q) := by
          rw [hprof]; refine eval_eq_of_eq_on_vars_r1 fun w hw ↦ ?_
          have hne : w ≠ top4V := fun h0 ↦ hnt (by subst h0; exact hw)
          unfold extTop4; simp [hne]
        rw [h1', eval_splitProfX_pderiv_top_r1 hMA]
      have hB_low : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) =
          -x4Val Q x * eval x (allDegA Q) := by
        have hroot := eval_splitProfX_eq_zero hMA h.hΔ hαx
        rw [hprof, eval_extTop4_eq_r1 hMA, hA_low] at hroot
        linear_combination hroot
      rw [hA_low, hB_low] at hrel
      rw [hxv]; field_simp [hqx]; apply mul_right_cancel₀ hAx; linear_combination -hrel
    have htp (s t : K) : eval (s • Pi.single (0 : Fin 15) (1 : K) + t • Pi.single (11 : Fin 15) (1 : K)) F = 0 := by
      dsimp only [F]
      rw [map_add, map_mul, map_mul, eval_C, eval_C, eval_regPsi, eval_regPsi]
      let g_st : NonTop4 → K :=
        update (update (wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2))) bSub (x 1 + s))
          (w3Sub 0) (p.eval (x 2) / q.eval (x 2) + t)
      have harg : embedV4 (s • Pi.single (0 : Fin 15) (1 : K) + t • Pi.single (11 : Fin 15) (1 : K)) + U =
          extTop4 g_st 0 := by
        funext v
        by_cases hv : v = top4V
        · subst hv; unfold U layU topProfile extTop4
          simp [embedV4_top, show Cube.weight top4V = 4 by decide]
        · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
          rw [Pi.add_apply, embedV4_v4Low]
          have hne_r : v4Low r ≠ top4V := hv
          unfold U layU topProfile extTop4 g_st wLowNonTop
          rw [dite_eq_right hne_r, hx4_eq, wt_v4Low r]
          have hsub_eq (u : NonTop4) : ((⟨v4Low r, hne_r⟩ : NonTop4) = u) ↔ v4Low r = u.1 := Subtype.ext_iff
          have hne_w3 : ∀ r' : Fin 15, (v4Low r' = (w3Sub 0).1) ↔ r' = 11 := by decide
          have heq_b : ∀ r' : Fin 15, (v4Low r' = bSub.1) ↔ r' = 0 := by decide
          simp only [update_apply, wLowCollapse_v4Low r, hsub_eq, hne_w3, heq_b]
          fin_cases r <;>
            simp [Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm]
      have hg_s1 : g_st ∘ s1Collapse4 = g_st := by
        funext u; dsimp only [Function.comp_apply, g_st]
        have hwt : Cube.weight (s1Collapse4 u).1 = Cube.weight u.1 :=
          (show ∀ v : NonTop4, Cube.weight (s1Collapse4 v).1 = Cube.weight v.1 by decide) u
        by_cases hu0 : u = w3Sub 0
        · subst hu0; rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide]
        · have hne0 : s1Collapse4 u ≠ w3Sub 0 := fun h' ↦
            hu0 ((show ∀ v : NonTop4, s1Collapse4 v = w3Sub 0 ↔ v = w3Sub 0 by decide) u |>.mp h')
          rw [update_of_ne hne0, update_of_ne hu0]
          by_cases hub : u = bSub
          · subst hub; rw [show s1Collapse4 bSub = bSub by decide]
          · have hneb : s1Collapse4 u ≠ bSub := fun h' ↦
              hub ((show ∀ v : NonTop4, s1Collapse4 v = bSub ↔ v = bSub by decide) u |>.mp h')
            rw [update_of_ne hneb, update_of_ne hub]
            unfold wLowNonTop wLowCollapse; simp [hwt]
      have hhS_val : eval g_st hS0 = 0 := by
        rw [eval_hS_eq_evalS1H hhS0_s1 hhS0_not0 ha1 ha2 ha3]
        have hb : g_st bSub = x 1 + s := by
          simp [g_st, update_of_ne (show bSub ≠ w3Sub 0 by decide)]
        have hu : g_st (w1Sub 0) = x 2 := by
          rw [show g_st (w1Sub 0) = wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) (w1Sub 0) by
            simp [g_st, update_of_ne (show w1Sub 0 ≠ w3Sub 0 by decide),
              update_of_ne (show w1Sub 0 ≠ bSub by decide)]]
          rfl
        have hs' : g_st (w1Sub 1) = x 2 := by
          rw [show g_st (w1Sub 1) = wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) (w1Sub 1) by
            simp [g_st, update_of_ne (show w1Sub 1 ≠ w3Sub 0 by decide),
              update_of_ne (show w1Sub 1 ≠ bSub by decide)]]
          rfl
        have ht' : g_st (w2Sub 1 2 (by decide)) = x 3 := by
          rw [show g_st (w2Sub 1 2 (by decide)) = wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) (w2Sub 1 2 (by decide)) by
            simp [g_st, update_of_ne (show w2Sub 1 2 (by decide) ≠ w3Sub 0 by decide),
              update_of_ne (show w2Sub 1 2 (by decide) ≠ bSub by decide)]]
          rfl
        have hl1 : g_st (w3Sub 1) = p.eval (x 2) / q.eval (x 2) := by
          rw [show g_st (w3Sub 1) = wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) (w3Sub 1) by
            simp [g_st, update_of_ne (show w3Sub 1 ≠ w3Sub 0 by decide),
              update_of_ne (show w3Sub 1 ≠ bSub by decide)]]
          rfl
        have hl2 : g_st (w3Sub 2) = p.eval (x 2) / q.eval (x 2) := by
          rw [show g_st (w3Sub 2) = wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) (w3Sub 2) by
            simp [g_st, update_of_ne (show w3Sub 2 ≠ w3Sub 0 by decide),
              update_of_ne (show w3Sub 2 ≠ bSub by decide)]]
          rfl
        have hl3 : g_st (w3Sub 3) = p.eval (x 2) / q.eval (x 2) := by
          rw [show g_st (w3Sub 3) = wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) (w3Sub 3) by
            simp [g_st, update_of_ne (show w3Sub 3 ≠ w3Sub 0 by decide),
              update_of_ne (show w3Sub 3 ≠ bSub by decide)]]
          rfl
        rw [hb, hu, hs', ht', hl1, hl2, hl3]
        exact hS_vanish_diag_phi hcore h.hα h.hΔ hR1 hWy0 hAeq0 hBeq0 hcop0 hα0_sub hβ0_sub
          hhS0_not0 hhS0_deg hwLow_hS0 hwLow_α0 (x 1 + s) (x 2) (x 3) hqx
      have hA_g0 : eval (extTop4 g_st 0) (pderiv top4V Q) = 0 := by
        rw [← eval_topASub_eq_eval_pderiv]
        have hren : eval g_st (rename s1Collapse4 (topASub Q)) = eval g_st (topASub Q) := by
          rw [eval_rename, hg_s1]
        rw [← hren, hAeq0, map_mul, hhS_val, zero_mul]
      have hB_g0 : eval (extTop4 g_st 0) (killVarBT top4V Q) = 0 := by
        rw [← eval_topBSub_eq_eval_killVarBT]
        have hren : eval g_st (rename s1Collapse4 (topBSub Q)) = eval g_st (topBSub Q) := by
          rw [eval_rename, hg_s1]
        rw [← hren, hBeq0, map_mul, hhS_val, zero_mul]
      rw [harg, hA_g0, hB_g0, mul_zero, mul_zero, add_zero]
    have h00 := htp 0 0; have h10 := htp 1 0; have h01 := htp 0 1; have h11 := htp 1 1
    have hdiff : eval 0 (pderiv 0 (pderiv 11 F)) =
        eval ((1 : K) • Pi.single (0 : Fin 15) (1 : K) + (1 : K) • Pi.single (11 : Fin 15) (1 : K)) F -
        eval ((1 : K) • Pi.single (0 : Fin 15) (1 : K) + (0 : K) • Pi.single (11 : Fin 15) (1 : K)) F -
        eval ((0 : K) • Pi.single (0 : Fin 15) (1 : K) + (1 : K) • Pi.single (11 : Fin 15) (1 : K)) F +
        eval ((0 : K) • Pi.single (0 : Fin 15) (1 : K) + (0 : K) • Pi.single (11 : Fin 15) (1 : K)) F := by
      have hlin11 (w : Fin 15 → K) (t : K) : eval (update w 11 t) F =
          eval w (evalZeroVar 11 F) + t * eval w (pderiv 11 F) :=
        eval_update_linear (hF_deg 11) w t
      have hlin0 (s : K) : eval (update (0 : Fin 15 → K) 0 s) (pderiv 11 F) =
          eval (0 : Fin 15 → K) (evalZeroVar 0 (pderiv 11 F)) + s * eval 0 (pderiv 0 (pderiv 11 F)) :=
        eval_update_linear ((degreeOf_pderiv_le 11 0 F).trans (hF_deg 0)) 0 s
      have hu11 : (1 : K) • Pi.single (0 : Fin 15) (1 : K) + (1 : K) • Pi.single (11 : Fin 15) (1 : K) =
          update (update (0 : Fin 15 → K) 0 1) 11 1 := by
        funext r; fin_cases r <;> simp [Pi.single_apply]
      have hu10 : (1 : K) • Pi.single (0 : Fin 15) (1 : K) + (0 : K) • Pi.single (11 : Fin 15) (1 : K) =
          update (update (0 : Fin 15 → K) 0 1) 11 0 := by
        funext r; fin_cases r <;> simp [Pi.single_apply]
      have hu01 : (0 : K) • Pi.single (0 : Fin 15) (1 : K) + (1 : K) • Pi.single (11 : Fin 15) (1 : K) =
          update (update (0 : Fin 15 → K) 0 0) 11 1 := by
        funext r; fin_cases r <;> simp [Pi.single_apply]
      have hu00 : (0 : K) • Pi.single (0 : Fin 15) (1 : K) + (0 : K) • Pi.single (11 : Fin 15) (1 : K) =
          update (update (0 : Fin 15 → K) 0 0) 11 0 := by
        funext r; fin_cases r <;> simp [Pi.single_apply]
      rw [hu11, hu10, hu01, hu00, hlin11, hlin11, hlin11, hlin11, hlin0 1, hlin0 0]
      ring
    rw [h11, h10, h01, h00] at hdiff
    have hpd0 : eval 0 (pderiv 0 (pderiv 11 F)) = 0 := by linear_combination hdiff
    rw [hpd0, show r1H P 0 = 0 by simp [r1H], show r1H P 11 = 1 by simp [r1H]] at h1
    linear_combination -h1
  -- (3) Helper: from an alive factorization on `Q` (forward or reversed), mixed derivatives
  -- `∂_{w2Sub 0 j} ∂_{w3Sub 0} A(U) = 0` and `B(U) = 0`!
  have hmixed_kill (R : MvPolynomial (Vertex 4) K) (hcoreR : MasterMCore R p q)
      (hαR : allDegAlpha R ≠ 0) (hΔR : allDegDisc R = 0) (hR1R : IsGlobalR1 R)
      (hWy0R : rename s1Collapse4 (wronskianSub R (w3Sub 0)) ≠ 0)
      (gUR : NonTop4 → K) (hgUR_eq : gUR = wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)))
      (v : NonTop4) (hv_a : v = w2Sub 0 1 (by decide) ∨ v = w2Sub 0 2 (by decide) ∨ v = w2Sub 0 3 (by decide)) :
      eval (extTop4 gUR 0) (pderiv v.1 (pderiv (w3Sub 0).1 (pderiv top4V R))) = 0 ∧
      eval (extTop4 gUR 0) (pderiv v.1 (pderiv (w3Sub 0).1 (killVarBT top4V R))) = 0 := by
    have hMAR := hcoreR.cand.multiAffine
    obtain ⟨hSR, αR, βR, hhSR_ne, hαR_ne, hβR_ne, hAeqR, hBeqR, hcopR, hαR_sub, hβR_sub,
      hhSR_not0, hhSR_deg, hwLow_hSR, hwLow_αR⟩ := exists_alive_factorization hcoreR hWy0R
    have hhSR_s1 : ∀ u ∈ hSR.vars, s1Collapse4 u = u := fun u hu ↦ by
      have h1 : u ∈ (rename s1Collapse4 (topASub R)).vars := by
        by_contra hnot; exact notMem_vars_of_dvd hcoreR.s1A_ne ⟨αR, hAeqR⟩ hnot hu
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub R) h1)
      exact (show ∀ z : NonTop4, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) w
    obtain ⟨ha1, ha2, ha3⟩ := hS_notMem_a123 hcoreR hαR hΔR hR1R hhSR_ne hαR_ne hβR_ne hAeqR hBeqR
    have hv_not : v ∉ hSR.vars := by rcases hv_a with rfl | rfl | rfl <;> assumption
    have hv_uniq : ∀ u : NonTop4, s1Collapse4 u = v ↔ u = v := by
      rcases hv_a with rfl | rfl | rfl <;> decide
    have hpd_comm (w : NonTop4) (hw_uniq : ∀ u : NonTop4, s1Collapse4 u = w ↔ u = w)
        (P4 : MvPolynomial NonTop4 K) :
        pderiv w (rename s1Collapse4 P4) = rename s1Collapse4 (pderiv w P4) := by
      induction P4 using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a u ih =>
        rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, rename_X, ih, pderiv_X, pderiv_X]
        by_cases hu : u = w
        · subst hu; rw [(hw_uniq u).mpr rfl]; simp
        · have hne : s1Collapse4 u ≠ w := fun heq ↦ hu ((hw_uniq u).mp heq)
          rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne, map_zero]
    have hgUR_s1 : gUR ∘ s1Collapse4 = gUR := by
      funext u; rw [hgUR_eq]; dsimp only [Function.comp_apply, wLowNonTop]
      rw [wLowCollapse_comp_s1Collapse4]
    have hhSR_0 : eval gUR hSR = 0 := by
      rw [hgUR_eq, eval_hS_eq_evalS1H hhSR_s1 hhSR_not0 ha1 ha2 ha3]
      exact hS_vanish_diag_phi hcoreR hαR hΔR hR1R hWy0R hAeqR hBeqR hcopR hαR_sub hβR_sub
        hhSR_not0 hhSR_deg hwLow_hSR hwLow_αR (x 1) (x 2) (x 3) hqx
    have h2_ext (G4 : MvPolynomial NonTop4 K) (P4 : MvPolynomial (Vertex 4) K) (fac : MvPolynomial NonTop4 K)
        (hG_d0 : G4.degreeOf (w3Sub 0) ≤ 1) (hG_dv : G4.degreeOf v ≤ 1)
        (hP_d0 : P4.degreeOf (w3Sub 0).1 ≤ 1) (hP_dv : P4.degreeOf v.1 ≤ 1)
        (hGP4 : ∀ g : NonTop4 → K, eval g G4 = eval (extTop4 g 0) P4)
        (hfac : rename s1Collapse4 G4 = hSR * fac) :
        eval (extTop4 gUR 0) (pderiv v.1 (pderiv (w3Sub 0).1 P4)) = 0 := by
      have hv_ne_0 : v ≠ w3Sub 0 := by rcases hv_a with rfl | rfl | rfl <;> decide
      have hupd2 (s t : K) :
          update (update (extTop4 gUR 0) (w3Sub 0).1 s) v.1 t =
            extTop4 (update (update gUR (w3Sub 0) s) v t) 0 := by
        funext w; unfold extTop4
        by_cases hw : w = top4V
        · subst hw; rw [update_of_ne v.2.symm, update_of_ne (w3Sub 0).2.symm]; simp
        · by_cases hwv : w = v.1
          · subst hwv; simp [v.2]
          · have hnev : (⟨w, hw⟩ : NonTop4) ≠ v := fun h' ↦ hwv (congrArg Subtype.val h')
            by_cases hw0 : w = (w3Sub 0).1
            · subst hw0; simp [(w3Sub 0).2, hwv, hnev]
            · have hne0 : (⟨w, hw⟩ : NonTop4) ≠ w3Sub 0 := fun h' ↦ hw0 (congrArg Subtype.val h')
              simp [hw, hwv, hw0, hnev, hne0]
      have hfd (H : MvPolynomial (Vertex 4) K) (h0 : H.degreeOf (w3Sub 0).1 ≤ 1) (hv' : H.degreeOf v.1 ≤ 1) :
          eval (extTop4 gUR 0) (pderiv v.1 (pderiv (w3Sub 0).1 H)) =
            eval (update (update (extTop4 gUR 0) (w3Sub 0).1 1) v.1 1) H -
            eval (update (update (extTop4 gUR 0) (w3Sub 0).1 1) v.1 0) H -
            eval (update (update (extTop4 gUR 0) (w3Sub 0).1 0) v.1 1) H +
            eval (update (update (extTop4 gUR 0) (w3Sub 0).1 0) v.1 0) H := by
        have hlin_v (w : Vertex 4 → K) (t : K) :
            eval (update w v.1 t) H = eval w (evalZeroVar v.1 H) + t * eval w (pderiv v.1 H) :=
          eval_update_linear hv' w t
        have hlin_0 (s : K) :
            eval (update (extTop4 gUR 0) (w3Sub 0).1 s) (pderiv v.1 H) =
              eval (extTop4 gUR 0) (evalZeroVar (w3Sub 0).1 (pderiv v.1 H)) +
                s * eval (extTop4 gUR 0) (pderiv (w3Sub 0).1 (pderiv v.1 H)) :=
          eval_update_linear ((degreeOf_pderiv_le v.1 (w3Sub 0).1 H).trans h0) (extTop4 gUR 0) s
        have hcomm : pderiv (w3Sub 0).1 (pderiv v.1 H) = pderiv v.1 (pderiv (w3Sub 0).1 H) := by
          ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
            MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
          have hne' : (w3Sub 0).1 ≠ v.1 := fun h' ↦ hv_ne_0 (Subtype.ext h'.symm)
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hne',
            Finsupp.single_eq_of_ne hne'.symm, add_zero]
          rw [add_assoc, add_comm (Finsupp.single (w3Sub 0).1 1), ← add_assoc]; ring
        rw [hlin_v _ 1, hlin_v _ 0, hlin_v _ 1, hlin_v _ 0, hlin_0 1, hlin_0 0, hcomm]
        ring
      have hfdG :
          eval gUR (pderiv v (pderiv (w3Sub 0) G4)) =
            eval (update (update gUR (w3Sub 0) 1) v 1) G4 -
            eval (update (update gUR (w3Sub 0) 1) v 0) G4 -
            eval (update (update gUR (w3Sub 0) 0) v 1) G4 +
            eval (update (update gUR (w3Sub 0) 0) v 0) G4 := by
        have hlin_v (w : NonTop4 → K) (t : K) :
            eval (update w v t) G4 = eval w (evalZeroVar v G4) + t * eval w (pderiv v G4) :=
          eval_update_linear hG_dv w t
        have hlin_0 (s : K) :
            eval (update gUR (w3Sub 0) s) (pderiv v G4) =
              eval gUR (evalZeroVar (w3Sub 0) (pderiv v G4)) +
                s * eval gUR (pderiv (w3Sub 0) (pderiv v G4)) :=
          eval_update_linear ((degreeOf_pderiv_le v (w3Sub 0) G4).trans hG_d0) gUR s
        have hcomm : pderiv (w3Sub 0) (pderiv v G4) = pderiv v (pderiv (w3Sub 0) G4) := by
          ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
            MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hv_ne_0,
            Finsupp.single_eq_of_ne hv_ne_0.symm, add_zero]
          rw [add_assoc, add_comm (Finsupp.single (w3Sub 0) 1), ← add_assoc]; ring
        rw [hlin_v _ 1, hlin_v _ 0, hlin_v _ 1, hlin_v _ 0, hlin_0 1, hlin_0 0, hcomm]
        ring
      rw [hfd P4 hP_d0 hP_dv, hupd2, hupd2, hupd2, hupd2, ← hGP4, ← hGP4, ← hGP4, ← hGP4, ← hfdG]
      have he := congrArg (eval gUR) (congrArg (pderiv v) (congrArg (pderiv (w3Sub 0)) hfac))
      rw [hpd_comm (w3Sub 0) (by decide), hpd_comm v hv_uniq, eval_rename, hgUR_s1,
        Derivation.leibniz, MvPolynomial.pderiv_eq_zero_of_notMem_vars hhSR_not0,
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        Derivation.leibniz, MvPolynomial.pderiv_eq_zero_of_notMem_vars hv_not,
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero, map_mul, hhSR_0, zero_mul] at he
      exact he
    have hdegB (w : Vertex 4) : (killVarBT top4V R).degreeOf w ≤ 1 :=
      (GlobalO1Branch2.degreeOf_killVarBT_le top4V w R).trans (hMAR w)
    exact ⟨h2_ext (topASub R) (pderiv top4V R) αR (degreeOf_topASub_le_one hMAR _) (degreeOf_topASub_le_one hMAR _)
        ((pderiv_degreeOf_le_bt top4V _ R).trans (hMAR _)) ((pderiv_degreeOf_le_bt top4V _ R).trans (hMAR _))
        (fun g ↦ eval_topASub_eq_eval_pderiv R g) hAeqR,
      h2_ext (topBSub R) (killVarBT top4V R) βR (degreeOf_topBSub_le_one hMAR _) (degreeOf_topBSub_le_one hMAR _)
        (hdegB _) (hdegB _) (fun g ↦ by rw [eval_topBSub_eq_eval_killVarBT]) hBeqR⟩
  -- Compute `x4Val Q x = p(x 2) / q(x 2)` and `U = extTop4 (wLowNonTop (x 1) (x 2) (x 3) (p(x 2)/q(x 2))) 0`.
  have hx4 : x4Val Q x = p.eval (x 2) / q.eval (x 2) := by
    have hrel : liftVarR1 (2 : Fin 4) q * rename wLowCollapse (topBSub Q) +
        liftVarR1 (2 : Fin 4) p * rename wLowCollapse (topASub Q) = 0 := hcore.wLow_phi_zero
    have he := congrArg (eval x) hrel
    rw [map_zero, map_add, map_mul, map_mul, eval_liftVarR1, eval_liftVarR1] at he
    have hx : x = ![x 0, x 1, x 2, x 3] := by funext j; fin_cases j <;> rfl
    have hprof : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
      funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
    have hA_low : eval x (rename wLowCollapse (topASub Q)) = eval x (allDegA Q) := by
      conv_lhs => rw [hx, eval_rename_wLowCollapse]
      rw [eval_topASub_eq_eval_pderiv]
      have h3 : eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (pderiv top4V Q) =
          eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) := by
        refine congrArg (fun f ↦ eval f _) (funext fun v ↦ ?_)
        unfold extTop4 wLowNonTop wLowCollapse topProfile
        by_cases hv : v = top4V
        · subst hv; simp [show Cube.weight top4V = 4 by decide]
        · simp only [dite_eq_right hv]
          have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
          have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
          rcases hc with h0 | h1 | h2 | h3
          · simp [h0]
          · simp [h1]
          · simp [h2]
          · simp [h3]
      rw [h3, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, ← hx]
    have hB_low : eval x (rename wLowCollapse (topBSub Q)) = -x4Val Q x * eval x (allDegA Q) := by
      have hroot := eval_splitProfX_eq_zero hMA h.hΔ hαx
      rw [hprof] at hroot
      have hu : extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) =
          update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V (x4Val Q x) := by
        funext w; unfold extTop4; by_cases hw : w = top4V <;> simp [hw]
      rw [hu, eval_update_linear (hMA top4V), eval_evalZeroVar, ← eval_killVarBT,
        ← eval_topBSub_eq_eval_killVarBT, ← eval_topASub_eq_eval_pderiv] at hroot
      have hA' : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = eval x (allDegA Q) := by
        rw [← hA_low]; conv_rhs => rw [hx, eval_rename_wLowCollapse]
      conv_lhs => rw [hx, eval_rename_wLowCollapse]
      rw [hA'] at hroot; linear_combination hroot
    rw [hA_low, hB_low] at he
    field_simp [hqx]; apply mul_right_cancel₀ hAx; linear_combination -he
  let gU : NonTop4 → K := wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2))
  have hU_eq : U = extTop4 gU 0 := by
    funext v; unfold U layU topProfile extTop4 gU wLowNonTop wLowCollapse
    have hxvec : x = ![x 0, x 1, x 2, x 3] := by funext j; fin_cases j <;> rfl
    rw [← hxvec, hx4]
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight top4V = 4 by decide]
    · simp only [dite_eq_right hv]
      have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h3]
  -- (3a) Forward `hS` kills `gc 8, gc 9, gc 10` via `[X r * X 11] f2 = 0`!
  have hkill_fwd (r : Fin 15) (hr : r1H P r = 0) (v : NonTop4) (hvr : v4Low r = v.1)
      (hv_a : v = w2Sub 0 1 (by decide) ∨ v = w2Sub 0 2 (by decide) ∨ v = w2Sub 0 3 (by decide)) :
      gc r = 0 := by
    have h1 := hcoeff_prod r 11
    rw [hpd_f2_eq_F, hr, zero_mul, zero_add, show r1H P 11 = 1 by simp [r1H], one_mul] at h1
    have hmix := hmixed_kill Q hcore h.hα h.hΔ hR1 hWy0 gU rfl v hv_a
    have hF_mix : eval 0 (pderiv r (pderiv 11 F)) = 0 := by
      dsimp only [F]
      rw [map_add, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, add_zero,
        map_add, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, add_zero,
        map_add, map_mul, map_mul, eval_C, eval_C,
        pderiv_regPsi, pderiv_regPsi, pderiv_regPsi, pderiv_regPsi,
        eval_regPsi, eval_regPsi, embedV4_zero, zero_add, hU_eq, hvr,
        show v4Low 11 = (w3Sub 0).1 by decide, hmix.1, hmix.2]
      ring
    rw [hF_mix] at h1; exact h1.symm
  have hg8 : gc 8 = 0 := hkill_fwd 8 (by simp [r1H]) (w2Sub 0 3 (by decide)) (by decide) (Or.inr (Or.inr rfl))
  have hg9 : gc 9 = 0 := hkill_fwd 9 (by simp [r1H]) (w2Sub 0 2 (by decide)) (by decide) (Or.inr (Or.inl rfl))
  have hg10 : gc 10 = 0 := hkill_fwd 10 (by simp [r1H]) (w2Sub 0 1 (by decide)) (by decide) (Or.inl rfl)
  -- (3b) Reversed `hS` (`revDirPoly Q`) kills `gc 5, gc 6, gc 7` via `[X r * X 14] f2 = 0`!
  have hrev_sd := singData_revDirPoly h
  have hR1_rev := isGlobalR1_revDirPoly hMA h.hα hR1
  have hkill_rev (r : Fin 15) (hr : r1H P r = 0) (v : NonTop4) (hvr : revVertex (v4Low r) = v.1)
      (hv_a : v = w2Sub 0 1 (by decide) ∨ v = w2Sub 0 2 (by decide) ∨ v = w2Sub 0 3 (by decide)) :
      gc r = 0 := by
    have h1 := hcoeff_prod r 14
    rw [hpd_f2_eq_F, hr, zero_mul, zero_add, show r1H P 14 = -1 by simp [r1H], neg_one_mul] at h1
    have hmix := hmixed_kill (revDirPoly Q) (hcore.revDirPoly h) hrev_sd.hα hrev_sd.hΔ hR1_rev hWy0_rev gU rfl v hv_a
    have htop_rev : revVertex top4V = top4V := by decide
    have hU_rev : extTop4 gU 0 ∘ revVertex = extTop4 gU 0 := by
      funext w; dsimp only [Function.comp_apply, extTop4, gU, wLowNonTop, wLowCollapse]
      have hwt : Cube.weight (revVertex w) = Cube.weight w :=
        (show ∀ z : Vertex 4, Cube.weight (revVertex z) = Cube.weight z by decide) w
      by_cases hw : w = top4V
      · subst hw; simp [htop_rev]
      · have hwr : revVertex w ≠ top4V := fun h0 ↦ hw (by
          have := congrArg revVertex h0; rwa [revVertex_involutive, htop_rev] at this)
        simp only [dite_eq_right hw, dite_eq_right hwr, hwt]
    have hA_rev : eval (extTop4 gU 0) (pderiv (v4Low r) (pderiv (v4Low 14) (pderiv top4V Q))) = 0 := by
      have h2 := hmix.1
      rw [pderiv_revDirPoly, htop_rev, pderiv_revDirPoly, pderiv_revDirPoly, revDirPoly, eval_rename,
        hU_rev, show revVertex (w3Sub 0).1 = v4Low 14 by decide,
        show revVertex v.1 = v4Low r by rw [← hvr, revVertex_involutive]] at h2
      exact h2
    have hB_rev : eval (extTop4 gU 0) (pderiv (v4Low r) (pderiv (v4Low 14) (killVarBT top4V Q))) = 0 := by
      have h2 := hmix.2
      have hkb_rev : killVarBT top4V (revDirPoly Q) = revDirPoly (killVarBT top4V Q) := by
        refine MvPolynomial.funext fun w ↦ ?_
        rw [eval_killVarBT, revDirPoly, eval_rename, revDirPoly, eval_rename, eval_killVarBT]
        refine congrArg (fun f ↦ eval f Q) (funext fun z ↦ ?_)
        dsimp only [Function.comp_apply]
        by_cases hz : z = top4V
        · subst hz; rw [htop_rev, update_self, update_self]
        · have hzr : revVertex z ≠ top4V := fun h0 ↦ hz (by
            have := congrArg revVertex h0; rwa [revVertex_involutive, htop_rev] at this)
          rw [update_of_ne hzr, update_of_ne hz]
          rfl
      rw [hkb_rev, pderiv_revDirPoly, pderiv_revDirPoly, revDirPoly, eval_rename, hU_rev,
        show revVertex (w3Sub 0).1 = v4Low 14 by decide,
        show revVertex v.1 = v4Low r by rw [← hvr, revVertex_involutive]] at h2
      exact h2
    have hF_mix : eval 0 (pderiv r (pderiv 14 F)) = 0 := by
      dsimp only [F]
      rw [map_add, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, add_zero,
        map_add, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, add_zero,
        map_add, map_mul, map_mul, eval_C, eval_C,
        pderiv_regPsi, pderiv_regPsi, pderiv_regPsi, pderiv_regPsi,
        eval_regPsi, eval_regPsi, embedV4_zero, zero_add, hU_eq, hA_rev, hB_rev]
      ring
    rw [hF_mix] at h1; exact neg_eq_zero.mp h1.symm
  have hg5 : gc 5 = 0 := hkill_rev 5 (by simp [r1H]) (w2Sub 0 1 (by decide)) (by decide) (Or.inl rfl)
  have hg6 : gc 6 = 0 := hkill_rev 6 (by simp [r1H]) (w2Sub 0 2 (by decide)) (by decide) (Or.inr (Or.inl rfl))
  -- (3c) Simultaneous shift `v567 = e₅ + e₆ + e₇` preserves `s1Collapse4`, so `hS_vanish_diag_phi`
  -- at `t = x 3 + s` forces `gc 5 + gc 6 + gc 7 = 0`, killing `gc 7 = 0`!
  have hg7 : gc 7 = 0 := by
    obtain ⟨hS0, α0, β0, hhS0_ne, hα0_ne, hβ0_ne, hAeq0, hBeq0, hcop0, hα0_sub, hβ0_sub,
      hhS0_not0, hhS0_deg, hwLow_hS0, hwLow_α0⟩ := exists_alive_factorization hcore hWy0
    have hhS0_s1 : ∀ u ∈ hS0.vars, s1Collapse4 u = u := fun u hu ↦ by
      have hmem : u ∈ (rename s1Collapse4 (topASub Q)).vars := by
        by_contra hnot; exact notMem_vars_of_dvd hcore.s1A_ne ⟨α0, hAeq0⟩ hnot hu
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub Q) hmem)
      exact (show ∀ z : NonTop4, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) w
    obtain ⟨ha1, ha2, ha3⟩ := hS_notMem_a123 hcore h.hα h.hΔ hR1 hhS0_ne hα0_ne hβ0_ne hAeq0 hBeq0
    let v567 : Fin 15 → K :=
      Pi.single (5 : Fin 15) (1 : K) + Pi.single (6 : Fin 15) (1 : K) + Pi.single (7 : Fin 15) (1 : K)
    have hvan567 (s t : K) : eval (s • v567 + t • Pi.single (11 : Fin 15) (1 : K)) F = 0 := by
      dsimp only [F]
      rw [map_add, map_mul, map_mul, eval_C, eval_C, eval_regPsi, eval_regPsi]
      let g_st : NonTop4 → K := fun u ↦
        if u = w3Sub 0 then p.eval (x 2) / q.eval (x 2) + t
        else if u = w2Sub 1 2 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w2Sub 2 3 (by decide) then x 3 + s
        else wLowNonTop (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) u
      have harg : embedV4 (s • v567 + t • Pi.single (11 : Fin 15) (1 : K)) + U = extTop4 g_st 0 := by
        funext v
        by_cases hv : v = top4V
        · subst hv; unfold U layU topProfile extTop4
          simp [embedV4_top, show Cube.weight top4V = 4 by decide]
        · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
          rw [Pi.add_apply, embedV4_v4Low]
          have hne_r : v4Low r ≠ top4V := hv
          unfold U layU topProfile extTop4 g_st wLowNonTop
          have hxvec : ![x 0, x 1, x 2, x 3] = x := by funext j; fin_cases j <;> rfl
          rw [dite_eq_right hne_r, hxvec, hx4, wt_v4Low r, wLowCollapse_v4Low r]
          have hsub_eq (u : NonTop4) : ((⟨v4Low r, hne_r⟩ : NonTop4) = u) ↔ v4Low r = u.1 := Subtype.ext_iff
          have hne_w3 : ∀ r' : Fin 15, (v4Low r' = (w3Sub 0).1) ↔ r' = 11 := by decide
          have hmem567 : ∀ r' : Fin 15,
              (v4Low r' = (w2Sub 1 2 (by decide)).1 ∨ v4Low r' = (w2Sub 1 3 (by decide)).1 ∨
                v4Low r' = (w2Sub 2 3 (by decide)).1) ↔ (r' = 5 ∨ r' = 6 ∨ r' = 7) := by decide
          simp only [hsub_eq, hne_w3, hmem567]
          fin_cases r <;>
            simp [v567, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm]
      have hg_s1 : g_st ∘ s1Collapse4 = g_st := by
        funext u; dsimp only [Function.comp_apply, g_st]
        have htab0 : ∀ v : NonTop4, s1Collapse4 v = w3Sub 0 ↔ v = w3Sub 0 := by decide
        have htab2 : ∀ v : NonTop4,
            (s1Collapse4 v = w2Sub 1 2 (by decide) ∨ s1Collapse4 v = w2Sub 1 3 (by decide) ∨
              s1Collapse4 v = w2Sub 2 3 (by decide)) ↔
            (v = w2Sub 1 2 (by decide) ∨ v = w2Sub 1 3 (by decide) ∨ v = w2Sub 2 3 (by decide)) := by decide
        have hwt : Cube.weight (s1Collapse4 u).1 = Cube.weight u.1 :=
          (show ∀ v : NonTop4, Cube.weight (s1Collapse4 v).1 = Cube.weight v.1 by decide) u
        by_cases h0 : u = w3Sub 0
        · rw [if_pos ((htab0 u).mpr h0), if_pos h0]
        · rw [if_neg (fun h' ↦ h0 ((htab0 u).mp h')), if_neg h0]
          by_cases h2 : u = w2Sub 1 2 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w2Sub 2 3 (by decide)
          · rw [if_pos ((htab2 u).mpr h2), if_pos h2]
          · rw [if_neg (fun h' ↦ h2 ((htab2 u).mp h')), if_neg h2]
            unfold wLowNonTop wLowCollapse; simp [hwt]
      have hhS_val : eval g_st hS0 = 0 := by
        rw [eval_hS_eq_evalS1H hhS0_s1 hhS0_not0 ha1 ha2 ha3]
        have hb : g_st bSub = x 1 := by
          dsimp only [g_st]; rw [if_neg (by decide), if_neg (by decide)]; rfl
        have hu : g_st (w1Sub 0) = x 2 := by
          dsimp only [g_st]; rw [if_neg (by decide), if_neg (by decide)]; rfl
        have hs' : g_st (w1Sub 1) = x 2 := by
          dsimp only [g_st]; rw [if_neg (by decide), if_neg (by decide)]; rfl
        have ht' : g_st (w2Sub 1 2 (by decide)) = x 3 + s := by
          dsimp only [g_st]; rw [if_neg (by decide), if_pos (Or.inl rfl)]
        have hl1 : g_st (w3Sub 1) = p.eval (x 2) / q.eval (x 2) := by
          dsimp only [g_st]; rw [if_neg (by decide), if_neg (by decide)]; rfl
        have hl2 : g_st (w3Sub 2) = p.eval (x 2) / q.eval (x 2) := by
          dsimp only [g_st]; rw [if_neg (by decide), if_neg (by decide)]; rfl
        have hl3 : g_st (w3Sub 3) = p.eval (x 2) / q.eval (x 2) := by
          dsimp only [g_st]; rw [if_neg (by decide), if_neg (by decide)]; rfl
        rw [hb, hu, hs', ht', hl1, hl2, hl3]
        exact hS_vanish_diag_phi hcore h.hα h.hΔ hR1 hWy0 hAeq0 hBeq0 hcop0 hα0_sub hβ0_sub
          hhS0_not0 hhS0_deg hwLow_hS0 hwLow_α0 (x 1) (x 2) (x 3 + s) hqx
      have hA_g0 : eval (extTop4 g_st 0) (pderiv top4V Q) = 0 := by
        rw [← eval_topASub_eq_eval_pderiv]
        have hren : eval g_st (rename s1Collapse4 (topASub Q)) = eval g_st (topASub Q) := by
          rw [eval_rename, hg_s1]
        rw [← hren, hAeq0, map_mul, hhS_val, zero_mul]
      have hB_g0 : eval (extTop4 g_st 0) (killVarBT top4V Q) = 0 := by
        rw [← eval_topBSub_eq_eval_killVarBT]
        have hren : eval g_st (rename s1Collapse4 (topBSub Q)) = eval g_st (topBSub Q) := by
          rw [eval_rename, hg_s1]
        rw [← hren, hBeq0, map_mul, hhS_val, zero_mul]
      rw [harg, hA_g0, hB_g0, mul_zero, mul_zero, add_zero]
    have hpd11_0 (s : K) : eval (s • v567) (pderiv 11 F) = 0 := by
      have hlin (t : K) : eval (s • v567 + t • Pi.single (11 : Fin 15) (1 : K)) F =
          eval (s • v567) (evalZeroVar 11 F) + t * eval (s • v567) (pderiv 11 F) := by
        have hupd : s • v567 + t • Pi.single (11 : Fin 15) (1 : K) = update (s • v567) 11 t := by
          funext r; fin_cases r <;> simp [v567, Pi.single_apply]
        rw [hupd]; exact eval_update_linear (hF_deg 11) (s • v567) t
      have h1 := hlin 1; rw [hvan567 s 1] at h1
      have h0 := hlin 0; rw [hvan567 s 0] at h0
      linear_combination -(h1 - h0)
    -- Differentiate the polynomial `s ↦ eval (s • v567) (pderiv 11 F)` at `s = 0`!
    let P1 : Polynomial K := aeval (fun r ↦ Polynomial.C (v567 r) * Polynomial.X) (pderiv 11 F)
    have hP1_0 : P1 = 0 := by
      refine Polynomial.funext fun s ↦ ?_
      rw [Polynomial.eval_zero]
      have hev (H : MvPolynomial (Fin 15) K) :
          (aeval (fun r ↦ Polynomial.C (v567 r) * Polynomial.X) H).eval s = eval (s • v567) H := by
        induction H using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
        | mul_X a r ih =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            eval_X, Pi.smul_apply, smul_eq_mul, ih]; ring
      rw [hev]; exact hpd11_0 s
    have hsum_pd : eval 0 (pderiv 5 (pderiv 11 F)) + eval 0 (pderiv 6 (pderiv 11 F)) +
        eval 0 (pderiv 7 (pderiv 11 F)) = 0 := by
      have hderiv (H : MvPolynomial (Fin 15) K) :
          (aeval (fun r ↦ Polynomial.C (v567 r) * Polynomial.X) H).derivative.eval 0 =
            ∑ r : Fin 15, v567 r * eval 0 (pderiv r H) := by
        induction H using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb =>
          simp only [map_add, Polynomial.derivative_add, Polynomial.eval_add, ha, hb,
            mul_add, Finset.sum_add_distrib]
        | mul_X a r ih =>
          have hev0 (G : MvPolynomial (Fin 15) K) :
              (aeval (fun j ↦ Polynomial.C (v567 j) * Polynomial.X) G).eval 0 = eval 0 G := by
            induction G using MvPolynomial.induction_on with
            | C c => simp
            | add p₁ q₁ hp₁ hq₁ => simp only [map_add, Polynomial.eval_add, hp₁, hq₁]
            | mul_X p₁ j ih₁ => simp [ih₁]
          simp only [map_mul, map_add, aeval_X, Polynomial.derivative_mul, Polynomial.derivative_C,
            Polynomial.derivative_X, mul_zero, zero_mul, add_zero, zero_add, mul_one,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            hev0, ih, Derivation.leibniz, pderiv_X, smul_eq_mul, eval_X, Pi.zero_apply,
            mul_add, Finset.sum_add_distrib]
          have hsing : ∑ j : Fin 15, v567 j * (eval 0 a * eval 0 ((Pi.single j (1 : MvPolynomial (Fin 15) K) : Fin 15 → MvPolynomial (Fin 15) K) r)) =
              eval 0 a * v567 r := by
            rw [Finset.sum_eq_single r]
            · simp [mul_comm]
            · intro j _ hjr; simp [Pi.single_eq_of_ne (Ne.symm hjr)]
            · intro h'; exact False.elim (h' (Finset.mem_univ r))
          exact hsing.symm
      have hd0 := congrArg (fun R : Polynomial K ↦ R.derivative.eval 0) hP1_0
      rw [Polynomial.derivative_zero, Polynomial.eval_zero, hderiv] at hd0
      have hexp : ∑ r : Fin 15, v567 r * eval 0 (pderiv r (pderiv 11 F)) =
          eval 0 (pderiv 5 (pderiv 11 F)) + eval 0 (pderiv 6 (pderiv 11 F)) +
            eval 0 (pderiv 7 (pderiv 11 F)) := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two, Fin.reduceSucc, v567, Pi.add_apply, Pi.single_apply]
        norm_num; ring
      rw [← hexp]; exact hd0
    have h5 := hcoeff_prod 5 11; rw [hpd_f2_eq_F, show r1H P 5 = 0 by simp [r1H],
      show r1H P 11 = 1 by simp [r1H], hg5] at h5
    have h6 := hcoeff_prod 6 11; rw [hpd_f2_eq_F, show r1H P 6 = 0 by simp [r1H],
      show r1H P 11 = 1 by simp [r1H], hg6] at h6
    have h7 := hcoeff_prod 7 11; rw [hpd_f2_eq_F, show r1H P 7 = 0 by simp [r1H],
      show r1H P 11 = 1 by simp [r1H]] at h7
    linear_combination hsum_pd - h5 - h6 - h7
  -- All 15 coefficients of `g` vanish!
  have hall_gc : ∀ r : Fin 15, gc r = 0 := fun r ↦ by fin_cases r <;> assumption
  have hg_zero : g = 0 := by rw [hg_eq]; exact Finset.sum_eq_zero fun r _ ↦ by rw [hall_gc r, map_zero, zero_mul]
  exact False.elim (hg0 hg_zero)

/-! ## Section 3: Exact `∂_t` Taylor Identity, `dA(U) = dB(U) = 0`, and Triple Root -/

/-- Directional derivative along the simultaneous weight-2 vector `W = (0; 0; 1,1,1,1,1,1; 0)`. -/
def dirW15 (P : MvPolynomial (Fin 15) K) : MvPolynomial (Fin 15) K :=
  ∑ r ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 15)), pderiv r P

theorem dirW15_add (P Q : MvPolynomial (Fin 15) K) :
    dirW15 (P + Q) = dirW15 P + dirW15 Q := by
  unfold dirW15; simp only [map_add, Finset.sum_add_distrib]

theorem dirW15_zero : dirW15 (0 : MvPolynomial (Fin 15) K) = 0 := by
  unfold dirW15; simp

theorem dirW15_mul (P Q : MvPolynomial (Fin 15) K) :
    dirW15 (P * Q) = P * dirW15 Q + Q * dirW15 P := by
  unfold dirW15
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

theorem dirW15_C_mul (c : K) (P : MvPolynomial (Fin 15) K) :
    dirW15 (C c * P) = C c * dirW15 P := by
  rw [dirW15_mul]
  have h0 : dirW15 (C c : MvPolynomial (Fin 15) K) = 0 := by
    unfold dirW15; simp
  rw [h0, mul_zero, add_zero]

theorem dirW15_r1HPoly (P : K) : dirW15 (r1HPoly P) = 0 := by
  rw [r1HPoly_eq]; unfold dirW15
  simp only [map_add, map_sub, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
    mul_zero, add_zero]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Pi.single_apply]

/-- Parametric upper profile `U_t(b, s, t, l) = topProfile b s t (fun _ ↦ l) 0`. -/
def topProfU (b s t l : K) : Vertex 4 → K :=
  topProfile b s t (fun _ ↦ l) 0

/-- Univariate polynomial in `t` giving `eval ξ (homogeneousComponent d (regPsi (topProfU b s t l) P))`. -/
def subTopProfU (b s l : K) (v : Vertex 4) : MvPolynomial (Fin 15) (Polynomial K) :=
  (v4LowIdx v).elim 0 X +
    C (if Cube.weight v = 0 then Polynomial.C b
       else if Cube.weight v = 1 then Polynomial.C s
       else if Cube.weight v = 2 then Polynomial.X
       else if Cube.weight v = 3 then Polynomial.C l
       else 0)

/-- Univariate polynomial in `t` giving `eval ξ (homogeneousComponent d (regPsi (topProfU b s t l) P))`. -/
def polyT (P : MvPolynomial (Vertex 4) K) (d : ℕ) (b s l : K) (ξ : Fin 15 → K) : Polynomial K :=
  eval (fun r ↦ Polynomial.C (ξ r)) (homogeneousComponent d (aeval (subTopProfU b s l) P))

private theorem eval_evalRingHom_mv (t : K) (ξ : Fin 15 → K)
    (H : MvPolynomial (Fin 15) (Polynomial K)) :
    (eval (fun r ↦ Polynomial.C (ξ r)) H).eval t =
      eval ξ (MvPolynomial.map (Polynomial.evalRingHom t) H) := by
  induction H using MvPolynomial.induction_on with
  | C p => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p r ih => simp only [map_mul, eval_X, map_X, Polynomial.eval_mul, Polynomial.eval_C, ih]

private theorem map_homogeneousComponent_r1 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (d : ℕ) (H : MvPolynomial (Fin 15) R) :
    MvPolynomial.map f (homogeneousComponent d H) = homogeneousComponent d (MvPolynomial.map f H) := by
  ext m
  rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

private theorem map_aeval_subTopProfU (b s l t : K) (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial.map (Polynomial.evalRingHom t) (aeval (subTopProfU b s l) P) =
      regPsi (topProfU b s t l) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, regPsi, aeval_C, MvPolynomial.algebraMap_eq]
    have halg : algebraMap K (MvPolynomial (Fin 15) (Polynomial K)) a = C (Polynomial.C a) := rfl
    rw [halg, map_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, ih]
    congr 1
    rw [aeval_X, regPsi, aeval_X, subTopProfU, map_add, map_C]
    have hval : (Polynomial.evalRingHom t)
        (if Cube.weight v = 0 then Polynomial.C b
         else if Cube.weight v = 1 then Polynomial.C s
         else if Cube.weight v = 2 then Polynomial.X
         else if Cube.weight v = 3 then Polynomial.C l
         else 0) = topProfU b s t l v := by
      have hlt5 : Cube.weight v < 5 := (show ∀ u : Vertex 4, Cube.weight u < 5 by decide) v
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
      rcases hc with h0 | h1 | h2 | h3 | h4
      · simp [h0, topProfU, topProfile]
      · simp [h1, topProfU, topProfile]
      · simp [h2, topProfU, topProfile]
      · simp [h3, topProfU, topProfile]
      · simp [h4, topProfU, topProfile]
    have hg : MvPolynomial.map (Polynomial.evalRingHom t)
        ((v4LowIdx v).elim (0 : MvPolynomial (Fin 15) (Polynomial K)) X) = regG15 v := by
      by_cases hv : v = top4V
      · subst hv; rw [regG15_top, show v4LowIdx top4V = none by decide]; simp
      · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        rw [regG15_v4Low]
        have hidx : v4LowIdx (v4Low r) = some r := by fin_cases r <;> decide
        rw [hidx]; simp
    rw [hval, hg, add_comm]

theorem eval_polyT (P : MvPolynomial (Vertex 4) K) (d : ℕ) (b s l t : K) (ξ : Fin 15 → K) :
    (polyT P d b s l ξ).eval t =
      eval ξ (homogeneousComponent d (regPsi (topProfU b s t l) P)) := by
  unfold polyT
  rw [eval_evalRingHom_mv, map_homogeneousComponent_r1, map_aeval_subTopProfU]

/-- Coefficient-wise `Polynomial.derivative` on `MvPolynomial (Fin 15) (Polynomial K)`. -/
private def dTMv (H : MvPolynomial (Fin 15) (Polynomial K)) :
    MvPolynomial (Fin 15) (Polynomial K) :=
  ∑ m ∈ H.support, monomial m (H.coeff m).derivative

private theorem coeff_dTMv (H : MvPolynomial (Fin 15) (Polynomial K)) (m : Fin 15 →₀ ℕ) :
    (dTMv H).coeff m = (H.coeff m).derivative := by
  unfold dTMv
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ H.support
  · rw [Finset.sum_eq_single m (fun b _ hbm ↦ if_neg hbm) (fun h ↦ False.elim (h hm)), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb ↦ if_neg (fun hbm : b = m ↦ hm (hbm ▸ hb))),
      MvPolynomial.notMem_support_iff.mp hm, Polynomial.derivative_zero]

private theorem dTMv_add (H₁ H₂ : MvPolynomial (Fin 15) (Polynomial K)) :
    dTMv (H₁ + H₂) = dTMv H₁ + dTMv H₂ := by
  ext m; simp [coeff_dTMv, MvPolynomial.coeff_add]

private theorem dTMv_monomial (d : Fin 15 →₀ ℕ) (p : Polynomial K) :
    dTMv (monomial d p) = monomial d p.derivative := by
  ext m
  rw [coeff_dTMv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private theorem dTMv_mul (H₁ H₂ : MvPolynomial (Fin 15) (Polynomial K)) :
    dTMv (H₁ * H₂) = H₁ * dTMv H₂ + H₂ * dTMv H₁ := by
  induction H₁ using MvPolynomial.induction_on' with
  | monomial d₁ p₁ =>
    induction H₂ using MvPolynomial.induction_on' with
    | monomial d₂ p₂ =>
      rw [monomial_mul, dTMv_monomial, dTMv_monomial, dTMv_monomial,
        Polynomial.derivative_mul, map_add, monomial_mul, monomial_mul,
        add_comm d₂ d₁, mul_comm p₂ p₁.derivative, add_comm]
    | add a b ha hb =>
      rw [mul_add, dTMv_add, ha, hb, dTMv_add, add_mul, mul_add]
      ring
  | add a b ha hb =>
    rw [add_mul, dTMv_add, ha, hb, dTMv_add, add_mul, mul_add]
    ring

private theorem dTMv_C (p : Polynomial K) :
    dTMv (C p : MvPolynomial (Fin 15) (Polynomial K)) = C p.derivative := by
  ext m; rw [coeff_dTMv, coeff_C, coeff_C]; split_ifs <;> simp

private theorem dTMv_X (r : Fin 15) :
    dTMv (X r : MvPolynomial (Fin 15) (Polynomial K)) = 0 := by
  ext m; rw [coeff_dTMv, coeff_X']; split_ifs <;> simp

private theorem derivative_eval_C_mv (ξ : Fin 15 → K)
    (H : MvPolynomial (Fin 15) (Polynomial K)) :
    (eval (fun r ↦ Polynomial.C (ξ r)) H).derivative =
      eval (fun r ↦ Polynomial.C (ξ r)) (dTMv H) := by
  induction H using MvPolynomial.induction_on with
  | C p => rw [eval_C, dTMv_C, eval_C]
  | add p q hp hq => simp only [map_add, dTMv_add, Polynomial.derivative_add, hp, hq]
  | mul_X p r ih =>
    simp only [map_mul, eval_X, dTMv_mul, dTMv_X, mul_zero, zero_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, ih]
    ring

private theorem dTMv_homogeneousComponent (d : ℕ) (H : MvPolynomial (Fin 15) (Polynomial K)) :
    dTMv (homogeneousComponent d H) = homogeneousComponent d (dTMv H) := by
  ext m
  rw [coeff_dTMv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_dTMv]
  split_ifs <;> simp

private def dirW15Poly (H : MvPolynomial (Fin 15) (Polynomial K)) :
    MvPolynomial (Fin 15) (Polynomial K) :=
  ∑ r ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 15)), pderiv r H

private theorem dirW15Poly_add (H₁ H₂ : MvPolynomial (Fin 15) (Polynomial K)) :
    dirW15Poly (H₁ + H₂) = dirW15Poly H₁ + dirW15Poly H₂ := by
  unfold dirW15Poly; simp only [map_add, Finset.sum_add_distrib]

private theorem dirW15Poly_mul (H₁ H₂ : MvPolynomial (Fin 15) (Polynomial K)) :
    dirW15Poly (H₁ * H₂) = H₁ * dirW15Poly H₂ + H₂ * dirW15Poly H₁ := by
  unfold dirW15Poly
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

private theorem dTMv_aeval_subTopProfU (b s l : K) (P : MvPolynomial (Vertex 4) K) :
    dTMv (aeval (subTopProfU b s l) P) = dirW15Poly (aeval (subTopProfU b s l) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    have halg : algebraMap K (MvPolynomial (Fin 15) (Polynomial K)) a = C (Polynomial.C a) := rfl
    rw [halg, dTMv_C, Polynomial.derivative_C, map_zero]
    unfold dirW15Poly; simp
  | add p q hp hq => simp only [map_add, dTMv_add, dirW15Poly_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, dTMv_mul, dirW15Poly_mul, ih]
    suffices h : dTMv (aeval (subTopProfU b s l) (X v)) = dirW15Poly (aeval (subTopProfU b s l) (X v)) by rw [h]
    rw [aeval_X, subTopProfU, dTMv_add, dTMv_C, dirW15Poly_add]
    have hdirC : dirW15Poly (C (if Cube.weight v = 0 then Polynomial.C b
        else if Cube.weight v = 1 then Polynomial.C s
        else if Cube.weight v = 2 then Polynomial.X
        else if Cube.weight v = 3 then Polynomial.C l
        else 0) : MvPolynomial (Fin 15) (Polynomial K)) = 0 := by
      unfold dirW15Poly; simp
    have hdX : dTMv ((v4LowIdx v).elim (0 : MvPolynomial (Fin 15) (Polynomial K)) X) = 0 := by
      cases v4LowIdx v with
      | none => ext m; simp [coeff_dTMv]
      | some r => exact dTMv_X r
    rw [hdX, zero_add, hdirC, add_zero]
    have hdirX : dirW15Poly ((v4LowIdx v).elim (0 : MvPolynomial (Fin 15) (Polynomial K)) X) =
        if Cube.weight v = 2 then 1 else 0 := by
      by_cases hv : v = top4V
      · subst hv
        rw [show v4LowIdx top4V = none by decide, show Cube.weight top4V = 4 by decide]
        simp [dirW15Poly]
      · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        have hidx : v4LowIdx (v4Low r) = some r := by fin_cases r <;> decide
        rw [hidx, wt_v4Low r]
        fin_cases r <;>
          simp [dirW15Poly, pderiv_X, Pi.single_apply]
    have hdC : C (if Cube.weight v = 0 then Polynomial.C b
        else if Cube.weight v = 1 then Polynomial.C s
        else if Cube.weight v = 2 then Polynomial.X
        else if Cube.weight v = 3 then Polynomial.C l
        else 0).derivative =
        (if Cube.weight v = 2 then (1 : MvPolynomial (Fin 15) (Polynomial K)) else 0) := by
      have hlt5 : Cube.weight v < 5 := (show ∀ u : Vertex 4, Cube.weight u < 5 by decide) v
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
      rcases hc with h0 | h1 | h2 | h3 | h4
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h3]
      · simp [h4]
    rw [hdirX, hdC]

private theorem coeff_pderiv_r1 {R : Type*} [CommRing R] (r : Fin 15)
    (H : MvPolynomial (Fin 15) R) (m : Fin 15 →₀ ℕ) :
    (pderiv r H).coeff m = ((m r + 1 : ℕ) : R) * H.coeff (m + Finsupp.single r 1) := by
  rw [MvPolynomial.coeff_pderiv]; push_cast; ring

private theorem homogeneousComponent_pderiv_r1 {R : Type*} [CommRing R] (d : ℕ) (r : Fin 15)
    (H : MvPolynomial (Fin 15) R) :
    homogeneousComponent d (pderiv r H) = pderiv r (homogeneousComponent (d + 1) H) := by
  ext m
  rw [coeff_homogeneousComponent, coeff_pderiv_r1, coeff_pderiv_r1, coeff_homogeneousComponent]
  have hsum : (m + Finsupp.single r 1).degree = m.degree + 1 := by
    rw [map_add Finsupp.degree, Finsupp.degree_single]
  rw [hsum]
  by_cases hm : m.degree = d
  · rw [if_pos hm, if_pos (by omega)]
  · rw [if_neg hm, if_neg (by omega), mul_zero]

private theorem map_pderiv_r1 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : Fin 15)
    (H : MvPolynomial (Fin 15) R) :
    MvPolynomial.map f (pderiv r H) = pderiv r (MvPolynomial.map f H) := by
  ext m
  rw [coeff_map, coeff_pderiv_r1, coeff_pderiv_r1, coeff_map, map_mul, map_natCast]

/-- Exact `∂_t` derivative identity (Astra #8 (4.6) and (5.2)): for every `P, d, b, s, l, t, ξ`,
the `t`-derivative of `polyT P d` equals the weight-2 directional derivative `dirW15` of the
degree-`(d + 1)` homogeneous component of `regPsi U P`. -/
theorem derivative_polyT (P : MvPolynomial (Vertex 4) K) (d : ℕ) (b s l t : K) (ξ : Fin 15 → K) :
    (polyT P d b s l ξ).derivative.eval t =
      eval ξ (dirW15 (homogeneousComponent (d + 1) (regPsi (topProfU b s t l) P))) := by
  unfold polyT
  rw [derivative_eval_C_mv, dTMv_homogeneousComponent, dTMv_aeval_subTopProfU, eval_evalRingHom_mv]
  have hhc : homogeneousComponent d (dirW15Poly (aeval (subTopProfU b s l) P)) =
      dirW15Poly (homogeneousComponent (d + 1) (aeval (subTopProfU b s l) P)) := by
    unfold dirW15Poly
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ homogeneousComponent_pderiv_r1 d r _
  rw [hhc]
  have hmap : MvPolynomial.map (Polynomial.evalRingHom t)
        (dirW15Poly (homogeneousComponent (d + 1) (aeval (subTopProfU b s l) P))) =
      dirW15 (homogeneousComponent (d + 1) (regPsi (topProfU b s t l) P)) := by
    unfold dirW15Poly dirW15
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_pderiv_r1, map_homogeneousComponent_r1, map_aeval_subTopProfU]
  rw [hmap]

/-- Combined `∂_t` identity for `polyF = q * polyT B + p * polyT A` (Astra #8 (4.6) & (5.2)). -/
theorem r1_dt_polyF_identity (Q : MvPolynomial (Vertex 4) K) (p q : Polynomial K)
    (d : ℕ) (b s l t : K) (ξ : Fin 15 → K) :
    let polyF : Polynomial K :=
      q * polyT (killVarBT top4V Q) d b s l ξ + p * polyT (pderiv top4V Q) d b s l ξ
    let U := topProfU b s t l
    let A := regPsi U (pderiv top4V Q)
    let B := regPsi U (killVarBT top4V Q)
    let F := C (q.eval t) * B + C (p.eval t) * A
    q.eval t * polyF.derivative.eval t - q.derivative.eval t * polyF.eval t =
      (p.derivative * q - p * q.derivative).eval t * eval ξ (homogeneousComponent d A) +
        q.eval t * eval ξ (dirW15 (homogeneousComponent (d + 1) F)) := by
  intro polyF U A B F
  have hFd : polyF.derivative.eval t =
      q.derivative.eval t * (polyT (killVarBT top4V Q) d b s l ξ).eval t +
      q.eval t * (polyT (killVarBT top4V Q) d b s l ξ).derivative.eval t +
      p.derivative.eval t * (polyT (pderiv top4V Q) d b s l ξ).eval t +
      p.eval t * (polyT (pderiv top4V Q) d b s l ξ).derivative.eval t := by
    simp only [polyF, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.eval_add, Polynomial.eval_mul]
    ring
  have hFe : polyF.eval t =
      q.eval t * (polyT (killVarBT top4V Q) d b s l ξ).eval t +
      p.eval t * (polyT (pderiv top4V Q) d b s l ξ).eval t := by
    simp only [polyF, Polynomial.eval_add, Polynomial.eval_mul]
  have hdirF : eval ξ (dirW15 (homogeneousComponent (d + 1) F)) =
      q.eval t * eval ξ (dirW15 (homogeneousComponent (d + 1) B)) +
      p.eval t * eval ξ (dirW15 (homogeneousComponent (d + 1) A)) := by
    have hhcF : homogeneousComponent (d + 1) F =
        C (q.eval t) * homogeneousComponent (d + 1) B +
        C (p.eval t) * homogeneousComponent (d + 1) A := by
      simp only [F, map_add, ← smul_eq_C_mul, map_smul]
    rw [hhcF, dirW15_add, dirW15_C_mul, dirW15_C_mul, map_add, map_mul, map_mul, eval_C, eval_C]
  rw [hFd, hFe, hdirF, eval_polyT, eval_polyT, derivative_polyT, derivative_polyT]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul]
  ring

private theorem poly_eq_zero_of_eval_eq_zero_on_ne_zero [Infinite K] {f g : Polynomial K}
    (hg : g ≠ 0) (hfg : ∀ t : K, g.eval t ≠ 0 → f.eval t = 0) : f = 0 := by
  have hprod : f * g = 0 := by
    refine Polynomial.funext fun t ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_zero]
    by_cases hgt : g.eval t = 0
    · rw [hgt, mul_zero]
    · rw [hfg t hgt, zero_mul]
  exact (mul_eq_zero.mp hprod).resolve_right hg

private theorem layU_eq_topProfU_of_core [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (hcore : MasterMCore Q p q) (hΔ : allDegDisc Q = 0)
    (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (hqx2 : q.eval (x 2) ≠ 0) :
    layU Q (x 0) (x 1) (x 2) (x 3) =
      topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) := by
  have hMA := hcore.cand.multiAffine
  have hxv : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
  have hx4 : x4Val Q ![x 0, x 1, x 2, x 3] = p.eval (x 2) / q.eval (x 2) := by
    have hrel := eval_wLow_phi_zero_r1 hcore x
    have hrenB : eval x (rename wLowCollapse (topBSub Q)) =
        eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) := by
      conv_lhs => rw [← hxv, eval_rename_wLowCollapse]
    have hrenA : eval x (rename wLowCollapse (topASub Q)) =
        eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) := by
      conv_lhs => rw [← hxv, eval_rename_wLowCollapse]
    rw [hrenB, hrenA] at hrel
    have hprof : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
      funext u; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse
      fin_cases u <;> rfl
    have hA_low : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = eval x (allDegA Q) := by
      rw [eval_topASub_eq_eval_pderiv]
      have hnt : top4V ∉ (pderiv top4V Q).vars := by
        rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
        exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
      have h1 : eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (pderiv top4V Q) =
          eval (splitProfX Q x) (pderiv top4V Q) := by
        rw [hprof]; refine eval_eq_of_eq_on_vars_r1 fun u hu ↦ ?_
        have hne : u ≠ top4V := fun h0 ↦ hnt (by subst h0; exact hu)
        unfold extTop4; simp [hne]
      rw [h1, eval_splitProfX_pderiv_top_r1 hMA]
    have hB_low : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) =
        -x4Val Q x * eval x (allDegA Q) := by
      have hroot := eval_splitProfX_eq_zero hMA hΔ hαx
      rw [hprof, eval_extTop4_eq_r1 hMA, hA_low] at hroot
      linear_combination hroot
    rw [hA_low, hB_low] at hrel
    rw [hxv]; field_simp [hqx2]
    apply mul_right_cancel₀ hAx; linear_combination -hrel
  unfold layU topProfU; rw [hx4]

private theorem hc0_eq_C_eval_zero (P : MvPolynomial (Fin 15) K) :
    homogeneousComponent 0 P = C (eval 0 P) := by
  ext m
  rw [coeff_homogeneousComponent, coeff_C]
  by_cases hm : m = 0
  · subst hm; simp [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  · have hdeg : m.degree ≠ 0 := by
      intro h0; apply hm
      ext r
      have hsum : ∑ u ∈ m.support, m u = 0 := h0
      have hle : m r ≤ ∑ u ∈ m.support, m u := by
        by_cases hr : r ∈ m.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr
        · rw [Finsupp.notMem_support_iff.mp hr]; exact Nat.zero_le _
      simp only [Finsupp.zero_apply]; omega
    rw [if_neg hdeg, if_neg (Ne.symm hm)]

private theorem hc1_eq_sum_pderiv (P : MvPolynomial (Fin 15) K) :
    homogeneousComponent 1 P = ∑ r : Fin 15, C (eval 0 (pderiv r P)) * X r := by
  ext m
  rw [coeff_homogeneousComponent, coeff_sum]
  simp only [coeff_C_mul, coeff_X']
  by_cases hm : m.degree = 1
  · rw [if_pos hm]
    have hex : ∃ r : Fin 15, m = Finsupp.single r 1 := by
      have hsum : ∑ u ∈ m.support, m u = 1 := hm
      have hne : m.support.Nonempty := by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
        rw [h0, Finset.sum_empty] at hsum; omega
      obtain ⟨r, hr⟩ := hne
      have hmr_pos : 0 < m r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
      have hmr_le : m r ≤ 1 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr
      have hmr1 : m r = 1 := by omega
      refine ⟨r, Finsupp.ext fun j ↦ ?_⟩
      by_cases hj : j = r
      · subst hj; rw [Finsupp.single_eq_same, hmr1]
      · simp only [Finsupp.single_eq_of_ne hj]
        by_contra hmj
        have hjmem : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
        have hsum_ge : m r + m j ≤ ∑ u ∈ m.support, m u := by
          have hsub : ({r, j} : Finset (Fin 15)) ⊆ m.support := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          calc m r + m j = ∑ u ∈ ({r, j} : Finset (Fin 15)), m u := (Finset.sum_pair (Ne.symm hj)).symm
            _ ≤ ∑ u ∈ m.support, m u := Finset.sum_le_sum_of_subset hsub
        omega
    obtain ⟨r, rfl⟩ := hex
    rw [Finset.sum_eq_single r]
    · rw [if_pos rfl, mul_one, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, coeff_pderiv_r1]
      simp
    · intro j _ hjr
      have hne : Finsupp.single j 1 ≠ Finsupp.single r 1 := fun heq ↦
        hjr (by have := congrFun (congrArg DFunLike.coe heq) j; simp [Finsupp.single_apply, hjr] at this)
      rw [if_neg hne, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ r))
  · rw [if_neg hm]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    have hne : Finsupp.single r 1 ≠ m := fun heq ↦ hm (by rw [← heq, Finsupp.degree_single])
    rw [if_neg hne, mul_zero]

private theorem normA5_ne_zero_of_cleared {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    (hPx : eval x (clearedGradX Q (w2V 5)) ≠ 0) : normA Q x 5 ≠ 0 := by
  intro h0; apply hPx
  rw [eval_clearedGradX Q (w2V 5) x hαx]
  have hp0 : eval (splitProfX Q x) (pderiv (w2V 5) Q) = 0 := by
    unfold normA at h0
    have hneg : -eval (splitProfX Q x) (pderiv (w2V 5) Q) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right hAx
    exact neg_eq_zero.mp hneg
  rw [hp0, mul_zero]

private theorem cleared_w2V5_ne_zero_of_normA5 {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    (hP : normA Q x 5 ≠ 0) : eval x (clearedGradX Q (w2V 5)) ≠ 0 := by
  rw [eval_clearedGradX Q (w2V 5) x hαx]
  refine mul_ne_zero (pow_ne_zero _ hαx) ?_
  intro hp0; apply hP
  unfold normA; rw [hp0, neg_zero, zero_div]

/-- Astra #8 §4.3: at every regular layered point with `q(x 2) ≠ 0`, `q(x 3) ≠ 0`, and
`φ'(x 3) ≠ 0`, the gradients `dA(U)` and `dB(U)` vanish identically! -/
theorem r1_dA_dB_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (hR1 : IsGlobalR1 Q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (hWy0_rev : rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) ≠ 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (hP : normA Q x 5 ≠ 0)
    (hqx2 : q.eval (x 2) ≠ 0) (hqx3 : q.eval (x 3) ≠ 0)
    (hφ'3 : (p.derivative * q - p * q.derivative).eval (x 3) ≠ 0) :
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    (∀ r : Fin 15, eval 0 (pderiv r (regPsi U (pderiv top4V Q))) = 0) ∧
    (∀ r : Fin 15, eval 0 (pderiv r (regPsi U (killVarBT top4V Q))) = 0) := by
  intro U
  set A := regPsi U (pderiv top4V Q)
  set B := regPsi U (killVarBT top4V Q)
  set F := C (q.eval (x 3)) * B + C (p.eval (x 3)) * A
  set P := normA Q x 5
  obtain ⟨hgA, hgB⟩ := r1_grad_eq_smul_r1D hcore h hw3 hR1 hWy0 hWy0_rev hαx hAx hP hqx2
  have hf1_0 : homogeneousComponent 1 F = 0 :=
    r1_f1_eq_zero hcore h hw3 hR1 hWy0 hWy0_rev hαx hAx hP hqx2
  set θ := eval 0 (pderiv 2 A)
  have hθ0 : θ = 0 := by
    by_contra hθ
    -- Step 1: `a₁ = C θ * (X 2 - X 3)`, so `restrictR1H P a₁ ≠ 0`.
    have ha1_eq : homogeneousComponent 1 A = C θ * (X 2 - X 3) := by
      rw [hc1_eq_sum_pderiv]
      have hterm (r : Fin 15) : C (eval 0 (pderiv r A)) * X r =
          (if r = 2 then C θ * X 2 else 0) + (if r = 3 then -(C θ * X 3) else 0) := by
        rw [hgA r]
        fin_cases r <;> simp [r1D, θ]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    have hra1_ne : restrictR1H P (homogeneousComponent 1 A) ≠ 0 := by
      intro h0
      have he := congrArg (eval (Pi.single 2 (1 : K) : Fin 14 → K)) h0
      rw [ha1_eq, map_mul, map_sub, map_zero] at he
      simp only [restrictR1H, aeval_C, MvPolynomial.algebraMap_eq, aeval_X, r1RestrictVal,
        map_mul, map_sub, eval_C, eval_X, Pi.single_apply] at he
      norm_num at he
      exact hθ he
    -- Step 2: `r1_cross_pull_restrict` at `(dA = 1, dF = 2)` + rigidity + `r1_f2_zero_of_h_dvd` → `f₂ = 0`.
    obtain ⟨_, hA0, hB0, _, _, hF0, hF1, hcrossBA⟩ := sing_reg_setup h hαx hAx
    change eval 0 A = 0 at hA0
    change eval 0 B = 0 at hB0
    have hA_mem1 : A ∈ idealOfVars (Fin 15) K ^ 1 := by
      rw [RegCascade.mem_pow_iff_hc]
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0; rw [hc0_eq_C_eval_zero, hA0, map_zero]
    have hF_mem2 : F ∈ idealOfVars (Fin 15) K ^ 2 := by
      rw [RegCascade.mem_pow_iff_hc]
      intro m hm
      have hcases : m = 0 ∨ m = 1 := by omega
      rcases hcases with rfl | rfl
      · rw [hc0_eq_C_eval_zero]
        have hF0' : eval 0 F = 0 := by
          simp only [F, map_add, map_mul, eval_C, hA0, hB0, mul_zero, add_zero]
        rw [hF0', map_zero]
      · exact hf1_0
    have hcrossFA : ∀ i j : Fin 5,
        aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U i) F *
          aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U j) A =
        aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U j) F *
          aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U i) A := by
      intro i j
      simp only [F, map_add, map_mul, aeval_C]
      linear_combination algebraMap K _ (q.eval (x 3)) * hcrossBA i j
    have hG := r1_tauUp_eq_tauMat h hw3 hR1 hαx hAx
    have hpull := r1_cross_pull_restrict hG hF0 hF1 hA_mem1 hF_mem2 hcrossFA
    have hprop := r1_rational_rigidity P hP hra1_ne hpull
    have hrf2_0 : restrictR1H P (homogeneousComponent 2 F) = 0 :=
      homogeneous_zero_of_rigid_ratio
        (isHomogeneous_restrictR1H P (homogeneousComponent_isHomogeneous 2 F))
        (isHomogeneous_restrictR1H P (homogeneousComponent_isHomogeneous 1 A))
        hra1_ne (by decide) hprop
    have hf2_0 : homogeneousComponent 2 F = 0 :=
      r1_f2_zero_of_h_dvd hcore h hR1 hWy0 hWy0_rev hαx hAx hP hqx2
        ((r1HPoly_dvd_iff_restrictR1H_eq_zero P _).mpr hrf2_0)
    -- Step 3: `polyF 1 ≡ 0` in `t`, differentiate at `t = x 3` with `ξ = e₂`!
    let ξ : Fin 15 → K := Pi.single 2 1
    let l0 : K := p.eval (x 2) / q.eval (x 2)
    let polyF1 : Polynomial K :=
      q * polyT (killVarBT top4V Q) 1 (x 1) (x 2) l0 ξ +
      p * polyT (pderiv top4V Q) 1 (x 1) (x 2) l0 ξ
    have hpolyF1_0 : polyF1 = 0 := by
      let sub3 : Fin 3 → Polynomial K := ![Polynomial.C (x 1), Polynomial.C (x 2), Polynomial.X]
      let sub4 : Fin 4 → Polynomial K :=
        ![Polynomial.C (x 0), Polynomial.C (x 1), Polynomial.C (x 2), Polynomial.X]
      let gT : Polynomial K :=
        aeval sub3 (allDegAlpha Q) * aeval sub4 (allDegA Q) * aeval sub4 (clearedGradX Q (w2V 5))
      have hev3 (G : MvPolynomial (Fin 3) K) (t : K) :
          (aeval sub3 G).eval t = eval ![x 1, x 2, t] G := by
        induction G using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
        | mul_X a j ih =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
          fin_cases j <;> simp [sub3]
      have hev4 (G : MvPolynomial (Fin 4) K) (t : K) :
          (aeval sub4 G).eval t = eval ![x 0, x 1, x 2, t] G := by
        induction G using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
        | mul_X a j ih =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
          fin_cases j <;> simp [sub4]
      have hgT_ne : gT ≠ 0 := by
        intro h0
        have he := congrArg (Polynomial.eval (x 3)) h0
        simp only [gT, Polynomial.eval_mul, Polynomial.eval_zero, hev3, hev4] at he
        have hx4v : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
        have hmid : ![x 1, x 2, x 3] = midTriple x := by funext i; fin_cases i <;> rfl
        rw [hx4v, hmid] at he
        exact mul_ne_zero (mul_ne_zero hαx hAx)
          (cleared_w2V5_ne_zero_of_normA5 hαx hAx hP) he
      refine poly_eq_zero_of_eval_eq_zero_on_ne_zero hgT_ne fun t hgt ↦ ?_
      simp only [gT, Polynomial.eval_mul, hev3, hev4, mul_ne_zero_iff] at hgt
      obtain ⟨⟨hαt, hAt⟩, hPt⟩ := hgt
      let xt : Fin 4 → K := ![x 0, x 1, x 2, t]
      have hmidt : midTriple xt = ![x 1, x 2, t] := by funext i; fin_cases i <;> rfl
      have hαt' : eval (midTriple xt) (allDegAlpha Q) ≠ 0 := by rwa [hmidt]
      have hPt' : normA Q xt 5 ≠ 0 := normA5_ne_zero_of_cleared hαt' hAt hPt
      have hU_t : layU Q (x 0) (x 1) (x 2) t = topProfU (x 1) (x 2) t l0 := by
        simpa [xt] using layU_eq_topProfU_of_core hcore h.hΔ xt hαt' hAt hqx2
      have hf1_t : homogeneousComponent 1
          (C (q.eval t) * regPsi (layU Q (x 0) (x 1) (x 2) t) (killVarBT top4V Q) +
            C (p.eval t) * regPsi (layU Q (x 0) (x 1) (x 2) t) (pderiv top4V Q)) = 0 := by
        simpa [xt] using r1_f1_eq_zero hcore h hw3 hR1 hWy0 hWy0_rev hαt' hAt hPt' hqx2
      simp only [polyF1, Polynomial.eval_add, Polynomial.eval_mul, eval_polyT]
      have hlin : q.eval t * eval ξ (homogeneousComponent 1 (regPsi (topProfU (x 1) (x 2) t l0) (killVarBT top4V Q))) +
          p.eval t * eval ξ (homogeneousComponent 1 (regPsi (topProfU (x 1) (x 2) t l0) (pderiv top4V Q))) =
          eval ξ (homogeneousComponent 1
            (C (q.eval t) * regPsi (topProfU (x 1) (x 2) t l0) (killVarBT top4V Q) +
              C (p.eval t) * regPsi (topProfU (x 1) (x 2) t l0) (pderiv top4V Q))) := by
        rw [map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul,
          smul_eq_C_mul, smul_eq_C_mul, map_add, map_mul, map_mul, eval_C, eval_C]
      rw [hlin, ← hU_t, hf1_t, map_zero]
    have hdt := r1_dt_polyF_identity Q p q 1 (x 1) (x 2) l0 (x 3) ξ
    dsimp only at hdt
    change q.eval (x 3) * polyF1.derivative.eval (x 3) - q.derivative.eval (x 3) * polyF1.eval (x 3) = _ at hdt
    have hU_eq : topProfU (x 1) (x 2) (x 3) l0 = U :=
      (layU_eq_topProfU_of_core hcore h.hΔ x hαx hAx hqx2).symm
    rw [hpolyF1_0, Polynomial.derivative_zero, Polynomial.eval_zero, mul_zero, mul_zero,
      sub_self, hU_eq] at hdt
    change (0 : K) = (p.derivative * q - p * q.derivative).eval (x 3) * eval ξ (homogeneousComponent 1 A) +
      q.eval (x 3) * eval ξ (dirW15 (homogeneousComponent 2 F)) at hdt
    rw [hf2_0, dirW15_zero, map_zero, mul_zero, add_zero, ha1_eq] at hdt
    have hev_a1 : eval ξ (C θ * (X 2 - X 3)) = θ := by
      simp [ξ, Pi.single_apply]
    rw [hev_a1] at hdt
    exact mul_ne_zero hφ'3 hθ hdt.symm
  -- Conclude `dA = 0` and `dB = 0`!
  have hdA : ∀ r : Fin 15, eval 0 (pderiv r A) = 0 := fun r ↦ by
    rw [hgA r]; change θ * r1D r = 0; rw [hθ0, zero_mul]
  refine ⟨hdA, fun r ↦ ?_⟩
  have hfr := congrArg (fun H ↦ eval 0 (pderiv r H)) hf1_0
  have hpd_hc1 : eval 0 (pderiv r (homogeneousComponent 1 F)) = eval 0 (pderiv r F) := by
    rw [hc1_eq_sum_pderiv, map_sum, map_sum]
    rw [Finset.sum_eq_single r]
    · simp [Derivation.leibniz, pderiv_X, MvPolynomial.pderiv_C]
    · intro j _ hjr
      simp [Derivation.leibniz, pderiv_X, MvPolynomial.pderiv_C, Pi.single_eq_of_ne hjr]
    · intro h; exact False.elim (h (Finset.mem_univ r))
  rw [hpd_hc1, map_zero] at hfr
  simp only [F, map_add, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul,
    zero_mul, add_zero, map_mul, eval_C, hdA r, mul_zero] at hfr
  exact (mul_eq_zero.mp hfr).resolve_left hqx3

/-! ## Section 4: Triple Root on a Nonempty Open Locus and Final R1 Contradiction (Astra §§5–7) -/

/-- Cleared `Fin 4` polynomial for evaluating a multiaffine `R : MvPolynomial (Vertex 4) K` at
`topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2))`, cleared by `q(x 2)^4`. -/
private def clearTopProf4 (p q : Polynomial K) (R : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Fin 4) K :=
  ∑ d ∈ R.support,
    if d top4V = 0 then
      C (R.coeff d) *
        X 1 ^ (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 0), d v) *
        X 2 ^ (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1), d v) *
        X 3 ^ (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), d v) *
        liftVarR1 (2 : Fin 4) p ^ (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), d v) *
        liftVarR1 (2 : Fin 4) q ^ (4 - ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), d v)
    else 0

private theorem eval_clearTopProf4 {p q : Polynomial K} {R : MvPolynomial (Vertex 4) K}
    (hMA : ∀ v : Vertex 4, R.degreeOf v ≤ 1) (x : Fin 4 → K) (hqx2 : q.eval (x 2) ≠ 0) :
    eval x (clearTopProf4 p q R) =
      (q.eval (x 2)) ^ 4 *
        eval (topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2))) R := by
  classical
  unfold clearTopProf4
  rw [map_sum, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le (v : Vertex 4) : d v ≤ 1 := by
    have h1 : d v ≤ R.degreeOf v := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : Vertex 4 →₀ ℕ ↦ m v) hd
    exact h1.trans (hMA v)
  by_cases htop : d top4V = 0
  · rw [if_pos htop]
    simp only [map_mul, map_pow, eval_C, eval_X, eval_liftVarR1]
    set s0 := ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 0), d v
    set s1 := ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1), d v
    set s2 := ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), d v
    set s3 := ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), d v
    have hs3_le : s3 ≤ 4 := by
      calc s3 ≤ ∑ _v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), 1 :=
            Finset.sum_le_sum fun v _ ↦ hd_le v
        _ = (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3)).card := by simp
        _ = 4 := by decide
    have hprod : ∏ v ∈ d.support, (topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) v) ^ d v =
        x 1 ^ s0 * x 2 ^ s1 * x 3 ^ s2 * (p.eval (x 2) / q.eval (x 2)) ^ s3 := by
      have hall : ∏ v ∈ d.support, (topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) v) ^ d v =
          ∏ v : Vertex 4, (topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) v) ^ d v :=
        Finset.prod_subset (Finset.subset_univ d.support) (fun v _ hv ↦ by
          rw [Finsupp.notMem_support_iff.mp hv, pow_zero])
      rw [hall]
      have hpart : ∀ k : Fin 5,
          ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.val),
            (topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) v) ^ d v =
          (![x 1, x 2, x 3, p.eval (x 2) / q.eval (x 2), 0] k) ^
            (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.val), d v) := by
        intro k
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hwk : Cube.weight v = k.val := (Finset.mem_filter.mp hv).2
        congr 1
        fin_cases k <;> simp [topProfU, topProfile, hwk]
      have hunion : (Finset.univ : Finset (Vertex 4)) =
          Finset.biUnion (Finset.univ : Finset (Fin 5))
            (fun k ↦ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.val)) := by
        ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        have hlt : Cube.weight v < 5 := (show ∀ u : Vertex 4, Cube.weight u < 5 by decide) v
        exact ⟨⟨Cube.weight v, hlt⟩, rfl⟩
      rw [hunion, Finset.prod_biUnion]
      · rw [Fin.prod_univ_five, hpart 0, hpart 1, hpart 2, hpart 3, hpart 4]
        have hs4 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = (4 : Fin 5).val), d v = 0 := by
          have hf4 : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = (4 : Fin 5).val) = {top4V} := by decide
          rw [hf4, Finset.sum_singleton, htop]
        rw [hs4, pow_zero, mul_one]; rfl
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hva hvb
        exact hab (Fin.ext ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2))
    rw [hprod, div_pow]
    have hpow : (q.eval (x 2)) ^ 4 = (q.eval (x 2)) ^ s3 * (q.eval (x 2)) ^ (4 - s3) := by
      rw [← pow_add, Nat.add_sub_of_le hs3_le]
    rw [hpow]
    field_simp [hqx2]
  · rw [if_neg htop, map_zero]
    have hmem : top4V ∈ d.support := Finsupp.mem_support_iff.mpr htop
    have hprod0 : ∏ v ∈ d.support,
        (topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) v) ^ d v = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      have ht0 : topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) top4V = 0 :=
        topProfile_top4V _ _ _ _ _
      rw [ht0, zero_pow htop]
    rw [hprod0, mul_zero, mul_zero]

private theorem coeff_ray_poly (v : Fin 15 → K) (P : MvPolynomial (Fin 15) K) (k : ℕ) :
    (aeval (fun r ↦ Polynomial.C (v r) * Polynomial.X) P).coeff k =
      eval v (homogeneousComponent k P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    have hmon : aeval (fun r ↦ Polynomial.C (v r) * Polynomial.X) (monomial d a) =
        Polynomial.C (a * ∏ r ∈ d.support, v r ^ d r) * Polynomial.X ^ d.degree := by
      rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        Finset.prod_pow_eq_pow_sum]
      rw [← mul_assoc, ← map_mul]; rfl
    have hhc_mon : homogeneousComponent k (monomial d a) =
        if d.degree = k then monomial d a else 0 := by
      ext m
      rw [coeff_homogeneousComponent]
      by_cases hdk : d.degree = k
      · rw [if_pos hdk]
        by_cases hmd : m = d
        · subst hmd; rw [if_pos hdk]
        · rw [coeff_monomial, if_neg (Ne.symm hmd), ite_self]
      · rw [if_neg hdk]
        have h0m : (0 : MvPolynomial (Fin 15) K).coeff m = 0 := by simp
        rw [h0m]
        by_cases hmd : m = d
        · subst hmd; rw [if_neg hdk]
        · rw [coeff_monomial, if_neg (Ne.symm hmd), ite_self]
    rw [hmon, Polynomial.coeff_C_mul_X_pow, hhc_mon]
    by_cases h : d.degree = k
    · rw [if_pos h.symm, if_pos h, eval_monomial]; rfl
    · rw [if_neg (Ne.symm h), if_neg h, map_zero]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]

private theorem eval_ray_poly (v : Fin 15 → K) (P : MvPolynomial (Fin 15) K) (δ : K) :
    (aeval (fun r ↦ Polynomial.C (v r) * Polynomial.X) P).eval δ = eval (δ • v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p r ih =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      eval_X, Pi.smul_apply, smul_eq_mul, ih]
    ring

private theorem eval_vecL15_hc_F_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (hcore : MasterMCore Q p q) (b s t l : K) (k : ℕ) :
    let U := topProfU b s t l
    let F := C (q.eval t) * regPsi U (killVarBT top4V Q) +
      C (p.eval t) * regPsi U (pderiv top4V Q)
    eval vecL15 (homogeneousComponent k F) = 0 := by
  intro U F
  rw [← coeff_ray_poly]
  have hray0 : aeval (fun r ↦ Polynomial.C (vecL15 (K := K) r) * Polynomial.X) F = 0 := by
    refine Polynomial.funext fun δ ↦ ?_
    rw [Polynomial.eval_zero, eval_ray_poly]
    simp only [F, map_add, map_mul, eval_C, eval_regPsi]
    have hprof : embedV4 (δ • (vecL15 : Fin 15 → K)) + U = topProfU b s t (l + δ) := by
      funext v; simp only [Pi.add_apply]
      by_cases hv : v = top4V
      · subst hv
        simp only [embedV4, Pi.smul_apply, smul_eq_mul, U, topProfU, topProfile_top4V]
        have : v4LowIdx top4V = none := rfl
        rw [this]; simp
      · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        have hidx : v4LowIdx (v4Low r) = some r := by fin_cases r <;> decide
        simp only [embedV4, hidx, Option.elim_some, Pi.smul_apply, smul_eq_mul,
          U, topProfU, topProfile, wt_v4Low r]
        fin_cases r <;> simp [vecL15, add_comm]
    rw [hprof]
    exact hcore.topB_phi_zero b s t (fun _ ↦ l + δ)
  rw [hray0, Polynomial.coeff_zero]

/-- Astra #8 §5: on a nonempty Zariski-open locus `G ≠ 0`, `A_layer` vanishes to order 3 at
`l = φ(s)` (`eval 0 A = 0`, `dA(U) = 0`, and `eval vecL15 (hc 2 A) = 0`). -/
theorem r1_triple_root_open [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (hR1 : IsGlobalR1 Q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (hWy0_rev : rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) ≠ 0)
    (hpq' : p.derivative * q - p * q.derivative ≠ 0) :
    ∃ G : MvPolynomial (Fin 4) K, G ≠ 0 ∧ ∀ x : Fin 4 → K, eval x G ≠ 0 →
      q.eval (x 2) ≠ 0 ∧
      let U := topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2))
      eval 0 (regPsi U (pderiv top4V Q)) = 0 ∧
      (∀ r : Fin 15, eval 0 (pderiv r (regPsi U (pderiv top4V Q))) = 0) ∧
      eval vecL15 (homogeneousComponent 2 (regPsi U (pderiv top4V Q))) = 0 := by
  have hMA := hcore.cand.multiAffine
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
    h.hα (rename_injective Fin.succ (Fin.succ_injective 3) (hz.trans (map_zero _).symm))
  have hA4 : allDegA Q ≠ 0 := by
    intro hz; apply h.hα
    have h1 : pderiv (0 : Fin 4) (allDegA Q) = rename Fin.succ (allDegAlpha Q) := by
      unfold allDegA
      rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
      have hr (G : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ G) = 0 := by
        induction G using MvPolynomial.induction_on with
        | C a => simp [MvPolynomial.pderiv_C]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a j ih =>
          rw [map_mul, rename_X, Derivation.leibniz, ih, pderiv_X,
            Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
          simp
      rw [hr, hr, mul_zero, add_zero, add_zero]
    rw [hz, map_zero] at h1
    exact rename_injective Fin.succ (Fin.succ_injective 3) (h1.symm.trans (map_zero _).symm)
  have hq2_ne : liftVarR1 (2 : Fin 4) q ≠ 0 := by
    intro h0; apply hcore.hq_ne; refine Polynomial.funext fun t ↦ ?_
    have he := congrArg (eval (fun _ : Fin 4 ↦ t)) h0
    rw [eval_liftVarR1, map_zero] at he; rw [he, Polynomial.eval_zero]
  have hq3_ne : liftVarR1 (3 : Fin 4) q ≠ 0 := by
    intro h0; apply hcore.hq_ne; refine Polynomial.funext fun t ↦ ?_
    have he := congrArg (eval (fun _ : Fin 4 ↦ t)) h0
    rw [eval_liftVarR1, map_zero] at he; rw [he, Polynomial.eval_zero]
  have hφ'3_ne : liftVarR1 (3 : Fin 4) (p.derivative * q - p * q.derivative) ≠ 0 := by
    intro h0; apply hpq'; refine Polynomial.funext fun t ↦ ?_
    have he := congrArg (eval (fun _ : Fin 4 ↦ t)) h0
    rw [eval_liftVarR1, map_zero] at he; rw [he, Polynomial.eval_zero]
  let OpenR1 : MvPolynomial (Fin 4) K :=
    rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) *
    allDegA Q *
    clearedGradX Q (w2V 5) *
    liftVarR1 (2 : Fin 4) q *
    liftVarR1 (3 : Fin 4) q *
    liftVarR1 (3 : Fin 4) (p.derivative * q - p * q.derivative)
  have hOpen_ne : OpenR1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα4 hA4) hR1.2.1) hq2_ne) hq3_ne) hφ'3_ne
  have hOpen_props (x : Fin 4 → K) (hx : eval x OpenR1 ≠ 0) :
      eval (midTriple x) (allDegAlpha Q) ≠ 0 ∧
      eval x (allDegA Q) ≠ 0 ∧
      normA Q x 5 ≠ 0 ∧
      q.eval (x 2) ≠ 0 ∧
      q.eval (x 3) ≠ 0 ∧
      (p.derivative * q - p * q.derivative).eval (x 3) ≠ 0 := by
    have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
    simp only [OpenR1, map_mul, eval_rename, hmid, eval_liftVarR1, mul_ne_zero_iff] at hx
    obtain ⟨⟨⟨⟨⟨hαx, hAx⟩, hPx⟩, hq2⟩, hq3⟩, hφ'⟩ := hx
    exact ⟨hαx, hAx, normA5_ne_zero_of_cleared hαx hAx hPx, hq2, hq3, hφ'⟩
  -- Helper: on `OpenR1`, `A` and `F` both lie in `I^2`.
  have hAF_mem2 (x : Fin 4 → K) (hx : eval x OpenR1 ≠ 0) :
      let U := layU Q (x 0) (x 1) (x 2) (x 3)
      let A := regPsi U (pderiv top4V Q)
      let B := regPsi U (killVarBT top4V Q)
      let F := C (q.eval (x 3)) * B + C (p.eval (x 3)) * A
      U = topProfU (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) ∧
      eval 0 A = 0 ∧
      (∀ r : Fin 15, eval 0 (pderiv r A) = 0) ∧
      A ∈ idealOfVars (Fin 15) K ^ 2 ∧
      F ∈ idealOfVars (Fin 15) K ^ 2 := by
    obtain ⟨hαx, hAx, hP, hq2, hq3, hφ'⟩ := hOpen_props x hx
    obtain ⟨_, hA0, hB0, _, _, _, _, _⟩ := sing_reg_setup h hαx hAx
    obtain ⟨hdA, hdB⟩ := r1_dA_dB_zero hcore h hw3 hR1 hWy0 hWy0_rev hαx hAx hP hq2 hq3 hφ'
    have hUeq := layU_eq_topProfU_of_core hcore h.hΔ x hαx hAx hq2
    refine ⟨hUeq, hA0, hdA, ?_, ?_⟩
    · rw [RegCascade.mem_pow_iff_hc]
      intro m hm
      have hc : m = 0 ∨ m = 1 := by omega
      rcases hc with rfl | rfl
      · rw [hc0_eq_C_eval_zero, hA0, map_zero]
      · rw [hc1_eq_sum_pderiv]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [hdA r, map_zero, zero_mul]
    · rw [RegCascade.mem_pow_iff_hc]
      intro m hm
      have hc : m = 0 ∨ m = 1 := by omega
      rcases hc with rfl | rfl
      · rw [hc0_eq_C_eval_zero]
        simp only [map_add, map_mul, eval_C, hA0, hB0, mul_zero, add_zero, map_zero]
      · exact r1_f1_eq_zero hcore h hw3 hR1 hWy0 hWy0_rev hαx hAx hP hq2
  by_cases hcase : ∃ x₀ : Fin 4 → K, eval x₀ OpenR1 ≠ 0 ∧
      homogeneousComponent 2
        (C (q.eval (x₀ 3)) * regPsi (layU Q (x₀ 0) (x₀ 1) (x₀ 2) (x₀ 3)) (killVarBT top4V Q) +
         C (p.eval (x₀ 3)) * regPsi (layU Q (x₀ 0) (x₀ 1) (x₀ 2) (x₀ 3)) (pderiv top4V Q)) ≠ 0
  · -- Case 1: `f₂ ≠ 0` at some point `x₀ ∈ OpenR1`.
    obtain ⟨x₀, hx₀, hf2_x0⟩ := hcase
    obtain ⟨hα0, hA0, hP0, hq20, hq30, hφ'0⟩ := hOpen_props x₀ hx₀
    obtain ⟨_, _, _, hdegA0, hdegB0, _, _, _⟩ := sing_reg_setup h hα0 hA0
    set U₀ := layU Q (x₀ 0) (x₀ 1) (x₀ 2) (x₀ 3)
    set F₀ := C (q.eval (x₀ 3)) * regPsi U₀ (killVarBT top4V Q) +
      C (p.eval (x₀ 3)) * regPsi U₀ (pderiv top4V Q)
    have hdegF0 (r : Fin 15) : F₀.degreeOf r ≤ 1 := by
      refine (degreeOf_add_le r _ _).trans (max_le ?_ ?_)
      · exact (degreeOf_mul_le r _ _).trans (by rw [degreeOf_C, zero_add]; exact hdegB0 r)
      · exact (degreeOf_mul_le r _ _).trans (by rw [degreeOf_C, zero_add]; exact hdegA0 r)
    -- Extract a pair `r₁ ≠ r₂` with `eval 0 (pderiv r₁ (pderiv r₂ F₀)) ≠ 0`.
    obtain ⟨m, hm_ne⟩ : ∃ m : Fin 15 →₀ ℕ, (homogeneousComponent 2 F₀).coeff m ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf2_x0 (by ext m; simp [hall m])
    rw [coeff_homogeneousComponent] at hm_ne
    have hmsum : m.degree = 2 := by
      by_contra hne; rw [if_neg hne] at hm_ne; exact hm_ne rfl
    rw [if_pos hmsum] at hm_ne
    have hm_le1 (r : Fin 15) : m r ≤ 1 := by
      have hmem : m ∈ F₀.support := MvPolynomial.mem_support_iff.mpr hm_ne
      exact ((MvPolynomial.degreeOf_eq_sup r F₀) ▸ Finset.le_sup (f := fun d : Fin 15 →₀ ℕ ↦ d r) hmem).trans (hdegF0 r)
    have hex_pair : ∃ r₁ r₂ : Fin 15, r₁ ≠ r₂ ∧ m = Finsupp.single r₁ 1 + Finsupp.single r₂ 1 := by
      have hcard : m.support.card = 2 := by
        have hsum : ∑ r ∈ m.support, m r = 2 := hmsum
        have h1 : ∑ r ∈ m.support, m r = ∑ _r ∈ m.support, 1 := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hpos : 0 < m r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
          have hle := hm_le1 r; omega
        rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
        omega
      obtain ⟨r₁, r₂, hne, hsup⟩ := Finset.card_eq_two.mp hcard
      refine ⟨r₁, r₂, hne, Finsupp.ext fun j ↦ ?_⟩
      by_cases hj1 : j = r₁
      · subst hj1
        have hmem : j ∈ m.support := by rw [hsup]; simp
        have hpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        have hle := hm_le1 j
        simp [Finsupp.single_apply, hne]; omega
      · by_cases hj2 : j = r₂
        · subst hj2
          have hmem : j ∈ m.support := by rw [hsup]; simp
          have hpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
          have hle := hm_le1 j
          simp [Finsupp.single_apply, Ne.symm hne]; omega
        · have hnot : j ∉ m.support := by rw [hsup]; simp [hj1, hj2]
          simp [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_apply, Ne.symm hj1, Ne.symm hj2]
    obtain ⟨r₁, r₂, hr12, rfl⟩ := hex_pair
    -- Build the cleared `Fin 4` polynomial `Cm` for `eval 0 (pderiv r₁ (pderiv r₂ F))`.
    let B_d := pderiv (v4Low r₁) (pderiv (v4Low r₂) (killVarBT top4V Q))
    let A_d := pderiv (v4Low r₁) (pderiv (v4Low r₂) (pderiv top4V Q))
    let Cm : MvPolynomial (Fin 4) K :=
      liftVarR1 (3 : Fin 4) q * clearTopProf4 p q B_d +
      liftVarR1 (3 : Fin 4) p * clearTopProf4 p q A_d
    have hMA_Bd : ∀ v : Vertex 4, B_d.degreeOf v ≤ 1 := fun v ↦
      (pderiv_degreeOf_le_bt _ v _).trans ((pderiv_degreeOf_le_bt _ v _).trans
        ((GlobalO1Branch2.degreeOf_killVarBT_le top4V v Q).trans (hMA v)))
    have hMA_Ad : ∀ v : Vertex 4, A_d.degreeOf v ≤ 1 := fun v ↦
      (pderiv_degreeOf_le_bt _ v _).trans ((pderiv_degreeOf_le_bt _ v _).trans
        ((pderiv_degreeOf_le_bt _ v _).trans (hMA v)))
    have hCm_eval (x : Fin 4 → K) (hx : eval x OpenR1 ≠ 0) :
        eval x Cm = (q.eval (x 2)) ^ 4 *
          (homogeneousComponent 2
            (C (q.eval (x 3)) * regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q) +
             C (p.eval (x 3)) * regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q))).coeff
              (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) := by
      obtain ⟨hαx, hAx, _, hq2, _, _⟩ := hOpen_props x hx
      have hUeq := layU_eq_topProfU_of_core hcore h.hΔ x hαx hAx hq2
      have hpd_coeff (H : MvPolynomial (Fin 15) K) :
          (homogeneousComponent 2 H).coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) =
            eval 0 (pderiv r₁ (pderiv r₂ H)) := by
        rw [coeff_homogeneousComponent]
        have hsum2 : (Finsupp.single r₁ 1 + Finsupp.single r₂ 1).degree = 2 := by
          rw [map_add Finsupp.degree, Finsupp.degree_single, Finsupp.degree_single]
        rw [if_pos hsum2, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
          coeff_pderiv_r1, coeff_pderiv_r1]
        simp [hr12, add_comm]
      rw [hpd_coeff, hUeq]
      simp only [Cm, B_d, A_d, map_add, map_mul, eval_liftVarR1, eval_clearTopProf4 hMA_Bd x hq2,
        eval_clearTopProf4 hMA_Ad x hq2, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul,
        zero_mul, mul_zero, add_zero, zero_add, eval_C, pderiv_regPsi, eval_regPsi, embedV4_zero]
      ring
    have hCm_ne : Cm ≠ 0 := by
      intro h0
      have he := congrArg (eval x₀) h0
      rw [map_zero, hCm_eval x₀ hx₀] at he
      have hsum2 : (Finsupp.single r₁ 1 + Finsupp.single r₂ 1).degree = 2 := by
        rw [map_add Finsupp.degree, Finsupp.degree_single, Finsupp.degree_single]
      rw [coeff_homogeneousComponent, if_pos hsum2] at he
      exact mul_ne_zero (pow_ne_zero 4 hq20) hm_ne he
    refine ⟨OpenR1 * Cm, mul_ne_zero hOpen_ne hCm_ne, fun x hx ↦ ?_⟩
    rw [map_mul] at hx
    obtain ⟨hxO, hxC⟩ := mul_ne_zero_iff.mp hx
    obtain ⟨hαx, hAx, hP, hq2, hq3, hφ'⟩ := hOpen_props x hxO
    obtain ⟨hUeq, hA0, hdA, hA_mem2, hF_mem2⟩ := hAF_mem2 x hxO
    refine ⟨hq2, ?_, ?_, ?_⟩
    · rw [← hUeq]; exact hA0
    · rw [← hUeq]; exact hdA
    · rw [← hUeq]
      set U := layU Q (x 0) (x 1) (x 2) (x 3)
      set A := regPsi U (pderiv top4V Q)
      set B := regPsi U (killVarBT top4V Q)
      set F := C (q.eval (x 3)) * B + C (p.eval (x 3)) * A
      set P := normA Q x 5
      -- `f₂ ≠ 0`, so `restrictR1H P f₂ ≠ 0` by `r1_f2_zero_of_h_dvd`.
      have hf2_ne : homogeneousComponent 2 F ≠ 0 := by
        intro h0
        have hc := hCm_eval x hxO
        change eval x Cm = Polynomial.eval (x 2) q ^ 4 *
          (homogeneousComponent 2 F).coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) at hc
        rw [h0] at hc
        simp [hc] at hxC
      have hrf2_ne : restrictR1H P (homogeneousComponent 2 F) ≠ 0 := fun h0 ↦
        hf2_ne (r1_f2_zero_of_h_dvd hcore h hR1 hWy0 hWy0_rev hαx hAx hP hq2
          ((r1HPoly_dvd_iff_restrictR1H_eq_zero P _).mpr h0))
      by_cases hra2 : restrictR1H P (homogeneousComponent 2 A) = 0
      · rw [← eval_vecL14_restrictR1H P, hra2, map_zero]
      · obtain ⟨_, _, _, _, _, hF0, hF1, hcrossBA⟩ := sing_reg_setup h hαx hAx
        have hcrossFA : ∀ i j : Fin 5,
            aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U i) F *
              aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U j) A =
            aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U j) F *
              aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U i) A := by
          intro i j
          simp only [F, map_add, map_mul, aeval_C]
          linear_combination algebraMap K _ (q.eval (x 3)) * hcrossBA i j
        have hG := r1_tauUp_eq_tauMat h hw3 hR1 hαx hAx
        have hpull := r1_cross_pull_restrict hG hF0 hF1 hA_mem2 hF_mem2 hcrossFA
        obtain ⟨c, hc⟩ := r1_rational_rigidity P hP hra2 hpull
        have hc_ne : c ≠ 0 := fun h0 ↦ hrf2_ne (by rw [hc, h0, map_zero, zero_mul])
        have hev := congrArg (eval vecL14) hc
        rw [map_mul, eval_C, eval_vecL14_restrictR1H, eval_vecL14_restrictR1H] at hev
        have hf2_L : eval vecL15 (homogeneousComponent 2 F) = 0 := by
          have h := eval_vecL15_hc_F_zero hcore (x 1) (x 2) (x 3) (p.eval (x 2) / q.eval (x 2)) 2
          rwa [← hUeq] at h
        rw [hf2_L] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_left hc_ne
  · -- Case 2: `f₂ = 0` everywhere on `OpenR1`.
    push Not at hcase
    refine ⟨OpenR1, hOpen_ne, fun x hx ↦ ?_⟩
    obtain ⟨hαx, hAx, hP, hq2, hq3, hφ'⟩ := hOpen_props x hx
    obtain ⟨hUeq, hA0, hdA, hA_mem2, hF_mem2⟩ := hAF_mem2 x hx
    refine ⟨hq2, ?_, ?_, ?_⟩
    · rw [← hUeq]; exact hA0
    · rw [← hUeq]; exact hdA
    · rw [← hUeq]
      set U := layU Q (x 0) (x 1) (x 2) (x 3)
      set A := regPsi U (pderiv top4V Q)
      set B := regPsi U (killVarBT top4V Q)
      set F := C (q.eval (x 3)) * B + C (p.eval (x 3)) * A
      set P := normA Q x 5
      have hf2_0 : homogeneousComponent 2 F = 0 := hcase x hx
      have hF_mem3 : F ∈ idealOfVars (Fin 15) K ^ 3 := by
        rw [RegCascade.mem_pow_iff_hc]
        intro m hm
        have hcases : m < 2 ∨ m = 2 := by omega
        rcases hcases with hm2 | rfl
        · exact RegCascade.mem_pow_iff_hc.mp hF_mem2 m hm2
        · exact hf2_0
      -- `polyF 2 ≡ 0` in `t`, so `(p' q - p q')(x 3) * a₂ + q(x 3) * dirW15 f₃ = 0`!
      have hdt_poly : C ((p.derivative * q - p * q.derivative).eval (x 3)) *
            homogeneousComponent 2 A +
          C (q.eval (x 3)) * dirW15 (homogeneousComponent 3 F) = 0 := by
        refine MvPolynomial.funext fun ξ ↦ ?_
        rw [map_zero, map_add, map_mul, map_mul, eval_C, eval_C]
        let l0 : K := p.eval (x 2) / q.eval (x 2)
        let polyF2 : Polynomial K :=
          q * polyT (killVarBT top4V Q) 2 (x 1) (x 2) l0 ξ +
          p * polyT (pderiv top4V Q) 2 (x 1) (x 2) l0 ξ
        have hpolyF2_0 : polyF2 = 0 := by
          let sub4 : Fin 4 → Polynomial K :=
            ![Polynomial.C (x 0), Polynomial.C (x 1), Polynomial.C (x 2), Polynomial.X]
          let gT : Polynomial K := aeval sub4 OpenR1
          have hev4 (G : MvPolynomial (Fin 4) K) (t : K) :
              (aeval sub4 G).eval t = eval ![x 0, x 1, x 2, t] G := by
            induction G using MvPolynomial.induction_on with
            | C a => simp
            | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
            | mul_X a j ih =>
              simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
              fin_cases j <;> simp [sub4]
          have hgT_ne : gT ≠ 0 := by
            intro h0
            have he := congrArg (Polynomial.eval (x 3)) h0
            rw [Polynomial.eval_zero, hev4] at he
            have hx4v : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
            rw [hx4v] at he; exact hx he
          refine poly_eq_zero_of_eval_eq_zero_on_ne_zero hgT_ne fun t hgt ↦ ?_
          rw [hev4] at hgt
          let xt : Fin 4 → K := ![x 0, x 1, x 2, t]
          obtain ⟨hαt, hAt, _, hq2t, _, _⟩ := hOpen_props xt hgt
          have hUt : layU Q (x 0) (x 1) (x 2) t = topProfU (x 1) (x 2) t l0 := by
            simpa [xt] using layU_eq_topProfU_of_core hcore h.hΔ xt hαt hAt hq2t
          have hf2_t : homogeneousComponent 2
              (C (q.eval t) * regPsi (layU Q (x 0) (x 1) (x 2) t) (killVarBT top4V Q) +
                C (p.eval t) * regPsi (layU Q (x 0) (x 1) (x 2) t) (pderiv top4V Q)) = 0 := by
            simpa [xt] using hcase xt hgt
          simp only [polyF2, Polynomial.eval_add, Polynomial.eval_mul, eval_polyT]
          have hlin : q.eval t * eval ξ (homogeneousComponent 2 (regPsi (topProfU (x 1) (x 2) t l0) (killVarBT top4V Q))) +
              p.eval t * eval ξ (homogeneousComponent 2 (regPsi (topProfU (x 1) (x 2) t l0) (pderiv top4V Q))) =
              eval ξ (homogeneousComponent 2
                (C (q.eval t) * regPsi (topProfU (x 1) (x 2) t l0) (killVarBT top4V Q) +
                  C (p.eval t) * regPsi (topProfU (x 1) (x 2) t l0) (pderiv top4V Q))) := by
            rw [map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul,
              smul_eq_C_mul, smul_eq_C_mul, map_add, map_mul, map_mul, eval_C, eval_C]
          rw [hlin, ← hUt, hf2_t, map_zero]
        have hdt := r1_dt_polyF_identity Q p q 2 (x 1) (x 2) l0 (x 3) ξ
        dsimp only at hdt
        change q.eval (x 3) * polyF2.derivative.eval (x 3) - q.derivative.eval (x 3) * polyF2.eval (x 3) = _ at hdt
        rw [hpolyF2_0, Polynomial.derivative_zero, Polynomial.eval_zero, mul_zero, mul_zero,
          sub_self, ← hUeq] at hdt
        exact hdt.symm
      -- Show `restrictR1H P a₂ = 0` via degree-5 cross + rigidity + `dirW15 (r1HPoly P) = 0`.
      have hra2_0 : restrictR1H P (homogeneousComponent 2 A) = 0 := by
        by_contra hra2_ne
        obtain ⟨_, _, _, _, _, hF0, hF1, hcrossBA⟩ := sing_reg_setup h hαx hAx
        have hcrossFA : ∀ i j : Fin 5,
            aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U i) F *
              aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U j) A =
            aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U j) F *
              aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) U i) A := by
          intro i j
          simp only [F, map_add, map_mul, aeval_C]
          linear_combination algebraMap K _ (q.eval (x 3)) * hcrossBA i j
        have hG := r1_tauUp_eq_tauMat h hw3 hR1 hαx hAx
        have hpull := r1_cross_pull_restrict hG hF0 hF1 hA_mem2 hF_mem3 hcrossFA
        have hprop := r1_rational_rigidity P hP hra2_ne hpull
        have hrf3_0 : restrictR1H P (homogeneousComponent 3 F) = 0 :=
          homogeneous_zero_of_rigid_ratio
            (isHomogeneous_restrictR1H P (homogeneousComponent_isHomogeneous 3 F))
            (isHomogeneous_restrictR1H P (homogeneousComponent_isHomogeneous 2 A))
            hra2_ne (by decide) hprop
        obtain ⟨g3, hg3⟩ := (r1HPoly_dvd_iff_restrictR1H_eq_zero P _).mpr hrf3_0
        have hdir3 : dirW15 (homogeneousComponent 3 F) = r1HPoly P * dirW15 g3 := by
          rw [hg3, dirW15_mul, dirW15_r1HPoly, mul_zero, add_zero]
        have hrest := congrArg (restrictR1H P) hdt_poly
        rw [hdir3, map_zero, map_add, map_mul, map_mul, map_mul,
          restrictR1H_r1HPoly, zero_mul, mul_zero, add_zero] at hrest
        have hCeq : restrictR1H P (C ((p.derivative * q - p * q.derivative).eval (x 3))) =
            C ((p.derivative * q - p * q.derivative).eval (x 3)) := by
          simp [restrictR1H, MvPolynomial.algebraMap_eq]
        rw [hCeq] at hrest
        exact hra2_ne ((mul_eq_zero.mp hrest).resolve_left (C_ne_zero.mpr hφ'))
      rw [← eval_vecL14_restrictR1H P, hra2_0, map_zero]

/-- **Unconditional R1 exclusion (Astra #8 §§4–7):** no `SingData Q` with `W₃ = 0`, `Klein = 0`
can satisfy `IsGlobalR1 Q`. -/
theorem false_of_isGlobalR1 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (hK : KleinZero Q) (hR1 : IsGlobalR1 Q) : False := by
  obtain ⟨p, q, hcore, _hrel, hWy0, hWy0_rev, hpq'⟩ := r1_masterCore_setup h hw3 hK hR1
  have hMA := hcore.cand.multiAffine
  obtain ⟨hS, α, β, hhS_ne, _hα_ne, _hβ_ne, hAeq, hBeq, hcop_ab, hα_sub, hβ_sub,
    hhS_not0, hhS_deg, hwLow_hS, hwLow_α⟩ := exists_alive_factorization hcore hWy0
  obtain ⟨G, hG_ne, hG_prop⟩ := r1_triple_root_open hcore h hw3 hR1 hWy0 hWy0_rev hpq'
  -- Build nonzero `Pα : MvPolynomial (Fin 4) K` certifying that `α_layer(δ)` is not identically zero.
  have hα_deg0 : α.degreeOf (w3Sub 0) ≤ 1 := by
    have hpd_comm (P : MvPolynomial NonTop4 K) :
        pderiv (w3Sub 0) (rename s1Collapse4 P) = rename s1Collapse4 (pderiv (w3Sub 0) P) := by
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a u ih =>
        rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, rename_X, ih, pderiv_X, pderiv_X]
        by_cases hu : u = w3Sub 0
        · subst hu; rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide]; simp
        · have hne : s1Collapse4 u ≠ w3Sub 0 := fun h' ↦
            hu ((show ∀ v : NonTop4, s1Collapse4 v = w3Sub 0 ↔ v = w3Sub 0 by decide) u |>.mp h')
          rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne, map_zero]
    have hpd2A : pderiv (w3Sub 0) (pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q))) = 0 := by
      rw [hpd_comm, hpd_comm]
      have htop_deg : (topASub Q).degreeOf (w3Sub 0) ≤ 1 := degreeOf_topASub_le_one hMA (w3Sub 0)
      have hpd0 : pderiv (w3Sub 0) (pderiv (w3Sub 0) (topASub Q)) = 0 := by
        rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars]
        rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
        exact degreeOf_pderiv_self_eq_zero_bt htop_deg
      rw [hpd0, map_zero]
    rw [hAeq, Derivation.leibniz, MvPolynomial.pderiv_eq_zero_of_notMem_vars hhS_not0,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Derivation.leibniz,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hhS_not0, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero] at hpd2A
    have hpd2α : pderiv (w3Sub 0) (pderiv (w3Sub 0) α) = 0 :=
      (mul_eq_zero.mp hpd2A).resolve_left hhS_ne
    refine (MvPolynomial.degreeOf_eq_sup (w3Sub 0) α).le.trans ?_
    refine Finset.sup_le fun d hd ↦ ?_
    have hne : α.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    by_contra hgt; push Not at hgt
    have h2 : 2 ≤ d (w3Sub 0) := by omega
    have hcoeff0 := congrArg (fun H : MvPolynomial NonTop4 K ↦ H.coeff (d - Finsupp.single (w3Sub 0) 2)) hpd2α
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hcoeff0
    have hsub : d - Finsupp.single (w3Sub 0) 2 + Finsupp.single (w3Sub 0) 1 +
        Finsupp.single (w3Sub 0) 1 = d := by
      ext u; simp [Finsupp.single_apply]; split_ifs with hu
      · subst hu; omega
      · rfl
    rw [hsub] at hcoeff0
    have hcne1 : ((((d - Finsupp.single (w3Sub 0) (2 : ℕ)) (w3Sub 0) : ℕ) : K) + 1) ≠ 0 :=
      Nat.cast_add_one_ne_zero _
    have hcne2 : (((((d - Finsupp.single (w3Sub 0) (2 : ℕ)) + Finsupp.single (w3Sub 0) (1 : ℕ)) (w3Sub 0) : ℕ) : K) + 1) ≠ 0 :=
      Nat.cast_add_one_ne_zero _
    exact mul_ne_zero (mul_ne_zero hne hcne2) hcne1 hcoeff0
  have hwLow_α_deg3 : (rename wLowCollapse α).degreeOf 3 ≤ 1 := by
    have hsub_α : ∀ u ∈ α.vars, wLowCollapse u = 3 → u = w3Sub 0 := by
      intro u hu hw3u
      have hwt : Cube.weight u.1 = 3 := by
        have hall : ∀ v : NonTop4, wLowCollapse v = 3 → Cube.weight v.1 = 3 := by decide
        exact hall u hw3u
      have hcases := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
        v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hwt
      rcases hcases with rfl | h1 | h2 | h3
      · rfl
      · exact False.elim ((hα_sub u hu).1 (by simp [h1]))
      · exact False.elim ((hα_sub u hu).1 (by simp [h2]))
      · exact False.elim ((hα_sub u hu).1 (by simp [h3]))
    rw [eq_X_mul_pderiv_add_evalZeroVar hα_deg0, map_add, map_mul, rename_X]
    have hw30 : wLowCollapse (w3Sub 0) = (3 : Fin 4) := by decide
    rw [hw30]
    have hnot3 (H : MvPolynomial NonTop4 K) (hH_sub : H.vars ⊆ α.vars) (hH0 : w3Sub 0 ∉ H.vars) :
        (rename wLowCollapse H).degreeOf 3 = 0 := by
      rw [← notMem_vars_iff_degreeOf_eq_zero]
      intro h3
      obtain ⟨u, hu, hu3⟩ := Finset.mem_image.mp (vars_rename _ _ h3)
      exact hH0 (hsub_α u (hH_sub hu) hu3 ▸ hu)
    have hpd_d0 : (rename wLowCollapse (pderiv (w3Sub 0) α)).degreeOf 3 = 0 :=
      hnot3 _ (fun u hu ↦ vars_pderiv_sub _ _ hu) (by
        rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
        exact degreeOf_pderiv_self_eq_zero_bt hα_deg0)
    have hez_d0 : (rename wLowCollapse (evalZeroVar (w3Sub 0) α)).degreeOf 3 = 0 :=
      hnot3 _ (fun u hu ↦ vars_evalZeroVar_subset _ _ hu) (notMem_vars_evalZeroVar _ _)
    refine (degreeOf_add_le 3 _ _).trans (max_le ?_ (by omega))
    refine (degreeOf_mul_le 3 _ _).trans ?_
    rw [hpd_d0, add_zero, degreeOf_X]; simp
  let α4 := rename wLowCollapse α
  let α4_0 := evalZeroVar (3 : Fin 4) α4
  let α4_1 := pderiv (3 : Fin 4) α4
  have hα4_split : α4 = X 3 * α4_1 + α4_0 := eq_X_mul_pderiv_add_evalZeroVar hwLow_α_deg3
  have hα4_or : α4_0 ≠ 0 ∨ α4_1 ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hwLow_α
    change α4 = 0
    rw [hα4_split, hboth.1, hboth.2, mul_zero, add_zero]
  let lift34 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    aeval ![X 1, X 2, X 3, 0]
  have hlift_ev (H : MvPolynomial (Fin 4) K) (x : Fin 4 → K) :
      eval x (lift34 H) = eval ![x 1, x 2, x 3, 0] H := by
    induction H using MvPolynomial.induction_on with
    | C a => simp [lift34]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a j ih =>
      simp only [map_mul, lift34, aeval_X, eval_X, ih]
      fin_cases j <;> simp
  have hlift_ne (H : MvPolynomial (Fin 4) K) (h3 : (3 : Fin 4) ∉ H.vars) (hH : H ≠ 0) :
      lift34 H ≠ 0 := by
    intro h0; apply hH
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_zero]
    have he := congrArg (eval ![0, y 0, y 1, y 2]) h0
    rw [map_zero, hlift_ev] at he
    have hag : eval ![y 0, y 1, y 2, 0] H = eval y H := by
      refine eval_eq_of_eq_on_vars_r1 fun i hi ↦ ?_
      have hne : i ≠ 3 := fun h3i ↦ h3 (h3i ▸ hi)
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact False.elim (hne rfl)
    rw [← hag]; exact he
  have hα4_0_not3 : (3 : Fin 4) ∉ α4_0.vars := notMem_vars_evalZeroVar 3 α4
  have hα4_1_not3 : (3 : Fin 4) ∉ α4_1.vars := by
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
    exact degreeOf_pderiv_self_eq_zero_bt hwLow_α_deg3
  obtain ⟨Pα, hPα_ne, hPα_or⟩ :
      ∃ Pα : MvPolynomial (Fin 4) K, Pα ≠ 0 ∧ ∀ x : Fin 4 → K, eval x Pα ≠ 0 →
        eval ![x 1, x 2, x 3, 0] α4_0 ≠ 0 ∨ eval ![x 1, x 2, x 3, 0] α4_1 ≠ 0 := by
    rcases hα4_or with h0 | h1
    · exact ⟨lift34 α4_0, hlift_ne α4_0 hα4_0_not3 h0, fun x hx ↦ Or.inl (by rwa [← hlift_ev])⟩
    · exact ⟨lift34 α4_1, hlift_ne α4_1 hα4_1_not3 h1, fun x hx ↦ Or.inr (by rwa [← hlift_ev])⟩
  -- Build the polynomial `Nu4` encoding `q(x 2) * h₁ + p(x 2) * h₅` and kill it on `G * Pα ≠ 0`!
  let subS1_4 : NonTop4 → MvPolynomial (Fin 4) K := fun u ↦
    if u = bSub then X 1
    else if Cube.weight u.1 = 1 then X 2
    else if Cube.weight u.1 = 2 then X 3
    else 0
  have hsubS1_4_ev (H : MvPolynomial NonTop4 K) (x : Fin 4 → K) :
      eval x (aeval subS1_4 H) = eval (evalS1H (x 1) (x 2) (x 2) (x 3) 0 0 0) H := by
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a u ih =>
      simp only [map_mul, aeval_X, eval_X, ih]; congr 1
      dsimp only [subS1_4, evalS1H]
      by_cases h1 : u = bSub
      · simp only [if_pos h1, eval_X]
      · simp only [if_neg h1]
        by_cases h2 : u = w1Sub 0
        · have hw1 : Cube.weight u.1 = 1 := by rw [h2]; decide
          simp only [if_pos h2, if_pos hw1, eval_X]
        · simp only [if_neg h2]
          by_cases h3 : Cube.weight u.1 = 1
          · simp only [if_pos h3, eval_X]
          · simp only [if_neg h3]
            by_cases h4 : Cube.weight u.1 = 2
            · simp only [if_pos h4, eval_X]
            · simp only [if_neg h4, map_zero]
              by_cases h5 : u = w3Sub 1
              · simp [if_pos h5]
              · simp only [if_neg h5]
                by_cases h6 : u = w3Sub 2
                · simp [if_pos h6]
                · simp only [if_neg h6]
                  by_cases h7 : u = w3Sub 3
                  · simp [if_pos h7]
                  · simp [if_neg h7]
  let Nu4 : MvPolynomial (Fin 4) K :=
    liftVarR1 (2 : Fin 4) q * aeval subS1_4 (hSCoeffPoly hS 1) +
    liftVarR1 (2 : Fin 4) p * aeval subS1_4 (hSCoeffPoly hS 5)
  have hNu4_0 : Nu4 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hG_ne hPα_ne) fun x hx ↦ ?_
    rw [map_mul] at hx
    obtain ⟨hxG, hxPα⟩ := mul_ne_zero_iff.mp hx
    obtain ⟨hq2, hA0, hdA, ha2L⟩ := hG_prop x hxG
    set b := x 1
    set s := x 2
    set t := x 3
    set Z := p.eval s / q.eval s
    set U := topProfU b s t Z
    set A := regPsi U (pderiv top4V Q)
    let A_layer : Polynomial K := aeval (fun r ↦ Polynomial.C (vecL15 r) * Polynomial.X) A
    have hdiv3 : (Polynomial.X : Polynomial K) ^ 3 ∣ A_layer := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [coeff_ray_poly]
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [hc0_eq_C_eval_zero, eval_C]; exact hA0
      · rw [hc1_eq_sum_pderiv, map_sum]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [map_mul, eval_C, hdA r, zero_mul]
      · exact ha2L
    let h1 := eval (evalS1H b s s t 0 0 0) (hSCoeffPoly hS 1)
    let h5 := eval (evalS1H b s s t 0 0 0) (hSCoeffPoly hS 5)
    let h7 := eval (evalS1H b s s t 0 0 0) (hSCoeffPoly hS 7)
    let nu := h1 + Z * h5
    let k0 := h5 + Z * h7
    let mu := h7
    let a0' := eval ![b, s, t, 0] α4_0
    let a1 := eval ![b, s, t, 0] α4_1
    let a0 := a0' + Z * a1
    have ha_or : a0 ≠ 0 ∨ a1 ≠ 0 := by
      rcases hPα_or x hxPα with h0 | h1'
      · by_cases ha1 : a1 = 0
        · left; change a0' + Z * a1 ≠ 0; rw [ha1, mul_zero, add_zero]; exact h0
        · exact Or.inr ha1
      · exact Or.inr h1'
    have hA_layer_eq : A_layer =
        (Polynomial.C nu * Polynomial.X + Polynomial.C k0 * Polynomial.X ^ 2 +
          Polynomial.C mu * Polynomial.X ^ 3) *
        (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X) := by
      refine Polynomial.funext fun δ ↦ ?_
      rw [eval_ray_poly, eval_regPsi]
      have hprof : embedV4 (δ • (vecL15 : Fin 15 → K)) + U = topProfU b s t (Z + δ) := by
        funext v; simp only [Pi.add_apply]
        by_cases hv : v = top4V
        · subst hv
          simp only [embedV4, Pi.smul_apply, smul_eq_mul, U, topProfU, topProfile_top4V]
          have : v4LowIdx top4V = none := rfl
          rw [this]; simp
        · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
          have hidx : v4LowIdx (v4Low r) = some r := by fin_cases r <;> decide
          simp only [embedV4, hidx, Option.elim_some, Pi.smul_apply, smul_eq_mul,
            U, topProfU, topProfile, wt_v4Low r]
          fin_cases r <;> simp [vecL15, add_comm]
      rw [hprof]
      have hA_eq : eval (topProfU b s t (Z + δ)) (pderiv top4V Q) =
          eval (wLowNonTop b s t (Z + δ)) (topASub Q) := by
        rw [eval_topASub_eq_eval_pderiv]
        have hnt : top4V ∉ (pderiv top4V Q).vars := by
          rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
          exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
        refine eval_eq_of_eq_on_vars_r1 fun v hv ↦ ?_
        have hne : v ≠ top4V := fun h0 ↦ hnt (by subst h0; exact hv)
        obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hne
        unfold topProfU topProfile extTop4 wLowNonTop
        rw [dite_eq_right hne, wt_v4Low r, wLowCollapse_v4Low r]
        fin_cases r <;> rfl
      have hwLow_s1 : wLowNonTop b s t (Z + δ) ∘ s1Collapse4 = wLowNonTop b s t (Z + δ) := by
        funext u; dsimp only [Function.comp_apply]
        have hwt : Cube.weight (s1Collapse4 u).1 = Cube.weight u.1 :=
          (show ∀ v : NonTop4, Cube.weight (s1Collapse4 v).1 = Cube.weight v.1 by decide) u
        unfold wLowNonTop wLowCollapse; simp [hwt]
      have hrenA : eval (wLowNonTop b s t (Z + δ)) (topASub Q) =
          eval (wLowNonTop b s t (Z + δ)) (rename s1Collapse4 (topASub Q)) := by
        rw [eval_rename, hwLow_s1]
      rw [hA_eq, hrenA, hAeq, map_mul]
      have hhS_ev : eval (wLowNonTop b s t (Z + δ)) hS =
          eval (evalS1H b s s t (Z + δ) (Z + δ) (Z + δ)) hS := by
        refine eval_eq_of_eq_on_vars_r1 fun u hu ↦ ?_
        have hne0 : u ≠ w3Sub 0 := fun h0 ↦ hhS_not0 (h0 ▸ hu)
        obtain ⟨r, hr⟩ := v4Low_of_ne_top u.1 u.2
        have hu_eq : u = ⟨v4Low r, v4Low_ne_top_r1 r⟩ := Subtype.ext hr.symm
        rw [hu_eq] at hne0 ⊢
        have h11 : r ≠ 11 := fun h11 ↦ hne0 (by subst h11; exact Subtype.ext (by decide))
        have htab (r' : Fin 15) (hr' : r' ≠ 11) :
            wLowNonTop b s t (Z + δ) ⟨v4Low r', v4Low_ne_top_r1 r'⟩ =
              evalS1H b s s t (Z + δ) (Z + δ) (Z + δ) ⟨v4Low r', v4Low_ne_top_r1 r'⟩ := by
          unfold wLowNonTop evalS1H
          rw [wt_v4Low r', wLowCollapse_v4Low r']
          fin_cases r'
          · rw [if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · exact False.elim (hr' rfl)
          · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
          · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
        exact htab r h11
      have hα_ev : eval (wLowNonTop b s t (Z + δ)) α = a0 + a1 * δ := by
        rw [← eval_rename_wLowCollapse]
        change eval ![b, s, t, Z + δ] α4 = a0 + a1 * δ
        rw [hα4_split, map_add, map_mul, eval_X]
        have hα0_ag : eval ![b, s, t, Z + δ] α4_0 = a0' := by
          refine eval_eq_of_eq_on_vars_r1 fun i hi ↦ ?_
          have hne3 : i ≠ 3 := fun h3 ↦ hα4_0_not3 (h3 ▸ hi)
          fin_cases i
          · rfl
          · rfl
          · rfl
          · exact False.elim (hne3 rfl)
        have hα1_ag : eval ![b, s, t, Z + δ] α4_1 = a1 := by
          refine eval_eq_of_eq_on_vars_r1 fun i hi ↦ ?_
          have hne3 : i ≠ 3 := fun h3 ↦ hα4_1_not3 (h3 ▸ hi)
          fin_cases i
          · rfl
          · rfl
          · rfl
          · exact False.elim (hne3 rfl)
        rw [hα0_ag, hα1_ag]
        change (Z + δ) * a1 + a0' = (a0' + Z * a1) + a1 * δ
        ring
      rw [hhS_ev, hα_ev,
        hS_normal_form_u_eq_s hcore h.hα h.hΔ hR1 hWy0 hAeq hBeq hcop_ab hα_sub hβ_sub
          hhS_not0 hhS_deg hwLow_hS hwLow_α b s t (Z + δ) (Z + δ) (Z + δ) hq2]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      change (((Z + δ) - Z) * ((Z + δ) - Z) * (h5 + h7 * (Z + δ)) +
        (h1 + Z * h5) * ((Z + δ) - (Z + δ) + (Z + δ) - Z)) * (a0 + a1 * δ) =
        ((h1 + Z * h5) * δ + (h5 + Z * h7) * δ ^ 2 + h7 * δ ^ 3) * (a0 + a1 * δ)
      ring
    have hnu0 : nu = 0 := nu_zero_of_triple_root ha_or (hA_layer_eq ▸ hdiv3)
    simp only [Nu4, map_add, map_mul, eval_liftVarR1, hsubS1_4_ev]
    change q.eval s * h1 + p.eval s * h5 = 0
    have hnu0' : h1 + (p.eval s / q.eval s) * h5 = 0 := hnu0
    field_simp [hq2] at hnu0'
    linear_combination hnu0'
  -- Feed `hNu4_0` into `false_of_r1_nu_zero`!
  refine false_of_r1_nu_zero hcore h.hα h.hΔ hR1 hWy0 hAeq hBeq hcop_ab hα_sub hβ_sub
    hhS_not0 hhS_deg hwLow_hS hwLow_α fun b s t hqs ↦ ?_
  have he := congrArg (eval ![0, b, s, t]) hNu4_0
  simp only [Nu4, map_zero, map_add, map_mul, eval_liftVarR1, hsubS1_4_ev] at he
  change q.eval s * eval (evalS1H b s s t 0 0 0) (hSCoeffPoly hS 1) +
    p.eval s * eval (evalS1H b s s t 0 0 0) (hSCoeffPoly hS 5) = 0 at he
  field_simp [hqs]
  linear_combination he

#print axioms r1HPoly_eq
#print axioms restrictR1H_r1HPoly
#print axioms restrictR1H_rename_r1Rows
#print axioms r1HPoly_dvd_iff_restrictR1H_eq_zero
#print axioms isHomogeneous_restrictR1H
#print axioms pull_tauMat_eq_pull_r1Mat_restrictR1H
#print axioms eval_vecL14_restrictR1H
#print axioms r1_tauUp_eq_tauMat
#print axioms r1_cross_pull_restrict
#print axioms isGlobalR1_revDirPoly
#print axioms weight_rev5Vert
#print axioms collapse_bL4_of_reversed
#print axioms pderiv_regPsi
#print axioms r1_grad_eq_smul_r1D
#print axioms r1_f1_eq_zero
#print axioms r1_f2_zero_of_h_dvd
#print axioms dirW15_add
#print axioms dirW15_zero
#print axioms dirW15_mul
#print axioms dirW15_C_mul
#print axioms dirW15_r1HPoly
#print axioms eval_polyT
#print axioms derivative_polyT
#print axioms r1_dt_polyF_identity
#print axioms r1_dA_dB_zero
#print axioms r1_triple_root_open
#print axioms false_of_isGlobalR1

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

