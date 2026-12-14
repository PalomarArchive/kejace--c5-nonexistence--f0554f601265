module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorTransfer
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2SmallNSetup

/-!
# World II, Subcase S2, case (T): Corollary 4.2 of the S2T dossier (lane S2U)

`false_of_caseT_of_g2_ne_zero_of_noPoleLine`: let `Q` be an all-degree candidate (irreducible,
full support, multiaffine, consistent) with `α ≠ 0`, `Δ = 0`, `W₀(Q) = W₀(REV Q) = 0`, in case (T)
(`TopPropAt Q p q r` at every triple). Assume the weight-1 fact of L7h §3 at every generic pole
point (`DA bot · DB (singV n) = DB bot · DA (singV n)`). If at ONE generic pole point the weight-2
part of `DA bot · DB − DB bot · DA` is nonzero (not case (G)) and no weight-1 line is a pole line
(`DA (singV n) ≠ 0` for `n = 0..3`), then `False`.

Proof (Theorems 2 and 3 of `docs/conjectures/o1-s2-top-s2t.md`):
1. `wronskian1_eq_zero_of_caseT` (module `World2S2TCorW1`) and `W₀ = W₂ = 0` give a constant
   layered top solve: `β = −c α` (`const_phi_of_all_wronskians_zero`).
2. `topAt_eq_zero_of_caseT`: `Q_c = Q(·, top = c)` vanishes to every order on the collapsed profile
   (weight-1 entries equal, weight-2 entries equal). The induction step is
   `homogPart_upLim_eq_zero` at generic blown-up points, followed by a density step on a
   9-parameter family (`homogPart_shift_eq_zero_of_dense`). Hence `Q_c = 0`.
3. `Q = (X_top − c) · ∂_top Q` contradicts irreducibility and full support.

The weight-1 fact is a hypothesis here (it is kernel-checked only for `REV Q`, L7h §3).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Density for lowest parts -/

/-- `F(Y + X)` with the base point `Y` in the coefficients. -/
def shiftGen (F : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Vertex 4) (MvPolynomial (Vertex 4) K) :=
  eval₂ ((C : MvPolynomial (Vertex 4) K →+* MvPolynomial (Vertex 4) (MvPolynomial (Vertex 4) K)).comp
    C) (fun v ↦ X v + C (X v)) F

theorem map_eval_shiftGen (P : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) :
    map (eval P) (shiftGen F) = shiftPolyBT P F := by
  unfold shiftGen shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, eval₂_add]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, map_X, map_C, eval_X, ih]

theorem coeff_shiftPolyBT_eq (P : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K)
    (μ : Vertex 4 →₀ ℕ) :
    (shiftPolyBT P F).coeff μ = MvPolynomial.eval P ((shiftGen F).coeff μ) := by
  rw [← map_eval_shiftGen, coeff_map]

/-- **Density.** If the degree-`k` part of `F` at `P(p) = (eval p (sub v))_v` vanishes wherever a
nonzero polynomial `G` does not, it vanishes for every `p`. -/
theorem homogPart_shift_eq_zero_of_dense [Infinite K] {N : ℕ} (F : MvPolynomial (Vertex 4) K)
    (k : ℕ) (sub : Vertex 4 → MvPolynomial (Fin N) K) (G : MvPolynomial (Fin N) K) (hG : G ≠ 0)
    (h : ∀ p : Fin N → K, eval p G ≠ 0 →
      homogPartBT k (shiftPolyBT (fun v ↦ eval p (sub v)) F) = 0)
    (p : Fin N → K) : homogPartBT k (shiftPolyBT (fun v ↦ eval p (sub v)) F) = 0 := by
  ext μ
  rw [coeff_homogPartBT]
  split_ifs with hμ
  swap
  · simp
  · set T := aeval sub ((shiftGen F).coeff μ) with hTdef
    have hT : ∀ p' : Fin N → K,
        MvPolynomial.eval p' T = (shiftPolyBT (fun v ↦ eval p' (sub v)) F).coeff μ := by
      intro p'; rw [coeff_shiftPolyBT_eq, hTdef, eval_aeval_eq]
    have hTG : T * G = 0 := MvPolynomial.funext fun p' ↦ by
      rw [map_mul, map_zero]
      by_cases hp : eval p' G = 0
      · rw [hp, mul_zero]
      · have := congrArg (fun H : MvPolynomial (Vertex 4) K ↦ H.coeff μ) (h p' hp)
        simp only [coeff_homogPartBT, if_pos hμ] at this
        rw [hT, this]; simp
    rw [← hT, (mul_eq_zero.mp hTG).resolve_right hG, map_zero]; simp

theorem shiftPolyBT_topAt_update_top [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (c : K) (P : Vertex 4 → K) (a : K) :
    shiftPolyBT (update P top4V a) (topAt c Q) = shiftPolyBT P (topAt c Q) := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_shiftPolyBT, eval_shiftPolyBT]
  have e1 : (fun v ↦ w v + update P top4V a v) =
      update (fun v ↦ w v + P v) top4V (w top4V + a) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  rw [e1, eval_topAt_update_top hMA]
  conv_rhs => rw [← update_eq_self top4V (fun v ↦ w v + P v)]
  rw [eval_topAt_update_top hMA c _ ((fun v ↦ w v + P v) top4V)]

theorem homogPart_zero_shift_eq_zero (F : MvPolynomial (Vertex 4) K) (P : Vertex 4 → K)
    (h : eval P F = 0) : homogPartBT 0 (shiftPolyBT P F) = 0 := by
  ext μ
  rw [coeff_homogPartBT]
  split_ifs with hμ
  swap
  · simp
  · have hμ0 : μ = 0 := by
      ext i
      by_contra hi
      have hle : μ i ≤ μ.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (f := fun j ↦ μ j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hi)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      omega
    rw [hμ0, ← constantCoeff_eq, ← MvPolynomial.eval_zero, eval_shiftPolyBT]
    simpa using h

/-! ### The 9-parameter family of upper limit points -/

/-- The index of the limit value `ζ m` among the parameters. -/
def eIdx (m : Fin 5) : Fin 9 := ⟨m.val + 4, by omega⟩

/-- The parameters `(x₁, x₂, x₃, t₀)` of the generic pole chart. -/
def pc (p : Fin 9 → K) : Fin 4 → K := fun i ↦ p ⟨i.val, by omega⟩

/-- The layered pole point of the parameters: `(ψ, x₁, x₂, x₃)`. -/
def xOf (Q : MvPolynomial (Vertex 4) K) (p : Fin 9 → K) : Fin 4 → K :=
  ![genericPoleX0 Q (pc p), p 0, p 1, p 2]

/-- The five limit values of the parameters. -/
def ζOf (p : Fin 9 → K) : Fin 5 → K := fun m ↦ p (eIdx m)

/-- The limit point of upper face `j` as a polynomial in the parameters. -/
def upSub (j : Fin 5) (v : Vertex 4) : MvPolynomial (Fin 9) K :=
  if Cube.weight v = 0 then X 0
  else if Cube.weight v = 1 then X 1
  else if Cube.weight v = 2 then X 2
  else if Cube.weight v = 3 then X (eIdx (missCoord (Fin.insertNth j true v)))
  else 0

private theorem wt_ins_true_mn (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

theorem upLim_weight_zero (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (z : Fin 5 → K)
    (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 0) : upLim Q x z k v = x 1 := by
  have hw : Cube.weight (Fin.insertNth k true v : Vertex 5) = 1 := by
    rw [wt_ins_true_mn, hv]
  have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
  have key : ∀ i : Fin 5, (i : ℕ) = 1 →
      (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) i = x 1 := by
    intro i hi; have h1 : i = 1 := Fin.ext hi
    subst h1; rfl
  unfold upLim
  rw [dif_pos hlt]
  exact key _ hw

theorem eval_upSub (Q : MvPolynomial (Vertex 4) K) (p : Fin 9 → K) (j : Fin 5) (v : Vertex 4) :
    eval p (upSub j v) = upLim Q (xOf Q p) (ζOf p) j v := by
  have hle := Cube.CountingCompletion.weight_le v
  have hw := wt_ins_true_mn j v
  unfold upSub
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · rw [if_pos h, eval_X, upLim_weight_zero Q _ _ j v h]; rfl
  · rw [if_neg (by omega), if_pos h, eval_X, upLim_weight_one Q _ _ j v h]; rfl
  · rw [if_neg (by omega), if_neg (by omega), if_pos h, eval_X, upLim_weight_two Q _ _ j v h]; rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h, eval_X]
    unfold upLim
    rw [dif_neg (by omega), if_pos (by omega)]
    rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero]
    unfold upLim
    rw [dif_neg (by omega), if_neg (by omega)]

private theorem lagW3_of_weight_three_mn (v : Vertex 4) (h : Cube.weight v = 3) :
    ∃ n : Fin 4, v = lagW3 n ∧ (missCoord (Fin.insertNth 0 true v : Vertex 5) : ℕ) = n.val + 1 := by
  revert v; decide

/-- Every point of the collapsed profile is, off the top, the limit point of upper face `0` for
some parameters. -/
theorem exists_param (P : Vertex 4 → K) (q r : K) (h1 : ∀ v, Cube.weight v = 1 → P v = q)
    (h2 : ∀ v, Cube.weight v = 2 → P v = r) :
    ∃ p : Fin 9 → K, (fun v ↦ eval p (upSub 0 v)) = update P top4V 0 := by
  refine ⟨fun i ↦ if i.val = 0 then P bot4V else if i.val = 1 then q else if i.val = 2 then r
    else if hi : 5 ≤ i.val then P (lagW3 ⟨i.val - 5, by omega⟩) else 0, ?_⟩
  funext v
  have hle := Cube.CountingCompletion.weight_le v
  unfold upSub
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have hb : v = bot4V := by revert v; decide
    subst hb
    rw [if_pos h, eval_X, update_of_ne (by decide)]
    rfl
  · have hvt : v ≠ top4V := fun ht ↦ by rw [ht] at h; exact absurd h (by decide)
    rw [if_neg (by omega), if_pos h, eval_X, update_of_ne hvt, h1 v h]
    rfl
  · have hvt : v ≠ top4V := fun ht ↦ by rw [ht] at h; exact absurd h (by decide)
    rw [if_neg (by omega), if_neg (by omega), if_pos h, eval_X, update_of_ne hvt, h2 v h]
    rfl
  · have hvt : v ≠ top4V := fun ht ↦ by rw [ht] at h; exact absurd h (by decide)
    obtain ⟨n, hn, hm⟩ := lagW3_of_weight_three_mn v h
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h, eval_X,
      update_of_ne hvt]
    have hidx : ((eIdx (missCoord (Fin.insertNth 0 true v : Vertex 5))) : ℕ) = n.val + 5 := by
      simp only [eIdx]; omega
    simp only [hidx, show n.val + 5 ≠ 0 by omega, show n.val + 5 ≠ 1 by omega,
      show n.val + 5 ≠ 2 by omega, if_false, dif_pos (show 5 ≤ n.val + 5 by omega)]
    rw [show lagW3 (⟨n.val + 5 - 5, by omega⟩ : Fin 4) = lagW3 n from
      congrArg lagW3 (Fin.ext (by simp))]
    rw [← hn]
  · have ht : v = top4V := (weight_eq_four_iff v).mp h
    subst ht
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero,
      update_self]

/-! ### Theorem 3: `Q(·, top = c)` vanishes -/

private theorem vec3_mn (p : Fin 9 → K) :
    (fun i : Fin 3 ↦ p ⟨i.val, by omega⟩) = ![p 0, p 1, p 2] := by
  funext i; fin_cases i <;> rfl

private theorem vec3s_mn (p : Fin 9 → K) :
    (fun i : Fin 3 ↦ p ⟨i.val + 1, by omega⟩) = ![p 1, p 2, p 3] := by
  funext i; fin_cases i <;> rfl

private theorem eval_allDegA_mn (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * x₀ + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

/-- **Theorem 3 of the S2T dossier (no weight-1 pole line).** In case (T) with a constant layered
top solve `c` (`β = −c α`), the weight-1 fact at every generic pole point, and one generic pole
point that is not in case (G) and has no weight-1 pole line, `Q(·, top = c) = 0`. -/
theorem topAt_eq_zero_of_caseT [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    (hW1 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0 → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ (singV n) -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0)
    (c : K) (hc : ∀ u : Fin 3 → K, eval u (allDegBeta Q) = -c * eval u (allDegAlpha Q))
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂) (v₂ : Vertex 4)
    (hv₂ : Cube.weight v₂ = 2)
    (hg : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hδ : ∀ n : Fin 4, layeredGradA Q x₀ x₁ x₂ x₃ (singV n) ≠ 0) :
    topAt c Q = 0 := by
  classical
  -- the chart condition (no pole line, not case (G))
  set M₂ : MvPolynomial (Fin 4) K :=
    (∏ n : Fin 4, layeredGradAPoly Q (singV n)) *
      (layeredGradAPoly Q bot4V * layeredGradBPoly Q v₂ -
        layeredGradBPoly Q bot4V * layeredGradAPoly Q v₂) with hM₂
  have hevM₂ : ∀ y₀ y₁ y₂ y₃ : K, eval ![y₀, y₁, y₂, y₃] M₂ =
      (∏ n : Fin 4, layeredGradA Q y₀ y₁ y₂ y₃ (singV n)) *
        (layeredGradA Q y₀ y₁ y₂ y₃ bot4V * layeredGradB Q y₀ y₁ y₂ y₃ v₂ -
          layeredGradB Q y₀ y₁ y₂ y₃ bot4V * layeredGradA Q y₀ y₁ y₂ y₃ v₂) := by
    intro y₀ y₁ y₂ y₃
    simp only [hM₂, map_mul, map_sub, map_prod, eval_layeredGradAPoly, eval_layeredGradBPoly]
  have hne : eval ![x₀, x₁, x₂, x₃] M₂ ≠ 0 := by
    rw [hevM₂]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun n _ ↦ hδ n) hg
  obtain ⟨G₂, hG₂, hchart⟩ := exists_genericPole_chart M₂ hgen hne
  -- the polynomial conditions on the 9 parameters
  set H₂ : MvPolynomial (Fin 9) K :=
    rename (fun i : Fin 3 ↦ (⟨i.val, by omega⟩ : Fin 9)) (allDegAlpha Q) with hH₂def
  set B₂ : MvPolynomial (Fin 9) K :=
    rename (fun i : Fin 3 ↦ (⟨i.val, by omega⟩ : Fin 9)) (allDegBeta Q) with hB₂def
  set H₆ : MvPolynomial (Fin 9) K :=
    rename (fun i : Fin 3 ↦ (⟨i.val + 1, by omega⟩ : Fin 9)) (allDegAlpha Q) with hH₆def
  set H₇ : Fin 5 → MvPolynomial (Fin 9) K := fun m ↦ X (eIdx m) * H₂ + B₂ with hH₇def
  set Hr : Fin 5 → MvPolynomial (Fin 9) K :=
    fun j ↦ aeval (upSub j) (pderiv top4V Q) with hHrdef
  set G₂' : MvPolynomial (Fin 9) K :=
    rename (fun i : Fin 4 ↦ (⟨i.val, by omega⟩ : Fin 9)) G₂ with hG₂'def
  have evH₂ : ∀ p : Fin 9 → K, eval p H₂ = eval ![p 0, p 1, p 2] (allDegAlpha Q) := by
    intro p; rw [hH₂def, eval_rename, ← vec3_mn p]; rfl
  have evB₂ : ∀ p : Fin 9 → K, eval p B₂ = eval ![p 0, p 1, p 2] (allDegBeta Q) := by
    intro p; rw [hB₂def, eval_rename, ← vec3_mn p]; rfl
  have evH₆ : ∀ p : Fin 9 → K, eval p H₆ = eval ![p 1, p 2, p 3] (allDegAlpha Q) := by
    intro p; rw [hH₆def, eval_rename, ← vec3s_mn p]; rfl
  have evHr : ∀ (p : Fin 9 → K) (j : Fin 5),
      eval p (Hr j) = eval (upLim Q (xOf Q p) (ζOf p) j) (pderiv top4V Q) := by
    intro p j
    rw [hHrdef, eval_aeval_eq]
    exact congrArg (fun g ↦ eval g (pderiv top4V Q)) (funext fun v ↦ eval_upSub Q p j v)
  have evG₂' : ∀ p : Fin 9 → K, eval p G₂' = eval (pc p) G₂ := by
    intro p; rw [hG₂'def, eval_rename]; rfl
  -- nonvanishing of the conditions
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → K, eval y (allDegAlpha Q) ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hα (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
  have hy3 : (![y 0, y 1, y 2] : Fin 3 → K) = y := by funext i; fin_cases i <;> rfl
  set py : Fin 9 → K := fun i ↦ if h : i.val < 3 then y ⟨i.val, h⟩ else
    (1 - eval y (allDegBeta Q)) / eval y (allDegAlpha Q) with hpy
  have hpy3 : (![py 0, py 1, py 2] : Fin 3 → K) = y := by
    funext i; fin_cases i <;> simp [hpy]
  have hH₂ : H₂ ≠ 0 := by
    intro h0; have h := congrArg (MvPolynomial.eval py) h0
    rw [evH₂, map_zero, hpy3] at h; exact hy h
  have hH₇ : ∀ m, H₇ m ≠ 0 := by
    intro m h0; have h := congrArg (MvPolynomial.eval py) h0
    have hpm : py (eIdx m) = (1 - eval y (allDegBeta Q)) / eval y (allDegAlpha Q) :=
      dif_neg (by simp only [eIdx]; omega)
    simp only [hH₇def, map_add, map_mul, eval_X, evH₂, evB₂, hpy3, hpm, map_zero] at h
    field_simp at h
    simp at h
  have hH₆ : H₆ ≠ 0 := by
    intro h0
    set p6 : Fin 9 → K := fun i ↦ if h : 1 ≤ i.val ∧ i.val < 4 then y ⟨i.val - 1, by omega⟩
      else 0 with hp6
    have h := congrArg (MvPolynomial.eval p6) h0
    have e : (![p6 1, p6 2, p6 3] : Fin 3 → K) = y := by
      funext i; fin_cases i <;> simp [hp6]
    rw [evH₆, map_zero, e] at h; exact hy h
  set z : Fin 4 → K := ![(1 - eval y (allDegGamma Q)) / eval y (allDegAlpha Q), y 0, y 1, y 2]
    with hzdef
  have hz : eval z (allDegA Q) ≠ 0 := by
    rw [hzdef, eval_allDegA_mn, hy3]
    field_simp
    simp
  have hHr : ∀ j, Hr j ≠ 0 := by
    intro j h0
    set pz : Fin 9 → K := fun i ↦ if i.val = 0 then z 0 else if i.val = 1 then z 1 else
      if i.val = 2 then z 2 else z 3 with hpz
    have h := congrArg (MvPolynomial.eval pz) h0
    have hζz : ζOf pz = fun _ ↦ z 3 := by
      funext m; simp only [ζOf, hpz, eIdx]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [evHr, hζz, upLim_const, map_zero] at h
    have e : (![xOf Q pz 1, xOf Q pz 2, xOf Q pz 3, z 3] : Fin 4 → K) = z := by
      funext i; fin_cases i <;> simp [xOf, hpz]
    rw [e] at h
    have h' := eval_poleZ_pderiv_top hMA (z 0) (z 1) (z 2) (z 3)
    have ez : (![z 0, z 1, z 2, z 3] : Fin 4 → K) = z := by funext i; fin_cases i <;> rfl
    rw [ez, h] at h'
    exact hz h'.symm
  have hG₂' : G₂' ≠ 0 := by
    intro h0
    obtain ⟨p4, hp4⟩ : ∃ p4 : Fin 4 → K, eval p4 G₂ ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hG₂ (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
    set p : Fin 9 → K := fun i ↦ if h : i.val < 4 then p4 ⟨i.val, h⟩ else 0 with hpdef
    have e : pc p = p4 := by funext i; simp [pc, hpdef]
    have h := congrArg (MvPolynomial.eval p) h0
    rw [evG₂', e, map_zero] at h; exact hp4 h
  set Gt : MvPolynomial (Fin 9) K := G₂' * H₂ * H₆ * (∏ m, H₇ m) * (∏ j, Hr j) with hGtdef
  have hGt : Gt ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG₂' hH₂) hH₆)
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hH₇ m)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hHr j)
  -- the induction step at a good parameter
  have hgood : ∀ k : ℕ, (∀ (P : Vertex 4 → K) (q r : K), (∀ v, Cube.weight v = 1 → P v = q) →
      (∀ v, Cube.weight v = 2 → P v = r) →
        ∀ m < k, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0) →
      ∀ p : Fin 9 → K, eval p Gt ≠ 0 →
        homogPartBT k (shiftPolyBT (fun v ↦ eval p (upSub 0 v)) (topAt c Q)) = 0 := by
    intro k ih p hp
    simp only [hGtdef, map_mul, map_prod] at hp
    have hpr := right_ne_zero_of_mul hp
    have hp7 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
    have hp6 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
    have hp2 := right_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp)))
    have hpG := left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp)))
    have hP0 : (fun v ↦ eval p (upSub 0 v)) = upLim Q (xOf Q p) (ζOf p) 0 :=
      funext (eval_upSub Q p 0)
    rw [hP0]
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      apply homogPart_zero_shift_eq_zero
      have hα6 : eval ![p 1, p 2, p 3] (allDegAlpha Q) ≠ 0 := by rwa [evH₆] at hp6
      have hcv : -eval ![p 1, p 2, p 3] (allDegBeta Q) / eval ![p 1, p 2, p 3] (allDegAlpha Q) =
          c := by rw [hc]; field_simp
      have h := topAt_eq_zero_of_topPropAt hMA hΔ (fun b ↦ hT b (p 1) (p 2)) hα6
        (upLim Q (xOf Q p) (ζOf p) 0) (fun v hv ↦ upLim_weight_one Q _ _ 0 v hv)
        (fun v hv ↦ upLim_weight_two Q _ _ 0 v hv)
      rwa [hcv] at h
    -- the blow-up at the generic pole point of the parameters
    obtain ⟨hαp, hMp⟩ := hchart (pc p) (by rwa [evG₂'] at hpG)
    have hgp : GenericPoleTriple Q (genericPoleX0 Q (pc p)) (p 0) (p 1) :=
      genericPoleTriple_genericPoleX0 Q (pc p) hαp
    set z₀ := genericPoleX0 Q (pc p) with hz₀
    change eval ![z₀, p 0, p 1, p 2] M₂ ≠ 0 at hMp
    rw [hevM₂] at hMp
    have hδp : ∀ n : Fin 4, layeredGradA Q z₀ (p 0) (p 1) (p 2) (singV n) ≠ 0 := fun n ↦
      (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hMp)) n (Finset.mem_univ _)
    have hgp' := right_ne_zero_of_mul hMp
    obtain ⟨hDAe, hDBe⟩ := layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgp (p 2)
    set DAb := layeredGradA Q z₀ (p 0) (p 1) (p 2) bot4V with hDAb
    set DBb := layeredGradB Q z₀ (p 0) (p 1) (p 2) bot4V with hDBb
    have hDA : DAb ≠ 0 := by rw [hDAe]; rwa [evH₂] at hp2
    set x : Fin 4 → K := xOf Q p with hxdef
    have hx : x = ![z₀, p 0, p 1, p 2] := rfl
    set f : K := -DBb / DAb with hfdef
    obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgp (p 2)
    have hA0 : eval (poleZ x) (pderiv top4V Q) = 0 := by
      rw [hx, eval_poleZ_pderiv_top hMA]; exact hA0'
    have hB0 : eval (poleZ x) (killVarBT top4V Q) = 0 := by
      rw [hx, eval_poleZ_killVar hMA]; exact hB0'
    have hbt : (bot4V : Vertex 4) ≠ top4V := by decide
    have hst : ∀ n : Fin 4, singV n ≠ top4V := by decide
    have hv₂t : v₂ ≠ top4V := fun h ↦ by rw [h] at hv₂; exact absurd hv₂ (by decide)
    have hα' : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0 := by
      rw [hx, eval_poleZ_layeredGradA]; exact hDA
    have hδ' : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) ≠ 0 := by
      intro n; rw [hx, eval_poleZ_layeredGradA]; exact hδp n
    have hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
        -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
      rw [hx, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ hbt, ← hDAb, ← hDBb,
        hfdef]
      field_simp
    have hE1' : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (killVarBT top4V Q)) =
        -f * eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) := by
      intro n
      rw [hx, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (hst n), hfdef]
      have h := hW1 z₀ (p 0) (p 1) (p 2) hgp hDA n
      rw [← hDAb, ← hDBb] at h
      field_simp
      linear_combination h
    have hg'' : eval (poleZ x) (pderiv v₂ (killVarBT top4V Q)) +
        f * eval (poleZ x) (pderiv v₂ (pderiv top4V Q)) ≠ 0 := by
      rw [hx, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ hv₂t]
      intro h
      apply hgp'
      have key : DAb * (layeredGradB Q z₀ (p 0) (p 1) (p 2) v₂ +
          f * layeredGradA Q z₀ (p 0) (p 1) (p 2) v₂) =
          DAb * layeredGradB Q z₀ (p 0) (p 1) (p 2) v₂ -
            DBb * layeredGradA Q z₀ (p 0) (p 1) (p 2) v₂ := by
        rw [hfdef]; field_simp; ring
      rw [← key, h, mul_zero]
    have hζ : ∀ m, ζOf p m ≠ f := by
      intro m h
      have h7 := hp7
      rw [Finset.prod_ne_zero_iff] at h7
      have h7m := h7 m (Finset.mem_univ _)
      simp only [hH₇def, map_add, map_mul, eval_X, evH₂, evB₂] at h7m
      apply h7m
      rw [← hDAe, ← hDBe]
      have hm : p (eIdx m) = f := h
      rw [hm, hfdef]
      field_simp
      ring
    obtain ⟨η, hN, hlimη⟩ := exists_eta Q x f (ζOf p) hα' hδ' hEb hE1' hζ v₂ hv₂ hg''
    have hlim : poleLim Q x η = ζOf p := funext hlimη
    have hreg : ∀ j : Fin 5, tSlope Q x η j ≠ 0 := by
      intro j
      unfold tSlope
      rw [hlim, ← evHr p j]
      exact (Finset.prod_ne_zero_iff.mp hpr) j (Finset.mem_univ _)
    have h := homogPart_upLim_eq_zero hMA hcross x hA0 hB0 f hα' hδ' hEb hE1' c k hk
      (fun P h1 h2 ↦ ih P (x 2) (x 3) h1 h2) η hN (fun m ↦ by rw [hlim]; exact hζ m) hreg 0
    rwa [hlim] at h
  -- the induction on the order
  have hOrd : ∀ k : ℕ, ∀ (P : Vertex 4 → K) (q r : K), (∀ v, Cube.weight v = 1 → P v = q) →
      (∀ v, Cube.weight v = 2 → P v = r) →
        ∀ m < k, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0 := by
    intro k
    induction k with
    | zero => intro P q r _ _ m hm; omega
    | succ k ih =>
      intro P q r h1 h2 m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact ih P q r h1 h2 m hlt
      · subst heq
        obtain ⟨p, hpP⟩ := exists_param P q r h1 h2
        rw [← shiftPolyBT_topAt_update_top hMA c P 0, ← hpP]
        exact homogPart_shift_eq_zero_of_dense _ _ (upSub 0) Gt hGt (hgood m ih) p
  -- all orders at the origin
  have hall : ∀ m, homogPartBT m (shiftPolyBT (0 : Vertex 4 → K) (topAt c Q)) = 0 :=
    fun m ↦ hOrd (m + 1) 0 0 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) m (by omega)
  by_contra hne0
  obtain ⟨d, hd⟩ := exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero 0 hne0)
  exact hd (hall d)

/-- **Corollary 4.2 of the S2T dossier.** Let `Q` be an all-degree candidate with `α ≠ 0`,
`Δ = 0`, `W₀(Q) = W₀(REV Q) = 0`, in case (T). Assume the weight-1 fact of L7h §3 at every
generic pole point. Then at no generic pole point is `Q` outside case (G) without a weight-1 pole
line: the weight-2 part of `DA bot · DB − DB bot · DA` vanishes, or some `DA (singV n)` vanishes. -/
theorem false_of_caseT_of_g2_ne_zero_of_noPoleLine_of_weight1 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    (hW1 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0 → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ (singV n) -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂) (v₂ : Vertex 4)
    (hv₂ : Cube.weight v₂ = 2)
    (hg : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hδ : ∀ n : Fin 4, layeredGradA Q x₀ x₁ x₂ x₃ (singV n) ≠ 0) : False := by
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  have hW2 := wronskian2_eq_zero_of_topPropAt hMA hT
  have hW1' := wronskian1_eq_zero_of_caseT hMA hcross hα hΔ hW0R hT hW1 hgen v₂ hv₂ hg hδ
  obtain ⟨c, hβ⟩ := const_phi_of_all_wronskians_zero hα hW0 hW1' hW2
  have hc : ∀ u : Fin 3 → K, eval u (allDegBeta Q) = -c * eval u (allDegAlpha Q) := by
    intro u; rw [hβ]; simp
  have hFc := topAt_eq_zero_of_caseT hMA hcross hα hΔ hW0R hT hW1 c hc hgen v₂ hv₂ hg hδ
  have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hkill : killVarBT top4V Q = -(C c * pderiv top4V Q) := by
    unfold topAt at hFc; linear_combination hFc
  have hQ : Q = (X top4V - C c) * pderiv top4V Q := by
    calc Q = killVarBT top4V Q + X top4V * pderiv top4V Q := hdec
      _ = (X top4V - C c) * pderiv top4V Q := by rw [hkill]; ring
  rcases hC.irreducible.isUnit_or_isUnit hQ with hu | hu
  · obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h := congrArg (MvPolynomial.eval (fun _ ↦ c)) hw
    simp at h
  · obtain ⟨r, -, hr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hu
    have hdeg0 : Q.degreeOf bot4V = 0 := by
      rw [hQ, hr]
      have h1 := degreeOf_mul_le bot4V (X top4V - C c : MvPolynomial (Vertex 4) K) (C r)
      have h2 := degreeOf_sub_le bot4V (X top4V : MvPolynomial (Vertex 4) K) (C c)
      have h3 : (X top4V : MvPolynomial (Vertex 4) K).degreeOf bot4V = 0 :=
        MvPolynomial.degreeOf_X_of_ne (by decide)
      rw [h3, degreeOf_C] at h2
      rw [degreeOf_C] at h1
      omega
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport bot4V)) hdeg0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
