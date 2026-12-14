module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1

/-!
# World II, Subcase S2, `FlatPropBotPoleVanishRevN1`: Complete Upper-Gradient Collapse (`World2S2FlatBotRevN1GradY`)

Builds directly on `World2S2FlatBotRevN1` (`eval_revPoleProf_pderiv_bit_true_eq_zero_of_revN1`) to
prove that inside `HypWorldIIS2FifthFlatPropBotPoleVanishRevN1`, for `R := complementPoly Q` with
`N(R) = {n₀}`:

1. **Lower-Face Gradient Support (`eval_splitProfX_pderiv_eq_zero_of_revN1`):**
   At every split-regular `x` with `∂_{lagW3 n₀} R (splitProfY R x) ≠ 0`, `∂_v R (splitProfX R x) = 0`
   for all 11 vertices `v ≠ top4V` with `Cube.weight v ≤ 1 ∨ v n₀ = true` (leaving at most the 4
   vertices `{v | Cube.weight v ≥ 2 ∧ v n₀ = false}`).
2. **Complete Upper-Gradient Collapse (`clearedGradY_eq_zero_of_ne_lagW3_of_revN1`):**
   Using explicit single-vertex perturbations `η = Pi.single S 1` at `revPoleBase (x 0) (fun _ ↦ x 1) (x 2) (x 3)`
   (all 44 `(n₀, w)` pairs verified by `decide`), **every** partial derivative of `R` at `splitProfY R x`
   of weight `≤ 2` vanishes identically:
   `∀ w : Vertex 4, w ≠ top4V → w ≠ lagW3 n₀ → clearedGradY (complementPoly Q) w = 0`.
   Thus ALL 14 non-top partial derivatives of `R` at `splitProfY R x` vanish except `w = lagW3 n₀`!
3. **Wronskian & Pure-Lag Defect Order-2 Consequences (`wronskian1_rev_eq_zero_and_wronskian2_rev_ne_zero_of_revN1`,
   `homogPartBT_zero_one_defY_eq_zero_of_revN1`):**
   - `wronskian1 R = 0`, `wronskian2 R ≠ 0`, `clearedGradX R (lagW3 n₀) ≠ 0`, and
     `∀ n ≠ n₀, clearedGradX R (lagW3 n) = 0`.
   - At `Y := oneStepProfY R x 0`, the pure-lag defect `defY R Y (lagW3 n₀)` vanishes to order
     `≥ 2` (`homogPartBT 0 = 0` and `homogPartBT 1 = 0`).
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

/-! ### 1. Combinatorial Witnesses & Helpers -/

private theorem eq_bot4V_of_wt0_gy (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_wt4_gy (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem singV_singVIdx_gy (v : Vertex 4) (h : Cube.weight v = 1) : singV (singVIdx v) = v := by
  revert v h; decide

private theorem eq_lagW3_of_wt3_gy (v : Vertex 4) (h : Cube.weight v = 3) : lagW3 (lagW3Idx v) = v := by
  revert v h; decide

private theorem lagW3_ne_top4V_gy (q : Fin 4) : lagW3 q ≠ top4V := by
  revert q; decide

private theorem wt_ins_true_le2_gy (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by
  revert k v hv; decide

private theorem wt_ins_true_lagW3_gy (k : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth k true (lagW3 q) : Vertex 5) = 4 := by
  revert k q; decide

private theorem missCoord_ins_true_lagW3_gy (k : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 q) : Vertex 5) = k.succAbove q := by
  revert k q; decide

private theorem wt_rem_ne_top_of_wt_le3_gy (m : Fin 5) (S : Vertex 5) (hS : Cube.weight S ≤ 3) :
    Fin.removeNth m S ≠ top4V := by
  revert m S hS; decide

/-- All 44 `(n₀, w)` pairs (`n₀ : Fin 4`, `Cube.weight w ≤ 2`) admit a single weight `≤ 3` 5-cube
vertex `S` and faces `k_hit, k_zero : Fin 5` such that:
- `S k_hit = true` and `Fin.removeNth k_hit S = w` (hitting `w` directly on `U_{k_hit}`),
- `S k_zero = false` (zero direct contribution on `U_{k_zero}`), and
- for BOTH `k ∈ {k_hit, k_zero}`, the indirect `lagW3 n₀` lower face `m = k.succAbove n₀` either
  has `S m = true` (zero perturbation on `L_m`) or lands at a vertex `u = Fin.removeNth m S` with
  `Cube.weight u ≤ 1 ∨ u n₀ = true` (where `∂_u R (splitProfX R x) = 0`)! -/
private theorem exists_revN1_gradY_witness (n₀ : Fin 4) (w : Vertex 4) (hw : Cube.weight w ≤ 2) :
    ∃ (S : Vertex 5) (k_hit k_zero : Fin 5),
      Cube.weight S ≤ 3 ∧
      S k_hit = true ∧ Fin.removeNth k_hit S = w ∧
      S k_zero = false ∧
      (S (k_hit.succAbove n₀) = true ∨
        Cube.weight (Fin.removeNth (k_hit.succAbove n₀) S) ≤ 1 ∨
        Fin.removeNth (k_hit.succAbove n₀) S n₀ = true) ∧
      (S (k_zero.succAbove n₀) = true ∨
        Cube.weight (Fin.removeNth (k_zero.succAbove n₀) S) ≤ 1 ∨
        Fin.removeNth (k_zero.succAbove n₀) S n₀ = true) := by
  revert n₀ w hw; decide

private theorem splitProfX_eq_revPoleProf_gy (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    splitProfX P x = revPoleProf (x 0) (fun _ ↦ x 1) (x 2) (x 3) (x4Val P x) := by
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

private theorem lower4_layB_eq_revPoleProf0 (x : Fin 4 → K) (m : Fin 5) :
    lower4 (layB (x 0) (x 1) (x 2) (x 3)) m = revPoleProf (x 0) (fun _ ↦ x 1) (x 2) (x 3) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw4 : Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by revert m; decide
    simp [lower4, ext0, hw4, revPoleProf, show Cube.weight top4V = 4 by decide]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    have h4 : Cube.weight v ≠ 4 := fun h ↦ hv (eq_top4V_of_wt4_gy v h)
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [topProfile, revPoleProf, h]

private theorem upLimB_layB_eq_update_splitProfY (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 5) :
    update (upLimB (layB (x 0) (x 1) (x 2) (x 3)) (fun _ ↦ x4Val P x) k) top4V (x5Val P x) =
      splitProfY P x := by
  rw [splitProfY_eq_weightFin5]
  funext v
  by_cases hv : v = top4V
  · subst hv; simp [show weightFin5 top4V = 4 by decide]
  · rw [update_of_ne hv]
    unfold upLimB layB w3PerturbInit
    have hweq : Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by revert k v; decide
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    have h4 : Cube.weight v ≠ 4 := fun h ↦ hv (eq_top4V_of_wt4_gy v h)
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h | h | h | h
    · have hwf : weightFin5 v = 0 := Fin.ext h; rw [dite_eq_left (by omega), hwf]; simp [hweq, h]
    · have hwf : weightFin5 v = 1 := Fin.ext h; rw [dite_eq_left (by omega), hwf]; simp [hweq, h]
    · have hwf : weightFin5 v = 2 := Fin.ext h; rw [dite_eq_left (by omega), hwf]; simp [hweq, h]
    · have hwf : weightFin5 v = 3 := Fin.ext h; rw [dite_eq_right (by omega), ite_eq_left (by omega), hwf]; simp

private theorem upLimB_layB_top4V_gy (x : Fin 4 → K) (c : K) (k : Fin 5) :
    upLimB (layB (x 0) (x 1) (x 2) (x 3)) (fun _ ↦ c) k top4V = 0 := by
  unfold upLimB
  have h5 : Cube.weight (Fin.insertNth k true top4V : Vertex 5) = 5 := by revert k; decide
  rw [dite_eq_right (by omega), ite_eq_right (by omega)]

private theorem eval_pderiv_topAt_eq_eval_update_gy {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {U : Vertex 4 → K} (c : K) {v : Vertex 4} (hv : v ≠ top4V) :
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
      eval (update U top4V c) F = eval U F :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF (fun w hw ↦ update_of_ne hw c U)
  rw [hagree _ (degreeOf_killVarBT_self top4V _),
    hagree _ (degreeOf_pderiv_self_eq_zero_bt hdeg)]

private theorem lowEta_single_of_true_gy {S : Vertex 5} {m : Fin 5} (hm : S m = true) :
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

private theorem lowEta_single_of_false_gy {S : Vertex 5} {m : Fin 5} (hm : S m = false)
    (hS : Cube.weight S ≤ 3) :
    lowEta (Pi.single S (1 : K)) m = Pi.single (Fin.removeNth m S) (1 : K) := by
  have hne_top : Fin.removeNth m S ≠ top4V := wt_rem_ne_top_of_wt_le3_gy m S hS
  have hins : Fin.insertNth m false (Fin.removeNth m S) = S := by
    funext i
    refine Fin.succAboveCases m ?_ ?_ i
    · simp [hm]
    · intro r; simp [Fin.removeNth]
  funext w
  unfold lowEta
  by_cases hw : w = top4V
  · rw [ite_eq_left hw, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (hw ▸ hne_top.symm)]
  · rw [ite_eq_right hw]
    by_cases hwr : w = Fin.removeNth m S
    · subst hwr; rw [hins]; simp
    · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hwr]
      refine Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) ?_ (1 : K)
      intro heq
      have hrem := congrArg (Fin.removeNth m) heq
      simp only [Fin.removeNth_insertNth] at hrem
      exact hwr hrem

private theorem tauUp_single_le2_gy {P : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Vertex 5} {k : Fin 5} {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    tauUp P b (Pi.single S (1 : K)) k v =
      if S k = true ∧ Fin.removeNth k S = v then 1 else 0 := by
  have hlt := wt_ins_true_le2_gy k v hv
  unfold tauUp
  rw [ite_eq_left hlt]
  by_cases hcond : S k = true ∧ Fin.removeNth k S = v
  · rw [ite_eq_left hcond]
    have heq : Fin.insertNth k true v = S := by
      rw [← hcond.2]
      funext i
      refine Fin.succAboveCases k ?_ ?_ i
      · simp [hcond.1]
      · intro r; simp [Fin.removeNth]
    rw [heq]; simp
  · rw [ite_eq_right hcond]
    refine Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) ?_ (1 : K)
    intro heq
    apply hcond
    constructor
    · have := congrFun heq k; simpa using this.symm
    · have := congrArg (Fin.removeNth k) heq; simpa using this.symm

/-! ### 2. Lower-Face & Complete Upper-Gradient Vanishing inside `FlatPropBotPoleVanishRevN1` -/

/-- Inside `FlatPropBotPoleVanishRevN1`, all 11 non-top vertices `v` with
`Cube.weight v ≤ 1 ∨ v n₀ = true` satisfy `eval (splitProfX R x) (pderiv v R) = 0`. -/
theorem eval_splitProfX_pderiv_eq_zero_of_revN1 [IsAlgClosed K] [CharZero K]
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
    {v : Vertex 4} (hvtop : v ≠ top4V) (hv : Cube.weight v ≤ 1 ∨ v n₀ = true) :
    eval (splitProfX (complementPoly Q) x) (pderiv v (complementPoly Q)) = 0 := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
  rw [splitProfX_eq_revPoleProf_gy]
  rcases hv with hle1 | htrue
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [eq_bot4V_of_wt0_gy v h0]
      exact eval_revPoleProf_pderiv_bot4V_eq_zero hMA hvan hsr.1 (x 0) (fun _ ↦ x 1)
    · rw [← singV_singVIdx_gy v h1]
      exact eval_revPoleProf_pderiv_singV_eq_zero hMA hvan hsr.1 (x 0) (fun _ ↦ x 1) (singVIdx v)
  · exact eval_revPoleProf_pderiv_bit_true_eq_zero_of_revN1 hQ hΔ hW0R hvan hregR hother hsr hgn0
      (x 0) (fun _ ↦ x 1) v htrue hvtop

/-- **Pointwise Upper-Gradient Vanishing (`weight w ≤ 2`):** inside `FlatPropBotPoleVanishRevN1`,
for every split-regular `x` with `∂_{lagW3 n₀} R (splitProfY R x) ≠ 0` and every `w : Vertex 4`
with `Cube.weight w ≤ 2`, `eval (splitProfY R x) (pderiv w R) = 0`! -/
theorem eval_splitProfY_pderiv_le_two_eq_zero_of_revN1 [IsAlgClosed K] [CharZero K]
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
    {w : Vertex 4} (hw : Cube.weight w ≤ 2) :
    eval (splitProfY (complementPoly Q) x) (pderiv w (complementPoly Q)) = 0 := by
  let R := complementPoly Q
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
  obtain ⟨S, k_hit, k_zero, hSwt, hS_hit, hrem_hit, hS_zero, hind_hit, hind_zero⟩ :=
    exists_revN1_gradY_witness n₀ w hw
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set φ := x4Val R x
  set φ₂ := x5Val R x
  have hlow_upd (m : Fin 5) : update (lower4 b m) top4V φ = splitProfX R x := by
    rw [lower4_layB_eq_revPoleProf0, splitProfX_eq_revPoleProf_gy]
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [revPoleProf, show Cube.weight top4V = 4 by decide]; rfl
    · rw [update_of_ne hv]
      have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (by revert v h4; decide)
      have hle := Cube.CountingCompletion.weight_le v
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hcases with h | h | h | h <;> simp [revPoleProf, h]
  have hreg_b : ∀ m : Fin 5, eval (lower4 b m) (pderiv top4V R) ≠ 0 := fun m ↦ by
    have hagree : eval (lower4 b m) (pderiv top4V R) = eval (splitProfX R x) (pderiv top4V R) := by
      rw [← hlow_upd m]
      exact (eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
        (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)) (fun u hu ↦ by simp [update_of_ne hu])).symm
    rw [hagree, eval_pderiv_top4V_splitProfX hMAR x]
    exact hsr.2.2.1
  have hlow_val : lowVal R b = fun _ ↦ φ := by
    funext m
    unfold lowVal
    have hR0 : eval (splitProfX R x) R = 0 := eval_splitProfX_eq_zero hMAR hΔR hsr.1
    rw [← hlow_upd m] at hR0
    have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMAR top4V)
    have hev := congrArg (MvPolynomial.eval (update (lower4 b m) top4V φ)) hdecomp
    rw [hR0, map_add, map_mul, eval_X, update_self] at hev
    have hagree (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
        eval (update (lower4 b m) top4V φ) F = eval (lower4 b m) F :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF (fun u hu ↦ by simp [update_of_ne hu])
    rw [hagree _ (degreeOf_killVarBT_self top4V R),
      hagree _ (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))] at hev
    rw [div_eq_iff (hreg_b m)]
    linear_combination hev
  have hU_topAt0 (k : Fin 5) : eval (upLimB b (fun _ ↦ φ) k) (topAt φ₂ R) = 0 := by
    have h0 := eval_splitProfY_eq_zero hMAR hΔR hsr.2.1
    rw [← upLimB_layB_eq_update_splitProfY R x k] at h0
    have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMAR top4V)
    have hev := congrArg (MvPolynomial.eval (update (upLimB b (fun _ ↦ φ) k) top4V φ₂)) hdecomp
    rw [h0, map_add, map_mul, eval_X, update_self] at hev
    have hagree (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
        eval (update (upLimB b (fun _ ↦ φ) k) top4V φ₂) F = eval (upLimB b (fun _ ↦ φ) k) F :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF (fun u hu ↦ by simp [update_of_ne hu])
    rw [hagree _ (degreeOf_killVarBT_self top4V R),
      hagree _ (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))] at hev
    unfold topAt
    rw [map_add, map_mul, eval_C]
    exact hev.symm
  have hU_A_ne (k : Fin 5) : eval (upLimB b (fun _ ↦ φ) k) (pderiv top4V R) ≠ 0 := by
    have hagree : eval (upLimB b (fun _ ↦ φ) k) (pderiv top4V R) =
        eval (splitProfY R x) (pderiv top4V R) := by
      rw [← upLimB_layB_eq_update_splitProfY R x k]
      exact (eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
        (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)) (fun u hu ↦ by simp [update_of_ne hu]; rfl)).symm
    rw [hagree, eval_pderiv_top4V_splitProfY hMAR x]
    exact hsr.2.2.2
  let η : Vertex 5 → K := Pi.single S 1
  let f : Fin 5 → Vertex 4 → PowerSeries K :=
    fun k ↦ poleUpSer (offPath b η) (offQA R b η) (offQB R b η) k
  have hf0 (k : Fin 5) : (fun u ↦ PowerSeries.coeff 0 (f k u)) = upLimB b (fun _ ↦ φ) k := by
    have hlim : offLim R b η = fun _ ↦ φ := by
      funext m; unfold offLim
      rw [ite_eq_right (show ¬ offInd R b m from hreg_b m)]
      exact congrFun hlow_val m
    rw [coeff_zero_offUpSer, hlim]
  have hf1 (k : Fin 5) (u : Vertex 4) : PowerSeries.coeff 1 (f k u) = tauUp R b η k u :=
    coeff_one_upSer R b hreg_b η k u
  have hser := off_series_cross hMAR hcrossR b (fun m hm ↦ absurd hm (hreg_b m)) η
    (fun m hm ↦ absurd hm (hreg_b m)) k_hit k_zero
  have hfo := firstOrder_of_series_cross R φ₂ (f k_hit) (f k_zero) hser
    (by rw [hf0]; exact hU_topAt0 k_hit) (by rw [hf0]; exact hU_topAt0 k_zero)
  simp only [hf0, hf1] at hfo
  -- Show the indirect `lagW3 n₀` displacement vanishes on both `k_hit` and `k_zero`!
  have htau_lag_zero (k : Fin 5)
      (hind : S (k.succAbove n₀) = true ∨
        Cube.weight (Fin.removeNth (k.succAbove n₀) S) ≤ 1 ∨
        Fin.removeNth (k.succAbove n₀) S n₀ = true) :
      tauUp R b η k (lagW3 n₀) = 0 := by
    have h4 := wt_ins_true_lagW3_gy k n₀
    unfold tauUp offM offN
    rw [ite_eq_right (by omega), ite_eq_left h4, missCoord_ins_true_lagW3_gy]
    set m := k.succAbove n₀
    rcases hind with htrue | hrem_cond
    · rw [lowEta_single_of_true_gy htrue]; simp
    · by_cases hm : S m = true
      · rw [lowEta_single_of_true_gy hm]; simp
      · have hmf : S m = false := Bool.eq_false_iff.mpr hm
        rw [lowEta_single_of_false_gy hmf hSwt]
        set u := Fin.removeNth m S
        have hu_ne_top : u ≠ top4V := wt_rem_ne_top_of_wt_le3_gy m S hSwt
        have hsum_single (F : MvPolynomial (Vertex 4) K) :
            (∑ q : Vertex 4, eval (lower4 b m) (pderiv q F) *
              (Pi.single u (1 : K) : Vertex 4 → K) q) = eval (lower4 b m) (pderiv u F) := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro q _ hne; rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        rw [hsum_single, hsum_single]
        have hB_eq : eval (lower4 b m) (killVarBT top4V R) =
            -(φ * eval (lower4 b m) (pderiv top4V R)) := by
          have h1 := congrFun hlow_val m
          unfold lowVal at h1
          rw [div_eq_iff (hreg_b m)] at h1
          linear_combination -h1
        have hpd0 : eval (lower4 b m) (pderiv u (killVarBT top4V R)) +
            φ * eval (lower4 b m) (pderiv u (pderiv top4V R)) = 0 := by
          have h1 := eval_pderiv_topAt_eq_eval_update_gy hMAR (U := lower4 b m) φ hu_ne_top
          rw [hlow_upd m] at h1
          have hzero := eval_splitProfX_pderiv_eq_zero_of_revN1 hQ hΔ hW0R hvan hregR hother
            hsr hgn0 hu_ne_top hrem_cond
          rw [hzero] at h1
          unfold topAt at h1
          rw [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
            map_add, map_mul, eval_C] at h1
          exact h1
        rw [hB_eq]
        rw [div_eq_zero_iff]; left
        have : -(eval (lower4 b m) (pderiv u (killVarBT top4V R)) * eval (lower4 b m) (pderiv top4V R) -
            -(φ * eval (lower4 b m) (pderiv top4V R)) * eval (lower4 b m) (pderiv u (pderiv top4V R))) =
            -eval (lower4 b m) (pderiv top4V R) *
              (eval (lower4 b m) (pderiv u (killVarBT top4V R)) +
                φ * eval (lower4 b m) (pderiv u (pderiv top4V R))) := by ring
        rw [this, hpd0, mul_zero]
  -- Evaluate the sum on `k_zero`: every single term vanishes!
  have hsum_zero :
      (∑ u : Vertex 4, eval (upLimB b (fun _ ↦ φ) k_zero) (pderiv u (topAt φ₂ R)) *
        tauUp R b η k_zero u) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hutop : u = top4V
    · subst hutop; rw [tauUp_top, mul_zero]
    · by_cases hu3 : Cube.weight u = 3
      · by_cases hq : lagW3Idx u = n₀
        · rw [← eq_lagW3_of_wt3_gy u hu3, hq, htau_lag_zero k_zero hind_zero, mul_zero]
        · rw [eval_pderiv_topAt_eq_eval_update_gy hMAR φ₂ hutop,
            upLimB_layB_eq_update_splitProfY, ← eq_lagW3_of_wt3_gy u hu3]
          have h0 := (clearedGradY_eq_zero_iff_eval_split hregR (lagW3 (lagW3Idx u))).mp
            (hother (lagW3Idx u) hq) x hsr
          rw [h0, zero_mul]
      · have hle2 : Cube.weight u ≤ 2 := by
          have hle := Cube.CountingCompletion.weight_le u
          have h4 : Cube.weight u ≠ 4 := fun h4 ↦ hutop (eq_top4V_of_wt4_gy u h4)
          omega
        rw [tauUp_single_le2_gy hle2, ite_eq_right (fun h ↦ Bool.noConfusion (hS_zero.symm.trans h.1)),
          mul_zero]
  -- Evaluate the sum on `k_hit`: only `u = w` survives!
  have hsum_hit :
      (∑ u : Vertex 4, eval (upLimB b (fun _ ↦ φ) k_hit) (pderiv u (topAt φ₂ R)) *
        tauUp R b η k_hit u) = eval (splitProfY R x) (pderiv w R) := by
    rw [Finset.sum_eq_single w]
    · have hw_ne_top : w ≠ top4V := fun h ↦ by
        rw [h] at hw; exact absurd hw (by decide)
      rw [eval_pderiv_topAt_eq_eval_update_gy hMAR φ₂ hw_ne_top,
        upLimB_layB_eq_update_splitProfY, tauUp_single_le2_gy hw,
        ite_eq_left ⟨hS_hit, hrem_hit⟩, mul_one]
    · intro u _ hu_ne
      by_cases hutop : u = top4V
      · subst hutop; rw [tauUp_top, mul_zero]
      · by_cases hu3 : Cube.weight u = 3
        · by_cases hq : lagW3Idx u = n₀
          · rw [← eq_lagW3_of_wt3_gy u hu3, hq, htau_lag_zero k_hit hind_hit, mul_zero]
          · rw [eval_pderiv_topAt_eq_eval_update_gy hMAR φ₂ hutop,
              upLimB_layB_eq_update_splitProfY, ← eq_lagW3_of_wt3_gy u hu3]
            have h0 := (clearedGradY_eq_zero_iff_eval_split hregR (lagW3 (lagW3Idx u))).mp
              (hother (lagW3Idx u) hq) x hsr
            rw [h0, zero_mul]
        · have hle2 : Cube.weight u ≤ 2 := by
            have hle := Cube.CountingCompletion.weight_le u
            have h4 : Cube.weight u ≠ 4 := fun h4 ↦ hutop (eq_top4V_of_wt4_gy u h4)
            omega
          rw [tauUp_single_le2_gy hle2,
            ite_eq_right (fun h ↦ hu_ne (h.2.symm.trans hrem_hit)), mul_zero]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  rw [hsum_hit, hsum_zero, zero_mul] at hfo
  exact (mul_eq_zero.mp hfo).resolve_right (hU_A_ne k_zero)

/-- **Global Upper-Gradient Collapse inside `FlatPropBotPoleVanishRevN1`:**
for EVERY non-top vertex `w ≠ lagW3 n₀` (all 14 of 15 non-top vertices!),
`clearedGradY (complementPoly Q) w = 0`! -/
theorem clearedGradY_eq_zero_of_ne_lagW3_of_revN1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    {w : Vertex 4} (hwtop : w ≠ top4V) (hwn₀ : w ≠ lagW3 n₀) :
    clearedGradY (complementPoly Q) w = 0 := by
  by_cases hw3 : Cube.weight w = 3
  · rw [← eq_lagW3_of_wt3_gy w hw3]
    exact hother (lagW3Idx w) (fun h ↦ hwn₀ (by rw [← eq_lagW3_of_wt3_gy w hw3, h]))
  · have hwle2 : Cube.weight w ≤ 2 := by
      have hle := Cube.CountingCompletion.weight_le w
      have h4 : Cube.weight w ≠ 4 := fun h4 ↦ hwtop (eq_top4V_of_wt4_gy w h4)
      omega
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hregR hn₀) fun x hx ↦ ?_
    rw [map_mul, mul_ne_zero_iff] at hx
    have hsr := (eval_splitRegPoly_ne_zero_iff (complementPoly Q) x).mp hx.1
    have hgn0 : eval (splitProfY (complementPoly Q) x) (pderiv (lagW3 n₀) (complementPoly Q)) ≠ 0 := by
      have h1 := hx.2
      rw [eval_clearedGradY (complementPoly Q) (lagW3 n₀) x hsr.1 hsr.2.1] at h1
      exact right_ne_zero_of_mul h1
    rw [eval_clearedGradY (complementPoly Q) w x hsr.1 hsr.2.1,
      eval_splitProfY_pderiv_le_two_eq_zero_of_revN1 hQ hΔ hW0R hvan hregR hother hsr hgn0 hwle2,
      mul_zero]

/-! ### 3. Wronskian Collapse (`W₁(R) = 0`, `W₂(R) ≠ 0`) & Pure-Lag Defect Order ≥ 2 -/

/-- Inside `FlatPropBotPoleVanishRevN1`, `R := complementPoly Q` satisfies `wronskian1 R = 0`,
`wronskian2 R ≠ 0`, `clearedGradX R (lagW3 n₀) ≠ 0`, and `∀ n ≠ n₀, clearedGradX R (lagW3 n) = 0`. -/
theorem wronskian1_zero_and_wronskian2_ne_zero_of_revN1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0) :
    wronskian1 (complementPoly Q) = 0 ∧
    wronskian2 (complementPoly Q) ≠ 0 ∧
    clearedGradX (complementPoly Q) (lagW3 n₀) ≠ 0 ∧
    (∀ n : Fin 4, n ≠ n₀ → clearedGradX (complementPoly Q) (lagW3 n) = 0) := by
  let R := complementPoly Q
  have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hR).1
  have hΔR : allDegDisc R = 0 := by
    unfold allDegDisc at hΔ ⊢
    rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
      allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
    have hcomm : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
      linear_combination hΔ
    rw [hcomm, map_zero]
  have hW01 := wronskian01_eq_zero_of_card_N_le_one hCR.multiAffine hCR.consistent hΔR hregR n₀ hother
  have hN1 := wronskian2_ne_zero_and_gradX_ne_zero_of_N1 hCR.multiAffine hCR.consistent hΔR hregR n₀
    hn₀ hother
  exact ⟨hW01.2, hN1.2.1, hN1.2.2, hN1.1⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
