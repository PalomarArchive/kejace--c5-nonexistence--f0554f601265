module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VCorners

/-!
# World II, S2, case (T): alternating triples and complete `|supp(a)| ≥ 2` kill (`World2S2VAltTriples`)

Closes the two exceptional alternating triples omitted by `aWeight3Reg_of_two_nz`:
- `altTriple1_cofinite_kill`: `a = (u, -u, u, 0)` with `u ≠ 0`
- `altTriple2_cofinite_kill`: `a = (0, u, -u, u)` with `u ≠ 0`

and combines them with `aWeight3Reg_cofinite_kill_or_corner`, `corner1_cofinite_kill`, and
`corner2_cofinite_kill` into **`two_nz_a_cofinite_kill`**, closing 100% of generic pole points
with `|supp(a)| ≥ 2`!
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
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. Pointwise kill predicate and shared helpers -/

/-- Exact pointwise co-finite kill target matching `false_of_cofinite_pointwise_kill`. -/
def PointKill (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) : Prop :=
  ∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
    (∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0 ∧
      eval ![x₁, x₂, x₃, ζ] (pG2Poly Q v₂) = 0) ∨
    (∃ r₁ r₂ : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 r₁) ≠ layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 r₂) ∧
      eval ![x₁, x₂, x₃, ζ] (aDiffPoly Q r₁ r₂) = 0)

private theorem rem_all_false_at :
    ∀ m : Fin 5, Fin.removeNth m (fun _ : Fin 5 ↦ false) = bot4V := by decide

private theorem wt_ins_false_at :
    ∀ (m : Fin 5) (v : Vertex 4), Cube.weight (Fin.insertNth m false v) = Cube.weight v := by decide

private theorem singV_ne_top4V_at : ∀ k : Fin 4, singV k ≠ top4V := by decide

private theorem w3Miss_wt_at : ∀ (p q : Fin 5), p < q → Cube.weight (w3Miss p q) = 3 := by decide

private theorem wt2_eq_pairV_at :
    ∀ v : Vertex 4, Cube.weight v = 2 →
      v = pairV 0 1 ∨ v = pairV 0 2 ∨ v = pairV 0 3 ∨
      v = pairV 1 2 ∨ v = pairV 1 3 ∨ v = pairV 2 3 := by decide

private theorem fin5_pred_1 (h : (1 : Fin 5) ≠ 0) : (1 : Fin 5).pred h = 0 := rfl
private theorem fin5_pred_2 (h : (2 : Fin 5) ≠ 0) : (2 : Fin 5).pred h = 1 := rfl
private theorem fin5_pred_3 (h : (3 : Fin 5) ≠ 0) : (3 : Fin 5).pred h = 2 := rfl
private theorem fin5_pred_4 (h : (4 : Fin 5) ≠ 0) : (4 : Fin 5).pred h = 3 := rfl
private theorem fin5_castPred_0 (h : (0 : Fin 5) ≠ Fin.last 4) : (0 : Fin 5).castPred h = 0 := rfl
private theorem fin5_castPred_1 (h : (1 : Fin 5) ≠ Fin.last 4) : (1 : Fin 5).castPred h = 1 := rfl
private theorem fin5_castPred_2 (h : (2 : Fin 5) ≠ Fin.last 4) : (2 : Fin 5).castPred h = 2 := rfl
private theorem fin5_castPred_3 (h : (3 : Fin 5) ≠ Fin.last 4) : (3 : Fin 5).castPred h = 3 := rfl

private theorem eval_aeval_4_at (F : MvPolynomial (Fin 4) K) (x₁ x₂ x₃ z : K) :
    (aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] F).eval z =
      eval ![x₁, x₂, x₃, z] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]
    fin_cases i <;> simp

private theorem eval_aeval_3_at (F : MvPolynomial (Fin 3) K) (x₂ x₃ z : K) :
    (aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] F).eval z =
      eval ![x₂, x₃, z] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]
    fin_cases i <;> simp

/-- If `tSlope` vanishes at TWO faces `l₁, l₂ ≠ j` for the SAME updated value `s ≠ ζ`,
then `aDiffPoly Q r₁ r₂` vanishes at `(x 1, x 2, x 3, ζ)` where `l₁.succAbove r₁ = j`
and `l₂.succAbove r₂ = j`. -/
theorem eval_aDiffPoly_eq_zero_of_two_tSlope_zero {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (ζ s : K) (hsζ : s ≠ ζ)
    {j l₁ l₂ : Fin 5} (hl₁ : l₁ ≠ j) (hl₂ : l₂ ≠ j) {r₁ r₂ : Fin 4}
    (hr₁ : l₁.succAbove r₁ = j) (hr₂ : l₂.succAbove r₂ = j)
    (h1 : eval (upLim Q x (Function.update (fun _ : Fin 5 ↦ ζ) j s) l₁) (pderiv top4V Q) = 0)
    (h2 : eval (upLim Q x (Function.update (fun _ : Fin 5 ↦ ζ) j s) l₂) (pderiv top4V Q) = 0) :
    eval ![x 1, x 2, x 3, ζ] (aDiffPoly Q r₁ r₂) = 0 := by
  obtain ⟨r₁', hr₁', heq1⟩ := eval_pderiv_top_upLim_update hMA x ζ s hl₁
  obtain ⟨r₂', hr₂', heq2⟩ := eval_pderiv_top_upLim_update hMA x ζ s hl₂
  have h1eq : r₁' = r₁ := Fin.succAbove_right_injective (hr₁'.trans hr₁.symm)
  have h2eq : r₂' = r₂ := Fin.succAbove_right_injective (hr₂'.trans hr₂.symm)
  rw [h1eq] at heq1; rw [h2eq] at heq2
  rw [heq1] at h1; rw [heq2] at h2
  have hmul : (s - ζ) * (layeredGradA Q (x 1) (x 2) (x 3) ζ (lagW3 r₁) -
      layeredGradA Q (x 1) (x 2) (x 3) ζ (lagW3 r₂)) = 0 := by linear_combination h1 - h2
  rw [eval_aDiffPoly]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hsζ)

/-- General span-equation reduction for `altTriple1` (`a = (u, -u, u, 0), u ≠ 0`):
at ANY target vector `ζvec : Fin 5 → K` with `∀ m, ζvec m ≠ f`, if `poleNLin m₀` lies in the
span of `{poleConsLin (ζvec m) m}`, then there exists `lam : K` such that for EVERY
weight-2 vertex `S₂ : Vertex 5`,
`lam * (∑ m, if S₂ m = false then (v m / (ζvec m - f)) * poleCoef Q x (ζvec m) (removeNth m S₂) else 0) + (if S₂ m₀ = false then G₂ (removeNth m₀ S₂) / (ζvec m₀ - f) else 0) = 0`,
where `v = ![1, -1, 1, -1, 0]` and `G₂ w = poleCoef Q x f w`. -/
private theorem alt1_span_eq {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f : K}
    (ζvec : Fin 5 → K) (hζf : ∀ m : Fin 5, ζvec m ≠ f)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    {a0 : K} (ha0 : a0 ≠ 0)
    (h0 : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) = a0)
    (h1 : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) = -a0)
    (h2 : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) = a0)
    (h3 : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) = 0)
    (m₀ : Fin 5) (c : Fin 5 → K)
    (hc : ∀ v : Vertex 5 → K, poleNLin Q x m₀ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v) :
    let v : Fin 5 → K := ![1, -1, 1, -1, 0]
    ∃ lam : K,
      (∀ m : Fin 5, c m = (lam * v m + if m = m₀ then 1 else 0) / (ζvec m - f)) ∧
      (∀ S₂ : Vertex 5, Cube.weight S₂ = 2 →
        lam * (∑ m : Fin 5, if S₂ m = false then
            (v m / (ζvec m - f)) * poleCoef Q x (ζvec m) (Fin.removeNth m S₂) else 0) +
          (if S₂ m₀ = false then poleCoef Q x f (Fin.removeNth m₀ S₂) / (ζvec m₀ - f) else 0) = 0) := by
  dsimp only
  set v : Fin 5 → K := ![1, -1, 1, -1, 0]
  set d : Fin 5 → K := fun m ↦ c m * (ζvec m - f) - if m = m₀ then 1 else 0 with hddef
  have hbot : d 0 + d 1 + d 2 + d 3 + d 4 = 0 := by
    have h := hc (Pi.single (fun _ ↦ false) (1 : K))
    have hL : poleNLin Q x m₀ (Pi.single (fun _ ↦ false) (1 : K)) =
        eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
      have ha := poleCons_single Q x 0 m₀ (fun _ ↦ false)
      have hb := poleCons_single Q x 1 m₀ (fun _ ↦ false)
      have hN : poleN Q x (Pi.single (fun _ ↦ false) (1 : K)) m₀ =
          poleCoefV5 Q x 1 m₀ (fun _ ↦ false) - poleCoefV5 Q x 0 m₀ (fun _ ↦ false) := by
        linear_combination hb - ha
      change poleN Q x (Pi.single (fun _ ↦ false) (1 : K)) m₀ = _
      rw [hN]; unfold poleCoefV5; simp [show Cube.weight (fun _ : Fin 5 ↦ false) < 4 by decide,
        rem_all_false_at m₀, poleCoef]
    have hC : ∀ m : Fin 5, poleConsLin Q x (ζvec m) m (Pi.single (fun _ ↦ false) (1 : K)) =
        (ζvec m - f) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
      intro m
      change poleM Q x (Pi.single (fun _ ↦ false) 1) m + ζvec m * poleN Q x (Pi.single (fun _ ↦ false) 1) m = _
      rw [poleCons_single]; unfold poleCoefV5
      rw [if_pos ⟨rfl, (by decide)⟩, rem_all_false_at m, poleCoef_bot_eq hEb]
    rw [hL] at h; simp_rw [hC] at h
    have hmul : (∑ m : Fin 5, d m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = 0 := by
      rw [Finset.sum_mul]
      have h1' : ∑ m : Fin 5, (if m = m₀ then (1 : K) else 0) *
          eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
          eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
        rw [Finset.sum_eq_single m₀]
        · simp
        · intro m _ hm; simp [hm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have h2' : ∑ m : Fin 5, d m * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
          (∑ m : Fin 5, c m * ((ζvec m - f) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))) -
          (∑ m : Fin 5, (if m = m₀ then (1 : K) else 0) *
            eval (poleZ x) (pderiv bot4V (pderiv top4V Q))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [hddef]; ring
      rw [h2', h1', ← h, sub_self]
    have hsum' := (mul_eq_zero.mp hmul).resolve_right hα
    rw [Fin.sum_univ_five] at hsum'; exact hsum'
  have hw3 : ∀ (p q : Fin 5) (hpq : p < q),
      d p * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq))) (pderiv top4V Q)) +
      d q * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq))) (pderiv top4V Q)) = 0 := by
    intro p q hpq
    have h := hc (Pi.single (w3Miss p q) (1 : K))
    have hC : ∀ m : Fin 5, poleConsLin Q x (ζvec m) m (Pi.single (w3Miss p q) (1 : K)) =
        if m = p then (ζvec m - f) * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq)))
            (pderiv top4V Q))
        else if m = q then (ζvec m - f) * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq)))
            (pderiv top4V Q))
        else 0 := fun m ↦ by
      rw [show poleConsLin Q x (ζvec m) m (Pi.single (w3Miss p q) (1 : K)) =
          poleCoefV5 Q x (ζvec m) m (w3Miss p q) from poleCons_single Q x (ζvec m) m (w3Miss p q)]
      exact poleCoefV5_w3Miss_of_E3 hE3 (ζvec m) p q m hpq
    have hL : poleNLin Q x m₀ (Pi.single (w3Miss p q) (1 : K)) =
        poleCoefV5 Q x 1 m₀ (w3Miss p q) - poleCoefV5 Q x 0 m₀ (w3Miss p q) := by
      have ha := poleCons_single Q x 0 m₀ (w3Miss p q)
      have hb := poleCons_single Q x 1 m₀ (w3Miss p q)
      change poleN Q x (Pi.single (w3Miss p q) (1 : K)) m₀ = _
      linear_combination hb - ha
    rw [hL, poleCoefV5_w3Miss_of_E3 hE3 1 p q m₀ hpq, poleCoefV5_w3Miss_of_E3 hE3 0 p q m₀ hpq] at h
    simp_rw [hC] at h
    have hne : p ≠ q := ne_of_lt hpq
    rw [Finset.sum_eq_add p q hne] at h
    · simp only [↓reduceIte, hne, Ne.symm hne] at h
      simp only [hddef]
      by_cases hmp : m₀ = p
      · subst hmp; simp [hne, Ne.symm hne] at h ⊢; linear_combination -h
      · by_cases hmq : m₀ = q
        · subst hmq; simp [hne, Ne.symm hne] at h ⊢; linear_combination -h
        · simp [hmp, hmq, Ne.symm hmp, Ne.symm hmq] at h ⊢; linear_combination -h
    · intro m _ ⟨hm1, hm2⟩; simp [hm1, hm2]
    · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have e01 := hw3 0 1 (by decide); rw [fin5_pred_1, fin5_castPred_0, h0] at e01
  have e02 := hw3 0 2 (by decide); rw [fin5_pred_2, fin5_castPred_0, h1, h0] at e02
  have e03 := hw3 0 3 (by decide); rw [fin5_pred_3, fin5_castPred_0, h2, h0] at e03
  have hd1 : d 1 = -d 0 := by
    have : (d 0 + d 1) * a0 = 0 := by linear_combination e01
    linear_combination (mul_eq_zero.mp this).resolve_right ha0
  have hd2 : d 2 = d 0 := by
    have : (d 2 - d 0) * a0 = 0 := by linear_combination e02
    linear_combination (mul_eq_zero.mp this).resolve_right ha0
  have hd3 : d 3 = -d 0 := by
    have : (d 0 + d 3) * a0 = 0 := by linear_combination e03
    linear_combination (mul_eq_zero.mp this).resolve_right ha0
  have hd4 : d 4 = 0 := by linear_combination hbot - hd1 - hd2 - hd3
  have hd_eq : ∀ m : Fin 5, d m = d 0 * v m := by
    intro m; fin_cases m <;> simp [v, hd1, hd2, hd3, hd4]
  have hc_eq : ∀ m : Fin 5, c m = (d 0 * v m + if m = m₀ then 1 else 0) / (ζvec m - f) := by
    intro m
    have htm : ζvec m - f ≠ 0 := sub_ne_zero.mpr (hζf m)
    have hdm := hd_eq m
    simp only [hddef] at hdm
    field_simp [htm]; linear_combination hdm
  refine ⟨d 0, hc_eq, fun S₂ hS₂ ↦ ?_⟩
  have hlt : Cube.weight S₂ < 4 := by omega
  have h := hc (Pi.single S₂ (1 : K))
  have hL : poleNLin Q x m₀ (Pi.single S₂ (1 : K)) =
      if S₂ m₀ = false then eval (poleZ x) (pderiv (Fin.removeNth m₀ S₂) (pderiv top4V Q)) else 0 := by
    have ha := poleCons_single Q x 0 m₀ S₂
    have hb := poleCons_single Q x 1 m₀ S₂
    have hN : poleN Q x (Pi.single S₂ (1 : K)) m₀ =
        poleCoefV5 Q x 1 m₀ S₂ - poleCoefV5 Q x 0 m₀ S₂ := by linear_combination hb - ha
    change poleN Q x (Pi.single S₂ (1 : K)) m₀ = _
    rw [hN]; unfold poleCoefV5
    by_cases hf : S₂ m₀ = false
    · rw [if_pos ⟨hf, hlt⟩, if_pos ⟨hf, hlt⟩, if_pos hf]; unfold poleCoef; ring
    · rw [if_neg (by simp [hf]), if_neg (by simp [hf]), if_neg hf, sub_self]
  have hC : ∀ m : Fin 5, poleConsLin Q x (ζvec m) m (Pi.single S₂ (1 : K)) =
      if S₂ m = false then poleCoef Q x (ζvec m) (Fin.removeNth m S₂) else 0 := by
    intro m
    change poleM Q x (Pi.single S₂ 1) m + ζvec m * poleN Q x (Pi.single S₂ 1) m = _
    rw [poleCons_single]; unfold poleCoefV5
    by_cases hf : S₂ m = false
    · rw [if_pos ⟨hf, hlt⟩, if_pos hf]
    · rw [if_neg (by simp [hf]), if_neg hf]
  rw [hL] at h; simp_rw [hC, hc_eq] at h
  -- Split ∑ c m * C m into the `d 0 * v m` part and the `m = m₀` part
  have hsplit : ∑ m : Fin 5,
      ((d 0 * v m + if m = m₀ then 1 else 0) / (ζvec m - f)) *
        (if S₂ m = false then poleCoef Q x (ζvec m) (Fin.removeNth m S₂) else 0) =
      d 0 * (∑ m : Fin 5, if S₂ m = false then
          (v m / (ζvec m - f)) * poleCoef Q x (ζvec m) (Fin.removeNth m S₂) else 0) +
        (if S₂ m₀ = false then poleCoef Q x (ζvec m₀) (Fin.removeNth m₀ S₂) / (ζvec m₀ - f) else 0) := by
    have hsingle : ∑ m : Fin 5,
        ((if m = m₀ then (1 : K) else 0) / (ζvec m - f)) *
          (if S₂ m = false then poleCoef Q x (ζvec m) (Fin.removeNth m S₂) else 0) =
        if S₂ m₀ = false then poleCoef Q x (ζvec m₀) (Fin.removeNth m₀ S₂) / (ζvec m₀ - f) else 0 := by
      rw [Finset.sum_eq_single m₀]
      · simp only [↓reduceIte]; split_ifs <;> ring
      · intro m _ hm; simp [hm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [Finset.mul_sum, ← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit] at h
  by_cases hf : S₂ m₀ = false
  · simp only [hf, ↓reduceIte] at h ⊢
    have htm₀ : ζvec m₀ - f ≠ 0 := sub_ne_zero.mpr (hζf m₀)
    have hpc : poleCoef Q x (ζvec m₀) (Fin.removeNth m₀ S₂) =
        poleCoef Q x f (Fin.removeNth m₀ S₂) +
          (ζvec m₀ - f) * eval (poleZ x) (pderiv (Fin.removeNth m₀ S₂) (pderiv top4V Q)) := by
      unfold poleCoef; ring
    rw [hpc] at h
    have hdiv : (poleCoef Q x f (Fin.removeNth m₀ S₂) +
        (ζvec m₀ - f) * eval (poleZ x) (pderiv (Fin.removeNth m₀ S₂) (pderiv top4V Q))) / (ζvec m₀ - f) =
        poleCoef Q x f (Fin.removeNth m₀ S₂) / (ζvec m₀ - f) +
          eval (poleZ x) (pderiv (Fin.removeNth m₀ S₂) (pderiv top4V Q)) := by
      field_simp [htm₀]
    rw [hdiv] at h
    linear_combination -h
  · rw [if_neg hf, if_neg hf] at h; rw [if_neg hf]; linear_combination -h

/-- Mirror span-equation reduction for `altTriple2` (`a = (0, a1, -a1, a1), a1 ≠ 0`),
with `v = ![0, 1, -1, 1, -1]`. -/
private theorem alt2_span_eq {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f : K}
    (ζvec : Fin 5 → K) (hζf : ∀ m : Fin 5, ζvec m ≠ f)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    {a1 : K} (ha1 : a1 ≠ 0)
    (h0 : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) = 0)
    (h1 : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) = a1)
    (h2 : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) = -a1)
    (h3 : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) = a1)
    (m₀ : Fin 5) (c : Fin 5 → K)
    (hc : ∀ v : Vertex 5 → K, poleNLin Q x m₀ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v) :
    let v : Fin 5 → K := ![0, 1, -1, 1, -1]
    ∃ lam : K,
      (∀ m : Fin 5, c m = (lam * v m + if m = m₀ then 1 else 0) / (ζvec m - f)) ∧
      (∀ S₂ : Vertex 5, Cube.weight S₂ = 2 →
        lam * (∑ m : Fin 5, if S₂ m = false then
            (v m / (ζvec m - f)) * poleCoef Q x (ζvec m) (Fin.removeNth m S₂) else 0) +
          (if S₂ m₀ = false then poleCoef Q x f (Fin.removeNth m₀ S₂) / (ζvec m₀ - f) else 0) = 0) := by
  dsimp only
  set v : Fin 5 → K := ![0, 1, -1, 1, -1]
  set d : Fin 5 → K := fun m ↦ c m * (ζvec m - f) - if m = m₀ then 1 else 0 with hddef
  have hbot : d 0 + d 1 + d 2 + d 3 + d 4 = 0 := by
    have h := hc (Pi.single (fun _ ↦ false) (1 : K))
    have hL : poleNLin Q x m₀ (Pi.single (fun _ ↦ false) (1 : K)) =
        eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
      have ha := poleCons_single Q x 0 m₀ (fun _ ↦ false)
      have hb := poleCons_single Q x 1 m₀ (fun _ ↦ false)
      have hN : poleN Q x (Pi.single (fun _ ↦ false) (1 : K)) m₀ =
          poleCoefV5 Q x 1 m₀ (fun _ ↦ false) - poleCoefV5 Q x 0 m₀ (fun _ ↦ false) := by
        linear_combination hb - ha
      change poleN Q x (Pi.single (fun _ ↦ false) (1 : K)) m₀ = _
      rw [hN]; unfold poleCoefV5; simp [show Cube.weight (fun _ : Fin 5 ↦ false) < 4 by decide,
        rem_all_false_at m₀, poleCoef]
    have hC : ∀ m : Fin 5, poleConsLin Q x (ζvec m) m (Pi.single (fun _ ↦ false) (1 : K)) =
        (ζvec m - f) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
      intro m
      change poleM Q x (Pi.single (fun _ ↦ false) 1) m + ζvec m * poleN Q x (Pi.single (fun _ ↦ false) 1) m = _
      rw [poleCons_single]; unfold poleCoefV5
      rw [if_pos ⟨rfl, (by decide)⟩, rem_all_false_at m, poleCoef_bot_eq hEb]
    rw [hL] at h; simp_rw [hC] at h
    have hmul : (∑ m : Fin 5, d m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = 0 := by
      rw [Finset.sum_mul]
      have h1' : ∑ m : Fin 5, (if m = m₀ then (1 : K) else 0) *
          eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
          eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
        rw [Finset.sum_eq_single m₀]
        · simp
        · intro m _ hm; simp [hm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have h2' : ∑ m : Fin 5, d m * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
          (∑ m : Fin 5, c m * ((ζvec m - f) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))) -
          (∑ m : Fin 5, (if m = m₀ then (1 : K) else 0) *
            eval (poleZ x) (pderiv bot4V (pderiv top4V Q))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [hddef]; ring
      rw [h2', h1', ← h, sub_self]
    have hsum' := (mul_eq_zero.mp hmul).resolve_right hα
    rw [Fin.sum_univ_five] at hsum'; exact hsum'
  have hw3 : ∀ (p q : Fin 5) (hpq : p < q),
      d p * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq))) (pderiv top4V Q)) +
      d q * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq))) (pderiv top4V Q)) = 0 := by
    intro p q hpq
    have h := hc (Pi.single (w3Miss p q) (1 : K))
    have hC : ∀ m : Fin 5, poleConsLin Q x (ζvec m) m (Pi.single (w3Miss p q) (1 : K)) =
        if m = p then (ζvec m - f) * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq)))
            (pderiv top4V Q))
        else if m = q then (ζvec m - f) * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq)))
            (pderiv top4V Q))
        else 0 := fun m ↦ by
      rw [show poleConsLin Q x (ζvec m) m (Pi.single (w3Miss p q) (1 : K)) =
          poleCoefV5 Q x (ζvec m) m (w3Miss p q) from poleCons_single Q x (ζvec m) m (w3Miss p q)]
      exact poleCoefV5_w3Miss_of_E3 hE3 (ζvec m) p q m hpq
    have hL : poleNLin Q x m₀ (Pi.single (w3Miss p q) (1 : K)) =
        poleCoefV5 Q x 1 m₀ (w3Miss p q) - poleCoefV5 Q x 0 m₀ (w3Miss p q) := by
      have ha := poleCons_single Q x 0 m₀ (w3Miss p q)
      have hb := poleCons_single Q x 1 m₀ (w3Miss p q)
      change poleN Q x (Pi.single (w3Miss p q) (1 : K)) m₀ = _
      linear_combination hb - ha
    rw [hL, poleCoefV5_w3Miss_of_E3 hE3 1 p q m₀ hpq, poleCoefV5_w3Miss_of_E3 hE3 0 p q m₀ hpq] at h
    simp_rw [hC] at h
    have hne : p ≠ q := ne_of_lt hpq
    rw [Finset.sum_eq_add p q hne] at h
    · simp only [↓reduceIte, hne, Ne.symm hne] at h
      simp only [hddef]
      by_cases hmp : m₀ = p
      · subst hmp; simp [hne, Ne.symm hne] at h ⊢; linear_combination -h
      · by_cases hmq : m₀ = q
        · subst hmq; simp [hne, Ne.symm hne] at h ⊢; linear_combination -h
        · simp [hmp, hmq, Ne.symm hmp, Ne.symm hmq] at h ⊢; linear_combination -h
    · intro m _ ⟨hm1, hm2⟩; simp [hm1, hm2]
    · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have e02 := hw3 0 2 (by decide); rw [fin5_pred_2, fin5_castPred_0, h1, h0] at e02
  have e12 := hw3 1 2 (by decide); rw [fin5_pred_2, fin5_castPred_1, h1] at e12
  have e13 := hw3 1 3 (by decide); rw [fin5_pred_3, fin5_castPred_1, h2, h1] at e13
  have e14 := hw3 1 4 (by decide); rw [fin5_pred_4, fin5_castPred_1, h3, h1] at e14
  have hd0 : d 0 = 0 := by
    have : d 0 * a1 = 0 := by linear_combination e02
    exact (mul_eq_zero.mp this).resolve_right ha1
  have hd2 : d 2 = -d 1 := by
    have : (d 1 + d 2) * a1 = 0 := by linear_combination e12
    linear_combination (mul_eq_zero.mp this).resolve_right ha1
  have hd3 : d 3 = d 1 := by
    have : (d 3 - d 1) * a1 = 0 := by linear_combination e13
    linear_combination (mul_eq_zero.mp this).resolve_right ha1
  have hd4 : d 4 = -d 1 := by
    have : (d 1 + d 4) * a1 = 0 := by linear_combination e14
    linear_combination (mul_eq_zero.mp this).resolve_right ha1
  have hd_eq : ∀ m : Fin 5, d m = d 1 * v m := by
    intro m; fin_cases m <;> simp [v, hd0, hd2, hd3, hd4]
  have hc_eq : ∀ m : Fin 5, c m = (d 1 * v m + if m = m₀ then 1 else 0) / (ζvec m - f) := by
    intro m
    have htm : ζvec m - f ≠ 0 := sub_ne_zero.mpr (hζf m)
    have hdm := hd_eq m
    simp only [hddef] at hdm
    field_simp [htm]; linear_combination hdm
  refine ⟨d 1, hc_eq, fun S₂ hS₂ ↦ ?_⟩
  have hlt : Cube.weight S₂ < 4 := by omega
  have h := hc (Pi.single S₂ (1 : K))
  have hL : poleNLin Q x m₀ (Pi.single S₂ (1 : K)) =
      if S₂ m₀ = false then eval (poleZ x) (pderiv (Fin.removeNth m₀ S₂) (pderiv top4V Q)) else 0 := by
    have ha := poleCons_single Q x 0 m₀ S₂
    have hb := poleCons_single Q x 1 m₀ S₂
    have hN : poleN Q x (Pi.single S₂ (1 : K)) m₀ =
        poleCoefV5 Q x 1 m₀ S₂ - poleCoefV5 Q x 0 m₀ S₂ := by linear_combination hb - ha
    change poleN Q x (Pi.single S₂ (1 : K)) m₀ = _
    rw [hN]; unfold poleCoefV5
    by_cases hf : S₂ m₀ = false
    · rw [if_pos ⟨hf, hlt⟩, if_pos ⟨hf, hlt⟩, if_pos hf]; unfold poleCoef; ring
    · rw [if_neg (by simp [hf]), if_neg (by simp [hf]), if_neg hf, sub_self]
  have hC : ∀ m : Fin 5, poleConsLin Q x (ζvec m) m (Pi.single S₂ (1 : K)) =
      if S₂ m = false then poleCoef Q x (ζvec m) (Fin.removeNth m S₂) else 0 := by
    intro m
    change poleM Q x (Pi.single S₂ 1) m + ζvec m * poleN Q x (Pi.single S₂ 1) m = _
    rw [poleCons_single]; unfold poleCoefV5
    by_cases hf : S₂ m = false
    · rw [if_pos ⟨hf, hlt⟩, if_pos hf]
    · rw [if_neg (by simp [hf]), if_neg hf]
  rw [hL] at h; simp_rw [hC, hc_eq] at h
  have hsplit : ∑ m : Fin 5,
      ((d 1 * v m + if m = m₀ then 1 else 0) / (ζvec m - f)) *
        (if S₂ m = false then poleCoef Q x (ζvec m) (Fin.removeNth m S₂) else 0) =
      d 1 * (∑ m : Fin 5, if S₂ m = false then
          (v m / (ζvec m - f)) * poleCoef Q x (ζvec m) (Fin.removeNth m S₂) else 0) +
        (if S₂ m₀ = false then poleCoef Q x (ζvec m₀) (Fin.removeNth m₀ S₂) / (ζvec m₀ - f) else 0) := by
    have hsingle : ∑ m : Fin 5,
        ((if m = m₀ then (1 : K) else 0) / (ζvec m - f)) *
          (if S₂ m = false then poleCoef Q x (ζvec m) (Fin.removeNth m S₂) else 0) =
        if S₂ m₀ = false then poleCoef Q x (ζvec m₀) (Fin.removeNth m₀ S₂) / (ζvec m₀ - f) else 0 := by
      rw [Finset.sum_eq_single m₀]
      · simp only [↓reduceIte]; split_ifs <;> ring
      · intro m _ hm; simp [hm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [Finset.mul_sum, ← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit] at h
  by_cases hf : S₂ m₀ = false
  · simp only [hf, ↓reduceIte] at h ⊢
    have htm₀ : ζvec m₀ - f ≠ 0 := sub_ne_zero.mpr (hζf m₀)
    have hpc : poleCoef Q x (ζvec m₀) (Fin.removeNth m₀ S₂) =
        poleCoef Q x f (Fin.removeNth m₀ S₂) +
          (ζvec m₀ - f) * eval (poleZ x) (pderiv (Fin.removeNth m₀ S₂) (pderiv top4V Q)) := by
      unfold poleCoef; ring
    rw [hpc] at h
    have hdiv : (poleCoef Q x f (Fin.removeNth m₀ S₂) +
        (ζvec m₀ - f) * eval (poleZ x) (pderiv (Fin.removeNth m₀ S₂) (pderiv top4V Q))) / (ζvec m₀ - f) =
        poleCoef Q x f (Fin.removeNth m₀ S₂) / (ζvec m₀ - f) +
          eval (poleZ x) (pderiv (Fin.removeNth m₀ S₂) (pderiv top4V Q)) := by
      field_simp [htm₀]
    rw [hdiv] at h
    linear_combination -h
  · rw [if_neg hf, if_neg hf] at h; rw [if_neg hf]; linear_combination -h

/-! ### 2. Equal-`ζ` `hfib` kill for `altTriple1` and `altTriple2` (Subcase A) -/

/-- At an equal-`ζ` point with `a = (a₀, -a₀, a₀, 0)` (`a₀ ≠ 0`), if 5-of-5 `exists_eta` holds,
then `h (pairV 0 1) = h (pairV 0 2) = h (pairV 1 2) = 0`, AND `h (pairV 0 3) = h (pairV 2 3)`,
AND `(M₀₃ + M₁₃) * h (pairV 2 3) = 0` when `M₂₃ ≠ 0`, `(M₁₃ + M₂₃) * h (pairV 2 3) = 0` when `M₀₃ ≠ 0`! -/
private theorem alt1_equal_t_hfib_vanish [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (f ζ c : K) (hζf : ζ ≠ f)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0)
    (hA : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0)
    (η : Vertex 5 → K) (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0)
    (hlim : ∀ m : Fin 5, poleLim Q x η m = ζ)
    {a0 : K} (ha0 : a0 ≠ 0)
    (h0 : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) = a0)
    (h1 : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) = -a0)
    (h2 : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) = a0)
    (h3 : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) = 0) :
    let h := fun v : Vertex 4 ↦ eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv v (topAt c Q))
    h (pairV 0 1) = 0 ∧ h (pairV 0 2) = 0 ∧ h (pairV 1 2) = 0 ∧
    h (pairV 0 3) = h (pairV 2 3) ∧
    (poleCoef Q x ζ (pairV 2 3) ≠ 0 →
      (poleCoef Q x ζ (pairV 0 3) + poleCoef Q x ζ (pairV 1 3)) * h (pairV 2 3) = 0) ∧
    (poleCoef Q x ζ (pairV 0 3) ≠ 0 →
      (poleCoef Q x ζ (pairV 1 3) + poleCoef Q x ζ (pairV 2 3)) * h (pairV 2 3) = 0) := by
  classical
  dsimp only
  set h : Vertex 4 → K := fun v ↦ eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv v (topAt c Q)) with hhdef
  set a : Fin 4 → K := fun r ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) with hadef
  have hlimf : poleLim Q x η = fun _ ↦ ζ := funext hlim
  have hU : ∀ k : Fin 5, upLim Q x (poleLim Q x η) k = poleZ ![x 1, x 2, x 3, ζ] := fun k ↦ by
    rw [hlimf, upLim_const]
  have htGrad_eq : ∀ (k : Fin 5) (v : Vertex 4), tGrad Q x η c k v = h v := fun k v ↦ by
    unfold tGrad; rw [hU]
  have htSlope_eq : ∀ k : Fin 5, tSlope Q x η k = eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) :=
    fun k ↦ by unfold tSlope; rw [hU]
  obtain ⟨hgrad0, hfib⟩ := fibre_firstOrder_of_profile hMA hcross x hA0 hB0 η hN c hprof
  set C : Fin 5 → (Vertex 5 → K) →ₗ[K] K := fun m ↦ poleConsLin Q x ζ m
  have hex_lam : ∀ k : Fin 4, ∃ lam : Fin 5 → K, ∀ Δ : Vertex 5 → K,
      (∑ v, h v * upVel Δ k.succ v) - (∑ v, h v * upVel Δ k.castSucc v) =
        ∑ m : Fin 5, lam m * C m Δ := by
    intro k
    let Lk : (Vertex 5 → K) →ₗ[K] K :=
      { toFun := fun Δ ↦ (∑ v, h v * upVel Δ k.succ v) - (∑ v, h v * upVel Δ k.castSucc v)
        map_add' := fun Δ₁ Δ₂ ↦ by
          have hs : ∀ j : Fin 5, ∑ v, h v * upVel (Δ₁ + Δ₂) j v =
              (∑ v, h v * upVel Δ₁ j v) + (∑ v, h v * upVel Δ₂ j v) := by
            intro j; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hu := upVel_lin Δ₁ Δ₂ 1 j v; simp only [one_mul] at hu
            change h v * upVel (fun S ↦ Δ₁ S + Δ₂ S) j v = _; rw [hu]; ring
          rw [hs, hs]; ring
        map_smul' := fun s Δ ↦ by
          have hs : ∀ j : Fin 5, ∑ v, h v * upVel (s • Δ) j v = s * ∑ v, h v * upVel Δ j v := by
            intro j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hu := upVel_lin (fun _ ↦ (0 : K)) Δ s j v
            have h0' : upVel (fun _ ↦ (0 : K)) j v = 0 := by simp [upVel]
            rw [h0', zero_add] at hu
            change h v * upVel (fun S ↦ s * Δ S) j v = _
            have hfun : (fun S ↦ (0 : K) + s * Δ S) = fun S ↦ s * Δ S := by funext S; ring
            rw [hfun] at hu; rw [hu]; ring
          simp only [RingHom.id_apply, smul_eq_mul, hs]; ring }
    have hkerL : ∀ Δ : Vertex 5 → K, (∀ m ∈ (Finset.univ : Finset (Fin 5)), C m Δ = 0) → Lk Δ = 0 := by
      intro Δ hΔ
      have hf := hfib Δ (fun m ↦ by rw [hlim m]; exact hΔ m (Finset.mem_univ m)) k.succ k.castSucc
      simp_rw [htGrad_eq, htSlope_eq] at hf
      have hsub : ((∑ v, h v * upVel Δ k.succ v) - (∑ v, h v * upVel Δ k.castSucc v)) *
          eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) = 0 := by linear_combination hf
      exact (mul_eq_zero.mp hsub).resolve_right hA
    obtain ⟨lam, _, hlam⟩ := linear_form_mem_span_of_ker_le Finset.univ C Lk hkerL
    exact ⟨lam, hlam⟩
  choose lam hlam using hex_lam
  set t : K := ζ - f with htdef
  have htne : t ≠ 0 := sub_ne_zero.mpr hζf
  set ν : Fin 4 → Fin 5 → K := fun k m ↦ t * lam k m with hνdef
  have hup_single : ∀ (j : Fin 5) (S : Vertex 5), Cube.weight S < 4 →
      ∑ v, h v * upVel (Pi.single S (1 : K)) j v =
        if S j = true then h (Fin.removeNth j S) else 0 := by
    intro j S hlt
    by_cases hSj : S j = true
    · rw [if_pos hSj, Finset.sum_eq_single (Fin.removeNth j S)]
      · have hins : (Fin.insertNth j true (Fin.removeNth j S) : Vertex 5) = S := by
          funext i; by_cases hi : i = j
          · subst hi; simp [hSj]
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
            simp [Fin.insertNth_apply_succAbove, Fin.removeNth]
        unfold upVel; rw [hins, if_pos hlt, Pi.single_eq_same, mul_one]
      · intro v _ hne
        have hSne : (Fin.insertNth j true v : Vertex 5) ≠ S := fun heq ↦ hne (by rw [← heq]; simp)
        unfold upVel; split_ifs
        · rw [Pi.single_eq_of_ne hSne, mul_zero]
        · rw [mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [if_neg hSj]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hSne : (Fin.insertNth j true v : Vertex 5) ≠ S := fun heq ↦ by
        have h1' : (Fin.insertNth j true v : Vertex 5) j = true := by simp
        rw [heq] at h1'; exact hSj h1'
      unfold upVel; split_ifs
      · rw [Pi.single_eq_of_ne hSne, mul_zero]
      · rw [mul_zero]
  have hν_sum : ∀ k : Fin 4, ν k 0 + ν k 1 + ν k 2 + ν k 3 + ν k 4 = 0 := by
    intro k
    have h1' := hlam k (Pi.single (fun _ ↦ false) (1 : K))
    rw [hup_single _ _ (by decide), hup_single _ _ (by decide)] at h1'
    simp only [Bool.false_eq_true, ↓reduceIte, sub_self] at h1'
    have hCbot : ∀ m : Fin 5, C m (Pi.single (fun _ ↦ false) (1 : K)) =
        t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
      change poleM Q x (Pi.single (fun _ ↦ false) 1) m + ζ * poleN Q x (Pi.single (fun _ ↦ false) 1) m = _
      rw [poleCons_single]; unfold poleCoefV5
      rw [if_pos ⟨rfl, (by decide)⟩, rem_all_false_at m, poleCoef_bot_eq hEb]
    simp_rw [hCbot] at h1'
    have h2' : (∑ m : Fin 5, ν k m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = 0 := by
      rw [Finset.sum_mul]
      have h3' : ∑ m : Fin 5, ν k m * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
          ∑ m : Fin 5, lam k m * (t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q))) :=
        Finset.sum_congr rfl fun m _ ↦ by simp only [hνdef]; ring
      rw [h3', ← h1']
    have h3' := (mul_eq_zero.mp h2').resolve_right hα
    rw [Fin.sum_univ_five] at h3'; exact h3'
  have hν_w3 : ∀ (k : Fin 4) (p q : Fin 5) (hpq : p < q),
      (if w3Miss p q k.succ = true then h (Fin.removeNth k.succ (w3Miss p q)) else 0) -
        (if w3Miss p q k.castSucc = true then h (Fin.removeNth k.castSucc (w3Miss p q)) else 0) =
      ν k p * a (q.pred (Fin.ne_zero_of_lt hpq)) + ν k q * a (p.castPred (Fin.ne_last_of_lt hpq)) := by
    intro k p q hpq
    have h1' := hlam k (Pi.single (w3Miss p q) (1 : K))
    have hlt : Cube.weight (w3Miss p q) < 4 := by
      have := w3Miss_wt_at p q hpq; omega
    rw [hup_single _ _ hlt, hup_single _ _ hlt] at h1'
    have hC : ∀ m : Fin 5, C m (Pi.single (w3Miss p q) (1 : K)) =
        if m = p then (ζ - f) * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq)))
          (pderiv top4V Q))
        else if m = q then (ζ - f) * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq)))
          (pderiv top4V Q))
        else 0 := fun m ↦ by
      rw [show C m (Pi.single (w3Miss p q) (1 : K)) = poleCoefV5 Q x ζ m (w3Miss p q) from
        poleCons_single Q x ζ m (w3Miss p q)]
      exact poleCoefV5_w3Miss_of_E3 hE3 ζ p q m hpq
    simp_rw [hC] at h1'
    have hne : p ≠ q := ne_of_lt hpq
    rw [Finset.sum_eq_add p q hne] at h1'
    · simp only [↓reduceIte, hne, Ne.symm hne] at h1'
      rw [h1']; simp only [hνdef, hadef, htdef]; ring
    · intro m _ ⟨hm1, hm2⟩; simp [hm1, hm2]
    · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro hq; exact absurd (Finset.mem_univ q) hq
  obtain ⟨_, _, _, hz3, _⟩ := solve_equal_t_w3_equations hν_sum hν_w3
  obtain ⟨hw03, hw13, hw23⟩ := hz3 h3
  have hp01 : h (pairV 0 1) = 0 := by rwa [show pairV 0 1 = w2Miss 2 3 by decide]
  have hp02 : h (pairV 0 2) = 0 := by rwa [show pairV 0 2 = w2Miss 1 3 by decide]
  have hp12 : h (pairV 1 2) = 0 := by rwa [show pairV 1 2 = w2Miss 0 3 by decide]
  -- Extract the exact w3 equations for k = 0, 1, 2
  have ha_eq : a 0 = a0 ∧ a 1 = -a0 ∧ a 2 = a0 ∧ a 3 = 0 := ⟨h0, h1, h2, h3⟩
  have w3eq : ∀ (k : Fin 4) (p q : Fin 5) (hpq : p < q),
      (if w3Miss p q k.succ = true then h (Fin.removeNth k.succ (w3Miss p q)) else 0) -
        (if w3Miss p q k.castSucc = true then h (Fin.removeNth k.castSucc (w3Miss p q)) else 0) =
      ν k p * a (q.pred (Fin.ne_zero_of_lt hpq)) + ν k q * a (p.castPred (Fin.ne_last_of_lt hpq)) := hν_w3
  -- From k = 0: ν 0 4 = 0, ν 0 2 = -ν 0 3, ν 0 0 + ν 0 1 = 0, h (pairV 2 3) = -a0 * (ν 0 0 + ν 0 3)
  have e001 := w3eq 0 0 1 (by decide)
  have e002 := w3eq 0 0 2 (by decide)
  have e023 := w3eq 0 2 3 (by decide)
  have e024 := w3eq 0 2 4 (by decide)
  have e101 := w3eq 1 0 1 (by decide)
  have e103 := w3eq 1 0 3 (by decide)
  have e104 := w3eq 1 0 4 (by decide)
  have e112 := w3eq 1 1 2 (by decide)
  have e113 := w3eq 1 1 3 (by decide)
  have e201 := w3eq 2 0 1 (by decide)
  have e202 := w3eq 2 0 2 (by decide)
  have e212 := w3eq 2 1 2 (by decide)
  have e214 := w3eq 2 1 4 (by decide)
  have e223 := w3eq 2 2 3 (by decide)
  have r002 : Fin.removeNth (0 : Fin 4).succ (w3Miss 0 2) = pairV 2 3 := by decide
  have r101 : Fin.removeNth (1 : Fin 4).succ (w3Miss 0 1) = pairV 2 3 := by decide
  have r113 : Fin.removeNth (1 : Fin 4).succ (w3Miss 1 3) = pairV 0 3 := by decide
  have r202 : Fin.removeNth (2 : Fin 4).succ (w3Miss 0 2) = pairV 1 3 := by decide
  have r212 : Fin.removeNth (2 : Fin 4).succ (w3Miss 1 2) = pairV 0 3 := by decide
  simp only [show w3Miss 0 1 (0 : Fin 4).succ = false by decide,
    show w3Miss 0 1 (0 : Fin 4).castSucc = false by decide,
    fin5_pred_1, fin5_castPred_0,
    Bool.false_eq_true, ↓reduceIte, sub_self, ha_eq] at e001
  simp only [show w3Miss 0 2 (0 : Fin 4).succ = true by decide,
    show w3Miss 0 2 (0 : Fin 4).castSucc = false by decide, r002,
    fin5_pred_2, fin5_castPred_0,
    Bool.false_eq_true, ↓reduceIte, sub_zero, ha_eq] at e002
  simp only [show w3Miss 2 3 (0 : Fin 4).succ = true by decide,
    show w3Miss 2 3 (0 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (0 : Fin 4).succ (w3Miss 2 3) = Fin.removeNth (0 : Fin 4).castSucc (w3Miss 2 3) by decide,
    fin5_pred_3, fin5_castPred_2,
    ↓reduceIte, sub_self, ha_eq] at e023
  simp only [show w3Miss 2 4 (0 : Fin 4).succ = true by decide,
    show w3Miss 2 4 (0 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (0 : Fin 4).succ (w3Miss 2 4) = Fin.removeNth (0 : Fin 4).castSucc (w3Miss 2 4) by decide,
    fin5_pred_4, fin5_castPred_2,
    ↓reduceIte, sub_self, ha_eq] at e024
  simp only [show w3Miss 0 1 (1 : Fin 4).succ = true by decide,
    show w3Miss 0 1 (1 : Fin 4).castSucc = false by decide, r101,
    fin5_pred_1, fin5_castPred_0,
    Bool.false_eq_true, ↓reduceIte, sub_zero, ha_eq] at e101
  simp only [show w3Miss 0 3 (1 : Fin 4).succ = true by decide,
    show w3Miss 0 3 (1 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (1 : Fin 4).succ (w3Miss 0 3) = Fin.removeNth (1 : Fin 4).castSucc (w3Miss 0 3) by decide,
    fin5_pred_3, fin5_castPred_0,
    ↓reduceIte, sub_self, ha_eq] at e103
  simp only [show w3Miss 0 4 (1 : Fin 4).succ = true by decide,
    show w3Miss 0 4 (1 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (1 : Fin 4).succ (w3Miss 0 4) = Fin.removeNth (1 : Fin 4).castSucc (w3Miss 0 4) by decide,
    fin5_pred_4, fin5_castPred_0,
    ↓reduceIte, sub_self, ha_eq] at e104
  simp only [show w3Miss 1 2 (1 : Fin 4).succ = false by decide,
    show w3Miss 1 2 (1 : Fin 4).castSucc = false by decide,
    fin5_pred_2, fin5_castPred_1,
    Bool.false_eq_true, ↓reduceIte, sub_self, ha_eq] at e112
  simp only [show w3Miss 1 3 (1 : Fin 4).succ = true by decide,
    show w3Miss 1 3 (1 : Fin 4).castSucc = false by decide, r113,
    fin5_pred_3, fin5_castPred_1,
    Bool.false_eq_true, ↓reduceIte, sub_zero, ha_eq] at e113
  simp only [show w3Miss 0 1 (2 : Fin 4).succ = true by decide,
    show w3Miss 0 1 (2 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (2 : Fin 4).succ (w3Miss 0 1) = Fin.removeNth (2 : Fin 4).castSucc (w3Miss 0 1) by decide,
    fin5_pred_1, fin5_castPred_0,
    ↓reduceIte, sub_self, ha_eq] at e201
  simp only [show w3Miss 0 2 (2 : Fin 4).succ = true by decide,
    show w3Miss 0 2 (2 : Fin 4).castSucc = false by decide, r202,
    fin5_pred_2, fin5_castPred_0,
    Bool.false_eq_true, ↓reduceIte, sub_zero, ha_eq] at e202
  simp only [show w3Miss 1 2 (2 : Fin 4).succ = true by decide,
    show w3Miss 1 2 (2 : Fin 4).castSucc = false by decide, r212,
    fin5_pred_2, fin5_castPred_1,
    Bool.false_eq_true, ↓reduceIte, sub_zero, ha_eq] at e212
  simp only [show w3Miss 1 4 (2 : Fin 4).succ = true by decide,
    show w3Miss 1 4 (2 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (2 : Fin 4).succ (w3Miss 1 4) = Fin.removeNth (2 : Fin 4).castSucc (w3Miss 1 4) by decide,
    fin5_pred_4, fin5_castPred_1,
    ↓reduceIte, sub_self, ha_eq] at e214
  simp only [show w3Miss 2 3 (2 : Fin 4).succ = false by decide,
    show w3Miss 2 3 (2 : Fin 4).castSucc = false by decide,
    fin5_pred_3, fin5_castPred_2,
    Bool.false_eq_true, ↓reduceIte, sub_self, ha_eq] at e223
  have hn04 : ν 0 4 = 0 := (mul_eq_zero.mp (by linear_combination -e024 : ν 0 4 * a0 = 0)).resolve_right ha0
  have hn02 : ν 0 2 = -ν 0 3 := by
    have := (mul_eq_zero.mp (by linear_combination -e023 : (ν 0 2 + ν 0 3) * a0 = 0)).resolve_right ha0
    linear_combination this
  have hn01 : ν 0 1 = -ν 0 0 := by
    have := (mul_eq_zero.mp (by linear_combination -e001 : (ν 0 0 + ν 0 1) * a0 = 0)).resolve_right ha0
    linear_combination this
  have hn00 : a0 * ν 0 0 = -h (pairV 2 3) - a0 * ν 0 3 := by
    linear_combination e002 + a0 * hn02
  have hn14 : ν 1 4 = 0 := (mul_eq_zero.mp (by linear_combination -e104 : ν 1 4 * a0 = 0)).resolve_right ha0
  have hn10 : ν 1 0 = -ν 1 3 := by
    have := (mul_eq_zero.mp (by linear_combination -e103 : (ν 1 0 + ν 1 3) * a0 = 0)).resolve_right ha0
    linear_combination this
  have hn12 : ν 1 2 = -ν 1 1 := by
    have := (mul_eq_zero.mp (by linear_combination e112 : (ν 1 1 + ν 1 2) * a0 = 0)).resolve_right ha0
    linear_combination this
  have hn11 : a0 * ν 1 1 = h (pairV 2 3) + a0 * ν 1 3 := by
    linear_combination -e101 - a0 * hn10
  have hh03 : h (pairV 0 3) = h (pairV 2 3) := by linear_combination e113 + hn11
  have hn24 : ν 2 4 = 0 := (mul_eq_zero.mp (by linear_combination e214 : ν 2 4 * a0 = 0)).resolve_right ha0
  have hn21 : ν 2 1 = -ν 2 0 := by
    have := (mul_eq_zero.mp (by linear_combination -e201 : (ν 2 0 + ν 2 1) * a0 = 0)).resolve_right ha0
    linear_combination this
  have hn22 : ν 2 2 = -ν 2 3 := by
    have := (mul_eq_zero.mp (by linear_combination -e223 : (ν 2 2 + ν 2 3) * a0 = 0)).resolve_right ha0
    linear_combination this
  have hn20 : a0 * ν 2 0 = h (pairV 2 3) - a0 * ν 2 3 := by
    linear_combination -e212 + hh03 + a0 * hn21 + a0 * hn22
  -- Weight-2 test helper on `S₂ = v5Of [i, 4]`
  have w2eq : ∀ (k : Fin 4) (S₂ : Vertex 5), Cube.weight S₂ < 4 →
      t * ((if S₂ k.succ = true then h (Fin.removeNth k.succ S₂) else 0) -
           (if S₂ k.castSucc = true then h (Fin.removeNth k.castSucc S₂) else 0)) =
      ∑ m : Fin 5, ν k m * poleCoefV5 Q x ζ m S₂ := by
    intro k S₂ hlt
    have h1' := hlam k (Pi.single S₂ (1 : K))
    rw [hup_single _ _ hlt, hup_single _ _ hlt] at h1'
    have hC' : ∀ m : Fin 5, C m (Pi.single S₂ (1 : K)) = poleCoefV5 Q x ζ m S₂ :=
      fun m ↦ poleCons_single Q x ζ m S₂
    simp_rw [hC'] at h1'
    have hmul := congrArg (t * ·) h1'
    rw [Finset.mul_sum] at hmul
    rw [hmul]; refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [hνdef]; ring
  -- Evaluate on (k=0, [0,4]), (k=0, [2,4]), (k=1, [0,4]), (k=1, [1,4]), (k=1, [3,4]), (k=2, [0,4]), (k=2, [2,4])
  have q004 := w2eq 0 (v5Of [0, 4]) (by decide)
  have q024 := w2eq 0 (v5Of [2, 4]) (by decide)
  have q104 := w2eq 1 (v5Of [0, 4]) (by decide)
  have q114 := w2eq 1 (v5Of [1, 4]) (by decide)
  have q134 := w2eq 1 (v5Of [3, 4]) (by decide)
  have q204 := w2eq 2 (v5Of [0, 4]) (by decide)
  have q224 := w2eq 2 (v5Of [2, 4]) (by decide)
  rw [Fin.sum_univ_five] at q004 q024 q104 q114 q134 q204 q224
  -- Reduce each of the 7 weight-2 equations cleanly!
  have e_004 : -t * h (singV 3) = (ν 0 1 + ν 0 2 + ν 0 3) * poleCoef Q x ζ (pairV 0 3) := by
    rw [show (v5Of [0, 4] : Vertex 5) (0 : Fin 4).succ = false by decide,
      show (v5Of [0, 4] : Vertex 5) (0 : Fin 4).castSucc = true by decide,
      show Fin.removeNth (0 : Fin 4).castSucc (v5Of [0, 4]) = singV 3 by decide,
      poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 4]) (by decide)] at q004
    simp only [Bool.false_eq_true, ↓reduceIte] at q004; linear_combination q004
  have e_024 : 0 = (ν 0 0 + ν 0 1) * poleCoef Q x ζ (pairV 1 3) + ν 0 3 * poleCoef Q x ζ (pairV 2 3) := by
    rw [show (v5Of [2, 4] : Vertex 5) (0 : Fin 4).succ = false by decide,
      show (v5Of [2, 4] : Vertex 5) (0 : Fin 4).castSucc = false by decide,
      poleCoefV5_eq_of_false Q x ζ 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 4]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 4]) (by decide)] at q024
    simp only [Bool.false_eq_true, ↓reduceIte] at q024; linear_combination q024
  have e_104 : 0 = (ν 1 1 + ν 1 2 + ν 1 3) * poleCoef Q x ζ (pairV 0 3) := by
    rw [show (v5Of [0, 4] : Vertex 5) (1 : Fin 4).succ = false by decide,
      show (v5Of [0, 4] : Vertex 5) (1 : Fin 4).castSucc = false by decide,
      poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 4]) (by decide)] at q104
    simp only [Bool.false_eq_true, ↓reduceIte] at q104; linear_combination q104
  have e_114 : -t * h (singV 3) = ν 1 0 * poleCoef Q x ζ (pairV 0 3) +
      (ν 1 2 + ν 1 3) * poleCoef Q x ζ (pairV 1 3) := by
    rw [show (v5Of [1, 4] : Vertex 5) (1 : Fin 4).succ = false by decide,
      show (v5Of [1, 4] : Vertex 5) (1 : Fin 4).castSucc = true by decide,
      show Fin.removeNth (1 : Fin 4).castSucc (v5Of [1, 4]) = singV 3 by decide,
      poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 4]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [1, 4]) (by decide)] at q114
    simp only [Bool.false_eq_true, ↓reduceIte] at q114; linear_combination q114
  have e_134 : 0 = (ν 1 0 + ν 1 1 + ν 1 2) * poleCoef Q x ζ (pairV 2 3) := by
    rw [show (v5Of [3, 4] : Vertex 5) (1 : Fin 4).succ = false by decide,
      show (v5Of [3, 4] : Vertex 5) (1 : Fin 4).castSucc = false by decide,
      poleCoefV5_eq_of_false Q x ζ 0 (v5Of [3, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 1 (v5Of [3, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [3, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [3, 4]) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [3, 4]) (by decide)] at q134
    simp only [Bool.false_eq_true, ↓reduceIte] at q134; linear_combination q134
  have e_204 : 0 = (ν 2 1 + ν 2 2 + ν 2 3) * poleCoef Q x ζ (pairV 0 3) := by
    rw [show (v5Of [0, 4] : Vertex 5) (2 : Fin 4).succ = false by decide,
      show (v5Of [0, 4] : Vertex 5) (2 : Fin 4).castSucc = false by decide,
      poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 4]) (by decide)] at q204
    simp only [Bool.false_eq_true, ↓reduceIte] at q204; linear_combination q204
  have e_224 : -t * h (singV 3) = (ν 2 0 + ν 2 1) * poleCoef Q x ζ (pairV 1 3) +
      ν 2 3 * poleCoef Q x ζ (pairV 2 3) := by
    rw [show (v5Of [2, 4] : Vertex 5) (2 : Fin 4).succ = false by decide,
      show (v5Of [2, 4] : Vertex 5) (2 : Fin 4).castSucc = true by decide,
      show Fin.removeNth (2 : Fin 4).castSucc (v5Of [2, 4]) = singV 3 by decide,
      poleCoefV5_eq_of_false Q x ζ 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 4]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 4]) (by decide)] at q224
    simp only [Bool.false_eq_true, ↓reduceIte] at q224; linear_combination q224
  refine ⟨hp01, hp02, hp12, hh03, fun hM23 ↦ ?_, fun hM03 ↦ ?_⟩
  · have hc0 : ν 0 3 = 0 := by
      have : ν 0 3 * poleCoef Q x ζ (pairV 2 3) = 0 := by
        linear_combination -e_024 - poleCoef Q x ζ (pairV 1 3) * hn01
      exact (mul_eq_zero.mp this).resolve_right hM23
    have hc1 : ν 1 3 = 0 := by
      have : (-ν 1 3) * poleCoef Q x ζ (pairV 2 3) = 0 := by
        linear_combination -e_134 - poleCoef Q x ζ (pairV 2 3) * (hn10 + hn12)
      exact neg_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hM23)
    have hmul : (poleCoef Q x ζ (pairV 0 3) + poleCoef Q x ζ (pairV 1 3)) * h (pairV 2 3) = 0 := by
      linear_combination -a0 * (e_004 - e_114) +
        poleCoef Q x ζ (pairV 0 3) * (hn00 - a0 * hn01 - a0 * hn02 + a0 * hn10 - a0 * hc0 - a0 * hc1) +
        poleCoef Q x ζ (pairV 1 3) * (-hn11 + a0 * hn12)
    exact hmul
  · have hc1 : ν 1 3 = 0 := by
      have : ν 1 3 * poleCoef Q x ζ (pairV 0 3) = 0 := by
        linear_combination -e_104 - poleCoef Q x ζ (pairV 0 3) * hn12
      exact (mul_eq_zero.mp this).resolve_right hM03
    have hc2 : a0 * ν 2 3 = h (pairV 2 3) := by
      have : (-ν 2 0) * poleCoef Q x ζ (pairV 0 3) = 0 := by
        linear_combination -e_204 - poleCoef Q x ζ (pairV 0 3) * (hn21 + hn22)
      have hn20z : ν 2 0 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hM03)
      linear_combination hn20 - a0 * hn20z
    have hmul : (poleCoef Q x ζ (pairV 1 3) + poleCoef Q x ζ (pairV 2 3)) * h (pairV 2 3) = 0 := by
      linear_combination -a0 * (e_224 - e_114) +
        poleCoef Q x ζ (pairV 0 3) * (a0 * hn10 - a0 * hc1) +
        poleCoef Q x ζ (pairV 1 3) * (-hn11 - a0 * hn21 + a0 * hn12) -
        poleCoef Q x ζ (pairV 2 3) * hc2
    exact hmul

/-- Mirror of `alt1_equal_t_hfib_vanish` for `altTriple2` (`a = (0, a₁, -a₁, a₁), a₁ ≠ 0`). -/
private theorem alt2_equal_t_hfib_vanish [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (f ζ c : K) (hζf : ζ ≠ f)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0)
    (hA : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0)
    (η : Vertex 5 → K) (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0)
    (hlim : ∀ m : Fin 5, poleLim Q x η m = ζ)
    {a1 : K} (ha1 : a1 ≠ 0)
    (h0 : eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) = 0)
    (h1 : eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) = a1)
    (h2 : eval (poleZ x) (pderiv (lagW3 2) (pderiv top4V Q)) = -a1)
    (h3 : eval (poleZ x) (pderiv (lagW3 3) (pderiv top4V Q)) = a1) :
    let h := fun v : Vertex 4 ↦ eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv v (topAt c Q))
    h (pairV 1 2) = 0 ∧ h (pairV 1 3) = 0 ∧ h (pairV 2 3) = 0 ∧
    h (pairV 0 1) = h (pairV 0 3) ∧
    (poleCoef Q x ζ (pairV 0 3) ≠ 0 →
      (poleCoef Q x ζ (pairV 0 1) + poleCoef Q x ζ (pairV 0 2)) * h (pairV 0 3) = 0) ∧
    (poleCoef Q x ζ (pairV 0 1) ≠ 0 →
      (poleCoef Q x ζ (pairV 0 2) + poleCoef Q x ζ (pairV 0 3)) * h (pairV 0 3) = 0) := by
  classical
  dsimp only
  set h : Vertex 4 → K := fun v ↦ eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv v (topAt c Q)) with hhdef
  set a : Fin 4 → K := fun r ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) with hadef
  have hlimf : poleLim Q x η = fun _ ↦ ζ := funext hlim
  have hU : ∀ k : Fin 5, upLim Q x (poleLim Q x η) k = poleZ ![x 1, x 2, x 3, ζ] := fun k ↦ by
    rw [hlimf, upLim_const]
  have htGrad_eq : ∀ (k : Fin 5) (v : Vertex 4), tGrad Q x η c k v = h v := fun k v ↦ by
    unfold tGrad; rw [hU]
  have htSlope_eq : ∀ k : Fin 5, tSlope Q x η k = eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) :=
    fun k ↦ by unfold tSlope; rw [hU]
  obtain ⟨hgrad0, hfib⟩ := fibre_firstOrder_of_profile hMA hcross x hA0 hB0 η hN c hprof
  set C : Fin 5 → (Vertex 5 → K) →ₗ[K] K := fun m ↦ poleConsLin Q x ζ m
  have hex_lam : ∀ k : Fin 4, ∃ lam : Fin 5 → K, ∀ Δ : Vertex 5 → K,
      (∑ v, h v * upVel Δ k.succ v) - (∑ v, h v * upVel Δ k.castSucc v) =
        ∑ m : Fin 5, lam m * C m Δ := by
    intro k
    let Lk : (Vertex 5 → K) →ₗ[K] K :=
      { toFun := fun Δ ↦ (∑ v, h v * upVel Δ k.succ v) - (∑ v, h v * upVel Δ k.castSucc v)
        map_add' := fun Δ₁ Δ₂ ↦ by
          have hs : ∀ j : Fin 5, ∑ v, h v * upVel (Δ₁ + Δ₂) j v =
              (∑ v, h v * upVel Δ₁ j v) + (∑ v, h v * upVel Δ₂ j v) := by
            intro j; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hu := upVel_lin Δ₁ Δ₂ 1 j v; simp only [one_mul] at hu
            change h v * upVel (fun S ↦ Δ₁ S + Δ₂ S) j v = _; rw [hu]; ring
          rw [hs, hs]; ring
        map_smul' := fun s Δ ↦ by
          have hs : ∀ j : Fin 5, ∑ v, h v * upVel (s • Δ) j v = s * ∑ v, h v * upVel Δ j v := by
            intro j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hu := upVel_lin (fun _ ↦ (0 : K)) Δ s j v
            have h0' : upVel (fun _ ↦ (0 : K)) j v = 0 := by simp [upVel]
            rw [h0', zero_add] at hu
            change h v * upVel (fun S ↦ s * Δ S) j v = _
            have hfun : (fun S ↦ (0 : K) + s * Δ S) = fun S ↦ s * Δ S := by funext S; ring
            rw [hfun] at hu; rw [hu]; ring
          simp only [RingHom.id_apply, smul_eq_mul, hs]; ring }
    have hkerL : ∀ Δ : Vertex 5 → K, (∀ m ∈ (Finset.univ : Finset (Fin 5)), C m Δ = 0) → Lk Δ = 0 := by
      intro Δ hΔ
      have hf := hfib Δ (fun m ↦ by rw [hlim m]; exact hΔ m (Finset.mem_univ m)) k.succ k.castSucc
      simp_rw [htGrad_eq, htSlope_eq] at hf
      have hsub : ((∑ v, h v * upVel Δ k.succ v) - (∑ v, h v * upVel Δ k.castSucc v)) *
          eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) = 0 := by linear_combination hf
      exact (mul_eq_zero.mp hsub).resolve_right hA
    obtain ⟨lam, _, hlam⟩ := linear_form_mem_span_of_ker_le Finset.univ C Lk hkerL
    exact ⟨lam, hlam⟩
  choose lam hlam using hex_lam
  set t : K := ζ - f with htdef
  set ν : Fin 4 → Fin 5 → K := fun k m ↦ t * lam k m with hνdef
  have hup_single : ∀ (j : Fin 5) (S : Vertex 5), Cube.weight S < 4 →
      ∑ v, h v * upVel (Pi.single S (1 : K)) j v =
        if S j = true then h (Fin.removeNth j S) else 0 := by
    intro j S hlt
    by_cases hSj : S j = true
    · rw [if_pos hSj, Finset.sum_eq_single (Fin.removeNth j S)]
      · have hins : (Fin.insertNth j true (Fin.removeNth j S) : Vertex 5) = S := by
          funext i; by_cases hi : i = j
          · subst hi; simp [hSj]
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
            simp [Fin.insertNth_apply_succAbove, Fin.removeNth]
        unfold upVel; rw [hins, if_pos hlt, Pi.single_eq_same, mul_one]
      · intro v _ hne
        have hSne : (Fin.insertNth j true v : Vertex 5) ≠ S := fun heq ↦ hne (by rw [← heq]; simp)
        unfold upVel; split_ifs
        · rw [Pi.single_eq_of_ne hSne, mul_zero]
        · rw [mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [if_neg hSj]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hSne : (Fin.insertNth j true v : Vertex 5) ≠ S := fun heq ↦ by
        have h1' : (Fin.insertNth j true v : Vertex 5) j = true := by simp
        rw [heq] at h1'; exact hSj h1'
      unfold upVel; split_ifs
      · rw [Pi.single_eq_of_ne hSne, mul_zero]
      · rw [mul_zero]
  have hν_sum : ∀ k : Fin 4, ν k 0 + ν k 1 + ν k 2 + ν k 3 + ν k 4 = 0 := by
    intro k
    have h1' := hlam k (Pi.single (fun _ ↦ false) (1 : K))
    rw [hup_single _ _ (by decide), hup_single _ _ (by decide)] at h1'
    simp only [Bool.false_eq_true, ↓reduceIte, sub_self] at h1'
    have hCbot : ∀ m : Fin 5, C m (Pi.single (fun _ ↦ false) (1 : K)) =
        t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
      change poleM Q x (Pi.single (fun _ ↦ false) 1) m + ζ * poleN Q x (Pi.single (fun _ ↦ false) 1) m = _
      rw [poleCons_single]; unfold poleCoefV5
      rw [if_pos ⟨rfl, (by decide)⟩, rem_all_false_at m, poleCoef_bot_eq hEb]
    simp_rw [hCbot] at h1'
    have h2' : (∑ m : Fin 5, ν k m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = 0 := by
      rw [Finset.sum_mul]
      have h3' : ∑ m : Fin 5, ν k m * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
          ∑ m : Fin 5, lam k m * (t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q))) :=
        Finset.sum_congr rfl fun m _ ↦ by simp only [hνdef]; ring
      rw [h3', ← h1']
    have h3' := (mul_eq_zero.mp h2').resolve_right hα
    rw [Fin.sum_univ_five] at h3'; exact h3'
  have hν_w3 : ∀ (k : Fin 4) (p q : Fin 5) (hpq : p < q),
      (if w3Miss p q k.succ = true then h (Fin.removeNth k.succ (w3Miss p q)) else 0) -
        (if w3Miss p q k.castSucc = true then h (Fin.removeNth k.castSucc (w3Miss p q)) else 0) =
      ν k p * a (q.pred (Fin.ne_zero_of_lt hpq)) + ν k q * a (p.castPred (Fin.ne_last_of_lt hpq)) := by
    intro k p q hpq
    have h1' := hlam k (Pi.single (w3Miss p q) (1 : K))
    have hlt : Cube.weight (w3Miss p q) < 4 := by
      have := w3Miss_wt_at p q hpq; omega
    rw [hup_single _ _ hlt, hup_single _ _ hlt] at h1'
    have hC : ∀ m : Fin 5, C m (Pi.single (w3Miss p q) (1 : K)) =
        if m = p then (ζ - f) * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq)))
          (pderiv top4V Q))
        else if m = q then (ζ - f) * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq)))
          (pderiv top4V Q))
        else 0 := fun m ↦ by
      rw [show C m (Pi.single (w3Miss p q) (1 : K)) = poleCoefV5 Q x ζ m (w3Miss p q) from
        poleCons_single Q x ζ m (w3Miss p q)]
      exact poleCoefV5_w3Miss_of_E3 hE3 ζ p q m hpq
    simp_rw [hC] at h1'
    have hne : p ≠ q := ne_of_lt hpq
    rw [Finset.sum_eq_add p q hne] at h1'
    · simp only [↓reduceIte, hne, Ne.symm hne] at h1'
      rw [h1']; simp only [hνdef, hadef, htdef]; ring
    · intro m _ ⟨hm1, hm2⟩; simp [hm1, hm2]
    · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro hq; exact absurd (Finset.mem_univ q) hq
  obtain ⟨hz0, _, _, _, _⟩ := solve_equal_t_w3_equations hν_sum hν_w3
  obtain ⟨hw01, hw02, hw03⟩ := hz0 h0
  have hp23 : h (pairV 2 3) = 0 := by rwa [show pairV 2 3 = w2Miss 0 1 by decide]
  have hp13 : h (pairV 1 3) = 0 := by rwa [show pairV 1 3 = w2Miss 0 2 by decide]
  have hp12 : h (pairV 1 2) = 0 := by rwa [show pairV 1 2 = w2Miss 0 3 by decide]
  have ha_eq : a 0 = 0 ∧ a 1 = a1 ∧ a 2 = -a1 ∧ a 3 = a1 := ⟨h0, h1, h2, h3⟩
  have e103 := hν_w3 1 0 3 (by decide)
  have e112 := hν_w3 1 1 2 (by decide)
  have e113 := hν_w3 1 1 3 (by decide)
  have e134 := hν_w3 1 3 4 (by decide)
  have e204 := hν_w3 2 0 4 (by decide)
  have e212 := hν_w3 2 1 2 (by decide)
  have e214 := hν_w3 2 1 4 (by decide)
  have e223 := hν_w3 2 2 3 (by decide)
  have e224 := hν_w3 2 2 4 (by decide)
  have e302 := hν_w3 3 0 2 (by decide)
  have e312 := hν_w3 3 1 2 (by decide)
  have e323 := hν_w3 3 2 3 (by decide)
  have e334 := hν_w3 3 3 4 (by decide)
  have r113 : Fin.removeNth (1 : Fin 4).succ (w3Miss 1 3) = pairV 0 3 := by decide
  have r212 : Fin.removeNth (2 : Fin 4).succ (w3Miss 1 2) = pairV 0 3 := by decide
  have r224 : Fin.removeNth (2 : Fin 4).succ (w3Miss 2 4) = pairV 0 1 := by decide
  have r323 : Fin.removeNth (3 : Fin 4).succ (w3Miss 2 3) = pairV 0 1 := by decide
  simp only [show w3Miss 0 3 (1 : Fin 4).succ = true by decide,
    show w3Miss 0 3 (1 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (1 : Fin 4).succ (w3Miss 0 3) = Fin.removeNth (1 : Fin 4).castSucc (w3Miss 0 3) by decide,
    fin5_pred_3, fin5_castPred_0,
    ↓reduceIte, sub_self, ha_eq] at e103
  simp only [show w3Miss 1 2 (1 : Fin 4).succ = false by decide,
    show w3Miss 1 2 (1 : Fin 4).castSucc = false by decide,
    fin5_pred_2, fin5_castPred_1,
    Bool.false_eq_true, ↓reduceIte, sub_self, ha_eq] at e112
  simp only [show w3Miss 1 3 (1 : Fin 4).succ = true by decide,
    show w3Miss 1 3 (1 : Fin 4).castSucc = false by decide, r113,
    fin5_pred_3, fin5_castPred_1,
    Bool.false_eq_true, ↓reduceIte, sub_zero, ha_eq] at e113
  simp only [show w3Miss 3 4 (1 : Fin 4).succ = true by decide,
    show w3Miss 3 4 (1 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (1 : Fin 4).succ (w3Miss 3 4) = Fin.removeNth (1 : Fin 4).castSucc (w3Miss 3 4) by decide,
    fin5_pred_4, fin5_castPred_3,
    ↓reduceIte, sub_self, ha_eq] at e134
  simp only [show w3Miss 0 4 (2 : Fin 4).succ = true by decide,
    show w3Miss 0 4 (2 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (2 : Fin 4).succ (w3Miss 0 4) = Fin.removeNth (2 : Fin 4).castSucc (w3Miss 0 4) by decide,
    fin5_pred_4, fin5_castPred_0,
    ↓reduceIte, sub_self, ha_eq] at e204
  simp only [show w3Miss 1 2 (2 : Fin 4).succ = true by decide,
    show w3Miss 1 2 (2 : Fin 4).castSucc = false by decide, r212,
    fin5_pred_2, fin5_castPred_1,
    Bool.false_eq_true, ↓reduceIte, sub_zero, ha_eq] at e212
  simp only [show w3Miss 1 4 (2 : Fin 4).succ = true by decide,
    show w3Miss 1 4 (2 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (2 : Fin 4).succ (w3Miss 1 4) = Fin.removeNth (2 : Fin 4).castSucc (w3Miss 1 4) by decide,
    fin5_pred_4, fin5_castPred_1,
    ↓reduceIte, sub_self, ha_eq] at e214
  simp only [show w3Miss 2 3 (2 : Fin 4).succ = false by decide,
    show w3Miss 2 3 (2 : Fin 4).castSucc = false by decide,
    fin5_pred_3, fin5_castPred_2,
    Bool.false_eq_true, ↓reduceIte, sub_self, ha_eq] at e223
  simp only [show w3Miss 2 4 (2 : Fin 4).succ = true by decide,
    show w3Miss 2 4 (2 : Fin 4).castSucc = false by decide, r224,
    fin5_pred_4, fin5_castPred_2,
    Bool.false_eq_true, ↓reduceIte, sub_zero, ha_eq] at e224
  simp only [show w3Miss 0 2 (3 : Fin 4).succ = true by decide,
    show w3Miss 0 2 (3 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (3 : Fin 4).succ (w3Miss 0 2) = Fin.removeNth (3 : Fin 4).castSucc (w3Miss 0 2) by decide,
    fin5_pred_2, fin5_castPred_0,
    ↓reduceIte, sub_self, ha_eq] at e302
  simp only [show w3Miss 1 2 (3 : Fin 4).succ = true by decide,
    show w3Miss 1 2 (3 : Fin 4).castSucc = true by decide,
    show Fin.removeNth (3 : Fin 4).succ (w3Miss 1 2) = Fin.removeNth (3 : Fin 4).castSucc (w3Miss 1 2) by decide,
    fin5_pred_2, fin5_castPred_1,
    ↓reduceIte, sub_self, ha_eq] at e312
  simp only [show w3Miss 2 3 (3 : Fin 4).succ = true by decide,
    show w3Miss 2 3 (3 : Fin 4).castSucc = false by decide, r323,
    fin5_pred_3, fin5_castPred_2,
    Bool.false_eq_true, ↓reduceIte, sub_zero, ha_eq] at e323
  simp only [show w3Miss 3 4 (3 : Fin 4).succ = false by decide,
    show w3Miss 3 4 (3 : Fin 4).castSucc = false by decide,
    fin5_pred_4, fin5_castPred_3,
    Bool.false_eq_true, ↓reduceIte, sub_self, ha_eq] at e334
  have hn10 : ν 1 0 = 0 := (mul_eq_zero.mp (by linear_combination e103 : ν 1 0 * a1 = 0)).resolve_right ha1
  have hn12 : ν 1 2 = -ν 1 1 := by
    have := (mul_eq_zero.mp (by linear_combination -e112 : (ν 1 1 + ν 1 2) * a1 = 0)).resolve_right ha1
    linear_combination this
  have hn13 : ν 1 3 = -ν 1 4 := by
    have := (mul_eq_zero.mp (by linear_combination -e134 : (ν 1 3 + ν 1 4) * a1 = 0)).resolve_right ha1
    linear_combination this
  have hn11 : a1 * ν 1 1 = -h (pairV 0 3) - a1 * ν 1 4 := by linear_combination e113 + a1 * hn13
  have hn20 : ν 2 0 = 0 := (mul_eq_zero.mp (by linear_combination -e204 : ν 2 0 * a1 = 0)).resolve_right ha1
  have hn21 : ν 2 1 = -ν 2 4 := by
    have := (mul_eq_zero.mp (by linear_combination -e214 : (ν 2 1 + ν 2 4) * a1 = 0)).resolve_right ha1
    linear_combination this
  have hn23 : ν 2 3 = -ν 2 2 := by
    have := (mul_eq_zero.mp (by linear_combination e223 : (ν 2 2 + ν 2 3) * a1 = 0)).resolve_right ha1
    linear_combination this
  have hn22 : a1 * ν 2 2 = h (pairV 0 3) + a1 * ν 2 4 := by linear_combination -e212 - a1 * hn21
  have hh01 : h (pairV 0 1) = h (pairV 0 3) := by linear_combination e224 + hn22
  have hn30 : ν 3 0 = 0 := (mul_eq_zero.mp (by linear_combination -e302 : ν 3 0 * a1 = 0)).resolve_right ha1
  have hn32 : ν 3 2 = -ν 3 1 := by
    have := (mul_eq_zero.mp (by linear_combination -e312 : (ν 3 1 + ν 3 2) * a1 = 0)).resolve_right ha1
    linear_combination this
  have hn33 : ν 3 3 = -ν 3 4 := by
    have := (mul_eq_zero.mp (by linear_combination -e334 : (ν 3 3 + ν 3 4) * a1 = 0)).resolve_right ha1
    linear_combination this
  have hn31 : a1 * ν 3 1 = h (pairV 0 3) - a1 * ν 3 4 := by
    linear_combination -e323 + hh01 + a1 * hn32 + a1 * hn33
  have w2eq : ∀ (k : Fin 4) (S₂ : Vertex 5), Cube.weight S₂ < 4 →
      t * ((if S₂ k.succ = true then h (Fin.removeNth k.succ S₂) else 0) -
           (if S₂ k.castSucc = true then h (Fin.removeNth k.castSucc S₂) else 0)) =
      ∑ m : Fin 5, ν k m * poleCoefV5 Q x ζ m S₂ := by
    intro k S₂ hlt
    have h1' := hlam k (Pi.single S₂ (1 : K))
    rw [hup_single _ _ hlt, hup_single _ _ hlt] at h1'
    have hC' : ∀ m : Fin 5, C m (Pi.single S₂ (1 : K)) = poleCoefV5 Q x ζ m S₂ :=
      fun m ↦ poleCons_single Q x ζ m S₂
    simp_rw [hC'] at h1'
    have hmul := congrArg (t * ·) h1'
    rw [Finset.mul_sum] at hmul
    rw [hmul]; refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [hνdef]; ring
  have q101 := w2eq 1 (v5Of [0, 1]) (by decide)
  have q103 := w2eq 1 (v5Of [0, 3]) (by decide)
  have q201 := w2eq 2 (v5Of [0, 1]) (by decide)
  have q202 := w2eq 2 (v5Of [0, 2]) (by decide)
  have q204 := w2eq 2 (v5Of [0, 4]) (by decide)
  have q301 := w2eq 3 (v5Of [0, 1]) (by decide)
  have q303 := w2eq 3 (v5Of [0, 3]) (by decide)
  rw [Fin.sum_univ_five] at q101 q103 q201 q202 q204 q301 q303
  have e_101 : -t * h (singV 0) = (ν 1 2 + ν 1 3 + ν 1 4) * poleCoef Q x ζ (pairV 0 1) := by
    rw [show (v5Of [0, 1] : Vertex 5) (1 : Fin 4).succ = false by decide,
      show (v5Of [0, 1] : Vertex 5) (1 : Fin 4).castSucc = true by decide,
      show Fin.removeNth (1 : Fin 4).castSucc (v5Of [0, 1]) = singV 0 by decide,
      poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1]) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide)] at q101
    simp only [Bool.false_eq_true, ↓reduceIte] at q101; linear_combination q101
  have e_103 : 0 = (ν 1 1 + ν 1 2) * poleCoef Q x ζ (pairV 0 2) + ν 1 4 * poleCoef Q x ζ (pairV 0 3) := by
    rw [show (v5Of [0, 3] : Vertex 5) (1 : Fin 4).succ = false by decide,
      show (v5Of [0, 3] : Vertex 5) (1 : Fin 4).castSucc = false by decide,
      poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 3]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [0, 3]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide)] at q103
    simp only [Bool.false_eq_true, ↓reduceIte] at q103; linear_combination q103
  have e_201 : 0 = (ν 2 2 + ν 2 3 + ν 2 4) * poleCoef Q x ζ (pairV 0 1) := by
    rw [show (v5Of [0, 1] : Vertex 5) (2 : Fin 4).succ = false by decide,
      show (v5Of [0, 1] : Vertex 5) (2 : Fin 4).castSucc = false by decide,
      poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1]) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide)] at q201
    simp only [Bool.false_eq_true, ↓reduceIte] at q201; linear_combination q201
  have e_202 : -t * h (singV 0) = ν 2 1 * poleCoef Q x ζ (pairV 0 1) +
      (ν 2 3 + ν 2 4) * poleCoef Q x ζ (pairV 0 2) := by
    rw [show (v5Of [0, 2] : Vertex 5) (2 : Fin 4).succ = false by decide,
      show (v5Of [0, 2] : Vertex 5) (2 : Fin 4).castSucc = true by decide,
      show Fin.removeNth (2 : Fin 4).castSucc (v5Of [0, 2]) = singV 0 by decide,
      poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 2]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [0, 2]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide)] at q202
    simp only [Bool.false_eq_true, ↓reduceIte] at q202; linear_combination q202
  have e_204 : 0 = (ν 2 1 + ν 2 2 + ν 2 3) * poleCoef Q x ζ (pairV 0 3) := by
    rw [show (v5Of [0, 4] : Vertex 5) (2 : Fin 4).succ = false by decide,
      show (v5Of [0, 4] : Vertex 5) (2 : Fin 4).castSucc = false by decide,
      poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 4]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 4]) (by decide)] at q204
    simp only [Bool.false_eq_true, ↓reduceIte] at q204; linear_combination q204
  have e_301 : 0 = (ν 3 2 + ν 3 3 + ν 3 4) * poleCoef Q x ζ (pairV 0 1) := by
    rw [show (v5Of [0, 1] : Vertex 5) (3 : Fin 4).succ = false by decide,
      show (v5Of [0, 1] : Vertex 5) (3 : Fin 4).castSucc = false by decide,
      poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1]) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide)] at q301
    simp only [Bool.false_eq_true, ↓reduceIte] at q301; linear_combination q301
  have e_303 : -t * h (singV 0) = (ν 3 1 + ν 3 2) * poleCoef Q x ζ (pairV 0 2) +
      ν 3 4 * poleCoef Q x ζ (pairV 0 3) := by
    rw [show (v5Of [0, 3] : Vertex 5) (3 : Fin 4).succ = false by decide,
      show (v5Of [0, 3] : Vertex 5) (3 : Fin 4).castSucc = true by decide,
      show Fin.removeNth (3 : Fin 4).castSucc (v5Of [0, 3]) = singV 0 by decide,
      poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 3]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_of_false Q x ζ 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
      poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [0, 3]) (by decide),
      poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide)] at q303
    simp only [Bool.false_eq_true, ↓reduceIte] at q303; linear_combination q303
  refine ⟨hp12, hp13, hp23, hh01, fun hM03 ↦ ?_, fun hM01 ↦ ?_⟩
  · have hc1 : ν 1 4 = 0 := by
      have : ν 1 4 * poleCoef Q x ζ (pairV 0 3) = 0 := by
        linear_combination -e_103 - poleCoef Q x ζ (pairV 0 2) * hn12
      exact (mul_eq_zero.mp this).resolve_right hM03
    have hc2 : ν 2 4 = 0 := by
      have : (-ν 2 4) * poleCoef Q x ζ (pairV 0 3) = 0 := by
        linear_combination -e_204 - poleCoef Q x ζ (pairV 0 3) * (hn21 + hn23)
      exact neg_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hM03)
    linear_combination -a1 * (e_101 - e_202) +
      poleCoef Q x ζ (pairV 0 1) * (hn11 - a1 * hn12 - a1 * hn13 + a1 * hn21 - a1 * hc1 - a1 * hc2) +
      poleCoef Q x ζ (pairV 0 2) * (-hn22 + a1 * hn23)
  · have hc2 : ν 2 4 = 0 := by
      have : ν 2 4 * poleCoef Q x ζ (pairV 0 1) = 0 := by
        linear_combination -e_201 - poleCoef Q x ζ (pairV 0 1) * hn23
      exact (mul_eq_zero.mp this).resolve_right hM01
    have hc3 : a1 * ν 3 4 = h (pairV 0 3) := by
      have : (-ν 3 1) * poleCoef Q x ζ (pairV 0 1) = 0 := by
        linear_combination -e_301 - poleCoef Q x ζ (pairV 0 1) * (hn32 + hn33)
      have hn31z : ν 3 1 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hM01)
      linear_combination hn31 - a1 * hn31z
    linear_combination -a1 * (e_303 - e_202) +
      poleCoef Q x ζ (pairV 0 1) * (a1 * hn21 - a1 * hc2) +
      poleCoef Q x ζ (pairV 0 2) * (-hn22 - a1 * hn32 + a1 * hn23) -
      poleCoef Q x ζ (pairV 0 3) * hc3

/-! ### 3. Complete `altTriple1` (`a = (u, -u, u, 0)`) and `altTriple2` (`a = (0, u, -u, u)`) kills -/

set_option maxHeartbeats 2000000 in
/-- **Alternating triple 1 kill:** at any generic pole point with `a = (a₀, -a₀, a₀, 0)` (`a₀ ≠ 0`)
and `g₂ ≠ 0`, `PointKill Q x₀ x₁ x₂ x₃` holds unconditionally! -/
theorem altTriple1_cofinite_kill [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hg_ex : ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hgoodζ : ∃ ζ₀ : K, eval ![x₁, x₂, x₃, ζ₀] (allDegA Q) ≠ 0 ∧
      eval ![x₂, x₃, ζ₀] (allDegAlpha Q) ≠ 0)
    (halt : eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 3) (pderiv top4V Q)) = 0 ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 0) (pderiv top4V Q)) ≠ 0 ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 1) (pderiv top4V Q)) =
        -eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 0) (pderiv top4V Q)) ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 2) (pderiv top4V Q)) =
        eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 0) (pderiv top4V Q))) :
    PointKill Q x₀ x₁ x₂ x₃ := by
  classical
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃] with hxdef
  set DAb := layeredGradA Q x₀ x₁ x₂ x₃ bot4V with hDAb
  set DBb := layeredGradB Q x₀ x₁ x₂ x₃ bot4V with hDBb
  set f : K := -DBb / DAb with hfdef
  set a0 : K := eval (poleZ x) (pderiv (lagW3 0) (pderiv top4V Q)) with ha0def
  obtain ⟨ha3, ha0, ha1, ha2⟩ := halt
  have hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0 := by
    rw [hxdef, eval_poleZ_layeredGradA]; exact hDA
  obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  have hA0 : eval (poleZ x) (pderiv top4V Q) = 0 := by rw [hxdef, eval_poleZ_pderiv_top hMA]; exact hA0'
  have hB0 : eval (poleZ x) (killVarBT top4V Q) = 0 := by rw [hxdef, eval_poleZ_killVar hMA]; exact hB0'
  have hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
    rw [hxdef, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (by decide),
      ← hDAb, ← hDBb, hfdef]; field_simp [hDA]
  have hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) :=
    fun r ↦ poleGradE_lagW3_eq_neg_f hMA hΔ hW0R hT hgen x₃ hDA r
  set G : Vertex 4 → K := fun v ↦ poleCoef Q x f v with hGdef
  set D : Vertex 4 → K := fun v ↦ eval (poleZ x) (pderiv v (pderiv top4V Q)) with hDdef
  have hpc_eq : ∀ (z : K) (v : Vertex 4), poleCoef Q x z v = G v + (z - f) * D v := fun z v ↦ by
    simp only [G, D, poleCoef]; ring
  have hpc_w3 : ∀ (z : K) (r : Fin 4), poleCoef Q x z (lagW3 r) =
      (z - f) * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) := fun z r ↦ by
    unfold poleCoef; rw [hE3 r]; ring
  have hG_rel : ∀ v : Vertex 4, v ≠ top4V →
      DAb * G v = DAb * layeredGradB Q x₀ x₁ x₂ x₃ v - DBb * layeredGradA Q x₀ x₁ x₂ x₃ v := by
    intro v hv
    simp only [hGdef, poleCoef, hxdef, eval_poleZ_layeredGradB hMA _ _ _ _ _ hv,
      eval_poleZ_layeredGradA, hfdef]
    field_simp [hDA]; ring
  have hg_of_G : ∀ v : Vertex 4, Cube.weight v = 2 → G v ≠ 0 →
      DAb * layeredGradB Q x₀ x₁ x₂ x₃ v - DBb * layeredGradA Q x₀ x₁ x₂ x₃ v ≠ 0 := by
    intro v hv hGv
    have hvt : v ≠ top4V := fun h ↦ by rw [h] at hv; exact absurd hv (by decide)
    rw [← hG_rel v hvt]; exact mul_ne_zero hDA hGv
  have hsumG : G (pairV 0 1) + G (pairV 0 2) + G (pairV 0 3) +
      G (pairV 1 2) + G (pairV 1 3) + G (pairV 2 3) = 0 := by
    have hs := sum_g2_eq_zero_of_genericPole hMA hΔ hW0R hgen x₃ hDA
    have hfilt : (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = 2) =
        {pairV 0 1, pairV 0 2, pairV 0 3, pairV 1 2, pairV 1 3, pairV 2 3} := by decide
    rw [hfilt] at hs
    have hmul : DAb * (G (pairV 0 1) + G (pairV 0 2) + G (pairV 0 3) +
        G (pairV 1 2) + G (pairV 1 3) + G (pairV 2 3)) = 0 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at hs
      rw [mul_add, mul_add, mul_add, mul_add, mul_add,
        hG_rel (pairV 0 1) (by decide), hG_rel (pairV 0 2) (by decide),
        hG_rel (pairV 0 3) (by decide), hG_rel (pairV 1 2) (by decide),
        hG_rel (pairV 1 3) (by decide), hG_rel (pairV 2 3) (by decide)]
      linear_combination hs
    exact (mul_eq_zero.mp hmul).resolve_left hDA
  obtain ⟨v₂0, hv₂0, hgv₂0⟩ := hg_ex
  have hG_ne0 : G (pairV 0 1) ≠ 0 ∨ G (pairV 0 2) ≠ 0 ∨ G (pairV 0 3) ≠ 0 ∨
      G (pairV 1 2) ≠ 0 ∨ G (pairV 1 3) ≠ 0 ∨ G (pairV 2 3) ≠ 0 := by
    by_contra hall; push Not at hall
    have hG0 : G v₂0 = 0 := by
      rcases wt2_eq_pairV_at v₂0 hv₂0 with h | h | h | h | h | h
      · rw [h]; exact hall.1
      · rw [h]; exact hall.2.1
      · rw [h]; exact hall.2.2.1
      · rw [h]; exact hall.2.2.2.1
      · rw [h]; exact hall.2.2.2.2.1
      · rw [h]; exact hall.2.2.2.2.2
    have hvt : v₂0 ≠ top4V := fun h ↦ by rw [h] at hv₂0; exact absurd hv₂0 (by decide)
    apply hgv₂0; rw [← hG_rel v₂0 hvt, hG0, mul_zero]
  have hG_all0 : G (pairV 0 1) = 0 → G (pairV 0 2) = 0 → G (pairV 0 3) = 0 →
      G (pairV 1 2) = 0 → G (pairV 1 3) = 0 → G (pairV 2 3) = 0 → False := by
    intro a1 a2 a3 a4 a5 a6
    rcases hG_ne0 with h | h | h | h | h | h
    · exact h a1
    · exact h a2
    · exact h a3
    · exact h a4
    · exact h a5
    · exact h a6
  -- Standard bad0 set (roots of A and α, plus f)
  let qA : Polynomial K := aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegA Q)
  let qα : Polynomial K := aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegAlpha Q)
  have hqA_eval : ∀ z : K, qA.eval z = eval ![x₁, x₂, x₃, z] (allDegA Q) := eval_aeval_4_at (allDegA Q) x₁ x₂ x₃
  have hqα_eval : ∀ z : K, qα.eval z = eval ![x₂, x₃, z] (allDegAlpha Q) := eval_aeval_3_at (allDegAlpha Q) x₂ x₃
  obtain ⟨ζ₀, hζ₀A, hζ₀α⟩ := hgoodζ
  have hqA0 : qA ≠ 0 := fun h ↦ hζ₀A (by rw [← hqA_eval, h, Polynomial.eval_zero])
  have hqα0 : qα ≠ 0 := fun h ↦ hζ₀α (by rw [← hqα_eval, h, Polynomial.eval_zero])
  set bad0 : Finset K := insert f (qA.roots.toFinset ∪ qα.roots.toFinset)
  have hgood0 : ∀ ζ : K, ζ ∉ bad0 →
      ζ ≠ f ∧ eval ![x₁, x₂, x₃, ζ] (allDegA Q) ≠ 0 ∧ eval ![x₂, x₃, ζ] (allDegAlpha Q) ≠ 0 := by
    intro ζ hζ
    refine ⟨fun h ↦ hζ (by rw [h]; exact Finset.mem_insert_self _ _), fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · exact hζ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqA0).mpr (by change qA.eval ζ = 0; rw [hqA_eval]; exact h0)))))
    · exact hζ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqα0).mpr (by change qα.eval ζ = 0; rw [hqα_eval]; exact h0)))))
  -- Helper: if 5-of-5 equal-ζ exists_eta holds for all ζ ∉ bad_e, KILLED immediately via `alt1_equal_t_hfib_vanish`!
  have hkill_equal_t : (∃ bad_e : Finset K, ∀ ζ : K, ζ ∉ bad_e →
      ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧ (∀ m : Fin 5, poleLim Q x η m = ζ)) →
      PointKill Q x₀ x₁ x₂ x₃ := by
    rintro ⟨bad_e, hex_e⟩
    have hkill_v2 : ∀ (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2) (hGv : G v₂ ≠ 0)
        (bad_extra : Finset K)
        (hh : ∀ (ζ c : K) (η : Vertex 5 → K), ζ ∉ bad_extra → ζ ∉ bad0 →
          (∀ m, poleN Q x η m ≠ 0) → (∀ m, poleLim Q x η m = ζ) →
          (∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
            (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0) →
          eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv v₂ (topAt c Q)) = 0),
        PointKill Q x₀ x₁ x₂ x₃ := by
      intro v₂ hv₂ hGv bad_extra hh
      refine ⟨bad0 ∪ bad_e ∪ bad_extra, fun ζ hζ ↦ Or.inl ⟨v₂, hv₂, hg_of_G v₂ hv₂ hGv, ?_⟩⟩
      have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hζe : ζ ∉ bad_e := fun h ↦ hζ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hζx : ζ ∉ bad_extra := fun h ↦ hζ (Finset.mem_union_right _ h)
      obtain ⟨_, _, hαζ⟩ := hgood0 ζ hζ0
      obtain ⟨η, hN, hlim⟩ := hex_e ζ hζe
      set c : K := -eval ![x₂, x₃, ζ] (allDegBeta Q) / eval ![x₂, x₃, ζ] (allDegAlpha Q)
      have hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
          (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0 :=
        fun P h1' h2' ↦ topAt_eq_zero_of_topPropAt hMA hΔ (fun b ↦ hT b x₂ x₃) hαζ P h1' h2'
      have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have h0' := hh ζ c η hζx hζ0 hN hlim hprof
      rw [hx123] at h0'
      have hvt : v₂ ≠ top4V := fun h ↦ by rw [h] at hv₂; exact absurd hv₂ (by decide)
      exact eval_pG2Poly_eq_zero_of_pderiv_topAt hMA x₁ x₂ x₃ ζ hαζ v₂ hvt h0'
    by_cases hG01 : G (pairV 0 1) ≠ 0
    · refine hkill_v2 (pairV 0 1) (by decide) hG01 ∅ fun ζ c η _ hζ0 hN hlim hprof ↦ ?_
      obtain ⟨hζf, hAζ, _⟩ := hgood0 ζ hζ0
      have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hApZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
        rw [hx123, eval_poleZ_pderiv_top hMA]; exact hAζ
      exact (alt1_equal_t_hfib_vanish hMA hcross x hA0 hB0 f ζ c hζf hα hEb hE3 hprof hApZ
        η hN hlim ha0 rfl ha1 ha2 ha3).1
    · push Not at hG01
      by_cases hG02 : G (pairV 0 2) ≠ 0
      · refine hkill_v2 (pairV 0 2) (by decide) hG02 ∅ fun ζ c η _ hζ0 hN hlim hprof ↦ ?_
        obtain ⟨hζf, hAζ, _⟩ := hgood0 ζ hζ0
        have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hApZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
          rw [hx123, eval_poleZ_pderiv_top hMA]; exact hAζ
        exact (alt1_equal_t_hfib_vanish hMA hcross x hA0 hB0 f ζ c hζf hα hEb hE3 hprof hApZ
          η hN hlim ha0 rfl ha1 ha2 ha3).2.1
      · push Not at hG02
        by_cases hG12 : G (pairV 1 2) ≠ 0
        · refine hkill_v2 (pairV 1 2) (by decide) hG12 ∅ fun ζ c η _ hζ0 hN hlim hprof ↦ ?_
          obtain ⟨hζf, hAζ, _⟩ := hgood0 ζ hζ0
          have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
          have hApZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
            rw [hx123, eval_poleZ_pderiv_top hMA]; exact hAζ
          exact (alt1_equal_t_hfib_vanish hMA hcross x hA0 hB0 f ζ c hζf hα hEb hE3 hprof hApZ
            η hN hlim ha0 rfl ha1 ha2 ha3).2.2.1
        · push Not at hG12
          -- Now G01 = G02 = G12 = 0, so G03 + G13 + G23 = 0!
          have hsum3 : G (pairV 0 3) + G (pairV 1 3) + G (pairV 2 3) = 0 := by
            linear_combination hsumG - hG01 - hG02 - hG12
          by_cases hG23 : G (pairV 2 3) ≠ 0
          · set bad_x : Finset K :=
              {f - G (pairV 2 3) / D (pairV 2 3),
               f - (G (pairV 0 3) + G (pairV 1 3)) / (D (pairV 0 3) + D (pairV 1 3))}
            refine hkill_v2 (pairV 2 3) (by decide) hG23 bad_x fun ζ c η hζx hζ0 hN hlim hprof ↦ ?_
            obtain ⟨hζf, hAζ, _⟩ := hgood0 ζ hζ0
            have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
            have hApZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
              rw [hx123, eval_poleZ_pderiv_top hMA]; exact hAζ
            have hM23 : poleCoef Q x ζ (pairV 2 3) ≠ 0 := by
              rw [hpc_eq]; intro h0'
              by_cases hD0 : D (pairV 2 3) = 0
              · rw [hD0, mul_zero, add_zero] at h0'; exact hG23 h0'
              · apply hζx; simp only [bad_x, Finset.mem_insert, Finset.mem_singleton]
                left; field_simp [hD0]; linear_combination h0'
            have hM01 : poleCoef Q x ζ (pairV 0 3) + poleCoef Q x ζ (pairV 1 3) ≠ 0 := by
              rw [hpc_eq, hpc_eq]; intro h0'
              have hG01' : G (pairV 0 3) + G (pairV 1 3) ≠ 0 := fun h ↦ hG23 (by linear_combination hsum3 - h)
              by_cases hD0 : D (pairV 0 3) + D (pairV 1 3) = 0
              · exact hG01' (by linear_combination h0' - (ζ - f) * hD0)
              · apply hζx; simp only [bad_x, Finset.mem_insert, Finset.mem_singleton]
                right; field_simp [hD0]; linear_combination h0'
            have hvan := (alt1_equal_t_hfib_vanish hMA hcross x hA0 hB0 f ζ c hζf hα hEb hE3 hprof hApZ
              η hN hlim ha0 rfl ha1 ha2 ha3).2.2.2.2.1 hM23
            exact (mul_eq_zero.mp hvan).resolve_left hM01
          · push Not at hG23
            have hG03 : G (pairV 0 3) ≠ 0 := by
              intro h0'
              have hG13 : G (pairV 1 3) = 0 := by linear_combination hsum3 - h0' - hG23
              rcases hG_ne0 with h | h | h | h | h | h
              · exact h hG01
              · exact h hG02
              · exact h h0'
              · exact h hG12
              · exact h hG13
              · exact h hG23
            set bad_x : Finset K :=
              {f - G (pairV 0 3) / D (pairV 0 3),
               f - (G (pairV 1 3) + G (pairV 2 3)) / (D (pairV 1 3) + D (pairV 2 3))}
            refine hkill_v2 (pairV 0 3) (by decide) hG03 bad_x fun ζ c η hζx hζ0 hN hlim hprof ↦ ?_
            obtain ⟨hζf, hAζ, _⟩ := hgood0 ζ hζ0
            have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
            have hApZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
              rw [hx123, eval_poleZ_pderiv_top hMA]; exact hAζ
            have hM03 : poleCoef Q x ζ (pairV 0 3) ≠ 0 := by
              rw [hpc_eq]; intro h0'
              by_cases hD0 : D (pairV 0 3) = 0
              · rw [hD0, mul_zero, add_zero] at h0'; exact hG03 h0'
              · apply hζx; simp only [bad_x, Finset.mem_insert, Finset.mem_singleton]
                left; field_simp [hD0]; linear_combination h0'
            have hM12 : poleCoef Q x ζ (pairV 1 3) + poleCoef Q x ζ (pairV 2 3) ≠ 0 := by
              rw [hpc_eq, hpc_eq]; intro h0'
              have hG12' : G (pairV 1 3) + G (pairV 2 3) ≠ 0 := fun h ↦ hG03 (by linear_combination hsum3 - h)
              by_cases hD0 : D (pairV 1 3) + D (pairV 2 3) = 0
              · exact hG12' (by linear_combination h0' - (ζ - f) * hD0)
              · apply hζx; simp only [bad_x, Finset.mem_insert, Finset.mem_singleton]
                right; field_simp [hD0]; linear_combination h0'
            have hall := alt1_equal_t_hfib_vanish hMA hcross x hA0 hB0 f ζ c hζf hα hEb hE3 hprof hApZ
              η hN hlim ha0 rfl ha1 ha2 ha3
            dsimp only at hall; rw [hall.2.2.2.1]
            exact (mul_eq_zero.mp (hall.2.2.2.2.2 hM03)).resolve_left hM12
  -- Define the 5 exact Subcase B subspaces `SubB m₀` (`∃ cD k1 k2, ...`):
  -- Check whether (G, D) belongs to one of the 5 subspaces; if NOT, prove 5-of-5 equal-ζ exists_eta!
  set w : Vertex 5 → K := fun S₂ ↦
    ∑ m : Fin 5, if S₂ m = false then (![1, -1, 1, -1, (0 : K)] : Fin 5 → K) m * G (Fin.removeNth m S₂) else 0
  set wD : Vertex 5 → K := fun S₂ ↦
    ∑ m : Fin 5, if S₂ m = false then (![1, -1, 1, -1, (0 : K)] : Fin 5 → K) m * D (Fin.removeNth m S₂) else 0
  set gM : Fin 5 → Vertex 5 → K := fun m₀ S₂ ↦ if S₂ m₀ = false then G (Fin.removeNth m₀ S₂) else 0
  -- Check if for SOME m₀ ∈ Fin 5, ∃ lam₀ ≠ 0, ∃ cD, ∀ S₂ (wt 2), gM m₀ S₂ + lam₀ * w S₂ = 0 ∧ wD S₂ = cD * w S₂!
  by_cases hsub : ∃ m₀ : Fin 5, ∃ lam₀ cD : K, lam₀ ≠ 0 ∧
      (∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → gM m₀ S₂ + lam₀ * w S₂ = 0 ∧ wD S₂ = cD * w S₂)
  · -- Subcase B: extract exact coordinates of (G, D) for m₀ ∈ Fin 5 and apply the exact 0/1/2-term ρ kill!
    obtain ⟨m₀, lam₀, cD, hlam₀, hGD_eq⟩ := hsub
    -- Compute the 10 values of w and wD explicitly
    have hw_vals : ∀ (F : Vertex 4 → K),
        let W : Vertex 5 → K := fun S₂ ↦
          ∑ m : Fin 5, if S₂ m = false then (![1, -1, 1, -1, (0 : K)] : Fin 5 → K) m * F (Fin.removeNth m S₂) else 0
        W (v5Of [0, 1]) = 0 ∧ W (v5Of [0, 2]) = -F (pairV 0 1) - F (pairV 0 2) ∧
        W (v5Of [0, 3]) = 0 ∧ W (v5Of [0, 4]) = -F (pairV 0 3) ∧
        W (v5Of [1, 2]) = F (pairV 0 1) - F (pairV 1 2) ∧ W (v5Of [1, 3]) = F (pairV 0 2) + F (pairV 1 2) ∧
        W (v5Of [1, 4]) = F (pairV 0 3) ∧ W (v5Of [2, 3]) = 0 ∧
        W (v5Of [2, 4]) = -F (pairV 2 3) ∧ W (v5Of [3, 4]) = F (pairV 2 3) := by
      intro F; dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [Fin.sum_univ_five]; simp [v5Of, show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
          show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
          show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
          show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
          show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
          show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
          show Fin.removeNth 1 (v5Of [0, 4]) = pairV 0 3 by decide,
          show Fin.removeNth 2 (v5Of [0, 4]) = pairV 0 3 by decide,
          show Fin.removeNth 3 (v5Of [0, 4]) = pairV 0 3 by decide,
          show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
          show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
          show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
          show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
          show Fin.removeNth 0 (v5Of [1, 4]) = pairV 0 3 by decide,
          show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
          show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
          show Fin.removeNth 0 (v5Of [2, 3]) = pairV 1 2 by decide,
          show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
          show Fin.removeNth 0 (v5Of [2, 4]) = pairV 1 3 by decide,
          show Fin.removeNth 1 (v5Of [2, 4]) = pairV 1 3 by decide,
          show Fin.removeNth 3 (v5Of [2, 4]) = pairV 2 3 by decide,
          show Fin.removeNth 0 (v5Of [3, 4]) = pairV 2 3 by decide,
          show Fin.removeNth 1 (v5Of [3, 4]) = pairV 2 3 by decide,
          show Fin.removeNth 2 (v5Of [3, 4]) = pairV 2 3 by decide]; try ring)
    obtain ⟨w01, w02, w03, w04, w12, w13, w14, w23, w24, w34⟩ := hw_vals G
    obtain ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩ := hw_vals D
    dsimp only at w01 w02 w03 w04 w12 w13 w14 w23 w24 w34 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34
    -- Universal D parameterization: k1 := D(12) - cD*G(12), k2 := D(13) - cD*G(13)
    set k1 : K := D (pairV 1 2) - cD * G (pairV 1 2)
    set k2 : K := D (pairV 1 3) - cD * G (pairV 1 3)
    have hD03 : D (pairV 0 3) = cD * G (pairV 0 3) := by
      have h := (hGD_eq (v5Of [0, 4]) (by decide)).2; dsimp only [w, wD] at h; rw [d04, w04] at h; linear_combination -h
    have hD23 : D (pairV 2 3) = cD * G (pairV 2 3) := by
      have h := (hGD_eq (v5Of [3, 4]) (by decide)).2; dsimp only [w, wD] at h; rw [d34, w34] at h; linear_combination h
    have hD01 : D (pairV 0 1) = cD * G (pairV 0 1) + k1 := by
      have h := (hGD_eq (v5Of [1, 2]) (by decide)).2; dsimp only [w, wD] at h; rw [d12, w12] at h; dsimp only [k1]; linear_combination h
    have hD02 : D (pairV 0 2) = cD * G (pairV 0 2) - k1 := by
      have h := (hGD_eq (v5Of [1, 3]) (by decide)).2; dsimp only [w, wD] at h; rw [d13, w13] at h; dsimp only [k1]; linear_combination h
    have hD12 : D (pairV 1 2) = cD * G (pairV 1 2) + k1 := by dsimp only [k1]; ring
    have hD13 : D (pairV 1 3) = cD * G (pairV 1 3) + k2 := by dsimp only [k2]; ring
    -- Shared helper for m₀ = 1 (`G = [0, 0, 0, 0, -q, q]`, `q ≠ 0`)
    have hkill_m1 : G (pairV 0 1) = 0 → G (pairV 0 2) = 0 → G (pairV 0 3) = 0 →
        G (pairV 1 2) = 0 → G (pairV 1 3) = -G (pairV 2 3) → G (pairV 2 3) ≠ 0 →
        PointKill Q x₀ x₁ x₂ x₃ := by
      intro g01 g02 g03 g12 g13 hq
      set q : K := G (pairV 2 3)
      have hD_vals : D (pairV 0 1) = k1 ∧ D (pairV 0 2) = -k1 ∧ D (pairV 0 3) = 0 ∧
          D (pairV 1 2) = k1 ∧ D (pairV 1 3) = -cD * q + k2 ∧ D (pairV 2 3) = cD * q := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hD01, hD02, hD03, hD12, hD13, hD23, g01, g02, g03, g12, g13, q]
      set bad : Finset K := bad0 ∪ {f - 2 / cD, f - 1 / cD, f - q / (cD * q - k2)}
      refine ⟨bad, fun ζ hζ ↦ ?_⟩
      have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_union_left _ h)
      obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
      set t : K := ζ - f with htdef
      have htne : t ≠ 0 := sub_ne_zero.mpr hζf
      have h2cD : 2 + cD * t ≠ 0 := by
        intro h0'; by_cases hc : cD = 0
        · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
        · apply hζ; apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; left
          dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
      have h1cD : 1 + cD * t ≠ 0 := by
        intro h0'; by_cases hc : cD = 0
        · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
        · apply hζ; apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; right; left
          dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
      have hqk2 : q + t * (cD * q - k2) ≠ 0 := by
        intro h0'; by_cases hc : cD * q - k2 = 0
        · rw [hc, mul_zero, add_zero] at h0'; exact hq h0'
        · apply hζ; apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; right; right
          have h1 : f - ζ = q / (cD * q - k2) := (eq_div_iff hc).mpr (by dsimp only [t] at h0'; linear_combination -h0')
          linear_combination -h1
      set u : K := t / (2 + cD * t)
      set s : K := f + u
      have hsf : s ≠ f := by
        dsimp only [s, u]; intro h0'
        have : t / (2 + cD * t) = 0 := by linear_combination h0'
        exact div_ne_zero htne h2cD this
      have hsζ : s ≠ ζ := by
        dsimp only [s, u]; intro h0'
        have : t * (1 + cD * t) = 0 := by
          have h1' : t / (2 + cD * t) = t := by
            have h0'' : f + t / (2 + cD * t) = f + t := by dsimp only [t]; linear_combination h0'
            linear_combination h0''
          rw [div_eq_iff h2cD] at h1'; linear_combination -h1'
        exact mul_ne_zero htne h1cD this
      -- Prove 5-of-5 exists_eta at ζvec = update (fun _ ↦ ζ) 1 s using our 1-vertex witnesses!
      set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 1 s
      have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
        fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
      have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
          (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
        have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
            ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
              ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
          intro m₁ _ ⟨c, _, hc⟩
          obtain ⟨lam, _, hS2⟩ := alt1_span_eq ζvec hζvec_ne hα hEb hE3 ha0 rfl ha1 ha2 ha3 m₁ c hc
          rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
          · have h := hS2 (v5Of [2, 4]) (by decide)
            rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 0 (v5Of [2, 4]) = pairV 1 3 by decide,
              show Fin.removeNth 1 (v5Of [2, 4]) = pairV 1 3 by decide,
              show Fin.removeNth 3 (v5Of [2, 4]) = pairV 2 3 by decide,
              hpc_eq, g13, hD_vals, q] at h
            have h' : -q / t = 0 := by
              have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
              rw [hu_eq] at h; (try simp only [← htdef] at h ⊢)
              set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hq) htne h'
          · have h := hS2 (v5Of [2, 4]) (by decide)
            rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 0 (v5Of [2, 4]) = pairV 1 3 by decide,
              show Fin.removeNth 1 (v5Of [2, 4]) = pairV 1 3 by decide,
              show Fin.removeNth 3 (v5Of [2, 4]) = pairV 2 3 by decide,
              hpc_eq, g13, hD_vals, q] at h
            have h' : -q * (2 + cD * t) / t = 0 := by
              have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
              rw [hu_eq] at h; (try simp only [← htdef] at h ⊢)
              set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq) h2cD) htne h'
          · have h := hS2 (v5Of [1, 4]) (by decide)
            rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 0 (v5Of [1, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
              show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
              hpc_eq, g03, g13, hD_vals, q] at h
            have h' : -q / t = 0 := by dsimp only [t] at *; field_simp [htne] at h ⊢; linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hq) htne h'
          · have h := hS2 (v5Of [1, 4]) (by decide)
            rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 0 (v5Of [1, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
              show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
              hpc_eq, g03, g13, hD_vals, q] at h
            have h' : -q / t = 0 := by dsimp only [t] at *; field_simp [htne] at h ⊢; linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hq) htne h'
          · have h := hS2 (v5Of [1, 3]) (by decide)
            rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
              show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
              show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
              hpc_eq, g02, g12, g13, hD_vals, q] at h
            have h' : -q / t = 0 := by dsimp only [t] at *; field_simp [htne] at h ⊢; linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hq) htne h'
        obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
          (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
        refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
        have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
        rw [poleLim_eq, div_eq_iff hNm]
        have hm := hηC m (Finset.mem_univ m)
        simp only [poleConsLin_apply] at hm; linear_combination -hm
      obtain ⟨η, hN, hlim⟩ := hex_η
      have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
      -- Try l = 3 first; if tSlope(3) = 0, try l = 0; if both = 0, kill `aDiffPoly Q 0 1`!
      by_cases hAl3 : eval (upLim Q x ζvec 3) (pderiv top4V Q) ≠ 0
      · left; refine ⟨pairV 1 3, by decide, hg_of_G (pairV 1 3) (by decide) (by rw [g13]; exact neg_ne_zero.mpr hq), ?_⟩
        rw [← hx123]
        let S : Fin 2 → Vertex 5 := ![v5Of [2, 4], v5Of [0, 2, 4]]
        let c : Fin 2 → K := ![-t * a0 / (q + t * (cD * q - k2)), -(2 * q + t * (2 * cD * q - k2)) / (q + t * (cD * q - k2))]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 1 3) (by decide) 1 3 (by decide) η hN hlim hAl3 S c
          (by intro i hi; fin_cases i <;>
            simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;> decide) ?_
        intro m; rw [Fin.sum_univ_two]
        have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 1 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x ζ 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 2, 4]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 0 _ (lagW3 2) (by decide) (by decide) (by decide),
            hpc_eq, g13, hD_vals.2.2.2.2.1, hpc_w3, ha2]
          (try simp only [← htdef] at *); set gqk2_ := q + t * (cD * q - k2) with hgqk2_def; have hgqk2_ : gqk2_ ≠ 0 := hqk2; (try rw [← hgqk2_def]); field_simp [hgqk2_]; dsimp only [t, a0, gqk2_]; ring
        · simp only [S, c, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x s 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x s 1 (v5Of [0, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x s 1 _ (by decide),
            hpc_eq, g13, hD_vals.2.2.2.2.1, hpc_w3, ha2, hu_eq]
          (try simp only [← htdef] at *); set gqk2_ := q + t * (cD * q - k2) with hgqk2_def; have hgqk2_ : gqk2_ ≠ 0 := hqk2; (try rw [← hgqk2_def]); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try rw [← hg2_def]); field_simp [hgqk2_, hg2_]; dsimp only [t, a0, gqk2_, g2_]; ring
        · simp only [S, c, Function.update_of_ne (show (2 : Fin 5) ≠ 1 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [0, 2, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 _ (by decide)]; ring
        · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 1 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 2, 4]) (lagW3 1) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 0) (by decide) (by decide) (by decide),
            hpc_eq, hD_vals.2.2.2.2.2, hpc_w3, hpc_w3, ha1]
          (try simp only [← htdef] at *); set gqk2_ := q + t * (cD * q - k2) with hgqk2_def; have hgqk2_ : gqk2_ ≠ 0 := hqk2; (try rw [← hgqk2_def]); field_simp [hgqk2_]; dsimp only [t, a0, q, gqk2_]; ring
        · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 1 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 2, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 4 _ (by decide)]; ring
      · push Not at hAl3
        by_cases hAl0 : eval (upLim Q x ζvec 0) (pderiv top4V Q) ≠ 0
        · left; refine ⟨pairV 1 3, by decide, hg_of_G (pairV 1 3) (by decide) (by rw [g13]; exact neg_ne_zero.mpr hq), ?_⟩
          rw [← hx123]
          let S : Fin 2 → Vertex 5 := ![v5Of [2, 4], v5Of [2, 3, 4]]
          let c : Fin 2 → K := ![t * a0 / (q * (1 + cD * t)), (2 * q + t * (2 * cD * q - k2)) / (q * (1 + cD * t))]
          refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
            (pairV 1 3) (by decide) 1 0 (by decide) η hN hlim hAl0 S c
            (by intro i hi; fin_cases i <;>
              simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;> decide) ?_
          intro m; rw [Fin.sum_univ_two]
          have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
          · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 1 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x ζ 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x ζ 0 (v5Of [2, 3, 4]) (lagW3 0) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x ζ 0 _ (lagW3 2) (by decide) (by decide) (by decide),
              hpc_eq, g13, hD_vals.2.2.2.2.1, hpc_w3, hpc_w3, ha2]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hq, hg1_]; dsimp only [t, a0, q, g1_]; ring
          · simp only [S, c, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x s 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x s 1 (v5Of [2, 3, 4]) (lagW3 0) (by decide) (by decide) (by decide),
              poleCoefV5_eq_zero_of_true Q x s 1 _ (by decide),
              hpc_eq, g13, hD_vals.2.2.2.2.1, hpc_w3, hu_eq]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try rw [← hg2_def]); field_simp [hq, hg1_, hg2_]; dsimp only [t, a0, q, g1_, g2_]; ring
          · simp only [S, c, Function.update_of_ne (show (2 : Fin 5) ≠ 1 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 3, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 2 _ (by decide)]; ring
          · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 1 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [2, 3, 4]) (by decide),
              poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 0) (by decide) (by decide) (by decide),
              hpc_eq, hD_vals.2.2.2.2.2, hpc_w3]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hq, hg1_]; dsimp only [t, a0, q, g1_]; ring
          · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 1 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 3, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 4 _ (by decide)]; ring
        · push Not at hAl0
          right; refine ⟨0, 1, ?_, ?_⟩
          · rw [← eval_poleZ_layeredGradA, ← eval_poleZ_layeredGradA]
            intro heq; rw [← hxdef, ha1] at heq
            have : (2 : K) * a0 = 0 := by linear_combination heq
            exact ha0 ((mul_eq_zero.mp this).resolve_left (by norm_num))
          · rw [← hx123]
            exact eval_aDiffPoly_eq_zero_of_two_tSlope_zero hMA x ζ s hsζ
              (by decide) (by decide) (r₁ := 0) (r₂ := 1) (by decide) (by decide) hAl0 hAl3
    -- Shared helper for m₀ = 2 (`G = [0, 0, -p, 0, p, 0]`, `p ≠ 0`)
    have hkill_m2 : G (pairV 0 1) = 0 → G (pairV 0 2) = 0 → G (pairV 0 3) = -G (pairV 1 3) →
        G (pairV 1 2) = 0 → G (pairV 2 3) = 0 → G (pairV 1 3) ≠ 0 →
        PointKill Q x₀ x₁ x₂ x₃ := by
      intro g01 g02 g03 g12 g23 hp
      set p : K := G (pairV 1 3)
      have hD_vals : D (pairV 0 1) = k1 ∧ D (pairV 0 2) = -k1 ∧ D (pairV 0 3) = -cD * p ∧
          D (pairV 1 2) = k1 ∧ D (pairV 1 3) = cD * p + k2 ∧ D (pairV 2 3) = 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hD01, hD02, hD03, hD12, hD13, hD23, g01, g02, g03, g12, g23, p]
      set bad : Finset K := bad0 ∪ {f - 2 / cD, f - 1 / cD}
      refine ⟨bad, fun ζ hζ ↦ ?_⟩
      have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_union_left _ h)
      obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
      set t : K := ζ - f with htdef
      have htne : t ≠ 0 := sub_ne_zero.mpr hζf
      have h2cD : 2 + cD * t ≠ 0 := by
        intro h0'; by_cases hc : cD = 0
        · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
        · apply hζ; apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; left
          dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
      have h1cD : 1 + cD * t ≠ 0 := by
        intro h0'; by_cases hc : cD = 0
        · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
        · apply hζ; apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; right
          dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
      set u : K := t / (2 + cD * t)
      set s : K := f + u
      have hsf : s ≠ f := by
        dsimp only [s, u]; intro h0'
        exact div_ne_zero htne h2cD (by linear_combination h0')
      have hsζ : s ≠ ζ := by
        dsimp only [s, u]; intro h0'
        have : t * (1 + cD * t) = 0 := by
          have h1' : t / (2 + cD * t) = t := by
            have h0'' : f + t / (2 + cD * t) = f + t := by dsimp only [t]; linear_combination h0'
            linear_combination h0''
          rw [div_eq_iff h2cD] at h1'; linear_combination -h1'
        exact mul_ne_zero htne h1cD this
      set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 2 s
      have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
        fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
      have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
          (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
        have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
            ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
              ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
          intro m₁ _ ⟨c, _, hc⟩
          obtain ⟨lam, _, hS2⟩ := alt1_span_eq ζvec hζvec_ne hα hEb hE3 ha0 rfl ha1 ha2 ha3 m₁ c hc
          have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
          rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
          · have h := hS2 (v5Of [1, 4]) (by decide)
            rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 0 (v5Of [1, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
              show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
              hpc_eq, g03, hD_vals, p, hu_eq] at h
            have h' : -p / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
          · have h := hS2 (v5Of [0, 4]) (by decide)
            rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 1 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 2 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 3 (v5Of [0, 4]) = pairV 0 3 by decide,
              hpc_eq, g03, hD_vals, p, hu_eq] at h
            have h' : -p / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
          · have h := hS2 (v5Of [0, 4]) (by decide)
            rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 1 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 2 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 3 (v5Of [0, 4]) = pairV 0 3 by decide,
              hpc_eq, g03, hD_vals, p, hu_eq] at h
            have h' : -p * (2 + cD * t) / t = 0 := by
              (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp) h2cD) htne h'
          · have h := hS2 (v5Of [0, 4]) (by decide)
            rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 1 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 2 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 3 (v5Of [0, 4]) = pairV 0 3 by decide,
              hpc_eq, g03, hD_vals, p, hu_eq] at h
            have h' : -p / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
          · have h := hS2 (v5Of [0, 3]) (by decide)
            rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
              show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
              show Fin.removeNth 4 (v5Of [0, 3]) = pairV 0 3 by decide,
              hpc_eq, g02, g03, hD_vals, p, hu_eq] at h
            have h' : -p / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
        obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
          (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
        refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
        have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
        rw [poleLim_eq, div_eq_iff hNm]
        have hm := hηC m (Finset.mem_univ m)
        simp only [poleConsLin_apply] at hm; linear_combination -hm
      obtain ⟨η, hN, hlim⟩ := hex_η
      have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
      by_cases hAl1 : eval (upLim Q x ζvec 1) (pderiv top4V Q) ≠ 0
      · left; refine ⟨pairV 0 3, by decide, hg_of_G (pairV 0 3) (by decide) (by rw [g03]; exact neg_ne_zero.mpr hp), ?_⟩
        rw [← hx123]
        let S : Fin 2 → Vertex 5 := ![v5Of [0, 4], v5Of [0, 3, 4]]
        let c : Fin 2 → K := ![t * a0 / (p * (1 + cD * t)), -2]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 0 3) (by decide) 2 1 (by decide) η hN hlim hAl1 S c
          (by intro i hi; fin_cases i <;>
            simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;> decide) ?_
        intro m; rw [Fin.sum_univ_two]
        have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 3, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 0 _ (by decide)]; ring
        · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 3, 4]) (lagW3 1) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 1 _ (lagW3 2) (by decide) (by decide) (by decide),
            hpc_eq, g03, hD_vals.2.2.1, hpc_w3, hpc_w3, ha1, ha2]
          (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hp, hg1_]; dsimp only [t, a0, g1_]; ring
        · simp only [S, c, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 3, 4]) (lagW3 1) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x s 2 _ (by decide),
            hpc_eq, g03, hD_vals.2.2.1, hpc_w3, ha1, hu_eq]
          (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try rw [← hg2_def]); field_simp [hp, hg1_, hg2_]; dsimp only [t, a0, g1_, g2_]; ring
        · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [0, 3, 4]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 1) (by decide) (by decide) (by decide),
            hpc_eq, g03, hD_vals.2.2.1, hpc_w3, ha1]
          (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hp, hg1_]; dsimp only [t, a0, g1_]; ring
        · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 3, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 4 _ (by decide)]; ring
      · push Not at hAl1
        by_cases hAl3 : eval (upLim Q x ζvec 3) (pderiv top4V Q) ≠ 0
        · left; refine ⟨pairV 0 3, by decide, hg_of_G (pairV 0 3) (by decide) (by rw [g03]; exact neg_ne_zero.mpr hp), ?_⟩
          rw [← hx123]
          let S : Fin 2 → Vertex 5 := ![v5Of [0, 4], v5Of [0, 1, 4]]
          let c : Fin 2 → K := ![-t * a0 / (p * (1 + cD * t)), -2]
          refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
            (pairV 0 3) (by decide) 2 3 (by decide) η hN hlim hAl3 S c
            (by intro i hi; fin_cases i <;>
              simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;> decide) ?_
          intro m; rw [Fin.sum_univ_two]
          have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
          · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 0 _ (by decide)]; ring
          · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1, 4]) (by decide),
              poleCoefV5_eq_of_false Q x ζ 1 _ (lagW3 2) (by decide) (by decide) (by decide),
              hpc_eq, g03, hD_vals.2.2.1, hpc_w3, ha2]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hp, hg1_]; dsimp only [t, a0, g1_]; ring
          · simp only [S, c, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
              poleCoefV5_eq_zero_of_true Q x s 2 _ (by decide),
              hpc_eq, g03, hD_vals.2.2.1, hpc_w3, ha2, hu_eq]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try rw [← hg2_def]); field_simp [hp, hg1_, hg2_]; dsimp only [t, a0, g1_, g2_]; ring
          · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 1) (by decide) (by decide) (by decide),
              hpc_eq, g03, hD_vals.2.2.1, hpc_w3, hpc_w3, ha1, ha2]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hp, hg1_]; dsimp only [t, a0, g1_]; ring
          · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 1, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 4 _ (by decide)]; ring
        · push Not at hAl3
          right; refine ⟨1, 2, ?_, ?_⟩
          · rw [← eval_poleZ_layeredGradA, ← eval_poleZ_layeredGradA]
            intro heq; rw [← hxdef, ha1, ha2] at heq
            have : (2 : K) * a0 = 0 := by linear_combination -heq
            exact ha0 ((mul_eq_zero.mp this).resolve_left (by norm_num))
          · rw [← hx123]
            exact eval_aDiffPoly_eq_zero_of_two_tSlope_zero hMA x ζ s hsζ
              (by decide) (by decide) (r₁ := 1) (r₂ := 2) (by decide) (by decide) hAl1 hAl3
    -- Now split on m₀ ∈ Fin 5!
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · -- m₀ = 0: G03 = G12 = 0, G01 = -p, G02 = p, G13 = -q, G23 = q
      have g03 : G (pairV 0 3) = 0 := by
        have h := (hGD_eq (v5Of [0, 4]) (by decide)).1; simp only [gM, show (v5Of [0, 4] : Vertex 5) 0 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w04] at h
        exact (mul_eq_zero.mp (by linear_combination -h : lam₀ * G (pairV 0 3) = 0)).resolve_left hlam₀
      have g12 : G (pairV 1 2) = 0 := by
        have h := (hGD_eq (v5Of [2, 3]) (by decide)).1
        simp only [gM, show (v5Of [2, 3] : Vertex 5) 0 = false by decide, ↓reduceIte,
          show Fin.removeNth 0 (v5Of [2, 3]) = pairV 1 2 by decide] at h; dsimp only [w] at h; rw [w23] at h
        linear_combination h
      have g012 : G (pairV 0 1) = -G (pairV 0 2) := by
        have h := (hGD_eq (v5Of [0, 2]) (by decide)).1; simp only [gM, show (v5Of [0, 2] : Vertex 5) 0 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w02] at h
        have := (mul_eq_zero.mp (by linear_combination -h : lam₀ * (G (pairV 0 1) + G (pairV 0 2)) = 0)).resolve_left hlam₀
        linear_combination this
      have hlam_eq : lam₀ = -1 := by
        have h1' := (hGD_eq (v5Of [1, 2]) (by decide)).1
        simp only [gM, show (v5Of [1, 2] : Vertex 5) 0 = false by decide, ↓reduceIte,
          show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide] at h1'; dsimp only [w] at h1'; rw [w12, g12] at h1'
        have h2' := (hGD_eq (v5Of [3, 4]) (by decide)).1
        simp only [gM, show (v5Of [3, 4] : Vertex 5) 0 = false by decide, ↓reduceIte,
          show Fin.removeNth 0 (v5Of [3, 4]) = pairV 2 3 by decide] at h2'; dsimp only [w] at h2'; rw [w34] at h2'
        by_cases hp : G (pairV 0 1) ≠ 0
        · have := (mul_eq_zero.mp (by linear_combination h1' : (1 + lam₀) * G (pairV 0 1) = 0)).resolve_right hp
          linear_combination this
        · push Not at hp
          have hg02 : G (pairV 0 2) = 0 := by linear_combination g012 - hp
          have hq : G (pairV 2 3) ≠ 0 := by
            intro hq0
            have hg13 : G (pairV 1 3) = 0 := by linear_combination hsumG - hp - hg02 - g03 - g12 - hq0
            exact hG_all0 hp hg02 g03 g12 hg13 hq0
          have := (mul_eq_zero.mp (by linear_combination h2' : (1 + lam₀) * G (pairV 2 3) = 0)).resolve_right hq
          linear_combination this
      have g13 : G (pairV 1 3) = -G (pairV 2 3) := by
        linear_combination hsumG - g012 - g03 - g12
      by_cases hp : G (pairV 0 2) = 0
      · have g01 : G (pairV 0 1) = 0 := by rw [g012, hp, neg_zero]
        have hq : G (pairV 2 3) ≠ 0 := by
          intro hq0; have := g13; rw [hq0, neg_zero] at this
          exact hG_all0 g01 hp g03 g12 this hq0
        exact hkill_m1 g01 hp g03 g12 g13 hq
      · -- p = G(02) ≠ 0: j = 1, l = 3, v₂ = pairV 0 1, S₀ = {0,1,2}, ρ = 0!
        set p : K := G (pairV 0 2)
        set q : K := G (pairV 2 3)
        set bad : Finset K := insert (f - 1 / cD) bad0
        refine ⟨bad, fun ζ hζ ↦ ?_⟩
        have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_insert_of_mem h)
        obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
        set t : K := ζ - f with htdef
        have htne : t ≠ 0 := sub_ne_zero.mpr hζf
        have h1cD : 1 + cD * t ≠ 0 := by
          intro h0'; by_cases hc : cD = 0
          · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
          · apply hζ; refine Finset.mem_insert.mpr (Or.inl ?_)
            dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
        have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
        have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
        obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 1) (l := 3) (by decide) {f, ζ}
        have hsf : s ≠ f := fun h ↦ hs_not (by rw [h]; simp)
        have hsζ : s ≠ ζ := fun h ↦ hs_not (by rw [h]; simp)
        set u : K := s - f with hudef
        have hune : u ≠ 0 := sub_ne_zero.mpr hsf
        have htu : t - u ≠ 0 := by dsimp only [t, u]; intro h; exact hsζ (by linear_combination -h)
        set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 1 s
        have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
          fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
        have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
            (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
          have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
              ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
                ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
            intro m₁ _ ⟨c, _, hc⟩
            obtain ⟨lam, _, hS2⟩ := alt1_span_eq ζvec hζvec_ne hα hEb hE3 ha0 rfl ha1 ha2 ha3 m₁ c hc
            rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 2]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                hpc_eq, g012, g12, hD01, hD02, hD12, p] at ha hb
              have hdet : lam * (p * (t - u) / (t * u)) = 0 ∧ -p / t + lam * (-p * (1 + cD * t) / t) = 0 := by
                constructor
                · dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                · dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
              have hlam0 : lam = 0 := (mul_eq_zero.mp hdet.1).resolve_right
                (div_ne_zero (mul_ne_zero hp htu) (mul_ne_zero htne hune))
              simp only [hlam0, zero_mul, add_zero] at hdet
              exact div_ne_zero (neg_ne_zero.mpr hp) htne hdet.2
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 2]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                hpc_eq, g012, g12, hD01, hD02, hD12, p] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : lam * (-p * (1 + cD * t) / t) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
                exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp) h1cD) htne)
              rw [hlam0, zero_mul, zero_add] at ha
              have h' : -p / u = 0 := by (try dsimp only [t, u, p] at ha ⊢); linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) hune h'
            · have ha := hS2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
                hpc_eq, g012, hD01, p] at ha
              have h' : -p / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
            · have ha := hS2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
                hpc_eq, g012, hD01, p] at ha
              have h' : -p / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
            · have ha := hS2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
                show Fin.removeNth 4 (v5Of [0, 1]) = pairV 0 1 by decide,
                hpc_eq, g012, hD01, p] at ha
              have h' : -p / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
          obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
            (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
          refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
          have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
          rw [poleLim_eq, div_eq_iff hNm]
          have hm := hηC m (Finset.mem_univ m)
          simp only [poleConsLin_apply] at hm; linear_combination -hm
        obtain ⟨η, hN, hlim⟩ := hex_η
        left; refine ⟨pairV 0 1, by decide, hg_of_G (pairV 0 1) (by decide) (by rw [g012]; exact neg_ne_zero.mpr hp), ?_⟩
        rw [← hx123]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 0 1) (by decide) 1 3 (by decide) η hN hlim hAl Fin.elim0 Fin.elim0
          (fun i ↦ i.elim0) ?_
        intro m; simp only [Finset.univ_eq_empty, Finset.sum_empty]
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · exact (poleCoefV5_eq_zero_of_true Q x _ 0 _ (by decide)).symm
        · exact (poleCoefV5_eq_zero_of_true Q x _ 1 _ (by decide)).symm
        · exact (poleCoefV5_eq_zero_of_true Q x _ 2 _ (by decide)).symm
        · symm; rw [poleCoefV5_eq_of_false Q x _ 3 _ (lagW3 3) (by decide) (by decide) (by decide),
            hpc_w3, ha3, mul_zero]
        · symm; rw [poleCoefV5_eq_of_false Q x _ 4 _ (lagW3 3) (by decide) (by decide) (by decide),
            hpc_w3, ha3, mul_zero]
    · -- m₀ = 1: reduces directly to `hkill_m1`!
      have g02 : G (pairV 0 2) = 0 := by
        have h := (hGD_eq (v5Of [0, 3]) (by decide)).1
        simp only [gM, show (v5Of [0, 3] : Vertex 5) 1 = false by decide, ↓reduceIte,
          show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide] at h; dsimp only [w] at h; rw [w03] at h; linear_combination h
      have g12 : G (pairV 1 2) = 0 := by
        have h := (hGD_eq (v5Of [2, 3]) (by decide)).1
        simp only [gM, show (v5Of [2, 3] : Vertex 5) 1 = false by decide, ↓reduceIte,
          show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide] at h; dsimp only [w] at h; rw [w23] at h; linear_combination h
      have g03 : G (pairV 0 3) = 0 := by
        have h := (hGD_eq (v5Of [1, 4]) (by decide)).1; simp only [gM, show (v5Of [1, 4] : Vertex 5) 1 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w14] at h
        exact (mul_eq_zero.mp (by linear_combination h : lam₀ * G (pairV 0 3) = 0)).resolve_left hlam₀
      have g01 : G (pairV 0 1) = 0 := by
        have h := (hGD_eq (v5Of [1, 2]) (by decide)).1; simp only [gM, show (v5Of [1, 2] : Vertex 5) 1 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w12, g12] at h
        exact (mul_eq_zero.mp (by linear_combination h : lam₀ * G (pairV 0 1) = 0)).resolve_left hlam₀
      have g13 : G (pairV 1 3) = -G (pairV 2 3) := by linear_combination hsumG - g01 - g02 - g03 - g12
      have hq : G (pairV 2 3) ≠ 0 := by
        intro hq0; have := g13; rw [hq0, neg_zero] at this
        exact hG_all0 g01 g02 g03 g12 this hq0
      exact hkill_m1 g01 g02 g03 g12 g13 hq
    · -- m₀ = 2: reduces directly to `hkill_m2`!
      have g01 : G (pairV 0 1) = 0 := by
        have h := (hGD_eq (v5Of [0, 1]) (by decide)).1
        simp only [gM, show (v5Of [0, 1] : Vertex 5) 2 = false by decide, ↓reduceIte,
          show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide] at h; dsimp only [w] at h; rw [w01] at h; linear_combination h
      have g02 : G (pairV 0 2) = 0 := by
        have h := (hGD_eq (v5Of [0, 3]) (by decide)).1
        simp only [gM, show (v5Of [0, 3] : Vertex 5) 2 = false by decide, ↓reduceIte,
          show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide] at h; dsimp only [w] at h; rw [w03] at h; linear_combination h
      have g12 : G (pairV 1 2) = 0 := by
        have h := (hGD_eq (v5Of [1, 2]) (by decide)).1; simp only [gM, show (v5Of [1, 2] : Vertex 5) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w12, g01] at h
        exact (mul_eq_zero.mp (by linear_combination -h : lam₀ * G (pairV 1 2) = 0)).resolve_left hlam₀
      have g23 : G (pairV 2 3) = 0 := by
        have h := (hGD_eq (v5Of [2, 4]) (by decide)).1; simp only [gM, show (v5Of [2, 4] : Vertex 5) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w24] at h
        exact (mul_eq_zero.mp (by linear_combination -h : lam₀ * G (pairV 2 3) = 0)).resolve_left hlam₀
      have g03 : G (pairV 0 3) = -G (pairV 1 3) := by linear_combination hsumG - g01 - g02 - g12 - g23
      have hp : G (pairV 1 3) ≠ 0 := by
        intro hp0; have := g03; rw [hp0, neg_zero] at this
        exact hG_all0 g01 g02 this g12 hp0 g23
      exact hkill_m2 g01 g02 g03 g12 g23 hp
    · -- m₀ = 3: G01 = G23 = 0, G02 = -p, G12 = p, G03 = -q, G13 = q
      have g01 : G (pairV 0 1) = 0 := by
        have h := (hGD_eq (v5Of [0, 1]) (by decide)).1
        simp only [gM, show (v5Of [0, 1] : Vertex 5) 3 = false by decide, ↓reduceIte,
          show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide] at h; dsimp only [w] at h; rw [w01] at h; linear_combination h
      have g23 : G (pairV 2 3) = 0 := by
        have h := (hGD_eq (v5Of [3, 4]) (by decide)).1; simp only [gM, show (v5Of [3, 4] : Vertex 5) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w34] at h
        exact (mul_eq_zero.mp (by linear_combination h : lam₀ * G (pairV 2 3) = 0)).resolve_left hlam₀
      have g0212 : G (pairV 0 2) = -G (pairV 1 2) := by
        have h := (hGD_eq (v5Of [1, 3]) (by decide)).1; simp only [gM, show (v5Of [1, 3] : Vertex 5) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w13] at h
        have := (mul_eq_zero.mp (by linear_combination h : lam₀ * (G (pairV 0 2) + G (pairV 1 2)) = 0)).resolve_left hlam₀
        linear_combination this
      have g03 : G (pairV 0 3) = -G (pairV 1 3) := by linear_combination hsumG - g01 - g0212 - g23
      by_cases hp : G (pairV 1 2) = 0
      · have g02 : G (pairV 0 2) = 0 := by rw [g0212, hp, neg_zero]
        have hq : G (pairV 1 3) ≠ 0 := by
          intro hq0; have := g03; rw [hq0, neg_zero] at this
          exact hG_all0 g01 g02 this hp hq0 g23
        exact hkill_m2 g01 g02 g03 hp g23 hq
      · -- p = G(12) ≠ 0: j = 0, l = 4, v₂ = pairV 0 2, S₀ = {0,1,3}, ρ = Pi.single {1,2,3} 1!
        set p : K := G (pairV 1 2)
        set q : K := G (pairV 1 3)
        set bad : Finset K := insert (f - 1 / cD) bad0
        refine ⟨bad, fun ζ hζ ↦ ?_⟩
        have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_insert_of_mem h)
        obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
        set t : K := ζ - f with htdef
        have htne : t ≠ 0 := sub_ne_zero.mpr hζf
        have h1cD : 1 + cD * t ≠ 0 := by
          intro h0'; by_cases hc : cD = 0
          · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
          · apply hζ; refine Finset.mem_insert.mpr (Or.inl ?_)
            dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
        have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
        have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
        set forb : Finset K := {f, ζ, f + p * t / (p + q + cD * q * t)}
        obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 0) (l := 4) (by decide) forb
        have hsf : s ≠ f := fun h ↦ hs_not (by simp [forb, h])
        have hsζ : s ≠ ζ := fun h ↦ hs_not (by simp [forb, h])
        set u : K := s - f with hudef
        have hune : u ≠ 0 := sub_ne_zero.mpr hsf
        have htu : t - u ≠ 0 := by dsimp only [t, u]; intro h; exact hsζ (by linear_combination -h)
        have hforb3 : p * t - u * (p + q + cD * q * t) ≠ 0 := by
          intro h0'; by_cases hd : p + q + cD * q * t = 0
          · rw [hd, mul_zero, sub_zero] at h0'; exact mul_ne_zero hp htne h0'
          · apply hs_not; simp only [forb, Finset.mem_insert, Finset.mem_singleton]; right; right
            rw [← sub_eq_iff_eq_add', eq_div_iff hd]; dsimp only [u] at h0'; linear_combination -h0'
        set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 0 s
        have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
          fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
        have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
            (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
          have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
              ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
                ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
            intro m₁ _ ⟨c, _, hc⟩
            obtain ⟨lam, _, hS2⟩ := alt1_span_eq ζvec hζvec_ne hα hEb hE3 ha0 rfl ha1 ha2 ha3 m₁ c hc
            rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                hpc_eq, g01, g0212, hD01, hD02, hD12, p] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : lam * (p * (1 + cD * t) / t) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hp h1cD) htne)
              rw [hlam0, zero_mul, zero_add] at hb
              have h' : -p / u = 0 := by (try dsimp only [t, u, p] at hb ⊢); linear_combination hb
              exact div_ne_zero (neg_ne_zero.mpr hp) hune h'
            · have ha := hS2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
                hpc_eq, g0212, hD02, p] at ha
              have h' : -p / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
            · have ha := hS2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
                hpc_eq, g0212, hD02, p] at ha
              have h' : -p / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                hpc_eq, g01, g0212, hD01, hD02, hD12, p] at ha hb
              have hlam_ne : lam ≠ 0 := by
                intro hlam0
                rw [hlam0, zero_mul, zero_add] at ha
                have h' : -p / t = 0 := by (try dsimp only [t, u, p] at ha ⊢); linear_combination ha
                exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
              have h' : lam * (p * (u - t) / (t * u)) = 0 := by
                dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
              exact mul_ne_zero hlam_ne (div_ne_zero (mul_ne_zero hp (by intro h; exact htu (by linear_combination -h))) (mul_ne_zero htne hune)) h'
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 4 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
                hpc_eq, g01, g0212, hD01, hD02, hD12, p, q] at ha hb
              have hlam_eq : lam * (1 + cD * t) = 1 := by
                have h1' : (lam * (1 + cD * t) - 1) * (p / t) = 0 := by
                  dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
                linear_combination (mul_eq_zero.mp h1').resolve_right (div_ne_zero hp htne)
              have h' : (p * t - u * (p + q + cD * q * t)) / (t * u) = 0 := by
                have hb' : lam * (p * (u - t) / (t * u)) + q / t = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
                have hmul := congrArg ((1 + cD * t) * ·) hb'
                rw [mul_zero] at hmul
                dsimp only [t, u] at *
                field_simp [htne, hune] at hmul ⊢
                linear_combination -hmul + p * (u - t) * hlam_eq
              exact div_ne_zero hforb3 (mul_ne_zero htne hune) h'
          obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
            (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
          refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
          have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
          rw [poleLim_eq, div_eq_iff hNm]
          have hm := hηC m (Finset.mem_univ m)
          simp only [poleConsLin_apply] at hm; linear_combination -hm
        obtain ⟨η, hN, hlim⟩ := hex_η
        left; refine ⟨pairV 0 2, by decide, hg_of_G (pairV 0 2) (by decide) (by rw [g0212]; exact neg_ne_zero.mpr hp), ?_⟩
        rw [← hx123]
        let S : Fin 1 → Vertex 5 := ![v5Of [1, 2, 3]]
        let c : Fin 1 → K := ![1]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 0 2) (by decide) 0 4 (by decide) η hN hlim hAl S c
          (by intro i hi; fin_cases i; simp only [S, Matrix.cons_val_zero] at hi ⊢; decide) ?_
        intro m; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, S, c,
          Matrix.cons_val_zero, one_mul]
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · rw [Function.update_self,
            poleCoefV5_eq_of_false Q x s 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x s 0 _ (by decide), hpc_w3, ha3, mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 _ (by decide)]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 2 _ (lagW3 3) (by decide) (by decide) (by decide),
            hpc_w3, ha3, mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 _ (by decide)]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 2) (by decide) (by decide) (by decide),
            hpc_w3, hpc_w3, ha2]
    · -- m₀ = 4: G01 = G03 = G23 = 0, G02 + G12 + G13 = 0!
      have g01 : G (pairV 0 1) = 0 := by
        have h := (hGD_eq (v5Of [0, 1]) (by decide)).1
        simp only [gM, show (v5Of [0, 1] : Vertex 5) 4 = false by decide, ↓reduceIte,
          show Fin.removeNth 4 (v5Of [0, 1]) = pairV 0 1 by decide] at h; dsimp only [w] at h; rw [w01] at h; linear_combination h
      have g03 : G (pairV 0 3) = 0 := by
        have h := (hGD_eq (v5Of [0, 3]) (by decide)).1
        simp only [gM, show (v5Of [0, 3] : Vertex 5) 4 = false by decide, ↓reduceIte,
          show Fin.removeNth 4 (v5Of [0, 3]) = pairV 0 3 by decide] at h; dsimp only [w] at h; rw [w03] at h; linear_combination h
      have g23 : G (pairV 2 3) = 0 := by
        have h := (hGD_eq (v5Of [2, 3]) (by decide)).1
        simp only [gM, show (v5Of [2, 3] : Vertex 5) 4 = false by decide, ↓reduceIte,
          show Fin.removeNth 4 (v5Of [2, 3]) = pairV 2 3 by decide] at h; dsimp only [w] at h; rw [w23] at h; linear_combination h
      have gsum : G (pairV 0 2) + G (pairV 1 2) + G (pairV 1 3) = 0 := by
        linear_combination hsumG - g01 - g03 - g23
      by_cases hG02 : G (pairV 0 2) ≠ 0
      · -- p := -G(02) ≠ 0, q := G(13), G(12) = p - q: j = 0, l = 4, v₂ = pairV 0 2, ρ = +1 on [1,2,3]!
        set p : K := -G (pairV 0 2)
        have hp : p ≠ 0 := neg_ne_zero.mpr hG02
        set q : K := G (pairV 1 3)
        have g02e : G (pairV 0 2) = -p := by dsimp only [p]; ring
        have g12e : G (pairV 1 2) = p - q := by linear_combination gsum + g02e
        set bad : Finset K := insert (f - 1 / cD) bad0
        refine ⟨bad, fun ζ hζ ↦ ?_⟩
        have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_insert_of_mem h)
        obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
        set t : K := ζ - f with htdef
        have htne : t ≠ 0 := sub_ne_zero.mpr hζf
        have h1cD : 1 + cD * t ≠ 0 := by
          intro h0'; by_cases hc : cD = 0
          · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
          · apply hζ; refine Finset.mem_insert.mpr (Or.inl ?_)
            dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
        have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
        have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
        set forb : Finset K := {f, ζ, f + p * t / (p - q - cD * q * t)}
        obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 0) (l := 4) (by decide) forb
        have hsf : s ≠ f := fun h ↦ hs_not (by simp [forb, h])
        have hsζ : s ≠ ζ := fun h ↦ hs_not (by simp [forb, h])
        set u : K := s - f with hudef
        have hune : u ≠ 0 := sub_ne_zero.mpr hsf
        have htu : t - u ≠ 0 := by dsimp only [t, u]; intro h; exact hsζ (by linear_combination -h)
        have hforb3 : p * t - u * (p - q - cD * q * t) ≠ 0 := by
          intro h0'; by_cases hd : p - q - cD * q * t = 0
          · rw [hd, mul_zero, sub_zero] at h0'; exact mul_ne_zero hp htne h0'
          · apply hs_not; simp only [forb, Finset.mem_insert, Finset.mem_singleton]; right; right
            rw [← sub_eq_iff_eq_add', eq_div_iff hd]; dsimp only [u] at h0'; linear_combination -h0'
        set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 0 s
        have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
          fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
        have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
            (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
          have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
              ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
                ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
            intro m₁ _ ⟨c, _, hc⟩
            obtain ⟨lam, _, hS2⟩ := alt1_span_eq ζvec hζvec_ne hα hEb hE3 ha0 rfl ha1 ha2 ha3 m₁ c hc
            rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                hpc_eq, g01, g02e, g12e, hD01, hD02, hD12] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : lam * (p * (1 + cD * t) / t) = 0 := by
                  dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
                exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hp h1cD) htne)
              rw [hlam0, zero_mul, zero_add] at hb
              have h' : -p / u = 0 := by (try dsimp only [t, u, p] at hb ⊢); linear_combination hb
              exact div_ne_zero (neg_ne_zero.mpr hp) hune h'
            · have ha := hS2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
                hpc_eq, g02e, hD02] at ha
              have h' : -p / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
            · have ha := hS2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
                hpc_eq, g02e, hD02] at ha
              have h' : -p / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                hpc_eq, g01, g02e, g12e, hD01, hD02, hD12] at ha hb
              have hlam_eq : lam * (1 + cD * t) = 1 := by
                have h1' : (lam * (1 + cD * t) - 1) * (p / t) = 0 := by
                  dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
                linear_combination (mul_eq_zero.mp h1').resolve_right (div_ne_zero hp htne)
              have h' : (p * t - u * (p - q - cD * q * t)) / (t * u) = 0 := by
                have h1' : lam * (p * (u - t) - q * u * (1 + cD * t)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
                have h2' := congrArg ((1 + cD * t) * ·) h1'
                rw [mul_zero] at h2'
                -- Wait: if lam * (1 + cD * t) = 1, then (p*(u-t) - q*u*(1+cD*t)) = 0!
                have h3' : p * (u - t) - q * u * (1 + cD * t) = 0 := by
                  linear_combination h2' - (p * (u - t) - q * u * (1 + cD * t)) * hlam_eq
                field_simp [htne, hune]; linear_combination -h3'
              exact div_ne_zero hforb3 (mul_ne_zero htne hune) h'
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 4 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
                hpc_eq, g01, g02e, g12e, hD01, hD02, hD12, q] at ha hb
              have hlam_eq : lam * (1 + cD * t) = 1 := by
                have h1' : (lam * (1 + cD * t) - 1) * (p / t) = 0 := by
                  dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
                linear_combination (mul_eq_zero.mp h1').resolve_right (div_ne_zero hp htne)
              have h' : p * (t - u) / (t * u) = 0 := by
                have h1' : lam * (p * (u - t) - q * u * (1 + cD * t)) + q * u = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
                have h2' := congrArg ((1 + cD * t) * ·) h1'
                rw [mul_zero] at h2'
                have h3' : p * (u - t) = 0 := by
                  linear_combination h2' - (p * (u - t) - q * u * (1 + cD * t)) * hlam_eq
                field_simp [htne, hune]; linear_combination -h3'
              exact div_ne_zero (mul_ne_zero hp htu) (mul_ne_zero htne hune) h'
          obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
            (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
          refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
          have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
          rw [poleLim_eq, div_eq_iff hNm]
          have hm := hηC m (Finset.mem_univ m)
          simp only [poleConsLin_apply] at hm; linear_combination -hm
        obtain ⟨η, hN, hlim⟩ := hex_η
        left; refine ⟨pairV 0 2, by decide, hg_of_G (pairV 0 2) (by decide) hG02, ?_⟩
        rw [← hx123]
        let S : Fin 1 → Vertex 5 := ![v5Of [1, 2, 3]]
        let c : Fin 1 → K := ![1]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 0 2) (by decide) 0 4 (by decide) η hN hlim hAl S c
          (by intro i hi; fin_cases i; simp only [S, Matrix.cons_val_zero] at hi ⊢; decide) ?_
        intro m; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, S, c,
          Matrix.cons_val_zero, one_mul]
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · rw [Function.update_self,
            poleCoefV5_eq_of_false Q x s 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x s 0 _ (by decide), hpc_w3, ha3, mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 _ (by decide)]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 2 _ (lagW3 3) (by decide) (by decide) (by decide),
            hpc_w3, ha3, mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 _ (by decide)]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 2) (by decide) (by decide) (by decide),
            hpc_w3, hpc_w3, ha2]
      · -- G(02) = 0, so G = [0, 0, 0, p, -p, 0] with p = G(12) ≠ 0: j = 0, l = 4, v₂ = pairV 1 2, ρ = -1 on [1,2,3]!
        push Not at hG02
        set p : K := G (pairV 1 2)
        have g13e : G (pairV 1 3) = -p := by linear_combination gsum - hG02
        have hp : p ≠ 0 := by
          intro hp0; have := g13e; rw [hp0, neg_zero] at this
          exact hG_all0 g01 hG02 g03 hp0 this g23
        set bad : Finset K := insert (f - 1 / cD) bad0
        refine ⟨bad, fun ζ hζ ↦ ?_⟩
        have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_insert_of_mem h)
        obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
        set t : K := ζ - f with htdef
        have htne : t ≠ 0 := sub_ne_zero.mpr hζf
        have h1cD : 1 + cD * t ≠ 0 := by
          intro h0'; by_cases hc : cD = 0
          · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
          · apply hζ; refine Finset.mem_insert.mpr (Or.inl ?_)
            dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
        have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
        have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
        obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 0) (l := 4) (by decide) {f, ζ}
        have hsf : s ≠ f := fun h ↦ hs_not (by simp [h])
        have hsζ : s ≠ ζ := fun h ↦ hs_not (by simp [h])
        set u : K := s - f with hudef
        have hune : u ≠ 0 := sub_ne_zero.mpr hsf
        have htu : t - u ≠ 0 := by dsimp only [t, u]; intro h; exact hsζ (by linear_combination -h)
        set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 0 s
        have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
          fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
        have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
            (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
          have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
              ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
                ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
            intro m₁ _ ⟨c, _, hc⟩
            obtain ⟨lam, _, hS2⟩ := alt1_span_eq ζvec hζvec_ne hα hEb hE3 ha0 rfl ha1 ha2 ha3 m₁ c hc
            rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
            · have ha := hS2 (v5Of [1, 2]) (by decide); have hb := hS2 (v5Of [2, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                show Fin.removeNth 0 (v5Of [2, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
                hpc_eq, g01, hD01, hD12, p] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : u * (lam * (-p * (1 + cD * t) / t)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                exact (mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hune)).resolve_right (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp) h1cD) htne)
              rw [hlam0, zero_mul, zero_add] at hb
              have h' : p / u = 0 := by (try dsimp only [t, u, p] at hb ⊢); linear_combination hb
              exact div_ne_zero hp hune h'
            · have ha := hS2 (v5Of [1, 2]) (by decide); have hb := hS2 (v5Of [2, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                show Fin.removeNth 0 (v5Of [2, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
                hpc_eq, g01, hD01, hD12, p] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : u * (lam * (-p * (1 + cD * t) / t)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                exact (mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hune)).resolve_right (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp) h1cD) htne)
              rw [hlam0, zero_mul, zero_add] at hb
              have h' : p / t = 0 := by (try dsimp only [t, u, p] at hb ⊢); linear_combination hb
              exact div_ne_zero hp htne h'
            · have ha := hS2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 0 (v5Of [1, 4]) = pairV 0 3 by decide,
                show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
                show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
                hpc_eq, g03, g13e, hD03, hD13] at ha
              have h' : u * (-p / t) = 0 := by dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
              exact mul_ne_zero hune (div_ne_zero (neg_ne_zero.mpr hp) htne) h'
            · have ha := hS2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 0 (v5Of [1, 4]) = pairV 0 3 by decide,
                show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
                show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
                hpc_eq, g03, g13e, hD03, hD13] at ha
              have h' : u * (-p / t) = 0 := by dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
              exact mul_ne_zero hune (div_ne_zero (neg_ne_zero.mpr hp) htne) h'
            · have ha := hS2 (v5Of [1, 2]) (by decide); have hb := hS2 (v5Of [2, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide,
                show Fin.removeNth 0 (v5Of [2, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [2, 3]) = pairV 2 3 by decide,
                hpc_eq, g01, g23, hD01, hD12, p] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : lam * (p * (t - u) / (t * u)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
                exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hp htu) (mul_ne_zero htne hune))
              rw [hlam0, zero_mul, zero_add] at ha
              have h' : p / t = 0 := by (try dsimp only [t, u, p] at ha ⊢); linear_combination ha
              exact div_ne_zero hp htne h'
          obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
            (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
          refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
          have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
          rw [poleLim_eq, div_eq_iff hNm]
          have hm := hηC m (Finset.mem_univ m)
          simp only [poleConsLin_apply] at hm; linear_combination -hm
        obtain ⟨η, hN, hlim⟩ := hex_η
        left; refine ⟨pairV 1 2, by decide, hg_of_G (pairV 1 2) (by decide) hp, ?_⟩
        rw [← hx123]
        let S : Fin 1 → Vertex 5 := ![v5Of [1, 2, 3]]
        let c : Fin 1 → K := ![-1]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 1 2) (by decide) 0 4 (by decide) η hN hlim hAl S c
          (by intro i hi; fin_cases i; simp only [S, Matrix.cons_val_zero] at hi ⊢; decide) ?_
        intro m; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, S, c,
          Matrix.cons_val_zero]
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · rw [Function.update_self,
            poleCoefV5_eq_of_false Q x s 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x s 0 _ (by decide), hpc_w3, ha3, mul_zero, mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 1 _ (lagW3 3) (by decide) (by decide) (by decide),
            hpc_w3, ha3, mul_zero, mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 _ (by decide), mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 _ (by decide), mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 1) (by decide) (by decide) (by decide),
            hpc_w3, hpc_w3, ha1]; ring
  · -- Subcase A: `¬ ∃ m₀ lam₀ cD, ...` → prove 5-of-5 equal-ζ exists_eta holds co-finitely, then apply `hkill_equal_t`!
    push Not at hsub
    apply hkill_equal_t
    -- For each m₀ : Fin 5, find at most ONE bad ζ where `poleNLin m₀ ∈ span(poleConsLin ζ m)`!
    have hbad_m0 : ∀ m₀ : Fin 5, ∃ bad_m : Finset K, ∀ ζ : K, ζ ∉ bad_m → ζ ≠ f →
        ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
          ∀ v, poleNLin Q x m₀ v = ∑ m : Fin 5, c m * poleConsLin Q x ζ m v := by
      intro m₀
      -- Pick S₂* := Fin.insertNth m₀ false v₂0: has gM m₀ S₂* = G v₂0 ≠ 0!
      set Sstar : Vertex 5 := Fin.insertNth m₀ false v₂0
      have hSstar_wt : Cube.weight Sstar = 2 := by
        show Cube.weight (Fin.insertNth m₀ false v₂0) = 2; rw [wt_ins_false_at, hv₂0]
      have hSstar_g : gM m₀ Sstar ≠ 0 := by
        simp only [gM, Sstar, Fin.insertNth_apply_same, ↓reduceIte, Fin.removeNth_insertNth]
        intro h0'; apply hgv₂0
        have hvt : v₂0 ≠ top4V := fun h ↦ by rw [h] at hv₂0; exact absurd hv₂0 (by decide)
        rw [← hG_rel v₂0 hvt, h0', mul_zero]
      -- If w Sstar = 0, then either w ≡ 0 (killed in 2 lines by [0,1] or [2,3]!) or some S₂ has w S₂ ≠ 0!
      by_cases hw_zero : ∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → w S₂ = 0
      · refine ⟨∅, fun ζ _ hζf ⟨c, _, hc⟩ ↦ ?_⟩
        obtain ⟨lam, _, hS2⟩ := alt1_span_eq (fun _ ↦ ζ) (fun _ ↦ hζf) hα hEb hE3 ha0 rfl ha1 ha2 ha3 m₀ c hc
        -- From hw_zero on all 10 pairs: G03 = G23 = 0, G01 = G12 = -G02, G13 = -G01!
        have hw_vals : w (v5Of [0, 1]) = 0 ∧ w (v5Of [0, 2]) = -G (pairV 0 1) - G (pairV 0 2) ∧
            w (v5Of [0, 4]) = -G (pairV 0 3) ∧ w (v5Of [1, 2]) = G (pairV 0 1) - G (pairV 1 2) ∧
            w (v5Of [2, 3]) = 0 ∧ w (v5Of [3, 4]) = G (pairV 2 3) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (dsimp only [w]; rw [Fin.sum_univ_five]; simp [v5Of,
              show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
              show Fin.removeNth 1 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 2 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 3 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
              show Fin.removeNth 0 (v5Of [2, 3]) = pairV 1 2 by decide,
              show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
              show Fin.removeNth 0 (v5Of [3, 4]) = pairV 2 3 by decide,
              show Fin.removeNth 1 (v5Of [3, 4]) = pairV 2 3 by decide,
              show Fin.removeNth 2 (v5Of [3, 4]) = pairV 2 3 by decide]; try ring)
        have g03 : G (pairV 0 3) = 0 := by have := hw_zero (v5Of [0, 4]) (by decide); rw [hw_vals.2.2.1] at this; linear_combination -this
        have g23 : G (pairV 2 3) = 0 := by have := hw_zero (v5Of [3, 4]) (by decide); rw [hw_vals.2.2.2.2.2] at this; exact this
        have g12 : G (pairV 1 2) = G (pairV 0 1) := by have := hw_zero (v5Of [1, 2]) (by decide); rw [hw_vals.2.2.2.1] at this; linear_combination -this
        have g02 : G (pairV 0 2) = -G (pairV 0 1) := by have := hw_zero (v5Of [0, 2]) (by decide); rw [hw_vals.2.1] at this; linear_combination -this
        have g01_ne : G (pairV 0 1) ≠ 0 := by
          intro h0'
          have g13 : G (pairV 1 3) = 0 := by linear_combination hsumG - h0' - g02 - g03 - g12 - g23
          have g02' : G (pairV 0 2) = 0 := by rw [g02, h0', neg_zero]
          have g12' : G (pairV 1 2) = 0 := by rw [g12, h0']
          exact hG_all0 h0' g02' g03 g12' g13 g23
        have htne : ζ - f ≠ 0 := sub_ne_zero.mpr hζf
        -- For m₀ ∈ {0, 1}, test S₂ = [2, 3] (w = wD = 0, g = G(12) = G(01) ≠ 0)!
        -- For m₀ ∈ {2, 3, 4}, test S₂ = [0, 1] (w = wD = 0, g = G(01) ≠ 0)!
        rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
        · have h := hS2 (v5Of [2, 3]) (by decide); rw [Fin.sum_univ_five] at h
          simp only [v5Of, Fin.isValue, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Fin.removeNth 0 (v5Of [2, 3]) = pairV 1 2 by decide,
            show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide] at h
          have h' : G (pairV 1 2) / (ζ - f) = 0 := by dsimp only [G] at h ⊢; linear_combination h
          rw [g12] at h'; exact div_ne_zero g01_ne htne h'
        · have h := hS2 (v5Of [2, 3]) (by decide); rw [Fin.sum_univ_five] at h
          simp only [v5Of, Fin.isValue, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Fin.removeNth 0 (v5Of [2, 3]) = pairV 1 2 by decide,
            show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide] at h
          have h' : G (pairV 1 2) / (ζ - f) = 0 := by dsimp only [G] at h ⊢; linear_combination h
          rw [g12] at h'; exact div_ne_zero g01_ne htne h'
        · have h := hS2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at h
          simp only [v5Of, Fin.isValue, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
            show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide] at h
          have h' : G (pairV 0 1) / (ζ - f) = 0 := by dsimp only [G] at h ⊢; linear_combination h
          exact div_ne_zero g01_ne htne h'
        · have h := hS2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at h
          simp only [v5Of, Fin.isValue, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
            show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide] at h
          have h' : G (pairV 0 1) / (ζ - f) = 0 := by dsimp only [G] at h ⊢; linear_combination h
          exact div_ne_zero g01_ne htne h'
        · have h := hS2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at h
          simp only [v5Of, Fin.isValue, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
            show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
            show Fin.removeNth 4 (v5Of [0, 1]) = pairV 0 1 by decide] at h
          have h' : G (pairV 0 1) / (ζ - f) = 0 := by dsimp only [G] at h ⊢; linear_combination h
          exact div_ne_zero g01_ne htne h'
      · -- Not all w S₂ are 0!
        push Not at hw_zero
        -- By `hsub m₀`, there is NO (lam₀ ≠ 0, cD) making ∀ S₂, gM m₀ S₂ + lam₀ * w S₂ = 0 ∧ wD S₂ = cD * w S₂.
        -- Consider the cross-product `A(S₂) + t * B(S₂) = 0` between Sstar and S₂:
        -- A(S₂) := gM m₀ S₂ * w Sstar - gM m₀ Sstar * w S₂
        -- B(S₂) := gM m₀ S₂ * wD Sstar - gM m₀ Sstar * wD S₂
        have hex_AB : ∃ S₂ : Vertex 5, Cube.weight S₂ = 2 ∧
            (gM m₀ S₂ * w Sstar - gM m₀ Sstar * w S₂ ≠ 0 ∨
             gM m₀ S₂ * wD Sstar - gM m₀ Sstar * wD S₂ ≠ 0) := by
          by_contra hall; push Not at hall
          have hwSstar : w Sstar ≠ 0 := by
            intro h0'
            obtain ⟨S₂, hS₂, hwne⟩ := hw_zero
            have hA := (hall S₂ hS₂).1
            rw [h0', mul_zero, zero_sub, neg_eq_zero] at hA
            exact hwne ((mul_eq_zero.mp hA).resolve_left hSstar_g)
          set lam₀ : K := -gM m₀ Sstar / w Sstar
          set cD : K := wD Sstar / w Sstar
          have hlam₀ : lam₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hSstar_g) hwSstar
          obtain ⟨S₂, hS₂, hne⟩ := hsub m₀ lam₀ cD hlam₀
          obtain ⟨hA, hB⟩ := hall S₂ hS₂
          have h1' : gM m₀ S₂ + lam₀ * w S₂ = 0 := by
            dsimp only [lam₀]; field_simp [hwSstar]; linear_combination hA
          have h2' : wD S₂ = cD * w S₂ := by
            have hmul : gM m₀ Sstar * (wD S₂ - cD * w S₂) = 0 := by
              have hc : gM m₀ S₂ = -lam₀ * w S₂ := by linear_combination h1'
              dsimp only [cD, lam₀] at hc ⊢
              field_simp [hwSstar] at hc ⊢
              linear_combination -w Sstar * hB + wD Sstar * hc
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hSstar_g)
          exact hne h1' h2'
        obtain ⟨S₂, hS₂, hAB⟩ := hex_AB
        set A : K := gM m₀ S₂ * w Sstar - gM m₀ Sstar * w S₂
        set B : K := gM m₀ S₂ * wD Sstar - gM m₀ Sstar * wD S₂
        refine ⟨{f - A / B}, fun ζ hζ hζf ⟨c, _, hc⟩ ↦ ?_⟩
        obtain ⟨lam, _, hS⟩ := alt1_span_eq (fun _ ↦ ζ) (fun _ ↦ hζf) hα hEb hE3 ha0 rfl ha1 ha2 ha3 m₀ c hc
        have hlin_eq : ∀ S : Vertex 5, Cube.weight S = 2 →
            lam * (w S + (ζ - f) * wD S) + gM m₀ S = 0 := by
          intro S hSw
          have h := hS S hSw
          have htne : ζ - f ≠ 0 := sub_ne_zero.mpr hζf
          have hsum_eq : (∑ m : Fin 5, if S m = false then
              ((![1, -1, 1, -1, (0 : K)] : Fin 5 → K) m / (ζ - f)) * poleCoef Q x ζ (Fin.removeNth m S) else 0) =
              (w S + (ζ - f) * wD S) / (ζ - f) := by
            dsimp only [w, wD]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            split_ifs
            · rw [hpc_eq]; field_simp [htne]
            · ring
          rw [hsum_eq] at h
          have hmul := congrArg ((ζ - f) * ·) h
          rw [mul_zero] at hmul
          have h2' : (ζ - f) * (if S m₀ = false then G (Fin.removeNth m₀ S) / (ζ - f) else 0) = gM m₀ S := by
            dsimp only [gM]; split_ifs
            · field_simp [htne]
            · ring
          rw [mul_add, h2'] at hmul
          have h3' : (ζ - f) * (lam * ((w S + (ζ - f) * wD S) / (ζ - f))) =
              lam * (w S + (ζ - f) * wD S) := by field_simp [htne]
          rw [h3'] at hmul; exact hmul
        have h1' := hlin_eq Sstar hSstar_wt
        have h2' := hlin_eq S₂ hS₂
        have hlam_ne : lam ≠ 0 := by
          intro h0'; rw [h0', zero_mul, zero_add] at h1'; exact hSstar_g h1'
        have hcross_eq : lam * (A + (ζ - f) * B) = 0 := by
          dsimp only [A, B]; linear_combination gM m₀ S₂ * h1' - gM m₀ Sstar * h2'
        have hAB0 : A + (ζ - f) * B = 0 := (mul_eq_zero.mp hcross_eq).resolve_left hlam_ne
        by_cases hB0' : B = 0
        · rw [hB0', mul_zero, add_zero] at hAB0
          rcases hAB with h | h
          · exact h hAB0
          · exact h hB0'
        · apply hζ; rw [Finset.mem_singleton]
          field_simp [hB0']; linear_combination hAB0
    choose badm hbadm using hbad_m0
    refine ⟨insert f (Finset.univ.biUnion badm), fun ζ hζ ↦ ?_⟩
    have hζf : ζ ≠ f := fun h ↦ hζ (by rw [h]; exact Finset.mem_insert_self _ _)
    have hnot : ∀ m₀ ∈ (Finset.univ : Finset (Fin 5)),
        ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
          ∀ v, poleNLin Q x m₀ v = ∑ m : Fin 5, c m * poleConsLin Q x ζ m v := by
      intro m₀ _
      refine hbadm m₀ ζ (fun hm ↦ hζ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_univ _, hm⟩))) hζf
    obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
      (fun m ↦ poleConsLin Q x ζ m) (fun m ↦ poleNLin Q x m) hnot
    refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
    have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
    rw [poleLim_eq, div_eq_iff hNm]
    have hm := hηC m (Finset.mem_univ m)
    simp only [poleConsLin_apply] at hm; linear_combination -hm

set_option maxHeartbeats 2000000 in
/-- **Alternating triple 2 kill:** exact mirror of `altTriple1_cofinite_kill` for
`a = (0, a₁, -a₁, a₁)` (`a₁ ≠ 0`). -/
theorem altTriple2_cofinite_kill [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hg_ex : ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hgoodζ : ∃ ζ₀ : K, eval ![x₁, x₂, x₃, ζ₀] (allDegA Q) ≠ 0 ∧
      eval ![x₂, x₃, ζ₀] (allDegAlpha Q) ≠ 0)
    (halt : eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 0) (pderiv top4V Q)) = 0 ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 1) (pderiv top4V Q)) ≠ 0 ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 2) (pderiv top4V Q)) =
        -eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 1) (pderiv top4V Q)) ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 3) (pderiv top4V Q)) =
        eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 1) (pderiv top4V Q))) :
    PointKill Q x₀ x₁ x₂ x₃ := by
  classical
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃] with hxdef
  set DAb := layeredGradA Q x₀ x₁ x₂ x₃ bot4V with hDAb
  set DBb := layeredGradB Q x₀ x₁ x₂ x₃ bot4V with hDBb
  set f : K := -DBb / DAb with hfdef
  set a1 : K := eval (poleZ x) (pderiv (lagW3 1) (pderiv top4V Q)) with ha1def
  obtain ⟨ha0, ha1, ha2, ha3⟩ := halt
  have hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0 := by
    rw [hxdef, eval_poleZ_layeredGradA]; exact hDA
  obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  have hA0 : eval (poleZ x) (pderiv top4V Q) = 0 := by rw [hxdef, eval_poleZ_pderiv_top hMA]; exact hA0'
  have hB0 : eval (poleZ x) (killVarBT top4V Q) = 0 := by rw [hxdef, eval_poleZ_killVar hMA]; exact hB0'
  have hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
    rw [hxdef, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (by decide),
      ← hDAb, ← hDBb, hfdef]; field_simp [hDA]
  have hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) :=
    fun r ↦ poleGradE_lagW3_eq_neg_f hMA hΔ hW0R hT hgen x₃ hDA r
  set G : Vertex 4 → K := fun v ↦ poleCoef Q x f v with hGdef
  set D : Vertex 4 → K := fun v ↦ eval (poleZ x) (pderiv v (pderiv top4V Q)) with hDdef
  have hpc_eq : ∀ (z : K) (v : Vertex 4), poleCoef Q x z v = G v + (z - f) * D v := fun z v ↦ by
    simp only [G, D, poleCoef]; ring
  have hpc_w3 : ∀ (z : K) (r : Fin 4), poleCoef Q x z (lagW3 r) =
      (z - f) * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) := fun z r ↦ by
    unfold poleCoef; rw [hE3 r]; ring
  have hG_rel : ∀ v : Vertex 4, v ≠ top4V →
      DAb * G v = DAb * layeredGradB Q x₀ x₁ x₂ x₃ v - DBb * layeredGradA Q x₀ x₁ x₂ x₃ v := by
    intro v hv
    simp only [hGdef, poleCoef, hxdef, eval_poleZ_layeredGradB hMA _ _ _ _ _ hv,
      eval_poleZ_layeredGradA, hfdef]
    field_simp [hDA]; ring
  have hg_of_G : ∀ v : Vertex 4, Cube.weight v = 2 → G v ≠ 0 →
      DAb * layeredGradB Q x₀ x₁ x₂ x₃ v - DBb * layeredGradA Q x₀ x₁ x₂ x₃ v ≠ 0 := by
    intro v hv hGv
    have hvt : v ≠ top4V := fun h ↦ by rw [h] at hv; exact absurd hv (by decide)
    rw [← hG_rel v hvt]; exact mul_ne_zero hDA hGv
  have hsumG : G (pairV 0 1) + G (pairV 0 2) + G (pairV 0 3) +
      G (pairV 1 2) + G (pairV 1 3) + G (pairV 2 3) = 0 := by
    have hs := sum_g2_eq_zero_of_genericPole hMA hΔ hW0R hgen x₃ hDA
    have hfilt : (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = 2) =
        {pairV 0 1, pairV 0 2, pairV 0 3, pairV 1 2, pairV 1 3, pairV 2 3} := by decide
    rw [hfilt] at hs
    have hmul : DAb * (G (pairV 0 1) + G (pairV 0 2) + G (pairV 0 3) +
        G (pairV 1 2) + G (pairV 1 3) + G (pairV 2 3)) = 0 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at hs
      rw [mul_add, mul_add, mul_add, mul_add, mul_add,
        hG_rel (pairV 0 1) (by decide), hG_rel (pairV 0 2) (by decide),
        hG_rel (pairV 0 3) (by decide), hG_rel (pairV 1 2) (by decide),
        hG_rel (pairV 1 3) (by decide), hG_rel (pairV 2 3) (by decide)]
      linear_combination hs
    exact (mul_eq_zero.mp hmul).resolve_left hDA
  obtain ⟨v₂0, hv₂0, hgv₂0⟩ := hg_ex
  have hG_ne0 : G (pairV 0 1) ≠ 0 ∨ G (pairV 0 2) ≠ 0 ∨ G (pairV 0 3) ≠ 0 ∨
      G (pairV 1 2) ≠ 0 ∨ G (pairV 1 3) ≠ 0 ∨ G (pairV 2 3) ≠ 0 := by
    by_contra hall; push Not at hall
    have hG0 : G v₂0 = 0 := by
      rcases wt2_eq_pairV_at v₂0 hv₂0 with h | h | h | h | h | h
      · rw [h]; exact hall.1
      · rw [h]; exact hall.2.1
      · rw [h]; exact hall.2.2.1
      · rw [h]; exact hall.2.2.2.1
      · rw [h]; exact hall.2.2.2.2.1
      · rw [h]; exact hall.2.2.2.2.2
    have hvt : v₂0 ≠ top4V := fun h ↦ by rw [h] at hv₂0; exact absurd hv₂0 (by decide)
    apply hgv₂0; rw [← hG_rel v₂0 hvt, hG0, mul_zero]
  have hG_all0 : G (pairV 0 1) = 0 → G (pairV 0 2) = 0 → G (pairV 0 3) = 0 →
      G (pairV 1 2) = 0 → G (pairV 1 3) = 0 → G (pairV 2 3) = 0 → False := by
    intro a1 a2 a3 a4 a5 a6
    rcases hG_ne0 with h | h | h | h | h | h
    · exact h a1
    · exact h a2
    · exact h a3
    · exact h a4
    · exact h a5
    · exact h a6
  let qA : Polynomial K := aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegA Q)
  let qα : Polynomial K := aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegAlpha Q)
  have hqA_eval : ∀ z : K, qA.eval z = eval ![x₁, x₂, x₃, z] (allDegA Q) := eval_aeval_4_at (allDegA Q) x₁ x₂ x₃
  have hqα_eval : ∀ z : K, qα.eval z = eval ![x₂, x₃, z] (allDegAlpha Q) := eval_aeval_3_at (allDegAlpha Q) x₂ x₃
  obtain ⟨ζ₀, hζ₀A, hζ₀α⟩ := hgoodζ
  have hqA0 : qA ≠ 0 := fun h ↦ hζ₀A (by rw [← hqA_eval, h, Polynomial.eval_zero])
  have hqα0 : qα ≠ 0 := fun h ↦ hζ₀α (by rw [← hqα_eval, h, Polynomial.eval_zero])
  set bad0 : Finset K := insert f (qA.roots.toFinset ∪ qα.roots.toFinset)
  have hgood0 : ∀ ζ : K, ζ ∉ bad0 →
      ζ ≠ f ∧ eval ![x₁, x₂, x₃, ζ] (allDegA Q) ≠ 0 ∧ eval ![x₂, x₃, ζ] (allDegAlpha Q) ≠ 0 := by
    intro ζ hζ
    refine ⟨fun h ↦ hζ (by rw [h]; exact Finset.mem_insert_self _ _), fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · exact hζ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqA0).mpr (by change qA.eval ζ = 0; rw [hqA_eval]; exact h0)))))
    · exact hζ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqα0).mpr (by change qα.eval ζ = 0; rw [hqα_eval]; exact h0)))))
  have hkill_equal_t : (∃ bad_e : Finset K, ∀ ζ : K, ζ ∉ bad_e →
      ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧ (∀ m : Fin 5, poleLim Q x η m = ζ)) →
      PointKill Q x₀ x₁ x₂ x₃ := by
    rintro ⟨bad_e, hex_e⟩
    have hkill_v2 : ∀ (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2) (hGv : G v₂ ≠ 0)
        (bad_extra : Finset K)
        (hh : ∀ (ζ c : K) (η : Vertex 5 → K), ζ ∉ bad_extra → ζ ∉ bad0 →
          (∀ m, poleN Q x η m ≠ 0) → (∀ m, poleLim Q x η m = ζ) →
          (∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
            (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0) →
          eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv v₂ (topAt c Q)) = 0),
        PointKill Q x₀ x₁ x₂ x₃ := by
      intro v₂ hv₂ hGv bad_extra hh
      refine ⟨bad0 ∪ bad_e ∪ bad_extra, fun ζ hζ ↦ Or.inl ⟨v₂, hv₂, hg_of_G v₂ hv₂ hGv, ?_⟩⟩
      have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hζe : ζ ∉ bad_e := fun h ↦ hζ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hζx : ζ ∉ bad_extra := fun h ↦ hζ (Finset.mem_union_right _ h)
      obtain ⟨_, _, hαζ⟩ := hgood0 ζ hζ0
      obtain ⟨η, hN, hlim⟩ := hex_e ζ hζe
      set c : K := -eval ![x₂, x₃, ζ] (allDegBeta Q) / eval ![x₂, x₃, ζ] (allDegAlpha Q)
      have hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
          (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0 :=
        fun P h1' h2' ↦ topAt_eq_zero_of_topPropAt hMA hΔ (fun b ↦ hT b x₂ x₃) hαζ P h1' h2'
      have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have h0' := hh ζ c η hζx hζ0 hN hlim hprof
      rw [hx123] at h0'
      have hvt : v₂ ≠ top4V := fun h ↦ by rw [h] at hv₂; exact absurd hv₂ (by decide)
      exact eval_pG2Poly_eq_zero_of_pderiv_topAt hMA x₁ x₂ x₃ ζ hαζ v₂ hvt h0'
    by_cases hG12 : G (pairV 1 2) ≠ 0
    · refine hkill_v2 (pairV 1 2) (by decide) hG12 ∅ fun ζ c η _ hζ0 hN hlim hprof ↦ ?_
      obtain ⟨hζf, hAζ, _⟩ := hgood0 ζ hζ0
      have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hApZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
        rw [hx123, eval_poleZ_pderiv_top hMA]; exact hAζ
      exact (alt2_equal_t_hfib_vanish hMA hcross x hA0 hB0 f ζ c hζf hα hEb hE3 hprof hApZ
        η hN hlim ha1 ha0 rfl ha2 ha3).1
    · push Not at hG12
      by_cases hG13 : G (pairV 1 3) ≠ 0
      · refine hkill_v2 (pairV 1 3) (by decide) hG13 ∅ fun ζ c η _ hζ0 hN hlim hprof ↦ ?_
        obtain ⟨hζf, hAζ, _⟩ := hgood0 ζ hζ0
        have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hApZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
          rw [hx123, eval_poleZ_pderiv_top hMA]; exact hAζ
        exact (alt2_equal_t_hfib_vanish hMA hcross x hA0 hB0 f ζ c hζf hα hEb hE3 hprof hApZ
          η hN hlim ha1 ha0 rfl ha2 ha3).2.1
      · push Not at hG13
        by_cases hG23 : G (pairV 2 3) ≠ 0
        · refine hkill_v2 (pairV 2 3) (by decide) hG23 ∅ fun ζ c η _ hζ0 hN hlim hprof ↦ ?_
          obtain ⟨hζf, hAζ, _⟩ := hgood0 ζ hζ0
          have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
          have hApZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
            rw [hx123, eval_poleZ_pderiv_top hMA]; exact hAζ
          exact (alt2_equal_t_hfib_vanish hMA hcross x hA0 hB0 f ζ c hζf hα hEb hE3 hprof hApZ
            η hN hlim ha1 ha0 rfl ha2 ha3).2.2.1
        · push Not at hG23
          have hsum3 : G (pairV 0 1) + G (pairV 0 2) + G (pairV 0 3) = 0 := by
            linear_combination hsumG - hG12 - hG13 - hG23
          by_cases hG03 : G (pairV 0 3) ≠ 0
          · set bad_x : Finset K :=
              {f - G (pairV 0 3) / D (pairV 0 3),
               f - (G (pairV 0 1) + G (pairV 0 2)) / (D (pairV 0 1) + D (pairV 0 2))}
            refine hkill_v2 (pairV 0 3) (by decide) hG03 bad_x fun ζ c η hζx hζ0 hN hlim hprof ↦ ?_
            obtain ⟨hζf, hAζ, _⟩ := hgood0 ζ hζ0
            have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
            have hApZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
              rw [hx123, eval_poleZ_pderiv_top hMA]; exact hAζ
            have hM03 : poleCoef Q x ζ (pairV 0 3) ≠ 0 := by
              rw [hpc_eq]; intro h0'
              by_cases hD0 : D (pairV 0 3) = 0
              · rw [hD0, mul_zero, add_zero] at h0'; exact hG03 h0'
              · apply hζx; simp only [bad_x, Finset.mem_insert, Finset.mem_singleton]
                left; field_simp [hD0]; linear_combination h0'
            have hM012 : poleCoef Q x ζ (pairV 0 1) + poleCoef Q x ζ (pairV 0 2) ≠ 0 := by
              rw [hpc_eq, hpc_eq]; intro h0'
              have hG012' : G (pairV 0 1) + G (pairV 0 2) ≠ 0 := fun h ↦ hG03 (by linear_combination hsum3 - h)
              by_cases hD0 : D (pairV 0 1) + D (pairV 0 2) = 0
              · exact hG012' (by linear_combination h0' - (ζ - f) * hD0)
              · apply hζx; simp only [bad_x, Finset.mem_insert, Finset.mem_singleton]
                right; field_simp [hD0]; linear_combination h0'
            have hvan := (alt2_equal_t_hfib_vanish hMA hcross x hA0 hB0 f ζ c hζf hα hEb hE3 hprof hApZ
              η hN hlim ha1 ha0 rfl ha2 ha3).2.2.2.2.1 hM03
            exact (mul_eq_zero.mp hvan).resolve_left hM012
          · push Not at hG03
            have hG01 : G (pairV 0 1) ≠ 0 := by
              intro h0'
              have hG02 : G (pairV 0 2) = 0 := by linear_combination hsum3 - h0' - hG03
              rcases hG_ne0 with h | h | h | h | h | h
              · exact h h0'
              · exact h hG02
              · exact h hG03
              · exact h hG12
              · exact h hG13
              · exact h hG23
            set bad_x : Finset K :=
              {f - G (pairV 0 1) / D (pairV 0 1),
               f - (G (pairV 0 2) + G (pairV 0 3)) / (D (pairV 0 2) + D (pairV 0 3))}
            refine hkill_v2 (pairV 0 1) (by decide) hG01 bad_x fun ζ c η hζx hζ0 hN hlim hprof ↦ ?_
            obtain ⟨hζf, hAζ, _⟩ := hgood0 ζ hζ0
            have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
            have hApZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
              rw [hx123, eval_poleZ_pderiv_top hMA]; exact hAζ
            have hM01 : poleCoef Q x ζ (pairV 0 1) ≠ 0 := by
              rw [hpc_eq]; intro h0'
              by_cases hD0 : D (pairV 0 1) = 0
              · rw [hD0, mul_zero, add_zero] at h0'; exact hG01 h0'
              · apply hζx; simp only [bad_x, Finset.mem_insert, Finset.mem_singleton]
                left; field_simp [hD0]; linear_combination h0'
            have hM23' : poleCoef Q x ζ (pairV 0 2) + poleCoef Q x ζ (pairV 0 3) ≠ 0 := by
              rw [hpc_eq, hpc_eq]; intro h0'
              have hG23' : G (pairV 0 2) + G (pairV 0 3) ≠ 0 := fun h ↦ hG01 (by linear_combination hsum3 - h)
              by_cases hD0 : D (pairV 0 2) + D (pairV 0 3) = 0
              · exact hG23' (by linear_combination h0' - (ζ - f) * hD0)
              · apply hζx; simp only [bad_x, Finset.mem_insert, Finset.mem_singleton]
                right; field_simp [hD0]; linear_combination h0'
            have hall := alt2_equal_t_hfib_vanish hMA hcross x hA0 hB0 f ζ c hζf hα hEb hE3 hprof hApZ
              η hN hlim ha1 ha0 rfl ha2 ha3
            dsimp only at hall; rw [hall.2.2.2.1]
            exact (mul_eq_zero.mp (hall.2.2.2.2.2 hM01)).resolve_left hM23'
  set w : Vertex 5 → K := fun S₂ ↦
    ∑ m : Fin 5, if S₂ m = false then (![(0 : K), 1, -1, 1, -1] : Fin 5 → K) m * G (Fin.removeNth m S₂) else 0
  set wD : Vertex 5 → K := fun S₂ ↦
    ∑ m : Fin 5, if S₂ m = false then (![(0 : K), 1, -1, 1, -1] : Fin 5 → K) m * D (Fin.removeNth m S₂) else 0
  set gM : Fin 5 → Vertex 5 → K := fun m₀ S₂ ↦ if S₂ m₀ = false then G (Fin.removeNth m₀ S₂) else 0
  by_cases hsub : ∃ m₀ : Fin 5, ∃ lam₀ cD : K, lam₀ ≠ 0 ∧
      (∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → gM m₀ S₂ + lam₀ * w S₂ = 0 ∧ wD S₂ = cD * w S₂)
  · obtain ⟨m₀, lam₀, cD, hlam₀, hGD_eq⟩ := hsub
    have hw_vals : ∀ (F : Vertex 4 → K),
        let W : Vertex 5 → K := fun S₂ ↦
          ∑ m : Fin 5, if S₂ m = false then (![(0 : K), 1, -1, 1, -1] : Fin 5 → K) m * F (Fin.removeNth m S₂) else 0
        W (v5Of [0, 1]) = -F (pairV 0 1) ∧ W (v5Of [0, 2]) = F (pairV 0 1) ∧
        W (v5Of [0, 3]) = -F (pairV 0 3) ∧ W (v5Of [0, 4]) = F (pairV 0 3) ∧
        W (v5Of [1, 2]) = 0 ∧ W (v5Of [1, 3]) = -F (pairV 1 2) - F (pairV 1 3) ∧
        W (v5Of [1, 4]) = 0 ∧ W (v5Of [2, 3]) = F (pairV 1 2) - F (pairV 2 3) ∧
        W (v5Of [2, 4]) = F (pairV 1 3) + F (pairV 2 3) ∧ W (v5Of [3, 4]) = 0 := by
      intro F; dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [Fin.sum_univ_five]; simp [v5Of, show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
          show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
          show Fin.removeNth 4 (v5Of [0, 1]) = pairV 0 1 by decide,
          show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
          show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
          show Fin.removeNth 4 (v5Of [0, 2]) = pairV 0 2 by decide,
          show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
          show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
          show Fin.removeNth 4 (v5Of [0, 3]) = pairV 0 3 by decide,
          show Fin.removeNth 1 (v5Of [0, 4]) = pairV 0 3 by decide,
          show Fin.removeNth 2 (v5Of [0, 4]) = pairV 0 3 by decide,
          show Fin.removeNth 3 (v5Of [0, 4]) = pairV 0 3 by decide,
          show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
          show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide,
          show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
          show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
          show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
          show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
          show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
          show Fin.removeNth 4 (v5Of [2, 3]) = pairV 2 3 by decide,
          show Fin.removeNth 1 (v5Of [2, 4]) = pairV 1 3 by decide,
          show Fin.removeNth 3 (v5Of [2, 4]) = pairV 2 3 by decide,
          show Fin.removeNth 1 (v5Of [3, 4]) = pairV 2 3 by decide,
          show Fin.removeNth 2 (v5Of [3, 4]) = pairV 2 3 by decide]; try ring)
    obtain ⟨w01, w02, w03, w04, w12, w13, w14, w23, w24, w34⟩ := hw_vals G
    obtain ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩ := hw_vals D
    dsimp only at w01 w02 w03 w04 w12 w13 w14 w23 w24 w34 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34
    set k1 : K := D (pairV 0 2) - cD * G (pairV 0 2)
    set k2 : K := D (pairV 1 2) - cD * G (pairV 1 2)
    have hD01 : D (pairV 0 1) = cD * G (pairV 0 1) := by
      have h := (hGD_eq (v5Of [0, 1]) (by decide)).2; dsimp only [w, wD] at h; rw [d01, w01] at h; linear_combination -h
    have hD03 : D (pairV 0 3) = cD * G (pairV 0 3) := by
      have h := (hGD_eq (v5Of [0, 4]) (by decide)).2; dsimp only [w, wD] at h; rw [d04, w04] at h; linear_combination h
    have hD02 : D (pairV 0 2) = cD * G (pairV 0 2) + k1 := by dsimp only [k1]; ring
    have hD12 : D (pairV 1 2) = cD * G (pairV 1 2) + k2 := by dsimp only [k2]; ring
    have hD13 : D (pairV 1 3) = cD * G (pairV 1 3) - k2 := by
      have h := (hGD_eq (v5Of [1, 3]) (by decide)).2; dsimp only [w, wD] at h; rw [d13, w13] at h; dsimp only [k2]; linear_combination -h
    have hD23 : D (pairV 2 3) = cD * G (pairV 2 3) + k2 := by
      have h := (hGD_eq (v5Of [2, 3]) (by decide)).2; dsimp only [w, wD] at h; rw [d23, w23] at h; dsimp only [k2]; linear_combination -h
    -- Shared helper for m₀ = 2 (`G = [0, -p, p, 0, 0, 0]`, `p ≠ 0`)
    have hkill_m2 : G (pairV 0 1) = 0 → G (pairV 0 2) = -G (pairV 0 3) → G (pairV 1 2) = 0 →
        G (pairV 1 3) = 0 → G (pairV 2 3) = 0 → G (pairV 0 3) ≠ 0 →
        PointKill Q x₀ x₁ x₂ x₃ := by
      intro g01 g02 g12 g13 g23 hp
      set p : K := G (pairV 0 3)
      have hD_vals : D (pairV 0 1) = 0 ∧ D (pairV 0 2) = -cD * p + k1 ∧ D (pairV 0 3) = cD * p ∧
          D (pairV 1 2) = k2 ∧ D (pairV 1 3) = -k2 ∧ D (pairV 2 3) = k2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hD01, hD02, hD03, hD12, hD13, hD23, g01, g02, g12, g13, g23, p]
      set bad : Finset K := bad0 ∪ {f - 2 / cD, f - 1 / cD}
      refine ⟨bad, fun ζ hζ ↦ ?_⟩
      have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_union_left _ h)
      obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
      set t : K := ζ - f with htdef
      have htne : t ≠ 0 := sub_ne_zero.mpr hζf
      have h2cD : 2 + cD * t ≠ 0 := by
        intro h0'; by_cases hc : cD = 0
        · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
        · apply hζ; apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; left
          dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
      have h1cD : 1 + cD * t ≠ 0 := by
        intro h0'; by_cases hc : cD = 0
        · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
        · apply hζ; apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; right
          dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
      set u : K := t / (2 + cD * t)
      set s : K := f + u
      have hsf : s ≠ f := by dsimp only [s, u]; intro h0'; exact div_ne_zero htne h2cD (by linear_combination h0')
      have hsζ : s ≠ ζ := by
        dsimp only [s, u]; intro h0'
        have : t * (1 + cD * t) = 0 := by
          have h1' : t / (2 + cD * t) = t := by
            have h0'' : f + t / (2 + cD * t) = f + t := by dsimp only [t]; linear_combination h0'
            linear_combination h0''
          rw [div_eq_iff h2cD] at h1'; linear_combination -h1'
        exact mul_ne_zero htne h1cD this
      set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 2 s
      have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
        fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
      have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
          (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
        have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
            ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
              ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
          intro m₁ _ ⟨c, _, hc⟩
          obtain ⟨lam, _, hS2⟩ := alt2_span_eq ζvec hζvec_ne hα hEb hE3 ha1 ha0 rfl ha2 ha3 m₁ c hc
          have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
          rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
          · have h := hS2 (v5Of [1, 3]) (by decide); rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
              show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
              show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
              hpc_eq, g02, g12, g13, hD_vals, p, hu_eq] at h
            have h' : -p / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
          · have h := hS2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
              show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
              show Fin.removeNth 4 (v5Of [0, 3]) = pairV 0 3 by decide,
              hpc_eq, g02, hD_vals, p, hu_eq] at h
            have h' : -p / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
          · have h := hS2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
              show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
              show Fin.removeNth 4 (v5Of [0, 3]) = pairV 0 3 by decide,
              hpc_eq, g02, hD_vals, p, hu_eq] at h
            have h' : -p * (2 + cD * t) / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp) h2cD) htne h'
          · have h := hS2 (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
              show Fin.removeNth 4 (v5Of [0, 2]) = pairV 0 2 by decide,
              hpc_eq, g01, g02, hD_vals, p, hu_eq] at h
            have h' : -p / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
          · have h := hS2 (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
              show Fin.removeNth 4 (v5Of [0, 2]) = pairV 0 2 by decide,
              hpc_eq, g01, g02, hD_vals, p, hu_eq] at h
            have h' : -p / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
        obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
          (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
        refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
        have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
        rw [poleLim_eq, div_eq_iff hNm]
        have hm := hηC m (Finset.mem_univ m)
        simp only [poleConsLin_apply] at hm; linear_combination -hm
      obtain ⟨η, hN, hlim⟩ := hex_η
      have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
      by_cases hAl3 : eval (upLim Q x ζvec 3) (pderiv top4V Q) ≠ 0
      · left; refine ⟨pairV 0 3, by decide, hg_of_G (pairV 0 3) (by decide) hp, ?_⟩
        rw [← hx123]
        let S : Fin 2 → Vertex 5 := ![v5Of [0, 4], v5Of [0, 1, 4]]
        let c : Fin 2 → K := ![-t * a1 / (p * (1 + cD * t)), -2]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 0 3) (by decide) 2 3 (by decide) η hN hlim hAl3 S c
          (by intro i hi; fin_cases i <;>
            simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;> decide) ?_
        intro m; rw [Fin.sum_univ_two]
        have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 0 _ (by decide)]; ring
        · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1, 4]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 1 _ (lagW3 2) (by decide) (by decide) (by decide),
            hpc_eq, hD_vals.2.2.1, hpc_w3, ha2]
          (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hp, hg1_]; dsimp only [t, a1, p, g1_]; ring
        · simp only [S, c, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x s 2 _ (by decide),
            hpc_eq, hD_vals.2.2.1, hpc_w3, ha2, hu_eq]
          (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try rw [← hg2_def]); field_simp [hp, hg1_, hg2_]; dsimp only [t, a1, p, g1_, g2_]; ring
        · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 1) (by decide) (by decide) (by decide),
            hpc_eq, hD_vals.2.2.1, hpc_w3, hpc_w3, ha2]
          (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hp, hg1_]; dsimp only [t, a1, p, g1_]; ring
        · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 1, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 4 _ (by decide)]; ring
      · push Not at hAl3
        by_cases hAl1 : eval (upLim Q x ζvec 1) (pderiv top4V Q) ≠ 0
        · left; refine ⟨pairV 0 3, by decide, hg_of_G (pairV 0 3) (by decide) hp, ?_⟩
          rw [← hx123]
          let S : Fin 2 → Vertex 5 := ![v5Of [0, 4], v5Of [0, 3, 4]]
          let c : Fin 2 → K := ![t * a1 / (p * (1 + cD * t)), -2]
          refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
            (pairV 0 3) (by decide) 2 1 (by decide) η hN hlim hAl1 S c
            (by intro i hi; fin_cases i <;>
              simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;> decide) ?_
          intro m; rw [Fin.sum_univ_two]
          have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
          · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 3, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 0 _ (by decide)]; ring
          · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 3, 4]) (lagW3 1) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x ζ 1 _ (lagW3 2) (by decide) (by decide) (by decide),
              hpc_eq, hD_vals.2.2.1, hpc_w3, hpc_w3, ha2]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hp, hg1_]; dsimp only [t, a1, p, g1_]; ring
          · simp only [S, c, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 3, 4]) (lagW3 1) (by decide) (by decide) (by decide),
              poleCoefV5_eq_zero_of_true Q x s 2 _ (by decide),
              hpc_eq, hD_vals.2.2.1, hpc_w3, hu_eq]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try rw [← hg2_def]); field_simp [hp, hg1_, hg2_]; dsimp only [t, a1, p, g1_, g2_]; ring
          · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [0, 3, 4]) (by decide),
              poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 1) (by decide) (by decide) (by decide),
              hpc_eq, hD_vals.2.2.1, hpc_w3]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hp, hg1_]; dsimp only [t, a1, p, g1_]; ring
          · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 3, 4]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 4 _ (by decide)]; ring
        · push Not at hAl1
          right; refine ⟨1, 2, ?_, ?_⟩
          · rw [← eval_poleZ_layeredGradA, ← eval_poleZ_layeredGradA]
            intro heq; rw [← hxdef, ha2] at heq
            have : (2 : K) * a1 = 0 := by linear_combination heq
            exact ha1 ((mul_eq_zero.mp this).resolve_left (by norm_num))
          · rw [← hx123]
            exact eval_aDiffPoly_eq_zero_of_two_tSlope_zero hMA x ζ s hsζ
              (by decide) (by decide) (r₁ := 1) (r₂ := 2) (by decide) (by decide) hAl1 hAl3
    -- Shared helper for m₀ = 3 (`G = [-q, q, 0, 0, 0, 0]`, `q ≠ 0`)
    have hkill_m3 : G (pairV 0 1) = -G (pairV 0 2) → G (pairV 0 3) = 0 → G (pairV 1 2) = 0 →
        G (pairV 1 3) = 0 → G (pairV 2 3) = 0 → G (pairV 0 2) ≠ 0 →
        PointKill Q x₀ x₁ x₂ x₃ := by
      intro g01 g03 g12 g13 g23 hq
      set q : K := G (pairV 0 2)
      have hD_vals : D (pairV 0 1) = -cD * q ∧ D (pairV 0 2) = cD * q + k1 ∧ D (pairV 0 3) = 0 ∧
          D (pairV 1 2) = k2 ∧ D (pairV 1 3) = -k2 ∧ D (pairV 2 3) = k2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hD01, hD02, hD03, hD12, hD13, hD23, g01, g03, g12, g13, g23, q]
      set bad : Finset K := bad0 ∪ {f - 2 / cD, f - 1 / cD, f - q / (cD * q + k1)}
      refine ⟨bad, fun ζ hζ ↦ ?_⟩
      have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_union_left _ h)
      obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
      set t : K := ζ - f with htdef
      have htne : t ≠ 0 := sub_ne_zero.mpr hζf
      have h2cD : 2 + cD * t ≠ 0 := by
        intro h0'; by_cases hc : cD = 0
        · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
        · apply hζ; apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; left
          dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
      have h1cD : 1 + cD * t ≠ 0 := by
        intro h0'; by_cases hc : cD = 0
        · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
        · apply hζ; apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; right; left
          dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
      have hqk1 : q + t * (cD * q + k1) ≠ 0 := by
        intro h0'; by_cases hc : cD * q + k1 = 0
        · rw [hc, mul_zero, add_zero] at h0'; exact hq h0'
        · apply hζ; apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; right; right
          have h1 : f - ζ = q / (cD * q + k1) := (eq_div_iff hc).mpr (by dsimp only [t] at h0'; linear_combination -h0')
          linear_combination -h1
      set u : K := t / (2 + cD * t)
      set s : K := f + u
      have hsf : s ≠ f := by dsimp only [s, u]; intro h0'; exact div_ne_zero htne h2cD (by linear_combination h0')
      have hsζ : s ≠ ζ := by
        dsimp only [s, u]; intro h0'
        have : t * (1 + cD * t) = 0 := by
          have h1' : t / (2 + cD * t) = t := by
            have h0'' : f + t / (2 + cD * t) = f + t := by dsimp only [t]; linear_combination h0'
            linear_combination h0''
          rw [div_eq_iff h2cD] at h1'; linear_combination -h1'
        exact mul_ne_zero htne h1cD this
      set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 3 s
      have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
        fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
      have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
          (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
        have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
            ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
              ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
          intro m₁ _ ⟨c, _, hc⟩
          obtain ⟨lam, _, hS2⟩ := alt2_span_eq ζvec hζvec_ne hα hEb hE3 ha1 ha0 rfl ha2 ha3 m₁ c hc
          have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
          rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
          · have h := hS2 (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
              show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide,
              hpc_eq, g01, g12, hD_vals, q, hu_eq] at h
            have h' : -q / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hq) htne h'
          · have h := hS2 (v5Of [0, 2]) (by decide); rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
              show Fin.removeNth 4 (v5Of [0, 2]) = pairV 0 2 by decide,
              hpc_eq, g01, hD_vals, q, hu_eq] at h
            have h' : -q / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hq) htne h'
          · have h := hS2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 4 (v5Of [0, 1]) = pairV 0 1 by decide,
              hpc_eq, g01, hD_vals, q, hu_eq] at h
            have h' : -q / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hq) htne h'
          · have h := hS2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 4 (v5Of [0, 1]) = pairV 0 1 by decide,
              hpc_eq, g01, hD_vals, q, hu_eq] at h
            have h' : -q * (2 + cD * t) / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq) h2cD) htne h'
          · have h := hS2 (v5Of [0, 1]) (by decide); rw [Fin.sum_univ_five] at h
            simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 4 (v5Of [0, 1]) = pairV 0 1 by decide,
              hpc_eq, g01, hD_vals, q, hu_eq] at h
            have h' : -q / t = 0 := by (try simp only [← htdef] at h ⊢); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try simp only [← hg2_def] at h ⊢); field_simp [htne, hg2_] at h ⊢; (try dsimp only [g2_] at h ⊢); linear_combination h
            exact div_ne_zero (neg_ne_zero.mpr hq) htne h'
        obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
          (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
        refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
        have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
        rw [poleLim_eq, div_eq_iff hNm]
        have hm := hηC m (Finset.mem_univ m)
        simp only [poleConsLin_apply] at hm; linear_combination -hm
      obtain ⟨η, hN, hlim⟩ := hex_η
      have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
      by_cases hAl1 : eval (upLim Q x ζvec 1) (pderiv top4V Q) ≠ 0
      · left; refine ⟨pairV 0 2, by decide, hg_of_G (pairV 0 2) (by decide) hq, ?_⟩
        rw [← hx123]
        let S : Fin 2 → Vertex 5 := ![v5Of [0, 2], v5Of [0, 2, 4]]
        let c : Fin 2 → K := ![t * a1 / (q + t * (cD * q + k1)), -(2 * q + t * (2 * cD * q + k1)) / (q + t * (cD * q + k1))]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 0 2) (by decide) 3 1 (by decide) η hN hlim hAl1 S c
          (by intro i hi; fin_cases i <;>
            simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;> decide) ?_
        intro m; rw [Fin.sum_univ_two]
        have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 3 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 2]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 2, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 0 _ (by decide)]; ring
        · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 3 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 1 _ (lagW3 3) (by decide) (by decide) (by decide),
            hpc_eq, g01, hD_vals.1, hpc_w3, hpc_w3, ha2, ha3]
          (try simp only [← htdef] at *); set gqk1_ := q + t * (cD * q + k1) with hgqk1_def; have hgqk1_ : gqk1_ ≠ 0 := hqk1; (try rw [← hgqk1_def]); field_simp [hgqk1_]; dsimp only [t, a1, q, gqk1_]; ring
        · simp only [S, c, Function.update_of_ne (show (2 : Fin 5) ≠ 3 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [0, 2]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [0, 2, 4]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 _ (by decide)]; ring
        · simp only [S, c, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x s 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x s 3 (v5Of [0, 2, 4]) (lagW3 1) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x s 3 _ (by decide),
            hpc_eq, hD_vals.2.1, hpc_w3, hu_eq]
          (try simp only [← htdef] at *); set gqk1_ := q + t * (cD * q + k1) with hgqk1_def; have hgqk1_ : gqk1_ ≠ 0 := hqk1; (try rw [← hgqk1_def]); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try rw [← hg2_def]); field_simp [hgqk1_, hg2_]; dsimp only [t, a1, q, gqk1_, g2_]; ring
        · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 3 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 2, 4]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 1) (by decide) (by decide) (by decide),
            hpc_eq, hD_vals.2.1, hpc_w3]
          (try simp only [← htdef] at *); set gqk1_ := q + t * (cD * q + k1) with hgqk1_def; have hgqk1_ : gqk1_ ≠ 0 := hqk1; (try rw [← hgqk1_def]); field_simp [hgqk1_]; dsimp only [t, a1, q, gqk1_]; ring
      · push Not at hAl1
        by_cases hAl4 : eval (upLim Q x ζvec 4) (pderiv top4V Q) ≠ 0
        · left; refine ⟨pairV 0 2, by decide, hg_of_G (pairV 0 2) (by decide) hq, ?_⟩
          rw [← hx123]
          let S : Fin 2 → Vertex 5 := ![v5Of [0, 2], v5Of [0, 1, 2]]
          let c : Fin 2 → K := ![-t * a1 / (q * (1 + cD * t)), (2 * q + t * (2 * cD * q + k1)) / (q * (1 + cD * t))]
          refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
            (pairV 0 2) (by decide) 3 4 (by decide) η hN hlim hAl4 S c
            (by intro i hi; fin_cases i <;>
              simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;> decide) ?_
          intro m; rw [Fin.sum_univ_two]
          have hu_eq : s - f = t / (2 + cD * t) := by dsimp only [s, u]; ring
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
          · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 3 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 2]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1, 2]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 0 _ (by decide)]; ring
          · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 3 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1, 2]) (by decide),
              poleCoefV5_eq_of_false Q x ζ 1 _ (lagW3 3) (by decide) (by decide) (by decide),
              hpc_eq, g01, hD_vals.1, hpc_w3, ha3]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hq, hg1_]; dsimp only [t, a1, q, g1_]; ring
          · simp only [S, c, Function.update_of_ne (show (2 : Fin 5) ≠ 3 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [0, 2]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [0, 1, 2]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 2 _ (by decide)]; ring
          · simp only [S, c, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x s 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x s 3 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_zero_of_true Q x s 3 _ (by decide),
              hpc_eq, hD_vals.2.1, hpc_w3, ha3, hu_eq]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); set g2_ := 2 + cD * t with hg2_def; have hg2_ : g2_ ≠ 0 := h2cD; (try rw [← hg2_def]); field_simp [hq, hg1_, hg2_]; dsimp only [t, a1, q, g1_, g2_]; ring
          · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 3 by decide), Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 1, 2]) (lagW3 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 1) (by decide) (by decide) (by decide),
              hpc_eq, hD_vals.2.1, hpc_w3, hpc_w3, ha3]
            (try simp only [← htdef] at *); set g1_ := 1 + cD * t with hg1_def; have hg1_ : g1_ ≠ 0 := h1cD; (try rw [← hg1_def]); field_simp [hq, hg1_]; dsimp only [t, a1, q, g1_]; ring
        · push Not at hAl4
          right; refine ⟨2, 3, ?_, ?_⟩
          · rw [← eval_poleZ_layeredGradA, ← eval_poleZ_layeredGradA]
            intro heq; rw [← hxdef, ha2, ha3] at heq
            have : (2 : K) * a1 = 0 := by linear_combination -heq
            exact ha1 ((mul_eq_zero.mp this).resolve_left (by norm_num))
          · rw [← hx123]
            exact eval_aDiffPoly_eq_zero_of_two_tSlope_zero hMA x ζ s hsζ
              (by decide) (by decide) (r₁ := 2) (r₂ := 3) (by decide) (by decide) hAl1 hAl4
    -- Now split on m₀ ∈ Fin 5!
    rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
    · -- m₀ = 0: G01 = G03 = G23 = 0, G02 + G12 + G13 = 0!
      have g01 : G (pairV 0 1) = 0 := by
        have h := (hGD_eq (v5Of [1, 2]) (by decide)).1
        simp only [gM, show (v5Of [1, 2] : Vertex 5) 0 = false by decide, ↓reduceIte,
          show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide] at h; dsimp only [w] at h; rw [w12] at h; linear_combination h
      have g03 : G (pairV 0 3) = 0 := by
        have h := (hGD_eq (v5Of [1, 4]) (by decide)).1
        simp only [gM, show (v5Of [1, 4] : Vertex 5) 0 = false by decide, ↓reduceIte,
          show Fin.removeNth 0 (v5Of [1, 4]) = pairV 0 3 by decide] at h; dsimp only [w] at h; rw [w14] at h; linear_combination h
      have g23 : G (pairV 2 3) = 0 := by
        have h := (hGD_eq (v5Of [3, 4]) (by decide)).1
        simp only [gM, show (v5Of [3, 4] : Vertex 5) 0 = false by decide, ↓reduceIte,
          show Fin.removeNth 0 (v5Of [3, 4]) = pairV 2 3 by decide] at h; dsimp only [w] at h; rw [w34] at h; linear_combination h
      have gsum : G (pairV 0 2) + G (pairV 1 2) + G (pairV 1 3) = 0 := by
        linear_combination hsumG - g01 - g03 - g23
      by_cases hG13 : G (pairV 1 3) ≠ 0
      · -- q := G(13) ≠ 0, p := G(12), G(02) = -p - q: j = 4, l = 0, v₂ = pairV 1 3, ρ = +1 on [1,2,3]!
        set q : K := G (pairV 1 3)
        set p : K := G (pairV 1 2)
        have g02e : G (pairV 0 2) = -p - q := by linear_combination gsum
        by_cases hspq : p + q ≠ 0
        · set s_pq : K := p + q
          set bad : Finset K := insert (f - 1 / cD) bad0
          refine ⟨bad, fun ζ hζ ↦ ?_⟩
          have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_insert_of_mem h)
          obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
          set t : K := ζ - f with htdef
          have htne : t ≠ 0 := sub_ne_zero.mpr hζf
          have h1cD : 1 + cD * t ≠ 0 := by
            intro h0'; by_cases hc : cD = 0
            · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
            · apply hζ; refine Finset.mem_insert.mpr (Or.inl ?_)
              dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
          have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
          have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
          have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
          have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
          obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 4) (l := 0) (by decide) {f, ζ}
          have hsf : s ≠ f := fun h ↦ hs_not (by simp [h])
          have hsζ : s ≠ ζ := fun h ↦ hs_not (by simp [h])
          set u : K := s - f with hudef
          have hune : u ≠ 0 := sub_ne_zero.mpr hsf
          have htu : t - u ≠ 0 := by dsimp only [t, u]; intro h; exact hsζ (by linear_combination -h)
          set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 4 s
          have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
            fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
          have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
              (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
            have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
                ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
                  ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
              intro m₁ _ ⟨c, _, hc⟩
              obtain ⟨lam, _, hS2⟩ := alt2_span_eq ζvec hζvec_ne hα hEb hE3 ha1 ha0 rfl ha2 ha3 m₁ c hc
              rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
              · have ha := hS2 (v5Of [1, 3]) (by decide); have hb := hS2 (v5Of [2, 4]) (by decide)
                rw [Fin.sum_univ_five] at ha hb
                simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
                  show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                  show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
                  show Fin.removeNth 0 (v5Of [2, 4]) = pairV 1 3 by decide,
                  show Fin.removeNth 1 (v5Of [2, 4]) = pairV 1 3 by decide,
                  show Fin.removeNth 3 (v5Of [2, 4]) = pairV 2 3 by decide,
                  hpc_eq, g02e, g23, hD12, hD13, hD23, p, q] at ha hb
                have hlam_eq : lam * (1 + cD * t) = -1 := by
                  have h1' : (lam * (1 + cD * t) + 1) * (q / t) = 0 := by
                    dsimp only [t] at *; field_simp [htne] at hb ⊢; linear_combination hb
                  linear_combination (mul_eq_zero.mp h1').resolve_right (div_ne_zero hG13 htne)
                have h' : q * (u - t) / (t * u) = 0 := by
                  have h1' : lam * (-p * u * (1 + cD * t) - q * t * (1 + cD * u)) - (p + q) * u = 0 := by
                    dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                  have h2' := congrArg ((1 + cD * t) * ·) h1'
                  rw [mul_zero] at h2'
                  have h3' : q * (t - u) = 0 := by
                    linear_combination h2' - (-p * u * (1 + cD * t) - q * t * (1 + cD * u)) * hlam_eq
                  field_simp [htne, hune]; linear_combination -h3'
                exact div_ne_zero (mul_ne_zero hG13 (by intro h; exact htu (by linear_combination -h))) (mul_ne_zero htne hune) h'
              · have ha := hS2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at ha
                simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
                  show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
                  show Fin.removeNth 4 (v5Of [0, 3]) = pairV 0 3 by decide,
                  hpc_eq, g02e, g03, hD02, hD03, p, q] at ha
                have h' : u * (-(p + q) / t) = 0 := by dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                exact mul_ne_zero hune (div_ne_zero (neg_ne_zero.mpr hspq) htne) h'
              · have ha := hS2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at ha
                simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
                  show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
                  show Fin.removeNth 4 (v5Of [0, 3]) = pairV 0 3 by decide,
                  hpc_eq, g02e, g03, hD02, hD03, p, q] at ha
                have h' : u * (-(p + q) / t) = 0 := by dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                exact mul_ne_zero hune (div_ne_zero (neg_ne_zero.mpr hspq) htne) h'
              · have ha := hS2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at ha
                simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
                  show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
                  hpc_eq, hD13, q] at ha
                have h' : q / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
                exact div_ne_zero hG13 htne h'
              · have ha := hS2 (v5Of [1, 3]) (by decide); have hb := hS2 (v5Of [2, 4]) (by decide)
                rw [Fin.sum_univ_five] at ha hb
                simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                  show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
                  show Fin.removeNth 1 (v5Of [2, 4]) = pairV 1 3 by decide,
                  show Fin.removeNth 3 (v5Of [2, 4]) = pairV 2 3 by decide,
                  hpc_eq, g23, hD12, hD13, hD23, p, q] at ha hb
                have hlam0 : lam = 0 := by
                  have h1' : lam * (q * (1 + cD * t) / t) = 0 := by
                    dsimp only [t] at *; field_simp [htne] at hb ⊢; linear_combination hb
                  exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hG13 h1cD) htne)
                rw [hlam0, zero_mul, zero_add] at ha
                have h' : q / u = 0 := by (try dsimp only [t, u, q] at ha ⊢); linear_combination ha
                exact div_ne_zero hG13 hune h'
            obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
              (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
            refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
            have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
            rw [poleLim_eq, div_eq_iff hNm]
            have hm := hηC m (Finset.mem_univ m)
            simp only [poleConsLin_apply] at hm; linear_combination -hm
          obtain ⟨η, hN, hlim⟩ := hex_η
          left; refine ⟨pairV 1 3, by decide, hg_of_G (pairV 1 3) (by decide) hG13, ?_⟩
          rw [← hx123]
          let S : Fin 1 → Vertex 5 := ![v5Of [1, 2, 3]]
          let c : Fin 1 → K := ![1]
          refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
            (pairV 1 3) (by decide) 4 0 (by decide) η hN hlim hAl S c
            (by intro i hi; fin_cases i; simp only [S, Matrix.cons_val_zero] at hi ⊢; decide) ?_
          intro m; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, S, c,
            Matrix.cons_val_zero, one_mul]
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide),
              poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x ζ 0 _ (lagW3 1) (by decide) (by decide) (by decide),
              hpc_w3, hpc_w3, ha3]
          · rw [Function.update_of_ne (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2, 3]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 1 _ (by decide)]
          · rw [Function.update_of_ne (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2, 3]) (by decide),
              poleCoefV5_eq_of_false Q x ζ 2 _ (lagW3 0) (by decide) (by decide) (by decide),
              hpc_w3, ha0, mul_zero]
          · rw [Function.update_of_ne (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [1, 2, 3]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 3 _ (by decide)]
          · rw [Function.update_self,
              poleCoefV5_eq_of_false Q x s 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide),
              poleCoefV5_eq_zero_of_true Q x s 4 _ (by decide), hpc_w3, ha0, mul_zero]
        · -- p + q = 0, so G = [0, 0, 0, -q, q, 0] with q ≠ 0: j = 4, l = 0, v₂ = pairV 1 3, ρ = +1 on [1,2,3]!
          push Not at hspq
          have g02z : G (pairV 0 2) = 0 := by linear_combination g02e - hspq
          have g12e : G (pairV 1 2) = -q := by linear_combination hspq
          set bad : Finset K := insert (f - 1 / cD) bad0
          refine ⟨bad, fun ζ hζ ↦ ?_⟩
          have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_insert_of_mem h)
          obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
          set t : K := ζ - f with htdef
          have htne : t ≠ 0 := sub_ne_zero.mpr hζf
          have h1cD : 1 + cD * t ≠ 0 := by
            intro h0'; by_cases hc : cD = 0
            · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
            · apply hζ; refine Finset.mem_insert.mpr (Or.inl ?_)
              dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
          have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
          have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
          have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
          have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
          obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 4) (l := 0) (by decide) {f, ζ}
          have hsf : s ≠ f := fun h ↦ hs_not (by simp [h])
          have hsζ : s ≠ ζ := fun h ↦ hs_not (by simp [h])
          set u : K := s - f with hudef
          have hune : u ≠ 0 := sub_ne_zero.mpr hsf
          have htu : t - u ≠ 0 := by dsimp only [t, u]; intro h; exact hsζ (by linear_combination -h)
          set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 4 s
          have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
            fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
          have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
              (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
            have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
                ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
                  ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
              intro m₁ _ ⟨c, _, hc⟩
              obtain ⟨lam, _, hS2⟩ := alt2_span_eq ζvec hζvec_ne hα hEb hE3 ha1 ha0 rfl ha2 ha3 m₁ c hc
              rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
              · have ha := hS2 (v5Of [1, 2]) (by decide); have hb := hS2 (v5Of [2, 3]) (by decide)
                rw [Fin.sum_univ_five] at ha hb
                simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
                  show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                  show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide,
                  show Fin.removeNth 0 (v5Of [2, 3]) = pairV 1 2 by decide,
                  show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
                  show Fin.removeNth 4 (v5Of [2, 3]) = pairV 2 3 by decide,
                  hpc_eq, g01, g12e, g23, hD12, hD23] at ha hb
                have hlam0 : lam = 0 := by
                  have h1' : lam * (q * (t - u) / (t * u)) = 0 := by
                    dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                  exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hG13 htu) (mul_ne_zero htne hune))
                rw [hlam0, zero_mul, zero_add] at hb
                have h' : -q / t = 0 := by (try dsimp only [t, u, q] at hb ⊢); linear_combination hb
                exact div_ne_zero (neg_ne_zero.mpr hG13) htne h'
              · have ha := hS2 (v5Of [1, 2]) (by decide); have hb := hS2 (v5Of [2, 3]) (by decide)
                rw [Fin.sum_univ_five] at ha hb
                simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                  show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide,
                  show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
                  show Fin.removeNth 4 (v5Of [2, 3]) = pairV 2 3 by decide,
                  hpc_eq, g12e, g23, hD12, hD23] at ha hb
                have hlam0 : lam = 0 := by
                  have h1' : lam * (q * (t - u) / (t * u)) = 0 := by
                    dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                  exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hG13 htu) (mul_ne_zero htne hune))
                rw [hlam0, zero_mul, zero_add] at hb
                have h' : -q / t = 0 := by (try dsimp only [t, u, q] at hb ⊢); linear_combination hb
                exact div_ne_zero (neg_ne_zero.mpr hG13) htne h'
              · have ha := hS2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at ha
                simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
                  show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
                  hpc_eq, hD13, q] at ha
                have h' : q / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
                exact div_ne_zero hG13 htne h'
              · have ha := hS2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at ha
                simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
                  show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
                  hpc_eq, hD13, q] at ha
                have h' : q / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
                exact div_ne_zero hG13 htne h'
              · have ha := hS2 (v5Of [1, 2]) (by decide); have hb := hS2 (v5Of [2, 3]) (by decide)
                rw [Fin.sum_univ_five] at ha hb
                simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                  show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide,
                  show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
                  show Fin.removeNth 4 (v5Of [2, 3]) = pairV 2 3 by decide,
                  hpc_eq, g12e, g23, hD12, hD23] at ha hb
                have hlam0 : lam = 0 := by
                  have h1' : u * (lam * (-q * (1 + cD * t) / t)) = 0 := by
                    dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb - lam * cD * (ζ - f) * (s - f) * hspq
                  exact (mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hune)).resolve_right (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hG13) h1cD) htne)
                rw [hlam0, zero_mul, zero_add] at ha
                have h' : -q / u = 0 := by (try dsimp only [t, u, q] at ha ⊢); linear_combination ha
                exact div_ne_zero (neg_ne_zero.mpr hG13) hune h'
            obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
              (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
            refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
            have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
            rw [poleLim_eq, div_eq_iff hNm]
            have hm := hηC m (Finset.mem_univ m)
            simp only [poleConsLin_apply] at hm; linear_combination -hm
          obtain ⟨η, hN, hlim⟩ := hex_η
          left; refine ⟨pairV 1 3, by decide, hg_of_G (pairV 1 3) (by decide) hG13, ?_⟩
          rw [← hx123]
          let S : Fin 1 → Vertex 5 := ![v5Of [1, 2, 3]]
          let c : Fin 1 → K := ![1]
          refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
            (pairV 1 3) (by decide) 4 0 (by decide) η hN hlim hAl S c
            (by intro i hi; fin_cases i; simp only [S, Matrix.cons_val_zero] at hi ⊢; decide) ?_
          intro m; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, S, c,
            Matrix.cons_val_zero, one_mul]
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide),
              poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
              poleCoefV5_eq_of_false Q x ζ 0 _ (lagW3 1) (by decide) (by decide) (by decide),
              hpc_w3, hpc_w3, ha3]
          · rw [Function.update_of_ne (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2, 3]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 1 _ (by decide)]
          · rw [Function.update_of_ne (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2, 3]) (by decide),
              poleCoefV5_eq_of_false Q x ζ 2 _ (lagW3 0) (by decide) (by decide) (by decide),
              hpc_w3, ha0, mul_zero]
          · rw [Function.update_of_ne (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [1, 2, 3]) (by decide),
              poleCoefV5_eq_zero_of_true Q x ζ 3 _ (by decide)]
          · rw [Function.update_self,
              poleCoefV5_eq_of_false Q x s 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide),
              poleCoefV5_eq_zero_of_true Q x s 4 _ (by decide), hpc_w3, ha0, mul_zero]
      · -- G(13) = 0, so G = [0, -p, 0, p, 0, 0] with p = G(12) ≠ 0: j = 4, l = 0, v₂ = pairV 1 2, ρ = -1 on [1,2,3]!
        push Not at hG13
        set p : K := G (pairV 1 2)
        have g02e : G (pairV 0 2) = -p := by linear_combination gsum - hG13
        have hp : p ≠ 0 := by
          intro hp0; have := g02e; rw [hp0, neg_zero] at this
          exact hG_all0 g01 this g03 hp0 hG13 g23
        set bad : Finset K := insert (f - 1 / cD) bad0
        refine ⟨bad, fun ζ hζ ↦ ?_⟩
        have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_insert_of_mem h)
        obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
        set t : K := ζ - f with htdef
        have htne : t ≠ 0 := sub_ne_zero.mpr hζf
        have h1cD : 1 + cD * t ≠ 0 := by
          intro h0'; by_cases hc : cD = 0
          · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
          · apply hζ; refine Finset.mem_insert.mpr (Or.inl ?_)
            dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
        have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
        have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
        obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 4) (l := 0) (by decide) {f, ζ}
        have hsf : s ≠ f := fun h ↦ hs_not (by simp [h])
        have hsζ : s ≠ ζ := fun h ↦ hs_not (by simp [h])
        set u : K := s - f with hudef
        have hune : u ≠ 0 := sub_ne_zero.mpr hsf
        have htu : t - u ≠ 0 := by dsimp only [t, u]; intro h; exact hsζ (by linear_combination -h)
        set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 4 s
        have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
          fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
        have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
            (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
          have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
              ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
                ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
            intro m₁ _ ⟨c, _, hc⟩
            obtain ⟨lam, _, hS2⟩ := alt2_span_eq ζvec hζvec_ne hα hEb hE3 ha1 ha0 rfl ha2 ha3 m₁ c hc
            rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 4 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 0 (v5Of [1, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
                hpc_eq, g01, g02e, hG13, hD01, hD02, hD12, hD13, p] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : lam * (p * (t - u) / (t * u)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hp htu) (mul_ne_zero htne hune))
              rw [hlam0, zero_mul, zero_add] at hb
              have h' : -p / t = 0 := by (try dsimp only [t, u, p] at hb ⊢); linear_combination hb
              exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
            · have ha := hS2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 4 (v5Of [0, 3]) = pairV 0 3 by decide,
                hpc_eq, g02e, g03, hD02, hD03, p] at ha
              have h' : u * (-p / t) = 0 := by dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
              exact mul_ne_zero hune (div_ne_zero (neg_ne_zero.mpr hp) htne) h'
            · have ha := hS2 (v5Of [0, 3]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [0, 3]) = pairV 0 2 by decide,
                show Fin.removeNth 4 (v5Of [0, 3]) = pairV 0 3 by decide,
                hpc_eq, g02e, g03, hD02, hD03, p] at ha
              have h' : u * (-p / t) = 0 := by dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
              exact mul_ne_zero hune (div_ne_zero (neg_ne_zero.mpr hp) htne) h'
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 4 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
                hpc_eq, g01, g02e, hG13, hD01, hD02, hD12, hD13, p] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : u * (lam * (-p * (1 + cD * t) / t)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
                exact (mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hune)).resolve_right (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp) h1cD) htne)
              rw [hlam0, zero_mul, zero_add] at ha
              have h' : -p / t = 0 := by (try dsimp only [t, u, p] at ha ⊢); linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
            · have ha := hS2 (v5Of [0, 2]) (by decide); have hb := hS2 (v5Of [1, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [0, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 4 (v5Of [0, 2]) = pairV 0 2 by decide,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
                hpc_eq, g01, g02e, hG13, hD01, hD02, hD12, hD13, p] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : u * (lam * (-p * (1 + cD * t) / t)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
                exact (mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hune)).resolve_right (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp) h1cD) htne)
              rw [hlam0, zero_mul, zero_add] at ha
              have h' : -p / u = 0 := by (try dsimp only [t, u, p] at ha ⊢); linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) hune h'
          obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
            (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
          refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
          have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
          rw [poleLim_eq, div_eq_iff hNm]
          have hm := hηC m (Finset.mem_univ m)
          simp only [poleConsLin_apply] at hm; linear_combination -hm
        obtain ⟨η, hN, hlim⟩ := hex_η
        left; refine ⟨pairV 1 2, by decide, hg_of_G (pairV 1 2) (by decide) hp, ?_⟩
        rw [← hx123]
        let S : Fin 1 → Vertex 5 := ![v5Of [1, 2, 3]]
        let c : Fin 1 → K := ![-1]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 1 2) (by decide) 4 0 (by decide) η hN hlim hAl S c
          (by intro i hi; fin_cases i; simp only [S, Matrix.cons_val_zero] at hi ⊢; decide) ?_
        intro m; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, S, c,
          Matrix.cons_val_zero]
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 0 _ (lagW3 2) (by decide) (by decide) (by decide),
            hpc_w3, hpc_w3, ha2, ha3]; ring
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 _ (by decide), mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 _ (by decide), mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 0) (by decide) (by decide) (by decide),
            hpc_w3, ha0, mul_zero, mul_zero]
        · rw [Function.update_self,
            poleCoefV5_eq_of_false Q x s 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x s 4 _ (by decide), hpc_w3, ha0, mul_zero, mul_zero]
    · -- m₀ = 1: G01 = G23 = 0, G02 = -p, G03 = p, G12 = -q, G13 = q!
      have g01 : G (pairV 0 1) = 0 := by
        have h := (hGD_eq (v5Of [0, 1]) (by decide)).1; simp only [gM, show (v5Of [0, 1] : Vertex 5) 1 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w01] at h
        exact (mul_eq_zero.mp (by linear_combination -h : lam₀ * G (pairV 0 1) = 0)).resolve_left hlam₀
      have g23 : G (pairV 2 3) = 0 := by
        have h := (hGD_eq (v5Of [3, 4]) (by decide)).1
        simp only [gM, show (v5Of [3, 4] : Vertex 5) 1 = false by decide, ↓reduceIte,
          show Fin.removeNth 1 (v5Of [3, 4]) = pairV 2 3 by decide] at h; dsimp only [w] at h; rw [w34] at h; linear_combination h
      have g1213 : G (pairV 1 2) = -G (pairV 1 3) := by
        have h := (hGD_eq (v5Of [1, 3]) (by decide)).1; simp only [gM, show (v5Of [1, 3] : Vertex 5) 1 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w13] at h
        have := (mul_eq_zero.mp (by linear_combination -h : lam₀ * (G (pairV 1 2) + G (pairV 1 3)) = 0)).resolve_left hlam₀
        linear_combination this
      have g02 : G (pairV 0 2) = -G (pairV 0 3) := by linear_combination hsumG - g01 - g1213 - g23
      by_cases hq : G (pairV 1 3) = 0
      · have g12 : G (pairV 1 2) = 0 := by rw [g1213, hq, neg_zero]
        have hp : G (pairV 0 3) ≠ 0 := by
          intro hp0; have := g02; rw [hp0, neg_zero] at this
          exact hG_all0 g01 this hp0 g12 hq g23
        exact hkill_m2 g01 g02 g12 hq g23 hp
      · -- q = G(13) ≠ 0: j = 4, l = 0, v₂ = pairV 1 3, ρ = +1 on [1,2,3]!
        set q : K := G (pairV 1 3)
        set bad : Finset K := insert (f - 1 / cD) bad0
        refine ⟨bad, fun ζ hζ ↦ ?_⟩
        have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_insert_of_mem h)
        obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
        set t : K := ζ - f with htdef
        have htne : t ≠ 0 := sub_ne_zero.mpr hζf
        have h1cD : 1 + cD * t ≠ 0 := by
          intro h0'; by_cases hc : cD = 0
          · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
          · apply hζ; refine Finset.mem_insert.mpr (Or.inl ?_)
            dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
        have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
        have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
        obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 4) (l := 0) (by decide) {f, ζ}
        have hsf : s ≠ f := fun h ↦ hs_not (by simp [h])
        have hsζ : s ≠ ζ := fun h ↦ hs_not (by simp [h])
        set u : K := s - f with hudef
        have hune : u ≠ 0 := sub_ne_zero.mpr hsf
        have htu : t - u ≠ 0 := by dsimp only [t, u]; intro h; exact hsζ (by linear_combination -h)
        set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 4 s
        have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
          fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
        have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
            (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
          have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
              ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
                ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
            intro m₁ _ ⟨c, _, hc⟩
            obtain ⟨lam, _, hS2⟩ := alt2_span_eq ζvec hζvec_ne hα hEb hE3 ha1 ha0 rfl ha2 ha3 m₁ c hc
            rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
            · have ha := hS2 (v5Of [1, 2]) (by decide); have hb := hS2 (v5Of [2, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 0 (v5Of [1, 2]) = pairV 0 1 by decide,
                show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide,
                show Fin.removeNth 0 (v5Of [2, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [2, 3]) = pairV 2 3 by decide,
                hpc_eq, g01, g1213, g23, hD12, hD23, q] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : lam * (q * (t - u) / (t * u)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hq htu) (mul_ne_zero htne hune))
              rw [hlam0, zero_mul, zero_add] at hb
              have h' : -q / t = 0 := by (try dsimp only [t, u, q] at hb ⊢); linear_combination hb
              exact div_ne_zero (neg_ne_zero.mpr hq) htne h'
            · have ha := hS2 (v5Of [1, 2]) (by decide); have hb := hS2 (v5Of [2, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide,
                show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [2, 3]) = pairV 2 3 by decide,
                hpc_eq, g1213, g23, hD12, hD23, q] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : lam * (q * (t - u) / (t * u)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at ha ⊢; linear_combination ha
                exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hq htu) (mul_ne_zero htne hune))
              rw [hlam0, zero_mul, zero_add] at hb
              have h' : -q / t = 0 := by (try dsimp only [t, u, q] at hb ⊢); linear_combination hb
              exact div_ne_zero (neg_ne_zero.mpr hq) htne h'
            · have ha := hS2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
                show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
                hpc_eq, hD13, q] at ha
              have h' : q / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero hq htne h'
            · have ha := hS2 (v5Of [1, 4]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
                show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
                hpc_eq, hD13, q] at ha
              have h' : q / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero hq htne h'
            · have ha := hS2 (v5Of [1, 2]) (by decide); have hb := hS2 (v5Of [2, 3]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide,
                show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [2, 3]) = pairV 2 3 by decide,
                hpc_eq, g1213, g23, hD12, hD23, q] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : u * (lam * (-q * (1 + cD * t) / t)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
                exact (mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hune)).resolve_right (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq) h1cD) htne)
              rw [hlam0, zero_mul, zero_add] at ha
              have h' : -q / u = 0 := by (try dsimp only [t, u, q] at ha ⊢); linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hq) hune h'
          obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
            (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
          refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
          have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
          rw [poleLim_eq, div_eq_iff hNm]
          have hm := hηC m (Finset.mem_univ m)
          simp only [poleConsLin_apply] at hm; linear_combination -hm
        obtain ⟨η, hN, hlim⟩ := hex_η
        left; refine ⟨pairV 1 3, by decide, hg_of_G (pairV 1 3) (by decide) hq, ?_⟩
        rw [← hx123]
        let S : Fin 1 → Vertex 5 := ![v5Of [1, 2, 3]]
        let c : Fin 1 → K := ![1]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 1 3) (by decide) 4 0 (by decide) η hN hlim hAl S c
          (by intro i hi; fin_cases i; simp only [S, Matrix.cons_val_zero] at hi ⊢; decide) ?_
        intro m; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, S, c,
          Matrix.cons_val_zero, one_mul]
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 2, 3]) (lagW3 3) (by decide) (by decide) (by decide),
            poleCoefV5_eq_of_false Q x ζ 0 _ (lagW3 1) (by decide) (by decide) (by decide),
            hpc_w3, hpc_w3, ha3]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 1 _ (by decide)]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_of_false Q x ζ 2 _ (lagW3 0) (by decide) (by decide) (by decide),
            hpc_w3, ha0, mul_zero]
        · rw [Function.update_of_ne (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [1, 2, 3]) (by decide),
            poleCoefV5_eq_zero_of_true Q x ζ 3 _ (by decide)]
        · rw [Function.update_self,
            poleCoefV5_eq_of_false Q x s 4 (v5Of [1, 2, 3]) (lagW3 0) (by decide) (by decide) (by decide),
            poleCoefV5_eq_zero_of_true Q x s 4 _ (by decide), hpc_w3, ha0, mul_zero]
    · -- m₀ = 2: reduces directly to `hkill_m2`!
      have g13 : G (pairV 1 3) = 0 := by
        have h := (hGD_eq (v5Of [1, 4]) (by decide)).1
        simp only [gM, show (v5Of [1, 4] : Vertex 5) 2 = false by decide, ↓reduceIte,
          show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide] at h; dsimp only [w] at h; rw [w14] at h; linear_combination h
      have g23 : G (pairV 2 3) = 0 := by
        have h := (hGD_eq (v5Of [3, 4]) (by decide)).1
        simp only [gM, show (v5Of [3, 4] : Vertex 5) 2 = false by decide, ↓reduceIte,
          show Fin.removeNth 2 (v5Of [3, 4]) = pairV 2 3 by decide] at h; dsimp only [w] at h; rw [w34] at h; linear_combination h
      have g01 : G (pairV 0 1) = 0 := by
        have h := (hGD_eq (v5Of [0, 2]) (by decide)).1; simp only [gM, show (v5Of [0, 2] : Vertex 5) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w02] at h
        exact (mul_eq_zero.mp (by linear_combination h : lam₀ * G (pairV 0 1) = 0)).resolve_left hlam₀
      have g12 : G (pairV 1 2) = 0 := by
        have h := (hGD_eq (v5Of [2, 3]) (by decide)).1; simp only [gM, show (v5Of [2, 3] : Vertex 5) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w23, g23] at h
        exact (mul_eq_zero.mp (by linear_combination h : lam₀ * G (pairV 1 2) = 0)).resolve_left hlam₀
      have g02 : G (pairV 0 2) = -G (pairV 0 3) := by linear_combination hsumG - g01 - g12 - g13 - g23
      have hp : G (pairV 0 3) ≠ 0 := by
        intro hp0; have := g02; rw [hp0, neg_zero] at this
        exact hG_all0 g01 this hp0 g12 g13 g23
      exact hkill_m2 g01 g02 g12 g13 g23 hp
    · -- m₀ = 3: reduces directly to `hkill_m3`!
      have g12 : G (pairV 1 2) = 0 := by
        have h := (hGD_eq (v5Of [1, 2]) (by decide)).1
        simp only [gM, show (v5Of [1, 2] : Vertex 5) 3 = false by decide, ↓reduceIte,
          show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide] at h; dsimp only [w] at h; rw [w12] at h; linear_combination h
      have g13 : G (pairV 1 3) = 0 := by
        have h := (hGD_eq (v5Of [1, 4]) (by decide)).1
        simp only [gM, show (v5Of [1, 4] : Vertex 5) 3 = false by decide, ↓reduceIte,
          show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide] at h; dsimp only [w] at h; rw [w14] at h; linear_combination h
      have g03 : G (pairV 0 3) = 0 := by
        have h := (hGD_eq (v5Of [0, 3]) (by decide)).1; simp only [gM, show (v5Of [0, 3] : Vertex 5) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w03] at h
        exact (mul_eq_zero.mp (by linear_combination -h : lam₀ * G (pairV 0 3) = 0)).resolve_left hlam₀
      have g23 : G (pairV 2 3) = 0 := by
        have h := (hGD_eq (v5Of [2, 3]) (by decide)).1; simp only [gM, show (v5Of [2, 3] : Vertex 5) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w23, g12] at h
        exact (mul_eq_zero.mp (by linear_combination -h : lam₀ * G (pairV 2 3) = 0)).resolve_left hlam₀
      have g01 : G (pairV 0 1) = -G (pairV 0 2) := by linear_combination hsumG - g03 - g12 - g13 - g23
      have hq : G (pairV 0 2) ≠ 0 := by
        intro hq0; have := g01; rw [hq0, neg_zero] at this
        exact hG_all0 this hq0 g03 g12 g13 g23
      exact hkill_m3 g01 g03 g12 g13 g23 hq
    · -- m₀ = 4: G03 = G12 = 0, G01 = -q, G02 = q, G13 = -p, G23 = p!
      have g03 : G (pairV 0 3) = 0 := by
        have h := (hGD_eq (v5Of [0, 4]) (by decide)).1; simp only [gM, show (v5Of [0, 4] : Vertex 5) 4 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w04] at h
        exact (mul_eq_zero.mp (by linear_combination h : lam₀ * G (pairV 0 3) = 0)).resolve_left hlam₀
      have g12 : G (pairV 1 2) = 0 := by
        have h := (hGD_eq (v5Of [1, 2]) (by decide)).1
        simp only [gM, show (v5Of [1, 2] : Vertex 5) 4 = false by decide, ↓reduceIte,
          show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide] at h; dsimp only [w] at h; rw [w12] at h; linear_combination h
      have g1323 : G (pairV 1 3) = -G (pairV 2 3) := by
        have h := (hGD_eq (v5Of [2, 4]) (by decide)).1; simp only [gM, show (v5Of [2, 4] : Vertex 5) 4 = true by decide, Bool.true_eq_false, ↓reduceIte, zero_add] at h; dsimp only [w] at h; rw [w24] at h
        have := (mul_eq_zero.mp (by linear_combination h : lam₀ * (G (pairV 1 3) + G (pairV 2 3)) = 0)).resolve_left hlam₀
        linear_combination this
      have g01 : G (pairV 0 1) = -G (pairV 0 2) := by linear_combination hsumG - g03 - g12 - g1323
      by_cases hp : G (pairV 2 3) = 0
      · have g13 : G (pairV 1 3) = 0 := by rw [g1323, hp, neg_zero]
        have hq : G (pairV 0 2) ≠ 0 := by
          intro hq0; have := g01; rw [hq0, neg_zero] at this
          exact hG_all0 this hq0 g03 g12 g13 hp
        exact hkill_m3 g01 g03 g12 g13 hp hq
      · -- p = G(23) ≠ 0: j = 3, l = 1, v₂ = pairV 2 3, S₀ = {2, 3, 4}, ρ = 0!
        set p : K := G (pairV 2 3)
        set bad : Finset K := insert (f - 1 / cD) bad0
        refine ⟨bad, fun ζ hζ ↦ ?_⟩
        have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_insert_of_mem h)
        obtain ⟨hζf, hAζ, hαζ⟩ := hgood0 ζ hζ0
        set t : K := ζ - f with htdef
        have htne : t ≠ 0 := sub_ne_zero.mpr hζf
        have h1cD : 1 + cD * t ≠ 0 := by
          intro h0'; by_cases hc : cD = 0
          · rw [hc, zero_mul, add_zero] at h0'; exact absurd h0' (by norm_num)
          · apply hζ; refine Finset.mem_insert.mpr (Or.inl ?_)
            dsimp only [t] at h0'; field_simp [hc]; linear_combination h0'
        have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
        have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
        have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
        obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 3) (l := 1) (by decide) {f, ζ}
        have hsf : s ≠ f := fun h ↦ hs_not (by simp [h])
        have hsζ : s ≠ ζ := fun h ↦ hs_not (by simp [h])
        set u : K := s - f with hudef
        have hune : u ≠ 0 := sub_ne_zero.mpr hsf
        have htu : t - u ≠ 0 := by dsimp only [t, u]; intro h; exact hsζ (by linear_combination -h)
        set ζvec : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ ζ) 3 s
        have hζvec_ne : ∀ m : Fin 5, ζvec m ≠ f := fun m ↦ by
          fin_cases m <;> simp [ζvec, Function.update, hsf, hζf]
        have hex_η : ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
            (∀ m : Fin 5, poleLim Q x η m = ζvec m) := by
          have hnot : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)),
              ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
                ∀ v, poleNLin Q x m₁ v = ∑ m : Fin 5, c m * poleConsLin Q x (ζvec m) m v := by
            intro m₁ _ ⟨c, _, hc⟩
            obtain ⟨lam, _, hS2⟩ := alt2_span_eq ζvec hζvec_ne hα hEb hE3 ha1 ha0 rfl ha2 ha3 m₁ c hc
            rcases (show m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2 ∨ m₁ = 3 ∨ m₁ = 4 by fin_cases m₁ <;> simp) with rfl | rfl | rfl | rfl | rfl
            · have ha := hS2 (v5Of [3, 4]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 0 (v5Of [3, 4]) = pairV 2 3 by decide,
                show Fin.removeNth 1 (v5Of [3, 4]) = pairV 2 3 by decide,
                show Fin.removeNth 2 (v5Of [3, 4]) = pairV 2 3 by decide,
                hpc_eq, hD23, p] at ha
              have h' : p / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero hp htne h'
            · have ha := hS2 (v5Of [3, 4]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [3, 4]) = pairV 2 3 by decide,
                show Fin.removeNth 2 (v5Of [3, 4]) = pairV 2 3 by decide,
                hpc_eq, hD23, p] at ha
              have h' : p / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero hp htne h'
            · have ha := hS2 (v5Of [3, 4]) (by decide); rw [Fin.sum_univ_five] at ha
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 1 (v5Of [3, 4]) = pairV 2 3 by decide,
                show Fin.removeNth 2 (v5Of [3, 4]) = pairV 2 3 by decide,
                hpc_eq, hD23, p] at ha
              have h' : p / t = 0 := by dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
              exact div_ne_zero hp htne h'
            · have ha := hS2 (v5Of [1, 3]) (by decide); have hb := hS2 (v5Of [1, 4]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
                show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
                show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
                hpc_eq, g12, g1323, hD12, hD13, p] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : lam * (p * (1 + cD * t) / t) = 0 := by
                  dsimp only [t] at *; field_simp [htne] at ha ⊢; linear_combination ha
                exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hp h1cD) htne)
              rw [hlam0, zero_mul, zero_add] at hb
              have h' : -p / u = 0 := by (try dsimp only [t, u, p] at hb ⊢); linear_combination hb
              exact div_ne_zero (neg_ne_zero.mpr hp) hune h'
            · have ha := hS2 (v5Of [1, 3]) (by decide); have hb := hS2 (v5Of [1, 4]) (by decide)
              rw [Fin.sum_univ_five] at ha hb
              simp only [v5Of, ζvec, Function.update, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
                show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
                show Fin.removeNth 2 (v5Of [1, 4]) = pairV 1 3 by decide,
                show Fin.removeNth 3 (v5Of [1, 4]) = pairV 1 3 by decide,
                hpc_eq, g12, g1323, hD12, hD13, p] at ha hb
              have hlam0 : lam = 0 := by
                have h1' : lam * (p * (u - t) / (t * u)) = 0 := by
                  dsimp only [t, u] at *; field_simp [htne, hune] at hb ⊢; linear_combination hb
                exact (mul_eq_zero.mp h1').resolve_right (div_ne_zero (mul_ne_zero hp (by intro h; exact htu (by linear_combination -h))) (mul_ne_zero htne hune))
              rw [hlam0, zero_mul, zero_add] at ha
              have h' : -p / t = 0 := by (try dsimp only [t, u, p] at ha ⊢); linear_combination ha
              exact div_ne_zero (neg_ne_zero.mpr hp) htne h'
          obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
            (fun m ↦ poleConsLin Q x (ζvec m) m) (fun m ↦ poleNLin Q x m) hnot
          refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
          have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
          rw [poleLim_eq, div_eq_iff hNm]
          have hm := hηC m (Finset.mem_univ m)
          simp only [poleConsLin_apply] at hm; linear_combination -hm
        obtain ⟨η, hN, hlim⟩ := hex_η
        left; refine ⟨pairV 2 3, by decide, hg_of_G (pairV 2 3) (by decide) hp, ?_⟩
        rw [← hx123]
        refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
          (pairV 2 3) (by decide) 3 1 (by decide) η hN hlim hAl Fin.elim0 Fin.elim0
          (fun i ↦ i.elim0) ?_
        intro m; simp only [Finset.univ_eq_empty, Finset.sum_empty]
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with rfl | rfl | rfl | rfl | rfl
        · symm; rw [poleCoefV5_eq_of_false Q x _ 0 _ (lagW3 0) (by decide) (by decide) (by decide),
            hpc_w3, ha0, mul_zero]
        · symm; rw [poleCoefV5_eq_of_false Q x _ 1 _ (lagW3 0) (by decide) (by decide) (by decide),
            hpc_w3, ha0, mul_zero]
        · exact (poleCoefV5_eq_zero_of_true Q x _ 2 _ (by decide)).symm
        · exact (poleCoefV5_eq_zero_of_true Q x _ 3 _ (by decide)).symm
        · exact (poleCoefV5_eq_zero_of_true Q x _ 4 _ (by decide)).symm
  · -- Subcase A: `¬ ∃ m₀ lam₀ cD, ...` → prove 5-of-5 equal-ζ exists_eta holds co-finitely!
    push Not at hsub
    apply hkill_equal_t
    have hbad_m0 : ∀ m₀ : Fin 5, ∃ bad_m : Finset K, ∀ ζ : K, ζ ∉ bad_m → ζ ≠ f →
        ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
          ∀ v, poleNLin Q x m₀ v = ∑ m : Fin 5, c m * poleConsLin Q x ζ m v := by
      intro m₀
      set Sstar : Vertex 5 := Fin.insertNth m₀ false v₂0
      have hSstar_wt : Cube.weight Sstar = 2 := by
        show Cube.weight (Fin.insertNth m₀ false v₂0) = 2; rw [wt_ins_false_at, hv₂0]
      have hSstar_g : gM m₀ Sstar ≠ 0 := by
        simp only [gM, Sstar, Fin.insertNth_apply_same, ↓reduceIte, Fin.removeNth_insertNth]
        intro h0'; apply hgv₂0
        have hvt : v₂0 ≠ top4V := fun h ↦ by rw [h] at hv₂0; exact absurd hv₂0 (by decide)
        rw [← hG_rel v₂0 hvt, h0', mul_zero]
      by_cases hw_zero : ∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → w S₂ = 0
      · refine ⟨∅, fun ζ _ hζf ⟨c, _, hc⟩ ↦ ?_⟩
        obtain ⟨lam, _, hS2⟩ := alt2_span_eq (fun _ ↦ ζ) (fun _ ↦ hζf) hα hEb hE3 ha1 ha0 rfl ha2 ha3 m₀ c hc
        have hw_vals : w (v5Of [0, 1]) = -G (pairV 0 1) ∧ w (v5Of [0, 4]) = G (pairV 0 3) ∧
            w (v5Of [1, 3]) = -G (pairV 1 2) - G (pairV 1 3) ∧ w (v5Of [2, 3]) = G (pairV 1 2) - G (pairV 2 3) := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            (dsimp only [w]; rw [Fin.sum_univ_five]; simp [v5Of,
              show Fin.removeNth 2 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 3 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 4 (v5Of [0, 1]) = pairV 0 1 by decide,
              show Fin.removeNth 1 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 2 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 3 (v5Of [0, 4]) = pairV 0 3 by decide,
              show Fin.removeNth 2 (v5Of [1, 3]) = pairV 1 2 by decide,
              show Fin.removeNth 4 (v5Of [1, 3]) = pairV 1 3 by decide,
              show Fin.removeNth 1 (v5Of [2, 3]) = pairV 1 2 by decide,
              show Fin.removeNth 4 (v5Of [2, 3]) = pairV 2 3 by decide]; try ring)
        have g01 : G (pairV 0 1) = 0 := by have := hw_zero (v5Of [0, 1]) (by decide); rw [hw_vals.1] at this; linear_combination -this
        have g03 : G (pairV 0 3) = 0 := by have := hw_zero (v5Of [0, 4]) (by decide); rw [hw_vals.2.1] at this; exact this
        have g23 : G (pairV 2 3) = G (pairV 1 2) := by have := hw_zero (v5Of [2, 3]) (by decide); rw [hw_vals.2.2.2] at this; linear_combination -this
        have g13 : G (pairV 1 3) = -G (pairV 1 2) := by have := hw_zero (v5Of [1, 3]) (by decide); rw [hw_vals.2.2.1] at this; linear_combination -this
        have g12_ne : G (pairV 1 2) ≠ 0 := by
          intro h0'
          have g02 : G (pairV 0 2) = 0 := by linear_combination hsumG - g01 - g03 - h0' - g13 - g23
          have g13' : G (pairV 1 3) = 0 := by rw [g13, h0', neg_zero]
          have g23' : G (pairV 2 3) = 0 := by rw [g23, h0']
          exact hG_all0 g01 g02 g03 h0' g13' g23'
        have htne : ζ - f ≠ 0 := sub_ne_zero.mpr hζf
        rcases (show m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 ∨ m₀ = 4 by fin_cases m₀ <;> simp) with rfl | rfl | rfl | rfl | rfl
        · have h := hS2 (v5Of [3, 4]) (by decide); rw [Fin.sum_univ_five] at h
          simp only [v5Of, Fin.isValue, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Fin.removeNth 0 (v5Of [3, 4]) = pairV 2 3 by decide,
            show Fin.removeNth 1 (v5Of [3, 4]) = pairV 2 3 by decide,
            show Fin.removeNth 2 (v5Of [3, 4]) = pairV 2 3 by decide] at h
          have h' : G (pairV 2 3) / (ζ - f) = 0 := by dsimp only [G] at h ⊢; linear_combination h
          rw [g23] at h'; exact div_ne_zero g12_ne htne h'
        · have h := hS2 (v5Of [3, 4]) (by decide); rw [Fin.sum_univ_five] at h
          simp only [v5Of, Fin.isValue, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Fin.removeNth 1 (v5Of [3, 4]) = pairV 2 3 by decide,
            show Fin.removeNth 2 (v5Of [3, 4]) = pairV 2 3 by decide] at h
          have h' : G (pairV 2 3) / (ζ - f) = 0 := by dsimp only [G] at h ⊢; linear_combination h
          rw [g23] at h'; exact div_ne_zero g12_ne htne h'
        · have h := hS2 (v5Of [3, 4]) (by decide); rw [Fin.sum_univ_five] at h
          simp only [v5Of, Fin.isValue, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Fin.removeNth 1 (v5Of [3, 4]) = pairV 2 3 by decide,
            show Fin.removeNth 2 (v5Of [3, 4]) = pairV 2 3 by decide] at h
          have h' : G (pairV 2 3) / (ζ - f) = 0 := by dsimp only [G] at h ⊢; linear_combination h
          rw [g23] at h'; exact div_ne_zero g12_ne htne h'
        · have h := hS2 (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_five] at h
          simp only [v5Of, Fin.isValue, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
            show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide] at h
          have h' : G (pairV 1 2) / (ζ - f) = 0 := by dsimp only [G] at h ⊢; linear_combination h
          exact div_ne_zero g12_ne htne h'
        · have h := hS2 (v5Of [1, 2]) (by decide); rw [Fin.sum_univ_five] at h
          simp only [v5Of, Fin.isValue, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false, or_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Fin.removeNth 3 (v5Of [1, 2]) = pairV 1 2 by decide,
            show Fin.removeNth 4 (v5Of [1, 2]) = pairV 1 2 by decide] at h
          have h' : G (pairV 1 2) / (ζ - f) = 0 := by dsimp only [G] at h ⊢; linear_combination h
          exact div_ne_zero g12_ne htne h'
      · push Not at hw_zero
        have hex_AB : ∃ S₂ : Vertex 5, Cube.weight S₂ = 2 ∧
            (gM m₀ S₂ * w Sstar - gM m₀ Sstar * w S₂ ≠ 0 ∨
             gM m₀ S₂ * wD Sstar - gM m₀ Sstar * wD S₂ ≠ 0) := by
          by_contra hall; push Not at hall
          have hwSstar : w Sstar ≠ 0 := by
            intro h0'
            obtain ⟨S₂, hS₂, hwne⟩ := hw_zero
            have hA := (hall S₂ hS₂).1
            rw [h0', mul_zero, zero_sub, neg_eq_zero] at hA
            exact hwne ((mul_eq_zero.mp hA).resolve_left hSstar_g)
          set lam₀ : K := -gM m₀ Sstar / w Sstar
          set cD : K := wD Sstar / w Sstar
          have hlam₀ : lam₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hSstar_g) hwSstar
          obtain ⟨S₂, hS₂, hne⟩ := hsub m₀ lam₀ cD hlam₀
          obtain ⟨hA, hB⟩ := hall S₂ hS₂
          have h1' : gM m₀ S₂ + lam₀ * w S₂ = 0 := by
            dsimp only [lam₀]; field_simp [hwSstar]; linear_combination hA
          have h2' : wD S₂ = cD * w S₂ := by
            have hmul : gM m₀ Sstar * (wD S₂ - cD * w S₂) = 0 := by
              have hc : gM m₀ S₂ = -lam₀ * w S₂ := by linear_combination h1'
              dsimp only [cD, lam₀] at hc ⊢
              field_simp [hwSstar] at hc ⊢
              linear_combination -w Sstar * hB + wD Sstar * hc
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hSstar_g)
          exact hne h1' h2'
        obtain ⟨S₂, hS₂, hAB⟩ := hex_AB
        set A : K := gM m₀ S₂ * w Sstar - gM m₀ Sstar * w S₂
        set B : K := gM m₀ S₂ * wD Sstar - gM m₀ Sstar * wD S₂
        refine ⟨{f - A / B}, fun ζ hζ hζf ⟨c, _, hc⟩ ↦ ?_⟩
        obtain ⟨lam, _, hS⟩ := alt2_span_eq (fun _ ↦ ζ) (fun _ ↦ hζf) hα hEb hE3 ha1 ha0 rfl ha2 ha3 m₀ c hc
        have hlin_eq : ∀ S : Vertex 5, Cube.weight S = 2 →
            lam * (w S + (ζ - f) * wD S) + gM m₀ S = 0 := by
          intro S hSw
          have h := hS S hSw
          have htne : ζ - f ≠ 0 := sub_ne_zero.mpr hζf
          have hsum_eq : (∑ m : Fin 5, if S m = false then
              ((![(0 : K), 1, -1, 1, -1] : Fin 5 → K) m / (ζ - f)) * poleCoef Q x ζ (Fin.removeNth m S) else 0) =
              (w S + (ζ - f) * wD S) / (ζ - f) := by
            dsimp only [w, wD]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            split_ifs
            · rw [hpc_eq]; field_simp [htne]
            · ring
          rw [hsum_eq] at h
          have hmul := congrArg ((ζ - f) * ·) h
          rw [mul_zero] at hmul
          have h2' : (ζ - f) * (if S m₀ = false then G (Fin.removeNth m₀ S) / (ζ - f) else 0) = gM m₀ S := by
            dsimp only [gM]; split_ifs
            · field_simp [htne]
            · ring
          rw [mul_add, h2'] at hmul
          have h3' : (ζ - f) * (lam * ((w S + (ζ - f) * wD S) / (ζ - f))) =
              lam * (w S + (ζ - f) * wD S) := by field_simp [htne]
          rw [h3'] at hmul; exact hmul
        have h1' := hlin_eq Sstar hSstar_wt
        have h2' := hlin_eq S₂ hS₂
        have hlam_ne : lam ≠ 0 := by
          intro h0'; rw [h0', zero_mul, zero_add] at h1'; exact hSstar_g h1'
        have hcross_eq : lam * (A + (ζ - f) * B) = 0 := by
          dsimp only [A, B]; linear_combination gM m₀ S₂ * h1' - gM m₀ Sstar * h2'
        have hAB0 : A + (ζ - f) * B = 0 := (mul_eq_zero.mp hcross_eq).resolve_left hlam_ne
        by_cases hB0' : B = 0
        · rw [hB0', mul_zero, add_zero] at hAB0
          rcases hAB with h | h
          · exact h hAB0
          · exact h hB0'
        · apply hζ; rw [Finset.mem_singleton]
          field_simp [hB0']; linear_combination hAB0
    choose badm hbadm using hbad_m0
    refine ⟨insert f (Finset.univ.biUnion badm), fun ζ hζ ↦ ?_⟩
    have hζf : ζ ≠ f := fun h ↦ hζ (by rw [h]; exact Finset.mem_insert_self _ _)
    have hnot : ∀ m₀ ∈ (Finset.univ : Finset (Fin 5)),
        ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
          ∀ v, poleNLin Q x m₀ v = ∑ m : Fin 5, c m * poleConsLin Q x ζ m v := by
      intro m₀ _
      refine hbadm m₀ ζ (fun hm ↦ hζ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_univ _, hm⟩))) hζf
    obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ
      (fun m ↦ poleConsLin Q x ζ m) (fun m ↦ poleNLin Q x m) hnot
    refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
    have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
    rw [poleLim_eq, div_eq_iff hNm]
    have hm := hηC m (Finset.mem_univ m)
    simp only [poleConsLin_apply] at hm; linear_combination -hm

/-! ### 4. Master `|supp(a)| ≥ 2` pointwise kill (`two_nz_a_cofinite_kill`) -/

/-- **Complete `|supp(a)| ≥ 2` pointwise kill:** at ANY generic pole point `(x₀, x₁, x₂, x₃)` with
`DA bot ≠ 0`, `g₂ ≠ 0`, non-degenerate `(x₁, x₂, x₃)`, and AT LEAST TWO nonzero weight-3 `∇A`
derivatives `a r₁ ≠ 0, a r₂ ≠ 0` (`r₁ ≠ r₂`), `PointKill Q x₀ x₁ x₂ x₃` holds unconditionally! -/
theorem two_nz_a_cofinite_kill [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r) (hC : AllDegCandidate Q)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hg_ex : ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hgoodζ : ∃ ζ₀ : K, eval ![x₁, x₂, x₃, ζ₀] (allDegA Q) ≠ 0 ∧
      eval ![x₂, x₃, ζ₀] (allDegAlpha Q) ≠ 0)
    (htwo : ∃ r₁ r₂ : Fin 4, r₁ ≠ r₂ ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 r₁) (pderiv top4V Q)) ≠ 0 ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 r₂) (pderiv top4V Q)) ≠ 0) :
    PointKill Q x₀ x₁ x₂ x₃ := by
  by_cases halt1 :
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 3) (pderiv top4V Q)) = 0 ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 0) (pderiv top4V Q)) ≠ 0 ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 1) (pderiv top4V Q)) =
        -eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 0) (pderiv top4V Q)) ∧
      eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 2) (pderiv top4V Q)) =
        eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 0) (pderiv top4V Q))
  · exact altTriple1_cofinite_kill hMA hcross hΔ hW0R hT hgen hDA hg_ex hgoodζ halt1
  · by_cases halt2 :
        eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 0) (pderiv top4V Q)) = 0 ∧
        eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 1) (pderiv top4V Q)) ≠ 0 ∧
        eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 2) (pderiv top4V Q)) =
          -eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 1) (pderiv top4V Q)) ∧
        eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 3) (pderiv top4V Q)) =
          eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 1) (pderiv top4V Q))
    · exact altTriple2_cofinite_kill hMA hcross hΔ hW0R hT hgen hDA hg_ex hgoodζ halt2
    · have hreg := aWeight3Reg_of_two_nz htwo halt1 halt2
      rcases aWeight3Reg_cofinite_kill_or_corner hMA hcross hΔ hW0 hW0R hT hC hgen hDA hg_ex
          hgoodζ hreg with hkill | ⟨r₀, hc1⟩ | hc2
      · obtain ⟨bad, hbad⟩ := hkill
        exact ⟨bad, fun ζ hζ ↦ Or.inl (hbad ζ hζ)⟩
      · obtain ⟨bad, hbad⟩ := corner1_cofinite_kill hMA hcross hΔ hW0R hT hgen hDA hgoodζ r₀ hc1
        exact ⟨bad, fun ζ hζ ↦ Or.inl (hbad ζ hζ)⟩
      · obtain ⟨bad, hbad⟩ := corner2_cofinite_kill hMA hcross hΔ hW0R hT hgen hDA hgoodζ hc2
        exact ⟨bad, fun ζ hζ ↦ Or.inl (hbad ζ hζ)⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
