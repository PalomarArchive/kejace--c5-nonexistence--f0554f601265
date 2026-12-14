module

public import IntegrableSystems.BHCC.GlobalO1Branch2.SplitLayerAllDeg

/-!
# All-degree Möbius escape from Pole Collapse (`clearedAlpha1 P = 0`, ALL degrees `d ≤ 16`)

This module completely eliminates the Pole Collapse stratum `clearedAlpha1 P = 0` from the
all-degree Branch II (`allDegDisc P = 0`) trichotomy by showing that common translation followed by
common inversion `Q_c = invertPoly (commonTranslate c P)` escapes `clearedAlpha1 = 0` unless ALL
four shifted layer coefficients `(α₁, β₁, γ₁, δ₁)` vanish identically (which sits strictly inside
the unified 1-step shifted-product stratum `clearedA1 P = 0 ∧ clearedB1 P = 0`):

1. **Cleared-denominator shifted coefficients (`clearedBeta1`, `clearedGamma1`, `clearedDelta1`,
   `clearedB1`):**
   - `clearedB1_eq_zero_of_clearedA1_eq_zero`: in the non-pole 1-step shifted-product stratum
     (`clearedAlpha1 P ≠ 0 ∧ clearedA1 P = 0`), `clearedB1 P = 0` follows automatically from
     `allDegDisc P = 0`.
   - `clearedA1_clearedB1_eq_zero_of_vanishAll1`: when `clearedAlpha1 = clearedBeta1 =
     clearedGamma1 = clearedDelta1 = 0`, both `clearedA1 P = 0` and `clearedB1 P = 0` hold.
2. **Exact Möbius transport of `allDegAlpha, ..., allDegDelta` and `x4Val`:**
   - `eval_allDegCoeffs_commonTranslate`: exact formulas for `(α, β, γ, δ)` of `commonTranslate c P`.
   - `x4Val_invertPoly_commonTranslate`: at `z = ![0, (x₁ - c)⁻¹, (x₂ - c)⁻¹, (x₃ - c)⁻¹]`,
     `x4Val (invertPoly (commonTranslate c P)) z = (x4Val P x - c)⁻¹`!
   - `eval_allDegAlpha_shift_invertPoly_commonTranslate`:
     `α_{Q_c}(z₂, z₃, x₄') = w₁ * (α₁ c² + (β₁ + γ₁) c + δ₁)`.
3. **Complete Pole-Collapse Elimination (`hPole_mobius_escape_or_vanishAll1` &
   `hPole_isBHCCPoly_mobius_escape_or_vanishAll1`):**
   For every `AllDegCandidate P` (resp. `IsBHCCPoly P`) with `allDegAlpha P ≠ 0`, `allDegDisc P = 0`,
   and `clearedAlpha1 P = 0`, EITHER:
   - `clearedA1 P = 0 ∧ clearedB1 P = 0 ∧ clearedAlpha1 P = 0 ∧ clearedBeta1 P = 0 ∧
      clearedGamma1 P = 0 ∧ clearedDelta1 P = 0`, OR
   - `∃ c : K`, `Q := invertPoly (commonTranslate c P)` preserves `AllDegCandidate` (resp.
     `IsBHCCPoly`), `allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`, and **`clearedAlpha1 Q ≠ 0`**!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1

section ClearedShiftedCoeffs

variable {K : Type*} [Field K]

/-- Embedding `Fin 3 → Fin 5` sending `(0, 1, 2) ↦ (2, 3, 4)` (the shifted middle triple `(x₂, x₃, x₄)`). -/
def shiftMidToFin5 : Fin 3 → Fin 5 := fun i ↦ ⟨i.val + 2, by omega⟩

/-- Cleared-denominator polynomial for `β(x₂, x₃, x₄)` in `MvPolynomial (Fin 4) K`. -/
def clearedBeta1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  clearX4 (allDegAlpha P) (allDegBeta P) (rename shiftMidToFin5 (allDegBeta P))

/-- Cleared-denominator polynomial for `γ(x₂, x₃, x₄)` in `MvPolynomial (Fin 4) K`. -/
def clearedGamma1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  clearX4 (allDegAlpha P) (allDegBeta P) (rename shiftMidToFin5 (allDegGamma P))

/-- Cleared-denominator polynomial for `δ(x₂, x₃, x₄)` in `MvPolynomial (Fin 4) K`. -/
def clearedDelta1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  clearX4 (allDegAlpha P) (allDegBeta P) (rename shiftMidToFin5 (allDegDelta P))

/-- Cleared-denominator polynomial for `B₁ = B(x₁, x₂, x₃, x₄)` in `MvPolynomial (Fin 4) K`. -/
def clearedB1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  clearX4 (allDegAlpha P) (allDegBeta P) (rename Fin.succ (allDegB P))

theorem eval_clearedBeta1 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    eval x (clearedBeta1 P) =
      eval (midTriple x) (allDegAlpha P) ^ (rename shiftMidToFin5 (allDegBeta P)).totalDegree *
      eval (midTriple (shift4Val P x)) (allDegBeta P) := by
  unfold clearedBeta1
  rw [eval_clearX4 _ _ _ x hα, eval_rename]
  exact congrArg (_ * ·) (congrArg (fun f ↦ eval f (allDegBeta P)) (funext fun i ↦ by fin_cases i <;> rfl))

theorem eval_clearedGamma1 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    eval x (clearedGamma1 P) =
      eval (midTriple x) (allDegAlpha P) ^ (rename shiftMidToFin5 (allDegGamma P)).totalDegree *
      eval (midTriple (shift4Val P x)) (allDegGamma P) := by
  unfold clearedGamma1
  rw [eval_clearX4 _ _ _ x hα, eval_rename]
  exact congrArg (_ * ·) (congrArg (fun f ↦ eval f (allDegGamma P)) (funext fun i ↦ by fin_cases i <;> rfl))

theorem eval_clearedDelta1 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    eval x (clearedDelta1 P) =
      eval (midTriple x) (allDegAlpha P) ^ (rename shiftMidToFin5 (allDegDelta P)).totalDegree *
      eval (midTriple (shift4Val P x)) (allDegDelta P) := by
  unfold clearedDelta1
  rw [eval_clearX4 _ _ _ x hα, eval_rename]
  exact congrArg (_ * ·) (congrArg (fun f ↦ eval f (allDegDelta P)) (funext fun i ↦ by fin_cases i <;> rfl))

theorem eval_clearedB1 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    eval x (clearedB1 P) =
      eval (midTriple x) (allDegAlpha P) ^ (rename Fin.succ (allDegB P)).totalDegree *
      eval (shift4Val P x) (allDegB P) := by
  unfold clearedB1
  rw [eval_clearX4 _ _ _ x hα, eval_rename]
  exact congrArg (_ * ·) (congrArg (fun f ↦ eval f (allDegB P)) (funext fun i ↦ by fin_cases i <;> rfl))

private theorem rename_succ_allDegAlpha_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) :
    rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P) ≠ 0 := fun h0 ↦
  hα ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using h0))

/-- In the non-pole 1-step shifted-product stratum (`clearedAlpha1 P ≠ 0 ∧ clearedA1 P = 0`),
`allDegDisc P = 0` automatically forces `clearedB1 P = 0` as well! -/
theorem clearedB1_eq_zero_of_clearedA1_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hα1 : clearedAlpha1 P ≠ 0) (hA1 : clearedA1 P = 0) :
    clearedB1 P = 0 := by
  have hloc : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P) * clearedAlpha1 P ≠ 0 :=
    mul_ne_zero (rename_succ_allDegAlpha_ne_zero hα) hα1
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hloc fun x hx ↦ ?_
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid] at hx
  have hα0 : eval (midTriple x) (allDegAlpha P) ≠ 0 := left_ne_zero_of_mul hx
  have hα1c : eval x (clearedAlpha1 P) ≠ 0 := right_ne_zero_of_mul hx
  rw [eval_clearedAlpha1 P x hα0] at hα1c
  have hα1x : eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0 := right_ne_zero_of_mul hα1c
  have hA1x : eval (shift4Val P x) (allDegA P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval x) hA1
    rw [eval_clearedA1 P x hα0, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα0)
  have hdisc1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) *
        eval (midTriple (shift4Val P x)) (allDegDelta P) -
      eval (midTriple (shift4Val P x)) (allDegBeta P) *
        eval (midTriple (shift4Val P x)) (allDegGamma P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple (shift4Val P x))) hΔ
    simpa [allDegDisc] using h0
  have hmid_sh : (shift4Val P x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple (shift4Val P x) := by
    funext i; fin_cases i <;> rfl
  have hA1_exp : eval (midTriple (shift4Val P x)) (allDegAlpha P) * x 1 +
      eval (midTriple (shift4Val P x)) (allDegGamma P) = 0 := by
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hmid_sh] at hA1x
    exact hA1x
  have hB1_exp : eval (shift4Val P x) (allDegB P) =
      eval (midTriple (shift4Val P x)) (allDegBeta P) * x 1 +
        eval (midTriple (shift4Val P x)) (allDegDelta P) := by
    simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hmid_sh]
    rfl
  have hB1x : eval (shift4Val P x) (allDegB P) = 0 := by
    have hmul : eval (midTriple (shift4Val P x)) (allDegAlpha P) *
        eval (shift4Val P x) (allDegB P) = 0 := by
      rw [hB1_exp]
      linear_combination eval (midTriple (shift4Val P x)) (allDegBeta P) * hA1_exp + hdisc1
    exact (mul_eq_zero.mp hmul).resolve_left hα1x
  rw [eval_clearedB1 P x hα0, hB1x, mul_zero]

/-- When all four shifted layer coefficients vanish (`clearedAlpha1 = clearedBeta1 =
clearedGamma1 = clearedDelta1 = 0`), both `clearedA1 P = 0` and `clearedB1 P = 0` hold! -/
theorem clearedA1_clearedB1_eq_zero_of_vanishAll1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0)
    (hα1 : clearedAlpha1 P = 0) (hβ1 : clearedBeta1 P = 0)
    (hγ1 : clearedGamma1 P = 0) (hδ1 : clearedDelta1 P = 0) :
    clearedA1 P = 0 ∧ clearedB1 P = 0 := by
  have hloc := rename_succ_allDegAlpha_ne_zero hα
  have hmid (x : Fin 4 → K) : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by
    funext i; fin_cases i <;> rfl
  have hmid_sh (x : Fin 4 → K) :
      (shift4Val P x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple (shift4Val P x) := by
    funext i; fin_cases i <;> rfl
  constructor
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hloc fun x hx ↦ ?_
    rw [eval_rename, hmid] at hx
    have ha : eval (midTriple (shift4Val P x)) (allDegAlpha P) = 0 := by
      have h0 := congrArg (MvPolynomial.eval x) hα1
      rw [eval_clearedAlpha1 P x hx, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx)
    have hg : eval (midTriple (shift4Val P x)) (allDegGamma P) = 0 := by
      have h0 := congrArg (MvPolynomial.eval x) hγ1
      rw [eval_clearedGamma1 P x hx, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx)
    rw [eval_clearedA1 P x hx]
    simp [allDegA, eval_rename, hmid_sh, ha, hg]
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hloc fun x hx ↦ ?_
    rw [eval_rename, hmid] at hx
    have hb : eval (midTriple (shift4Val P x)) (allDegBeta P) = 0 := by
      have h0 := congrArg (MvPolynomial.eval x) hβ1
      rw [eval_clearedBeta1 P x hx, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx)
    have hd : eval (midTriple (shift4Val P x)) (allDegDelta P) = 0 := by
      have h0 := congrArg (MvPolynomial.eval x) hδ1
      rw [eval_clearedDelta1 P x hx, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx)
    rw [eval_clearedB1 P x hx]
    simp [allDegB, eval_rename, hmid_sh, hb, hd]

end ClearedShiftedCoeffs

section MobiusEscape

variable {K : Type*} [Field K]

/-- Exact evaluation formulas for `(α, β, γ, δ)` of `commonTranslate c P` at any `m : Fin 3 → K`. -/
theorem eval_allDegCoeffs_commonTranslate (c : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (m : Fin 3 → K) :
    let mc : Fin 3 → K := fun i ↦ m i + c
    eval m (allDegAlpha (commonTranslate c P)) = eval mc (allDegAlpha P) ∧
    eval m (allDegBeta (commonTranslate c P)) =
      eval mc (allDegAlpha P) * c + eval mc (allDegBeta P) ∧
    eval m (allDegGamma (commonTranslate c P)) =
      eval mc (allDegAlpha P) * c + eval mc (allDegGamma P) ∧
    eval m (allDegDelta (commonTranslate c P)) =
      eval mc (allDegAlpha P) * c ^ 2 +
        (eval mc (allDegBeta P) + eval mc (allDegGamma P)) * c +
        eval mc (allDegDelta P) := by
  intro mc
  have hev_F (a b : K) :
      eval ![a, m 0, m 1, m 2, b] (layerPoly (commonTranslate c P)) =
        eval mc (allDegAlpha P) * (a + c) * (b + c) +
        eval mc (allDegBeta P) * (a + c) +
        eval mc (allDegGamma P) * (b + c) +
        eval mc (allDegDelta P) := by
    rw [eval_layerPoly_commonTranslate, layerPoly_eq_allDegDecomp hMA]
    have hvec : (fun i : Fin 5 ↦ (![a, m 0, m 1, m 2, b] : Fin 5 → K) i + c) =
        ![a + c, m 0 + c, m 1 + c, m 2 + c, b + c] := by
      funext i; fin_cases i <;> rfl
    rw [hvec]
    simp only [map_add, map_mul, eval_rename, eval_X]
    have hmid : (![a + c, m 0 + c, m 1 + c, m 2 + c, b + c] ∘ midToFin5) = mc := by
      funext i; fin_cases i <;> rfl
    rw [hmid]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [eval_allDegAlpha, eval_allDegBeta, eval_allDegGamma, eval_allDegDelta, hev_F]
      ring

/-- Exact evaluation formulas for `(α, β, γ, δ)` of `Q_c = invertPoly (commonTranslate c P)` at
`z_m = fun i ↦ (m i - c)⁻¹` (when `∀ i, m i ≠ c`). -/
theorem eval_allDegCoeffs_invertPoly_commonTranslate [Infinite K] (c : K)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 3 → K) (hmc : ∀ i, m i ≠ c) :
    let zm : Fin 3 → K := fun i ↦ (m i - c)⁻¹
    let w : K := zm 0 ^ 4 * zm 1 ^ 6 * zm 2 ^ 4
    let Q := invertPoly (commonTranslate c P)
    eval zm (allDegAlpha Q) =
      w * (eval m (allDegAlpha P) * c ^ 2 +
        (eval m (allDegBeta P) + eval m (allDegGamma P)) * c +
        eval m (allDegDelta P)) ∧
    eval zm (allDegBeta Q) = w * (eval m (allDegAlpha P) * c + eval m (allDegGamma P)) ∧
    eval zm (allDegGamma Q) = w * (eval m (allDegAlpha P) * c + eval m (allDegBeta P)) ∧
    eval zm (allDegDelta Q) = w * eval m (allDegAlpha P) := by
  intro zm w Q
  have hQ1MA : IsMultiAffine (commonTranslate c P) := fun v ↦ by
    rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)]
    exact hMA v
  have hznz : ∀ i : Fin 3, zm i ≠ 0 := fun i ↦ inv_ne_zero (sub_ne_zero.mpr (hmc i))
  have hmi : (fun i : Fin 3 ↦ (zm i)⁻¹) = fun i ↦ m i - c := funext fun i ↦ inv_inv _
  have hmc' : (fun i : Fin 3 ↦ (m i - c) + c) = m := funext fun i ↦ sub_add_cancel _ _
  obtain ⟨hαi, hβi, hγi, hδi⟩ := eval_allDegCoeffs_invertPoly hQ1MA zm hznz
  obtain ⟨hαt, hβt, hγt, hδt⟩ := eval_allDegCoeffs_commonTranslate c hMA (fun i ↦ m i - c)
  rw [hmi] at hαi hβi hγi hδi
  rw [hmc'] at hαt hβt hγt hδt
  exact ⟨by rw [hαi, hδt], by rw [hβi, hγt], by rw [hγi, hβt], by rw [hδi, hαt]⟩

/-- Exact transport of `x4Val` under `Q_c = invertPoly (commonTranslate c P)` on the split layer
(`allDegDisc P = 0`): at `z = ![0, (x₁ - c)⁻¹, (x₂ - c)⁻¹, (x₃ - c)⁻¹]`,
`x4Val Q_c z = (x4Val P x - c)⁻¹`! -/
theorem x4Val_invertPoly_commonTranslate [Infinite K] (c : K)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    (x : Fin 4 → K)
    (hα0 : eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hxc : ∀ i : Fin 3, midTriple x i ≠ c)
    (hβc : eval (midTriple x) (allDegAlpha P) * c + eval (midTriple x) (allDegBeta P) ≠ 0)
    (hγc : eval (midTriple x) (allDegAlpha P) * c + eval (midTriple x) (allDegGamma P) ≠ 0) :
    let Q := invertPoly (commonTranslate c P)
    let z : Fin 4 → K := ![0, (x 1 - c)⁻¹, (x 2 - c)⁻¹, (x 3 - c)⁻¹]
    eval (midTriple z) (allDegAlpha Q) ≠ 0 ∧
      x4Val Q z = (x4Val P x - c)⁻¹ := by
  intro Q z
  have hmidz : midTriple z = fun i : Fin 3 ↦ (midTriple x i - c)⁻¹ := by
    funext i; fin_cases i <;> rfl
  obtain ⟨hαQ, hβQ, _, _⟩ :=
    eval_allDegCoeffs_invertPoly_commonTranslate c hMA (midTriple x) hxc
  rw [← hmidz] at hαQ hβQ
  have hdisc : eval (midTriple x) (allDegAlpha P) * eval (midTriple x) (allDegDelta P) -
      eval (midTriple x) (allDegBeta P) * eval (midTriple x) (allDegGamma P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple x)) hΔ
    simpa [allDegDisc] using h0
  have hfac : eval (midTriple x) (allDegAlpha P) *
      (eval (midTriple x) (allDegAlpha P) * c ^ 2 +
        (eval (midTriple x) (allDegBeta P) + eval (midTriple x) (allDegGamma P)) * c +
        eval (midTriple x) (allDegDelta P)) =
      (eval (midTriple x) (allDegAlpha P) * c + eval (midTriple x) (allDegBeta P)) *
        (eval (midTriple x) (allDegAlpha P) * c + eval (midTriple x) (allDegGamma P)) := by
    linear_combination hdisc
  have hquad_ne : eval (midTriple x) (allDegAlpha P) * c ^ 2 +
      (eval (midTriple x) (allDegBeta P) + eval (midTriple x) (allDegGamma P)) * c +
      eval (midTriple x) (allDegDelta P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact mul_ne_zero hβc hγc hfac.symm
  have hznz : ∀ i : Fin 3, (midTriple x i - c)⁻¹ ≠ 0 :=
    fun i ↦ inv_ne_zero (sub_ne_zero.mpr (hxc i))
  have hw_ne : ((midTriple x 0 - c)⁻¹) ^ 4 * ((midTriple x 1 - c)⁻¹) ^ 6 *
      ((midTriple x 2 - c)⁻¹) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (hznz 0)) (pow_ne_zero 6 (hznz 1))) (pow_ne_zero 4 (hznz 2))
  have hαQ_ne : eval (midTriple z) (allDegAlpha Q) ≠ 0 := by
    rw [hαQ, hmidz]; exact mul_ne_zero hw_ne hquad_ne
  refine ⟨hαQ_ne, ?_⟩
  have hx4_sub : x4Val P x - c =
      -(eval (midTriple x) (allDegAlpha P) * c + eval (midTriple x) (allDegBeta P)) /
        eval (midTriple x) (allDegAlpha P) := by
    unfold x4Val; field_simp [hα0]; ring
  rw [hx4_sub, inv_div, div_neg]
  unfold x4Val
  rw [hαQ, hβQ, hmidz, neg_mul_eq_mul_neg, mul_div_mul_left _ _ hw_ne, neg_div]
  congr 1
  rw [div_eq_div_iff hquad_ne hβc]
  linear_combination -hfac

/-- **All-Degree Pole-Collapse Möbius Escape (`AllDegCandidate`, ALL degrees `d ≤ 16`)**:
for any `AllDegCandidate P` over an infinite field `K` with `allDegAlpha P ≠ 0`, `allDegDisc P = 0`,
and `clearedAlpha1 P = 0`, EITHER all four shifted coefficients `(α₁, β₁, γ₁, δ₁)` vanish
identically (hence BOTH `clearedA1 P = 0` and `clearedB1 P = 0`!), OR there exists `c : K` such
that `Q = invertPoly (commonTranslate c P)` satisfies `AllDegCandidate Q`, `allDegAlpha Q ≠ 0`,
`allDegDisc Q = 0`, and **`clearedAlpha1 Q ≠ 0`**! -/
theorem hPole_mobius_escape_or_vanishAll1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hα1 : clearedAlpha1 P = 0) :
    (clearedA1 P = 0 ∧ clearedB1 P = 0 ∧
      clearedAlpha1 P = 0 ∧ clearedBeta1 P = 0 ∧ clearedGamma1 P = 0 ∧ clearedDelta1 P = 0) ∨
    ∃ c : K,
      let Q := invertPoly (commonTranslate c P)
      AllDegCandidate Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧ clearedAlpha1 Q ≠ 0 := by
  classical
  by_cases hall : clearedBeta1 P = 0 ∧ clearedGamma1 P = 0 ∧ clearedDelta1 P = 0
  · obtain ⟨hβ1, hγ1, hδ1⟩ := hall
    obtain ⟨hA1, hB1⟩ := clearedA1_clearedB1_eq_zero_of_vanishAll1 hα hα1 hβ1 hγ1 hδ1
    exact Or.inl ⟨hA1, hB1, hα1, hβ1, hγ1, hδ1⟩
  · right
    -- Since `clearedAlpha1 P = 0` and `allDegDisc P = 0`, we have `clearedBeta1 P * clearedGamma1 P = 0`!
    have hβγ0 : clearedBeta1 P * clearedGamma1 P = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (rename_succ_allDegAlpha_ne_zero hα) fun x hx ↦ ?_
      have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid] at hx
      have ha1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) = 0 := by
        have h0 := congrArg (MvPolynomial.eval x) hα1
        rw [eval_clearedAlpha1 P x hx, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx)
      have hdisc1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) *
            eval (midTriple (shift4Val P x)) (allDegDelta P) -
          eval (midTriple (shift4Val P x)) (allDegBeta P) *
            eval (midTriple (shift4Val P x)) (allDegGamma P) = 0 := by
        have h0 := congrArg (MvPolynomial.eval (midTriple (shift4Val P x))) hΔ
        simpa [allDegDisc] using h0
      rw [ha1, zero_mul, zero_sub, neg_eq_zero] at hdisc1
      rw [map_mul, eval_clearedBeta1 P x hx, eval_clearedGamma1 P x hx]
      linear_combination
        (eval (midTriple x) (allDegAlpha P) ^ (rename shiftMidToFin5 (allDegBeta P)).totalDegree *
          eval (midTriple x) (allDegAlpha P) ^ (rename shiftMidToFin5 (allDegGamma P)).totalDegree) *
        hdisc1
    -- At least one of `clearedBeta1 P + clearedGamma1 P` or `clearedDelta1 P` is nonzero!
    have hlin_or_const : clearedBeta1 P + clearedGamma1 P ≠ 0 ∨ clearedDelta1 P ≠ 0 := by
      by_cases hδ1 : clearedDelta1 P ≠ 0
      · exact Or.inr hδ1
      · push Not at hδ1
        left
        intro hsum0
        rcases mul_eq_zero.mp hβγ0 with hβ1 | hγ1
        · rw [hβ1, zero_add] at hsum0
          exact hall ⟨hβ1, hsum0, hδ1⟩
        · rw [hγ1, add_zero] at hsum0
          exact hall ⟨hsum0, hγ1, hδ1⟩
    -- Pick a single point `x : Fin 4 → K` where `α(x₁,x₂,x₃) ≠ 0` and `(β₁ + γ₁, δ₁) ≠ (0, 0)`.
    have hex_x : ∃ x : Fin 4 → K,
        eval (midTriple x) (allDegAlpha P) ≠ 0 ∧
        (eval (midTriple (shift4Val P x)) (allDegBeta P) +
            eval (midTriple (shift4Val P x)) (allDegGamma P) ≠ 0 ∨
          eval (midTriple (shift4Val P x)) (allDegDelta P) ≠ 0) := by
      rcases hlin_or_const with hsum | hδ1
      · -- Either `clearedBeta1 P ≠ 0` (and `clearedGamma1 P = 0`) or `clearedGamma1 P ≠ 0` (and `clearedBeta1 P = 0`)
        rcases mul_eq_zero.mp hβγ0 with hβ1 | hγ1
        · have hγ1_ne : clearedGamma1 P ≠ 0 := by rwa [hβ1, zero_add] at hsum
          obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
            (mul_ne_zero (rename_succ_allDegAlpha_ne_zero hα) hγ1_ne)
          have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
          rw [map_mul, eval_rename, hmid] at hx
          have hα0 := left_ne_zero_of_mul hx
          have hγx := right_ne_zero_of_mul hx
          rw [eval_clearedGamma1 P x hα0] at hγx
          have hβx : eval (midTriple (shift4Val P x)) (allDegBeta P) = 0 := by
            have h0 := congrArg (MvPolynomial.eval x) hβ1
            rw [eval_clearedBeta1 P x hα0, map_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα0)
          exact ⟨x, hα0, Or.inl (by rw [hβx, zero_add]; exact right_ne_zero_of_mul hγx)⟩
        · have hβ1_ne : clearedBeta1 P ≠ 0 := by rwa [hγ1, add_zero] at hsum
          obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
            (mul_ne_zero (rename_succ_allDegAlpha_ne_zero hα) hβ1_ne)
          have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
          rw [map_mul, eval_rename, hmid] at hx
          have hα0 := left_ne_zero_of_mul hx
          have hβx := right_ne_zero_of_mul hx
          rw [eval_clearedBeta1 P x hα0] at hβx
          have hγx : eval (midTriple (shift4Val P x)) (allDegGamma P) = 0 := by
            have h0 := congrArg (MvPolynomial.eval x) hγ1
            rw [eval_clearedGamma1 P x hα0, map_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα0)
          exact ⟨x, hα0, Or.inl (by rw [hγx, add_zero]; exact right_ne_zero_of_mul hβx)⟩
      · obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
          (mul_ne_zero (rename_succ_allDegAlpha_ne_zero hα) hδ1)
        have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
        rw [map_mul, eval_rename, hmid] at hx
        have hα0 := left_ne_zero_of_mul hx
        have hδx := right_ne_zero_of_mul hx
        rw [eval_clearedDelta1 P x hα0] at hδx
        exact ⟨x, hα0, Or.inr (right_ne_zero_of_mul hδx)⟩
    obtain ⟨x, hα0, hlin1⟩ := hex_x
    -- Avoid the ≤ 7 forbidden values of `c ∈ K`!
    let α0 := eval (midTriple x) (allDegAlpha P)
    let β0 := eval (midTriple x) (allDegBeta P)
    let γ0 := eval (midTriple x) (allDegGamma P)
    let s1 := eval (midTriple (shift4Val P x)) (allDegBeta P) +
      eval (midTriple (shift4Val P x)) (allDegGamma P)
    let d1 := eval (midTriple (shift4Val P x)) (allDegDelta P)
    let bad : Finset K :=
      {x 1, x 2, x 3, x4Val P x, -β0 / α0, -γ0 / α0, if s1 = 0 then 0 else -d1 / s1}
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
    have hne_mem : ∀ y ∈ bad, c ≠ y := fun y hy hcy ↦ hc (hcy ▸ hy)
    have hx1c : x 1 ≠ c := (hne_mem (x 1) (by simp [bad])).symm
    have hx2c : x 2 ≠ c := (hne_mem (x 2) (by simp [bad])).symm
    have hx3c : x 3 ≠ c := (hne_mem (x 3) (by simp [bad])).symm
    have hx4c : x4Val P x ≠ c := (hne_mem (x4Val P x) (by simp [bad])).symm
    have hxc : ∀ i : Fin 3, midTriple x i ≠ c := fun i ↦ by fin_cases i <;> assumption
    have hxc_sh : ∀ i : Fin 3, midTriple (shift4Val P x) i ≠ c := fun i ↦ by
      fin_cases i
      · exact hx2c
      · exact hx3c
      · exact hx4c
    have hα0' : α0 ≠ 0 := hα0
    have hβc : α0 * c + β0 ≠ 0 := by
      intro h0
      apply hne_mem (-β0 / α0) (by simp [bad])
      field_simp [hα0']
      linear_combination h0
    have hγc : α0 * c + γ0 ≠ 0 := by
      intro h0
      apply hne_mem (-γ0 / α0) (by simp [bad])
      field_simp [hα0']
      linear_combination h0
    have hlin_c : s1 * c + d1 ≠ 0 := by
      by_cases hs1 : s1 = 0
      · have hd1 : d1 ≠ 0 := hlin1.resolve_left (not_not.mpr hs1)
        rwa [hs1, zero_mul, zero_add]
      · intro h0
        apply hne_mem (if s1 = 0 then 0 else -d1 / s1) (by simp [bad])
        rw [ite_eq_right hs1]
        field_simp [hs1]
        linear_combination h0
    let Q := invertPoly (commonTranslate c P)
    let P1 := commonTranslate c P
    have hP1 : AllDegCandidate P1 := allDegCandidate_commonTranslate c h
    have hQ : AllDegCandidate Q := allDegCandidate_invertPoly hP1
    have hΔQ : allDegDisc Q = 0 :=
      allDegDisc_invertPoly_eq_zero hP1.multiAffine (allDegDisc_commonTranslate_eq_zero c h.multiAffine hΔ)
    let z : Fin 4 → K := ![0, (x 1 - c)⁻¹, (x 2 - c)⁻¹, (x 3 - c)⁻¹]
    obtain ⟨hαQz, hx4Qz⟩ := x4Val_invertPoly_commonTranslate c h.multiAffine hΔ x hα0 hxc hβc hγc
    have hαQ_ne : allDegAlpha Q ≠ 0 := fun h0 ↦ hαQz (by rw [h0, map_zero])
    -- Evaluate `allDegAlpha Q` at `midTriple (shift4Val Q z)`!
    have hmid_sh_z : midTriple (shift4Val Q z) =
        fun i : Fin 3 ↦ (midTriple (shift4Val P x) i - c)⁻¹ := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact hx4Qz
    obtain ⟨hαQ1, _, _, _⟩ :=
      eval_allDegCoeffs_invertPoly_commonTranslate c h.multiAffine (midTriple (shift4Val P x)) hxc_sh
    rw [← hmid_sh_z] at hαQ1
    have ha1_zero : eval (midTriple (shift4Val P x)) (allDegAlpha P) = 0 := by
      have h0 := congrArg (MvPolynomial.eval x) hα1
      rw [eval_clearedAlpha1 P x hα0, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα0)
    have hznz_sh : ∀ i : Fin 3, (midTriple (shift4Val P x) i - c)⁻¹ ≠ 0 :=
      fun i ↦ inv_ne_zero (sub_ne_zero.mpr (hxc_sh i))
    have hw1_ne : ((midTriple (shift4Val P x) 0 - c)⁻¹) ^ 4 *
        ((midTriple (shift4Val P x) 1 - c)⁻¹) ^ 6 *
        ((midTriple (shift4Val P x) 2 - c)⁻¹) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (hznz_sh 0)) (pow_ne_zero 6 (hznz_sh 1)))
        (pow_ne_zero 4 (hznz_sh 2))
    have hαQ1_ne : eval (midTriple (shift4Val Q z)) (allDegAlpha Q) ≠ 0 := by
      rw [hαQ1, hmid_sh_z, ha1_zero, zero_mul, zero_add]
      exact mul_ne_zero hw1_ne hlin_c
    have hclα1_ne : clearedAlpha1 Q ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval z) h0
      rw [eval_clearedAlpha1 Q z hαQz, map_zero] at hev
      exact mul_ne_zero (pow_ne_zero _ hαQz) hαQ1_ne hev
    exact ⟨c, hQ, hαQ_ne, hΔQ, hclα1_ne⟩

/-- **All-Degree Pole-Collapse Möbius Escape (`IsBHCCPoly`, ALL degrees `d ≤ 16`)**:
exact `IsBHCCPoly` version (preserving `E1Edge` under `commonTranslate` + `invertPoly`!). -/
theorem hPole_isBHCCPoly_mobius_escape_or_vanishAll1 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (h : IsBHCCPoly P) (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hα1 : clearedAlpha1 P = 0) :
    (clearedA1 P = 0 ∧ clearedB1 P = 0 ∧
      clearedAlpha1 P = 0 ∧ clearedBeta1 P = 0 ∧ clearedGamma1 P = 0 ∧ clearedDelta1 P = 0) ∨
    ∃ c : K,
      let Q := invertPoly (commonTranslate c P)
      IsBHCCPoly Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧ clearedAlpha1 Q ≠ 0 := by
  obtain ⟨hC, _⟩ := allDegCandidate_of_isBHCCPoly h
  rcases hPole_mobius_escape_or_vanishAll1 hC hα hΔ hα1 with hvan | ⟨c, _, hαQ, hΔQ, hclα1⟩
  · exact Or.inl hvan
  · exact Or.inr ⟨c, isBHCCPoly_invertPoly (isBHCCPoly_commonTranslate c h), hαQ, hΔQ, hclα1⟩

/-- **2-Way All-Degree Split-Layer Reduction (`IsBHCCPoly`, ALL degrees `d ≤ 16`)**:
eliminating Pole Collapse completely! Every `IsBHCCPoly P` with `allDegDisc P = 0` and
`layerPoly P ≠ 0` transforms via `commonTranslate` + `invertPoly` to an `IsBHCCPoly Q` with
`allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0` satisfying ONE of ONLY TWO remaining regimes:
1. **(Unified 1-step shifted product):** `clearedA1 Q = 0 ∧ clearedB1 Q = 0`, OR
2. **(Active strict 3D-facet collapse):** `splitRegPoly Q ≠ 0 ∧ ∃ m₀ : Fin 4, ∀ v, v m₀ = false → clearedGradY Q v = 0`! -/
theorem branch2_isBHCCPoly_two_way_reduction [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hΔ : allDegDisc P = 0) :
    layerPoly P = 0 ∨
    ∃ Q : MvPolynomial (Vertex 4) K,
      IsBHCCPoly Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧
      ((clearedA1 Q = 0 ∧ clearedB1 Q = 0) ∨
        (splitRegPoly Q ≠ 0 ∧
          ∃ m₀ : Fin 4, ∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0)) := by
  by_cases hF : layerPoly P = 0
  · exact Or.inl hF
  · right
    obtain ⟨Q0, hQ0, hα0, hΔ0⟩ :=
      exists_isBHCCPoly_allDegAlpha_ne_zero_of_branch2_nonzeroLayer h hΔ hF
    rcases allDeg_splitLayer_trichotomy (allDegCandidate_of_isBHCCPoly hQ0).1 hα0 hΔ0 with
      hα1_0 | ⟨hα1_ne, hA1_0⟩ | ⟨hreg, hfac⟩
    · rcases hPole_isBHCCPoly_mobius_escape_or_vanishAll1 hQ0 hα0 hΔ0 hα1_0 with
        ⟨hA1, hB1, _, _, _, _⟩ | ⟨c, hQc, hαc, hΔc, hα1c⟩
      · exact ⟨Q0, hQ0, hα0, hΔ0, Or.inl ⟨hA1, hB1⟩⟩
      · rcases allDeg_splitLayer_trichotomy (allDegCandidate_of_isBHCCPoly hQc).1 hαc hΔc with
          habs | ⟨hα1c', hA1c⟩ | ⟨hregc, hfacc⟩
        · exact absurd habs hα1c
        · exact ⟨_, hQc, hαc, hΔc,
            Or.inl ⟨hA1c, clearedB1_eq_zero_of_clearedA1_eq_zero hαc hΔc hα1c' hA1c⟩⟩
        · exact ⟨_, hQc, hαc, hΔc, Or.inr ⟨hregc, hfacc⟩⟩
    · exact ⟨Q0, hQ0, hα0, hΔ0,
        Or.inl ⟨hA1_0, clearedB1_eq_zero_of_clearedA1_eq_zero hα0 hΔ0 hα1_ne hA1_0⟩⟩
    · exact ⟨Q0, hQ0, hα0, hΔ0, Or.inr ⟨hreg, hfac⟩⟩

end MobiusEscape

end IntegrableSystems.BHCC.GlobalO1Branch2
