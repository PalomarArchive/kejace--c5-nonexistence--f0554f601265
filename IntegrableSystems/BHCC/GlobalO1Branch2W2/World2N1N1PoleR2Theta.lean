module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PureLagCore
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleSeries
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Tools

/-!
# World II, stratum `(1,1)`, pair `(1,2)`: first-order lower solves at a layered pole point
(lane N11K)

At a layered point `Z` on the pole of the lower solve (`∂_top Q (Z) = 0`), along the straight path
`Z + ε e` the slope `A(ε)` and the constant term `B(ε)` of `Q` in the top variable both vanish at
`ε = 0`. Write `A = X·qA`, `B = X·qB` (`divX`). This module computes the first two coefficients of
the lower solve `−qB/qA` (`docs/conjectures/o1-branch2-world2.md`, §13.2, case `r = 2`):

* `pole_theta_alg` (pure power-series algebra): from `c₁₁ B − c₁₀ A = botTopDisc` and
  `E = c₁₁ τ + c₁₀` (`E = ∂_bot Q` at top value `τ`), with `A(0) = E(0) = 0` and `botTopDisc` of
  order `≥ 2`: `[ε⁰](−qB/qA) = τ` and `[ε¹](−qB/qA) = −E₁/α − D₂/(α A₁)`.
* `poleR2_lower`: under `PoleR2Data` (the shapes (R1) of `∇(∂_top Q)` at `Z` and of `∇(∂_bot Q)` at
  `(Z, top = τ)`, and `D₂ = c (X v₁ − X v₂)²`), the first-order coefficient is
  `th2 V12 (poleR2Par …) m η`, the pole shape (r2) of `PoleJetGood` for the pair `(1,2)`.

Everything is kernel-checked; no hypothesis of the O1 chain is discharged here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.PoleJetGood

variable {K : Type*} [Field K]

/-! ### Power series divided by `X` -/

/-- Drop the constant term and divide by `X`. -/
def divX (f : PowerSeries K) : PowerSeries K := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f

theorem coeff_divX (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (divX f) = PowerSeries.coeff (n + 1) f := by
  simp [divX, PowerSeries.coeff_mk]

theorem X_mul_divX {f : PowerSeries K} (h : PowerSeries.coeff 0 f = 0) :
    PowerSeries.X * divX f = f := by
  ext n
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, h]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_divX]

private theorem coeff_mul_zero_r2 (f g : PowerSeries K) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  simp [PowerSeries.coeff_mul]

private theorem coeff_mul_one_r2 (f g : PowerSeries K) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

private theorem coeff_mul_two_r2 (f g : PowerSeries K) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g + PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  ring

/-- **The first two coefficients of a lower solve at a pole point (power-series algebra).** -/
theorem pole_theta_alg {A B u w D E : PowerSeries K} {τ : K}
    (hid : u * B - w * A = D) (hE : E = u * PowerSeries.C τ + w)
    (hA0 : PowerSeries.coeff 0 A = 0) (hA1 : PowerSeries.coeff 1 A ≠ 0)
    (hu0 : PowerSeries.coeff 0 u ≠ 0) (hE0 : PowerSeries.coeff 0 E = 0)
    (hD0 : PowerSeries.coeff 0 D = 0) (hD1 : PowerSeries.coeff 1 D = 0) :
    PowerSeries.coeff 0 B = 0 ∧ PowerSeries.coeff 0 (-divX B * (divX A)⁻¹) = τ ∧
    PowerSeries.coeff 1 (-divX B * (divX A)⁻¹) =
      -PowerSeries.coeff 1 E / PowerSeries.coeff 0 u -
        PowerSeries.coeff 2 D / (PowerSeries.coeff 0 u * PowerSeries.coeff 1 A) := by
  have c0 := congrArg (PowerSeries.coeff 0) hid
  have c1 := congrArg (PowerSeries.coeff 1) hid
  have c2 := congrArg (PowerSeries.coeff 2) hid
  have e0 := congrArg (PowerSeries.coeff 0) hE
  have e1 := congrArg (PowerSeries.coeff 1) hE
  simp only [map_sub, map_add, PowerSeries.coeff_mul_C, coeff_mul_zero_r2, coeff_mul_one_r2,
    coeff_mul_two_r2] at c0 c1 c2 e0 e1
  have hqA : PowerSeries.constantCoeff (divX A) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_divX]; exact hA1
  set T := -divX B * (divX A)⁻¹ with hTdef
  have hT : T * divX A = -divX B := by
    rw [hTdef, mul_assoc, PowerSeries.inv_mul_cancel _ hqA, mul_one]
  have t0 := congrArg (PowerSeries.coeff 0) hT
  have t1 := congrArg (PowerSeries.coeff 1) hT
  simp only [map_neg, coeff_mul_zero_r2, coeff_mul_one_r2, coeff_divX, zero_add, Nat.reduceAdd] at t0 t1
  rw [hA0, hD0] at c0
  have hB0 : PowerSeries.coeff 0 B = 0 := by
    have : PowerSeries.coeff 0 u * PowerSeries.coeff 0 B = 0 := by linear_combination c0
    exact (mul_eq_zero.mp this).resolve_left hu0
  rw [hB0, hA0, hD1] at c1
  rw [hB0, hA0] at c2
  have hw0 : PowerSeries.coeff 0 w = -(PowerSeries.coeff 0 u * τ) := by linear_combination hE0 - e0
  have hB1 : PowerSeries.coeff 1 B = -(τ * PowerSeries.coeff 1 A) := by
    have h : PowerSeries.coeff 0 u * (PowerSeries.coeff 1 B + τ * PowerSeries.coeff 1 A) = 0 := by
      linear_combination c1 + PowerSeries.coeff 1 A * hw0
    have := (mul_eq_zero.mp h).resolve_left hu0
    linear_combination this
  have hT0 : PowerSeries.coeff 0 T = τ := by
    have h : PowerSeries.coeff 1 A * (PowerSeries.coeff 0 T - τ) = 0 := by
      linear_combination t0 - hB1
    have := (mul_eq_zero.mp h).resolve_left hA1
    linear_combination this
  refine ⟨hB0, hT0, ?_⟩
  rw [hT0] at t1
  have key : PowerSeries.coeff 0 u * PowerSeries.coeff 1 A * PowerSeries.coeff 1 T +
      PowerSeries.coeff 1 E * PowerSeries.coeff 1 A + PowerSeries.coeff 2 D = 0 := by
    linear_combination PowerSeries.coeff 0 u * t1 - c2 + PowerSeries.coeff 1 A * e1 +
      PowerSeries.coeff 1 u * hB1 - PowerSeries.coeff 2 A * hw0
  field_simp
  linear_combination key

/-! ### Straight paths -/

/-- The straight path `Z + ε e` as power series. -/
def linSer (Z e : Vertex 4 → K) : Vertex 4 → PowerSeries K :=
  fun v ↦ PowerSeries.C (Z v) + PowerSeries.C (e v) * PowerSeries.X

theorem coeff_zero_linSer (Z e : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C (linSer Z e) F) = eval Z F := by
  rw [coeff_zero_eval₂_PS_bt,
    show (fun w ↦ PowerSeries.coeff 0 (linSer Z e w)) = Z from funext fun v ↦ by simp [linSer]]

theorem coeff_one_linSer (Z e : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) :
    PowerSeries.coeff 1 (eval₂ PowerSeries.C (linSer Z e) F) =
      ∑ v, eval Z (pderiv v F) * e v := by
  rw [coeff_one_eval₂_PS_w1]
  have h0 : (fun w ↦ PowerSeries.coeff 0 (linSer Z e w)) = Z := by
    funext v; simp [linSer]
  rw [h0]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [linSer, PowerSeries.coeff_C]

theorem coeff_linSer_of_minOrder (Z e : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) {r : ℕ}
    (hvan : ∀ k < r, homogPartBT k (shiftPolyBT Z F) = 0) :
    (∀ n < r, PowerSeries.coeff n (eval₂ PowerSeries.C (linSer Z e) F) = 0) ∧
      PowerSeries.coeff r (eval₂ PowerSeries.C (linSer Z e) F) =
        eval e (homogPartBT r (shiftPolyBT Z F)) := by
  have hL : eval₂ PowerSeries.C (linSer Z e) F =
      eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (e v) * PowerSeries.X) (shiftPolyBT Z F) :=
    eval₂_PS_eq_shiftPolyBT F Z _
  rw [hL]
  have hδ0 : ∀ v, PowerSeries.coeff 0 (PowerSeries.C (e v) * PowerSeries.X) = 0 := fun v ↦ by simp
  obtain ⟨h1, h2⟩ := coeff_eval₂_PS_of_minOrder hvan hδ0
  refine ⟨h1, ?_⟩
  rw [h2, show (fun v ↦ PowerSeries.coeff 1 (PowerSeries.C (e v) * PowerSeries.X)) = e from
    funext fun v ↦ by simp]

/-! ### The data at a layered pole point -/

/-- The direction of lower face `m`: `η (lo m v)` off the top, `0` at the top. -/
def lowEta (η : Vertex 5 → K) (m : Fin 5) (v : Vertex 4) : K :=
  if v = top4V then 0 else η (Fin.insertNth m false v)

/-- The data at a layered pole point `Z` (top value `0`) with lower top value `τ`, for the pair
`(1,2)`: the shapes (R1) of `∇(∂_top Q)(Z)` and of `∇(∂_bot Q)(Z, top = τ)`, and the order-2
part `c (X v₁ − X v₂)²` of `botTopDisc Q` at `Z`. -/
structure PoleR2Data (Q : MvPolynomial (Vertex 4) K) (Z : Vertex 4 → K) (τ c : K) : Prop where
  hMA : IsMultiAffine Q
  hα : eval Z (botTopC11 Q) ≠ 0
  hA0 : eval Z (pderiv top4V Q) = 0
  hE0 : eval (update Z top4V τ) (pderiv bot4V Q) = 0
  hD0 : homogPartBT 0 (shiftPolyBT Z (botTopDisc Q)) = 0
  hD1 : homogPartBT 1 (shiftPolyBT Z (botTopDisc Q)) = 0
  hD2 : homogPartBT 2 (shiftPolyBT Z (botTopDisc Q)) =
    C c * (X (vx4 [0,2]) - X (vx4 [2,3])) ^ 2
  hDA : ∀ w, w ≠ bot4V → w ≠ vx4 [2] → w ≠ vx4 [0,2] → w ≠ vx4 [2,3] → w ≠ top4V →
    eval Z (pderiv w (pderiv top4V Q)) = 0
  hDA12 : eval Z (pderiv (vx4 [0,2]) (pderiv top4V Q)) +
    eval Z (pderiv (vx4 [2,3]) (pderiv top4V Q)) = 0
  hDE : ∀ w, w ≠ bot4V → w ≠ vx4 [0,2,3] → w ≠ vx4 [0,2] → w ≠ vx4 [2,3] → w ≠ top4V →
    eval (update Z top4V τ) (pderiv w (pderiv bot4V Q)) = 0
  hDE12 : eval (update Z top4V τ) (pderiv (vx4 [0,2]) (pderiv bot4V Q)) +
    eval (update Z top4V τ) (pderiv (vx4 [2,3]) (pderiv bot4V Q)) = 0

/-- The parameters of the pole shape (r2) at a layered pole point. -/
def poleR2Par (Q : MvPolynomial (Vertex 4) K) (Z : Vertex 4 → K) (τ c : K) : R2Par K where
  phi := -eval (update Z top4V τ) (pderiv (vx4 [0,2,3]) (pderiv bot4V Q)) / eval Z (botTopC11 Q)
  beta := -eval (update Z top4V τ) (pderiv (vx4 [0,2]) (pderiv bot4V Q)) / eval Z (botTopC11 Q)
  c := c / eval Z (botTopC11 Q) ^ 2
  psi := -eval Z (pderiv (vx4 [2]) (pderiv top4V Q)) / eval Z (botTopC11 Q)
  beta' := -eval Z (pderiv (vx4 [0,2]) (pderiv top4V Q)) / eval Z (botTopC11 Q)

private theorem vx_facts :
    bot4V ≠ vx4 [2] ∧ bot4V ≠ vx4 [0,2] ∧ bot4V ≠ vx4 [2,3] ∧ vx4 [2] ≠ vx4 [0,2] ∧
      vx4 [2] ≠ vx4 [2,3] ∧ vx4 [0,2] ≠ vx4 [2,3] ∧ bot4V ≠ vx4 [0,2,3] ∧
      vx4 [0,2,3] ≠ vx4 [0,2] ∧ vx4 [0,2,3] ≠ vx4 [2,3] ∧ vx4 [2] ≠ top4V ∧
      vx4 [0,2] ≠ top4V ∧ vx4 [2,3] ≠ top4V ∧ vx4 [0,2,3] ≠ top4V ∧ (bot4V : Vertex 4) ≠ top4V := by
  decide

private theorem lo_bot (m : Fin 5) : (Fin.insertNth m false bot4V : Vertex 5) = bot5 := by
  revert m; decide

private theorem pderiv_bot_bot_eq_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    pderiv bot4V (pderiv bot4V Q) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  exact mem_vars_iff_degreeOf_ne_zero.mp hm (degreeOf_pderiv_self_eq_zero_bt (hMA bot4V))

/-- **The first-order lower solve at a layered pole point, pair `(1,2)`.** -/
theorem poleR2_lower {Q : MvPolynomial (Vertex 4) K} {Z : Vertex 4 → K} {τ c : K}
    (h : PoleR2Data Q Z τ c) (η : Vertex 5 → K) (m : Fin 5)
    (hden : den2 V12 (poleR2Par Q Z τ c) m η ≠ 0) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C (linSer Z (lowEta η m)) (pderiv top4V Q)) = 0 ∧
    PowerSeries.coeff 0 (eval₂ PowerSeries.C (linSer Z (lowEta η m)) (killVarBT top4V Q)) = 0 ∧
    PowerSeries.coeff 1 (eval₂ PowerSeries.C (linSer Z (lowEta η m)) (pderiv top4V Q)) =
      eval Z (botTopC11 Q) * den2 V12 (poleR2Par Q Z τ c) m η ∧
    PowerSeries.coeff 0
        (-divX (eval₂ PowerSeries.C (linSer Z (lowEta η m)) (killVarBT top4V Q)) *
          (divX (eval₂ PowerSeries.C (linSer Z (lowEta η m)) (pderiv top4V Q)))⁻¹) = τ ∧
    PowerSeries.coeff 1
        (-divX (eval₂ PowerSeries.C (linSer Z (lowEta η m)) (killVarBT top4V Q)) *
          (divX (eval₂ PowerSeries.C (linSer Z (lowEta η m)) (pderiv top4V Q)))⁻¹) =
      th2 V12 (poleR2Par Q Z τ c) m η := by
  classical
  obtain ⟨hbs, hb1, hb2, hs1, hs2, h12, hbq, hq1, hq2, hst, h1t, h2t, hqt, hbt⟩ := vx_facts
  have hMA := h.hMA
  set e := lowEta η m with he
  set L := linSer Z e with hL
  set Zτ := update Z top4V τ with hZτ
  set α := eval Z (botTopC11 Q) with hαdef
  have hetop : e top4V = 0 := by simp [he, lowEta]
  have heval : ∀ v, v ≠ top4V → e v = η (Fin.insertNth m false v) := fun v hv ↦ by
    simp [he, lowEta, hv]
  -- the polynomial identities
  have hpoly : botTopC11 Q * killVarBT top4V Q - botTopC10 Q * pderiv top4V Q = botTopDisc Q := by
    rw [killVarBT_top4V_eq_botTop hMA, pderiv_top4V_eq_botTop hMA]; unfold botTopDisc; ring
  set A := eval₂ PowerSeries.C L (pderiv top4V Q) with hA
  set B := eval₂ PowerSeries.C L (killVarBT top4V Q) with hB
  set u := eval₂ PowerSeries.C L (botTopC11 Q) with hu
  set w := eval₂ PowerSeries.C L (botTopC10 Q) with hw
  set D := eval₂ PowerSeries.C L (botTopDisc Q) with hD
  set E := eval₂ PowerSeries.C (linSer Zτ e) (pderiv bot4V Q) with hE
  have hid : u * B - w * A = D := by
    have := congrArg (eval₂ PowerSeries.C L) hpoly
    simpa only [eval₂_sub, eval₂_mul] using this
  have hLτ : ∀ v, v ≠ top4V → linSer Zτ e v = L v := fun v hv ↦ by
    simp [hL, linSer, hZτ, update_of_ne hv]
  have hEid : E = u * PowerSeries.C τ + w := by
    rw [hE, pderiv_bot4V_eq_botTop hMA, eval₂_add, eval₂_mul, eval₂_X]
    have h11 := eval₂_eq_of_degreeOf_zero_bt (PowerSeries.C (R := K))
      (botTopC11_deg_bot_top hMA).2 (f := linSer Zτ e) (g := L) (fun v hv ↦ hLτ v hv)
    have h10 := eval₂_eq_of_degreeOf_zero_bt (PowerSeries.C (R := K))
      (botTopC10_deg_bot_top hMA).2 (f := linSer Zτ e) (g := L) (fun v hv ↦ hLτ v hv)
    have htopv : linSer Zτ e top4V = PowerSeries.C τ := by simp [linSer, hZτ, hetop]
    rw [h11, h10, htopv]
    ring
  -- coefficients
  have hA0 : PowerSeries.coeff 0 A = 0 := by rw [hA, hL, coeff_zero_linSer]; exact h.hA0
  have hu0 : PowerSeries.coeff 0 u = α := by rw [hu, hL, coeff_zero_linSer]
  have hE0 : PowerSeries.coeff 0 E = 0 := by rw [hE, coeff_zero_linSer]; exact h.hE0
  have hvan : ∀ k < 2, homogPartBT k (shiftPolyBT Z (botTopDisc Q)) = 0 := by
    intro k hk
    interval_cases k
    · exact h.hD0
    · exact h.hD1
  obtain ⟨hDlow, hD2⟩ := coeff_linSer_of_minOrder Z e (botTopDisc Q) hvan
  have hA1 : PowerSeries.coeff 1 A = α * den2 V12 (poleR2Par Q Z τ c) m η := by
    rw [hA, hL, coeff_one_linSer,
      sum_shape (D := fun v ↦ eval Z (pderiv v (pderiv top4V Q)) * e v) hbs hb1 hb2 hs1 hs2 h12
        (fun w hw1 hw2 hw3 hw4 ↦ by
          by_cases hwt : w = top4V
          · simp [hwt, hetop]
          · simp [h.hDA w hw1 hw2 hw3 hw4 hwt])]
    have hv2 : eval Z (pderiv (vx4 [2,3]) (pderiv top4V Q)) =
        -eval Z (pderiv (vx4 [0,2]) (pderiv top4V Q)) := by linear_combination h.hDA12
    have hbot : eval Z (pderiv bot4V (pderiv top4V Q)) = α := rfl
    simp only [hv2, hbot, heval _ hbt, heval _ hst, heval _ h1t, heval _ h2t, lo_bot]
    simp only [den2, ee2, nn2, poleR2Par, V12, PoleJetGood.lo]
    field_simp [h.hα]
    ring
  have hA1ne : PowerSeries.coeff 1 A ≠ 0 := by
    rw [hA1]; exact mul_ne_zero h.hα hden
  have hD2' : PowerSeries.coeff 2 D = c * (e (vx4 [0,2]) - e (vx4 [2,3])) ^ 2 := by
    rw [hD, hL, hD2, h.hD2]; simp
  have hE1 : PowerSeries.coeff 1 E =
      eval Zτ (pderiv (vx4 [0,2,3]) (pderiv bot4V Q)) * e (vx4 [0,2,3]) +
        eval Zτ (pderiv (vx4 [0,2]) (pderiv bot4V Q)) * (e (vx4 [0,2]) - e (vx4 [2,3])) := by
    rw [hE, coeff_one_linSer,
      sum_shape (D := fun v ↦ eval Zτ (pderiv v (pderiv bot4V Q)) * e v) hbq hb1 hb2 hq1 hq2 h12
        (fun w hw1 hw2 hw3 hw4 ↦ by
          by_cases hwt : w = top4V
          · simp [hwt, hetop]
          · exact mul_eq_zero_of_left (h.hDE w hw1 hw2 hw3 hw4 hwt) _)]
    have hv2 : eval Zτ (pderiv (vx4 [2,3]) (pderiv bot4V Q)) =
        -eval Zτ (pderiv (vx4 [0,2]) (pderiv bot4V Q)) := by linear_combination h.hDE12
    rw [pderiv_bot_bot_eq_zero hMA, hv2]
    simp only [map_zero]
    ring
  obtain ⟨hB0, hT0, hT1⟩ := pole_theta_alg hid hEid hA0 hA1ne (by rw [hu0]; exact h.hα) hE0
    (hDlow 0 (by norm_num)) (hDlow 1 (by norm_num))
  refine ⟨hA0, hB0, hA1, hT0, ?_⟩
  rw [hT1, hE1, hD2', hu0, hA1, heval _ hqt, heval _ h1t, heval _ h2t]
  have hden' := hden
  simp only [den2, ee2, nn2, poleR2Par, V12, PoleJetGood.lo] at hden' ⊢
  simp only [th2, den2, ee2, nn2, poleR2Par, V12, PoleJetGood.lo]
  simp only [← hαdef, ← hZτ] at hden' ⊢
  have hα0 : α ≠ 0 := h.hα
  field_simp [hα0, hden']
  ring

end IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
