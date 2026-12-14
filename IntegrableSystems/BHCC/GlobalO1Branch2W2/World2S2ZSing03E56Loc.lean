/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03E56Cls
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03E56CertMn
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03E56CertP5
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03E56CertP6

/-!
# Sing cell `{0,3}`: the classification on the leaves `E5`, `E6` at `ρ = ±1` (`World2S2ZSing03E56Loc`)

The hypotheses of `cls_of_dualSpanN` for the three closures of the leaves (all with `a1, g0 ≠ 0`):

* `ρ = -1` (`E5` and `E6`, `d = 2`): `μ = (s03MnMu0, s03MnMu1)`, pivots `(6, 12)`,
  `M = [[1, 1/g0], [0, -1]]`, eigenvalue-one form `s03MnLam = 2 g0 μ₀ + μ₁`;
* `E5`, `ρ = 1` (`d = 3`): `μ = (s03P5Mu0, s03P5Mu1, s03P5Mu2)`, pivots `(8, 11, 12)`,
  `M = [[0, 0, -1/g0], [0, 1, 0], [g0, 0, 0]]`, eigenvalue-one form `μ₁ = s03E2Lam g0`;
* `E6`, `ρ = 1` (`d = 3`): `μ = (s03P6Mu0, s03P6Mu1, s03P6Mu2)`, pivots `(7, 12, 13)`,
  `M = [[0, -1/g0, 1/g0], [0, 0, 1], [-g0, 0, 1]]`, eigenvalue-one form
  `s03P6Lam = -g0 μ₀ + μ₁ + μ₂`.

`hzero` (no function of degree `≥ 2`): `f` is multiaffine in the pivot coordinates (`f2_expand`,
`f3_expand`), vanishes at `0` and on every column, and is affine along every column. At `ρ = -1` the
column `7` = `(-1, g0)` kills the last corner. For `E5` at `ρ = 1` the columns `6`, `7`, the affine
line of column `6` through `(0, 1, 0)` and the semi-invariance at `(1, 1, 0)` are used; for `E6` at
`ρ = 1` the columns `9`, `6`, `11` and the affine line of column `11` through `(1, 0, 0)`.
The results `s03E5m_cls`, `s03E6m_cls`, `s03E5p_cls`, `s03E6p_cls` are the classifications.
-/

@[expose] public section

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.flexible false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-- The classification of the ratio of two leading forms at `x`, with the linear form `lv`. -/
def S03ClsProp (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (lv : Vertex 4 → K) : Prop :=
  ∀ (H L : MvPolynomial (Vertex 4) K) (n a : ℕ), H.IsHomogeneous n → L.IsHomogeneous a →
    H ≠ 0 → L ≠ 0 → (∀ v, H.degreeOf v ≤ 1) → (∀ v, L.degreeOf v ≤ 1) →
    H.degreeOf top4V = 0 → L.degreeOf top4V = 0 →
    (∀ (i j : Fin 5) (η : Vertex 5 → K),
      eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) H *
          eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) L =
        eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) H *
          eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) L) →
    (∃ c : K, H = C c * L) ∨ (∃ c : K, c ≠ 0 ∧ H = C c * linFormV lv * L) ∨
      (∃ c : K, c ≠ 0 ∧ C c * L = linFormV lv * H)

/-! ### Multiaffine expansions -/

theorem affine_at {n : ℕ} (f : (Fin n → K) → K) (c : Fin n → K)
    (hB : ∀ y (t : K), f (y + t • c) = (1 - t) * f y + t * f (y + c))
    (y z z1 : Fin n → K) (t : K) (hz : y + t • c = z) (hz1 : y + c = z1) :
    f z = (1 - t) * f y + t * f z1 := by
  rw [← hz, ← hz1]; exact hB y t

theorem f2_expand (f : (Fin 2 → K) → K)
    (hB0 : ∀ y (t : K), f (y + t • ![1, 0]) = (1 - t) * f y + t * f (y + ![1, 0]))
    (hB1 : ∀ y (t : K), f (y + t • ![0, 1]) = (1 - t) * f y + t * f (y + ![0, 1])) (a b : K) :
    f ![a, b] = (1 - a) * (1 - b) * f ![0, 0] + a * (1 - b) * f ![1, 0] +
      (1 - a) * b * f ![0, 1] + a * b * f ![1, 1] := by
  have e1 := affine_at f _ hB1 ![a, 0] ![a, b] ![a, 1] b
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  have e2 := affine_at f _ hB0 ![0, 0] ![a, 0] ![1, 0] a
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  have e3 := affine_at f _ hB0 ![0, 1] ![a, 1] ![1, 1] a
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  linear_combination e1 + (1 - b) * e2 + b * e3

theorem f3_expand (f : (Fin 3 → K) → K)
    (hB0 : ∀ y (t : K), f (y + t • ![1, 0, 0]) = (1 - t) * f y + t * f (y + ![1, 0, 0]))
    (hB1 : ∀ y (t : K), f (y + t • ![0, 1, 0]) = (1 - t) * f y + t * f (y + ![0, 1, 0]))
    (hB2 : ∀ y (t : K), f (y + t • ![0, 0, 1]) = (1 - t) * f y + t * f (y + ![0, 0, 1]))
    (a b c : K) :
    f ![a, b, c] = (1 - a) * (1 - b) * (1 - c) * f ![0, 0, 0] + a * (1 - b) * (1 - c) * f ![1, 0, 0] +
      (1 - a) * b * (1 - c) * f ![0, 1, 0] + a * b * (1 - c) * f ![1, 1, 0] +
      (1 - a) * (1 - b) * c * f ![0, 0, 1] + a * (1 - b) * c * f ![1, 0, 1] +
      (1 - a) * b * c * f ![0, 1, 1] + a * b * c * f ![1, 1, 1] := by
  have e1 := affine_at f _ hB2 ![a, b, 0] ![a, b, c] ![a, b, 1] c
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  have e2 := affine_at f _ hB1 ![a, 0, 0] ![a, b, 0] ![a, 1, 0] b
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  have e3 := affine_at f _ hB1 ![a, 0, 1] ![a, b, 1] ![a, 1, 1] b
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  have e4 := affine_at f _ hB0 ![0, 0, 0] ![a, 0, 0] ![1, 0, 0] a
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  have e5 := affine_at f _ hB0 ![0, 1, 0] ![a, 1, 0] ![1, 1, 0] a
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  have e6 := affine_at f _ hB0 ![0, 0, 1] ![a, 0, 1] ![1, 0, 1] a
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  have e7 := affine_at f _ hB0 ![0, 1, 1] ![a, 1, 1] ![1, 1, 1] a
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  linear_combination e1 + (1 - c) * e2 + c * e3 + (1 - c) * (1 - b) * e4 + (1 - c) * b * e5 +
    c * (1 - b) * e6 + c * b * e7

theorem vec2_eta (y : Fin 2 → K) : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl

theorem vec3_eta (y : Fin 3 → K) : y = ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl

/-! ### `ρ = -1` -/

/-- The closure forms at `ρ = -1`. -/
def s03MnMuV (a1 g0 : K) : Fin 2 → Fin 15 → K := ![s03MnMu0 a1 g0, s03MnMu1 a1 g0]

/-- The pencil matrix at `ρ = -1`. -/
def s03MnM (g0 : K) : Fin 2 → Fin 2 → K := ![![1, (1 : K) / g0], ![0, (-1 : K)]]

theorem s03Mn_piv (a1 g0 : K) :
    ∀ i j, s03MnMuV a1 g0 j (![6, 12] i) = if i = j then 1 else 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [s03MnMuV, s03MnMu0, s03MnMu1]

theorem s03Mn_zero (a1 g0 : K) (hg0 : g0 ≠ 0) (f : (Fin 2 → K) → K) (κ : K) (hf0 : f 0 = 0)
    (hcol : ∀ r, f (fun j ↦ s03MnMuV a1 g0 j r) = 0)
    (hB : ∀ r y (t : K), f (y + t • fun j ↦ s03MnMuV a1 g0 j r) =
      (1 - t) * f y + t * f (y + fun j ↦ s03MnMuV a1 g0 j r))
    (_hC : ∀ y, f (mulM (s03MnM g0) y) = κ * f y) : ∀ y, f y = 0 := by
  have c6 : (fun j ↦ s03MnMuV a1 g0 j 6) = ![1, 0] := by
    ext j; fin_cases j <;> simp [s03MnMuV, s03MnMu0, s03MnMu1]
  have c12 : (fun j ↦ s03MnMuV a1 g0 j 12) = ![0, 1] := by
    ext j; fin_cases j <;> simp [s03MnMuV, s03MnMu0, s03MnMu1]
  have c7 : (fun j ↦ s03MnMuV a1 g0 j 7) = ![-1, g0] := by
    ext j; fin_cases j <;> simp [s03MnMuV, s03MnMu0, s03MnMu1]
  have hexp := f2_expand f (fun y t ↦ by have := hB 6 y t; rwa [c6] at this)
    (fun y t ↦ by have := hB 12 y t; rwa [c12] at this)
  have z00 : f ![0, 0] = 0 := by rw [show (![0, 0] : Fin 2 → K) = 0 by ext i; fin_cases i <;> rfl]; exact hf0
  have z10 : f ![1, 0] = 0 := by rw [← c6]; exact hcol 6
  have z01 : f ![0, 1] = 0 := by rw [← c12]; exact hcol 12
  have z7 : f ![-1, g0] = 0 := by rw [← c7]; exact hcol 7
  have e7 := hexp (-1) g0
  rw [z00, z10, z01] at e7
  have z11 : f ![1, 1] = 0 := by
    have : g0 * f ![1, 1] = 0 := by linear_combination e7 - z7
    exact (mul_eq_zero.mp this).resolve_left hg0
  intro y
  rw [vec2_eta y, hexp, z00, z10, z01, z11]
  ring

theorem s03Mn_eig1 (a1 g0 : K) (hg0 : g0 ≠ 0) (β : Fin 2 → K)
    (hβ : ∀ j, ∑ i, β i * s03MnM g0 i j = β j) :
    ∃ t : K, ∀ r, ∑ j, β j * s03MnMuV a1 g0 j r = t * s03MnLam a1 g0 r := by
  have h1 := hβ 1
  simp only [Fin.sum_univ_two, s03MnM] at h1
  simp at h1
  have hb0 : β 0 = 2 * g0 * β 1 := by
    field_simp at h1
    linear_combination h1
  refine ⟨β 1, fun r ↦ ?_⟩
  rw [Fin.sum_univ_two, hb0]
  fin_cases r <;> simp [s03MnMuV, s03MnMu0, s03MnMu1, s03MnLam] <;> ring

theorem s03Mn_eigS [CharZero K] (g0 : K) (hg0 : g0 ≠ 0) (β γ : Fin 2 → K) (κ : K)
    (hβ : ∀ j, ∑ i, β i * s03MnM g0 i j = κ * β j)
    (hγ : ∀ j, ∑ i, γ i * s03MnM g0 i j = κ * γ j) (hβ0 : β ≠ 0) : ∃ t : K, γ = t • β := by
  have b0 := hβ 0
  have b1 := hβ 1
  have g0' := hγ 0
  have g1 := hγ 1
  simp only [Fin.sum_univ_two, s03MnM] at b0 b1 g0' g1
  simp at b0 b1 g0' g1
  by_cases hb : β 0 = 0
  · have hb1 : β 1 ≠ 0 := fun h ↦ hβ0 (by ext i; fin_cases i <;> simp [hb, h])
    have hk : κ = -1 := by
      have : (κ + 1) * β 1 = 0 := by rw [hb] at b1; linear_combination -b1
      linear_combination (mul_eq_zero.mp this).resolve_right hb1
    have hg : γ 0 = 0 := by
      have : (2 : K) * γ 0 = 0 := by rw [hk] at g0'; linear_combination g0'
      simpa using this
    refine ⟨γ 1 / β 1, ?_⟩
    ext i; fin_cases i
    · simp [hg, hb]
    · simp; field_simp
  · have hk : κ = 1 := by
      have : (κ - 1) * β 0 = 0 := by linear_combination -b0
      linear_combination (mul_eq_zero.mp this).resolve_right hb
    rw [hk] at b1 g1
    have hb0' : β 0 = 2 * g0 * β 1 := by field_simp at b1; linear_combination b1
    have hg0' : γ 0 = 2 * g0 * γ 1 := by field_simp at g1; linear_combination g1
    have hb1 : β 1 ≠ 0 := fun h ↦ hb (by rw [hb0', h, mul_zero])
    refine ⟨γ 1 / β 1, ?_⟩
    ext i; fin_cases i
    · simp; rw [hg0', hb0']; field_simp
    · simp; field_simp

/-! ### `E5` at `ρ = 1` -/

/-- The closure forms of `E5` at `ρ = 1`. -/
def s03P5MuV (a1 g0 : K) : Fin 3 → Fin 15 → K := ![s03P5Mu0 a1 g0, s03P5Mu1 a1 g0, s03P5Mu2 a1 g0]

/-- The pencil matrix of `E5` at `ρ = 1`. -/
def s03P5M (g0 : K) : Fin 3 → Fin 3 → K := ![![0, 0, (-1 : K) / g0], ![0, 1, 0], ![g0, 0, 0]]

theorem s03P5_piv (a1 g0 : K) :
    ∀ i j, s03P5MuV a1 g0 j (![8, 11, 12] i) = if i = j then 1 else 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [s03P5MuV, s03P5Mu0, s03P5Mu1, s03P5Mu2]

theorem s03P5_zero [CharZero K] (a1 g0 : K) (hg0 : g0 ≠ 0) (f : (Fin 3 → K) → K) (κ : K)
    (hf0 : f 0 = 0) (hcol : ∀ r, f (fun j ↦ s03P5MuV a1 g0 j r) = 0)
    (hB : ∀ r y (t : K), f (y + t • fun j ↦ s03P5MuV a1 g0 j r) =
      (1 - t) * f y + t * f (y + fun j ↦ s03P5MuV a1 g0 j r))
    (hC : ∀ y, f (mulM (s03P5M g0) y) = κ * f y) : ∀ y, f y = 0 := by
  have col (r : Fin 15) (v : Fin 3 → K) (hv : (fun j ↦ s03P5MuV a1 g0 j r) = v) : f v = 0 := by
    rw [← hv]; exact hcol r
  have c8 : (fun j ↦ s03P5MuV a1 g0 j 8) = ![1, 0, 0] := by
    ext j; fin_cases j <;> simp [s03P5MuV, s03P5Mu0, s03P5Mu1, s03P5Mu2]
  have c11 : (fun j ↦ s03P5MuV a1 g0 j 11) = ![0, 1, 0] := by
    ext j; fin_cases j <;> simp [s03P5MuV, s03P5Mu0, s03P5Mu1, s03P5Mu2]
  have c12 : (fun j ↦ s03P5MuV a1 g0 j 12) = ![0, 0, 1] := by
    ext j; fin_cases j <;> simp [s03P5MuV, s03P5Mu0, s03P5Mu1, s03P5Mu2]
  have c6 : (fun j ↦ s03P5MuV a1 g0 j 6) = ![-1, 0, g0] := by
    ext j; fin_cases j <;> simp [s03P5MuV, s03P5Mu0, s03P5Mu1, s03P5Mu2]
  have c7 : (fun j ↦ s03P5MuV a1 g0 j 7) = ![1, -g0, 0] := by
    ext j; fin_cases j <;> simp [s03P5MuV, s03P5Mu0, s03P5Mu1, s03P5Mu2]
  have hexp := f3_expand f (fun y t ↦ by have := hB 8 y t; rwa [c8] at this)
    (fun y t ↦ by have := hB 11 y t; rwa [c11] at this)
    (fun y t ↦ by have := hB 12 y t; rwa [c12] at this)
  have z000 : f ![0, 0, 0] = 0 := by
    rw [show (![0, 0, 0] : Fin 3 → K) = 0 by ext i; fin_cases i <;> rfl]; exact hf0
  have z100 := col 8 _ c8
  have z010 := col 11 _ c11
  have z001 := col 12 _ c12
  have z6 := col 6 _ c6
  have z7 := col 7 _ c7
  have e6 := hexp (-1) 0 g0
  have e7 := hexp 1 (-g0) 0
  rw [z000, z100, z010, z001] at e6 e7
  have z101 : f ![1, 0, 1] = 0 := by
    have : g0 * f ![1, 0, 1] = 0 := by linear_combination e6 - z6
    exact (mul_eq_zero.mp this).resolve_left hg0
  have z110 : f ![1, 1, 0] = 0 := by
    have : g0 * f ![1, 1, 0] = 0 := by linear_combination e7 - z7
    exact (mul_eq_zero.mp this).resolve_left hg0
  -- the affine line of column `6` through `(0, 1, 0)`
  have eB := affine_at f _ (hB 6) ![0, 1, 0] ![-2, 1, 2 * g0] ![-1, 1, g0] 2
    (by rw [c6]; ext i; fin_cases i <;> simp <;> ring) (by rw [c6]; ext i; fin_cases i <;> simp)
  have eB1 := hexp (-2) 1 (2 * g0)
  have eB2 := hexp (-1) 1 g0
  -- the semi-invariance at `(1, 1, 0)`
  have eC := hC ![1, 1, 0]
  rw [show mulM (s03P5M g0) ![1, 1, 0] = ![0, 1, g0] by
    ext i; fin_cases i <;> simp [mulM, s03P5M, Fin.sum_univ_three]] at eC
  have eC1 := hexp 0 1 g0
  rw [z000, z100, z010, z001, z110, z101] at eC1
  rw [z110] at eC
  have z011 : f ![0, 1, 1] = 0 := by
    have : g0 * f ![0, 1, 1] = 0 := by linear_combination eC - eC1
    exact (mul_eq_zero.mp this).resolve_left hg0
  rw [z000, z100, z010, z001, z110, z101, z011] at eB1 eB2
  rw [z010] at eB
  have z111 : f ![1, 1, 1] = 0 := by
    have : (2 * g0) * f ![1, 1, 1] = 0 := by linear_combination eB1 - eB - 2 * eB2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hg0)
  intro y
  rw [vec3_eta y, hexp, z000, z100, z010, z001, z110, z101, z011, z111]
  ring

theorem s03P5_eig1 (a1 g0 : K) (hg0 : g0 ≠ 0) [CharZero K] (β : Fin 3 → K)
    (hβ : ∀ j, ∑ i, β i * s03P5M g0 i j = β j) :
    ∃ t : K, ∀ r, ∑ j, β j * s03P5MuV a1 g0 j r = t * s03E2Lam g0 r := by
  have h0 := hβ 0
  have h2 := hβ 2
  simp only [Fin.sum_univ_three, s03P5M] at h0 h2
  simp at h0 h2
  have hb2 : β 2 = 0 := by
    field_simp at h2
    have : 2 * g0 * β 2 = 0 := by linear_combination h0 - h2
    simpa [hg0] using this
  have hb0 : β 0 = 0 := by rw [← h0, hb2, zero_mul]
  refine ⟨β 1, fun r ↦ ?_⟩
  rw [Fin.sum_univ_three, hb0, hb2]
  fin_cases r <;> simp [s03P5MuV, s03P5Mu0, s03P5Mu1, s03P5Mu2, s03E2Lam]

theorem s03P5_eigS [CharZero K] (g0 : K) (hg0 : g0 ≠ 0) (β γ : Fin 3 → K) (κ : K)
    (hβ : ∀ j, ∑ i, β i * s03P5M g0 i j = κ * β j)
    (hγ : ∀ j, ∑ i, γ i * s03P5M g0 i j = κ * γ j) (hβ0 : β ≠ 0) : ∃ t : K, γ = t • β := by
  have b0 := hβ 0
  have b1 := hβ 1
  have b2 := hβ 2
  have c0 := hγ 0
  have c1 := hγ 1
  have c2 := hγ 2
  simp only [Fin.sum_univ_three, s03P5M] at b0 b1 b2 c0 c1 c2
  simp at b0 b1 b2 c0 c1 c2
  field_simp at b2 c2
  by_cases hk : κ = 1
  · subst hk
    have hb2 : β 2 = 0 := by
      have : 2 * g0 * β 2 = 0 := by linear_combination b0 - b2
      simpa [hg0] using this
    have hc2 : γ 2 = 0 := by
      have : 2 * g0 * γ 2 = 0 := by linear_combination c0 - c2
      simpa [hg0] using this
    have hb0 : β 0 = 0 := by linear_combination -b0 + g0 * hb2
    have hc0 : γ 0 = 0 := by linear_combination -c0 + g0 * hc2
    have hb1 : β 1 ≠ 0 := fun h ↦ hβ0 (by ext i; fin_cases i <;> simp [hb0, hb2, h])
    refine ⟨γ 1 / β 1, ?_⟩
    ext i; fin_cases i
    · simp [hb0, hc0]
    · simp; field_simp
    · simp [hb2, hc2]
  · have hb1 : β 1 = 0 := by
      have : (κ - 1) * β 1 = 0 := by linear_combination -b1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hk)
    have hc1 : γ 1 = 0 := by
      have : (κ - 1) * γ 1 = 0 := by linear_combination -c1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hk)
    have hb2 : β 2 ≠ 0 := by
      intro h
      apply hβ0
      have hb0 : β 0 = 0 := by linear_combination -b2 - κ * g0 * h
      ext i; fin_cases i <;> simp [hb0, hb1, h]
    refine ⟨γ 2 / β 2, ?_⟩
    ext i; fin_cases i
    · simp
      have e0 : β 0 = -(κ * g0 * β 2) := by linear_combination -b2
      have e0' : γ 0 = -(κ * g0 * γ 2) := by linear_combination -c2
      rw [e0, e0']; field_simp
    · simp [hb1, hc1]
    · simp; field_simp

/-! ### `E6` at `ρ = 1` -/

/-- The closure forms of `E6` at `ρ = 1`. -/
def s03P6MuV (a1 g0 : K) : Fin 3 → Fin 15 → K := ![s03P6Mu0 a1 g0, s03P6Mu1 a1 g0, s03P6Mu2 a1 g0]

/-- The pencil matrix of `E6` at `ρ = 1`. -/
def s03P6M (g0 : K) : Fin 3 → Fin 3 → K :=
  ![![0, (-1 : K) / g0, (1 : K) / g0], ![0, 0, 1], ![(-1) * g0, 0, 1]]

theorem s03P6_piv (a1 g0 : K) :
    ∀ i j, s03P6MuV a1 g0 j (![7, 12, 13] i) = if i = j then 1 else 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [s03P6MuV, s03P6Mu0, s03P6Mu1, s03P6Mu2]

theorem s03P6_zero [CharZero K] (a1 g0 : K) (hg0 : g0 ≠ 0) (f : (Fin 3 → K) → K) (κ : K)
    (hf0 : f 0 = 0) (hcol : ∀ r, f (fun j ↦ s03P6MuV a1 g0 j r) = 0)
    (hB : ∀ r y (t : K), f (y + t • fun j ↦ s03P6MuV a1 g0 j r) =
      (1 - t) * f y + t * f (y + fun j ↦ s03P6MuV a1 g0 j r))
    (_hC : ∀ y, f (mulM (s03P6M g0) y) = κ * f y) : ∀ y, f y = 0 := by
  have col (r : Fin 15) (v : Fin 3 → K) (hv : (fun j ↦ s03P6MuV a1 g0 j r) = v) : f v = 0 := by
    rw [← hv]; exact hcol r
  have c7 : (fun j ↦ s03P6MuV a1 g0 j 7) = ![1, 0, 0] := by
    ext j; fin_cases j <;> simp [s03P6MuV, s03P6Mu0, s03P6Mu1, s03P6Mu2]
  have c12 : (fun j ↦ s03P6MuV a1 g0 j 12) = ![0, 1, 0] := by
    ext j; fin_cases j <;> simp [s03P6MuV, s03P6Mu0, s03P6Mu1, s03P6Mu2]
  have c13 : (fun j ↦ s03P6MuV a1 g0 j 13) = ![0, 0, 1] := by
    ext j; fin_cases j <;> simp [s03P6MuV, s03P6Mu0, s03P6Mu1, s03P6Mu2]
  have c9 : (fun j ↦ s03P6MuV a1 g0 j 9) = ![-1, -g0, 0] := by
    ext j; fin_cases j <;> simp [s03P6MuV, s03P6Mu0, s03P6Mu1, s03P6Mu2]
  have c6 : (fun j ↦ s03P6MuV a1 g0 j 6) = ![-1, 0, -g0] := by
    ext j; fin_cases j <;> simp [s03P6MuV, s03P6Mu0, s03P6Mu1, s03P6Mu2]
  have c11 : (fun j ↦ s03P6MuV a1 g0 j 11) = ![0, 1, 1] := by
    ext j; fin_cases j <;> simp [s03P6MuV, s03P6Mu0, s03P6Mu1, s03P6Mu2]
  have hexp := f3_expand f (fun y t ↦ by have := hB 7 y t; rwa [c7] at this)
    (fun y t ↦ by have := hB 12 y t; rwa [c12] at this)
    (fun y t ↦ by have := hB 13 y t; rwa [c13] at this)
  have z000 : f ![0, 0, 0] = 0 := by
    rw [show (![0, 0, 0] : Fin 3 → K) = 0 by ext i; fin_cases i <;> rfl]; exact hf0
  have z100 := col 7 _ c7
  have z010 := col 12 _ c12
  have z001 := col 13 _ c13
  have z011 := col 11 _ c11
  have z9 := col 9 _ c9
  have z6 := col 6 _ c6
  have e9 := hexp (-1) (-g0) 0
  have e6 := hexp (-1) 0 (-g0)
  rw [z000, z100, z010, z001] at e9 e6
  have z110 : f ![1, 1, 0] = 0 := by
    have : g0 * f ![1, 1, 0] = 0 := by linear_combination z9 - e9
    exact (mul_eq_zero.mp this).resolve_left hg0
  have z101 : f ![1, 0, 1] = 0 := by
    have : g0 * f ![1, 0, 1] = 0 := by linear_combination z6 - e6
    exact (mul_eq_zero.mp this).resolve_left hg0
  -- the affine line of column `11` through `(1, 0, 0)`
  have eB := affine_at f _ (hB 11) ![1, 0, 0] ![1, 2, 2] ![1, 1, 1] 2
    (by rw [c11]; ext i; fin_cases i <;> simp <;> norm_num) (by rw [c11]; ext i; fin_cases i <;> simp)
  have eB1 := hexp 1 2 2
  rw [z000, z100, z010, z001, z110, z101, z011] at eB1
  rw [z100] at eB
  have z111 : f ![1, 1, 1] = 0 := by
    have : (2 : K) * f ![1, 1, 1] = 0 := by linear_combination eB - eB1
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  intro y
  rw [vec3_eta y, hexp, z000, z100, z010, z001, z110, z101, z011, z111]
  ring

theorem s03P6_eig1 (a1 g0 : K) (hg0 : g0 ≠ 0) (β : Fin 3 → K)
    (hβ : ∀ j, ∑ i, β i * s03P6M g0 i j = β j) :
    ∃ t : K, ∀ r, ∑ j, β j * s03P6MuV a1 g0 j r = t * s03P6Lam a1 g0 r := by
  have h0 := hβ 0
  have h1 := hβ 1
  simp only [Fin.sum_univ_three, s03P6M] at h0 h1
  simp at h0 h1
  have hb0 : β 0 = -(g0 * β 2) := by linear_combination -h0
  have hb1 : β 1 = β 2 := by
    rw [hb0] at h1; field_simp at h1; linear_combination -h1
  refine ⟨β 2, fun r ↦ ?_⟩
  rw [Fin.sum_univ_three, hb0, hb1]
  fin_cases r <;> simp [s03P6MuV, s03P6Mu0, s03P6Mu1, s03P6Mu2, s03P6Lam] <;> ring

theorem s03P6_eigS (g0 : K) (hg0 : g0 ≠ 0) (β γ : Fin 3 → K) (κ : K)
    (hβ : ∀ j, ∑ i, β i * s03P6M g0 i j = κ * β j)
    (hγ : ∀ j, ∑ i, γ i * s03P6M g0 i j = κ * γ j) (hβ0 : β ≠ 0) : ∃ t : K, γ = t • β := by
  have b0 := hβ 0
  have b1 := hβ 1
  have b2 := hβ 2
  have c0 := hγ 0
  have c1 := hγ 1
  simp only [Fin.sum_univ_three, s03P6M] at b0 b1 b2 c0 c1
  simp at b0 b1 b2 c0 c1
  field_simp at b1 c1
  -- `b0 : -(β 2 * g0) = κ * β 0`, `b1 : -β 0 = κ * β 1 * g0` (up to normal form)
  have hb2 : β 2 ≠ 0 := by
    intro h
    by_cases hk : κ = 0
    · apply hβ0
      have hb0 : β 0 = 0 := by rw [hk] at b1; linear_combination -b1
      have hb1 : β 1 = 0 := by
        rw [hb0, h] at b2; linear_combination b2
      ext i; fin_cases i <;> simp [hb0, hb1, h]
    · apply hβ0
      have hb0 : β 0 = 0 := by
        have : κ * β 0 = 0 := by rw [h] at b0; linear_combination -b0
        exact (mul_eq_zero.mp this).resolve_left hk
      have hb1 : β 1 = 0 := by
        have : κ * β 1 * g0 = 0 := by rw [hb0] at b1; linear_combination -b1
        rcases mul_eq_zero.mp this with h' | h'
        · exact (mul_eq_zero.mp h').resolve_left hk
        · exact absurd h' hg0
      ext i; fin_cases i <;> simp [hb0, hb1, h]
  have hk : κ ≠ 0 := by
    intro hk
    rw [hk] at b0
    apply hb2
    have : β 2 * g0 = 0 := by linear_combination -b0
    exact (mul_eq_zero.mp this).resolve_right hg0
  have e0 : κ * (γ 0 * β 2 - γ 2 * β 0) = 0 := by linear_combination γ 2 * b0 - β 2 * c0
  have e0' : γ 0 * β 2 = γ 2 * β 0 := by
    have := (mul_eq_zero.mp e0).resolve_left hk; linear_combination this
  have e1 : κ * g0 * (γ 1 * β 2 - γ 2 * β 1) = 0 := by
    linear_combination γ 2 * b1 - β 2 * c1 - e0'
  have e1' : γ 1 * β 2 = γ 2 * β 1 := by
    have := (mul_eq_zero.mp e1).resolve_left (mul_ne_zero hk hg0); linear_combination this
  refine ⟨γ 2 / β 2, ?_⟩
  ext i; fin_cases i
  · simp; field_simp; linear_combination e0'
  · simp; field_simp; linear_combination e1'
  · simp; field_simp

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
