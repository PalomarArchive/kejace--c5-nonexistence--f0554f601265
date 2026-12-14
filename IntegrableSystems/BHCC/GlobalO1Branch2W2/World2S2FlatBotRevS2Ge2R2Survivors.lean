/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2TheoremG
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2FaceFourDom

/-!
# P2' on the `r = 2` DPV survivor families: a derivation-kill route

Round `docs/research/rounds/20261206-O1-survivors-p2/` verified P2' (`FourFaceRatio`) on the twelve
`W₂`-zero survivor families of `gUniv = 0` (R1 for `S = {1}`; R2 for `S = {3}, {0,3}`; C3 for
`S = {1}, {3}, {0,3}`) through the Lie rank 24 of the fibre fields, the field of first integrals
`K(Θ₀, I)` and a separation argument. This file proves the conclusion in Lean by a different,
polynomial-only route that uses neither Lie brackets nor field theory.

## The kill route

Let `Φ = H / L` satisfy the pair identity on faces `1..4`. A derivation `δ` of the source ring
that fixes every coordinate of face `k` (off a set `Kd` of slots already known to be absent from
`Φ`), fixes every coordinate of face `j` off `Kd ∪ {x}`, and moves the coordinate `x` of face `j`,
gives `∂_x Φ = 0`: along `δ`, `Φ(F_k)` is constant while `Φ(F_j)` changes only through `x`
(`Survivors.wron_eq_zero_of_kill`, in Wronskian form, with dominance of face `j`). Fourteen such
steps, each with an explicit sparse derivation found by computer algebra and checked here by
`ring`, kill every slot except `l₀`; then `H = κ X_{l₀}^{k-a} L` by homogeneity
(`eq_C_mul_X_pow_mul_of_wron`). The extra first integral `I` of each family is never used: the
order of the kills avoids it (for R1 the first-order span has rank 22 only, and the bootstrap over
`Kd` replaces the brackets).

Dominance of each face comes from explicit isolating derivations built from the private edge
pivots `e_{js}` and a `t`-pivot for `Θ₀` (`ThetaData.faceDom_of_edgePivots`).

## Main results

* `Survivors.wron_eq_zero_of_kill`, `Survivors.eq_zero_of_aeval_eq_zero_of_isolating`: the
  abstract kill step and dominance from isolating derivations.
* `ThetaData.xiS`, `ThetaData.slotVal`, `ThetaData.jacD_faceP`: derivatives of the Theta faces.
* `ThetaData.faceDom_of_edgePivots`, `ThetaData.kill_step`, `ThetaData.fourFaceRatio_of_wron`.
* `ThetaData.MidData`: survivor data with zero `W₂` part (`π`, `ζ` on `W₁`, `W₃`; `Dr = α D`).
* P2' (`FourFaceRatio J L a` for every nonzero top-free `L` homogeneous of degree `a`, `CharZero K`)
  on the survivor families, all with zero `W₂` data (`ThetaData.MidData`, `Dr = α D`):
  * `fourFaceRatio_survivorR1`: `π = p₀ X_{s0} + p₁ X_{s1}`, `ζ = z₁ X_{l1}`,
    `D = d (X_{s0} − X_{s1})(X_{l2} − X_{l3})`; `α d z₁ ≠ 0`, `p₀, p₁` arbitrary (`T ⊆ {0,1}`).
  * `fourFaceRatio_survivorR2`: `π = p₀ X_{s0} + p₃ X_{s3}`, `ζ = z₀ X_{l0} + z₃ X_{l3}`,
    `D = d (X_{s0} − X_{s3})(X_{l1} − X_{l2})`; `α d z₃ ≠ 0`, `p₀, p₃, z₀` arbitrary
    (`S = {3}, {0,3}`, `T ⊆ {0,3}`).
  * `fourFaceRatio_survivorC3a`: `π = p₀ X_{s0}`, `ζ = z₁ X_{l1}`,
    `D = d (X_{s1}(X_{l2} − X_{l3}) + X_{s2}(X_{l3} − X_{l1}) + X_{s3}(X_{l1} − X_{l2}))`;
    `α d p₀ z₁ ≠ 0` (`S = {1}`, `T = {0}`).
  * `fourFaceRatio_survivorC3b`: as C3a with `ζ = z₀ X_{l0} + z₃ X_{l3}`; `α d p₀ z₀ z₃ ≠ 0`
    (`S = {0,3}`, `T = {0}`).
  * `fourFaceRatio_survivorC3c`: as C3a with `ζ = z₃ X_{l3}`; `α d p₀ z₃ ≠ 0` (`S = {3}`, `T = {0}`).
* `ThetaData.Survivor`, `ThetaData.fourFaceRatio_of_survivor`: all twelve survivors at once.
* O-S1, the extra first integral `I` and its face expressions `I = I_i(F_i)` (`i = 1..4`), as identities
  in `K` at every good `(η, t)` where the displayed denominators are nonzero:
  `integral_face_R1_i` (`I = (e₂₃ − e₃₄)/(e₂₄ − e₃₄)`), `integral_face_R2_i`
  (`I = (e₁₂ − e₁₃)/(e₁₃ − e₂₃)`, any `z₀`), `integral_face_C3a_i` (`I = Θ₂`), `integral_face_C3b_i`
  (`I = Θ₃ + (z₀/α) e₀₃`, any `z₀`, so also `S = {3}`). They are not used by the P2' proofs.
* DPV corollaries: `false_of_dpvR2_gUniv_or_survivor_of_one_mem`, `..._of_three_mem`, and the named
  cells `false_of_dpvR2_cell1_gUniv_or_survivor`, `false_of_dpvR2_cell03A0_gUniv_or_survivor`,
  `false_of_dpvR2_cell0_gUniv_or_survivor`: a DPV polynomial at `r = 2` in these cells is impossible
  if at generic `x` its tangent-cone data satisfy `gUniv ≠ 0` or lie in a survivor family.

## Scope

Only `W₂`-zero survivors (`ThetaData.MidData`). The `W₂` transfer of the round (P2' for data with
the same `W₁ × W₃` part and arbitrary `D12/D23/D22` blocks, `π_{W₂}`, `ζ_{W₂}`) is not proved here,
and neither are the other strata of `gUniv = 0`.

The hypotheses `Σ π ≠ 0` and `Σ ζ ≠ 0` of the admissible family are not used.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Survivors

open MvPolynomial IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace

/-! ### Part A: killing one partial derivative of `H / L` with one derivation -/

section Kill

variable {K : Type*} [Field K] {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- The cleared derivative of the face coordinate `P_v / Q` along the derivation `δ`:
`Q δ(P_v) - P_v δ(Q) = Q² δ(P_v / Q)`. -/
def jacD (P : ι → MvPolynomial σ K) (Q : MvPolynomial σ K)
    (δ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (v : ι) : MvPolynomial σ K :=
  Q * δ (P v) - P v * δ Q

/-- Chain rule against `jacD`, for a homogeneous `Ψ` of degree `n` (Euler). -/
theorem jacD_chain (P : ι → MvPolynomial σ K) (Q : MvPolynomial σ K)
    (δ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) {Ψ : MvPolynomial ι K} {n : ℕ}
    (hΨ : Ψ.IsHomogeneous n) :
    Q * δ (aeval P Ψ) =
      ∑ v, aeval P (pderiv v Ψ) * jacD P Q δ v + (n : MvPolynomial σ K) * aeval P Ψ * δ Q := by
  have heul := congrArg (aeval P) hΨ.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, nsmul_eq_mul, map_natCast] at heul
  rw [derivation_aeval δ, Finset.mul_sum]
  simp only [jacD]
  rw [← heul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- **One kill step.** Let `δ` fix every coordinate of face `k` off the set `Kd`, and every
coordinate of face `j` off `Kd ∪ {x}`, and move the coordinate `x` of face `j`. If `H / L` has
zero partial derivatives in the directions of `Kd` (zero Wronskians), the faces `j`, `k` satisfy
the pair identity, `L(P_k) ≠ 0` and face `j` is dominant on homogeneous polynomials, then the
Wronskian of `(H, L)` in direction `x` is zero as well. -/
theorem wron_eq_zero_of_kill {Q : MvPolynomial σ K}
    {Pj Pk : ι → MvPolynomial σ K} {H L : MvPolynomial ι K} {n a : ℕ}
    (hH : H.IsHomogeneous n) (hL : L.IsHomogeneous a)
    (hdomj : ∀ (m : ℕ) (Ψ : MvPolynomial ι K), Ψ.IsHomogeneous m → aeval Pj Ψ = 0 → Ψ = 0)
    (hMk : aeval Pk L ≠ 0)
    (hpair : aeval Pj H * aeval Pk L = aeval Pk H * aeval Pj L)
    (δ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (Kd : Set ι) (x : ι)
    (hKd : ∀ v ∈ Kd, wron H L v = 0)
    (hk : ∀ v, v ∉ Kd → jacD Pk Q δ v = 0)
    (hj : ∀ v, v ∉ Kd → v ≠ x → jacD Pj Q δ v = 0)
    (hx : jacD Pj Q δ x ≠ 0) : wron H L x = 0 := by
  set Gj := aeval Pj H
  set Mj := aeval Pj L
  set Gk := aeval Pk H
  set Mk := aeval Pk L
  -- the cleared Wronskian along `δ` of each face
  have hW : ∀ (Pf : ι → MvPolynomial σ K),
      Q * (aeval Pf L * δ (aeval Pf H) - aeval Pf H * δ (aeval Pf L)) =
        ∑ v, aeval Pf (wron H L v) * jacD Pf Q δ v +
          ((n : MvPolynomial σ K) - a) * aeval Pf H * aeval Pf L * δ Q := by
    intro Pf
    have h1 := jacD_chain Pf Q δ hH
    have h2 := jacD_chain Pf Q δ hL
    have hs : ∑ v, aeval Pf (wron H L v) * jacD Pf Q δ v =
        aeval Pf L * ∑ v, aeval Pf (pderiv v H) * jacD Pf Q δ v -
          aeval Pf H * ∑ v, aeval Pf (pderiv v L) * jacD Pf Q δ v := by
      simp only [wron, map_sub, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hs]
    linear_combination aeval Pf L * h1 - aeval Pf H * h2
  have hsumk : ∑ v, aeval Pk (wron H L v) * jacD Pk Q δ v = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ Kd
    · rw [hKd v hv, map_zero, zero_mul]
    · rw [hk v hv, mul_zero]
  have hsumj : ∑ v, aeval Pj (wron H L v) * jacD Pj Q δ v =
      aeval Pj (wron H L x) * jacD Pj Q δ x := by
    refine Finset.sum_eq_single x (fun v _ hvx ↦ ?_) (by simp)
    by_cases hv : v ∈ Kd
    · rw [hKd v hv, map_zero, zero_mul]
    · rw [hj v hv hvx, mul_zero]
  have hWk := hW Pk
  have hWj := hW Pj
  rw [hsumk] at hWk
  rw [hsumj] at hWj
  have hprop := wronskian_proportional δ hpair
  have key : Mk ^ 2 * (aeval Pj (wron H L x) * jacD Pj Q δ x) = 0 := by
    linear_combination Q * hprop - Mk ^ 2 * hWj + Mj ^ 2 * hWk +
      -((n : MvPolynomial σ K) - a) * δ Q * Mj * Mk * hpair
  have h0 : aeval Pj (wron H L x) = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hMk
    · exact (mul_eq_zero.1 h).resolve_right hx
  obtain ⟨m, hm⟩ := wron_isHomogeneous hH hL x
  exact hdomj m _ hm h0

/-- **Dominance from isolating derivations.** If for every coordinate `v` of the face `P` there is
a derivation moving `v` and fixing every other coordinate, then no nonzero homogeneous polynomial
vanishes on `P` (characteristic `0`). -/
theorem eq_zero_of_aeval_eq_zero_of_isolating [CharZero K] {P : ι → MvPolynomial σ K}
    {Q : MvPolynomial σ K}
    (hiso : ∀ v, ∃ δ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K),
      (∀ u, u ≠ v → jacD P Q δ u = 0) ∧ jacD P Q δ v ≠ 0) :
    ∀ (n : ℕ) (Ψ : MvPolynomial ι K), Ψ.IsHomogeneous n → aeval P Ψ = 0 → Ψ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ψ hΨ h0
  have hd : ∀ v, aeval P (pderiv v Ψ) = 0 := by
    intro v
    obtain ⟨δ, hδu, hδv⟩ := hiso v
    have hc := jacD_chain P Q δ hΨ
    rw [h0, map_zero, mul_zero, mul_zero, zero_mul, add_zero,
      Finset.sum_eq_single v (fun u _ huv ↦ by rw [hδu u huv, mul_zero]) (by simp)] at hc
    exact (mul_eq_zero.1 hc.symm).resolve_right hδv
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hC := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hΨ)
    rw [hC, aeval_C, algebraMap_eq, C_eq_zero] at h0
    rw [hC, h0, C_0]
  · have hpd : ∀ v, pderiv v Ψ = 0 := fun v ↦
      ih (n - 1) (by omega) _ (hΨ.pderiv) (hd v)
    have heul := hΨ.sum_X_mul_pderiv
    simp only [hpd, mul_zero, Finset.sum_const_zero] at heul
    rw [← Nat.cast_smul_eq_nsmul K] at heul
    exact (smul_eq_zero.1 heul.symm).resolve_left (Nat.cast_ne_zero.2 (by omega))

end Kill

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Survivors

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace
open IntegrableSystems.BHCC.GlobalO1Branch2W2.FourFace
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Survivors

variable {K : Type*} [Field K]

/-! ### Part B: the Theta faces along a derivation -/

/-- Derivations of the source polynomial ring. -/
abbrev SrcDer (K : Type*) [Field K] := Derivation K (MvPolynomial PoleSrc K) (MvPolynomial PoleSrc K)

namespace ThetaData

variable (J : ThetaData K)

/-- `ℓζ(z_s)` as a polynomial. -/
def lzS (s : Fin 5) : MvPolynomial PoleSrc K := ∑ v, C (J.ζ v) * zP s v

/-- `ℓπ(z_s)` as a polynomial. -/
def lpS (s : Fin 5) : MvPolynomial PoleSrc K := ∑ v, C (J.π v) * zP s v

/-- `Dr(z_s)` as a polynomial (`Dr = α R₂ − ℓπ ℓζ`). -/
def drS (s : Fin 5) : MvPolynomial PoleSrc K := aeval (zP s) J.drPoly

theorem wP_eq_lpS (s : Fin 5) : J.wP s = C J.α * X none + J.lpS s := rfl

theorem aeval_zP_linPolyT (c : Vertex 4 → K) (s : Fin 5) :
    aeval (zP s) (linPolyT c) = ∑ v, C (c v) * zP s v := by
  simp [linPolyT, map_sum, algebraMap_eq]

/-- `α n_s = ℓζ(z_s) w_s + Dr(z_s)`. -/
theorem C_alpha_mul_nP (s : Fin 5) : C J.α * J.nP s = J.lzS s * J.wP s + J.drS s := by
  have h : aeval (zP (K := K) s) (C J.α * J.R2) = aeval (zP (K := K) s) (J.drPoly + linPolyT J.π * linPolyT J.ζ) := by
    congr 1; unfold ThetaData.drPoly; ring
  simp only [map_mul, map_add, aeval_C, algebraMap_eq, aeval_zP_linPolyT] at h
  rw [nP, wP_eq_lpS, drS, lzS, lpS]
  linear_combination h

/-- The cleared derivative of `Θ_s` along `δ`: `w_s² δ ℓζ(z_s) + w_s δ Dr(z_s) − Dr(z_s) δ w_s`
(it is `−α w_s² δ Θ_s`). -/
def xiS (δ : SrcDer K) (s : Fin 5) : MvPolynomial PoleSrc K :=
  J.wP s ^ 2 * δ (J.lzS s) + J.wP s * δ (J.drS s) - J.drS s * δ (J.wP s)

theorem C_alpha_mul_wron_nP (δ : SrcDer K) (s : Fin 5) :
    C J.α * (J.wP s * δ (J.nP s) - J.nP s * δ (J.wP s)) = J.xiS δ s := by
  have h := congrArg δ (J.C_alpha_mul_nP s)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, derivation_C, mul_zero, zero_add] at h
  have h2 := J.C_alpha_mul_nP s
  unfold xiS
  linear_combination J.wP s * h - δ (J.wP s) * h2

theorem xiS_add (δ₁ δ₂ : SrcDer K) (s : Fin 5) :
    J.xiS (δ₁ + δ₂) s = J.xiS δ₁ s + J.xiS δ₂ s := by
  simp only [xiS, Derivation.add_apply]; ring

theorem xiS_smul (a : MvPolynomial PoleSrc K) (δ : SrcDer K) (s : Fin 5) :
    J.xiS (a • δ) s = a * J.xiS δ s := by
  simp only [xiS, Derivation.smul_apply, smul_eq_mul]; ring

theorem xiS_sub (δ₁ δ₂ : SrcDer K) (s : Fin 5) :
    J.xiS (δ₁ - δ₂) s = J.xiS δ₁ s - J.xiS δ₂ s := by
  simp only [xiS, Derivation.sub_apply]; ring

theorem xiS_sum {ι : Type*} (t : Finset ι) (f : ι → SrcDer K) (s : Fin 5) :
    J.xiS (∑ i ∈ t, f i) s = ∑ i ∈ t, J.xiS (f i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [xiS]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, xiS_add, ih]

theorem derivation_sum_apply {ι : Type*} (t : Finset ι) (f : ι → SrcDer K)
    (P : MvPolynomial PoleSrc K) : (∑ i ∈ t, f i) P = ∑ i ∈ t, f i P := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

/-- The value of a derivation at face `i`, slot `v`: `δ η_{ins(i,1,v)}` off weight `3`, the
cleared `δ Θ_s` (`xiS`) at weight `3`. -/
def slotVal (δ : SrcDer K) (i : Fin 5) (v : Vertex 4) : MvPolynomial PoleSrc K :=
  if Cube.weight v = 3 then J.xiS δ (missCoord (Fin.insertNth i true v))
  else δ (X (some (Fin.insertNth i true v)))

theorem denP'_ne_zero (hα : J.α ≠ 0) (s : Fin 5) : J.denP' s ≠ 0 := by
  intro h
  apply J.denP_ne_zero hα
  rw [J.denP_eq s, h, mul_zero]

/-- `jacD` of the Theta faces is a nonzero multiple of `slotVal`. -/
theorem jacD_faceP (hα : J.α ≠ 0) (δ : SrcDer K) (i : Fin 5) (v : NonTop4) :
    jacD (J.faceP i) J.denP δ v = (if Cube.weight v.1 = 3 then
      -(C J.α⁻¹) * J.denP' (missCoord (Fin.insertNth i true v.1)) ^ 2 else J.denP ^ 2) *
      J.slotVal δ i v.1 := by
  unfold jacD faceP slotVal
  by_cases h3 : Cube.weight v.1 = 3
  · simp only [h3, ↓reduceIte]
    set s := missCoord (Fin.insertNth i true v.1)
    have hx := J.C_alpha_mul_wron_nP δ s
    have hCα : C J.α⁻¹ * C J.α = (1 : MvPolynomial PoleSrc K) := by
      rw [← C_mul, inv_mul_cancel₀ hα, C_1]
    rw [← hx, J.denP_eq s]
    unfold thetaP
    simp only [Derivation.leibniz, smul_eq_mul, map_neg]
    linear_combination (J.denP' s ^ 2 * (J.wP s * δ (J.nP s) - J.nP s * δ (J.wP s))) * hCα
  · simp only [h3, ↓reduceIte, Derivation.leibniz, smul_eq_mul]
    ring

theorem jacD_faceP_eq_zero_iff (hα : J.α ≠ 0) (δ : SrcDer K) (i : Fin 5) (v : NonTop4) :
    jacD (J.faceP i) J.denP δ v = 0 ↔ J.slotVal δ i v.1 = 0 := by
  rw [J.jacD_faceP hα]
  have hne : (if Cube.weight v.1 = 3 then
      -(C J.α⁻¹) * J.denP' (missCoord (Fin.insertNth i true v.1)) ^ 2 else J.denP ^ 2) ≠ 0 := by
    split_ifs
    · exact mul_ne_zero (neg_ne_zero.2 (C_ne_zero.2 (inv_ne_zero hα)))
        (pow_ne_zero 2 (J.denP'_ne_zero hα _))
    · exact pow_ne_zero 2 (J.denP_ne_zero hα)
  exact ⟨fun h ↦ (mul_eq_zero.1 h).resolve_left hne, fun h ↦ by rw [h, mul_zero]⟩

/-- **One kill step for the Theta faces**, in terms of `slotVal`. -/
theorem wron_eq_zero_of_slotKill (hα : J.α ≠ 0) {H L : MvPolynomial NonTop4 K} {n a : ℕ}
    (hH : H.IsHomogeneous n) (hL : L.IsHomogeneous a) {j k : Fin 5}
    (hdomj : ∀ (m : ℕ) (Ψ : MvPolynomial NonTop4 K), Ψ.IsHomogeneous m →
      aeval (J.faceP j) Ψ = 0 → Ψ = 0)
    (hMk : aeval (J.faceP k) L ≠ 0)
    (hpair : aeval (J.faceP j) H * aeval (J.faceP k) L =
      aeval (J.faceP k) H * aeval (J.faceP j) L)
    (δ : SrcDer K) (Kd : Set NonTop4) (x : NonTop4)
    (hKd : ∀ v ∈ Kd, wron H L v = 0)
    (hk : ∀ v, v ∉ Kd → J.slotVal δ k v.1 = 0)
    (hj : ∀ v, v ∉ Kd → v ≠ x → J.slotVal δ j v.1 = 0)
    (hx : J.slotVal δ j x.1 ≠ 0) : wron H L x = 0 :=
  wron_eq_zero_of_kill hH hL hdomj hMk hpair δ Kd x hKd
    (fun v hv ↦ (J.jacD_faceP_eq_zero_iff hα δ k v).2 (hk v hv))
    (fun v hv hvx ↦ (J.jacD_faceP_eq_zero_iff hα δ j v).2 (hj v hv hvx))
    (fun h ↦ hx ((J.jacD_faceP_eq_zero_iff hα δ j x).1 h))

end ThetaData

/-! ### Part C: dominance of a Theta face from pivots -/

theorem missCoord_insertNth_true_ne (j : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
    missCoord (Fin.insertNth j true v) ≠ j := by
  revert j v; decide

theorem missCoord_insertNth_true_inj (j : Fin 5) (u v : Vertex 4) (hu : Cube.weight u = 3)
    (hv : Cube.weight v = 3)
    (h : missCoord (Fin.insertNth j true u) = missCoord (Fin.insertNth j true v)) : u = v := by
  revert j u v; decide

theorem insertNth_true_ne_edge5 (j s : Fin 5) (v : Vertex 4) :
    Fin.insertNth j true v ≠ edge5 j s := by
  revert j s v; decide

theorem pderiv_zP_of_true (s : Fin 5) (v : Vertex 4) {M : Vertex 5} (hM : M s = true) :
    pderiv (some M) (zP (K := K) s v) = 0 := by
  unfold zP
  split_ifs
  · simp
  · rw [pderiv_X, Pi.single_apply, ite_eq_right]
    intro h
    have := congrFun (Option.some_injective _ h).symm s
    simp [hM] at this

theorem pderiv_zP_none (s : Fin 5) (v : Vertex 4) : pderiv none (zP (K := K) s v) = 0 := by
  unfold zP
  split_ifs <;> simp [pderiv_X]

namespace ThetaData

variable (J : ThetaData K)

/-- **`Θ_s` does not involve `η_M` for `M ∋ s`.** -/
theorem xiS_pderiv_of_true (s : Fin 5) {M : Vertex 5} (hM : M s = true) :
    J.xiS (pderiv (some M)) s = 0 := by
  have hz : ∀ v, pderiv (some M) (zP (K := K) s v) = 0 := fun v ↦ pderiv_zP_of_true s v hM
  have hl : ∀ c : Vertex 4 → K, pderiv (some M) (∑ v, C (c v) * zP (K := K) s v) = 0 := by
    intro c
    simp [map_sum, Derivation.leibniz, hz]
  have hd : pderiv (some M) (J.drS s) = 0 := by
    rw [drS, derivation_aeval]
    simp [hz]
  have hw : pderiv (some M) (J.wP s) = 0 := by
    rw [wP_eq_lpS, lpS, map_add, hl]
    simp [pderiv_X]
  simp [xiS, lzS, hl, hd, hw]

/-- **Dominance of face `j` from a triangular pivot family.** -/
theorem faceDom_of_pivots [CharZero K] (hα : J.α ≠ 0) (j : Fin 5) (ρ : Fin 5 → SrcDer K)
    (hdir : ∀ s, s ≠ j → ∀ v : Vertex 4, Cube.weight v ≠ 3 →
      ρ s (X (some (Fin.insertNth j true v))) = 0)
    (hoff : ∀ s s', s ≠ j → s' ≠ j → s' ≠ s → J.xiS (ρ s) s' = 0)
    (hdiag : ∀ s, s ≠ j → J.xiS (ρ s) s ≠ 0) :
    ∀ (n : ℕ) (Ψ : MvPolynomial NonTop4 K), Ψ.IsHomogeneous n → aeval (J.faceP j) Ψ = 0 →
      Ψ = 0 := by
  classical
  refine eq_zero_of_aeval_eq_zero_of_isolating (Q := J.denP) fun v ↦ ?_
  simp only [ne_eq, J.jacD_faceP_eq_zero_iff hα]
  by_cases hv3 : Cube.weight v.1 = 3
  · set s := missCoord (Fin.insertNth j true v.1)
    have hsj : s ≠ j := missCoord_insertNth_true_ne j v.1 hv3
    refine ⟨ρ s, fun u huv ↦ ?_, ?_⟩
    · unfold slotVal
      split_ifs with hu3
      · refine hoff s _ hsj (missCoord_insertNth_true_ne j u.1 hu3) fun h ↦ huv ?_
        exact Subtype.ext (missCoord_insertNth_true_inj j u.1 v.1 hu3 hv3 h)
      · exact hdir s hsj u.1 hu3
    · unfold slotVal
      rw [ite_eq_left hv3]
      exact hdiag s hsj
  · set S := Finset.univ.erase j
    set m : PoleSrc := some (Fin.insertNth j true v.1)
    set τ : Fin 5 → MvPolynomial PoleSrc K := fun s ↦ J.xiS (ρ s) s
    have hτ : ∀ s ∈ S, τ s ≠ 0 := fun s hs ↦ hdiag s (Finset.ne_of_mem_erase hs)
    have hPi : ∏ s ∈ S, τ s ≠ 0 := Finset.prod_ne_zero_iff.2 hτ
    refine ⟨(∏ s ∈ S, τ s) • pderiv m - ∑ s ∈ S,
      (J.xiS (pderiv m) s * ∏ s' ∈ S.erase s, τ s') • ρ s, fun u huv ↦ ?_, ?_⟩
    · unfold slotVal
      split_ifs with hu3
      · set s' := missCoord (Fin.insertNth j true u.1)
        have hs' : s' ∈ S := Finset.mem_erase.2 ⟨missCoord_insertNth_true_ne j u.1 hu3,
          Finset.mem_univ _⟩
        rw [J.xiS_sub, J.xiS_smul, J.xiS_sum, Finset.sum_eq_single s'
          (fun s _ hss ↦ by rw [J.xiS_smul, hoff s s' (Finset.ne_of_mem_erase ‹s ∈ S›)
            (Finset.ne_of_mem_erase hs') (Ne.symm hss), mul_zero]) (fun h ↦ absurd hs' h),
          J.xiS_smul, ← Finset.mul_prod_erase S τ hs']
        ring
      · rw [Derivation.sub_apply, Derivation.smul_apply, derivation_sum_apply]
        rw [Finset.sum_eq_zero fun s hs ↦ by
          rw [Derivation.smul_apply, hdir s (Finset.ne_of_mem_erase hs) u.1 hu3, smul_zero]]
        rw [pderiv_X, Pi.single_apply, ite_eq_right, smul_zero, sub_zero]
        intro h
        apply huv
        apply Subtype.ext
        have := Option.some_injective _ h
        funext k
        have hk := congrFun this (j.succAbove k)
        simpa using hk
    · unfold slotVal
      rw [ite_eq_right hv3, Derivation.sub_apply, Derivation.smul_apply, derivation_sum_apply,
        Finset.sum_eq_zero fun s hs ↦ by
          rw [Derivation.smul_apply, hdir s (Finset.ne_of_mem_erase hs) v.1 hv3, smul_zero]]
      rw [pderiv_X, Pi.single_apply, ite_eq_left rfl, smul_eq_mul, mul_one, sub_zero]
      exact hPi

/-- **Dominance of face `j ≠ 0` from the edge pivots `e_{js}` (`s ≠ 0, j`) and the `t`-pivot for
`Θ_0`.** -/
theorem faceDom_of_edgePivots [CharZero K] (hα : J.α ≠ 0) (j : Fin 5) (hj : j ≠ 0)
    (hpiv : ∀ s, s ≠ 0 → s ≠ j → J.xiS (pderiv (some (edge5 j s))) s ≠ 0)
    (ht : J.xiS (pderiv none) 0 ≠ 0) :
    ∀ (n : ℕ) (Ψ : MvPolynomial NonTop4 K), Ψ.IsHomogeneous n → aeval (J.faceP j) Ψ = 0 →
      Ψ = 0 := by
  classical
  set S' := (Finset.univ.erase j).erase 0
  set τ : Fin 5 → MvPolynomial PoleSrc K := fun s ↦ J.xiS (pderiv (some (edge5 j s))) s
  have hmem : ∀ s, s ∈ S' ↔ s ≠ 0 ∧ s ≠ j := by
    intro s; simp [S', and_comm]
  have hoffE : ∀ s s', s ≠ j → s' ≠ j → s' ≠ s →
      J.xiS (pderiv (some (edge5 j s))) s' = 0 := by
    intro s s' hs hs' hss
    refine J.xiS_pderiv_of_true s' ?_
    simp [edge5, hs', hss]
  set ρ0 : SrcDer K := (∏ s ∈ S', τ s) • pderiv none -
    ∑ s ∈ S', (J.xiS (pderiv none) s * ∏ s' ∈ S'.erase s, τ s') • pderiv (some (edge5 j s))
  let ρ : Fin 5 → SrcDer K := fun s ↦ if s = 0 then ρ0 else pderiv (some (edge5 j s))
  have hρ0 : ∀ s', s' ∈ S' → J.xiS ρ0 s' = 0 := by
    intro s' hs'
    rw [J.xiS_sub, J.xiS_smul, J.xiS_sum, Finset.sum_eq_single s'
      (fun s hs hss ↦ by rw [J.xiS_smul, hoffE s s' ((hmem s).1 hs).2 ((hmem s').1 hs').2
        (Ne.symm hss), mul_zero]) (fun h ↦ absurd hs' h), J.xiS_smul,
      ← Finset.mul_prod_erase S' τ hs']
    ring
  refine J.faceDom_of_pivots hα j ρ (fun s hs v hv ↦ ?_) (fun s s' hs hs' hss ↦ ?_)
    (fun s hs ↦ ?_)
  · by_cases h0 : s = 0
    · simp only [ρ, h0, ↓reduceIte, ρ0, Derivation.sub_apply, Derivation.smul_apply,
        derivation_sum_apply, pderiv_X, Pi.single_apply]
      simp [insertNth_true_ne_edge5]
    · simp only [ρ, h0, ↓reduceIte, pderiv_X, Pi.single_apply]
      rw [ite_eq_right]
      intro h
      exact insertNth_true_ne_edge5 j s v (Option.some_injective _ h)
  · by_cases h0 : s = 0
    · simp only [ρ, h0, ↓reduceIte]
      exact hρ0 s' ((hmem s').2 ⟨h0 ▸ hss, hs'⟩)
    · simp only [ρ, h0, ↓reduceIte]
      exact hoffE s s' hs hs' hss
  · by_cases h0 : s = 0
    · simp only [ρ, h0, ↓reduceIte]
      have hz : ∀ s ∈ S', J.xiS (pderiv (some (edge5 j s))) 0 = 0 := by
        intro s hs
        refine J.xiS_pderiv_of_true 0 ?_
        have := (hmem s).1 hs
        simp [edge5, Ne.symm this.1, Ne.symm hj]
      rw [J.xiS_sub, J.xiS_smul, J.xiS_sum, Finset.sum_eq_zero fun s hs ↦ by
        rw [J.xiS_smul, hz s hs, mul_zero], sub_zero]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s hs ↦
        hpiv s ((hmem s).1 hs).1 ((hmem s).1 hs).2) ht
    · simp only [ρ, h0, ↓reduceIte]
      exact hpiv s h0 hs

/-! ### Part D: explicit derivations and the kill bookkeeping -/

/-- The derivation `∑ c_u ∂_u` of an explicit list of pairs `(u, c_u)`. -/
def derivOf (l : List (PoleSrc × MvPolynomial PoleSrc K)) : SrcDer K :=
  (l.map fun p ↦ p.2 • pderiv p.1).sum

theorem derivOf_apply (l : List (PoleSrc × MvPolynomial PoleSrc K)) (P : MvPolynomial PoleSrc K) :
    derivOf l P = (l.map fun p ↦ p.2 * pderiv p.1 P).sum := by
  induction l with
  | nil => simp [derivOf]
  | cons p l ih =>
    simp only [derivOf, List.map_cons, List.sum_cons, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul] at ih ⊢
    rw [ih]

theorem xiS_derivOf (l : List (PoleSrc × MvPolynomial PoleSrc K)) (s : Fin 5) :
    J.xiS (derivOf l) s = (l.map fun p ↦ p.2 * J.xiS (pderiv p.1) s).sum := by
  induction l with
  | nil => simp [derivOf, xiS]
  | cons p l ih =>
    simp only [derivOf, List.map_cons, List.sum_cons] at ih ⊢
    rw [J.xiS_add, J.xiS_smul, ih]

theorem derivOf_X_of_not_mem (l : List (PoleSrc × MvPolynomial PoleSrc K)) (m : PoleSrc)
    (hm : m ∉ l.map Prod.fst) : derivOf l (X m) = 0 := by
  rw [derivOf_apply]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  rw [pderiv_X, Pi.single_apply, ite_eq_right, mul_zero]
  rintro rfl
  exact hm (List.mem_map.2 ⟨p, hp, rfl⟩)

/-- Every slot of face `i` off `Kd ∪ {x₀}` is fixed by `derivOf l`, given the `Θ` identities on
`Z` and a decidable support condition. -/
theorem slotVal_derivOf_eq_zero (l : List (PoleSrc × MvPolynomial PoleSrc K))
    (us : List PoleSrc) (hus : l.map Prod.fst = us) (i : Fin 5) (Kd : List (Vertex 4))
    (x₀ : Vertex 4) (Z : List (Fin 5)) (hZ : ∀ s ∈ Z, J.xiS (derivOf l) s = 0)
    (hcomb : ∀ v : Vertex 4, v ≠ top4V → v ∉ Kd → v ≠ x₀ →
      if Cube.weight v = 3 then missCoord (Fin.insertNth i true v) ∈ Z
      else some (Fin.insertNth i true v) ∉ us) :
    ∀ v : NonTop4, v.1 ∉ Kd → v.1 ≠ x₀ → J.slotVal (derivOf l) i v.1 = 0 := by
  intro v hv hx
  have hc := hcomb v.1 v.2 hv hx
  unfold slotVal
  split_ifs with h3
  · rw [ite_eq_left h3] at hc
    exact hZ _ hc
  · rw [ite_eq_right h3, ← hus] at hc
    exact derivOf_X_of_not_mem l _ hc

end ThetaData

/-! ### Part E: from the killed Wronskians to `FourFaceRatio` -/

theorem killed_cons {H L : MvPolynomial NonTop4 K} {Kd : List (Vertex 4)} {x : NonTop4}
    (hKd : ∀ v : NonTop4, v.1 ∈ Kd → wron H L v = 0) (hx : wron H L x = 0) :
    ∀ v : NonTop4, v.1 ∈ x.1 :: Kd → wron H L v = 0 := by
  intro v hv
  rcases List.mem_cons.1 hv with h | h
  · rw [show v = x from Subtype.ext h]; exact hx
  · exact hKd v h

namespace ThetaData

variable (J : ThetaData K)

/-- **`FourFaceRatio` from the vanishing Wronskians.** If every pair `(H, L)` of homogeneous
polynomials in the non-top slots satisfying the pair identity on faces `1..4` has zero Wronskian in
every direction other than `l₀`, then `FourFaceRatio L a` holds for every nonzero top-free `L`
homogeneous of degree `a`. -/
theorem fourFaceRatio_of_wron [CharZero K] (hα : J.α ≠ 0)
    (hwron : ∀ (H L : MvPolynomial NonTop4 K) (k a : ℕ), H.IsHomogeneous k →
      L.IsHomogeneous a → L ≠ 0 →
      (∀ i ∈ faces4, ∀ j ∈ faces4,
        aeval (J.faceP i) H * aeval (J.faceP j) L = aeval (J.faceP j) H * aeval (J.faceP i) L) →
      ∀ v, v ≠ l0Slot → wron H L v = 0)
    {L : MvPolynomial (Vertex 4) K} {a : ℕ} (hL0 : L ≠ 0) (hLtop : L ∈ supported K nonTop4)
    (hLh : L.IsHomogeneous a) : J.FourFaceRatio L a := by
  intro k N hak hNs hNh hpair
  obtain ⟨H', rfl⟩ := exists_rename_nonTop4 hNs
  obtain ⟨L', rfl⟩ := exists_rename_nonTop4 hLtop
  have hH' : H'.IsHomogeneous k :=
    (IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective).1 hNh
  have hL' : L'.IsHomogeneous a :=
    (IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective).1 hLh
  have hL'0 : L' ≠ 0 := by rintro rfl; exact hL0 (map_zero _)
  have hpair' : ∀ i ∈ faces4, ∀ j ∈ faces4,
      aeval (J.faceP i) H' * aeval (J.faceP j) L' =
        aeval (J.faceP j) H' * aeval (J.faceP i) L' := by
    intro i hi j hj
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_generic (J.denP_ne_zero hα) fun y hy ↦ ?_
    have hev : ∀ (l : Fin 5) (Ψ : MvPolynomial NonTop4 K) (n : ℕ), Ψ.IsHomogeneous n →
        eval (J.face (srcEta y) (y none) l) (rename Subtype.val Ψ) =
          (eval y J.denP)⁻¹ ^ n * eval y (aeval (J.faceP l) Ψ) := by
      intro l Ψ n hΨ
      rw [eval_rename, GlobalO1LevelIdeal.eval_aeval_eq, ← eval_mul_of_isHomogeneous hΨ]
      refine congrArg (fun z ↦ eval z Ψ) (funext fun v ↦ ?_)
      simp only [Function.comp_apply, J.face_eq y hy l v, div_eq_inv_mul]
    have hi0 : i ≠ 0 := by revert hi; decide +revert
    have hj0 : j ≠ 0 := by revert hj; decide +revert
    have hp := hpair i j hi0 hj0 (srcEta y) (y none) ((J.eval_denP_ne_zero_iff y).1 hy)
    rw [hev i H' k hH', hev j L' a hL', hev j H' k hH', hev i L' a hL'] at hp
    have hq : (eval y J.denP)⁻¹ ^ k * (eval y J.denP)⁻¹ ^ a ≠ 0 := by simp [hy]
    simp only [map_sub, map_mul]
    apply mul_left_cancel₀ hq
    linear_combination hp
  obtain ⟨κ, hκ⟩ := eq_C_mul_X_pow_mul_of_wron hH' hL' hak hL'0 l0Slot fun v hv ↦ by
    have := hwron H' L' k a hH' hL' hL'0 hpair' v hv
    unfold wron at this
    linear_combination this
  exact ⟨κ, by rw [hκ, map_mul, map_mul, rename_C, map_pow, rename_X]; rfl⟩

end ThetaData

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace
open IntegrableSystems.BHCC.GlobalO1Branch2W2.FourFace
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Survivors

variable {K : Type*} [Field K]

/-- Source variable `y_a = η_{a}`. -/
abbrev vY (a : Fin 5) : MvPolynomial PoleSrc K := X (some (sing5 a))
/-- Source variable `e_ab = η_{[5] ∖ {a,b}}`. -/
abbrev vE (a b : Fin 5) : MvPolynomial PoleSrc K := X (some (edge5 a b))

theorem zP_singV (s : Fin 5) (q : Fin 4) :
    zP (K := K) s (singV q) = vY (s.succAbove q) := by
  unfold zP
  rw [if_neg (by revert s q; decide)]
  congr 2
  revert s q; decide

theorem zP_lagW3 (s : Fin 5) (q : Fin 4) :
    zP (K := K) s (lagW3 q) = vE s (s.succAbove q) := by
  unfold zP
  rw [if_neg (by revert s q; decide)]
  congr 2
  revert s q; decide

@[simp] theorem sing5_inj_iff (a b : Fin 5) : sing5 a = sing5 b ↔ a = b := by
  revert a b; decide

@[simp] theorem edge5_ne_sing5 (a b c : Fin 5) : edge5 a b ≠ sing5 c := by
  revert a b c; decide

@[simp] theorem sing5_ne_edge5 (a b c : Fin 5) : sing5 c ≠ edge5 a b := by
  revert a b c; decide

@[simp] theorem edge5_eq_edge5_iff (a b c d : Fin 5) :
    edge5 a b = edge5 c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  revert a b c d; decide

@[simp] theorem succAbove_0_0 : (0 : Fin 5).succAbove (0 : Fin 4) = 1 := by decide
@[simp] theorem succAbove_0_1 : (0 : Fin 5).succAbove (1 : Fin 4) = 2 := by decide
@[simp] theorem succAbove_0_2 : (0 : Fin 5).succAbove (2 : Fin 4) = 3 := by decide
@[simp] theorem succAbove_0_3 : (0 : Fin 5).succAbove (3 : Fin 4) = 4 := by decide
@[simp] theorem succAbove_1_0 : (1 : Fin 5).succAbove (0 : Fin 4) = 0 := by decide
@[simp] theorem succAbove_1_1 : (1 : Fin 5).succAbove (1 : Fin 4) = 2 := by decide
@[simp] theorem succAbove_1_2 : (1 : Fin 5).succAbove (2 : Fin 4) = 3 := by decide
@[simp] theorem succAbove_1_3 : (1 : Fin 5).succAbove (3 : Fin 4) = 4 := by decide
@[simp] theorem succAbove_2_0 : (2 : Fin 5).succAbove (0 : Fin 4) = 0 := by decide
@[simp] theorem succAbove_2_1 : (2 : Fin 5).succAbove (1 : Fin 4) = 1 := by decide
@[simp] theorem succAbove_2_2 : (2 : Fin 5).succAbove (2 : Fin 4) = 3 := by decide
@[simp] theorem succAbove_2_3 : (2 : Fin 5).succAbove (3 : Fin 4) = 4 := by decide
@[simp] theorem succAbove_3_0 : (3 : Fin 5).succAbove (0 : Fin 4) = 0 := by decide
@[simp] theorem succAbove_3_1 : (3 : Fin 5).succAbove (1 : Fin 4) = 1 := by decide
@[simp] theorem succAbove_3_2 : (3 : Fin 5).succAbove (2 : Fin 4) = 2 := by decide
@[simp] theorem succAbove_3_3 : (3 : Fin 5).succAbove (3 : Fin 4) = 4 := by decide
@[simp] theorem succAbove_4_0 : (4 : Fin 5).succAbove (0 : Fin 4) = 0 := by decide
@[simp] theorem succAbove_4_1 : (4 : Fin 5).succAbove (1 : Fin 4) = 1 := by decide
@[simp] theorem succAbove_4_2 : (4 : Fin 5).succAbove (2 : Fin 4) = 2 := by decide
@[simp] theorem succAbove_4_3 : (4 : Fin 5).succAbove (3 : Fin 4) = 3 := by decide

/-- **Survivor data with zero `W₂` part.** `π` and `ζ` are supported on `W₁` and `W₃` (coefficient
vectors `p`, `z`) at the middle vertices, and `Dr = α D` for a given polynomial `D`. -/
structure ThetaData.MidData (J : ThetaData K) (p z : Fin 4 → K) (D : MvPolynomial (Vertex 4) K) :
    Prop where
  pi_mid : ∀ v, v ≠ bot4V → v ≠ top4V → J.π v = ∑ q, if v = singV q then p q else 0
  zeta_mid : ∀ v, v ≠ bot4V → v ≠ top4V → J.ζ v = ∑ q, if v = lagW3 q then z q else 0
  drPoly_eq : J.drPoly = C J.α * D

theorem sum_C_zP_congr (c f : Vertex 4 → K) (hc : ∀ v, v ≠ bot4V → v ≠ top4V → c v = f v)
    (s : Fin 5) : ∑ v, C (c v) * zP (K := K) s v = ∑ v, C (f v) * zP s v := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : v = bot4V ∨ v = top4V
  · simp [zP, h]
  · push_neg at h
    rw [hc v h.1 h.2]

theorem sum_C_ind_zP (g : Fin 4 → Vertex 4) (p : Fin 4 → K) (s : Fin 5) :
    ∑ v, C (∑ q, if v = g q then p q else 0) * zP (K := K) s v = ∑ q, C (p q) * zP s (g q) := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [apply_ite C]

namespace ThetaData

variable {J : ThetaData K} {p z : Fin 4 → K} {D : MvPolynomial (Vertex 4) K}

theorem MidData.lpS (h : J.MidData p z D) (s : Fin 5) :
    J.lpS s = ∑ q, C (p q) * vY (s.succAbove q) := by
  rw [ThetaData.lpS, sum_C_zP_congr _ _ h.pi_mid, sum_C_ind_zP]
  simp [zP_singV]

theorem MidData.lzS (h : J.MidData p z D) (s : Fin 5) :
    J.lzS s = ∑ q, C (z q) * vE s (s.succAbove q) := by
  rw [ThetaData.lzS, sum_C_zP_congr _ _ h.zeta_mid, sum_C_ind_zP]
  simp [zP_lagW3]

theorem MidData.drS (h : J.MidData p z D) (s : Fin 5) :
    J.drS s = C J.α * aeval (zP s) D := by
  rw [ThetaData.drS, h.drPoly_eq, map_mul, aeval_C, algebraMap_eq]

theorem MidData.wP (h : J.MidData p z D) (s : Fin 5) :
    J.wP s = C J.α * X none + ∑ q, C (p q) * vY (s.succAbove q) := by
  rw [wP_eq_lpS, h.lpS]

end ThetaData

/-! ### Shapes, explicit points, the kill step -/

/-- The `R1` shape `(X_{s0} − X_{s1})(X_{l2} − X_{l3})`. -/
def shapeR1 : MvPolynomial (Vertex 4) K :=
  (X (singV 0) - X (singV 1)) * (X (lagW3 2) - X (lagW3 3))

/-- The `R2` shape `(X_{s0} − X_{s3})(X_{l1} − X_{l2})`. -/
def shapeR2 : MvPolynomial (Vertex 4) K :=
  (X (singV 0) - X (singV 3)) * (X (lagW3 1) - X (lagW3 2))

/-- The `C3` shape `X_{s1}(X_{l2} − X_{l3}) + X_{s2}(X_{l3} − X_{l1}) + X_{s3}(X_{l1} − X_{l2})`. -/
def shapeC3 : MvPolynomial (Vertex 4) K :=
  X (singV 1) * (X (lagW3 2) - X (lagW3 3)) + X (singV 2) * (X (lagW3 3) - X (lagW3 1)) +
    X (singV 3) * (X (lagW3 1) - X (lagW3 2))

/-- The weight-two vertex `{a, b}` of the 5-cube. -/
def pair5 (a b : Fin 5) : Vertex 5 := fun k ↦ decide (k = a) || decide (k = b)

@[simp] theorem pair5_eq_sing5_iff (a b c : Fin 5) : pair5 a b = sing5 c ↔ a = c ∧ b = c := by
  revert a b c; decide

@[simp] theorem sing5_eq_pair5_iff (a b c : Fin 5) : sing5 c = pair5 a b ↔ a = c ∧ b = c := by
  revert a b c; decide

@[simp] theorem pair5_ne_edge5 (a b c d : Fin 5) : pair5 a b ≠ edge5 c d := by
  revert a b c d; decide

@[simp] theorem edge5_ne_pair5 (a b c d : Fin 5) : edge5 c d ≠ pair5 a b := by
  revert a b c d; decide

@[simp] theorem pair5_eq_pair5_iff (a b c d : Fin 5) :
    pair5 a b = pair5 c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a = b ∧ c = d ∧ a = c) := by
  revert a b c d; decide

theorem vE_swap_1_0 : vE (K := K) 1 0 = vE 0 1 := by
  unfold vE; congr 2; decide
theorem vE_swap_2_0 : vE (K := K) 2 0 = vE 0 2 := by
  unfold vE; congr 2; decide
theorem vE_swap_2_1 : vE (K := K) 2 1 = vE 1 2 := by
  unfold vE; congr 2; decide
theorem vE_swap_3_0 : vE (K := K) 3 0 = vE 0 3 := by
  unfold vE; congr 2; decide
theorem vE_swap_3_1 : vE (K := K) 3 1 = vE 1 3 := by
  unfold vE; congr 2; decide
theorem vE_swap_3_2 : vE (K := K) 3 2 = vE 2 3 := by
  unfold vE; congr 2; decide
theorem vE_swap_4_0 : vE (K := K) 4 0 = vE 0 4 := by
  unfold vE; congr 2; decide
theorem vE_swap_4_1 : vE (K := K) 4 1 = vE 1 4 := by
  unfold vE; congr 2; decide
theorem vE_swap_4_2 : vE (K := K) 4 2 = vE 2 4 := by
  unfold vE; congr 2; decide
theorem vE_swap_4_3 : vE (K := K) 4 3 = vE 3 4 := by
  unfold vE; congr 2; decide

/-- The indicator point of a list of source variables. -/
def ptOf (l : List PoleSrc) : PoleSrc → K := fun m ↦ if m ∈ l then 1 else 0

theorem ne_zero_of_eval_ptOf (l : List PoleSrc) {P : MvPolynomial PoleSrc K}
    (h : eval (ptOf l) P ≠ 0) : P ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])

theorem forall_fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ s, P s := by
  intro s; fin_cases s <;> assumption

theorem forall_fin5_ne_zero {P : Fin 5 → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ s, s ≠ 0 → P s := by
  intro s hs; fin_cases s
  · exact absurd rfl hs
  all_goals assumption

namespace ThetaData

variable (J : ThetaData K)

/-- **One kill step, list form**: from the Wronskians killed on `Kd`, one explicit derivation kills
the Wronskian at `x`. -/
theorem kill_step (hα : J.α ≠ 0) {H L : MvPolynomial NonTop4 K} {n a : ℕ}
    (hH : H.IsHomogeneous n) (hL : L.IsHomogeneous a) {j k : Fin 5}
    (hdomj : ∀ (m : ℕ) (Ψ : MvPolynomial NonTop4 K), Ψ.IsHomogeneous m →
      aeval (J.faceP j) Ψ = 0 → Ψ = 0)
    (hMk : aeval (J.faceP k) L ≠ 0)
    (hpair : aeval (J.faceP j) H * aeval (J.faceP k) L =
      aeval (J.faceP k) H * aeval (J.faceP j) L)
    (l : List (PoleSrc × MvPolynomial PoleSrc K)) (us : List PoleSrc) (hus : l.map Prod.fst = us)
    (Kd : List (Vertex 4)) (x : NonTop4) (Z : List (Fin 5))
    (hKd : ∀ v : NonTop4, v.1 ∈ Kd → wron H L v = 0)
    (hZ : ∀ s ∈ Z, J.xiS (derivOf l) s = 0)
    (hck : ∀ v : Vertex 4, v ≠ top4V → v ∉ Kd → v ≠ top4V →
      if Cube.weight v = 3 then missCoord (Fin.insertNth k true v) ∈ Z
      else some (Fin.insertNth k true v) ∉ us)
    (hcj : ∀ v : Vertex 4, v ≠ top4V → v ∉ Kd → v ≠ x.1 →
      if Cube.weight v = 3 then missCoord (Fin.insertNth j true v) ∈ Z
      else some (Fin.insertNth j true v) ∉ us)
    (hx : J.slotVal (derivOf l) j x.1 ≠ 0) :
    ∀ v : NonTop4, v.1 ∈ x.1 :: Kd → wron H L v = 0 :=
  killed_cons hKd (J.wron_eq_zero_of_slotKill hα hH hL hdomj hMk hpair (derivOf l)
    {v | v.1 ∈ Kd} x hKd
    (fun v hv ↦ J.slotVal_derivOf_eq_zero l us hus k Kd top4V Z hZ hck v hv v.2)
    (fun v hv hvx ↦ J.slotVal_derivOf_eq_zero l us hus j Kd x.1 Z hZ hcj v hv
      fun h ↦ hvx (Subtype.ext h)) hx)

end ThetaData

/-! ### Family `R1` -/

section FamR1

variable {J : ThetaData K} {d p0 p1 z1 : K}

theorem faceDom_R1 [CharZero K] (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0)
    (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) (j : Fin 5) (hj : j ≠ 0) :
    ∀ (n : ℕ) (Ψ : MvPolynomial NonTop4 K), Ψ.IsHomogeneous n →
      aeval (J.faceP j) Ψ = 0 → Ψ = 0 := by
  have ht : J.xiS (pderiv none) 0 ≠ 0 := by
    have e : J.xiS (pderiv none) 0 = (-(C d * (C J.α ^ 2) * (vE 0 3 + (-vE 0 4)) * (vY 1 + (-vY 2)))) := by
      simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
    rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hd) (pow_ne_zero _ (C_ne_zero.2 hα))) (ne_zero_of_eval_ptOf [some (edge5 0 3)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hz, hα]))))
  revert j
  refine forall_fin5_ne_zero ?_ ?_ ?_ ?_
  · refine J.faceDom_of_edgePivots hα 1 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 2))) 2 = (C z1 * (((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1)) ^ 2)) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 3))) 3 = (C z1 * (((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1)) ^ 2)) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 4))) 4 = (C z1 * (((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1)) ^ 2)) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
  · refine J.faceDom_of_edgePivots hα 2 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 1))) 1 = (C z1 * (((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 2)) ^ 2)) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 3))) 3 = (C J.α * C d * (vY 0 + (-vY 1)) * ((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 4))) 4 = (C J.α * C d * (vY 0 + (-vY 1)) * ((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα])))
  · refine J.faceDom_of_edgePivots hα 3 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 1))) 1 = (C J.α * C d * (vY 0 + (-vY 2)) * ((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 2))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 2))) 2 = (C J.α * C d * (vY 0 + (-vY 1)) * ((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα])))
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 4))) 4 = (-(C J.α * C d * (vY 0 + (-vY 1)) * ((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
  · refine J.faceDom_of_edgePivots hα 4 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 1))) 1 = (-(C J.α * C d * (vY 0 + (-vY 2)) * ((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 2)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 2))) 2 = (-(C J.α * C d * (vY 0 + (-vY 1)) * ((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 3))) 3 = (-(C J.α * C d * (vY 0 + (-vY 1)) * ((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ hj; exact absurd rfl hj

theorem survR1_Z1 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (sing5 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X1 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (sing5 3), (1 : MvPolynomial PoleSrc K))]) 3 ![false, false, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (sing5 3), (1 : MvPolynomial PoleSrc K))]) 3 ![false, false, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 3 true ![false, false, false, false] : Vertex 5) = sing5 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR1_Z2 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X2 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, false, true] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, false, true] : Vertex 5) = pair5 1 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR1_Z3 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X3 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, true, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, true, false] : Vertex 5) = pair5 1 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR1_Z4 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 0 1), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X4 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 0 1), (1 : MvPolynomial PoleSrc K))]) 2 ![false, false, true, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 0 1), (1 : MvPolynomial PoleSrc K))]) 2 ![false, false, true, true] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 2 true ![false, false, true, true] : Vertex 5) = edge5 0 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR1_Z5 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X5 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) 1 ![false, true, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) 1 ![false, true, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, true, false, false] : Vertex 5) = pair5 1 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR1_Z6 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X6 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, false, false] : Vertex 5) = pair5 0 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR1_Z7 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (sing5 2), (C z1 * (((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 2)) ^ 2))), (some (edge5 0 2), (C J.α * C d * (vE 0 3 + (-vE 0 4)) * ((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 1))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X7 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (sing5 2), (C z1 * (((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 2)) ^ 2))), (some (edge5 0 2), (C J.α * C d * (vE 0 3 + (-vE 0 4)) * ((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 1))))]) 2 ![true, false, true, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (sing5 2), (C z1 * (((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 2)) ^ 2))), (some (edge5 0 2), (C J.α * C d * (vE 0 3 + (-vE 0 4)) * ((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 1))))]) 2 ![true, false, true, true] = (-(C J.α * C d * C z1 * (((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 2)) ^ 2) * (vE 1 3 + (-vE 1 4)) * ((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 0)))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 2 true ![true, false, true, true]) = 1 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (C_ne_zero.2 hz)) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα])))) (ne_zero_of_eval_ptOf [some (edge5 1 3)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))

theorem survR1_Z8 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0, 2, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 1 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X8 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, true] = (C z1 * (((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1)) ^ 2)) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 1 true ![true, true, false, true]) = 3 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))

theorem survR1_Z9 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X9 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, true] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, false, true] : Vertex 5) = edge5 2 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR1_Z10 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0, 3] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 1 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X10 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, true, false] = (C z1 * (((C J.α * X none) + (C p0 * vY 0) + (C p1 * vY 1)) ^ 2)) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 1 true ![true, true, true, false]) = 4 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))

theorem survR1_Z11 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X11 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, true, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, true, false] : Vertex 5) = edge5 2 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR1_Z12 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X12 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, true, false, false] : Vertex 5) = edge5 3 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR1_Z13 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 2))), (some (edge5 0 3), (C J.α * (vE 0 3 + (-vE 0 4))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X13 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 2))), (some (edge5 0 3), (C J.α * (vE 0 3 + (-vE 0 4))))]) 1 ![false, true, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 2))), (some (edge5 0 3), (C J.α * (vE 0 3 + (-vE 0 4))))]) 1 ![false, true, false, true] = (C J.α * (vE 0 3 + (-vE 0 4))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, true, false, true] : Vertex 5) = edge5 0 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (C_ne_zero.2 hα) (ne_zero_of_eval_ptOf [some (edge5 0 3)] (by simp [ptOf, hd, hz, hα])))

theorem survR1_Z14 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 2))), (some (edge5 0 3), (C J.α * (vE 0 3 + (-vE 0 4))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR1, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR1_X14 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) :
    J.slotVal (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 2))), (some (edge5 0 3), (C J.α * (vE 0 3 + (-vE 0 4))))]) 4 ![false, true, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p1 * vY 2))), (some (edge5 0 3), (C J.α * (vE 0 3 + (-vE 0 4))))]) 4 ![false, true, true, false] = (C J.α * (vE 0 3 + (-vE 0 4))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 4 true ![false, true, true, false] : Vertex 5) = edge5 0 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (C_ne_zero.2 hα) (ne_zero_of_eval_ptOf [some (edge5 0 3)] (by simp [ptOf, hd, hz, hα])))

/-- **P2' (`FourFaceRatio`) on the survivor family `R1`** (`W₂` data zero). -/
theorem fourFaceRatio_survivorR1 [CharZero K] (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z1 ≠ 0)
    (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1))
    {L : MvPolynomial (Vertex 4) K} {a : ℕ} (hL0 : L ≠ 0) (hLtop : L ∈ supported K nonTop4)
    (hLh : L.IsHomogeneous a) : J.FourFaceRatio L a := by
  refine J.fourFaceRatio_of_wron hα (fun H L k a hH hL hL0 hpair ↦ ?_) hL0 hLtop hLh
  have hdom := faceDom_R1 hα hd hz h
  have hM : ∀ k : Fin 5, k ≠ 0 → aeval (J.faceP k) L ≠ 0 := fun k hk h0 ↦
    hL0 (hdom k hk a L hL h0)
  have hpr : ∀ j k : Fin 5, j ≠ 0 → k ≠ 0 → aeval (J.faceP j) H * aeval (J.faceP k) L =
      aeval (J.faceP k) H * aeval (J.faceP j) L := fun j k hj hk ↦
    hpair j ((mem_faces4 j).2 hj) k ((mem_faces4 k).2 hk)
  have k0 : ∀ v : NonTop4, v.1 ∈ ([] : List (Vertex 4)) → wron H L v = 0 := by simp
  have k1 := J.kill_step hα hH hL (hdom 3 (by decide)) (hM 1 (by decide))
    (hpr 3 1 (by decide) (by decide)) _ [some (sing5 3)] rfl [] ⟨![false, false, false, false], by decide⟩ _ k0
    (survR1_Z1 h) (by decide) (by decide) (survR1_X1 hα hd hz h)
  have k2 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 1 4)] rfl [![false, false, false, false]] ⟨![false, false, false, true], by decide⟩ _ k1
    (survR1_Z2 h) (by decide) (by decide) (survR1_X2 hα hd hz h)
  have k3 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 1 3)] rfl [![false, false, false, true], ![false, false, false, false]] ⟨![false, false, true, false], by decide⟩ _ k2
    (survR1_Z3 h) (by decide) (by decide) (survR1_X3 hα hd hz h)
  have k4 := J.kill_step hα hH hL (hdom 2 (by decide)) (hM 1 (by decide))
    (hpr 2 1 (by decide) (by decide)) _ [some (edge5 0 1)] rfl [![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![false, false, true, true], by decide⟩ _ k3
    (survR1_Z4 h) (by decide) (by decide) (survR1_X4 hα hd hz h)
  have k5 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (pair5 1 2)] rfl [![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![false, true, false, false], by decide⟩ _ k4
    (survR1_Z5 h) (by decide) (by decide) (survR1_X5 hα hd hz h)
  have k6 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 0 1)] rfl [![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, false, false, false], by decide⟩ _ k5
    (survR1_Z6 h) (by decide) (by decide) (survR1_X6 hα hd hz h)
  have k7 := J.kill_step hα hH hL (hdom 2 (by decide)) (hM 1 (by decide))
    (hpr 2 1 (by decide) (by decide)) _ [some (sing5 2), some (edge5 0 2)] rfl [![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, false, true, true], by decide⟩ _ k6
    (survR1_Z7 h) (by decide) (by decide) (survR1_X7 hα hd hz h)
  have k8 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (edge5 1 3)] rfl [![true, false, true, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, true, false, true], by decide⟩ _ k7
    (survR1_Z8 h) (by decide) (by decide) (survR1_X8 hα hd hz h)
  have k9 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (edge5 2 3)] rfl [![true, true, false, true], ![true, false, true, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, false, false, true], by decide⟩ _ k8
    (survR1_Z9 h) (by decide) (by decide) (survR1_X9 hα hd hz h)
  have k10 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 4 (by decide))
    (hpr 1 4 (by decide) (by decide)) _ [some (edge5 1 4)] rfl [![true, false, false, true], ![true, true, false, true], ![true, false, true, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, true, true, false], by decide⟩ _ k9
    (survR1_Z10 h) (by decide) (by decide) (survR1_X10 hα hd hz h)
  have k11 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (edge5 2 4)] rfl [![true, true, true, false], ![true, false, false, true], ![true, true, false, true], ![true, false, true, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, false, true, false], by decide⟩ _ k10
    (survR1_Z11 h) (by decide) (by decide) (survR1_X11 hα hd hz h)
  have k12 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (edge5 3 4)] rfl [![true, false, true, false], ![true, true, true, false], ![true, false, false, true], ![true, true, false, true], ![true, false, true, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, true, false, false], by decide⟩ _ k11
    (survR1_Z12 h) (by decide) (by decide) (survR1_X12 hα hd hz h)
  have k13 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [none, some (edge5 0 3)] rfl [![true, true, false, false], ![true, false, true, false], ![true, true, true, false], ![true, false, false, true], ![true, true, false, true], ![true, false, true, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![false, true, false, true], by decide⟩ _ k12
    (survR1_Z13 h) (by decide) (by decide) (survR1_X13 hα hd hz h)
  have k14 := J.kill_step hα hH hL (hdom 4 (by decide)) (hM 1 (by decide))
    (hpr 4 1 (by decide) (by decide)) _ [none, some (edge5 0 3)] rfl [![false, true, false, true], ![true, true, false, false], ![true, false, true, false], ![true, true, true, false], ![true, false, false, true], ![true, true, false, true], ![true, false, true, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![false, true, true, false], by decide⟩ _ k13
    (survR1_Z14 h) (by decide) (by decide) (survR1_X14 hα hd hz h)
  intro v hv
  refine k14 v ?_
  have hall : ∀ w : Vertex 4, w ≠ top4V → w ≠ l0V → w ∈ [![false, true, true, false], ![false, true, false, true], ![true, true, false, false], ![true, false, true, false], ![true, true, true, false], ![true, false, false, true], ![true, true, false, true], ![true, false, true, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] := by decide
  exact hall v.1 v.2 fun h ↦ hv (Subtype.ext h)

end FamR1


/-! ### Family `R2` -/

section FamR2

variable {J : ThetaData K} {d p0 p3 z0 z3 : K}

theorem faceDom_R2 [CharZero K] (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0)
    (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) (j : Fin 5) (hj : j ≠ 0) :
    ∀ (n : ℕ) (Ψ : MvPolynomial NonTop4 K), Ψ.IsHomogeneous n →
      aeval (J.faceP j) Ψ = 0 → Ψ = 0 := by
  have ht : J.xiS (pderiv none) 0 ≠ 0 := by
    have e : J.xiS (pderiv none) 0 = (-(C d * (C J.α ^ 2) * (vE 0 2 + (-vE 0 3)) * (vY 1 + (-vY 4)))) := by
      simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
    rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hd) (pow_ne_zero _ (C_ne_zero.2 hα))) (ne_zero_of_eval_ptOf [some (edge5 0 2)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hz, hα]))))
  revert j
  refine forall_fin5_ne_zero ?_ ?_ ?_ ?_
  · refine J.faceDom_of_edgePivots hα 1 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 2))) 2 = (C J.α * C d * (vY 0 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 3))) 3 = (C J.α * C d * (vY 0 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 4))) 4 = (C J.α * C d * (vY 0 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 3))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα])))
  · refine J.faceDom_of_edgePivots hα 2 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 1))) 1 = (C J.α * C d * (vY 0 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα])))
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 3))) 3 = (-(C J.α * C d * (vY 0 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 4))) 4 = (-(C J.α * C d * (vY 0 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 3)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
  · refine J.faceDom_of_edgePivots hα 3 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 1))) 1 = (-(C J.α * C d * (vY 0 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 2))) 2 = (-(C J.α * C d * (vY 0 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 0)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 4))) 4 = (C z3 * (((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 3)) ^ 2)) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
  · refine J.faceDom_of_edgePivots hα 4 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 1))) 1 = (C z3 * (((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4)) ^ 2)) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 2))) 2 = (C z3 * (((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4)) ^ 2)) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 3))) 3 = (C z3 * (((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4)) ^ 2)) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))
    · intro _ hj; exact absurd rfl hj

theorem survR2_Z1 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (sing5 2), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X1 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (sing5 2), (1 : MvPolynomial PoleSrc K))]) 2 ![false, false, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (sing5 2), (1 : MvPolynomial PoleSrc K))]) 2 ![false, false, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 2 true ![false, false, false, false] : Vertex 5) = sing5 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR2_Z2 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X2 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, false, true] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, false, true] : Vertex 5) = pair5 1 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR2_Z3 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X3 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, true, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, true, false] : Vertex 5) = pair5 1 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR2_Z4 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X4 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) 1 ![false, true, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) 1 ![false, true, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, true, false, false] : Vertex 5) = pair5 1 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR2_Z5 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X5 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, false, false] : Vertex 5) = pair5 0 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR2_Z6 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0, 1, 2, 3] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (sing5 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X6 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (sing5 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (sing5 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, true, false] = (-(C J.α * C d * (vE 1 4 + (-vE 2 4)) * ((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 0)))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 1 true ![true, true, true, false]) = 4 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (edge5 1 4)] (by simp [ptOf, hd, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))

theorem survR2_Z7 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0, 2, 3] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 1 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X7 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 1 4), (1 : MvPolynomial PoleSrc K))]) 4 ![true, false, true, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 1 4), (1 : MvPolynomial PoleSrc K))]) 4 ![true, false, true, true] = (C z3 * (((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4)) ^ 2)) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 4 true ![true, false, true, true]) = 1 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))

theorem survR2_Z8 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0, 3] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X8 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, true, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, true, false] : Vertex 5) = edge5 2 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR2_Z9 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0, 3] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X9 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 4 ![true, true, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 4 ![true, true, false, true] = (C z3 * (((C J.α * X none) + (C p0 * vY 0) + (C p3 * vY 4)) ^ 2)) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 4 true ![true, true, false, true]) = 2 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hz, hα]))))

theorem survR2_Z10 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X10 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, true] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, false, true] : Vertex 5) = edge5 2 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR2_Z11 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X11 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, true, false, false] : Vertex 5) = edge5 3 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survR2_Z12 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p3 * vY 4))), (some (edge5 0 2), (C J.α * (vE 0 2 + (-vE 0 3))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X12 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p3 * vY 4))), (some (edge5 0 2), (C J.α * (vE 0 2 + (-vE 0 3))))]) 1 ![false, false, true, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p3 * vY 4))), (some (edge5 0 2), (C J.α * (vE 0 2 + (-vE 0 3))))]) 1 ![false, false, true, true] = (C J.α * (vE 0 2 + (-vE 0 3))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, true, true] : Vertex 5) = edge5 0 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (C_ne_zero.2 hα) (ne_zero_of_eval_ptOf [some (edge5 0 2)] (by simp [ptOf, hd, hz, hα])))

theorem survR2_Z13 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p3 * vY 4))), (some (edge5 0 2), (C J.α * (vE 0 2 + (-vE 0 3))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X13 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p3 * vY 4))), (some (edge5 0 2), (C J.α * (vE 0 2 + (-vE 0 3))))]) 3 ![false, true, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 1) + (C p3 * vY 4))), (some (edge5 0 2), (C J.α * (vE 0 2 + (-vE 0 3))))]) 3 ![false, true, false, true] = (C J.α * (vE 0 2 + (-vE 0 3))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 3 true ![false, true, false, true] : Vertex 5) = edge5 0 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (C_ne_zero.2 hα) (ne_zero_of_eval_ptOf [some (edge5 0 2)] (by simp [ptOf, hd, hz, hα])))

theorem survR2_Z14 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 0 2), (-(1 : MvPolynomial PoleSrc K))), (some (edge5 0 3), (-(1 : MvPolynomial PoleSrc K)))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeR2, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survR2_X14 (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 0 2), (-(1 : MvPolynomial PoleSrc K))), (some (edge5 0 3), (-(1 : MvPolynomial PoleSrc K)))]) 4 ![false, true, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 0 2), (-(1 : MvPolynomial PoleSrc K))), (some (edge5 0 3), (-(1 : MvPolynomial PoleSrc K)))]) 4 ![false, true, true, false] = (-(1 : MvPolynomial PoleSrc K)) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 4 true ![false, true, true, false] : Vertex 5) = edge5 0 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (neg_ne_zero.2 one_ne_zero)

/-- **P2' (`FourFaceRatio`) on the survivor family `R2`** (`W₂` data zero). -/
theorem fourFaceRatio_survivorR2 [CharZero K] (hα : J.α ≠ 0) (hd : d ≠ 0) (hz : z3 ≠ 0)
    (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2))
    {L : MvPolynomial (Vertex 4) K} {a : ℕ} (hL0 : L ≠ 0) (hLtop : L ∈ supported K nonTop4)
    (hLh : L.IsHomogeneous a) : J.FourFaceRatio L a := by
  refine J.fourFaceRatio_of_wron hα (fun H L k a hH hL hL0 hpair ↦ ?_) hL0 hLtop hLh
  have hdom := faceDom_R2 hα hd hz h
  have hM : ∀ k : Fin 5, k ≠ 0 → aeval (J.faceP k) L ≠ 0 := fun k hk h0 ↦
    hL0 (hdom k hk a L hL h0)
  have hpr : ∀ j k : Fin 5, j ≠ 0 → k ≠ 0 → aeval (J.faceP j) H * aeval (J.faceP k) L =
      aeval (J.faceP k) H * aeval (J.faceP j) L := fun j k hj hk ↦
    hpair j ((mem_faces4 j).2 hj) k ((mem_faces4 k).2 hk)
  have k0 : ∀ v : NonTop4, v.1 ∈ ([] : List (Vertex 4)) → wron H L v = 0 := by simp
  have k1 := J.kill_step hα hH hL (hdom 2 (by decide)) (hM 1 (by decide))
    (hpr 2 1 (by decide) (by decide)) _ [some (sing5 2)] rfl [] ⟨![false, false, false, false], by decide⟩ _ k0
    (survR2_Z1 h) (by decide) (by decide) (survR2_X1 hα hd hz h)
  have k2 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 1 4)] rfl [![false, false, false, false]] ⟨![false, false, false, true], by decide⟩ _ k1
    (survR2_Z2 h) (by decide) (by decide) (survR2_X2 hα hd hz h)
  have k3 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 1 3)] rfl [![false, false, false, true], ![false, false, false, false]] ⟨![false, false, true, false], by decide⟩ _ k2
    (survR2_Z3 h) (by decide) (by decide) (survR2_X3 hα hd hz h)
  have k4 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (pair5 1 2)] rfl [![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![false, true, false, false], by decide⟩ _ k3
    (survR2_Z4 h) (by decide) (by decide) (survR2_X4 hα hd hz h)
  have k5 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 0 1)] rfl [![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, false, false, false], by decide⟩ _ k4
    (survR2_Z5 h) (by decide) (by decide) (survR2_X5 hα hd hz h)
  have k6 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 4 (by decide))
    (hpr 1 4 (by decide) (by decide)) _ [some (sing5 3)] rfl [![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, true, true, false], by decide⟩ _ k5
    (survR2_Z6 h) (by decide) (by decide) (survR2_X6 hα hd hz h)
  have k7 := J.kill_step hα hH hL (hdom 4 (by decide)) (hM 1 (by decide))
    (hpr 4 1 (by decide) (by decide)) _ [some (edge5 1 4)] rfl [![true, true, true, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, false, true, true], by decide⟩ _ k6
    (survR2_Z7 h) (by decide) (by decide) (survR2_X7 hα hd hz h)
  have k8 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (edge5 2 4)] rfl [![true, false, true, true], ![true, true, true, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, false, true, false], by decide⟩ _ k7
    (survR2_Z8 h) (by decide) (by decide) (survR2_X8 hα hd hz h)
  have k9 := J.kill_step hα hH hL (hdom 4 (by decide)) (hM 1 (by decide))
    (hpr 4 1 (by decide) (by decide)) _ [some (edge5 2 4)] rfl [![true, false, true, false], ![true, false, true, true], ![true, true, true, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, true, false, true], by decide⟩ _ k8
    (survR2_Z9 h) (by decide) (by decide) (survR2_X9 hα hd hz h)
  have k10 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (edge5 2 3)] rfl [![true, true, false, true], ![true, false, true, false], ![true, false, true, true], ![true, true, true, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, false, false, true], by decide⟩ _ k9
    (survR2_Z10 h) (by decide) (by decide) (survR2_X10 hα hd hz h)
  have k11 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (edge5 3 4)] rfl [![true, false, false, true], ![true, true, false, true], ![true, false, true, false], ![true, false, true, true], ![true, true, true, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![true, true, false, false], by decide⟩ _ k10
    (survR2_Z11 h) (by decide) (by decide) (survR2_X11 hα hd hz h)
  have k12 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [none, some (edge5 0 2)] rfl [![true, true, false, false], ![true, false, false, true], ![true, true, false, true], ![true, false, true, false], ![true, false, true, true], ![true, true, true, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![false, false, true, true], by decide⟩ _ k11
    (survR2_Z12 h) (by decide) (by decide) (survR2_X12 hα hd hz h)
  have k13 := J.kill_step hα hH hL (hdom 3 (by decide)) (hM 1 (by decide))
    (hpr 3 1 (by decide) (by decide)) _ [none, some (edge5 0 2)] rfl [![false, false, true, true], ![true, true, false, false], ![true, false, false, true], ![true, true, false, true], ![true, false, true, false], ![true, false, true, true], ![true, true, true, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![false, true, false, true], by decide⟩ _ k12
    (survR2_Z13 h) (by decide) (by decide) (survR2_X13 hα hd hz h)
  have k14 := J.kill_step hα hH hL (hdom 4 (by decide)) (hM 1 (by decide))
    (hpr 4 1 (by decide) (by decide)) _ [some (edge5 0 2), some (edge5 0 3)] rfl [![false, true, false, true], ![false, false, true, true], ![true, true, false, false], ![true, false, false, true], ![true, true, false, true], ![true, false, true, false], ![true, false, true, true], ![true, true, true, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] ⟨![false, true, true, false], by decide⟩ _ k13
    (survR2_Z14 h) (by decide) (by decide) (survR2_X14 hα hd hz h)
  intro v hv
  refine k14 v ?_
  have hall : ∀ w : Vertex 4, w ≠ top4V → w ≠ l0V → w ∈ [![false, true, true, false], ![false, true, false, true], ![false, false, true, true], ![true, true, false, false], ![true, false, false, true], ![true, true, false, true], ![true, false, true, false], ![true, false, true, true], ![true, true, true, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]] := by decide
  exact hall v.1 v.2 fun h ↦ hv (Subtype.ext h)

end FamR2


/-! ### Family `C3a` -/

section FamC3a

variable {J : ThetaData K} {d p0 z1 : K}

theorem faceDom_C3a [CharZero K] (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0)
    (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) (j : Fin 5) (hj : j ≠ 0) :
    ∀ (n : ℕ) (Ψ : MvPolynomial NonTop4 K), Ψ.IsHomogeneous n →
      aeval (J.faceP j) Ψ = 0 → Ψ = 0 := by
  have ht : J.xiS (pderiv none) 0 ≠ 0 := by
    have e : J.xiS (pderiv none) 0 = (-(C d * (C J.α ^ 2) * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2))))) := by
      simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
    rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hd) (pow_ne_zero _ (C_ne_zero.2 hα))) (ne_zero_of_eval_ptOf [some (edge5 0 2), some (sing5 3)] (by simp [ptOf, hd, hp, hz, hα]))))
  revert j
  refine forall_fin5_ne_zero ?_ ?_ ?_ ?_
  · refine J.faceDom_of_edgePivots hα 1 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 2))) 2 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 3))) 3 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 2)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 4))) 4 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 2)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
  · refine J.faceDom_of_edgePivots hα 2 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 1))) 1 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 3))) 3 = (C J.α * C d * (vY 1 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 4))) 4 = (C J.α * C d * (vY 1 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
  · refine J.faceDom_of_edgePivots hα 3 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 1))) 1 = (C J.α * C d * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 2))) 2 = (C J.α * C d * (vY 1 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 4))) 4 = (-(C J.α * C d * (vY 1 + (-vY 2)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))))
  · refine J.faceDom_of_edgePivots hα 4 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 1))) 1 = (-(C J.α * C d * (vY 2 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 2))) 2 = (-(C J.α * C d * (vY 1 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 3))) 3 = (-(C J.α * C d * (vY 1 + (-vY 2)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))))
    · intro _ hj; exact absurd rfl hj

theorem survC3a_Z1 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X1 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, false, true] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, false, true] : Vertex 5) = pair5 1 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3a_Z2 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X2 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, true, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, true, false] : Vertex 5) = pair5 1 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3a_Z3 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 0 1), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X3 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 0 1), (1 : MvPolynomial PoleSrc K))]) 2 ![false, false, true, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 0 1), (1 : MvPolynomial PoleSrc K))]) 2 ![false, false, true, true] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 2 true ![false, false, true, true] : Vertex 5) = edge5 0 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3a_Z4 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X4 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) 1 ![false, true, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) 1 ![false, true, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, true, false, false] : Vertex 5) = pair5 1 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3a_Z5 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X5 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, false, false] : Vertex 5) = pair5 0 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3a_Z6 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(none, (C p0 * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1)))), (some (sing5 0), (-(C J.α * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1))))), (some (edge5 0 3), (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X6 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(none, (C p0 * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1)))), (some (sing5 0), (-(C J.α * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1))))), (some (edge5 0 3), (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))))]) 1 ![false, true, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(none, (C p0 * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1)))), (some (sing5 0), (-(C J.α * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1))))), (some (edge5 0 3), (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))))]) 1 ![false, true, false, true] = (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, true, false, true] : Vertex 5) = edge5 0 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hp)) (ne_zero_of_eval_ptOf [some (edge5 0 2), some (sing5 3)] (by simp [ptOf, hd, hp, hz, hα])))

theorem survC3a_Z7 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 0 2), (C J.α * C d * (vY 2 + (-vY 4)))), (some (edge5 0 3), ((C J.α * C d * vY 3) + (-(C J.α * C d * vY 4)) + (-(C J.α * X none * C z1)) + (-(C p0 * vY 1 * C z1))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X7 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 0 2), (C J.α * C d * (vY 2 + (-vY 4)))), (some (edge5 0 3), ((C J.α * C d * vY 3) + (-(C J.α * C d * vY 4)) + (-(C J.α * X none * C z1)) + (-(C p0 * vY 1 * C z1))))]) 4 ![false, true, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 0 2), (C J.α * C d * (vY 2 + (-vY 4)))), (some (edge5 0 3), ((C J.α * C d * vY 3) + (-(C J.α * C d * vY 4)) + (-(C J.α * X none * C z1)) + (-(C p0 * vY 1 * C z1))))]) 4 ![false, true, true, false] = ((C J.α * C d * vY 3) + (-(C J.α * C d * vY 4)) + (-(C J.α * X none * C z1)) + (-(C p0 * vY 1 * C z1))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 4 true ![false, true, true, false] : Vertex 5) = edge5 0 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))

theorem survC3a_Z8 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (sing5 4), ((vY 2 + (-vY 3)) * (vY 4 + (-vY 1)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3))))), (some (edge5 0 4), ((vE 0 3 + (-vE 0 2)) * (vY 1 + (-vY 4)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3))))), (some (edge5 1 2), (C J.α * C d * (vE 1 2 + (-vE 1 3)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 3)))), (some (edge5 2 3), ((vE 1 3 + (-vE 2 3)) * (vY 2 + (-vY 3)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X8 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (sing5 4), ((vY 2 + (-vY 3)) * (vY 4 + (-vY 1)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3))))), (some (edge5 0 4), ((vE 0 3 + (-vE 0 2)) * (vY 1 + (-vY 4)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3))))), (some (edge5 1 2), (C J.α * C d * (vE 1 2 + (-vE 1 3)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 3)))), (some (edge5 2 3), ((vE 1 3 + (-vE 2 3)) * (vY 2 + (-vY 3)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3)))))]) 3 ![true, false, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (sing5 4), ((vY 2 + (-vY 3)) * (vY 4 + (-vY 1)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3))))), (some (edge5 0 4), ((vE 0 3 + (-vE 0 2)) * (vY 1 + (-vY 4)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3))))), (some (edge5 1 2), (C J.α * C d * (vE 1 2 + (-vE 1 3)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 3)))), (some (edge5 2 3), ((vE 1 3 + (-vE 2 3)) * (vY 2 + (-vY 3)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3)))))]) 3 ![true, false, false, true] = (C J.α * C d * (vE 1 2 + (-vE 1 3)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 3))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 3 true ![true, false, false, true] : Vertex 5) = edge5 1 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (edge5 1 2)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hα])))

theorem survC3a_Z9 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 1 2), (C J.α * C d * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)))), (some (edge5 1 3), ((vY 4 + (-vY 1)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3))))), (some (edge5 2 3), ((vY 4 + (-vY 2)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X9 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 1 2), (C J.α * C d * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)))), (some (edge5 1 3), ((vY 4 + (-vY 1)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3))))), (some (edge5 2 3), ((vY 4 + (-vY 2)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3)))))]) 1 ![true, true, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 1 2), (C J.α * C d * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)))), (some (edge5 1 3), ((vY 4 + (-vY 1)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3))))), (some (edge5 2 3), ((vY 4 + (-vY 2)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3)))))]) 1 ![true, true, false, true] = (-(C z1 * (((C J.α * X none) + (C p0 * vY 0)) ^ 2) * (vY 1 + (-vY 4)) * ((C J.α * C d * vY 4) + (C J.α * X none * C z1) + (C p0 * vY 0 * C z1) + (-(C J.α * C d * vY 3))))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 1 true ![true, true, false, true]) = 3 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))))

theorem survC3a_Z10 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X10 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, true, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, true, true] = (C J.α * C d * (vY 1 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 1 true ![true, false, true, true]) = 2 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))

theorem survC3a_Z11 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0, 3] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X11 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 2 ![true, true, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 2 ![true, true, true, false] = (C J.α * C d * (vY 1 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 2 true ![true, true, true, false]) = 4 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))

theorem survC3a_Z12 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X12 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, true, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, true, false] : Vertex 5) = edge5 2 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3a_Z13 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X13 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, true, false, false] : Vertex 5) = edge5 3 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3a_Z14 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(none, (-C p0)), (some (sing5 1), C J.α)]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3a_X14 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(none, (-C p0)), (some (sing5 1), C J.α)]) 1 ![false, false, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(none, (-C p0)), (some (sing5 1), C J.α)]) 1 ![false, false, false, false] = C J.α := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, false, false] : Vertex 5) = sing5 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (C_ne_zero.2 hα)

/-- **P2' (`FourFaceRatio`) on the survivor family `C3a`** (`W₂` data zero). -/
theorem fourFaceRatio_survivorC3a [CharZero K] (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z1 ≠ 0)
    (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3))
    {L : MvPolynomial (Vertex 4) K} {a : ℕ} (hL0 : L ≠ 0) (hLtop : L ∈ supported K nonTop4)
    (hLh : L.IsHomogeneous a) : J.FourFaceRatio L a := by
  refine J.fourFaceRatio_of_wron hα (fun H L k a hH hL hL0 hpair ↦ ?_) hL0 hLtop hLh
  have hdom := faceDom_C3a hα hd hp hz h
  have hM : ∀ k : Fin 5, k ≠ 0 → aeval (J.faceP k) L ≠ 0 := fun k hk h0 ↦
    hL0 (hdom k hk a L hL h0)
  have hpr : ∀ j k : Fin 5, j ≠ 0 → k ≠ 0 → aeval (J.faceP j) H * aeval (J.faceP k) L =
      aeval (J.faceP k) H * aeval (J.faceP j) L := fun j k hj hk ↦
    hpair j ((mem_faces4 j).2 hj) k ((mem_faces4 k).2 hk)
  have k0 : ∀ v : NonTop4, v.1 ∈ ([] : List (Vertex 4)) → wron H L v = 0 := by simp
  have k1 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 1 4)] rfl [] ⟨![false, false, false, true], by decide⟩ _ k0
    (survC3a_Z1 h) (by decide) (by decide) (survC3a_X1 hα hd hp hz h)
  have k2 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 1 3)] rfl [![false, false, false, true]] ⟨![false, false, true, false], by decide⟩ _ k1
    (survC3a_Z2 h) (by decide) (by decide) (survC3a_X2 hα hd hp hz h)
  have k3 := J.kill_step hα hH hL (hdom 2 (by decide)) (hM 1 (by decide))
    (hpr 2 1 (by decide) (by decide)) _ [some (edge5 0 1)] rfl [![false, false, true, false], ![false, false, false, true]] ⟨![false, false, true, true], by decide⟩ _ k2
    (survC3a_Z3 h) (by decide) (by decide) (survC3a_X3 hα hd hp hz h)
  have k4 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (pair5 1 2)] rfl [![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![false, true, false, false], by decide⟩ _ k3
    (survC3a_Z4 h) (by decide) (by decide) (survC3a_X4 hα hd hp hz h)
  have k5 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 0 1)] rfl [![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, false, false], by decide⟩ _ k4
    (survC3a_Z5 h) (by decide) (by decide) (survC3a_X5 hα hd hp hz h)
  have k6 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [none, some (sing5 0), some (edge5 0 3)] rfl [![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![false, true, false, true], by decide⟩ _ k5
    (survC3a_Z6 h) (by decide) (by decide) (survC3a_X6 hα hd hp hz h)
  have k7 := J.kill_step hα hH hL (hdom 4 (by decide)) (hM 1 (by decide))
    (hpr 4 1 (by decide) (by decide)) _ [some (edge5 0 2), some (edge5 0 3)] rfl [![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![false, true, true, false], by decide⟩ _ k6
    (survC3a_Z7 h) (by decide) (by decide) (survC3a_X7 hα hd hp hz h)
  have k8 := J.kill_step hα hH hL (hdom 3 (by decide)) (hM 2 (by decide))
    (hpr 3 2 (by decide) (by decide)) _ [some (sing5 4), some (edge5 0 4), some (edge5 1 2), some (edge5 2 3)] rfl [![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, false, true], by decide⟩ _ k7
    (survC3a_Z8 h) (by decide) (by decide) (survC3a_X8 hα hd hp hz h)
  have k9 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (edge5 1 2), some (edge5 1 3), some (edge5 2 3)] rfl [![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, true, false, true], by decide⟩ _ k8
    (survC3a_Z9 h) (by decide) (by decide) (survC3a_X9 hα hd hp hz h)
  have k10 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (edge5 2 3)] rfl [![true, true, false, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, true, true], by decide⟩ _ k9
    (survC3a_Z10 h) (by decide) (by decide) (survC3a_X10 hα hd hp hz h)
  have k11 := J.kill_step hα hH hL (hdom 2 (by decide)) (hM 4 (by decide))
    (hpr 2 4 (by decide) (by decide)) _ [some (edge5 2 4)] rfl [![true, false, true, true], ![true, true, false, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, true, true, false], by decide⟩ _ k10
    (survC3a_Z11 h) (by decide) (by decide) (survC3a_X11 hα hd hp hz h)
  have k12 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (edge5 2 4)] rfl [![true, true, true, false], ![true, false, true, true], ![true, true, false, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, true, false], by decide⟩ _ k11
    (survC3a_Z12 h) (by decide) (by decide) (survC3a_X12 hα hd hp hz h)
  have k13 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (edge5 3 4)] rfl [![true, false, true, false], ![true, true, true, false], ![true, false, true, true], ![true, true, false, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, true, false, false], by decide⟩ _ k12
    (survC3a_Z13 h) (by decide) (by decide) (survC3a_X13 hα hd hp hz h)
  have k14 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [none, some (sing5 1)] rfl [![true, true, false, false], ![true, false, true, false], ![true, true, true, false], ![true, false, true, true], ![true, true, false, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![false, false, false, false], by decide⟩ _ k13
    (survC3a_Z14 h) (by decide) (by decide) (survC3a_X14 hα hd hp hz h)
  intro v hv
  refine k14 v ?_
  have hall : ∀ w : Vertex 4, w ≠ top4V → w ≠ l0V → w ∈ [![false, false, false, false], ![true, true, false, false], ![true, false, true, false], ![true, true, true, false], ![true, false, true, true], ![true, true, false, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] := by decide
  exact hall v.1 v.2 fun h ↦ hv (Subtype.ext h)

end FamC3a


/-! ### Family `C3b` -/

section FamC3b

variable {J : ThetaData K} {d p0 z0 z3 : K}

theorem faceDom_C3b [CharZero K] (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0)
    (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) (j : Fin 5) (hj : j ≠ 0) :
    ∀ (n : ℕ) (Ψ : MvPolynomial NonTop4 K), Ψ.IsHomogeneous n →
      aeval (J.faceP j) Ψ = 0 → Ψ = 0 := by
  have ht : J.xiS (pderiv none) 0 ≠ 0 := by
    have e : J.xiS (pderiv none) 0 = (-(C d * (C J.α ^ 2) * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2))))) := by
      simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
    rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hd) (pow_ne_zero _ (C_ne_zero.2 hα))) (ne_zero_of_eval_ptOf [some (edge5 0 2), some (sing5 3)] (by simp [ptOf, hd, hp, hz, hz0, hα]))))
  revert j
  refine forall_fin5_ne_zero ?_ ?_ ?_ ?_
  · refine J.faceDom_of_edgePivots hα 1 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 2))) 2 = (-(C J.α * C d * (vY 3 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 3)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 3))) 3 = (-(C J.α * C d * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 4))) 4 = (-(C J.α * C d * (vY 2 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα]))))
  · refine J.faceDom_of_edgePivots hα 2 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 1))) 1 = (-(C J.α * C d * (vY 3 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 3)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα]))))
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 3))) 3 = (C J.α * C d * (vY 1 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 4))) 4 = (C J.α * C d * (vY 1 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))
  · refine J.faceDom_of_edgePivots hα 3 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 1))) 1 = (C J.α * C d * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 2))) 2 = (C J.α * C d * (vY 1 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 4))) 4 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))
  · refine J.faceDom_of_edgePivots hα 4 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 1))) 1 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 2)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 2))) 2 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 3))) 3 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))
    · intro _ hj; exact absurd rfl hj

theorem survC3b_Z1 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X1 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, false, true] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, false, true] : Vertex 5) = pair5 1 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3b_Z2 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X2 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, true, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, true, false] : Vertex 5) = pair5 1 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3b_Z3 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X3 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) 1 ![false, true, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) 1 ![false, true, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, true, false, false] : Vertex 5) = pair5 1 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3b_Z4 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X4 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, false, false] : Vertex 5) = pair5 0 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3b_Z5 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 3))), (some (sing5 0), (C J.α * (vY 0 + (-vY 3)))), (some (sing5 1), (C J.α * (vY 1 + (-vY 3)))), (some (sing5 2), (C J.α * (vY 2 + (-vY 3)))), (some (sing5 4), (-(C J.α * (vY 3 + (-vY 4)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X5 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 3))), (some (sing5 0), (C J.α * (vY 0 + (-vY 3)))), (some (sing5 1), (C J.α * (vY 1 + (-vY 3)))), (some (sing5 2), (C J.α * (vY 2 + (-vY 3)))), (some (sing5 4), (-(C J.α * (vY 3 + (-vY 4)))))]) 1 ![false, false, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(none, ((C J.α * X none) + (C p0 * vY 3))), (some (sing5 0), (C J.α * (vY 0 + (-vY 3)))), (some (sing5 1), (C J.α * (vY 1 + (-vY 3)))), (some (sing5 2), (C J.α * (vY 2 + (-vY 3)))), (some (sing5 4), (-(C J.α * (vY 3 + (-vY 4)))))]) 1 ![false, false, false, false] = (C J.α * (vY 1 + (-vY 3))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, false, false] : Vertex 5) = sing5 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (C_ne_zero.2 hα) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hz0, hα])))

theorem survC3b_Z6 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (sing5 2), ((vE 0 2 + (-vE 0 3)) * (vE 1 4 + (-vE 2 4)) * (vY 1 + (-vY 4)) * (vY 3 + (-vY 4)))), (some (sing5 3), ((vE 0 2 + (-vE 0 3)) * (vE 1 4 + (-vE 3 4)) * (vY 1 + (-vY 4)) * (vY 3 + (-vY 4)))), (some (sing5 4), ((vY 1 + (-vY 4)) * (vY 3 + (-vY 4)) * ((vE 0 2 * vE 1 4) + (vE 0 3 * vE 2 4) + (vE 0 4 * vE 3 4) + (-(vE 0 2 * vE 3 4)) + (-(vE 0 3 * vE 1 4)) + (-(vE 0 4 * vE 2 4))))), (some (edge5 1 2), ((vE 3 4 + (-vE 2 4)) * (vY 1 + (-vY 4)) * ((vE 0 2 * vE 1 3) + (vE 0 3 * vE 1 4) + (vE 0 4 * vE 1 2) + (-(vE 0 2 * vE 1 4)) + (-(vE 0 3 * vE 1 2)) + (-(vE 0 4 * vE 1 3))))), (some (edge5 2 3), ((vY 4 + (-vY 3)) * ((vE 0 2 * vE 1 3 * vE 2 4) + (vE 0 2 * vE 1 4 * vE 3 4) + (vE 0 2 * vE 2 3 * vE 3 4) + (vE 0 3 * vE 1 4 * vE 2 3) + (vE 0 3 * vE 2 4 * vE 3 4) + (vE 0 4 * vE 1 3 * vE 3 4) + (vE 0 4 * vE 2 3 * vE 2 4) + (-(vE 0 2 * vE 1 3 * vE 3 4)) + (-(vE 0 2 * vE 1 4 * vE 2 3)) + (-(vE 0 2 * vE 2 4 * vE 3 4)) + (-(vE 0 3 * vE 1 4 * vE 3 4)) + (-(vE 0 3 * vE 2 3 * vE 2 4)) + (-(vE 0 4 * vE 1 3 * vE 2 4)) + (-(vE 0 4 * vE 2 3 * vE 3 4)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X6 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (sing5 2), ((vE 0 2 + (-vE 0 3)) * (vE 1 4 + (-vE 2 4)) * (vY 1 + (-vY 4)) * (vY 3 + (-vY 4)))), (some (sing5 3), ((vE 0 2 + (-vE 0 3)) * (vE 1 4 + (-vE 3 4)) * (vY 1 + (-vY 4)) * (vY 3 + (-vY 4)))), (some (sing5 4), ((vY 1 + (-vY 4)) * (vY 3 + (-vY 4)) * ((vE 0 2 * vE 1 4) + (vE 0 3 * vE 2 4) + (vE 0 4 * vE 3 4) + (-(vE 0 2 * vE 3 4)) + (-(vE 0 3 * vE 1 4)) + (-(vE 0 4 * vE 2 4))))), (some (edge5 1 2), ((vE 3 4 + (-vE 2 4)) * (vY 1 + (-vY 4)) * ((vE 0 2 * vE 1 3) + (vE 0 3 * vE 1 4) + (vE 0 4 * vE 1 2) + (-(vE 0 2 * vE 1 4)) + (-(vE 0 3 * vE 1 2)) + (-(vE 0 4 * vE 1 3))))), (some (edge5 2 3), ((vY 4 + (-vY 3)) * ((vE 0 2 * vE 1 3 * vE 2 4) + (vE 0 2 * vE 1 4 * vE 3 4) + (vE 0 2 * vE 2 3 * vE 3 4) + (vE 0 3 * vE 1 4 * vE 2 3) + (vE 0 3 * vE 2 4 * vE 3 4) + (vE 0 4 * vE 1 3 * vE 3 4) + (vE 0 4 * vE 2 3 * vE 2 4) + (-(vE 0 2 * vE 1 3 * vE 3 4)) + (-(vE 0 2 * vE 1 4 * vE 2 3)) + (-(vE 0 2 * vE 2 4 * vE 3 4)) + (-(vE 0 3 * vE 1 4 * vE 3 4)) + (-(vE 0 3 * vE 2 3 * vE 2 4)) + (-(vE 0 4 * vE 1 3 * vE 2 4)) + (-(vE 0 4 * vE 2 3 * vE 3 4)))))]) 3 ![true, false, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (sing5 2), ((vE 0 2 + (-vE 0 3)) * (vE 1 4 + (-vE 2 4)) * (vY 1 + (-vY 4)) * (vY 3 + (-vY 4)))), (some (sing5 3), ((vE 0 2 + (-vE 0 3)) * (vE 1 4 + (-vE 3 4)) * (vY 1 + (-vY 4)) * (vY 3 + (-vY 4)))), (some (sing5 4), ((vY 1 + (-vY 4)) * (vY 3 + (-vY 4)) * ((vE 0 2 * vE 1 4) + (vE 0 3 * vE 2 4) + (vE 0 4 * vE 3 4) + (-(vE 0 2 * vE 3 4)) + (-(vE 0 3 * vE 1 4)) + (-(vE 0 4 * vE 2 4))))), (some (edge5 1 2), ((vE 3 4 + (-vE 2 4)) * (vY 1 + (-vY 4)) * ((vE 0 2 * vE 1 3) + (vE 0 3 * vE 1 4) + (vE 0 4 * vE 1 2) + (-(vE 0 2 * vE 1 4)) + (-(vE 0 3 * vE 1 2)) + (-(vE 0 4 * vE 1 3))))), (some (edge5 2 3), ((vY 4 + (-vY 3)) * ((vE 0 2 * vE 1 3 * vE 2 4) + (vE 0 2 * vE 1 4 * vE 3 4) + (vE 0 2 * vE 2 3 * vE 3 4) + (vE 0 3 * vE 1 4 * vE 2 3) + (vE 0 3 * vE 2 4 * vE 3 4) + (vE 0 4 * vE 1 3 * vE 3 4) + (vE 0 4 * vE 2 3 * vE 2 4) + (-(vE 0 2 * vE 1 3 * vE 3 4)) + (-(vE 0 2 * vE 1 4 * vE 2 3)) + (-(vE 0 2 * vE 2 4 * vE 3 4)) + (-(vE 0 3 * vE 1 4 * vE 3 4)) + (-(vE 0 3 * vE 2 3 * vE 2 4)) + (-(vE 0 4 * vE 1 3 * vE 2 4)) + (-(vE 0 4 * vE 2 3 * vE 3 4)))))]) 3 ![true, false, false, true] = (-((vE 2 4 + (-vE 3 4)) * (vY 1 + (-vY 4)) * ((vE 0 2 * vE 1 3) + (vE 0 3 * vE 1 4) + (vE 0 4 * vE 1 2) + (-(vE 0 2 * vE 1 4)) + (-(vE 0 3 * vE 1 2)) + (-(vE 0 4 * vE 1 3))))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 3 true ![true, false, false, true] : Vertex 5) = edge5 1 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (ne_zero_of_eval_ptOf [some (edge5 2 4)] (by simp [ptOf, hd, hp, hz, hz0, hα])) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [some (edge5 0 2), some (edge5 1 3)] (by simp [ptOf, hd, hp, hz, hz0, hα]))))

theorem survC3b_Z7 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (sing5 3), ((vE 0 2 + (-vE 0 3)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (sing5 4), ((vE 0 2 + (-vE 0 4)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 1 3), ((vY 1 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))) * ((vE 0 2 * vE 1 3) + (vE 0 3 * vE 1 4) + (vE 0 4 * vE 1 2) + (-(vE 0 2 * vE 1 4)) + (-(vE 0 3 * vE 1 2)) + (-(vE 0 4 * vE 1 3))))), (some (edge5 2 3), ((vY 2 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))) * ((vE 0 2 * vE 2 3) + (vE 0 3 * vE 2 4) + (vE 0 4 * vE 1 2) + (-(vE 0 2 * vE 2 4)) + (-(vE 0 3 * vE 1 2)) + (-(vE 0 4 * vE 2 3))))), (some (edge5 3 4), (-(C J.α * C d * (vE 0 2 + (-vE 0 3)) * (vE 1 4 + (-vE 2 4)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X7 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (sing5 3), ((vE 0 2 + (-vE 0 3)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (sing5 4), ((vE 0 2 + (-vE 0 4)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 1 3), ((vY 1 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))) * ((vE 0 2 * vE 1 3) + (vE 0 3 * vE 1 4) + (vE 0 4 * vE 1 2) + (-(vE 0 2 * vE 1 4)) + (-(vE 0 3 * vE 1 2)) + (-(vE 0 4 * vE 1 3))))), (some (edge5 2 3), ((vY 2 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))) * ((vE 0 2 * vE 2 3) + (vE 0 3 * vE 2 4) + (vE 0 4 * vE 1 2) + (-(vE 0 2 * vE 2 4)) + (-(vE 0 3 * vE 1 2)) + (-(vE 0 4 * vE 2 3))))), (some (edge5 3 4), (-(C J.α * C d * (vE 0 2 + (-vE 0 3)) * (vE 1 4 + (-vE 2 4)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)))))]) 1 ![true, true, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (sing5 3), ((vE 0 2 + (-vE 0 3)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (sing5 4), ((vE 0 2 + (-vE 0 4)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 1 3), ((vY 1 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))) * ((vE 0 2 * vE 1 3) + (vE 0 3 * vE 1 4) + (vE 0 4 * vE 1 2) + (-(vE 0 2 * vE 1 4)) + (-(vE 0 3 * vE 1 2)) + (-(vE 0 4 * vE 1 3))))), (some (edge5 2 3), ((vY 2 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))) * ((vE 0 2 * vE 2 3) + (vE 0 3 * vE 2 4) + (vE 0 4 * vE 1 2) + (-(vE 0 2 * vE 2 4)) + (-(vE 0 3 * vE 1 2)) + (-(vE 0 4 * vE 2 3))))), (some (edge5 3 4), (-(C J.α * C d * (vE 0 2 + (-vE 0 3)) * (vE 1 4 + (-vE 2 4)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)))))]) 1 ![true, true, false, false] = (-(C J.α * C d * (vE 0 2 + (-vE 0 3)) * (vE 1 4 + (-vE 2 4)) * (vY 1 + (-vY 4)) * (vY 2 + (-vY 4)))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, true, false, false] : Vertex 5) = edge5 3 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (edge5 0 2)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [some (edge5 1 4)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hz0, hα]))))

theorem survC3b_Z8 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 1 2), ((vY 1 + (-vY 4)) * (vY 2 + (-vY 4)))), (some (edge5 1 3), ((vY 1 + (-vY 4)) * (vY 3 + (-vY 4)))), (some (edge5 2 3), ((vY 2 + (-vY 4)) * (vY 3 + (-vY 4))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X8 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 1 2), ((vY 1 + (-vY 4)) * (vY 2 + (-vY 4)))), (some (edge5 1 3), ((vY 1 + (-vY 4)) * (vY 3 + (-vY 4)))), (some (edge5 2 3), ((vY 2 + (-vY 4)) * (vY 3 + (-vY 4))))]) 4 ![true, false, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 1 2), ((vY 1 + (-vY 4)) * (vY 2 + (-vY 4)))), (some (edge5 1 3), ((vY 1 + (-vY 4)) * (vY 3 + (-vY 4)))), (some (edge5 2 3), ((vY 2 + (-vY 4)) * (vY 3 + (-vY 4))))]) 4 ![true, false, true, false] = ((vY 1 + (-vY 4)) * (vY 3 + (-vY 4))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 4 true ![true, false, true, false] : Vertex 5) = edge5 1 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hz0, hα])) (ne_zero_of_eval_ptOf [some (sing5 3)] (by simp [ptOf, hd, hp, hz, hz0, hα])))

theorem survC3b_Z9 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 3), ((vY 3 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 2 4), ((vY 4 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 3 4), (C J.α * C d * (vY 1 + (-vY 3)) * (vY 1 + (-vY 4))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X9 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 3), ((vY 3 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 2 4), ((vY 4 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 3 4), (C J.α * C d * (vY 1 + (-vY 3)) * (vY 1 + (-vY 4))))]) 1 ![true, false, true, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 3), ((vY 3 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 2 4), ((vY 4 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 3 4), (C J.α * C d * (vY 1 + (-vY 3)) * (vY 1 + (-vY 4))))]) 1 ![true, false, true, true] = (-(C z3 * (((C J.α * X none) + (C p0 * vY 0)) ^ 2) * (vY 1 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 1 true ![true, false, true, true]) = 2 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα]))))

theorem survC3b_Z10 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(none, (-(C p0 * (vY 3 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1))))), (some (sing5 0), (C J.α * (vY 3 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1)))), (some (edge5 0 2), (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X10 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(none, (-(C p0 * (vY 3 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1))))), (some (sing5 0), (C J.α * (vY 3 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1)))), (some (edge5 0 2), (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))))]) 1 ![false, false, true, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(none, (-(C p0 * (vY 3 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1))))), (some (sing5 0), (C J.α * (vY 3 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1)))), (some (edge5 0 2), (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))))]) 1 ![false, false, true, true] = (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, true, true] : Vertex 5) = edge5 0 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hp)) (ne_zero_of_eval_ptOf [some (edge5 0 2), some (sing5 3)] (by simp [ptOf, hd, hp, hz, hz0, hα])))

theorem survC3b_Z11 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 3), ((vY 3 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 2 4), ((vY 4 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 3 4), (C J.α * C d * (vY 1 + (-vY 3)) * (vY 1 + (-vY 4))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X11 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 3), ((vY 3 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 2 4), ((vY 4 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 3 4), (C J.α * C d * (vY 1 + (-vY 3)) * (vY 1 + (-vY 4))))]) 3 ![true, true, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 3), ((vY 3 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 2 4), ((vY 4 + (-vY 1)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))), (some (edge5 3 4), (C J.α * C d * (vY 1 + (-vY 3)) * (vY 1 + (-vY 4))))]) 3 ![true, true, false, true] = (-(C z3 * (((C J.α * X none) + (C p0 * vY 0)) ^ 2) * (vY 1 + (-vY 4)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1))))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 3 true ![true, true, false, true]) = 2 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα]))))

theorem survC3b_Z12 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 3] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X12 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, true, false] = (C J.α * C d * (vY 1 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 1 true ![true, true, true, false]) = 4 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hz0, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα])))

theorem survC3b_Z13 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 0 1), (C J.α * C d * (vY 2 + (-vY 4)))), (some (edge5 0 3), (-(C z0 * ((C J.α * X none) + (C p0 * vY 1)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X13 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 0 1), (C J.α * C d * (vY 2 + (-vY 4)))), (some (edge5 0 3), (-(C z0 * ((C J.α * X none) + (C p0 * vY 1)))))]) 1 ![false, true, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 0 1), (C J.α * C d * (vY 2 + (-vY 4)))), (some (edge5 0 3), (-(C z0 * ((C J.α * X none) + (C p0 * vY 1)))))]) 1 ![false, true, false, true] = (-(C z0 * ((C J.α * X none) + (C p0 * vY 1)))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, true, false, true] : Vertex 5) = edge5 0 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (C_ne_zero.2 hz0) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hz0, hα]))))

theorem survC3b_Z14 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 0 2), (vY 2 + (-vY 4))), (some (edge5 0 3), (vY 3 + (-vY 4)))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3b_X14 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 0 2), (vY 2 + (-vY 4))), (some (edge5 0 3), (vY 3 + (-vY 4)))]) 4 ![false, true, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 0 2), (vY 2 + (-vY 4))), (some (edge5 0 3), (vY 3 + (-vY 4)))]) 4 ![false, true, true, false] = (vY 3 + (-vY 4)) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 4 true ![false, true, true, false] : Vertex 5) = edge5 0 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (ne_zero_of_eval_ptOf [some (sing5 3)] (by simp [ptOf, hd, hp, hz, hz0, hα]))

/-- **P2' (`FourFaceRatio`) on the survivor family `C3b`** (`W₂` data zero). -/
theorem fourFaceRatio_survivorC3b [CharZero K] (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz0 : z0 ≠ 0) (hz : z3 ≠ 0)
    (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3))
    {L : MvPolynomial (Vertex 4) K} {a : ℕ} (hL0 : L ≠ 0) (hLtop : L ∈ supported K nonTop4)
    (hLh : L.IsHomogeneous a) : J.FourFaceRatio L a := by
  refine J.fourFaceRatio_of_wron hα (fun H L k a hH hL hL0 hpair ↦ ?_) hL0 hLtop hLh
  have hdom := faceDom_C3b hα hd hp hz0 hz h
  have hM : ∀ k : Fin 5, k ≠ 0 → aeval (J.faceP k) L ≠ 0 := fun k hk h0 ↦
    hL0 (hdom k hk a L hL h0)
  have hpr : ∀ j k : Fin 5, j ≠ 0 → k ≠ 0 → aeval (J.faceP j) H * aeval (J.faceP k) L =
      aeval (J.faceP k) H * aeval (J.faceP j) L := fun j k hj hk ↦
    hpair j ((mem_faces4 j).2 hj) k ((mem_faces4 k).2 hk)
  have k0 : ∀ v : NonTop4, v.1 ∈ ([] : List (Vertex 4)) → wron H L v = 0 := by simp
  have k1 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 1 4)] rfl [] ⟨![false, false, false, true], by decide⟩ _ k0
    (survC3b_Z1 h) (by decide) (by decide) (survC3b_X1 hα hd hp hz0 hz h)
  have k2 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 1 3)] rfl [![false, false, false, true]] ⟨![false, false, true, false], by decide⟩ _ k1
    (survC3b_Z2 h) (by decide) (by decide) (survC3b_X2 hα hd hp hz0 hz h)
  have k3 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (pair5 1 2)] rfl [![false, false, true, false], ![false, false, false, true]] ⟨![false, true, false, false], by decide⟩ _ k2
    (survC3b_Z3 h) (by decide) (by decide) (survC3b_X3 hα hd hp hz0 hz h)
  have k4 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 0 1)] rfl [![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, false, false], by decide⟩ _ k3
    (survC3b_Z4 h) (by decide) (by decide) (survC3b_X4 hα hd hp hz0 hz h)
  have k5 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [none, some (sing5 0), some (sing5 1), some (sing5 2), some (sing5 4)] rfl [![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![false, false, false, false], by decide⟩ _ k4
    (survC3b_Z5 h) (by decide) (by decide) (survC3b_X5 hα hd hp hz0 hz h)
  have k6 := J.kill_step hα hH hL (hdom 3 (by decide)) (hM 2 (by decide))
    (hpr 3 2 (by decide) (by decide)) _ [some (sing5 2), some (sing5 3), some (sing5 4), some (edge5 1 2), some (edge5 2 3)] rfl [![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, false, true], by decide⟩ _ k5
    (survC3b_Z6 h) (by decide) (by decide) (survC3b_X6 hα hd hp hz0 hz h)
  have k7 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (sing5 3), some (sing5 4), some (edge5 1 3), some (edge5 2 3), some (edge5 3 4)] rfl [![true, false, false, true], ![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![true, true, false, false], by decide⟩ _ k6
    (survC3b_Z7 h) (by decide) (by decide) (survC3b_X7 hα hd hp hz0 hz h)
  have k8 := J.kill_step hα hH hL (hdom 4 (by decide)) (hM 1 (by decide))
    (hpr 4 1 (by decide) (by decide)) _ [some (edge5 1 2), some (edge5 1 3), some (edge5 2 3)] rfl [![true, true, false, false], ![true, false, false, true], ![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, true, false], by decide⟩ _ k7
    (survC3b_Z8 h) (by decide) (by decide) (survC3b_X8 hα hd hp hz0 hz h)
  have k9 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (edge5 2 3), some (edge5 2 4), some (edge5 3 4)] rfl [![true, false, true, false], ![true, true, false, false], ![true, false, false, true], ![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, true, true], by decide⟩ _ k8
    (survC3b_Z9 h) (by decide) (by decide) (survC3b_X9 hα hd hp hz0 hz h)
  have k10 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [none, some (sing5 0), some (edge5 0 2)] rfl [![true, false, true, true], ![true, false, true, false], ![true, true, false, false], ![true, false, false, true], ![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![false, false, true, true], by decide⟩ _ k9
    (survC3b_Z10 h) (by decide) (by decide) (survC3b_X10 hα hd hp hz0 hz h)
  have k11 := J.kill_step hα hH hL (hdom 3 (by decide)) (hM 1 (by decide))
    (hpr 3 1 (by decide) (by decide)) _ [some (edge5 2 3), some (edge5 2 4), some (edge5 3 4)] rfl [![false, false, true, true], ![true, false, true, true], ![true, false, true, false], ![true, true, false, false], ![true, false, false, true], ![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![true, true, false, true], by decide⟩ _ k10
    (survC3b_Z11 h) (by decide) (by decide) (survC3b_X11 hα hd hp hz0 hz h)
  have k12 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 4 (by decide))
    (hpr 1 4 (by decide) (by decide)) _ [some (edge5 2 4)] rfl [![true, true, false, true], ![false, false, true, true], ![true, false, true, true], ![true, false, true, false], ![true, true, false, false], ![true, false, false, true], ![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![true, true, true, false], by decide⟩ _ k11
    (survC3b_Z12 h) (by decide) (by decide) (survC3b_X12 hα hd hp hz0 hz h)
  have k13 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (edge5 0 1), some (edge5 0 3)] rfl [![true, true, true, false], ![true, true, false, true], ![false, false, true, true], ![true, false, true, true], ![true, false, true, false], ![true, true, false, false], ![true, false, false, true], ![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![false, true, false, true], by decide⟩ _ k12
    (survC3b_Z13 h) (by decide) (by decide) (survC3b_X13 hα hd hp hz0 hz h)
  have k14 := J.kill_step hα hH hL (hdom 4 (by decide)) (hM 1 (by decide))
    (hpr 4 1 (by decide) (by decide)) _ [some (edge5 0 2), some (edge5 0 3)] rfl [![false, true, false, true], ![true, true, true, false], ![true, true, false, true], ![false, false, true, true], ![true, false, true, true], ![true, false, true, false], ![true, true, false, false], ![true, false, false, true], ![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] ⟨![false, true, true, false], by decide⟩ _ k13
    (survC3b_Z14 h) (by decide) (by decide) (survC3b_X14 hα hd hp hz0 hz h)
  intro v hv
  refine k14 v ?_
  have hall : ∀ w : Vertex 4, w ≠ top4V → w ≠ l0V → w ∈ [![false, true, true, false], ![false, true, false, true], ![true, true, true, false], ![true, true, false, true], ![false, false, true, true], ![true, false, true, true], ![true, false, true, false], ![true, true, false, false], ![true, false, false, true], ![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]] := by decide
  exact hall v.1 v.2 fun h ↦ hv (Subtype.ext h)

end FamC3b

/-! ### Family `C3c` -/

section FamC3c

variable {J : ThetaData K} {d p0 z3 : K}

theorem faceDom_C3c [CharZero K] (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0)
    (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) (j : Fin 5) (hj : j ≠ 0) :
    ∀ (n : ℕ) (Ψ : MvPolynomial NonTop4 K), Ψ.IsHomogeneous n →
      aeval (J.faceP j) Ψ = 0 → Ψ = 0 := by
  have ht : J.xiS (pderiv none) 0 ≠ 0 := by
    have e : J.xiS (pderiv none) 0 = (-(C d * (C J.α ^ 2) * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2))))) := by
      simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
    rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hd) (pow_ne_zero _ (C_ne_zero.2 hα))) (ne_zero_of_eval_ptOf [some (edge5 0 2), some (sing5 3)] (by simp [ptOf, hd, hp, hz, hα]))))
  revert j
  refine forall_fin5_ne_zero ?_ ?_ ?_ ?_
  · refine J.faceDom_of_edgePivots hα 1 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 2))) 2 = (-(C J.α * C d * (vY 3 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 3)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 3))) 3 = (-(C J.α * C d * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 1 4))) 4 = (-(C J.α * C d * (vY 2 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))))
  · refine J.faceDom_of_edgePivots hα 2 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 1))) 1 = (-(C J.α * C d * (vY 3 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 3)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))))
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 3))) 3 = (C J.α * C d * (vY 1 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 2 4))) 4 = (C J.α * C d * (vY 1 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
  · refine J.faceDom_of_edgePivots hα 3 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 1))) 1 = (C J.α * C d * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 2))) 2 = (C J.α * C d * (vY 1 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ hj; exact absurd rfl hj
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 3 4))) 4 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
  · refine J.faceDom_of_edgePivots hα 4 (by decide) (forall_fin5 ?_ ?_ ?_ ?_ ?_) ht
    · intro h0; exact absurd rfl h0
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 1))) 1 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 2)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 2))) 2 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ _
      have e : J.xiS (pderiv (some (edge5 4 3))) 3 = (((C J.α * X none) + (C p0 * vY 0)) * ((C J.α * C d * vY 2) + (C J.α * X none * C z3) + (C p0 * vY 0 * C z3) + (-(C J.α * C d * vY 1)))) := by
        simp [ThetaData.xiS_derivOf, ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
      rw [e]; exact (mul_ne_zero (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))
    · intro _ hj; exact absurd rfl hj

theorem survC3c_Z1 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X1 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 4), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, false, true] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, false, true] : Vertex 5) = pair5 1 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3c_Z2 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X2 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![false, false, true, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, true, false] : Vertex 5) = pair5 1 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3c_Z3 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 0 1), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X3 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 0 1), (1 : MvPolynomial PoleSrc K))]) 2 ![false, false, true, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 0 1), (1 : MvPolynomial PoleSrc K))]) 2 ![false, false, true, true] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 2 true ![false, false, true, true] : Vertex 5) = edge5 0 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3c_Z4 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X4 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) 1 ![false, true, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 1 2), (1 : MvPolynomial PoleSrc K))]) 1 ![false, true, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, true, false, false] : Vertex 5) = pair5 1 2 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3c_Z5 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X5 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (pair5 0 1), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, false, false] : Vertex 5) = pair5 0 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3c_Z6 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(none, (C p0 * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1)))), (some (sing5 0), (-(C J.α * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1))))), (some (edge5 0 3), (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X6 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(none, (C p0 * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1)))), (some (sing5 0), (-(C J.α * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1))))), (some (edge5 0 3), (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))))]) 1 ![false, true, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(none, (C p0 * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1)))), (some (sing5 0), (-(C J.α * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 1))))), (some (edge5 0 3), (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))))]) 1 ![false, true, false, true] = (C J.α * C p0 * ((vE 0 2 * vY 4) + (vE 0 3 * vY 2) + (vE 0 4 * vY 3) + (-(vE 0 2 * vY 3)) + (-(vE 0 3 * vY 4)) + (-(vE 0 4 * vY 2)))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, true, false, true] : Vertex 5) = edge5 0 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hp)) (ne_zero_of_eval_ptOf [some (edge5 0 2), some (sing5 3)] (by simp [ptOf, hd, hp, hz, hα])))

theorem survC3c_Z7 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 0 2), (vY 2 + (-vY 4))), (some (edge5 0 3), (vY 3 + (-vY 4)))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X7 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 0 2), (vY 2 + (-vY 4))), (some (edge5 0 3), (vY 3 + (-vY 4)))]) 4 ![false, true, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 0 2), (vY 2 + (-vY 4))), (some (edge5 0 3), (vY 3 + (-vY 4)))]) 4 ![false, true, true, false] = (vY 3 + (-vY 4)) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 4 true ![false, true, true, false] : Vertex 5) = edge5 0 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (ne_zero_of_eval_ptOf [some (sing5 3)] (by simp [ptOf, hd, hp, hz, hα]))

theorem survC3c_Z8 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (sing5 4), ((vY 2 + (-vY 4)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 0 4), (-(C J.α * C d * (vE 0 2 + (-vE 0 3)) * (vY 2 + (-vY 4)) * (vY 3 + (-vY 4))))), (some (edge5 1 2), ((vE 1 2 + (-vE 2 3)) * (vY 2 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 1 3), ((vE 1 3 + (-vE 2 3)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X8 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (sing5 4), ((vY 2 + (-vY 4)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 0 4), (-(C J.α * C d * (vE 0 2 + (-vE 0 3)) * (vY 2 + (-vY 4)) * (vY 3 + (-vY 4))))), (some (edge5 1 2), ((vE 1 2 + (-vE 2 3)) * (vY 2 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 1 3), ((vE 1 3 + (-vE 2 3)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2)))))]) 2 ![true, false, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (sing5 4), ((vY 2 + (-vY 4)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 0 4), (-(C J.α * C d * (vE 0 2 + (-vE 0 3)) * (vY 2 + (-vY 4)) * (vY 3 + (-vY 4))))), (some (edge5 1 2), ((vE 1 2 + (-vE 2 3)) * (vY 2 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 1 3), ((vE 1 3 + (-vE 2 3)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2)))))]) 2 ![true, false, false, true] = ((vE 1 3 + (-vE 2 3)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2)))) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 2 true ![true, false, false, true] : Vertex 5) = edge5 1 3 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (mul_ne_zero (mul_ne_zero (ne_zero_of_eval_ptOf [some (edge5 1 3)] (by simp [ptOf, hd, hp, hz, hα])) (ne_zero_of_eval_ptOf [some (sing5 3)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))

theorem survC3c_Z9 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 2, 3, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (sing5 3), ((vY 2 + (-vY 3)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 0 4), (C J.α * C d * (vE 0 2 + (-vE 0 4)) * (vY 2 + (-vY 3)) * (vY 3 + (-vY 4)))), (some (edge5 1 2), ((vE 2 4 + (-vE 1 2)) * (vY 2 + (-vY 3)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 1 4), ((vE 1 4 + (-vE 2 4)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2)))))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X9 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (sing5 3), ((vY 2 + (-vY 3)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 0 4), (C J.α * C d * (vE 0 2 + (-vE 0 4)) * (vY 2 + (-vY 3)) * (vY 3 + (-vY 4)))), (some (edge5 1 2), ((vE 2 4 + (-vE 1 2)) * (vY 2 + (-vY 3)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 1 4), ((vE 1 4 + (-vE 2 4)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2)))))]) 4 ![true, false, true, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (sing5 3), ((vY 2 + (-vY 3)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 0 4), (C J.α * C d * (vE 0 2 + (-vE 0 4)) * (vY 2 + (-vY 3)) * (vY 3 + (-vY 4)))), (some (edge5 1 2), ((vE 2 4 + (-vE 1 2)) * (vY 2 + (-vY 3)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2))))), (some (edge5 1 4), ((vE 1 4 + (-vE 2 4)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2)))))]) 4 ![true, false, true, true] = (C z3 * (((C J.α * X none) + (C p0 * vY 0)) ^ 2) * (vE 1 4 + (-vE 2 4)) * (vY 3 + (-vY 4)) * ((C J.α * C d * vY 3) + (C J.α * X none * C z3) + (C p0 * vY 1 * C z3) + (-(C J.α * C d * vY 2)))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 4 true ![true, false, true, true]) = 1 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hz) (pow_ne_zero _ (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))) (ne_zero_of_eval_ptOf [some (edge5 1 4)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [some (sing5 3)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))

theorem survC3c_Z10 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 2, 4] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 1 3), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X10 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, true] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 1 3), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, true] = (-(C J.α * C d * (vY 2 + (-vY 4)) * ((C J.α * X none) + (C p0 * vY 0)))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 1 true ![true, true, false, true]) = 3 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 2)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα]))))

theorem survC3c_Z11 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0, 3] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X11 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 2 ![true, true, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 2 ![true, true, true, false] = (C J.α * C d * (vY 1 + (-vY 3)) * ((C J.α * X none) + (C p0 * vY 0))) := by
    rw [ThetaData.slotVal, ite_eq_left (by decide),
      show missCoord (Fin.insertNth 2 true ![true, true, true, false]) = 4 from by decide, ThetaData.xiS_derivOf]
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring
  rw [e]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hα) (C_ne_zero.2 hd)) (ne_zero_of_eval_ptOf [some (sing5 1)] (by simp [ptOf, hd, hp, hz, hα]))) (ne_zero_of_eval_ptOf [none] (by simp [ptOf, hd, hp, hz, hα])))

theorem survC3c_Z12 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X12 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, true, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 2 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, false, true, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, false, true, false] : Vertex 5) = edge5 2 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3c_Z13 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X13 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(some (edge5 3 4), (1 : MvPolynomial PoleSrc K))]) 1 ![true, true, false, false] = (1 : MvPolynomial PoleSrc K) := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![true, true, false, false] : Vertex 5) = edge5 3 4 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact one_ne_zero

theorem survC3c_Z14 (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    ∀ s ∈ ([0] : List (Fin 5)), J.xiS (ThetaData.derivOf [(none, (-C p0)), (some (sing5 1), C J.α)]) s = 0 := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl <;> rw [ThetaData.xiS_derivOf] <;>
    simp [ThetaData.xiS, h.wP, h.lzS, h.drS, shapeC3, Fin.sum_univ_four, zP_singV, zP_lagW3, pderiv_X, Pi.single_apply, algebraMap_eq, vE_swap_1_0, vE_swap_2_0, vE_swap_2_1, vE_swap_3_0, vE_swap_3_1, vE_swap_3_2, vE_swap_4_0, vE_swap_4_1, vE_swap_4_2, vE_swap_4_3] <;> ring

theorem survC3c_X14 (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0) (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)) :
    J.slotVal (ThetaData.derivOf [(none, (-C p0)), (some (sing5 1), C J.α)]) 1 ![false, false, false, false] ≠ 0 := by
  have e : J.slotVal (ThetaData.derivOf [(none, (-C p0)), (some (sing5 1), C J.α)]) 1 ![false, false, false, false] = C J.α := by
    rw [ThetaData.slotVal, ite_eq_right (by decide),
      show (Fin.insertNth 1 true ![false, false, false, false] : Vertex 5) = sing5 1 from by decide,
      ThetaData.derivOf_apply]
    simp [pderiv_X, Pi.single_apply] <;> ring
  rw [e]; exact (C_ne_zero.2 hα)

/-- **P2' (`FourFaceRatio`) on the survivor family `C3c`** (`W₂` data zero). -/
theorem fourFaceRatio_survivorC3c [CharZero K] (hα : J.α ≠ 0) (hd : d ≠ 0) (hp : p0 ≠ 0) (hz : z3 ≠ 0)
    (h : J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3))
    {L : MvPolynomial (Vertex 4) K} {a : ℕ} (hL0 : L ≠ 0) (hLtop : L ∈ supported K nonTop4)
    (hLh : L.IsHomogeneous a) : J.FourFaceRatio L a := by
  refine J.fourFaceRatio_of_wron hα (fun H L k a hH hL hL0 hpair ↦ ?_) hL0 hLtop hLh
  have hdom := faceDom_C3c hα hd hp hz h
  have hM : ∀ k : Fin 5, k ≠ 0 → aeval (J.faceP k) L ≠ 0 := fun k hk h0 ↦
    hL0 (hdom k hk a L hL h0)
  have hpr : ∀ j k : Fin 5, j ≠ 0 → k ≠ 0 → aeval (J.faceP j) H * aeval (J.faceP k) L =
      aeval (J.faceP k) H * aeval (J.faceP j) L := fun j k hj hk ↦
    hpair j ((mem_faces4 j).2 hj) k ((mem_faces4 k).2 hk)
  have k0 : ∀ v : NonTop4, v.1 ∈ ([] : List (Vertex 4)) → wron H L v = 0 := by simp
  have k1 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 1 4)] rfl [] ⟨![false, false, false, true], by decide⟩ _ k0
    (survC3c_Z1 h) (by decide) (by decide) (survC3c_X1 hα hd hp hz h)
  have k2 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 1 3)] rfl [![false, false, false, true]] ⟨![false, false, true, false], by decide⟩ _ k1
    (survC3c_Z2 h) (by decide) (by decide) (survC3c_X2 hα hd hp hz h)
  have k3 := J.kill_step hα hH hL (hdom 2 (by decide)) (hM 1 (by decide))
    (hpr 2 1 (by decide) (by decide)) _ [some (edge5 0 1)] rfl [![false, false, true, false], ![false, false, false, true]] ⟨![false, false, true, true], by decide⟩ _ k2
    (survC3c_Z3 h) (by decide) (by decide) (survC3c_X3 hα hd hp hz h)
  have k4 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (pair5 1 2)] rfl [![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![false, true, false, false], by decide⟩ _ k3
    (survC3c_Z4 h) (by decide) (by decide) (survC3c_X4 hα hd hp hz h)
  have k5 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (pair5 0 1)] rfl [![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, false, false], by decide⟩ _ k4
    (survC3c_Z5 h) (by decide) (by decide) (survC3c_X5 hα hd hp hz h)
  have k6 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [none, some (sing5 0), some (edge5 0 3)] rfl [![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![false, true, false, true], by decide⟩ _ k5
    (survC3c_Z6 h) (by decide) (by decide) (survC3c_X6 hα hd hp hz h)
  have k7 := J.kill_step hα hH hL (hdom 4 (by decide)) (hM 1 (by decide))
    (hpr 4 1 (by decide) (by decide)) _ [some (edge5 0 2), some (edge5 0 3)] rfl [![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![false, true, true, false], by decide⟩ _ k6
    (survC3c_Z7 h) (by decide) (by decide) (survC3c_X7 hα hd hp hz h)
  have k8 := J.kill_step hα hH hL (hdom 2 (by decide)) (hM 1 (by decide))
    (hpr 2 1 (by decide) (by decide)) _ [some (sing5 4), some (edge5 0 4), some (edge5 1 2), some (edge5 1 3)] rfl [![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, false, true], by decide⟩ _ k7
    (survC3c_Z8 h) (by decide) (by decide) (survC3c_X8 hα hd hp hz h)
  have k9 := J.kill_step hα hH hL (hdom 4 (by decide)) (hM 1 (by decide))
    (hpr 4 1 (by decide) (by decide)) _ [some (sing5 3), some (edge5 0 4), some (edge5 1 2), some (edge5 1 4)] rfl [![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, true, true], by decide⟩ _ k8
    (survC3c_Z9 h) (by decide) (by decide) (survC3c_X9 hα hd hp hz h)
  have k10 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (edge5 1 3)] rfl [![true, false, true, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, true, false, true], by decide⟩ _ k9
    (survC3c_Z10 h) (by decide) (by decide) (survC3c_X10 hα hd hp hz h)
  have k11 := J.kill_step hα hH hL (hdom 2 (by decide)) (hM 4 (by decide))
    (hpr 2 4 (by decide) (by decide)) _ [some (edge5 2 4)] rfl [![true, true, false, true], ![true, false, true, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, true, true, false], by decide⟩ _ k10
    (survC3c_Z11 h) (by decide) (by decide) (survC3c_X11 hα hd hp hz h)
  have k12 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [some (edge5 2 4)] rfl [![true, true, true, false], ![true, true, false, true], ![true, false, true, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, false, true, false], by decide⟩ _ k11
    (survC3c_Z12 h) (by decide) (by decide) (survC3c_X12 hα hd hp hz h)
  have k13 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 3 (by decide))
    (hpr 1 3 (by decide) (by decide)) _ [some (edge5 3 4)] rfl [![true, false, true, false], ![true, true, true, false], ![true, true, false, true], ![true, false, true, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![true, true, false, false], by decide⟩ _ k12
    (survC3c_Z13 h) (by decide) (by decide) (survC3c_X13 hα hd hp hz h)
  have k14 := J.kill_step hα hH hL (hdom 1 (by decide)) (hM 2 (by decide))
    (hpr 1 2 (by decide) (by decide)) _ [none, some (sing5 1)] rfl [![true, true, false, false], ![true, false, true, false], ![true, true, true, false], ![true, true, false, true], ![true, false, true, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] ⟨![false, false, false, false], by decide⟩ _ k13
    (survC3c_Z14 h) (by decide) (by decide) (survC3c_X14 hα hd hp hz h)
  intro v hv
  refine k14 v ?_
  have hall : ∀ w : Vertex 4, w ≠ top4V → w ≠ l0V → w ∈ [![false, false, false, false], ![true, true, false, false], ![true, false, true, false], ![true, true, true, false], ![true, true, false, true], ![true, false, true, true], ![true, false, false, true], ![false, true, true, false], ![false, true, false, true], ![true, false, false, false], ![false, true, false, false], ![false, false, true, true], ![false, false, true, false], ![false, false, false, true]] := by decide
  exact hall v.1 v.2 fun h ↦ hv (Subtype.ext h)

end FamC3c


/-! ### O-S1: the extra first integral and its face expressions -/

section Integrals

variable {J : ThetaData K} {p z : Fin 4 → K} {D : MvPolynomial (Vertex 4) K}

/-- The source point with `η` and `t`. -/
def srcPt (η : Vertex 5 → K) (t : K) : PoleSrc → K := fun m ↦ Option.elim m t η

theorem srcEta_srcPt (η : Vertex 5 → K) (t : K) : srcEta (srcPt η t) = η := rfl

theorem ThetaData.MidData.linFormT_pi (h : J.MidData p z D) (η : Vertex 5 → K) (s : Fin 5) :
    linFormT J.π (midDir η s) = ∑ q, p q * η (sing5 (s.succAbove q)) := by
  have := congrArg (eval (srcPt η 0)) (h.lpS s)
  simpa [ThetaData.lpS, eval_zP, srcEta_srcPt, linFormT, srcPt] using this

theorem ThetaData.MidData.linFormT_zeta (h : J.MidData p z D) (η : Vertex 5 → K) (s : Fin 5) :
    linFormT J.ζ (midDir η s) = ∑ q, z q * η (edge5 s (s.succAbove q)) := by
  have := congrArg (eval (srcPt η 0)) (h.lzS s)
  simpa [ThetaData.lzS, eval_zP, srcEta_srcPt, linFormT, srcPt] using this

theorem ThetaData.MidData.w_eq (h : J.MidData p z D) (η : Vertex 5 → K) (t : K) (s : Fin 5) :
    J.w η t s = J.α * t + ∑ q, p q * η (sing5 (s.succAbove q)) := by
  rw [ThetaData.w, h.linFormT_pi]

/-- **`Θ_s` on survivor data**: `Θ_s = −ℓζ(z_s)/α − D(z_s)/w_s`. -/
theorem ThetaData.MidData.theta_eq (h : J.MidData p z D) (hα : J.α ≠ 0) (η : Vertex 5 → K)
    (t : K) (s : Fin 5) (hw : J.w η t s ≠ 0) :
    J.theta η t s = -(∑ q, z q * η (edge5 s (s.succAbove q))) / J.α -
      eval (midDir η s) D / J.w η t s := by
  have hR := J.eval_drPoly (midDir η s)
  rw [h.drPoly_eq, map_mul, eval_C] at hR
  have key : -(t * linFormT J.ζ (midDir η s) + eval (midDir η s) J.R2) =
      -linFormT J.ζ (midDir η s) / J.α * J.w η t s - eval (midDir η s) D := by
    rw [ThetaData.w]
    field_simp
    first | linear_combination hR | linear_combination -hR
  rw [ThetaData.theta, key, sub_div, mul_div_cancel_right₀ _ hw, h.linFormT_zeta, neg_div]

theorem face_eq_eta (J : ThetaData K) (η : Vertex 5 → K) (t : K) (i : Fin 5) (v : Vertex 4)
    (h3 : Cube.weight v ≠ 3) (htop : v ≠ top4V) : J.face η t i v = η (Fin.insertNth i true v) := by
  simp [ThetaData.face, h3, htop]

theorem face_eq_theta (J : ThetaData K) (η : Vertex 5 → K) (t : K) (i : Fin 5) (v : Vertex 4)
    (h3 : Cube.weight v = 3) :
    J.face η t i v = J.theta η t (missCoord (Fin.insertNth i true v)) := by
  simp [ThetaData.face, h3]

theorem midDir_singV (η : Vertex 5 → K) (s : Fin 5) (q : Fin 4) :
    midDir η s (singV q) = η (sing5 (s.succAbove q)) := by
  unfold midDir
  rw [if_neg (by revert s q; decide)]
  congr 1
  revert s q; decide

theorem midDir_lagW3 (η : Vertex 5 → K) (s : Fin 5) (q : Fin 4) :
    midDir η s (lagW3 q) = η (edge5 s (s.succAbove q)) := by
  unfold midDir
  rw [if_neg (by revert s q; decide)]
  congr 1
  revert s q; decide

theorem edge5_swap_1_0 : edge5 1 0 = edge5 0 1 := by decide
theorem edge5_swap_2_0 : edge5 2 0 = edge5 0 2 := by decide
theorem edge5_swap_2_1 : edge5 2 1 = edge5 1 2 := by decide
theorem edge5_swap_3_0 : edge5 3 0 = edge5 0 3 := by decide
theorem edge5_swap_3_1 : edge5 3 1 = edge5 1 3 := by decide
theorem edge5_swap_3_2 : edge5 3 2 = edge5 2 3 := by decide
theorem edge5_swap_4_0 : edge5 4 0 = edge5 0 4 := by decide
theorem edge5_swap_4_1 : edge5 4 1 = edge5 1 4 := by decide
theorem edge5_swap_4_2 : edge5 4 2 = edge5 2 4 := by decide
theorem edge5_swap_4_3 : edge5 4 3 = edge5 3 4 := by decide

end Integrals

section IntR1

variable {J : ThetaData K} {d p0 p1 z1 : K}

/-- **O-S1, family `R1`, face 1**: `I = I_1(F_1)`. -/
theorem integral_face_R1_1 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t) (hI : η (edge5 2 4) - η (edge5 3 4) ≠ 0) (hIi : (J.face η t 1 ![true, false, true, false] + (-J.face η t 1 ![true, true, false, false])) ≠ 0) :
    (η (edge5 2 3) - η (edge5 3 4)) / (η (edge5 2 4) - η (edge5 3 4)) = ((J.face η t 1 ![true, false, false, true] + (-J.face η t 1 ![true, true, false, false])) / (J.face η t 1 ![true, false, true, false] + (-J.face η t 1 ![true, true, false, false]))) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  rw [eq_div_iff hIi]
  simp only [face_eq_eta J η t 1 ![true, false, false, true] (by decide) (by decide), show (Fin.insertNth 1 true ![true, false, false, true] : Vertex 5) = edge5 2 3 from by decide,
    face_eq_eta J η t 1 ![true, false, true, false] (by decide) (by decide), show (Fin.insertNth 1 true ![true, false, true, false] : Vertex 5) = edge5 2 4 from by decide,
    face_eq_eta J η t 1 ![true, true, false, false] (by decide) (by decide), show (Fin.insertNth 1 true ![true, true, false, false] : Vertex 5) = edge5 3 4 from by decide] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeR1, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `R1`, face 2**: `I = I_2(F_2)`. -/
theorem integral_face_R1_2 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t) (hI : η (edge5 2 4) - η (edge5 3 4) ≠ 0) (hIi : ((J.face η t 2 ![true, false, true, false] * z1) + (J.face η t 2 ![true, true, true, false] * J.α)) ≠ 0) :
    (η (edge5 2 3) - η (edge5 3 4)) / (η (edge5 2 4) - η (edge5 3 4)) = (((J.face η t 2 ![true, false, false, true] * z1) + (J.face η t 2 ![true, true, false, true] * J.α)) / ((J.face η t 2 ![true, false, true, false] * z1) + (J.face η t 2 ![true, true, true, false] * J.α))) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  rw [eq_div_iff hIi]
  simp only [face_eq_eta J η t 2 ![true, false, false, true] (by decide) (by decide), show (Fin.insertNth 2 true ![true, false, false, true] : Vertex 5) = edge5 1 3 from by decide,
    face_eq_eta J η t 2 ![true, false, true, false] (by decide) (by decide), show (Fin.insertNth 2 true ![true, false, true, false] : Vertex 5) = edge5 1 4 from by decide,
    face_eq_theta J η t 2 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 2 true ![true, true, false, true]) = (3 : Fin 5) from by decide,
    face_eq_theta J η t 2 ![true, true, true, false] (by decide), show missCoord (Fin.insertNth 2 true ![true, true, true, false]) = (4 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 3 (hw 3), h.theta_eq hα η t 4 (hw 4)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeR1, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `R1`, face 3**: `I = I_3(F_3)`. -/
theorem integral_face_R1_3 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t) (hI : η (edge5 2 4) - η (edge5 3 4) ≠ 0) (hIi : ((J.face η t 3 ![true, false, true, false] * z1) + (J.face η t 3 ![true, true, true, false] * J.α)) ≠ 0) :
    (η (edge5 2 3) - η (edge5 3 4)) / (η (edge5 2 4) - η (edge5 3 4)) = (((J.face η t 3 ![true, false, false, true] * z1) + (J.face η t 3 ![true, false, true, false] * z1) + (J.face η t 3 ![true, true, false, true] * J.α) + (J.face η t 3 ![true, true, true, false] * J.α)) / ((J.face η t 3 ![true, false, true, false] * z1) + (J.face η t 3 ![true, true, true, false] * J.α))) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  rw [eq_div_iff hIi]
  simp only [face_eq_eta J η t 3 ![true, false, false, true] (by decide) (by decide), show (Fin.insertNth 3 true ![true, false, false, true] : Vertex 5) = edge5 1 2 from by decide,
    face_eq_eta J η t 3 ![true, false, true, false] (by decide) (by decide), show (Fin.insertNth 3 true ![true, false, true, false] : Vertex 5) = edge5 1 4 from by decide,
    face_eq_theta J η t 3 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 3 true ![true, true, false, true]) = (2 : Fin 5) from by decide,
    face_eq_theta J η t 3 ![true, true, true, false] (by decide), show missCoord (Fin.insertNth 3 true ![true, true, true, false]) = (4 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 2 (hw 2), h.theta_eq hα η t 4 (hw 4)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeR1, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `R1`, face 4**: `I = I_4(F_4)`. -/
theorem integral_face_R1_4 (h : J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t) (hI : η (edge5 2 4) - η (edge5 3 4) ≠ 0) (hIi : ((J.face η t 4 ![true, false, false, true] * z1) + (J.face η t 4 ![true, true, false, true] * J.α) + (-(J.face η t 4 ![true, false, true, false] * z1)) + (-(J.face η t 4 ![true, true, true, false] * J.α))) ≠ 0) :
    (η (edge5 2 3) - η (edge5 3 4)) / (η (edge5 2 4) - η (edge5 3 4)) = (((-(J.face η t 4 ![true, false, true, false] * z1)) + (-(J.face η t 4 ![true, true, true, false] * J.α))) / ((J.face η t 4 ![true, false, false, true] * z1) + (J.face η t 4 ![true, true, false, true] * J.α) + (-(J.face η t 4 ![true, false, true, false] * z1)) + (-(J.face η t 4 ![true, true, true, false] * J.α)))) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  rw [eq_div_iff hIi]
  simp only [face_eq_eta J η t 4 ![true, false, false, true] (by decide) (by decide), show (Fin.insertNth 4 true ![true, false, false, true] : Vertex 5) = edge5 1 2 from by decide,
    face_eq_eta J η t 4 ![true, false, true, false] (by decide) (by decide), show (Fin.insertNth 4 true ![true, false, true, false] : Vertex 5) = edge5 1 3 from by decide,
    face_eq_theta J η t 4 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 4 true ![true, true, false, true]) = (2 : Fin 5) from by decide,
    face_eq_theta J η t 4 ![true, true, true, false] (by decide), show missCoord (Fin.insertNth 4 true ![true, true, true, false]) = (3 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 2 (hw 2), h.theta_eq hα η t 3 (hw 3)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeR1, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

end IntR1


section IntR2

variable {J : ThetaData K} {d p0 p3 z0 z3 : K}

/-- **O-S1, family `R2`, face 1**: `I = I_1(F_1)`. -/
theorem integral_face_R2_1 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t) (hI : η (edge5 1 3) - η (edge5 2 3) ≠ 0) (hIi : ((J.face η t 1 ![false, true, false, true] * z0) + (J.face η t 1 ![true, true, false, false] * z3) + (J.face η t 1 ![true, true, false, true] * J.α)) ≠ 0) :
    (η (edge5 1 2) - η (edge5 1 3)) / (η (edge5 1 3) - η (edge5 2 3)) = (((J.face η t 1 ![false, false, true, true] * z0) + (J.face η t 1 ![true, false, true, false] * z3) + (J.face η t 1 ![true, false, true, true] * J.α) + (-(J.face η t 1 ![false, true, false, true] * z0)) + (-(J.face η t 1 ![true, true, false, false] * z3)) + (-(J.face η t 1 ![true, true, false, true] * J.α))) / ((J.face η t 1 ![false, true, false, true] * z0) + (J.face η t 1 ![true, true, false, false] * z3) + (J.face η t 1 ![true, true, false, true] * J.α))) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  rw [eq_div_iff hIi]
  simp only [face_eq_eta J η t 1 ![false, false, true, true] (by decide) (by decide), show (Fin.insertNth 1 true ![false, false, true, true] : Vertex 5) = edge5 0 2 from by decide,
    face_eq_eta J η t 1 ![false, true, false, true] (by decide) (by decide), show (Fin.insertNth 1 true ![false, true, false, true] : Vertex 5) = edge5 0 3 from by decide,
    face_eq_eta J η t 1 ![true, false, true, false] (by decide) (by decide), show (Fin.insertNth 1 true ![true, false, true, false] : Vertex 5) = edge5 2 4 from by decide,
    face_eq_theta J η t 1 ![true, false, true, true] (by decide), show missCoord (Fin.insertNth 1 true ![true, false, true, true]) = (2 : Fin 5) from by decide,
    face_eq_eta J η t 1 ![true, true, false, false] (by decide) (by decide), show (Fin.insertNth 1 true ![true, true, false, false] : Vertex 5) = edge5 3 4 from by decide,
    face_eq_theta J η t 1 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 1 true ![true, true, false, true]) = (3 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 2 (hw 2), h.theta_eq hα η t 3 (hw 3)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeR2, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `R2`, face 2**: `I = I_2(F_2)`. -/
theorem integral_face_R2_2 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t) (hI : η (edge5 1 3) - η (edge5 2 3) ≠ 0) (hIi : ((J.face η t 2 ![false, true, false, true] * z0) + (J.face η t 2 ![true, true, false, false] * z3) + (J.face η t 2 ![true, true, false, true] * J.α)) ≠ 0) :
    (η (edge5 1 2) - η (edge5 1 3)) / (η (edge5 1 3) - η (edge5 2 3)) = (((J.face η t 2 ![false, false, true, true] * z0) + (J.face η t 2 ![true, false, true, false] * z3) + (J.face η t 2 ![true, false, true, true] * J.α)) / ((J.face η t 2 ![false, true, false, true] * z0) + (J.face η t 2 ![true, true, false, false] * z3) + (J.face η t 2 ![true, true, false, true] * J.α))) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  rw [eq_div_iff hIi]
  simp only [face_eq_eta J η t 2 ![false, false, true, true] (by decide) (by decide), show (Fin.insertNth 2 true ![false, false, true, true] : Vertex 5) = edge5 0 1 from by decide,
    face_eq_eta J η t 2 ![false, true, false, true] (by decide) (by decide), show (Fin.insertNth 2 true ![false, true, false, true] : Vertex 5) = edge5 0 3 from by decide,
    face_eq_eta J η t 2 ![true, false, true, false] (by decide) (by decide), show (Fin.insertNth 2 true ![true, false, true, false] : Vertex 5) = edge5 1 4 from by decide,
    face_eq_theta J η t 2 ![true, false, true, true] (by decide), show missCoord (Fin.insertNth 2 true ![true, false, true, true]) = (1 : Fin 5) from by decide,
    face_eq_eta J η t 2 ![true, true, false, false] (by decide) (by decide), show (Fin.insertNth 2 true ![true, true, false, false] : Vertex 5) = edge5 3 4 from by decide,
    face_eq_theta J η t 2 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 2 true ![true, true, false, true]) = (3 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 1 (hw 1), h.theta_eq hα η t 3 (hw 3)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeR2, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `R2`, face 3**: `I = I_3(F_3)`. -/
theorem integral_face_R2_3 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t) (hI : η (edge5 1 3) - η (edge5 2 3) ≠ 0) (hIi : ((J.face η t 3 ![false, false, true, true] * z0) + (J.face η t 3 ![true, false, true, false] * z3) + (J.face η t 3 ![true, false, true, true] * J.α) + (-(J.face η t 3 ![false, true, false, true] * z0)) + (-(J.face η t 3 ![true, true, false, false] * z3)) + (-(J.face η t 3 ![true, true, false, true] * J.α))) ≠ 0) :
    (η (edge5 1 2) - η (edge5 1 3)) / (η (edge5 1 3) - η (edge5 2 3)) = (((-(J.face η t 3 ![false, false, true, true] * z0)) + (-(J.face η t 3 ![true, false, true, false] * z3)) + (-(J.face η t 3 ![true, false, true, true] * J.α))) / ((J.face η t 3 ![false, false, true, true] * z0) + (J.face η t 3 ![true, false, true, false] * z3) + (J.face η t 3 ![true, false, true, true] * J.α) + (-(J.face η t 3 ![false, true, false, true] * z0)) + (-(J.face η t 3 ![true, true, false, false] * z3)) + (-(J.face η t 3 ![true, true, false, true] * J.α)))) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  rw [eq_div_iff hIi]
  simp only [face_eq_eta J η t 3 ![false, false, true, true] (by decide) (by decide), show (Fin.insertNth 3 true ![false, false, true, true] : Vertex 5) = edge5 0 1 from by decide,
    face_eq_eta J η t 3 ![false, true, false, true] (by decide) (by decide), show (Fin.insertNth 3 true ![false, true, false, true] : Vertex 5) = edge5 0 2 from by decide,
    face_eq_eta J η t 3 ![true, false, true, false] (by decide) (by decide), show (Fin.insertNth 3 true ![true, false, true, false] : Vertex 5) = edge5 1 4 from by decide,
    face_eq_theta J η t 3 ![true, false, true, true] (by decide), show missCoord (Fin.insertNth 3 true ![true, false, true, true]) = (1 : Fin 5) from by decide,
    face_eq_eta J η t 3 ![true, true, false, false] (by decide) (by decide), show (Fin.insertNth 3 true ![true, true, false, false] : Vertex 5) = edge5 2 4 from by decide,
    face_eq_theta J η t 3 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 3 true ![true, true, false, true]) = (2 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 1 (hw 1), h.theta_eq hα η t 2 (hw 2)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeR2, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `R2`, face 4**: `I = I_4(F_4)`. -/
theorem integral_face_R2_4 (h : J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t) (hI : η (edge5 1 3) - η (edge5 2 3) ≠ 0) (hIi : (J.face η t 4 ![true, false, true, false] + (-J.face η t 4 ![true, true, false, false])) ≠ 0) :
    (η (edge5 1 2) - η (edge5 1 3)) / (η (edge5 1 3) - η (edge5 2 3)) = ((J.face η t 4 ![true, false, false, true] + (-J.face η t 4 ![true, false, true, false])) / (J.face η t 4 ![true, false, true, false] + (-J.face η t 4 ![true, true, false, false]))) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  rw [eq_div_iff hIi]
  simp only [face_eq_eta J η t 4 ![true, false, false, true] (by decide) (by decide), show (Fin.insertNth 4 true ![true, false, false, true] : Vertex 5) = edge5 1 2 from by decide,
    face_eq_eta J η t 4 ![true, false, true, false] (by decide) (by decide), show (Fin.insertNth 4 true ![true, false, true, false] : Vertex 5) = edge5 1 3 from by decide,
    face_eq_eta J η t 4 ![true, true, false, false] (by decide) (by decide), show (Fin.insertNth 4 true ![true, true, false, false] : Vertex 5) = edge5 2 3 from by decide] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeR2, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

end IntR2


section IntC3a

variable {J : ThetaData K} {d p0 z1 : K}

/-- **O-S1, family `C3a`, face 1**: `I = I_1(F_1)`. -/
theorem integral_face_C3a_1 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t)  :
    J.theta η t 2 = J.face η t 1 ![true, false, true, true] := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  simp only [face_eq_theta J η t 1 ![true, false, true, true] (by decide), show missCoord (Fin.insertNth 1 true ![true, false, true, true]) = (2 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 2 (hw 2)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeC3, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `C3a`, face 2**: `I = I_2(F_2)`. -/
theorem integral_face_C3a_2 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t)  :
    J.theta η t 2 = (((J.face η t 2 ![true, false, false, true] * z1) + (J.face η t 2 ![true, false, true, true] * J.α) + (J.face η t 2 ![true, true, false, true] * J.α) + (-(J.face η t 2 ![true, false, true, false] * z1)) + (-(J.face η t 2 ![true, true, true, false] * J.α))) / J.α) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  simp only [face_eq_eta J η t 2 ![true, false, false, true] (by decide) (by decide), show (Fin.insertNth 2 true ![true, false, false, true] : Vertex 5) = edge5 1 3 from by decide,
    face_eq_eta J η t 2 ![true, false, true, false] (by decide) (by decide), show (Fin.insertNth 2 true ![true, false, true, false] : Vertex 5) = edge5 1 4 from by decide,
    face_eq_theta J η t 2 ![true, false, true, true] (by decide), show missCoord (Fin.insertNth 2 true ![true, false, true, true]) = (1 : Fin 5) from by decide,
    face_eq_theta J η t 2 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 2 true ![true, true, false, true]) = (3 : Fin 5) from by decide,
    face_eq_theta J η t 2 ![true, true, true, false] (by decide), show missCoord (Fin.insertNth 2 true ![true, true, true, false]) = (4 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 1 (hw 1), h.theta_eq hα η t 2 (hw 2), h.theta_eq hα η t 3 (hw 3), h.theta_eq hα η t 4 (hw 4)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeC3, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `C3a`, face 3**: `I = I_3(F_3)`. -/
theorem integral_face_C3a_3 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t)  :
    J.theta η t 2 = J.face η t 3 ![true, true, false, true] := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  simp only [face_eq_theta J η t 3 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 3 true ![true, true, false, true]) = (2 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 2 (hw 2)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeC3, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `C3a`, face 4**: `I = I_4(F_4)`. -/
theorem integral_face_C3a_4 (h : J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t)  :
    J.theta η t 2 = J.face η t 4 ![true, true, false, true] := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  simp only [face_eq_theta J η t 4 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 4 true ![true, true, false, true]) = (2 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 2 (hw 2)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeC3, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

end IntC3a


section IntC3b

variable {J : ThetaData K} {d p0 z0 z3 : K}

/-- **O-S1, family `C3b`, face 1**: `I = I_1(F_1)`. -/
theorem integral_face_C3b_1 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t)  :
    J.theta η t 3 + z0 / J.α * η (edge5 0 3) = (((J.face η t 1 ![false, true, false, true] * z0) + (J.face η t 1 ![true, true, false, true] * J.α)) / J.α) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  simp only [face_eq_eta J η t 1 ![false, true, false, true] (by decide) (by decide), show (Fin.insertNth 1 true ![false, true, false, true] : Vertex 5) = edge5 0 3 from by decide,
    face_eq_theta J η t 1 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 1 true ![true, true, false, true]) = (3 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 3 (hw 3)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeC3, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `C3b`, face 2**: `I = I_2(F_2)`. -/
theorem integral_face_C3b_2 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t)  :
    J.theta η t 3 + z0 / J.α * η (edge5 0 3) = (((J.face η t 2 ![false, true, false, true] * z0) + (J.face η t 2 ![true, true, false, true] * J.α)) / J.α) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  simp only [face_eq_eta J η t 2 ![false, true, false, true] (by decide) (by decide), show (Fin.insertNth 2 true ![false, true, false, true] : Vertex 5) = edge5 0 3 from by decide,
    face_eq_theta J η t 2 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 2 true ![true, true, false, true]) = (3 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 3 (hw 3)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeC3, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `C3b`, face 3**: `I = I_3(F_3)`. -/
theorem integral_face_C3b_3 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t)  :
    J.theta η t 3 + z0 / J.α * η (edge5 0 3) = (((J.face η t 3 ![false, true, false, true] * z0) + (J.face η t 3 ![false, true, true, false] * z0) + (J.face η t 3 ![true, true, false, false] * z3) + (J.face η t 3 ![true, true, false, true] * J.α) + (J.face η t 3 ![true, true, true, false] * J.α) + (-(J.face η t 3 ![false, false, true, true] * z0)) + (-(J.face η t 3 ![true, false, true, false] * z3)) + (-(J.face η t 3 ![true, false, true, true] * J.α))) / J.α) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  simp only [face_eq_eta J η t 3 ![false, false, true, true] (by decide) (by decide), show (Fin.insertNth 3 true ![false, false, true, true] : Vertex 5) = edge5 0 1 from by decide,
    face_eq_eta J η t 3 ![false, true, false, true] (by decide) (by decide), show (Fin.insertNth 3 true ![false, true, false, true] : Vertex 5) = edge5 0 2 from by decide,
    face_eq_eta J η t 3 ![false, true, true, false] (by decide) (by decide), show (Fin.insertNth 3 true ![false, true, true, false] : Vertex 5) = edge5 0 4 from by decide,
    face_eq_eta J η t 3 ![true, false, true, false] (by decide) (by decide), show (Fin.insertNth 3 true ![true, false, true, false] : Vertex 5) = edge5 1 4 from by decide,
    face_eq_theta J η t 3 ![true, false, true, true] (by decide), show missCoord (Fin.insertNth 3 true ![true, false, true, true]) = (1 : Fin 5) from by decide,
    face_eq_eta J η t 3 ![true, true, false, false] (by decide) (by decide), show (Fin.insertNth 3 true ![true, true, false, false] : Vertex 5) = edge5 2 4 from by decide,
    face_eq_theta J η t 3 ![true, true, false, true] (by decide), show missCoord (Fin.insertNth 3 true ![true, true, false, true]) = (2 : Fin 5) from by decide,
    face_eq_theta J η t 3 ![true, true, true, false] (by decide), show missCoord (Fin.insertNth 3 true ![true, true, true, false]) = (4 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 1 (hw 1), h.theta_eq hα η t 2 (hw 2), h.theta_eq hα η t 3 (hw 3), h.theta_eq hα η t 4 (hw 4)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeC3, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

/-- **O-S1, family `C3b`, face 4**: `I = I_4(F_4)`. -/
theorem integral_face_C3b_4 (h : J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) (hα : J.α ≠ 0) {η : Vertex 5 → K} {t : K}
    (hg : J.Good η t)  :
    J.theta η t 3 + z0 / J.α * η (edge5 0 3) = (((J.face η t 4 ![false, true, true, false] * z0) + (J.face η t 4 ![true, true, true, false] * J.α)) / J.α) := by
  have hw : ∀ s, J.w η t s ≠ 0 := hg
  simp only [face_eq_eta J η t 4 ![false, true, true, false] (by decide) (by decide), show (Fin.insertNth 4 true ![false, true, true, false] : Vertex 5) = edge5 0 3 from by decide,
    face_eq_theta J η t 4 ![true, true, true, false] (by decide), show missCoord (Fin.insertNth 4 true ![true, true, true, false]) = (3 : Fin 5) from by decide] at ⊢
  all_goals simp only [h.theta_eq hα η t 3 (hw 3)] at ⊢
  all_goals have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  all_goals simp only [h.w_eq, shapeC3, Fin.sum_univ_four, Matrix.cons_val, zero_mul, add_zero, zero_add, midDir_singV, midDir_lagW3, map_mul, eval_C, map_sub, map_add, eval_X, edge5_swap_1_0, edge5_swap_2_0, edge5_swap_2_1, edge5_swap_3_0, edge5_swap_3_1, edge5_swap_3_2, edge5_swap_4_0, edge5_swap_4_1, edge5_swap_4_2, edge5_swap_4_3, succAbove_0_0, succAbove_0_1, succAbove_0_2, succAbove_0_3, succAbove_1_0, succAbove_1_1, succAbove_1_2, succAbove_1_3, succAbove_2_0, succAbove_2_1, succAbove_2_2, succAbove_2_3, succAbove_3_0, succAbove_3_1, succAbove_3_2, succAbove_3_3, succAbove_4_0, succAbove_4_1, succAbove_4_2, succAbove_4_3] at hw0 hw1 hw2 hw3 hw4 ⊢
  all_goals field_simp
  all_goals ring

end IntC3b


/-! ### All survivor families -/

/-- **The survivor families of `gUniv = 0` with zero `W₂` data** (R1; R2 with `S = {3}, {0,3}`; C3
with `S = {1}`, `{0,3}`, `{3}`), with the nonvanishing conditions of each family. -/
def ThetaData.Survivor (J : ThetaData K) : Prop :=
  J.α ≠ 0 ∧ ∃ d : K, d ≠ 0 ∧
    ((∃ p0 p1 z1 : K, z1 ≠ 0 ∧ J.MidData ![p0, p1, 0, 0] ![0, z1, 0, 0] (C d * shapeR1)) ∨
     (∃ p0 p3 z0 z3 : K, z3 ≠ 0 ∧ J.MidData ![p0, 0, 0, p3] ![z0, 0, 0, z3] (C d * shapeR2)) ∨
     (∃ p0 z1 : K, p0 ≠ 0 ∧ z1 ≠ 0 ∧ J.MidData ![p0, 0, 0, 0] ![0, z1, 0, 0] (C d * shapeC3)) ∨
     (∃ p0 z0 z3 : K, p0 ≠ 0 ∧ z0 ≠ 0 ∧ z3 ≠ 0 ∧
        J.MidData ![p0, 0, 0, 0] ![z0, 0, 0, z3] (C d * shapeC3)) ∨
     (∃ p0 z3 : K, p0 ≠ 0 ∧ z3 ≠ 0 ∧ J.MidData ![p0, 0, 0, 0] ![0, 0, 0, z3] (C d * shapeC3)))

/-- **P2' on every survivor family.** -/
theorem ThetaData.fourFaceRatio_of_survivor [CharZero K] {J : ThetaData K} (hJ : J.Survivor)
    {L : MvPolynomial (Vertex 4) K} {a : ℕ} (hL0 : L ≠ 0) (hLtop : L ∈ supported K nonTop4)
    (hLh : L.IsHomogeneous a) : J.FourFaceRatio L a := by
  obtain ⟨hα, d, hd, h⟩ := hJ
  rcases h with ⟨p0, p1, z1, hz, h⟩ | ⟨p0, p3, z0, z3, hz, h⟩ | ⟨p0, z1, hp, hz, h⟩ |
    ⟨p0, z0, z3, hp, hz0, hz, h⟩ | ⟨p0, z3, hp, hz, h⟩
  · exact fourFaceRatio_survivorR1 hα hd hz h hL0 hLtop hLh
  · exact fourFaceRatio_survivorR2 hα hd hz h hL0 hLtop hLh
  · exact fourFaceRatio_survivorC3a hα hd hp hz h hL0 hLtop hLh
  · exact fourFaceRatio_survivorC3b hα hd hp hz0 hz h hL0 hLtop hLh
  · exact fourFaceRatio_survivorC3c hα hd hp hz h hL0 hLtop hLh

/-! ### DPV corollaries: the survivor strata of `gUniv = 0` are excluded -/

section DPV

open IntegrableSystems.BHCC.Quadric.OneStep (revDirPoly)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

/-- P2' for the tangent-cone data of a DPV polynomial at `x`, if they satisfy `gUniv ≠ 0` or lie in a
survivor family. -/
theorem fourFaceRatio_of_gUniv_or_survivor [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S T : Finset (Fin 4)} {A2Q A2R : Finset (Vertex 4)}
    (h : DoublePoleVanishData Q) {x : Fin 4 → K}
    (hadm : (thetaDataOf (complementPoly Q) x).AdmissibleCell S T A2Q A2R)
    (hx : (thetaDataOf (complementPoly Q) x).gUniv ≠ 0 ∨ (thetaDataOf (complementPoly Q) x).Survivor)
    {a : ℕ} (ha : IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
      (pderiv top4V (complementPoly Q)) a) :
    (thetaDataOf (complementPoly Q) x).FourFaceRatio
      (homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
        (pderiv top4V (complementPoly Q)))) a := by
  have hL := leadAdmissible_of_isLeadingOrderBT (dpvCandR h).multiAffine ha
  rcases hx with hg | hs
  · exact (thetaDataOf (complementPoly Q) x).fourFaceRatio_of_gUniv_ne_zero hadm.toAdmissibleCore
      hg hL
  · exact ThetaData.fourFaceRatio_of_survivor hs hL.ne_zero hL.top_free hL.homog

/-- **Every DPV cell `S ∋ 1` at `r = 2`**: excluded if at generic `x` the tangent-cone data satisfy
`gUniv ≠ 0` or lie in a survivor family. -/
theorem false_of_dpvR2_gUniv_or_survivor_of_one_mem [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (h1 : 1 ∈ S) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0 ∨
        (thetaDataOf (complementPoly Q) x).Survivor) : False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := exists_generic_thetaDataOf_admissibleCell h hT hr
  obtain ⟨F₂, hF₂, hF₂x⟩ := hg
  refine false_of_dpvR2_thetaFourFaceRatio_of_one_mem h hT h1 hr
    ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx a ha ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  exact fourFaceRatio_of_gUniv_or_survivor h (hF₁x x hx.1) (hF₂x x hx.2) ha

/-- **Every DPV cell `S ∋ 3` at `r = 2`**: excluded if at generic `x` the tangent-cone data satisfy
`gUniv ≠ 0` or lie in a survivor family. -/
theorem false_of_dpvR2_gUniv_or_survivor_of_three_mem [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (h3 : 3 ∈ S) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0 ∨
        (thetaDataOf (complementPoly Q) x).Survivor) : False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := exists_generic_thetaDataOf_admissibleCell h hT hr
  obtain ⟨F₂, hF₂, hF₂x⟩ := hg
  refine false_of_dpvR2_thetaFourFaceRatio_of_three_mem h hT h3 hr
    ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx a ha ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  exact fourFaceRatio_of_gUniv_or_survivor h (hF₁x x hx.1) (hF₂x x hx.2) ha

/-- **DPV cell `{1}` at `r = 2`** (`O1DPVCell1`, face `1`): off `gUniv = 0` or on a survivor
family at generic `x`. -/
theorem false_of_dpvR2_cell1_gUniv_or_survivor [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0 ∨
        (thetaDataOf (complementPoly Q) x).Survivor) : False :=
  false_of_dpvR2_gUniv_or_survivor_of_one_mem h hT (by decide) hr hg

/-- **DPV cell `{0,3}` at `r = 2`** (`O1DPVCell03A0`, face `4`). -/
theorem false_of_dpvR2_cell03A0_gUniv_or_survivor [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0 ∨
        (thetaDataOf (complementPoly Q) x).Survivor) : False :=
  false_of_dpvR2_gUniv_or_survivor_of_three_mem h hT (by decide) hr hg

/-- **DPV cell `{0}` at `r = 2`** (`O1DPVCell0`), through `revDirPoly` (cell `{3}`, face `4`). -/
theorem false_of_dpvR2_cell0_gUniv_or_survivor [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly (revDirPoly Q)) x).gUniv ≠ 0 ∨
        (thetaDataOf (complementPoly (revDirPoly Q)) x).Survivor) : False :=
  false_of_dpvR2_gUniv_or_survivor_of_three_mem (doublePoleVanishData_revDirPoly h)
    (w3SuppEq_revDirPoly hT) (Finset.mem_image.2 ⟨0, by decide, by decide⟩)
    (globalMinOrderBT_dpvCandR_revDirPoly h hr) hg

end DPV






end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
