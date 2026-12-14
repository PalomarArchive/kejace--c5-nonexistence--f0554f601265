/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapChartPoint

/-!
# Triangular N12 inverse algebra over rings of regular functions

The private solves work in any commutative coefficient algebra in which the specified
inverse denominators are units. Inverting the private discriminants then makes the
four lower slopes units. This supplies actual polynomial pullback equations over local
rings, without replacing a local ring by its fraction field.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2 UnitLinks
open Function hiding eval
variable {K R : Type*} [Field K] [Infinite K] [CommRing R] [Algebra K R]

/-- The actual private coefficient pencils over an arbitrary coefficient algebra. -/
def n12PencilOver (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 11) → R)
    (u0 : R) (q : Fin 4) : N12Pencil R where
  a := eval₂ (algebraMap K R) (n12Base w u0 q)
    (pderiv (n12PrivateSlot q) (pderiv top4V Q))
  b := eval₂ (algebraMap K R) (n12Base w u0 q)
    (pderiv (n12PrivateSlot q) (killVarBT top4V Q))
  c := eval₂ (algebraMap K R) (n12Base w u0 q) (pderiv top4V Q)
  d := eval₂ (algebraMap K R) (n12Base w u0 q) (killVarBT top4V Q)

/-- The companion slope expansion is valid over a ring, before any inverses are taken. -/
theorem n12_lower_slope_over {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R) (q : Fin 4) :
    eval₂ (algebraMap K R) (n12Lower (n12Fill w u) (n12Companion q)) (pderiv top4V Q) =
      (n12PencilOver Q w (u 0) q).a * u q + (n12PencilOver Q w (u 0) q).c := by
  rw [n12_lower_fill]
  have hp : (pderiv top4V Q).degreeOf (n12PrivateSlot q) ≤ 1 :=
    (pderiv_degreeOf_le_bt top4V _ Q).trans (hMA _)
  have he := eval₂_affine_update hp (n12Base w (u 0) q) (u q)
  have hz : update (n12Base w (u 0) q) (n12PrivateSlot q) 0 = n12Base w (u 0) q :=
    update_eq_self_iff.mpr (n12_base_private_zero w (u 0) q).symm
  rw [hz] at he
  simpa only [n12PencilOver, mul_comm, add_comm] using he

/-- The companion constant expansion uses the same private variable and coefficients. -/
theorem n12_lower_constant_over {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R) (q : Fin 4) :
    eval₂ (algebraMap K R) (n12Lower (n12Fill w u) (n12Companion q)) (killVarBT top4V Q) =
      (n12PencilOver Q w (u 0) q).b * u q + (n12PencilOver Q w (u 0) q).d := by
  rw [n12_lower_fill]
  have hp : (killVarBT top4V Q).degreeOf (n12PrivateSlot q) ≤ 1 :=
    (GlobalO1Branch2.degreeOf_killVarBT_le top4V _ Q).trans (hMA _)
  have he := eval₂_affine_update hp (n12Base w (u 0) q) (u q)
  have hz : update (n12Base w (u 0) q) (n12PrivateSlot q) 0 = n12Base w (u 0) q :=
    update_eq_self_iff.mpr (n12_base_private_zero w (u 0) q).symm
  rw [hz] at he
  simpa only [n12PencilOver, mul_comm, add_comm] using he

/-- First solve in an arbitrary ring of regular functions. -/
def n12RegularFirst (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 11) → R)
    (z : Fin 4 → R)
    (h0 : IsUnit ((n12PencilOver Q w 0 0).a * z 0 + (n12PencilOver Q w 0 0).b)) : R :=
  regularPivot (n12PencilOver Q w 0 0).a (n12PencilOver Q w 0 0).b
    (n12PencilOver Q w 0 0).c (n12PencilOver Q w 0 0).d (z 0) h0

/-- Successive private solutions, retaining the first solve in the later coefficients. -/
def n12RegularInverse (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 11) → R)
    (z : Fin 4 → R)
    (h0 : IsUnit ((n12PencilOver Q w 0 0).a * z 0 + (n12PencilOver Q w 0 0).b))
    (hden : ∀ q, IsUnit ((n12PencilOver Q w (n12RegularFirst Q w z h0) q).a * z q +
      (n12PencilOver Q w (n12RegularFirst Q w z h0) q).b)) : Fin 4 → R :=
  fun q ↦ if q = 0 then n12RegularFirst Q w z h0 else
    regularPivot (n12PencilOver Q w (n12RegularFirst Q w z h0) q).a
      (n12PencilOver Q w (n12RegularFirst Q w z h0) q).b
      (n12PencilOver Q w (n12RegularFirst Q w z h0) q).c
      (n12PencilOver Q w (n12RegularFirst Q w z h0) q).d (z q) (hden q)

@[simp] theorem n12_regular_inverse_zero (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → R) (z : Fin 4 → R) (h0 hden) :
    n12RegularInverse Q w z h0 hden 0 = n12RegularFirst Q w z h0 := by
  simp [n12RegularInverse]

/-- Uniform expression for each private solution; at zero the coefficient pencils agree. -/
theorem n12_regular_inverse_apply (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → R) (z : Fin 4 → R) (h0 hden) (q : Fin 4) :
    n12RegularInverse Q w z h0 hden q =
      regularPivot (n12PencilOver Q w (n12RegularFirst Q w z h0) q).a
        (n12PencilOver Q w (n12RegularFirst Q w z h0) q).b
        (n12PencilOver Q w (n12RegularFirst Q w z h0) q).c
        (n12PencilOver Q w (n12RegularFirst Q w z h0) q).d (z q) (hden q) := by
  by_cases hq : q = 0
  · subst q
    rfl
  · simp [n12RegularInverse, hq]

/-- Each actual lower-face equation holds after the triangular regular substitution. -/
theorem n12_regular_lower_equation {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → R) (z : Fin 4 → R) (h0 hden) (q : Fin 4) :
    let u := n12RegularInverse Q w z h0 hden
    eval₂ (algebraMap K R) (n12Lower (n12Fill w u) (n12Companion q)) (pderiv top4V Q) *
        z q +
      eval₂ (algebraMap K R) (n12Lower (n12Fill w u) (n12Companion q)) (killVarBT top4V Q) = 0 := by
  dsimp only
  rw [n12_lower_slope_over hMA, n12_lower_constant_over hMA, n12_regular_inverse_zero,
    n12_regular_inverse_apply]
  have he := regularPivot_equation
    (n12PencilOver Q w (n12RegularFirst Q w z h0) q).a
    (n12PencilOver Q w (n12RegularFirst Q w z h0) q).b
    (n12PencilOver Q w (n12RegularFirst Q w z h0) q).c
    (n12PencilOver Q w (n12RegularFirst Q w z h0) q).d (z q) (hden q)
  linear_combination he

/-- The inverse substitution makes all four actual lower slopes units whenever its
private discriminants are units; this applies directly in localized coordinate rings. -/
theorem n12_regular_lower_slope_isUnit {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (w : (Fin 11 ⊕ Fin 11) → R) (z : Fin 4 → R) (h0 hden)
    (hdisc : ∀ q,
      IsUnit ((n12PencilOver Q w (n12RegularFirst Q w z h0) q).b *
          (n12PencilOver Q w (n12RegularFirst Q w z h0) q).c -
        (n12PencilOver Q w (n12RegularFirst Q w z h0) q).a *
          (n12PencilOver Q w (n12RegularFirst Q w z h0) q).d)) (q : Fin 4) :
    let u := n12RegularInverse Q w z h0 hden
    IsUnit (eval₂ (algebraMap K R) (n12Lower (n12Fill w u) (n12Companion q))
      (pderiv top4V Q)) := by
  dsimp only
  rw [n12_lower_slope_over hMA, n12_regular_inverse_zero, n12_regular_inverse_apply]
  exact regularPivot_slope_isUnit _ _ _ _ (z q) (hden q) (hdisc q)

/-- The actual polynomial pullback defined by the alternative filled source tuple. -/
def n12Pull (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R) : InitRing K →ₐ[K] R :=
  (aeval (R := K)) (fun M ↦ n12Fill w u ((v5InitIdx M.val).getD 0))

/-- Pulling back the actual lower coordinate vector gives the alternative lower profile. -/
theorem n12_pull_lowerVec (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R)
    (m : Fin 5) (v : Vertex 4) :
    n12Pull w u (lowerVec4 (0 : InitRing K) m v) =
      n12Lower (n12Fill w u) m v := by
  rw [lowerVec4_zero_code]
  unfold n12Lower
  cases hi : v5InitIdx (Fin.insertNth m false v) with
  | none => simp
  | some col => simp [n12Pull, initialColumn, v5InitIdx_v5Init]

/-- The polynomial lower slope has the same actual ring-valued pullback. -/
theorem n12_pull_lowerA {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R) (m : Fin 5) :
    n12Pull w u (lowerA4 (polyFn Q) m) =
      eval₂ (algebraMap K R) (n12Lower (n12Fill w u) m) (pderiv top4V Q) := by
  rw [lowerA4_eq_aeval hMA]
  change n12Pull w u (eval₂ C _ _) = _
  rw [algHom_eval₂_C]
  simp only [n12_pull_lowerVec]

/-- The polynomial lower constant has the actual ring-valued pullback. -/
theorem n12_pull_lowerB {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R) (m : Fin 5) :
    n12Pull w u (lowerB4 (polyFn Q) m) =
      eval₂ (algebraMap K R) (n12Lower (n12Fill w u) m) (killVarBT top4V Q) := by
  rw [lowerB4_eq_aeval hMA]
  change n12Pull w u (eval₂ C _ _) = _
  rw [algHom_eval₂_C]
  simp only [n12_pull_lowerVec]

/-- Re-express the alternative coordinates as values for the existing face-one chart.
Only the standard fibre and private values change; the target slots retain their values. -/
def n12AsStandard (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R)
    (z : Fin 4 → R) : (Fin 15 ⊕ Fin 11) → R
  | .inl r => if h : r.val < 11 then w (.inl ⟨r.val, h⟩)
    else z ⟨r.val - 11, by omega⟩
  | .inr r => n12Fill w u (chartColumn 1 (.inr (.inr r)))

/-- The standard private triples are all read from the alternative filled tuple. -/
def n12StandardPrivate (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R) : Fin 4 → R :=
  fun q ↦ n12Fill w u (chartColumn 1 (.inr (.inl q)))

/-- Exact equality of the standard and alternative initial polynomial substitutions. -/
theorem n12_pull_eq_standard (w : (Fin 11 ⊕ Fin 11) → R)
    (u : Fin 4 → R) (z : Fin 4 → R) :
    n12Pull (K := K) w u =
      (aeval (R := K)) (chartFill 1 (n12AsStandard w u z) (n12StandardPrivate w u)) := by
  ext M
  have hM : ∃ col : Fin 26, initialColumn col = M := by
    have hh : ∀ M : InitialVertex 4, ∃ col : Fin 26, initialColumn col = M := by decide
    exact hh M
  obtain ⟨col, rfl⟩ := hM
  simp only [n12Pull, aeval_X]
  fin_cases col <;> rfl

/-- The four target lags do not move when coordinates are re-expressed in the standard chart. -/
theorem n12_as_standard_lag (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R)
    (z : Fin 4 → R) (q : Fin 4) :
    n12AsStandard w u z (.inl ⟨q.val + 11, by omega⟩) = z q := by
  simp [n12AsStandard]

/-- The target profile in the clearing identity depends only on the target and lag
coordinates, even though standard fibre values are computed from the alternative tuple. -/
theorem n12_raw_profile_independent (w : (Fin 11 ⊕ Fin 11) → R)
    (u u' : Fin 4 → R) (z : Fin 4 → R) :
    chartRawProfile (n12AsStandard w u z) = chartRawProfile (n12AsStandard w u' z) := by
  funext v
  unfold chartRawProfile
  cases v4LowIdx v <;> rfl

/-- Actual cleared upper-face pullback identities after the triangular regular solves.
The common lower-slope scale is explicit, and the target profile is independent of all
private solutions. -/
theorem n12_regular_upper_clearing {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → R) (z : Fin 4 → R) (h0 hden) :
    let u := n12RegularInverse Q w z h0 hden
    let φ := n12Pull (K := K) w u
    let V := chartRawProfile (n12AsStandard w (0 : Fin 4 → R) z)
    let μ := ∏ m ∈ Finset.univ.erase (1 : Fin 5), φ (lowerA4 (polyFn Q) m)
    φ (hatA Q 1) = μ * (aeval (R := K)) V (pderiv top4V Q) ∧
      φ (hatB Q 1) = μ * (aeval (R := K)) V (killVarBT top4V Q) := by
  dsimp only
  let u := n12RegularInverse Q w z h0 hden
  let W := n12AsStandard w u z
  have heq (q : Fin 4) :
      (aeval (R := K)) (chartFill 1 W (n12StandardPrivate w u))
          (lowerA4 (polyFn Q) ((1 : Fin 5).succAbove q)) *
        W (.inl ⟨q.val + 11, by omega⟩) +
      (aeval (R := K)) (chartFill 1 W (n12StandardPrivate w u))
          (lowerB4 (polyFn Q) ((1 : Fin 5).succAbove q)) = 0 := by
    dsimp only [W]
    rw [← n12_pull_eq_standard w u z, n12_as_standard_lag,
      n12_pull_lowerA hMA, n12_pull_lowerB hMA]
    have hf : (1 : Fin 5).succAbove q = n12Companion q := by fin_cases q <;> rfl
    rw [hf]
    exact n12_regular_lower_equation hMA w z h0 hden q
  have hscale := chartFill_upper_scaled 1 W (n12StandardPrivate w u) heq
  rw [← n12_pull_eq_standard w u z] at hscale
  have he := regular_upper_clearing hMA (n12Pull (K := K) w u) 1 (chartRawProfile W)
    (by simp [chartRawProfile, v4LowIdx_top4V]) hscale
  dsimp only [W] at he
  rw [n12_raw_profile_independent w u (0 : Fin 4 → R) z] at he
  exact he

/-- The full clearing scale is a unit on the regular triangular chart. -/
theorem n12_regular_upper_scale_isUnit {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (w : (Fin 11 ⊕ Fin 11) → R) (z : Fin 4 → R) (h0 hden)
    (hdisc : ∀ q,
      IsUnit ((n12PencilOver Q w (n12RegularFirst Q w z h0) q).b *
          (n12PencilOver Q w (n12RegularFirst Q w z h0) q).c -
        (n12PencilOver Q w (n12RegularFirst Q w z h0) q).a *
          (n12PencilOver Q w (n12RegularFirst Q w z h0) q).d)) :
    IsUnit (∏ m ∈ Finset.univ.erase (1 : Fin 5),
      n12Pull (K := K) w (n12RegularInverse Q w z h0 hden) (lowerA4 (polyFn Q) m)) := by
  apply IsUnit.prod_iff.mpr
  intro m hm
  obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1
  rw [← hq, n12_pull_lowerA hMA]
  have hf : (1 : Fin 5).succAbove q = n12Companion q := by fin_cases q <;> rfl
  rw [hf]
  exact n12_regular_lower_slope_isUnit hMA w z h0 hden hdisc q

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
