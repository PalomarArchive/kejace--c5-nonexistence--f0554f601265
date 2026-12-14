/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2PairAlgebra
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# The five-face Jacobian criterion for the `r ≥ 2` DPV ratio lemma

# The five-face Jacobian criterion for the `r ≥ 2` DPV ratio lemma

`World2S2FlatBotRevS2Ge2R2PairAlgebra` reduces `DpvR2RatioLemma` to covering *pair* dominance,
which can fail on admissible data. This file replaces it by the weaker *five-face* criterion of
draft 0 of the round `docs/research/rounds/20261204-O1-r2-consistent5/` (Lemma 1, Lemma 2 = FIVE),
in its linearized (Jacobian) form, as certified by `scripts/cas/o1-r2-dpv-c5/cotangent_p.py` and
`crit2.py`.

Everything is phrased with polynomials and `MvPolynomial.pderiv`; no fraction fields. The faces
are `π_i = P_i / Q` with polynomials `P_i : ι → K[σ]` and a common denominator `Q`; the cleared
Jacobian is `jacQ = Q ∂P - P ∂Q = Q² dπ_i`.

## Argument

* Chain rule (`derivation_aeval`): `D (Ψ(f)) = ∑_v (∂_v Ψ)(f) D(f_v)` for any derivation `D`.
* Wronskian proportionality (`wronskian_proportional`): `G_i M_j = G_j M_i` gives
  `M_j² (M_i ∂G_i - G_i ∂M_i) = M_i² (M_j ∂G_j - G_j ∂M_j)`.
* For homogeneous `H`, `L` (degrees `k`, `a`), with `G_i = H(P_i)`, `M_i = L(P_i)` and the Euler
  identity, `Q (M_i ∂G_i - G_i ∂M_i) = ∑_v w_v(P_i) jacQ_{i,v} + (k - a) G_i M_i ∂Q`, where
  `w_v = L ∂_v H - H ∂_v L`. The last term cancels between faces by the pair identity, so the
  vectors `∑_v w_v(P_i) jacQ_{i,v} / M_i²` agree for all faces `i ∈ D`.
* `CRIT` (`FaceCrit`) at a generic point then forces `w_v(P_i) = 0`. `CRIT` contains the face-rank
  condition, which gives (`eq_zero_of_aeval_eq_zero`, Jacobian criterion, homogeneous form) that no
  nonzero homogeneous polynomial vanishes on a face in `D`. Hence `w_v = 0`.
* `eq_C_mul_of_pderiv` (characteristic `0`): `L ∂_v H = H ∂_v L` for all `v` and `L ≠ 0` give
  `H = C μ * L` (restriction to lines and a univariate order argument).

## Main results

* `FiveFace.FaceCrit`, `FiveFace.GenericFaceCrit`: the pointwise and generic criterion.
* `FiveFace.eq_C_mul_of_genericFaceCrit`: polynomial face data, the cleared pair identity on a
  nonempty family `D`, and generic `CRIT` on `D` give `H = C μ * L`.
* `S2Z.FiveFaceModel`, `S2Z.FiveFaceCritAt`: a rational model `v_t i v = P i v / Den` of the
  pole-path profiles in the source variables `(η, t)`, and the criterion at `x`.
* `S2Z.eq_C_mul_of_fiveFaceModel`: `PolePathPairR2` plus `FiveFaceCritAt` gives the ratio
  conclusion at one `x`.
* `S2Z.dpvR2RatioLemma_of_fiveFaceCrit`, `S2Z.false_of_fiveFaceCrit`: `FiveFaceCritAt` at generic
  `x` implies `DpvR2RatioLemma h`, hence excludes DPV at `r ≥ 2`.

## Remaining hypothesis

`FiveFaceCritAt (complementPoly Q) x` for `x` off a nonzero polynomial: (i) an explicit rational
model `P`, `Den` of the five pole-path faces (`FiveFaceModel`; not constructed here), and (ii)
`CRIT` off the zero set of a nonzero source polynomial `E` (`GenericFaceCrit`). The CAS certifies
`CRIT` at one rational point for sample data; passing from one point to a nonzero `E` (a maximal
minor) and from sample `x` to generic `x` is not done here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace

open MvPolynomial

/-! ### The chain rule for a derivation and `aeval` -/

section Chain

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι]

/-- **Chain rule.** For a derivation `D` of `A` and `f : ι → A`,
`D (P(f)) = ∑ v, (∂_v P)(f) * D (f v)`. -/
theorem derivation_aeval (D : Derivation K A A) (f : ι → A) (P : MvPolynomial ι K) :
    D (aeval f P) = ∑ v, aeval f (pderiv v P) * D (f v) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p v hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    · simp [Pi.single_apply]

/-- **Wronskian proportionality.** If `G_i M_j = G_j M_i` in a commutative ring with a derivation
`D`, then `M_j² (M_i D G_i - G_i D M_i) = M_i² (M_j D G_j - G_j D M_j)`. -/
theorem wronskian_proportional (D : Derivation K A A) {Gi Mi Gj Mj : A}
    (h : Gi * Mj = Gj * Mi) :
    Mj ^ 2 * (Mi * D Gi - Gi * D Mi) = Mi ^ 2 * (Mj * D Gj - Gj * D Mj) := by
  have h' := congrArg D h
  simp only [Derivation.leibniz, smul_eq_mul] at h'
  linear_combination Mi * Mj * h' - (Mj * D Mi + Mi * D Mj) * h

end Chain

/-! ### Zero gradient of the quotient forces proportionality (characteristic `0`) -/

section CharZero

variable {K : Type*} [Field K] [CharZero K]

open Polynomial in
/-- Univariate core: if `l(0) ≠ 0`, `f(0) = 0` and `l f' = f l'`, then `f = 0`. -/
theorem poly_eq_zero_of_wronskian {f l : K[X]} (hl : l.eval 0 ≠ 0) (hf : f.eval 0 = 0)
    (h : l * derivative f = f * derivative l) : f = 0 := by
  by_contra hf0
  obtain ⟨g, hfg, hg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0
  have hm : 0 < rootMultiplicity 0 f := (rootMultiplicity_pos hf0).2 hf
  obtain ⟨n, hn⟩ : ∃ n, rootMultiplicity 0 f = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  rw [hn, map_zero, sub_zero] at hfg
  have hg0 : g.eval 0 ≠ 0 := by
    intro h0; apply hg; rw [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero]; exact h0
  rw [hfg] at h
  have key : (Polynomial.X : K[X]) ^ n * (l * (((n : K[X]) + 1) * g +
      Polynomial.X * derivative g) - Polynomial.X * g * derivative l) = 0 := by
    simp only [derivative_mul, derivative_X_pow] at h
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, map_add, map_one,
      map_natCast] at h ⊢
    linear_combination h
  have h2 := (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ X_ne_zero)
  have h3 := congrArg (eval 0) h2
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, eval_natCast,
    Polynomial.eval_one, Polynomial.eval_X, zero_mul, add_zero, sub_zero,
    Polynomial.eval_zero] at h3
  exact mul_ne_zero hl (mul_ne_zero (Nat.cast_add_one_ne_zero n) hg0) h3

/-- **Zero Wronskian gives proportionality.** Over a field of characteristic `0`, if `L ≠ 0` and
`L ∂_v H = H ∂_v L` for every variable `v`, then `H = C μ * L`. -/
theorem eq_C_mul_of_pderiv {ι : Type*} [Fintype ι] {H L : MvPolynomial ι K} (hL : L ≠ 0)
    (h : ∀ v, L * pderiv v H = H * pderiv v L) : ∃ μ : K, H = C μ * L := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨z, hz⟩ : ∃ z, eval z L ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hL (MvPolynomial.funext fun z ↦ by simp [hc z])
  refine ⟨eval z H / eval z L, ?_⟩
  set μ := eval z H / eval z L with hμ
  set F := H - C μ * L with hFdef
  have hF : ∀ v, L * pderiv v F = F * pderiv v L := by
    intro v
    simp only [hFdef, map_sub, pderiv_C_mul]
    linear_combination h v
  have hFz : eval z F = 0 := by
    simp only [hFdef, map_sub, map_mul, eval_C, hμ]
    field_simp
    ring
  suffices hF0 : F = 0 from sub_eq_zero.1 hF0
  apply MvPolynomial.funext
  intro w
  rw [map_zero]
  let ψ : MvPolynomial ι K →ₐ[K] Polynomial K :=
    aeval fun v ↦ Polynomial.C (z v) + Polynomial.X * Polynomial.C (w v - z v)
  have hev : ∀ (c : K) (P : MvPolynomial ι K),
      (ψ P).eval c = eval (fun v ↦ z v + c * (w v - z v)) P := by
    intro c P
    have hc : (Polynomial.aeval c).comp ψ = aeval (fun v ↦ z v + c * (w v - z v)) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp [ψ]
    have := congrArg (fun φ ↦ φ P) hc
    simpa [Polynomial.coe_aeval_eq_eval, MvPolynomial.coe_aeval_eq_eval] using this
  have hder : ∀ P, Polynomial.derivative (ψ P) =
      ∑ v, ψ (pderiv v P) * Polynomial.C (w v - z v) := by
    intro P
    have := derivation_aeval (Polynomial.derivative' (R := K))
      (fun v ↦ Polynomial.C (z v) + Polynomial.X * Polynomial.C (w v - z v)) P
    simpa [ψ] using this
  have key : ψ L * Polynomial.derivative (ψ F) = ψ F * Polynomial.derivative (ψ L) := by
    rw [hder, hder, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have := congrArg ψ (hF v)
    simp only [map_mul] at this
    linear_combination Polynomial.C (w v - z v) * this
  have h0 := poly_eq_zero_of_wronskian (by rw [hev]; simpa using hz) (by rw [hev]; simpa using hFz)
    key
  have h1 := congrArg (Polynomial.eval 1) h0
  rw [hev] at h1
  simpa using h1

end CharZero

/-! ### The five-face criterion for polynomial face data -/

section Criterion

variable {K : Type*} [Field K] [CharZero K] {ι σ ω : Type*} [Fintype ι]

/-- The cleared Jacobian entry `Q ∂_s P_v - P_v ∂_s Q = Q² ∂_s (P_v / Q)` of a face `P` with
denominator `Q`. -/
def jacQ (P : ι → MvPolynomial σ K) (Q : MvPolynomial σ K) (v : ι) (s : σ) : MvPolynomial σ K :=
  Q * pderiv s (P v) - P v * pderiv s Q

/-- **The pointwise five-face criterion `CRIT` at a source point `y`** for the faces
`π_i = P_i / Q`, `i ∈ D`: the linear system "`∑_v a_{i,v} (dπ_i)_{v,·}(y)` is the same row vector
for all `i ∈ D`" has only the zero solution. The cleared Jacobian `jacQ = Q² dπ_i` is used; at a
point with `Q(y) ≠ 0` this is the same system as for `dπ_i(y)`. It contains the face-rank condition
(`rank dπ_i(y) = |ι|` for `i ∈ D`) and the trivial intersection of the row spaces. -/
def FaceCrit (P : ω → ι → MvPolynomial σ K) (Q : MvPolynomial σ K) (D : Finset ω) (y : σ → K) :
    Prop :=
  ∀ a : ω → ι → K, (∀ i ∈ D, ∀ j ∈ D, ∀ s : σ,
      ∑ v, a i v * eval y (jacQ (P i) Q v s) = ∑ v, a j v * eval y (jacQ (P j) Q v s)) →
    ∀ i ∈ D, a i = 0

/-- `CRIT` at a generic source point: off the zero set of a nonzero polynomial `E`. -/
def GenericFaceCrit (P : ω → ι → MvPolynomial σ K) (Q : MvPolynomial σ K) (D : Finset ω) : Prop :=
  ∃ E : MvPolynomial σ K, E ≠ 0 ∧ ∀ y, eval y E ≠ 0 → FaceCrit P Q D y

theorem eq_zero_of_eval_generic {E F : MvPolynomial σ K} (hE : E ≠ 0)
    (h : ∀ y, eval y E ≠ 0 → eval y F = 0) : F = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hEF : E * F = 0 := MvPolynomial.funext fun y ↦ by
    by_cases hy : eval y E = 0 <;> simp [hy, h]
  exact (mul_eq_zero.1 hEF).resolve_left hE

omit [CharZero K] in
/-- Chain rule against the cleared Jacobian, for a homogeneous `Ψ` of degree `n`:
`Q ∂_s (Ψ(P)) = ∑_v (∂_v Ψ)(P) jacQ_{v,s} + n Ψ(P) ∂_s Q` (Euler). -/
theorem jacQ_chain (P : ι → MvPolynomial σ K) (Q : MvPolynomial σ K) {Ψ : MvPolynomial ι K}
    {n : ℕ} (hΨ : Ψ.IsHomogeneous n) (s : σ) :
    Q * pderiv s (aeval P Ψ) =
      ∑ v, aeval P (pderiv v Ψ) * jacQ P Q v s + (n : MvPolynomial σ K) * aeval P Ψ * pderiv s Q := by
  have heul := congrArg (aeval P) hΨ.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, nsmul_eq_mul, map_natCast] at heul
  rw [derivation_aeval (pderiv s), Finset.mul_sum]
  simp only [jacQ]
  rw [← heul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- **Jacobian criterion for one face** (homogeneous form). If `CRIT` holds generically for a
family containing face `i`, then no nonzero homogeneous polynomial vanishes on `P_i`. -/
theorem eq_zero_of_aeval_eq_zero [DecidableEq ω] {P : ω → ι → MvPolynomial σ K}
    {Q : MvPolynomial σ K} {D : Finset ω} (hcrit : GenericFaceCrit P Q D) {i : ω} (hi : i ∈ D) :
    ∀ (n : ℕ) (Ψ : MvPolynomial ι K), Ψ.IsHomogeneous n → aeval (P i) Ψ = 0 → Ψ = 0 := by
  obtain ⟨E, hE, hEy⟩ := hcrit
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ψ hΨ h0
  -- every partial derivative vanishes on the face
  have hd : ∀ v, aeval (P i) (pderiv v Ψ) = 0 := by
    have hsum : ∀ s, ∑ v, aeval (P i) (pderiv v Ψ) * jacQ (P i) Q v s = 0 := by
      intro s
      have := jacQ_chain (P i) Q hΨ s
      simp only [h0, map_zero, mul_zero, zero_mul, add_zero] at this
      exact this.symm
    intro v
    refine eq_zero_of_eval_generic hE fun y hy ↦ ?_
    have hc := hEy y hy (fun j w ↦ if j = i then eval y (aeval (P i) (pderiv w Ψ)) else 0) ?_ i hi
    · simpa using congrFun hc v
    · intro j _ j' _ s
      have hz : ∀ l, ∑ w, (if l = i then eval y (aeval (P i) (pderiv w Ψ)) else 0) *
          eval y (jacQ (P l) Q w s) = 0 := by
        intro l
        by_cases hl : l = i
        · subst hl
          simp only [↓reduceIte]
          have := congrArg (eval y) (hsum s)
          simpa [map_sum] using this
        · simp [hl]
      rw [hz, hz]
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

/-- The Wronskian of `(H, L)` in direction `v`. -/
def wron (H L : MvPolynomial ι K) (v : ι) : MvPolynomial ι K :=
  L * pderiv v H - H * pderiv v L

omit [CharZero K] [Fintype ι] in
theorem pderiv_eq_zero_of_isHomogeneous_zero {Ψ : MvPolynomial ι K} (h : Ψ.IsHomogeneous 0)
    (v : ι) : pderiv v Ψ = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 h), pderiv_C]

omit [CharZero K] [Fintype ι] in
theorem wron_isHomogeneous {H L : MvPolynomial ι K} {k a : ℕ} (hH : H.IsHomogeneous k)
    (hL : L.IsHomogeneous a) (v : ι) : ∃ n, (wron H L v).IsHomogeneous n := by
  unfold wron
  by_cases hk : k = 0
  · subst hk
    rw [pderiv_eq_zero_of_isHomogeneous_zero hH, mul_zero, zero_sub]
    exact ⟨_, (hH.mul hL.pderiv).neg⟩
  by_cases ha : a = 0
  · subst ha
    rw [pderiv_eq_zero_of_isHomogeneous_zero hL, mul_zero, sub_zero]
    exact ⟨_, hL.mul hH.pderiv⟩
  refine ⟨a + (k - 1), (hL.mul hH.pderiv).sub ?_⟩
  have : a + (k - 1) = k + (a - 1) := by omega
  rw [this]
  exact hH.mul hL.pderiv

/-- **The five-face criterion (polynomial face data).** Let `P_i : ι → K[σ]` (`i ∈ D`) be face
maps with common denominator `Q` (the faces are `π_i = P_i / Q`), and let `H`, `L` be homogeneous
of degrees `k`, `a`, with `L ≠ 0`. If the cleared pair identity
`H(P_i) L(P_j) = H(P_j) L(P_i)` holds for all `i, j ∈ D` and `CRIT` holds at a generic source
point, then `H = C μ * L`. -/
theorem eq_C_mul_of_genericFaceCrit [DecidableEq ω] {P : ω → ι → MvPolynomial σ K}
    {Q : MvPolynomial σ K} {D : Finset ω} (hcrit : GenericFaceCrit P Q D) {i₀ : ω} (hi₀ : i₀ ∈ D)
    {H L : MvPolynomial ι K} {k a : ℕ} (hH : H.IsHomogeneous k) (hLh : L.IsHomogeneous a)
    (hL : L ≠ 0)
    (hpair : ∀ i ∈ D, ∀ j ∈ D, aeval (P i) H * aeval (P j) L = aeval (P j) H * aeval (P i) L) :
    ∃ μ : K, H = C μ * L := by
  have hdom : ∀ i ∈ D, ∀ (n : ℕ) (Ψ : MvPolynomial ι K), Ψ.IsHomogeneous n →
      aeval (P i) Ψ = 0 → Ψ = 0 := fun i hi ↦ eq_zero_of_aeval_eq_zero hcrit hi
  set G : ω → MvPolynomial σ K := fun i ↦ aeval (P i) H with hG
  set M : ω → MvPolynomial σ K := fun i ↦ aeval (P i) L with hM
  have hM0 : ∀ i ∈ D, M i ≠ 0 := fun i hi h ↦ hL (hdom i hi a L hLh h)
  set c : ω → ι → MvPolynomial σ K := fun i v ↦ aeval (P i) (wron H L v) with hc
  set S : ω → σ → MvPolynomial σ K := fun i s ↦ ∑ v, c i v * jacQ (P i) Q v s with hS
  -- the cleared Wronskian of face `i`
  have hQW : ∀ i s, Q * (M i * pderiv s (G i) - G i * pderiv s (M i)) =
      S i s + ((k : MvPolynomial σ K) - a) * G i * M i * pderiv s Q := by
    intro i s
    have h1 := jacQ_chain (P i) Q hH s
    have h2 := jacQ_chain (P i) Q hLh s
    have hSi : S i s = M i * ∑ v, aeval (P i) (pderiv v H) * jacQ (P i) Q v s -
        G i * ∑ v, aeval (P i) (pderiv v L) * jacQ (P i) Q v s := by
      simp only [hS, hc, wron, map_sub, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by simp only [hG, hM]; ring
    rw [hSi]
    simp only [hG, hM] at h1 h2 ⊢
    linear_combination M i * h1 - G i * h2
  -- proportionality of the cleared Wronskians
  have hkey : ∀ i ∈ D, ∀ j ∈ D, ∀ s, M j ^ 2 * S i s = M i ^ 2 * S j s := by
    intro i hi j hj s
    have hp : G i * M j = G j * M i := hpair i hi j hj
    have hW := wronskian_proportional (pderiv s) hp
    linear_combination Q * hW - M j ^ 2 * hQW i s + M i ^ 2 * hQW j s -
      ((k : MvPolynomial σ K) - a) * pderiv s Q * M i * M j * hp
  -- `c i₀ = 0` at generic points, hence identically
  obtain ⟨E, hE, hEy⟩ := hcrit
  have hProd : (∏ j ∈ D, M j) ≠ 0 := Finset.prod_ne_zero_iff.2 hM0
  have hc0 : ∀ v, c i₀ v = 0 := by
    intro v
    refine eq_zero_of_eval_generic (mul_ne_zero hE hProd) fun y hy ↦ ?_
    rw [map_mul, mul_ne_zero_iff] at hy
    have hMy : ∀ j ∈ D, eval y (M j) ≠ 0 := by
      intro j hj h
      apply hy.2
      rw [map_prod]
      exact Finset.prod_eq_zero hj h
    have hcr := hEy y hy.1 (fun j w ↦ eval y (c j w) / eval y (M j) ^ 2) ?_ i₀ hi₀
    · have := congrFun hcr v
      simpa [hMy i₀ hi₀] using this
    · intro i hi j hj s
      have hk := congrArg (eval y) (hkey i hi j hj s)
      simp only [hS, map_mul, map_pow, map_sum] at hk
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [div_eq_div_iff (pow_ne_zero 2 (hMy i hi)) (pow_ne_zero 2 (hMy j hj))]
      linear_combination hk
  -- dominance of face `i₀` turns `c i₀ = 0` into `wron H L = 0`
  have hw : ∀ v, wron H L v = 0 := by
    intro v
    obtain ⟨n, hn⟩ := wron_isHomogeneous hH hLh v
    exact hdom i₀ hi₀ n _ hn (hc0 v)
  exact eq_C_mul_of_pderiv hL fun v ↦ by
    have := hw v
    unfold wron at this
    linear_combination this

omit [CharZero K] in
/-- Evaluation of a homogeneous polynomial at a scaled point. -/
theorem eval_mul_of_isHomogeneous {Ψ : MvPolynomial ι K} {n : ℕ} (h : Ψ.IsHomogeneous n) (c : K)
    (z : ι → K) : eval (fun v ↦ c * z v) Ψ = c ^ n * eval z Ψ := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hs : ∑ i, d i = n := by
    rw [h.degree_eq_sum_deg_support hd, ← Finsupp.degree_eq_sum]
    rfl
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs]
  ring

end Criterion

end IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace

variable {K : Type*} [Field K]

/-! ### The five-face criterion for the pole-path profiles -/

/-- The 15 non-top vertices of the 4-cube, as a type (the face coordinates). -/
abbrev NonTop4 := {v : Vertex 4 // v ≠ top4V}

/-- The source variables: `some S` is `η S`, `none` is `t`. -/
abbrev PoleSrc := Option (Vertex 5)

/-- **A rational model of the five pole-path faces at `x`.** The face polynomials
`P i v` (`v` non-top) and the denominator `Den`, in the source variables `(η, t)`, represent the
profiles: off the zero set of a nonzero polynomial `G`, the parameters are good (off the five
poles), `Den ≠ 0`, and `v_t i v = P i v / Den`. -/
def FiveFaceModel (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (P : Fin 5 → NonTop4 → MvPolynomial PoleSrc K) (Den : MvPolynomial PoleSrc K) : Prop :=
  ∃ G : MvPolynomial PoleSrc K, G ≠ 0 ∧ ∀ y : PoleSrc → K, eval y G ≠ 0 →
    PolePathGood R x (fun S ↦ y (some S)) (y none) ∧ eval y Den ≠ 0 ∧
      ∀ (i : Fin 5) (v : NonTop4),
        polePathVt R x (fun S ↦ y (some S)) (y none) i v = eval y (P i v) / eval y Den

/-- **The five-face criterion at `x`**: a rational model of the faces and a nonempty family `D`
of faces satisfying `CRIT` at a generic source point. With `D = univ` this is FIVE of the round
(`dim ⋂_{i} rowspace dπ_i = 0` and every face of rank 15, i.e. the 104 × 75 system of
`cotangent_p.py` has full column rank). -/
def FiveFaceCritAt [CharZero K] (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Prop :=
  ∃ (P : Fin 5 → NonTop4 → MvPolynomial PoleSrc K) (Den : MvPolynomial PoleSrc K)
    (D : Finset (Fin 5)), D.Nonempty ∧ FiveFaceModel R x P Den ∧ GenericFaceCrit P Den D

theorem exists_rename_nonTop4 {H : MvPolynomial (Vertex 4) K} (hH : H ∈ supported K nonTop4) :
    ∃ H' : MvPolynomial NonTop4 K, rename Subtype.val H' = H := by
  rw [supported_eq_range_rename] at hH
  obtain ⟨H', rfl⟩ := (AlgHom.mem_range _).1 hH
  exact ⟨H', rfl⟩

/-- **The five-face bridge at one point `x`.** The pole-path pair identity, a rational face model
and generic `CRIT` give `H = C μ * L` for homogeneous top-independent `H`, `L` with `L ≠ 0`. No
pair dominance is used. -/
theorem eq_C_mul_of_fiveFaceModel [CharZero K] {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {P : Fin 5 → NonTop4 → MvPolynomial PoleSrc K} {Den : MvPolynomial PoleSrc K}
    (hmod : FiveFaceModel R x P Den) {D : Finset (Fin 5)} (hcrit : GenericFaceCrit P Den D)
    (hD : D.Nonempty) {H L : MvPolynomial (Vertex 4) K} {k a : ℕ} (hpair : PolePathPairR2 R x H L)
    (hHs : H ∈ supported K nonTop4) (hLs : L ∈ supported K nonTop4) (hHh : H.IsHomogeneous k)
    (hLh : L.IsHomogeneous a) (hL : L ≠ 0) : ∃ μ : K, H = C μ * L := by
  obtain ⟨H', rfl⟩ := exists_rename_nonTop4 hHs
  obtain ⟨L', rfl⟩ := exists_rename_nonTop4 hLs
  have hH' : H'.IsHomogeneous k := (IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective).1 hHh
  have hL' : L'.IsHomogeneous a := (IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective).1 hLh
  have hL'0 : L' ≠ 0 := by rintro rfl; exact hL (map_zero _)
  obtain ⟨G, hG, hGy⟩ := hmod
  have hpair' : ∀ i ∈ D, ∀ j ∈ D,
      aeval (P i) H' * aeval (P j) L' = aeval (P j) H' * aeval (P i) L' := by
    intro i _ j _
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_generic hG fun y hy ↦ ?_
    obtain ⟨hgood, hQ, hface⟩ := hGy y hy
    have hev : ∀ (l : Fin 5) (Ψ : MvPolynomial NonTop4 K) (n : ℕ), Ψ.IsHomogeneous n →
        eval (polePathVt R x (fun S ↦ y (some S)) (y none) l) (rename Subtype.val Ψ) =
          (eval y Den)⁻¹ ^ n * eval y (aeval (P l) Ψ) := by
      intro l Ψ n hΨ
      rw [eval_rename, GlobalO1LevelIdeal.eval_aeval_eq, ← eval_mul_of_isHomogeneous hΨ]
      refine congrArg (fun z ↦ eval z Ψ) (funext fun v ↦ ?_)
      simp only [Function.comp_apply, hface l v, div_eq_inv_mul]
    have hp := hpair i j (fun S ↦ y (some S)) (y none) hgood
    rw [hev i H' k hH', hev j L' a hL', hev j H' k hH', hev i L' a hL'] at hp
    have hq : (eval y Den)⁻¹ ^ k * (eval y Den)⁻¹ ^ a ≠ 0 := by simp [hQ]
    simp only [map_sub, map_mul]
    apply mul_left_cancel₀ hq
    linear_combination hp
  obtain ⟨i₀, hi₀⟩ := hD
  obtain ⟨μ, hμ⟩ := eq_C_mul_of_genericFaceCrit hcrit hi₀ hH' hL' hL'0 hpair'
  exact ⟨μ, by rw [hμ, map_mul, rename_C]⟩

/-- **Plug-in for `DpvR2RatioLemma`.** If the five-face criterion (`FiveFaceCritAt`) holds at
every `x` off a nonzero polynomial, then `DpvR2RatioLemma h` holds. -/
theorem dpvR2RatioLemma_of_fiveFaceCrit [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hcrit : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      FiveFaceCritAt (complementPoly Q) x) :
    DpvR2RatioLemma h := by
  obtain ⟨F, hF, hFx⟩ := hcrit
  refine ⟨F, hF, fun x hx c k a_ord _ ha hpair ↦ ?_⟩
  have hMA : (complementPoly Q).degreeOf top4V ≤ 1 := (dpvCandR h).multiAffine top4V
  obtain ⟨P, Den, D, hD, hmod, hc⟩ := hFx x hx
  exact eq_C_mul_of_fiveFaceModel hmod hc hD hpair
    (homogPartBT_mem_supported _ (shiftPolyBT_mem_supported _ (topAt_mem_supported hMA c)))
    (homogPartBT_mem_supported _ (shiftPolyBT_mem_supported _ (pderiv_top_mem_supported hMA)))
    (homogPartBT_isHomogeneous _ _) (homogPartBT_isHomogeneous _ _) ha.1

/-- **DPV at `r ≥ 2` modulo the five-face criterion.** A `DoublePoleVanishData` polynomial with
`2 ≤ globalMinOrderBT (dpvCandR h)` for which the five-face criterion holds at generic `x` does not
exist. -/
theorem false_of_fiveFaceCrit [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h))
    (hcrit : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      FiveFaceCritAt (complementPoly Q) x) : False :=
  false_of_dpvR2RatioLemma h hr2 (dpvR2RatioLemma_of_fiveFaceCrit h hcrit)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
