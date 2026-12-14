/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2ThetaAdmissible
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2FiveFace

/-!
# Theorem G: P2' for DPV cell `{1,2,3}` at `r = 2`, off an explicit hypersurface

Round `docs/research/rounds/20261205-O1-dpv123-theorem-G/` (draft 2, Theorem G') verified, in
characteristic `0`: an admissible Theta datum `J` (`ThetaData.AdmissibleCell123`) with
`g' = D00 D22 D30 D32 (z1 D10 − z2 D20) Q2 ≠ 0` satisfies `FourFaceRatio L a` for every
`LeadAdmissible L a`. Here `D_qr` is the coefficient of `X_{s_q} X_{l_r}` in `Dr / α`
(`Dr = J.drPoly`), `z_q = ζ_{l_q}`, and `Q2 = D02 D10 + D10 D12 + D02 D20 + D12 D20 − D00 D22`.
This file proves it in Lean.

## Argument

* **Part 1 (abstract, `FourFace`).** Faces `π_i = P_i / Q` (`i ∈ D`, at least two) that share one
  slot `l`. *Shared-slot criterion* at a source point: every solution of "`∑_v a_{i,v} dπ_i(v)` is
  the same for all `i ∈ D`" is `a_i = c e_l`. If it holds off a nonzero polynomial, the pair
  identity `H(P_i) L(P_j) = H(P_j) L(P_i)` with homogeneous `H`, `L` (degrees `k ≥ a`, `L ≠ 0`)
  forces `H = κ X_l^(k−a) L` (`eq_C_mul_X_pow_mul_of_genericSharedCrit`). The proof reuses the
  cleared-Wronskian argument of `World2S2FlatBotRevS2Ge2R2FiveFace` (dominance of a face follows
  from the criterion) and replaces "`∂_v (H/L) = 0` for all `v`" by "for all `v ≠ l`", with a
  line-Wronskian lemma and homogeneity (`eq_C_mul_X_pow_mul_of_wron`). No fraction fields, no
  Lie brackets: only the level-0 kernels (draft 2, Lemma 6/7).
* **Part 2.** The Theta faces as polynomials in `(t, η)` with denominator `∏_s w_s` (`faceP`,
  `denP`); `fourFaceRatio_of_genericSharedCrit`.
* **Part 3 (pointwise Lemma 3, LO-ST1).** At a source point with `denP ≠ 0`, the criterion
  follows from the nonvanishing of one `15 × 15` determinant `det bMat`: its rows are the six edge
  rows `(E)` and the nine singleton rows `(L)` of draft 2, Lemma 5, its columns the coefficients
  `b^i_s` of `dΘ_s` other than `(1, 0)` (`sharedCrit_of_det`). The face-rank hypotheses of Lemma 4
  are not needed in this direction.
* **Part 4 (Lemma O).** The entries at the origin point `η*` (`t = 1`, `e_01 = −2`, `e_23 = −1`,
  all other coordinates `0`): `0` in a coordinate containing `s`, `−α⁸ Dr_{q, r_s} e_s` in the
  singleton `ins(s, 0, s_q)`, `−α⁸ α ζ_{l_r}` in the edge `ins(s, 0, l_r)`
  (`thetaJac_star_zero`, `thetaJac_star_sing`, `thetaJac_star_edge`). Uses `π = 0` on `W₃`,
  `ζ = 0` on `W₁`, `R₂` homogeneous, and no pure-`W₃` part of `Dr`.
* **Part 5 (the determinant certificate, LO-ST4).** `bMat(η*)` has trivial kernel when
  `α z1 z2 z3 D00 D22 D30 D32 (z1 D10 − z2 D20) Q2 ≠ 0`, by explicit elimination
  (`bMat_star_ker`); this is the kernel form of the `Matrix.det` identity
  `det15 = −32 z1² z2² z3 D00² D22² D30 D32 (z1 D10 − z2 D20) Q2` (up to powers of `α`). The
  zero-sum layer relations are not used.
* **Part 6.** `ThetaData.fourFaceRatio_of_gPrime_ne_zero` (Theorem G'), and the DPV corollaries
  `false_of_dpvR2_cell123_gPrime`, `dpvR2_cell123_gPrime_eq_zero`.

## Remaining hypothesis

DPV cell `{1,2,3}` at `r = 2` is excluded unless the tangent-cone data `thetaDataOf R x`
(`R = complementPoly Q`) satisfy `g' = 0` on a Zariski-dense set of `x`: the tangent cone of `R`
at generic `x` lies on the hypersurface `D00 D22 D30 D32 (z1 D10 − z2 D20) Q2 = 0`. The
characteristic-`0` hypothesis is necessary (draft 2, Lemma 8: the claim fails over every finite
field).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.FourFace

open MvPolynomial IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace

/-! ### Part 1: the shared-slot Jacobian criterion (abstract) -/

section Line

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]

/-- **Line Wronskian.** If `L(z) ≠ 0` and `L ∂_v H = H ∂_v L` for every variable `v` in which `w`
and `z` differ, then `H(w) L(z) = H(z) L(w)`. -/
theorem eval_mul_eq_of_wron_line {H L : MvPolynomial ι K} (z w : ι → K) (hz : eval z L ≠ 0)
    (h : ∀ v, w v ≠ z v → L * pderiv v H = H * pderiv v L) :
    eval w H * eval z L = eval z H * eval w L := by
  set μ := eval z H / eval z L with hμ
  set F := H - C μ * L with hFdef
  have hFz : eval z F = 0 := by
    simp only [hFdef, map_sub, map_mul, eval_C, hμ]
    field_simp
    ring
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
    by_cases hv : w v = z v
    · rw [hv, sub_self, map_zero, mul_zero, mul_zero, mul_zero, mul_zero]
    have hFv : L * pderiv v F = F * pderiv v L := by
      simp only [hFdef, map_sub, pderiv_C_mul]
      linear_combination h v hv
    have := congrArg ψ hFv
    simp only [map_mul] at this
    linear_combination Polynomial.C (w v - z v) * this
  have h0 := poly_eq_zero_of_wronskian (by rw [hev]; simpa using hz) (by rw [hev]; simpa using hFz)
    key
  have h1 := congrArg (Polynomial.eval 1) h0
  rw [hev] at h1
  simp only [one_mul, add_sub_cancel, Polynomial.eval_zero] at h1
  have h2 : eval w H = μ * eval w L := by
    have := h1
    simp only [hFdef, map_sub, map_mul, eval_C] at this
    linear_combination this
  rw [h2, hμ]
  field_simp

/-- **Zero Wronskian off one variable.** Over a field of characteristic `0`, if `H`, `L` are
homogeneous of degrees `k ≥ a`, `L ≠ 0`, and `L ∂_v H = H ∂_v L` for every variable `v ≠ l`, then
`H = κ X_l ^ (k - a) L`. -/
theorem eq_C_mul_X_pow_mul_of_wron [DecidableEq ι] {H L : MvPolynomial ι K} {k a : ℕ}
    (hH : H.IsHomogeneous k) (hLh : L.IsHomogeneous a) (hak : a ≤ k) (hL : L ≠ 0) (l : ι)
    (h : ∀ v, v ≠ l → L * pderiv v H = H * pderiv v L) :
    ∃ κ : K, H = C κ * X l ^ (k - a) * L := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨z, hz⟩ : ∃ z, eval z (X l * L) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact mul_ne_zero (X_ne_zero l) hL (MvPolynomial.funext fun z ↦ by simp [hc z])
  rw [map_mul, eval_X, mul_ne_zero_iff] at hz
  obtain ⟨hzl, hzL⟩ := hz
  refine ⟨eval z H / (eval z L * z l ^ (k - a)), ?_⟩
  set κ := eval z H / (eval z L * z l ^ (k - a)) with hκ
  have hpt : ∀ w : ι → K, w l ≠ 0 → eval w H = κ * w l ^ (k - a) * eval w L := by
    intro w hw
    set c := w l / z l with hc
    have hc0 : c ≠ 0 := div_ne_zero hw hzl
    set z' : ι → K := fun v ↦ c * z v with hz'
    have hz'l : z' l = w l := by simp only [hz', hc]; field_simp
    have hLz' : eval z' L = c ^ a * eval z L := eval_mul_of_isHomogeneous hLh c z
    have hHz' : eval z' H = c ^ k * eval z H := eval_mul_of_isHomogeneous hH c z
    have hLz'0 : eval z' L ≠ 0 := by rw [hLz']; exact mul_ne_zero (pow_ne_zero _ hc0) hzL
    have hline := eval_mul_eq_of_wron_line z' w hLz'0 fun v hv ↦
      h v (by rintro rfl; exact hv hz'l.symm)
    rw [hLz', hHz'] at hline
    have hka : c ^ k = c ^ a * c ^ (k - a) := by rw [← pow_add, Nat.add_sub_cancel' hak]
    rw [hka] at hline
    have hcz : c ^ (k - a) = w l ^ (k - a) / z l ^ (k - a) := by rw [hc, div_pow]
    have hca : c ^ a ≠ 0 := pow_ne_zero _ hc0
    have hzla : z l ^ (k - a) ≠ 0 := pow_ne_zero _ hzl
    rw [hκ]
    rw [hcz] at hline
    field_simp at hline ⊢
    linear_combination hline
  have hF : X l * (H - C κ * X l ^ (k - a) * L) = 0 := by
    refine MvPolynomial.funext fun w ↦ ?_
    by_cases hw : w l = 0
    · simp [hw]
    · simp only [map_mul, map_sub, eval_X, eval_C, map_pow, hpt w hw, sub_self, mul_zero,
        map_zero]
  exact sub_eq_zero.1 ((mul_eq_zero.1 hF).resolve_left (X_ne_zero l))

end Line

section Criterion

variable {K : Type*} [Field K] [CharZero K] {ι σ ω : Type*} [Fintype ι] [DecidableEq ι]

/-- **The shared-slot criterion at a source point `y`.** For faces `π_i = P_i / Q` (`i ∈ D`) that
share the slot `l`, every solution `a` of "`∑_v a_{i,v} (dπ_i)_{v,·}(y)` is the same for all
`i ∈ D`" is a common multiple of the shared slot: `a_i = c e_l`. -/
def SharedCrit (P : ω → ι → MvPolynomial σ K) (Q : MvPolynomial σ K) (D : Finset ω) (l : ι)
    (y : σ → K) : Prop :=
  ∀ a : ω → ι → K, (∀ i ∈ D, ∀ j ∈ D, ∀ s : σ,
      ∑ v, a i v * eval y (jacQ (P i) Q v s) = ∑ v, a j v * eval y (jacQ (P j) Q v s)) →
    ∀ i ∈ D, ∀ j ∈ D, ∀ v, a i v = if v = l then a j l else 0

/-- The shared-slot criterion off the zero set of a nonzero polynomial. -/
def GenericSharedCrit (P : ω → ι → MvPolynomial σ K) (Q : MvPolynomial σ K) (D : Finset ω)
    (l : ι) : Prop :=
  ∃ E : MvPolynomial σ K, E ≠ 0 ∧ ∀ y, eval y E ≠ 0 → SharedCrit P Q D l y

/-- **Jacobian criterion for one face** from the shared-slot criterion (two faces in `D`). -/
theorem eq_zero_of_aeval_eq_zero_shared [DecidableEq ω] {P : ω → ι → MvPolynomial σ K}
    {Q : MvPolynomial σ K} {D : Finset ω} {l : ι} (hcrit : GenericSharedCrit P Q D l) {i j : ω}
    (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j) :
    ∀ (n : ℕ) (Ψ : MvPolynomial ι K), Ψ.IsHomogeneous n → aeval (P i) Ψ = 0 → Ψ = 0 := by
  obtain ⟨E, hE, hEy⟩ := hcrit
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ψ hΨ h0
  have hd : ∀ v, aeval (P i) (pderiv v Ψ) = 0 := by
    have hsum : ∀ s, ∑ v, aeval (P i) (pderiv v Ψ) * jacQ (P i) Q v s = 0 := by
      intro s
      have := jacQ_chain (P i) Q hΨ s
      simp only [h0, map_zero, mul_zero, zero_mul, add_zero] at this
      exact this.symm
    intro v
    refine eq_zero_of_eval_generic hE fun y hy ↦ ?_
    have hc := hEy y hy (fun j' w ↦ if j' = i then eval y (aeval (P i) (pderiv w Ψ)) else 0) ?_
      i hi j hj v
    · simpa [hij.symm] using hc
    · intro j₁ _ j₂ _ s
      have hz : ∀ l', ∑ w, (if l' = i then eval y (aeval (P i) (pderiv w Ψ)) else 0) *
          eval y (jacQ (P l') Q w s) = 0 := by
        intro l'
        by_cases hl : l' = i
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

/-- **The shared-slot criterion forces `H = κ X_l^(k-a) L`.** Faces `P_i` (`i ∈ D`, at least two)
with common denominator `Q`, homogeneous `H`, `L` of degrees `k ≥ a`, `L ≠ 0`, the cleared pair
identity on `D`, and the shared-slot criterion at a generic source point. -/
theorem eq_C_mul_X_pow_mul_of_genericSharedCrit [DecidableEq ω] {P : ω → ι → MvPolynomial σ K}
    {Q : MvPolynomial σ K} {D : Finset ω} {l : ι} (hcrit : GenericSharedCrit P Q D l)
    {i₀ j₀ : ω} (hi₀ : i₀ ∈ D) (hj₀ : j₀ ∈ D) (hij : i₀ ≠ j₀)
    {H L : MvPolynomial ι K} {k a : ℕ} (hH : H.IsHomogeneous k) (hLh : L.IsHomogeneous a)
    (hak : a ≤ k) (hL : L ≠ 0)
    (hpair : ∀ i ∈ D, ∀ j ∈ D, aeval (P i) H * aeval (P j) L = aeval (P j) H * aeval (P i) L) :
    ∃ κ : K, H = C κ * X l ^ (k - a) * L := by
  have hdom : ∀ (n : ℕ) (Ψ : MvPolynomial ι K), Ψ.IsHomogeneous n →
      aeval (P i₀) Ψ = 0 → Ψ = 0 := eq_zero_of_aeval_eq_zero_shared hcrit hi₀ hj₀ hij
  set G : ω → MvPolynomial σ K := fun i ↦ aeval (P i) H with hG
  set M : ω → MvPolynomial σ K := fun i ↦ aeval (P i) L with hM
  have hMi₀ : M i₀ ≠ 0 := fun h ↦ hL (hdom a L hLh h)
  set c : ω → ι → MvPolynomial σ K := fun i v ↦ aeval (P i) (wron H L v) with hc
  set S : ω → σ → MvPolynomial σ K := fun i s ↦ ∑ v, c i v * jacQ (P i) Q v s with hS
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
  have hkey : ∀ i ∈ D, ∀ j ∈ D, ∀ s, M j ^ 2 * S i s = M i ^ 2 * S j s := by
    intro i hi j hj s
    have hp : G i * M j = G j * M i := hpair i hi j hj
    have hW := wronskian_proportional (pderiv s) hp
    linear_combination Q * hW - M j ^ 2 * hQW i s + M i ^ 2 * hQW j s -
      ((k : MvPolynomial σ K) - a) * pderiv s Q * M i * M j * hp
  have hM0 : ∀ i ∈ D, M i ≠ 0 := by
    intro i hi h
    by_cases hii : i = i₀
    · exact hMi₀ (hii ▸ h)
    · exact hL (eq_zero_of_aeval_eq_zero_shared hcrit hi hi₀ hii a L hLh h)
  obtain ⟨E, hE, hEy⟩ := hcrit
  have hProd : (∏ j ∈ D, M j) ≠ 0 := Finset.prod_ne_zero_iff.2 hM0
  have hc0 : ∀ v, v ≠ l → c i₀ v = 0 := by
    intro v hv
    refine eq_zero_of_eval_generic (mul_ne_zero hE hProd) fun y hy ↦ ?_
    rw [map_mul, mul_ne_zero_iff] at hy
    have hMy : ∀ j ∈ D, eval y (M j) ≠ 0 := by
      intro j hj h
      apply hy.2
      rw [map_prod]
      exact Finset.prod_eq_zero hj h
    have hcr := hEy y hy.1 (fun j w ↦ eval y (c j w) / eval y (M j) ^ 2) ?_ i₀ hi₀ j₀ hj₀ v
    · simp only [hv, ↓reduceIte, div_eq_zero_iff, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hcr
      exact hcr.resolve_right (hMy i₀ hi₀)
    · intro i hi j hj s
      have hk := congrArg (eval y) (hkey i hi j hj s)
      simp only [hS, map_mul, map_pow, map_sum] at hk
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [div_eq_div_iff (pow_ne_zero 2 (hMy i hi)) (pow_ne_zero 2 (hMy j hj))]
      linear_combination hk
  have hw : ∀ v, v ≠ l → wron H L v = 0 := by
    intro v hv
    obtain ⟨n, hn⟩ := wron_isHomogeneous hH hLh v
    exact hdom n _ hn (hc0 v hv)
  exact eq_C_mul_X_pow_mul_of_wron hH hLh hak hL l fun v hv ↦ by
    have := hw v hv
    unfold wron at this
    linear_combination this

end Criterion

end IntegrableSystems.BHCC.GlobalO1Branch2W2.FourFace

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace
open IntegrableSystems.BHCC.GlobalO1Branch2W2.FourFace

variable {K : Type*} [Field K]

/-! ### Part 2: the polynomial model of the Theta faces -/

/-- The middle direction `z_s` as polynomials in the source variables (`some S` is `η_S`, `none`
is `t`). -/
def zP (s : Fin 5) (v : Vertex 4) : MvPolynomial PoleSrc K :=
  if v = bot4V ∨ v = top4V then 0 else X (some (Fin.insertNth s false v))

/-- The source point of `y`: `η = y ∘ some`. -/
def srcEta (y : PoleSrc → K) : Vertex 5 → K := fun S ↦ y (some S)

theorem eval_zP (y : PoleSrc → K) (s : Fin 5) (v : Vertex 4) :
    eval y (zP s v) = midDir (srcEta y) s v := by
  unfold zP midDir srcEta
  split_ifs <;> simp

/-- The faces `1, 2, 3, 4`. -/
def faces4 : Finset (Fin 5) := {1, 2, 3, 4}

/-- The shared slot `l_0` (it carries `Θ_0` on every face `i ≥ 1`). -/
def l0Slot : NonTop4 := ⟨l0V, by decide⟩

namespace ThetaData

variable (J : ThetaData K)

/-- `w_s` as a polynomial. -/
def wP (s : Fin 5) : MvPolynomial PoleSrc K := C J.α * X none + ∑ v, C (J.π v) * zP s v

/-- The numerator `t ℓζ(z_s) + R₂(z_s)` as a polynomial. -/
def nP (s : Fin 5) : MvPolynomial PoleSrc K :=
  X none * ∑ v, C (J.ζ v) * zP s v + aeval (zP s) J.R2

/-- The common denominator `∏_s w_s`. -/
def denP : MvPolynomial PoleSrc K := ∏ s, J.wP s

/-- `∏_{s' ≠ s} w_{s'}`. -/
def denP' (s : Fin 5) : MvPolynomial PoleSrc K := ∏ s' ∈ Finset.univ.erase s, J.wP s'

/-- The cleared `Θ_s`: `Θ_s = thetaP s / denP`. -/
def thetaP (s : Fin 5) : MvPolynomial PoleSrc K := -J.nP s * J.denP' s

/-- The cleared face numerators: `F_i(v) = faceP i v / denP` (`v` not the top). -/
def faceP (i : Fin 5) (v : NonTop4) : MvPolynomial PoleSrc K :=
  if Cube.weight v.1 = 3 then J.thetaP (missCoord (Fin.insertNth i true v.1))
  else X (some (Fin.insertNth i true v.1)) * J.denP

/-- The cleared Jacobian entry of `Θ_s`: `denP² ∂_m Θ_s`. -/
def thetaJac (s : Fin 5) (m : PoleSrc) : MvPolynomial PoleSrc K :=
  J.denP * pderiv m (J.thetaP s) - J.thetaP s * pderiv m J.denP

theorem denP_eq (s : Fin 5) : J.denP = J.wP s * J.denP' s :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ s)).symm

theorem eval_wP (y : PoleSrc → K) (s : Fin 5) :
    eval y (J.wP s) = J.w (srcEta y) (y none) s := by
  simp [wP, ThetaData.w, linFormT, eval_zP]

theorem eval_nP (y : PoleSrc → K) (s : Fin 5) :
    eval y (J.nP s) = y none * linFormT J.ζ (midDir (srcEta y) s) +
      eval (midDir (srcEta y) s) J.R2 := by
  simp only [nP, map_add, map_mul, eval_X, map_sum, eval_C, eval_zP, linFormT,
    GlobalO1LevelIdeal.eval_aeval_eq]

theorem eval_denP_ne_zero_iff (y : PoleSrc → K) :
    eval y J.denP ≠ 0 ↔ J.Good (srcEta y) (y none) := by
  simp only [denP, map_prod, eval_wP, ThetaData.Good, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies]

theorem theta_eq (y : PoleSrc → K) (hy : eval y J.denP ≠ 0) (s : Fin 5) :
    J.theta (srcEta y) (y none) s = eval y (J.thetaP s) / eval y J.denP := by
  have hd := congrArg (eval y) (J.denP_eq s)
  rw [map_mul] at hd
  rw [hd] at hy ⊢
  have hw : eval y (J.wP s) ≠ 0 := left_ne_zero_of_mul hy
  have hw' : eval y (J.denP' s) ≠ 0 := right_ne_zero_of_mul hy
  unfold ThetaData.theta thetaP
  rw [map_mul, map_neg, J.eval_nP, ← J.eval_wP]
  field_simp

theorem face_eq (y : PoleSrc → K) (hy : eval y J.denP ≠ 0) (i : Fin 5) (v : NonTop4) :
    J.face (srcEta y) (y none) i v.1 = eval y (J.faceP i v) / eval y J.denP := by
  unfold ThetaData.face faceP
  by_cases h3 : Cube.weight v.1 = 3
  · rw [ite_eq_left h3, ite_eq_left h3, J.theta_eq y hy]
  · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right v.2, map_mul, eval_X, mul_div_cancel_right₀ _ hy]
    rfl

/-- `thetaJac` in terms of `w_s` and the numerator. -/
theorem thetaJac_eq (s : Fin 5) (m : PoleSrc) :
    J.thetaJac s m = -(J.denP' s) ^ 2 *
      (J.wP s * pderiv m (J.nP s) - J.nP s * pderiv m (J.wP s)) := by
  unfold thetaJac thetaP
  rw [J.denP_eq s]
  simp only [Derivation.leibniz, smul_eq_mul, map_neg, neg_mul]
  ring

/-- The cleared Jacobian of the faces. -/
theorem jacQ_faceP (i : Fin 5) (v : NonTop4) (m : PoleSrc) :
    jacQ (J.faceP i) J.denP v m = if Cube.weight v.1 = 3 then
      J.thetaJac (missCoord (Fin.insertNth i true v.1)) m
    else J.denP ^ 2 * pderiv m (X (some (Fin.insertNth i true v.1))) := by
  unfold jacQ faceP
  split_ifs
  · rfl
  · simp only [Derivation.leibniz, smul_eq_mul]
    ring

theorem denP_ne_zero (hα : J.α ≠ 0) : J.denP ≠ 0 := by
  intro h
  have := congrArg (eval (fun m : PoleSrc ↦ if m = none then (1 : K) else 0)) h
  rw [map_zero, denP, map_prod, Finset.prod_eq_zero_iff] at this
  obtain ⟨s, -, hs⟩ := this
  rw [eval_wP] at hs
  apply hα
  have hz : linFormT J.π (midDir (srcEta fun m : PoleSrc ↦ if m = none then (1 : K) else 0) s) =
      0 := Finset.sum_eq_zero fun v _ ↦ by simp [midDir, srcEta]
  simpa [ThetaData.w, hz] using hs

/-- **`FourFaceRatio` from the shared-slot criterion.** If the shared-slot criterion holds at a
generic source point for the Theta faces `1..4` (shared slot `l_0`), then `J` satisfies
`FourFaceRatio` for every `LeadAdmissible` `L`. -/
theorem fourFaceRatio_of_genericSharedCrit [CharZero K] (hα : J.α ≠ 0)
    (hcrit : GenericSharedCrit J.faceP J.denP faces4 l0Slot) {L : MvPolynomial (Vertex 4) K}
    {a : ℕ} (hL : LeadAdmissible L a) : J.FourFaceRatio L a := by
  intro k N hak hNs hNh hpair
  obtain ⟨H', rfl⟩ := exists_rename_nonTop4 hNs
  obtain ⟨L', rfl⟩ := exists_rename_nonTop4 hL.top_free
  have hH' : H'.IsHomogeneous k :=
    (IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective).1 hNh
  have hL' : L'.IsHomogeneous a :=
    (IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective).1 hL.homog
  have hL'0 : L' ≠ 0 := by rintro rfl; exact hL.ne_zero (map_zero _)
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
  obtain ⟨κ, hκ⟩ := eq_C_mul_X_pow_mul_of_genericSharedCrit hcrit (i₀ := 1) (j₀ := 2)
    (by decide) (by decide) (by decide) hH' hL' hak hL'0 hpair'
  exact ⟨κ, by rw [hκ, map_mul, map_mul, rename_C, map_pow, rename_X]; rfl⟩

end ThetaData

/-! ### Part 3: the shared-slot criterion from one `15 × 15` determinant -/

theorem lagW3_ne_top4V : ∀ q : Fin 4, lagW3 q ≠ top4V := by decide

theorem mem_faces4 : ∀ j : Fin 5, j ∈ faces4 ↔ j ≠ 0 := by decide

theorem succAbove_ne_zero_of : ∀ (i : Fin 5) (q : Fin 4), i ≠ 0 → q ≠ 0 → i.succAbove q ≠ 0 := by
  decide

theorem exists_face_miss : ∀ (i : Fin 5) (v : Vertex 4), v ≠ top4V → Cube.weight v ≠ 3 →
    ∃ j' : Fin 5, j' ≠ 0 ∧ (Fin.insertNth i true v : Vertex 5) j' = false := by decide

/-- The slot of `Θ_s` in face `i`: `ins(i, 1, slotV i s) = [5] ∖ {s}`. -/
def slotV (i s : Fin 5) : Vertex 4 := Fin.removeNth i (fun k ↦ decide (k ≠ s))

theorem slotV_succAbove : ∀ (i : Fin 5) (q : Fin 4), slotV i (i.succAbove q) = lagW3 q := by
  decide

theorem slotV_self : ∀ i : Fin 5, slotV i i = top4V := by decide

/-- The coefficient `b^i_s` of `dΘ_s` in a face-`i` covector `a`. -/
def bCoef (a : NonTop4 → K) (i s : Fin 5) : K :=
  if h : slotV i s = top4V then 0 else a ⟨slotV i s, h⟩

theorem bCoef_self (a : NonTop4 → K) (i : Fin 5) : bCoef a i i = 0 := by
  simp [bCoef, slotV_self]

theorem bCoef_succAbove (a : NonTop4 → K) (i : Fin 5) (q : Fin 4) :
    bCoef a i (i.succAbove q) = a ⟨lagW3 q, lagW3_ne_top4V q⟩ := by
  have h : slotV i (i.succAbove q) ≠ top4V := by rw [slotV_succAbove]; revert q; decide
  unfold bCoef
  split_ifs with h0
  · exact absurd h0 h
  · congr 1
    exact Subtype.ext (slotV_succAbove i q)

theorem sum_nonTop4_weight3 {M : Type*} [AddCommMonoid M] (g : NonTop4 → M) :
    ∑ v : NonTop4, (if Cube.weight v.1 = 3 then g v else 0) =
      ∑ q : Fin 4, g ⟨lagW3 q, lagW3_ne_top4V q⟩ := by
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun v : NonTop4 ↦ Cube.weight v.1 = 3) =
      Finset.univ.map ⟨fun q : Fin 4 ↦ (⟨lagW3 q, lagW3_ne_top4V q⟩ : NonTop4),
        fun q q' h ↦ lagW3_injective (congrArg Subtype.val h)⟩ := by decide
  rw [hset, Finset.sum_map]
  rfl

namespace ThetaData

variable (J : ThetaData K)

/-- **Expansion of a face-`i` covector** at a source point: the direct part plus the `Θ` part. -/
theorem sum_jacQ_faceP (y : PoleSrc → K) (i : Fin 5) (a : NonTop4 → K) (m : PoleSrc) :
    ∑ v, a v * eval y (jacQ (J.faceP i) J.denP v m) =
      eval y J.denP ^ 2 * ∑ v : NonTop4,
          (if Cube.weight v.1 ≠ 3 ∧ some (Fin.insertNth i true v.1) = m then a v else 0) +
        ∑ s, bCoef a i s * eval y (J.thetaJac s m) := by
  have hterm : ∀ v : NonTop4, a v * eval y (jacQ (J.faceP i) J.denP v m) =
      (if Cube.weight v.1 = 3 then
        a v * eval y (J.thetaJac (missCoord (Fin.insertNth i true v.1)) m) else 0) +
      eval y J.denP ^ 2 *
        (if Cube.weight v.1 ≠ 3 ∧ some (Fin.insertNth i true v.1) = m then a v else 0) := by
    intro v
    rw [jacQ_faceP]
    by_cases h3 : Cube.weight v.1 = 3
    · simp [h3]
    · simp only [h3, ↓reduceIte, map_mul, map_pow, pderiv_X, Pi.single_apply, ne_eq,
        not_false_eq_true, true_and, zero_add]
      split_ifs <;> simp_all [mul_comm]
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_nonTop4_weight3, add_comm]
  congr 1
  rw [Fin.sum_univ_succAbove _ i, bCoef_self, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [bCoef_succAbove, missCoord_insertNth_lagW3]

theorem sum_direct_eq_zero (i : Fin 5) (a : NonTop4 → K) {M : Vertex 5} (hM : M i = false) :
    ∑ v : NonTop4,
      (if Cube.weight v.1 ≠ 3 ∧ some (Fin.insertNth i true v.1) = some M then a v else 0) = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    have := congrFun (Option.some_injective _ h) i
    rw [Fin.insertNth_apply_same, hM] at this
    exact absurd this (by decide)

theorem sum_direct_eq_self (i : Fin 5) (a : NonTop4 → K) (v : NonTop4)
    (hv : Cube.weight v.1 ≠ 3) :
    ∑ v' : NonTop4, (if Cube.weight v'.1 ≠ 3 ∧ some (Fin.insertNth i true v'.1 : Vertex 5) =
      some (Fin.insertNth i true v.1 : Vertex 5) then a v' else 0) =
      a v := by
  rw [Finset.sum_eq_single v]
  · rw [ite_eq_left ⟨hv, rfl⟩]
  · intro v' _ hne
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    apply hne
    apply Subtype.ext
    have := congrArg (Fin.removeNth i) (Option.some_injective _ h)
    simpa using this
  · simp

end ThetaData

/-- The columns of the `15 × 15` matrix: face `colF c`, slot `colS c` (all `(i, s)` with
`i ∈ {1..4}`, `s ≠ i`, except `(1, 0)`). -/
def colF : Fin 15 → Fin 5 := ![1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4]

def colS : Fin 15 → Fin 5 := ![2, 3, 4, 0, 1, 3, 4, 0, 1, 2, 4, 0, 1, 2, 3]

/-- The singleton `{a}` of the 5-cube. -/
def sing5 (a : Fin 5) : Vertex 5 := fun k ↦ decide (k = a)

/-- The edge `[5] ∖ {a, b}` of the 5-cube. -/
def edge5 (a b : Fin 5) : Vertex 5 := fun k ↦ !(decide (k = a) || decide (k = b))

/-- The rows: the source coordinate `rowM r` compared between faces `rowI r` and `rowJ r`.
Rows `0..5` are the edge rows `(E)`, rows `6..14` the singleton rows `(L)`. -/
def rowM : Fin 15 → Vertex 5 := ![edge5 1 2, edge5 1 3, edge5 1 4, edge5 2 3, edge5 2 4,
  edge5 3 4, sing5 4, sing5 4, sing5 3, sing5 3, sing5 2, sing5 2, sing5 1, sing5 1, sing5 0]

def rowI : Fin 15 → Fin 5 := ![1, 1, 1, 2, 2, 3, 1, 1, 1, 1, 1, 1, 2, 2, 1]

def rowJ : Fin 15 → Fin 5 := ![2, 3, 4, 3, 4, 4, 2, 3, 2, 4, 3, 4, 3, 4, 4]

/-- `1` if `a = b`, else `0`. -/
def indK (a b : Fin 5) : K := if a = b then 1 else 0

theorem rowData_spec : ∀ r : Fin 15, rowM r (rowI r) = false ∧ rowM r (rowJ r) = false ∧
    rowI r ∈ faces4 ∧ rowJ r ∈ faces4 := by decide

theorem col_exists : ∀ i s : Fin 5, i ∈ faces4 → s ≠ i → (i, s) ≠ (1, 0) →
    ∃ c : Fin 15, colF c = i ∧ colS c = s := by decide

/-- The row sum of a face: `∑_c [colF c = f] T(colS c) x_c = ∑_s b f s T s − b 1 0 T 0`. -/
theorem sum_col (T : Fin 5 → K) (b : Fin 5 → Fin 5 → K) (hb : ∀ i, b i i = 0) (f : Fin 5)
    (hf : f ∈ faces4) :
    ∑ c : Fin 15, indK (colF c) f * T (colS c) *
        (b (colF c) (colS c) - if colS c = 0 then b 1 0 else 0) =
      ∑ s, b f s * T s - b 1 0 * T 0 := by
  have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
  simp only [faces4, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
  · simp [Fin.sum_univ_succ, colF, colS, indK, h1, h2, h3, h4]
    ring

namespace ThetaData

variable (J : ThetaData K)

/-- **The `15 × 15` matrix** of the Lemma-3 system on the columns other than `(1, 0)`, in the
source variables: entry `(r, c)` is the coefficient of `b^{colF c}_{colS c}` in
row `r`. -/
def bMat : Matrix (Fin 15) (Fin 15) (MvPolynomial PoleSrc K) := fun r c ↦
  C (indK (colF c) (rowI r) - indK (colF c) (rowJ r)) * J.thetaJac (colS c) (some (rowM r))

/-- **The shared-slot criterion at a point where `denP` and `det bMat` do not vanish.** -/
theorem sharedCrit_of_det (y : PoleSrc → K) (hden : eval y J.denP ≠ 0)
    (hdet : (J.bMat.map (eval y)).det ≠ 0) :
    SharedCrit J.faceP J.denP faces4 l0Slot y := by
  intro a hsys
  set T : Fin 5 → PoleSrc → K := fun s m ↦ eval y (J.thetaJac s m) with hT
  set b : Fin 5 → Fin 5 → K := fun i s ↦ bCoef (a i) i s with hb
  have hbd : ∀ i, b i i = 0 := fun i ↦ bCoef_self _ i
  have hexp := J.sum_jacQ_faceP y
  -- the row equations
  have hrow : ∀ r : Fin 15, ∑ s, b (rowI r) s * T s (some (rowM r)) =
      ∑ s, b (rowJ r) s * T s (some (rowM r)) := by
    intro r
    obtain ⟨hMi, hMj, hi, hj⟩ := rowData_spec r
    have h := hsys _ hi _ hj (some (rowM r))
    rw [hexp, hexp, sum_direct_eq_zero _ _ hMi, sum_direct_eq_zero _ _ hMj] at h
    simpa using h
  -- the reduced vector is in the kernel
  set x : Fin 15 → K := fun c ↦ b (colF c) (colS c) - if colS c = 0 then b 1 0 else 0 with hx
  have hker : Matrix.mulVec (J.bMat.map (eval y)) x = 0 := by
    funext r
    obtain ⟨-, -, hi, hj⟩ := rowData_spec r
    have hsum : ∀ c, (J.bMat.map (eval y)) r c * x c =
        indK (colF c) (rowI r) * T (colS c) (some (rowM r)) * x c -
          indK (colF c) (rowJ r) * T (colS c) (some (rowM r)) * x c := by
      intro c
      simp only [Matrix.map_apply, bMat, map_mul, eval_C, hT]
      ring
    simp only [Matrix.mulVec, dotProduct, hsum, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [sum_col (fun s ↦ T s (some (rowM r))) b hbd _ hi,
      sum_col (fun s ↦ T s (some (rowM r))) b hbd _ hj, hrow r]
    ring
  have hx0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hker
  -- the values of `b`
  have hbv : ∀ i ∈ faces4, ∀ s, b i s = if s = 0 then b 1 0 else 0 := by
    intro i hi s
    by_cases hsi : s = i
    · subst hsi
      rw [hbd, ite_eq_right]
      rintro rfl
      exact absurd hi (by decide)
    by_cases h10 : (i, s) = (1, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
      simp
    obtain ⟨c, rfl, rfl⟩ := col_exists i s hi hsi h10
    have := congrFun hx0 c
    simp only [hx, Pi.zero_apply] at this
    linear_combination this
  have hsumb : ∀ i ∈ faces4, ∀ m, ∑ s, b i s * T s m = b 1 0 * T 0 m := by
    intro i hi m
    simp_rw [hbv i hi, ite_mul, zero_mul]
    simp
  intro i hi j hj v
  have hi0 : i ≠ 0 := by revert hi; decide +revert
  have hj0 : j ≠ 0 := by revert hj; decide +revert
  by_cases hw : Cube.weight v.1 = 3
  · obtain ⟨q, hq⟩ := (by decide : ∀ v : Vertex 4, Cube.weight v = 3 → ∃ q, v = lagW3 q) v.1 hw
    have hv : v = ⟨lagW3 q, lagW3_ne_top4V q⟩ := Subtype.ext hq
    have hai : ∀ i', a i' v = b i' (i'.succAbove q) := by
      intro i'
      simp only [hb, bCoef_succAbove, hv]
    by_cases hq0 : q = 0
    · subst hq0
      have hvl : v = l0Slot := hv
      rw [ite_eq_left hvl, ← hvl, hai i, hai j, Fin.succAbove_ne_zero_zero hi0,
        Fin.succAbove_ne_zero_zero hj0, hbv i hi 0, hbv j hj 0]
    · have hvl : v ≠ l0Slot := by
        rw [hv]
        intro h
        exact hq0 (lagW3_injective (congrArg Subtype.val h))
      rw [ite_eq_right hvl, hai i, hbv i hi,
        ite_eq_right fun h ↦ succAbove_ne_zero_of i q hi0 hq0 h]
  · have hvl : v ≠ l0Slot := by
      rintro rfl
      exact hw (by decide)
    rw [ite_eq_right hvl]
    obtain ⟨j', hj'0, hj'i⟩ := exists_face_miss i v.1 v.2 hw
    have hj' : j' ∈ faces4 := (mem_faces4 j').2 hj'0
    have h := hsys i hi j' hj' (some (Fin.insertNth i true v.1))
    rw [hexp, hexp, sum_direct_eq_zero _ _ hj'i, sum_direct_eq_self _ _ v hw,
      hsumb i hi, hsumb j' hj'] at h
    have h2 : eval y J.denP ^ 2 * a i v = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hden)

/-- **Generic shared-slot criterion** from one nonzero polynomial `denP · det bMat`. -/
theorem genericSharedCrit_of_ne_zero (hE : J.denP * J.bMat.det ≠ 0) :
    GenericSharedCrit J.faceP J.denP faces4 l0Slot := by
  refine ⟨_, hE, fun y hy ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff, RingHom.map_det] at hy
  exact J.sharedCrit_of_det y hy.1 hy.2

end ThetaData


/-! ### Part 4: the entries at the origin point `η*` (Lemma O) -/

/-- Evaluation of a linear form. -/
theorem eval_of_isHomogeneous_one {σ : Type*} [Fintype σ] [DecidableEq σ] {G : MvPolynomial σ K}
    (hG : G.IsHomogeneous 1) (z : σ → K) :
    eval z G = ∑ w, G.coeff (Finsupp.single w 1) * z w := by
  have hmem : G ∈ homogeneousSubmodule σ K 1 := hG
  rw [homogeneousSubmodule_one_eq_span_X] at hmem
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  simp only [map_sum, smul_eval, eval_X, coeff_sum, coeff_smul, coeff_X, smul_eq_mul,
    Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- The derivative of a quadric at a point on a coordinate axis: a coefficient. -/
theorem eval_pderiv_axis {σ : Type*} [Fintype σ] [DecidableEq σ] {F : MvPolynomial σ K}
    (hF : F.IsHomogeneous 2) (u u' : σ) (e : K) :
    eval (fun w ↦ if w = u' then e else 0) (pderiv u F) =
      F.coeff (Finsupp.single u' 1 + Finsupp.single u 1) *
        (((Finsupp.single u' 1 u : ℕ) : K) + 1) * e := by
  rw [eval_of_isHomogeneous_one hF.pderiv]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, coeff_pderiv]

/-- The linear polynomial `ℓ_c` is homogeneous of degree `1`. -/
theorem linPolyT_isHomogeneous (c : Vertex 4 → K) : (linPolyT c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun v _ ↦ isHomogeneous_C_mul_X (c v) v

theorem pderiv_linPolyT (c : Vertex 4 → K) (u : Vertex 4) : pderiv u (linPolyT c) = C (c u) := by
  simp [linPolyT, pderiv_X, Pi.single_apply]

/-- The origin point `η*` of the certificate: `t = 1`, `e_01 = -2`, `e_23 = -1`, all other
coordinates `0`. -/
def ystar : PoleSrc → K
  | none => 1
  | some M => if M = edge5 0 1 then -2 else if M = edge5 2 3 then -1 else 0

/-- The weight-3 slot of `z_s` carrying the nonzero edge at `η*`. -/
def rIdx : Fin 5 → Fin 4 := ![0, 0, 2, 2, 0]

/-- The value of that edge. -/
def eVal (s : Fin 5) : K := if s = 0 ∨ s = 1 then -2 else if s = 2 ∨ s = 3 then -1 else 0

theorem midDir_star_table : ∀ (s : Fin 5) (w : Vertex 4),
    ((w = bot4V ∨ w = top4V) → w ≠ lagW3 (rIdx s)) ∧
    (¬(w = bot4V ∨ w = top4V) →
      ((Fin.insertNth s false w : Vertex 5) = edge5 0 1 ↔
        (w = lagW3 (rIdx s) ∧ (s = 0 ∨ s = 1))) ∧
      ((Fin.insertNth s false w : Vertex 5) = edge5 2 3 ↔
        (w = lagW3 (rIdx s) ∧ (s = 2 ∨ s = 3)))) := by decide

theorem midDir_star (s : Fin 5) (w : Vertex 4) :
    midDir (srcEta (ystar (K := K))) s w = if w = lagW3 (rIdx s) then eVal s else 0 := by
  obtain ⟨h1, h2⟩ := midDir_star_table s w
  unfold midDir srcEta ystar eVal
  dsimp only
  by_cases hbt : w = bot4V ∨ w = top4V
  · rw [ite_eq_left hbt, ite_eq_right (h1 hbt)]
  rw [ite_eq_right hbt]
  obtain ⟨h01, h23⟩ := h2 hbt
  by_cases hw : w = lagW3 (rIdx s)
  · subst hw
    rw [ite_eq_left rfl]
    simp only [true_and] at h01 h23
    by_cases hs : s = 0 ∨ s = 1
    · rw [ite_eq_left (h01.2 hs), ite_eq_left hs]
    · have hs' : ¬(Fin.insertNth s false (lagW3 (rIdx s)) : Vertex 5) = edge5 0 1 :=
        fun h ↦ hs (h01.1 h)
      rw [ite_eq_right hs', ite_eq_right hs]
      by_cases hs2 : s = 2 ∨ s = 3
      · rw [ite_eq_left (h23.2 hs2), ite_eq_left hs2]
      · rw [ite_eq_right fun h ↦ hs2 (h23.1 h), ite_eq_right hs2]
  · rw [ite_eq_right hw, ite_eq_right fun h ↦ hw (h01.1 h).1,
      ite_eq_right fun h ↦ hw (h23.1 h).1]

theorem eval_pderiv_zP (y : PoleSrc → K) (s : Fin 5) (v : Vertex 4) (M : Vertex 5) :
    eval y (pderiv (some M) (zP s v)) =
      if ¬(v = bot4V ∨ v = top4V) ∧ (Fin.insertNth s false v : Vertex 5) = M then 1 else 0 := by
  unfold zP
  by_cases hbt : v = bot4V ∨ v = top4V
  · simp [hbt]
  · simp only [hbt, ↓reduceIte, pderiv_X, Pi.single_apply, not_false_eq_true, true_and,
      Option.some.injEq]
    split_ifs <;> simp_all [eq_comm]

/-- The derivatives in a coordinate `η_M` vanish when `M` contains `s`. -/
theorem sum_ind_eq_zero (f : Vertex 4 → K) (s : Fin 5) {M : Vertex 5} (hM : M s = true) :
    ∑ v, f v * (if ¬(v = bot4V ∨ v = top4V) ∧ (Fin.insertNth s false v : Vertex 5) = M
      then (1 : K) else 0) = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by
    rw [ite_eq_right, mul_zero]
    rintro ⟨-, h⟩
    have := congrFun h s
    rw [Fin.insertNth_apply_same, hM] at this
    exact absurd this (by decide)

theorem sum_ind_eq_self (f : Vertex 4 → K) (s : Fin 5) {v₀ : Vertex 4}
    (h₀ : ¬(v₀ = bot4V ∨ v₀ = top4V)) :
    ∑ v, f v * (if ¬(v = bot4V ∨ v = top4V) ∧
      (Fin.insertNth s false v : Vertex 5) = Fin.insertNth s false v₀ then (1 : K) else 0) =
      f v₀ := by
  rw [Finset.sum_eq_single v₀]
  · rw [ite_eq_left ⟨h₀, rfl⟩, mul_one]
  · intro v _ hne
    rw [ite_eq_right, mul_zero]
    rintro ⟨-, h⟩
    apply hne
    have := congrArg (Fin.removeNth s) h
    simpa using this
  · simp

namespace ThetaData

variable (J : ThetaData K)

theorem eval_pderiv_wP (y : PoleSrc → K) (s : Fin 5) (M : Vertex 5) :
    eval y (pderiv (some M) (J.wP s)) = ∑ v, J.π v * eval y (pderiv (some M) (zP s v)) := by
  simp [wP, pderiv_X]

theorem eval_pderiv_nP (y : PoleSrc → K) (s : Fin 5) (M : Vertex 5) :
    eval y (pderiv (some M) (J.nP s)) = ∑ v, (y none * J.ζ v +
      eval (midDir (srcEta y) s) (pderiv v J.R2)) * eval y (pderiv (some M) (zP s v)) := by
  have ha := derivation_aeval
    (pderiv (some M) : Derivation K (MvPolynomial PoleSrc K) (MvPolynomial PoleSrc K)) (zP s) J.R2
  unfold nP
  rw [map_add, ha, Derivation.leibniz, pderiv_X]
  simp only [map_add, map_mul, smul_eq_mul, map_sum, eval_X, eval_C, pderiv_C_mul,
    Pi.single_apply, reduceCtorEq, ↓reduceIte, map_zero,
    GlobalO1LevelIdeal.eval_aeval_eq, eval_zP, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  rw [mul_zero, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by ring

theorem eval_pderiv_drPoly (z : Vertex 4 → K) (u : Vertex 4) :
    eval z (pderiv u J.drPoly) =
      J.α * eval z (pderiv u J.R2) - (J.π u * linFormT J.ζ z + linFormT J.π z * J.ζ u) := by
  simp only [drPoly, map_sub, Derivation.leibniz, pderiv_C, pderiv_linPolyT, smul_eq_mul, mul_zero,
    add_zero,
    map_mul, map_add, eval_C, eval_linPolyT]
  ring

theorem drPoly_isHomogeneous {T : Finset (Fin 4)} {A2Q A2R : Finset (Vertex 4)}
    (hJ : J.AdmissibleCell123 T A2Q A2R) : J.drPoly.IsHomogeneous 2 :=
  (hJ.R2_homog.C_mul J.α).sub ((linPolyT_isHomogeneous J.π).mul (linPolyT_isHomogeneous J.ζ))

/-- The `X_{s_q} X_{l_r}` coefficient of `Dr`. -/
def drC (q r : Fin 4) : K := J.drPoly.coeff (Finsupp.single (singV q) 1 + Finsupp.single (lagW3 r) 1)

variable {T : Finset (Fin 4)} {A2Q A2R : Finset (Vertex 4)}

theorem zstar_eq (s : Fin 5) :
    midDir (srcEta (ystar (K := K))) s = fun w ↦ if w = lagW3 (rIdx s) then eVal s else 0 :=
  funext (midDir_star s)

theorem linFormT_star (c : Vertex 4 → K) (s : Fin 5) :
    linFormT c (midDir (srcEta (ystar (K := K))) s) = c (lagW3 (rIdx s)) * eVal s := by
  simp [linFormT, zstar_eq]

theorem eval_wP_star (hJ : J.AdmissibleCell123 T A2Q A2R) (s : Fin 5) :
    eval ystar (J.wP s) = J.α := by
  rw [eval_wP, ThetaData.w, linFormT_star, hJ.pi_lagW3]
  simp [ystar]

theorem eval_denP'_star (hJ : J.AdmissibleCell123 T A2Q A2R) (s : Fin 5) :
    eval ystar (J.denP' s) = J.α ^ 4 := by
  rw [denP', map_prod, Finset.prod_congr rfl fun s' _ ↦ J.eval_wP_star hJ s', Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ s)]
  rfl

theorem eval_denP_star (hJ : J.AdmissibleCell123 T A2Q A2R) : eval ystar J.denP = J.α ^ 5 := by
  rw [denP, map_prod, Finset.prod_congr rfl fun s' _ ↦ J.eval_wP_star hJ s', Finset.prod_const]
  rfl

theorem eval_R2_star (hJ : J.AdmissibleCell123 T A2Q A2R) (s : Fin 5) :
    eval (midDir (srcEta (ystar (K := K))) s) J.R2 = 0 := by
  refine hJ.eval_R2_pureW3 _ fun v hv ↦ ?_
  rw [midDir_star, ite_eq_right]
  rintro rfl
  exact hv (by revert s; decide)

theorem eval_nP_star (hJ : J.AdmissibleCell123 T A2Q A2R) (s : Fin 5) :
    eval ystar (J.nP s) = J.ζ (lagW3 (rIdx s)) * eVal s := by
  rw [eval_nP, linFormT_star, J.eval_R2_star hJ]
  simp [ystar]

/-- **The entries at `η*` in a coordinate containing `s`** vanish. -/
theorem thetaJac_star_zero (s : Fin 5) {M : Vertex 5} (hM : M s = true) :
    eval ystar (J.thetaJac s (some M)) = 0 := by
  rw [thetaJac_eq, map_mul, map_sub, map_mul, map_mul, eval_pderiv_wP, eval_pderiv_nP]
  simp only [eval_pderiv_zP]
  rw [sum_ind_eq_zero _ s hM, sum_ind_eq_zero _ s hM]
  ring

/-- **The entries at `η*` in a coordinate `η_{ins(s,0,v₀)}`** (Lemma O). -/
theorem thetaJac_star (hJ : J.AdmissibleCell123 T A2Q A2R) (s : Fin 5) {v₀ : Vertex 4}
    (h₀ : ¬(v₀ = bot4V ∨ v₀ = top4V)) :
    eval ystar (J.thetaJac s (some (Fin.insertNth s false v₀))) =
      -(J.α ^ 4) ^ 2 * (J.α * J.ζ v₀ +
        eval (midDir (srcEta (ystar (K := K))) s) (pderiv v₀ J.drPoly)) := by
  rw [thetaJac_eq, map_mul, map_sub, map_mul, map_mul, eval_pderiv_wP, eval_pderiv_nP]
  simp only [eval_pderiv_zP]
  rw [sum_ind_eq_self _ s h₀, sum_ind_eq_self _ s h₀, map_neg, map_pow, J.eval_denP'_star hJ,
    J.eval_wP_star hJ, J.eval_nP_star hJ, eval_pderiv_drPoly, linFormT_star, linFormT_star,
    hJ.pi_lagW3]
  simp only [ystar]
  ring

/-- The singleton entries at `η*`: `-α⁸ · Dr_{q, r_s} · e_s`. -/
theorem thetaJac_star_sing (hJ : J.AdmissibleCell123 T A2Q A2R) (s : Fin 5) (q : Fin 4) :
    eval ystar (J.thetaJac s (some (Fin.insertNth s false (singV q)))) =
      -(J.α ^ 4) ^ 2 * (J.drC q (rIdx s) * eVal s) := by
  rw [J.thetaJac_star hJ s (by revert q; decide), hJ.zeta_singV, zstar_eq,
    eval_pderiv_axis (J.drPoly_isHomogeneous hJ)]
  have h0 : (Finsupp.single (lagW3 (rIdx s)) 1 : Vertex 4 →₀ ℕ) (singV q) = 0 :=
    Finsupp.single_eq_of_ne (by revert q s; decide)
  simp only [h0, Nat.cast_zero, zero_add, mul_one, mul_zero, drC]
  rw [add_comm (Finsupp.single (lagW3 (rIdx s)) 1)]

/-- The edge entries at `η*`: `-α⁸ · α ζ_{l_r}`. -/
theorem thetaJac_star_edge (hJ : J.AdmissibleCell123 T A2Q A2R) (s : Fin 5) (r : Fin 4) :
    eval ystar (J.thetaJac s (some (Fin.insertNth s false (lagW3 r)))) =
      -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 r)) := by
  rw [J.thetaJac_star hJ s (by revert r; decide), zstar_eq,
    eval_pderiv_axis (J.drPoly_isHomogeneous hJ)]
  have hc : J.drPoly.coeff (Finsupp.single (lagW3 (rIdx s)) 1 + Finsupp.single (lagW3 r) 1) = 0 := by
    have h := coeff_layerRestrict 3 J.drPoly
      (Finsupp.single (lagW3 (rIdx s)) 1 + Finsupp.single (lagW3 r) 1)
    have hsupp : ∀ v ∈ (Finsupp.single (lagW3 (rIdx s)) 1 + Finsupp.single (lagW3 r) 1).support,
        Cube.weight v = 3 := by
      intro v hv
      rcases Finset.mem_union.1 (Finsupp.support_add hv) with h1 | h1 <;>
      · rw [Finsupp.mem_support_iff] at h1
        by_contra hne
        apply h1
        rw [Finsupp.single_apply, ite_eq_right]
        rintro rfl
        exact hne (weight_lagW3 _)
    rw [hJ.drPoly_pureW3, ite_eq_left hsupp] at h
    simpa using h.symm
  rw [hc]
  ring

end ThetaData


/-! ### Part 5: the kernel of the `15 × 15` matrix at `η*` (the determinant certificate) -/

theorem col_unique : ∀ c c' : Fin 15, colF c = colF c' → colS c = colS c' → c = c' := by decide

theorem no_col_10 : ∀ c : Fin 15, ¬(colF c = 1 ∧ colS c = 0) := by decide

theorem no_col_diag : ∀ (c : Fin 15) (i : Fin 5), ¬(colF c = i ∧ colS c = i) := by decide

namespace ThetaData

variable (J : ThetaData K) {T : Finset (Fin 4)} {A2Q A2R : Finset (Vertex 4)}

/-- **The kernel of `bMat` at `η*` is trivial** when the certificate factors do not vanish
(Lemma 5 of draft 2, in kernel form; the elimination uses `D30` once, `D32` once, `D22`,
`D00`, `z1 D10 - z2 D20` and `Q2`). -/
theorem bMat_star_ker [CharZero K] (hJ : J.AdmissibleCell123 T A2Q A2R)
    (h00 : J.drC 0 0 ≠ 0) (h22 : J.drC 2 2 ≠ 0) (h30 : J.drC 3 0 ≠ 0) (h32 : J.drC 3 2 ≠ 0)
    (hlin : J.ζ (lagW3 1) * J.drC 1 0 - J.ζ (lagW3 2) * J.drC 2 0 ≠ 0)
    (hQ : J.drC 0 2 * J.drC 1 0 + J.drC 1 0 * J.drC 1 2 + J.drC 0 2 * J.drC 2 0 +
      J.drC 1 2 * J.drC 2 0 - J.drC 0 0 * J.drC 2 2 ≠ 0)
    (x : Fin 15 → K) (hx : Matrix.mulVec (J.bMat.map (eval ystar)) x = 0) : x = 0 := by
  have hα := hJ.alpha_ne
  have hz1 : J.ζ (lagW3 1) ≠ 0 := (hJ.zeta_lagW3 1).2 (by decide)
  have hz2 : J.ζ (lagW3 2) ≠ 0 := (hJ.zeta_lagW3 2).2 (by decide)
  have hz3 : J.ζ (lagW3 3) ≠ 0 := (hJ.zeta_lagW3 3).2 (by decide)
  have hP : (J.α ^ 4) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hα)
  have c0 : ∀ {c t : K}, c ≠ 0 → c * t = 0 → t = 0 := fun hc h ↦ (mul_eq_zero.1 h).resolve_left hc
  set b : Fin 5 → Fin 5 → K := fun f s ↦ ∑ c, if colF c = f ∧ colS c = s then x c else 0 with hbdef
  have hxb : ∀ c, x c = b (colF c) (colS c) := by
    intro c
    simp only [hbdef]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact absurd (col_unique _ _ h1 h2) hne
    · simp
  have hb10 : b 1 0 = 0 := Finset.sum_eq_zero fun c _ ↦ by
    rw [ite_eq_right_iff]; exact fun h ↦ absurd h (no_col_10 c)
  have hbd : ∀ i, b i i = 0 := fun i ↦ Finset.sum_eq_zero fun c _ ↦ by
    rw [ite_eq_right_iff]; exact fun h ↦ absurd h (no_col_diag c i)
  have hx' : ∀ c, x c = b (colF c) (colS c) - (if colS c = 0 then b 1 0 else 0) := by
    intro c
    rw [hb10, ite_self, sub_zero]
    exact hxb c
  have hrow : ∀ r : Fin 15, ∑ s, b (rowI r) s * eval ystar (J.thetaJac s (some (rowM r))) =
      ∑ s, b (rowJ r) s * eval ystar (J.thetaJac s (some (rowM r))) := by
    intro r
    obtain ⟨-, -, hi, hj⟩ := rowData_spec r
    have h := congrFun hx r
    have hsum : ∀ c, (J.bMat.map (eval ystar)) r c * x c =
        indK (colF c) (rowI r) * eval ystar (J.thetaJac (colS c) (some (rowM r))) *
            (b (colF c) (colS c) - if colS c = 0 then b 1 0 else 0) -
          indK (colF c) (rowJ r) * eval ystar (J.thetaJac (colS c) (some (rowM r))) *
            (b (colF c) (colS c) - if colS c = 0 then b 1 0 else 0) := by
      intro c
      rw [← hx' c]
      simp only [Matrix.map_apply, bMat, map_mul, eval_C]
      ring
    simp only [Matrix.mulVec, dotProduct, hsum, Finset.sum_sub_distrib, Pi.zero_apply] at h
    rw [sum_col (fun s ↦ eval ystar (J.thetaJac s (some (rowM r)))) b hbd _ hi,
      sum_col (fun s ↦ eval ystar (J.thetaJac s (some (rowM r)))) b hbd _ hj] at h
    linear_combination h
  have t0s0 : eval ystar (J.thetaJac 0 (some (sing5 0))) = 0 := J.thetaJac_star_zero 0 (by decide)
  have t1s0 : eval ystar (J.thetaJac 1 (some (sing5 0))) = -(J.α ^ 4) ^ 2 * (J.drC 0 0 * (-2)) := by
    rw [show (sing5 0 : Vertex 5) = Fin.insertNth 1 false (singV 0) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t2s0 : eval ystar (J.thetaJac 2 (some (sing5 0))) = -(J.α ^ 4) ^ 2 * (J.drC 0 2 * (-1)) := by
    rw [show (sing5 0 : Vertex 5) = Fin.insertNth 2 false (singV 0) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t3s0 : eval ystar (J.thetaJac 3 (some (sing5 0))) = -(J.α ^ 4) ^ 2 * (J.drC 0 2 * (-1)) := by
    rw [show (sing5 0 : Vertex 5) = Fin.insertNth 3 false (singV 0) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t4s0 : eval ystar (J.thetaJac 4 (some (sing5 0))) = 0 := by
    rw [show (sing5 0 : Vertex 5) = Fin.insertNth 4 false (singV 0) by decide,
      J.thetaJac_star_sing hJ]
    simp [eVal]
  have t0s1 : eval ystar (J.thetaJac 0 (some (sing5 1))) = -(J.α ^ 4) ^ 2 * (J.drC 0 0 * (-2)) := by
    rw [show (sing5 1 : Vertex 5) = Fin.insertNth 0 false (singV 0) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t1s1 : eval ystar (J.thetaJac 1 (some (sing5 1))) = 0 := J.thetaJac_star_zero 1 (by decide)
  have t2s1 : eval ystar (J.thetaJac 2 (some (sing5 1))) = -(J.α ^ 4) ^ 2 * (J.drC 1 2 * (-1)) := by
    rw [show (sing5 1 : Vertex 5) = Fin.insertNth 2 false (singV 1) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t3s1 : eval ystar (J.thetaJac 3 (some (sing5 1))) = -(J.α ^ 4) ^ 2 * (J.drC 1 2 * (-1)) := by
    rw [show (sing5 1 : Vertex 5) = Fin.insertNth 3 false (singV 1) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t4s1 : eval ystar (J.thetaJac 4 (some (sing5 1))) = 0 := by
    rw [show (sing5 1 : Vertex 5) = Fin.insertNth 4 false (singV 1) by decide,
      J.thetaJac_star_sing hJ]
    simp [eVal]
  have t0s2 : eval ystar (J.thetaJac 0 (some (sing5 2))) = -(J.α ^ 4) ^ 2 * (J.drC 1 0 * (-2)) := by
    rw [show (sing5 2 : Vertex 5) = Fin.insertNth 0 false (singV 1) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t1s2 : eval ystar (J.thetaJac 1 (some (sing5 2))) = -(J.α ^ 4) ^ 2 * (J.drC 1 0 * (-2)) := by
    rw [show (sing5 2 : Vertex 5) = Fin.insertNth 1 false (singV 1) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t2s2 : eval ystar (J.thetaJac 2 (some (sing5 2))) = 0 := J.thetaJac_star_zero 2 (by decide)
  have t3s2 : eval ystar (J.thetaJac 3 (some (sing5 2))) = -(J.α ^ 4) ^ 2 * (J.drC 2 2 * (-1)) := by
    rw [show (sing5 2 : Vertex 5) = Fin.insertNth 3 false (singV 2) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t4s2 : eval ystar (J.thetaJac 4 (some (sing5 2))) = 0 := by
    rw [show (sing5 2 : Vertex 5) = Fin.insertNth 4 false (singV 2) by decide,
      J.thetaJac_star_sing hJ]
    simp [eVal]
  have t0s3 : eval ystar (J.thetaJac 0 (some (sing5 3))) = -(J.α ^ 4) ^ 2 * (J.drC 2 0 * (-2)) := by
    rw [show (sing5 3 : Vertex 5) = Fin.insertNth 0 false (singV 2) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t1s3 : eval ystar (J.thetaJac 1 (some (sing5 3))) = -(J.α ^ 4) ^ 2 * (J.drC 2 0 * (-2)) := by
    rw [show (sing5 3 : Vertex 5) = Fin.insertNth 1 false (singV 2) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t2s3 : eval ystar (J.thetaJac 2 (some (sing5 3))) = -(J.α ^ 4) ^ 2 * (J.drC 2 2 * (-1)) := by
    rw [show (sing5 3 : Vertex 5) = Fin.insertNth 2 false (singV 2) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t3s3 : eval ystar (J.thetaJac 3 (some (sing5 3))) = 0 := J.thetaJac_star_zero 3 (by decide)
  have t4s3 : eval ystar (J.thetaJac 4 (some (sing5 3))) = 0 := by
    rw [show (sing5 3 : Vertex 5) = Fin.insertNth 4 false (singV 3) by decide,
      J.thetaJac_star_sing hJ]
    simp [eVal]
  have t0s4 : eval ystar (J.thetaJac 0 (some (sing5 4))) = -(J.α ^ 4) ^ 2 * (J.drC 3 0 * (-2)) := by
    rw [show (sing5 4 : Vertex 5) = Fin.insertNth 0 false (singV 3) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t1s4 : eval ystar (J.thetaJac 1 (some (sing5 4))) = -(J.α ^ 4) ^ 2 * (J.drC 3 0 * (-2)) := by
    rw [show (sing5 4 : Vertex 5) = Fin.insertNth 1 false (singV 3) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t2s4 : eval ystar (J.thetaJac 2 (some (sing5 4))) = -(J.α ^ 4) ^ 2 * (J.drC 3 2 * (-1)) := by
    rw [show (sing5 4 : Vertex 5) = Fin.insertNth 2 false (singV 3) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t3s4 : eval ystar (J.thetaJac 3 (some (sing5 4))) = -(J.α ^ 4) ^ 2 * (J.drC 3 2 * (-1)) := by
    rw [show (sing5 4 : Vertex 5) = Fin.insertNth 3 false (singV 3) by decide,
      J.thetaJac_star_sing hJ]
    simp [rIdx, eVal]
  have t4s4 : eval ystar (J.thetaJac 4 (some (sing5 4))) = 0 := J.thetaJac_star_zero 4 (by decide)
  have t0e12 : eval ystar (J.thetaJac 0 (some (edge5 1 2))) = 0 := J.thetaJac_star_zero 0 (by decide)
  have t1e12 : eval ystar (J.thetaJac 1 (some (edge5 1 2))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 1)) := by
    rw [show (edge5 1 2 : Vertex 5) = Fin.insertNth 1 false (lagW3 1) by decide,
      J.thetaJac_star_edge hJ]
  have t2e12 : eval ystar (J.thetaJac 2 (some (edge5 1 2))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 1)) := by
    rw [show (edge5 1 2 : Vertex 5) = Fin.insertNth 2 false (lagW3 1) by decide,
      J.thetaJac_star_edge hJ]
  have t3e12 : eval ystar (J.thetaJac 3 (some (edge5 1 2))) = 0 := J.thetaJac_star_zero 3 (by decide)
  have t4e12 : eval ystar (J.thetaJac 4 (some (edge5 1 2))) = 0 := J.thetaJac_star_zero 4 (by decide)
  have t0e13 : eval ystar (J.thetaJac 0 (some (edge5 1 3))) = 0 := J.thetaJac_star_zero 0 (by decide)
  have t1e13 : eval ystar (J.thetaJac 1 (some (edge5 1 3))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 2)) := by
    rw [show (edge5 1 3 : Vertex 5) = Fin.insertNth 1 false (lagW3 2) by decide,
      J.thetaJac_star_edge hJ]
  have t2e13 : eval ystar (J.thetaJac 2 (some (edge5 1 3))) = 0 := J.thetaJac_star_zero 2 (by decide)
  have t3e13 : eval ystar (J.thetaJac 3 (some (edge5 1 3))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 1)) := by
    rw [show (edge5 1 3 : Vertex 5) = Fin.insertNth 3 false (lagW3 1) by decide,
      J.thetaJac_star_edge hJ]
  have t4e13 : eval ystar (J.thetaJac 4 (some (edge5 1 3))) = 0 := J.thetaJac_star_zero 4 (by decide)
  have t0e14 : eval ystar (J.thetaJac 0 (some (edge5 1 4))) = 0 := J.thetaJac_star_zero 0 (by decide)
  have t1e14 : eval ystar (J.thetaJac 1 (some (edge5 1 4))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 3)) := by
    rw [show (edge5 1 4 : Vertex 5) = Fin.insertNth 1 false (lagW3 3) by decide,
      J.thetaJac_star_edge hJ]
  have t2e14 : eval ystar (J.thetaJac 2 (some (edge5 1 4))) = 0 := J.thetaJac_star_zero 2 (by decide)
  have t3e14 : eval ystar (J.thetaJac 3 (some (edge5 1 4))) = 0 := J.thetaJac_star_zero 3 (by decide)
  have t4e14 : eval ystar (J.thetaJac 4 (some (edge5 1 4))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 1)) := by
    rw [show (edge5 1 4 : Vertex 5) = Fin.insertNth 4 false (lagW3 1) by decide,
      J.thetaJac_star_edge hJ]
  have t0e23 : eval ystar (J.thetaJac 0 (some (edge5 2 3))) = 0 := J.thetaJac_star_zero 0 (by decide)
  have t1e23 : eval ystar (J.thetaJac 1 (some (edge5 2 3))) = 0 := J.thetaJac_star_zero 1 (by decide)
  have t2e23 : eval ystar (J.thetaJac 2 (some (edge5 2 3))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 2)) := by
    rw [show (edge5 2 3 : Vertex 5) = Fin.insertNth 2 false (lagW3 2) by decide,
      J.thetaJac_star_edge hJ]
  have t3e23 : eval ystar (J.thetaJac 3 (some (edge5 2 3))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 2)) := by
    rw [show (edge5 2 3 : Vertex 5) = Fin.insertNth 3 false (lagW3 2) by decide,
      J.thetaJac_star_edge hJ]
  have t4e23 : eval ystar (J.thetaJac 4 (some (edge5 2 3))) = 0 := J.thetaJac_star_zero 4 (by decide)
  have t0e24 : eval ystar (J.thetaJac 0 (some (edge5 2 4))) = 0 := J.thetaJac_star_zero 0 (by decide)
  have t1e24 : eval ystar (J.thetaJac 1 (some (edge5 2 4))) = 0 := J.thetaJac_star_zero 1 (by decide)
  have t2e24 : eval ystar (J.thetaJac 2 (some (edge5 2 4))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 3)) := by
    rw [show (edge5 2 4 : Vertex 5) = Fin.insertNth 2 false (lagW3 3) by decide,
      J.thetaJac_star_edge hJ]
  have t3e24 : eval ystar (J.thetaJac 3 (some (edge5 2 4))) = 0 := J.thetaJac_star_zero 3 (by decide)
  have t4e24 : eval ystar (J.thetaJac 4 (some (edge5 2 4))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 2)) := by
    rw [show (edge5 2 4 : Vertex 5) = Fin.insertNth 4 false (lagW3 2) by decide,
      J.thetaJac_star_edge hJ]
  have t0e34 : eval ystar (J.thetaJac 0 (some (edge5 3 4))) = 0 := J.thetaJac_star_zero 0 (by decide)
  have t1e34 : eval ystar (J.thetaJac 1 (some (edge5 3 4))) = 0 := J.thetaJac_star_zero 1 (by decide)
  have t2e34 : eval ystar (J.thetaJac 2 (some (edge5 3 4))) = 0 := J.thetaJac_star_zero 2 (by decide)
  have t3e34 : eval ystar (J.thetaJac 3 (some (edge5 3 4))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 3)) := by
    rw [show (edge5 3 4 : Vertex 5) = Fin.insertNth 3 false (lagW3 3) by decide,
      J.thetaJac_star_edge hJ]
  have t4e34 : eval ystar (J.thetaJac 4 (some (edge5 3 4))) = -(J.α ^ 4) ^ 2 * (J.α * J.ζ (lagW3 3)) := by
    rw [show (edge5 3 4 : Vertex 5) = Fin.insertNth 4 false (lagW3 3) by decide,
      J.thetaJac_star_edge hJ]
  have e0 : b 1 2 * (J.α * J.ζ (lagW3 1)) - b 2 1 * (J.α * J.ζ (lagW3 1)) = 0 := by
    have h : ∑ s, b 1 s * eval ystar (J.thetaJac s (some (edge5 1 2))) =
        ∑ s, b 2 s * eval ystar (J.thetaJac s (some (edge5 1 2))) := hrow 0
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0e12, t1e12, t2e12, t3e12, t4e12, hbd 1, hbd 2, hb10] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 1 2 * (J.α * J.ζ (lagW3 1)) - b 2 1 * (J.α * J.ζ (lagW3 1))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e1 : b 1 3 * (J.α * J.ζ (lagW3 1)) - b 3 1 * (J.α * J.ζ (lagW3 2)) = 0 := by
    have h : ∑ s, b 1 s * eval ystar (J.thetaJac s (some (edge5 1 3))) =
        ∑ s, b 3 s * eval ystar (J.thetaJac s (some (edge5 1 3))) := hrow 1
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0e13, t1e13, t2e13, t3e13, t4e13, hbd 1, hbd 3, hb10] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 1 3 * (J.α * J.ζ (lagW3 1)) - b 3 1 * (J.α * J.ζ (lagW3 2))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e2 : b 1 4 * (J.α * J.ζ (lagW3 1)) - b 4 1 * (J.α * J.ζ (lagW3 3)) = 0 := by
    have h : ∑ s, b 1 s * eval ystar (J.thetaJac s (some (edge5 1 4))) =
        ∑ s, b 4 s * eval ystar (J.thetaJac s (some (edge5 1 4))) := hrow 2
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0e14, t1e14, t2e14, t3e14, t4e14, hbd 1, hbd 4, hb10] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 1 4 * (J.α * J.ζ (lagW3 1)) - b 4 1 * (J.α * J.ζ (lagW3 3))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e3 : b 2 3 * (J.α * J.ζ (lagW3 2)) - b 3 2 * (J.α * J.ζ (lagW3 2)) = 0 := by
    have h : ∑ s, b 2 s * eval ystar (J.thetaJac s (some (edge5 2 3))) =
        ∑ s, b 3 s * eval ystar (J.thetaJac s (some (edge5 2 3))) := hrow 3
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0e23, t1e23, t2e23, t3e23, t4e23, hbd 2, hbd 3] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 2 3 * (J.α * J.ζ (lagW3 2)) - b 3 2 * (J.α * J.ζ (lagW3 2))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e4 : b 2 4 * (J.α * J.ζ (lagW3 2)) - b 4 2 * (J.α * J.ζ (lagW3 3)) = 0 := by
    have h : ∑ s, b 2 s * eval ystar (J.thetaJac s (some (edge5 2 4))) =
        ∑ s, b 4 s * eval ystar (J.thetaJac s (some (edge5 2 4))) := hrow 4
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0e24, t1e24, t2e24, t3e24, t4e24, hbd 2, hbd 4] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 2 4 * (J.α * J.ζ (lagW3 2)) - b 4 2 * (J.α * J.ζ (lagW3 3))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e5 : b 3 4 * (J.α * J.ζ (lagW3 3)) - b 4 3 * (J.α * J.ζ (lagW3 3)) = 0 := by
    have h : ∑ s, b 3 s * eval ystar (J.thetaJac s (some (edge5 3 4))) =
        ∑ s, b 4 s * eval ystar (J.thetaJac s (some (edge5 3 4))) := hrow 5
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0e34, t1e34, t2e34, t3e34, t4e34, hbd 3, hbd 4] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 3 4 * (J.α * J.ζ (lagW3 3)) - b 4 3 * (J.α * J.ζ (lagW3 3))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e6 : b 1 2 * (J.drC 3 2 * (-1)) + b 1 3 * (J.drC 3 2 * (-1)) - b 2 0 * (J.drC 3 0 * (-2)) - b 2 1 * (J.drC 3 0 * (-2)) - b 2 3 * (J.drC 3 2 * (-1)) = 0 := by
    have h : ∑ s, b 1 s * eval ystar (J.thetaJac s (some (sing5 4))) =
        ∑ s, b 2 s * eval ystar (J.thetaJac s (some (sing5 4))) := hrow 6
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0s4, t1s4, t2s4, t3s4, t4s4, hbd 1, hbd 2, hb10] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 1 2 * (J.drC 3 2 * (-1)) + b 1 3 * (J.drC 3 2 * (-1)) - b 2 0 * (J.drC 3 0 * (-2)) - b 2 1 * (J.drC 3 0 * (-2)) - b 2 3 * (J.drC 3 2 * (-1))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e7 : b 1 2 * (J.drC 3 2 * (-1)) + b 1 3 * (J.drC 3 2 * (-1)) - b 3 0 * (J.drC 3 0 * (-2)) - b 3 1 * (J.drC 3 0 * (-2)) - b 3 2 * (J.drC 3 2 * (-1)) = 0 := by
    have h : ∑ s, b 1 s * eval ystar (J.thetaJac s (some (sing5 4))) =
        ∑ s, b 3 s * eval ystar (J.thetaJac s (some (sing5 4))) := hrow 7
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0s4, t1s4, t2s4, t3s4, t4s4, hbd 1, hbd 3, hb10] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 1 2 * (J.drC 3 2 * (-1)) + b 1 3 * (J.drC 3 2 * (-1)) - b 3 0 * (J.drC 3 0 * (-2)) - b 3 1 * (J.drC 3 0 * (-2)) - b 3 2 * (J.drC 3 2 * (-1))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e8 : b 1 2 * (J.drC 2 2 * (-1)) - b 2 0 * (J.drC 2 0 * (-2)) - b 2 1 * (J.drC 2 0 * (-2)) = 0 := by
    have h : ∑ s, b 1 s * eval ystar (J.thetaJac s (some (sing5 3))) =
        ∑ s, b 2 s * eval ystar (J.thetaJac s (some (sing5 3))) := hrow 8
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0s3, t1s3, t2s3, t3s3, t4s3, hbd 1, hbd 2, hb10] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 1 2 * (J.drC 2 2 * (-1)) - b 2 0 * (J.drC 2 0 * (-2)) - b 2 1 * (J.drC 2 0 * (-2))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e9 : b 1 2 * (J.drC 2 2 * (-1)) - b 4 0 * (J.drC 2 0 * (-2)) - b 4 1 * (J.drC 2 0 * (-2)) - b 4 2 * (J.drC 2 2 * (-1)) = 0 := by
    have h : ∑ s, b 1 s * eval ystar (J.thetaJac s (some (sing5 3))) =
        ∑ s, b 4 s * eval ystar (J.thetaJac s (some (sing5 3))) := hrow 9
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0s3, t1s3, t2s3, t3s3, t4s3, hbd 1, hbd 4, hb10] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 1 2 * (J.drC 2 2 * (-1)) - b 4 0 * (J.drC 2 0 * (-2)) - b 4 1 * (J.drC 2 0 * (-2)) - b 4 2 * (J.drC 2 2 * (-1))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e10 : b 1 3 * (J.drC 2 2 * (-1)) - b 3 0 * (J.drC 1 0 * (-2)) - b 3 1 * (J.drC 1 0 * (-2)) = 0 := by
    have h : ∑ s, b 1 s * eval ystar (J.thetaJac s (some (sing5 2))) =
        ∑ s, b 3 s * eval ystar (J.thetaJac s (some (sing5 2))) := hrow 10
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0s2, t1s2, t2s2, t3s2, t4s2, hbd 1, hbd 3, hb10] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 1 3 * (J.drC 2 2 * (-1)) - b 3 0 * (J.drC 1 0 * (-2)) - b 3 1 * (J.drC 1 0 * (-2))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e11 : b 1 3 * (J.drC 2 2 * (-1)) - b 4 0 * (J.drC 1 0 * (-2)) - b 4 1 * (J.drC 1 0 * (-2)) - b 4 3 * (J.drC 2 2 * (-1)) = 0 := by
    have h : ∑ s, b 1 s * eval ystar (J.thetaJac s (some (sing5 2))) =
        ∑ s, b 4 s * eval ystar (J.thetaJac s (some (sing5 2))) := hrow 11
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0s2, t1s2, t2s2, t3s2, t4s2, hbd 1, hbd 4, hb10] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 1 3 * (J.drC 2 2 * (-1)) - b 4 0 * (J.drC 1 0 * (-2)) - b 4 1 * (J.drC 1 0 * (-2)) - b 4 3 * (J.drC 2 2 * (-1))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e12 : b 2 0 * (J.drC 0 0 * (-2)) + b 2 3 * (J.drC 1 2 * (-1)) - b 3 0 * (J.drC 0 0 * (-2)) - b 3 2 * (J.drC 1 2 * (-1)) = 0 := by
    have h : ∑ s, b 2 s * eval ystar (J.thetaJac s (some (sing5 1))) =
        ∑ s, b 3 s * eval ystar (J.thetaJac s (some (sing5 1))) := hrow 12
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0s1, t1s1, t2s1, t3s1, t4s1, hbd 2, hbd 3] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 2 0 * (J.drC 0 0 * (-2)) + b 2 3 * (J.drC 1 2 * (-1)) - b 3 0 * (J.drC 0 0 * (-2)) - b 3 2 * (J.drC 1 2 * (-1))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e13 : b 2 0 * (J.drC 0 0 * (-2)) + b 2 3 * (J.drC 1 2 * (-1)) - b 4 0 * (J.drC 0 0 * (-2)) - b 4 2 * (J.drC 1 2 * (-1)) - b 4 3 * (J.drC 1 2 * (-1)) = 0 := by
    have h : ∑ s, b 2 s * eval ystar (J.thetaJac s (some (sing5 1))) =
        ∑ s, b 4 s * eval ystar (J.thetaJac s (some (sing5 1))) := hrow 13
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0s1, t1s1, t2s1, t3s1, t4s1, hbd 2, hbd 4] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 2 0 * (J.drC 0 0 * (-2)) + b 2 3 * (J.drC 1 2 * (-1)) - b 4 0 * (J.drC 0 0 * (-2)) - b 4 2 * (J.drC 1 2 * (-1)) - b 4 3 * (J.drC 1 2 * (-1))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h
  have e14 : b 1 2 * (J.drC 0 2 * (-1)) + b 1 3 * (J.drC 0 2 * (-1)) - b 4 1 * (J.drC 0 0 * (-2)) - b 4 2 * (J.drC 0 2 * (-1)) - b 4 3 * (J.drC 0 2 * (-1)) = 0 := by
    have h : ∑ s, b 1 s * eval ystar (J.thetaJac s (some (sing5 0))) =
        ∑ s, b 4 s * eval ystar (J.thetaJac s (some (sing5 0))) := hrow 14
    rw [Fin.sum_univ_five, Fin.sum_univ_five, t0s0, t1s0, t2s0, t3s0, t4s0, hbd 1, hbd 4, hb10] at h
    refine (mul_eq_zero.1 (?_ : (J.α ^ 4) ^ 2 * (b 1 2 * (J.drC 0 2 * (-1)) + b 1 3 * (J.drC 0 2 * (-1)) - b 4 1 * (J.drC 0 0 * (-2)) - b 4 2 * (J.drC 0 2 * (-1)) - b 4 3 * (J.drC 0 2 * (-1))) = 0)).resolve_left hP
    linear_combination (-1 : K) * h

  -- the elimination
  have k1 : b 2 1 = b 1 2 := by
    have := c0 (mul_ne_zero hα hz1) (show J.α * J.ζ (lagW3 1) * (b 1 2 - b 2 1) = 0 by
      linear_combination e0)
    linear_combination -this
  have k2 : b 3 2 = b 2 3 := by
    have := c0 (mul_ne_zero hα hz2) (show J.α * J.ζ (lagW3 2) * (b 2 3 - b 3 2) = 0 by
      linear_combination e3)
    linear_combination -this
  have k3 : b 4 3 = b 3 4 := by
    have := c0 (mul_ne_zero hα hz3) (show J.α * J.ζ (lagW3 3) * (b 3 4 - b 4 3) = 0 by
      linear_combination e5)
    linear_combination -this
  have k4 : b 3 0 = b 2 0 := by
    have := c0 (mul_ne_zero two_ne_zero h00) (show 2 * J.drC 0 0 * (b 3 0 - b 2 0) = 0 by
      linear_combination e12 - J.drC 1 2 * k2)
    linear_combination this
  have k5 : b 3 1 = b 1 2 := by
    have := c0 (mul_ne_zero two_ne_zero h30) (show 2 * J.drC 3 0 * (b 3 1 - b 1 2) = 0 by
      linear_combination e7 - e6 + 2 * J.drC 3 0 * k1 - 2 * J.drC 3 0 * k4 - J.drC 3 2 * k2)
    linear_combination this
  have k6 : J.ζ (lagW3 1) * b 1 3 = J.ζ (lagW3 2) * b 1 2 := by
    have := c0 hα (show J.α * (J.ζ (lagW3 1) * b 1 3 - J.ζ (lagW3 2) * b 1 2) = 0 by
      linear_combination e1 + J.α * J.ζ (lagW3 2) * k5)
    linear_combination this
  have hu : b 2 0 + b 1 2 = 0 :=
    c0 (mul_ne_zero two_ne_zero hlin) (show 2 * (J.ζ (lagW3 1) * J.drC 1 0 -
        J.ζ (lagW3 2) * J.drC 2 0) * (b 2 0 + b 1 2) = 0 by
      linear_combination J.ζ (lagW3 1) * e10 - J.ζ (lagW3 2) * e8 + J.drC 2 2 * k6 -
        2 * J.drC 1 0 * J.ζ (lagW3 1) * k4 - 2 * J.drC 1 0 * J.ζ (lagW3 1) * k5 +
        2 * J.drC 2 0 * J.ζ (lagW3 2) * k1)
  have hb12 : b 1 2 = 0 := c0 h22 (show J.drC 2 2 * b 1 2 = 0 by
    linear_combination -e8 + 2 * J.drC 2 0 * hu + 2 * J.drC 2 0 * k1)
  have hb20 : b 2 0 = 0 := by linear_combination hu - hb12
  have hb21 : b 2 1 = 0 := by rw [k1, hb12]
  have hb31 : b 3 1 = 0 := by rw [k5, hb12]
  have hb30 : b 3 0 = 0 := by rw [k4, hb20]
  have hb13 : b 1 3 = 0 := c0 hz1 (by rw [k6, hb12, mul_zero])
  have hb23 : b 2 3 = 0 := c0 h32 (show J.drC 3 2 * b 2 3 = 0 by
    linear_combination e6 + J.drC 3 2 * hb12 + J.drC 3 2 * hb13 - 2 * J.drC 3 0 * hb20 -
      2 * J.drC 3 0 * hb21)
  have hb32 : b 3 2 = 0 := by rw [k2, hb23]
  have hv : b 4 0 + b 4 1 = 0 := c0 (mul_ne_zero two_ne_zero hQ) (show 2 * (J.drC 0 2 * J.drC 1 0 +
      J.drC 1 0 * J.drC 1 2 + J.drC 0 2 * J.drC 2 0 + J.drC 1 2 * J.drC 2 0 -
      J.drC 0 0 * J.drC 2 2) * (b 4 0 + b 4 1) = 0 by
    linear_combination (J.drC 1 2 + J.drC 0 2) * (e9 + e11) - J.drC 2 2 * (e13 + e14) +
      J.drC 1 2 * J.drC 2 2 * hb12 + J.drC 1 2 * J.drC 2 2 * hb13 -
      2 * J.drC 0 0 * J.drC 2 2 * hb20 - J.drC 1 2 * J.drC 2 2 * hb23)
  have hb42 : b 4 2 = 0 := c0 h22 (show J.drC 2 2 * b 4 2 = 0 by
    linear_combination e9 + J.drC 2 2 * hb12 - 2 * J.drC 2 0 * hv)
  have hb43 : b 4 3 = 0 := c0 h22 (show J.drC 2 2 * b 4 3 = 0 by
    linear_combination e11 + J.drC 2 2 * hb13 - 2 * J.drC 1 0 * hv)
  have hb34 : b 3 4 = 0 := by rw [← k3, hb43]
  have hb40 : b 4 0 = 0 := c0 (mul_ne_zero two_ne_zero h00) (show 2 * J.drC 0 0 * b 4 0 = 0 by
    linear_combination e13 + 2 * J.drC 0 0 * hb20 + J.drC 1 2 * hb23 - J.drC 1 2 * hb42 -
      J.drC 1 2 * hb43)
  have hb41 : b 4 1 = 0 := by linear_combination hv - hb40
  have hb14 : b 1 4 = 0 := c0 (mul_ne_zero hα hz1) (show J.α * J.ζ (lagW3 1) * b 1 4 = 0 by
    linear_combination e2 + J.α * J.ζ (lagW3 3) * hb41)
  have hb24 : b 2 4 = 0 := c0 (mul_ne_zero hα hz2) (show J.α * J.ζ (lagW3 2) * b 2 4 = 0 by
    linear_combination e4 + J.α * J.ζ (lagW3 3) * hb42)
  funext c
  rw [hxb c, Pi.zero_apply]
  fin_cases c
  exacts [hb12, hb13, hb14, hb20, hb21, hb23, hb24, hb30, hb31, hb32, hb34, hb40, hb41, hb42, hb43]

end ThetaData


/-! ### Part 6: Theorem G -/

namespace ThetaData

variable (J : ThetaData K) {T : Finset (Fin 4)} {A2Q A2R : Finset (Vertex 4)}

/-- `D_qr`: the coefficient of `X_{s_q} X_{l_r}` in `Dr / α`. -/
def dQR (q r : Fin 4) : K := J.drC q r / J.α

/-- **The certificate polynomial** `g' = D00 D22 D30 D32 (z1 D10 − z2 D20) Q2` with
`z_q = ζ_{l_q}` and `Q2 = D02 D10 + D10 D12 + D02 D20 + D12 D20 − D00 D22`. -/
def gPrime : K :=
  J.dQR 0 0 * J.dQR 2 2 * J.dQR 3 0 * J.dQR 3 2 *
    (J.ζ (lagW3 1) * J.dQR 1 0 - J.ζ (lagW3 2) * J.dQR 2 0) *
    (J.dQR 0 2 * J.dQR 1 0 + J.dQR 1 0 * J.dQR 1 2 + J.dQR 0 2 * J.dQR 2 0 +
      J.dQR 1 2 * J.dQR 2 0 - J.dQR 0 0 * J.dQR 2 2)

/-- **The certificate determinant does not vanish identically**: `denP · det bMat ≠ 0` (its value
at `η*` is `α⁵ det bMat(η*) ≠ 0`). -/
theorem denP_mul_det_ne_zero [CharZero K] (hJ : J.AdmissibleCell123 T A2Q A2R)
    (hg : J.gPrime ≠ 0) : J.denP * J.bMat.det ≠ 0 := by
  have hα := hJ.alpha_ne
  simp only [gPrime, mul_ne_zero_iff] at hg
  obtain ⟨⟨⟨⟨⟨h00, h22⟩, h30⟩, h32⟩, hlin⟩, hQ⟩ := hg
  simp only [dQR, div_ne_zero_iff] at h00 h22 h30 h32
  have hlin' : J.ζ (lagW3 1) * J.drC 1 0 - J.ζ (lagW3 2) * J.drC 2 0 ≠ 0 := by
    intro h0
    apply hlin
    simp only [dQR]
    field_simp
    linear_combination h0
  have hQ' : J.drC 0 2 * J.drC 1 0 + J.drC 1 0 * J.drC 1 2 + J.drC 0 2 * J.drC 2 0 +
      J.drC 1 2 * J.drC 2 0 - J.drC 0 0 * J.drC 2 2 ≠ 0 := by
    intro h0
    apply hQ
    simp only [dQR]
    field_simp
    linear_combination h0
  intro h
  have h1 := congrArg (eval ystar) h
  rw [map_mul, map_zero, J.eval_denP_star hJ, RingHom.map_det, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact pow_ne_zero _ hα h1
  · obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    exact hx0 (J.bMat_star_ker hJ h00.1 h22.1 h30.1 h32.1 hlin' hQ' x hx)

/-- **Theorem G (sharpened, draft 2's form).** Over a field of characteristic `0`, an admissible
Theta datum for the cell `{1,2,3}` (any support data `T`, `A2Q`, `A2R`) with
`g' = D00 D22 D30 D32 (z1 D10 − z2 D20) Q2 ≠ 0` satisfies `FourFaceRatio L a` for every
`LeadAdmissible L a`. -/
theorem fourFaceRatio_of_gPrime_ne_zero [CharZero K] (hJ : J.AdmissibleCell123 T A2Q A2R)
    (hg : J.gPrime ≠ 0) {L : MvPolynomial (Vertex 4) K} {a : ℕ} (hL : LeadAdmissible L a) :
    J.FourFaceRatio L a :=
  J.fourFaceRatio_of_genericSharedCrit hJ.alpha_ne
    (J.genericSharedCrit_of_ne_zero (J.denP_mul_det_ne_zero hJ hg)) hL

end ThetaData

/-- **Theorem G on the admissible family**: `AdmissibleP2Cell123At` restricted to `g' ≠ 0`. -/
theorem admissibleP2Cell123At_of_gPrime [CharZero K] (T : Finset (Fin 4))
    (A2Q A2R : Finset (Vertex 4)) :
    ∀ J : ThetaData K, J.AdmissibleCell123 T A2Q A2R → J.gPrime ≠ 0 →
      ∀ (a : ℕ) (L : MvPolynomial (Vertex 4) K), ThetaData.LeadAdmissible L a →
        J.FourFaceRatio L a :=
  fun J hJ hg _ _ hL ↦ J.fourFaceRatio_of_gPrime_ne_zero hJ hg hL

/-- **DPV cell `{1,2,3}` at `r = 2` lies on the hypersurface `g' = 0`.** A `DoublePoleVanishData`
polynomial `Q` in the cell `{1,2,3}` with `r = 2` does not exist if the tangent-cone data
`thetaDataOf R x` of `R = complementPoly Q` satisfy `g' ≠ 0` at generic `x` (off the zero set of
a nonzero polynomial). Equivalently: for such a `Q`, the tangent cone of `R` at generic `x` lies
on the hypersurface `D00 D22 D30 D32 (z1 D10 − z2 D20) Q2 = 0`. -/
theorem false_of_dpvR2_cell123_gPrime [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gPrime ≠ 0) : False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := exists_generic_thetaDataOf_admissibleCell123 h hT hr
  obtain ⟨F₂, hF₂, hF₂x⟩ := hg
  refine false_of_dpvR2_cell123_thetaFourFaceRatio h hT hr
    ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx a ha ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  exact (thetaDataOf (complementPoly Q) x).fourFaceRatio_of_gPrime_ne_zero (hF₁x x hx.1)
    (hF₂x x hx.2) (leadAdmissible_of_isLeadingOrderBT (dpvCandR h).multiAffine ha)

/-- **The remaining hypothesis, stated exactly.** For DPV cell `{1,2,3}` at `r = 2`, the
tangent-cone data at every `x` off some nonzero polynomial satisfy `g' = 0`: the tangent cone of
`R` at generic `x` lies on the hypersurface `∏ = 0`. -/
theorem dpvR2_cell123_gPrime_eq_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : globalMinOrderBT (dpvCandR h) = 2) (F : MvPolynomial (Fin 4) K) (hF : F ≠ 0) :
    ∃ x : Fin 4 → K, eval x F ≠ 0 ∧ (thetaDataOf (complementPoly Q) x).gPrime = 0 := by
  by_contra hc
  push Not at hc
  exact false_of_dpvR2_cell123_gPrime h hT hr ⟨F, hF, hc⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
