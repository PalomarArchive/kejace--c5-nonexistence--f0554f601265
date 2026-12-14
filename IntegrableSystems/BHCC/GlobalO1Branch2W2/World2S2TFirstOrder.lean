module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleR2Defect

/-!
# World II, Subcase S2, case (T): the first-order identity at blown-up layered zeros (lane S2T)

This module proves no exclusion and discharges no open hypothesis. It is a tool: Theorem 1 of
`docs/conjectures/o1-s2-top-s2t.md`, kernel-checked.

Let `Q` be multiaffine with all cross polynomials zero, let `Z = poleZ x` be a layered zero of the
top pair (`∂_top Q (Z) = 0`, `Q(Z, top = 0) = 0`), and let `η` be a direction of the 26 initial
data whose first-order lower slopes `∇(∂_top Q)(Z) · η⁽ᵐ⁾` are nonzero. Along the path
`layered x + ε η` the lower solve on face `m` tends to `poleLim Q x η m`, and upper face `k` tends
to the point `upLim Q x (poleLim Q x η) k` (the layered data at the initial vertices, the limits
at the weight-four vertices, `0` at the top).

* `firstOrder_of_series_cross`: if two formal profiles satisfy the cross identity in `K⟦X⟧` and
  both have the top value `c` at `ε = 0`, then the first-order terms of `Q(·, top = c)` along them
  are proportional to the slopes.
* `lowestPart_of_series_cross`: the same for the lowest homogeneous part of `Q(·, top = c)` at two
  base points, at every order (the tool for Theorem 3 of the dossier; not used below).
* `pole_firstOrder_cross`: at the blown-up point, if the upper faces `i`, `l` have the top value
  `c` there and the weight-3 partial derivatives of `Q(·, top = c)` vanish at their limit points,
  then

  `(∑_v ∂_v Q_c(U_i) · η_{i ∪ v}) · ∂_top Q(U_l) = (∑_v ∂_v Q_c(U_l) · η_{l ∪ v}) · ∂_top Q(U_i)`,

  the sums over the vertices `v` of weight at most 2 (the entries seen directly by the face).

* `fibre_firstOrder_cross`: the same identity for a direction in the kernel of the five
  constraint forms alone (the fibre form `(⋆)` of the dossier).
* `transverse_grad_eq_zero` (Theorem 2 of the dossier, pointwise): if all five upper faces are
  regular with the top value `c`, the bottom and weight-3 partial derivatives of `Q(·, top = c)`
  vanish at their limit points, and the constraint forms can be solved in the bottom and weight-1
  coordinates, then all weight-1 and weight-2 partial derivatives of `Q(·, top = c)` vanish at
  the limit points.

* `transverse_grad_eq_zero_of_profile`: the same with the conormality hypotheses replaced by
  "`Q(·, top = c)` vanishes on the collapsed profile over `(x₂, x₃)`", which is case (T) with
  `c = f(x₃)`.

In case (T) (`TopPropAt` at every triple) the hypotheses hold with `c = f(x₃)` whenever the upper
slopes are nonzero, the bottom terms vanish too, and the identity involves only the transverse
gradient of `Q` along the collapsed locus. The second-order data of the lower faces (the
`ε`-coefficients of the lower solves) do not enter.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-- `Q` with the top variable set to the constant `c`, as a polynomial without the top
variable: constant term plus `c` times the slope. -/
def topAt (c : K) (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  killVarBT top4V P + C c * pderiv top4V P

/-- **First-order consequence of a cross identity of formal profiles.** If the profiles `f`, `g`
satisfy the cross identity of the top solve in `K⟦X⟧` and both have the top value `c` at `ε = 0`,
then the `ε`-coefficients of `Q(·, top = c)` along `f` and `g`, divided by the slopes, agree. -/
theorem firstOrder_of_series_cross (P : MvPolynomial (Vertex 4) K) (c : K)
    (f g : Vertex 4 → PowerSeries K)
    (hcross : eval₂ PowerSeries.C f (killVarBT top4V P) * eval₂ PowerSeries.C g (pderiv top4V P) =
      eval₂ PowerSeries.C g (killVarBT top4V P) * eval₂ PowerSeries.C f (pderiv top4V P))
    (hf : eval (fun w ↦ PowerSeries.coeff 0 (f w)) (topAt c P) = 0)
    (hg : eval (fun w ↦ PowerSeries.coeff 0 (g w)) (topAt c P) = 0) :
    (∑ v, eval (fun w ↦ PowerSeries.coeff 0 (f w)) (pderiv v (topAt c P)) *
          PowerSeries.coeff 1 (f v)) *
        eval (fun w ↦ PowerSeries.coeff 0 (g w)) (pderiv top4V P) =
      (∑ v, eval (fun w ↦ PowerSeries.coeff 0 (g w)) (pderiv v (topAt c P)) *
          PowerSeries.coeff 1 (g v)) *
        eval (fun w ↦ PowerSeries.coeff 0 (f w)) (pderiv top4V P) := by
  have hid : eval₂ PowerSeries.C f (topAt c P) * eval₂ PowerSeries.C g (pderiv top4V P) =
      eval₂ PowerSeries.C g (topAt c P) * eval₂ PowerSeries.C f (pderiv top4V P) := by
    simp only [topAt, eval₂_add, eval₂_mul, eval₂_C]
    linear_combination hcross
  have hmul (u w : PowerSeries K) : PowerSeries.coeff 1 (u * w) =
      PowerSeries.coeff 0 u * PowerSeries.coeff 1 w +
        PowerSeries.coeff 1 u * PowerSeries.coeff 0 w := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
  have h1 := congrArg (PowerSeries.coeff 1) hid
  rw [hmul, hmul, coeff_zero_eval₂_PS_bt f (topAt c P), coeff_zero_eval₂_PS_bt g (topAt c P),
    hf, hg, zero_mul, zero_mul, zero_add, zero_add, coeff_one_eval₂_PS_w1 (topAt c P) f,
    coeff_one_eval₂_PS_w1 (topAt c P) g, coeff_zero_eval₂_PS_bt g (pderiv top4V P),
    coeff_zero_eval₂_PS_bt f (pderiv top4V P)] at h1
  exact h1

/-- **All orders, two base points.** Let the profiles `U + d`, `U' + d'` (base points plus formal
displacements without constant term) satisfy the cross identity of the top solve in `K⟦X⟧`. If
`Q(·, top = c)`, shifted to `U` and to `U'`, has no homogeneous part of degree below `k`, then
the parts of degree `k`, evaluated at the first-order displacements and divided by the slopes
at the base points, agree. For `k = 1` this is `firstOrder_of_series_cross`. It is the analogue
of `N11Defect.defect_transfer` for the defect `B + c·A` and two different base points; no
induction on the order and no degree bound is needed. -/
theorem lowestPart_of_series_cross (P : MvPolynomial (Vertex 4) K) (c : K)
    (U U' : Vertex 4 → K) (k : ℕ)
    (hk : ∀ m < k, homogPartBT m (shiftPolyBT U (topAt c P)) = 0)
    (hk' : ∀ m < k, homogPartBT m (shiftPolyBT U' (topAt c P)) = 0)
    (d d' : Vertex 4 → PowerSeries K) (h0 : ∀ v, PowerSeries.coeff 0 (d v) = 0)
    (h0' : ∀ v, PowerSeries.coeff 0 (d' v) = 0)
    (hcross :
      eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (U v) + d v) (killVarBT top4V P) *
          eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (U' v) + d' v) (pderiv top4V P) =
        eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (U' v) + d' v) (killVarBT top4V P) *
          eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (U v) + d v) (pderiv top4V P)) :
    eval (fun v ↦ PowerSeries.coeff 1 (d v)) (homogPartBT k (shiftPolyBT U (topAt c P))) *
        eval U' (pderiv top4V P) =
      eval (fun v ↦ PowerSeries.coeff 1 (d' v)) (homogPartBT k (shiftPolyBT U' (topAt c P))) *
        eval U (pderiv top4V P) := by
  have hid : eval₂ PowerSeries.C d (shiftPolyBT U (topAt c P)) *
        eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (U' v) + d' v) (pderiv top4V P) =
      eval₂ PowerSeries.C d' (shiftPolyBT U' (topAt c P)) *
        eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (U v) + d v) (pderiv top4V P) := by
    rw [← eval₂_PS_eq_shiftPolyBT, ← eval₂_PS_eq_shiftPolyBT]
    simp only [topAt, eval₂_add, eval₂_mul, eval₂_C]
    linear_combination hcross
  have hA0 (W : Vertex 4 → K) (e : Vertex 4 → PowerSeries K)
      (he : ∀ v, PowerSeries.coeff 0 (e v) = 0) :
      PowerSeries.coeff 0
          (eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (W v) + e v) (pderiv top4V P)) =
        eval W (pderiv top4V P) := by
    rw [coeff_zero_eval₂_PS_bt]
    exact congrArg (fun z ↦ eval z (pderiv top4V P)) (funext fun v ↦ by
      rw [map_add, PowerSeries.coeff_zero_C, he v, add_zero])
  have hkey (W W' : Vertex 4 → K) (e e' : Vertex 4 → PowerSeries K)
      (hW : ∀ m < k, homogPartBT m (shiftPolyBT W (topAt c P)) = 0)
      (he : ∀ v, PowerSeries.coeff 0 (e v) = 0) (he' : ∀ v, PowerSeries.coeff 0 (e' v) = 0) :
      PowerSeries.coeff k (eval₂ PowerSeries.C e (shiftPolyBT W (topAt c P)) *
          eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (W' v) + e' v) (pderiv top4V P)) =
        eval (fun v ↦ PowerSeries.coeff 1 (e v)) (homogPartBT k (shiftPolyBT W (topAt c P))) *
          eval W' (pderiv top4V P) := by
    obtain ⟨hlow, hk''⟩ := coeff_eval₂_PS_of_minOrder hW he
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, 0)]
    · rw [hk'', hA0 W' e' he']
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hi : i < k := by
        rcases Nat.lt_or_ge i k with h | h
        · exact h
        · exfalso; apply hne; simp only [Prod.mk.injEq]; omega
      rw [hlow i hi, zero_mul]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h
  have h1 := congrArg (PowerSeries.coeff k) hid
  rw [hkey U U' d d' hk h0 h0', hkey U' U d' d hk' h0' h0] at h1
  exact h1

/-! ### The path through a layered zero of the top pair -/

private theorem eval_aeval_s2t {σ τ : Type*} (g : σ → MvPolynomial τ K) (F : MvPolynomial σ K)
    (M : τ → K) : eval M (aeval g F) = eval (fun v ↦ eval M (g v)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p v ih => simp only [map_mul, ih, aeval_X, eval_X]

private theorem eval₂_aeval_s2t {σ τ : Type*} (g : σ → MvPolynomial τ K) (F : MvPolynomial σ K)
    (M : τ → PowerSeries K) :
    eval₂ PowerSeries.C M (aeval g F) =
      eval₂ PowerSeries.C (fun v ↦ eval₂ PowerSeries.C M (g v)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p r hp hr => simp only [map_add, eval₂_add, hp, hr]
  | mul_X p v ih => simp only [map_mul, eval₂_mul, ih, aeval_X, eval₂_X]

private theorem eval_lowSub_s2t (b : InitialData 4 K) (m : Fin 5) :
    (fun v ↦ eval b (lowSub m v)) = lower4 b m := by
  funext v
  unfold lowSub lower4 ext0
  by_cases hv : v = top4V
  · subst hv
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [this]
  · simp [hv, lower4_of_ne_top m hv]

private theorem lowerA4_eq_aeval_s2t [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (m : Fin 5) :
    lowerA4 (polyFn Q) m = aeval (lowSub m) (pderiv top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_s2t, eval_lowSub_s2t, eval_lowerA4 (multiAffine4_polyFn hMA)]
  unfold slope4 polyFn
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 b m) 1
  linear_combination h1

private theorem lowerB4_eq_aeval_s2t [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (m : Fin 5) :
    lowerB4 (polyFn Q) m = aeval (lowSub m) (killVarBT top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_s2t, eval_lowSub_s2t, eval_lowerB4 (multiAffine4_polyFn hMA), eval_killVarBT]
  have htop : lower4 b m top4V = 0 := by
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [lower4, ext0, this]
  rw [← htop, update_eq_self]
  rfl

private theorem wt_lo_s2t (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
  revert m v; decide

private theorem wt5_eq_s2t (v : Vertex 4) : (weightFin5 v : ℕ) = Cube.weight v := by
  revert v; decide

private theorem polePath_lowSub_s2t (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (η : Vertex 5 → K) (m : Fin 5) :
    (fun v ↦ eval₂ PowerSeries.C (polePath Q x η) (lowSub m v)) =
      linSer (poleZ x) (lowEta η m) := by
  funext v
  unfold lowSub linSer lowEta
  by_cases hv : v = top4V
  · subst hv; simp [poleZ, weightFin5_top4V]
  · simp only [hv, dite_false, if_false, eval₂_X, polePath]
    congr 2
    unfold oneStepBg5 poleZ
    have h4 : (weightFin5 v : ℕ) ≠ 4 := fun h ↦ hv ((weightFin5_eq_four_iff v).mp (Fin.ext h))
    have hw : (⟨Cube.weight (Fin.insertNth m false v : Vertex 5),
        by have := lower4_of_ne_top m hv; omega⟩ : Fin 5) = weightFin5 v := by
      ext; simp [wt_lo_s2t, wt5_eq_s2t]
    simp only [hw]
    generalize weightFin5 v = k at h4
    fin_cases k <;> first | rfl | exact absurd rfl h4

/-- The lower slope on face `m` along `layered x + ε η`, divided by `ε`. -/
def poleQA (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (m : Fin 5) :
    PowerSeries K :=
  divX (eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (pderiv top4V Q))

/-- The lower constant term on face `m` along `layered x + ε η`, divided by `ε`. -/
def poleQB (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (m : Fin 5) :
    PowerSeries K :=
  divX (eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (killVarBT top4V Q))

/-- The first-order limit of the lower solve on face `m` along `layered x + ε η` at a layered
zero of the top pair: `−(∇B(Z) · η⁽ᵐ⁾)/(∇A(Z) · η⁽ᵐ⁾)`. -/
def poleLim (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (m : Fin 5) : K :=
  -(∑ v, eval (poleZ x) (pderiv v (killVarBT top4V Q)) * lowEta η m v) /
    (∑ v, eval (poleZ x) (pderiv v (pderiv top4V Q)) * lowEta η m v)

/-- The limit point of upper face `k`: the layered data at the initial vertices, the value `z m`
at the weight-four vertex that misses `m`, and `0` at the top. -/
def upLim (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (z : Fin 5 → K) (k : Fin 5)
    (v : Vertex 4) : K :=
  if h : Cube.weight (Fin.insertNth k true v) < 4 then oneStepBg5 Q x ⟨_, h⟩
  else if Cube.weight (Fin.insertNth k true v) = 4 then z (missCoord (Fin.insertNth k true v))
  else 0

/-- The velocity of the entries that upper face `k` sees directly (weight at most 2 in the
face); `0` at the weight-3 vertices and at the top. -/
def upVel (η : Vertex 5 → K) (k : Fin 5) (v : Vertex 4) : K :=
  if Cube.weight (Fin.insertNth k true v) < 4 then η (Fin.insertNth k true v) else 0

theorem coeff_zero_poleQA (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (m : Fin 5) :
    PowerSeries.coeff 0 (poleQA Q x η m) =
      ∑ v, eval (poleZ x) (pderiv v (pderiv top4V Q)) * lowEta η m v := by
  rw [poleQA, coeff_divX]
  exact coeff_one_linSer _ _ _

theorem coeff_zero_poleQB (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (m : Fin 5) :
    PowerSeries.coeff 0 (poleQB Q x η m) =
      ∑ v, eval (poleZ x) (pderiv v (killVarBT top4V Q)) * lowEta η m v := by
  rw [poleQB, coeff_divX]
  exact coeff_one_linSer _ _ _

/-- The constant terms of the upper profile along the path are the limit point. -/
theorem coeff_zero_poleUpSer (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (k : Fin 5) :
    (fun v ↦ PowerSeries.coeff 0
        (poleUpSer (polePath Q x η) (poleQA Q x η) (poleQB Q x η) k v)) =
      upLim Q x (poleLim Q x η) k := by
  funext v
  unfold poleUpSer upLim
  by_cases h : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4
  · rw [dif_pos h, dif_pos h]
    simp [polePath]
  · rw [dif_neg h, dif_neg h]
    by_cases h4 : Cube.weight (Fin.insertNth k true v : Vertex 5) = 4
    · rw [if_pos h4, if_pos h4, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_neg,
        PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_poleQA, coeff_zero_poleQB,
        poleLim, div_eq_mul_inv]
    · rw [if_neg h4, if_neg h4]
      simp

/-- The `ε`-coefficients of the upper profile at the directly seen entries and at the top. -/
theorem coeff_one_poleUpSer (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (k : Fin 5) (v : Vertex 4) (h4 : Cube.weight (Fin.insertNth k true v : Vertex 5) ≠ 4) :
    PowerSeries.coeff 1 (poleUpSer (polePath Q x η) (poleQA Q x η) (poleQB Q x η) k v) =
      upVel η k v := by
  unfold poleUpSer upVel
  by_cases h : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4
  · rw [dif_pos h, if_pos h]
    simp [polePath, PowerSeries.coeff_C]
  · rw [dif_neg h, if_neg h4, if_neg h]
    simp

/-- **The cross identity along `layered x + ε η` through a layered zero of the top pair**, in
`K⟦X⟧` (`poleSeries_cross` for this path). -/
theorem pole_series_cross [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0) (x : Fin 4 → K)
    (hA0 : eval (poleZ x) (pderiv top4V Q) = 0) (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0)
    (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, ∑ v, eval (poleZ x) (pderiv v (pderiv top4V Q)) * lowEta η m v ≠ 0)
    (i l : Fin 5) :
    eval₂ PowerSeries.C (poleUpSer (polePath Q x η) (poleQA Q x η) (poleQB Q x η) i)
          (killVarBT top4V Q) *
        eval₂ PowerSeries.C (poleUpSer (polePath Q x η) (poleQA Q x η) (poleQB Q x η) l)
          (pderiv top4V Q) =
      eval₂ PowerSeries.C (poleUpSer (polePath Q x η) (poleQA Q x η) (poleQB Q x η) l)
          (killVarBT top4V Q) *
        eval₂ PowerSeries.C (poleUpSer (polePath Q x η) (poleQA Q x η) (poleQB Q x η) i)
          (pderiv top4V Q) := by
  have hAm : ∀ m, eval₂ PowerSeries.C (polePath Q x η) (lowerA4 (polyFn Q) m) =
      PowerSeries.X ^ 1 * poleQA Q x η m := by
    intro m
    have h0 : PowerSeries.coeff 0
        (eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (pderiv top4V Q)) = 0 := by
      rw [coeff_zero_linSer]; exact hA0
    rw [lowerA4_eq_aeval_s2t hMA, eval₂_aeval_s2t, polePath_lowSub_s2t, pow_one, poleQA,
      X_mul_divX h0]
  have hBm : ∀ m, eval₂ PowerSeries.C (polePath Q x η) (lowerB4 (polyFn Q) m) =
      PowerSeries.X ^ 1 * poleQB Q x η m := by
    intro m
    have h0 : PowerSeries.coeff 0
        (eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (killVarBT top4V Q)) = 0 := by
      rw [coeff_zero_linSer]; exact hB0
    rw [lowerB4_eq_aeval_s2t hMA, eval₂_aeval_s2t, polePath_lowSub_s2t, pow_one, poleQB,
      X_mul_divX h0]
  have hq : ∀ m, PowerSeries.constantCoeff (poleQA Q x η m) ≠ 0 := by
    intro m
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_poleQA]
    exact hN m
  exact poleSeries_cross hMA hcross (polePath Q x η) (fun _ ↦ 1) (poleQA Q x η) (poleQB Q x η)
    hAm hBm hq i l

/-- **The first-order identity at a blown-up layered zero of the top pair** (Theorem 1 of the
dossier). Let `Z = poleZ x` be a layered zero of the top pair and `η` a direction with nonzero
first-order lower slopes. If the limit points `U_i`, `U_l` of the upper faces `i`, `l` are zeros
of `Q(·, top = c)` and the weight-3 partial derivatives of `Q(·, top = c)` vanish at them, then
the pairings of the gradient of `Q(·, top = c)` with the directly seen directions, divided by
the upper slopes, agree. -/
theorem pole_firstOrder_cross [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0) (x : Fin 4 → K)
    (hA0 : eval (poleZ x) (pderiv top4V Q) = 0) (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0)
    (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, ∑ v, eval (poleZ x) (pderiv v (pderiv top4V Q)) * lowEta η m v ≠ 0)
    (c : K) (i l : Fin 5)
    (hi : eval (upLim Q x (poleLim Q x η) i) (topAt c Q) = 0)
    (hl : eval (upLim Q x (poleLim Q x η) l) (topAt c Q) = 0)
    (hwi : ∀ v, Cube.weight v = 3 →
      eval (upLim Q x (poleLim Q x η) i) (pderiv v (topAt c Q)) = 0)
    (hwl : ∀ v, Cube.weight v = 3 →
      eval (upLim Q x (poleLim Q x η) l) (pderiv v (topAt c Q)) = 0) :
    (∑ v, eval (upLim Q x (poleLim Q x η) i) (pderiv v (topAt c Q)) * upVel η i v) *
        eval (upLim Q x (poleLim Q x η) l) (pderiv top4V Q) =
      (∑ v, eval (upLim Q x (poleLim Q x η) l) (pderiv v (topAt c Q)) * upVel η l v) *
        eval (upLim Q x (poleLim Q x η) i) (pderiv top4V Q) := by
  have hwt : ∀ (k : Fin 5) (v : Vertex 4),
      Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
    intro k v; revert k v; decide
  have hc := pole_series_cross hMA hcross x hA0 hB0 η hN i l
  have key := firstOrder_of_series_cross Q c _ _ hc
    (by rw [coeff_zero_poleUpSer]; exact hi) (by rw [coeff_zero_poleUpSer]; exact hl)
  rw [coeff_zero_poleUpSer, coeff_zero_poleUpSer] at key
  have hsum : ∀ k : Fin 5,
      (∀ v, Cube.weight v = 3 → eval (upLim Q x (poleLim Q x η) k) (pderiv v (topAt c Q)) = 0) →
      ∑ v, eval (upLim Q x (poleLim Q x η) k) (pderiv v (topAt c Q)) *
          PowerSeries.coeff 1 (poleUpSer (polePath Q x η) (poleQA Q x η) (poleQB Q x η) k v) =
        ∑ v, eval (upLim Q x (poleLim Q x η) k) (pderiv v (topAt c Q)) * upVel η k v := by
    intro k hw
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h4 : Cube.weight (Fin.insertNth k true v : Vertex 5) = 4
    · rw [hw v (by have := hwt k v; omega), zero_mul, zero_mul]
    · rw [coeff_one_poleUpSer Q x η k v h4]
  rw [hsum i hwi, hsum l hwl] at key
  exact key

/-! ### The transverse gradient vanishes where the constraint forms can be solved -/

/-- The first-order lower slope of face `m` in the direction `η`: `∇A(Z) · η⁽ᵐ⁾`. -/
def poleN (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (m : Fin 5) : K :=
  ∑ v, eval (poleZ x) (pderiv v (pderiv top4V Q)) * lowEta η m v

/-- The first-order lower constant term of face `m` in the direction `η`: `∇B(Z) · η⁽ᵐ⁾`. -/
def poleM (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (m : Fin 5) : K :=
  ∑ v, eval (poleZ x) (pderiv v (killVarBT top4V Q)) * lowEta η m v

theorem poleLim_eq (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (m : Fin 5) : poleLim Q x η m = -poleM Q x η m / poleN Q x η m := rfl

/-- The gradient of `Q(·, top = c)` at the limit point of upper face `k`. -/
def tGrad (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (c : K) (k : Fin 5)
    (v : Vertex 4) : K :=
  eval (upLim Q x (poleLim Q x η) k) (pderiv v (topAt c Q))

/-- The slope of `Q` in the top variable at the limit point of upper face `k`. -/
def tSlope (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (k : Fin 5) : K :=
  eval (upLim Q x (poleLim Q x η) k) (pderiv top4V Q)

private theorem lowEta_lin_s2t (η Δ : Vertex 5 → K) (s : K) (m : Fin 5) (v : Vertex 4) :
    lowEta (fun S ↦ η S + s * Δ S) m v = lowEta η m v + s * lowEta Δ m v := by
  unfold lowEta
  split_ifs <;> ring

theorem poleN_lin (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η Δ : Vertex 5 → K) (s : K)
    (m : Fin 5) :
    poleN Q x (fun S ↦ η S + s * Δ S) m = poleN Q x η m + s * poleN Q x Δ m := by
  unfold poleN
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [lowEta_lin_s2t]; ring

theorem poleM_lin (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η Δ : Vertex 5 → K) (s : K)
    (m : Fin 5) :
    poleM Q x (fun S ↦ η S + s * Δ S) m = poleM Q x η m + s * poleM Q x Δ m := by
  unfold poleM
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [lowEta_lin_s2t]; ring

theorem upVel_lin (η Δ : Vertex 5 → K) (s : K) (k : Fin 5) (v : Vertex 4) :
    upVel (fun S ↦ η S + s * Δ S) k v = upVel η k v + s * upVel Δ k v := by
  unfold upVel
  split_ifs <;> ring

private theorem wt_ins_true_s2t (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

private theorem one_le_weight_s2t (v : Vertex 4) (h : v ≠ bot4V) : 1 ≤ Cube.weight v := by
  revert v; decide

private theorem exists_false_s2t (i : Fin 5) (v : Vertex 4)
    (h : Cube.weight v = 1 ∨ Cube.weight v = 2) :
    ∃ l : Fin 5, (Fin.insertNth i true v : Vertex 5) l = false := by
  revert i v; decide

/-- **Directions that keep the limit values.** If the direction `Δ'` lies in the kernel of the
five constraint forms `(∇B(Z) + ζ_m ∇A(Z)) · Δ'⁽ᵐ⁾` (`ζ = poleLim Q x η`), then the first-order
identity holds for `Δ'` alone: the forms `∑_v ∂_v Q_c(U_k) · Δ'_{k ∪ v}`, divided by the upper
slopes, agree on all regular upper faces. (`Λ_i = Λ_l` on the fibre `Φ_t` of the dossier.) -/
theorem fibre_firstOrder_cross [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0) (c : K)
    (h0 : ∀ k : Fin 5, eval (upLim Q x (poleLim Q x η) k) (topAt c Q) = 0)
    (hw3 : ∀ (k : Fin 5) (v : Vertex 4), Cube.weight v = 3 → tGrad Q x η c k v = 0)
    (Δ' : Vertex 5 → K)
    (hΔ : ∀ m, poleM Q x Δ' m + poleLim Q x η m * poleN Q x Δ' m = 0) (k l : Fin 5) :
    (∑ v, tGrad Q x η c k v * upVel Δ' k v) * tSlope Q x η l =
      (∑ v, tGrad Q x η c l v * upVel Δ' l v) * tSlope Q x η k := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    ((Finset.univ.image fun m : Fin 5 ↦ -poleN Q x η m / poleN Q x Δ' m) ∪ {0})
  have hs0 : s ≠ 0 := fun h ↦
    hs (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self 0))
  have hsN : ∀ m, poleN Q x (fun S ↦ η S + s * Δ' S) m ≠ 0 := by
    intro m hm
    rw [poleN_lin] at hm
    by_cases hd : poleN Q x Δ' m = 0
    · rw [hd, mul_zero, add_zero] at hm; exact hN m hm
    · refine hs (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩))
      rw [div_eq_iff hd]; linear_combination (-1 : K) * hm
  have hlim : poleLim Q x (fun S ↦ η S + s * Δ' S) = poleLim Q x η := by
    funext m
    have hN0 := hN m
    have hNs := hsN m
    have h1 := hΔ m
    rw [poleLim_eq] at h1
    rw [poleN_lin] at hNs
    rw [poleLim_eq, poleLim_eq, poleN_lin, poleM_lin, div_eq_div_iff hNs hN0]
    have h3 : poleM Q x Δ' m = poleM Q x η m / poleN Q x η m * poleN Q x Δ' m := by
      linear_combination h1
    have h2 : poleM Q x Δ' m * poleN Q x η m = poleM Q x η m * poleN Q x Δ' m := by
      rw [h3]; field_simp
    linear_combination (-s) * h2
  have e1 : (∑ v, tGrad Q x η c k v * upVel η k v) * tSlope Q x η l =
      (∑ v, tGrad Q x η c l v * upVel η l v) * tSlope Q x η k :=
    pole_firstOrder_cross hMA hcross x hA0 hB0 η hN c k l (h0 k) (h0 l) (hw3 k) (hw3 l)
  have e2 := pole_firstOrder_cross hMA hcross x hA0 hB0 (fun S ↦ η S + s * Δ' S) hsN c k l
    (by rw [hlim]; exact h0 k) (by rw [hlim]; exact h0 l) (by rw [hlim]; exact hw3 k)
    (by rw [hlim]; exact hw3 l)
  rw [hlim] at e2
  have e2' : (∑ v, tGrad Q x η c k v * upVel (fun S ↦ η S + s * Δ' S) k v) * tSlope Q x η l =
      (∑ v, tGrad Q x η c l v * upVel (fun S ↦ η S + s * Δ' S) l v) * tSlope Q x η k := e2
  have hsum : ∀ j : Fin 5, ∑ v, tGrad Q x η c j v * upVel (fun S ↦ η S + s * Δ' S) j v =
      (∑ v, tGrad Q x η c j v * upVel η j v) + s * ∑ v, tGrad Q x η c j v * upVel Δ' j v := by
    intro j
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [upVel_lin]; ring
  rw [hsum k, hsum l] at e2'
  exact mul_left_cancel₀ hs0 (by linear_combination e2' - e1)

/-- **The transverse gradient vanishes** (Theorem 2 of the dossier, pointwise form). At a
blown-up layered zero of the top pair let all five upper faces be regular with the top value `c`,
and let the bottom and the weight-3 partial derivatives of `Q(·, top = c)` vanish at their limit
points (in case (T): conormality). If every value of the five constraint forms
`(∇B(Z) + ζ_m ∇A(Z)) · Δ⁽ᵐ⁾` is attained by a direction `ρ` in the bottom and weight-1
coordinates (`hsurj`; the rank condition of Proposition 4.1), then all weight-1 and weight-2
partial derivatives of `Q(·, top = c)` vanish at the limit points of the upper faces. -/
theorem transverse_grad_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0) (c : K)
    (hreg : ∀ k : Fin 5, tSlope Q x η k ≠ 0)
    (h0 : ∀ k : Fin 5, eval (upLim Q x (poleLim Q x η) k) (topAt c Q) = 0)
    (hw3 : ∀ (k : Fin 5) (v : Vertex 4), Cube.weight v = 3 → tGrad Q x η c k v = 0)
    (hbot : ∀ k : Fin 5, tGrad Q x η c k bot4V = 0)
    (hsurj : ∀ Δ : Vertex 5 → K, ∃ ρ : Vertex 5 → K, (∀ S, 2 ≤ Cube.weight S → ρ S = 0) ∧
      ∀ m, poleM Q x ρ m + poleLim Q x η m * poleN Q x ρ m =
        poleM Q x Δ m + poleLim Q x η m * poleN Q x Δ m)
    (i : Fin 5) (v₀ : Vertex 4) (hv : Cube.weight v₀ = 1 ∨ Cube.weight v₀ = 2) :
    tGrad Q x η c i v₀ = 0 := by
  classical
  have step2 : ∀ (Δ : Vertex 5 → K) (k l : Fin 5),
      (∑ v, tGrad Q x η c k v * upVel Δ k v) * tSlope Q x η l =
        (∑ v, tGrad Q x η c l v * upVel Δ l v) * tSlope Q x η k := by
    intro Δ k l
    obtain ⟨ρ, hρ, hρc⟩ := hsurj Δ
    have hker : ∀ m, poleM Q x (fun S ↦ Δ S + (-1) * ρ S) m +
        poleLim Q x η m * poleN Q x (fun S ↦ Δ S + (-1) * ρ S) m = 0 := by
      intro m
      rw [poleM_lin, poleN_lin]
      linear_combination (-1 : K) * hρc m
    have h := fibre_firstOrder_cross hMA hcross x hA0 hB0 η hN c h0 hw3 _ hker k l
    have hρ0 : ∀ j : Fin 5, ∑ v, tGrad Q x η c j v * upVel ρ j v = 0 := by
      intro j
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hvb : v = bot4V
      · rw [hvb, hbot j, zero_mul]
      · have hw : 2 ≤ Cube.weight (Fin.insertNth j true v : Vertex 5) := by
          have h1 := one_le_weight_s2t v hvb
          rw [wt_ins_true_s2t]; omega
        unfold upVel
        rw [hρ _ hw]
        simp
    have hsplit : ∀ j : Fin 5, ∑ v, tGrad Q x η c j v * upVel (fun S ↦ Δ S + (-1) * ρ S) j v =
        ∑ v, tGrad Q x η c j v * upVel Δ j v := by
      intro j
      have hj : ∑ v, tGrad Q x η c j v * upVel (fun S ↦ Δ S + (-1) * ρ S) j v =
          (∑ v, tGrad Q x η c j v * upVel Δ j v) +
            (-1) * ∑ v, tGrad Q x η c j v * upVel ρ j v := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [upVel_lin]; ring
      rw [hj, hρ0 j]; ring
    rw [hsplit k, hsplit l] at h
    exact h
  obtain ⟨l, hl⟩ := exists_false_s2t i v₀ hv
  have hSlt : Cube.weight (Fin.insertNth i true v₀ : Vertex 5) < 4 := by
    rw [wt_ins_true_s2t]; rcases hv with h | h <;> omega
  have h := step2 (Pi.single (Fin.insertNth i true v₀ : Vertex 5) 1) i l
  have hi' : ∑ v, tGrad Q x η c i v *
      upVel (Pi.single (Fin.insertNth i true v₀ : Vertex 5) 1) i v = tGrad Q x η c i v₀ := by
    rw [Finset.sum_eq_single v₀]
    · unfold upVel
      rw [if_pos hSlt, Pi.single_eq_same, mul_one]
    · intro v _ hne
      have hne' : (Fin.insertNth i true v : Vertex 5) ≠ Fin.insertNth i true v₀ := fun h' ↦
        hne (Fin.insertNth_right_injective (α := fun _ : Fin 5 ↦ Bool) (p := i) true h')
      unfold upVel
      rw [Pi.single_eq_of_ne hne']
      simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hl' : ∑ v, tGrad Q x η c l v *
      upVel (Pi.single (Fin.insertNth i true v₀ : Vertex 5) 1) l v = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hne' : (Fin.insertNth l true v : Vertex 5) ≠ Fin.insertNth i true v₀ := by
      intro h'
      have h2 := congrFun h' l
      rw [Fin.insertNth_apply_same, hl] at h2
      exact Bool.noConfusion h2
    unfold upVel
    rw [Pi.single_eq_of_ne hne']
    simp
  rw [hi', hl', zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (hreg l)

/-! ### Case (T): conormality from the vanishing on the collapsed profile -/

private theorem degreeOf_topAt_le_s2t {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (c : K) (v : Vertex 4) : (topAt c Q).degreeOf v ≤ 1 := by
  unfold topAt
  refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
  exact (degreeOf_C_mul_le _ v c).trans
    ((IntegrableSystems.BHCC.GlobalO1LevelIdeal.degreeOf_pderiv_le' top4V v Q).trans (hMA v))

private theorem upLim_weight_one_s2t (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (z : Fin 5 → K) (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 1) :
    upLim Q x z k v = x 2 := by
  have hw : Cube.weight (Fin.insertNth k true v : Vertex 5) = 2 := by rw [wt_ins_true_s2t, hv]
  have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
  have key : ∀ i : Fin 5, (i : ℕ) = 2 →
      (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) i = x 2 := by
    intro i hi
    have h2 : i = 2 := Fin.ext hi
    subst h2; rfl
  unfold upLim
  rw [dif_pos hlt]
  exact key _ hw

private theorem upLim_weight_two_s2t (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (z : Fin 5 → K) (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2) :
    upLim Q x z k v = x 3 := by
  have hw : Cube.weight (Fin.insertNth k true v : Vertex 5) = 3 := by rw [wt_ins_true_s2t, hv]
  have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
  have key : ∀ i : Fin 5, (i : ℕ) = 3 →
      (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) i = x 3 := by
    intro i hi
    have h3 : i = 3 := Fin.ext hi
    subst h3; rfl
  unfold upLim
  rw [dif_pos hlt]
  exact key _ hw

/-- **Case (T): the transverse gradient vanishes at the blown-up point.** Let `Q(·, top = c)`
vanish on the collapsed profile over `(x₂, x₃)`: at every point whose weight-1 entries are `x 2`
and whose weight-2 entries are `x 3` (bottom and weight-3 entries arbitrary). In case (T) this
holds with `c = f(x 3)`. If all five upper faces are regular at their limit points and the
constraint forms can be solved in the bottom and weight-1 coordinates, then every weight-1 and
weight-2 partial derivative of `Q(·, top = c)` vanishes at the limit points: the conormality
hypotheses of `transverse_grad_eq_zero` follow from the profile by multiaffinity. -/
theorem transverse_grad_eq_zero_of_profile [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0) (c : K)
    (hreg : ∀ k : Fin 5, tSlope Q x η k ≠ 0)
    (hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0)
    (hsurj : ∀ Δ : Vertex 5 → K, ∃ ρ : Vertex 5 → K, (∀ S, 2 ≤ Cube.weight S → ρ S = 0) ∧
      ∀ m, poleM Q x ρ m + poleLim Q x η m * poleN Q x ρ m =
        poleM Q x Δ m + poleLim Q x η m * poleN Q x Δ m)
    (i : Fin 5) (v₀ : Vertex 4) (hv : Cube.weight v₀ = 1 ∨ Cube.weight v₀ = 2) :
    tGrad Q x η c i v₀ = 0 := by
  have hU1 : ∀ (k : Fin 5) (v : Vertex 4), Cube.weight v = 1 →
      upLim Q x (poleLim Q x η) k v = x 2 := fun k v h ↦ upLim_weight_one_s2t Q x _ k v h
  have hU2 : ∀ (k : Fin 5) (v : Vertex 4), Cube.weight v = 2 →
      upLim Q x (poleLim Q x η) k v = x 3 := fun k v h ↦ upLim_weight_two_s2t Q x _ k v h
  have hgrad : ∀ (k : Fin 5) (v : Vertex 4), Cube.weight v ≠ 1 → Cube.weight v ≠ 2 →
      tGrad Q x η c k v = 0 := by
    intro k v h1 h2
    have hupd : ∀ t : K,
        eval (Function.update (upLim Q x (poleLim Q x η) k) v t) (topAt c Q) = 0 := by
      intro t
      refine hprof _ (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      · rw [Function.update_of_ne (fun h : w = v ↦ h1 (by rw [← h]; exact hw)), hU1 k w hw]
      · rw [Function.update_of_ne (fun h : w = v ↦ h2 (by rw [← h]; exact hw)), hU2 k w hw]
    have h := eval_update_of_degreeOf_le_one (degreeOf_topAt_le_s2t hMA c v)
      (upLim Q x (poleLim Q x η) k) 1
    rw [hupd 1, hupd 0, one_mul, add_zero] at h
    exact h.symm
  exact transverse_grad_eq_zero hMA hcross x hA0 hB0 η hN c hreg
    (fun k ↦ hprof _ (hU1 k) (hU2 k))
    (fun k v h3 ↦ hgrad k v (by omega) (by omega))
    (fun k ↦ hgrad k bot4V (by decide) (by decide))
    hsurj i v₀ hv

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
