module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2Main

/-!
# The 5-cube cross identity along a formal path through pole base points (lane N11J)

This module proves no exclusion and discharges no open hypothesis. It is a tool: the power-series
form of the cross identity of the upper faces of the 5-cube along a formal path of initial data
whose lower solves may be indeterminate at `ε = 0`.

Let `P` be multiaffine with all cross polynomials `crossPoly4 (polyFn P) i l` zero, and let
`a : InitialVertex 4 → K⟦X⟧` be a formal path of the 26 initial data. Suppose that on every lower
face `m` the slope and the constant term factor as `X ^ r m · qA m` and `X ^ r m · qB m` with
`qA m` a unit (`constantCoeff (qA m) ≠ 0`); the common factor `X ^ r m` may vanish at `ε = 0`.
Then the upper-face profile `poleUpSer a qA qB i` (the data `a` at the initial vertices,
`−qB m · (qA m)⁻¹` at the weight-four vertex missing `m`, `0` at the top) satisfies

* `poleSeries_cross`: `K₀(f_i) · ∂(f_l) = K₀(f_l) · ∂(f_i)` in `K⟦X⟧`, where `K₀ = killVarBT top4V P`
  is the constant term and `∂ = pderiv top4V P` the slope of `P` in the top variable;
* `poleSeries_cross_of_consistent5`: the same from `Consistent5 (polyFn P)`.

This is `crossPoly4_path_limit_pair` (`World2S2PoleLine`) to all orders, and
`allDeg_oneStep_general_series_cross_eq` (`OneStepAllOrderDivAllDeg`) without the assumption that
the lower slopes are nonzero at the base point. Proof: evaluate `crossPoly4 = 0` at `a`; the
homogenization commutes with ring maps (`map_homog4_ps`); at the weight-four slots factor out
`X ^ r m · qA m` (`homog4_mul`); identify `homog4 (polyFn P) f 1` with `eval₂ C f P` and the
top-slope homogenization with `eval₂ C f (pderiv top4V P)` (polynomial identities checked
pointwise by `homog4_one`, then `MvPolynomial.funext` over the infinite field `K`); cancel the
nonzero scale factors in the domain `K⟦X⟧`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2

section PoleSeries

variable {K : Type*} [Field K]

private theorem weight_insertNth_true_top4V_ps (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by
  revert k; decide

/-- Ring maps that fix `K` commute with `homog4`. -/
private theorem map_homog4_ps {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →+* B) (hφ : ∀ c : K, φ (algebraMap K A c) = algebraMap K B c)
    (Q : (Vertex 4 → K) → K) (n d : Vertex 4 → A) :
    φ (homog4 Q n d) = homog4 Q (fun v ↦ φ (n v)) (fun v ↦ φ (d v)) := by
  simp only [homog4, map_sum, map_mul, map_prod, map_sub, hφ]

private theorem eval₂Hom_PS_algebraMap {σ : Type*} (g : σ → PowerSeries K) (c : K) :
    eval₂Hom (PowerSeries.C) g (algebraMap K (MvPolynomial σ K) c) =
      algebraMap K (PowerSeries K) c := by
  rw [MvPolynomial.algebraMap_eq, coe_eval₂Hom, eval₂_C]
  rfl

/-- Interpolation as a polynomial identity: `homog4 (polyFn P) X 1 = P` for multiaffine `P`. -/
private theorem homog4_X_one_ps [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    homog4 (polyFn P) (X : Vertex 4 → MvPolynomial (Vertex 4) K) 1 = P := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_homog4]
  simp only [eval_X, Pi.one_apply, map_one]
  exact homog4_one (multiAffine4_polyFn hMA) z

/-- The top-slope homogenization is `pderiv top4V P`, as a polynomial identity. -/
private theorem homog4_X_top_ps [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    homog4 (polyFn P) (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 1)
      (update 1 top4V 0) = pderiv top4V P := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_homog4]
  have hn : (fun v ↦ eval z (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 1 v)) =
      update z top4V 1 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  have hd : (fun v ↦ eval z (update (1 : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0 v)) =
      update (1 : Vertex 4 → K) top4V 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  have h1 : update (1 : Vertex 4 → K) top4V 1 = 1 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  have hQ := multiAffine4_polyFn hMA
  rw [hn, hd, homog4_update_top, h1, homog4_one hQ, homog4_one hQ]
  have hlin := eval_update_of_degreeOf_le_one (hMA top4V) z 1
  simp only [polyFn]
  linear_combination hlin

/-- `eval₂ C g P = homog4 (polyFn P) g 1` in `K⟦X⟧` for multiaffine `P`. -/
private theorem eval₂_PS_eq_homog4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (g : Vertex 4 → PowerSeries K) :
    eval₂ PowerSeries.C g P = homog4 (polyFn P) g 1 := by
  have h := congrArg (eval₂Hom (PowerSeries.C) g) (homog4_X_one_ps hMA)
  rw [map_homog4_ps _ (eval₂Hom_PS_algebraMap g)] at h
  rw [← coe_eval₂Hom, ← h]
  simp only [coe_eval₂Hom, eval₂_X, Pi.one_apply, eval₂_one]
  rfl

/-- `eval₂ C g (pderiv top4V P)` is the top-slope homogenization at `g`. -/
private theorem eval₂_PS_pderiv_eq_homog4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (g : Vertex 4 → PowerSeries K) :
    eval₂ PowerSeries.C g (pderiv top4V P) =
      homog4 (polyFn P) (update g top4V 1) (update 1 top4V 0) := by
  have h := congrArg (eval₂Hom (PowerSeries.C) g) (homog4_X_top_ps hMA)
  rw [map_homog4_ps _ (eval₂Hom_PS_algebraMap g)] at h
  rw [← coe_eval₂Hom, ← h]
  congr 1
  · funext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  · funext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]

/-- Upper-face profile along a formal path `a` with lower pairs `X^{r m}·(qA m, qB m)`:
the data `a` at the initial vertices, `−qB m · (qA m)⁻¹` at the weight-4 vertex missing `m`,
`0` at the top. -/
def poleUpSer (a : Cube.InitialVertex 4 → PowerSeries K) (qA qB : Fin 5 → PowerSeries K)
    (i : Fin 5) (v : Vertex 4) : PowerSeries K :=
  if h : Cube.weight (Fin.insertNth i true v) < 4 then a ⟨_, h⟩
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    -qB (missCoord (Fin.insertNth i true v)) * (qA (missCoord (Fin.insertNth i true v)))⁻¹
  else 0

/-- **The cross identity along a formal path through pole base points.** For multiaffine `P`
with all cross polynomials zero, along a formal path `a` of initial data whose lower slopes and
constant terms are `X ^ r m · qA m` and `X ^ r m · qB m` with `qA m` a unit, the upper-face
profiles `poleUpSer a qA qB i` satisfy the cross identity between the constant term
`killVarBT top4V P` and the slope `pderiv top4V P` in the top variable, in `K⟦X⟧`. -/
theorem poleSeries_cross [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn P) i l = 0)
    (a : Cube.InitialVertex 4 → PowerSeries K) (r : Fin 5 → ℕ) (qA qB : Fin 5 → PowerSeries K)
    (hA : ∀ m, eval₂ PowerSeries.C a (lowerA4 (polyFn P) m) = PowerSeries.X ^ r m * qA m)
    (hB : ∀ m, eval₂ PowerSeries.C a (lowerB4 (polyFn P) m) = PowerSeries.X ^ r m * qB m)
    (hq : ∀ m, PowerSeries.constantCoeff (qA m) ≠ 0) (i l : Fin 5) :
    eval₂ PowerSeries.C (poleUpSer a qA qB i) (killVarBT top4V P) *
        eval₂ PowerSeries.C (poleUpSer a qA qB l) (pderiv top4V P) =
      eval₂ PowerSeries.C (poleUpSer a qA qB l) (killVarBT top4V P) *
        eval₂ PowerSeries.C (poleUpSer a qA qB i) (pderiv top4V P) := by
  classical
  set Q := polyFn P
  set ψ := eval₂Hom (PowerSeries.C) a with hψ
  have hψa : ∀ p, ψ p = eval₂ PowerSeries.C a p := fun _ ↦ rfl
  let c (k : Fin 5) (v : Vertex 4) : PowerSeries K :=
    if Cube.weight (Fin.insertNth k true v) = 4 then
      PowerSeries.X ^ r (missCoord (Fin.insertNth k true v)) *
        qA (missCoord (Fin.insertNth k true v))
    else 1
  have hc_top (k : Fin 5) : c k top4V = 1 := by
    simp [c, weight_insertNth_true_top4V_ps k]
  have hf_top (k : Fin 5) : poleUpSer a qA qB k top4V = 0 := by
    simp [poleUpSer, weight_insertNth_true_top4V_ps k]
  have hqA_ne (m : Fin 5) : qA m ≠ 0 := fun h ↦ hq m (by rw [h, map_zero])
  have hc_ne (k : Fin 5) : (∏ v, c k v) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    dsimp only [c]
    split_ifs
    · exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (hqA_ne _)
    · exact one_ne_zero
  -- slots off the top
  have hN (k : Fin 5) (cc : MvPolynomial (InitialVertex 4) K) (v : Vertex 4) (hv : v ≠ top4V) :
      ψ (upperN4 Q cc k v) = c k v * poleUpSer a qA qB k v := by
    rw [hψa]
    simp only [upperN4, c, poleUpSer]
    rcases weight_cases (Fin.insertNth k true v) with h | h | h
    · have h4 : Cube.weight (Fin.insertNth k true v) ≠ 4 := by omega
      simp only [h, ↓reduceDIte, h4, ↓reduceIte, eval₂_X, one_mul]
    · simp only [h, lt_irrefl, ↓reduceDIte, ↓reduceIte, eval₂_neg, hB]
      have hinv := PowerSeries.mul_inv_cancel (qA (missCoord (Fin.insertNth k true v)))
        (hq _)
      linear_combination
        (PowerSeries.X ^ r (missCoord (Fin.insertNth k true v)) *
          qB (missCoord (Fin.insertNth k true v))) * hinv
    · exact absurd ((insertNth_eq_top5_iff k true v).mp h).2 hv
  have hD (k : Fin 5) (cc : MvPolynomial (InitialVertex 4) K) (v : Vertex 4) (hv : v ≠ top4V) :
      ψ (upperD4 Q cc k v) = c k v := by
    rw [hψa]
    simp only [upperD4, c]
    rcases weight_cases (Fin.insertNth k true v) with h | h | h
    · have h4 : Cube.weight (Fin.insertNth k true v) ≠ 4 := by omega
      simp only [h, ↓reduceIte, h4, eval₂_one]
    · simp only [h, lt_irrefl, ↓reduceIte, hA]
    · exact absurd ((insertNth_eq_top5_iff k true v).mp h).2 hv
  have hupN_top (k : Fin 5) (cc : MvPolynomial (InitialVertex 4) K) :
      upperN4 Q cc k top4V = cc := by
    simp [upperN4, weight_insertNth_true_top4V_ps k]
  have hupD_top (k : Fin 5) (cc : MvPolynomial (InitialVertex 4) K) :
      upperD4 Q cc k top4V = cc := by
    simp [upperD4, weight_insertNth_true_top4V_ps k]
  have hφ : ∀ x : K, ψ (algebraMap K _ x) = algebraMap K (PowerSeries K) x :=
    eval₂Hom_PS_algebraMap a
  have hub (k : Fin 5) :
      eval₂ PowerSeries.C a (upperB4 Q k) =
        (∏ v, c k v) * eval₂ PowerSeries.C (poleUpSer a qA qB k) P := by
    rw [← hψa, upperB4, map_homog4_ps ψ hφ]
    have h1 : (fun v ↦ ψ (upperN4 Q 0 k v)) = fun v ↦ c k v * poleUpSer a qA qB k v := by
      funext v; by_cases hv : v = top4V
      · subst hv; rw [hupN_top, map_zero, hc_top, hf_top, mul_zero]
      · exact hN k 0 v hv
    have h2 : (fun v ↦ ψ (upperD4 Q 1 k v)) = fun v ↦ c k v * (1 : Vertex 4 → PowerSeries K) v := by
      funext v; by_cases hv : v = top4V
      · subst hv; rw [hupD_top, map_one, hc_top, Pi.one_apply, mul_one]
      · rw [hD k 1 v hv, Pi.one_apply, mul_one]
    rw [h1, h2, homog4_mul, eval₂_PS_eq_homog4 hMA]
  have hua (k : Fin 5) :
      eval₂ PowerSeries.C a (upperA4 Q k) =
        (∏ v, c k v) * eval₂ PowerSeries.C (poleUpSer a qA qB k) (pderiv top4V P) := by
    rw [← hψa, upperA4, map_homog4_ps ψ hφ]
    have h1 : (fun v ↦ ψ (upperN4 Q 1 k v)) =
        fun v ↦ c k v * update (poleUpSer a qA qB k) top4V 1 v := by
      funext v; by_cases hv : v = top4V
      · subst hv; rw [hupN_top, map_one, hc_top, update_self, mul_one]
      · rw [hN k 1 v hv, update_of_ne hv]
    have h2 : (fun v ↦ ψ (upperD4 Q 0 k v)) =
        fun v ↦ c k v * update (1 : Vertex 4 → PowerSeries K) top4V 0 v := by
      funext v; by_cases hv : v = top4V
      · subst hv; rw [hupD_top, map_zero, hc_top, update_self, mul_zero]
      · rw [hD k 0 v hv, update_of_ne hv, Pi.one_apply, mul_one]
    rw [h1, h2, homog4_mul, eval₂_PS_pderiv_eq_homog4 hMA]
  have hkill (k : Fin 5) :
      eval₂ PowerSeries.C (poleUpSer a qA qB k) (killVarBT top4V P) =
        eval₂ PowerSeries.C (poleUpSer a qA qB k) P := by
    rw [eval₂_killVarBT]
    congr 1
    rw [update_eq_self_iff, hf_top]
  have h := congrArg (eval₂ PowerSeries.C a) (hcross i l)
  simp only [crossPoly4, eval₂_sub, eval₂_mul, eval₂_zero, hub, hua] at h
  rw [hkill, hkill]
  have hfac : (∏ v, c i v) * (∏ v, c l v) *
      (eval₂ PowerSeries.C (poleUpSer a qA qB i) P *
          eval₂ PowerSeries.C (poleUpSer a qA qB l) (pderiv top4V P) -
        eval₂ PowerSeries.C (poleUpSer a qA qB l) P *
          eval₂ PowerSeries.C (poleUpSer a qA qB i) (pderiv top4V P)) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hc_ne i) (hc_ne l)))

/-- `poleSeries_cross` with the hypothesis `Consistent5 (polyFn P)`. -/
theorem poleSeries_cross_of_consistent5 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (a : Cube.InitialVertex 4 → PowerSeries K) (r : Fin 5 → ℕ) (qA qB : Fin 5 → PowerSeries K)
    (hA : ∀ m, eval₂ PowerSeries.C a (lowerA4 (polyFn P) m) = PowerSeries.X ^ r m * qA m)
    (hB : ∀ m, eval₂ PowerSeries.C a (lowerB4 (polyFn P) m) = PowerSeries.X ^ r m * qB m)
    (hq : ∀ m, PowerSeries.constantCoeff (qA m) ≠ 0) (i l : Fin 5) :
    eval₂ PowerSeries.C (poleUpSer a qA qB i) (killVarBT top4V P) *
        eval₂ PowerSeries.C (poleUpSer a qA qB l) (pderiv top4V P) =
      eval₂ PowerSeries.C (poleUpSer a qA qB l) (killVarBT top4V P) *
        eval₂ PowerSeries.C (poleUpSer a qA qB i) (pderiv top4V P) :=
  poleSeries_cross hMA
    (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hc) a r qA qB hA hB hq i l

end PoleSeries

end IntegrableSystems.BHCC.GlobalO1Branch2W2
