module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1Boundary
public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.BalancedExclusion

/-!
# World II, stratum `(1,1)`: the Π-facet at slot `0` or `3` excludes the stratum (lane L4s-facet)

Theorem 15.6 of `docs/conjectures/o1-branch2-world2.md` for `n₀ ∈ {0, 3}`, kernel-checked.

* `botTopDisc_eq_zero_of_wtOneEq_of_piFacet`: let `n₀ ∈ {0, 3}` and let `Q` be multiaffine with all
  cross polynomials `crossPoly4 (polyFn Q) i j` zero, `allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`, and
  `splitRegPoly Q * clearedGradX Q (lagW3 n₀) ≠ 0`. If the top solve of `Q` on the profiles
  "bottom `b`, weight 1 `x₁`, weight 2 `x₂`, weight 3 `u`" depends only on `u n₀`
  (`PiFacetSlot Q n₀`), then `botTopDisc Q` vanishes on every profile with equal weight-1 values.
* `hypN11WtOneEqOfPiFacetAt_zero`, `hypN11WtOneEqOfPiFacetAt_three`:
  `HypN11WtOneEqOfPiFacetAt K 0 n₀'` and `HypN11WtOneEqOfPiFacetAt K 3 n₀'` for every `n₀'`.
* `n11PairHyp_zero_of_piFacetAt`, `n11PairHyp_three_of_piFacetAt`:
  `HypN11PiFacetAt K n₀ n₀' → N11PairHyp K n₀ n₀'` for `n₀ ∈ {0, 3}`.

Proof, for the configuration `(n₀, f₀) = (0, 0)` or `(3, 4)` (`f₀` the special face). Five-cube
data: bottom `x₀`, weight 1 `x₁`, weight 2 `x₂`, ten free weight-3 values `u e`, `e` an edge of
`K₅` (the two false coordinates).
1. Lower face `k` has the Π-profile with weight-3 vector `m ↦ u (edge5Of k m)`; by the facet its
   solve depends only on `u (edge5Of k n₀)`. The three pivot faces `j` (`{2,3,4}` resp. `{0,1,2}`)
   see only the edges avoiding `j`, so changing the edges through `j` does not change upper face
   `j`; the cross identity of faces `f₀`, `j` (three pivots) connects upper face `f₀` at `u` with
   upper face `f₀` at `u* = starE …` (edges through `f₀` set to the value on `(0,1)` resp. `(3,4)`,
   the others to `c`). This is first proved on a Zariski open set and then as a polynomial
   identity in `u` (`crossA_zero`).
2. At `u*` the upper face `f₀` is layered `(x₁, x₂, c, T)` with `T` its weight-3 value at
   `lagW3 n₀` at `u`. The four weight-3 values of upper face `f₀` at `u` are Möbius functions of
   the four values on the edges through `f₀`, one each, with nonzero determinant (from
   `clearedGradX Q (lagW3 n₀) ≠ 0`); so the cross identity holds for all weight-3 values
   (`mob_density`, Mathlib's `MvPolynomial.funext_set`), then for all weight-2 values and all
   `(x₀, x₁, x₂, c)` (`rho_zero_all`).
3. On a layered profile `B α = β A` (`allDegDisc Q = 0`); comparing coefficients in the bottom
   value gives `α² · botTopDisc = 0` on the weight-1-equal profiles, and `α ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

local notation "E5" => GlobalO1LevelIdeal.Edge5

section World2N1N1BoundaryFacetSec

variable {K : Type*} [Field K] {n₀ : Fin 4} {f₀ : Fin 5}

/-- The Π-facet at slot `n₀`: on the profiles "bottom `b`, weight 1 `x₁`, weight 2 `x₂`, weight 3
`u`", the pairs (constant term, slope) of `Q` in the top value are proportional for two weight-3
vectors with the same value at slot `n₀`. -/
def PiFacetSlot (Q : MvPolynomial (Vertex 4) K) (n₀ : Fin 4) : Prop :=
  ∀ (b x₁ x₂ : K) (u u' : Fin 4 → K), u n₀ = u' n₀ →
    eval u (topB Q b x₁ x₂) * eval u' (topA Q b x₁ x₂) =
      eval u' (topB Q b x₁ x₂) * eval u (topA Q b x₁ x₂)

/-! ### Finite combinatorics -/

/-- The two configurations: slot `0` with special face `0`, slot `3` with special face `4`. -/
private def Cfg (n₀ : Fin 4) (f₀ : Fin 5) : Prop := (n₀ = 0 ∧ f₀ = 0) ∨ (n₀ = 3 ∧ f₀ = 4)

/-- The other endpoint of an edge through `f`. -/
private def oth (f : Fin 5) (e : E5) : Fin 5 := if e.1.1 = f then e.1.2 else e.1.1

/-- The edge in slot `n₀` of lower face `f₀.succAbove n₀`: `(0,1)` or `(3,4)`. -/
private def eS (n₀ : Fin 4) (f₀ : Fin 5) : E5 := edge5Of (f₀.succAbove n₀) n₀

/-- The three pivot faces. -/
private def pv (f₀ : Fin 5) : Fin 3 → Fin 5 := if f₀ = 0 then ![2, 3, 4] else ![0, 1, 2]

private theorem weight_insertNth_true_succ_bf (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by
  revert k v; decide

private theorem missCoord_insertNth_true_lagW3_bf (k : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 m)) = k.succAbove m := by
  revert k m; decide

private theorem missCoord_insertNth_true_ne_bf (k : Fin 5) (v : Vertex 4)
    (h : Cube.weight (Fin.insertNth k true v) = 4) : missCoord (Fin.insertNth k true v) ≠ k := by
  revert k v h; decide

private theorem edge5OfW3_insertNth_true_bf (k : Fin 5) (v : Vertex 4)
    (h : Cube.weight (Fin.insertNth k true v) < 4) (h3 : Cube.weight (Fin.insertNth k true v) = 3) :
    ¬ ((edge5OfW3 ⟨Fin.insertNth k true v, h⟩).1.1 = k ∨
      (edge5OfW3 ⟨Fin.insertNth k true v, h⟩).1.2 = k) := by
  revert k v h h3; decide

private theorem pv_piv_bf (hc : Cfg n₀ f₀) (i : Fin 3) :
    pv f₀ i ≠ f₀ ∧ pv f₀ i ≠ f₀.succAbove n₀ := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert i <;> decide

private theorem edge5Of_avoid_bf (hc : Cfg n₀ f₀) (j k : Fin 5)
    (hj : j ≠ f₀ ∧ j ≠ f₀.succAbove n₀) (hk : k ≠ j) :
    ¬ ((edge5Of k n₀).1.1 = j ∨ (edge5Of k n₀).1.2 = j) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j k hj hk <;> decide

private theorem edge5Of_face_slot_bf (hc : Cfg n₀ f₀) (n : Fin 4) :
    ((edge5Of (f₀.succAbove n) n₀).1.1 = f₀ ∨ (edge5Of (f₀.succAbove n) n₀).1.2 = f₀) ∧
      dIdx f₀ (oth f₀ (edge5Of (f₀.succAbove n) n₀)) = n := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert n <;> decide

private theorem edge5Of_face_ne_bf (hc : Cfg n₀ f₀) (n m : Fin 4) (hm : m ≠ n₀) :
    ¬ ((edge5Of (f₀.succAbove n) m).1.1 = f₀ ∨ (edge5Of (f₀.succAbove n) m).1.2 = f₀) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert n m hm <;> decide

private theorem edge_eq_eS_bf (hc : Cfg n₀ f₀) (e : E5)
    (h1 : ¬ (e.1.1 = pv f₀ 0 ∨ e.1.2 = pv f₀ 0)) (h2 : ¬ (e.1.1 = pv f₀ 1 ∨ e.1.2 = pv f₀ 1))
    (h3 : ¬ (e.1.1 = pv f₀ 2 ∨ e.1.2 = pv f₀ 2)) : e = eS n₀ f₀ := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert e h1 h2 h3 <;> decide

/-- The weight-2 vertex of the 4-cube whose image in upper face `f₀` of the five-cube has false
coordinates `e` (for an edge `e` avoiding `f₀`). -/
private def vertOf (f₀ : Fin 5) (e : E5) : Vertex 4 :=
  fun m ↦ !(decide (f₀.succAbove m = e.1.1) || decide (f₀.succAbove m = e.1.2))

private theorem vertOf_edge5OfW3_bf (f₀ : Fin 5) (v : Vertex 4)
    (h : Cube.weight (Fin.insertNth f₀ true v) < 4) (h2 : Cube.weight v = 2) :
    vertOf f₀ (edge5OfW3 ⟨Fin.insertNth f₀ true v, h⟩) = v := by
  revert f₀ v h h2; decide

private theorem weight_eq_zero_iff_bf (v : Vertex 4) : Cube.weight v = 0 ↔ v = bot4V := by
  revert v; decide

private theorem weight_eq_four_iff_bf (v : Vertex 4) : Cube.weight v = 4 ↔ v = top4V := by
  revert v; decide

/-! ### Generic constructors -/

/-- Five-cube initial data: bottom `x₀`, weight 1 `x₁`, weight 2 `x₂`, weight 3 `u e`. -/
private def datR {R : Type*} (x₀ x₁ x₂ : R) (u : E5 → R) (w : InitialVertex 4) : R :=
  if Cube.weight w.1 = 0 then x₀ else if Cube.weight w.1 = 1 then x₁
  else if Cube.weight w.1 = 2 then x₂ else u (edge5OfW3 w)

private theorem map_datR {R S : Type*} (φ : R → S) (x₀ x₁ x₂ : R) (u : E5 → R) :
    (fun w ↦ φ (datR x₀ x₁ x₂ u w)) = datR (φ x₀) (φ x₁) (φ x₂) (fun e ↦ φ (u e)) := by
  funext w; unfold datR; split_ifs <;> rfl

/-- The edges through `f` get `u es`, the others `c`. -/
private def starE {R : Type*} (f : Fin 5) (es : E5) (c : R) (u : E5 → R) : E5 → R :=
  fun e ↦ if e.1.1 = f ∨ e.1.2 = f then u es else c

/-- The edges through `j` get `v`, the others `u`. -/
private def mixE {R : Type*} (j : Fin 5) (u v : E5 → R) : E5 → R :=
  fun e ↦ if e.1.1 = j ∨ e.1.2 = j then v e else u e

private theorem map_starE {R S : Type*} (φ : R → S) (f : Fin 5) (es : E5) (c : R) (u : E5 → R) :
    (fun e ↦ φ (starE f es c u e)) = starE f es (φ c) (fun e ↦ φ (u e)) := by
  funext e; unfold starE; split_ifs <;> rfl

private theorem map_mixE {R S : Type*} (φ : R → S) (j : Fin 5) (u v : E5 → R) :
    (fun e ↦ φ (mixE j u v e)) = mixE j (fun e ↦ φ (u e)) (fun e ↦ φ (v e)) := by
  funext e; unfold mixE; split_ifs <;> rfl

/-- A profile: bottom `x₁`, weight 1 `x₂`, weight 2 `N`, weight 3 `l`, top `c`. -/
private def prof {R : Type*} (x₁ x₂ c : R) (N : Vertex 4 → R) (l : Fin 4 → R) (v : Vertex 4) : R :=
  if Cube.weight v = 0 then x₁ else if Cube.weight v = 1 then x₂
  else if Cube.weight v = 2 then N v else if Cube.weight v = 3 then l (lagW3Idx v) else c

private theorem map_prof {R S : Type*} (φ : R → S) (x₁ x₂ c : R) (N : Vertex 4 → R)
    (l : Fin 4 → R) :
    (fun v ↦ φ (prof x₁ x₂ c N l v)) =
      prof (φ x₁) (φ x₂) (φ c) (fun v ↦ φ (N v)) (fun n ↦ φ (l n)) := by
  funext v; unfold prof; split_ifs <;> rfl

private theorem prof_congr {R : Type*} (x₁ x₂ c : R) {N N' : Vertex 4 → R} {l l' : Fin 4 → R}
    (hN : ∀ v, Cube.weight v = 2 → N v = N' v) (hl : l = l') :
    prof x₁ x₂ c N l = prof x₁ x₂ c N' l' := by
  subst hl
  funext v; unfold prof; split_ifs with h0 h1 h2
  · rfl
  · rfl
  · exact hN v h2
  · rfl
  · rfl

private theorem prof_layered (b y c l₀ : K) :
    prof b y 0 (fun _ ↦ c) (fun _ ↦ l₀) = fun v ↦ (![b, y, c, l₀, 0] : Fin 5 → K) (weightFin5 v) := by
  funext v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h <;> simp [prof, weightFin5, h]

/-! ### Lower faces of the five-cube data -/

private theorem datR_eq_w3PerturbInit (x₀ x₁ x₂ : K) (u : E5 → K) :
    datR x₀ x₁ x₂ u = w3PerturbInit x₀ x₁ x₂ 0 u 1 := by
  funext w; simp [datR, w3PerturbInit]

private theorem lower4_datR (x₀ x₁ x₂ : K) (u : E5 → K) (j : Fin 5) :
    lower4 (datR x₀ x₁ x₂ u) j = topProfile x₀ x₁ x₂ (fun m ↦ u (edge5Of j m)) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [lower4, ext0, weight_insertNth_false_top, topProfile_top4V]
  · rw [datR_eq_w3PerturbInit, lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ 0 u 1 j hv]
    simp

private theorem slope4_polyFn_eq {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (f : Vertex 4 → K) : slope4 (polyFn Q) f = eval f (pderiv top4V Q) := by
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) f 1
  unfold slope4 polyFn
  linear_combination h1

private theorem lowerSlope_datR {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ : K) (u : E5 → K) (k : Fin 5) :
    slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ u) k) =
      eval (fun m ↦ u (edge5Of k m)) (topA Q x₀ x₁ x₂) := by
  rw [lower4_datR, slope4_polyFn_eq hMA, eval_topA]

private theorem lowerVal_datR {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ : K) (u : E5 → K) (k : Fin 5) :
    lowerVal4 (polyFn Q) (datR x₀ x₁ x₂ u) k =
      -eval (fun m ↦ u (edge5Of k m)) (topB Q x₀ x₁ x₂) /
        eval (fun m ↦ u (edge5Of k m)) (topA Q x₀ x₁ x₂) := by
  rw [lowerVal4, solve4, lower4_update_top, ← lowerSlope_datR hMA]
  congr 2
  rw [lower4_datR, eval_topB]
  rfl

private theorem lowerVal_eq_of_facet {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hPi : PiFacetSlot Q n₀) {x₀ x₁ x₂ : K} {u u' : E5 → K} {k k' : Fin 5}
    (h0 : u (edge5Of k n₀) = u' (edge5Of k' n₀))
    (hs : slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ u) k) ≠ 0)
    (hs' : slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ u') k') ≠ 0) :
    lowerVal4 (polyFn Q) (datR x₀ x₁ x₂ u) k = lowerVal4 (polyFn Q) (datR x₀ x₁ x₂ u') k' := by
  rw [lowerSlope_datR hMA] at hs hs'
  rw [lowerVal_datR hMA, lowerVal_datR hMA, neg_div, neg_div, neg_inj, div_eq_div_iff hs hs']
  exact hPi x₀ x₁ x₂ _ _ h0

/-! ### Upper faces: evaluation with the lower slopes off the face -/

private theorem eval_upperN4_bf (F : (Vertex 4 → K) → K) (a : InitialData 4 K) (i : Fin 5)
    (c : MvPolynomial (InitialVertex 4) K) :
    (fun v ↦ eval a (upperN4 F c i v)) =
      update (fun v ↦ eval a (upperN4 F 0 i v)) top4V (eval a c) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [upperN4, insertNth_true_top4, weight_top5]
  · rw [update_of_ne hv]
    have hx : Fin.insertNth i true v ≠ top5V := fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upperN4, h3]
    · simp [upperN4, h4]
    · exact absurd h5 hx

private theorem eval_upperD4_bf (F : (Vertex 4 → K) → K) (a : InitialData 4 K) (i : Fin 5)
    (c : MvPolynomial (InitialVertex 4) K) :
    (fun v ↦ eval a (upperD4 F c i v)) =
      update (fun v ↦ eval a (upperD4 F 0 i v)) top4V (eval a c) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [upperD4, insertNth_true_top4, weight_top5]
  · rw [update_of_ne hv]
    have hx : Fin.insertNth i true v ≠ top5V := fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upperD4, h3]
    · simp [upperD4, h4]
    · exact absurd h5 hx

private theorem eval_upperD4_one_ne_zero_bf {F : (Vertex 4 → K) → K} (hQ : MultiAffine4 F)
    (a : InitialData 4 K) (i : Fin 5) (hlow : ∀ k, k ≠ i → slope4 F (lower4 a k) ≠ 0)
    (v : Vertex 4) : eval a (upperD4 F 1 i v) ≠ 0 := by
  rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
  · simp [upperD4, h3]
  · simp only [upperD4, h4, lt_irrefl, ite_false, ite_true, eval_lowerA4 hQ]
    exact hlow _ (missCoord_insertNth_true_ne_bf i v h4)
  · simp [upperD4, h5, weight_top5]

private theorem upper_scaled_bf {F : (Vertex 4 → K) → K} (hQ : MultiAffine4 F)
    (a : InitialData 4 K) (i : Fin 5) (hlow : ∀ k, k ≠ i → slope4 F (lower4 a k) ≠ 0) (c : K) :
    homog4 F (update (fun v ↦ eval a (upperN4 F 0 i v)) top4V c)
        (fun v ↦ eval a (upperD4 F 1 i v)) =
      upperScale4 F a i * F (update (upper4 F a i) top4V c) := by
  rw [homog4_scaled hQ (f := update (upper4 F a i) top4V c), upperScale4]
  intro v
  by_cases hv : v = top4V
  · subst hv
    simp [upperD4, insertNth_true_top4, weight_top5]
  · rw [update_of_ne hv, update_of_ne hv]
    have hx : Fin.insertNth i true v ≠ top5V := fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upperN4, upperD4, upper4, ext1, h3]
    · have hs := hlow (missCoord (Fin.insertNth i true v)) (missCoord_insertNth_true_ne_bf i v h4)
      simp only [upperN4, upperD4, upper4, ext1, h4, lt_irrefl, dite_false,
        ↓reduceIte, map_neg, eval_lowerB4 hQ, eval_lowerA4 hQ, lowerVal4, solve4, lower4_update_top]
      field_simp
    · exact absurd h5 hx

/-- The cleared pair of upper face `i` at data whose lower slopes off face `i` are nonzero. -/
private theorem upper_eval_bf {F : (Vertex 4 → K) → K} (hQ : MultiAffine4 F)
    (a : InitialData 4 K) (i : Fin 5) (hlow : ∀ k, k ≠ i → slope4 F (lower4 a k) ≠ 0) :
    upperScale4 F a i ≠ 0 ∧ eval a (upperB4 F i) = upperScale4 F a i * F (upper4 F a i) ∧
      eval a (upperA4 F i) = upperScale4 F a i * slope4 F (upper4 F a i) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun v _ ↦ eval_upperD4_one_ne_zero_bf hQ a i hlow v, ?_, ?_⟩
  · have hN := eval_upperN4_bf F a i 0
    rw [map_zero] at hN
    rw [upperB4, eval_homog4, hN, upper_scaled_bf hQ a i hlow, upper4_update_top]
  · have hD := eval_upperD4_bf F a i 1
    rw [map_one] at hD
    rw [upperA4, eval_homog4, eval_upperN4_bf, eval_upperD4_bf, map_one, map_zero,
      homog4_update_top, ← hD, upper_scaled_bf hQ a i hlow, upper_scaled_bf hQ a i hlow, slope4]
    ring

/-- The cross identity of two upper faces at data with all lower slopes nonzero. -/
private theorem upper_cross_bf {F : (Vertex 4 → K) → K} (hQ : MultiAffine4 F) {i j : Fin 5}
    (hcross : crossPoly4 F i j = 0) (a : InitialData 4 K)
    (hlow : ∀ k, slope4 F (lower4 a k) ≠ 0) :
    F (upper4 F a i) * slope4 F (upper4 F a j) = F (upper4 F a j) * slope4 F (upper4 F a i) := by
  obtain ⟨hli, hBi, hAi⟩ := upper_eval_bf hQ a i fun k _ ↦ hlow k
  obtain ⟨hlj, hBj, hAj⟩ := upper_eval_bf hQ a j fun k _ ↦ hlow k
  have h := congrArg (MvPolynomial.eval a) hcross
  rw [crossPoly4, map_sub, map_mul, map_mul, hBi, hBj, hAi, hAj, map_zero] at h
  have h' : upperScale4 F a i * upperScale4 F a j *
      (F (upper4 F a i) * slope4 F (upper4 F a j) - F (upper4 F a j) * slope4 F (upper4 F a i)) =
      0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (mul_ne_zero hli hlj))

private theorem pc_trans {F : (Vertex 4 → K) → K} {f g h : Vertex 4 → K}
    (h1 : F f * slope4 F g = F g * slope4 F f) (h2 : F g * slope4 F h = F h * slope4 F g)
    (hg : slope4 F g ≠ 0) : F f * slope4 F h = F h * slope4 F f := by
  have h' : slope4 F g * (F f * slope4 F h - F h * slope4 F f) = 0 := by
    linear_combination slope4 F h * h1 + slope4 F f * h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hg)

/-- A pivot face `j` does not see the edges through `j`. -/
private theorem upper4_pivot_eq {Q : MvPolynomial (Vertex 4) K} (hc : Cfg n₀ f₀) (hMA : IsMultiAffine Q)
    (hPi : PiFacetSlot Q n₀) {x₀ x₁ x₂ : K} (j : Fin 5) (hj : j ≠ f₀ ∧ j ≠ f₀.succAbove n₀)
    {u u' : E5 → K} (hagree : ∀ e : E5, ¬ (e.1.1 = j ∨ e.1.2 = j) → u e = u' e)
    (hl : ∀ k, k ≠ j → slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ u) k) ≠ 0)
    (hl' : ∀ k, k ≠ j → slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ u') k) ≠ 0) :
    upper4 (polyFn Q) (datR x₀ x₁ x₂ u) j = upper4 (polyFn Q) (datR x₀ x₁ x₂ u') j := by
  funext v
  simp only [upper4, ext1]
  by_cases h4 : Cube.weight (Fin.insertNth j true v) < 4
  · rw [dif_pos h4, dif_pos h4]
    unfold datR
    split_ifs with h0 h1 h2
    · rfl
    · rfl
    · rfl
    · have h3 : Cube.weight (Fin.insertNth j true v) = 3 := by
        simp only at h0 h1 h2; omega
      exact hagree _ (edge5OfW3_insertNth_true_bf j v h4 h3)
  · rw [dif_neg h4, dif_neg h4]
    split_ifs with h4'
    · have hk := missCoord_insertNth_true_ne_bf j v h4'
      exact lowerVal_eq_of_facet hMA hPi (hagree _ (edge5Of_avoid_bf hc j _ hj hk))
        (hl _ hk) (hl' _ hk)
    · rfl

private theorem pivot_step {Q : MvPolynomial (Vertex 4) K} (hc : Cfg n₀ f₀) (hMA : IsMultiAffine Q)
    (hcross : ∀ i j, crossPoly4 (polyFn Q) i j = 0) (hPi : PiFacetSlot Q n₀) {x₀ x₁ x₂ : K}
    (j : Fin 5) (hj : j ≠ f₀ ∧ j ≠ f₀.succAbove n₀)
    {u u' : E5 → K} (hagree : ∀ e : E5, ¬ (e.1.1 = j ∨ e.1.2 = j) → u e = u' e)
    (hl : ∀ k, slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ u) k) ≠ 0)
    (hl' : ∀ k, slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ u') k) ≠ 0)
    (hpiv : slope4 (polyFn Q) (upper4 (polyFn Q) (datR x₀ x₁ x₂ u) j) ≠ 0) :
    polyFn Q (upper4 (polyFn Q) (datR x₀ x₁ x₂ u) f₀) *
        slope4 (polyFn Q) (upper4 (polyFn Q) (datR x₀ x₁ x₂ u') f₀) =
      polyFn Q (upper4 (polyFn Q) (datR x₀ x₁ x₂ u') f₀) *
        slope4 (polyFn Q) (upper4 (polyFn Q) (datR x₀ x₁ x₂ u) f₀) := by
  have hQ := multiAffine4_polyFn hMA
  have hV := upper4_pivot_eq hc hMA hPi j hj hagree (fun k _ ↦ hl k) (fun k _ ↦ hl' k)
  have hA := upper_cross_bf hQ (hcross f₀ j) _ hl
  have hB := upper_cross_bf hQ (hcross f₀ j) _ hl'
  rw [← hV] at hB
  have h' : slope4 (polyFn Q) (upper4 (polyFn Q) (datR x₀ x₁ x₂ u) j) *
      (polyFn Q (upper4 (polyFn Q) (datR x₀ x₁ x₂ u) f₀) *
          slope4 (polyFn Q) (upper4 (polyFn Q) (datR x₀ x₁ x₂ u') f₀) -
        polyFn Q (upper4 (polyFn Q) (datR x₀ x₁ x₂ u') f₀) *
          slope4 (polyFn Q) (upper4 (polyFn Q) (datR x₀ x₁ x₂ u) f₀)) = 0 := by
    linear_combination slope4 (polyFn Q) (upper4 (polyFn Q) (datR x₀ x₁ x₂ u') f₀) * hA -
      slope4 (polyFn Q) (upper4 (polyFn Q) (datR x₀ x₁ x₂ u) f₀) * hB
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hpiv)

/-! ### Upper face `f₀` and the polynomial cross identity in the weight-3 data -/

/-- The weight-2 values of upper face `f₀`. -/
private def Wf (f₀ : Fin 5) (u : E5 → K) (v : Vertex 4) : K :=
  if h : Cube.weight (Fin.insertNth f₀ true v) < 4 then u (edge5OfW3 ⟨_, h⟩) else 0

private theorem upper4_face_eq (F : (Vertex 4 → K) → K) (f₀ : Fin 5) (x₀ x₁ x₂ : K) (u : E5 → K) :
    upper4 F (datR x₀ x₁ x₂ u) f₀ =
      prof x₁ x₂ 0 (Wf f₀ u) (fun n ↦ lowerVal4 F (datR x₀ x₁ x₂ u) (f₀.succAbove n)) := by
  funext v
  have hw := weight_insertNth_true_succ_bf f₀ v
  have hle := Cube.CountingCompletion.weight_le v
  simp only [upper4, ext1, prof, Wf]
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have h4 : Cube.weight (Fin.insertNth f₀ true v) < 4 := by omega
    rw [dif_pos h4, if_pos h]
    simp only [datR, show Cube.weight (Fin.insertNth f₀ true v) = 1 by omega]
    rfl
  · have h4 : Cube.weight (Fin.insertNth f₀ true v) < 4 := by omega
    rw [dif_pos h4, if_neg (by omega), if_pos h]
    simp only [datR, show Cube.weight (Fin.insertNth f₀ true v) = 2 by omega]
    rfl
  · have h4 : Cube.weight (Fin.insertNth f₀ true v) < 4 := by omega
    rw [dif_pos h4, if_neg (by omega), if_neg (by omega), if_pos h, dif_pos h4]
    simp only [datR, show Cube.weight (Fin.insertNth f₀ true v) = 3 by omega]
    rfl
  · have h4 : ¬ Cube.weight (Fin.insertNth f₀ true v) < 4 := by omega
    have h4' : Cube.weight (Fin.insertNth f₀ true v) = 4 := by omega
    rw [dif_neg h4, if_pos h4', if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos h]
    have hv3 : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h).symm
    have hm : missCoord (Fin.insertNth f₀ true v) = f₀.succAbove (lagW3Idx v) := by
      conv_lhs => rw [hv3]
      rw [missCoord_insertNth_true_lagW3_bf]
    rw [hm]
  · have h4 : ¬ Cube.weight (Fin.insertNth f₀ true v) < 4 := by omega
    have h4' : ¬ Cube.weight (Fin.insertNth f₀ true v) = 4 := by omega
    rw [dif_neg h4, if_neg h4', if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]

private def datP (x₀ x₁ x₂ : K) (ψ : E5 → MvPolynomial E5 K) :
    InitialVertex 4 → MvPolynomial E5 K :=
  datR (C x₀) (C x₁) (C x₂) ψ

private theorem eval_aeval_datP (x₀ x₁ x₂ : K) (ψ : E5 → MvPolynomial E5 K) (u : E5 → K)
    (F : MvPolynomial (InitialVertex 4) K) :
    MvPolynomial.eval u (aeval (datP x₀ x₁ x₂ ψ) F) =
      MvPolynomial.eval (datR x₀ x₁ x₂ (fun e ↦ MvPolynomial.eval u (ψ e))) F := by
  rw [eval_aeval_eq, datP, map_datR (MvPolynomial.eval u)]
  simp only [eval_C]

private theorem agree_u2_star (hc : Cfg n₀ f₀) (c : K) (u : E5 → K) (e : E5)
    (he : ¬ (e.1.1 = pv f₀ 2 ∨ e.1.2 = pv f₀ 2)) :
    mixE (pv f₀ 1) (mixE (pv f₀ 0) u (starE f₀ (eS n₀ f₀) c u)) (starE f₀ (eS n₀ f₀) c u) e =
      starE f₀ (eS n₀ f₀) c u e := by
  unfold mixE
  by_cases h3 : e.1.1 = pv f₀ 1 ∨ e.1.2 = pv f₀ 1
  · rw [if_pos h3]
  · rw [if_neg h3]
    by_cases h2 : e.1.1 = pv f₀ 0 ∨ e.1.2 = pv f₀ 0
    · rw [if_pos h2]
    · rw [if_neg h2, edge_eq_eS_bf hc e h2 h3 he]
      unfold starE
      rw [if_pos (show (eS n₀ f₀).1.1 = f₀ ∨ (eS n₀ f₀).1.2 = f₀ from
        (edge5Of_face_slot_bf hc n₀).1)]

/-- **Step 1 (polynomial form).** The cleared pair of upper face `0` at `u` is proportional to the
one at `starE f₀ (eS n₀ f₀) c u`, for every `u`, when the layered data `(x₀, x₁, x₂, c)` are forward regular. -/
private theorem crossA_zero {Q : MvPolynomial (Vertex 4) K} [Infinite K] (hc : Cfg n₀ f₀)
    (hMA : IsMultiAffine Q)
    (hcross : ∀ i j, crossPoly4 (polyFn Q) i j = 0) (hPi : PiFacetSlot Q n₀) {x₀ x₁ x₂ c : K}
    (hreg : ForwardRegular4 (polyFn Q) (datR x₀ x₁ x₂ (fun _ ↦ c))) (u : E5 → K) :
    MvPolynomial.eval (datR x₀ x₁ x₂ u) (upperB4 (polyFn Q) f₀) *
        MvPolynomial.eval (datR x₀ x₁ x₂ (starE f₀ (eS n₀ f₀) c u)) (upperA4 (polyFn Q) f₀) =
      MvPolynomial.eval (datR x₀ x₁ x₂ (starE f₀ (eS n₀ f₀) c u)) (upperB4 (polyFn Q) f₀) *
        MvPolynomial.eval (datR x₀ x₁ x₂ u) (upperA4 (polyFn Q) f₀) := by
  classical
  have hQ := multiAffine4_polyFn hMA
  set P := polyFn Q with hP
  let ψX : E5 → MvPolynomial E5 K := X
  let ψS : E5 → MvPolynomial E5 K := starE f₀ (eS n₀ f₀) (C c) X
  let ψ1 : E5 → MvPolynomial E5 K := mixE (pv f₀ 0) ψX ψS
  let ψ2 : E5 → MvPolynomial E5 K := mixE (pv f₀ 1) ψ1 ψS
  have evX : ∀ u : E5 → K, (fun e ↦ MvPolynomial.eval u (ψX e)) = u := fun u ↦
    funext fun e ↦ eval_X _
  have evS : ∀ u : E5 → K, (fun e ↦ MvPolynomial.eval u (ψS e)) = starE f₀ (eS n₀ f₀) c u := by
    intro u; rw [map_starE]; simp
  have ev1 : ∀ u : E5 → K, (fun e ↦ MvPolynomial.eval u (ψ1 e)) = mixE (pv f₀ 0) u (starE f₀ (eS n₀ f₀) c u) := by
    intro u; rw [map_mixE, evX, evS]
  have ev2 : ∀ u : E5 → K,
      (fun e ↦ MvPolynomial.eval u (ψ2 e)) = mixE (pv f₀ 1) (mixE (pv f₀ 0) u (starE f₀ (eS n₀ f₀) c u)) (starE f₀ (eS n₀ f₀) c u) := by
    intro u; rw [map_mixE, ev1, evS]
  let lowF : (E5 → MvPolynomial E5 K) → MvPolynomial E5 K := fun ψ ↦
    ∏ k : Fin 5, aeval (datP x₀ x₁ x₂ ψ) (lowerA4 P k)
  let upF : (E5 → MvPolynomial E5 K) → Fin 5 → MvPolynomial E5 K := fun ψ i ↦
    aeval (datP x₀ x₁ x₂ ψ) (upperA4 P i)
  have hlowF : ∀ ψ (u : E5 → K), MvPolynomial.eval u (lowF ψ) =
      ∏ k, slope4 P (lower4 (datR x₀ x₁ x₂ (fun e ↦ MvPolynomial.eval u (ψ e))) k) := by
    intro ψ u
    simp only [lowF, map_prod, eval_aeval_datP, eval_lowerA4 hQ]
  have hupF : ∀ ψ i (u : E5 → K), MvPolynomial.eval u (upF ψ i) =
      MvPolynomial.eval (datR x₀ x₁ x₂ (fun e ↦ MvPolynomial.eval u (ψ e))) (upperA4 P i) := by
    intro ψ i u
    simp only [upF, eval_aeval_datP]
  let G : MvPolynomial E5 K := lowF ψX * lowF ψ1 * lowF ψ2 * lowF ψS * upF ψX (pv f₀ 0) * upF ψ1 (pv f₀ 1) *
    upF ψ2 (pv f₀ 2) * upF ψ1 f₀ * upF ψ2 f₀
  let Cr : MvPolynomial E5 K :=
    aeval (datP x₀ x₁ x₂ ψX) (upperB4 P f₀) * aeval (datP x₀ x₁ x₂ ψS) (upperA4 P f₀) -
      aeval (datP x₀ x₁ x₂ ψS) (upperB4 P f₀) * aeval (datP x₀ x₁ x₂ ψX) (upperA4 P f₀)
  -- the witness: `u` constant
  have hcst : (fun _ ↦ c : E5 → K) = starE f₀ (eS n₀ f₀) c (fun _ ↦ c) := by
    funext e; unfold starE; split_ifs <;> rfl
  have hcst2 : ∀ j : Fin 5, mixE j (fun _ ↦ c : E5 → K) (fun _ ↦ c) = fun _ ↦ c := by
    intro j; funext e; unfold mixE; split_ifs <;> rfl
  have hlowc : (∏ k, slope4 P (lower4 (datR x₀ x₁ x₂ (fun _ ↦ c)) k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hreg.1 k
  have hupc : ∀ i, MvPolynomial.eval (datR x₀ x₁ x₂ (fun _ ↦ c)) (upperA4 P i) ≠ 0 := by
    intro i
    rw [eval_upperA4 hQ _ hreg.1 i]
    exact mul_ne_zero (upperScale4_ne_zero hQ _ hreg.1 i) (hreg.2 i)
  have hG : G ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval (fun _ ↦ c)) h0
    simp only [G, map_mul, hlowF, hupF, evX, evS, ev1, ev2, map_zero] at h
    rw [← hcst, hcst2, hcst2] at h
    simp only [mul_eq_zero] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exact hlowc h
    · exact hlowc h
    · exact hlowc h
    · exact hlowc h
    · exact hupc _ h
    · exact hupc _ h
    · exact hupc _ h
    · exact hupc _ h
    · exact hupc _ h
  have hCr : Cr = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG fun u hu ↦ ?_
    simp only [G, map_mul, hlowF, hupF, evX, evS, ev1, ev2, mul_ne_zero_iff,
      Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at hu
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hlS⟩, hp2⟩, hp3⟩, hp4⟩, hq1⟩, hq2⟩ := hu
    have hsl : ∀ (w : E5 → K), (∀ k, slope4 P (lower4 (datR x₀ x₁ x₂ w) k) ≠ 0) → ∀ i,
        MvPolynomial.eval (datR x₀ x₁ x₂ w) (upperA4 P i) ≠ 0 →
          slope4 P (upper4 P (datR x₀ x₁ x₂ w) i) ≠ 0 := by
      intro w hw i h
      rw [eval_upperA4 hQ _ hw i] at h
      exact right_ne_zero_of_mul h
    have h01 := pivot_step hc hMA hcross hPi (pv f₀ 0) (pv_piv_bf hc 0) (u := u) (u' := mixE (pv f₀ 0) u (starE f₀ (eS n₀ f₀) c u))
      (fun e he ↦ by unfold mixE; rw [if_neg he]) hl0 hl1 (hsl _ hl0 _ hp2)
    have h12 := pivot_step hc hMA hcross hPi (pv f₀ 1) (pv_piv_bf hc 1) (u := mixE (pv f₀ 0) u (starE f₀ (eS n₀ f₀) c u))
      (u' := mixE (pv f₀ 1) (mixE (pv f₀ 0) u (starE f₀ (eS n₀ f₀) c u)) (starE f₀ (eS n₀ f₀) c u))
      (fun e he ↦ by unfold mixE; rw [if_neg he]) hl1 hl2 (hsl _ hl1 _ hp3)
    have h2S := pivot_step hc hMA hcross hPi (pv f₀ 2) (pv_piv_bf hc 2)
      (u := mixE (pv f₀ 1) (mixE (pv f₀ 0) u (starE f₀ (eS n₀ f₀) c u)) (starE f₀ (eS n₀ f₀) c u)) (u' := starE f₀ (eS n₀ f₀) c u)
      (fun e he ↦ agree_u2_star hc c u e he) hl2 hlS (hsl _ hl2 _ hp4)
    have h0S := pc_trans (pc_trans h01 h12 (hsl _ hl1 _ hq1)) h2S (hsl _ hl2 _ hq2)
    simp only [Cr, map_sub, map_mul, eval_aeval_datP, evX, evS, map_zero]
    rw [eval_upperB4 hQ _ hl0, eval_upperA4 hQ _ hlS, eval_upperB4 hQ _ hlS,
      eval_upperA4 hQ _ hl0]
    linear_combination (upperScale4 P (datR x₀ x₁ x₂ u) f₀ *
      upperScale4 P (datR x₀ x₁ x₂ (starE f₀ (eS n₀ f₀) c u)) f₀) * h0S
  have h := congrArg (MvPolynomial.eval u) hCr
  simp only [Cr, map_sub, map_mul, eval_aeval_datP, evX, evS, map_zero] at h
  linear_combination h

/-! ### Affine dependence on one slot, the layered point -/

private theorem eval_update_affine_bf {F : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hF : F.degreeOf m ≤ 1) (y : Fin 4 → K) (t : K) :
    MvPolynomial.eval (update y m t) F = MvPolynomial.eval (update y m 0) F +
      t * (MvPolynomial.eval (update y m 1) F - MvPolynomial.eval (update y m 0) F) := by
  have ht := eval_update_of_degreeOf_le_one hF y t
  have h1 := eval_update_of_degreeOf_le_one hF y 1
  linear_combination ht - t * h1

private theorem evA_const {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    MvPolynomial.eval (fun _ ↦ x 3) (topA Q (x 0) (x 1) (x 2)) =
      MvPolynomial.eval x (allDegA Q) := by
  rw [eval_topA, topProfile_diag, eval_pderiv_top4V_layer_allDeg hMA]
  congr 2
  funext i; fin_cases i <;> rfl

private theorem evB_const {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    MvPolynomial.eval (fun _ ↦ x 3) (topB Q (x 0) (x 1) (x 2)) =
      MvPolynomial.eval x (allDegB Q) := by
  rw [eval_topB, topProfile_diag, ← eval_layerPoly, layerPoly_eq_allDegA_B hMA]
  simp only [map_add, map_mul, eval_rename, eval_X]
  have h4 : (![x 0, x 1, x 2, x 3, 0] : Fin 5 → K) 4 = 0 := rfl
  rw [h4, mul_zero, zero_add]
  congr 2
  funext i; fin_cases i <;> rfl

private theorem eval_allDegB_eq_bf (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    MvPolynomial.eval x (allDegB Q) =
      MvPolynomial.eval (midTriple x) (allDegBeta Q) * x 0 +
      MvPolynomial.eval (midTriple x) (allDegDelta Q) := by
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_X, eval_rename, hmid]

private theorem x4Val_eq_bf {Q : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα0 : MvPolynomial.eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA Q) ≠ 0) :
    x4Val Q x = -MvPolynomial.eval x (allDegB Q) / MvPolynomial.eval x (allDegA Q) := by
  have hd := congrArg (MvPolynomial.eval (midTriple x)) hΔ
  simp only [allDegDisc, map_sub, map_mul, map_zero] at hd
  unfold x4Val
  rw [neg_div, neg_div, neg_inj, div_eq_div_iff hα0 hA, eval_allDegA_eq, eval_allDegB_eq_bf]
  linear_combination (-1 : K) * hd

private theorem upper4_layered {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (i : Fin 5) :
    upper4 (polyFn Q) (datR (x 0) (x 1) (x 2) (fun _ ↦ x 3)) i =
      fun v ↦ (![x 1, x 2, x 3, -MvPolynomial.eval x (allDegB Q) / MvPolynomial.eval x (allDegA Q),
        0] : Fin 5 → K) (weightFin5 v) := by
  funext v
  have hw := weight_insertNth_true_succ_bf i v
  have hle := Cube.CountingCompletion.weight_le v
  simp only [upper4, ext1]
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have h4 : Cube.weight (Fin.insertNth i true v) < 4 := by omega
    have hv : weightFin5 v = 0 := Fin.ext h
    rw [dif_pos h4, hv]
    simp only [datR, show Cube.weight (Fin.insertNth i true v) = 1 by omega]
    rfl
  · have h4 : Cube.weight (Fin.insertNth i true v) < 4 := by omega
    have hv : weightFin5 v = 1 := Fin.ext h
    rw [dif_pos h4, hv]
    simp only [datR, show Cube.weight (Fin.insertNth i true v) = 2 by omega]
    rfl
  · have h4 : Cube.weight (Fin.insertNth i true v) < 4 := by omega
    have hv : weightFin5 v = 2 := Fin.ext h
    rw [dif_pos h4, hv]
    simp only [datR, show Cube.weight (Fin.insertNth i true v) = 3 by omega]
    rfl
  · have h4 : ¬ Cube.weight (Fin.insertNth i true v) < 4 := by omega
    have h4' : Cube.weight (Fin.insertNth i true v) = 4 := by omega
    have hv : weightFin5 v = 3 := Fin.ext h
    rw [dif_neg h4, if_pos h4', hv, lowerVal_datR hMA]
    show -MvPolynomial.eval (fun _ ↦ x 3) _ / MvPolynomial.eval (fun _ ↦ x 3) _ = _
    rw [evA_const hMA, evB_const hMA]
    rfl
  · have h4 : ¬ Cube.weight (Fin.insertNth i true v) < 4 := by omega
    have h4' : ¬ Cube.weight (Fin.insertNth i true v) = 4 := by omega
    have hv : weightFin5 v = 4 := Fin.ext h
    rw [dif_neg h4, if_neg h4', hv]
    rfl

private theorem forwardRegular_layered {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) (x : Fin 4 → K) (hsr : IsSplitRegular Q x) :
    ForwardRegular4 (polyFn Q) (datR (x 0) (x 1) (x 2) (fun _ ↦ x 3)) := by
  refine ⟨fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [lowerSlope_datR hMA]
    show MvPolynomial.eval (fun _ ↦ x 3) _ ≠ 0
    rw [evA_const hMA]
    exact hsr.2.2.1
  · rw [upper4_layered hMA, slope4_polyFn_eq hMA, eval_pderiv_top4V_layer_allDeg hMA,
      ← x4Val_eq_bf hΔ hsr.1 hsr.2.2.1]
    convert hsr.2.2.2 using 3
    funext j; fin_cases j <;> rfl

private theorem topProfile_update_w3_bf (n₀ : Fin 4) (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z t : K) :
    update (topProfile x₀ x₁ x₂ y z) (lagW3 n₀) t = topProfile x₀ x₁ x₂ (update y n₀ t) z := by
  funext v
  by_cases hv : v = lagW3 n₀
  · subst hv
    have h3 : Cube.weight (lagW3 n₀) = 3 := weight_lagW3 n₀
    simp [topProfile, h3, lagW3Idx_lagW3]
  · rw [update_of_ne hv]
    unfold topProfile
    split_ifs with h0 h1 h2 h3 <;> try rfl
    have hne : lagW3Idx v ≠ n₀ := fun h ↦ hv (by rw [← lagW3_lagW3Idx h3, h])
    rw [update_of_ne hne]

/-- The Möbius determinant of the slot-`0` dependence of the Π-pair at `y`. -/
private def dval (Q : MvPolynomial (Vertex 4) K) (n₀ : Fin 4) (x₀ x₁ x₂ : K) (y : Fin 4 → K) : K :=
  MvPolynomial.eval (update y n₀ 0) (topB Q x₀ x₁ x₂) *
      MvPolynomial.eval (update y n₀ 1) (topA Q x₀ x₁ x₂) -
    MvPolynomial.eval (update y n₀ 1) (topB Q x₀ x₁ x₂) *
      MvPolynomial.eval (update y n₀ 0) (topA Q x₀ x₁ x₂)

private def dPoly (Q : MvPolynomial (Vertex 4) K) (n₀ : Fin 4) (x₀ x₁ x₂ : K) :
    MvPolynomial (Fin 4) K :=
  aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) n₀ (C 0)) (topB Q x₀ x₁ x₂) *
      aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) n₀ (C 1)) (topA Q x₀ x₁ x₂) -
    aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) n₀ (C 1)) (topB Q x₀ x₁ x₂) *
      aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) n₀ (C 0)) (topA Q x₀ x₁ x₂)

private theorem eval_update_X_bf (n₀ : Fin 4) (y : Fin 4 → K) (t : K) :
    (fun m ↦ MvPolynomial.eval y (update (X : Fin 4 → MvPolynomial (Fin 4) K) n₀ (C t) m)) =
      update y n₀ t := by
  funext m
  by_cases hm : m = n₀
  · subst hm; simp
  · simp [update_of_ne hm]

private theorem eval_dPoly (Q : MvPolynomial (Vertex 4) K) (n₀ : Fin 4) (x₀ x₁ x₂ : K)
    (y : Fin 4 → K) : MvPolynomial.eval y (dPoly Q n₀ x₀ x₁ x₂) = dval Q n₀ x₀ x₁ x₂ y := by
  simp only [dPoly, dval, map_sub, map_mul, eval_aeval_eq, eval_update_X_bf]

private theorem dval_const_ne {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) (x : Fin 4 → K) (hsr : IsSplitRegular Q x)
    (hgrad : MvPolynomial.eval (splitProfX Q x) (pderiv (lagW3 n₀) Q) ≠ 0) :
    dval Q n₀ (x 0) (x 1) (x 2) (fun _ ↦ x 3) ≠ 0 := by
  have hyy : update (fun _ : Fin 4 ↦ x 3) n₀ (x 3) = fun _ ↦ x 3 := update_eq_self n₀ _
  have hAc := eval_update_affine_bf (isMultiAffine_topA hMA (x 0) (x 1) (x 2) n₀)
    (fun _ ↦ x 3) (x 3)
  have hBc := eval_update_affine_bf (isMultiAffine_topB hMA (x 0) (x 1) (x 2) n₀)
    (fun _ ↦ x 3) (x 3)
  rw [hyy] at hAc hBc
  have hsplit : splitProfX Q x = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) (x4Val Q x) := by
    rw [splitProfX_eq_weightFin5, topProfile_diag]
  have hg1 := eval_update_of_degreeOf_le_one (hMA (lagW3 n₀)) (splitProfX Q x) 1
  rw [one_mul, hsplit, topProfile_update_w3_bf, topProfile_update_w3_bf,
    eval_topProfile_eq hMA, eval_topProfile_eq hMA] at hg1
  rw [hsplit] at hgrad
  have hAy : MvPolynomial.eval (fun _ ↦ x 3) (topA Q (x 0) (x 1) (x 2)) ≠ 0 := by rw [evA_const hMA]; exact hsr.2.2.1
  have hT : x4Val Q x * MvPolynomial.eval (fun _ ↦ x 3) (topA Q (x 0) (x 1) (x 2)) + MvPolynomial.eval (fun _ ↦ x 3) (topB Q (x 0) (x 1) (x 2)) = 0 := by
    rw [x4Val_eq_bf hΔ hsr.1 hsr.2.2.1, evA_const hMA, evB_const hMA]
    field_simp [hsr.2.2.1]
    ring
  intro hd0
  apply hgrad
  unfold dval at hd0
  have hE : MvPolynomial.eval (fun _ ↦ x 3) (topA Q (x 0) (x 1) (x 2)) *
      MvPolynomial.eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) (x4Val Q x))
        (pderiv (lagW3 n₀) Q) = 0 := by
    linear_combination (MvPolynomial.eval (update (fun _ ↦ x 3) n₀ 1) (topA Q (x 0) (x 1) (x 2)) - MvPolynomial.eval (update (fun _ ↦ x 3) n₀ 0) (topA Q (x 0) (x 1) (x 2))) * hT - (MvPolynomial.eval (update (fun _ ↦ x 3) n₀ 1) (topA Q (x 0) (x 1) (x 2)) - MvPolynomial.eval (update (fun _ ↦ x 3) n₀ 0) (topA Q (x 0) (x 1) (x 2))) * hBc + (MvPolynomial.eval (update (fun _ ↦ x 3) n₀ 1) (topB Q (x 0) (x 1) (x 2)) - MvPolynomial.eval (update (fun _ ↦ x 3) n₀ 0) (topB Q (x 0) (x 1) (x 2))) * hAc -
      (MvPolynomial.eval (fun _ ↦ x 3) (topA Q (x 0) (x 1) (x 2))) * hg1 - hd0
  exact (mul_eq_zero.mp hE).resolve_left hAy

/-! ### Möbius density in the four weight-3 values -/

private theorem mob_density [Infinite K] (R : MvPolynomial (Fin 4) K) (a0 a1 b0 b1 : Fin 4 → K)
    (hdet : ∀ n, b0 n * a1 n - b1 n * a0 n ≠ 0) (i₀ : Fin 4) (g : Polynomial K) (hg : g ≠ 0)
    (h : ∀ s : Fin 4 → K, (∀ n, a0 n + s n * a1 n ≠ 0) → g.eval (s i₀) ≠ 0 →
      MvPolynomial.eval (fun n ↦ -(b0 n + s n * b1 n) / (a0 n + s n * a1 n)) R = 0) :
    R = 0 := by
  classical
  let D : Fin 4 → Set K := fun n ↦ {t | a0 n + t * a1 n ≠ 0 ∧ (n = i₀ → g.eval t ≠ 0)}
  let μ : Fin 4 → K → K := fun n t ↦ -(b0 n + t * b1 n) / (a0 n + t * a1 n)
  have hDinf : ∀ n, (D n).Infinite := by
    intro n
    let p : Polynomial K := (Polynomial.C (a0 n) + Polynomial.X * Polynomial.C (a1 n)) * g
    have hp : p ≠ 0 := by
      refine mul_ne_zero ?_ hg
      intro h0
      have h0' := congrArg (fun q : Polynomial K ↦ q.coeff 0) h0
      have h1' := congrArg (fun q : Polynomial K ↦ q.coeff 1) h0
      simp at h0' h1'
      apply hdet n
      rw [h0', h1']; ring
    have hsub : (D n)ᶜ ⊆ {t | p.IsRoot t} := by
      intro t ht
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, p, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      by_contra hne
      exact ht ⟨left_ne_zero_of_mul hne, fun _ ↦ right_ne_zero_of_mul hne⟩
    have hfin : (D n)ᶜ.Finite := (Polynomial.finite_setOf_isRoot hp).subset hsub
    have := hfin.infinite_compl
    rwa [compl_compl] at this
  have hinj : ∀ n, Set.InjOn (μ n) (D n) := by
    intro n t ht t' ht' heq
    simp only [μ] at heq
    rw [neg_div, neg_div, neg_inj, div_eq_div_iff ht.1 ht'.1] at heq
    have h' : (t' - t) * (b0 n * a1 n - b1 n * a0 n) = 0 := by linear_combination heq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (hdet n))).symm
  refine MvPolynomial.funext_set (fun n ↦ μ n '' D n)
    (fun n ↦ (Set.infinite_image_iff (hinj n)).mpr (hDinf n)) fun y hy ↦ ?_
  have hy' : ∀ n, ∃ t, t ∈ D n ∧ μ n t = y n := fun n ↦ hy n (Set.mem_univ n)
  choose s hsD hsy using hy'
  rw [map_zero]
  have hsx : (fun n ↦ -(b0 n + s n * b1 n) / (a0 n + s n * a1 n)) = y := funext hsy
  rw [← hsx]
  exact h s (fun n ↦ (hsD n).1) ((hsD i₀).2 rfl)

/-! ### Step 2: the cross identity for all weight-3 values -/

private def uOf (f₀ : Fin 5) (N : Vertex 4 → K) (s : Fin 4 → K) : E5 → K :=
  fun e ↦ if e.1.1 = f₀ ∨ e.1.2 = f₀ then s (dIdx f₀ (oth f₀ e)) else N (vertOf f₀ e)

private def yN (f₀ : Fin 5) (N : Vertex 4 → K) (n : Fin 4) : Fin 4 → K :=
  fun m ↦ N (vertOf f₀ (edge5Of (f₀.succAbove n) m))

private theorem uOf_edge (hc : Cfg n₀ f₀) (N : Vertex 4 → K) (s : Fin 4 → K) (n : Fin 4) :
    (fun m ↦ uOf f₀ N s (edge5Of (f₀.succAbove n) m)) = update (yN f₀ N n) n₀ (s n) := by
  funext m
  by_cases hm : m = n₀
  · rw [hm, update_self]
    obtain ⟨h1, h2⟩ := edge5Of_face_slot_bf hc n
    simp only [uOf, if_pos h1, h2]
  · rw [update_of_ne hm]
    simp only [uOf, if_neg (edge5Of_face_ne_bf hc n m hm), yN]

private theorem star_uOf_edge (hc : Cfg n₀ f₀) (c : K) (N : Vertex 4 → K) (s : Fin 4 → K)
    (n : Fin 4) :
    (fun m ↦ starE f₀ (eS n₀ f₀) c (uOf f₀ N s) (edge5Of (f₀.succAbove n) m)) =
      update (fun _ ↦ c) n₀ (s n₀) := by
  funext m
  by_cases hm : m = n₀
  · rw [hm, update_self]
    obtain ⟨h1, _⟩ := edge5Of_face_slot_bf hc n
    obtain ⟨h1', h2'⟩ := edge5Of_face_slot_bf hc n₀
    simp only [starE, if_pos h1, uOf, eS, if_pos h1', h2']
  · rw [update_of_ne hm]
    simp only [starE, if_neg (edge5Of_face_ne_bf hc n m hm)]

private theorem Wf_uOf (f₀ : Fin 5) (N : Vertex 4 → K) (s : Fin 4 → K) (v : Vertex 4)
    (hv : Cube.weight v = 2) : Wf f₀ (uOf f₀ N s) v = N v := by
  have h4 : Cube.weight (Fin.insertNth f₀ true v) < 4 := by
    rw [weight_insertNth_true_succ_bf]; omega
  have h3 : Cube.weight (Fin.insertNth f₀ true v) = 3 := by
    rw [weight_insertNth_true_succ_bf]; omega
  unfold Wf
  rw [dif_pos h4]
  unfold uOf
  rw [if_neg (edge5OfW3_insertNth_true_bf f₀ v h4 h3), vertOf_edge5OfW3_bf f₀ v h4 hv]

private theorem Wf_starE (f₀ : Fin 5) (es : E5) (c : K) (u : E5 → K) (v : Vertex 4)
    (hv : Cube.weight v = 2) : Wf f₀ (starE f₀ es c u) v = c := by
  have h4 : Cube.weight (Fin.insertNth f₀ true v) < 4 := by
    rw [weight_insertNth_true_succ_bf]; omega
  have h3 : Cube.weight (Fin.insertNth f₀ true v) = 3 := by
    rw [weight_insertNth_true_succ_bf]; omega
  unfold Wf
  rw [dif_pos h4]
  unfold starE
  rw [if_neg (edge5OfW3_insertNth_true_bf f₀ v h4 h3)]

/-- The cross expression of the profile `(x₁; x₂; N; l)` against the layered profile
`(x₁; x₂; c; l n₀)`. -/
private def rho (Q : MvPolynomial (Vertex 4) K) (n₀ : Fin 4) (x₁ x₂ c : K) (N : Vertex 4 → K)
    (l : Fin 4 → K) : K :=
  MvPolynomial.eval (prof x₁ x₂ 0 N l) Q *
      MvPolynomial.eval (prof x₁ x₂ 0 (fun _ ↦ c) (fun _ ↦ l n₀)) (pderiv top4V Q) -
    MvPolynomial.eval (prof x₁ x₂ 0 (fun _ ↦ c) (fun _ ↦ l n₀)) Q *
      MvPolynomial.eval (prof x₁ x₂ 0 N l) (pderiv top4V Q)

private def rhoPoly {σ : Type*} (Q : MvPolynomial (Vertex 4) K) (n₀ : Fin 4)
    (x₁ x₂ c : MvPolynomial σ K)
    (N : Vertex 4 → MvPolynomial σ K) (l : Fin 4 → MvPolynomial σ K) : MvPolynomial σ K :=
  aeval (prof x₁ x₂ 0 N l) Q * aeval (prof x₁ x₂ 0 (fun _ ↦ c) (fun _ ↦ l n₀)) (pderiv top4V Q) -
    aeval (prof x₁ x₂ 0 (fun _ ↦ c) (fun _ ↦ l n₀)) Q * aeval (prof x₁ x₂ 0 N l) (pderiv top4V Q)

private theorem eval_rhoPoly {σ : Type*} (Q : MvPolynomial (Vertex 4) K) (n₀ : Fin 4)
    (x₁ x₂ c : MvPolynomial σ K) (N : Vertex 4 → MvPolynomial σ K) (l : Fin 4 → MvPolynomial σ K)
    (y : σ → K) :
    MvPolynomial.eval y (rhoPoly Q n₀ x₁ x₂ c N l) =
      rho Q n₀ (MvPolynomial.eval y x₁) (MvPolynomial.eval y x₂) (MvPolynomial.eval y c)
        (fun v ↦ MvPolynomial.eval y (N v)) (fun n ↦ MvPolynomial.eval y (l n)) := by
  simp only [rhoPoly, rho, map_sub, map_mul, eval_aeval_eq, map_prof, map_zero]

private theorem rho_zero_of_det {Q : MvPolynomial (Vertex 4) K} [Infinite K] (hc : Cfg n₀ f₀)
    (hMA : IsMultiAffine Q) (hcross : ∀ i j, crossPoly4 (polyFn Q) i j = 0)
    (hPi : PiFacetSlot Q n₀) {x₀ x₁ x₂ c : K}
    (hreg : ForwardRegular4 (polyFn Q) (datR x₀ x₁ x₂ (fun _ ↦ c)))
    (N : Vertex 4 → K) (hdet : ∀ n, dval Q n₀ x₀ x₁ x₂ (yN f₀ N n) ≠ 0) (l : Fin 4 → K) :
    rho Q n₀ x₁ x₂ c N l = 0 := by
  have hQ := multiAffine4_polyFn hMA
  set A := topA Q x₀ x₁ x₂ with hAdef
  set B := topB Q x₀ x₁ x₂ with hBdef
  have hAMA : A.degreeOf n₀ ≤ 1 := isMultiAffine_topA hMA x₀ x₁ x₂ n₀
  have hBMA : B.degreeOf n₀ ≤ 1 := isMultiAffine_topB hMA x₀ x₁ x₂ n₀
  let a0 : Fin 4 → K := fun n ↦ MvPolynomial.eval (update (yN f₀ N n) n₀ 0) A
  let a1 : Fin 4 → K := fun n ↦ MvPolynomial.eval (update (yN f₀ N n) n₀ 1) A - a0 n
  let b0 : Fin 4 → K := fun n ↦ MvPolynomial.eval (update (yN f₀ N n) n₀ 0) B
  let b1 : Fin 4 → K := fun n ↦ MvPolynomial.eval (update (yN f₀ N n) n₀ 1) B - b0 n
  have hdet' : ∀ n, b0 n * a1 n - b1 n * a0 n ≠ 0 := by
    intro n
    have : b0 n * a1 n - b1 n * a0 n = dval Q n₀ x₀ x₁ x₂ (yN f₀ N n) := by
      simp only [a0, a1, b0, b1, dval, hAdef, hBdef]; ring
    rw [this]; exact hdet n
  let g : Polynomial K := Polynomial.C (MvPolynomial.eval (update (fun _ ↦ c) n₀ 0) A) +
    Polynomial.X * Polynomial.C (MvPolynomial.eval (update (fun _ ↦ c) n₀ 1) A -
      MvPolynomial.eval (update (fun _ ↦ c) n₀ 0) A)
  have hg_eval : ∀ t, g.eval t = MvPolynomial.eval (update (fun _ : Fin 4 ↦ c) n₀ t) A := by
    intro t; rw [eval_update_affine_bf hAMA]; simp [g]
  have hAc : MvPolynomial.eval (fun _ : Fin 4 ↦ c) A ≠ 0 := by
    have := hreg.1 0; rwa [lowerSlope_datR hMA] at this
  have hg : g ≠ 0 := by
    intro h0; apply hAc
    have h1 := hg_eval c
    have hu : update (fun _ : Fin 4 ↦ c) n₀ c = fun _ ↦ c := update_eq_self n₀ (fun _ ↦ c)
    rw [h0, Polynomial.eval_zero, hu] at h1
    exact h1.symm
  let Pb : MvPolynomial (Fin 4) K := rhoPoly Q n₀ (C x₁) (C x₂) (C c) (fun v ↦ C (N v)) X
  have hPb : Pb = 0 := by
    refine mob_density Pb a0 a1 b0 b1 hdet' n₀ g hg fun s hs hgs ↦ ?_
    simp only [Pb, eval_rhoPoly, eval_C, eval_X]
    set μ : Fin 4 → K := fun n ↦ -(b0 n + s n * b1 n) / (a0 n + s n * a1 n) with hμ
    set u := uOf f₀ N s with hu
    have hyu : ∀ n : Fin 4, (fun m ↦ u (edge5Of (f₀.succAbove n) m)) =
        update (yN f₀ N n) n₀ (s n) := uOf_edge hc N s
    have hyS : ∀ n : Fin 4, (fun m ↦ starE f₀ (eS n₀ f₀) c u (edge5Of (f₀.succAbove n) m)) =
        update (fun _ ↦ c) n₀ (s n₀) := star_uOf_edge hc c N s
    have hlowU : ∀ n : Fin 4, slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ u) (f₀.succAbove n)) =
        a0 n + s n * a1 n := by
      intro n; rw [lowerSlope_datR hMA, hyu, ← hAdef, eval_update_affine_bf hAMA]
    have hvalU : ∀ n : Fin 4, lowerVal4 (polyFn Q) (datR x₀ x₁ x₂ u) (f₀.succAbove n) = μ n := by
      intro n
      rw [lowerVal_datR hMA, hyu, ← hAdef, ← hBdef, eval_update_affine_bf hAMA,
        eval_update_affine_bf hBMA]
    have hlowS : ∀ n : Fin 4, slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ (starE f₀ (eS n₀ f₀) c u)) (f₀.succAbove n)) =
        g.eval (s n₀) := by
      intro n; rw [lowerSlope_datR hMA, hyS, hg_eval]
    have hne0 : ∀ k, k ≠ f₀ → slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ u) k) ≠ 0 := by
      intro k hk
      obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [hlowU]; exact hs n
    have hneS : ∀ k, k ≠ f₀ → slope4 (polyFn Q) (lower4 (datR x₀ x₁ x₂ (starE f₀ (eS n₀ f₀) c u)) k) ≠ 0 := by
      intro k hk
      obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [hlowS]; exact hgs
    have hvalS : ∀ n : Fin 4, lowerVal4 (polyFn Q) (datR x₀ x₁ x₂ (starE f₀ (eS n₀ f₀) c u)) (f₀.succAbove n) = μ n₀ := by
      intro n
      rw [← hvalU n₀]
      refine lowerVal_eq_of_facet hMA hPi ?_ (hneS _ (Fin.succAbove_ne f₀ n))
        (hne0 _ (Fin.succAbove_ne f₀ n₀))
      have h1 := congrFun (hyS n) n₀
      have h2 := congrFun (hyu n₀) n₀
      simp only [update_self] at h1 h2
      rw [h1, h2]
    have hU : upper4 (polyFn Q) (datR x₀ x₁ x₂ u) f₀ = prof x₁ x₂ 0 N μ := by
      rw [upper4_face_eq]
      exact prof_congr _ _ _ (fun v hv ↦ Wf_uOf f₀ N s v hv) (funext hvalU)
    have hUS : upper4 (polyFn Q) (datR x₀ x₁ x₂ (starE f₀ (eS n₀ f₀) c u)) f₀ =
        prof x₁ x₂ 0 (fun _ ↦ c) (fun _ ↦ μ n₀) := by
      rw [upper4_face_eq]
      exact prof_congr _ _ _ (fun v hv ↦ Wf_starE f₀ _ c u v hv) (funext hvalS)
    have hcr := crossA_zero hc hMA hcross hPi hreg u
    obtain ⟨hl0, hB0, hA0⟩ := upper_eval_bf hQ (datR x₀ x₁ x₂ u) f₀ hne0
    obtain ⟨hlS, hBS, hAS⟩ := upper_eval_bf hQ (datR x₀ x₁ x₂ (starE f₀ (eS n₀ f₀) c u)) f₀ hneS
    rw [hB0, hA0, hBS, hAS, hU, hUS, slope4_polyFn_eq hMA, slope4_polyFn_eq hMA] at hcr
    simp only [polyFn] at hcr
    have h' : upperScale4 (polyFn Q) (datR x₀ x₁ x₂ u) f₀ *
        upperScale4 (polyFn Q) (datR x₀ x₁ x₂ (starE f₀ (eS n₀ f₀) c u)) f₀ * rho Q n₀ x₁ x₂ c N μ = 0 := by
      unfold rho
      linear_combination hcr
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero hl0 hlS)
  have h := congrArg (MvPolynomial.eval l) hPb
  simp only [Pb, eval_rhoPoly, eval_C, eval_X, map_zero] at h
  exact h

/-- The polynomial `splitRegPoly Q * clearedGradX Q (lagW3 n₀)` of the good layered points. -/
private def Hpoly (Q : MvPolynomial (Vertex 4) K) (n₀ : Fin 4) : MvPolynomial (Fin 4) K :=
  splitRegPoly Q * clearedGradX Q (lagW3 n₀)

private def H2poly (Q : MvPolynomial (Vertex 4) K) (n₀ : Fin 4) (f₀ : Fin 5) (x₀ x₁ x₂ : K) :
    MvPolynomial (Vertex 4) K :=
  ∏ n : Fin 4, aeval (fun m ↦ (X (vertOf f₀ (edge5Of (f₀.succAbove n) m)) :
    MvPolynomial (Vertex 4) K)) (dPoly Q n₀ x₀ x₁ x₂)

private theorem eval_H2poly (Q : MvPolynomial (Vertex 4) K) (n₀ : Fin 4) (f₀ : Fin 5)
    (x₀ x₁ x₂ : K) (N : Vertex 4 → K) :
    MvPolynomial.eval N (H2poly Q n₀ f₀ x₀ x₁ x₂) = ∏ n, dval Q n₀ x₀ x₁ x₂ (yN f₀ N n) := by
  simp only [H2poly, map_prod, eval_aeval_eq, eval_X]
  exact Finset.prod_congr rfl fun n _ ↦ eval_dPoly Q n₀ x₀ x₁ x₂ _

private theorem rho_zero_good {Q : MvPolynomial (Vertex 4) K} [Infinite K] (hc : Cfg n₀ f₀)
    (hMA : IsMultiAffine Q) (hcross : ∀ i j, crossPoly4 (polyFn Q) i j = 0)
    (hPi : PiFacetSlot Q n₀) (hΔ : allDegDisc Q = 0) (x : Fin 4 → K)
    (hx : MvPolynomial.eval x (Hpoly Q n₀) ≠ 0) (N : Vertex 4 → K) (l : Fin 4 → K) :
    rho Q n₀ (x 1) (x 2) (x 3) N l = 0 := by
  rw [Hpoly, map_mul] at hx
  have hsr := (eval_splitRegPoly_ne_zero_iff Q x).mp (left_ne_zero_of_mul hx)
  have hgrad : MvPolynomial.eval (splitProfX Q x) (pderiv (lagW3 n₀) Q) ≠ 0 := by
    have h := right_ne_zero_of_mul hx
    rw [eval_clearedGradX Q _ x hsr.1] at h
    exact right_ne_zero_of_mul h
  have hreg := forwardRegular_layered hMA hΔ x hsr
  have hd := dval_const_ne hMA hΔ x hsr hgrad
  have hH2 : H2poly Q n₀ f₀ (x 0) (x 1) (x 2) ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval (fun _ ↦ x 3)) h0
    rw [eval_H2poly, map_zero] at h
    exact Finset.prod_ne_zero_iff.mpr (fun n _ ↦ hd) h
  let Pc : MvPolynomial (Vertex 4) K :=
    rhoPoly Q n₀ (C (x 1)) (C (x 2)) (C (x 3)) X (fun n ↦ C (l n))
  have hPc : Pc = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hH2 fun N hN ↦ ?_
    simp only [Pc, eval_rhoPoly, eval_C, eval_X]
    rw [eval_H2poly] at hN
    exact rho_zero_of_det hc hMA hcross hPi hreg N
      (fun n ↦ Finset.prod_ne_zero_iff.mp hN n (Finset.mem_univ _)) _
  have h := congrArg (MvPolynomial.eval N) hPc
  simp only [Pc, eval_rhoPoly, eval_C, eval_X, map_zero] at h
  exact h

private theorem rho_zero_all {Q : MvPolynomial (Vertex 4) K} [Infinite K] (hc : Cfg n₀ f₀)
    (hMA : IsMultiAffine Q) (hcross : ∀ i j, crossPoly4 (polyFn Q) i j = 0)
    (hPi : PiFacetSlot Q n₀) (hΔ : allDegDisc Q = 0) (hH : Hpoly Q n₀ ≠ 0)
    (x₁ x₂ c : K) (N : Vertex 4 → K) (l : Fin 4 → K) : rho Q n₀ x₁ x₂ c N l = 0 := by
  let Pd : MvPolynomial (Fin 4) K :=
    rhoPoly Q n₀ (X 1) (X 2) (X 3) (fun v ↦ C (N v)) (fun n ↦ C (l n))
  have hPd : Pd = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hH fun x hx ↦ ?_
    simp only [Pd, eval_rhoPoly, eval_C, eval_X]
    exact rho_zero_good hc hMA hcross hPi hΔ x hx N l
  have h := congrArg (MvPolynomial.eval ![0, x₁, x₂, c]) hPd
  simp only [Pd, eval_rhoPoly, eval_C, eval_X, map_zero] at h
  simpa using h

/-! ### Step 3: coefficients in the bottom value -/

private theorem weight_bot_bf : Cube.weight (bot4V : Vertex 4) = 0 := by decide

private theorem weight_top_bf : Cube.weight (top4V : Vertex 4) = 4 := by decide

private theorem prof_bot (b y : K) (N : Vertex 4 → K) (l : Fin 4 → K) :
    prof b y 0 N l = update (prof 0 y 0 N l) bot4V b := by
  funext v
  by_cases hv : v = bot4V
  · subst hv; simp [prof, weight_bot_bf]
  · rw [update_of_ne hv]
    have h0 : Cube.weight v ≠ 0 := fun h ↦ hv ((weight_eq_zero_iff_bf v).mp h)
    simp only [prof, if_neg h0]

private theorem eval_prof_bot {F : MvPolynomial (Vertex 4) K} (hF : F.degreeOf bot4V ≤ 1)
    (b y : K) (N : Vertex 4 → K) (l : Fin 4 → K) :
    MvPolynomial.eval (prof b y 0 N l) F = MvPolynomial.eval (prof 0 y 0 N l) F +
      b * MvPolynomial.eval (prof 0 y 0 N l) (pderiv bot4V F) := by
  rw [prof_bot b, eval_update_of_degreeOf_le_one hF, ← prof_bot 0]
  ring

private theorem eval_prof_layered_Q {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (b y c l₀ : K) :
    MvPolynomial.eval (prof b y 0 (fun _ ↦ c) (fun _ ↦ l₀)) Q =
      MvPolynomial.eval ![y, c, l₀] (allDegBeta Q) * b +
        MvPolynomial.eval ![y, c, l₀] (allDegDelta Q) := by
  rw [prof_layered, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA]
  have hm : ((![b, y, c, l₀, 0] : Fin 5 → K) ∘ midToFin5) = ![y, c, l₀] := by
    funext i; fin_cases i <;> rfl
  simp only [map_add, map_mul, eval_rename, eval_X, hm]
  have h0 : (![b, y, c, l₀, 0] : Fin 5 → K) 0 = b := rfl
  have h4 : (![b, y, c, l₀, 0] : Fin 5 → K) 4 = 0 := rfl
  rw [h0, h4]
  ring

private theorem eval_prof_layered_A {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (b y c l₀ : K) :
    MvPolynomial.eval (prof b y 0 (fun _ ↦ c) (fun _ ↦ l₀)) (pderiv top4V Q) =
      MvPolynomial.eval ![y, c, l₀] (allDegAlpha Q) * b +
        MvPolynomial.eval ![y, c, l₀] (allDegGamma Q) := by
  rw [prof_layered, eval_pderiv_top4V_layer_allDeg hMA,
    show (![(![b, y, c, l₀, 0] : Fin 5 → K) 0, ![b, y, c, l₀, 0] 1, ![b, y, c, l₀, 0] 2,
      ![b, y, c, l₀, 0] 3] : Fin 4 → K) = ![b, y, c, l₀] from rfl, eval_allDegA_eq,
    show midTriple (![b, y, c, l₀] : Fin 4 → K) = ![y, c, l₀] from rfl]
  rfl

private theorem alpha_sq_disc_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    (hrho : ∀ (x₁ x₂ c : K) (N : Vertex 4 → K) (l : Fin 4 → K), rho Q n₀ x₁ x₂ c N l = 0)
    (y c : K) (N : Vertex 4 → K) (l : Fin 4 → K) :
    MvPolynomial.eval ![y, c, l n₀] (allDegAlpha Q) ^ 2 *
      MvPolynomial.eval (prof 0 y 0 N l) (botTopDisc Q) = 0 := by
  have hfb : prof 0 y 0 N l bot4V = 0 := by simp [prof, weight_bot_bf]
  have hft : prof 0 y 0 N l top4V = 0 := by simp [prof, weight_top_bf]
  have hdegA : (pderiv top4V Q).degreeOf bot4V ≤ 1 :=
    (pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V)
  have e10 := congrArg (MvPolynomial.eval (prof 0 y 0 N l)) (pderiv_bot4V_eq_botTop hMA)
  have e01 := congrArg (MvPolynomial.eval (prof 0 y 0 N l)) (pderiv_top4V_eq_botTop hMA)
  have e00 := congrArg (MvPolynomial.eval (prof 0 y 0 N l)) (killVarBT_top4V_eq_botTop hMA)
  simp only [map_add, map_mul, eval_X, hft, hfb, zero_mul, add_zero] at e10 e01 e00
  rw [eval_killVarBT, update_eq_self_iff.mpr hft.symm] at e00
  have hd := congrArg (MvPolynomial.eval ![y, c, l n₀]) hΔ
  simp only [allDegDisc, map_sub, map_mul, map_zero] at hd
  have hE : ∀ b : K, rho Q n₀ b y c N l = 0 := fun b ↦ hrho b y c N l
  have hE' : ∀ b : K,
      (MvPolynomial.eval (prof 0 y 0 N l) Q + b * MvPolynomial.eval (prof 0 y 0 N l) (pderiv bot4V Q)) *
          (MvPolynomial.eval ![y, c, l n₀] (allDegAlpha Q) * b +
            MvPolynomial.eval ![y, c, l n₀] (allDegGamma Q)) -
        (MvPolynomial.eval ![y, c, l n₀] (allDegBeta Q) * b +
            MvPolynomial.eval ![y, c, l n₀] (allDegDelta Q)) *
          (MvPolynomial.eval (prof 0 y 0 N l) (pderiv top4V Q) +
            b * MvPolynomial.eval (prof 0 y 0 N l) (botTopC11 Q)) = 0 := by
    intro b
    have h := hE b
    unfold rho at h
    rw [eval_prof_layered_Q hMA b y c (l n₀), eval_prof_layered_A hMA b y c (l n₀),
      eval_prof_bot (hMA bot4V) b y N l, eval_prof_bot hdegA b y N l] at h
    exact h
  have h0 := hE' 0
  have h1 := hE' 1
  have hm := hE' (-1)
  unfold botTopDisc
  simp only [map_sub, map_mul]
  rw [← e10, ← e01, ← e00]
  set α := MvPolynomial.eval ![y, c, l n₀] (allDegAlpha Q)
  set γ := MvPolynomial.eval ![y, c, l n₀] (allDegGamma Q)
  set c01 := MvPolynomial.eval (prof 0 y 0 N l) (pderiv top4V Q)
  set c11 := MvPolynomial.eval (prof 0 y 0 N l) (botTopC11 Q)
  linear_combination (c11 * α / 2 - (α * c01 + c11 * γ) / 2) * h1 +
    (-(c11 * α) / 2 - (α * c01 + c11 * γ) / 2) * hm + (α * c01 + c11 * γ) * h0 + c11 ^ 2 * hd

/-! ### The theorem -/

private def e1v : Vertex 4 := fun m ↦ decide (m = 0)

private theorem fm_inj_bf : ∀ (n₀ : Fin 4) (i j : Fin 3),
    (![e1v, top4V, lagW3 n₀] : Fin 3 → Vertex 4) i = ![e1v, top4V, lagW3 n₀] j → i = j := by
  unfold e1v; decide

private theorem weight_e1v_bf : Cube.weight e1v = 1 := by unfold e1v; decide

private theorem botTopDisc_eq_zero_of_cfg [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hc : Cfg n₀ f₀) (hMA : IsMultiAffine Q) (hcross : ∀ i j, crossPoly4 (polyFn Q) i j = 0)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hH : splitRegPoly Q * clearedGradX Q (lagW3 n₀) ≠ 0) (hPi : PiFacetSlot Q n₀) :
    ∀ M : Vertex 4 → K, WtOneEq M → MvPolynomial.eval M (botTopDisc Q) = 0 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hrho := rho_zero_all hc hMA hcross hPi hΔ hH
  have hsq := alpha_sq_disc_zero hMA hΔ hrho
  let fm : Fin 3 → Vertex 4 := ![e1v, top4V, lagW3 n₀]
  have hfm : Function.Injective fm := fun i j h ↦ fm_inj_bf n₀ i j h
  let αP : MvPolynomial (Vertex 4) K := rename fm (allDegAlpha Q)
  have hαP : αP ≠ 0 := fun h ↦ hα (rename_injective fm hfm (h.trans (map_zero _).symm))
  let Pf : MvPolynomial (Vertex 4) K :=
    aeval (prof (0 : MvPolynomial (Vertex 4) K) (X e1v) 0 X (fun n ↦ X (lagW3 n))) (botTopDisc Q)
  have hPf0 : αP ^ 2 * Pf = 0 := by
    apply MvPolynomial.funext
    intro M
    simp only [αP, Pf, map_mul, map_pow, eval_rename, eval_aeval_eq, map_prof, map_zero, eval_X]
    have hc : (M ∘ fm) = ![M e1v, M top4V, (fun n ↦ M (lagW3 n)) n₀] := by
      funext i; fin_cases i <;> rfl
    rw [hc]
    exact hsq (M e1v) (M top4V) M (fun n ↦ M (lagW3 n))
  have hPf : Pf = 0 := (mul_eq_zero.mp hPf0).resolve_left (pow_ne_zero 2 hαP)
  intro M hM
  have h := congrArg (MvPolynomial.eval M) hPf
  simp only [Pf, eval_aeval_eq, map_prof, map_zero, eval_X] at h
  rw [← h]
  have hdeg := botTopDisc_deg_bot_top hMA
  have key : ∀ f g : Vertex 4 → K, (∀ w, w ≠ bot4V → w ≠ top4V → f w = g w) →
      MvPolynomial.eval f (botTopDisc Q) = MvPolynomial.eval g (botTopDisc Q) := by
    intro f g hfg
    have h1 : MvPolynomial.eval f (botTopDisc Q) =
        MvPolynomial.eval (update f bot4V (g bot4V)) (botTopDisc Q) :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg.1 (fun w hw ↦ (update_of_ne hw _ _).symm)
    have h2 : MvPolynomial.eval (update f bot4V (g bot4V)) (botTopDisc Q) =
        MvPolynomial.eval g (botTopDisc Q) := by
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg.2 (fun w hw ↦ ?_)
      by_cases hwb : w = bot4V
      · subst hwb; rw [update_self]
      · rw [update_of_ne hwb]; exact hfg w hwb hw
    exact h1.trans h2
  refine key _ _ fun w hb ht ↦ ?_
  have hle := Cube.CountingCompletion.weight_le w
  have h0 : Cube.weight w ≠ 0 := fun h ↦ hb ((weight_eq_zero_iff_bf w).mp h)
  have h4 : Cube.weight w ≠ 4 := fun h ↦ ht ((weight_eq_four_iff_bf w).mp h)
  unfold prof
  rw [if_neg h0]
  by_cases h1 : Cube.weight w = 1
  · rw [if_pos h1]
    exact hM w e1v h1 weight_e1v_bf
  rw [if_neg h1]
  by_cases h2 : Cube.weight w = 2
  · rw [if_pos h2]
  rw [if_neg h2]
  have h3 : Cube.weight w = 3 := by omega
  rw [if_pos h3]
  exact (congrArg M (lagW3_lagW3Idx h3)).symm

/-- **Kernel-checked (Theorem 15.6 of `docs/conjectures/o1-branch2-world2.md`, `n₀ ∈ {0, 3}`, with
fewer hypotheses).** Let `Q` be multiaffine with vanishing cross polynomials, `allDegAlpha Q ≠ 0`,
`allDegDisc Q = 0` and `splitRegPoly Q * clearedGradX Q (lagW3 n₀) ≠ 0`. If the Π-facet holds at
slot `n₀ ∈ {0, 3}`, then `botTopDisc Q` vanishes on every profile with equal weight-1 values. -/
theorem botTopDisc_eq_zero_of_wtOneEq_of_piFacet [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    {n₀ : Fin 4} (h03 : n₀ = 0 ∨ n₀ = 3) (hMA : IsMultiAffine Q)
    (hcross : ∀ i j, crossPoly4 (polyFn Q) i j = 0)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hH : splitRegPoly Q * clearedGradX Q (lagW3 n₀) ≠ 0) (hPi : PiFacetSlot Q n₀) :
    ∀ M : Vertex 4 → K, WtOneEq M → MvPolynomial.eval M (botTopDisc Q) = 0 := by
  rcases h03 with h | h
  · exact botTopDisc_eq_zero_of_cfg (f₀ := 0) (Or.inl ⟨h, rfl⟩) hMA hcross hα hΔ hH hPi
  · exact botTopDisc_eq_zero_of_cfg (f₀ := 4) (Or.inr ⟨h, rfl⟩) hMA hcross hα hΔ hH hPi

theorem hypN11WtOneEq_of_03 [IsAlgClosed K] [CharZero K] {n₀ : Fin 4}
    (h03 : n₀ = 0 ∨ n₀ = 3) (n₀' : Fin 4) : HypN11WtOneEqOfPiFacetAt K n₀ n₀' := by
  intro Q hQ hα hΔ _ _ hreg _ hn₀ hother _ _ hPi
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨h, _⟩ := allDegCandidate_of_isBHCCPoly hQ
  have hcross : ∀ i j, crossPoly4 (polyFn Q) i j = 0 :=
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent
  have hgx := (wronskian2_ne_zero_and_gradX_ne_zero_of_N1 h.multiAffine h.consistent hΔ hreg n₀
    hn₀ hother).2.2
  exact botTopDisc_eq_zero_of_wtOneEq_of_piFacet h03 h.multiAffine hcross hα hΔ
    (mul_ne_zero hreg hgx) hPi

/-- **Kernel-checked (Theorem 15.6 of `docs/conjectures/o1-branch2-world2.md` for `n₀ = 0`).** -/
theorem hypN11WtOneEqOfPiFacetAt_zero [IsAlgClosed K] [CharZero K] (n₀' : Fin 4) :
    HypN11WtOneEqOfPiFacetAt K 0 n₀' :=
  hypN11WtOneEq_of_03 (Or.inl rfl) n₀'

/-- **Kernel-checked (Theorem 15.6 of `docs/conjectures/o1-branch2-world2.md` for `n₀ = 3`).** -/
theorem hypN11WtOneEqOfPiFacetAt_three [IsAlgClosed K] [CharZero K] (n₀' : Fin 4) :
    HypN11WtOneEqOfPiFacetAt K 3 n₀' :=
  hypN11WtOneEq_of_03 (Or.inr rfl) n₀'

/-- **Kernel-checked.** At the pairs `(0, n₀')` the Π-facet excludes the `(1,1)` stratum. -/
theorem n11PairHyp_zero_of_piFacetAt [IsAlgClosed K] [CharZero K] {n₀' : Fin 4}
    (hF : HypN11PiFacetAt K 0 n₀') : N11PairHyp K 0 n₀' :=
  n11PairHyp_of_piFacetAt_of_wtOneEq hF (hypN11WtOneEqOfPiFacetAt_zero n₀')

/-- **Kernel-checked.** At the pairs `(3, n₀')` the Π-facet excludes the `(1,1)` stratum. -/
theorem n11PairHyp_three_of_piFacetAt [IsAlgClosed K] [CharZero K] {n₀' : Fin 4}
    (hF : HypN11PiFacetAt K 3 n₀') : N11PairHyp K 3 n₀' :=
  n11PairHyp_of_piFacetAt_of_wtOneEq hF (hypN11WtOneEqOfPiFacetAt_three n₀')

/-- **Kernel-checked: the exact residual of `HypWorldIIN11` after lane L4s.** `HypWorldIIN11` follows
from
* `HypN11UpperPureLagAt K 1 2`, `HypN11UpperPureLagAt K 1 3`, `HypN11UpperPureLagAt K 2 0` (OPEN in
  Lean; informal proof with exact certificates in §13 of
  `docs/conjectures/o1-branch2-world2.md`), and
* `HypN11PiFacetAt K 0 1`, `HypN11PiFacetAt K 0 3`, `HypN11PiFacetAt K 3 2` (OPEN in Lean; Theorem
  15.5 of the dossier, informal proof in §15.10).
Theorem 15.6 is no longer a hypothesis. -/
theorem hypWorldIIN11_of_goodPureLag_of_boundaryPiFacetAt [IsAlgClosed K] [CharZero K]
    (h12 : HypN11UpperPureLagAt K 1 2) (h13 : HypN11UpperPureLagAt K 1 3)
    (h20 : HypN11UpperPureLagAt K 2 0)
    (hF01 : HypN11PiFacetAt K 0 1) (hF03 : HypN11PiFacetAt K 0 3)
    (hF32 : HypN11PiFacetAt K 3 2) : HypWorldIIN11 K :=
  hypWorldIIN11_of_goodPureLag_of_boundary h12 h13 h20
    (n11PairHyp_zero_of_piFacetAt hF01) (n11PairHyp_zero_of_piFacetAt hF03)
    (n11PairHyp_three_of_piFacetAt hF32)

end World2N1N1BoundaryFacetSec

end IntegrableSystems.BHCC.GlobalO1Branch2W2
