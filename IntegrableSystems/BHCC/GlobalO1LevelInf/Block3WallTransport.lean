module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfHypRevTypes

/-!
# Wronskian transport between collapse loci of one 4-cube (`Block3WallTransport`)

Pure 4-cube algebra for lane L8p (`HypBlock3Wall`). Write `A = topASub P`, `B = topBSub P`,
`W_v = wronskianSub P v`, and `Z = -B/A`.

* `wronskian_transport_identity`: if `Z` does not depend on `w` along the `v`-line through `g`, then
  `W_v(g[w := s]) · A(g)² = W_v(g) · A(g[w := s])²`. (On paper: `W_v = -A² ∂_v Z` and `∂_v Z` does not
  depend on `w`.) The identity is a polynomial consequence of the three coefficient equations;
  the cofactors were computed with Singular `lift`.
* `wronskian_transport_pair`: the same along a pair hyperplane `{x_{u₁} = x_{u₂}}`, given
  `WronskianZeroOnPair P u₁ u₂ w`.
* `transportMap u₁ u₂ w x`: the collapse `{x_{u₁} = x_{u₂}, x_w = x_x}`.
  `wronskianZeroOnPair_of_transport`: if `W_w ≡ 0` on `{x_{u₁} = x_{u₂}}`, `W_v ≡ 0` on a second pair
  hyperplane that contains the transport locus, and `A ≢ 0` on the transport locus, then
  `W_v ≡ 0` on `{x_{u₁} = x_{u₂}}`.
* `rename_topBSub_eq_zero_of_transport`: under `W_w ≡ 0` on the pair and `A ≢ 0` on the pair, `A ≡ 0`
  on the transport locus forces `B ≡ 0` there.

Applications (draft 0 of round `o1-pair-index-slot-nv-20261128`, Lemmas 4, 5 and 7, simplified):

* `false_of_slot023_N3`: `W_{023} ≡ 0` on `N₃ = {x₀₁ = x₀₂}`, `W_{03} ≡ 0` on `N₃`, `W_{01} ≡ 0` on
  `N₁ = {x₀₂ = x₀₃}` and `P ≢ 0` on `Block3(0)` are inconsistent.
* `false_of_slot013_N3`: `W_{03} ≡ 0` on `N₃`, `W_{012} ≡ 0` on `N₂ = {x₀₁ = x₀₃}` and `P ≢ 0` on
  `Block3(0)` are inconsistent.
* `false_of_N0_pairs`: `W_{13} ≡ 0` on `N₃`, `W_{012} ≡ 0` on `N₀ = {x₁₂ = x₁₃}`, `W_{12} ≡ 0` on `N₂`
  and `W_{013} ≡ 0` on `N₀` are inconsistent.

Each conclusion contradicts a complementary-slot fact (`not_wronskianZeroOnPair_N3`,
`not_wronskianZeroOnPair_w02_w03`, `not_wronskianZeroOnPair_w01_w03`). Nothing is assumed beyond
`AllDegCandidate P` over an infinite field.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section Block3WallTransport

variable {K : Type*} [Field K]

private theorem topASub_degreeOf_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
  degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u

private theorem topBSub_degreeOf_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 :=
  degreeOf_restrictNonTop_le hMA u

/-- **Wronskian transport identity.** If `Z = -B/A` does not depend on `w` along the `v`-line through
`g` (cross-multiplied form), then `W_v(g[w := s]) · A(g)² = W_v(g) · A(g[w := s])²`. -/
theorem wronskian_transport_identity [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {v w : NonTop4} (hvw : v ≠ w) (g : NonTop4 → K) (s : K)
    (hind : ∀ t : K,
      eval (update (update g v t) w s) (topBSub P) * eval (update g v t) (topASub P) =
        eval (update g v t) (topBSub P) * eval (update (update g v t) w s) (topASub P)) :
    eval (update g w s) (wronskianSub P v) * (eval g (topASub P)) ^ 2 =
      eval g (wronskianSub P v) * (eval (update g w s) (topASub P)) ^ 2 := by
  classical
  set g' := update g w s with hg'
  have hcomm (t : K) : update (update g v t) w s = update g' v t := by
    rw [hg']; exact Function.update_comm hvw t s g
  have hgv : g' v = g v := by rw [hg', update_of_ne hvw]
  have hA := topASub_degreeOf_le_one hMA v
  have hB := topBSub_degreeOf_le_one hMA v
  -- affine expansions in the `v`-coordinate
  set A1 := eval g (pderiv v (topASub P))
  set A0 := eval (update g v 0) (topASub P)
  set B1 := eval g (pderiv v (topBSub P))
  set B0 := eval (update g v 0) (topBSub P)
  set C1 := eval g' (pderiv v (topASub P))
  set C0 := eval (update g' v 0) (topASub P)
  set D1 := eval g' (pderiv v (topBSub P))
  set D0 := eval (update g' v 0) (topBSub P)
  have eA (t : K) : eval (update g v t) (topASub P) = t * A1 + A0 :=
    eval_update_of_degreeOf_le_one hA g t
  have eB (t : K) : eval (update g v t) (topBSub P) = t * B1 + B0 :=
    eval_update_of_degreeOf_le_one hB g t
  have eC (t : K) : eval (update g' v t) (topASub P) = t * C1 + C0 :=
    eval_update_of_degreeOf_le_one hA g' t
  have eD (t : K) : eval (update g' v t) (topBSub P) = t * D1 + D0 :=
    eval_update_of_degreeOf_le_one hB g' t
  have hq (t : K) : (t * D1 + D0) * (t * A1 + A0) = (t * B1 + B0) * (t * C1 + C0) := by
    have := hind t; rw [hcomm t, eA, eB, eC, eD] at this; exact this
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have he0 : e ≠ 0 := fun h0 ↦ he (by simp [h0])
  have he1 : e ≠ 1 := fun h1 ↦ he (by simp [h1])
  have q0 := hq 0
  have q1 := hq 1
  have qe := hq e
  have h2 : (e * (e - 1)) * (D1 * A1 - B1 * C1) = 0 := by linear_combination qe - e * q1 + (e - 1) * q0
  have hE2 : D1 * A1 - B1 * C1 = 0 :=
    (mul_eq_zero.mp h2).resolve_left (mul_ne_zero he0 (sub_ne_zero.mpr he1))
  have hE0 : D0 * A0 - B0 * C0 = 0 := by linear_combination q0
  have hE1 : D0 * A1 + D1 * A0 - B0 * C1 - B1 * C0 = 0 := by linear_combination q1 - hE2 - hE0
  -- values at `g` and `g'`
  have hag : eval g (topASub P) = g v * A1 + A0 := by rw [← eA, update_eq_self]
  have hbg : eval g (topBSub P) = g v * B1 + B0 := by rw [← eB, update_eq_self]
  have hag' : eval g' (topASub P) = g v * C1 + C0 := by rw [← hgv, ← eC, update_eq_self]
  have hbg' : eval g' (topBSub P) = g v * D1 + D0 := by rw [← hgv, ← eD, update_eq_self]
  simp only [wronskianSub, map_sub, map_mul]
  rw [hag, hbg, hag', hbg']
  set x := g v
  linear_combination (2 * A1 * C1 * x + A1 * C0 + A0 * C1) * hE0 -
    (A1 * C0 * x ^ 2 + A0 * C1 * x ^ 2 + 2 * A0 * C0 * x) * hE2 -
    (-(A1 * C1 * x ^ 2) + A0 * C0) * hE1

private theorem update_comp_pairCollapse4 {u₁ u₂ y : NonTop4} (hy1 : y ≠ u₁) (hy2 : y ≠ u₂)
    (f : NonTop4 → K) (t : K) :
    update f y t ∘ pairCollapse4 u₁ u₂ = update (f ∘ pairCollapse4 u₁ u₂) y t := by
  classical
  funext z
  simp only [Function.comp_apply]
  by_cases hz : z = y
  · subst hz; simp [pairCollapse4, hy2]
  · rw [update_of_ne hz]
    unfold pairCollapse4
    by_cases hz2 : z = u₂
    · simp [hz2, hy1.symm]
    · simp [hz2, hz]

/-- Transport identity along a pair hyperplane. -/
theorem wronskian_transport_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {u₁ u₂ v w : NonTop4} (hv1 : v ≠ u₁) (hv2 : v ≠ u₂)
    (hw1 : w ≠ u₁) (hw2 : w ≠ u₂) (hvw : v ≠ w) (hW : WronskianZeroOnPair P u₁ u₂ w)
    (f : NonTop4 → K) (s : K) :
    eval (update f w s ∘ pairCollapse4 u₁ u₂) (wronskianSub P v) *
        (eval (f ∘ pairCollapse4 u₁ u₂) (topASub P)) ^ 2 =
      eval (f ∘ pairCollapse4 u₁ u₂) (wronskianSub P v) *
        (eval (update f w s ∘ pairCollapse4 u₁ u₂) (topASub P)) ^ 2 := by
  rw [update_comp_pairCollapse4 hw1 hw2]
  refine wronskian_transport_identity hMA hvw _ s fun t ↦ ?_
  have hind := pair_indep_of_wronskianZeroOnPair hMA hw1 hw2 hW (update f v t) s
  rw [update_comp_pairCollapse4 hw1 hw2, update_comp_pairCollapse4 hv1 hv2] at hind
  exact hind

/-- The collapse `{x_{u₁} = x_{u₂}, x_w = x_x}`: first `u₂ ↦ u₁`, then `w ↦ x`. -/
def transportMap (u₁ u₂ w x : NonTop4) (y : NonTop4) : NonTop4 :=
  if pairCollapse4 u₁ u₂ y = w then x else pairCollapse4 u₁ u₂ y

theorem update_comp_pairCollapse4_eq_transportMap (u₁ u₂ w x : NonTop4) (f : NonTop4 → K) :
    update f w (f x) ∘ pairCollapse4 u₁ u₂ = f ∘ transportMap u₁ u₂ w x := by
  classical
  funext y
  dsimp only [Function.comp_apply, transportMap]
  by_cases hy : pairCollapse4 u₁ u₂ y = w
  · rw [hy, update_self, if_pos rfl]
  · rw [update_of_ne hy, if_neg hy]

/-- If `b₁ ∘ b₂ = b₁`, vanishing on the `b₂`-locus implies vanishing on the `b₁`-locus. -/
theorem rename_eq_zero_of_comp_eq {b₁ b₂ : NonTop4 → NonTop4} (hb : b₁ ∘ b₂ = b₁)
    {F : MvPolynomial NonTop4 K} (h0 : rename b₂ F = 0) : rename b₁ F = 0 := by
  rw [← hb, ← rename_rename, h0, map_zero]

/-- **Transport kill.** Let `W_w ≡ 0` on `{x_{u₁} = x_{u₂}}`, let the transport locus
`b = transportMap u₁ u₂ w x` lie in a second pair hyperplane `{x_{u₁'} = x_{u₂'}}` (`b ∘ c' = b`) on which
`W_v ≡ 0`, and let `A ≢ 0` on the transport locus. Then `W_v ≡ 0` on `{x_{u₁} = x_{u₂}}`. -/
theorem wronskianZeroOnPair_of_transport [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {u₁ u₂ u₁' u₂' v w x : NonTop4} (hv1 : v ≠ u₁) (hv2 : v ≠ u₂)
    (hw1 : w ≠ u₁) (hw2 : w ≠ u₂) (hvw : v ≠ w) (hW_w : WronskianZeroOnPair P u₁ u₂ w)
    (hb : transportMap u₁ u₂ w x ∘ pairCollapse4 u₁' u₂' = transportMap u₁ u₂ w x)
    (hW_v : WronskianZeroOnPair P u₁' u₂' v)
    (hA : rename (transportMap u₁ u₂ w x) (topASub P) ≠ 0) :
    WronskianZeroOnPair P u₁ u₂ v := by
  unfold WronskianZeroOnPair
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA fun f hf ↦ ?_
  rw [eval_rename] at hf ⊢
  have ht := wronskian_transport_pair hMA hv1 hv2 hw1 hw2 hvw hW_w f (f x)
  rw [update_comp_pairCollapse4_eq_transportMap] at ht
  have hzero : eval (f ∘ transportMap u₁ u₂ w x) (wronskianSub P v) = 0 := by
    have hcomp : f ∘ transportMap u₁ u₂ w x = (f ∘ transportMap u₁ u₂ w x) ∘ pairCollapse4 u₁' u₂' := by
      rw [Function.comp_assoc, hb]
    rw [hcomp, ← eval_rename, hW_v, map_zero]
  rw [hzero, zero_mul] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_right (pow_ne_zero 2 hf)

/-- Under `W_w ≡ 0` on the pair and `A ≢ 0` on the pair, `A ≡ 0` on the transport locus forces
`B ≡ 0` there. -/
theorem rename_topBSub_eq_zero_of_transport [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {u₁ u₂ w x : NonTop4} (hw1 : w ≠ u₁) (hw2 : w ≠ u₂)
    (hW_w : WronskianZeroOnPair P u₁ u₂ w)
    (hA : rename (pairCollapse4 u₁ u₂) (topASub P) ≠ 0)
    (hAb : rename (transportMap u₁ u₂ w x) (topASub P) = 0) :
    rename (transportMap u₁ u₂ w x) (topBSub P) = 0 := by
  have hmul : rename (transportMap u₁ u₂ w x) (topBSub P) * rename (pairCollapse4 u₁ u₂) (topASub P) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_
    have hind := pair_indep_of_wronskianZeroOnPair hMA hw1 hw2 hW_w f (f x)
    rw [update_comp_pairCollapse4_eq_transportMap] at hind
    have hA0 : eval (f ∘ transportMap u₁ u₂ w x) (topASub P) = 0 := by
      rw [← eval_rename, hAb, map_zero]
    rw [map_mul, eval_rename, eval_rename, hind, hA0, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_right hA

/-! ## Applications on `Block3(0) = {x₀₁ = x₀₂ = x₀₃}` -/

/-- Shorthand for the weight-3 non-top vertex `lagW3 s`. -/
abbrev lag3 (s : Fin 4) : NonTop4 := ⟨lagW3 s, lagW3_ne_top4V s⟩

/-- `Block3(0)` as a collapse of `NonTop4`: `x₀₂, x₀₃ ↦ x₀₁`. -/
abbrev blk0 : NonTop4 → NonTop4 :=
  transportMap (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide))
    (w2Sub 0 1 (by decide))

/-- `A ≢ 0` on a pair hyperplane follows from a nonvanishing Wronskian on it. -/
theorem rename_topASub_ne_of_not_wronskianZeroOnPair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {u₁ u₂ v : NonTop4} (hv1 : v ≠ u₁) (hv2 : v ≠ u₂)
    (hNV : ¬ WronskianZeroOnPair P u₁ u₂ v) : rename (pairCollapse4 u₁ u₂) (topASub P) ≠ 0 :=
  fun h0 ↦ hNV (wronskianZeroOnPair_of_topA_zero hMA hv1 hv2 h0)

/-- `A ≢ 0` on `N₃ = {x₀₁ = x₀₂}`. -/
theorem rename_topASub_N3_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename (pairCollapse4 (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide))) (topASub P) ≠ 0 :=
  rename_topASub_ne_of_not_wronskianZeroOnPair h.multiAffine (by decide) (by decide)
    (not_wronskianZeroOnPair_N3 h)

/-- If `W_{03} ≡ 0` on `N₃` and `P ≢ 0` on `Block3(0)`, then `A ≢ 0` on `Block3(0)` (draft 0, Lemma 4). -/
theorem rename_blk0_topASub_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hX03 : WronskianZeroOnPair P (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide)))
    (hP : rename blk0 (topASub P) ≠ 0 ∨ rename blk0 (topBSub P) ≠ 0) :
    rename blk0 (topASub P) ≠ 0 := by
  intro hA0
  rcases hP with hA | hB
  · exact hA hA0
  · exact hB (rename_topBSub_eq_zero_of_transport h.multiAffine (by decide) (by decide) hX03
      (rename_topASub_N3_ne h) hA0)

/-- **Slot `023` on `N₃` (draft 0, Lemma 5(a)).** `W_{023} ≡ 0` on `N₃`, `W_{03} ≡ 0` on `N₃`,
`W_{01} ≡ 0` on `N₁ = {x₀₂ = x₀₃}` and `P ≢ 0` on `Block3(0)` are inconsistent. -/
theorem false_of_slot023_N3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hS : WronskianZeroOnPair P (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide)) (lag3 1))
    (hX03 : WronskianZeroOnPair P (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide)))
    (hX01 : WronskianZeroOnPair P (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide)) (w2Sub 0 1 (by decide)))
    (hP : rename blk0 (topASub P) ≠ 0 ∨ rename blk0 (topBSub P) ≠ 0) : False := by
  have hA := rename_blk0_topASub_ne h hX03 hP
  -- the transport locus of `N₁` along `x₀₁ := x₀₂` is `Block3(0)` with representative `x₀₂`
  have hA' : rename (transportMap (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide)) (w2Sub 0 1 (by decide))
      (w2Sub 0 2 (by decide))) (topASub P) ≠ 0 := fun h0 ↦
    hA (rename_eq_zero_of_comp_eq (by decide) h0)
  exact not_wronskianZeroOnPair_w02_w03 h
    (wronskianZeroOnPair_of_transport h.multiAffine (by decide) (by decide) (by decide) (by decide)
      (by decide) hX01 (u₁' := w2Sub 0 1 (by decide)) (u₂' := w2Sub 0 2 (by decide)) (by decide) hS hA')

/-- **Slot `013` on `N₃` (draft 0, Lemma 5(b)).** `W_{03} ≡ 0` on `N₃`, `W_{012} ≡ 0` on
`N₂ = {x₀₁ = x₀₃}` and `P ≢ 0` on `Block3(0)` are inconsistent. -/
theorem false_of_slot013_N3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hX03 : WronskianZeroOnPair P (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide)))
    (hX012 : WronskianZeroOnPair P (w2Sub 0 1 (by decide)) (w2Sub 0 3 (by decide)) (lag3 3))
    (hP : rename blk0 (topASub P) ≠ 0 ∨ rename blk0 (topBSub P) ≠ 0) : False := by
  have hA := rename_blk0_topASub_ne h hX03 hP
  exact not_wronskianZeroOnPair_N3 h
    (wronskianZeroOnPair_of_transport h.multiAffine (by decide) (by decide) (by decide) (by decide)
      (by decide) hX03 (u₁' := w2Sub 0 1 (by decide)) (u₂' := w2Sub 0 3 (by decide)) (by decide) hX012 hA)

private theorem eval_rename_of_fixed {b : NonTop4 → NonTop4} {F : MvPolynomial NonTop4 K}
    (h0 : rename b F = 0) (g : NonTop4 → K) (hg : ∀ y, g (b y) = g y) : eval g F = 0 := by
  have : g ∘ b = g := funext hg
  rw [← this, ← eval_rename, h0, map_zero]

private theorem transportMap_fixed {u₁ u₂ w x : NonTop4} (hwu : w ≠ u₁) (g : NonTop4 → K)
    (h12 : g u₁ = g u₂) (hxw : g x = g w) : ∀ y, g (transportMap u₁ u₂ w x y) = g y := by
  classical
  intro y
  unfold transportMap pairCollapse4
  by_cases hy : y = u₂
  · subst hy; simp [hwu.symm, h12]
  · by_cases hyw : y = w
    · subst hyw; simp [hy, hxw]
    · simp [hy, hyw]

/-- The two transport loci of `N₀ = {x₁₂ = x₁₃}` used in Lemma 7: `A` cannot vanish on both. -/
theorem rename_topASub_N0_transport_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    rename (transportMap (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide)) (w2Sub 1 3 (by decide))
        (w2Sub 1 2 (by decide))) (topASub P) ≠ 0 ∨
      rename (transportMap (w2Sub 0 1 (by decide)) (w2Sub 0 3 (by decide)) (w2Sub 1 2 (by decide))
        (w2Sub 1 3 (by decide))) (topASub P) ≠ 0 := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨h3, h2⟩ := hboth
  set c0 := pairCollapse4 (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide))
  have hN0 : rename c0 (topASub P) ≠ 0 :=
    rename_topASub_ne_of_not_wronskianZeroOnPair h.multiAffine (by decide) (by decide)
      (not_wronskianZeroOnPair_w12_w13 h)
  apply hN0
  have hXne : (X (w2Sub 0 2 (by decide)) - X (w2Sub 0 3 (by decide)) : MvPolynomial NonTop4 K) ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ absurd (X_injective heq) (by decide)
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hXne fun f hf ↦ ?_
  rw [map_sub, eval_X, eval_X] at hf
  rw [eval_rename]
  set g := f ∘ c0
  set u01 : NonTop4 := w2Sub 0 1 (by decide)
  have hA1 := eval_update_of_degreeOf_le_one (topASub_degreeOf_le_one h.multiAffine u01) g
  have hg02 : g (w2Sub 0 2 (by decide)) = f (w2Sub 0 2 (by decide)) := by
    simp only [g, c0, Function.comp_apply, pairCollapse4]; rw [if_neg (by decide)]
  have hg03 : g (w2Sub 0 3 (by decide)) = f (w2Sub 0 3 (by decide)) := by
    simp only [g, c0, Function.comp_apply, pairCollapse4]; rw [if_neg (by decide)]
  have hg1213 : g (w2Sub 1 2 (by decide)) = g (w2Sub 1 3 (by decide)) := by
    have hne : (w2Sub 1 2 (by decide) : NonTop4) ≠ w2Sub 1 3 (by decide) := by decide
    simp [g, c0, pairCollapse4, hne]
  have hz2 : eval (update g u01 (g (w2Sub 0 2 (by decide)))) (topASub P) = 0 := by
    refine eval_rename_of_fixed h3 _ (transportMap_fixed (by decide) _ ?_ ?_)
    · rw [update_self, update_of_ne (by decide)]
    · rw [update_of_ne (by decide), update_of_ne (by decide)]; exact hg1213
  have hz3 : eval (update g u01 (g (w2Sub 0 3 (by decide)))) (topASub P) = 0 := by
    refine eval_rename_of_fixed h2 _ (transportMap_fixed (by decide) _ ?_ ?_)
    · rw [update_self, update_of_ne (by decide)]
    · rw [update_of_ne (by decide), update_of_ne (by decide)]; exact hg1213.symm
  rw [hA1] at hz2 hz3
  have hslope : (g (w2Sub 0 2 (by decide)) - g (w2Sub 0 3 (by decide))) *
      eval g (pderiv u01 (topASub P)) = 0 := by linear_combination hz2 - hz3
  rw [hg02, hg03] at hslope
  have hα := (mul_eq_zero.mp hslope).resolve_left hf
  have hfin := hA1 (g u01)
  rw [update_eq_self, hα, mul_zero, zero_add] at hfin
  rw [hfin]
  have := hz3
  rw [hα, mul_zero, zero_add] at this
  exact this

/-- **The `N₀` case (draft 0, Lemma 7, simplified).** `W_{13} ≡ 0` on `N₃`, `W_{012} ≡ 0` on `N₀`,
`W_{12} ≡ 0` on `N₂` and `W_{013} ≡ 0` on `N₀` are inconsistent. -/
theorem false_of_N0_pairs [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hX13 : WronskianZeroOnPair P (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide)) (w2Sub 1 3 (by decide)))
    (hX012 : WronskianZeroOnPair P (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide)) (lag3 3))
    (hX12 : WronskianZeroOnPair P (w2Sub 0 1 (by decide)) (w2Sub 0 3 (by decide)) (w2Sub 1 2 (by decide)))
    (hX013 : WronskianZeroOnPair P (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide)) (lag3 2)) :
    False := by
  rcases rename_topASub_N0_transport_ne h with hA | hA
  · exact not_wronskianZeroOnPair_N3 h
      (wronskianZeroOnPair_of_transport h.multiAffine (by decide) (by decide) (by decide) (by decide)
        (by decide) hX13 (by decide) hX012 hA)
  · exact not_wronskianZeroOnPair_w01_w03 h
      (wronskianZeroOnPair_of_transport h.multiAffine (by decide) (by decide) (by decide) (by decide)
        (by decide) hX12 (by decide) hX013 hA)

end Block3WallTransport

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
