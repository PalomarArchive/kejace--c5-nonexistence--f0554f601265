module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaGraphEngine
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafPairFacts

/-!
# The `y₀`-graph device on `S₁` (`LeafBetaS1Graph`, O1 lane BETA)

Placement `φ₁`: `a₂ = a₃ = a₄`, `a₂₃ = a₂₄ = a₃₄`. Lowers `0, 1` lie on
`S₁ = {u₁ = u₂ = u₃, w₁₂ = w₁₃ = w₂₃}`, lowers `2, 3, 4` on `H₂₃ = {u₂ = u₃}`, and the direct
coordinates of uppers `0, 1` are free. The vertex `{2,3,4}` is the slot `y₀` of lowers `0` and `1`
and lies in no other lower and in neither upper `0` nor upper `1`.

`phi1_graph_factor_shared`: for every `AllDegCandidate`, if an irreducible polynomial `q` of degree
one in `{2,3,4}` divides both cleared polynomials of lower `0` on `φ₁` (a `y₀`-graph factor of
`(A, B)` on `S₁`), then no variable of `q` contains the direction `1`. With
`phi1_graph_factor_vars_bit0` the variables of `q` are among `∅, {2}, {2,3}, {2,3,4}`: the
coordinates `b, U, W, y₀` shared by the two lowers on `S₁`.

This is the formal form of the graph device of `docs/conjectures/o1-level-inf-l11.md` §3a and
`o1-level-inf-leaf.md` §3.3. The inputs are `pairAlive_y0`, `pairAlive_y1` (`LeafPairFacts`) and the
engines of `LeafBetaGraphEngine`. No statement assumes Stratum 5c.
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

section LeafBetaS1Graph

variable {K : Type*} [Field K]

/-! ## 1. The placement `φ₁` -/

/-- `Q₅` collapse `e₃, e₄ ↦ e₂` and `{2,4}, {3,4} ↦ {2,3}` (lowers `0, 1` on `S₁`, lowers
`2, 3, 4` on `H₂₃`). -/
def phi1Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 3 ∨ w = w1Init 4 then w1Init 2
  else if w = w2Init 2 4 (by decide) ∨ w = w2Init 3 4 (by decide) then w2Init 2 3 (by decide)
  else w

/-- The collapse of `NonTop4` onto `S₁`: `u₂, u₃ ↦ u₁` and `w₁₃, w₂₃ ↦ w₁₂`. -/
def s1Collapse4 (u : NonTop4) : NonTop4 :=
  if u = w1Sub 2 ∨ u = w1Sub 3 then w1Sub 1
  else if u = w2Sub 1 3 (by decide) ∨ u = w2Sub 2 3 (by decide) then w2Sub 1 2 (by decide)
  else u

theorem phi1_lower_facS : ∀ k : Fin 5, k.val < 2 → ∀ u : NonTop4,
    phi1Collapse5 (lowerInitSub k u) =
      collEmb phi1Collapse5 s1Collapse4 k (s1Collapse4 u) := by decide

theorem collEmb_phi1S_injective : ∀ k : Fin 5, k.val < 2 →
    Injective (collEmb phi1Collapse5 s1Collapse4 k) := by decide

theorem phi1_lower_facP : ∀ k : Fin 5, 2 ≤ k.val → ∀ u : NonTop4,
    phi1Collapse5 (lowerInitSub k u) =
      collEmb phi1Collapse5 pairCollapse23 k (pairCollapse23 u) := by decide

theorem collEmb_phi1P_injective : ∀ k : Fin 5, 2 ≤ k.val →
    Injective (collEmb phi1Collapse5 pairCollapse23 k) := by decide

/-- No vertex of lower `0` on `φ₁` contains the direction `0`. -/
theorem phi1_lower0_bit0 : ∀ u : NonTop4, (phi1Collapse5 (lowerInitSub 0 u)).1 0 = false := by
  decide

/-- No vertex of lower `1` on `φ₁` contains the direction `1`. -/
theorem phi1_lower1_bit1 : ∀ u : NonTop4, (phi1Collapse5 (lowerInitSub 1 u)).1 1 = false := by
  decide

theorem phi1_lowerA_ne_zero_S [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hAS : rename s1Collapse4 (topASub P) ≠ 0) (k : Fin 5) (hk : k.val < 2) :
    rename phi1Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq hMA]
  exact lower_rename_ne_zero_of_fac (phi1_lower_facS k hk) (collEmb_phi1S_injective k hk) hAS

theorem phi1_lowerA_ne_zero_P [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hAP : rename pairCollapse23 (topASub P) ≠ 0) (k : Fin 5) (hk : 2 ≤ k.val) :
    rename phi1Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq hMA]
  exact lower_rename_ne_zero_of_fac (phi1_lower_facP k hk) (collEmb_phi1P_injective k hk) hAP

theorem phi1_lowerW_ne_zero_P {P : MvPolynomial (Vertex 4) K} (k : Fin 5) (hk : 2 ≤ k.val)
    (s : NonTop4) (hs : PairAlive P s) :
    rename (phi1Collapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 :=
  lower_rename_ne_zero_of_fac (phi1_lower_facP k hk) (collEmb_phi1P_injective k hk) hs

/-! ## 2. Independence of the swept product -/

/-- The product of the three swept slopes and slot Wronskians does not depend on a vertex that
lies in none of the three lowers. -/
theorem eval_update_sweptProd [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (φ : InitialVertex 4 → InitialVertex 4) (k : Fin 3 → Fin 5) (s : Fin 3 → NonTop4)
    (e : InitialVertex 4) (he : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) ≠ e)
    (a : InitialData 4 K) (t : K) :
    eval (update a e t) ((∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
        (∏ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)))) =
      eval a ((∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
        (∏ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)))) := by
  simp only [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [rename_lowerA4_eq hMA]
    exact eval_update_rename_lower_of_not_mem φ (k j) _ e (he j) a t
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact eval_update_rename_lower_of_not_mem φ (k j) _ e (he j) a t

/-! ## 3. The graph device -/

/-- The variables of a common factor of the cleared pair of lower `0` on `φ₁` do not contain the
direction `0`. -/
theorem phi1_graph_factor_vars_bit0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAS : rename s1Collapse4 (topASub P) ≠ 0)
    {q : MvPolynomial (InitialVertex 4) K}
    (hA : q ∣ rename phi1Collapse5 (lowerA4 (polyFn P) 0)) :
    ∀ w ∈ q.vars, w.1 0 = false := by
  intro w hw
  by_contra hw0
  have hne : ∀ u : NonTop4, phi1Collapse5 (lowerInitSub 0 u) ≠ w := fun u heq ↦
    hw0 (heq ▸ phi1_lower0_bit0 u)
  refine phi1_lowerA_ne_zero_S h.multiAffine hAS 0 (by decide) ?_
  refine eq_zero_of_dvd_of_indep hw hA fun a t ↦ ?_
  rw [rename_lowerA4_eq h.multiAffine]
  exact eval_update_rename_lower_of_not_mem phi1Collapse5 0 _ w hne a t

/-- **The `y₀`-graph device on `S₁`.** Let `P` be an `AllDegCandidate` with `A ≢ 0` on `S₁`, and
let `q` be an irreducible polynomial, of degree one in the vertex `{2,3,4}` (the slot `y₀` of lowers
`0` and `1`), that divides both cleared polynomials of lower `0` on `φ₁`. Then no variable of `q`
contains the direction `1`: the graph factor only involves the coordinates shared by the two lowers
on `S₁`. -/
theorem phi1_graph_factor_shared [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAS : rename s1Collapse4 (topASub P) ≠ 0)
    {q : MvPolynomial (InitialVertex 4) K} (hq : Irreducible q)
    (hqdeg : q.degreeOf (edgeY5 0 1 (by decide)) = 1)
    (hA : q ∣ rename phi1Collapse5 (lowerA4 (polyFn P) 0))
    (hB : q ∣ rename phi1Collapse5 (lowerB4 (polyFn P) 0)) :
    ∀ w ∈ q.vars, w.1 1 = false := by
  classical
  have hMA := h.multiAffine
  have hy0 := pairAlive_y0 h
  have hy1 := pairAlive_y1 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  have hq0 := phi1_graph_factor_vars_bit0 h hAS hA
  have hYq : edgeY5 0 1 (by decide) ∈ q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, hqdeg]; exact one_ne_zero
  intro wp hwp
  by_contra hwp1
  -- `q` does not divide the slope of lower `1`
  have hqA1 : ¬ q ∣ rename phi1Collapse5 (lowerA4 (polyFn P) 1) := by
    intro hdvd
    have hne : ∀ u : NonTop4, phi1Collapse5 (lowerInitSub 1 u) ≠ wp := fun u heq ↦
      hwp1 (heq ▸ phi1_lower1_bit1 u)
    refine phi1_lowerA_ne_zero_S hMA hAS 1 (by decide) ?_
    refine eq_zero_of_dvd_of_indep hwp hdvd fun a t ↦ ?_
    rw [rename_lowerA4_eq hMA]
    exact eval_update_rename_lower_of_not_mem phi1Collapse5 1 _ wp hne a t
  -- the sweeping vertices of upper `1` contain the direction `0`, so they are not in `q`
  have hvq1 : ∀ j : Fin 3, (![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide),
      edgeY5 1 4 (by decide)] : Fin 3 → InitialVertex 4) j ∉ q.vars := by
    intro j hmem
    have hbit := hq0 _ hmem
    have htrue : ∀ j : Fin 3, ((![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide),
        edgeY5 1 4 (by decide)] : Fin 3 → InitialVertex 4) j).1 0 = true := by decide
    rw [htrue j] at hbit
    exact absurd hbit (by decide)
  -- first alternative
  have hI := dvd_prod_or_dvd_upper_of_graph h phi1Collapse5 (j₀ := 0) (i := 1) (by decide)
    ![2, 3, 4] (by decide) (by decide) (by decide)
    ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)]
    (by decide) (by decide) ![w3Sub 1, w3Sub 1, w3Sub 1] (by decide) (by decide)
    hq hqdeg hvq1 hA hB hYq (by decide)
  have hII : q ∣ rename phi1Collapse5 (upperA4 (polyFn P) 0) ∧
      q ∣ rename phi1Collapse5 (upperB4 (polyFn P) 0) := by
    rcases hI with hprod | hII
    · exfalso
      have hprod_ne : (∏ j : Fin 3, rename phi1Collapse5 (lowerA4 (polyFn P) (![2, 3, 4] j))) *
          (∏ j : Fin 3, rename (phi1Collapse5 ∘ lowerInitSub (![2, 3, 4] j))
            (wronskianSub P ((![w3Sub 1, w3Sub 1, w3Sub 1] : Fin 3 → NonTop4) j))) ≠ 0 := by
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
        · exact phi1_lowerA_ne_zero_P hMA hAP _ (by revert j; decide)
        · have hs : (![w3Sub 1, w3Sub 1, w3Sub 1] : Fin 3 → NonTop4) j = w3Sub 1 := by
            revert j; decide
          rw [hs]
          exact phi1_lowerW_ne_zero_P _ (by revert j; decide) _ hy1
      exact hprod_ne (eq_zero_of_dvd_of_indep hYq hprod
        (eval_update_sweptProd hMA phi1Collapse5 _ _ _ (by decide)))
    · exact hII
  -- second alternative
  refine false_of_dvd_upper_of_graph h phi1Collapse5 (j₀ := 0) (i := 1) (by decide)
    ![2, 3, 4] (by decide) (by decide) (by decide)
    ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
    (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (by decide)
    (edgeY5 0 1 (by decide)) (w3Sub 0) (by decide) (by decide) (by decide)
    hq hqdeg hII.1 hII.2 hqA1 (fun j ↦ ?_) (fun j ↦ ?_)
  · exact phi1_lowerA_ne_zero_P hMA hAP _ (by revert j; decide)
  · have hs : (![w3Sub 0, w3Sub 0, w3Sub 0] : Fin 3 → NonTop4) j = w3Sub 0 := by
      revert j; decide
    rw [hs]
    exact phi1_lowerW_ne_zero_P _ (by revert j; decide) _ hy0

end LeafBetaS1Graph

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
