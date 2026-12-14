module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorOrder

/-!
# The induction step of Theorem 3 at one blown-up point (lane S2U)

This module proves no exclusion and discharges no open hypothesis. It is the pointwise induction
step of Theorem 3 of `docs/conjectures/o1-s2-top-s2t.md`, in the setting of Proposition 4.1 (no
weight-1 pole line, `∇B = −f ∇A` at the bottom and on weight 1).

`homogPart_upLim_eq_zero`: let `Q(·, top = c)` have no homogeneous part of degree below `k ≥ 1`
at every point of the collapsed profile over `(x₂, x₃)` (weight-1 entries `x₂`, weight-2 entries
`x₃`). At a blown-up layered zero of the top pair with limit values `≠ f` and five regular upper
faces, the degree-`k` part of `Q(·, top = c)` at each upper limit point vanishes.

Proof: the lowest parts at the five limit points are related by the cross identity
(`lowestPart_of_series_cross`); they do not see the bottom, weight-3 and top directions
(`homogPartBT_support_tangent`); the relation extends from the path direction to the fibre of the
constraint forms (a polynomial in one variable), then to all directions (`exists_lowDir_of_delta`);
a coordinate of a pair or triple is seen by at most three upper faces, so all five lowest parts
vanish.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

theorem degreeOf_topAt_le {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (c : K)
    (v : Vertex 4) : (topAt c Q).degreeOf v ≤ 1 := by
  unfold topAt
  refine (degreeOf_add_le v _ _).trans
    (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
  exact (degreeOf_C_mul_le _ v c).trans
    ((IntegrableSystems.BHCC.GlobalO1LevelIdeal.degreeOf_pderiv_le' top4V v Q).trans (hMA v))

private theorem wt_ins_true_tr (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

theorem upLim_weight_one (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (z : Fin 5 → K)
    (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 1) : upLim Q x z k v = x 2 := by
  have hw : Cube.weight (Fin.insertNth k true v : Vertex 5) = 2 := by
    rw [wt_ins_true_tr, hv]
  have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
  have key : ∀ i : Fin 5, (i : ℕ) = 2 →
      (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) i = x 2 := by
    intro i hi; have h2 : i = 2 := Fin.ext hi
    subst h2; rfl
  unfold upLim
  rw [dif_pos hlt]
  exact key _ hw

theorem upLim_weight_two (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (z : Fin 5 → K)
    (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2) : upLim Q x z k v = x 3 := by
  have hw : Cube.weight (Fin.insertNth k true v : Vertex 5) = 3 := by
    rw [wt_ins_true_tr, hv]
  have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
  have key : ∀ i : Fin 5, (i : ℕ) = 3 →
      (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) i = x 3 := by
    intro i hi; have h3 : i = 3 := Fin.ext hi
    subst h3; rfl
  unfold upLim
  rw [dif_pos hlt]
  exact key _ hw

/-- Evaluations agree when the points agree on every variable of every monomial. -/
theorem eval_congr_of_support (H : MvPolynomial (Vertex 4) K) (w w' : Vertex 4 → K)
    (h : ∀ μ ∈ H.support, ∀ i ∈ μ.support, w i = w' i) : eval w H = eval w' H := by
  classical
  rw [eval_eq, eval_eq]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [h μ hμ i hi]

/-- The lowest part `Φ_i(Δ)` of upper face `i` in the direction `Δ`. -/
private def phiAt (H : MvPolynomial (Vertex 4) K) (Δ : Vertex 5 → K) (i : Fin 5) : K :=
  eval (upVel Δ i) H

private theorem lowDir_upVel_tr (ρ : Vertex 5 → K) (hρ : ∀ S, 2 ≤ Cube.weight S → ρ S = 0)
    (Δ : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) (hv : v ≠ bot4V) :
    upVel (fun S ↦ Δ S + (-1) * ρ S) i v = upVel Δ i v := by
  have hw : 2 ≤ Cube.weight (Fin.insertNth i true v : Vertex 5) := by
    rw [wt_ins_true_tr]
    have : 1 ≤ Cube.weight v := by revert v; decide
    omega
  unfold upVel
  split_ifs
  · simp only [hρ _ hw]; ring
  · rfl

/-- **The induction step of Theorem 3 at one blown-up point.** -/
theorem homogPart_upLim_eq_zero [CharZero K] [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (f : K)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hδ : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)))
    (c : K) (k : ℕ) (hk : 1 ≤ k)
    (hOrd : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) →
        ∀ m < k, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0)
    (η : Vertex 5 → K) (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0)
    (hζ : ∀ m : Fin 5, poleLim Q x η m ≠ f) (hreg : ∀ k' : Fin 5, tSlope Q x η k' ≠ 0)
    (i : Fin 5) :
    homogPartBT k (shiftPolyBT (upLim Q x (poleLim Q x η) i) (topAt c Q)) = 0 := by
  classical
  set ζ := poleLim Q x η with hζdef
  set U : Fin 5 → Vertex 4 → K := fun j ↦ upLim Q x ζ j with hUdef
  set H : Fin 5 → MvPolynomial (Vertex 4) K :=
    fun j ↦ homogPartBT k (shiftPolyBT (U j) (topAt c Q)) with hHdef
  set A : Fin 5 → K := fun j ↦ eval (U j) (pderiv top4V Q) with hAdef
  have hAne : ∀ j, A j ≠ 0 := hreg
  -- the limit points are on the collapsed profile, and so are their moves off weights 1, 2
  have hcoll : ∀ (j : Fin 5) (v : Vertex 4), Cube.weight v ≠ 1 → Cube.weight v ≠ 2 →
      ∀ a : K, (∀ u, Cube.weight u = 1 → update (U j) v a u = x 2) ∧
        (∀ u, Cube.weight u = 2 → update (U j) v a u = x 3) := by
    intro j v h1 h2 a
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [update_of_ne (fun h ↦ h1 (by rw [← h]; exact hu))]
      exact upLim_weight_one Q x ζ j u hu
    · rw [update_of_ne (fun h ↦ h2 (by rw [← h]; exact hu))]
      exact upLim_weight_two Q x ζ j u hu
  have hcoll0 : ∀ j : Fin 5, (∀ u, Cube.weight u = 1 → U j u = x 2) ∧
      (∀ u, Cube.weight u = 2 → U j u = x 3) :=
    fun j ↦ ⟨fun u hu ↦ upLim_weight_one Q x ζ j u hu, fun u hu ↦ upLim_weight_two Q x ζ j u hu⟩
  -- the lowest parts do not see the bottom, weight-3 and top variables
  have hsupp : ∀ (j : Fin 5) (v : Vertex 4), Cube.weight v ≠ 1 → Cube.weight v ≠ 2 →
      ∀ μ ∈ (H j).support, μ v = 0 := by
    intro j v h1 h2
    have hc := hcoll j v h1 h2 (U j v + 1)
    exact homogPartBT_support_tangent (degreeOf_topAt_le hMA c v) (U j) k
      (hOrd (U j) (hcoll0 j).1 (hcoll0 j).2) (hOrd _ hc.1 hc.2)
  -- evaluation of `H j` only depends on the weight-1 and weight-2 entries
  have hev : ∀ (j : Fin 5) (w w' : Vertex 4 → K),
      (∀ v, (Cube.weight v = 1 ∨ Cube.weight v = 2) → w v = w' v) →
      eval w (H j) = eval w' (H j) := by
    intro j w w' hww
    refine eval_congr_of_support _ w w' fun μ hμ v hv ↦ ?_
    refine hww v ?_
    by_contra hcon
    push Not at hcon
    exact (Finsupp.mem_support_iff.mp hv) (hsupp j v hcon.1 hcon.2 μ hμ)
  -- (1) the transfer identity along any direction with the same limit values
  have htrans : ∀ η' : Vertex 5 → K, (∀ m, poleN Q x η' m ≠ 0) → poleLim Q x η' = ζ →
      ∀ j l : Fin 5, phiAt (H j) η' j * A l = phiAt (H l) η' l * A j := by
    intro η' hN' hlim' j l
    set S : Fin 5 → Vertex 4 → PowerSeries K :=
      fun j' ↦ poleUpSer (polePath Q x η') (poleQA Q x η') (poleQB Q x η') j' with hSdef
    have hS0 : ∀ j', (fun v ↦ PowerSeries.coeff 0 (S j' v)) = U j' := by
      intro j'; rw [hSdef, coeff_zero_poleUpSer, hlim']
    set d : Fin 5 → Vertex 4 → PowerSeries K :=
      fun j' v ↦ S j' v - PowerSeries.C (U j' v) with hddef
    have hSd : ∀ j', S j' = fun v ↦ PowerSeries.C (U j' v) + d j' v := by
      intro j'; funext v; simp [hddef]
    have hd0 : ∀ j' v, PowerSeries.coeff 0 (d j' v) = 0 := by
      intro j' v
      have := congrFun (hS0 j') v
      rw [hddef]
      simp only [map_sub, PowerSeries.coeff_zero_C]
      exact sub_eq_zero.mpr this
    have hcr := pole_series_cross hMA hcross x hA0 hB0 η' hN' j l
    change eval₂ PowerSeries.C (S j) (killVarBT top4V Q) * eval₂ PowerSeries.C (S l)
        (pderiv top4V Q) = eval₂ PowerSeries.C (S l) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (S j) (pderiv top4V Q) at hcr
    rw [hSd j, hSd l] at hcr
    have key := lowestPart_of_series_cross Q c (U j) (U l) k
      (hOrd (U j) (hcoll0 j).1 (hcoll0 j).2) (hOrd (U l) (hcoll0 l).1 (hcoll0 l).2)
      (d j) (d l) (hd0 j) (hd0 l) hcr
    have hvel : ∀ j' : Fin 5, eval (fun v ↦ PowerSeries.coeff 1 (d j' v)) (H j') =
        phiAt (H j') η' j' := by
      intro j'
      refine hev j' _ _ fun v hv ↦ ?_
      have h4 : Cube.weight (Fin.insertNth j' true v : Vertex 5) ≠ 4 := by
        rw [wt_ins_true_tr]; omega
      simp only [hddef, map_sub, PowerSeries.coeff_C, if_neg one_ne_zero, sub_zero, hSdef]
      exact coeff_one_poleUpSer Q x η' j' v h4
    rw [hvel j, hvel l] at key
    exact key
  -- (2) the fibre: directions in the kernel of the constraint forms
  have hfib : ∀ Δ' : Vertex 5 → K, (∀ m, poleM Q x Δ' m + ζ m * poleN Q x Δ' m = 0) →
      ∀ j l : Fin 5, phiAt (H j) Δ' j * A l = phiAt (H l) Δ' l * A j := by
    intro Δ' hΔ' j l
    obtain ⟨qj, hqj⟩ := exists_linePoly_or (H j) (upVel Δ' j) (upVel η j)
    obtain ⟨ql, hql⟩ := exists_linePoly_or (H l) (upVel Δ' l) (upVel η l)
    set q : Polynomial K := qj * Polynomial.C (A l) - ql * Polynomial.C (A j) with hqdef
    have hMη : ∀ m, poleM Q x η m = -ζ m * poleN Q x η m := by
      intro m; rw [hζdef, poleLim_eq]; field_simp [hN m]
    have hgood : ∀ s : K, (∀ m, poleN Q x (fun S ↦ Δ' S + s * η S) m ≠ 0) → q.eval s = 0 := by
      intro s hs
      have hlim' : poleLim Q x (fun S ↦ Δ' S + s * η S) = ζ := by
        funext m
        rw [poleLim_eq, poleM_lin, hMη, div_eq_iff (hs m), poleN_lin]
        linear_combination (-1 : K) * hΔ' m
      have h := htrans _ hs hlim' j l
      simp only [phiAt] at h
      have hj : upVel (fun S ↦ Δ' S + s * η S) j = fun v ↦ upVel Δ' j v + s * upVel η j v :=
        funext fun v ↦ upVel_lin Δ' η s j v
      have hl : upVel (fun S ↦ Δ' S + s * η S) l = fun v ↦ upVel Δ' l v + s * upVel η l v :=
        funext fun v ↦ upVel_lin Δ' η s l v
      rw [hj, hl] at h
      rw [hqdef, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_C, hqj, hql, h, sub_self]
    have hq0 : q = 0 := by
      by_contra hq
      obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
        (q.roots.toFinset ∪ Finset.univ.image fun m : Fin 5 ↦ -poleN Q x Δ' m / poleN Q x η m)
      have hsN : ∀ m, poleN Q x (fun S ↦ Δ' S + s * η S) m ≠ 0 := by
        intro m hm
        rw [poleN_lin] at hm
        refine hs (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩))
        rw [div_eq_iff (hN m)]; linear_combination (-1 : K) * hm
      have hr := hgood s hsN
      exact hs (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hq).mpr hr)))
    have h0 := congrArg (Polynomial.eval 0) hq0
    rw [hqdef, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, hqj, hql] at h0
    simp only [zero_mul, add_zero] at h0
    simp only [phiAt]
    have ej : (fun v ↦ upVel Δ' j v) = upVel Δ' j := rfl
    have el : (fun v ↦ upVel Δ' l v) = upVel Δ' l := rfl
    rw [ej, el] at h0
    linear_combination h0
  -- (3) all directions, by the rank condition
  have hall : ∀ Δ : Vertex 5 → K, ∀ j l : Fin 5,
      phiAt (H j) Δ j * A l = phiAt (H l) Δ l * A j := by
    intro Δ j l
    obtain ⟨ρ, hρ, hρc⟩ := exists_lowDir_of_delta Q x ζ f hα hδ hEb hE1 hζ
      (fun m ↦ poleM Q x Δ m + ζ m * poleN Q x Δ m)
    have hker : ∀ m, poleM Q x (fun S ↦ Δ S + (-1) * ρ S) m +
        ζ m * poleN Q x (fun S ↦ Δ S + (-1) * ρ S) m = 0 := by
      intro m; rw [poleM_lin, poleN_lin]; linear_combination (-1 : K) * hρc m
    have h := hfib _ hker j l
    have hsame : ∀ j' : Fin 5, phiAt (H j') (fun S ↦ Δ S + (-1) * ρ S) j' = phiAt (H j') Δ j' := by
      intro j'
      refine hev j' _ _ fun v hv ↦ ?_
      have hvb : v ≠ bot4V := by
        rintro rfl; rcases hv with h | h <;> exact absurd h (by decide)
      exact lowDir_upVel_tr ρ hρ Δ j' v hvb
    rw [hsame, hsame] at h
    exact h
  -- (4) a pair or triple coordinate is seen by at most three faces
  set R : Fin 5 → (Vertex 5 → K) → Vertex 5 → K :=
    fun l Δ S ↦ if S l = true then Δ S else 0 with hRdef
  have hRl : ∀ (l : Fin 5) (Δ : Vertex 5 → K), upVel (R l Δ) l = upVel Δ l := by
    intro l Δ; funext v
    unfold upVel
    simp only [hRdef, Fin.insertNth_apply_same, if_true]
  have hstep : ∀ (j l : Fin 5), l ≠ j → ∀ Δ, phiAt (H j) Δ j = phiAt (H j) (R l Δ) j := by
    intro j l _ Δ
    have h1 := hall Δ j l
    have h2 := hall (R l Δ) j l
    have h3 : phiAt (H l) (R l Δ) l = phiAt (H l) Δ l := by simp only [phiAt, hRl]
    rw [h3] at h2
    have h4 : (phiAt (H j) Δ j - phiAt (H j) (R l Δ) j) * A l = 0 := by
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right (hAne l))
  have hphi0 : ∀ (j : Fin 5) (Δ : Vertex 5 → K), phiAt (H j) Δ j = 0 := by
    intro j Δ
    rw [hstep j (j.succAbove 0) (Fin.succAbove_ne j 0) Δ,
      hstep j (j.succAbove 1) (Fin.succAbove_ne j 1) (R (j.succAbove 0) Δ),
      hstep j (j.succAbove 2) (Fin.succAbove_ne j 2) (R (j.succAbove 1) (R (j.succAbove 0) Δ)),
      hstep j (j.succAbove 3) (Fin.succAbove_ne j 3)
        (R (j.succAbove 2) (R (j.succAbove 1) (R (j.succAbove 0) Δ)))]
    have hz : upVel (R (j.succAbove 3) (R (j.succAbove 2) (R (j.succAbove 1)
        (R (j.succAbove 0) Δ)))) j = 0 := by
      funext v
      unfold upVel
      simp only [hRdef, Fin.insertNth_apply_succAbove, Pi.zero_apply]
      split_ifs with hlt h3 h2 h1 h0 <;> try rfl
      exfalso
      have hv : v = top4V := by
        funext n; fin_cases n
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      rw [wt_ins_true_tr, hv, (by decide : Cube.weight (top4V : Vertex 4) = 4)] at hlt
      omega
    simp only [phiAt]
    rw [hz]
    exact eval_zero_homogPartBT hk _
  -- (5) the lowest part at the limit point of face `i` vanishes
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_zero]
  set Δ : Vertex 5 → K := fun S ↦ if S i = true then w (Fin.removeNth i S) else 0 with hΔdef
  have h := hphi0 i Δ
  simp only [phiAt] at h
  have hH : H i = homogPartBT k (shiftPolyBT (upLim Q x (poleLim Q x η) i) (topAt c Q)) := rfl
  rw [← hH, hev i w (upVel Δ i) fun v hv ↦ ?_]
  · exact h
  · have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
      rw [wt_ins_true_tr]; omega
    unfold upVel
    rw [if_pos hlt]
    simp only [hΔdef, Fin.insertNth_apply_same, if_true, Fin.removeNth_insertNth]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
