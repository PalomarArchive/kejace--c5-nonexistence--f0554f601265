module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VOffPath
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VPairs

/-!
# World II, S2, case (T): the transfer step at blown-up general base data (lane S2V)

This module proves no exclusion and discharges no open hypothesis of the O1 chain. It is the
induction step of Theorem 3 of `docs/conjectures/o1-s2-top-s2t.md` (and, for `k = 1`, Theorem 2)
at the base data of `World2S2VOffPath`: initial data `b` whose pair entries are `q` and whose
triple entries are `r` (so every upper face lies on the collapsed profile over `(q, r)`), with
lower faces that are regular or indeterminate zeros of the top pair.

`homogPart_upLimB_eq_zero`: as `homogPart_upLim_eq_zero_of_pairs`; the constraint forms are those
of the indeterminate lower faces only (the limit value of a regular face does not depend on the
direction). With a pole line in direction `0` and `b = a⁰(s)` (the weight-1 value `a₀` moved by
`s`) all five lower faces are indeterminate, and the exact computation of
`scripts/cas/o1-s2v/` shows that the bottom and weight-1 block alone has rank 5 off one explicit
hypersurface, so `hsolve` holds for all pairs with directions supported there.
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

private theorem wt_ins_true_ob (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

theorem upLimB_weight_one (b : InitialData 4 K) (q : K)
    (hb2 : ∀ S : InitialVertex 4, Cube.weight S.1 = 2 → b S = q) (z : Fin 5 → K)
    (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 1) : upLimB b z k v = q := by
  have hw : Cube.weight (Fin.insertNth k true v : Vertex 5) = 2 := by
    rw [wt_ins_true_ob, hv]
  have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
  unfold upLimB
  rw [dif_pos hlt]
  exact hb2 _ hw

theorem upLimB_weight_two (b : InitialData 4 K) (r : K)
    (hb3 : ∀ S : InitialVertex 4, Cube.weight S.1 = 3 → b S = r) (z : Fin 5 → K)
    (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2) : upLimB b z k v = r := by
  have hw : Cube.weight (Fin.insertNth k true v : Vertex 5) = 3 := by
    rw [wt_ins_true_ob, hv]
  have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
  unfold upLimB
  rw [dif_pos hlt]
  exact hb3 _ hw

private theorem lowEta_lin_ob (η Δ : Vertex 5 → K) (s : K) (m : Fin 5) (v : Vertex 4) :
    lowEta (fun S ↦ η S + s * Δ S) m v = lowEta η m v + s * lowEta Δ m v := by
  unfold lowEta
  split_ifs <;> ring

theorem offN_lin (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η Δ : Vertex 5 → K)
    (s : K) (m : Fin 5) :
    offN Q b (fun S ↦ η S + s * Δ S) m = offN Q b η m + s * offN Q b Δ m := by
  unfold offN
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [lowEta_lin_ob]; ring

theorem offM_lin (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η Δ : Vertex 5 → K)
    (s : K) (m : Fin 5) :
    offM Q b (fun S ↦ η S + s * Δ S) m = offM Q b η m + s * offM Q b Δ m := by
  unfold offM
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [lowEta_lin_ob]; ring

/-- The lowest part `Φ_i(Δ)` of upper face `i` in the direction `Δ`. -/
private def phiAt' (H : MvPolynomial (Vertex 4) K) (Δ : Vertex 5 → K) (i : Fin 5) : K :=
  eval (upVel Δ i) H

private theorem pairDir_upVel_pr (ρ : Vertex 5 → K) (j l : Fin 5)
    (hρ : ∀ S : Vertex 5, 2 ≤ Cube.weight S → (S j = true ∨ S l = true) → ρ S = 0)
    (Δ : Vertex 5 → K) (i : Fin 5) (hi : i = j ∨ i = l) (v : Vertex 4) (hv : v ≠ bot4V) :
    upVel (fun S ↦ Δ S + (-1) * ρ S) i v = upVel Δ i v := by
  have hw : 2 ≤ Cube.weight (Fin.insertNth i true v : Vertex 5) := by
    rw [wt_ins_true_ob]
    have : 1 ≤ Cube.weight v := by revert v; decide
    omega
  have hS : (Fin.insertNth i true v : Vertex 5) j = true ∨
      (Fin.insertNth i true v : Vertex 5) l = true := by
    rcases hi with rfl | rfl
    · left; simp
    · right; simp
  unfold upVel
  split_ifs
  · simp only [hρ _ hw hS]; ring
  · rfl

/-- **The induction step of Theorem 3 at blown-up general base data.** -/
theorem homogPart_upLimB_eq_zero [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (b : InitialData 4 K) (q r : K)
    (hb2 : ∀ S : InitialVertex 4, Cube.weight S.1 = 2 → b S = q)
    (hb3 : ∀ S : InitialVertex 4, Cube.weight S.1 = 3 → b S = r)
    (hB0 : ∀ m, offInd Q b m → eval (lower4 b m) (killVarBT top4V Q) = 0)
    (c : K) (k : ℕ) (hk : 1 ≤ k)
    (hOrd : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = q) →
      (∀ v, Cube.weight v = 2 → P v = r) →
        ∀ m < k, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0)
    (η : Vertex 5 → K) (hN : ∀ m : Fin 5, offInd Q b m → offN Q b η m ≠ 0)
    (hreg : ∀ k' : Fin 5, eval (upLimB b (offLim Q b η) k') (pderiv top4V Q) ≠ 0)
    (Adj : Fin 5 → Fin 5 → Prop)
    (hsolve : ∀ j l : Fin 5, Adj j l → ∀ Δ : Vertex 5 → K, ∃ ρ : Vertex 5 → K,
      (∀ S : Vertex 5, 2 ≤ Cube.weight S → (S j = true ∨ S l = true) → ρ S = 0) ∧
      ∀ m, offInd Q b m → offM Q b ρ m + offLim Q b η m * offN Q b ρ m =
        offM Q b Δ m + offLim Q b η m * offN Q b Δ m)
    (hconn : ∀ j l : Fin 5, Relation.ReflTransGen Adj j l)
    (i : Fin 5) :
    homogPartBT k (shiftPolyBT (upLimB b (offLim Q b η) i) (topAt c Q)) = 0 := by
  classical
  set ζ := offLim Q b η with hζdef
  set U : Fin 5 → Vertex 4 → K := fun j ↦ upLimB b ζ j with hUdef
  set H : Fin 5 → MvPolynomial (Vertex 4) K :=
    fun j ↦ homogPartBT k (shiftPolyBT (U j) (topAt c Q)) with hHdef
  set A : Fin 5 → K := fun j ↦ eval (U j) (pderiv top4V Q) with hAdef
  have hAne : ∀ j, A j ≠ 0 := hreg
  -- the limit points are on the collapsed profile, and so are their moves off weights 1, 2
  have hcoll : ∀ (j : Fin 5) (v : Vertex 4), Cube.weight v ≠ 1 → Cube.weight v ≠ 2 →
      ∀ a : K, (∀ u, Cube.weight u = 1 → update (U j) v a u = q) ∧
        (∀ u, Cube.weight u = 2 → update (U j) v a u = r) := by
    intro j v h1 h2 a
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [update_of_ne (fun h ↦ h1 (by rw [← h]; exact hu))]
      exact upLimB_weight_one b q hb2 ζ j u hu
    · rw [update_of_ne (fun h ↦ h2 (by rw [← h]; exact hu))]
      exact upLimB_weight_two b r hb3 ζ j u hu
  have hcoll0 : ∀ j : Fin 5, (∀ u, Cube.weight u = 1 → U j u = q) ∧
      (∀ u, Cube.weight u = 2 → U j u = r) :=
    fun j ↦ ⟨fun u hu ↦ upLimB_weight_one b q hb2 ζ j u hu, fun u hu ↦ upLimB_weight_two b r hb3 ζ j u hu⟩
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
  have htrans : ∀ η' : Vertex 5 → K, (∀ m, offInd Q b m → offN Q b η' m ≠ 0) →
      offLim Q b η' = ζ →
      ∀ j l : Fin 5, phiAt' (H j) η' j * A l = phiAt' (H l) η' l * A j := by
    intro η' hN' hlim' j l
    set S : Fin 5 → Vertex 4 → PowerSeries K :=
      fun j' ↦ poleUpSer (offPath b η') (offQA Q b η') (offQB Q b η') j' with hSdef
    have hS0 : ∀ j', (fun v ↦ PowerSeries.coeff 0 (S j' v)) = U j' := by
      intro j'; rw [hSdef, coeff_zero_offUpSer, hlim']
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
    have hcr := off_series_cross hMA hcross b hB0 η' hN' j l
    change eval₂ PowerSeries.C (S j) (killVarBT top4V Q) * eval₂ PowerSeries.C (S l)
        (pderiv top4V Q) = eval₂ PowerSeries.C (S l) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (S j) (pderiv top4V Q) at hcr
    rw [hSd j, hSd l] at hcr
    have key := lowestPart_of_series_cross Q c (U j) (U l) k
      (hOrd (U j) (hcoll0 j).1 (hcoll0 j).2) (hOrd (U l) (hcoll0 l).1 (hcoll0 l).2)
      (d j) (d l) (hd0 j) (hd0 l) hcr
    have hvel : ∀ j' : Fin 5, eval (fun v ↦ PowerSeries.coeff 1 (d j' v)) (H j') =
        phiAt' (H j') η' j' := by
      intro j'
      refine hev j' _ _ fun v hv ↦ ?_
      have h4 : Cube.weight (Fin.insertNth j' true v : Vertex 5) ≠ 4 := by
        rw [wt_ins_true_ob]; omega
      simp only [hddef, map_sub, PowerSeries.coeff_C, if_neg one_ne_zero, sub_zero, hSdef]
      exact coeff_one_offUpSer Q b η' j' v h4
    rw [hvel j, hvel l] at key
    exact key
  -- (2) the fibre: directions in the kernel of the constraint forms
  have hfib : ∀ Δ' : Vertex 5 → K,
      (∀ m, offInd Q b m → offM Q b Δ' m + ζ m * offN Q b Δ' m = 0) →
      ∀ j l : Fin 5, phiAt' (H j) Δ' j * A l = phiAt' (H l) Δ' l * A j := by
    intro Δ' hΔ' j l
    obtain ⟨qj, hqj⟩ := exists_linePoly_or (H j) (upVel Δ' j) (upVel η j)
    obtain ⟨ql, hql⟩ := exists_linePoly_or (H l) (upVel Δ' l) (upVel η l)
    set qq : Polynomial K := qj * Polynomial.C (A l) - ql * Polynomial.C (A j) with hqdef
    have hMη : ∀ m, offInd Q b m → offM Q b η m = -ζ m * offN Q b η m := by
      intro m hm; rw [hζdef, offLim, if_pos hm]; field_simp [hN m hm]
    have hgood : ∀ s : K, (∀ m, offInd Q b m → offN Q b (fun S ↦ Δ' S + s * η S) m ≠ 0) →
        qq.eval s = 0 := by
      intro s hs
      have hlim' : offLim Q b (fun S ↦ Δ' S + s * η S) = ζ := by
        funext m
        by_cases hm : offInd Q b m
        · rw [hζdef, offLim, offLim, if_pos hm, if_pos hm, offM_lin, hMη m hm,
            div_eq_div_iff (hs m hm) (hN m hm), offN_lin]
          linear_combination (-(offN Q b η m)) * hΔ' m hm
        · rw [hζdef, offLim, offLim, if_neg hm, if_neg hm]
      have h := htrans _ hs hlim' j l
      simp only [phiAt'] at h
      have hj : upVel (fun S ↦ Δ' S + s * η S) j = fun v ↦ upVel Δ' j v + s * upVel η j v :=
        funext fun v ↦ upVel_lin Δ' η s j v
      have hl : upVel (fun S ↦ Δ' S + s * η S) l = fun v ↦ upVel Δ' l v + s * upVel η l v :=
        funext fun v ↦ upVel_lin Δ' η s l v
      rw [hj, hl] at h
      rw [hqdef, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_C, hqj, hql, h, sub_self]
    have hq0 : qq = 0 := by
      by_contra hq
      obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
        (qq.roots.toFinset ∪ Finset.univ.image fun m : Fin 5 ↦ -offN Q b Δ' m / offN Q b η m)
      have hsN : ∀ m, offInd Q b m → offN Q b (fun S ↦ Δ' S + s * η S) m ≠ 0 := by
        intro m hmi hm
        rw [offN_lin] at hm
        refine hs (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩))
        rw [div_eq_iff (hN m hmi)]; linear_combination (-1 : K) * hm
      have hr := hgood s hsN
      exact hs (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hq).mpr hr)))
    have h0 := congrArg (Polynomial.eval 0) hq0
    rw [hqdef, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, hqj, hql] at h0
    simp only [zero_mul, add_zero] at h0
    simp only [phiAt']
    have ej : (fun v ↦ upVel Δ' j v) = upVel Δ' j := rfl
    have el : (fun v ↦ upVel Δ' l v) = upVel Δ' l := rfl
    rw [ej, el] at h0
    linear_combination h0
  -- (3) adjacent pairs in all directions, by `hsolve`
  have hadj : ∀ j l : Fin 5, Adj j l → ∀ Δ : Vertex 5 → K,
      phiAt' (H j) Δ j * A l = phiAt' (H l) Δ l * A j := by
    intro j l hjl Δ
    obtain ⟨ρ, hρ, hρc⟩ := hsolve j l hjl Δ
    have hker : ∀ m, offInd Q b m → offM Q b (fun S ↦ Δ S + (-1) * ρ S) m +
        ζ m * offN Q b (fun S ↦ Δ S + (-1) * ρ S) m = 0 := by
      intro m hm; rw [offM_lin, offN_lin]; linear_combination (-1 : K) * hρc m hm
    have h := hfib _ hker j l
    have hsame : ∀ j' : Fin 5, (j' = j ∨ j' = l) →
        phiAt' (H j') (fun S ↦ Δ S + (-1) * ρ S) j' = phiAt' (H j') Δ j' := by
      intro j' hj'
      refine hev j' _ _ fun v hv ↦ ?_
      have hvb : v ≠ bot4V := by
        rintro rfl; rcases hv with h | h <;> exact absurd h (by decide)
      exact pairDir_upVel_pr ρ j l hρ Δ j' hj' v hvb
    rw [hsame j (Or.inl rfl), hsame l (Or.inr rfl)] at h
    exact h
  -- (3') all pairs, along paths of the graph
  have hall : ∀ Δ : Vertex 5 → K, ∀ j l : Fin 5,
      phiAt' (H j) Δ j * A l = phiAt' (H l) Δ l * A j := by
    intro Δ j l
    induction hconn j l with
    | refl => ring
    | @tail b c' _ hbc ih =>
      have h2 := hadj b c' hbc Δ
      refine mul_right_cancel₀ (hAne b) ?_
      linear_combination (A c') * ih + (A j) * h2
  -- (4) a pair or triple coordinate is seen by at most three faces
  set R : Fin 5 → (Vertex 5 → K) → Vertex 5 → K :=
    fun l Δ S ↦ if S l = true then Δ S else 0 with hRdef
  have hRl : ∀ (l : Fin 5) (Δ : Vertex 5 → K), upVel (R l Δ) l = upVel Δ l := by
    intro l Δ; funext v
    unfold upVel
    simp only [hRdef, Fin.insertNth_apply_same, if_true]
  have hstep : ∀ (j l : Fin 5), l ≠ j → ∀ Δ, phiAt' (H j) Δ j = phiAt' (H j) (R l Δ) j := by
    intro j l _ Δ
    have h1 := hall Δ j l
    have h2 := hall (R l Δ) j l
    have h3 : phiAt' (H l) (R l Δ) l = phiAt' (H l) Δ l := by simp only [phiAt', hRl]
    rw [h3] at h2
    have h4 : (phiAt' (H j) Δ j - phiAt' (H j) (R l Δ) j) * A l = 0 := by
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right (hAne l))
  have hphi0 : ∀ (j : Fin 5) (Δ : Vertex 5 → K), phiAt' (H j) Δ j = 0 := by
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
      rw [wt_ins_true_ob, hv, (by decide : Cube.weight (top4V : Vertex 4) = 4)] at hlt
      omega
    simp only [phiAt']
    rw [hz]
    exact eval_zero_homogPartBT hk _
  -- (5) the lowest part at the limit point of face `i` vanishes
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_zero]
  set Δ : Vertex 5 → K := fun S ↦ if S i = true then w (Fin.removeNth i S) else 0 with hΔdef
  have h := hphi0 i Δ
  simp only [phiAt'] at h
  have hH : H i = homogPartBT k (shiftPolyBT (upLimB b (offLim Q b η) i) (topAt c Q)) := rfl
  rw [← hH, hev i w (upVel Δ i) fun v hv ↦ ?_]
  · exact h
  · have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
      rw [wt_ins_true_ob]; omega
    unfold upVel
    rw [if_pos hlt]
    simp only [hΔdef, Fin.insertNth_apply_same, if_true, Fin.removeNth_insertNth]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
