/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03PoleKill
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RTotE4Comb

/-!
# Sing cell `{0,3}`: the pole classes without the `W₁` sum, and the shape of `D` (`ResClass`)

Two results for the Sing cell `{0,3}` (`docs/conjectures/o1-sing03-close.md`, section 12.2).

* `sing_pole04_classes`: the Sing analogue of `pole04_degreeOf_eq_zero`. The hypothesis
  `∑ q, hp (singV q) ≠ 0` is replaced by `hπ`: some middle coefficient `hp v` is nonzero. The
  conclusion is `D = 0`, or the pole classes `{0,1}`, `{3,4}` together with `D(z_0) = D(z_1)` and
  `D(z_3) = D(z_4)`.

  The coefficient of `η_u` in the pole `poleLin hp m` is `hp (removeNth m u)` when `u m = false`
  and `removeNth m u` is a middle vertex, else `0` (`poleLin_resInd`). For `m < m'`, the identity
  `B m m'` of the poles therefore gives `hp w = hp (σ w)` or `hp w = 0` for a shift `σ`
  (`hp_eq_shift`); iterating the shift (`hp_zero_of_B`) gives: `B 0 4` kills every middle
  coefficient, `B 0 3` every one except `hp (singV 3)`, `B 1 4` every one except `hp (singV 0)`.
  With these, the partner analysis of `pole04_degreeOf_eq_zero` leaves only `B 0 1`, `B 3 4`, and
  not `B 0 3`; the residue sums then give the two `D` equalities as in the DPV proof.

* `rt03_shape`: a homogeneous `D` of degree `r ≥ 1`, free of the bottom and top slots, invariant
  under the `midProf` translations and with `D(z_0) = D(z_1)`, `D(z_3) = D(z_4)`, is
  `[X (singV 1) ^ r] D · (X (singV 1) - X (singV 2)) ^ r`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. The coefficients of the poles -/

/-- The indicator direction of a vertex `u` of the 5-cube. -/
def resInd (u : Vertex 5) : Vertex 5 → K := fun S ↦ if S = u then 1 else 0

/-- **The coefficient of `η_u` in the pole of lower face `m`.** -/
theorem poleLin_resInd (hp : Vertex 4 → K) (m : Fin 5) (u : Vertex 5) :
    poleLin hp m (resInd u) =
      if u m = false ∧ Fin.removeNth m u ≠ bot4V ∧ Fin.removeNth m u ≠ top4V then
        hp (Fin.removeNth m u) else 0 := by
  classical
  unfold poleLin
  split_ifs with hc
  · obtain ⟨hum, hb, ht⟩ := hc
    rw [Finset.sum_eq_single (Fin.removeNth m u)]
    · unfold lowEta resInd
      rw [if_neg ht, if_pos (by rw [← hum]; exact Fin.insertNth_self_removeNth m u), mul_one]
    · intro v _ hv
      unfold lowEta resInd
      by_cases hvt : v = top4V
      · rw [if_pos hvt, mul_zero]
      · rw [if_neg hvt, if_neg, mul_zero]
        intro h
        apply hv
        rw [← h, Fin.removeNth_insertNth]
    · intro hn
      exact absurd (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩) hn
  · refine Finset.sum_eq_zero fun v hv ↦ ?_
    unfold lowEta resInd
    by_cases hvt : v = top4V
    · rw [if_pos hvt, mul_zero]
    · rw [if_neg hvt, if_neg, mul_zero]
      intro h
      apply hc
      subst h
      refine ⟨Fin.insertNth_apply_same _ _ _, ?_, ?_⟩ <;> rw [Fin.removeNth_insertNth]
      · exact (Finset.mem_erase.mp hv).1
      · exact hvt

/-- The shift of a middle vertex attached to a pair of faces `(m, m')`. -/
def shV (m m' : Fin 5) (w : Vertex 4) : Vertex 4 :=
  Fin.removeNth m' (Fin.insertNth m false w : Vertex 5)

/-- The condition under which the shift `shV m m'` carries the coefficient. -/
def shC (m m' : Fin 5) (w : Vertex 4) : Prop :=
  (Fin.insertNth m false w : Vertex 5) m' = false ∧ shV m m' w ≠ bot4V ∧ shV m m' w ≠ top4V

instance (m m' : Fin 5) : DecidablePred (shC m m') := fun w ↦ by unfold shC; infer_instance

/-- **One shift step**: equal poles of faces `m`, `m'` relate `hp w` to `hp (shV m m' w)`. -/
theorem hp_eq_shift (hp : Vertex 4 → K) {m m' : Fin 5}
    (hB : ∀ η : Vertex 5 → K, poleLin hp m η = poleLin hp m' η) {w : Vertex 4}
    (hb : w ≠ bot4V) (ht : w ≠ top4V) :
    (shC m m' w → hp w = hp (shV m m' w)) ∧ (¬ shC m m' w → hp w = 0) := by
  have e : poleLin hp m (resInd (Fin.insertNth m false w)) = hp w := by
    rw [poleLin_resInd, Fin.removeNth_insertNth, Fin.insertNth_apply_same, if_pos ⟨rfl, hb, ht⟩]
  rw [hB, poleLin_resInd] at e
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [← e]; exact if_pos hc
  · rw [← e]; exact if_neg hc

/-- **Iterated shifts**: if three shifts always end the chain, `hp` vanishes on `M`. -/
theorem hp_zero_of_B (hp : Vertex 4 → K) {m m' : Fin 5}
    (hB : ∀ η : Vertex 5 → K, poleLin hp m η = poleLin hp m' η) (M : Vertex 4 → Prop)
    (hMmid : ∀ w, M w → w ≠ bot4V ∧ w ≠ top4V)
    (hM : ∀ w, M w → shC m m' w → M (shV m m' w))
    (hstop : ∀ w, M w → shC m m' w → shC m m' (shV m m' w) →
      shC m m' (shV m m' (shV m m' w)) → ¬ shC m m' (shV m m' (shV m m' (shV m m' w)))) :
    ∀ w, M w → hp w = 0 := by
  have hkey (w : Vertex 4) (hw : M w) := hp_eq_shift hp hB (hMmid w hw).1 (hMmid w hw).2
  intro w hw
  by_cases h1 : shC m m' w
  swap; · exact (hkey w hw).2 h1
  rw [(hkey w hw).1 h1]
  have hw1 := hM w hw h1
  by_cases h2 : shC m m' (shV m m' w)
  swap; · exact (hkey _ hw1).2 h2
  rw [(hkey _ hw1).1 h2]
  have hw2 := hM _ hw1 h2
  by_cases h3 : shC m m' (shV m m' (shV m m' w))
  swap; · exact (hkey _ hw2).2 h3
  rw [(hkey _ hw2).1 h3]
  exact (hkey _ (hM _ hw2 h3)).2 (hstop w hw h1 h2 h3)

theorem rc_stop04 : ∀ w : Vertex 4, (w ≠ bot4V ∧ w ≠ top4V) → shC 0 4 w →
    shC 0 4 (shV 0 4 w) → shC 0 4 (shV 0 4 (shV 0 4 w)) →
    ¬ shC 0 4 (shV 0 4 (shV 0 4 (shV 0 4 w))) := by decide

theorem rc_M03 : ∀ w : Vertex 4, (w ≠ bot4V ∧ w ≠ top4V ∧ w ≠ singV 3) → shC 0 3 w →
    (shV 0 3 w ≠ bot4V ∧ shV 0 3 w ≠ top4V ∧ shV 0 3 w ≠ singV 3) := by decide

theorem rc_stop03 : ∀ w : Vertex 4, (w ≠ bot4V ∧ w ≠ top4V ∧ w ≠ singV 3) → shC 0 3 w →
    shC 0 3 (shV 0 3 w) → shC 0 3 (shV 0 3 (shV 0 3 w)) →
    ¬ shC 0 3 (shV 0 3 (shV 0 3 (shV 0 3 w))) := by decide

theorem rc_M14 : ∀ w : Vertex 4, (w ≠ bot4V ∧ w ≠ top4V ∧ w ≠ singV 0) → shC 1 4 w →
    (shV 1 4 w ≠ bot4V ∧ shV 1 4 w ≠ top4V ∧ shV 1 4 w ≠ singV 0) := by decide

theorem rc_stop14 : ∀ w : Vertex 4, (w ≠ bot4V ∧ w ≠ top4V ∧ w ≠ singV 0) → shC 1 4 w →
    shC 1 4 (shV 1 4 w) → shC 1 4 (shV 1 4 (shV 1 4 w)) →
    ¬ shC 1 4 (shV 1 4 (shV 1 4 (shV 1 4 w))) := by decide

/-- `B 0 4` kills every middle coefficient. -/
theorem hp_zero_of_B04 (hp : Vertex 4 → K)
    (hB : ∀ η : Vertex 5 → K, poleLin hp 0 η = poleLin hp 4 η) {w : Vertex 4}
    (hb : w ≠ bot4V) (ht : w ≠ top4V) : hp w = 0 :=
  hp_zero_of_B hp hB (fun w ↦ w ≠ bot4V ∧ w ≠ top4V) (fun _ h ↦ h) (fun _ _ hc ↦ hc.2)
    rc_stop04 w ⟨hb, ht⟩

/-- `B 0 3` kills every middle coefficient except `hp (singV 3)`. -/
theorem hp_zero_of_B03 (hp : Vertex 4 → K)
    (hB : ∀ η : Vertex 5 → K, poleLin hp 0 η = poleLin hp 3 η) {w : Vertex 4}
    (hb : w ≠ bot4V) (ht : w ≠ top4V) (h3 : w ≠ singV 3) : hp w = 0 :=
  hp_zero_of_B hp hB (fun w ↦ w ≠ bot4V ∧ w ≠ top4V ∧ w ≠ singV 3) (fun _ h ↦ ⟨h.1, h.2.1⟩)
    rc_M03 rc_stop03 w ⟨hb, ht, h3⟩

/-- `B 1 4` kills every middle coefficient except `hp (singV 0)`. -/
theorem hp_zero_of_B14 (hp : Vertex 4 → K)
    (hB : ∀ η : Vertex 5 → K, poleLin hp 1 η = poleLin hp 4 η) {w : Vertex 4}
    (hb : w ≠ bot4V) (ht : w ≠ top4V) (h0 : w ≠ singV 0) : hp w = 0 :=
  hp_zero_of_B hp hB (fun w ↦ w ≠ bot4V ∧ w ≠ top4V ∧ w ≠ singV 0) (fun _ h ↦ ⟨h.1, h.2.1⟩)
    rc_M14 rc_stop14 w ⟨hb, ht, h0⟩

/-! ### 2. The pole classes in the Sing setting -/

/-- **The pole classes without the `W₁` sum.** Same data as `pole04_degreeOf_eq_zero`, with the
nonzero `W₁` sum of `hp` replaced by a nonzero middle coefficient. Then `D = 0`, or the poles of
faces `0, 1` and of faces `3, 4` agree identically and `D(z_0) = D(z_1)`, `D(z_3) = D(z_4)`. -/
theorem sing_pole04_classes [Infinite K] [DecidableEq K] (hp : Vertex 4 → K)
    {D : MvPolynomial (Vertex 4) K} (hDtop : D.degreeOf top4V = 0) {g0 g3 : K} (hg0 : g0 ≠ 0)
    (hg3 : g3 ≠ 0) (hπ : ∃ v : Vertex 4, v ≠ bot4V ∧ v ≠ top4V ∧ hp v ≠ 0)
    {N : MvPolynomial (Vertex 5) K} (hN : N ≠ 0)
    (hres : ∀ η : Vertex 5 → K, eval η N ≠ 0 → ∀ c₀ : K,
      ∑ m ∈ Finset.univ.filter (fun m ↦ poleLin hp m η = c₀),
        pole04Coef ![g0, 0, 0, g3] m * eval (lowEta η m) D = 0) :
    D = 0 ∨ ((∀ η, poleLin hp 0 η = poleLin hp 1 η) ∧ (∀ η, poleLin hp 3 η = poleLin hp 4 η) ∧
      (∀ η, eval (lowEta η 0) D = eval (lowEta η 1) D) ∧
      (∀ η, eval (lowEta η 3) D = eval (lowEta η 4) D)) := by
  classical
  by_cases hD0 : D = 0
  · exact Or.inl hD0
  right
  -- the coefficient tables
  have c0 : pole04Coef ![g0, 0, 0, g3] 0 = -g0 := rfl
  have c1 : pole04Coef ![g0, 0, 0, g3] 1 = g0 := rfl
  have c2 : pole04Coef ![g0, 0, 0, g3] 2 = 0 := rfl
  have c3 : pole04Coef ![g0, 0, 0, g3] 3 = -g3 := rfl
  have c4 : pole04Coef ![g0, 0, 0, g3] 4 = g3 := rfl
  have hDP (m : Fin 5) : lowFacePoly m D ≠ 0 := fun h0 ↦
    hD0 (eq_zero_of_lowFacePoly_eq_zero m hDtop h0)
  -- `B m m'`: the poles of the faces `m`, `m'` agree identically
  let B (m m' : Fin 5) : Prop := ∀ η : Vertex 5 → K, poleLin hp m η = poleLin hp m' η
  have hBsymm {m m' : Fin 5} (h : B m m') : B m' m := fun η ↦ (h η).symm
  have hBtrans {m m' m'' : Fin 5} (h : B m m') (h' : B m' m'') : B m m'' :=
    fun η ↦ (h η).trans (h' η)
  have hpoly_ne {m m' : Fin 5} (h : ¬ B m m') : poleLinPoly hp m' - poleLinPoly hp m ≠ 0 := by
    intro h0
    refine h fun η ↦ ?_
    have := congrArg (MvPolynomial.eval η) h0
    rw [map_sub, eval_poleLinPoly, eval_poleLinPoly, map_zero] at this
    exact (sub_eq_zero.mp this).symm
  -- Step 1: every face with a nonzero coefficient has a partner
  have hpartner (m : Fin 5) (hm : pole04Coef ![g0, 0, 0, g3] m ≠ 0) :
      ∃ m' : Fin 5, m' ≠ m ∧ pole04Coef ![g0, 0, 0, g3] m' ≠ 0 ∧ B m m' := by
    by_contra hno
    push Not at hno
    let Δ (m' : Fin 5) : MvPolynomial (Vertex 5) K :=
      if m' ≠ m ∧ pole04Coef ![g0, 0, 0, g3] m' ≠ 0 then poleLinPoly hp m' - poleLinPoly hp m
      else 1
    have hΔ (m' : Fin 5) : Δ m' ≠ 0 := by
      dsimp only [Δ]
      split_ifs with h
      · exact hpoly_ne (hno m' h.1 h.2)
      · exact one_ne_zero
    have hNtot : N * (∏ m' : Fin 5, Δ m') * lowFacePoly m D ≠ 0 :=
      mul_ne_zero (mul_ne_zero hN (Finset.prod_ne_zero_iff.mpr fun m' _ ↦ hΔ m')) (hDP m)
    obtain ⟨η, hη⟩ := CubeType.exists_eval_ne_zero_iff.mpr hNtot
    rw [map_mul, map_mul, map_prod] at hη
    have hηN : eval η N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hη)
    have hηΔ : ∀ m' : Fin 5, eval η (Δ m') ≠ 0 := fun m' ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hη)) m'
        (Finset.mem_univ _)
    have hηD : eval (lowEta η m) D ≠ 0 := by
      rw [← eval_lowFacePoly]; exact right_ne_zero_of_mul hη
    have hz := eq_zero_of_classSums (fun m' ↦ poleLin hp m' η)
      (fun m' ↦ pole04Coef ![g0, 0, 0, g3] m' * eval (lowEta η m') D) (hres η hηN) m
      (fun m' hne ↦ by
        by_cases hc : pole04Coef ![g0, 0, 0, g3] m' = 0
        · left; rw [hc, zero_mul]
        · right
          have h := hηΔ m'
          dsimp only [Δ] at h
          rw [if_pos ⟨hne, hc⟩, map_sub, eval_poleLinPoly, eval_poleLinPoly] at h
          exact fun heq ↦ h (sub_eq_zero.mpr heq))
    exact hηD ((mul_eq_zero.mp hz).resolve_left hm)
  -- Step 2: the forbidden pole identities
  obtain ⟨v, hvb, hvt, hpv⟩ := hπ
  have hF04 (h : B 0 4) : False := hpv (hp_zero_of_B04 hp h hvb hvt)
  have hF0314 (h : B 0 3) (h' : B 1 4) : False := by
    by_cases hv3 : v = singV 3
    · exact hpv (hp_zero_of_B14 hp h' hvb hvt (by rw [hv3]; decide))
    · exact hpv (hp_zero_of_B03 hp h hvb hvt hv3)
  -- Step 3: the only possible classes are `{0,1}` and `{3,4}`
  have hcls : B 0 1 ∧ B 3 4 := by
    obtain ⟨m0, hm0, hc0, hBm0⟩ := hpartner 0 (by rw [c0]; exact neg_ne_zero.mpr hg0)
    obtain ⟨m4, hm4, hc4, hBm4⟩ := hpartner 4 (by rw [c4]; exact hg3)
    fin_cases m0
    · exact absurd rfl hm0
    · fin_cases m4
      · exact (hF04 (hBsymm hBm4)).elim
      · exact (hF04 (hBtrans hBm0 (hBsymm hBm4))).elim
      · exact absurd c2 hc4
      · exact ⟨hBm0, hBsymm hBm4⟩
      · exact absurd rfl hm4
    · exact absurd c2 hc0
    · exfalso
      fin_cases m4
      · exact hF04 (hBsymm hBm4)
      · exact hF0314 hBm0 (hBsymm hBm4)
      · exact absurd c2 hc4
      · exact hF04 (hBtrans hBm0 (hBsymm hBm4))
      · exact absurd rfl hm4
    · exact (hF04 hBm0).elim
  obtain ⟨hB01', hB34'⟩ := hcls
  have hnB03 : ¬ B 0 3 := fun h ↦ hF04 (hBtrans h hB34')
  -- Step 4: `D(z_0) = D(z_1)` and `D(z_3) = D(z_4)`
  have hsumfilter (η : Vertex 5 → K) (c₀ : K) (f : Fin 5 → K) :
      ∑ m ∈ Finset.univ.filter (fun m ↦ poleLin hp m η = c₀), f m =
        (if poleLin hp 0 η = c₀ then f 0 else 0) + (if poleLin hp 1 η = c₀ then f 1 else 0) +
          (if poleLin hp 2 η = c₀ then f 2 else 0) + (if poleLin hp 3 η = c₀ then f 3 else 0) +
          (if poleLin hp 4 η = c₀ then f 4 else 0) := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
  have hD01 : lowFacePoly 0 D = lowFacePoly 1 D := by
    by_contra hne
    have hNtot : N * (poleLinPoly hp 3 - poleLinPoly hp 0) * (lowFacePoly 0 D - lowFacePoly 1 D) ≠
        0 := mul_ne_zero (mul_ne_zero hN (hpoly_ne hnB03)) (sub_ne_zero.mpr hne)
    obtain ⟨η, hη⟩ := CubeType.exists_eval_ne_zero_iff.mpr hNtot
    rw [map_mul, map_mul, map_sub, map_sub, eval_poleLinPoly, eval_poleLinPoly, eval_lowFacePoly,
      eval_lowFacePoly] at hη
    have hηN : eval η N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hη)
    have h30 : poleLin hp 3 η ≠ poleLin hp 0 η := fun h ↦
      right_ne_zero_of_mul (left_ne_zero_of_mul hη) (sub_eq_zero.mpr h)
    have h10 : poleLin hp 1 η = poleLin hp 0 η := (hB01' η).symm
    have h40 : poleLin hp 4 η ≠ poleLin hp 0 η := by rw [← hB34' η]; exact h30
    have hs := hres η hηN (poleLin hp 0 η)
    rw [hsumfilter, if_pos rfl, if_pos h10, if_neg h30, if_neg h40, c0, c1, c2, zero_mul,
      ite_self] at hs
    refine right_ne_zero_of_mul hη ?_
    have : g0 * (eval (lowEta η 0) D - eval (lowEta η 1) D) = 0 := by linear_combination -hs
    exact (mul_eq_zero.mp this).resolve_left hg0
  have hD34 : lowFacePoly 3 D = lowFacePoly 4 D := by
    by_contra hne
    have hNtot : N * (poleLinPoly hp 3 - poleLinPoly hp 0) * (lowFacePoly 3 D - lowFacePoly 4 D) ≠
        0 := mul_ne_zero (mul_ne_zero hN (hpoly_ne hnB03)) (sub_ne_zero.mpr hne)
    obtain ⟨η, hη⟩ := CubeType.exists_eval_ne_zero_iff.mpr hNtot
    rw [map_mul, map_mul, map_sub, map_sub, eval_poleLinPoly, eval_poleLinPoly, eval_lowFacePoly,
      eval_lowFacePoly] at hη
    have hηN : eval η N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hη)
    have h30 : poleLin hp 3 η ≠ poleLin hp 0 η := fun h ↦
      right_ne_zero_of_mul (left_ne_zero_of_mul hη) (sub_eq_zero.mpr h)
    have h03 : poleLin hp 0 η ≠ poleLin hp 3 η := fun h ↦ h30 h.symm
    have h13 : poleLin hp 1 η ≠ poleLin hp 3 η := by rw [← hB01' η]; exact h03
    have h43 : poleLin hp 4 η = poleLin hp 3 η := (hB34' η).symm
    have hs := hres η hηN (poleLin hp 3 η)
    rw [hsumfilter, if_neg h03, if_neg h13, if_pos rfl, if_pos h43, c3, c4, c2, zero_mul,
      ite_self] at hs
    refine right_ne_zero_of_mul hη ?_
    have : g3 * (eval (lowEta η 3) D - eval (lowEta η 4) D) = 0 := by linear_combination -hs
    exact (mul_eq_zero.mp this).resolve_left hg3
  refine ⟨hB01', hB34', fun η ↦ ?_, fun η ↦ ?_⟩
  · have := congrArg (MvPolynomial.eval η) hD01
    rwa [eval_lowFacePoly, eval_lowFacePoly] at this
  · have := congrArg (MvPolynomial.eval η) hD34
    rwa [eval_lowFacePoly, eval_lowFacePoly] at this

/-! ### 3. The shape of `D` -/

/-- The point of `Vertex 5` with pattern `f` on the bits other than `i`, bit `i` being `false`. -/
def cutEta (i : Fin 5) (f : Vertex 4 → K) (u : Vertex 5) : K :=
  if u i = false then f (Fin.removeNth i u) else 0

theorem lowEta_cutEta_self (i : Fin 5) {f : Vertex 4 → K} (hf : f top4V = 0) :
    lowEta (cutEta i f) i = f := by
  funext v
  unfold lowEta cutEta
  by_cases hv : v = top4V
  · rw [if_pos hv, hv, hf]
  · rw [if_neg hv, Fin.insertNth_apply_same, if_pos rfl, Fin.removeNth_insertNth]

private theorem rs_ins0 : ∀ v : Vertex 4,
    (Fin.insertNth (0 : Fin 5) false v : Vertex 5) 1 = v 0 ∧
      (v 0 = false → Fin.removeNth (1 : Fin 5) (Fin.insertNth (0 : Fin 5) false v : Vertex 5) = v) := by
  decide

private theorem rs_ins4 : ∀ v : Vertex 4,
    (Fin.insertNth (4 : Fin 5) false v : Vertex 5) 3 = v 3 ∧
      (v 3 = false → Fin.removeNth (3 : Fin 5) (Fin.insertNth (4 : Fin 5) false v : Vertex 5) = v) := by
  decide

theorem lowEta_cutEta_one_zero (f : Vertex 4 → K) :
    lowEta (cutEta 1 f) 0 = fun v ↦ if v 0 = false then f v else 0 := by
  funext v
  unfold lowEta cutEta
  by_cases hv : v = top4V
  · rw [if_pos hv, hv, if_neg (by decide)]
  · rw [if_neg hv, (rs_ins0 v).1]
    by_cases h0 : v 0 = false
    · rw [if_pos h0, if_pos h0, (rs_ins0 v).2 h0]
    · rw [if_neg h0, if_neg h0]

theorem lowEta_cutEta_three_four (f : Vertex 4 → K) :
    lowEta (cutEta 3 f) 4 = fun v ↦ if v 3 = false then f v else 0 := by
  funext v
  unfold lowEta cutEta
  by_cases hv : v = top4V
  · rw [if_pos hv, hv, if_neg (by decide)]
  · rw [if_neg hv, (rs_ins4 v).1]
    by_cases h0 : v 3 = false
    · rw [if_pos h0, if_pos h0, (rs_ins4 v).2 h0]
    · rw [if_neg h0, if_neg h0]

private theorem rs_cases : ∀ v : Vertex 4, v = bot4V ∨ v = singV 1 ∨ v = singV 2 ∨ v = w2V 2 ∨
    ¬(v 0 = false ∧ v 3 = false) := by decide

/-- **The shape of `D`**: free of the bottom and top slots, `midProf`-invariant and with
`D(z_0) = D(z_1)`, `D(z_3) = D(z_4)`, a form of degree `r ≥ 1` is a multiple of
`(X (singV 1) - X (singV 2)) ^ r`. -/
theorem rt03_shape [CharZero K] {D : MvPolynomial (Vertex 4) K} {r : ℕ}
    (hD : D.IsHomogeneous r) (hr : r ≠ 0)
    (hbot : D.degreeOf bot4V = 0) (htop : D.degreeOf top4V = 0)
    (htrans : ∀ (δ : Fin 3 → K) (w : Vertex 4 → K), eval (w + midProf δ) D = eval w D)
    (h01 : ∀ η : Vertex 5 → K, eval (lowEta η 0) D = eval (lowEta η 1) D)
    (h34 : ∀ η : Vertex 5 → K, eval (lowEta η 3) D = eval (lowEta η 4) D) :
    D = C (D.coeff (Finsupp.single (singV 1) r)) * (X (singV 1) - X (singV 2)) ^ r := by
  classical
  have hsmul : ∀ (t : K) (w : Vertex 4 → K), eval (t • w) D = t ^ r * eval w D := by
    intro t w
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdeg := hD.degree_eq_sum_deg_support hd
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rw [← hdeg]
    ring
  have hcut0 : ∀ f : Vertex 4 → K, f top4V = 0 →
      eval f D = eval (fun v ↦ if v 0 = false then f v else 0) D := by
    intro f hf
    have e := h01 (cutEta 1 f)
    rw [lowEta_cutEta_self 1 hf, lowEta_cutEta_one_zero] at e
    exact e.symm
  have hcut3 : ∀ f : Vertex 4 → K, f top4V = 0 →
      eval f D = eval (fun v ↦ if v 3 = false then f v else 0) D := by
    intro f hf
    have e := h34 (cutEta 3 f)
    rwa [lowEta_cutEta_self 3 hf, lowEta_cutEta_three_four] at e
  have hP : ∀ f : Vertex 4 → K, f top4V = 0 →
      eval f D = eval (fun v ↦ if v 0 = false ∧ v 3 = false then f v else 0) D := by
    intro f hf
    have hg : (fun v : Vertex 4 ↦ if v 0 = false then f v else 0) top4V = 0 := by
      dsimp only; rw [if_neg (by decide)]
    rw [hcut0 f hf, hcut3 _ hg]
    refine congrArg (fun w ↦ eval w D) (funext fun v ↦ ?_)
    by_cases a : v 0 = false <;> by_cases b : v 3 = false <;> simp [a, b]
  have hmid_top : ∀ δ : Fin 3 → K, midProf δ top4V = 0 := fun δ ↦ by
    simp [midProf, show weightFin5 top4V = 4 by decide]
  have hkill : ∀ f : Vertex 4 → K, f top4V = 0 →
      eval f D = (f (singV 1) - f (singV 2)) ^ r * D.coeff (Finsupp.single (singV 1) r) := by
    intro f hf
    set g : Vertex 4 → K := fun v ↦ if v 0 = false ∧ v 3 = false then f v else 0 with hg
    have hg_top : g top4V = 0 := by simp only [hg]; rw [if_neg (by decide)]
    set δ : Fin 3 → K := ![-f (singV 2), -f (w2V 2), 0] with hδ
    have h1 : eval f D = eval (g + midProf δ) D := by rw [hP f hf, htrans]
    have h2 : eval (g + midProf δ) D =
        eval (fun v ↦ if v 0 = false ∧ v 3 = false then (g + midProf δ) v else 0) D :=
      hP _ (by rw [Pi.add_apply, hg_top, hmid_top, add_zero])
    have h3 : Function.update
        (fun v ↦ if v 0 = false ∧ v 3 = false then (g + midProf δ) v else 0) bot4V 0 =
        (f (singV 1) - f (singV 2)) • (Pi.single (singV 1) (1 : K) : Vertex 4 → K) := by
      funext v
      rcases rs_cases v with rfl | rfl | rfl | rfl | hv
      · simp [Pi.single_apply, show (bot4V : Vertex 4) ≠ singV 1 by decide]
      · rw [Function.update_of_ne (by decide), if_pos (by decide), Pi.add_apply]
        simp only [hg]
        rw [if_pos (by decide)]
        simp [midProf, hδ, show weightFin5 (singV 1) = 1 by decide]
        ring
      · rw [Function.update_of_ne (by decide), if_pos (by decide), Pi.add_apply]
        simp only [hg]
        rw [if_pos (by decide)]
        simp [midProf, hδ, show weightFin5 (singV 2) = 1 by decide, Pi.single_apply,
          show (singV 2 : Vertex 4) ≠ singV 1 by decide]
      · rw [Function.update_of_ne (by decide), if_pos (by decide), Pi.add_apply]
        simp only [hg]
        rw [if_pos (by decide)]
        simp [midProf, hδ, show weightFin5 (w2V 2) = 2 by decide, Pi.single_apply,
          show (w2V 2 : Vertex 4) ≠ singV 1 by decide]
      · have hb : v ≠ bot4V := fun e ↦ hv (by rw [e]; decide)
        have hs : v ≠ singV 1 := fun e ↦ hv (by rw [e]; decide)
        rw [Function.update_of_ne hb, if_neg hv]
        simp [Pi.single_apply, hs]
    rw [h1, h2, ← eval_update_of_degreeOf_eq_zero_RT hbot _ 0, h3, hsmul,
      eval_pi_single_of_isHomogeneous_RT hD hr]
  refine MvPolynomial.funext fun w ↦ ?_
  rw [← eval_update_of_degreeOf_eq_zero_RT htop w 0, hkill _ (Function.update_self _ _ _),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  simp only [map_mul, map_pow, map_sub, eval_C, eval_X]
  ring

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
