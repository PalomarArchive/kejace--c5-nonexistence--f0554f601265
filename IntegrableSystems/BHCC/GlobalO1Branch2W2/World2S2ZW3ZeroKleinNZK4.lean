/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKleinNZCore

/-!
# Theorem B (`Klein ≢ 0` Exclusion): Weighted Degree `k_B = 4` Cross-Kill
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero.KleinNZ

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep hiding lagW3Idx
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

noncomputable section

open scoped Classical

variable {K : Type*} [Field K]

set_option maxHeartbeats 3200000 in
/-- For `k_B = 4` (`W_B` has pure-`y` part `topBForm d₁ d₂ y ≠ 0`), `W_R / W_B` is independent of `y`! -/
theorem ratio_indep_y_of_k4 [CharZero K]
    {c₁ c₂ d₁ d₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hd : d₁ ≠ 0 ∨ d₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 4)
    (hWB_top : ∀ y : Fin 4 → K, eval (vec23 0 y) W_B = topBForm d₁ d₂ y)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  -- Helper: scaling `y ↦ λ • y + y₀` (with `e` fixed) in `W_B` has `λ²`-coefficient `topBForm d₁ d₂ y`!
  have hWB_quad (e : Fin 6 → K) (y y₀ : Fin 4 → K) :
      ∃ a₁ a₀ : K, ∀ lam : K,
        eval (vec23 e (fun q ↦ lam * y q + y₀ q)) W_B =
          topBForm d₁ d₂ y * lam ^ 2 + a₁ * lam + a₀ := by
    let p : Polynomial K :=
      eval₂ Polynomial.C (fun v ↦
        if Cube.weight v = 2 then Polynomial.C (e (w2Idx4 v))
        else if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X + Polynomial.C (y₀ (lagW3Idx v))
        else 0) W_B
    have hp_eval (lam : K) : p.eval lam = eval (vec23 e (fun q ↦ lam * y q + y₀ q)) W_B := by
      dsimp only [p]; rw [eval_eval₂_poly_kw]
      congr 2; funext v; unfold vec23
      by_cases h2 : Cube.weight v = 2
      · simp [h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3, ite_eq_left h3]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
        · simp [h3]
    have hp_deg : p.natDegree ≤ 2 := by
      dsimp only [p]
      conv_lhs => rw [W_B.as_sum, eval₂_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [eval₂_monomial, Finsupp.prod]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hterm : ∀ v ∈ d.support,
          ((if Cube.weight v = 2 then Polynomial.C (e (w2Idx4 v))
            else if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X + Polynomial.C (y₀ (lagW3Idx v))
            else 0) ^ d v).natDegree ≤ if Cube.weight v = 3 then d v else 0 := fun v _ ↦ by
        refine (Polynomial.natDegree_pow_le).trans ?_
        by_cases h2 : Cube.weight v = 2
        · rw [ite_eq_left h2, ite_eq_right (by omega : Cube.weight v ≠ 3), Polynomial.natDegree_C, mul_zero]
        · rw [ite_eq_right h2]
          by_cases h3 : Cube.weight v = 3
          · rw [ite_eq_left h3, ite_eq_left h3]
            have h1 : (Polynomial.C (y (lagW3Idx v)) * Polynomial.X + Polynomial.C (y₀ (lagW3Idx v))).natDegree ≤ 1 := by
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
              exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
            exact (Nat.mul_le_mul_left _ h1).trans (mul_one _).le
          · rw [ite_eq_right h3, ite_eq_right h3, Polynomial.natDegree_zero, mul_zero]
      have hle_w3 : (∑ v ∈ d.support, if Cube.weight v = 3 then d v else 0) ≤ w3Deg d := by
        rw [← Finset.sum_filter]; unfold w3Deg
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ ↦ Nat.zero_le _)
      have hw3_le2 : w3Deg d ≤ 2 := by
        have h4 := (hWB_supp d hd).2; unfold wDeg23 at h4; omega
      exact (Finset.sum_le_sum hterm).trans (hle_w3.trans hw3_le2)
    -- Compute `p.coeff 2` by noting that `eval (vec23 (t • e) (fun q ↦ y q + t • y₀ q)) W_B = t^4 * eval (vec23 e (fun q ↦ (1/t^2) * y q + (1/t) * y₀ q)) W_B`!
    -- Even faster: compare `p.coeff 2` directly from `W_B.as_sum` (`w3Deg d = 2 → w2Deg d = 0`) with `hWB_top`!
    have hcoeff2 : p.coeff 2 = topBForm d₁ d₂ y := by
      let p0 : Polynomial K :=
        eval₂ Polynomial.C (fun v ↦
          if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X else 0) W_B
      have hp0_eq : p0 = Polynomial.C (topBForm d₁ d₂ y) * Polynomial.X ^ 2 := by
        refine Polynomial.funext fun lam ↦ ?_
        have hev : p0.eval lam = eval (vec23 0 (fun q ↦ lam * y q)) W_B := by
          dsimp only [p0]; rw [eval_eval₂_poly_kw]
          congr 2; funext v; unfold vec23
          by_cases h2 : Cube.weight v = 2
          · simp [h2]
          · rw [ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3, ite_eq_left h3]
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
            · simp [h3]
        rw [hev, hWB_top, topBForm_smul]
        simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
      have hp_eq_p0 : p.coeff 2 = p0.coeff 2 := by
        dsimp only [p, p0]
        rw [W_B.as_sum, eval₂_sum, eval₂_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        by_cases hw3 : w3Deg d = 2
        · have hw2 : w2Deg d = 0 := by have h4 := (hWB_supp d hd).2; unfold wDeg23 at h4; omega
          have hall3 : ∀ v ∈ d.support, Cube.weight v = 3 := fun v hv ↦ by
            rcases (hWB_supp d hd).1 v hv with h2 | h3
            · exfalso
              have hle : d v ≤ w2Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
            · exact h3
          rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod,
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
          congr 1
          -- Each `v ∈ d.support` has `weight v = 3` and `d v = 1` (by multiaffinity!), so `d.support` has card 2!
          have hdv1 (v : Vertex 4) (hv : v ∈ d.support) : d v = 1 := by
            have hle := (monomial_le_degreeOf v hd).trans (hWB_ma v)
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
          have hcard2 : d.support.card = 2 := by
            have hsum : ∑ v ∈ d.support, d v = 2 := by
              rw [← hw3]; unfold w3Deg
              refine (Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hall3 v hv⟩)
                (fun v _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)).trans rfl
            rw [Finset.sum_congr rfl (fun v hv ↦ hdv1 v hv), Finset.sum_const, smul_eq_mul, mul_one] at hsum
            exact hsum
          obtain ⟨v₁, v₂, hv12, hpair⟩ := Finset.card_eq_two.mp hcard2
          rw [hpair, Finset.prod_pair hv12, Finset.prod_pair hv12]
          have hv1m : v₁ ∈ d.support := by rw [hpair]; simp
          have hv2m : v₂ ∈ d.support := by rw [hpair]; simp
          rw [hdv1 v₁ hv1m, hdv1 v₂ hv2m, pow_one, pow_one, pow_one, pow_one,
            ite_eq_right (by rw [hall3 v₁ hv1m]; omega), ite_eq_left (hall3 v₁ hv1m),
            ite_eq_right (by rw [hall3 v₂ hv2m]; omega), ite_eq_left (hall3 v₂ hv2m),
            ite_eq_left (hall3 v₁ hv1m), ite_eq_left (hall3 v₂ hv2m)]
          have hl : (Polynomial.C (y (lagW3Idx v₁)) * Polynomial.X + Polynomial.C (y₀ (lagW3Idx v₁))) *
              (Polynomial.C (y (lagW3Idx v₂)) * Polynomial.X + Polynomial.C (y₀ (lagW3Idx v₂))) =
              Polynomial.C (y (lagW3Idx v₁) * y (lagW3Idx v₂)) * Polynomial.X ^ 2 +
              Polynomial.C (y (lagW3Idx v₁) * y₀ (lagW3Idx v₂) + y₀ (lagW3Idx v₁) * y (lagW3Idx v₂)) * Polynomial.X +
              Polynomial.C (y₀ (lagW3Idx v₁) * y₀ (lagW3Idx v₂)) := by
            simp only [map_add, map_mul]; ring
          have hr : (Polynomial.C (y (lagW3Idx v₁)) * Polynomial.X) *
              (Polynomial.C (y (lagW3Idx v₂)) * Polynomial.X) =
              Polynomial.C (y (lagW3Idx v₁) * y (lagW3Idx v₂)) * Polynomial.X ^ 2 := by
            simp only [map_mul]; ring
          rw [hl, hr]
          simp
        · have hw3_lt2 : w3Deg d < 2 := by
            have h4 := (hWB_supp d hd).2; unfold wDeg23 at h4; omega
          have hdeg_lt (g : Vertex 4 → Polynomial K) (hg : ∀ v ∈ d.support, (g v).natDegree ≤ if Cube.weight v = 3 then 1 else 0) :
              (eval₂ Polynomial.C g (monomial d (W_B.coeff d))).coeff 2 = 0 := by
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            rw [eval₂_monomial, Finsupp.prod]
            refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
            refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
            have hsum_le : (∑ v ∈ d.support, ((g v) ^ d v).natDegree) ≤ w3Deg d := by
              calc (∑ v ∈ d.support, ((g v) ^ d v).natDegree)
                  ≤ ∑ v ∈ d.support, d v * (if Cube.weight v = 3 then 1 else 0) :=
                    Finset.sum_le_sum fun v hv ↦ Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg v hv))
                _ = ∑ v ∈ d.support.filter (fun v ↦ Cube.weight v = 3), d v := by
                    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
                _ ≤ w3Deg d := by
                    unfold w3Deg
                    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩)
                      (fun _ _ _ ↦ Nat.zero_le _)
            omega
          rw [hdeg_lt _ (fun v _ ↦ by
            by_cases h2 : Cube.weight v = 2
            · simp [h2]
            · by_cases h3 : Cube.weight v = 3
              · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left h3]
                exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
              · simp [h2, h3]),
            hdeg_lt _ (fun v _ ↦ by
              by_cases h3 : Cube.weight v = 3
              · rw [ite_eq_left h3, ite_eq_left h3]; exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
              · simp [h3])]
      rw [hp_eq_p0, hp0_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    refine ⟨p.coeff 1, p.coeff 0, fun lam ↦ ?_⟩
    rw [← hp_eval]
    have hsum := Polynomial.eval_eq_sum_range' (p := p) (n := 3) (Nat.lt_succ_of_le hp_deg) (x := lam)
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hcoeff2]
    ring
  -- All mixed `y_a, y_b` second derivatives of `W_B` are CONSTANT (equal to `topBForm d₁ d₂` coeff)!
  have hWB_y2_const (a b : Fin 4) (hab : a ≠ b) (x : Vertex 4 → K) :
      eval x (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) =
        topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
        topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0 := by
    have hsame : pderiv (lagW3 a) (pderiv (lagW3 b) W_B) =
        C (topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
          topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0) := by
      -- Every monomial in `pderiv (lagW3 a) (pderiv (lagW3 b) W_B)` has `wDeg23 = 0`, hence is constant!
      have hconst : ∀ s ∈ (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)).support, s = 0 := by
        intro s hs
        have hne : W_B.coeff (s + Finsupp.single (lagW3 a) 1 + Finsupp.single (lagW3 b) 1) ≠ 0 := by
          have hc' := mem_support_iff.mp hs
          rw [coeff_pderiv, coeff_pderiv] at hc'
          intro h0; rw [h0, zero_mul, zero_mul] at hc'; exact hc' rfl
        have h4 := (hWB_supp _ (mem_support_iff.mpr hne)).2
        have hsup := (hWB_supp _ (mem_support_iff.mpr hne)).1
        have ha_ne_b : lagW3 a ≠ lagW3 b := fun h ↦ hab (by have := congrArg lagW3Idx h; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)
        ext v; by_contra hv
        have hv_pos : 0 < s v := Nat.pos_of_ne_zero hv
        let t' : Vertex 4 →₀ ℕ := s + Finsupp.single (lagW3 a) 1 + Finsupp.single (lagW3 b) 1
        have hv_mem : v ∈ t'.support :=
          Finsupp.mem_support_iff.mpr (by simp [t', Finsupp.add_apply]; omega)
        have hge2 : 2 ≤ w3Deg t' := by
          unfold w3Deg
          have hsub : ({lagW3 a, lagW3 b} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> simp [wt_lagW3_kw]
          calc 2 = 1 + 1 := rfl
            _ ≤ t' (lagW3 a) + t' (lagW3 b) := by
                  simp [t', Finsupp.add_apply, ha_ne_b, ha_ne_b.symm]; omega
            _ = ∑ w ∈ ({lagW3 a, lagW3 b} : Finset (Vertex 4)), t' w := (Finset.sum_pair ha_ne_b).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
        rcases hsup v hv_mem with h2 | h3
        · have hge1 : 1 ≤ w2Deg t' := by
            calc 1 ≤ t' v := by simp [t', Finsupp.add_apply]; omega
              _ ≤ w2Deg t' := Finset.single_le_sum (f := fun w ↦ t' w)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
          change wDeg23 t' = 4 at h4; unfold wDeg23 at h4; omega
        · have hge3 : 3 ≤ w3Deg t' := by
            unfold w3Deg
            by_cases hva : v = lagW3 a
            · subst hva
              have hsub : ({lagW3 a, lagW3 b} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> simp [wt_lagW3_kw]
              calc 3 ≤ t' (lagW3 a) + t' (lagW3 b) := by
                    simp [t', Finsupp.add_apply, ha_ne_b, ha_ne_b.symm]; omega
                _ = ∑ w ∈ ({lagW3 a, lagW3 b} : Finset (Vertex 4)), t' w := (Finset.sum_pair ha_ne_b).symm
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
            · by_cases hvb : v = lagW3 b
              · subst hvb
                have hsub : ({lagW3 a, lagW3 b} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl <;> simp [wt_lagW3_kw]
                calc 3 ≤ t' (lagW3 a) + t' (lagW3 b) := by
                      simp [t', Finsupp.add_apply, ha_ne_b, ha_ne_b.symm]; omega
                  _ = ∑ w ∈ ({lagW3 a, lagW3 b} : Finset (Vertex 4)), t' w := (Finset.sum_pair ha_ne_b).symm
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
              · have hsub : ({v, lagW3 a, lagW3 b} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl <;> simp [h3, wt_lagW3_kw]
                have hmem : v ∉ ({lagW3 a, lagW3 b} : Finset (Vertex 4)) := by simp [hva, hvb]
                calc 3 = 1 + (1 + 1) := rfl
                  _ ≤ t' v + (t' (lagW3 a) + t' (lagW3 b)) := by
                        simp [t', Finsupp.add_apply, ha_ne_b, ha_ne_b.symm]; omega
                  _ = ∑ w ∈ ({v, lagW3 a, lagW3 b} : Finset (Vertex 4)), t' w := by
                        rw [Finset.sum_insert hmem, Finset.sum_pair ha_ne_b]
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
          change wDeg23 t' = 4 at h4; unfold wDeg23 at h4; omega
      have hmd := mixed_diff_t_vec23 hWB_ma 0 (fun _ ↦ 1) 0 1 a b hab
      have hz0 : (fun _ : Fin 4 ↦ (0 : K) / 1) = 0 := by funext r; simp
      simp only [one_mul, add_zero, div_one, Pi.zero_apply, hWB_top] at hmd
      have h0eq : (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) =
          C (eval (vec23 0 0) (pderiv (lagW3 a) (pderiv (lagW3 b) W_B))) := by
        ext s; rw [coeff_C]
        by_cases hs0 : s = 0
        · subst hs0; rw [ite_eq_left rfl]
          have hev : eval (vec23 0 0) (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) =
              (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)).coeff 0 := by
            have hz : vec23 (0 : Fin 6 → K) 0 = 0 := by funext v; unfold vec23; split_ifs <;> rfl
            rw [hz]
            exact (congrArg (fun f : MvPolynomial (Vertex 4) K →+* K ↦ f _) (MvPolynomial.eval_zero (R := K))).trans
              (MvPolynomial.constantCoeff_eq _)
          exact hev.symm
        · rw [ite_eq_right (Ne.symm hs0)]; by_contra hne
          exact hs0 (hconst s (mem_support_iff.mpr hne))
      rw [h0eq]; exact congrArg C hmd.symm
    rw [hsame, eval_C]
  -- Discharge (H1) for `ic = 2`: for every `q : Fin 4`, `∃ e, eval (U_{2.succAbove q}(e, 0)) W_B ≠ 0`!
  have hH1 : ∀ q : Fin 4, ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC 2 e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
        (fun r ↦ ζ (((2 : Fin 5).succAbove q).succAbove r))) W_B ≠ 0 := by
    intro q
    -- Helper: given fixed `e_base` and direction `e_dir` supported on the 3 `e`-vars missing from `faceW2 _ j`,
    -- `t = 0` (`nullPlane q 0`), scaling `e(lam) = e_base + lam • e_dir` keeps `e^{(j)}` and `ζ_2 = 0` fixed
    -- while making the 3 other `ζ`'s linear in `lam`! If `topBForm d₁ d₂ (slopes) ≠ 0`, then `∃ lam, W_B(U_j) ≠ 0`!
    have hscale_ne (j : Fin 5) (hj : j = (2 : Fin 5).succAbove q)
        (eb ed : Fin 6 → K) (hmiss : ∀ k : Fin 6, faceW2 (starEtaC 2 (fun i ↦ eb i + ed i) 0) j k = faceW2 (starEtaC 2 eb 0) j k ∧
          ∀ lam : K, faceW2 (starEtaC 2 (fun i ↦ eb i + lam * ed i) 0) j k = faceW2 (starEtaC 2 eb 0) j k)
        (sl y0 : Fin 4 → K)
        (hζ_lin : ∀ lam : K, ∀ r : Fin 4,
          -topBForm c₁ c₂ (fun a ↦ starEtaC 2 (fun i ↦ eb i + lam * ed i) 0
            (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s = lam * sl r + y0 r)
        (htb_ne : topBForm d₁ d₂ sl ≠ 0) :
        ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t ∧
          let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC 2 e t (miss2Vert m (m.succAbove r))) / s
          eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
            (fun r ↦ ζ (((2 : Fin 5).succAbove q).succAbove r))) W_B ≠ 0 := by
      obtain ⟨a₁, a₀, hquad⟩ := hWB_quad (faceW2 (starEtaC 2 eb 0) j) sl y0
      let p : Polynomial K := Polynomial.C (topBForm d₁ d₂ sl) * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
      have hp_ne : p ≠ 0 := by
        intro h0
        have hc2 := congrArg (fun f : Polynomial K ↦ f.coeff 2) h0
        simp [p] at hc2
        exact htb_ne hc2
      obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset p.roots.toFinset
      refine ⟨fun i ↦ eb i + lam * ed i, 0, nullPlane_const c₁ c₂ 0 q, ?_⟩
      dsimp only; rw [← hj]
      have hf : faceW2 (starEtaC 2 (fun i ↦ eb i + lam * ed i) 0) j = faceW2 (starEtaC 2 eb 0) j :=
        funext fun k ↦ (hmiss k).2 lam
      have hz : (fun r : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 (fun i ↦ eb i + lam * ed i) 0
          (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s) = fun r ↦ lam * sl r + y0 r :=
        funext fun r ↦ hζ_lin lam r
      rw [hf, hz, hquad lam]
      intro h0; apply hlam
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
      simp [p, h0]
    -- Helper: pick `u, v, w ∈ K` avoiding 3 linear forms (each nonzero since `hc : c₁ ≠ 0 ∨ c₂ ≠ 0`)!
    have hex_3lin (L₁ L₂ L₃ : MvPolynomial (Fin 3) K) (h1 : L₁ ≠ 0) (h2 : L₂ ≠ 0) (h3 : L₃ ≠ 0) :
        ∃ x : Fin 3 → K, eval x L₁ ≠ 0 ∧ eval x L₂ ≠ 0 ∧ eval x L₃ ≠ 0 := by
      obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)
      rw [map_mul, map_mul] at hx
      exact ⟨x, left_ne_zero_of_mul (left_ne_zero_of_mul hx), right_ne_zero_of_mul (left_ne_zero_of_mul hx), right_ne_zero_of_mul hx⟩
    -- Helper: for any 3 nonzero scalars `p₁, p₂, p₃`, pick `(a₁, a₂, a₃)` so `topBForm d₁ d₂` with 0 in one slot is nonzero!
    have hex_topB_slot (slot : Fin 4) (p₁ p₂ p₃ : K) (hp1 : p₁ ≠ 0) (hp2 : p₂ ≠ 0) (hp3 : p₃ ≠ 0) :
        ∃ a₁ a₂ a₃ : K,
          let v : Fin 4 → K :=
            match slot with
            | 0 => ![0, a₁ * p₁, a₂ * p₂, a₃ * p₃]
            | 1 => ![a₁ * p₁, 0, a₂ * p₂, a₃ * p₃]
            | 2 => ![a₁ * p₁, a₂ * p₂, 0, a₃ * p₃]
            | 3 => ![a₁ * p₁, a₂ * p₂, a₃ * p₃, 0]
          topBForm d₁ d₂ v ≠ 0 := by
      have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 :=
        (show ∀ s' : Fin 4, s' = 0 ∨ s' = 1 ∨ s' = 2 ∨ s' = 3 by decide) slot
      rcases hsl with rfl | rfl | rfl | rfl
      · by_cases hd1 : d₁ ≠ 0
        · refine ⟨0, 1, 1, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![0, 0 * p₁, 1 * p₂, 1 * p₃] = d₁ * p₂ * p₃ by simp [topBForm]; ring]
          exact mul_ne_zero (mul_ne_zero hd1 hp2) hp3
        · push Not at hd1; have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
          refine ⟨1, 0, 1, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![0, 1 * p₁, 0 * p₂, 1 * p₃] = d₂ * p₁ * p₃ by simp [topBForm, hd1]; ring]
          exact mul_ne_zero (mul_ne_zero hd2 hp1) hp3
      · by_cases hd1 : d₁ ≠ 0
        · refine ⟨0, 1, 1, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![0 * p₁, 0, 1 * p₂, 1 * p₃] = d₁ * p₂ * p₃ by simp [topBForm]; ring]
          exact mul_ne_zero (mul_ne_zero hd1 hp2) hp3
        · push Not at hd1; have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
          refine ⟨1, 1, 0, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![1 * p₁, 0, 1 * p₂, 0 * p₃] = d₂ * p₁ * p₂ by simp [topBForm, hd1]; ring]
          exact mul_ne_zero (mul_ne_zero hd2 hp1) hp2
      · by_cases hd1 : d₁ ≠ 0
        · refine ⟨1, 1, 0, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![1 * p₁, 1 * p₂, 0, 0 * p₃] = d₁ * p₁ * p₂ by simp [topBForm]; ring]
          exact mul_ne_zero (mul_ne_zero hd1 hp1) hp2
        · push Not at hd1; have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
          refine ⟨0, 1, 1, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![0 * p₁, 1 * p₂, 0, 1 * p₃] = d₂ * p₂ * p₃ by simp [topBForm, hd1]; ring]
          exact mul_ne_zero (mul_ne_zero hd2 hp2) hp3
      · by_cases hd1 : d₁ ≠ 0
        · refine ⟨1, 1, 0, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![1 * p₁, 1 * p₂, 0 * p₃, 0] = d₁ * p₁ * p₂ by simp [topBForm]; ring]
          exact mul_ne_zero (mul_ne_zero hd1 hp1) hp2
        · push Not at hd1; have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
          refine ⟨1, 0, 1, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![1 * p₁, 0 * p₂, 1 * p₃, 0] = d₂ * p₁ * p₃ by simp [topBForm, hd1]; ring]
          exact mul_ne_zero (mul_ne_zero hd2 hp1) hp3
    have hlin3_ne (α β : K) (i j' : Fin 3) (hij : i ≠ j') (h : α ≠ 0 ∨ β ≠ 0) :
        (C α * X i + C β * X j' : MvPolynomial (Fin 3) K) ≠ 0 := by
      intro h0
      have hi := congrArg (eval (update (0 : Fin 3 → K) i 1)) h0
      have hj' := congrArg (eval (update (0 : Fin 3 → K) j' 1)) h0
      simp [update, hij, hij.symm] at hi hj'
      exact h.elim (fun hα ↦ hα hi) (fun hβ ↦ hβ hj')
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    rcases hq_cases with rfl | rfl | rfl | rfl
    · -- `q = 0 (j = 0)`: missing `e_3, e_4, e_5`; present `e_0, e_1, e_2`!
      -- Slopes at `t = 0`: `e_5 ↦ ((c₁+c₂) e_1 - c₂ e_2)/s` (slot 0), `ζ_2 = 0` (slot 1),
      -- `e_4 ↦ ((c₁+c₂) e_0 - c₁ e_2)/s` (slot 2), `e_3 ↦ ((c₁+c₂) e_0 - c₁ e_1)/s` (slot 3)!
      have hne1 : (C (c₁ + c₂) * X 1 + C (-c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (c₁ + c₂) (-c₂) 1 2 (by decide) (by
          by_cases h2 : c₂ ≠ 0
          · exact Or.inr (neg_ne_zero.mpr h2)
          · push Not at h2; exact Or.inl (by rw [h2, add_zero]; exact hc.resolve_right (by simp [h2])))
      have hne2 : (C (c₁ + c₂) * X 0 + C (-c₁) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (c₁ + c₂) (-c₁) 0 2 (by decide) (by
          by_cases h1 : c₁ ≠ 0
          · exact Or.inr (neg_ne_zero.mpr h1)
          · push Not at h1; exact Or.inl (by rw [h1, zero_add]; exact hc.resolve_left (by simp [h1])))
      have hne3 : (C (c₁ + c₂) * X 0 + C (-c₁) * X 1 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (c₁ + c₂) (-c₁) 0 1 (by decide) (by
          by_cases h1 : c₁ ≠ 0
          · exact Or.inr (neg_ne_zero.mpr h1)
          · push Not at h1; exact Or.inl (by rw [h1, zero_add]; exact hc.resolve_left (by simp [h1])))
      obtain ⟨x, hx1, hx2, hx3⟩ := hex_3lin _ _ _ hne1 hne2 hne3
      simp only [map_add, map_mul, eval_C, eval_X] at hx1 hx2 hx3
      obtain ⟨a₁, a₂, a₃, htb⟩ := hex_topB_slot 1
        (((c₁ + c₂) * x 1 - c₂ * x 2) / s) (((c₁ + c₂) * x 0 - c₁ * x 2) / s) (((c₁ + c₂) * x 0 - c₁ * x 1) / s)
        (div_ne_zero (fun h0 ↦ hx1 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx2 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx3 (by linear_combination h0)) hs)
      refine hscale_ne 0 (by decide) ![x 0, x 1, x 2, 0, 0, 0] ![0, 0, 0, a₃, a₂, a₁] ?_
        ![a₁ * (((c₁ + c₂) * x 1 - c₂ * x 2) / s), 0, a₂ * (((c₁ + c₂) * x 0 - c₁ * x 2) / s), a₃ * (((c₁ + c₂) * x 0 - c₁ * x 1) / s)]
        ![-c₁ * x 2 * x 1 / s, 0, -c₂ * x 2 * x 0 / s, -c₂ * x 1 * x 0 / s] ?_ htb
      · intro k
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.1
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
          (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
        refine ⟨?_, fun lam ↦ ?_⟩ <;> (unfold faceW2 starEtaC; rw [htab]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · intro lam r
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
          (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
        rcases hr with rfl | rfl | rfl | rfl
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, x 1, x 2, 0, 0, 0] : Fin 6 → K) i + lam * (![0, 0, 0, a₃, a₂, a₁] : Fin 6 → K) i) 0).2 1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s = _
          rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, x 1, x 2, 0, 0, 0] : Fin 6 → K) i + lam * (![0, 0, 0, a₃, a₂, a₁] : Fin 6 → K) i) 0).1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s = _
          rw [h]; simp [topBForm]
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, x 1, x 2, 0, 0, 0] : Fin 6 → K) i + lam * (![0, 0, 0, a₃, a₂, a₁] : Fin 6 → K) i) 0).2 2
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s = _
          rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, x 1, x 2, 0, 0, 0] : Fin 6 → K) i + lam * (![0, 0, 0, a₃, a₂, a₁] : Fin 6 → K) i) 0).2 3
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s = _
          rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
    · -- `q = 1 (j = 1)`: missing `e_1, e_2, e_5`; present `e_0, e_3, e_4`!
      have hne1 : (C (c₁ + c₂) * X 1 + C (-c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (c₁ + c₂) (-c₂) 1 2 (by decide) (by
          by_cases h2 : c₂ ≠ 0
          · exact Or.inr (neg_ne_zero.mpr h2)
          · push Not at h2; exact Or.inl (by rw [h2, add_zero]; exact hc.resolve_right (by simp [h2])))
      have hne2 : (C (-c₂) * X 0 + C (-c₁) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₂) (-c₁) 0 2 (by decide) (hc.elim (fun h ↦ Or.inr (neg_ne_zero.mpr h)) (fun h ↦ Or.inl (neg_ne_zero.mpr h)))
      have hne3 : (C (-c₂) * X 0 + C (-c₁) * X 1 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₂) (-c₁) 0 1 (by decide) (hc.elim (fun h ↦ Or.inr (neg_ne_zero.mpr h)) (fun h ↦ Or.inl (neg_ne_zero.mpr h)))
      obtain ⟨x, hx1, hx2, hx3⟩ := hex_3lin _ _ _ hne1 hne2 hne3
      simp only [map_add, map_mul, eval_C, eval_X] at hx1 hx2 hx3
      obtain ⟨a₁, a₂, a₃, htb⟩ := hex_topB_slot 1
        (((c₁ + c₂) * x 1 - c₂ * x 2) / s) ((-c₂ * x 0 - c₁ * x 2) / s) ((-c₂ * x 0 - c₁ * x 1) / s)
        (div_ne_zero (fun h0 ↦ hx1 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx2 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx3 (by linear_combination h0)) hs)
      refine hscale_ne 1 (by decide) ![x 0, 0, 0, x 1, x 2, 0] ![0, a₃, a₂, 0, 0, a₁] ?_
        ![a₁ * (((c₁ + c₂) * x 1 - c₂ * x 2) / s), 0, a₂ * ((-c₂ * x 0 - c₁ * x 2) / s), a₃ * ((-c₂ * x 0 - c₁ * x 1) / s)]
        ![-c₁ * x 2 * x 1 / s, 0, (c₁ + c₂) * x 2 * x 0 / s, (c₁ + c₂) * x 1 * x 0 / s] ?_ htb
      · intro k
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.1
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
          (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
        refine ⟨?_, fun lam ↦ ?_⟩ <;> (unfold faceW2 starEtaC; rw [htab]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · intro lam r
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
          (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
        rcases hr with rfl | rfl | rfl | rfl
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, 0, 0, x 1, x 2, 0] : Fin 6 → K) i + lam * (![0, a₃, a₂, 0, 0, a₁] : Fin 6 → K) i) 0).2 0
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 0 ((0 : Fin 5).succAbove a))) / s = _
          rw [show (0 : Fin 5) = (2 : Fin 5).succAbove 0 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, 0, 0, x 1, x 2, 0] : Fin 6 → K) i + lam * (![0, a₃, a₂, 0, 0, a₁] : Fin 6 → K) i) 0).1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s = _
          rw [h]; simp [topBForm]
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, 0, 0, x 1, x 2, 0] : Fin 6 → K) i + lam * (![0, a₃, a₂, 0, 0, a₁] : Fin 6 → K) i) 0).2 2
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s = _
          rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, 0, 0, x 1, x 2, 0] : Fin 6 → K) i + lam * (![0, a₃, a₂, 0, 0, a₁] : Fin 6 → K) i) 0).2 3
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s = _
          rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
    · -- `q = 2 (j = 3)`: missing `e_0, e_2, e_4`; present `e_1, e_3, e_5`!
      have hne1 : (C (-c₁) * X 1 + C (-c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₁) (-c₂) 1 2 (by decide) (hc.elim (fun h ↦ Or.inl (neg_ne_zero.mpr h)) (fun h ↦ Or.inr (neg_ne_zero.mpr h)))
      have hne2 : (C (-c₁) * X 0 + C (-c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₁) (-c₂) 0 2 (by decide) (hc.elim (fun h ↦ Or.inl (neg_ne_zero.mpr h)) (fun h ↦ Or.inr (neg_ne_zero.mpr h)))
      have hne3 : (C (-c₂) * X 0 + C (c₁ + c₂) * X 1 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₂) (c₁ + c₂) 0 1 (by decide) (by
          by_cases h2 : c₂ ≠ 0
          · exact Or.inl (neg_ne_zero.mpr h2)
          · push Not at h2; exact Or.inr (by rw [h2, add_zero]; exact hc.resolve_right (by simp [h2])))
      obtain ⟨x, hx1, hx2, hx3⟩ := hex_3lin _ _ _ hne1 hne2 hne3
      simp only [map_add, map_mul, eval_C, eval_X] at hx1 hx2 hx3
      obtain ⟨a₁, a₂, a₃, htb⟩ := hex_topB_slot 2
        ((-c₁ * x 1 - c₂ * x 2) / s) ((-c₁ * x 0 - c₂ * x 2) / s) ((-c₂ * x 0 + (c₁ + c₂) * x 1) / s)
        (div_ne_zero (fun h0 ↦ hx1 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx2 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx3 (by linear_combination h0)) hs)
      refine hscale_ne 3 (by decide) ![0, x 0, 0, x 1, 0, x 2] ![a₃, 0, a₂, 0, a₁, 0] ?_
        ![a₁ * ((-c₁ * x 1 - c₂ * x 2) / s), a₂ * ((-c₁ * x 0 - c₂ * x 2) / s), 0, a₃ * ((-c₂ * x 0 + (c₁ + c₂) * x 1) / s)]
        ![(c₁ + c₂) * x 2 * x 1 / s, (c₁ + c₂) * x 2 * x 0 / s, 0, -c₁ * x 1 * x 0 / s] ?_ htb
      · intro k
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.2.1
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
          (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
        refine ⟨?_, fun lam ↦ ?_⟩ <;> (unfold faceW2 starEtaC; rw [htab]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · intro lam r
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
          (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
        rcases hr with rfl | rfl | rfl | rfl
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, x 0, 0, x 1, 0, x 2] : Fin 6 → K) i + lam * (![a₃, 0, a₂, 0, a₁, 0] : Fin 6 → K) i) 0).2 0
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 0 ((0 : Fin 5).succAbove a))) / s = _
          rw [show (0 : Fin 5) = (2 : Fin 5).succAbove 0 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, x 0, 0, x 1, 0, x 2] : Fin 6 → K) i + lam * (![a₃, 0, a₂, 0, a₁, 0] : Fin 6 → K) i) 0).2 1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s = _
          rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, x 0, 0, x 1, 0, x 2] : Fin 6 → K) i + lam * (![a₃, 0, a₂, 0, a₁, 0] : Fin 6 → K) i) 0).1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s = _
          rw [h]; simp [topBForm]
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, x 0, 0, x 1, 0, x 2] : Fin 6 → K) i + lam * (![a₃, 0, a₂, 0, a₁, 0] : Fin 6 → K) i) 0).2 3
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s = _
          rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
    · -- `q = 3 (j = 4)`: missing `e_0, e_1, e_3`; present `e_2, e_4, e_5`!
      have hne1 : (C (-c₁) * X 1 + C (c₁ + c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₁) (c₁ + c₂) 1 2 (by decide) (by
          by_cases h1 : c₁ ≠ 0
          · exact Or.inl (neg_ne_zero.mpr h1)
          · push Not at h1; exact Or.inr (by rw [h1, zero_add]; exact hc.resolve_left (by simp [h1])))
      have hne2 : (C (-c₁) * X 0 + C (c₁ + c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₁) (c₁ + c₂) 0 2 (by decide) (by
          by_cases h1 : c₁ ≠ 0
          · exact Or.inl (neg_ne_zero.mpr h1)
          · push Not at h1; exact Or.inr (by rw [h1, zero_add]; exact hc.resolve_left (by simp [h1])))
      have hne3 : (C (-c₂) * X 0 + C (c₁ + c₂) * X 1 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₂) (c₁ + c₂) 0 1 (by decide) (by
          by_cases h2 : c₂ ≠ 0
          · exact Or.inl (neg_ne_zero.mpr h2)
          · push Not at h2; exact Or.inr (by rw [h2, add_zero]; exact hc.resolve_right (by simp [h2])))
      obtain ⟨x, hx1, hx2, hx3⟩ := hex_3lin _ _ _ hne1 hne2 hne3
      simp only [map_add, map_mul, eval_C, eval_X] at hx1 hx2 hx3
      obtain ⟨a₁, a₂, a₃, htb⟩ := hex_topB_slot 2
        ((-c₁ * x 1 + (c₁ + c₂) * x 2) / s) ((-c₁ * x 0 + (c₁ + c₂) * x 2) / s) ((-c₂ * x 0 + (c₁ + c₂) * x 1) / s)
        (div_ne_zero (fun h0 ↦ hx1 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx2 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx3 (by linear_combination h0)) hs)
      refine hscale_ne 4 (by decide) ![0, 0, x 0, 0, x 1, x 2] ![a₃, a₂, 0, a₁, 0, 0] ?_
        ![a₁ * ((-c₁ * x 1 + (c₁ + c₂) * x 2) / s), a₂ * ((-c₁ * x 0 + (c₁ + c₂) * x 2) / s), 0, a₃ * ((-c₂ * x 0 + (c₁ + c₂) * x 1) / s)]
        ![-c₂ * x 2 * x 1 / s, -c₂ * x 2 * x 0 / s, 0, -c₁ * x 1 * x 0 / s] ?_ htb
      · intro k
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.2.2
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
          (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
        refine ⟨?_, fun lam ↦ ?_⟩ <;> (unfold faceW2 starEtaC; rw [htab]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · intro lam r
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
          (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
        rcases hr with rfl | rfl | rfl | rfl
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, 0, x 0, 0, x 1, x 2] : Fin 6 → K) i + lam * (![a₃, a₂, 0, a₁, 0, 0] : Fin 6 → K) i) 0).2 0
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 0 ((0 : Fin 5).succAbove a))) / s = _
          rw [show (0 : Fin 5) = (2 : Fin 5).succAbove 0 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, 0, x 0, 0, x 1, x 2] : Fin 6 → K) i + lam * (![a₃, a₂, 0, a₁, 0, 0] : Fin 6 → K) i) 0).2 1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s = _
          rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, 0, x 0, 0, x 1, x 2] : Fin 6 → K) i + lam * (![a₃, a₂, 0, a₁, 0, 0] : Fin 6 → K) i) 0).1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s = _
          rw [h]; simp [topBForm]
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, 0, x 0, 0, x 1, x 2] : Fin 6 → K) i + lam * (![a₃, a₂, 0, a₁, 0, 0] : Fin 6 → K) i) 0).2 2
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s = _
          rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
  -- Discharge (H2) for `ic = 2`: `∃ e u, W_B(e, ζ^{(2)}(e, fun _ ↦ u)) ≠ 0`!
  have hH2 : ∃ (e : Fin 6 → K) (t₀ : Fin 4 → K), (∀ q : Fin 4, nullPlane c₁ c₂ q t₀) ∧
      topBForm c₁ c₂ t₀ = 0 ∧
      eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t₀ r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B ≠ 0 := by
    -- Pick `e` so `topBForm d₁ d₂ (L_0(e)/s, L_1(e)/s, L_2(e)/s, L_3(e)/s) ≠ 0` (at one of `e_5, e_4, e_2, e_3` basis vectors)!
    have hex_e : ∃ e : Fin 6 → K, topBForm d₁ d₂ (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r) / s) ≠ 0 := by
      have h5 : topBForm d₁ d₂ (fun r ↦ eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) / s) = c₁ ^ 2 * d₁ / s ^ 2 := by
        simp [topBForm, starLPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
      have h4 : topBForm d₁ d₂ (fun r ↦ eval (![0, 0, 0, 0, 1, 0] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) / s) = -(c₂ * d₂ * (c₁ + c₂)) / s ^ 2 := by
        simp [topBForm, starLPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
      have h2 : topBForm d₁ d₂ (fun r ↦ eval (![0, 0, 1, 0, 0, 0] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) / s) = -((c₁ + c₂) ^ 2 * (d₁ + d₂)) / s ^ 2 := by
        simp [topBForm, starLPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
      have h3 : topBForm d₁ d₂ (fun r ↦ eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) / s) = -(c₂ ^ 2 * (d₁ + d₂)) / s ^ 2 := by
        simp [topBForm, starLPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
      have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
      by_cases hc1 : c₁ = 0
      · have hc2 : c₂ ≠ 0 := hc.resolve_left (fun h ↦ h hc1)
        by_cases hd2 : d₂ = 0
        · have hd1 : d₁ ≠ 0 := hd.resolve_right (fun h ↦ h hd2)
          refine ⟨![0, 0, 0, 1, 0, 0], ?_⟩; rw [h3, hd2, add_zero]
          exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc2) hd1)) hs2
        · refine ⟨![0, 0, 0, 0, 1, 0], ?_⟩; rw [h4, hc1, zero_add]
          exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc2 hd2) hc2)) hs2
      · by_cases hd1 : d₁ ≠ 0
        · refine ⟨![0, 0, 0, 0, 0, 1], ?_⟩; rw [h5]
          exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hc1) hd1) hs2
        · push Not at hd1; have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
          by_cases hc12 : c₁ + c₂ ≠ 0
          · refine ⟨![0, 0, 1, 0, 0, 0], ?_⟩; rw [h2, hd1, zero_add]
            exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc12) hd2)) hs2
          · push Not at hc12
            have hc2 : c₂ ≠ 0 := fun h2' ↦ hc1 (by linear_combination hc12 - h2')
            refine ⟨![0, 0, 0, 1, 0, 0], ?_⟩; rw [h3, hd1, zero_add]
            exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc2) hd2)) hs2
    obtain ⟨e, he⟩ := hex_e
    obtain ⟨a₁, a₀, hquad⟩ := hWB_quad e (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r) / s)
      (fun r ↦ eval e (starCPolyC 2 c₁ c₂ r) / s)
    let p : Polynomial K := Polynomial.C (topBForm d₁ d₂ (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r) / s)) * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
    have hp_ne : p ≠ 0 := by
      intro h0
      have hc2 := congrArg (fun f : Polynomial K ↦ f.coeff 2) h0
      simp [p] at hc2
      exact he hc2
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset p.roots.toFinset
    refine ⟨e, fun _ ↦ u, fun q ↦ nullPlane_const c₁ c₂ u q, by simp [topBForm]; ring, ?_⟩
    have harg : (fun r : Fin 4 ↦ (eval e (starLPolyC 2 c₁ c₂ r) * u + eval e (starCPolyC 2 c₁ c₂ r)) / s) =
        fun r ↦ u * (eval e (starLPolyC 2 c₁ c₂ r) / s) + eval e (starCPolyC 2 c₁ c₂ r) / s := by
      funext r; ring
    rw [harg, hquad u]
    intro h0; apply hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    simp [p, h0]
  -- Apply `span_two_on_good_center` at `ic = 2`!
  obtain ⟨openE, hopenE_ne, hspan⟩ := span_two_on_good_center (Or.inr (Or.inl rfl)) hc hs hWB_ma hWR_ma hcross hH1 hH2
  -- Extract the exact `(a, b)` mixed `t`-difference relation on `openE` (now including `α * d_{ab}`!):
  have hmix_val (e : Fin 6 → K) (he : eval e openE ≠ 0) (α β : K)
      (hβ : ∀ t : Fin 4 → K,
        let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s
        eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t)
      (a b : Fin 4) (hab : a ≠ b) :
      (eval e (starLPolyC 2 c₁ c₂ a) / s) * (eval e (starLPolyC 2 c₁ c₂ b) / s) *
        (eval e (y2CoeffPoly a b W_R) - α * (topBForm d₁ d₂ (update (update 0 a 1) b 1) -
          topBForm d₁ d₂ (update 0 a 1) - topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0)) =
      β * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
        topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
    obtain ⟨hL_e, _⟩ := hspan e he
    -- First show `eval (vec23 e z) (∂_{y_a} ∂_{y_b} W_R)` is independent of `z` (equals `eval e (y2CoeffPoly a b W_R)`):
    have hconst (t₀ : Fin 4 → K) :
        (eval e (starLPolyC 2 c₁ c₂ a) / s) * (eval e (starLPolyC 2 c₁ c₂ b) / s) *
          (eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t₀ r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
            (pderiv (lagW3 a) (pderiv (lagW3 b) W_R)) -
            α * (topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
              topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0)) =
        β * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
          topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
      let C' : Fin 4 → K := fun r ↦ eval e (starLPolyC 2 c₁ c₂ r) * t₀ r + eval e (starCPolyC 2 c₁ c₂ r)
      have hR := mixed_diff_t_vec23 hWR_ma e (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r)) C' s a b hab
      have hB := mixed_diff_t_vec23 hWB_ma e (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r)) C' s a b hab
      rw [hWB_y2_const a b hab] at hB
      dsimp only [C'] at hR hB
      have hsh (F : MvPolynomial (Vertex 4) K) (t : Fin 4 → K) :
          eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r +
            (eval e (starLPolyC 2 c₁ c₂ r) * t₀ r + eval e (starCPolyC 2 c₁ c₂ r))) / s)) F =
          eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * (t r + t₀ r) + eval e (starCPolyC 2 c₁ c₂ r)) / s)) F := by
        congr 2; funext v; unfold vec23; split_ifs <;> try rfl
        ring
      rw [hsh, hsh, hsh, hsh] at hR hB
      have htb_shift :
          topBForm c₁ c₂ (fun r ↦ update (update (0 : Fin 4 → K) a 1) b 1 r + t₀ r) -
          topBForm c₁ c₂ (fun r ↦ update (0 : Fin 4 → K) a 1 r + t₀ r) -
          topBForm c₁ c₂ (fun r ↦ update (0 : Fin 4 → K) b 1 r + t₀ r) +
          topBForm c₁ c₂ (fun r ↦ (0 : Fin 4 → K) r + t₀ r) =
          topBForm c₁ c₂ (update (update (0 : Fin 4 → K) a 1) b 1) - topBForm c₁ c₂ (update (0 : Fin 4 → K) a 1) -
          topBForm c₁ c₂ (update (0 : Fin 4 → K) b 1) + topBForm c₁ c₂ (0 : Fin 4 → K) := by
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
          (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) a
        have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 :=
          (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) b
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hab | (simp [topBForm, update]; ring)
      have hsub : (eval e (starLPolyC 2 c₁ c₂ a) / s) * (eval e (starLPolyC 2 c₁ c₂ b) / s) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t₀ r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
            (pderiv (lagW3 a) (pderiv (lagW3 b) W_R)) -
          α * ((eval e (starLPolyC 2 c₁ c₂ a) / s) * (eval e (starLPolyC 2 c₁ c₂ b) / s) *
            (topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
              topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0)) =
          β * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
            topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
        rw [← hR, ← hB, hβ, hβ, hβ, hβ]; linear_combination β * htb_shift
      linear_combination hsub
    let tz : Fin 4 → K := fun r ↦ (-eval e (starCPolyC 2 c₁ c₂ r)) / eval e (starLPolyC 2 c₁ c₂ r)
    have hzz : (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * tz r + eval e (starCPolyC 2 c₁ c₂ r)) / s) = 0 := by
      funext r; dsimp only [tz]; rw [mul_div_cancel₀ _ (hL_e r)]; simp
    have h0 := hconst tz; rwa [hzz, ← eval_y2CoeffPoly] at h0
  -- Helper: prove `∃ Q_open : MvPolynomial (Fin 6) K, Q_open ≠ 0 ∧ ∀ e, eval e Q_open ≠ 0 → β = 0`!
  have hβ_zero_open : ∃ Q_open : MvPolynomial (Fin 6) K, Q_open ≠ 0 ∧
      ∀ e : Fin 6 → K, eval e Q_open ≠ 0 →
        eval e openE ≠ 0 ∧
        ∃ α : K, ∀ y : Fin 4 → K, eval (vec23 e y) W_R = α * eval (vec23 e y) W_B := by
    -- Helper: from `B0, R0` with `deg_k = 0` and `B0 * R_ab - d * R0 = 0` on `openE` → kill `β`!
    have hdeg_L01_5 (hc1 : c₁ ≠ 0) :
        (starLPolyC 2 c₁ c₂ 0 * starLPolyC 2 c₁ c₂ 1).degreeOf 5 = 2 ∧
        (starLPolyC 2 c₁ c₂ 2 * starLPolyC 2 c₁ c₂ 3).degreeOf 5 = 0 := by
      refine ⟨degreeOf_lin_mul_eq_two (neg_ne_zero.mpr hc1) (neg_ne_zero.mpr hc1) ?_ ?_ ?_ ?_,
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le 5 _ _).trans ?_)⟩
      · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
        refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
          (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
      · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
        refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
          (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
      · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X]
      · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X]
      · have h1 : (starLPolyC 2 c₁ c₂ 2).degreeOf 5 ≤ 0 := by
          unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
          refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
            (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
        have h2 : (starLPolyC 2 c₁ c₂ 3).degreeOf 5 ≤ 0 := by
          unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
          refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
            (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
        omega
    have hdeg_L02_4 (hc1 : c₁ = 0) (hc2 : c₂ ≠ 0) :
        (starLPolyC 2 c₁ c₂ 0 * starLPolyC 2 c₁ c₂ 2).degreeOf 4 = 2 ∧
        (starLPolyC 2 c₁ c₂ 1 * starLPolyC 2 c₁ c₂ 3).degreeOf 4 = 0 := by
      refine ⟨degreeOf_lin_mul_eq_two (α₁ := c₁ + c₂) (α₂ := -c₂) (by rw [hc1, zero_add]; exact hc2) (neg_ne_zero.mpr hc2) ?_ ?_ ?_ ?_,
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le 4 _ _).trans ?_)⟩
      · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
        refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
          (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
      · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
        refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
          (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
      · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X]
      · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X]
      · have h1 : (starLPolyC 2 c₁ c₂ 1).degreeOf 4 ≤ 0 := by
          unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
          refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
            (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
        have h2 : (starLPolyC 2 c₁ c₂ 3).degreeOf 4 ≤ 0 := by
          unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
          refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
            (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
        omega
    -- Helper: once `B0, R0 : MvPolynomial (Fin 6) K` satisfy `B0 ≠ 0`, `∀ e, eval e openE ≠ 0 → eval e R0 = α(e) * eval e B0`
    -- (for the `α` from `hspan`), `B0.degreeOf k = 0` (or `≤ 1` when `R0` is multiaffine and `B0 = C d`!),
    -- and `(B0 * y2CoeffPoly c d W_R - C d_val * R0).degreeOf k ≤ 1`, then `β = 0` on `openE * B0 ≠ 0`!
    have hkill_via_BR (B0 R0 openExtra : MvPolynomial (Fin 6) K) (hB0_ne : B0 ≠ 0) (hopenExtra_ne : openExtra ≠ 0)
        (a b c d' : Fin 4) (hab : a ≠ b) (hcd : c ≠ d') (k : Fin 6) (d_val c_val : K) (hc_val : c_val ≠ 0)
        (hd_ab : topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
          topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0 = d_val)
        (hd_cd : topBForm d₁ d₂ (update (update 0 c 1) d' 1) - topBForm d₁ d₂ (update 0 c 1) -
          topBForm d₁ d₂ (update 0 d' 1) + topBForm d₁ d₂ 0 = d_val)
        (hc_ab : topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
          topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0 = c_val)
        (hc_cd : topBForm c₁ c₂ (update (update 0 c 1) d' 1) - topBForm c₁ c₂ (update 0 c 1) -
          topBForm c₁ c₂ (update 0 d' 1) + topBForm c₁ c₂ 0 = c_val)
        (hP2 : (starLPolyC 2 c₁ c₂ a * starLPolyC 2 c₁ c₂ b).degreeOf k = 2)
        (hQ0 : (starLPolyC 2 c₁ c₂ c * starLPolyC 2 c₁ c₂ d').degreeOf k = 0)
        (hG1 : (B0 * y2CoeffPoly c d' W_R - C d_val * R0).degreeOf k ≤ 1)
        (hBR_rel : ∀ e : Fin 6 → K, eval e openE ≠ 0 → eval e openExtra ≠ 0 → ∀ α β : K,
          (∀ t : Fin 4 → K,
            let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s
            eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t) →
          eval e R0 = α * eval e B0) :
        ∃ Q_open : MvPolynomial (Fin 6) K, Q_open ≠ 0 ∧
          ∀ e : Fin 6 → K, eval e Q_open ≠ 0 →
            eval e openE ≠ 0 ∧
            ∃ α : K, ∀ y : Fin 4 → K, eval (vec23 e y) W_R = α * eval (vec23 e y) W_B := by
      have heq_poly : starLPolyC 2 c₁ c₂ a * starLPolyC 2 c₁ c₂ b * (B0 * y2CoeffPoly a b W_R - C d_val * R0) =
          starLPolyC 2 c₁ c₂ c * starLPolyC 2 c₁ c₂ d' * (B0 * y2CoeffPoly c d' W_R - C d_val * R0) := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hopenE_ne hopenExtra_ne) fun e he ↦ ?_)
        rw [map_mul] at he
        have hoe := left_ne_zero_of_mul he
        have hex := right_ne_zero_of_mul he
        obtain ⟨_, α, β, hβ⟩ := hspan e hoe
        have h1 := hmix_val e hoe α β hβ a b hab; rw [hd_ab, hc_ab] at h1
        have h2 := hmix_val e hoe α β hβ c d' hcd; rw [hd_cd, hc_cd] at h2
        have hrel := hBR_rel e hoe hex α β hβ
        have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
        simp only [map_sub, map_mul, eval_C, hrel]
        have hdiv : (eval e (starLPolyC 2 c₁ c₂ a) * eval e (starLPolyC 2 c₁ c₂ b) *
              (eval e B0 * eval e (y2CoeffPoly a b W_R) - d_val * (α * eval e B0)) -
            eval e (starLPolyC 2 c₁ c₂ c) * eval e (starLPolyC 2 c₁ c₂ d') *
              (eval e B0 * eval e (y2CoeffPoly c d' W_R) - d_val * (α * eval e B0))) / s ^ 2 = 0 := by
          have hsub := h1.trans h2.symm
          field_simp [hs] at hsub ⊢; linear_combination eval e B0 * hsub
        exact (div_eq_zero_iff.mp hdiv).resolve_right hs2
      have hF0 : B0 * y2CoeffPoly a b W_R - C d_val * R0 = 0 :=
        eq_zero_of_deg2_mul_eq_deg0_mul_le1 heq_poly hP2 hQ0 hG1
      refine ⟨openE * openExtra * B0, mul_ne_zero (mul_ne_zero hopenE_ne hopenExtra_ne) hB0_ne, fun e he ↦ ?_⟩
      rw [map_mul, map_mul] at he
      have hoe := left_ne_zero_of_mul (left_ne_zero_of_mul he)
      have hex := right_ne_zero_of_mul (left_ne_zero_of_mul he)
      have hB0e := right_ne_zero_of_mul he
      obtain ⟨hL_e, α, β, hβ⟩ := hspan e hoe
      have h1 := hmix_val e hoe α β hβ a b hab; rw [hd_ab, hc_ab] at h1
      have hrel := hBR_rel e hoe hex α β hβ
      have h0 := congrArg (eval e) hF0
      simp only [map_sub, map_mul, eval_C, map_zero, hrel] at h0
      have hdiff0 : eval e (y2CoeffPoly a b W_R) - α * d_val = 0 :=
        (mul_eq_zero.mp (by linear_combination h0 : eval e B0 * (eval e (y2CoeffPoly a b W_R) - α * d_val) = 0)).resolve_left hB0e
      rw [hdiff0, mul_zero] at h1
      have hβ0 : β = 0 := (mul_eq_zero.mp h1.symm).resolve_right hc_val
      refine ⟨hoe, α, fun y ↦ ?_⟩
      let ty : Fin 4 → K := fun r ↦ (s * y r - eval e (starCPolyC 2 c₁ c₂ r)) / eval e (starLPolyC 2 c₁ c₂ r)
      have hzy : (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * ty r + eval e (starCPolyC 2 c₁ c₂ r)) / s) = y := by
        funext r; dsimp only [ty]; rw [mul_div_cancel₀ _ (hL_e r)]; field_simp [hs]; ring
      have hy := hβ ty; dsimp only at hy; rwa [hzy, hβ0, zero_mul, add_zero] at hy
    -- Helper: 2nd difference on 2 slots `(a, b)` of `vec23 e_*` is nonzero when `topBForm` mixed coeff is nonzero!
    have hex_uv_23 (e_s : Fin 6 → K) (f : K → K → Fin 4 → K)
        (a b : Fin 4) (hab : a ≠ b) (sa sb : K) (hsa : sa ≠ 0) (hsb : sb ≠ 0)
        (hd_ab : topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
          topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0 ≠ 0)
        (hf_a : ∀ u v : K, f u v a = f 2 2 a + sa * (u - 2))
        (hf_b : ∀ u v : K, f u v b = f 2 2 b + sb * (v - 2))
        (hf_other : ∀ r : Fin 4, r ≠ a → r ≠ b → ∀ u v : K, f u v r = f 2 2 r) :
        ∃ u₀ v₀ : K, (u₀ = 2 ∨ u₀ = 3) ∧ (v₀ = 2 ∨ v₀ = 3) ∧ eval (vec23 e_s (f u₀ v₀)) W_B ≠ 0 := by
      have hdiff : eval (vec23 e_s (f 3 3)) W_B - eval (vec23 e_s (f 3 2)) W_B -
          eval (vec23 e_s (f 2 3)) W_B + eval (vec23 e_s (f 2 2)) W_B =
          sa * sb * (topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
            topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0) := by
        have hvec (u v : K) : vec23 e_s (f u v) =
            update (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (u - 2))) (lagW3 b) (f 2 2 b + sb * (v - 2)) := by
          funext w; unfold vec23
          by_cases hwb : w = lagW3 b
          · subst hwb; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw b), lagW3Idx_lagW3_kw, hf_b]
          · rw [update_of_ne hwb]
            by_cases hwa : w = lagW3 a
            · subst hwa; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw a), lagW3Idx_lagW3_kw, hf_a]
            · rw [update_of_ne hwa]
              by_cases h2 : Cube.weight w = 2
              · simp [h2]
              · rw [ite_eq_right h2, ite_eq_right h2]
                by_cases h3 : Cube.weight w = 3
                · rw [ite_eq_left h3, ite_eq_left h3]
                  have hne_a : lagW3Idx w ≠ a := fun h ↦ hwa (by rw [← lagW3_lagW3Idx_kw w h3, h])
                  have hne_b : lagW3Idx w ≠ b := fun h ↦ hwb (by rw [← lagW3_lagW3Idx_kw w h3, h])
                  exact hf_other (lagW3Idx w) hne_a hne_b u v
                · simp [h3]
        have hstep (u : K) : eval (vec23 e_s (f u 3)) W_B - eval (vec23 e_s (f u 2)) W_B =
            sb * eval (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (u - 2))) (pderiv (lagW3 b) W_B) := by
          have hl1 := eval_update_linear_kw (hWB_ma (lagW3 b))
            (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (u - 2))) (f 2 2 b + sb * (3 - 2))
          have hl0 := eval_update_linear_kw (hWB_ma (lagW3 b))
            (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (u - 2))) (f 2 2 b + sb * (2 - 2))
          rw [hvec u 3, hvec u 2, hl1, hl0]
          ring
        have htot : eval (vec23 e_s (f 3 3)) W_B - eval (vec23 e_s (f 3 2)) W_B -
            eval (vec23 e_s (f 2 3)) W_B + eval (vec23 e_s (f 2 2)) W_B =
            sb * (eval (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (3 - 2))) (pderiv (lagW3 b) W_B) -
              eval (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (2 - 2))) (pderiv (lagW3 b) W_B)) := by
          linear_combination hstep 3 - hstep 2
        have hma_b : (pderiv (lagW3 b) W_B).degreeOf (lagW3 a) ≤ 1 := by
          have := hWB_ma (lagW3 a)
          exact (pderiv_degreeOf_le_bt (lagW3 b) (lagW3 a) W_B).trans this
        have hla1 := eval_update_linear_kw hma_b (vec23 e_s (f 2 2)) (f 2 2 a + sa * (3 - 2))
        have hla0 := eval_update_linear_kw hma_b (vec23 e_s (f 2 2)) (f 2 2 a + sa * (2 - 2))
        rw [htot, hla1, hla0]
        rw [hWB_y2_const a b hab]; ring
      by_contra hall; push Not at hall
      have h33 := hall 3 3 (Or.inr rfl) (Or.inr rfl)
      have h32 := hall 3 2 (Or.inr rfl) (Or.inl rfl)
      have h23 := hall 2 3 (Or.inl rfl) (Or.inr rfl)
      have h22 := hall 2 2 (Or.inl rfl) (Or.inl rfl)
      rw [h33, h32, h23, h22] at hdiff
      exact mul_ne_zero (mul_ne_zero hsa hsb) hd_ab (by linear_combination -hdiff)
    -- Now split into 4 cases: `c₁ = 0`, `c₂ = 0`, `c₁ + c₂ = 0`, and nondegenerate (`c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ + c₂ ≠ 0`)!
    by_cases hc1 : c₁ = 0
    · have hc2 : c₂ ≠ 0 := hc.resolve_left (fun h ↦ h hc1)
      by_cases hd1 : d₁ ≠ 0
      · -- `α(e) = R_{01}(e) / d₁` directly!
        refine hkill_via_BR (C d₁) (y2CoeffPoly 0 1 W_R) 1 (by simp [hd1]) one_ne_zero 0 2 1 3 (by decide) (by decide) 4 d₂ c₂ hc2
          (by simp [topBForm, update]) (by simp [topBForm, update])
          (by simp [topBForm, update]) (by simp [topBForm, update])
          (hdeg_L02_4 hc1 hc2).1 (hdeg_L02_4 hc1 hc2).2 ?_ ?_
        · refine (degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)
          · exact (degreeOf_mul_le 4 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 1 3 hWR_ma 4)
          · exact (degreeOf_mul_le 4 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 0 1 hWR_ma 4)
        · intro e he _ α β hβ
          have hm := hmix_val e he α β hβ 0 1 (by decide)
          have hd_01 : topBForm d₁ d₂ (update (update 0 0 1) 1 1) - topBForm d₁ d₂ (update 0 0 1) -
              topBForm d₁ d₂ (update 0 1 1) + topBForm d₁ d₂ 0 = d₁ := by simp [topBForm, update]
          have hc_01 : topBForm c₁ c₂ (update (update 0 0 1) 1 1) - topBForm c₁ c₂ (update 0 0 1) -
              topBForm c₁ c₂ (update 0 1 1) + topBForm c₁ c₂ 0 = 0 := by simp [topBForm, update, hc1]
          rw [hd_01, hc_01, mul_zero, hc1] at hm
          have hL_ne : (eval e (starLPolyC 2 0 c₂ 0) / s) * (eval e (starLPolyC 2 0 c₂ 1) / s) ≠ 0 := by
            obtain ⟨hL_e, _⟩ := hspan e he
            rw [hc1] at hL_e; exact mul_ne_zero (div_ne_zero (hL_e 0) hs) (div_ne_zero (hL_e 1) hs)
          have h0 := (mul_eq_zero.mp hm).resolve_left hL_ne
          rw [eval_C]; linear_combination h0
      · push Not at hd1
        have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
        -- Pick `(u₀, v₀) ∈ {2, 3} × {2, 3}` with `W_B(e_*, z(e_*, ![u₀, u₀, 0, v₀])) ≠ 0` at `e_* = ![0, 0, 0, 1, 0, 0]`!
        obtain ⟨u₀, v₀, hu₀, hv₀, hB2_pt⟩ := hex_uv_23 ![0, 0, 0, 1, 0, 0]
          (fun u v r ↦ (eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) * (![u, u, 0, v] : Fin 4 → K) r +
            eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (starCPolyC 2 c₁ c₂ r)) / s)
          0 3 (by decide) (-c₂ / s) (-c₂ / s) (div_ne_zero (neg_ne_zero.mpr hc2) hs) (div_ne_zero (neg_ne_zero.mpr hc2) hs)
          (by simp [topBForm, update, hd1]; exact hd2)
          (fun u v ↦ by simp [starLPolyC, starCPolyC, hc1]; ring)
          (fun u v ↦ by simp [starLPolyC, starCPolyC, hc1]; ring)
          (fun r hr0 hr3 u v ↦ by
            have hr : r = 1 ∨ r = 2 := (show ∀ r' : Fin 4, r' ≠ 0 → r' ≠ 3 → r' = 1 ∨ r' = 2 by decide) r hr0 hr3
            rcases hr with rfl | rfl <;> simp [starLPolyC, starCPolyC, hc1])
        have hv₀_ne : v₀ ≠ 0 := by rcases hv₀ with rfl | rfl <;> norm_num
        -- Use `j = 0`, `t(e) = ![u₀, u₀, e 0, v₀]`: `U_0` has ZERO `e_4`, `B0 ≠ 0`, AND `B2_0 ≠ 0`!
        let subU0 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
          if Cube.weight v = 2 then
            match w2Idx4 v with
            | 0 => X 0 | 1 => C v₀ | 2 => X 0 | 3 => X 1 | 4 => X 2 | 5 => C u₀
          else if Cube.weight v = 3 then
            match lagW3Idx v with
            | 0 => C (-c₂ / s) * (X 1 - X 2) * (C u₀ - X 5)
            | 1 => 0
            | 2 => 0
            | 3 => C (c₂ / s) * (X 1 - X 3) * (C v₀ - X 0)
          else 0
        let subU2 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
          if Cube.weight v = 2 then X (w2Idx4 v)
          else if Cube.weight v = 3 then
            let r := lagW3Idx v
            let tr : MvPolynomial (Fin 6) K := match r with | 0 => C u₀ | 1 => C u₀ | 2 => X 0 | 3 => C v₀
            C (1 / s) * (starLPolyC 2 c₁ c₂ r * tr + starCPolyC 2 c₁ c₂ r)
          else 0
        let B0 := eval₂ C subU0 W_B
        let R0 := eval₂ C subU0 W_R
        let B2_0 := eval₂ C subU2 W_B
        have hsubU0_eval (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) :
            eval e (eval₂ C subU0 F) =
              eval (vec23 (faceW2 (starEtaC 2 e ![u₀, u₀, e 0, v₀]) 0)
                (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀]
                  (miss2Vert ((0 : Fin 5).succAbove r) (((0 : Fin 5).succAbove r).succAbove a))) / s)) F := by
          rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
          by_cases h2 : Cube.weight v = 2
          · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
            have htab := congrArg (fun f : Fin 6 → _ ↦ f (w2Idx4 v)) starIdxC_faceW2_ic2.1
            unfold faceW2 starEtaC; rw [htab]
            generalize w2Idx4 v = k
            have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
              (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
            rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          · rw [ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
              generalize lagW3Idx v = r
              have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
              rcases hr with rfl | rfl | rfl | rfl
              · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, u₀, e 0, v₀]).2 1
                change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀] (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s
                rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starLPolyC, starCPolyC, hc1]; field_simp [hs]; ring
              · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, u₀, e 0, v₀]).1
                change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀] (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s
                rw [h]; simp [topBForm, hc1]; ring
              · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, u₀, e 0, v₀]).2 2
                change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀] (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s
                rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starLPolyC, starCPolyC, hc1]; field_simp [hs]; ring
              · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, u₀, e 0, v₀]).2 3
                change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀] (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s
                rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starLPolyC, starCPolyC, hc1]; field_simp [hs]; ring
            · simp [subU0, h2, h3]
        have hsubU2_eval (e : Fin 6 → K) :
            eval e B2_0 = eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * (![u₀, u₀, e 0, v₀] : Fin 4 → K) r +
              eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B := by
          dsimp only [B2_0]; rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
          by_cases h2 : Cube.weight v = 2
          · simp [subU2, h2]
          · rw [ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3]; dsimp only [subU2]; rw [ite_eq_right h2, ite_eq_left h3]
              generalize lagW3Idx v = r
              have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
              rcases hr with rfl | rfl | rfl | rfl <;> (simp; ring)
            · simp [subU2, h2, h3]
        have hB2_ne : B2_0 ≠ 0 := by
          intro h0
          have hev := congrArg (eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K)) h0
          rw [map_zero, hsubU2_eval] at hev; exact hB2_pt hev
        have hsubU0_deg4 (F : MvPolynomial (Vertex 4) K) : (eval₂ C subU0 F).degreeOf 4 = 0 := by
          apply Nat.eq_zero_of_le_zero
          conv_lhs => rw [F.as_sum, eval₂_sum]
          refine (degreeOf_sum_le 4 _ _).trans (Finset.sup_le fun d _ ↦ ?_)
          rw [eval₂_monomial, Finsupp.prod]; refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add]
          refine (degreeOf_prod_le 4 _ _).trans ((Finset.sum_le_sum fun v _ ↦ show ((subU0 v) ^ d v).degreeOf 4 ≤ 0 from (degreeOf_pow_le 4 _ _).trans ?_).trans (by simp))
          suffices h0 : (subU0 v).degreeOf 4 = 0 by rw [h0, mul_zero]
          apply Nat.eq_zero_of_le_zero; dsimp only [subU0]
          split_ifs
          · generalize w2Idx4 v = k; fin_cases k <;> simp [degreeOf_X, degreeOf_C]
          · generalize lagW3Idx v = r
            fin_cases r
            · refine (degreeOf_mul_le 4 _ _).trans (le_of_eq (Nat.add_eq_zero_iff.mpr
                ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 4 _ _).trans ?_),
                 Nat.eq_zero_of_le_zero ((degreeOf_sub_le 4 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
              rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 4 _ _).trans (by simp [degreeOf_X])
            · simp
            · simp
            · refine (degreeOf_mul_le 4 _ _).trans (le_of_eq (Nat.add_eq_zero_iff.mpr
                ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 4 _ _).trans ?_),
                 Nat.eq_zero_of_le_zero ((degreeOf_sub_le 4 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
              rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 4 _ _).trans (by simp [degreeOf_X])
          · simp
        have hB0_ne : B0 ≠ 0 := by
          intro h0
          obtain ⟨a₁, a₀, hquad⟩ := hWB_quad ![0, v₀, 0, 0, 1, u₀] ![-c₂ / s, 0, 0, -c₂ * v₀ / s] ![c₂ * u₀ / s, 0, 0, 0]
          have hval (lam : K) : eval (![0, 0, 1, lam, 0, lam] : Fin 6 → K) B0 =
              topBForm d₁ d₂ ![-c₂ / s, 0, 0, -c₂ * v₀ / s] * lam ^ 2 + a₁ * lam + a₀ := by
            rw [← hquad lam]; dsimp only [B0]; rw [eval_eval₂_C_kw]
            congr 2; funext v; unfold vec23
            by_cases h2 : Cube.weight v = 2
            · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
              generalize w2Idx4 v = k; fin_cases k <;> simp
            · rw [ite_eq_right h2]
              by_cases h3 : Cube.weight v = 3
              · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
                generalize lagW3Idx v = r; fin_cases r <;> simp <;> ring
              · simp [subU0, h2, h3]
          let p : Polynomial K := Polynomial.C (topBForm d₁ d₂ ![-c₂ / s, 0, 0, -c₂ * v₀ / s]) * Polynomial.X ^ 2 +
            Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
          have hp0 : p = 0 := Polynomial.funext fun lam ↦ by
            have := congrArg (eval (![0, 0, 1, lam, 0, lam] : Fin 6 → K)) h0
            rw [map_zero, hval] at this; simpa [p] using this
          have hlead := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0
          simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
            Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
            add_zero] at hlead
          simp [-mul_eq_zero, -div_eq_zero_iff, topBForm, hd1] at hlead
          exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hd2 (pow_ne_zero 2 hc2)) hv₀_ne)) (pow_ne_zero 2 hs)
            (by field_simp [hs] at hlead ⊢; linear_combination -hlead)
        refine hkill_via_BR B0 R0 B2_0 hB0_ne hB2_ne 0 2 1 3 (by decide) (by decide) 4 d₂ c₂ hc2
          (by simp [topBForm, update]) (by simp [topBForm, update])
          (by simp [topBForm, update]) (by simp [topBForm, update])
          (hdeg_L02_4 hc1 hc2).1 (hdeg_L02_4 hc1 hc2).2 ?_ ?_
        · refine (degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)
          · exact (degreeOf_mul_le 4 _ _).trans (by rw [hsubU0_deg4 W_B, zero_add]; exact degreeOf_y2CoeffPoly_le_one 1 3 hWR_ma 4)
          · exact (degreeOf_mul_le 4 _ _).trans (by rw [degreeOf_C, hsubU0_deg4 W_R]; exact Nat.zero_le 1)
        · intro e _ hB2e α β hβ
          have hcr := hcross (starEtaC 2 e ![u₀, u₀, e 0, v₀]) (starEtaC_w3 2 e ![u₀, u₀, e 0, v₀]) 2 0
          dsimp only at hcr
          rw [faceW2_starEtaC_self] at hcr
          have hz2 : (fun q : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀]
              (miss2Vert ((2 : Fin 5).succAbove q) (((2 : Fin 5).succAbove q).succAbove a))) / s) =
              (fun q : Fin 4 ↦ (eval e (starLPolyC 2 c₁ c₂ q) * (![u₀, u₀, e 0, v₀] : Fin 4 → K) q + eval e (starCPolyC 2 c₁ c₂ q)) / s) := by
            funext q; rw [(star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, u₀, e 0, v₀]).2 q]
          rw [hz2, ← hsubU0_eval W_B e, ← hsubU0_eval W_R e] at hcr
          have htb0 : topBForm c₁ c₂ ![u₀, u₀, e 0, v₀] = 0 := by simp [topBForm, hc1]; ring
          have hU2_R := hβ ![u₀, u₀, e 0, v₀]; dsimp only at hU2_R; rw [htb0, mul_zero, add_zero] at hU2_R
          rw [hU2_R, ← hsubU2_eval e] at hcr
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hcr : eval e B2_0 * (eval e R0 - α * eval e B0) = 0)).resolve_left hB2e)
    · by_cases hc2 : c₂ = 0
      · -- `c₂ = 0, c₁ ≠ 0`:
        by_cases hd2 : d₂ ≠ 0
        · refine hkill_via_BR (C d₂) (y2CoeffPoly 0 2 W_R) 1 (by simp [hd2]) one_ne_zero 0 1 2 3 (by decide) (by decide) 5 d₁ c₁ hc1
            (by simp [topBForm, update]) (by simp [topBForm, update])
            (by simp [topBForm, update]) (by simp [topBForm, update])
            (hdeg_L01_5 hc1).1 (hdeg_L01_5 hc1).2 ?_ ?_
          · refine (degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)
            · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 2 3 hWR_ma 5)
            · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 0 2 hWR_ma 5)
          · intro e he _ α β hβ
            have hm := hmix_val e he α β hβ 0 2 (by decide)
            have hd_02 : topBForm d₁ d₂ (update (update 0 0 1) 2 1) - topBForm d₁ d₂ (update 0 0 1) -
                topBForm d₁ d₂ (update 0 2 1) + topBForm d₁ d₂ 0 = d₂ := by simp [topBForm, update]
            have hc_02 : topBForm c₁ c₂ (update (update 0 0 1) 2 1) - topBForm c₁ c₂ (update 0 0 1) -
                topBForm c₁ c₂ (update 0 2 1) + topBForm c₁ c₂ 0 = 0 := by simp [topBForm, update, hc2]
            rw [hd_02, hc_02, mul_zero, hc2] at hm
            have hL_ne : (eval e (starLPolyC 2 c₁ 0 0) / s) * (eval e (starLPolyC 2 c₁ 0 2) / s) ≠ 0 := by
              obtain ⟨hL_e, _⟩ := hspan e he
              rw [hc2] at hL_e; exact mul_ne_zero (div_ne_zero (hL_e 0) hs) (div_ne_zero (hL_e 2) hs)
            have h0 := (mul_eq_zero.mp hm).resolve_left hL_ne
            rw [eval_C]; linear_combination h0
        · push Not at hd2
          have hd1 : d₁ ≠ 0 := hd.resolve_right (by simp [hd2])
          -- Pick `(u₀, v₀) ∈ {2, 3} × {2, 3}` with `W_B(e_*, z(e_*, ![u₀, 1, u₀, v₀])) ≠ 0` at `e_* = ![0, 1, 0, 0, 0, 1]`!
          obtain ⟨u₀, v₀, _, _, hB2_pt⟩ := hex_uv_23 ![0, 1, 0, 0, 0, 1]
            (fun u v r ↦ (eval (![0, 1, 0, 0, 0, 1] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) * (![u, 1, u, v] : Fin 4 → K) r +
              eval (![0, 1, 0, 0, 0, 1] : Fin 6 → K) (starCPolyC 2 c₁ c₂ r)) / s)
            0 3 (by decide) (-c₁ / s) (c₁ / s) (div_ne_zero (neg_ne_zero.mpr hc1) hs) (div_ne_zero hc1 hs)
            (by simp [topBForm, update, hd2]; exact hd1)
            (fun u v ↦ by simp [starLPolyC, starCPolyC, hc2]; ring)
            (fun u v ↦ by simp [starLPolyC, starCPolyC, hc2]; ring)
            (fun r hr0 hr3 u v ↦ by
              have hr : r = 1 ∨ r = 2 := (show ∀ r' : Fin 4, r' ≠ 0 → r' ≠ 3 → r' = 1 ∨ r' = 2 by decide) r hr0 hr3
              rcases hr with rfl | rfl <;> simp [starLPolyC, starCPolyC, hc2])
          -- Use `j = 0`, `t(e) = ![u₀, e 1, u₀, v₀]`: `U_0` has ZERO `e_5`, `B0 ≠ 0`, AND `B2_0 ≠ 0`!
          let subU0 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
            if Cube.weight v = 2 then
              match w2Idx4 v with
              | 0 => X 0 | 1 => C v₀ | 2 => C u₀ | 3 => X 1 | 4 => X 2 | 5 => X 1
            else if Cube.weight v = 3 then
              match lagW3Idx v with
              | 0 => 0
              | 1 => 0
              | 2 => C (-c₁ / s) * (X 0 - X 2) * (C u₀ - X 4)
              | 3 => C (-c₁ / s) * (X 0 - X 1) * (C v₀ - X 3)
            else 0
          let subU2 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
            if Cube.weight v = 2 then X (w2Idx4 v)
            else if Cube.weight v = 3 then
              let r := lagW3Idx v
              let tr : MvPolynomial (Fin 6) K := match r with | 0 => C u₀ | 1 => X 1 | 2 => C u₀ | 3 => C v₀
              C (1 / s) * (starLPolyC 2 c₁ c₂ r * tr + starCPolyC 2 c₁ c₂ r)
            else 0
          let B0 := eval₂ C subU0 W_B
          let R0 := eval₂ C subU0 W_R
          let B2_0 := eval₂ C subU2 W_B
          have hsubU0_eval (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) :
              eval e (eval₂ C subU0 F) =
                eval (vec23 (faceW2 (starEtaC 2 e ![u₀, e 1, u₀, v₀]) 0)
                  (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀]
                    (miss2Vert ((0 : Fin 5).succAbove r) (((0 : Fin 5).succAbove r).succAbove a))) / s)) F := by
            rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
            by_cases h2 : Cube.weight v = 2
            · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
              have htab := congrArg (fun f : Fin 6 → _ ↦ f (w2Idx4 v)) starIdxC_faceW2_ic2.1
              unfold faceW2 starEtaC; rw [htab]
              generalize w2Idx4 v = k
              have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
                (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
            · rw [ite_eq_right h2]
              by_cases h3 : Cube.weight v = 3
              · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
                generalize lagW3Idx v = r
                have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                  (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
                rcases hr with rfl | rfl | rfl | rfl
                · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 1, u₀, v₀]).2 1
                  change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀] (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s
                  rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starLPolyC, starCPolyC, hc2]; field_simp [hs]; ring
                · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 1, u₀, v₀]).1
                  change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀] (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s
                  rw [h]; simp [topBForm, hc2]; ring
                · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 1, u₀, v₀]).2 2
                  change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀] (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s
                  rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starLPolyC, starCPolyC, hc2]; field_simp [hs]; ring
                · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 1, u₀, v₀]).2 3
                  change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀] (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s
                  rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starLPolyC, starCPolyC, hc2]; field_simp [hs]; ring
              · simp [subU0, h2, h3]
          have hsubU2_eval (e : Fin 6 → K) :
              eval e B2_0 = eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * (![u₀, e 1, u₀, v₀] : Fin 4 → K) r +
                eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B := by
            dsimp only [B2_0]; rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
            by_cases h2 : Cube.weight v = 2
            · simp [subU2, h2]
            · rw [ite_eq_right h2]
              by_cases h3 : Cube.weight v = 3
              · rw [ite_eq_left h3]; dsimp only [subU2]; rw [ite_eq_right h2, ite_eq_left h3]
                generalize lagW3Idx v = r
                have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                  (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
                rcases hr with rfl | rfl | rfl | rfl <;> (simp; ring)
              · simp [subU2, h2, h3]
          have hB2_ne : B2_0 ≠ 0 := by
            intro h0
            have hev := congrArg (eval (![0, 1, 0, 0, 0, 1] : Fin 6 → K)) h0
            rw [map_zero, hsubU2_eval] at hev; exact hB2_pt hev
          have hsubU0_deg5 (F : MvPolynomial (Vertex 4) K) : (eval₂ C subU0 F).degreeOf 5 = 0 := by
            apply Nat.eq_zero_of_le_zero
            conv_lhs => rw [F.as_sum, eval₂_sum]
            refine (degreeOf_sum_le 5 _ _).trans (Finset.sup_le fun d _ ↦ ?_)
            rw [eval₂_monomial, Finsupp.prod]; refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add]
            refine (degreeOf_prod_le 5 _ _).trans ((Finset.sum_le_sum fun v _ ↦ show ((subU0 v) ^ d v).degreeOf 5 ≤ 0 from (degreeOf_pow_le 5 _ _).trans ?_).trans (by simp))
            suffices h0 : (subU0 v).degreeOf 5 = 0 by rw [h0, mul_zero]
            apply Nat.eq_zero_of_le_zero; dsimp only [subU0]
            split_ifs
            · generalize w2Idx4 v = k; fin_cases k <;> simp [degreeOf_X, degreeOf_C]
            · generalize lagW3Idx v = r
              fin_cases r
              · simp
              · simp
              · refine (degreeOf_mul_le 5 _ _).trans (le_of_eq (Nat.add_eq_zero_iff.mpr
                  ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 5 _ _).trans ?_),
                   Nat.eq_zero_of_le_zero ((degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
                rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_X])
              · refine (degreeOf_mul_le 5 _ _).trans (le_of_eq (Nat.add_eq_zero_iff.mpr
                  ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 5 _ _).trans ?_),
                   Nat.eq_zero_of_le_zero ((degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
                rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_X])
            · simp
          have hB0_ne : B0 ≠ 0 := by
            intro h0
            obtain ⟨a₁, a₀, hquad⟩ := hWB_quad ![0, v₀, u₀, 1, 2, 1] ![0, 0, -2 * c₁ / s, -c₁ / s] ![0, 0, 2 * c₁ * u₀ / s, c₁ * v₀ / s]
            have hval (lam : K) : eval (![0, 1, 2, lam, lam, 0] : Fin 6 → K) B0 =
                topBForm d₁ d₂ ![0, 0, -2 * c₁ / s, -c₁ / s] * lam ^ 2 + a₁ * lam + a₀ := by
              rw [← hquad lam]; dsimp only [B0]; rw [eval_eval₂_C_kw]
              congr 2; funext v; unfold vec23
              by_cases h2 : Cube.weight v = 2
              · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
                generalize w2Idx4 v = k; fin_cases k <;> simp
              · rw [ite_eq_right h2]
                by_cases h3 : Cube.weight v = 3
                · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
                  generalize lagW3Idx v = r; fin_cases r <;> simp <;> ring
                · simp [subU0, h2, h3]
            let p : Polynomial K := Polynomial.C (topBForm d₁ d₂ ![0, 0, -2 * c₁ / s, -c₁ / s]) * Polynomial.X ^ 2 +
              Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
            have hp0 : p = 0 := Polynomial.funext fun lam ↦ by
              have := congrArg (eval (![0, 1, 2, lam, lam, 0] : Fin 6 → K)) h0
              rw [map_zero, hval] at this; simpa [p] using this
            have hlead := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0
            simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
              Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
              add_zero] at hlead
            simp [-mul_eq_zero, -div_eq_zero_iff, topBForm, hd2] at hlead
            exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hd1) (pow_ne_zero 2 hc1)) (pow_ne_zero 2 hs)
              (by field_simp [hs] at hlead ⊢; linear_combination hlead)
          refine hkill_via_BR B0 R0 B2_0 hB0_ne hB2_ne 0 1 2 3 (by decide) (by decide) 5 d₁ c₁ hc1
            (by simp [topBForm, update]) (by simp [topBForm, update])
            (by simp [topBForm, update]) (by simp [topBForm, update])
            (hdeg_L01_5 hc1).1 (hdeg_L01_5 hc1).2 ?_ ?_
          · refine (degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)
            · exact (degreeOf_mul_le 5 _ _).trans (by rw [hsubU0_deg5 W_B, zero_add]; exact degreeOf_y2CoeffPoly_le_one 2 3 hWR_ma 5)
            · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, hsubU0_deg5 W_R]; exact Nat.zero_le 1)
          · intro e _ hB2e α β hβ
            have hcr := hcross (starEtaC 2 e ![u₀, e 1, u₀, v₀]) (starEtaC_w3 2 e ![u₀, e 1, u₀, v₀]) 2 0
            dsimp only at hcr
            rw [faceW2_starEtaC_self] at hcr
            have hz2 : (fun q : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀]
                (miss2Vert ((2 : Fin 5).succAbove q) (((2 : Fin 5).succAbove q).succAbove a))) / s) =
                (fun q : Fin 4 ↦ (eval e (starLPolyC 2 c₁ c₂ q) * (![u₀, e 1, u₀, v₀] : Fin 4 → K) q + eval e (starCPolyC 2 c₁ c₂ q)) / s) := by
              funext q; rw [(star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 1, u₀, v₀]).2 q]
            rw [hz2, ← hsubU0_eval W_B e, ← hsubU0_eval W_R e] at hcr
            have htb0 : topBForm c₁ c₂ ![u₀, e 1, u₀, v₀] = 0 := by simp [topBForm, hc2]; ring
            have hU2_R := hβ ![u₀, e 1, u₀, v₀]; dsimp only at hU2_R; rw [htb0, mul_zero, add_zero] at hU2_R
            rw [hU2_R, ← hsubU2_eval e] at hcr
            exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hcr : eval e B2_0 * (eval e R0 - α * eval e B0) = 0)).resolve_left hB2e)
      · by_cases hc12 : c₁ + c₂ = 0
        · by_cases hd12 : d₁ + d₂ ≠ 0
          · refine hkill_via_BR (C (-(d₁ + d₂))) (y2CoeffPoly 0 3 W_R) 1 (by rw [ne_eq, MvPolynomial.C_eq_zero]; exact neg_ne_zero.mpr hd12) one_ne_zero
              0 1 2 3 (by decide) (by decide) 5 d₁ c₁ hc1
              (by simp [topBForm, update]) (by simp [topBForm, update])
              (by simp [topBForm, update]) (by simp [topBForm, update])
              (hdeg_L01_5 hc1).1 (hdeg_L01_5 hc1).2 ?_ ?_
            · refine (degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)
              · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 2 3 hWR_ma 5)
              · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 0 3 hWR_ma 5)
            · intro e he _ α β hβ
              have hm := hmix_val e he α β hβ 0 3 (by decide)
              have hc0 : topBForm c₁ c₂ (update (update 0 0 1) 3 1) - topBForm c₁ c₂ (update 0 0 1) -
                  topBForm c₁ c₂ (update 0 3 1) + topBForm c₁ c₂ 0 = 0 := by
                simp [topBForm, update]; linear_combination -hc12
              rw [hc0, mul_zero] at hm
              have hL_ne : (eval e (starLPolyC 2 c₁ c₂ 0) / s) * (eval e (starLPolyC 2 c₁ c₂ 3) / s) ≠ 0 := by
                obtain ⟨hL_e, _⟩ := hspan e he
                exact mul_ne_zero (div_ne_zero (hL_e 0) hs) (div_ne_zero (hL_e 3) hs)
              have h0 := (mul_eq_zero.mp hm).resolve_left hL_ne
              have hd0 : topBForm d₁ d₂ (update (update 0 0 1) 3 1) - topBForm d₁ d₂ (update 0 0 1) -
                  topBForm d₁ d₂ (update 0 3 1) + topBForm d₁ d₂ 0 = -(d₁ + d₂) := by
                simp [topBForm, update]
              rw [hd0] at h0; rw [eval_C]; linear_combination h0
          · push Not at hd12
            have hc2_eq : c₂ = -c₁ := by linear_combination hc12
            have hd2_eq : d₂ = -d₁ := by linear_combination hd12
            have hd1 : d₁ ≠ 0 := by
              intro h1; rw [h1, neg_zero] at hd2_eq; exact hd.elim (fun h ↦ h h1) (fun h ↦ h hd2_eq)
            -- Pick `(u₀, v₀) ∈ {2, 3} × {2, 3}` with `W_B(e_*, z(e_*, ![u₀, 0, v₀, u₀])) ≠ 0` at `e_* = ![0, 0, 0, 0, 1, 1]`!
            obtain ⟨u₀, v₀, hu₀, hv₀, hB2_pt⟩ := hex_uv_23 ![0, 0, 0, 0, 1, 1]
              (fun u v r ↦ (eval (![0, 0, 0, 0, 1, 1] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) * (![u, 0, v, u] : Fin 4 → K) r +
                eval (![0, 0, 0, 0, 1, 1] : Fin 6 → K) (starCPolyC 2 c₁ c₂ r)) / s)
              0 2 (by decide) (-c₁ / s) (c₁ / s) (div_ne_zero (neg_ne_zero.mpr hc1) hs) (div_ne_zero hc1 hs)
              (by simp [topBForm, update, hd2_eq]; exact hd1)
              (fun u v ↦ by simp [starLPolyC, starCPolyC, hc2_eq]; ring)
              (fun u v ↦ by simp [starLPolyC, starCPolyC, hc2_eq]; ring)
              (fun r hr0 hr2 u v ↦ by
                have hr : r = 1 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 0 → r' ≠ 2 → r' = 1 ∨ r' = 3 by decide) r hr0 hr2
                rcases hr with rfl | rfl <;> simp [starLPolyC, starCPolyC, hc2_eq])
            have hu₀_ne1 : u₀ - 1 ≠ 0 := by rcases hu₀ with rfl | rfl <;> norm_num
            have hv₀_ne1 : v₀ - 1 ≠ 0 := by rcases hv₀ with rfl | rfl <;> norm_num
            -- Use `j = 0`, `t(e) = ![u₀, e 2, v₀, u₀]`: `U_0` has ZERO `e_5`, `B0 ≠ 0`, AND `B2_0 ≠ 0`!
            let subU0 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
              if Cube.weight v = 2 then
                match w2Idx4 v with
                | 0 => X 0 | 1 => C u₀ | 2 => C v₀ | 3 => X 1 | 4 => X 2 | 5 => X 2
              else if Cube.weight v = 3 then
                match lagW3Idx v with
                | 0 => 0
                | 1 => 0
                | 2 => C (-c₁ / s) * (X 0 - X 4) * (C v₀ - X 2)
                | 3 => C (-c₁ / s) * (X 0 - X 3) * (C u₀ - X 1)
              else 0
            let subU2 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
              if Cube.weight v = 2 then X (w2Idx4 v)
              else if Cube.weight v = 3 then
                let r := lagW3Idx v
                let tr : MvPolynomial (Fin 6) K := match r with | 0 => C u₀ | 1 => X 2 | 2 => C v₀ | 3 => C u₀
                C (1 / s) * (starLPolyC 2 c₁ c₂ r * tr + starCPolyC 2 c₁ c₂ r)
              else 0
            let B0 := eval₂ C subU0 W_B
            let R0 := eval₂ C subU0 W_R
            let B2_0 := eval₂ C subU2 W_B
            have hsubU0_eval (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) :
                eval e (eval₂ C subU0 F) =
                  eval (vec23 (faceW2 (starEtaC 2 e ![u₀, e 2, v₀, u₀]) 0)
                    (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀]
                      (miss2Vert ((0 : Fin 5).succAbove r) (((0 : Fin 5).succAbove r).succAbove a))) / s)) F := by
              rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
              by_cases h2 : Cube.weight v = 2
              · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
                have htab := congrArg (fun f : Fin 6 → _ ↦ f (w2Idx4 v)) starIdxC_faceW2_ic2.1
                unfold faceW2 starEtaC; rw [htab]
                generalize w2Idx4 v = k
                have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
                  (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
                rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
              · rw [ite_eq_right h2]
                by_cases h3 : Cube.weight v = 3
                · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
                  generalize lagW3Idx v = r
                  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                    (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
                  rcases hr with rfl | rfl | rfl | rfl
                  · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 2, v₀, u₀]).2 1
                    change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀] (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s
                    rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starLPolyC, starCPolyC, hc2_eq]; field_simp [hs]; ring
                  · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 2, v₀, u₀]).1
                    change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀] (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s
                    rw [h]; simp [topBForm, hc2_eq]; ring
                  · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 2, v₀, u₀]).2 2
                    change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀] (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s
                    rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starLPolyC, starCPolyC, hc2_eq]; field_simp [hs]; ring
                  · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 2, v₀, u₀]).2 3
                    change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀] (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s
                    rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starLPolyC, starCPolyC, hc2_eq]; field_simp [hs]; ring
                · simp [subU0, h2, h3]
            have hsubU2_eval (e : Fin 6 → K) :
                eval e B2_0 = eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * (![u₀, e 2, v₀, u₀] : Fin 4 → K) r +
                  eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B := by
              dsimp only [B2_0]; rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
              by_cases h2 : Cube.weight v = 2
              · simp [subU2, h2]
              · rw [ite_eq_right h2]
                by_cases h3 : Cube.weight v = 3
                · rw [ite_eq_left h3]; dsimp only [subU2]; rw [ite_eq_right h2, ite_eq_left h3]
                  generalize lagW3Idx v = r
                  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                    (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
                  rcases hr with rfl | rfl | rfl | rfl <;> (simp; ring)
                · simp [subU2, h2, h3]
            have hB2_ne : B2_0 ≠ 0 := by
              intro h0
              have hev := congrArg (eval (![0, 0, 0, 0, 1, 1] : Fin 6 → K)) h0
              rw [map_zero, hsubU2_eval] at hev; exact hB2_pt hev
            have hsubU0_deg5 (F : MvPolynomial (Vertex 4) K) : (eval₂ C subU0 F).degreeOf 5 = 0 := by
              apply Nat.eq_zero_of_le_zero
              conv_lhs => rw [F.as_sum, eval₂_sum]
              refine (degreeOf_sum_le 5 _ _).trans (Finset.sup_le fun d _ ↦ ?_)
              rw [eval₂_monomial, Finsupp.prod]; refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add]
              refine (degreeOf_prod_le 5 _ _).trans ((Finset.sum_le_sum fun v _ ↦ show ((subU0 v) ^ d v).degreeOf 5 ≤ 0 from (degreeOf_pow_le 5 _ _).trans ?_).trans (by simp))
              suffices h0 : (subU0 v).degreeOf 5 = 0 by rw [h0, mul_zero]
              apply Nat.eq_zero_of_le_zero; dsimp only [subU0]
              split_ifs
              · generalize w2Idx4 v = k; fin_cases k <;> simp [degreeOf_X, degreeOf_C]
              · generalize lagW3Idx v = r
                fin_cases r
                · simp
                · simp
                · refine (degreeOf_mul_le 5 _ _).trans (le_of_eq (Nat.add_eq_zero_iff.mpr
                    ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 5 _ _).trans ?_),
                     Nat.eq_zero_of_le_zero ((degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
                  rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_X])
                · refine (degreeOf_mul_le 5 _ _).trans (le_of_eq (Nat.add_eq_zero_iff.mpr
                    ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 5 _ _).trans ?_),
                     Nat.eq_zero_of_le_zero ((degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
                  rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_X])
              · simp
            have hB0_ne : B0 ≠ 0 := by
              intro h0
              obtain ⟨a₁, a₀, hquad⟩ := hWB_quad ![0, u₀, v₀, 1, 1, 1] ![0, 0, c₁ * (v₀ - 1) / s, c₁ * (u₀ - 1) / s] 0
              have hval (lam : K) : eval (![0, 1, 1, lam, lam, 0] : Fin 6 → K) B0 =
                  topBForm d₁ d₂ ![0, 0, c₁ * (v₀ - 1) / s, c₁ * (u₀ - 1) / s] * lam ^ 2 + a₁ * lam + a₀ := by
                rw [← hquad lam]; dsimp only [B0]; rw [eval_eval₂_C_kw]
                congr 2; funext v; unfold vec23
                by_cases h2 : Cube.weight v = 2
                · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
                  generalize w2Idx4 v = k; fin_cases k <;> simp
                · rw [ite_eq_right h2]
                  by_cases h3 : Cube.weight v = 3
                  · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
                    generalize lagW3Idx v = r; fin_cases r <;> simp <;> ring
                  · simp [subU0, h2, h3]
              let p : Polynomial K := Polynomial.C (topBForm d₁ d₂ ![0, 0, c₁ * (v₀ - 1) / s, c₁ * (u₀ - 1) / s]) * Polynomial.X ^ 2 +
                Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
              have hp0 : p = 0 := Polynomial.funext fun lam ↦ by
                have := congrArg (eval (![0, 1, 1, lam, lam, 0] : Fin 6 → K)) h0
                rw [map_zero, hval] at this; simpa [p] using this
              have hlead := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0
              simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
                Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                add_zero] at hlead
              simp [-mul_eq_zero, -div_eq_zero_iff, topBForm, hd2_eq] at hlead
              exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 (pow_ne_zero 2 hc1)) hv₀_ne1) hu₀_ne1) (pow_ne_zero 2 hs)
                (by field_simp [hs] at hlead ⊢; linear_combination hlead)
            refine hkill_via_BR B0 R0 B2_0 hB0_ne hB2_ne 0 1 2 3 (by decide) (by decide) 5 d₁ c₁ hc1
              (by simp [topBForm, update]) (by simp [topBForm, update])
              (by simp [topBForm, update]) (by simp [topBForm, update])
              (hdeg_L01_5 hc1).1 (hdeg_L01_5 hc1).2 ?_ ?_
            · refine (degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)
              · exact (degreeOf_mul_le 5 _ _).trans (by rw [hsubU0_deg5 W_B, zero_add]; exact degreeOf_y2CoeffPoly_le_one 2 3 hWR_ma 5)
              · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, hsubU0_deg5 W_R]; exact Nat.zero_le 1)
            · intro e _ hB2e α β hβ
              have hcr := hcross (starEtaC 2 e ![u₀, e 2, v₀, u₀]) (starEtaC_w3 2 e ![u₀, e 2, v₀, u₀]) 2 0
              dsimp only at hcr
              rw [faceW2_starEtaC_self] at hcr
              have hz2 : (fun q : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀]
                  (miss2Vert ((2 : Fin 5).succAbove q) (((2 : Fin 5).succAbove q).succAbove a))) / s) =
                  (fun q : Fin 4 ↦ (eval e (starLPolyC 2 c₁ c₂ q) * (![u₀, e 2, v₀, u₀] : Fin 4 → K) q + eval e (starCPolyC 2 c₁ c₂ q)) / s) := by
                funext q; rw [(star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 2, v₀, u₀]).2 q]
              rw [hz2, ← hsubU0_eval W_B e, ← hsubU0_eval W_R e] at hcr
              have htb0 : topBForm c₁ c₂ ![u₀, e 2, v₀, u₀] = 0 := by simp [topBForm, hc2_eq]; ring
              have hU2_R := hβ ![u₀, e 2, v₀, u₀]; dsimp only at hU2_R; rw [htb0, mul_zero, add_zero] at hU2_R
              rw [hU2_R, ← hsubU2_eval e] at hcr
              exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hcr : eval e B2_0 * (eval e R0 - α * eval e B0) = 0)).resolve_left hB2e)
        · -- Nondegenerate case (`c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ + c₂ ≠ 0`): `β = 0` in 10 lines!
          -- Wait: if `β ≠ 0`, then on `nullPlane 0`, `∂_0 h_e * topBForm c₁ c₂ t = 0`!
          -- Since `topBForm c₁ c₂ ![0, c₂, -c₁, 0] = c₁ c₂ (c₁ + c₂) ≠ 0`, `∂_q h_e = 0` on `nullPlane q` for all `q`,
          -- so `nullPlane_span_two` (with `h := 1`) forces `h_e = C γ + C δ * topBFormPoly c₁ c₂`,
          -- hence `d₁ (L_0 L_1 - L_2 L_3) = d₂ (L_0 L_2 - L_1 L_3) = (d₁ + d₂)(L_0 L_3 - L_1 L_2) = 0`!
          let diffL : MvPolynomial (Fin 6) K :=
            if d₁ ≠ 0 then starLPolyC 2 c₁ c₂ 0 * starLPolyC 2 c₁ c₂ 1 - starLPolyC 2 c₁ c₂ 2 * starLPolyC 2 c₁ c₂ 3
            else starLPolyC 2 c₁ c₂ 0 * starLPolyC 2 c₁ c₂ 2 - starLPolyC 2 c₁ c₂ 1 * starLPolyC 2 c₁ c₂ 3
          have hdiffL_ne : diffL ≠ 0 := by
            dsimp only [diffL]; split_ifs with hd1
            · intro h0
              have hev := congrArg (eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K)) h0
              simp [starLPolyC, show (2 : Fin 5) ≠ 0 by decide] at hev
              exact hc1 hev
            · intro h0
              have hev := congrArg (eval (![0, 0, 0, 0, 1, 0] : Fin 6 → K)) h0
              simp [-mul_eq_zero, -neg_eq_zero, starLPolyC, show (2 : Fin 5) ≠ 0 by decide] at hev
              have hprod : (c₁ + c₂) * c₂ = 0 := by linear_combination -hev
              exact (mul_eq_zero.mp hprod).elim hc12 hc2
          refine ⟨openE * diffL, mul_ne_zero hopenE_ne hdiffL_ne, fun e he ↦ ?_⟩
          rw [map_mul] at he
          have hoe := left_ne_zero_of_mul he
          have hde := right_ne_zero_of_mul he
          obtain ⟨hL_e, α, β, hβ⟩ := hspan e hoe
          have hβ0 : β = 0 := by
            by_contra hβ_ne
            -- Build `h_e : MvPolynomial (Fin 4) K` and show `∀ q t, nullPlane q t → eval t (pderiv q h_e) = 0`!
            let h_e : MvPolynomial (Fin 4) K :=
              eval₂ C (fun v ↦
                if Cube.weight v = 2 then C (e (w2Idx4 v))
                else if Cube.weight v = 3 then
                  C (eval e (starLPolyC 2 c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
                    C (eval e (starCPolyC 2 c₁ c₂ (lagW3Idx v)) / s)
                else 0) W_B
            have hh_eval (t : Fin 4 → K) :
                eval t h_e = eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B := by
              dsimp only [h_e]; rw [eval_eval₂_C_kw]
              congr 2; funext v; unfold vec23
              by_cases h2 : Cube.weight v = 2
              · simp [h2]
              · rw [ite_eq_right h2, ite_eq_right h2]
                by_cases h3 : Cube.weight v = 3
                · rw [ite_eq_left h3, ite_eq_left h3]; simp; ring
                · simp [h3]
            have hh_ma (q : Fin 4) : h_e.degreeOf q ≤ 1 := by
              dsimp only [h_e]
              conv_lhs => rw [W_B.as_sum, eval₂_sum]
              refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun d hd ↦ ?_)
              rw [eval₂_monomial]; refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
              refine (degreeOf_prod_le q _ _).trans ?_
              have hterm : ∀ v ∈ d.support,
                  ((if Cube.weight v = 2 then C (e (w2Idx4 v))
                    else if Cube.weight v = 3 then
                      C (eval e (starLPolyC 2 c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
                        C (eval e (starCPolyC 2 c₁ c₂ (lagW3Idx v)) / s)
                    else (0 : MvPolynomial (Fin 4) K)) ^ d v).degreeOf q ≤
                  if v = lagW3 q then d v else 0 := fun v _ ↦ by
                refine (degreeOf_pow_le q _ _).trans ?_
                by_cases h2 : Cube.weight v = 2
                · simp [h2]
                · rw [ite_eq_right h2]
                  by_cases h3 : Cube.weight v = 3
                  · rw [ite_eq_left h3]
                    have h1 : (C (eval e (starLPolyC 2 c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
                        C (eval e (starCPolyC 2 c₁ c₂ (lagW3Idx v)) / s) : MvPolynomial (Fin 4) K).degreeOf q ≤
                        if v = lagW3 q then 1 else 0 := by
                      refine (degreeOf_add_le q _ _).trans (max_le ?_ (by simp))
                      refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]
                      by_cases hvq : v = lagW3 q
                      · subst hvq; rw [lagW3Idx_lagW3_kw]; simp
                      · have hne : lagW3Idx v ≠ q := fun h ↦ hvq (by rw [← lagW3_lagW3Idx_kw v h3, h])
                        simp [hvq, Ne.symm hne]
                    calc d v * _ ≤ d v * (if v = lagW3 q then 1 else 0) := Nat.mul_le_mul_left _ h1
                      _ = if v = lagW3 q then d v else 0 := by split_ifs <;> simp
                  · simp [h3]
              refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_ite_eq']
              split_ifs with hv
              · exact (monomial_le_degreeOf (lagW3 q) hd).trans (hWB_ma (lagW3 q))
              · exact Nat.zero_le _
            have hpd_he_null (q : Fin 4) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t) :
                eval t (pderiv q h_e) * topBForm c₁ c₂ t = 0 := by
              have hwr := nullPlane_wronskian_of_cross (Or.inr (Or.inl rfl)) hc hs hWB_ma hWR_ma hcross q (hH1 q) e t ht
              dsimp only at hwr
              -- Rewrite `eval t (pderiv q h_e) = (L_q/s) * eval (vec23 e z) (∂_{y_q} W_B)` and
              -- `eval t (pderiv q g_e) = α * eval t (pderiv q h_e) + 0` (since `∂_q topBForm = 0` on `nullPlane q`)!
              have hpderiv_diff (F : MvPolynomial (Vertex 4) K) (hF_ma : IsMultiAffine F) :
                  eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * update t q 1 r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) F -
                  eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * update t q 0 r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) F =
                  (eval e (starLPolyC 2 c₁ c₂ q) / s) *
                    eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
                      (pderiv (lagW3 q) F) := by
                have hu (v : K) : vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * update t q v r + eval e (starCPolyC 2 c₁ c₂ r)) / s) =
                    update (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
                      (lagW3 q) ((eval e (starLPolyC 2 c₁ c₂ q) * v + eval e (starCPolyC 2 c₁ c₂ q)) / s) := by
                  funext w; unfold vec23
                  by_cases hw : w = lagW3 q
                  · subst hw; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw q),
                      lagW3Idx_lagW3_kw]; dsimp only; rw [update_self]
                  · rw [update_of_ne hw]
                    by_cases h2 : Cube.weight w = 2
                    · simp [h2]
                    · rw [ite_eq_right h2, ite_eq_right h2]
                      by_cases h3 : Cube.weight w = 3
                      · rw [ite_eq_left h3, ite_eq_left h3]
                        have hne : lagW3Idx w ≠ q := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3, h])
                        dsimp only; rw [update_of_ne hne]
                      · simp [h3]
                have hl1 := eval_update_linear_kw (hF_ma (lagW3 q))
                  (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
                  ((eval e (starLPolyC 2 c₁ c₂ q) * 1 + eval e (starCPolyC 2 c₁ c₂ q)) / s)
                have hl0 := eval_update_linear_kw (hF_ma (lagW3 q))
                  (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
                  ((eval e (starLPolyC 2 c₁ c₂ q) * 0 + eval e (starCPolyC 2 c₁ c₂ q)) / s)
                rw [hu 1, hu 0, hl1, hl0]; ring
              have hpd_R := hpderiv_diff W_R hWR_ma
              have hpd_B := hpderiv_diff W_B hWB_ma
              rw [hβ, hβ, topBForm_update_eq_of_nullPlane c₁ c₂ q t 1 ht,
                topBForm_update_eq_of_nullPlane c₁ c₂ q t 0 ht] at hpd_R
              have hpd_eq : eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) (pderiv (lagW3 q) W_R) =
                  α * eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) (pderiv (lagW3 q) W_B) := by
                have hmul : (eval e (starLPolyC 2 c₁ c₂ q) / s) *
                    (eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) (pderiv (lagW3 q) W_R) -
                      α * eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) (pderiv (lagW3 q) W_B)) = 0 := by
                  linear_combination α * hpd_B - hpd_R
                exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (div_ne_zero (hL_e q) hs))
              rw [hβ t, hpd_eq] at hwr
              have h1 := eval_update_linear_kw (hh_ma q) t 1
              have hpd_he : eval t (pderiv q h_e) =
                  (eval e (starLPolyC 2 c₁ c₂ q) / s) *
                    eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) (pderiv (lagW3 q) W_B) := by
                have hd' : eval t (pderiv q h_e) = eval (update t q 1) h_e - eval (update t q 0) h_e := by
                  linear_combination -h1
                rw [hd', hh_eval, hh_eval]; exact hpd_B
              have hmul : β * (eval t (pderiv q h_e) * topBForm c₁ c₂ t) = 0 := by
                rw [hpd_he]; linear_combination (eval e (starLPolyC 2 c₁ c₂ q) / s) * hwr
              exact (mul_eq_zero.mp hmul).resolve_left hβ_ne
            -- Cancel `topBForm c₁ c₂ t ≠ 0` on `nullPlane c₁ c₂ q`!
            have hpd_he_zero (q : Fin 4) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t) :
                eval t (pderiv q h_e) = 0 := by
              -- Pick explicit `t_* ∈ nullPlane q` with `topBForm c₁ c₂ t_* ≠ 0`, and restrict to line `u ↦ t + u • t_*`?
              -- Even simpler: along `u ↦ u • t + (1 - u) • t_*` (`∈ nullPlane q`), `topBForm` is a nonzero quadratic in `u`!
              have hex_tstar : ∃ ts : Fin 4 → K, nullPlane c₁ c₂ q ts ∧ topBForm c₁ c₂ ts ≠ 0 := by
                have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
                  (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
                rcases hq with rfl | rfl | rfl | rfl
                · refine ⟨![0, c₂, -c₁, 0], by simp [nullPlane]; ring, ?_⟩
                  intro h0; simp [-mul_eq_zero, -neg_eq_zero, topBForm] at h0
                  exact mul_ne_zero (mul_ne_zero hc1 hc2) hc12 (by linear_combination h0)
                · refine ⟨![c₁ + c₂, 0, c₁, 0], by simp [nullPlane]; ring, ?_⟩
                  intro h0; simp [-mul_eq_zero, -neg_eq_zero, topBForm] at h0
                  exact mul_ne_zero (mul_ne_zero hc1 hc2) hc12 (by linear_combination h0)
                · refine ⟨![c₁ + c₂, c₂, 0, 0], by simp [nullPlane]; ring, ?_⟩
                  intro h0; simp [-mul_eq_zero, -neg_eq_zero, topBForm] at h0
                  exact mul_ne_zero (mul_ne_zero hc1 hc2) hc12 (by linear_combination h0)
                · refine ⟨![0, c₁, -c₂, 0], by simp [nullPlane]; ring, ?_⟩
                  intro h0; simp [-mul_eq_zero, -neg_eq_zero, topBForm] at h0
                  exact mul_ne_zero (mul_ne_zero hc1 hc2) hc12 (by linear_combination h0)
              obtain ⟨ts, hts_null, hts_tb⟩ := hex_tstar
              let pf : Polynomial K := eval₂ Polynomial.C (fun i ↦ Polynomial.C (t i) + Polynomial.C (ts i) * Polynomial.X) (pderiv q h_e)
              let ptb : Polynomial K := eval₂ Polynomial.C (fun i ↦ Polynomial.C (t i) + Polynomial.C (ts i) * Polynomial.X) (topBFormPoly c₁ c₂)
              have hpf_eval (u : K) : pf.eval u = eval (fun i ↦ t i + u * ts i) (pderiv q h_e) := by
                dsimp only [pf]
                induction (pderiv q h_e) using MvPolynomial.induction_on with
                | C a => simp
                | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
                | mul_X a i ih => simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, ih]; ring
              have hptb_eval (u : K) : ptb.eval u = topBForm c₁ c₂ (fun i ↦ t i + u * ts i) := by
                rw [← eval_topBFormPoly]; dsimp only [ptb]
                induction (topBFormPoly c₁ c₂) using MvPolynomial.induction_on with
                | C a => simp
                | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
                | mul_X a i ih => simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, ih]; ring
              have hprod0 : pf * ptb = 0 := Polynomial.funext fun u ↦ by
                rw [Polynomial.eval_mul, Polynomial.eval_zero, hpf_eval, hptb_eval]
                have hnu : nullPlane c₁ c₂ q (fun i ↦ t i + u * ts i) := by
                  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
                    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
                  rcases hq with rfl | rfl | rfl | rfl <;>
                    (dsimp only [nullPlane] at ht hts_null ⊢; linear_combination ht + u * hts_null)
                exact hpd_he_null q _ hnu
              have hptb_ne : ptb ≠ 0 := by
                intro h0
                -- Leading `u²` coeff of `ptb` is `topBForm c₁ c₂ ts ≠ 0`!
                have heq : ptb = Polynomial.C (topBForm c₁ c₂ ts) * Polynomial.X ^ 2 +
                    Polynomial.C (topBForm c₁ c₂ (fun i ↦ t i + ts i) - topBForm c₁ c₂ t - topBForm c₁ c₂ ts) * Polynomial.X +
                    Polynomial.C (topBForm c₁ c₂ t) := by
                  refine Polynomial.funext fun u ↦ ?_
                  rw [hptb_eval]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                    Polynomial.eval_pow, Polynomial.eval_X, topBForm]; ring
                rw [heq] at h0
                have hc2' := congrArg (fun f : Polynomial K ↦ f.coeff 2) h0
                simp at hc2'
                exact hts_tb hc2'
              have hpf0 : pf = 0 := (mul_eq_zero.mp hprod0).resolve_right hptb_ne
              have he0 := congrArg (fun f : Polynomial K ↦ f.eval 0) hpf0
              rw [hpf_eval, Polynomial.eval_zero] at he0
              have hfun : (fun i ↦ t i + 0 * ts i) = t := by funext i; simp
              rwa [hfun] at he0
            -- Apply `nullPlane_span_two` to `(h := 1, g := h_e)`!
            obtain ⟨γ, δ, hhe_eq⟩ := nullPlane_span_two (h := 1) hc (fun q ↦ by simp) hh_ma
              (fun q ↦ nullPlane_const c₁ c₂ 0 q) (by simp [topBForm]) (by simp)
              (fun q t ht ↦ by simp [hpd_he_zero q t ht])
            -- Take mixed second diffs of `h_e = C γ + C δ * topBFormPoly c₁ c₂`!
            have hmd_he (a b : Fin 4) (hab : a ≠ b) :
                (eval e (starLPolyC 2 c₁ c₂ a) / s) * (eval e (starLPolyC 2 c₁ c₂ b) / s) *
                  (topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
                    topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0) =
                δ * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
                  topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
              have hB := mixed_diff_t_vec23 hWB_ma e (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r))
                (fun r ↦ eval e (starCPolyC 2 c₁ c₂ r)) s a b hab
              rw [hWB_y2_const a b hab] at hB
              rw [← hB]
              have hev (t : Fin 4 → K) : eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B =
                  γ + δ * topBForm c₁ c₂ t := by
                rw [← hh_eval, hhe_eq]; simp [eval_topBFormPoly]
              dsimp only; rw [hev, hev, hev, hev]; ring
            dsimp only [diffL] at hde; split_ifs at hde with hd1
            · have h01 := hmd_he 0 1 (by decide)
              have h23 := hmd_he 2 3 (by decide)
              have hd01 : topBForm d₁ d₂ (update (update 0 0 1) 1 1) - topBForm d₁ d₂ (update 0 0 1) -
                  topBForm d₁ d₂ (update 0 1 1) + topBForm d₁ d₂ 0 = d₁ := by simp [topBForm, update]
              have hd23 : topBForm d₁ d₂ (update (update 0 2 1) 3 1) - topBForm d₁ d₂ (update 0 2 1) -
                  topBForm d₁ d₂ (update 0 3 1) + topBForm d₁ d₂ 0 = d₁ := by simp [topBForm, update]
              have hc01 : topBForm c₁ c₂ (update (update 0 0 1) 1 1) - topBForm c₁ c₂ (update 0 0 1) -
                  topBForm c₁ c₂ (update 0 1 1) + topBForm c₁ c₂ 0 = c₁ := by simp [topBForm, update]
              have hc23 : topBForm c₁ c₂ (update (update 0 2 1) 3 1) - topBForm c₁ c₂ (update 0 2 1) -
                  topBForm c₁ c₂ (update 0 3 1) + topBForm c₁ c₂ 0 = c₁ := by simp [topBForm, update]
              rw [hd01, hc01] at h01; rw [hd23, hc23] at h23
              rw [map_sub, map_mul, map_mul] at hde
              have hmul : (d₁ / s ^ 2) * (eval e (starLPolyC 2 c₁ c₂ 0) * eval e (starLPolyC 2 c₁ c₂ 1) -
                  eval e (starLPolyC 2 c₁ c₂ 2) * eval e (starLPolyC 2 c₁ c₂ 3)) = 0 := by
                have hsub := h01.trans h23.symm
                field_simp [hs] at hsub ⊢; linear_combination d₁ * hsub
              exact hde ((mul_eq_zero.mp hmul).resolve_left (div_ne_zero hd1 (pow_ne_zero 2 hs)))
            · push Not at hd1
              have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
              have h02 := hmd_he 0 2 (by decide)
              have h13 := hmd_he 1 3 (by decide)
              have hd02 : topBForm d₁ d₂ (update (update 0 0 1) 2 1) - topBForm d₁ d₂ (update 0 0 1) -
                  topBForm d₁ d₂ (update 0 2 1) + topBForm d₁ d₂ 0 = d₂ := by simp [topBForm, update]
              have hd13 : topBForm d₁ d₂ (update (update 0 1 1) 3 1) - topBForm d₁ d₂ (update 0 1 1) -
                  topBForm d₁ d₂ (update 0 3 1) + topBForm d₁ d₂ 0 = d₂ := by simp [topBForm, update]
              have hc02 : topBForm c₁ c₂ (update (update 0 0 1) 2 1) - topBForm c₁ c₂ (update 0 0 1) -
                  topBForm c₁ c₂ (update 0 2 1) + topBForm c₁ c₂ 0 = c₂ := by simp [topBForm, update]
              have hc13 : topBForm c₁ c₂ (update (update 0 1 1) 3 1) - topBForm c₁ c₂ (update 0 1 1) -
                  topBForm c₁ c₂ (update 0 3 1) + topBForm c₁ c₂ 0 = c₂ := by simp [topBForm, update]
              rw [hd02, hc02] at h02; rw [hd13, hc13] at h13
              rw [map_sub, map_mul, map_mul] at hde
              have hmul : (d₂ / s ^ 2) * (eval e (starLPolyC 2 c₁ c₂ 0) * eval e (starLPolyC 2 c₁ c₂ 2) -
                  eval e (starLPolyC 2 c₁ c₂ 1) * eval e (starLPolyC 2 c₁ c₂ 3)) = 0 := by
                have hsub := h02.trans h13.symm
                field_simp [hs] at hsub ⊢; linear_combination d₂ * hsub
              exact hde ((mul_eq_zero.mp hmul).resolve_left (div_ne_zero hd2 (pow_ne_zero 2 hs)))
          refine ⟨hoe, α, fun y ↦ ?_⟩
          let ty : Fin 4 → K := fun r ↦ (s * y r - eval e (starCPolyC 2 c₁ c₂ r)) / eval e (starLPolyC 2 c₁ c₂ r)
          have hzy : (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * ty r + eval e (starCPolyC 2 c₁ c₂ r)) / s) = y := by
            funext r; dsimp only [ty]; rw [mul_div_cancel₀ _ (hL_e r)]; field_simp [hs]; ring
          have hy := hβ ty; dsimp only at hy; rwa [hzy, hβ0, zero_mul, add_zero] at hy
  -- Lift `hβ_zero_open` from `Q_open ≠ 0` to ALL `(e, y, y')`!
  obtain ⟨Q_open, hQ_ne, hQ_spec⟩ := hβ_zero_open
  let diff14 : MvPolynomial (Fin 14) K :=
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else 0) W_B *
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else 0) W_R -
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else 0) W_B *
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else 0) W_R
  have hdiff14_eval (e : Fin 6 → K) (y y' : Fin 4 → K) :
      eval (Fin.append (Fin.append e y) y') diff14 =
        eval (vec23 e y) W_B * eval (vec23 e y') W_R - eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    dsimp only [diff14]; simp only [map_sub, map_mul, eval_eval₂_C_kw]
    have h1 (F : MvPolynomial (Vertex 4) K) :
        eval (fun v ↦ eval (Fin.append (Fin.append e y) y')
          (if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
            else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else (0 : MvPolynomial (Fin 14) K))) F =
        eval (vec23 e y) F := by
      congr 2; funext v; unfold vec23
      by_cases h2 : Cube.weight v = 2
      · rw [ite_eq_left h2, ite_eq_left h2, eval_X]
        change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 (w2Idx4 v))) = e (w2Idx4 v)
        rw [Fin.append_left, Fin.append_left]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3, ite_eq_left h3, eval_X, Fin.append_left, Fin.append_right]
        · rw [ite_eq_right h3, ite_eq_right h3, map_zero]
    have h2 (F : MvPolynomial (Vertex 4) K) :
        eval (fun v ↦ eval (Fin.append (Fin.append e y) y')
          (if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
            else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else (0 : MvPolynomial (Fin 14) K))) F =
        eval (vec23 e y') F := by
      congr 2; funext v; unfold vec23
      by_cases h2' : Cube.weight v = 2
      · rw [ite_eq_left h2', ite_eq_left h2', eval_X]
        change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 (w2Idx4 v))) = e (w2Idx4 v)
        rw [Fin.append_left, Fin.append_left]
      · rw [ite_eq_right h2', ite_eq_right h2']
        by_cases h3' : Cube.weight v = 3
        · rw [ite_eq_left h3', ite_eq_left h3', eval_X, Fin.append_right]
        · rw [ite_eq_right h3', ite_eq_right h3', map_zero]
    rw [h1 W_B, h2 W_R, h2 W_B, h1 W_R]
  have hdiff14_zero : diff14 = 0 := by
    have hQ14_ne : rename (Fin.castAdd 8) Q_open ≠ 0 :=
      fun h0 ↦ hQ_ne (MvPolynomial.rename_injective (Fin.castAdd 8) (Fin.castAdd_injective 6 8) (h0.trans (map_zero _).symm))
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hQ14_ne fun w hw ↦ ?_
    let e : Fin 6 → K := fun k ↦ w (Fin.castAdd 8 k)
    let y : Fin 4 → K := fun r ↦ w (Fin.castAdd 4 (Fin.natAdd 6 r))
    let y' : Fin 4 → K := fun r ↦ w (Fin.natAdd 10 r)
    have hw_eq : w = Fin.append (Fin.append e y) y' := by
      funext i; refine Fin.addCases (m := 10) (n := 4) (fun a ↦ ?_) (fun r ↦ ?_) i
      · rw [Fin.append_left]; refine Fin.addCases (m := 6) (n := 4) (fun k ↦ ?_) (fun r ↦ ?_) a
        · rw [Fin.append_left]; rfl
        · simp [y, Fin.append_right]
      · simp [y', Fin.append_right]
    rw [hw_eq] at hw ⊢
    rw [eval_rename] at hw
    have hc' : Fin.append (Fin.append e y) y' ∘ Fin.castAdd 8 = e := by
      funext k; change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 k)) = e k
      rw [Fin.append_left, Fin.append_left]
    rw [hc'] at hw
    obtain ⟨_, α, hα⟩ := hQ_spec e hw
    rw [hdiff14_eval, hα y, hα y']; ring
  intro e y y'
  have hev := congrArg (eval (Fin.append (Fin.append e y) y')) hdiff14_zero
  rw [map_zero, hdiff14_eval] at hev
  exact sub_eq_zero.mp hev

end

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero.KleinNZ
