module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart5

/-!
# Branch `(I-dead)`, Part 6: Minus-star classification and generalized zero-slot propagation

Sequential dependency part of `LeafBetaH2ClassAconstBranchIDead`.
Shared implementation helpers live in `LeafBetaH2ClassAconstBranchIDeadInternal`.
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

section BranchIDead

variable {K : Type*} [Field K]

namespace LeafBetaH2ClassAconstBranchIDeadInternal

local instance : Nonempty NonTop4 := ⟨bSub⟩

set_option maxHeartbeats 2400000 in
/-- **Case 2 (`sig(F) = '-***'`):** if `F ∣ B` is irreducible with `∀ v ∈ F.vars, v.1 0 = false`
and `∃ v ∈ F.vars, v.1 d = false` and `∃ v ∈ F.vars, v.1 d = true` for ALL `d ∈ {1, 2, 3}`,
and `¬ (A|_{y₀=y₁=0} = 0 ∧ B|_{y₀=y₁=0} = 0)`, then `P` unconditionally lies in **Branch `(II')`**! -/
theorem branchII'_of_minus_star3_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hNotBoth01 : ¬ (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0 ∧
                     evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) = 0))
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    (hF_bit0 : ∀ v ∈ F.vars, v.1 0 = false)
    (hF_star123 : ∀ d : Fin 4, d ≠ 0 → (∃ v ∈ F.vars, v.1 d = false) ∧ (∃ v ∈ F.vars, v.1 d = true)) :
    IsBranchII' P := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hF_deg : ∀ v, F.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hBne hF_dvd v).trans (hBdeg v)
  -- Notice `F(L₀) = F(L₁)` literally!
  have hF0_eq_F1 : rename (lowerInitSub 0) F = rename (lowerInitSub 1) F :=
    rename_eq_of_eq_on_vars fun v hv ↦
      (by decide : ∀ u : NonTop4, u.1 0 = false → lowerInitSub 0 u = lowerInitSub 1 u) v (hF_bit0 v hv)
  set F0 := rename (lowerInitSub 0) F
  have hF0_irr : Irreducible F0 := irreducible_rename_of_injective (lowerInitSub_injective 0) hF_irr
  have hF0_prime : Prime F0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF0_irr
  have hF0_bit01 : ∀ w ∈ F0.vars, w.1 0 = false ∧ w.1 1 = false := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) F hw)
    exact ⟨lowerInitSub_bit_self 0 v, by
      rw [lowerInitSub_bit 0 1 (by decide) v, show dIdx5 0 1 (by decide) = 0 by decide]; exact hF_bit0 v hv⟩
  have hF0_nd_A0 : ¬ F0 ∣ lowerA4 (polyFn P) 0 := not_dvd_lowerA4_self h hF_irr hF_dvd 0
  have hF0_nd_A1 : ¬ F0 ∣ lowerA4 (polyFn P) 1 := by
    rw [hF0_eq_F1]; exact not_dvd_lowerA4_self h hF_irr hF_dvd 1
  have hF0_nd_L234 (r : Fin 5) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
      ¬ F0 ∣ lowerA4 (polyFn P) r ∧ ∀ s : NonTop4, ¬ F0 ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    have hd_ne : dIdx5 0 r hr0 ≠ 0 := by revert r hr0 hr1; decide
    have hex := (hF_star123 (dIdx5 0 r hr0) hd_ne).2
    refine ⟨?_, fun s ↦ not_dvd_lower_of_exists_bit_true hr0 hex
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    rw [lowerA4_eq_rename_topASub hMA]
    exact not_dvd_lower_of_exists_bit_true hr0 hex (topASub_ne_zero' h)
  -- Helper: for `u ∈ {2, 3, 4}`, `U_u` (`y₀ = y₁ = 0`) is nondegenerate on `{F0 = 0}`!
  -- Specifically, `¬ F0 ∣ clearedUpperZero P u 0 A ∨ ¬ F0 ∣ clearedUpperZero P u 0 B` (via 2-slot sweep of `{2,3,4} \ {u}`)!
  have hUu_nd (u : Fin 5) (hu : u = 2 ∨ u = 3 ∨ u = 4) :
      ¬ F0 ∣ clearedUpperZero P u 0 (topASub P) ∨ ¬ F0 ∣ clearedUpperZero P u 0 (topBSub P) := by
    have hu0 : u ≠ 0 := by rcases hu with rfl | rfl | rfl <;> decide
    have hu1 : u ≠ 1 := by rcases hu with rfl | rfl | rfl <;> decide
    have hd_ne : dIdx5 0 u hu0 ≠ 0 := (by decide : ∀ (u' : Fin 5) (h' : u' ≠ 0), (u' = 2 ∨ u' = 3 ∨ u' = 4) → dIdx5 0 u' h' ≠ 0) u hu0 hu
    obtain ⟨vu, hvuF, hvub⟩ := (hF_star123 (dIdx5 0 u hu0) hd_ne).1
    set xu := lowerInitSub 0 vu
    have hxu_F0 : xu ∈ F0.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 0) F vu).mpr hvuF
    have hF0_deg : F0.degreeOf xu ≤ 1 :=
      (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 0) vu).le.trans (hF_deg vu)
    have hxu_bitu : xu.1 u = false := by rw [lowerInitSub_bit 0 u hu0 vu]; exact hvub
    have hR_nd (R : MvPolynomial NonTop4 K) (hRdeg : ∀ w, R.degreeOf w ≤ 1)
        (hR01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R) ≠ 0) :
        ¬ F0 ∣ clearedUpperZero P u 0 R := by
      intro hdvd
      set F0₀ := evalZeroVar xu F0
      set F0₁ := pderiv xu F0
      have hF0₁_ne : F0₁ ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero_of_deg_le_one hF0_deg h0 hxu_F0
      have hslots : ∃ (rs : Fin 2 → Fin 5) (es : Fin 2 → InitialVertex 4) (ss : Fin 2 → NonTop4),
          rs 0 ≠ rs 1 ∧
          (∀ j : Fin 2, rs j ≠ 0 ∧ rs j ≠ 1 ∧ rs j ≠ u) ∧
          (∀ j : Fin 2, (es j).1 0 = true ∧ (es j).1 u = false ∧ es j = lowerInitSub (rs j) (ss j) ∧
            ∀ k : Fin 5, k ≠ u → k ≠ rs j → (es j).1 k = true) ∧
          (∀ w : NonTop4, w ≠ upSlot u 0 → w ≠ upSlot u 1 → w ≠ upSlot u (rs 0) → w ≠ upSlot u (rs 1) →
            Cube.weight (Fin.insertNth u true w.1) < 4) := by
        rcases hu with rfl | rfl | rfl
        · exact ⟨![3, 4], ![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)], ![w3Sub 2, w3Sub 2],
            by decide, by decide, by decide, by decide⟩
        · exact ⟨![2, 4], ![edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)], ![w3Sub 2, w3Sub 3],
            by decide, by decide, by decide, by decide⟩
        · exact ⟨![2, 3], ![edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)], ![w3Sub 3, w3Sub 3],
            by decide, by decide, by decide, by decide⟩
      obtain ⟨rs, es, ss, hne01, hrs_ne, hes_prop, hall_lt⟩ := hslots
      have hes_not_F0 (j : Fin 2) : es j ∉ F0.vars := fun hm ↦ by
        have hb := (hF0_bit01 (es j) hm).1; rw [(hes_prop j).1] at hb; exact (fun h ↦ Bool.noConfusion h) hb
      have hes_ne_xu (j : Fin 2) : es j ≠ xu := fun heq ↦ hes_not_F0 j (heq ▸ hxu_F0)
      let H : MvPolynomial (InitialVertex 4) K :=
        F0₁ * ratSubClear F0₀ F0₁ xu ((lowerA4 (polyFn P) 1).degreeOf xu) (lowerA4 (polyFn P) 1) *
        (∏ j : Fin 2, ratSubClear F0₀ F0₁ xu ((lowerA4 (polyFn P) (rs j)).degreeOf xu) (lowerA4 (polyFn P) (rs j))) *
        (∏ j : Fin 2, ratSubClear F0₀ F0₁ xu
          ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf xu)
          (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))))
      have hH_ne : H ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hF0₁_ne (ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxu_F0 hF0_nd_A1))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦
            ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxu_F0 (hF0_nd_L234 (rs j) (hrs_ne j).1 (hrs_ne j).2.1).1))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦
            ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxu_F0 ((hF0_nd_L234 (rs j) (hrs_ne j).1 (hrs_ne j).2.1).2 (ss j)))
      set R01 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R)
      have hR01_van (a : InitialData 4 K) (haH : eval a H ≠ 0) :
          eval (update (update (uProf P (update a xu (-eval a F0₀ / eval a F0₁)) u) (upSlot u 0) 0)
            (upSlot u 1) 0) R01 = 0 := by
        dsimp only [H] at haH; simp only [map_mul, map_prod] at haH
        have h1 := left_ne_zero_of_mul haH
        have h2 := left_ne_zero_of_mul h1
        have hF0₁ : eval a F0₁ ≠ 0 := left_ne_zero_of_mul h2
        set a' := update a xu (-eval a F0₀ / eval a F0₁)
        have hA1' : eval a' (lowerA4 (polyFn P) 1) ≠ 0 := by
          have hc := right_ne_zero_of_mul h2; rw [eval_ratSubClear F0₀ F0₁ xu le_rfl a hF0₁] at hc
          exact right_ne_zero_of_mul hc
        have hA' : ∀ k : Fin 5, k ≠ u → k ≠ 0 → eval a' (lowerA4 (polyFn P) k) ≠ 0 := by
          intro k hku hk0
          by_cases hk1 : k = 1
          · subst hk1; exact hA1'
          · have hk2 : k = rs 0 ∨ k = rs 1 := by
              by_contra hn; push Not at hn
              have : (Finset.univ.erase u).erase 0 = {1, rs 0, rs 1} := by
                ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro ⟨hx0, hxu⟩; by_cases hx1 : x = 1; · exact Or.inl hx1
                  · right
                    have hsub : ∀ y : Fin 5, y ≠ 0 → y ≠ 1 → y ≠ u → y = rs 0 ∨ y = rs 1 := by
                      intro y hy0 hy1 hyu
                      by_contra hy; push Not at hy
                      have : (Finset.univ.filter fun z : Fin 5 ↦ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ u).card = 2 := by
                        rcases hu with rfl | rfl | rfl <;> decide
                      have h3 : ({rs 0, rs 1, y} : Finset (Fin 5)) ⊆ Finset.univ.filter fun z : Fin 5 ↦ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ u := by
                        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        rcases hz with rfl | rfl | rfl
                        · exact hrs_ne 0
                        · exact hrs_ne 1
                        · exact ⟨hy0, hy1, hyu⟩
                      have hle := Finset.card_le_card h3
                      rw [Finset.card_insert_of_notMem (by simp [hne01, hy.1.symm]),
                        Finset.card_insert_of_notMem (by simp [hy.2.symm]), Finset.card_singleton] at hle
                      omega
                    exact hsub x hx0 hx1 hxu
                · rintro (rfl | rfl | rfl)
                  · exact ⟨by decide, hu1.symm⟩
                  · exact ⟨(hrs_ne 0).1, (hrs_ne 0).2.2⟩
                  · exact ⟨(hrs_ne 1).1, (hrs_ne 1).2.2⟩
              have hmem : k ∈ (Finset.univ.erase u).erase 0 :=
                Finset.mem_erase.mpr ⟨hk0, Finset.mem_erase.mpr ⟨hku, Finset.mem_univ k⟩⟩
              rw [this] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | h0 | h1
              · exact hk1 rfl
              · exact hn.1 h0
              · exact hn.2 h1
            rcases hk2 with rfl | rfl
            · have hAj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) 0 (Finset.mem_univ 0)
              rw [eval_ratSubClear F0₀ F0₁ xu le_rfl a hF0₁] at hAj; exact right_ne_zero_of_mul hAj
            · have hAj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) 1 (Finset.mem_univ 1)
              rw [eval_ratSubClear F0₀ F0₁ xu le_rfl a hF0₁] at hAj; exact right_ne_zero_of_mul hAj
        obtain ⟨q, hq⟩ := hdvd
        have hF0_0 : eval a' F0 = 0 := eval_ratSub_self hF0_deg a hF0₁
        have hcl0 : eval a' (clearedUpperZero P u 0 R) = 0 := by rw [hq, map_mul, hF0_0, zero_mul]
        rw [eval_clearedUpperZero hu0.symm hRdeg a' hA'] at hcl0
        have hR_0 := (mul_eq_zero.mp hcl0).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1)
        obtain ⟨qF, hqF⟩ := hF_dvd
        have hB1_0 : eval a' (lowerB4 (polyFn P) 1) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hqF, map_mul, map_mul, ← hF0_eq_F1, hF0_0, zero_mul]
        have hZ1_0 : uProf P a' u (upSlot u 1) = 0 := by
          rw [uProf_upSlot P a' hu1.symm]; unfold lowerZ; simp only [Function.comp_id]; rw [hB1_0, neg_zero, zero_div]
        have hupd : update (update (uProf P a' u) (upSlot u 0) 0) (upSlot u 1) 0 =
            update (uProf P a' u) (upSlot u 0) 0 := by
          have hv : update (uProf P a' u) (upSlot u 0) 0 (upSlot u 1) = 0 := by
            rw [update_of_ne (fun h1 ↦ (by decide : (1 : Fin 5) ≠ 0) (upSlot_injective u hu1.symm hu0.symm h1)), hZ1_0]
          funext w; by_cases hw : w = upSlot u 1
          · subst hw; rw [update_self, hv]
          · rw [update_of_ne hw]
        have hupd2 : update (update (update (update (uProf P a' u) (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u 0) 0) (upSlot u 1) 0 =
            update (uProf P a' u) (upSlot u 0) 0 := by
          rw [hupd, update_idem, hupd]
        rw [show R01 = evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R) from rfl,
          eval_evalZeroVar, eval_evalZeroVar,
          show w3Sub 0 = upSlot u 0 by rcases hu with rfl | rfl | rfl <;> decide,
          show w3Sub 1 = upSlot u 1 by rcases hu with rfl | rfl | rfl <;> decide,
          hupd2]
        exact hR_0
      -- 2-slot sweep of `(Z_{rs 0}, Z_{rs 1})` via `(es 0, es 1)` gives `R01 = 0`, contradicting `hR01`!
      have hmob (p : Polynomial K) (α β γ δ : K) (hdet : α * δ - β * γ ≠ 0) (q : Polynomial K)
          (hq : q ≠ 0)
          (hp : ∀ t : K, q.eval t ≠ 0 → α * t + β ≠ 0 → p.eval (-(γ * t + δ) / (α * t + β)) = 0) :
          p = 0 := by
        by_contra hp_ne
        let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
        let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
        have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := by
          intro h0
          have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
          have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
          simp at hc0 hc1; exact hdet (by rw [hc0, hc1]; ring)
        have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
          refine ⟨fun h0 ↦ ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))),
            fun h0 ↦ ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr (by simpa using h0))))⟩
        have hinj : Set.InjOn f {t : K | t ∉ bad} := by
          intro t₁ ht₁ t₂ ht₂ heq
          have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
          dsimp only [f] at heq
          have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
            rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (α * δ - β * γ) * (t₁ - t₂) = 0 by linear_combination hcross)).resolve_left hdet)
        have hsub : f '' {t : K | t ∉ bad} ⊆ (p.roots.toFinset : Set K) := by
          rintro z ⟨t, ht, rfl⟩
          have hg := hgood t ht
          exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
        exact (((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj)
          ((Finset.finite_toSet p.roots.toFinset).subset hsub)
      let toUni (a : InitialData 4 K) (v : InitialVertex 4) (S : MvPolynomial (InitialVertex 4) K) : Polynomial K :=
        aeval (fun w ↦ if w = v then Polynomial.X else Polynomial.C (a w)) S
      have hev_toUni (a : InitialData 4 K) (v : InitialVertex 4) (S : MvPolynomial (InitialVertex 4) K)
          (t : K) : (toUni a v S).eval t = eval (update a v t) S := by
        dsimp only [toUni]
        induction S using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
          by_cases hw : w = v
          · subst hw; simp
          · simp [hw]
      have hF0₀_upd (a : InitialData 4 K) (j : Fin 2) (t : K) : eval (update a (es j) t) F0₀ = eval a F0₀ :=
        eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_F0 j (vars_evalZeroVar_subset xu F0 hw))
      have hF0₁_upd (a : InitialData 4 K) (j : Fin 2) (t : K) : eval (update a (es j) t) F0₁ = eval a F0₁ :=
        eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_F0 j (vars_pderiv_subset xu F0 hw))
      have h1step (j : Fin 2) (b : InitialData 4 K) (hbH : eval b H ≠ 0) (S : MvPolynomial NonTop4 K)
          (hS : ∀ t : K, eval (update b (es j) t) H ≠ 0 →
            eval (update (update (uProf P (update (update b (es j) t) xu
              (-eval (update b (es j) t) F0₀ / eval (update b (es j) t) F0₁)) u) (upSlot u 0) 0)
              (upSlot u 1) 0) S = 0) (z : K) :
          eval (update (update (update (uProf P (update b xu (-eval b F0₀ / eval b F0₁)) u)
            (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u (rs j)) z) S = 0 := by
        set b' := update b xu (-eval b F0₀ / eval b F0₁)
        have hbH' := hbH; dsimp only [H] at hbH'; simp only [map_mul, map_prod] at hbH'
        have hbF0₁ : eval b F0₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH'))
        have hbWcl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbH') j (Finset.mem_univ j)
        rw [eval_ratSubClear F0₀ F0₁ xu le_rfl b hbF0₁] at hbWcl
        have hbW_ne : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) ≠ 0 := right_ne_zero_of_mul hbWcl
        have he_eq : es j = lowerInitSub (rs j) (ss j) := (hes_prop j).2.2.1
        set α := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topASub P))
        set β := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topASub P))
        set γ := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topBSub P))
        set δ := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topBSub P))
        have hdet : α * δ - β * γ ≠ 0 := by
          have hWeq : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) = α * δ - β * γ := by
            rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
            have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j))) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
            have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j))) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
            simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
          rwa [← hWeq]
        let q : Polynomial K := toUni b (es j) H
        have hq_ne : q ≠ 0 := fun h0 ↦ hbH (by
          have hev := congrArg (Polynomial.eval (b (es j))) h0
          rw [Polynomial.eval_zero, hev_toUni, update_eq_self] at hev; exact hev)
        let p : Polynomial K :=
          aeval (fun w ↦ if w = upSlot u (rs j) then Polynomial.X
            else Polynomial.C (update (update (uProf P b' u) (upSlot u 0) 0) (upSlot u 1) 0 w)) S
        have hev_p (zval : K) : p.eval zval =
            eval (update (update (update (uProf P b' u) (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u (rs j)) zval) S := by
          dsimp only [p]; clear hS
          induction S using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = upSlot u (rs j)
            · subst hw; simp
            · simp [hw]
        have hp0 : p = 0 := hmob p α β γ δ hdet q hq_ne fun t hqt _ ↦ by
          rw [hev_toUni] at hqt
          have hb't : update (update b (es j) t) xu
              (-eval (update b (es j) t) F0₀ / eval (update b (es j) t) F0₁) = update b' (es j) t := by
            rw [hF0₀_upd b j t, hF0₁_upd b j t, update_comm (hes_ne_xu j)]
          have hcomp : update b' (es j) t ∘ lowerInitSub (rs j) = update (b' ∘ lowerInitSub (rs j)) (ss j) t := by
            funext w
            by_cases hw : w = ss j
            · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
            · rw [comp_apply, update_of_ne (fun he ↦ hw (lowerInitSub_injective (rs j) (he.trans he_eq))),
                update_of_ne hw, comp_apply]
          have hAt : eval (update b' (es j) t) (lowerA4 (polyFn P) (rs j)) = α * t + β := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topASub P)) = α :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (ss j)) hw)
            have hez : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topASub P)) = β :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) (topASub P) hw)
            rw [h1, hpd, hez]; ring
          have hBt : eval (update b' (es j) t) (lowerB4 (polyFn P) (rs j)) = γ * t + δ := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topBSub P)) = γ :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (ss j)) hw)
            have hez : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topBSub P)) = δ :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) (topBSub P) hw)
            rw [h1, hpd, hez]; ring
          have hprof_eq : update (update (uProf P (update b' (es j) t) u) (upSlot u 0) 0) (upSlot u 1) 0 =
              update (update (update (uProf P b' u) (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u (rs j))
                (-(γ * t + δ) / (α * t + β)) := by
            funext w
            by_cases hw1 : w = upSlot u 1
            · subst hw1
              have hne : upSlot u 1 ≠ upSlot u (rs j) := fun h1 ↦
                (hrs_ne j).2.1 (upSlot_injective u hu1.symm (hrs_ne j).2.2 h1).symm
              rw [update_self, update_of_ne hne, update_self]
            · rw [update_of_ne hw1]
              by_cases hw0 : w = upSlot u 0
              · subst hw0
                have hne : upSlot u 0 ≠ upSlot u (rs j) := fun h1 ↦
                  (hrs_ne j).1 (upSlot_injective u hu0.symm (hrs_ne j).2.2 h1).symm
                rw [update_self, update_of_ne hne, update_of_ne hw1, update_self]
              · rw [update_of_ne hw0, uProf_update_of_bit_false hMA b' u (es j) (hes_prop j).2.1 t w]
                by_cases hw : Cube.weight (Fin.insertNth u true w.1) < 4
                · rw [dite_eq_left hw]
                  have hne : w ≠ upSlot u (rs j) := fun h1 ↦ not_lt_upSlot (hrs_ne j).2.2 (h1 ▸ hw)
                  rw [update_of_ne hne, update_of_ne hw1, update_of_ne hw0]
                · rw [dite_eq_right hw]
                  obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hw
                  set k := missCoord (Fin.insertNth u true w.1)
                  by_cases hkr : k = rs j
                  · have hpk : (es j).1 k = false := by rw [hkr, he_eq]; exact lowerInitSub_bit_self (rs j) (ss j)
                    rw [ite_eq_left hpk, heq, hkr, update_self]; unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
                  · have hpk : (es j).1 k = true := (hes_prop j).2.2.2 k hku hkr
                    rw [ite_eq_right (by rw [hpk]; exact (fun h ↦ Bool.noConfusion h))]
                    have hne : w ≠ upSlot u (rs j) := fun h1 ↦
                      hkr (upSlot_injective u hku (hrs_ne j).2.2 (heq.symm.trans h1))
                    rw [update_of_ne hne, update_of_ne hw1, update_of_ne hw0, heq, uProf_upSlot P b' hku]
          rw [hev_p, ← hprof_eq, ← hb't]; exact hS t hqt
        rw [← hev_p, hp0, Polynomial.eval_zero]
      have hsweep (a : InitialData 4 K) (haH : eval a H ≠ 0) (z₀ z₁ : K) :
          eval (update (update (update (update (uProf P (update a xu (-eval a F0₀ / eval a F0₁)) u)
            (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u (rs 0)) z₀) (upSlot u (rs 1)) z₁) R01 = 0 := by
        have hstep1 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
            eval (update (update (update (uProf P (update b xu (-eval b F0₀ / eval b F0₁)) u)
              (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u (rs 1)) z₁) R01 = 0 :=
          h1step 1 b hbH R01 (fun t htH ↦ hR01_van (update b (es 1) t) htH) z₁
        let Q1 : MvPolynomial NonTop4 K := aeval (update X (upSlot u (rs 1)) (C z₁)) R01
        have hev_Q1 (f : NonTop4 → K) : eval f Q1 = eval (update f (upSlot u (rs 1)) z₁) R01 := by
          dsimp only [Q1]
          induction R01 using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, eval_X, hp₁]
            by_cases hw : w = upSlot u (rs 1)
            · subst hw; simp
            · simp [hw]
        have hstep0 := h1step 0 a haH Q1 (fun t htH ↦ by rw [hev_Q1]; exact hstep1 (update a (es 0) t) htH) z₀
        rw [hev_Q1] at hstep0; exact hstep0
      obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hH_ne
      let emb (f : NonTop4 → K) : InitialData 4 K := fun x ↦
        if hx : x.1 u = true then f ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
        else a₀ x
      let H_on_f : MvPolynomial NonTop4 K :=
        aeval (fun x : InitialVertex 4 ↦
          if hx : x.1 u = true then X ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
          else C (a₀ x)) H
      have hev_Hf (f : NonTop4 → K) : eval f H_on_f = eval (emb f) H := by
        dsimp only [H_on_f, emb]
        induction H using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | mul_X p₁ x hp₁ =>
          simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hx : x.1 u = true <;> simp [hx]
      have hHf_ne : H_on_f ≠ 0 := by
        intro h0
        let f₀ : NonTop4 → K := fun w ↦
          if hw : Cube.weight (Fin.insertNth u true w.1) < 4 then a₀ ⟨Fin.insertNth u true w.1, hw⟩ else 0
        have hev := congrArg (MvPolynomial.eval f₀) h0; rw [map_zero, hev_Hf] at hev
        have hemb : emb f₀ = a₀ := by
          funext x; dsimp only [emb, f₀]
          by_cases hx : x.1 u = true
          · rw [dite_eq_left hx]
            have hx_eq : Fin.insertNth u true (Fin.removeNth u x.1) = x.1 := insertNth_removeNth_of_eq u true x.1 hx
            have hlt : Cube.weight (Fin.insertNth u true (Fin.removeNth u x.1)) < 4 := by rw [hx_eq]; exact x.2
            rw [dite_eq_left hlt]; exact congrArg a₀ (Subtype.ext hx_eq)
          · rw [dite_eq_right hx]
        rw [hemb] at hev; exact ha₀ hev
      apply hR01
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := H_on_f) hHf_ne fun f hf ↦ ?_
      rw [hev_Hf] at hf
      have hsw := hsweep (emb f) hf (f (upSlot u (rs 0))) (f (upSlot u (rs 1)))
      have hcongr : eval f R01 = eval (update (update (update (update (uProf P
          (update (emb f) xu (-eval (emb f) F0₀ / eval (emb f) F0₁)) u)
          (upSlot u 0) 0) (upSlot u 1) 0)
          (upSlot u (rs 0)) (f (upSlot u (rs 0)))) (upSlot u (rs 1)) (f (upSlot u (rs 1)))) R01 := by
        refine eval_congr_vars fun w hw ↦ ?_
        have hw0 : w ≠ upSlot u 0 := fun h1 ↦ by
          rw [show upSlot u 0 = w3Sub 0 by rcases hu with rfl | rfl | rfl <;> decide] at h1
          dsimp only [R01] at hw
          exact notMem_vars_evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R) (h1 ▸ hw)
        have hw1 : w ≠ upSlot u 1 := fun h1 ↦ by
          rw [show upSlot u 1 = w3Sub 1 by rcases hu with rfl | rfl | rfl <;> decide] at h1
          dsimp only [R01] at hw
          exact notMem_vars_evalZeroVar (w3Sub 1) R (vars_evalZeroVar_subset (w3Sub 0) (evalZeroVar (w3Sub 1) R) (h1 ▸ hw))
        by_cases hwr1 : w = upSlot u (rs 1)
        · subst hwr1; rw [update_self]
        · rw [update_of_ne hwr1]
          by_cases hwr0 : w = upSlot u (rs 0)
          · subst hwr0; rw [update_self]
          · rw [update_of_ne hwr0, update_of_ne hw1, update_of_ne hw0]
            have hlt := hall_lt w hw0 hw1 hwr0 hwr1
            have hx_ne : xu ≠ ⟨Fin.insertNth u true w.1, hlt⟩ := fun heq ↦ by
              have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 u) heq
              simp only [Fin.insertNth_apply_same] at hb; rw [hxu_bitu] at hb; exact (fun h ↦ Bool.noConfusion h) hb
            rw [uProf_of_lt P _ u w hlt, update_of_ne hx_ne.symm]
            dsimp only [emb]; rw [dite_eq_left (v5_insertNth_same u true w.1)]
            exact (congrArg f (Subtype.ext (v5_removeNth_insertNth u true w.1))).symm
      rw [hcongr, hsw]
    by_cases hA01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) ≠ 0
    · exact Or.inl (hR_nd (topASub P) hAdeg hA01)
    · push Not at hA01
      exact Or.inr (hR_nd (topBSub P) hBdeg (fun hB01 ↦ hNotBoth01 ⟨hA01, hB01⟩))
  -- Now kill `W_{y₁}|_{y₀=0}`, `W_{y₂}|_{y₀=0}`, `W_{y₃}|_{y₀=0}` on `{F0 = 0}` using `U₂, U₃, U₄` vs `U₁`!
  obtain ⟨v0, hv0F⟩ := vars_nonempty_of_irreducible hF_irr
  have hv0b : v0.1 0 = false := hF_bit0 v0 hv0F
  have hkill_W_y0 (u : Fin 5) (hu : u = 2 ∨ u = 3 ∨ u = 4) :
      evalZeroVar (w3Sub 0) (wronskianSub P (upSlot 1 u)) = 0 := by
    have hu0 : u ≠ 0 := by rcases hu with rfl | rfl | rfl <;> decide
    have hu1 : u ≠ 1 := by rcases hu with rfl | rfl | rfl <;> decide
    set p := edgeY5 1 u hu1.symm
    have hp0 : p.1 0 = true := (by decide : ∀ (u' : Fin 5) (h' : (1 : Fin 5) ≠ u'), u' = 2 ∨ u' = 3 ∨ u' = 4 → (edgeY5 1 u' h').1 0 = true) u hu1.symm hu
    have hp1 : p.1 1 = false := (by decide : ∀ (u' : Fin 5) (h' : (1 : Fin 5) ≠ u'), u' = 2 ∨ u' = 3 ∨ u' = 4 → (edgeY5 1 u' h').1 1 = false) u hu1.symm hu
    have hpu : p.1 u = false := (by decide : ∀ (u' : Fin 5) (h' : (1 : Fin 5) ≠ u'), u' = 2 ∨ u' = 3 ∨ u' = 4 → (edgeY5 1 u' h').1 u' = false) u hu1.symm hu
    have hp_other : ∀ r : Fin 5, r ≠ 1 → r ≠ u → p.1 r = true := (by decide : ∀ (u' : Fin 5) (h' : (1 : Fin 5) ≠ u'), u' = 2 ∨ u' = 3 ∨ u' = 4 → ∀ r : Fin 5, r ≠ 1 → r ≠ u' → (edgeY5 1 u' h').1 r = true) u hu1.symm hu
    have hp_not_F0 : p ∉ F0.vars := fun hm ↦ by
      have hb := (hF0_bit01 p hm).1; rw [hp0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    -- On `{F0 = 0}`, varying `p = edgeY5 1 u` leaves `F0` fixed (`Z₀ = Z₁ = 0` fixed!), leaves `U_u` 100% FIXED,
    -- and moves ONLY `Z_u` in `U₁`!
    set xstar := lowerInitSub 0 v0
    have hxF0 : xstar ∈ F0.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 0) F v0).mpr hv0F
    have hF0_deg : F0.degreeOf xstar ≤ 1 :=
      (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 0) v0).le.trans (hF_deg v0)
    have hcore (R : MvPolynomial NonTop4 K) (hR : R = topASub P ∨ R = topBSub P)
        (hR_nd : ¬ F0 ∣ clearedUpperZero P u 0 R) :
        evalZeroVar (w3Sub 0) (wronskianSub P (upSlot 1 u)) = 0 := by
      set s_u : NonTop4 := w3Sub (dIdx5 u 1 hu1.symm)
      have hp_eq : p = lowerInitSub u s_u := (by decide : ∀ (u' : Fin 5) (h' : (1 : Fin 5) ≠ u'), u' = 2 ∨ u' = 3 ∨ u' = 4 → edgeY5 1 u' h' = lowerInitSub u' (w3Sub (dIdx5 u' 1 h'))) u hu1.symm hu
      have hG_nd : ¬ F0 ∣ (lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 *
          clearedUpperZero P u 0 R * rename (lowerInitSub u) (wronskianSub P s_u)) := by
        intro hd
        rcases hF0_prime.dvd_or_dvd hd with hd1 | hdW
        · rcases hF0_prime.dvd_or_dvd hd1 with hd2 | hdR
          · rcases hF0_prime.dvd_or_dvd hd2 with hdA0 | hdA1
            · exact hF0_nd_A0 hdA0
            · exact hF0_nd_A1 hdA1
          · exact hR_nd hdR
        · exact (hF0_nd_L234 u hu0 hu1).2 s_u hdW
      have h0 := eq_zero_of_eval_upperZero_on_F_nd h hF_irr hF_dvd (m := 0) (u := 1) (by decide)
        hv0F (by simpa [show dIdx5 0 1 (by decide) = 0 by decide] using hv0b)
        (fun r hr0 hr1 ↦ ⟨(hF0_nd_L234 r hr0 hr1).1, fun _ ↦ (hF0_nd_L234 r hr0 hr1).2 _⟩)
        (G := lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 *
          clearedUpperZero P u 0 R * rename (lowerInitSub u) (wronskianSub P s_u))
        hG_nd (wronskianSub P (upSlot 1 u)) fun a hF1 hA' hG' ↦ by
          set F0₀ := evalZeroVar xstar F0
          set F0₁ := pderiv xstar F0
          set a' := update a xstar (-eval a F0₀ / eval a F0₁)
          have hF0_0 : eval a' F0 = 0 := eval_ratSub_self hF0_deg a hF1
          have hG1 := left_ne_zero_of_mul (by simpa only [map_mul] using hG')
          have hWu_ne := right_ne_zero_of_mul (by simpa only [map_mul] using hG')
          have hG2 := left_ne_zero_of_mul hG1
          have hRu_cl := right_ne_zero_of_mul hG1
          have hA0' := left_ne_zero_of_mul hG2
          have hA1' := right_ne_zero_of_mul hG2
          have hAall : ∀ k : Fin 5, eval a' (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦ by
            by_cases hk0 : k = 0
            · subst hk0; exact hA0'
            · by_cases hk1 : k = 1
              · subst hk1; exact hA1'
              · exact hA' k hk1
          have hZ0_0 : lowerZ P id a' 0 = 0 := by
            unfold lowerZ; simp only [Function.comp_id]; obtain ⟨q, hq⟩ := hF_dvd
            have hB0 : eval a' (lowerB4 (polyFn P) 0) = 0 := by
              rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hF0_0, zero_mul]
            rw [hB0, neg_zero, zero_div]
          have hZ1_0 : lowerZ P id a' 1 = 0 := by
            unfold lowerZ; simp only [Function.comp_id]; obtain ⟨q, hq⟩ := hF_dvd
            have hB1 : eval a' (lowerB4 (polyFn P) 1) = 0 := by
              rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, ← hF0_eq_F1, hF0_0, zero_mul]
            rw [hB1, neg_zero, zero_div]
          have hRu_ne : eval (uProf P a' u) R ≠ 0 := by
            have hRdeg : ∀ w, R.degreeOf w ≤ 1 := hR.elim (fun hr ↦ hr ▸ hAdeg) (fun hr ↦ hr ▸ hBdeg)
            rw [eval_clearedUpperZero hu0.symm hRdeg a' (fun k _ _ ↦ hAall k)] at hRu_cl
            have hne := right_ne_zero_of_mul hRu_cl
            have hz : uProf P a' u (upSlot u 0) = 0 := by rw [uProf_upSlot P a' hu0.symm, hZ0_0]
            exact eval_ne_zero_of_update_zero hz hne
          -- Pick `t` with `A(L_k)(update a' p t) ≠ 0` and `Z_u(update a' p t) ≠ Z_u(a')`!
          let Qall : MvPolynomial (InitialVertex 4) K := ∏ k : Fin 5, lowerA4 (polyFn P) k
          let q : Polynomial K := aeval (fun w ↦ if w = p then Polynomial.X else Polynomial.C (a' w)) Qall
          have hev_q (t : K) : q.eval t = eval (update a' p t) Qall := by
            dsimp only [q]
            induction Qall using MvPolynomial.induction_on with
            | C c => simp
            | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
            | mul_X p₁ w hp₁ =>
              simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
              by_cases hw : w = p
              · subst hw; simp
              · simp [hw]
          have hq_ne : q ≠ 0 := fun h0 ↦ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAall k) (by
            have hev := congrArg (Polynomial.eval (a' p)) h0
            rw [Polynomial.eval_zero, hev_q, update_eq_self, map_prod] at hev; exact hev)
          set α := eval (a' ∘ lowerInitSub u) (pderiv s_u (topASub P))
          set β := eval (a' ∘ lowerInitSub u) (evalZeroVar s_u (topASub P))
          set γ := eval (a' ∘ lowerInitSub u) (pderiv s_u (topBSub P))
          set δ := eval (a' ∘ lowerInitSub u) (evalZeroVar s_u (topBSub P))
          have hdet : α * δ - β * γ ≠ 0 := by
            have hWeq : eval a' (rename (lowerInitSub u) (wronskianSub P s_u)) = α * δ - β * γ := by
              rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
              have hAev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub u)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg s_u))
              have hBev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub u)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg s_u))
              simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
            rwa [← hWeq]
          let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
          have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := fun h0 ↦ by
            have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
            have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
            simp at hc0 hc1; exact hdet (by rw [hc0, hc1]; ring)
          let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
          have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
            refine ⟨fun h0 ↦ ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))),
              fun h0 ↦ ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr (by simpa using h0))))⟩
          have hinj : Set.InjOn f {t : K | t ∉ bad} := by
            intro t₁ ht₁ t₂ ht₂ heq
            have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
            dsimp only [f] at heq
            have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
              rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
            exact sub_eq_zero.mp ((mul_eq_zero.mp (show (α * δ - β * γ) * (t₁ - t₂) = 0 by linear_combination hcross)).resolve_left hdet)
          have hinf : (f '' {t : K | t ∉ bad}).Infinite :=
            ((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj
          have hex_t : ∃ t : K, t ∉ bad ∧ f t ≠ uProf P a' 1 (upSlot 1 u) := by
            by_contra hall; push Not at hall
            exact hinf ((Set.finite_singleton _).subset (by rintro z ⟨t, ht, rfl⟩; exact Set.mem_singleton_iff.mpr (hall t ht)))
          obtain ⟨t, ht_not, hft_ne⟩ := hex_t
          have hAt_all : ∀ k : Fin 5, eval (update a' p t) (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦ by
            have hqt := (hgood t ht_not).1; rw [hev_q] at hqt
            exact Finset.prod_ne_zero_iff.mp (by simpa [Qall, map_prod] using hqt) k (Finset.mem_univ k)
          have hF0_t : eval (update a' p t) F0 = 0 := by
            have hc : eval (update a' p t) F0 = eval a' F0 :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp_not_F0 hw)
            rw [hc, hF0_0]
          have hZ1_t : lowerZ P id (update a' p t) 1 = 0 := by
            unfold lowerZ; simp only [Function.comp_id]; obtain ⟨qF, hqF⟩ := hF_dvd
            have hB1 : eval (update a' p t) (lowerB4 (polyFn P) 1) = 0 := by
              rw [lowerB4_eq_rename_topBSub hMA, hqF, map_mul, map_mul, ← hF0_eq_F1, hF0_t, zero_mul]
            rw [hB1, neg_zero, zero_div]
          -- `uProf P (update a' p t) u = uProf P a' u`!
          have hu_eq : uProf P (update a' p t) u = uProf P a' u := by
            funext w
            rw [uProf_update_of_bit_false hMA a' u p hpu t w]
            by_cases hlt : Cube.weight (Fin.insertNth u true w.1) < 4
            · rw [dite_eq_left hlt]
            · rw [dite_eq_right hlt]
              obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hlt
              set k := missCoord (Fin.insertNth u true w.1)
              by_cases hk1 : k = 1
              · rw [hk1, ite_eq_left hp1, hZ1_t, heq, hk1, uProf_upSlot P a' hu1.symm, hZ1_0]
              · rw [ite_eq_right (by rw [hp_other k hk1 hku]; exact (fun h ↦ Bool.noConfusion h)), heq, uProf_upSlot P a' hku]
          -- `uProf P (update a' p t) 1 = update (uProf P a' 1) (upSlot 1 u) (f t)`!
          have hZu_t : lowerZ P id (update a' p t) u = f t := by
            have hcomp : update a' p t ∘ lowerInitSub u = update (a' ∘ lowerInitSub u) s_u t := by
              funext w
              by_cases hw : w = s_u
              · subst hw; rw [comp_apply, ← hp_eq, update_self, update_self]
              · simp only [comp_apply]; rw [update_of_ne (fun he ↦ hw (lowerInitSub_injective u (he.trans hp_eq))), update_of_ne hw]; rfl
            have hAt : eval (update a' p t) (lowerA4 (polyFn P) u) = α * t + β := by
              rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
              have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub u) s_u t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg s_u))
              simp only [map_add, map_mul, eval_X, update_self] at h1
              have hpd : eval (update (a' ∘ lowerInitSub u) s_u t) (pderiv s_u (topASub P)) = α :=
                eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg s_u) hw)
              have hez : eval (update (a' ∘ lowerInitSub u) s_u t) (evalZeroVar s_u (topASub P)) = β :=
                eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar s_u (topASub P) hw)
              rw [h1, hpd, hez]; ring
            have hBt : eval (update a' p t) (lowerB4 (polyFn P) u) = γ * t + δ := by
              rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
              have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub u) s_u t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg s_u))
              simp only [map_add, map_mul, eval_X, update_self] at h1
              have hpd : eval (update (a' ∘ lowerInitSub u) s_u t) (pderiv s_u (topBSub P)) = γ :=
                eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg s_u) hw)
              have hez : eval (update (a' ∘ lowerInitSub u) s_u t) (evalZeroVar s_u (topBSub P)) = δ :=
                eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar s_u (topBSub P) hw)
              rw [h1, hpd, hez]; ring
            unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
          have hu1_eq : uProf P (update a' p t) 1 = update (uProf P a' 1) (upSlot 1 u) (f t) := by
            funext w
            rw [uProf_update_of_bit_false hMA a' 1 p hp1 t w]
            by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4
            · rw [dite_eq_left hlt, update_of_ne (fun h_u : w = upSlot 1 u ↦ not_lt_upSlot hu1 (h_u ▸ hlt))]
            · rw [dite_eq_right hlt]
              obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hlt
              set k := missCoord (Fin.insertNth 1 true w.1)
              by_cases hku : k = u
              · subst hku; rw [ite_eq_left hpu, hZu_t, heq, update_self]
              · rw [ite_eq_right (by rw [hp_other k hk1 hku]; exact (fun h ↦ Bool.noConfusion h)),
                  update_of_ne (fun h1 ↦ hku (upSlot_injective 1 hk1 hu1 (heq.symm.trans h1))),
                  heq, uProf_upSlot P a' hk1]
          have hcr0 := cross_uProf h a' hAall 1 u
          have hcr1 := cross_uProf h (update a' p t) hAt_all 1 u
          rw [hu_eq, hu1_eq] at hcr1
          have h2pt_cross : eval (uProf P a' 1) (topASub P) * eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topBSub P) =
              eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topASub P) * eval (uProf P a' 1) (topBSub P) := by
            rcases hR with rfl | rfl
            · have hmul : eval (uProf P a' u) (topASub P) *
                  (eval (uProf P a' 1) (topASub P) * eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topBSub P) -
                    eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
                linear_combination
                  eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topASub P) * hcr0 - eval (uProf P a' 1) (topASub P) * hcr1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hRu_ne)
            · have hmul : eval (uProf P a' u) (topBSub P) *
                  (eval (uProf P a' 1) (topASub P) * eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topBSub P) -
                    eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
                linear_combination
                  eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topBSub P) * hcr0 - eval (uProf P a' 1) (topBSub P) * hcr1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hRu_ne)
          have h2pt := eval_wronskianSub_two_point_diff' hMA (upSlot 1 u) (uProf P a' 1) (f t) (uProf P a' 1 (upSlot 1 u))
          rw [update_eq_self] at h2pt
          have hW0 : (f t - uProf P a' 1 (upSlot 1 u)) * eval (uProf P a' 1) (wronskianSub P (upSlot 1 u)) = 0 := by
            linear_combination h2pt - h2pt_cross
          have hres := (mul_eq_zero.mp hW0).resolve_left (sub_ne_zero.mpr hft_ne)
          have hz10 : uProf P a' 1 (upSlot 1 0) = 0 := by rw [uProf_upSlot P a' (by decide : (0 : Fin 5) ≠ 1), hZ0_0]
          exact eval_update_zero_eq_zero hz10 hres
      simpa [show upSlot 1 0 = w3Sub 0 by decide] using h0
    rcases hUu_nd u hu with hA_nd | hB_nd
    · exact hcore (topASub P) (Or.inl rfl) hA_nd
    · exact hcore (topBSub P) (Or.inr rfl) hB_nd
  have hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 := by
    simpa [show upSlot 1 2 = w3Sub 1 by decide] using hkill_W_y0 2 (Or.inl rfl)
  have hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 := by
    simpa [show upSlot 1 3 = w3Sub 2 by decide] using hkill_W_y0 3 (Or.inr (Or.inl rfl))
  have hW3 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0 := by
    simpa [show upSlot 1 4 = w3Sub 3 by decide] using hkill_W_y0 4 (Or.inr (Or.inr rfl))
  exact branchII'_of_w3_zero_on_y0_and_F h hAs1 hBs1 hW1 hW2 hW3 hF_irr hF_dvd
    hv0F hv0b
    (fun r hr0 ↦ if hr1 : r = 1 then hr1 ▸ hF0_nd_A1 else (hF0_nd_L234 r hr0 hr1).1)
    (fun r hr0 hr1 _ ↦ (hF0_nd_L234 r hr0 hr1).2 _)
    (hUu_nd 2 (Or.inl rfl)) (Or.inl rfl) (hUu_nd 3 (Or.inr (Or.inl rfl)))

set_option maxHeartbeats 2400000 in
/-- Reusable Case 3 helper: for any irreducible `F ∣ B` with `∀ v ∈ F.vars, v.1 0 = false`
and `∀ d ≠ 0, ∃ v ∈ F.vars, v.1 d = true`, if `hNotBoth01` holds and `u ∈ {2, 3, 4}` has
`∃ v ∈ F.vars, v.1 (dIdx5 0 u) = false`, then:
1. `U_u` is nondegenerate on `{F(L₀) = 0}`, AND
2. `W_{upSlot 1 u}|_{y₀ = 0} = 0`! -/
theorem kill_y0_slot_of_bit0_false_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hNotBoth01 : ¬ (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0 ∧
                     evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) = 0))
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    (hF_bit0 : ∀ v ∈ F.vars, v.1 0 = false)
    (hF_true123 : ∀ d : Fin 4, d ≠ 0 → ∃ v ∈ F.vars, v.1 d = true)
    {u : Fin 5} (hu : u = 2 ∨ u = 3 ∨ u = 4)
    (hvu : ∃ v ∈ F.vars, v.1 (dIdx5 0 u (by rcases hu with rfl | rfl | rfl <;> decide)) = false) :
    (¬ rename (lowerInitSub 0) F ∣ clearedUpperZero P u 0 (topASub P) ∨
     ¬ rename (lowerInitSub 0) F ∣ clearedUpperZero P u 0 (topBSub P)) ∧
    evalZeroVar (w3Sub 0) (wronskianSub P (upSlot 1 u)) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hF_deg : ∀ v, F.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hBne hF_dvd v).trans (hBdeg v)
  have hu0 : u ≠ 0 := by rcases hu with rfl | rfl | rfl <;> decide
  have hu1 : u ≠ 1 := by rcases hu with rfl | rfl | rfl <;> decide
  have hF0_eq_F1 : rename (lowerInitSub 0) F = rename (lowerInitSub 1) F :=
    rename_eq_of_eq_on_vars fun v hv ↦
      (by decide : ∀ w : NonTop4, w.1 0 = false → lowerInitSub 0 w = lowerInitSub 1 w) v (hF_bit0 v hv)
  set F0 := rename (lowerInitSub 0) F
  have hF0_irr : Irreducible F0 := irreducible_rename_of_injective (lowerInitSub_injective 0) hF_irr
  have hF0_prime : Prime F0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF0_irr
  have hF0_bit01 : ∀ w ∈ F0.vars, w.1 0 = false ∧ w.1 1 = false := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) F hw)
    exact ⟨lowerInitSub_bit_self 0 v, by
      rw [lowerInitSub_bit 0 1 (by decide) v, show dIdx5 0 1 (by decide) = 0 by decide]; exact hF_bit0 v hv⟩
  have hF0_nd_A0 : ¬ F0 ∣ lowerA4 (polyFn P) 0 := not_dvd_lowerA4_self h hF_irr hF_dvd 0
  have hF0_nd_A1 : ¬ F0 ∣ lowerA4 (polyFn P) 1 := by
    rw [hF0_eq_F1]; exact not_dvd_lowerA4_self h hF_irr hF_dvd 1
  have hF0_nd_L234 (r : Fin 5) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
      ¬ F0 ∣ lowerA4 (polyFn P) r ∧ ∀ s : NonTop4, ¬ F0 ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    have hd_ne : dIdx5 0 r hr0 ≠ 0 := by revert r hr0 hr1; decide
    have hex := hF_true123 (dIdx5 0 r hr0) hd_ne
    refine ⟨?_, fun s ↦ not_dvd_lower_of_exists_bit_true hr0 hex
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    rw [lowerA4_eq_rename_topASub hMA]
    exact not_dvd_lower_of_exists_bit_true hr0 hex (topASub_ne_zero' h)
  -- Part 1: `U_u` nondegenerate on `{F0 = 0}`!
  have hUu_nd : ¬ F0 ∣ clearedUpperZero P u 0 (topASub P) ∨ ¬ F0 ∣ clearedUpperZero P u 0 (topBSub P) := by
    obtain ⟨vu, hvuF, hvub⟩ := hvu
    set xu := lowerInitSub 0 vu
    have hxu_F0 : xu ∈ F0.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 0) F vu).mpr hvuF
    have hF0_deg : F0.degreeOf xu ≤ 1 :=
      (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 0) vu).le.trans (hF_deg vu)
    have hxu_bitu : xu.1 u = false := by rw [lowerInitSub_bit 0 u hu0 vu]; exact hvub
    have hR_nd (R : MvPolynomial NonTop4 K) (hRdeg : ∀ w, R.degreeOf w ≤ 1)
        (hR01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R) ≠ 0) :
        ¬ F0 ∣ clearedUpperZero P u 0 R := by
      intro hdvd
      set F0₀ := evalZeroVar xu F0
      set F0₁ := pderiv xu F0
      have hF0₁_ne : F0₁ ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero_of_deg_le_one hF0_deg h0 hxu_F0
      have hslots : ∃ (rs : Fin 2 → Fin 5) (es : Fin 2 → InitialVertex 4) (ss : Fin 2 → NonTop4),
          (∀ j : Fin 2, rs j ≠ 0 ∧ rs j ≠ 1 ∧ rs j ≠ u) ∧
          (∀ k : Fin 5, k ≠ 0 → k ≠ 1 → k ≠ u → k = rs 0 ∨ k = rs 1) ∧
          (∀ j : Fin 2, (es j).1 0 = true ∧ (es j).1 u = false ∧ es j = lowerInitSub (rs j) (ss j) ∧
            ∀ k : Fin 5, k ≠ u → k ≠ rs j → (es j).1 k = true) ∧
          (∀ w : NonTop4, w ≠ upSlot u 0 → w ≠ upSlot u 1 → w ≠ upSlot u (rs 0) → w ≠ upSlot u (rs 1) →
            Cube.weight (Fin.insertNth u true w.1) < 4) := by
        rcases hu with rfl | rfl | rfl
        · exact ⟨![3, 4], ![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)], ![w3Sub 2, w3Sub 2],
            by decide, by decide, by decide, by decide⟩
        · exact ⟨![2, 4], ![edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)], ![w3Sub 2, w3Sub 3],
            by decide, by decide, by decide, by decide⟩
        · exact ⟨![2, 3], ![edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)], ![w3Sub 3, w3Sub 3],
            by decide, by decide, by decide, by decide⟩
      obtain ⟨rs, es, ss, hrs_ne, hrs_surj, hes_prop, hall_lt⟩ := hslots
      have hes_not_F0 (j : Fin 2) : es j ∉ F0.vars := fun hm ↦ by
        have hb := (hF0_bit01 (es j) hm).1; rw [(hes_prop j).1] at hb; exact (fun h ↦ Bool.noConfusion h) hb
      have hes_ne_xu (j : Fin 2) : es j ≠ xu := fun heq ↦ hes_not_F0 j (heq ▸ hxu_F0)
      let H : MvPolynomial (InitialVertex 4) K :=
        F0₁ * ratSubClear F0₀ F0₁ xu ((lowerA4 (polyFn P) 1).degreeOf xu) (lowerA4 (polyFn P) 1) *
        (∏ j : Fin 2, ratSubClear F0₀ F0₁ xu ((lowerA4 (polyFn P) (rs j)).degreeOf xu) (lowerA4 (polyFn P) (rs j))) *
        (∏ j : Fin 2, ratSubClear F0₀ F0₁ xu
          ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf xu)
          (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))))
      have hH_ne : H ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hF0₁_ne (ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxu_F0 hF0_nd_A1))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦
            ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxu_F0 (hF0_nd_L234 (rs j) (hrs_ne j).1 (hrs_ne j).2.1).1))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦
            ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxu_F0 ((hF0_nd_L234 (rs j) (hrs_ne j).1 (hrs_ne j).2.1).2 (ss j)))
      set R01 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R)
      have hR01_van (a : InitialData 4 K) (haH : eval a H ≠ 0) :
          eval (update (update (uProf P (update a xu (-eval a F0₀ / eval a F0₁)) u) (upSlot u 0) 0)
            (upSlot u 1) 0) R01 = 0 := by
        dsimp only [H] at haH; simp only [map_mul, map_prod] at haH
        have h1 := left_ne_zero_of_mul haH
        have h2 := left_ne_zero_of_mul h1
        have hF0₁ : eval a F0₁ ≠ 0 := left_ne_zero_of_mul h2
        set a' := update a xu (-eval a F0₀ / eval a F0₁)
        have hA1' : eval a' (lowerA4 (polyFn P) 1) ≠ 0 := by
          have hc := right_ne_zero_of_mul h2; rw [eval_ratSubClear F0₀ F0₁ xu le_rfl a hF0₁] at hc
          exact right_ne_zero_of_mul hc
        have hA' : ∀ k : Fin 5, k ≠ u → k ≠ 0 → eval a' (lowerA4 (polyFn P) k) ≠ 0 := fun k hku hk0 ↦ by
          by_cases hk1 : k = 1
          · subst hk1; exact hA1'
          · rcases hrs_surj k hk0 hk1 hku with rfl | rfl
            · have hAj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) 0 (Finset.mem_univ 0)
              rw [eval_ratSubClear F0₀ F0₁ xu le_rfl a hF0₁] at hAj; exact right_ne_zero_of_mul hAj
            · have hAj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) 1 (Finset.mem_univ 1)
              rw [eval_ratSubClear F0₀ F0₁ xu le_rfl a hF0₁] at hAj; exact right_ne_zero_of_mul hAj
        obtain ⟨q, hq⟩ := hdvd
        have hF0_0 : eval a' F0 = 0 := eval_ratSub_self hF0_deg a hF0₁
        have hcl0 : eval a' (clearedUpperZero P u 0 R) = 0 := by rw [hq, map_mul, hF0_0, zero_mul]
        rw [eval_clearedUpperZero hu0.symm hRdeg a' hA'] at hcl0
        have hR_0 := (mul_eq_zero.mp hcl0).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1)
        obtain ⟨qF, hqF⟩ := hF_dvd
        have hB1_0 : eval a' (lowerB4 (polyFn P) 1) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hqF, map_mul, map_mul, ← hF0_eq_F1, hF0_0, zero_mul]
        have hZ1_0 : uProf P a' u (upSlot u 1) = 0 := by
          rw [uProf_upSlot P a' hu1.symm]; unfold lowerZ; simp only [Function.comp_id]; rw [hB1_0, neg_zero, zero_div]
        have hupd : update (update (uProf P a' u) (upSlot u 0) 0) (upSlot u 1) 0 = update (uProf P a' u) (upSlot u 0) 0 := by
          have hv : update (uProf P a' u) (upSlot u 0) 0 (upSlot u 1) = 0 := by
            rw [update_of_ne (fun h1 ↦ (by decide : (1 : Fin 5) ≠ 0) (upSlot_injective u hu1.symm hu0.symm h1)), hZ1_0]
          funext w; by_cases hw : w = upSlot u 1
          · subst hw; rw [update_self, hv]
          · rw [update_of_ne hw]
        have hupd2 : update (update (update (update (uProf P a' u) (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u 0) 0) (upSlot u 1) 0 =
            update (uProf P a' u) (upSlot u 0) 0 := by
          rw [hupd, update_idem, hupd]
        rw [show R01 = evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R) from rfl,
          eval_evalZeroVar, eval_evalZeroVar,
          show w3Sub 0 = upSlot u 0 by rcases hu with rfl | rfl | rfl <;> decide,
          show w3Sub 1 = upSlot u 1 by rcases hu with rfl | rfl | rfl <;> decide,
          hupd2]
        exact hR_0
      have hmob (p : Polynomial K) (α β γ δ : K) (hdet : α * δ - β * γ ≠ 0) (q : Polynomial K)
          (hq : q ≠ 0)
          (hp : ∀ t : K, q.eval t ≠ 0 → α * t + β ≠ 0 → p.eval (-(γ * t + δ) / (α * t + β)) = 0) :
          p = 0 := by
        by_contra hp_ne
        let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
        let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
        have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := fun h0 ↦ by
          have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
          have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
          simp at hc0 hc1; exact hdet (by rw [hc0, hc1]; ring)
        have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
          refine ⟨fun h0 ↦ ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))),
            fun h0 ↦ ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr (by simpa using h0))))⟩
        have hinj : Set.InjOn f {t : K | t ∉ bad} := by
          intro t₁ ht₁ t₂ ht₂ heq
          have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
          dsimp only [f] at heq
          have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
            rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (α * δ - β * γ) * (t₁ - t₂) = 0 by linear_combination hcross)).resolve_left hdet)
        have hsub : f '' {t : K | t ∉ bad} ⊆ (p.roots.toFinset : Set K) := by
          rintro z ⟨t, ht, rfl⟩
          have hg := hgood t ht
          exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
        exact (((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj)
          ((Finset.finite_toSet p.roots.toFinset).subset hsub)
      let toUni (a : InitialData 4 K) (v : InitialVertex 4) (S : MvPolynomial (InitialVertex 4) K) : Polynomial K :=
        aeval (fun w ↦ if w = v then Polynomial.X else Polynomial.C (a w)) S
      have hev_toUni (a : InitialData 4 K) (v : InitialVertex 4) (S : MvPolynomial (InitialVertex 4) K)
          (t : K) : (toUni a v S).eval t = eval (update a v t) S := by
        dsimp only [toUni]
        induction S using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
          by_cases hw : w = v
          · subst hw; simp
          · simp [hw]
      have hF0₀_upd (a : InitialData 4 K) (j : Fin 2) (t : K) : eval (update a (es j) t) F0₀ = eval a F0₀ :=
        eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_F0 j (vars_evalZeroVar_subset xu F0 hw))
      have hF0₁_upd (a : InitialData 4 K) (j : Fin 2) (t : K) : eval (update a (es j) t) F0₁ = eval a F0₁ :=
        eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_F0 j (vars_pderiv_subset xu F0 hw))
      have h1step (j : Fin 2) (b : InitialData 4 K) (hbH : eval b H ≠ 0) (S : MvPolynomial NonTop4 K)
          (hS : ∀ t : K, eval (update b (es j) t) H ≠ 0 →
            eval (update (update (uProf P (update (update b (es j) t) xu
              (-eval (update b (es j) t) F0₀ / eval (update b (es j) t) F0₁)) u) (upSlot u 0) 0)
              (upSlot u 1) 0) S = 0) (z : K) :
          eval (update (update (update (uProf P (update b xu (-eval b F0₀ / eval b F0₁)) u)
            (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u (rs j)) z) S = 0 := by
        set b' := update b xu (-eval b F0₀ / eval b F0₁)
        have hbH' := hbH; dsimp only [H] at hbH'; simp only [map_mul, map_prod] at hbH'
        have hbF0₁ : eval b F0₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH'))
        have hbWcl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbH') j (Finset.mem_univ j)
        rw [eval_ratSubClear F0₀ F0₁ xu le_rfl b hbF0₁] at hbWcl
        have hbW_ne : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) ≠ 0 := right_ne_zero_of_mul hbWcl
        have he_eq : es j = lowerInitSub (rs j) (ss j) := (hes_prop j).2.2.1
        set α := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topASub P))
        set β := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topASub P))
        set γ := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topBSub P))
        set δ := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topBSub P))
        have hdet : α * δ - β * γ ≠ 0 := by
          have hWeq : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) = α * δ - β * γ := by
            rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
            have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j))) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
            have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j))) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
            simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
          rwa [← hWeq]
        let q : Polynomial K := toUni b (es j) H
        have hq_ne : q ≠ 0 := fun h0 ↦ hbH (by
          have hev := congrArg (Polynomial.eval (b (es j))) h0
          rw [Polynomial.eval_zero, hev_toUni, update_eq_self] at hev; exact hev)
        let p : Polynomial K :=
          aeval (fun w ↦ if w = upSlot u (rs j) then Polynomial.X
            else Polynomial.C (update (update (uProf P b' u) (upSlot u 0) 0) (upSlot u 1) 0 w)) S
        have hev_p (zval : K) : p.eval zval =
            eval (update (update (update (uProf P b' u) (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u (rs j)) zval) S := by
          dsimp only [p]; clear hS
          induction S using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = upSlot u (rs j)
            · subst hw; simp
            · simp [hw]
        have hp0 : p = 0 := hmob p α β γ δ hdet q hq_ne fun t hqt _ ↦ by
          rw [hev_toUni] at hqt
          have hb't : update (update b (es j) t) xu
              (-eval (update b (es j) t) F0₀ / eval (update b (es j) t) F0₁) = update b' (es j) t := by
            rw [hF0₀_upd b j t, hF0₁_upd b j t, update_comm (hes_ne_xu j)]
          have hcomp : update b' (es j) t ∘ lowerInitSub (rs j) = update (b' ∘ lowerInitSub (rs j)) (ss j) t := by
            funext w
            by_cases hw : w = ss j
            · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
            · rw [comp_apply, update_of_ne (fun he ↦ hw (lowerInitSub_injective (rs j) (he.trans he_eq))),
                update_of_ne hw, comp_apply]
          have hAt : eval (update b' (es j) t) (lowerA4 (polyFn P) (rs j)) = α * t + β := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topASub P)) = α :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (ss j)) hw)
            have hez : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topASub P)) = β :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) (topASub P) hw)
            rw [h1, hpd, hez]; ring
          have hBt : eval (update b' (es j) t) (lowerB4 (polyFn P) (rs j)) = γ * t + δ := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topBSub P)) = γ :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (ss j)) hw)
            have hez : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topBSub P)) = δ :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) (topBSub P) hw)
            rw [h1, hpd, hez]; ring
          have hprof_eq : update (update (uProf P (update b' (es j) t) u) (upSlot u 0) 0) (upSlot u 1) 0 =
              update (update (update (uProf P b' u) (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u (rs j))
                (-(γ * t + δ) / (α * t + β)) := by
            funext w
            by_cases hw1 : w = upSlot u 1
            · subst hw1
              have hne : upSlot u 1 ≠ upSlot u (rs j) := fun h1 ↦
                (hrs_ne j).2.1 (upSlot_injective u hu1.symm (hrs_ne j).2.2 h1).symm
              rw [update_self, update_of_ne hne, update_self]
            · rw [update_of_ne hw1]
              by_cases hw0 : w = upSlot u 0
              · subst hw0
                have hne : upSlot u 0 ≠ upSlot u (rs j) := fun h1 ↦
                  (hrs_ne j).1 (upSlot_injective u hu0.symm (hrs_ne j).2.2 h1).symm
                rw [update_self, update_of_ne hne, update_of_ne hw1, update_self]
              · rw [update_of_ne hw0, uProf_update_of_bit_false hMA b' u (es j) (hes_prop j).2.1 t w]
                by_cases hw : Cube.weight (Fin.insertNth u true w.1) < 4
                · rw [dite_eq_left hw]
                  have hne : w ≠ upSlot u (rs j) := fun h1 ↦ not_lt_upSlot (hrs_ne j).2.2 (h1 ▸ hw)
                  rw [update_of_ne hne, update_of_ne hw1, update_of_ne hw0]
                · rw [dite_eq_right hw]
                  obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hw
                  set k := missCoord (Fin.insertNth u true w.1)
                  by_cases hkr : k = rs j
                  · have hpk : (es j).1 k = false := by rw [hkr, he_eq]; exact lowerInitSub_bit_self (rs j) (ss j)
                    rw [ite_eq_left hpk, heq, hkr, update_self]; unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
                  · have hpk : (es j).1 k = true := (hes_prop j).2.2.2 k hku hkr
                    rw [ite_eq_right (by rw [hpk]; exact (fun h ↦ Bool.noConfusion h))]
                    have hne : w ≠ upSlot u (rs j) := fun h1 ↦
                      hkr (upSlot_injective u hku (hrs_ne j).2.2 (heq.symm.trans h1))
                    rw [update_of_ne hne, update_of_ne hw1, update_of_ne hw0, heq, uProf_upSlot P b' hku]
          rw [hev_p, ← hprof_eq, ← hb't]; exact hS t hqt
        rw [← hev_p, hp0, Polynomial.eval_zero]
      have hsweep (a : InitialData 4 K) (haH : eval a H ≠ 0) (z₀ z₁ : K) :
          eval (update (update (update (update (uProf P (update a xu (-eval a F0₀ / eval a F0₁)) u)
            (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u (rs 0)) z₀) (upSlot u (rs 1)) z₁) R01 = 0 := by
        have hstep1 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
            eval (update (update (update (uProf P (update b xu (-eval b F0₀ / eval b F0₁)) u)
              (upSlot u 0) 0) (upSlot u 1) 0) (upSlot u (rs 1)) z₁) R01 = 0 :=
          h1step 1 b hbH R01 (fun t htH ↦ hR01_van (update b (es 1) t) htH) z₁
        let Q1 : MvPolynomial NonTop4 K := aeval (update X (upSlot u (rs 1)) (C z₁)) R01
        have hev_Q1 (f : NonTop4 → K) : eval f Q1 = eval (update f (upSlot u (rs 1)) z₁) R01 := by
          dsimp only [Q1]
          induction R01 using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, eval_X, hp₁]
            by_cases hw : w = upSlot u (rs 1)
            · subst hw; simp
            · simp [hw]
        have hstep0 := h1step 0 a haH Q1 (fun t htH ↦ by rw [hev_Q1]; exact hstep1 (update a (es 0) t) htH) z₀
        rw [hev_Q1] at hstep0; exact hstep0
      obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hH_ne
      let emb (f : NonTop4 → K) : InitialData 4 K := fun x ↦
        if hx : x.1 u = true then f ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
        else a₀ x
      let H_on_f : MvPolynomial NonTop4 K :=
        aeval (fun x : InitialVertex 4 ↦
          if hx : x.1 u = true then X ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
          else C (a₀ x)) H
      have hev_Hf (f : NonTop4 → K) : eval f H_on_f = eval (emb f) H := by
        dsimp only [H_on_f, emb]
        induction H using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | mul_X p₁ x hp₁ =>
          simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hx : x.1 u = true <;> simp [hx]
      have hHf_ne : H_on_f ≠ 0 := by
        intro h0
        let f₀ : NonTop4 → K := fun w ↦
          if hw : Cube.weight (Fin.insertNth u true w.1) < 4 then a₀ ⟨Fin.insertNth u true w.1, hw⟩ else 0
        have hev := congrArg (MvPolynomial.eval f₀) h0; rw [map_zero, hev_Hf] at hev
        have hemb : emb f₀ = a₀ := by
          funext x; dsimp only [emb, f₀]
          by_cases hx : x.1 u = true
          · rw [dite_eq_left hx]
            have hx_eq : Fin.insertNth u true (Fin.removeNth u x.1) = x.1 := insertNth_removeNth_of_eq u true x.1 hx
            have hlt : Cube.weight (Fin.insertNth u true (Fin.removeNth u x.1)) < 4 := by rw [hx_eq]; exact x.2
            rw [dite_eq_left hlt]; exact congrArg a₀ (Subtype.ext hx_eq)
          · rw [dite_eq_right hx]
        rw [hemb] at hev; exact ha₀ hev
      apply hR01
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := H_on_f) hHf_ne fun f hf ↦ ?_
      rw [hev_Hf] at hf
      have hsw := hsweep (emb f) hf (f (upSlot u (rs 0))) (f (upSlot u (rs 1)))
      have hcongr : eval f R01 = eval (update (update (update (update (uProf P
          (update (emb f) xu (-eval (emb f) F0₀ / eval (emb f) F0₁)) u)
          (upSlot u 0) 0) (upSlot u 1) 0)
          (upSlot u (rs 0)) (f (upSlot u (rs 0)))) (upSlot u (rs 1)) (f (upSlot u (rs 1)))) R01 := by
        refine eval_congr_vars fun w hw ↦ ?_
        have hw0 : w ≠ upSlot u 0 := fun h1 ↦ by
          rw [show upSlot u 0 = w3Sub 0 by rcases hu with rfl | rfl | rfl <;> decide] at h1
          dsimp only [R01] at hw
          exact notMem_vars_evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R) (h1 ▸ hw)
        have hw1 : w ≠ upSlot u 1 := fun h1 ↦ by
          rw [show upSlot u 1 = w3Sub 1 by rcases hu with rfl | rfl | rfl <;> decide] at h1
          dsimp only [R01] at hw
          exact notMem_vars_evalZeroVar (w3Sub 1) R (vars_evalZeroVar_subset (w3Sub 0) (evalZeroVar (w3Sub 1) R) (h1 ▸ hw))
        by_cases hwr1 : w = upSlot u (rs 1)
        · subst hwr1; rw [update_self]
        · rw [update_of_ne hwr1]
          by_cases hwr0 : w = upSlot u (rs 0)
          · subst hwr0; rw [update_self]
          · rw [update_of_ne hwr0, update_of_ne hw1, update_of_ne hw0]
            have hlt := hall_lt w hw0 hw1 hwr0 hwr1
            have hx_ne : xu ≠ ⟨Fin.insertNth u true w.1, hlt⟩ := fun heq ↦ by
              have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 u) heq
              simp only [Fin.insertNth_apply_same] at hb; rw [hxu_bitu] at hb; exact (fun h ↦ Bool.noConfusion h) hb
            rw [uProf_of_lt P _ u w hlt, update_of_ne hx_ne.symm]
            dsimp only [emb]; rw [dite_eq_left (v5_insertNth_same u true w.1)]
            exact (congrArg f (Subtype.ext (v5_removeNth_insertNth u true w.1))).symm
      rw [hcongr, hsw]
    by_cases hA01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) ≠ 0
    · exact Or.inl (hR_nd (topASub P) hAdeg hA01)
    · push Not at hA01
      exact Or.inr (hR_nd (topBSub P) hBdeg (fun hB01 ↦ hNotBoth01 ⟨hA01, hB01⟩))
  -- Part 2: `W_{upSlot 1 u}|_{y₀=0} = 0` via `edgeY5 1 u`!
  refine ⟨hUu_nd, ?_⟩
  obtain ⟨v0, hv0F⟩ := vars_nonempty_of_irreducible hF_irr
  have hv0b : v0.1 0 = false := hF_bit0 v0 hv0F
  set p := edgeY5 1 u hu1.symm
  have hp0 : p.1 0 = true := (by decide : ∀ (u' : Fin 5) (h' : (1 : Fin 5) ≠ u'), u' = 2 ∨ u' = 3 ∨ u' = 4 → (edgeY5 1 u' h').1 0 = true) u hu1.symm hu
  have hp1 : p.1 1 = false := (by decide : ∀ (u' : Fin 5) (h' : (1 : Fin 5) ≠ u'), u' = 2 ∨ u' = 3 ∨ u' = 4 → (edgeY5 1 u' h').1 1 = false) u hu1.symm hu
  have hpu : p.1 u = false := (by decide : ∀ (u' : Fin 5) (h' : (1 : Fin 5) ≠ u'), u' = 2 ∨ u' = 3 ∨ u' = 4 → (edgeY5 1 u' h').1 u' = false) u hu1.symm hu
  have hp_other : ∀ r : Fin 5, r ≠ 1 → r ≠ u → p.1 r = true := (by decide : ∀ (u' : Fin 5) (h' : (1 : Fin 5) ≠ u'), u' = 2 ∨ u' = 3 ∨ u' = 4 → ∀ r : Fin 5, r ≠ 1 → r ≠ u' → (edgeY5 1 u' h').1 r = true) u hu1.symm hu
  have hp_not_F0 : p ∉ F0.vars := fun hm ↦ by
    have hb := (hF0_bit01 p hm).1; rw [hp0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
  set xstar := lowerInitSub 0 v0
  have hxF0 : xstar ∈ F0.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 0) F v0).mpr hv0F
  have hF0_deg : F0.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 0) v0).le.trans (hF_deg v0)
  have hcore (R : MvPolynomial NonTop4 K) (hR : R = topASub P ∨ R = topBSub P)
      (hR_nd : ¬ F0 ∣ clearedUpperZero P u 0 R) :
      evalZeroVar (w3Sub 0) (wronskianSub P (upSlot 1 u)) = 0 := by
    set s_u : NonTop4 := w3Sub (dIdx5 u 1 hu1.symm)
    have hp_eq : p = lowerInitSub u s_u := (by decide : ∀ (u' : Fin 5) (h' : (1 : Fin 5) ≠ u'), u' = 2 ∨ u' = 3 ∨ u' = 4 → edgeY5 1 u' h' = lowerInitSub u' (w3Sub (dIdx5 u' 1 h'))) u hu1.symm hu
    have hG_nd : ¬ F0 ∣ (lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 *
        clearedUpperZero P u 0 R * rename (lowerInitSub u) (wronskianSub P s_u)) := by
      intro hd
      rcases hF0_prime.dvd_or_dvd hd with hd1 | hdW
      · rcases hF0_prime.dvd_or_dvd hd1 with hd2 | hdR
        · rcases hF0_prime.dvd_or_dvd hd2 with hdA0 | hdA1
          · exact hF0_nd_A0 hdA0
          · exact hF0_nd_A1 hdA1
        · exact hR_nd hdR
      · exact (hF0_nd_L234 u hu0 hu1).2 s_u hdW
    have h0 := eq_zero_of_eval_upperZero_on_F_nd h hF_irr hF_dvd (m := 0) (u := 1) (by decide)
      hv0F (by simpa [show dIdx5 0 1 (by decide) = 0 by decide] using hv0b)
      (fun r hr0 hr1 ↦ ⟨(hF0_nd_L234 r hr0 hr1).1, fun _ ↦ (hF0_nd_L234 r hr0 hr1).2 _⟩)
      (G := lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 *
        clearedUpperZero P u 0 R * rename (lowerInitSub u) (wronskianSub P s_u))
      hG_nd (wronskianSub P (upSlot 1 u)) fun a hF1 hA' hG' ↦ by
        set F0₀ := evalZeroVar xstar F0
        set F0₁ := pderiv xstar F0
        set a' := update a xstar (-eval a F0₀ / eval a F0₁)
        have hF0_0 : eval a' F0 = 0 := eval_ratSub_self hF0_deg a hF1
        have hG1 := left_ne_zero_of_mul (by simpa only [map_mul] using hG')
        have hWu_ne := right_ne_zero_of_mul (by simpa only [map_mul] using hG')
        have hG2 := left_ne_zero_of_mul hG1
        have hRu_cl := right_ne_zero_of_mul hG1
        have hA0' := left_ne_zero_of_mul hG2
        have hA1' := right_ne_zero_of_mul hG2
        have hAall : ∀ k : Fin 5, eval a' (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦ by
          by_cases hk0 : k = 0
          · subst hk0; exact hA0'
          · by_cases hk1 : k = 1
            · subst hk1; exact hA1'
            · exact hA' k hk1
        have hZ0_0 : lowerZ P id a' 0 = 0 := by
          unfold lowerZ; simp only [Function.comp_id]; obtain ⟨q, hq⟩ := hF_dvd
          have hB0 : eval a' (lowerB4 (polyFn P) 0) = 0 := by
            rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hF0_0, zero_mul]
          rw [hB0, neg_zero, zero_div]
        have hZ1_0 : lowerZ P id a' 1 = 0 := by
          unfold lowerZ; simp only [Function.comp_id]; obtain ⟨q, hq⟩ := hF_dvd
          have hB1 : eval a' (lowerB4 (polyFn P) 1) = 0 := by
            rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, ← hF0_eq_F1, hF0_0, zero_mul]
          rw [hB1, neg_zero, zero_div]
        have hRu_ne : eval (uProf P a' u) R ≠ 0 := by
          have hRdeg : ∀ w, R.degreeOf w ≤ 1 := hR.elim (fun hr ↦ hr ▸ hAdeg) (fun hr ↦ hr ▸ hBdeg)
          rw [eval_clearedUpperZero hu0.symm hRdeg a' (fun k _ _ ↦ hAall k)] at hRu_cl
          have hne := right_ne_zero_of_mul hRu_cl
          have hz : uProf P a' u (upSlot u 0) = 0 := by rw [uProf_upSlot P a' hu0.symm, hZ0_0]
          exact eval_ne_zero_of_update_zero hz hne
        let Qall : MvPolynomial (InitialVertex 4) K := ∏ k : Fin 5, lowerA4 (polyFn P) k
        let q : Polynomial K := aeval (fun w ↦ if w = p then Polynomial.X else Polynomial.C (a' w)) Qall
        have hev_q (t : K) : q.eval t = eval (update a' p t) Qall := by
          dsimp only [q]
          induction Qall using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = p
            · subst hw; simp
            · simp [hw]
        have hq_ne : q ≠ 0 := fun h0 ↦ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAall k) (by
          have hev := congrArg (Polynomial.eval (a' p)) h0
          rw [Polynomial.eval_zero, hev_q, update_eq_self, map_prod] at hev; exact hev)
        set α := eval (a' ∘ lowerInitSub u) (pderiv s_u (topASub P))
        set β := eval (a' ∘ lowerInitSub u) (evalZeroVar s_u (topASub P))
        set γ := eval (a' ∘ lowerInitSub u) (pderiv s_u (topBSub P))
        set δ := eval (a' ∘ lowerInitSub u) (evalZeroVar s_u (topBSub P))
        have hdet : α * δ - β * γ ≠ 0 := by
          have hWeq : eval a' (rename (lowerInitSub u) (wronskianSub P s_u)) = α * δ - β * γ := by
            rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
            have hAev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub u)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg s_u))
            have hBev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub u)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg s_u))
            simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
          rwa [← hWeq]
        let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
        have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := fun h0 ↦ by
          have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
          have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
          simp at hc0 hc1; exact hdet (by rw [hc0, hc1]; ring)
        let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
        have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
          refine ⟨fun h0 ↦ ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))),
            fun h0 ↦ ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr (by simpa using h0))))⟩
        have hinj : Set.InjOn f {t : K | t ∉ bad} := by
          intro t₁ ht₁ t₂ ht₂ heq
          have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
          dsimp only [f] at heq
          have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
            rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (α * δ - β * γ) * (t₁ - t₂) = 0 by linear_combination hcross)).resolve_left hdet)
        have hinf : (f '' {t : K | t ∉ bad}).Infinite :=
          ((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj
        have hex_t : ∃ t : K, t ∉ bad ∧ f t ≠ uProf P a' 1 (upSlot 1 u) := by
          by_contra hall; push Not at hall
          exact hinf ((Set.finite_singleton _).subset (by rintro z ⟨t, ht, rfl⟩; exact Set.mem_singleton_iff.mpr (hall t ht)))
        obtain ⟨t, ht_not, hft_ne⟩ := hex_t
        have hAt_all : ∀ k : Fin 5, eval (update a' p t) (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦ by
          have hqt := (hgood t ht_not).1; rw [hev_q] at hqt
          exact Finset.prod_ne_zero_iff.mp (by simpa [Qall, map_prod] using hqt) k (Finset.mem_univ k)
        have hF0_t : eval (update a' p t) F0 = 0 := by
          have hc : eval (update a' p t) F0 = eval a' F0 :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp_not_F0 hw)
          rw [hc, hF0_0]
        have hZ1_t : lowerZ P id (update a' p t) 1 = 0 := by
          unfold lowerZ; simp only [Function.comp_id]; obtain ⟨qF, hqF⟩ := hF_dvd
          have hB1 : eval (update a' p t) (lowerB4 (polyFn P) 1) = 0 := by
            rw [lowerB4_eq_rename_topBSub hMA, hqF, map_mul, map_mul, ← hF0_eq_F1, hF0_t, zero_mul]
          rw [hB1, neg_zero, zero_div]
        have hu_eq : uProf P (update a' p t) u = uProf P a' u := by
          funext w
          rw [uProf_update_of_bit_false hMA a' u p hpu t w]
          by_cases hlt : Cube.weight (Fin.insertNth u true w.1) < 4
          · rw [dite_eq_left hlt]
          · rw [dite_eq_right hlt]
            obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hlt
            set k := missCoord (Fin.insertNth u true w.1)
            by_cases hk1 : k = 1
            · rw [hk1, ite_eq_left hp1, hZ1_t, heq, hk1, uProf_upSlot P a' hu1.symm, hZ1_0]
            · rw [ite_eq_right (by rw [hp_other k hk1 hku]; exact (fun h ↦ Bool.noConfusion h)), heq, uProf_upSlot P a' hku]
        have hZu_t : lowerZ P id (update a' p t) u = f t := by
          have hcomp : update a' p t ∘ lowerInitSub u = update (a' ∘ lowerInitSub u) s_u t := by
            funext w
            by_cases hw : w = s_u
            · subst hw; rw [comp_apply, ← hp_eq, update_self, update_self]
            · simp only [comp_apply]; rw [update_of_ne (fun he ↦ hw (lowerInitSub_injective u (he.trans hp_eq))), update_of_ne hw]; rfl
          have hAt : eval (update a' p t) (lowerA4 (polyFn P) u) = α * t + β := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub u) s_u t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg s_u))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (a' ∘ lowerInitSub u) s_u t) (pderiv s_u (topASub P)) = α :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg s_u) hw)
            have hez : eval (update (a' ∘ lowerInitSub u) s_u t) (evalZeroVar s_u (topASub P)) = β :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar s_u (topASub P) hw)
            rw [h1, hpd, hez]; ring
          have hBt : eval (update a' p t) (lowerB4 (polyFn P) u) = γ * t + δ := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub u) s_u t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg s_u))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (a' ∘ lowerInitSub u) s_u t) (pderiv s_u (topBSub P)) = γ :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg s_u) hw)
            have hez : eval (update (a' ∘ lowerInitSub u) s_u t) (evalZeroVar s_u (topBSub P)) = δ :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar s_u (topBSub P) hw)
            rw [h1, hpd, hez]; ring
          unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
        have hu1_eq : uProf P (update a' p t) 1 = update (uProf P a' 1) (upSlot 1 u) (f t) := by
          funext w
          rw [uProf_update_of_bit_false hMA a' 1 p hp1 t w]
          by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4
          · rw [dite_eq_left hlt, update_of_ne (fun h_u : w = upSlot 1 u ↦ not_lt_upSlot hu1 (h_u ▸ hlt))]
          · rw [dite_eq_right hlt]
            obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hlt
            set k := missCoord (Fin.insertNth 1 true w.1)
            by_cases hku : k = u
            · subst hku; rw [ite_eq_left hpu, hZu_t, heq, update_self]
            · rw [ite_eq_right (by rw [hp_other k hk1 hku]; exact (fun h ↦ Bool.noConfusion h)),
                update_of_ne (fun h1 ↦ hku (upSlot_injective 1 hk1 hu1 (heq.symm.trans h1))),
                heq, uProf_upSlot P a' hk1]
        have hcr0 := cross_uProf h a' hAall 1 u
        have hcr1 := cross_uProf h (update a' p t) hAt_all 1 u
        rw [hu_eq, hu1_eq] at hcr1
        have h2pt_cross : eval (uProf P a' 1) (topASub P) * eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topBSub P) =
            eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topASub P) * eval (uProf P a' 1) (topBSub P) := by
          rcases hR with rfl | rfl
          · have hmul : eval (uProf P a' u) (topASub P) *
                (eval (uProf P a' 1) (topASub P) * eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topBSub P) -
                  eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
              linear_combination
                eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topASub P) * hcr0 - eval (uProf P a' 1) (topASub P) * hcr1
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hRu_ne)
          · have hmul : eval (uProf P a' u) (topBSub P) *
                (eval (uProf P a' 1) (topASub P) * eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topBSub P) -
                  eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
              linear_combination
                eval (update (uProf P a' 1) (upSlot 1 u) (f t)) (topBSub P) * hcr0 - eval (uProf P a' 1) (topBSub P) * hcr1
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hRu_ne)
        have h2pt := eval_wronskianSub_two_point_diff' hMA (upSlot 1 u) (uProf P a' 1) (f t) (uProf P a' 1 (upSlot 1 u))
        rw [update_eq_self] at h2pt
        have hW0 : (f t - uProf P a' 1 (upSlot 1 u)) * eval (uProf P a' 1) (wronskianSub P (upSlot 1 u)) = 0 := by
          linear_combination h2pt - h2pt_cross
        have hres := (mul_eq_zero.mp hW0).resolve_left (sub_ne_zero.mpr hft_ne)
        have hz10 : uProf P a' 1 (upSlot 1 0) = 0 := by rw [uProf_upSlot P a' (by decide : (0 : Fin 5) ≠ 1), hZ0_0]
        exact eval_update_zero_eq_zero hz10 hres
    simpa [show upSlot 1 0 = w3Sub 0 by decide] using h0
  rcases hUu_nd with hA_nd | hB_nd
  · exact hcore (topASub P) (Or.inl rfl) hA_nd
  · exact hcore (topBSub P) (Or.inr rfl) hB_nd

set_option maxHeartbeats 800000 in
/-- Companion helper to `kill_y0_slot_of_bit0_false_F`: propagates a dead `{y₀=0}` slot from `U_{i₀}`
to `U₁` (`upSlot 1 r_tgt`) on `{F(L₀) = F(L₁) = 0}` WITHOUT needing `¬ F0 ∣ W(L₁)`! -/
private theorem propagate_y0_slot_of_bit0_false_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    (hF_bit0 : ∀ v ∈ F.vars, v.1 0 = false)
    (hF_true123 : ∀ d : Fin 4, d ≠ 0 → ∃ v ∈ F.vars, v.1 d = true)
    {i₀ r_tgt : Fin 5} (hi₀ : i₀ = 2 ∨ i₀ = 3 ∨ i₀ = 4) (hrt : r_tgt = 2 ∨ r_tgt = 3 ∨ r_tgt = 4)
    (hne_ir : r_tgt ≠ i₀)
    (hi₀_nd : ¬ rename (lowerInitSub 0) F ∣ clearedUpperZero P i₀ 0 (topASub P) ∨
              ¬ rename (lowerInitSub 0) F ∣ clearedUpperZero P i₀ 0 (topBSub P))
    (p : InitialVertex 4) (hp0 : p.1 0 = true) (hp1 : p.1 1 = false)
    (hpi₀ : p.1 i₀ = false) (hprt : p.1 r_tgt = false)
    (hsrc_dead : ∀ r : Fin 5, r ≠ 0 → r ≠ 1 → r ≠ i₀ → p.1 r = false →
      evalZeroVar (w3Sub 0) (wronskianSub P (upSlot i₀ r)) = 0)
    (hdst_dead : ∀ r : Fin 5, r ≠ 0 → r ≠ 1 → r ≠ r_tgt → p.1 r = false →
      evalZeroVar (w3Sub 0) (wronskianSub P (upSlot 1 r)) = 0) :
    evalZeroVar (w3Sub 0) (wronskianSub P (upSlot 1 r_tgt)) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hi₀0 : i₀ ≠ 0 := by rcases hi₀ with rfl | rfl | rfl <;> decide
  have hi₀1 : i₀ ≠ 1 := by rcases hi₀ with rfl | rfl | rfl <;> decide
  have hrt0 : r_tgt ≠ 0 := by rcases hrt with rfl | rfl | rfl <;> decide
  have hrt1 : r_tgt ≠ 1 := by rcases hrt with rfl | rfl | rfl <;> decide
  have hF0_eq_F1 : rename (lowerInitSub 0) F = rename (lowerInitSub 1) F :=
    rename_eq_of_eq_on_vars fun v hv ↦
      (by decide : ∀ w : NonTop4, w.1 0 = false → lowerInitSub 0 w = lowerInitSub 1 w) v (hF_bit0 v hv)
  set F0 := rename (lowerInitSub 0) F
  have hF0_irr : Irreducible F0 := irreducible_rename_of_injective (lowerInitSub_injective 0) hF_irr
  have hF0_prime : Prime F0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF0_irr
  have hF_deg : ∀ v, F.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hBne hF_dvd v).trans (hBdeg v)
  obtain ⟨v0, hv0F⟩ := vars_nonempty_of_irreducible hF_irr
  have hv0b : v0.1 0 = false := hF_bit0 v0 hv0F
  set xstar := lowerInitSub 0 v0
  have hF0_deg : F0.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 0) v0).le.trans (hF_deg v0)
  have hLr0 (r : Fin 5) (hr0 : r ≠ 0) :
      ¬ F0 ∣ lowerA4 (polyFn P) r ∧
      (r ≠ 1 → ∀ s : NonTop4, ¬ F0 ∣ rename (lowerInitSub r) (wronskianSub P s)) := by
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨by rw [hF0_eq_F1]; exact not_dvd_lowerA4_self h hF_irr hF_dvd 1, fun h1 ↦ absurd rfl h1⟩
    · have hd_ne : dIdx5 0 r hr0 ≠ 0 := by revert r hr0 hr1; decide
      have hex := hF_true123 (dIdx5 0 r hr0) hd_ne
      refine ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true hr0 hex (topASub_ne_zero' h),
        fun _ s ↦ not_dvd_lower_of_exists_bit_true hr0 hex (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
  -- Pick `R1 ∈ {A, B}` nondegenerate on `U₁` (`y₀ = 0`)!
  have hU1_nd : ¬ F0 ∣ clearedUpperZero P 1 0 (topASub P) ∨ ¬ F0 ∣ clearedUpperZero P 1 0 (topBSub P) := by
    by_cases hA0 : evalZeroVar (w3Sub 0) (topASub P) ≠ 0
    · exact Or.inl (not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd (by decide : (1 : Fin 5) ≠ 0) hv0F
        (by simpa [show dIdx5 0 1 (by decide) = 0 by decide] using hv0b)
        (fun r hr0 hr1 ↦ ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩)
        hAdeg (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hA0))
    · push Not at hA0
      have hB0 : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0 := fun hB0 ↦ by
        have hXA : X (w3Sub 0) ∣ topASub P := ⟨pderiv (w3Sub 0) (topASub P), by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 0)); rwa [hA0, add_zero] at h1⟩
        have hXB : X (w3Sub 0) ∣ topBSub P := ⟨pderiv (w3Sub 0) (topBSub P), by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 0)); rwa [hB0, add_zero] at h1⟩
        have hu := (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (w3Sub 0)) hXA hXB
        obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
        have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
        simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01; exact zero_ne_one h01
      exact Or.inr (not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd (by decide : (1 : Fin 5) ≠ 0) hv0F
        (by simpa [show dIdx5 0 1 (by decide) = 0 by decide] using hv0b)
        (fun r hr0 hr1 ↦ ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩)
        hBdeg (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hB0))
  let s_rt : NonTop4 := ⟨Fin.removeNth r_tgt p.1, removeNth_ne_top4V r_tgt p⟩
  have hp_eq : p = lowerInitSub r_tgt s_rt :=
    Subtype.ext (insertNth_removeNth_of_eq r_tgt false p.1 hprt).symm
  have hp_not_F0 : p ∉ F0.vars := fun hm ↦ by
    obtain ⟨v, _, hveq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) F hm)
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) hveq
    rw [lowerInitSub_bit_self 0 v, hp0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
  have hcore (R R1 : MvPolynomial NonTop4 K) (hR : R = topASub P ∨ R = topBSub P)
      (hR1 : R1 = topASub P ∨ R1 = topBSub P)
      (hR_nd : ¬ F0 ∣ clearedUpperZero P i₀ 0 R) (hR1_nd : ¬ F0 ∣ clearedUpperZero P 1 0 R1) :
      evalZeroVar (w3Sub 0) (wronskianSub P (upSlot 1 r_tgt)) = 0 := by
    have hG_nd : ¬ F0 ∣ (lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 *
        clearedUpperZero P i₀ 0 R * clearedUpperZero P 1 0 R1 *
        rename (lowerInitSub r_tgt) (wronskianSub P s_rt)) := by
      intro hd
      rcases hF0_prime.dvd_or_dvd hd with hd1 | hdW
      · rcases hF0_prime.dvd_or_dvd hd1 with hd2 | hdR1
        · rcases hF0_prime.dvd_or_dvd hd2 with hd3 | hdR
          · rcases hF0_prime.dvd_or_dvd hd3 with hdA0 | hdA1
            · exact not_dvd_lowerA4_self h hF_irr hF_dvd 0 hdA0
            · exact (hLr0 1 (by decide)).1 hdA1
          · exact hR_nd hdR
        · exact hR1_nd hdR1
      · exact (hLr0 r_tgt hrt0).2 hrt1 s_rt hdW
    have h0 := eq_zero_of_eval_upperZero_on_F_nd h hF_irr hF_dvd (m := 0) (u := 1) (by decide)
      hv0F (by simpa [show dIdx5 0 1 (by decide) = 0 by decide] using hv0b)
      (fun r hr0 hr1 ↦ ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩)
      (G := lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 *
        clearedUpperZero P i₀ 0 R * clearedUpperZero P 1 0 R1 *
        rename (lowerInitSub r_tgt) (wronskianSub P s_rt))
      hG_nd (wronskianSub P (upSlot 1 r_tgt)) fun a hF1 hA' hG' ↦ by
        set F0₀ := evalZeroVar xstar F0
        set F0₁ := pderiv xstar F0
        set a' := update a xstar (-eval a F0₀ / eval a F0₁)
        have hF0_0 : eval a' F0 = 0 := eval_ratSub_self hF0_deg a hF1
        have hG1 := left_ne_zero_of_mul (by simpa only [map_mul] using hG')
        have hWrt_ne := right_ne_zero_of_mul (by simpa only [map_mul] using hG')
        have hG2 := left_ne_zero_of_mul hG1
        have hR1_cl := right_ne_zero_of_mul hG1
        have hG3 := left_ne_zero_of_mul hG2
        have hRi0_cl := right_ne_zero_of_mul hG2
        have hA0' := left_ne_zero_of_mul hG3
        have hA1' := right_ne_zero_of_mul hG3
        have hAall : ∀ k : Fin 5, eval a' (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦ by
          by_cases hk0 : k = 0; · subst hk0; exact hA0'
          · by_cases hk1 : k = 1; · subst hk1; exact hA1'
            · exact hA' k hk1
        have hZ0_0 : lowerZ P id a' 0 = 0 := by
          unfold lowerZ; simp only [Function.comp_id]; obtain ⟨q, hq⟩ := hF_dvd
          have hB0 : eval a' (lowerB4 (polyFn P) 0) = 0 := by
            rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hF0_0, zero_mul]
          rw [hB0, neg_zero, zero_div]
        have hZ1_0 : lowerZ P id a' 1 = 0 := by
          unfold lowerZ; simp only [Function.comp_id]; obtain ⟨q, hq⟩ := hF_dvd
          have hB1 : eval a' (lowerB4 (polyFn P) 1) = 0 := by
            rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, ← hF0_eq_F1, hF0_0, zero_mul]
          rw [hB1, neg_zero, zero_div]
        have hRi0_ne : eval (uProf P a' i₀) R ≠ 0 := by
          have hRdeg : ∀ w, R.degreeOf w ≤ 1 := hR.elim (fun hr ↦ hr ▸ hAdeg) (fun hr ↦ hr ▸ hBdeg)
          rw [eval_clearedUpperZero hi₀0.symm hRdeg a' (fun k _ _ ↦ hAall k)] at hRi0_cl
          have hne := right_ne_zero_of_mul hRi0_cl
          have hz : uProf P a' i₀ (upSlot i₀ 0) = 0 := by rw [uProf_upSlot P a' hi₀0.symm, hZ0_0]
          exact eval_ne_zero_of_update_zero hz hne
        let Qall : MvPolynomial (InitialVertex 4) K :=
          (∏ k : Fin 5, lowerA4 (polyFn P) k) * clearedUpperZero P i₀ 0 R * clearedUpperZero P 1 0 R1
        let q : Polynomial K := aeval (fun w ↦ if w = p then Polynomial.X else Polynomial.C (a' w)) Qall
        have hev_q (t : K) : q.eval t = eval (update a' p t) Qall := by
          dsimp only [q]
          induction Qall using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = p; · subst hw; simp
            · simp [hw]
        have hq_ne : q ≠ 0 := fun h0 ↦
          mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAall k) hRi0_cl) hR1_cl (by
            have hev := congrArg (Polynomial.eval (a' p)) h0
            rw [Polynomial.eval_zero, hev_q, update_eq_self, map_mul, map_mul, map_prod] at hev; exact hev)
        set α := eval (a' ∘ lowerInitSub r_tgt) (pderiv s_rt (topASub P))
        set β := eval (a' ∘ lowerInitSub r_tgt) (evalZeroVar s_rt (topASub P))
        set γ := eval (a' ∘ lowerInitSub r_tgt) (pderiv s_rt (topBSub P))
        set δ := eval (a' ∘ lowerInitSub r_tgt) (evalZeroVar s_rt (topBSub P))
        have hdet : α * δ - β * γ ≠ 0 := by
          have hWeq : eval a' (rename (lowerInitSub r_tgt) (wronskianSub P s_rt)) = α * δ - β * γ := by
            rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
            have hAev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub r_tgt)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg s_rt))
            have hBev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub r_tgt)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg s_rt))
            simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
          rwa [← hWeq]
        let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
        have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := fun h0 ↦ by
          have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
          have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
          simp at hc0 hc1; exact hdet (by rw [hc0, hc1]; ring)
        let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
        have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
          refine ⟨fun h0 ↦ ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))),
            fun h0 ↦ ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr (by simpa using h0))))⟩
        have hinj : Set.InjOn f {t : K | t ∉ bad} := by
          intro t₁ ht₁ t₂ ht₂ heq
          have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
          dsimp only [f] at heq
          have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
            rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (α * δ - β * γ) * (t₁ - t₂) = 0 by linear_combination hcross)).resolve_left hdet)
        have hinf : (f '' {t : K | t ∉ bad}).Infinite :=
          ((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj
        have hex_t : ∃ t : K, t ∉ bad ∧ f t ≠ uProf P a' 1 (upSlot 1 r_tgt) := by
          by_contra hall; push Not at hall
          exact hinf ((Set.finite_singleton _).subset (by rintro z ⟨t, ht, rfl⟩; exact Set.mem_singleton_iff.mpr (hall t ht)))
        obtain ⟨t, ht_not, hft_ne⟩ := hex_t
        have hqt := (hgood t ht_not).1; rw [hev_q] at hqt
        have hqt1 := left_ne_zero_of_mul (by simpa only [Qall, map_mul] using hqt)
        have hR1_cl_t := right_ne_zero_of_mul (by simpa only [Qall, map_mul] using hqt)
        have hAt_all : ∀ k : Fin 5, eval (update a' p t) (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
          Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using left_ne_zero_of_mul hqt1) k (Finset.mem_univ k)
        have hRi0_cl_t := right_ne_zero_of_mul hqt1
        have hF0_t : eval (update a' p t) F0 = 0 := by
          have hc : eval (update a' p t) F0 = eval a' F0 :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp_not_F0 hw)
          rw [hc, hF0_0]
        have hZ0_t : lowerZ P id (update a' p t) 0 = 0 := by
          unfold lowerZ; simp only [Function.comp_id]; obtain ⟨qF, hqF⟩ := hF_dvd
          have hB0 : eval (update a' p t) (lowerB4 (polyFn P) 0) = 0 := by
            rw [lowerB4_eq_rename_topBSub hMA, hqF, map_mul, map_mul, hF0_t, zero_mul]
          rw [hB0, neg_zero, zero_div]
        have hZ1_t : lowerZ P id (update a' p t) 1 = 0 := by
          unfold lowerZ; simp only [Function.comp_id]; obtain ⟨qF, hqF⟩ := hF_dvd
          have hB1 : eval (update a' p t) (lowerB4 (polyFn P) 1) = 0 := by
            rw [lowerB4_eq_rename_topBSub hMA, hqF, map_mul, map_mul, ← hF0_eq_F1, hF0_t, zero_mul]
          rw [hB1, neg_zero, zero_div]
        have hRi0_t : eval (uProf P (update a' p t) i₀) R ≠ 0 := by
          have hRdeg : ∀ w, R.degreeOf w ≤ 1 := hR.elim (fun hr ↦ hr ▸ hAdeg) (fun hr ↦ hr ▸ hBdeg)
          rw [eval_clearedUpperZero hi₀0.symm hRdeg _ (fun k _ _ ↦ hAt_all k)] at hRi0_cl_t
          have hne := right_ne_zero_of_mul hRi0_cl_t
          have hz : uProf P (update a' p t) i₀ (upSlot i₀ 0) = 0 := by rw [uProf_upSlot P _ hi₀0.symm, hZ0_t]
          exact eval_ne_zero_of_update_zero hz hne
        have hR1_t : eval (uProf P (update a' p t) 1) R1 ≠ 0 := by
          have hR1deg : ∀ w, R1.degreeOf w ≤ 1 := hR1.elim (fun hr ↦ hr ▸ hAdeg) (fun hr ↦ hr ▸ hBdeg)
          rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hR1deg _ (fun k _ _ ↦ hAt_all k)] at hR1_cl_t
          have hne := right_ne_zero_of_mul hR1_cl_t
          have hz : uProf P (update a' p t) 1 (upSlot 1 0) = 0 := by
            rw [uProf_upSlot P _ (by decide : (0 : Fin 5) ≠ 1), hZ0_t]
          exact eval_ne_zero_of_update_zero hz hne
        have hui0_cross : eval (uProf P a' i₀) (topASub P) * eval (uProf P (update a' p t) i₀) (topBSub P) =
            eval (uProf P (update a' p t) i₀) (topASub P) * eval (uProf P a' i₀) (topBSub P) := by
          refine cross_eq_of_dead_diff_on_zeroSlot hMA 0
            (by rw [show w3Sub 0 = upSlot i₀ 0 by rcases hi₀ with rfl | rfl | rfl <;> decide,
              uProf_upSlot P a' hi₀0.symm, hZ0_0])
            (by rw [show w3Sub 0 = upSlot i₀ 0 by rcases hi₀ with rfl | rfl | rfl <;> decide,
              uProf_upSlot P _ hi₀0.symm, hZ0_t])
            fun w hw ↦ ?_
          rw [uProf_update_of_bit_false hMA a' i₀ p hpi₀ t w] at hw
          by_cases hlt : Cube.weight (Fin.insertNth i₀ true w.1) < 4
          · exfalso; apply hw; rw [dite_eq_left hlt]
          · rw [dite_eq_right hlt] at hw
            obtain ⟨heq, hki0⟩ := eq_upSlot_of_not_lt i₀ w hlt
            set k := missCoord (Fin.insertNth i₀ true w.1)
            by_cases hk0 : k = 0
            · exfalso; apply hw; rw [hk0, ite_eq_right (by rw [hp0]; exact (fun h ↦ Bool.noConfusion h)), heq, hk0, uProf_upSlot P a' hi₀0.symm]
            · by_cases hk1 : k = 1
              · exfalso; apply hw; rw [hk1, ite_eq_left hp1, hZ1_t, heq, hk1, uProf_upSlot P a' hi₀1.symm, hZ1_0]
              · by_cases hpk : p.1 k = false
                · rw [heq]; exact hsrc_dead k hk0 hk1 hki0 hpk
                · exfalso; apply hw; rw [ite_eq_right hpk, heq, uProf_upSlot P a' hki0]
        have hZrt_t : uProf P (update a' p t) 1 (upSlot 1 r_tgt) = f t := by
          rw [uProf_upSlot P _ hrt1]
          have hcomp : update a' p t ∘ lowerInitSub r_tgt = update (a' ∘ lowerInitSub r_tgt) s_rt t := by
            funext w
            by_cases hw : w = s_rt
            · subst hw; rw [comp_apply, ← hp_eq, update_self, update_self]
            · simp only [comp_apply]; rw [update_of_ne (fun he ↦ hw (lowerInitSub_injective r_tgt (he.trans hp_eq))), update_of_ne hw]; rfl
          have hAt : eval (update a' p t) (lowerA4 (polyFn P) r_tgt) = α * t + β := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub r_tgt) s_rt t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg s_rt))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (a' ∘ lowerInitSub r_tgt) s_rt t) (pderiv s_rt (topASub P)) = α :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg s_rt) hw)
            have hez : eval (update (a' ∘ lowerInitSub r_tgt) s_rt t) (evalZeroVar s_rt (topASub P)) = β :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar s_rt (topASub P) hw)
            rw [h1, hpd, hez]; ring
          have hBt : eval (update a' p t) (lowerB4 (polyFn P) r_tgt) = γ * t + δ := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub r_tgt) s_rt t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg s_rt))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (a' ∘ lowerInitSub r_tgt) s_rt t) (pderiv s_rt (topBSub P)) = γ :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg s_rt) hw)
            have hez : eval (update (a' ∘ lowerInitSub r_tgt) s_rt t) (evalZeroVar s_rt (topBSub P)) = δ :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar s_rt (topBSub P) hw)
            rw [h1, hpd, hez]; ring
          unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
        have hmid_cross : eval (update (uProf P a' 1) (upSlot 1 r_tgt) (f t)) (topASub P) *
              eval (uProf P (update a' p t) 1) (topBSub P) =
            eval (uProf P (update a' p t) 1) (topASub P) *
              eval (update (uProf P a' 1) (upSlot 1 r_tgt) (f t)) (topBSub P) := by
          refine cross_eq_of_dead_diff_on_zeroSlot hMA 0
            (by rw [show w3Sub 0 = upSlot 1 0 by decide,
              update_of_ne (fun h1 ↦ hrt0 (upSlot_injective 1 (by decide) hrt1 h1).symm),
              uProf_upSlot P a' (by decide : (0 : Fin 5) ≠ 1), hZ0_0])
            (by rw [show w3Sub 0 = upSlot 1 0 by decide, uProf_upSlot P _ (by decide : (0 : Fin 5) ≠ 1), hZ0_t])
            fun w hw ↦ ?_
          by_cases hwrt : w = upSlot 1 r_tgt
          · subst hwrt; exfalso; apply hw; rw [update_self, hZrt_t]
          · rw [update_of_ne hwrt, uProf_update_of_bit_false hMA a' 1 p hp1 t w] at hw
            by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4
            · exfalso; apply hw; rw [dite_eq_left hlt]
            · rw [dite_eq_right hlt] at hw
              obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hlt
              set k := missCoord (Fin.insertNth 1 true w.1)
              by_cases hk0 : k = 0
              · exfalso; apply hw; rw [hk0, ite_eq_right (by rw [hp0]; exact (fun h ↦ Bool.noConfusion h)), heq, hk0, uProf_upSlot P a' (by decide : (0 : Fin 5) ≠ 1)]
              · by_cases hkrt : k = r_tgt
                · exact absurd (heq.trans (hkrt ▸ rfl)) hwrt
                · by_cases hpk : p.1 k = false
                  · rw [heq]; exact hdst_dead k hk0 hk1 hkrt hpk
                  · exfalso; apply hw; rw [ite_eq_right hpk, heq, uProf_upSlot P a' hk1]
        have hcr0 := cross_uProf h a' hAall 1 i₀
        have hcr1 := cross_uProf h (update a' p t) hAt_all 1 i₀
        have hu1_cross : eval (uProf P a' 1) (topASub P) * eval (uProf P (update a' p t) 1) (topBSub P) =
            eval (uProf P (update a' p t) 1) (topASub P) * eval (uProf P a' 1) (topBSub P) := by
          rcases hR with rfl | rfl
          · have hmul : eval (uProf P a' i₀) (topASub P) * eval (uProf P (update a' p t) i₀) (topASub P) *
                (eval (uProf P a' 1) (topASub P) * eval (uProf P (update a' p t) 1) (topBSub P) -
                  eval (uProf P (update a' p t) 1) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
              linear_combination
                -eval (uProf P a' i₀) (topASub P) * eval (uProf P a' 1) (topASub P) * hcr1
                + eval (uProf P (update a' p t) i₀) (topASub P) * eval (uProf P (update a' p t) 1) (topASub P) * hcr0
                + eval (uProf P a' 1) (topASub P) * eval (uProf P (update a' p t) 1) (topASub P) * hui0_cross
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hRi0_ne hRi0_t))
          · have hmul : eval (uProf P a' i₀) (topBSub P) * eval (uProf P (update a' p t) i₀) (topBSub P) *
                (eval (uProf P a' 1) (topASub P) * eval (uProf P (update a' p t) 1) (topBSub P) -
                  eval (uProf P (update a' p t) 1) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
              linear_combination
                eval (uProf P (update a' p t) i₀) (topBSub P) * eval (uProf P (update a' p t) 1) (topBSub P) * hcr0
                - eval (uProf P a' i₀) (topBSub P) * eval (uProf P a' 1) (topBSub P) * hcr1
                + eval (uProf P a' 1) (topBSub P) * eval (uProf P (update a' p t) 1) (topBSub P) * hui0_cross
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hRi0_ne hRi0_t))
        have h2pt_cross : eval (uProf P a' 1) (topASub P) * eval (update (uProf P a' 1) (upSlot 1 r_tgt) (f t)) (topBSub P) =
            eval (update (uProf P a' 1) (upSlot 1 r_tgt) (f t)) (topASub P) * eval (uProf P a' 1) (topBSub P) := by
          rcases hR1 with rfl | rfl
          · have hmul : eval (uProf P (update a' p t) 1) (topASub P) *
                (eval (uProf P a' 1) (topASub P) * eval (update (uProf P a' 1) (upSlot 1 r_tgt) (f t)) (topBSub P) -
                  eval (update (uProf P a' 1) (upSlot 1 r_tgt) (f t)) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
              linear_combination
                eval (update (uProf P a' 1) (upSlot 1 r_tgt) (f t)) (topASub P) * hu1_cross
                - eval (uProf P a' 1) (topASub P) * hmid_cross
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hR1_t)
          · have hmul : eval (uProf P (update a' p t) 1) (topBSub P) *
                (eval (uProf P a' 1) (topASub P) * eval (update (uProf P a' 1) (upSlot 1 r_tgt) (f t)) (topBSub P) -
                  eval (update (uProf P a' 1) (upSlot 1 r_tgt) (f t)) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
              linear_combination
                eval (update (uProf P a' 1) (upSlot 1 r_tgt) (f t)) (topBSub P) * hu1_cross
                - eval (uProf P a' 1) (topBSub P) * hmid_cross
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hR1_t)
        have h2pt := eval_wronskianSub_two_point_diff' hMA (upSlot 1 r_tgt) (uProf P a' 1) (f t) (uProf P a' 1 (upSlot 1 r_tgt))
        rw [update_eq_self] at h2pt
        have hW0 : (f t - uProf P a' 1 (upSlot 1 r_tgt)) * eval (uProf P a' 1) (wronskianSub P (upSlot 1 r_tgt)) = 0 := by
          linear_combination h2pt - h2pt_cross
        have hres := (mul_eq_zero.mp hW0).resolve_left (sub_ne_zero.mpr hft_ne)
        have hz10 : uProf P a' 1 (upSlot 1 0) = 0 := by rw [uProf_upSlot P a' (by decide : (0 : Fin 5) ≠ 1), hZ0_0]
        exact eval_update_zero_eq_zero hz10 hres
    simpa [show upSlot 1 0 = w3Sub 0 by decide] using h0
  rcases hi₀_nd with hA | hB <;> rcases hU1_nd with hA1 | hB1
  · exact hcore _ _ (Or.inl rfl) (Or.inl rfl) hA hA1
  · exact hcore _ _ (Or.inl rfl) (Or.inr rfl) hA hB1
  · exact hcore _ _ (Or.inr rfl) (Or.inl rfl) hB hA1
  · exact hcore _ _ (Or.inr rfl) (Or.inr rfl) hB hB1

/-- **Case 3a (`(w₁₂ - w₁₃) ∣ B`):** unconditionally forces `IsBranchII' P`! -/
theorem branchII'_of_w12_sub_w13_dvd_B [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hNotBoth01 : ¬ (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0 ∧
                     evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) = 0))
    (hdvd : (X (w2Sub 1 2 (by decide)) - X (w2Sub 1 3 (by decide))) ∣ topBSub P) :
    IsBranchII' P := by
  set F : MvPolynomial NonTop4 K := X (w2Sub 1 2 (by decide)) - X (w2Sub 1 3 (by decide))
  have hF_irr : Irreducible F := by
    have h1 := irreducible_linear_graph (K := K) (α := (1 : MvPolynomial NonTop4 K))
      (β := -X (w2Sub 1 3 (by decide))) (v := w2Sub 1 2 (by decide))
      one_ne_zero (by simp) (by intro hm; rw [vars_neg, vars_X, Finset.mem_singleton] at hm; exact absurd hm (by decide))
      (fun q hq _ ↦ isUnit_of_dvd_one hq)
    simpa [F, sub_eq_add_neg] using h1
  have hF_vars : F.vars = {w2Sub 1 2 (by decide), w2Sub 1 3 (by decide)} := by
    ext v; constructor
    · intro hv
      have h1 := vars_sub_subset _ hv
      rw [vars_X, vars_X] at h1; simpa using h1
    · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 1 2 (by decide)) F = 1 := by
          simp [F,  pderiv_X_of_ne (by decide : w2Sub 1 3 (by decide) ≠ w2Sub 1 2 (by decide))]
        rw [h1] at hpd; exact one_ne_zero hpd
      · by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 1 3 (by decide)) F = -1 := by
          simp [F,  pderiv_X_of_ne (by decide : w2Sub 1 2 (by decide) ≠ w2Sub 1 3 (by decide))]
        rw [h1] at hpd; exact neg_ne_zero.mpr one_ne_zero hpd
  have hF_bit0 : ∀ v ∈ F.vars, v.1 0 = false := fun v hv ↦ by
    rw [hF_vars] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  have hF_true123 : ∀ d : Fin 4, d ≠ 0 → ∃ v ∈ F.vars, v.1 d = true := fun d hd ↦ by
    fin_cases d
    · exact absurd rfl hd
    · exact ⟨w2Sub 1 2 (by decide), by rw [hF_vars]; simp, by decide⟩
    · exact ⟨w2Sub 1 2 (by decide), by rw [hF_vars]; simp, by decide⟩
    · exact ⟨w2Sub 1 3 (by decide), by rw [hF_vars]; simp, by decide⟩
  have h3 := kill_y0_slot_of_bit0_false_F h hNotBoth01 hF_irr hdvd hF_bit0 hF_true123 (u := 3) (Or.inr (Or.inl rfl))
    ⟨w2Sub 1 3 (by decide), by rw [hF_vars]; simp, by decide⟩
  have h4 := kill_y0_slot_of_bit0_false_F h hNotBoth01 hF_irr hdvd hF_bit0 hF_true123 (u := 4) (Or.inr (Or.inr rfl))
    ⟨w2Sub 1 2 (by decide), by rw [hF_vars]; simp, by decide⟩
  have hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 := by
    simpa [show upSlot 1 3 = w3Sub 2 by decide] using h3.2
  have hW3 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0 := by
    simpa [show upSlot 1 4 = w3Sub 3 by decide] using h4.2
  have hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 := by
    have h0 := propagate_y0_slot_of_bit0_false_F h hF_irr hdvd hF_bit0 hF_true123
      (i₀ := 4) (r_tgt := 2) (Or.inr (Or.inr rfl)) (Or.inl rfl) (by decide) h4.1
      (w2Init 0 3 (by decide)) (by decide) (by decide) (by decide) (by decide)
      (fun r hr0 hr1 hr4 hpr ↦ by
        have hr2 : r = 2 := by revert r hr0 hr1 hr4 hpr; decide
        subst hr2; simpa [show upSlot 4 2 = w3Sub 2 by decide] using hW2)
      (fun r hr0 hr1 hr2 hpr ↦ by
        have hr4 : r = 4 := by revert r hr0 hr1 hr2 hpr; decide
        subst hr4; simpa [show upSlot 1 4 = w3Sub 3 by decide] using hW3)
    simpa [show upSlot 1 2 = w3Sub 1 by decide] using h0
  have hF0_eq_F1 : rename (lowerInitSub 0) F = rename (lowerInitSub 1) F :=
    rename_eq_of_eq_on_vars fun v hv ↦
      (by decide : ∀ w : NonTop4, w.1 0 = false → lowerInitSub 0 w = lowerInitSub 1 w) v (hF_bit0 v hv)
  have hLr0 (r : Fin 5) (hr0 : r ≠ 0) :
      ¬ rename (lowerInitSub 0) F ∣ lowerA4 (polyFn P) r ∧
      (r ≠ 1 → ∀ s : NonTop4, ¬ rename (lowerInitSub 0) F ∣ rename (lowerInitSub r) (wronskianSub P s)) := by
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨by rw [hF0_eq_F1]; exact not_dvd_lowerA4_self h hF_irr hdvd 1, fun h1 ↦ absurd rfl h1⟩
    · have hd_ne : dIdx5 0 r hr0 ≠ 0 := by revert r hr0 hr1; decide
      have hex := hF_true123 (dIdx5 0 r hr0) hd_ne
      refine ⟨by rw [lowerA4_eq_rename_topASub h.multiAffine]; exact not_dvd_lower_of_exists_bit_true hr0 hex (topASub_ne_zero' h),
        fun _ s ↦ not_dvd_lower_of_exists_bit_true hr0 hex (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)⟩
  refine ⟨⟨hW1, hW2, hW3⟩, const_solve_of_all_wronskian_zero_on_y0' h fun v hv0 ↦ ?_⟩
  by_cases hv_f : v.1 0 = false
  · exact phi1_direct_kill_bit0_false h hAs1 hBs1 hW1 hW2 hW3 v hv_f hv0
  · have hv_t : v.1 0 = true := by revert hv_f; cases v.1 0 <;> simp
    have hcases : v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 ∨
        v = w1Sub 0 ∨ v = w2Sub 0 1 (by decide) ∨ v = w2Sub 0 2 (by decide) ∨ v = w2Sub 0 3 (by decide) := by
      revert v hv_t; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hW1
    · exact hW2
    · exact hW3
    · exact direct_kill_on_y0_of_F h hF_irr hdvd hW1 hW2 hW3 (by rw [hF_vars]; simp : w2Sub 1 2 (by decide) ∈ F.vars) (by decide)
        (fun r hr0 ↦ (hLr0 r hr0).1) (fun r hr0 hr1 _ ↦ (hLr0 r hr0).2 hr1 _)
        (i₀ := 3) (by decide) (by decide) h3.1 (w1Sub 0) (by decide) (by decide) (by decide)
    · exact direct_kill_on_y0_of_F h hF_irr hdvd hW1 hW2 hW3 (by rw [hF_vars]; simp : w2Sub 1 2 (by decide) ∈ F.vars) (by decide)
        (fun r hr0 ↦ (hLr0 r hr0).1) (fun r hr0 hr1 _ ↦ (hLr0 r hr0).2 hr1 _)
        (i₀ := 3) (by decide) (by decide) h3.1 (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide)
    · exact direct_kill_on_y0_of_F h hF_irr hdvd hW1 hW2 hW3 (by rw [hF_vars]; simp : w2Sub 1 2 (by decide) ∈ F.vars) (by decide)
        (fun r hr0 ↦ (hLr0 r hr0).1) (fun r hr0 hr1 _ ↦ (hLr0 r hr0).2 hr1 _)
        (i₀ := 4) (by decide) (by decide) h4.1 (w2Sub 0 2 (by decide)) (by decide) (by decide) (by decide)
    · exact direct_kill_on_y0_of_F h hF_irr hdvd hW1 hW2 hW3 (by rw [hF_vars]; simp : w2Sub 1 2 (by decide) ∈ F.vars) (by decide)
        (fun r hr0 ↦ (hLr0 r hr0).1) (fun r hr0 hr1 _ ↦ (hLr0 r hr0).2 hr1 _)
        (i₀ := 3) (by decide) (by decide) h3.1 (w2Sub 0 3 (by decide)) (by decide) (by decide) (by decide)

/-- **Case 3b (`(w₁₂ - w₂₃) ∣ B`):** unconditionally forces `IsBranchII' P`! -/
theorem branchII'_of_w12_sub_w23_dvd_B [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hNotBoth01 : ¬ (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0 ∧
                     evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) = 0))
    (hdvd : (X (w2Sub 1 2 (by decide)) - X (w2Sub 2 3 (by decide))) ∣ topBSub P) :
    IsBranchII' P := by
  set F : MvPolynomial NonTop4 K := X (w2Sub 1 2 (by decide)) - X (w2Sub 2 3 (by decide))
  have hF_irr : Irreducible F := by
    have h1 := irreducible_linear_graph (K := K) (α := (1 : MvPolynomial NonTop4 K))
      (β := -X (w2Sub 2 3 (by decide))) (v := w2Sub 1 2 (by decide))
      one_ne_zero (by simp) (by intro hm; rw [vars_neg, vars_X, Finset.mem_singleton] at hm; exact absurd hm (by decide))
      (fun q hq _ ↦ isUnit_of_dvd_one hq)
    simpa [F, sub_eq_add_neg] using h1
  have hF_vars : F.vars = {w2Sub 1 2 (by decide), w2Sub 2 3 (by decide)} := by
    ext v; constructor
    · intro hv
      have h1 := vars_sub_subset _ hv
      rw [vars_X, vars_X] at h1; simpa using h1
    · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 1 2 (by decide)) F = 1 := by
          simp [F,  pderiv_X_of_ne (by decide : w2Sub 2 3 (by decide) ≠ w2Sub 1 2 (by decide))]
        rw [h1] at hpd; exact one_ne_zero hpd
      · by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 2 3 (by decide)) F = -1 := by
          simp [F,  pderiv_X_of_ne (by decide : w2Sub 1 2 (by decide) ≠ w2Sub 2 3 (by decide))]
        rw [h1] at hpd; exact neg_ne_zero.mpr one_ne_zero hpd
  have hF_bit0 : ∀ v ∈ F.vars, v.1 0 = false := fun v hv ↦ by
    rw [hF_vars] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  have hF_true123 : ∀ d : Fin 4, d ≠ 0 → ∃ v ∈ F.vars, v.1 d = true := fun d hd ↦ by
    fin_cases d
    · exact absurd rfl hd
    · exact ⟨w2Sub 1 2 (by decide), by rw [hF_vars]; simp, by decide⟩
    · exact ⟨w2Sub 1 2 (by decide), by rw [hF_vars]; simp, by decide⟩
    · exact ⟨w2Sub 2 3 (by decide), by rw [hF_vars]; simp, by decide⟩
  have h2 := kill_y0_slot_of_bit0_false_F h hNotBoth01 hF_irr hdvd hF_bit0 hF_true123 (u := 2) (Or.inl rfl)
    ⟨w2Sub 2 3 (by decide), by rw [hF_vars]; simp, by decide⟩
  have h4 := kill_y0_slot_of_bit0_false_F h hNotBoth01 hF_irr hdvd hF_bit0 hF_true123 (u := 4) (Or.inr (Or.inr rfl))
    ⟨w2Sub 1 2 (by decide), by rw [hF_vars]; simp, by decide⟩
  have hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 := by
    simpa [show upSlot 1 2 = w3Sub 1 by decide] using h2.2
  have hW3 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0 := by
    simpa [show upSlot 1 4 = w3Sub 3 by decide] using h4.2
  have hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 := by
    have h0 := propagate_y0_slot_of_bit0_false_F h hF_irr hdvd hF_bit0 hF_true123
      (i₀ := 4) (r_tgt := 3) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by decide) h4.1
      (w2Init 0 2 (by decide)) (by decide) (by decide) (by decide) (by decide)
      (fun r hr0 hr1 hr4 hpr ↦ by
        have hr3 : r = 3 := by revert r hr0 hr1 hr4 hpr; decide
        subst hr3; simpa [show upSlot 4 3 = w3Sub 3 by decide] using hW3)
      (fun r hr0 hr1 hr3 hpr ↦ by
        have hr4 : r = 4 := by revert r hr0 hr1 hr3 hpr; decide
        subst hr4; simpa [show upSlot 1 4 = w3Sub 3 by decide] using hW3)
    simpa [show upSlot 1 3 = w3Sub 2 by decide] using h0
  have hF0_eq_F1 : rename (lowerInitSub 0) F = rename (lowerInitSub 1) F :=
    rename_eq_of_eq_on_vars fun v hv ↦
      (by decide : ∀ w : NonTop4, w.1 0 = false → lowerInitSub 0 w = lowerInitSub 1 w) v (hF_bit0 v hv)
  have hLr0 (r : Fin 5) (hr0 : r ≠ 0) :
      ¬ rename (lowerInitSub 0) F ∣ lowerA4 (polyFn P) r ∧
      (r ≠ 1 → ∀ s : NonTop4, ¬ rename (lowerInitSub 0) F ∣ rename (lowerInitSub r) (wronskianSub P s)) := by
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨by rw [hF0_eq_F1]; exact not_dvd_lowerA4_self h hF_irr hdvd 1, fun h1 ↦ absurd rfl h1⟩
    · have hd_ne : dIdx5 0 r hr0 ≠ 0 := by revert r hr0 hr1; decide
      have hex := hF_true123 (dIdx5 0 r hr0) hd_ne
      refine ⟨by rw [lowerA4_eq_rename_topASub h.multiAffine]; exact not_dvd_lower_of_exists_bit_true hr0 hex (topASub_ne_zero' h),
        fun _ s ↦ not_dvd_lower_of_exists_bit_true hr0 hex (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)⟩
  exact branchII'_of_w3_zero_on_y0_and_F h hAs1 hBs1 hW1 hW2 hW3 hF_irr hdvd
    (by rw [hF_vars]; simp : w2Sub 1 2 (by decide) ∈ F.vars) (by decide)
    (fun r hr0 ↦ (hLr0 r hr0).1) (fun r hr0 hr1 _ ↦ (hLr0 r hr0).2 hr1 _)
    h2.1 (Or.inr rfl) h4.1


set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
/-- Generalized nondegeneracy of `clearedUpperZero P u m R` modulo `F(L_m)` (`m ∈ {0, 1}`):
for each `r ≠ 0, u`, EITHER `F(L₀) ∣ lowerB4 r` (`r ∈ S`, so `Z_r = 0` on `{F(L₀) = 0}`)
OR `L_r` is unkilled (`¬ F(L₀) ∣ W_s(L_r)` for all `s`).
If `F` has a variable `vstar` with `vstar.1 (dIdx5 0 u) = false` (so `lowerInitSub 0 vstar ∉ d_u`),
`¬ F(L₀) ∣ lowerA4 r` for all `r ≠ 0, u`, and specializing `R` at `upSlot u 0 = 0` and
`upSlot u r = 0` (`r ∈ S`) is nonzero, then `¬ F(L₀) ∣ clearedUpperZero P u 0 R`! -/
theorem not_dvd_clearedUpperZero_on_F_general_m [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F : MvPolynomial NonTop4 K}
    (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    {m u : Fin 5} (hm : m = 0 ∨ m = 1) (hum : u ≠ m)
    {vstar : NonTop4} (hvF : vstar ∈ F.vars) (hv_bit : vstar.1 (dIdx5 m u hum) = false)
    (S : Finset (Fin 5))
    (hA_nd : ∀ r : Fin 5, r ≠ m → r ≠ u → ¬ rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r)
    (hS_spec : ∀ r : Fin 5, r ≠ m → r ≠ u →
      if r ∈ S then rename (lowerInitSub m) F ∣ lowerB4 (polyFn P) r
      else ∀ s : NonTop4, ¬ rename (lowerInitSub m) F ∣ rename (lowerInitSub r) (wronskianSub P s))
    {R : MvPolynomial NonTop4 K} (hRdeg : ∀ w, R.degreeOf w ≤ 1)
    (hRspec : aeval (fun w : NonTop4 ↦
      if w = upSlot u m ∨ ∃ r ∈ S, r ≠ m ∧ r ≠ u ∧ w = upSlot u r
      then (0 : MvPolynomial NonTop4 K) else X w) R ≠ 0) :
    ¬ rename (lowerInitSub m) F ∣ clearedUpperZero P u m R := by
  classical
  intro hdvd
  apply hRspec
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hFdeg : ∀ w, F.degreeOf w ≤ 1 := fun w ↦ (degreeOf_dvd_le hBne hF_dvd w).trans (hBdeg w)
  set F0 := rename (lowerInitSub m) F
  set xstar := lowerInitSub m vstar
  have hF0_irr : Irreducible F0 := irreducible_rename_of_injective (lowerInitSub_injective m) hF_irr
  have hF0_deg : F0.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective m) vstar).le.trans (hFdeg vstar)
  have hxF0 : xstar ∈ F0.vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective m) F vstar).mpr hvF
  set F0₀ := evalZeroVar xstar F0
  set F0₁ := pderiv xstar F0
  have hF0₁_ne : F0₁ ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero_of_deg_le_one hF0_deg h0 hxF0
  have hslots : ∃ (rs : Fin 3 → Fin 5) (es : Fin 3 → InitialVertex 4) (ss : Fin 3 → NonTop4),
      (∀ j : Fin 3, rs j ≠ m ∧ rs j ≠ u) ∧
      (∀ j₁ j₂ : Fin 3, rs j₁ = rs j₂ → j₁ = j₂) ∧
      (∀ k : Fin 5, k ≠ m → k ≠ u → ∃ j : Fin 3, rs j = k) ∧
      (∀ j : Fin 3, (es j).1 m = true ∧ (es j).1 u = false ∧
        es j = lowerInitSub (rs j) (ss j) ∧
        ∀ k : Fin 5, k ≠ u → k ≠ rs j → (es j).1 k = true) := by
    rcases hm with rfl | rfl
    · fin_cases u
      · exact absurd rfl hum
      · exact ⟨![2, 3, 4], ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)],
          ![w3Sub 1, w3Sub 1, w3Sub 1], by decide, by decide, by decide, by decide⟩
      · exact ⟨![1, 3, 4], ![edgeY5 2 1 (by decide), edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)],
          ![w3Sub 1, w3Sub 2, w3Sub 2], by decide, by decide, by decide, by decide⟩
      · exact ⟨![1, 2, 4], ![edgeY5 3 1 (by decide), edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)],
          ![w3Sub 2, w3Sub 2, w3Sub 3], by decide, by decide, by decide, by decide⟩
      · exact ⟨![1, 2, 3], ![edgeY5 4 1 (by decide), edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)],
          ![w3Sub 3, w3Sub 3, w3Sub 3], by decide, by decide, by decide, by decide⟩
    · fin_cases u
      · exact ⟨![2, 3, 4], ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)],
          ![w3Sub 0, w3Sub 0, w3Sub 0], by decide, by decide, by decide, by decide⟩
      · exact absurd rfl hum
      · exact ⟨![0, 3, 4], ![edgeY5 2 0 (by decide), edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)],
          ![w3Sub 1, w3Sub 2, w3Sub 2], by decide, by decide, by decide, by decide⟩
      · exact ⟨![0, 2, 4], ![edgeY5 3 0 (by decide), edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)],
          ![w3Sub 2, w3Sub 2, w3Sub 3], by decide, by decide, by decide, by decide⟩
      · exact ⟨![0, 2, 3], ![edgeY5 4 0 (by decide), edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)],
          ![w3Sub 3, w3Sub 3, w3Sub 3], by decide, by decide, by decide, by decide⟩
  obtain ⟨rs, es, ss, hrs_ne, hrs_inj, hrs_surj, hes_prop⟩ := hslots
  have hes_not_F0 (j : Fin 3) : es j ∉ F0.vars := fun hmem ↦ by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) F hmem)
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) hv
    rw [lowerInitSub_bit_self m v, (hes_prop j).1] at hb; exact (fun h ↦ Bool.noConfusion h) hb
  have hes_ne_xstar (j : Fin 3) : es j ≠ xstar := fun heq ↦ hes_not_F0 j (heq ▸ hxF0)
  let Wpoly (j : Fin 3) : MvPolynomial (InitialVertex 4) K :=
    if rs j ∈ S then 1
    else ratSubClear F0₀ F0₁ xstar
      ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf xstar)
      (rename (lowerInitSub (rs j)) (wronskianSub P (ss j)))
  have hWpoly_ne (j : Fin 3) : Wpoly j ≠ 0 := by
    dsimp only [Wpoly]; split_ifs with hmem
    · exact one_ne_zero
    · have hnd := hS_spec (rs j) (hrs_ne j).1 (hrs_ne j).2
      rw [ite_eq_right hmem] at hnd
      exact ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxF0 (hnd (ss j))
  let H : MvPolynomial (InitialVertex 4) K :=
    F0₁ *
    (∏ j : Fin 3, ratSubClear F0₀ F0₁ xstar ((lowerA4 (polyFn P) (rs j)).degreeOf xstar) (lowerA4 (polyFn P) (rs j))) *
    (∏ j : Fin 3, Wpoly j)
  have hH_ne : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero hF0₁_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxF0 (hA_nd (rs j) (hrs_ne j).1 (hrs_ne j).2)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hWpoly_ne j)
  have hmob (p : Polynomial K) (α β γ δ : K) (hdet : α * δ - β * γ ≠ 0) (q : Polynomial K)
      (hq : q ≠ 0)
      (hp : ∀ t : K, q.eval t ≠ 0 → α * t + β ≠ 0 → p.eval (-(γ * t + δ) / (α * t + β)) = 0) :
      p = 0 := by
    by_contra hp_ne
    let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
    let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
    have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
      have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
      simp at hc0 hc1; exact hdet (by rw [hc0, hc1]; ring)
    have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
      have h1 : t ∉ q.roots.toFinset := fun h1 ↦ ht (Finset.mem_union_left _ h1)
      have h2 : t ∉ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset :=
        fun h2 ↦ ht (Finset.mem_union_right _ h2)
      refine ⟨fun h0 ↦ h1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0)),
        fun h0 ↦ h2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr ?_))⟩
      simpa using h0
    have hinj : Set.InjOn f {t : K | t ∉ bad} := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
      dsimp only [f] at heq
      have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
        rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
      have hfac : (α * δ - β * γ) * (t₁ - t₂) = 0 := by linear_combination hcross
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdet)
    have hsub : f '' {t : K | t ∉ bad} ⊆ (p.roots.toFinset : Set K) := by
      rintro z ⟨t, ht, rfl⟩
      have hg := hgood t ht
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
    exact (((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj)
      ((Finset.finite_toSet p.roots.toFinset).subset hsub)
  let toUni (a : InitialData 4 K) (v : InitialVertex 4) (T : MvPolynomial (InitialVertex 4) K) : Polynomial K :=
    aeval (fun w ↦ if w = v then Polynomial.X else Polynomial.C (a w)) T
  have hev_toUni (a : InitialData 4 K) (v : InitialVertex 4) (T : MvPolynomial (InitialVertex 4) K) (t : K) :
      (toUni a v T).eval t = eval (update a v t) T := by
    dsimp only [toUni]
    induction T using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
    | mul_X p₁ w hp₁ =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
      by_cases hw : w = v
      · subst hw; simp
      · simp [hw]
  have hF0₀_upd (a : InitialData 4 K) (j : Fin 3) (t : K) :
      eval (update a (es j) t) F0₀ = eval a F0₀ :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_F0 j (vars_evalZeroVar_subset xstar F0 hw))
  have hF0₁_upd (a : InitialData 4 K) (j : Fin 3) (t : K) :
      eval (update a (es j) t) F0₁ = eval a F0₁ :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_F0 j (vars_pderiv_subset xstar F0 hw))
  have hbase (a : InitialData 4 K) (haH : eval a H ≠ 0) :
      let a' := update a xstar (-eval a F0₀ / eval a F0₁)
      eval (update (uProf P a' u) (upSlot u m) 0) R = 0 := by
    intro a'
    dsimp only [H] at haH; simp only [map_mul, map_prod] at haH
    have hF0₁_a : eval a F0₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul haH)
    have hF0_0 : eval a' F0 = 0 := eval_ratSub_self hF0_deg a hF0₁_a
    have hA_ne (r : Fin 5) (hrm : r ≠ m) (hru : r ≠ u) : eval a' (lowerA4 (polyFn P) r) ≠ 0 := by
      obtain ⟨j, rfl⟩ := hrs_surj r hrm hru
      have hj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul haH)) j (Finset.mem_univ j)
      rw [eval_ratSubClear F0₀ F0₁ xstar le_rfl a hF0₁_a] at hj
      exact right_ne_zero_of_mul hj
    obtain ⟨q, hq⟩ := hdvd
    have hcl0 : eval a' (clearedUpperZero P u m R) = 0 := by rw [hq, map_mul, hF0_0, zero_mul]
    rw [eval_clearedUpperZero hum.symm hRdeg a' (fun k hku hkm ↦ hA_ne k hkm hku)] at hcl0
    have hprod_ne : (∏ k ∈ (Finset.univ.erase u).erase m, eval a' (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦
        hA_ne k (Finset.mem_erase.mp hk).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact (mul_eq_zero.mp hcl0).resolve_left hprod_ne
  let slotVal (j : Fin 3) (z : K) : K := if rs j ∈ S then 0 else z
  have h1step (j : Fin 3) (b : InitialData 4 K) (hbH : eval b H ≠ 0) (T : MvPolynomial NonTop4 K)
      (hT : ∀ t : K, eval (update b (es j) t) H ≠ 0 →
        eval (update (uProf P (update (update b (es j) t) xstar
          (-eval (update b (es j) t) F0₀ / eval (update b (es j) t) F0₁)) u) (upSlot u m) 0) T = 0)
      (z : K) :
      eval (update (update (uProf P (update b xstar (-eval b F0₀ / eval b F0₁)) u) (upSlot u m) 0)
        (upSlot u (rs j)) (slotVal j z)) T = 0 := by
    set b' := update b xstar (-eval b F0₀ / eval b F0₁)
    have hbH' := hbH; dsimp only [H] at hbH'; simp only [map_mul, map_prod] at hbH'
    have hbF0₁ : eval b F0₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hbH')
    have hbF0_0 : eval b' F0 = 0 := eval_ratSub_self hF0_deg b hbF0₁
    by_cases hmem : rs j ∈ S
    · dsimp only [slotVal]; rw [ite_eq_left hmem]
      have hB_dvd := hS_spec (rs j) (hrs_ne j).1 (hrs_ne j).2
      rw [ite_eq_left hmem] at hB_dvd
      obtain ⟨q, hq⟩ := hB_dvd
      have hB0 : eval b' (lowerB4 (polyFn P) (rs j)) = 0 := by rw [hq, map_mul, hbF0_0, zero_mul]
      have hZ0 : lowerZ P id b' (rs j) = 0 := by unfold lowerZ; simp only [Function.comp_id]; rw [hB0, neg_zero, zero_div]
      have hup_ne : upSlot u (rs j) ≠ upSlot u m :=
        fun h1 ↦ (hrs_ne j).1 (upSlot_injective u (hrs_ne j).2 hum.symm h1)
      have hval : update (uProf P b' u) (upSlot u m) 0 (upSlot u (rs j)) = 0 := by
        rw [update_of_ne hup_ne, uProf_upSlot P b' (hrs_ne j).2, hZ0]
      have hupd : update (update (uProf P b' u) (upSlot u m) 0) (upSlot u (rs j)) 0 =
          update (uProf P b' u) (upSlot u m) 0 := by
        funext w; by_cases hw : w = upSlot u (rs j)
        · subst hw; rw [update_self, hval]
        · rw [update_of_ne hw]
      rw [hupd]
      have h0 := hT (b (es j)) (by rwa [update_eq_self])
      rwa [update_eq_self] at h0
    · dsimp only [slotVal]; rw [ite_eq_right hmem]
      have hbWcl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbH') j (Finset.mem_univ j)
      dsimp only [Wpoly] at hbWcl; rw [ite_eq_right hmem] at hbWcl
      rw [eval_ratSubClear F0₀ F0₁ xstar le_rfl b hbF0₁] at hbWcl
      have hbW_ne : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) ≠ 0 := right_ne_zero_of_mul hbWcl
      have he_eq : es j = lowerInitSub (rs j) (ss j) := (hes_prop j).2.2.1
      set α := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topASub P))
      set β := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topASub P))
      set γ := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topBSub P))
      set δ := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topBSub P))
      have hdet : α * δ - β * γ ≠ 0 := by
        have hWeq : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) = α * δ - β * γ := by
          rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
          have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j))) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
          have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j))) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
          simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
        rwa [← hWeq]
      let q : Polynomial K := toUni b (es j) H
      have hq_ne : q ≠ 0 := fun h0 ↦ hbH (by
        have hev := congrArg (Polynomial.eval (b (es j))) h0
        rw [Polynomial.eval_zero, hev_toUni, update_eq_self] at hev; exact hev)
      let p : Polynomial K :=
        aeval (fun w ↦ if w = upSlot u (rs j) then Polynomial.X
          else Polynomial.C (update (uProf P b' u) (upSlot u m) 0 w)) T
      have hev_p (zval : K) : p.eval zval =
          eval (update (update (uProf P b' u) (upSlot u m) 0) (upSlot u (rs j)) zval) T := by
        dsimp only [p]; clear hT
        induction T using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
          by_cases hw : w = upSlot u (rs j)
          · subst hw; simp
          · simp [hw]
      have hp0 : p = 0 := hmob p α β γ δ hdet q hq_ne fun t hqt _ ↦ by
        rw [hev_toUni] at hqt
        have hb't : update (update b (es j) t) xstar
            (-eval (update b (es j) t) F0₀ / eval (update b (es j) t) F0₁) = update b' (es j) t := by
          rw [hF0₀_upd b j t, hF0₁_upd b j t, update_comm (hes_ne_xstar j)]
        have hcomp : update b' (es j) t ∘ lowerInitSub (rs j) = update (b' ∘ lowerInitSub (rs j)) (ss j) t := by
          funext w
          by_cases hw : w = ss j
          · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
          · rw [comp_apply, update_of_ne (fun he ↦ hw (lowerInitSub_injective (rs j) (he.trans he_eq))),
              update_of_ne hw, comp_apply]
        have hAt : eval (update b' (es j) t) (lowerA4 (polyFn P) (rs j)) = α * t + β := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
          have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
          simp only [map_add, map_mul, eval_X, update_self] at h1
          have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topASub P)) = α :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (ss j)) hw)
          have he0 : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topASub P)) = β :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) _ hw)
          rw [hpd, he0] at h1; rw [h1]; ring
        have hBt : eval (update b' (es j) t) (lowerB4 (polyFn P) (rs j)) = γ * t + δ := by
          rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
          have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
          simp only [map_add, map_mul, eval_X, update_self] at h1
          have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topBSub P)) = γ :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (ss j)) hw)
          have he0 : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topBSub P)) = δ :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) _ hw)
          rw [hpd, he0] at h1; rw [h1]; ring
        have hprof : update (uProf P (update b' (es j) t) u) (upSlot u m) 0 =
            update (update (uProf P b' u) (upSlot u m) 0) (upSlot u (rs j)) (-(γ * t + δ) / (α * t + β)) := by
          have hZ_other (k : Fin 5) (hku : k ≠ u) (hkr : k ≠ rs j) :
              lowerZ P id (update b' (es j) t) k = lowerZ P id b' k := by
            unfold lowerZ; simp only [Function.comp_id]
            rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA]
            have hbit : (es j).1 k = true := (hes_prop j).2.2.2 k hku hkr
            have hev_eq (R' : MvPolynomial NonTop4 K) :
                eval (update b' (es j) t) (rename (lowerInitSub k) R') = eval b' (rename (lowerInitSub k) R') :=
              eval_congr_vars fun w hw ↦ update_of_ne (fun hwe ↦ by
                obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub k) R' hw)
                have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 k) (hv'.trans hwe)
                rw [lowerInitSub_bit_self k v', hbit] at hb; exact (fun h ↦ Bool.noConfusion h) hb) t b'
            rw [hev_eq, hev_eq]
          funext w
          by_cases hwm : w = upSlot u m
          · subst hwm
            have hne : upSlot u m ≠ upSlot u (rs j) := fun h1 ↦ (hrs_ne j).1 (upSlot_injective u hum.symm (hrs_ne j).2 h1).symm
            rw [update_self, update_of_ne hne, update_self]
          · rw [update_of_ne hwm]
            by_cases hwr : w = upSlot u (rs j)
            · subst hwr; rw [update_self, uProf_upSlot P _ (hrs_ne j).2]; unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
            · rw [update_of_ne hwr, update_of_ne hwm]
              by_cases hlt : Cube.weight (Fin.insertNth u true w.1) < 4
              · rw [uProf_of_lt P _ u w hlt, uProf_of_lt P _ u w hlt]
                apply update_of_ne; intro he
                have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 u) he
                dsimp only at hb; rw [Fin.insertNth_apply_same, (hes_prop j).2.1] at hb; exact (fun h ↦ Bool.noConfusion h) hb
              · obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hlt
                set k := missCoord (Fin.insertNth u true w.1)
                have hkr : k ≠ rs j := fun h1 ↦ hwr (by rw [heq, h1])
                rw [heq, uProf_upSlot P _ hku, uProf_upSlot P _ hku, hZ_other k hku hkr]
        have h0 := hT t hqt
        rw [hb't, hprof] at h0
        rw [hev_p]; exact h0
      rw [← hev_p, hp0, Polynomial.eval_zero]
  have h3step (a : InitialData 4 K) (haH : eval a H ≠ 0) (z₀ z₁ z₂ : K) :
      eval (update (update (update (update (uProf P (update a xstar (-eval a F0₀ / eval a F0₁)) u)
        (upSlot u m) 0) (upSlot u (rs 0)) (slotVal 0 z₀)) (upSlot u (rs 1)) (slotVal 1 z₁))
        (upSlot u (rs 2)) (slotVal 2 z₂)) R = 0 := by
    let Q1 : MvPolynomial NonTop4 K :=
      aeval (fun w ↦ if w = upSlot u (rs 2) then C (slotVal 2 z₂) else X w) R
    have hev_Q1 (f : NonTop4 → K) : eval f Q1 = eval (update f (upSlot u (rs 2)) (slotVal 2 z₂)) R := by
      dsimp only [Q1]
      generalize R = Q_ind
      induction Q_ind using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        by_cases hw : w = upSlot u (rs 2)
        · subst hw; simp
        · simp [hw]
    have hstep2 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
        eval (update (uProf P (update b xstar (-eval b F0₀ / eval b F0₁)) u) (upSlot u m) 0) Q1 = 0 := by
      rw [hev_Q1]
      exact h1step 2 b hbH R (fun t htH ↦ hbase (update b (es 2) t) htH) z₂
    let Q2 : MvPolynomial NonTop4 K :=
      aeval (fun w ↦ if w = upSlot u (rs 1) then C (slotVal 1 z₁) else X w) Q1
    have hev_Q2 (f : NonTop4 → K) : eval f Q2 = eval (update f (upSlot u (rs 1)) (slotVal 1 z₁)) Q1 := by
      dsimp only [Q2]
      induction Q1 using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        by_cases hw : w = upSlot u (rs 1)
        · subst hw; simp
        · simp [hw]
    have hstep1 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
        eval (update (uProf P (update b xstar (-eval b F0₀ / eval b F0₁)) u) (upSlot u m) 0) Q2 = 0 := by
      rw [hev_Q2]
      exact h1step 1 b hbH Q1 (fun t htH ↦ hstep2 (update b (es 1) t) htH) z₁
    have hstep0 := h1step 0 a haH Q2 (fun t htH ↦ hstep1 (update a (es 0) t) htH) z₀
    rw [hev_Q2, hev_Q1] at hstep0
    exact hstep0
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hH_ne
  let emb (g : NonTop4 → K) : InitialData 4 K := fun x ↦
    if hx : x.1 u = true then g ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
    else a₀ x
  let H_on_g : MvPolynomial NonTop4 K :=
    aeval (fun x : InitialVertex 4 ↦
      if hx : x.1 u = true then X ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
      else C (a₀ x)) H
  have hev_Hg (g : NonTop4 → K) : eval g H_on_g = eval (emb g) H := by
    dsimp only [H_on_g, emb]
    induction H using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | mul_X p₁ x hp₁ =>
      simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hx : x.1 u = true <;> simp [hx]
  have hHg_ne : H_on_g ≠ 0 := by
    intro h0
    let g₀ : NonTop4 → K := fun w ↦
      if hw : Cube.weight (Fin.insertNth u true w.1) < 4 then a₀ ⟨Fin.insertNth u true w.1, hw⟩ else 0
    have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, hev_Hg] at hev
    have hemb : emb g₀ = a₀ := by
      funext x; dsimp only [emb, g₀]
      by_cases hx : x.1 u = true
      · rw [dite_eq_left hx]
        have hx_eq : Fin.insertNth u true (Fin.removeNth u x.1) = x.1 := insertNth_removeNth_of_eq u true x.1 hx
        have hlt : Cube.weight (Fin.insertNth u true (Fin.removeNth u x.1)) < 4 := by rw [hx_eq]; exact x.2
        rw [dite_eq_left hlt]; exact congrArg a₀ (Subtype.ext hx_eq)
      · rw [dite_eq_right hx]
    rw [hemb] at hev; exact ha₀ hev
  set R_spec : MvPolynomial NonTop4 K :=
    aeval (fun w : NonTop4 ↦
      if w = upSlot u m ∨ ∃ r ∈ S, r ≠ m ∧ r ≠ u ∧ w = upSlot u r
      then (0 : MvPolynomial NonTop4 K) else X w) R
  have hprod0 : H_on_g * R_spec = 0 := by
    refine eq_zero_of_eval_eq_zero fun g ↦ ?_
    rw [map_mul]
    by_cases hH : eval g H_on_g = 0
    · rw [hH, zero_mul]
    · rw [hev_Hg] at hH
      have h3 := h3step (emb g) hH (g (upSlot u (rs 0))) (g (upSlot u (rs 1))) (g (upSlot u (rs 2)))
      have hev_Rspec : eval g R_spec =
          eval (update (update (update (update (uProf P (update (emb g) xstar
            (-eval (emb g) F0₀ / eval (emb g) F0₁)) u)
            (upSlot u m) 0) (upSlot u (rs 0)) (slotVal 0 (g (upSlot u (rs 0)))))
            (upSlot u (rs 1)) (slotVal 1 (g (upSlot u (rs 1)))))
            (upSlot u (rs 2)) (slotVal 2 (g (upSlot u (rs 2))))) R := by
        have h1 : eval g R_spec = eval (fun w : NonTop4 ↦
            if w = upSlot u m ∨ ∃ r ∈ S, r ≠ m ∧ r ≠ u ∧ w = upSlot u r then 0 else g w) R := by
          dsimp only [R_spec]
          generalize R = Q_ind
          induction Q_ind using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, eval_X, hp₁]
            split_ifs <;> simp
        rw [h1]; refine eval_congr_vars fun w _ ↦ ?_
        by_cases hw2 : w = upSlot u (rs 2)
        · subst hw2; rw [update_self]; dsimp only [slotVal]
          by_cases hS2 : rs 2 ∈ S
          · rw [ite_eq_left hS2, ite_eq_left (Or.inr ⟨rs 2, hS2, (hrs_ne 2).1, (hrs_ne 2).2, rfl⟩)]
          · rw [ite_eq_right hS2, ite_eq_right]; push Not
            refine ⟨fun he ↦ (hrs_ne 2).1 (upSlot_injective u (hrs_ne 2).2 hum.symm he),
              fun r hrS hrm hru he ↦ hS2 (by
                have hreq := upSlot_injective u (hrs_ne 2).2 hru he; rwa [hreq])⟩
        · rw [update_of_ne hw2]
          by_cases hw1 : w = upSlot u (rs 1)
          · subst hw1; rw [update_self]; dsimp only [slotVal]
            by_cases hS1 : rs 1 ∈ S
            · rw [ite_eq_left hS1, ite_eq_left (Or.inr ⟨rs 1, hS1, (hrs_ne 1).1, (hrs_ne 1).2, rfl⟩)]
            · rw [ite_eq_right hS1, ite_eq_right]; push Not
              refine ⟨fun he ↦ (hrs_ne 1).1 (upSlot_injective u (hrs_ne 1).2 hum.symm he),
                fun r hrS hrm hru he ↦ hS1 (by
                  have hreq := upSlot_injective u (hrs_ne 1).2 hru he; rwa [hreq])⟩
          · rw [update_of_ne hw1]
            by_cases hw0 : w = upSlot u (rs 0)
            · subst hw0; rw [update_self]; dsimp only [slotVal]
              by_cases hS0 : rs 0 ∈ S
              · rw [ite_eq_left hS0, ite_eq_left (Or.inr ⟨rs 0, hS0, (hrs_ne 0).1, (hrs_ne 0).2, rfl⟩)]
              · rw [ite_eq_right hS0, ite_eq_right]; push Not
                refine ⟨fun he ↦ (hrs_ne 0).1 (upSlot_injective u (hrs_ne 0).2 hum.symm he),
                  fun r hrS hrm hru he ↦ hS0 (by
                    have hreq := upSlot_injective u (hrs_ne 0).2 hru he; rwa [hreq])⟩
            · rw [update_of_ne hw0]
              by_cases hwum : w = upSlot u m
              · subst hwum; rw [update_self, ite_eq_left (Or.inl rfl)]
              · rw [update_of_ne hwum]
                have hnot_cond : ¬ (w = upSlot u m ∨ ∃ r ∈ S, r ≠ m ∧ r ≠ u ∧ w = upSlot u r) := by
                  push Not; refine ⟨hwum, fun r _ hrm hru he ↦ ?_⟩
                  obtain ⟨j, rfl⟩ := hrs_surj r hrm hru
                  fin_cases j
                  · exact hw0 he
                  · exact hw1 he
                  · exact hw2 he
                rw [ite_eq_right hnot_cond]
                have hlt : Cube.weight (Fin.insertNth u true w.1) < 4 := by
                  by_contra hge
                  obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hge
                  set k := missCoord (Fin.insertNth u true w.1)
                  have hkm : k ≠ m := fun h1 ↦ hwum (by rw [heq, h1])
                  obtain ⟨j, hj⟩ := hrs_surj k hkm hku
                  fin_cases j
                  · exact hw0 (heq.trans (congrArg (upSlot u) hj.symm))
                  · exact hw1 (heq.trans (congrArg (upSlot u) hj.symm))
                  · exact hw2 (heq.trans (congrArg (upSlot u) hj.symm))
                rw [uProf_of_lt P _ u w hlt,
                  update_of_ne (lowerInitSub_ne_upperDirect m u hum vstar hv_bit w hlt).symm]
                dsimp only [emb]
                have hbit : (⟨Fin.insertNth u true w.1, hlt⟩ : InitialVertex 4).1 u = true :=
                  v5_insertNth_same u true w.1
                rw [dite_eq_left hbit]
                exact (congrArg g (Subtype.ext (v5_removeNth_insertNth u true w.1))).symm
      rw [hev_Rspec, h3, mul_zero]
  exact (mul_eq_zero.mp hprod0).resolve_left hHg_ne

theorem not_dvd_clearedUpperZero_on_F_general [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F : MvPolynomial NonTop4 K}
    (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    {u : Fin 5} (hu0 : u ≠ 0)
    {vstar : NonTop4} (hvF : vstar ∈ F.vars) (hv_bit : vstar.1 (dIdx5 0 u hu0) = false)
    (S : Finset (Fin 5))
    (hA_nd : ∀ r : Fin 5, r ≠ 0 → r ≠ u → ¬ rename (lowerInitSub 0) F ∣ lowerA4 (polyFn P) r)
    (hS_spec : ∀ r : Fin 5, r ≠ 0 → r ≠ u →
      if r ∈ S then rename (lowerInitSub 0) F ∣ lowerB4 (polyFn P) r
      else ∀ s : NonTop4, ¬ rename (lowerInitSub 0) F ∣ rename (lowerInitSub r) (wronskianSub P s))
    {R : MvPolynomial NonTop4 K} (hRdeg : ∀ w, R.degreeOf w ≤ 1)
    (hRspec : aeval (fun w : NonTop4 ↦
      if w = upSlot u 0 ∨ ∃ r ∈ S, r ≠ 0 ∧ r ≠ u ∧ w = upSlot u r
      then (0 : MvPolynomial NonTop4 K) else X w) R ≠ 0) :
    ¬ rename (lowerInitSub 0) F ∣ clearedUpperZero P u 0 R :=
  not_dvd_clearedUpperZero_on_F_general_m h hF_irr hF_dvd (Or.inl rfl) hu0 hvF hv_bit S hA_nd hS_spec hRdeg hRspec


end LeafBetaH2ClassAconstBranchIDeadInternal

end BranchIDead

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
