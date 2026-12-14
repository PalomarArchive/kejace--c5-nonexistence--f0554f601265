module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH13Y2

/-!
# Engine statement (E2) on `S₁` (`LeafBetaE2`)

Statement (E2) of `docs/conjectures/o1-level-inf-beta.md` (§2): if `y₀` is dead on `S₁`, every
uncollapsed slot of `S₁` is dead there. `s1AllDead_of_dead_y0` proves it for all eight slots,
for every `AllDegCandidate` over an infinite field (no Stratum 5c hypothesis). Closure-model core
`scripts/research/o1-nv-closure-s1/results/beta_core_E2_u0.txt` (last rule: PRIV on `φ₁` at
`V = {2,3,4}`).

`false_of_s1Dead_y0_of_alive`: placement `φ₁` (`a₃, a₄ ↦ a₂`, `a₂₄, a₃₄ ↦ a₂₃`). The vertex
`{2,3,4}` is the slot `y₀` of lowers `0, 1` (on `S₁`) and the slot `w₂₃` of upper `2`; it is in no
other lower and not in upper `0`. If `y₀` is dead on `S₁`, moving it changes no lower solve, so
upper `0` does not change, while upper `2` changes through its direct slot `w₂₃` unless
`W_{w₂₃}(P)` vanishes at the profile of upper `2` (`false_of_private`). Upper `0` is
nondegenerate (lowers `2, 3, 4` swept at `y₀` on `H₂₃`, lower `1` skipped). The profile of upper
`2` is dense in `H₂₃` when lowers `0, 1` are swept at an alive slot `σ` of `S₁` and lowers `3, 4`
at `y₂` (`rename_eq_zero_of_sweepN_collapse`), and `W_{w₂₃}(P) ≢ 0` on `H₂₃`
(`false_of_pairDead_w23`). The slot `σ` must have, in lowers `0` and `1`, vertices without the
direction `2`: this holds for `u₀, w₀₂, w₀₃, y₁`. `false_of_s1Dead_y0_of_alive_gen` uses upper `3`
or `4` instead (slots `y₂`, `w₀₁`, `y₃`), and `s1Dead_b_of_dead_y0` is an EDGE on `φ₁` at
`{1,2,3}` (lower `0` dead at `y₃`).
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

section LeafBetaE2

variable {K : Type*} [Field K]

theorem phi1_upper0_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4} ↦
      phi1Collapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1.1, u.2⟩) := by decide

/-- **`y₀` dead on `S₁` kills every slot `σ` of `S₁` that sweeps lowers `0, 1` of `φ₁` away from
upper `2`.** -/
theorem false_of_s1Dead_y0_of_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0)
    (σ : NonTop4) (hσfix : ∀ w, s1Collapse4 w = σ ↔ w = σ)
    (hσ : rename s1Collapse4 (wronskianSub P σ) ≠ 0) (v₀ v₁ : InitialVertex 4)
    (hv_not_up : ∀ (j : Fin 4) (u : NonTop4)
      (hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4),
      phi1Collapse5 ⟨Fin.insertNth (2 : Fin 5) true u.1, hw⟩ ≠
        (![v₀, v₁, edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] : Fin 4 → InitialVertex 4) j)
    (hv_tri : ∀ i j : Fin 4, i < j → ∀ u : NonTop4,
      phi1Collapse5 (lowerInitSub ((![0, 1, 3, 4] : Fin 4 → Fin 5) i) u) ≠
        (![v₀, v₁, edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] : Fin 4 → InitialVertex 4) j)
    (hv_slot : ∀ (j : Fin 4) (u : NonTop4),
      phi1Collapse5 (lowerInitSub ((![0, 1, 3, 4] : Fin 4 → Fin 5) j) u) =
        (![v₀, v₁, edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] : Fin 4 → InitialVertex 4) j ↔
      u = (![σ, σ, w3Sub 2, w3Sub 2] : Fin 4 → NonTop4) j) : False := by
  classical
  have hMA := h.multiAffine
  have hy0P := pairAlive_y0 h
  have hy2P := pairAlive_y2 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0P
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hσ (rename_wronskianSub_eq_zero_of_topA hMA hσfix h0)
  have hA : ∀ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    intro m
    by_cases hm : m.val < 2
    · exact phi1_lowerA_ne_zero_S hMA hAS m hm
    · exact phi1_lowerA_ne_zero_P hMA hAP m (not_lt.mp hm)
  have hWS (m : Fin 5) (hm : m.val < 2) (s' : NonTop4)
      (hs' : rename s1Collapse4 (wronskianSub P s') ≠ 0) :
      rename (phi1Collapse5 ∘ lowerInitSub m) (wronskianSub P s') ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi1_lower_facS m hm) (collEmb_phi1S_injective m hm) hs'
  refine false_of_private h phi1Collapse5 (r₁ := 2) (r₂ := 0) (edgeY5 0 1 (by decide))
    (w2Sub 2 3 (by decide)) (by decide) (by decide) (by decide) (by decide) ?_ hA ?_ ?_
  · -- no lower solve depends on `{2,3,4}`
    intro k a t
    by_cases hk : k.val < 2
    · have hk' : k = 0 ∨ k = 1 := by revert k; decide
      rcases hk' with rfl | rfl
      · exact lowerIndep_of_dead hMA phi1Collapse5 0 _ (phi1_lower_facS 0 (by decide)) (w3Sub 0)
          (by decide) (by decide) hy0 a t
      · exact lowerIndep_of_dead hMA phi1Collapse5 1 _ (phi1_lower_facS 1 (by decide)) (w3Sub 0)
          (by decide) (by decide) hy0 a t
    · exact lowerIndep_of_not_mem hMA phi1Collapse5 k _ (by revert k; decide) a t
  · -- upper `2`: `W_{w₂₃}` at its profile is not identically zero
    intro h0
    refine false_of_pairDead_w23 h hy0P hy2P ?_
    have hNC (j : Fin 4) : lowerNC P phi1Collapse5 ((![0, 1, 3, 4] : Fin 4 → Fin 5) j)
        ((![v₀, v₁, edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] : Fin 4 → InitialVertex 4) j)
          0 1 =
        rename (phi1Collapse5 ∘ lowerInitSub ((![0, 1, 3, 4] : Fin 4 → Fin 5) j))
          (wronskianSub P ((![σ, σ, w3Sub 2, w3Sub 2] : Fin 4 → NonTop4) j)) := by
      rw [lowerNC_eq hMA phi1Collapse5 _ _ _ (hv_slot j) 0 1, sub_zero, map_one, one_mul]
    refine rename_eq_zero_of_sweepN_collapse hMA phi1Collapse5 2 ![0, 1, 3, 4] (by decide)
      (by decide) _ hv_not_up hv_tri pairCollapse23 phi1_upper2_pair_fac pairCollapse23_fix_upper2
      1 (fun _ ↦ 0) (fun _ ↦ 1) ?_ _ ?_ ?_
    · rw [one_mul]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA _)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      rw [hNC j]
      fin_cases j
      · exact hWS 0 (by decide) _ hσ
      · exact hWS 1 (by decide) _ hσ
      · exact phi1_lowerW_ne_zero_P 3 (by decide) _ hy2P
      · exact phi1_lowerW_ne_zero_P 4 (by decide) _ hy2P
    · intro m hm2 hmk
      exfalso
      revert m hm2 hmk; decide
    · intro a _ hlow
      have hlow' : ∀ m : Fin 5, m ≠ 2 → eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
        intro m hm
        have hm' : m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 4 := by revert m; decide
        rcases hm' with rfl | rfl | rfl | rfl
        · exact hlow 0
        · exact hlow 1
        · exact hlow 2
        · exact hlow 3
      have h1 := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_clearedUpperW hMA phi1Collapse5 2 _ a hlow'] at h1
      refine (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ ?_)
      exact Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow' m (Finset.mem_erase.mp hm).1
  · -- upper `0` is nondegenerate
    refine clearedAB_ne_zero_of_clearedUpperW (u := upSlot 0 1)
      (clearedUpperW_ne_zero_of_skip3 h phi1Collapse5 0 1 ![2, 3, 4] (by decide) (by decide)
        (by decide)
        ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
        phi1_upper0_inj (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide)
        (hA 1) (fun _ ↦ hA _) ?_)
    intro j; fin_cases j
    · exact phi1_lowerW_ne_zero_P 2 (by decide) _ hy0P
    · exact phi1_lowerW_ne_zero_P 3 (by decide) _ hy0P
    · exact phi1_lowerW_ne_zero_P 4 (by decide) _ hy0P

/-- **(E2) for `u₀`.** If `y₀` is dead on `S₁`, so is `u₀`. -/
theorem s1Dead_u0_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub P (w1Sub 0)) = 0 := by
  by_contra hs
  exact false_of_s1Dead_y0_of_alive h hy0 (w1Sub 0) (by decide) hs (w1Init 1) (w1Init 0)
    (by decide) (by decide) (by decide)

/-- **(E2) for `w₀₂`.** -/
theorem s1Dead_w02_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub P (w2Sub 0 2 (by decide))) = 0 := by
  by_contra hs
  exact false_of_s1Dead_y0_of_alive h hy0 (w2Sub 0 2 (by decide)) (by decide) hs
    (w2Init 1 3 (by decide)) (w2Init 0 3 (by decide)) (by decide) (by decide) (by decide)

/-- **(E2) for `w₀₃`.** -/
theorem s1Dead_w03_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub P (w2Sub 0 3 (by decide))) = 0 := by
  by_contra hs
  exact false_of_s1Dead_y0_of_alive h hy0 (w2Sub 0 3 (by decide)) (by decide) hs
    (w2Init 1 4 (by decide)) (w2Init 0 4 (by decide)) (by decide) (by decide) (by decide)

/-- **(E2) for `y₁`.** -/
theorem s1Dead_y1_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub P (w3Sub 1)) = 0 := by
  by_contra hs
  exact false_of_s1Dead_y0_of_alive h hy0 (w3Sub 1) (by decide) hs
    (edgeY5 0 2 (by decide)) (edgeY5 1 2 (by decide)) (by decide) (by decide) (by decide)

end LeafBetaE2

end

end IntegrableSystems.BHCC.GlobalO1LevelInf

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LeafBetaE2Gen

variable {K : Type*} [Field K]

theorem phi1_upper_pair_fac : ∀ r : Fin 5, 2 ≤ r.val → ∀ (u u' : NonTop4)
    (hw : Cube.weight (Fin.insertNth r true u.1) < 4)
    (hw' : Cube.weight (Fin.insertNth r true u'.1) < 4),
    phi1Collapse5 ⟨Fin.insertNth r true u.1, hw⟩ =
      phi1Collapse5 ⟨Fin.insertNth r true u'.1, hw'⟩ →
      pairCollapse23 u = pairCollapse23 u' := by decide

theorem pairCollapse23_fix_upper : ∀ r : Fin 5, ∀ u : NonTop4,
    ¬ Cube.weight (Fin.insertNth r true u.1) < 4 → pairCollapse23 u = u := by decide

/-- **The PRIV rule of `false_of_s1Dead_y0_of_alive` with the comparison upper `r ∈ {2,3,4}`.**
The lowers `k₂, k₃` are the two lowers in `{2,3,4} ∖ {r}`, swept at slots `s₂, s₃` alive on
`H₂₃`. -/
theorem false_of_s1Dead_y0_of_alive_gen [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0)
    (σ : NonTop4) (hσfix : ∀ w, s1Collapse4 w = σ ↔ w = σ)
    (hσ : rename s1Collapse4 (wronskianSub P σ) ≠ 0)
    (r : Fin 5) (hr : 2 ≤ r.val) (k : Fin 4 → Fin 5) (hk01 : k 0 = 0 ∧ k 1 = 1)
    (hk23 : 2 ≤ (k 2).val ∧ 2 ≤ (k 3).val)
    (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ r)
    (hk_cov : ∀ m : Fin 5, m ≠ r → (∀ j, k j ≠ m) → False)
    (v : Fin 4 → InitialVertex 4) (s : Fin 4 → NonTop4) (hs01 : s 0 = σ ∧ s 1 = σ)
    (hs23 : PairAlive P (s 2) ∧ PairAlive P (s 3))
    (hu₀_lt : Cube.weight (Fin.insertNth r true (w2Sub 2 3 (by decide)).1) < 4)
    (hφ_u₀ : phi1Collapse5 ⟨Fin.insertNth r true (w2Sub 2 3 (by decide)).1, hu₀_lt⟩ =
      edgeY5 0 1 (by decide))
    (hφ_up1_ne : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      u ≠ w2Sub 2 3 (by decide) →
        phi1Collapse5 ⟨Fin.insertNth r true u.1, hw⟩ ≠ edgeY5 0 1 (by decide))
    (hv_not_up : ∀ (j : Fin 4) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      phi1Collapse5 ⟨Fin.insertNth r true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin 4, i < j → ∀ u : NonTop4, phi1Collapse5 (lowerInitSub (k i) u) ≠ v j)
    (hv_slot : ∀ (j : Fin 4) (u : NonTop4), phi1Collapse5 (lowerInitSub (k j) u) = v j ↔ u = s j) :
    False := by
  classical
  have hMA := h.multiAffine
  have hy0P := pairAlive_y0 h
  have hy2P := pairAlive_y2 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0P
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hσ (rename_wronskianSub_eq_zero_of_topA hMA hσfix h0)
  have hA : ∀ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    intro m
    by_cases hm : m.val < 2
    · exact phi1_lowerA_ne_zero_S hMA hAS m hm
    · exact phi1_lowerA_ne_zero_P hMA hAP m (not_lt.mp hm)
  have hWS (m : Fin 5) (hm : m.val < 2) (s' : NonTop4)
      (hs' : rename s1Collapse4 (wronskianSub P s') ≠ 0) :
      rename (phi1Collapse5 ∘ lowerInitSub m) (wronskianSub P s') ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi1_lower_facS m hm) (collEmb_phi1S_injective m hm) hs'
  refine false_of_private h phi1Collapse5 (r₁ := r) (r₂ := 0) (edgeY5 0 1 (by decide))
    (w2Sub 2 3 (by decide)) hu₀_lt hφ_u₀ hφ_up1_ne (by decide) ?_ hA ?_ ?_
  · intro m a t
    by_cases hm : m.val < 2
    · have hm' : m = 0 ∨ m = 1 := by revert m; decide
      rcases hm' with rfl | rfl
      · exact lowerIndep_of_dead hMA phi1Collapse5 0 _ (phi1_lower_facS 0 (by decide)) (w3Sub 0)
          (by decide) (by decide) hy0 a t
      · exact lowerIndep_of_dead hMA phi1Collapse5 1 _ (phi1_lower_facS 1 (by decide)) (w3Sub 0)
          (by decide) (by decide) hy0 a t
    · exact lowerIndep_of_not_mem hMA phi1Collapse5 m _ (by revert m; decide) a t
  · intro h0
    refine false_of_pairDead_w23 h hy0P hy2P ?_
    have hNC (j : Fin 4) : lowerNC P phi1Collapse5 (k j) (v j) 0 1 =
        rename (phi1Collapse5 ∘ lowerInitSub (k j)) (wronskianSub P (s j)) := by
      rw [lowerNC_eq hMA phi1Collapse5 _ _ _ (hv_slot j) 0 1, sub_zero, map_one, one_mul]
    refine rename_eq_zero_of_sweepN_collapse hMA phi1Collapse5 r k hk_inj hk_ne v hv_not_up hv_tri
      pairCollapse23 (phi1_upper_pair_fac r hr) (pairCollapse23_fix_upper r)
      1 (fun _ ↦ 0) (fun _ ↦ 1) ?_ _ ?_ ?_
    · rw [one_mul]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA _)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      rw [hNC j]
      fin_cases j
      · show rename (phi1Collapse5 ∘ lowerInitSub (k 0)) (wronskianSub P (s 0)) ≠ 0
        rw [hk01.1, hs01.1]
        exact hWS 0 (by decide) _ hσ
      · show rename (phi1Collapse5 ∘ lowerInitSub (k 1)) (wronskianSub P (s 1)) ≠ 0
        rw [hk01.2, hs01.2]
        exact hWS 1 (by decide) _ hσ
      · exact lower_rename_ne_zero_of_fac (phi1_lower_facP _ hk23.1)
          (collEmb_phi1P_injective _ hk23.1) hs23.1
      · exact lower_rename_ne_zero_of_fac (phi1_lower_facP _ hk23.2)
          (collEmb_phi1P_injective _ hk23.2) hs23.2
    · intro m hmr hmk
      exact absurd (hk_cov m hmr hmk) not_false
    · intro a _ hlow
      have hlow' : ∀ m : Fin 5, m ≠ r → eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
        intro m hm
        by_contra hcon
        exact hk_cov m hm fun j hj ↦ hlow j (hj ▸ hcon)
      have h1 := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_clearedUpperW hMA phi1Collapse5 r _ a hlow'] at h1
      refine (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ ?_)
      exact Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow' m (Finset.mem_erase.mp hm).1
  · refine clearedAB_ne_zero_of_clearedUpperW (u := upSlot 0 1)
      (clearedUpperW_ne_zero_of_skip3 h phi1Collapse5 0 1 ![2, 3, 4] (by decide) (by decide)
        (by decide)
        ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
        phi1_upper0_inj (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide)
        (hA 1) (fun _ ↦ hA _) ?_)
    intro j; fin_cases j
    · exact phi1_lowerW_ne_zero_P 2 (by decide) _ hy0P
    · exact phi1_lowerW_ne_zero_P 3 (by decide) _ hy0P
    · exact phi1_lowerW_ne_zero_P 4 (by decide) _ hy0P

/-- **(E2) for `y₂`** (comparison upper `3`). -/
theorem s1Dead_y2_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub P (w3Sub 2)) = 0 := by
  by_contra hs
  exact false_of_s1Dead_y0_of_alive_gen h hy0 (w3Sub 2) (by decide) hs 3 (by decide)
    ![0, 1, 2, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
    ![edgeY5 0 3 (by decide), edgeY5 1 3 (by decide), edgeY5 3 2 (by decide),
      edgeY5 3 4 (by decide)]
    ![w3Sub 2, w3Sub 2, w3Sub 2, w3Sub 3] (by decide) ⟨pairAlive_y2 h, pairAlive_y3 h⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **(E2) for `y₃`** (comparison upper `4`). -/
theorem s1Dead_y3_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub P (w3Sub 3)) = 0 := by
  by_contra hs
  exact false_of_s1Dead_y0_of_alive_gen h hy0 (w3Sub 3) (by decide) hs 4 (by decide)
    ![0, 1, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
    ![edgeY5 0 4 (by decide), edgeY5 1 4 (by decide), edgeY5 4 2 (by decide),
      edgeY5 4 3 (by decide)]
    ![w3Sub 3, w3Sub 3, w3Sub 3, w3Sub 3] (by decide) ⟨pairAlive_y3 h, pairAlive_y3 h⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **(E2) for `w₀₁`** (comparison upper `3`). -/
theorem s1Dead_w01_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub P (w2Sub 0 1 (by decide))) = 0 := by
  by_contra hs
  exact false_of_s1Dead_y0_of_alive_gen h hy0 (w2Sub 0 1 (by decide)) (by decide) hs 3
    (by decide) ![0, 1, 2, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
    ![w2Init 1 2 (by decide), w2Init 0 2 (by decide), edgeY5 3 2 (by decide),
      edgeY5 3 4 (by decide)]
    ![w2Sub 0 1 (by decide), w2Sub 0 1 (by decide), w3Sub 2, w3Sub 3] (by decide)
    ⟨pairAlive_y2 h, pairAlive_y3 h⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **(E2) for `b`.** If `y₀` is dead on `S₁`, so is `b`. EDGE on `φ₁` at `{1,2,3} = edgeY5 0 4`:
it is the slot `y₃` of lower `0` (dead on `S₁` by `s1Dead_y3_of_dead_y0`) and the slot `y₀` of lower
`4` (alive on `H₂₃`). Upper `0` is swept at `b` of lower `1` and `y₀` of lowers `2, 3` (lower `4`
skipped); upper `4` (on `H₂₃`) is nondegenerate: otherwise the sweep at `b` of lower `1` and `y₃`
of lowers `2, 3` (lower `0` skipped) kills `W_{y₀}(P)` on `H₂₃`. -/
theorem s1Dead_b_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub P bSub) = 0 := by
  classical
  by_contra hb
  have hMA := h.multiAffine
  have hy0P := pairAlive_y0 h
  have hy3P := pairAlive_y3 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0P
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hb (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hy3dead := s1Dead_y3_of_dead_y0 h hy0
  have hA : ∀ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    intro m
    by_cases hm : m.val < 2
    · exact phi1_lowerA_ne_zero_S hMA hAS m hm
    · exact phi1_lowerA_ne_zero_P hMA hAP m (not_lt.mp hm)
  have hWb : rename (phi1Collapse5 ∘ lowerInitSub 1) (wronskianSub P bSub) ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi1_lower_facS 1 (by decide)) (collEmb_phi1S_injective 1 (by decide))
      hb
  have hsl : (⟨lagW3 (dIdx 0 4), lagW3_ne_top4V _⟩ : NonTop4) = upSlot 0 4 := by decide
  refine false_of_edge h phi1Collapse5 (r₁ := 0) (r₂ := 4) (by decide) (by decide) ?_ hA
    (phi1_lowerW_ne_zero_P 4 (by decide) _ hy0P) ?_ ?_
  · intro a t
    exact lowerIndep_of_dead hMA phi1Collapse5 0 _ (phi1_lower_facS 0 (by decide)) (w3Sub 3)
      (by decide) (by decide) hy3dead a t
  · rw [hsl]
    refine clearedUpperW_ne_zero_of_skip3 h phi1Collapse5 0 4 ![1, 2, 3] (by decide) (by decide)
      (by decide) ![emptyInit, edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)] phi1_upper0_inj
      (by decide) (by decide) ![bSub, w3Sub 0, w3Sub 0] (by decide) (hA 4) (fun _ ↦ hA _) ?_
    intro j; fin_cases j
    · exact hWb
    · exact phi1_lowerW_ne_zero_P 2 (by decide) _ hy0P
    · exact phi1_lowerW_ne_zero_P 3 (by decide) _ hy0P
  · by_contra hcon
    push Not at hcon
    apply hy0P
    have hslot : ∀ (j : Fin 3) (u : NonTop4),
        phi1Collapse5 (lowerInitSub ((![1, 2, 3] : Fin 3 → Fin 5) j) u) =
          (![emptyInit, edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)] :
            Fin 3 → InitialVertex 4) j ↔ u = (![bSub, w3Sub 3, w3Sub 3] : Fin 3 → NonTop4) j := by
      decide
    have hNC (j : Fin 3) : lowerNC P phi1Collapse5 ((![1, 2, 3] : Fin 3 → Fin 5) j)
        ((![emptyInit, edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)] :
          Fin 3 → InitialVertex 4) j) 0 1 =
        rename (phi1Collapse5 ∘ lowerInitSub ((![1, 2, 3] : Fin 3 → Fin 5) j))
          (wronskianSub P ((![bSub, w3Sub 3, w3Sub 3] : Fin 3 → NonTop4) j)) := by
      rw [lowerNC_eq hMA phi1Collapse5 _ _ _ (hslot j) 0 1, sub_zero, map_one, one_mul]
    have hu40 : upSlot 4 0 = w3Sub 0 := by decide
    show rename pairCollapse23 (wronskianSub P (w3Sub 0)) = 0
    rw [← hu40]
    refine rename_eq_zero_of_sweepN_collapse hMA phi1Collapse5 4 ![1, 2, 3] (by decide)
      (by decide) ![emptyInit, edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)] (by decide)
      (by decide) pairCollapse23 (phi1_upper_pair_fac 4 (by decide)) (pairCollapse23_fix_upper 4)
      (rename phi1Collapse5 (lowerA4 (polyFn P) 0)) (fun _ ↦ 0) (fun _ ↦ 1) ?_ _ ?_ ?_
    · refine mul_ne_zero (mul_ne_zero (hA 0) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA _))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      rw [hNC j]
      fin_cases j
      · exact hWb
      · exact phi1_lowerW_ne_zero_P 2 (by decide) _ hy3P
      · exact phi1_lowerW_ne_zero_P 3 (by decide) _ hy3P
    · intro m hm4 hmk g c
      have hm0 : m = 0 := by revert m hm4 hmk; decide
      subst hm0
      exact eval_update_wronskianSub_self hMA _ g c
    · intro a haG hlow
      have hlow' : ∀ k : Fin 5, k ≠ 4 → eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0; rwa [eval_rename] at haG
        · have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by revert k hk hk0; decide
          rcases hk' with rfl | rfl | rfl
          · exact hlow 0
          · exact hlow 1
          · exact hlow 2
      have hprod : (∏ k ∈ Finset.univ.erase (4 : Fin 5),
          eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow' k (Finset.mem_erase.mp hk).1
      have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
        degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
      have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
        degreeOf_restrictNonTop_le hMA v
      have hA' := congrArg (MvPolynomial.eval a) hcon.1
      have hB' := congrArg (MvPolynomial.eval a) hcon.2
      rw [eval_clearedCollapseUpper_erase phi1Collapse5 4 _ hAdeg a hlow', map_zero] at hA'
      rw [eval_clearedCollapseUpper_erase phi1Collapse5 4 _ hBdeg a hlow', map_zero] at hB'
      have hA0 := (mul_eq_zero.mp hA').resolve_left hprod
      have hB0 := (mul_eq_zero.mp hB').resolve_left hprod
      rw [wronskianSub, map_sub, map_mul, map_mul, hA0, hB0, mul_zero, zero_mul, sub_zero]

/-- **(E2) on `S₁` (kernel-checked).** If `y₀` is dead on `S₁`, every uncollapsed slot of `S₁`
(`b, u₀, w₀₁, w₀₂, w₀₃, y₁, y₂, y₃`) is dead on `S₁`. -/
theorem s1AllDead_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub P bSub) = 0 ∧
      rename s1Collapse4 (wronskianSub P (w1Sub 0)) = 0 ∧
      rename s1Collapse4 (wronskianSub P (w2Sub 0 1 (by decide))) = 0 ∧
      rename s1Collapse4 (wronskianSub P (w2Sub 0 2 (by decide))) = 0 ∧
      rename s1Collapse4 (wronskianSub P (w2Sub 0 3 (by decide))) = 0 ∧
      rename s1Collapse4 (wronskianSub P (w3Sub 1)) = 0 ∧
      rename s1Collapse4 (wronskianSub P (w3Sub 2)) = 0 ∧
      rename s1Collapse4 (wronskianSub P (w3Sub 3)) = 0 :=
  ⟨s1Dead_b_of_dead_y0 h hy0, s1Dead_u0_of_dead_y0 h hy0, s1Dead_w01_of_dead_y0 h hy0,
    s1Dead_w02_of_dead_y0 h hy0, s1Dead_w03_of_dead_y0 h hy0, s1Dead_y1_of_dead_y0 h hy0,
    s1Dead_y2_of_dead_y0 h hy0, s1Dead_y3_of_dead_y0 h hy0⟩

end LeafBetaE2Gen

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
