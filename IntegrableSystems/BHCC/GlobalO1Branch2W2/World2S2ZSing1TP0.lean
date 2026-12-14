/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaE2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingCover
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part1

/-!
# World II, Subcase S2, `Sing {1}`: Theorem TP0 (`l₀` Alive on the Top Profile)

Pure-kernel Lean 4 formalization of **Theorem TP0** (unconditional over any infinite field
`[Field K] [Infinite K]`, hence in particular `[CharZero K]`):

For any `AllDegCandidate Q` with `rename topProfCollapse (topASub Q) ≠ 0` and
`rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0` (e.g., `g₁ ≠ 0` on the layered locus),
the slot `l₀ = w3Sub 0` is **alive on the top profile**:
```
  rename topProfCollapse (wronskianSub Q (w3Sub 0)) ≠ 0
```

## Proof Architecture
1. **Fact E (`s1Alive_y0_of_s1Alive_y1`):** Immediate from kernel-checked `LeafBetaE2.s1AllDead_of_dead_y0`.
2. **Upper Face 1 Kill on `bL0Collapse` (`bL0_clearedUpper1_eq_zero_of_tpDead_y0`):**
   If `l₀` were dead on `topProfCollapse`, `lowerIndep_of_dead` makes `L₀` independent of `a₀₁ = edgeY5 0 1`,
   while `clearedUpperW_ne_zero_of_slots` (sweeping the 4 lags of `U₀` via `a₀₁, a₀₂, a₀₃, a₀₄` using Fact E)
   makes `U₀` alive in `upSlot 0 1`; `false_of_edge` then forces both `A(U₁)` and `B(U₁)` to vanish on `bL0Collapse`.
3. **3-Slot Möbius Peeling + 3-Line Graph Wronskian Kill (`tpAlive_y0_of_s1Alive_y1`):**
   Peel the three private vertices `y₀₃₄, y₀₂₄, y₀₂₃` (`edgeY5 1 2`, `edgeY5 1 3`, `edgeY5 1 4`)
   in slots `w3Sub 1, 2, 3` of `U₁` using `peel_mobius_slot` and `hW1_s1`.
   On the resulting Zariski-open locus of `tripleCollapse` (`𝒮 = {s₁ = s₂ = s₃}`), both
   `A|_𝒮 = a₁ l₀ + a₀` and `B|_𝒮 = b₁ l₀ + b₀` vanish at `l₀ = z₀`, whence
   `a₁ b₀ - a₀ b₁ = a₁ (b₁ z₀ + b₀) - b₁ (a₁ z₀ + a₀) = 0`.
   Thus `rename tripleCollapse (wronskianSub Q (w3Sub 0)) = 0`, hence
   `rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0`, contradicting Fact E.
4. **Layered & `SingData` Wrappers:**
   - `tpAlive_y0_of_wLow`: from `rename wLowCollapse (topASub Q) ≠ 0` and
     `rename wLowCollapse (wronskianSub Q (w3Sub 1)) ≠ 0`.
   - `tpAlive_y0_of_singData_lagW3_1`: from `SingData Q` and `clearedGradX Q (lagW3 1) ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.GlobalO1Branch2W2

section TheoremTP0

variable {K : Type*} [Field K]

/-! ## Section 1. Combinatorial Placement Facts on `bL0Collapse` -/

private theorem bL0_lower0_eq_tp0 : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 0 u) = lowerInitSub 0 (topProfCollapse u) := by decide

private theorem bL0_lower_succ_fac_tp0 : ∀ k : Fin 5, k ≠ 0 → ∀ u : NonTop4,
    bL0Collapse (lowerInitSub k u) =
      collEmb bL0Collapse s1Collapse4 k (s1Collapse4 u) := by decide

private theorem collEmb_bL0_injective_tp0 : ∀ k : Fin 5, k ≠ 0 →
    Injective (collEmb bL0Collapse s1Collapse4 k) := by decide

private theorem bL0_edge01_iff_tp0 : ∀ w : InitialVertex 4,
    bL0Collapse w = edgeY5 0 1 (by decide) ↔ w = edgeY5 0 1 (by decide) := by decide

private theorem bL0_upper0_inj_tp0 :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4} ↦
      bL0Collapse ⟨Fin.insertNth (0 : Fin 5) true u.1.1, u.2⟩) := by decide

private theorem bL0_upper0_ne_edge0_tp0 : ∀ (j : Fin 4) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    bL0Collapse ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠
      edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

private theorem bL0_lower_ne_edge0_tp0 : ∀ i j : Fin 4, i < j → ∀ u : NonTop4,
    bL0Collapse (lowerInitSub i.succ u) ≠ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

private theorem bL0_lower_edge0_iff_tp0 : ∀ (j : Fin 4) (u : NonTop4),
    bL0Collapse (lowerInitSub j.succ u) = edgeY5 0 j.succ (Fin.succ_ne_zero j).symm ↔
      u = w3Sub 0 := by decide

private theorem bL0_upper1_le2_fac_tp0 : ∀ u : NonTop4,
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) →
    bL0Collapse ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ =
      bL0Collapse (upperInitMap 1 (tripleCollapse u)) := by decide

private theorem bL0_upper1_inj_triple_tp0 : ∀ u v : NonTop4,
    Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 →
    tripleCollapse u = u → tripleCollapse v = v →
    bL0Collapse (upperInitMap 1 u) = bL0Collapse (upperInitMap 1 v) → u = v := by decide

private theorem bL0_e12_uniq_tp0 : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 2 u) = edgeY5 1 2 (by decide) ↔ u = w3Sub 1 := by decide

private theorem bL0_e13_uniq_tp0 : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 3 u) = edgeY5 1 3 (by decide) ↔ u = w3Sub 1 := by decide

private theorem bL0_e14_uniq_tp0 : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 4 u) = edgeY5 1 4 (by decide) ↔ u = w3Sub 1 := by decide

private theorem bL0_e1k_not_up1_tp0 : ∀ (k : Fin 5) (hk : k ≠ 1), k ≠ 0 →
    ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) →
    bL0Collapse ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ ≠ edgeY5 1 k hk.symm := by decide

private theorem bL0_e1k_not_lower_tp0 : ∀ (k : Fin 5) (hk : k ≠ 1), k ≠ 0 →
    ∀ m : Fin 5, m ≠ 1 → m ≠ k → ∀ u : NonTop4,
    bL0Collapse (lowerInitSub m u) ≠ edgeY5 1 k hk.symm := by decide

private theorem s1Collapse4_tripleCollapse_tp0 : ∀ u : NonTop4,
    s1Collapse4 (tripleCollapse u) = s1Collapse4 u := by decide

private theorem tripleCollapse_le2_tp0 : ∀ v : NonTop4,
    v ≠ w3Sub 0 → v ≠ w3Sub 1 → v ≠ w3Sub 2 → v ≠ w3Sub 3 →
    Cube.weight (tripleCollapse v).1 ≤ 2 := by decide

private theorem tripleCollapse_idem_tp0 : ∀ v : NonTop4,
    tripleCollapse (tripleCollapse v) = tripleCollapse v := by decide

private theorem tripleCollapse_le2_mem_tp0 (v : NonTop4)
    (h0 : v ≠ w3Sub 0) (h1 : v ≠ w3Sub 1) (h2 : v ≠ w3Sub 2) (h3 : v ≠ w3Sub 3) :
    Cube.weight (tripleCollapse v).1 ≤ 2 ∧
      tripleCollapse (tripleCollapse v) = tripleCollapse v :=
  ⟨tripleCollapse_le2_tp0 v h0 h1 h2 h3, tripleCollapse_idem_tp0 v⟩

private theorem wt_ins1_lt4_of_ne_w3_tp0 : ∀ v : NonTop4,
    v ≠ w3Sub 0 → v ≠ w3Sub 1 → v ≠ w3Sub 2 → v ≠ w3Sub 3 →
    Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 := by decide

private theorem pderiv_rename_of_unique_preimage_tp0 {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → τ) (v : σ) (huniq : ∀ u, f u = f v ↔ u = v) (P : MvPolynomial σ K) :
    pderiv (f v) (rename f P) = rename f (pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : f u ≠ f v := fun h ↦ huv ((huniq u).mp h)
      simp [Pi.single_eq_of_ne huv, Pi.single_eq_of_ne hne]

private theorem eval_aeval_eq_tp0 {σ τ : Type*} (f : σ → MvPolynomial τ K) (g : τ → K)
    (P : MvPolynomial σ K) :
    eval g (MvPolynomial.aeval f P) = eval (fun w ↦ eval g (f w)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w hp => simp only [map_mul, MvPolynomial.aeval_X, eval_X, hp]

/-! ## Section 2. Fact E & Upper-Face-1 Kill on `bL0Collapse` -/

/-- **Fact E:** If `l₁ = w3Sub 1` is alive on `S₁`, then `l₀ = w3Sub 0` is alive on `S₁`
(direct corollary of `LeafBetaE2.s1AllDead_of_dead_y0`). -/
theorem s1Alive_y0_of_s1Alive_y1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q)
    (hW1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0) :
    rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0 := fun h0 ↦
  hW1 (s1AllDead_of_dead_y0 h h0).2.2.2.2.2.1

/-- **Steps 1–3 of Theorem TP0:** Under `hA_tp` and `hW1_s1`, assuming `l₀` is dead on
`topProfCollapse` forces both `A(U₁)` and `B(U₁)` to vanish identically on `bL0Collapse`. -/
private theorem bL0_clearedUpper1_eq_zero_of_tpDead_y0 [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (h : AllDegCandidate Q)
    (hA_tp : rename topProfCollapse (topASub Q) ≠ 0)
    (hW1_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0)
    (hWy0_tp : rename topProfCollapse (wronskianSub Q (w3Sub 0)) = 0) :
    clearedCollapseUpper Q bL0Collapse 1 (topASub Q) = 0 ∧
      clearedCollapseUpper Q bL0Collapse 1 (topBSub Q) = 0 := by
  have hMA := h.multiAffine
  have hWy0_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    s1Alive_y0_of_s1Alive_y1 h hW1_s1
  have hAS : rename s1Collapse4 (topASub Q) ≠ 0 := fun h0 ↦ hA_tp <| by
    have hc : topProfCollapse = topProfCollapse ∘ s1Collapse4 :=
      funext fun u ↦ (topProfCollapse_s1Collapse4 u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  have hA_bL0 : ∀ m : Fin 5, rename bL0Collapse (lowerA4 (polyFn Q) m) ≠ 0 := by
    intro m
    rw [rename_lowerA4_eq hMA]
    by_cases hm : m = 0
    · subst hm
      exact lower_rename_ne_zero_of_fac bL0_lower0_eq_tp0 (lowerInitSub_injective 0) hA_tp
    · exact lower_rename_ne_zero_of_fac (bL0_lower_succ_fac_tp0 m hm)
        (collEmb_bL0_injective_tp0 m hm) hAS
  have hW_succ : ∀ j : Fin 4,
      rename (bL0Collapse ∘ lowerInitSub j.succ) (wronskianSub Q (w3Sub 0)) ≠ 0 := fun j ↦
    lower_rename_ne_zero_of_fac (bL0_lower_succ_fac_tp0 j.succ (Fin.succ_ne_zero j))
      (collEmb_bL0_injective_tp0 j.succ (Fin.succ_ne_zero j)) hWy0_s1
  by_contra hnot
  have hAB1 : clearedCollapseUpper Q bL0Collapse 1 (topASub Q) ≠ 0 ∨
      clearedCollapseUpper Q bL0Collapse 1 (topBSub Q) ≠ 0 := by
    by_cases h1 : clearedCollapseUpper Q bL0Collapse 1 (topASub Q) = 0
    · exact Or.inr fun h2 ↦ hnot ⟨h1, h2⟩
    · exact Or.inl h1
  refine false_of_edge h bL0Collapse (r₁ := 0) (r₂ := 1) (by decide) bL0_edge01_iff_tp0 ?_ hA_bL0
    ?_ ?_ hAB1
  · intro a t
    exact lowerIndep_of_dead hMA bL0Collapse 0 (edgeY5 0 1 (by decide)) bL0_lower0_eq_tp0
      (w3Sub 0) (by decide) (by decide) hWy0_tp a t
  · have hslot : (⟨lagW3 (dIdx 1 0), Quadric.lagW3_ne_top4V _⟩ : NonTop4) = w3Sub 0 := by decide
    rw [hslot]
    exact hW_succ 0
  · refine clearedUpperW_ne_zero_of_slots h bL0Collapse 0 ⟨lagW3 (dIdx 0 1), Quadric.lagW3_ne_top4V _⟩
      Fin.succ (Fin.succ_injective 4) (fun j ↦ Fin.succ_ne_zero j)
      (fun m hm ↦ ⟨m.pred hm, Fin.succ_pred m hm⟩)
      (fun j ↦ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm)
      bL0_upper0_inj_tp0 bL0_upper0_ne_edge0_tp0 bL0_lower_ne_edge0_tp0
      (fun _ ↦ w3Sub 0) bL0_lower_edge0_iff_tp0 (fun j ↦ hA_bL0 j.succ) hW_succ

/-! ## Section 3. 3-Slot Peeling & Elementary 3-Line Graph Wronskian Kill -/

/-- **Theorem TP0 (General `AllDegCandidate` form, arbitrary `[Infinite K]`):**
If `Q` is an `AllDegCandidate` over an infinite field `K` with `rename topProfCollapse (topASub Q) ≠ 0`
and `rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0`, then `l₀ = w3Sub 0` is alive on the
top profile: `rename topProfCollapse (wronskianSub Q (w3Sub 0)) ≠ 0`. -/
theorem tpAlive_y0_of_s1Alive_y1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q)
    (hA_tp : rename topProfCollapse (topASub Q) ≠ 0)
    (hW1_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0) :
    rename topProfCollapse (wronskianSub Q (w3Sub 0)) ≠ 0 := by
  intro hWy0_tp
  have hMA := h.multiAffine
  have hWy0_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    s1Alive_y0_of_s1Alive_y1 h hW1_s1
  obtain ⟨hUA, hUB⟩ := bL0_clearedUpper1_eq_zero_of_tpDead_y0 h hA_tp hW1_s1 hWy0_tp
  have hAS : rename s1Collapse4 (topASub Q) ≠ 0 := fun h0 ↦ hA_tp <| by
    have hc : topProfCollapse = topProfCollapse ∘ s1Collapse4 :=
      funext fun u ↦ (topProfCollapse_s1Collapse4 u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  have hA_bL0 : ∀ m : Fin 5, rename bL0Collapse (lowerA4 (polyFn Q) m) ≠ 0 := by
    intro m
    rw [rename_lowerA4_eq hMA]
    by_cases hm : m = 0
    · subst hm
      exact lower_rename_ne_zero_of_fac bL0_lower0_eq_tp0 (lowerInitSub_injective 0) hA_tp
    · exact lower_rename_ne_zero_of_fac (bL0_lower_succ_fac_tp0 m hm)
        (collEmb_bL0_injective_tp0 m hm) hAS
  have hW1_bL0 (m : Fin 5) (hm : m ≠ 0) :
      rename (bL0Collapse ∘ lowerInitSub m) (wronskianSub Q (w3Sub 1)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (bL0_lower_succ_fac_tp0 m hm)
      (collEmb_bL0_injective_tp0 m hm) hW1_s1
  -- Peel slots `w3Sub 1, 2, 3` of `U₁` using private vertices `edgeY5 1 2, 1 3, 1 4`.
  have hpeelR (R : MvPolynomial NonTop4 K) (hR_deg : ∀ u, R.degreeOf u ≤ 1)
      (hR_zero : clearedCollapseUpper Q bL0Collapse 1 R = 0) :
      ∃ G₃ : MvPolynomial (InitialVertex 4) K, G₃ ≠ 0 ∧
        ∀ a : InitialData 4 K, eval a G₃ ≠ 0 → ∀ z₁ z₂ z₃ : K,
          eval (update (update (update (upperProf Q (a ∘ bL0Collapse) 1)
            (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3) z₃) R = 0 := by
    let H : MvPolynomial (InitialVertex 4) K :=
      ∏ m : Fin 5, rename bL0Collapse (lowerA4 (polyFn Q) m)
    have hH_ne : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_bL0 m
    have hbase : ∀ a : InitialData 4 K, eval a H ≠ 0 →
        eval (upperProf Q (a ∘ bL0Collapse) 1) R = 0 := by
      intro a ha
      dsimp only [H] at ha; rw [map_prod] at ha
      have haA : ∀ m : Fin 5, eval (a ∘ bL0Collapse) (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦ by
        have h1 := (Finset.prod_ne_zero_iff.mp ha) m (Finset.mem_univ m)
        rwa [eval_rename] at h1
      have h0 := congrArg (MvPolynomial.eval a) hR_zero
      rw [map_zero, eval_clearedCollapseUpper_erase bL0Collapse 1 R hR_deg a
        (fun m _ ↦ haA m)] at h0
      have hprod_ne : (∏ m ∈ Finset.univ.erase (1 : Fin 5),
          eval (a ∘ bL0Collapse) (lowerA4 (polyFn Q) m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m
      exact (mul_eq_zero.mp h0).resolve_left hprod_ne
    have hupd_U1 (k : Fin 5) (hk1 : k ≠ 1) (hk0 : k ≠ 0) (a : InitialData 4 K) (t : K) :
        upperProf Q (update a (edgeY5 1 k hk1.symm) t ∘ bL0Collapse) 1 =
          update (upperProf Q (a ∘ bL0Collapse) 1) (upSlot 1 k)
            (lowerZ Q id (update a (edgeY5 1 k hk1.symm) t ∘ bL0Collapse) k) := by
      funext u
      by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
      · have hne : u ≠ upSlot 1 k := fun hu ↦ not_lt_upSlot hk1 (hu ▸ hw)
        rw [update_of_ne hne, upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
        exact update_of_ne (bL0_e1k_not_up1_tp0 k hk1 hk0 u hw) t a
      · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt 1 u hw
        rw [heq, upperProf_upSlot _ _ hne]
        by_cases hmk : missCoord (Fin.insertNth (1 : Fin 5) true u.1) = k
        · rw [hmk, update_self]
        · have hune : upSlot 1 (missCoord (Fin.insertNth (1 : Fin 5) true u.1)) ≠ upSlot 1 k :=
            fun hu ↦ hmk (upSlot_injective 1 hne hk1 hu)
          rw [update_of_ne hune, upperProf_upSlot _ _ hne, lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have hL : update a (edgeY5 1 k hk1.symm) t ∘ bL0Collapse ∘
                lowerInitSub (missCoord (Fin.insertNth (1 : Fin 5) true u.1)) =
              a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth (1 : Fin 5) true u.1)) := by
            funext v; dsimp only [Function.comp_apply]
            exact update_of_ne (bL0_e1k_not_lower_tp0 k hk1 hk0 _ hne hmk v) t a
          change -eval (update a (edgeY5 1 k hk1.symm) t ∘ bL0Collapse ∘ lowerInitSub _) (topBSub Q) /
            eval (update a (edgeY5 1 k hk1.symm) t ∘ bL0Collapse ∘ lowerInitSub _) (topASub Q) = _
          rw [hL]; rfl
    obtain ⟨G₁, hG₁, hv1⟩ := peel_mobius_slot (α := Unit) (u_slot := w3Sub 1) hMA bL0_e12_uniq_tp0
      (hW1_bL0 2 (by decide)) hH_ne (fun _ a ↦ upperProf Q (a ∘ bL0Collapse) 1)
      (fun _ a t _ ↦ by rw [hupd_U1 2 (by decide) (by decide) a t, show upSlot 1 2 = w3Sub 1 by decide])
      (fun a ha _ ↦ hbase a ha)
    obtain ⟨G₂, hG₂, hv2⟩ := peel_mobius_slot (α := K) (u_slot := w3Sub 2) hMA bL0_e13_uniq_tp0
      (hW1_bL0 3 (by decide)) hG₁ (fun z₁ a ↦ update (upperProf Q (a ∘ bL0Collapse) 1) (w3Sub 1) z₁)
      (fun z₁ a t _ ↦ by
        rw [hupd_U1 3 (by decide) (by decide) a t, show upSlot 1 3 = w3Sub 2 by decide,
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 2)])
      (fun a ha z₁ ↦ hv1 a ha () z₁)
    obtain ⟨G₃, hG₃, hv3⟩ := peel_mobius_slot (α := K × K) (u_slot := w3Sub 3) hMA bL0_e14_uniq_tp0
      (hW1_bL0 4 (by decide)) hG₂
      (fun pz a ↦ update (update (upperProf Q (a ∘ bL0Collapse) 1) (w3Sub 1) pz.1) (w3Sub 2) pz.2)
      (fun pz a t _ ↦ by
        rw [hupd_U1 4 (by decide) (by decide) a t, show upSlot 1 4 = w3Sub 3 by decide,
          Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 3),
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 3)])
      (fun a ha pz ↦ hv2 a ha pz.1 pz.2)
    exact ⟨G₃, hG₃, fun a ha z₁ z₂ z₃ ↦ hv3 a ha (z₁, z₂) z₃⟩
  obtain ⟨G₃A, hG₃A, hvA⟩ := hpeelR (topASub Q) (degreeOf_topASub_le_one hMA) hUA
  obtain ⟨G₃B, hG₃B, hvB⟩ := hpeelR (topBSub Q) (degreeOf_topBSub_le_one hMA) hUB
  -- Combine guards and specialize to the 9 free weight-≤ 2 coordinates of `tripleCollapse`.
  classical
  let G_fin : MvPolynomial (InitialVertex 4) K := G₃A * G₃B
  have hG_fin : G_fin ≠ 0 := mul_ne_zero hG₃A hG₃B
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_fin
  let S9 : Finset NonTop4 :=
    Finset.univ.filter (fun u : NonTop4 ↦ Cube.weight u.1 ≤ 2 ∧ tripleCollapse u = u)
  let imgS9 : NonTop4 → InitialVertex 4 := fun u ↦ bL0Collapse (upperInitMap 1 u)
  let liftA : InitialVertex 4 → MvPolynomial NonTop4 K := fun w ↦
    if hex : ∃ u ∈ S9, imgS9 u = w then X hex.choose else C (a₀ w)
  let G_sub : MvPolynomial NonTop4 K := MvPolynomial.aeval liftA G_fin
  have hG_sub_ev (g : NonTop4 → K) : eval g G_sub =
      eval (fun w : InitialVertex 4 ↦ if hex : ∃ u ∈ S9, imgS9 u = w then g hex.choose else a₀ w)
        G_fin := by
    rw [eval_aeval_eq_tp0]
    refine congrArg (fun f ↦ eval f G_fin) (funext fun w ↦ by dsimp only [liftA]; split_ifs <;> simp)
  have hG_sub_ne : G_sub ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (fun u : NonTop4 ↦ a₀ (imgS9 u))) h0
    rw [map_zero, hG_sub_ev] at he
    have harg : (fun w : InitialVertex 4 ↦
        if hex : ∃ u ∈ S9, imgS9 u = w then a₀ (imgS9 hex.choose) else a₀ w) = a₀ := by
      funext w; split_ifs with hex
      · rw [hex.choose_spec.2]
      · rfl
    rw [harg] at he; exact ha₀ he
  -- Elementary 3-line graph Wronskian kill on `tripleCollapse`!
  have huniq_y0 : ∀ u : NonTop4, tripleCollapse u = tripleCollapse (w3Sub 0) ↔ u = w3Sub 0 := by
    decide
  have hfix_y0 : tripleCollapse (w3Sub 0) = w3Sub 0 := by decide
  have hdeg_tr (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
      (rename tripleCollapse R).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage tripleCollapse R (w3Sub 0)
      (fun u hu ↦ (huniq_y0 u).mp hu)
    rw [hfix_y0] at h1
    exact h1.trans hR
  have hdegA := hdeg_tr (topASub Q) (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hdegB := hdeg_tr (topBSub Q) (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hW_ren : rename tripleCollapse (wronskianSub Q (w3Sub 0)) =
      pderiv (w3Sub 0) (rename tripleCollapse (topASub Q)) *
        evalZeroVar (w3Sub 0) (rename tripleCollapse (topBSub Q)) -
      evalZeroVar (w3Sub 0) (rename tripleCollapse (topASub Q)) *
        pderiv (w3Sub 0) (rename tripleCollapse (topBSub Q)) := by
    unfold wronskianSub
    have hpdA := pderiv_rename_of_unique_preimage_tp0 tripleCollapse (w3Sub 0) huniq_y0 (topASub Q)
    have hpdB := pderiv_rename_of_unique_preimage_tp0 tripleCollapse (w3Sub 0) huniq_y0 (topBSub Q)
    rw [hfix_y0] at hpdA hpdB
    rw [map_sub, map_mul, map_mul, ← hpdA, ← hpdB]
    have hlinA := eq_X_mul_pderiv_add_evalZeroVar hdegA
    have hlinB := eq_X_mul_pderiv_add_evalZeroVar hdegB
    linear_combination pderiv (w3Sub 0) (rename tripleCollapse (topASub Q)) * hlinB -
      pderiv (w3Sub 0) (rename tripleCollapse (topBSub Q)) * hlinA
  have hW_triple : rename tripleCollapse (wronskianSub Q (w3Sub 0)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_sub_ne fun g hg ↦ ?_
    rw [hG_sub_ev] at hg
    let a : InitialData 4 K := fun w ↦
      if hex : ∃ u ∈ S9, imgS9 u = w then g hex.choose else a₀ w
    have ha_img : ∀ u ∈ S9, a (imgS9 u) = g u := fun u hu ↦ by
      dsimp only [a]; have hex : ∃ v ∈ S9, imgS9 v = imgS9 u := ⟨u, hu, rfl⟩
      rw [dite_eq_left hex]
      have hc := hex.choose_spec
      have hmem1 := Finset.mem_filter.mp hc.1
      have hmem2 := Finset.mem_filter.mp hu
      exact congrArg g (bL0_upper1_inj_triple_tp0 hex.choose u hmem1.2.1 hmem2.2.1 hmem1.2.2 hmem2.2.2 hc.2)
    have hg' : eval a G₃A * eval a G₃B ≠ 0 := by
      change eval a (G₃A * G₃B) ≠ 0 at hg
      rwa [map_mul] at hg
    have haA : eval a G₃A ≠ 0 := left_ne_zero_of_mul hg'
    have haB : eval a G₃B ≠ 0 := right_ne_zero_of_mul hg'
    let z₀ : K := lowerZ Q id (a ∘ bL0Collapse) 0
    have harg : update (update (update (upperProf Q (a ∘ bL0Collapse) 1)
          (w3Sub 1) (g (w3Sub 1))) (w3Sub 2) (g (w3Sub 2))) (w3Sub 3) (g (w3Sub 3)) =
        update g (w3Sub 0) z₀ ∘ tripleCollapse := by
      funext u; dsimp only [Function.comp_apply]
      by_cases hu3 : u = w3Sub 3
      · subst hu3
        simp [show tripleCollapse (w3Sub 3) = w3Sub 3 by decide,
          show w3Sub 3 ≠ w3Sub 0 by decide]
      · by_cases hu2 : u = w3Sub 2
        · subst hu2
          simp [show tripleCollapse (w3Sub 2) = w3Sub 2 by decide,
            show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 3 by decide]
        · by_cases hu1 : u = w3Sub 1
          · subst hu1
            simp [show tripleCollapse (w3Sub 1) = w3Sub 1 by decide,
              show w3Sub 1 ≠ w3Sub 0 by decide, show w3Sub 1 ≠ w3Sub 2 by decide,
              show w3Sub 1 ≠ w3Sub 3 by decide]
          · by_cases hu0 : u = w3Sub 0
            · subst hu0
              rw [update_of_ne (by decide), update_of_ne (by decide), update_of_ne (by decide),
                hfix_y0, update_self, show w3Sub 0 = upSlot 1 0 by decide,
                upperProf_upSlot Q (a ∘ bL0Collapse) (by decide : (0 : Fin 5) ≠ 1)]
            · rw [update_of_ne hu3, update_of_ne hu2, update_of_ne hu1]
              have hne0 : tripleCollapse u ≠ w3Sub 0 := fun h0 ↦
                hu0 ((huniq_y0 u).mp (by rwa [hfix_y0]))
              rw [update_of_ne hne0]
              have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
                wt_ins1_lt4_of_ne_w3_tp0 u hu0 hu1 hu2 hu3
              rw [upperProf_of_lt _ _ _ _ hw]; dsimp only [Function.comp_apply]
              rw [bL0_upper1_le2_fac_tp0 u hw]
              have hmem : tripleCollapse u ∈ S9 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, tripleCollapse_le2_mem_tp0 u hu0 hu1 hu2 hu3⟩
              exact ha_img (tripleCollapse u) hmem
    have hA0 := hvA a haA (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3))
    have hB0 := hvB a haB (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3))
    rw [harg, ← eval_rename, eval_update_linear hdegA] at hA0
    rw [harg, ← eval_rename, eval_update_linear hdegB] at hB0
    -- 3-line graph Wronskian identity: `a₁ (b₀ + z₀ b₁) - b₁ (a₀ + z₀ a₁) = a₁ b₀ - a₀ b₁`.
    rw [hW_ren, map_sub, map_mul, map_mul]
    linear_combination
      eval g (pderiv (w3Sub 0) (rename tripleCollapse (topASub Q))) * hB0 -
      eval g (pderiv (w3Sub 0) (rename tripleCollapse (topBSub Q))) * hA0
  -- Restrict from `tripleCollapse` to `s1Collapse4`, contradicting Fact E!
  apply hWy0_s1
  have hc : s1Collapse4 = s1Collapse4 ∘ tripleCollapse :=
    funext fun u ↦ (s1Collapse4_tripleCollapse_tp0 u).symm
  rw [hc, ← rename_rename, hW_triple, map_zero]

/-! ## Section 4. Layered-Locus & `SingData` Wrappers -/

/-- **Theorem TP0 (Layered `wLowCollapse` form):**
If `Q` is an `AllDegCandidate` over `[Infinite K]` with `A_layer ≠ 0` and
`W_{l₁}|_layer ≠ 0`, then `l₀` is alive on the top profile. -/
theorem tpAlive_y0_of_wLow [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q)
    (hA_wLow : rename wLowCollapse (topASub Q) ≠ 0)
    (hW1_wLow : rename wLowCollapse (wronskianSub Q (w3Sub 1)) ≠ 0) :
    rename topProfCollapse (wronskianSub Q (w3Sub 0)) ≠ 0 := by
  refine tpAlive_y0_of_s1Alive_y1 h ?_ ?_
  · intro h0; apply hA_wLow
    have hc : wLowCollapse = wLowCollapse ∘ topProfCollapse :=
      funext fun u ↦ (wLowCollapse_topProfCollapse u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  · intro h0; apply hW1_wLow
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
      funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, h0, map_zero]

private theorem eval_extTop4_eq_tp0 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
  have hlin := eval_update_linear (hMA top4V) (extTop4 g 0) t
  have hupd : update (extTop4 g 0) top4V t = extTop4 g t := by
    funext v; unfold extTop4
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  rw [hupd] at hlin
  rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT]
  have hupd0 : update (extTop4 g 0) top4V 0 = extTop4 g 0 := by
    funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
  rw [hupd0]
  have h0 : eval (extTop4 g 0) (evalZeroVar top4V Q) = eval (extTop4 g 0) Q := by
    rw [eval_evalZeroVar, hupd0]
  rw [h0]

private theorem eval_pderiv_extTop4_tp0 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (v : NonTop4) (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) (pderiv v.1 Q) =
      eval g (pderiv v (topBSub Q)) + t * eval g (pderiv v (topASub Q)) := by
  have hQ1 := eval_update_linear (hMA v.1) (extTop4 g t) 1
  have hQ0 := eval_update_linear (hMA v.1) (extTop4 g t) 0
  have hupd (s : K) : update (extTop4 g t) v.1 s = extTop4 (update g v s) t := by
    funext w; unfold extTop4
    by_cases hw : w = top4V
    · subst hw; rw [update_of_ne v.2.symm]; simp
    · by_cases hwv : w = v.1
      · subst hwv; simp [v.2]
      · have hne : (⟨w, hw⟩ : NonTop4) ≠ v := fun h' ↦ hwv (congrArg Subtype.val h')
        simp [hw, hwv, hne]
  rw [hupd 1, eval_extTop4_eq_tp0 hMA] at hQ1
  rw [hupd 0, eval_extTop4_eq_tp0 hMA] at hQ0
  have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 1
  have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 0
  have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 1
  have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 0
  linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0)

/-- Bridge from `allDegAlpha Q ≠ 0` to `rename wLowCollapse (topASub Q) ≠ 0`. -/
theorem wLowA_ne_of_allDegAlpha_ne [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) :
    rename wLowCollapse (topASub Q) ≠ 0 := by
  intro h0; apply hα
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
  have h1 (a : K) : eval (wLowNonTop a (m 0) (m 1) (m 2)) (topASub Q) = 0 := by
    have := congrArg (MvPolynomial.eval ![a, m 0, m 1, m 2]) h0
    rwa [map_zero, eval_rename_wLowCollapse] at this
  have hlay (a b : K) :
      eval ![a, m 0, m 1, m 2, b] (layerPoly Q) =
        eval (wLowNonTop a (m 0) (m 1) (m 2)) (topBSub Q) +
          b * eval (wLowNonTop a (m 0) (m 1) (m 2)) (topASub Q) := by
    rw [eval_layerPoly]
    have harg : (fun v : Vertex 4 ↦ (![a, m 0, m 1, m 2, b] : Fin 5 → K) (weightFin5 v)) =
        extTop4 (wLowNonTop a (m 0) (m 1) (m 2)) b := by
      funext v; unfold extTop4 wLowNonTop wLowCollapse; fin_cases v <;> rfl
    rw [harg, eval_extTop4_eq_tp0 hMA]
  have hdec (a b : K) :
      eval ![a, m 0, m 1, m 2, b] (layerPoly Q) =
        eval m (allDegAlpha Q) * a * b + eval m (allDegBeta Q) * a +
        eval m (allDegGamma Q) * b + eval m (allDegDelta Q) := by
    rw [layerPoly_eq_allDegDecomp hMA]
    have hm : ((![a, m 0, m 1, m 2, b] : Fin 5 → K) ∘ midToFin5) = m := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hm]; rfl
  have e00 := (hlay 0 0).symm.trans (hdec 0 0)
  have e01 := (hlay 0 1).symm.trans (hdec 0 1)
  have e10 := (hlay 1 0).symm.trans (hdec 1 0)
  have e11 := (hlay 1 1).symm.trans (hdec 1 1)
  rw [h1 0] at e00 e01; rw [h1 1] at e10 e11
  linear_combination -(e11 - e10 - e01 + e00)

/-- Bridge from `clearedGradX Q v.1 ≠ 0` (with `allDegAlpha Q ≠ 0` and `allDegDisc Q = 0`)
to `rename wLowCollapse (wronskianSub Q v) ≠ 0`. -/
theorem wLowWronskian_ne_of_clearedGradX_ne [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (v : NonTop4) (hg : clearedGradX Q v.1 ≠ 0) :
    rename wLowCollapse (wronskianSub Q v) ≠ 0 := by
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hA4 : allDegA Q ≠ 0 := by
    intro h0
    have hpd : pderiv (0 : Fin 4) (allDegA Q) = rename Fin.succ (allDegAlpha Q) := by
      unfold allDegA
      rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_same, mul_one]
      have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
        induction F using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [map_add, hp, hq, add_zero]
        | mul_X p i ih =>
          simp only [map_mul, rename_X, pderiv_mul, pderiv_X, ih, mul_zero, add_zero,
            Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 4) K) (Fin.succ_ne_zero i), zero_mul]
      rw [hr, hr]; ring
    rw [h0, map_zero] at hpd
    exact hα4 hpd.symm
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hα4 hA4) hg)
  rw [map_mul, map_mul, eval_rename] at hx
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
  rw [hmid] at hx
  have hxα : eval (midTriple x) (allDegAlpha Q) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hxA : eval x (allDegA Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hxg : eval x (clearedGradX Q v.1) ≠ 0 := right_ne_zero_of_mul hx
  rw [eval_clearedGradX Q v.1 x hxα] at hxg
  have hpd_ne : eval (splitProfX Q x) (pderiv v.1 Q) ≠ 0 := right_ne_zero_of_mul hxg
  have hprof : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
    funext w; rw [splitProfX_eq_weightFin5]
    unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
  rw [hprof, eval_pderiv_extTop4_tp0 hMA] at hpd_ne
  -- Compute `A(wLowNonTop) = eval x (allDegA Q)` and `B(wLowNonTop) + x4Val * A(wLowNonTop) = 0`.
  have hlay (b : K) :
      eval ![x 0, x 1, x 2, x 3, b] (layerPoly Q) =
        eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) +
          b * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) := by
    rw [eval_layerPoly]
    have harg : (fun w : Vertex 4 ↦ (![x 0, x 1, x 2, x 3, b] : Fin 5 → K) (weightFin5 w)) =
        extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) b := by
      funext w; unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
    rw [harg, eval_extTop4_eq_tp0 hMA]
  have hdec (b : K) :
      eval ![x 0, x 1, x 2, x 3, b] (layerPoly Q) =
        eval x (allDegA Q) * b +
        (eval (midTriple x) (allDegBeta Q) * x 0 + eval (midTriple x) (allDegDelta Q)) := by
    rw [layerPoly_eq_allDegDecomp hMA]
    have hm : ((![x 0, x 1, x 2, x 3, b] : Fin 5 → K) ∘ midToFin5) = midTriple x := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hm]
    have hA_ev : eval x (allDegA Q) =
        eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q) := by
      unfold allDegA; simp only [map_add, map_mul, eval_rename, eval_X, hmid]
    rw [hA_ev]
    have h0 : (![x 0, x 1, x 2, x 3, b] : Fin 5 → K) 0 = x 0 := rfl
    have h4 : (![x 0, x 1, x 2, x 3, b] : Fin 5 → K) 4 = b := rfl
    rw [h0, h4]; ring
  have hA_eq : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = eval x (allDegA Q) := by
    have e0 := (hlay 0).symm.trans (hdec 0)
    have e1 := (hlay 1).symm.trans (hdec 1)
    linear_combination e1 - e0
  have hB_eq : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) =
      eval (midTriple x) (allDegBeta Q) * x 0 + eval (midTriple x) (allDegDelta Q) := by
    have e0 := (hlay 0).symm.trans (hdec 0)
    linear_combination e0
  have hdisc0 : eval (midTriple x) (allDegAlpha Q) * eval (midTriple x) (allDegDelta Q) -
      eval (midTriple x) (allDegBeta Q) * eval (midTriple x) (allDegGamma Q) = 0 := by
    have := congrArg (MvPolynomial.eval (midTriple x)) hΔ
    simpa [allDegDisc] using this
  have hBA : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) +
      x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = 0 := by
    rw [hA_eq, hB_eq]
    have hA_ev : eval x (allDegA Q) =
        eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q) := by
      unfold allDegA; simp only [map_add, map_mul, eval_rename, eval_X, hmid]
    rw [hA_ev]; unfold x4Val; field_simp [hxα]; linear_combination hdisc0
  intro hW0
  have hev := congrArg (MvPolynomial.eval ![x 0, x 1, x 2, x 3]) hW0
  rw [map_zero, eval_rename_wLowCollapse, wronskianSub, map_sub, map_mul, map_mul] at hev
  have hmul : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) *
      (eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv v (topBSub Q)) +
        x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv v (topASub Q))) = 0 := by
    linear_combination -hev + eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv v (topASub Q)) * hBA
  rw [hA_eq] at hmul
  exact hpd_ne ((mul_eq_zero.mp hmul).resolve_left hxA)

/-- **Theorem TP0 (`AllDegCandidate` + `clearedGradX` form, arbitrary `[Infinite K]`):**
For any `AllDegCandidate Q` over `[Infinite K]` with `allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`,
and `clearedGradX Q (lagW3 1) ≠ 0`, `l₀ = w3Sub 0` is alive on the top profile. -/
theorem tpAlive_y0_of_allDeg_clearedGradX [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hg1 : clearedGradX Q (lagW3 1) ≠ 0) :
    rename topProfCollapse (wronskianSub Q (w3Sub 0)) ≠ 0 :=
  tpAlive_y0_of_wLow h (wLowA_ne_of_allDegAlpha_ne h.multiAffine hα)
    (wLowWronskian_ne_of_clearedGradX_ne h.multiAffine hα hΔ (w3Sub 1) hg1)

/-- **Theorem TP0 (`SingData` form):**
For any `Q` satisfying `SingData Q` over `[CharZero K] [IsAlgClosed K]` with
`clearedGradX Q (lagW3 1) ≠ 0` (in particular any `Q` in `O1SingCell1`, i.e., `SingW3SuppEq Q {1}`),
`l₀ = w3Sub 0` is alive on the top profile: `rename topProfCollapse (wronskianSub Q (w3Sub 0)) ≠ 0`. -/
theorem tpAlive_y0_of_singData_lagW3_1 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hg1 : clearedGradX Q (lagW3 1) ≠ 0) :
    rename topProfCollapse (wronskianSub Q (w3Sub 0)) ≠ 0 :=
  tpAlive_y0_of_allDeg_clearedGradX (allDegCandidate_of_isBHCCPoly h.hQ).1 h.hα h.hΔ hg1

end TheoremTP0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
