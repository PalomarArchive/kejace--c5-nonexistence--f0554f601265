module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaZ

/-!
# `P` does not vanish identically on the first `S₁`-block (`LeafBetaBlock0`)

For every `AllDegCandidate` over an infinite field, `P ≢ 0` on the block
`L = D ∩ {w₁₂ = w₁₃ = w₂₃}` (`not_block0Zero`). This is Step 3 of §7.5 of
`docs/conjectures/o1-level-inf-beta.md` (Lemma 14 of draft 1 of the round
`o1-leaf-beta-caseb-empty-20261201`), in a stronger form: no hypothesis on `S₁`.

* `rename_lowerT_topA_eq_zero_of_lowerDeg`: the engine of `LeafBetaZ` with an arbitrary target
  lower `t` in place of `0`.
* Placement `ψ` (`psiCollapse5`: `a₂, a₃, a₄ ↦ a₁`, `a₂₄, a₃₄ ↦ a₂₃`): lower `0` lies on `L`
  (degenerate if `P ≡ 0` on `L`), lower `1` on `S₁`, lowers `2, 3, 4` on `T₀`. The `c₀` identity
  with `j₀ = 0`, `i = 1` and the sweep of upper `1` at `y₁` of lowers `2, 3, 4` (`tripleAlive_y1`)
  make upper `0` degenerate; the sweep of upper `0` at `y₀` of lowers `2, 3, 4`
  (`tripleAlive_y0`) with lower `1` unswept gives `A ≡ 0` on `S₁`. The same for `invertPoly P`
  gives `B ≡ 0` on `S₁`, against `not_s1Zero`.

So Theorem 7.2 of the dossier (no `AllDegCandidate` in Stratum 5c has `y₀` alive on `S₁`) is
reduced to its Steps 1-2 (the normal form of Statement B2 and `P ≡ 0` on `L`);
`gapLeafBeta_of_block0_of_y0Dead` records the two remaining inputs of `GapLeafBeta` as explicit
hypotheses.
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

section LeafBetaBlock0

variable {K : Type*} [Field K]

theorem rename_lowerT_topA_eq_zero_of_lowerDeg [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) (t r : Fin 5) (hr : r ≠ t)
    (hdeg : ∀ a : InitialData 4 K, eval (a ∘ φ) (lowerA4 (polyFn P) r) = 0 ∧
      eval (a ∘ φ) (lowerB4 (polyFn P) r) = 0)
    (k : Fin 3 → Fin 5) (hk_inj : Injective k) (hk_r : ∀ j, k j ≠ r) (hk_0 : ∀ j, k j ≠ t)
    (hcov : ∀ m : Fin 5, m ≠ t → m ≠ r → ∃ j, k j = m)
    (hA : ∀ j, rename φ (lowerA4 (polyFn P) (k j)) ≠ 0)
    (v : Fin 3 → InitialVertex 4)
    (hφ0 : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth t true u.1) < 4} ↦
      φ ⟨Fin.insertNth t true u.1.1, u.2⟩))
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4)
      (hw : Cube.weight (Fin.insertNth t true u.1) < 4),
      φ ⟨Fin.insertNth t true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin 3, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hW : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0)
    (v' : Fin 3 → InitialVertex 4)
    (hφr : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv'_not_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v' j)
    (hv'_tri : ∀ i j : Fin 3, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v' j)
    (s' : Fin 3 → NonTop4)
    (hv'_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v' j ↔ u = s' j)
    (hW' : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s' j)) ≠ 0) :
    rename φ (lowerA4 (polyFn P) t) = 0 := by
  classical
  have hMA := h.multiAffine
  have hcov0 : ∀ m' : Fin 5, m' ≠ t → m' ≠ r → ∃ j, k j = m' := hcov
  have hcovr : ∀ m' : Fin 5, m' ≠ r → m' ≠ t → ∃ j, k j = m' := fun m' h1 h2 ↦ hcov m' h2 h1
  -- Step 1: upper `r` is degenerate on `φ`.
  have hstep1 (U : MvPolynomial (InitialVertex 4) K)
      (hU : U = upperA4 (polyFn P) r ∨ U = upperB4 (polyFn P) r) : rename φ U = 0 := by
    by_contra hU0
    refine false_of_sweep3_wronskian h φ t r k hk_inj hk_0 hcov0 v hφ0 hv_not_up hv_tri s hv_slot
      hA hW (rename φ U) hU0 ?_
    intro a haU hlow
    rw [eval_rename] at haU
    have hlowA : ∀ j : Fin 5, j ≠ r → j ≠ t → eval (a ∘ φ) (lowerA4 (polyFn P) j) ≠ 0 := by
      intro j hjr hj0
      obtain ⟨i, rfl⟩ := hcov j hj0 hjr
      exact hlow i
    set σ := upSlot t r
    set g := collapseUpperProf P φ a t
    have e0 := c0_identity_collapse h φ (j₀ := r) (i := t) hr a (hdeg a).1 (hdeg a).2 hlowA 0
    have e1 := c0_identity_collapse h φ (j₀ := r) (i := t) hr a (hdeg a).1 (hdeg a).2 hlowA 1
    rw [eval_wronskianSub_two_point hMA σ g]
    set UA := eval (a ∘ φ) (upperA4 (polyFn P) r)
    set UB := eval (a ∘ φ) (upperB4 (polyFn P) r)
    rcases hU with rfl | rfl
    · refine (mul_eq_zero.mp (?_ : UA * _ = 0)).resolve_left haU
      linear_combination (eval (update g σ 1) (topASub P)) * e0 -
        (eval (update g σ 0) (topASub P)) * e1
    · refine (mul_eq_zero.mp (?_ : UB * _ = 0)).resolve_left haU
      linear_combination (eval (update g σ 1) (topBSub P)) * e0 -
        (eval (update g σ 0) (topBSub P)) * e1
  have hUA := hstep1 _ (Or.inl rfl)
  have hUB := hstep1 _ (Or.inr rfl)
  -- Step 2: the sweep of upper `r`.
  by_contra hA0
  refine false_of_sweep3_wronskian h φ r t k hk_inj hk_r hcovr v' hφr hv'_not_up hv'_tri s'
    hv'_slot hA hW' (rename φ (lowerA4 (polyFn P) t)) hA0 ?_
  intro a ha0 hlow
  rw [eval_rename] at ha0
  have hall : ∀ j : Fin 5, j ≠ r → eval (a ∘ φ) (lowerA4 (polyFn P) j) ≠ 0 := by
    intro j hjr
    by_cases hj0 : j = t
    · subst hj0; exact ha0
    · obtain ⟨i, rfl⟩ := hcov j hj0 hjr
      exact hlow i
  have hprod : (∏ j ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn P) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hall j (Finset.mem_erase.mp hj).1
  have hEA := eval_upperA4_of_lowerA4_ne_zero hMA (a ∘ φ) r hall
  have hEB := eval_upperB4_of_lowerA4_ne_zero hMA (a ∘ φ) r hall
  dsimp only at hEA hEB
  have hzA : eval (a ∘ φ) (upperA4 (polyFn P) r) = 0 := by
    have := congrArg (MvPolynomial.eval a) hUA; rwa [eval_rename, map_zero] at this
  have hzB : eval (a ∘ φ) (upperB4 (polyFn P) r) = 0 := by
    have := congrArg (MvPolynomial.eval a) hUB; rwa [eval_rename, map_zero] at this
  rw [hzA] at hEA
  rw [hzB] at hEB
  have hfA : eval (collapseUpperProf P φ a r) (topASub P) = 0 :=
    (mul_eq_zero.mp hEA.symm).resolve_left hprod
  have hfB : eval (collapseUpperProf P φ a r) (topBSub P) = 0 :=
    (mul_eq_zero.mp hEB.symm).resolve_left hprod
  rw [wronskianSub, map_sub, map_mul, map_mul, hfA, hfB, mul_zero, zero_mul, sub_zero]


/-- Placement `ψ`: `a₂, a₃, a₄ ↦ a₁`, `a₂₄, a₃₄ ↦ a₂₃`. -/
def psiCollapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 2 ∨ w = w1Init 3 ∨ w = w1Init 4 then w1Init 1
  else if w = w2Init 2 4 (by decide) ∨ w = w2Init 3 4 (by decide) then w2Init 2 3 (by decide)
  else w

/-- The first block `L = D ∩ {w₁₂ = w₁₃ = w₂₃}`: `u₁, u₂, u₃ ↦ u₀`, `w₁₃, w₂₃ ↦ w₁₂`. -/
def block0Collapse (u : NonTop4) : NonTop4 :=
  if u = w1Sub 1 ∨ u = w1Sub 2 ∨ u = w1Sub 3 then w1Sub 0
  else if u = w2Sub 1 3 (by decide) ∨ u = w2Sub 2 3 (by decide) then w2Sub 1 2 (by decide)
  else u

theorem psi_fac0 : ∀ u : NonTop4,
    psiCollapse5 (lowerInitSub 0 u) = collEmb psiCollapse5 block0Collapse 0 (block0Collapse u) := by
  decide
theorem psi_fac1 : ∀ u : NonTop4,
    psiCollapse5 (lowerInitSub 1 u) = collEmb psiCollapse5 s1Collapse4 1 (s1Collapse4 u) := by
  decide
theorem psi_inj1 : Injective (collEmb psiCollapse5 s1Collapse4 1) := by decide
theorem psi_facT : ∀ k : Fin 5, 2 ≤ k.val → ∀ u : NonTop4,
    psiCollapse5 (lowerInitSub k u) = collEmb psiCollapse5 tripleCollapse k (tripleCollapse u) := by
  decide
theorem psi_injT : ∀ k : Fin 5, 2 ≤ k.val → Injective (collEmb psiCollapse5 tripleCollapse k) := by
  decide

/-- `P ≡ 0` on the first block gives `A ≡ 0` on `S₁`. -/
theorem rename_s1_topA_eq_zero_of_block0Zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hA : rename block0Collapse (topASub P) = 0)
    (hB : rename block0Collapse (topBSub P) = 0) : rename s1Collapse4 (topASub P) = 0 := by
  have hMA := h.multiAffine
  have hk : ∀ j : Fin 3, 2 ≤ ((![2, 3, 4] : Fin 3 → Fin 5) j).val := by decide
  have hAT : rename tripleCollapse (topASub P) ≠ 0 := fun h0 ↦
    tripleAlive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  exact topA_eq_zero_of_lower_fac hMA psi_fac1 psi_inj1
    (rename_lowerT_topA_eq_zero_of_lowerDeg h psiCollapse5 1 0 (by decide)
      (lowerDeg_of_fac hMA psi_fac0 hA hB) ![2, 3, 4] (by decide) (by decide) (by decide)
      (by decide) (fun j ↦ lower_pair_ne hMA (psi_facT _ (hk j)) (psi_injT _ (hk j)) hAT)
      ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)]
      (by decide) (by decide) (by decide) ![w3Sub 1, w3Sub 1, w3Sub 1] (by decide)
      (fun j ↦ lower_rename_ne_zero_of_fac (psi_facT _ (hk j)) (psi_injT _ (hk j)) (by
        fin_cases j <;> exact tripleAlive_y1 h))
      ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
      (by decide) (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide)
      (fun j ↦ lower_rename_ne_zero_of_fac (psi_facT _ (hk j)) (psi_injT _ (hk j)) (by
        fin_cases j <;> exact tripleAlive_y0 h)))

/-- **No `AllDegCandidate` vanishes identically on the first block `D ∩ {w₁₂ = w₁₃ = w₂₃}`.** -/
theorem not_block0Zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hA : rename block0Collapse (topASub P) = 0) (hB : rename block0Collapse (topBSub P) = 0) :
    False := by
  have hMA := h.multiAffine
  obtain ⟨hQA, hQB⟩ := rename_topAB_invertPoly_eq_zero hMA hA hB
  have hSA := rename_s1_topA_eq_zero_of_block0Zero h hA hB
  have hSQ := rename_s1_topA_eq_zero_of_block0Zero (allDegCandidate_invertPoly h) hQA hQB
  have hSB : rename s1Collapse4 (topBSub P) = 0 := by
    by_contra hne; exact rename_topASub_invertPoly_ne hMA hne hSQ
  exact not_s1Zero h hSA hSB

/-- **Where Leaf `(β)` stands.** `GapLeafBeta K` follows from two statements, given as explicit
hypotheses (they are not proved): `H₁`, Steps 1-2 of Theorem 7.2 of the dossier (in Stratum 5c, `y₀`
alive on `S₁` forces `P ≡ 0` on the first block); `H₂`, the branch "`y₀` dead on `S₁`", where
everything kernel-checked is supplied: all nine uncollapsed slots dead on `S₁`
(`s1AllDead_of_dead_y0`) and `P ≢ 0` on `S₁` (`not_s1Zero`). Step 3 is `not_block0Zero`. -/
theorem gapLeafBeta_of_block0_of_y0Dead [Infinite K]
    (H₁ : ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
      rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0 →
      rename block0Collapse (topASub P) = 0 ∧ rename block0Collapse (topBSub P) = 0)
    (H₂ : ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
      ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
      rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0 →
      (rename s1Collapse4 (wronskianSub P bSub) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w1Sub 0)) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w2Sub 0 1 (by decide))) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w2Sub 0 2 (by decide))) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w2Sub 0 3 (by decide))) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w3Sub 1)) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w3Sub 2)) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w3Sub 3)) = 0) →
      ¬ (rename s1Collapse4 (topASub P) = 0 ∧ rename s1Collapse4 (topBSub P) = 0) → False) :
    GapLeafBeta K := by
  intro P h h5c hnI1 hn4
  by_cases hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0
  · exact H₂ P h h5c hnI1 hn4 hy0 (s1AllDead_of_dead_y0 h hy0) fun hz ↦ not_s1Zero h hz.1 hz.2
  · obtain ⟨hA, hB⟩ := H₁ P h h5c hy0
    exact not_block0Zero h hA hB

end LeafBetaBlock0

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
