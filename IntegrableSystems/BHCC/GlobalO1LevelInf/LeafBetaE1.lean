module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaSummary

/-!
# Stratum 5c with `y₀` alive on `S₁`: `u₀` and `w₀₃` are dead on `S₁` (`LeafBetaE1`, O1 lane BETA)

The engine statement (E1) of `docs/conjectures/o1-level-inf-beta.md` §2, for the slots `u₀` and
`w₀₃`, from the rule cores `results/beta_core_E1_*.txt` and `results/beta_core_H23_y2_Dfacts.txt`.

* `tripleAlive_y3`, `pairAlive_y3`: `y₃` is alive on `T₀` and on `H₂₃` (it is alive on `D`).
* `pairAlive_w01`: `w₀₁` is alive on `H₂₃` (PRIV rule in `a₂ = a₃ = a₄`, vertex `{0,1}`).
* `pairAlive_y2`: `y₂` is alive on `H₂₃` (EDGE rule in `a₃ = a₄`, vertex `{1,2,4}`), for every
  `AllDegCandidate`.
* `stratum5c_u0_dead_of_y0_alive`, `stratum5c_w03_dead_of_y0_alive`: in Stratum 5c with `y₀` alive
  on `S₁`, the slots `u₀` and `w₀₃` are dead on `S₁` (EDGE rule in `φ₁`, vertex `{1,3,4}`: `y₁` is
  dead on `S₁`, so upper `2` of `φ₁` is degenerate; an alive slot `u₀` or `w₀₃` on `S₁` would make
  its profile dense in `H₂₃`).
* `stratum5c_caseB_factor_of_y0_alive`: `stratum5c_caseB_factor` with no dead-slot hypothesis.

`GapLeafBeta K` is not proved.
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

section LeafBetaE1

variable {K : Type*} [Field K]

/-! ## 1. Facts on `T₀` and `H₂₃` -/

/-- `y₃` is alive on `T₀`. -/
theorem tripleAlive_y3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    TripleAlive P (w3Sub 3) := fun h0 ↦
  diagAlive_y3 h (rename_eq_zero_of_comp_eq diagCollapse_tripleCollapse h0)

/-- `y₃` is alive on `H₂₃`. -/
theorem pairAlive_y3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    PairAlive P (w3Sub 3) := pairAlive_of_tripleAlive (tripleAlive_y3 h)

theorem theta_lower_ne_e01 : ∀ k : Fin 5, k.val < 2 → ∀ u : NonTop4,
    thetaCollapse5 (lowerInitSub k u) ≠ w2Init 0 1 (by decide) := by decide

theorem theta_embP_e01_iff : ∀ k : Fin 5, 2 ≤ k.val → ∀ u : NonTop4,
    collEmb thetaCollapse5 pairCollapse23 k u = w2Init 0 1 (by decide) ↔
      u = w2Sub 0 1 (by decide) := by decide

/-- **`w₀₁` is alive on `H₂₃`.** Placement `a₂ = a₃ = a₄`: the vertex `{0,1}` lies in lowers
`2, 3, 4` only, at the slot `w₀₁` of each (on `H₂₃`). It is the slot `u₀` of upper `0`, whose
profile is dense, and upper `4` does not contain it and is nondegenerate (slots `y₃`). -/
theorem pairAlive_w01 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    PairAlive P (w2Sub 0 1 (by decide)) := by
  intro hdead
  have hMA := h.multiAffine
  have hT0 := tripleAlive_y0 h
  have hT3 := tripleAlive_y3 h
  have hAT := topASub_ne_zero_of_tripleAlive hMA (by decide) hT0
  refine false_of_private h thetaCollapse5 (r₁ := 0) (r₂ := 4) (w2Init 0 1 (by decide))
    (w1Sub 0) (by decide) (by decide) (by decide) (by decide) ?_ (theta_lowerA_ne_zero hMA hAT)
    (theta_clearedUpperW0_ne_zero h hAT hT0 _) ?_
  · intro k a t
    by_cases hk : k.val < 2
    · exact lowerIndep_of_not_mem hMA thetaCollapse5 k _ (theta_lower_ne_e01 k hk) a t
    · exact lowerIndep_of_dead hMA thetaCollapse5 k _ (theta_lower_facP k (not_lt.mp hk))
        (w2Sub 0 1 (by decide)) (by decide) (theta_embP_e01_iff k (not_lt.mp hk)) hdead a t
  · refine clearedAB_ne_zero_of_clearedUpperW (u := w3Sub 0)
      (clearedUpperW_ne_zero_of_slots h thetaCollapse5 4 _ ![0, 1, 2, 3] (by decide) (by decide)
        (by decide) ![edgeY5 4 0 (by decide), edgeY5 4 1 (by decide), edgeY5 4 2 (by decide),
          edgeY5 4 3 (by decide)] (by decide) (by decide) (by decide)
        ![w3Sub 3, w3Sub 3, w3Sub 3, w3Sub 3] (by decide)
        (fun _ ↦ theta_lowerA_ne_zero hMA hAT _) ?_)
    intro j; fin_cases j
    · exact theta_lowerW_ne_zero 0 _ (fun _ ↦ hT3) (fun hk ↦ absurd hk (by decide))
    · exact theta_lowerW_ne_zero 1 _ (fun _ ↦ hT3) (fun hk ↦ absurd hk (by decide))
    · exact theta_lowerW_ne_zero 2 _ (fun hk ↦ absurd hk (by decide))
        (fun _ ↦ pairAlive_of_tripleAlive hT3)
    · exact theta_lowerW_ne_zero 3 _ (fun hk ↦ absurd hk (by decide))
        (fun _ ↦ pairAlive_of_tripleAlive hT3)

/-- **`y₂` is alive on `H₂₃`.** Placement `a₃ = a₄`: the vertex `{1,2,4}` lies in lowers `0, 3`
only, at the slot `y₂` of lower `0` (on `H₂₃`) and the slot `y₀` of lower `3` (free). Upper `3` is
nondegenerate (lowers `0, 1, 2` are swept at their slots `w₀₁`, lower `4` at `y₃`), and upper `0`
has a dense profile. -/
theorem pairAlive_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    PairAlive P (w3Sub 2) := by
  intro hdead
  have hMA := h.multiAffine
  have hy0 := pairAlive_y0 h
  have hw01 := pairAlive_w01 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  refine false_of_edge h phiCollapse5 (r₁ := 0) (r₂ := 3) (by decide) (by decide) ?_
    (phi_lowerA_ne_zero hMA hAP) ?_ (phi_clearedUpperW0_ne_zero h hAP hy0 _) ?_
  · intro a t
    exact lowerIndep_of_dead hMA phiCollapse5 0 _ (phi_lower_fac 0 (by decide)) (w3Sub 2)
      (by decide) (by decide) hdead a t
  · exact phi_lowerW_ne_zero h 3 _ (fun hk ↦ absurd hk (by decide))
  · refine clearedAB_ne_zero_of_clearedUpperW (u := w3Sub 0)
      (clearedUpperW_ne_zero_of_slots h phiCollapse5 3 _ ![0, 1, 2, 4] (by decide) (by decide)
        (by decide) ![w2Init 1 2 (by decide), w2Init 0 2 (by decide), w2Init 0 1 (by decide),
          edgeY5 3 4 (by decide)] (by decide) (by decide) (by decide)
        ![w2Sub 0 1 (by decide), w2Sub 0 1 (by decide), w2Sub 0 1 (by decide), w3Sub 3]
        (by decide) (fun _ ↦ phi_lowerA_ne_zero hMA hAP _) ?_)
    intro j; fin_cases j
    · exact phi_lowerW_ne_zero h 0 _ (fun _ ↦ hw01)
    · exact phi_lowerW_ne_zero h 1 _ (fun _ ↦ hw01)
    · exact phi_lowerW_ne_zero h 2 _ (fun _ ↦ hw01)
    · exact phi_lowerW_ne_zero h 4 _ (fun hk ↦ absurd hk (by decide))

/-! ## 2. The EDGE rule in `φ₁` -/

theorem phi1_upper2_pair_fac : ∀ (u u' : NonTop4)
    (hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4)
    (hw' : Cube.weight (Fin.insertNth (2 : Fin 5) true u'.1) < 4),
    phi1Collapse5 ⟨Fin.insertNth (2 : Fin 5) true u.1, hw⟩ =
      phi1Collapse5 ⟨Fin.insertNth (2 : Fin 5) true u'.1, hw'⟩ →
      pairCollapse23 u = pairCollapse23 u' := by decide

theorem pairCollapse23_fix_upper2 : ∀ u : NonTop4,
    ¬ Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4 → pairCollapse23 u = u := by decide

set_option maxHeartbeats 800000 in
/-- **EDGE rule in `φ₁` at the vertex `{1,3,4}`.** In Stratum 5c with `y₀` alive on `S₁`, the slot
`y₁` is dead on `S₁`, so upper `2` of `φ₁` cannot be nondegenerate. If lowers `0, 1` (on `S₁`) are
swept by vertices `v0, v1` at a slot `s` that is alive on `S₁`, the profile of upper `2` is dense in
`H₂₃` (lowers `3, 4` are swept at `y₂`) and upper `2` is nondegenerate: contradiction. -/
theorem false_of_stratum5c_phi1_edge [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (v0 v1 : InitialVertex 4) (s : NonTop4)
    (hv_inj : Injective (![v0, v1, edgeY5 2 3 (by decide)] : Fin 3 → InitialVertex 4))
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4)
      (hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4),
      phi1Collapse5 ⟨Fin.insertNth (2 : Fin 5) true u.1, hw⟩ ≠
        (![v0, v1, edgeY5 2 3 (by decide)] : Fin 3 → InitialVertex 4) j)
    (hv_tri : ∀ j j' : Fin 3, j < j' → ∀ u : NonTop4,
      phi1Collapse5 (lowerInitSub ((![0, 1, 3] : Fin 3 → Fin 5) j) u) ≠
        (![v0, v1, edgeY5 2 3 (by decide)] : Fin 3 → InitialVertex 4) j')
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4),
      phi1Collapse5 (lowerInitSub ((![0, 1, 3] : Fin 3 → Fin 5) j) u) =
        (![v0, v1, edgeY5 2 3 (by decide)] : Fin 3 → InitialVertex 4) j ↔
      u = (![s, s, w3Sub 2] : Fin 3 → NonTop4) j)
    (hsS : rename s1Collapse4 (wronskianSub P s) ≠ 0) : False := by
  classical
  have hMA := h.multiAffine
  have hy0 := pairAlive_y0 h
  have hy2 := pairAlive_y2 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hy1dead : rename s1Collapse4 (wronskianSub P (w3Sub 1)) = 0 := by
    have h1 := (stratum5c_y_dead_of_nvS1_zero h h5c
      ((nvS1_iff_rename_s1Collapse4 P 0).mpr hy0S)).1
    rwa [nvS1_iff_rename_s1Collapse4, not_not] at h1
  have hA : ∀ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    intro m
    by_cases hm : m.val < 2
    · exact phi1_lowerA_ne_zero_S hMA hAS m hm
    · exact phi1_lowerA_ne_zero_P hMA hAP m (not_lt.mp hm)
  have hWS (m : Fin 5) (hm : m.val < 2) (s' : NonTop4)
      (hs' : rename s1Collapse4 (wronskianSub P s') ≠ 0) :
      rename (phi1Collapse5 ∘ lowerInitSub m) (wronskianSub P s') ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi1_lower_facS m hm) (collEmb_phi1S_injective m hm) hs'
  refine false_of_edge h phi1Collapse5 (r₁ := 0) (r₂ := 2) (by decide) (by decide) ?_ hA ?_ ?_ ?_
  · intro a t
    exact lowerIndep_of_dead hMA phi1Collapse5 0 _ (phi1_lower_facS 0 (by decide)) (w3Sub 1)
      (by decide) (by decide) hy1dead a t
  · exact phi1_lowerW_ne_zero_P 2 (by decide) _ hy0
  · refine clearedUpperW_ne_zero_of_slots h phi1Collapse5 0 _ ![1, 2, 3, 4] (by decide)
      (by decide) (by decide) ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide),
        edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] (by decide) (by decide) (by decide)
      ![w3Sub 0, w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (fun _ ↦ hA _) ?_
    intro j; fin_cases j
    · exact hWS 1 (by decide) _ hy0S
    · exact phi1_lowerW_ne_zero_P 2 (by decide) _ hy0
    · exact phi1_lowerW_ne_zero_P 3 (by decide) _ hy0
    · exact phi1_lowerW_ne_zero_P 4 (by decide) _ hy0
  · by_contra hcon
    push Not at hcon
    have hzero := rename_topAB_eq_zero_of_sweep4_collapse h phi1Collapse5 2 4 (by decide)
      ![0, 1, 3] (by decide) (by decide) (by decide) (by decide)
      ![v0, v1, edgeY5 2 3 (by decide)] hv_inj (edgeY5 2 4 (by decide)) pairCollapse23
      phi1_upper2_pair_fac pairCollapse23_fix_upper2 hv_not_up (by decide) hv_tri (by decide)
      ![s, s, w3Sub 2] hv_slot (w3Sub 2) (by decide) hA ?_
      (phi1_lowerW_ne_zero_P 4 (by decide) _ hy2) hcon
    · exact hAP hzero.1
    · intro j; fin_cases j
      · exact hWS 0 (by decide) _ hsS
      · exact hWS 1 (by decide) _ hsS
      · exact phi1_lowerW_ne_zero_P 3 (by decide) _ hy2

/-- **Stratum 5c: `y₀` alive on `S₁` makes `u₀` dead on `S₁`.** -/
theorem stratum5c_u0_dead_of_y0_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    rename s1Collapse4 (wronskianSub P (w1Sub 0)) = 0 := by
  by_contra hs
  exact false_of_stratum5c_phi1_edge h h5c hy0S (w1Init 1) (w1Init 0) (w1Sub 0) (by decide)
    (by decide) (by decide) (by decide) hs

/-- **Stratum 5c: `y₀` alive on `S₁` makes `w₀₃` dead on `S₁`.** -/
theorem stratum5c_w03_dead_of_y0_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    rename s1Collapse4 (wronskianSub P (w2Sub 0 3 (by decide))) = 0 := by
  by_contra hs
  exact false_of_stratum5c_phi1_edge h h5c hy0S (w2Init 1 4 (by decide)) (w2Init 0 4 (by decide))
    (w2Sub 0 3 (by decide)) (by decide) (by decide) (by decide) (by decide) hs

/-! ## 3. Case (B) without hypotheses -/

/-- **Stratum 5c with `y₀` alive on `S₁`.** For every `AllDegCandidate` in Stratum 5c such that
`y₀` is alive on `S₁`: the pair `(A, B)` on `S₁` has an irreducible common factor `γ` that vanishes
on `Σ` and, placed on lower `0` of `φ₁`, divides `W_{y₁}(P)` on `H₂₃` in the coordinates of one of
the lowers `2, 3, 4`. -/
theorem stratum5c_caseB_factor_of_y0_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    ∃ (γ : MvPolynomial NonTop4 K) (v : NonTop4), Irreducible γ ∧ sigmaCollapse4 v ≠ v ∧
      γ.degreeOf v = 1 ∧ γ ∣ rename s1Collapse4 (topASub P) ∧
      γ ∣ rename s1Collapse4 (topBSub P) ∧ rename sigmaCollapse4 γ = 0 ∧
      ∃ j : Fin 3, rename iota0 γ ∣
        rename (phi1Collapse5 ∘ lowerInitSub (![2, 3, 4] j)) (wronskianSub P (w3Sub 1)) :=
  stratum5c_caseB_factor' h h5c hy0S (stratum5c_u0_dead_of_y0_alive h h5c hy0S)
    (stratum5c_w03_dead_of_y0_alive h h5c hy0S)

end LeafBetaE1

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
