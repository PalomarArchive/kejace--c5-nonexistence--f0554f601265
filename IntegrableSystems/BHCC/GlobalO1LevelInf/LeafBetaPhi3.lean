module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaLemma9
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH13Y2

/-!
# Placement `φ₃`, transfer to `S₁^{(2)}`, and `Λ₁₂` (`LeafBetaPhi3`)

Formalizes Lemma 10 of `docs/research/rounds/o1-leaf-beta-caseb-empty-20261201/draft-1.md`:
* `phi3Collapse5`: `Q₅` collapse `a₁ = a₂ = a₄`, `a₁₂ = a₁₄ = a₂₄` (lowers `1, 2` on `H₁₃`,
  lower `3` on `S₁`, lower `4` on `H₁₂`, lower `0` on `S₁^{(2)}`);
* `stratum5c_phi3_lowerA0_ne_zero` and `stratum5c_phi3_lower0_solve`: unconditional transfer of
  the `S₁` solve `G(W, y₀)` to `lower 0` (`S₁^{(2)}`) on `φ₃`;
* `stratum5c_phi3_upper4_degenerate` and `stratum5c_phi3_upper4_zero_at`: EDGE degeneracy of
  upper `4` and pointwise `A = B = 0` on `Λ₁₂` (`H₁₂`, `y₀ = y₃ = G(u₁, w₁₂)`).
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

section LeafBetaPhi3

variable {K : Type*} [Field K]

/-! ## 1. Definition and combinatorics of `φ₃` -/

/-- Swap coordinates `2` and `3` on `InitialVertex 4`. -/
def swap23 (w : InitialVertex 4) : InitialVertex 4 :=
  ⟨fun k ↦ w.1 (Equiv.swap (2 : Fin 5) 3 k), by
    have := w.2; revert w; decide⟩

theorem swap23_injective : Injective swap23 := by decide

/-- Placement `φ₃`: `a₁ = a₂ = a₄`, `a₁₂ = a₁₄ = a₂₄`. -/
def phi3Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  swap23 (phi2Collapse5 (swap23 w))

theorem phi3_lower_fac13 : ∀ k : Fin 5, k = 1 ∨ k = 2 → ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub k u) = collEmb phi3Collapse5 h13Collapse k (h13Collapse u) := by
  decide

theorem collEmb_phi3_13_injective : ∀ k : Fin 5, k = 1 ∨ k = 2 →
    Injective (collEmb phi3Collapse5 h13Collapse k) := by decide

theorem phi3_lower_facS3 : ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub 3 u) = collEmb phi3Collapse5 s1Collapse4 3 (s1Collapse4 u) := by
  decide

theorem collEmb_phi3_S3_injective : Injective (collEmb phi3Collapse5 s1Collapse4 3) := by decide

theorem phi3_lower_fac12 : ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub 4 u) = collEmb phi3Collapse5 h12Collapse 4 (h12Collapse u) := by
  decide

theorem collEmb_phi3_12_injective : Injective (collEmb phi3Collapse5 h12Collapse 4) := by decide

theorem phi3_lower3_facS_id : ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub 3 u) = phi3Collapse5 (lowerInitSub 3 (s1Collapse4 u)) := by decide

theorem phi3_upper0_inj : ∀ u v : NonTop4,
    (hu : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) →
    (hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4) →
    phi3Collapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hu⟩ =
      phi3Collapse5 ⟨Fin.insertNth (0 : Fin 5) true v.1, hv⟩ → u = v := by decide

theorem phi3_upper0_ne_edge : ∀ (j : Fin 4) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    phi3Collapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠
      edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

theorem phi3_lower_ne_edge0 : ∀ (k : Fin 5) (j : Fin 4), k ≠ j.succ → k ≠ 0 → ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub k u) ≠ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

theorem phi3_lower_edge0_iff : ∀ (j : Fin 4) (u : NonTop4),
    phi3Collapse5 (lowerInitSub j.succ u) = edgeY5 0 j.succ (Fin.succ_ne_zero j).symm ↔
      u = w3Sub 0 := by decide

theorem phi3_upper0_ne_e01 : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    phi3Collapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ edgeY5 0 1 (by decide) := by decide

theorem phi3_upper1_ne_e01 : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
    phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ ≠ edgeY5 0 1 (by decide) := by decide

theorem phi3_lower_ne_e01 : ∀ k : Fin 5, k ≠ 1 → k ≠ 0 → ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub k u) ≠ edgeY5 0 1 (by decide) := by decide

theorem phi3_lower1_e01_iff : ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub 1 u) = edgeY5 0 1 (by decide) ↔ u = w3Sub 0 := by decide

theorem phi3_upper1_h13_fac : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4)
    (hw' : Cube.weight (Fin.insertNth (1 : Fin 5) true (h13Collapse u).1) < 4),
    phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ =
      phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true (h13Collapse u).1, hw'⟩ := by decide

theorem phi3_upper1_h13_wt : ∀ u : NonTop4,
    Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 ↔
      Cube.weight (Fin.insertNth (1 : Fin 5) true (h13Collapse u).1) < 4 := by decide

theorem phi3_upper1_h13_w3 : ∀ u : NonTop4,
    ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 → h13Collapse u = u := by decide

theorem phi3_upper1_map13 :
    phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true (w1Sub 1).1, by decide⟩ =
      phi3Collapse5 (lowerInitSub 3 (w2Sub 1 2 (by decide))) ∧
    phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true (w2Sub 1 3 (by decide)).1, by decide⟩ =
      phi3Collapse5 (lowerInitSub 3 (w3Sub 0)) := by decide

theorem phi3_upper1_ne_sweep : ∀ (j : Fin 2) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
    phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ ≠
      (![edgeY5 1 2 (by decide), edgeY5 1 4 (by decide)] : Fin 2 → InitialVertex 4) j := by decide

theorem phi3_upper1_sweep_tri : ∀ i j : Fin 2, i < j → ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub ((![2, 4] : Fin 2 → Fin 5) i) u) ≠
      (![edgeY5 1 2 (by decide), edgeY5 1 4 (by decide)] : Fin 2 → InitialVertex 4) j := by decide

theorem phi3_upper1_sweep_fixed : ∀ m : Fin 5, m ≠ 1 → (∀ j, (![2, 4] : Fin 2 → Fin 5) j ≠ m) →
    ∀ (j : Fin 2) (u : NonTop4), phi3Collapse5 (lowerInitSub m u) ≠
      (![edgeY5 1 2 (by decide), edgeY5 1 4 (by decide)] : Fin 2 → InitialVertex 4) j := by decide

theorem phi3_upper1_sweep_slot : ∀ (j : Fin 2) (u : NonTop4),
    phi3Collapse5 (lowerInitSub ((![2, 4] : Fin 2 → Fin 5) j) u) =
      (![edgeY5 1 2 (by decide), edgeY5 1 4 (by decide)] : Fin 2 → InitialVertex 4) j ↔
    u = w3Sub 1 := by decide

theorem phi3_upper1_h13_inj : ∀ u v : NonTop4,
    (hu : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) →
    (hv : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4) →
    phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hu⟩ =
      phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true v.1, hv⟩ →
    h13Collapse u = h13Collapse v := by decide

theorem upSlot_one_three_eq : upSlot 1 3 = w3Sub 2 := by decide

theorem phi3_lowerA_ne_zero_1234 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (k : Fin 5) (hk : k ≠ 0) :
    rename phi3Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  have hMA := h.multiAffine
  have hA13 : rename h13Collapse (topASub P) ≠ 0 := fun h0 ↦
    h13Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA h13Collapse_y0_iff h0)
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hA12 : rename h12Collapse (topASub P) ≠ 0 := fun h0 ↦
    h12Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  fin_cases k
  · exact absurd rfl hk
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl))
      (collEmb_phi3_13_injective 1 (Or.inl rfl)) hA13
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl))
      (collEmb_phi3_13_injective 2 (Or.inr rfl)) hA13
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac phi3_lower_facS3 collEmb_phi3_S3_injective hAS
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective hA12

theorem phi3_upper0_W_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (s : NonTop4) :
    clearedUpperW P phi3Collapse5 0 s ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h phi3Collapse5 0 s (fun j : Fin 4 ↦ j.succ)
    (Fin.succ_injective 4) (fun j ↦ Fin.succ_ne_zero j) (by decide)
    (fun j : Fin 4 ↦ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm)
    (fun u v huv ↦ Subtype.ext (phi3_upper0_inj u.1 v.1 u.2 v.2 huv))
    phi3_upper0_ne_edge
    (fun i j hij ↦ phi3_lower_ne_edge0 i.succ j ((Fin.succ_injective 4).ne hij.ne) (Fin.succ_ne_zero i))
    (fun _ ↦ w3Sub 0) phi3_lower_edge0_iff
    (fun j ↦ phi3_lowerA_ne_zero_1234 h hy0S j.succ (Fin.succ_ne_zero j)) ?_
  intro j; fin_cases j
  · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl))
      (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y0 h)
  · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl))
      (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y0 h)
  · exact lower_rename_ne_zero_of_fac phi3_lower_facS3 collEmb_phi3_S3_injective hy0S
  · exact lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective (h12Alive_y0 h)

/-! ## 2. Upper `1` of `φ₃`: `Λ₁₃` zero at `y₀ = Z₃` and impossibility of `∂_{y₀}(A, B) = 0` -/

/-- On `φ₃`, at generic data `a`, evaluating `topASub P` and `topBSub P` at upper `1` with `y₀`
replaced by `Z₃` gives `0` (from `Λ₁₃` in Lemma 9). -/
theorem phi3_upper1_zero_at_Z3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ ∀ a : InitialData 4 K, eval a G ≠ 0 →
      eval (update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0) (lowerZ P phi3Collapse5 a 3))
        (topASub P) = 0 ∧
      eval (update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0) (lowerZ P phi3Collapse5 a 3))
        (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  obtain ⟨h₂, α, β, hh₂, hα, _, hαsub, hβsub, _, _, hAeq, hBeq, hΛ13A, hΛ13B⟩ :=
    exists_s1_lemma9_factor h h5c hy0S
  let map13 : NonTop4 → NonTop4 := fun v ↦
    if v = w2Sub 1 2 (by decide) then w1Sub 1 else w2Sub 1 3 (by decide)
  set αg := rename (phi3Collapse5 ∘ lowerInitSub 3) α
  set βg := rename (phi3Collapse5 ∘ lowerInitSub 3) β
  have hαg_ne : αg ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (phi3Collapse5 ∘ lowerInitSub 3)
        (({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) : Set NonTop4) := by
      intro x hx y hy hxy
      have hx' : x ∈ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) := hx
      have hy' : y ∈ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) := hy
      revert x y hx' hy' hxy; decide
    exact hα (rename_eq_zero_of_injOn_vars hαsub hinj h0)
  have hA3_ne : rename phi3Collapse5 (lowerA4 (polyFn P) 3) ≠ 0 :=
    phi3_lowerA_ne_zero_1234 h hy0S 3 (by decide)
  refine ⟨αg * rename phi3Collapse5 (lowerA4 (polyFn P) 3), mul_ne_zero hαg_ne hA3_ne, fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  have hαa : eval a αg ≠ 0 := (mul_ne_zero_iff.mp ha).1
  have hA3a : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) ≠ 0 := by
    have := (mul_ne_zero_iff.mp ha).2; rwa [eval_rename] at this
  -- Compute `lowerZ P phi3Collapse5 a 3 = -eval a βg / eval a αg`
  set Q₁ := rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β
  set Q₂ := rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β
  have hfac3 (R : MvPolynomial NonTop4 K) :
      rename (phi3Collapse5 ∘ lowerInitSub 3) R =
        rename (phi3Collapse5 ∘ lowerInitSub 3) (rename s1Collapse4 R) := by
    rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ phi3_lower3_facS_id u
  have hA3v : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) =
      eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) (h₂ * Q₁ * Q₂)) * eval a αg := by
    have h1 : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) =
        eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) (topASub P)) := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]; rfl
    rw [h1, hfac3, hAeq, map_mul, map_mul]
  have hB3v : eval (a ∘ phi3Collapse5) (lowerB4 (polyFn P) 3) =
      eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) (h₂ * Q₁ * Q₂)) * eval a βg := by
    have h1 : eval (a ∘ phi3Collapse5) (lowerB4 (polyFn P) 3) =
        eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) (topBSub P)) := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]; rfl
    rw [h1, hfac3, hBeq, map_mul, map_mul]
  have hh3a : eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) (h₂ * Q₁ * Q₂)) ≠ 0 :=
    left_ne_zero_of_mul (hA3v ▸ hA3a)
  have hZ3 : lowerZ P phi3Collapse5 a 3 = -eval a βg / eval a αg := by
    unfold lowerZ; rw [hA3v, hB3v]; field_simp [hh3a, hαa]
  -- Evaluate `hΛ13A` and `hΛ13B` at `g := collapseUpperProf P phi3Collapse5 a 1`
  set g := collapseUpperProf P phi3Collapse5 a 1
  have hg_h13 : g ∘ h13Collapse = g := by
    funext u
    dsimp only [g, comp_apply, collapseUpperProf]
    by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
    · have hw' := (phi3_upper1_h13_wt u).mp hw
      simp only [hw, hw', ↓reduceDIte, phi3_upper1_h13_fac u hw hw']
    · have hw' : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (h13Collapse u).1) < 4 := fun h' ↦
        hw ((phi3_upper1_h13_wt u).mpr h')
      simp only [hw, hw', ↓reduceDIte, phi3_upper1_h13_w3 u hw]
  have hg_y2 : g (w3Sub 2) = lowerZ P phi3Collapse5 a 3 := by
    dsimp only [g, collapseUpperProf]
    have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) < 4 := by decide
    simp only [hnot, ↓reduceDIte]
    have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 3 := by decide
    rw [hm]; rfl
  have hg_α : eval g (rename map13 α) = eval a αg := by
    rw [eval_rename, eval_rename]
    refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
    have hm := hαsub hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · simp only [comp_apply, map13, ↓reduceIte, g, collapseUpperProf]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true (w1Sub 1).1) < 4 := by decide
      simp only [hw, ↓reduceDIte]
      exact congrArg a phi3_upper1_map13.1
    · have hne : w3Sub 0 ≠ w2Sub 1 2 (by decide) := by decide
      simp only [comp_apply, map13, hne, ↓reduceIte, g, collapseUpperProf]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true (w2Sub 1 3 (by decide)).1) < 4 := by decide
      simp only [hw, ↓reduceDIte]
      exact congrArg a phi3_upper1_map13.2
  have hg_β : eval g (rename map13 β) = eval a βg := by
    rw [eval_rename, eval_rename]
    refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
    have hm := hβsub hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · simp only [comp_apply, map13, ↓reduceIte, g, collapseUpperProf]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true (w1Sub 1).1) < 4 := by decide
      simp only [hw, ↓reduceDIte]
      exact congrArg a phi3_upper1_map13.1
    · have hne : w3Sub 0 ≠ w2Sub 1 2 (by decide) := by decide
      simp only [comp_apply, map13, hne, ↓reduceIte, g, collapseUpperProf]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true (w2Sub 1 3 (by decide)).1) < 4 := by decide
      simp only [hw, ↓reduceDIte]
      exact congrArg a phi3_upper1_map13.2
  have hg_α_ne : eval g (rename map13 α) ≠ 0 := hg_α ▸ hαa
  have hupd_eq : update (update (g ∘ h13Collapse) (w3Sub 0)
      (-eval g (rename map13 β) / eval g (rename map13 α))) (w3Sub 2)
      (-eval g (rename map13 β) / eval g (rename map13 α)) =
      update g (w3Sub 0) (lowerZ P phi3Collapse5 a 3) := by
    rw [hg_h13, hg_α, hg_β, ← hZ3, update_comm (by decide : w3Sub 0 ≠ w3Sub 2),
      ← hg_y2, update_eq_self]
  constructor
  · have h1 := congrArg (MvPolynomial.eval g) hΛ13A
    rw [map_zero, eval_clearTwoSlots h13Collapse (by decide) _ _ (hAdeg _) (hAdeg _) g hg_α_ne,
      hupd_eq] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hg_α_ne)
  · have h1 := congrArg (MvPolynomial.eval g) hΛ13B
    rw [map_zero, eval_clearTwoSlots h13Collapse (by decide) _ _ (hBdeg _) (hBdeg _) g hg_α_ne,
      hupd_eq] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hg_α_ne)

/-- **Key contradiction engine on `φ₃`:** `∂_{y₀} A` and `∂_{y₀} B` cannot both vanish at upper `1`
of `φ₃` on any nonempty open (otherwise `Λ₁₃` + sweeping `Z₂, Z₄` forces `W_{y₂}|_{H₁₃} = 0`,
contradicting `h13Alive_y2`). -/
theorem false_of_phi3_upper1_pderiv_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (G : MvPolynomial (InitialVertex 4) K) (hG : G ≠ 0)
    (hpd : ∀ a : InitialData 4 K, eval a G ≠ 0 →
      eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) (topASub P)) = 0 ∧
      eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) (topBSub P)) = 0) :
    False := by
  classical
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  obtain ⟨G₁₃, hG₁₃, hZ3zero⟩ := phi3_upper1_zero_at_Z3 h h5c hy0S
  set k : Fin 2 → Fin 5 := ![2, 4]
  set v : Fin 2 → InitialVertex 4 := ![edgeY5 1 2 (by decide), edgeY5 1 4 (by decide)]
  have hA_k (j : Fin 2) : rename phi3Collapse5 (lowerA4 (polyFn P) (k j)) ≠ 0 :=
    phi3_lowerA_ne_zero_1234 h hy0S (k j) (by fin_cases j <;> decide)
  have hNC (j : Fin 2) : lowerNC P phi3Collapse5 (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA phi3Collapse5 (k j) (v j) (w3Sub 1) (phi3_upper1_sweep_slot j) 0 1]
    refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
    fin_cases j
    · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl))
        (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y1 h)
    · exact lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective (h12Alive_y1 h)
  -- For any `c : K`, `W_{y₂}` with `y₀` specialized to `c` vanishes at `collapseUpperProf 1`
  have hW_c (c : K) (a : InitialData 4 K) (ha : eval a (G * G₁₃) ≠ 0) :
      eval (collapseUpperProf P phi3Collapse5 a 1)
        (aeval (fun w ↦ if w = w3Sub 0 then C c else X w) (wronskianSub P (w3Sub 2))) = 0 := by
    rw [map_mul] at ha
    have hGa := (mul_ne_zero_iff.mp ha).1
    have hG13a := (mul_ne_zero_iff.mp ha).2
    obtain ⟨hpA, hpB⟩ := hpd a hGa
    obtain ⟨hzA, hzB⟩ := hZ3zero a hG13a
    set g := collapseUpperProf P phi3Collapse5 a 1
    have hsub_ev : (fun w ↦ eval g (if w = w3Sub 0 then (C c : MvPolynomial NonTop4 K) else X w)) =
        update g (w3Sub 0) c := by
      funext w; by_cases hw : w = w3Sub 0
      · subst hw; simp
      · simp [hw]
    rw [eval_aeval_eq, hsub_ev]
    have hA_c : eval (update g (w3Sub 0) c) (topASub P) = 0 := by
      have h1 := eval_update_of_degreeOf_le_one (hAdeg (w3Sub 0)) g c
      have h2 := eval_update_of_degreeOf_le_one (hAdeg (w3Sub 0)) g (lowerZ P phi3Collapse5 a 3)
      rw [hpA, mul_zero, zero_add] at h1 h2
      rw [h1, ← h2, hzA]
    have hB_c : eval (update g (w3Sub 0) c) (topBSub P) = 0 := by
      have h1 := eval_update_of_degreeOf_le_one (hBdeg (w3Sub 0)) g c
      have h2 := eval_update_of_degreeOf_le_one (hBdeg (w3Sub 0)) g (lowerZ P phi3Collapse5 a 3)
      rw [hpB, mul_zero, zero_add] at h1 h2
      rw [h1, ← h2, hzB]
    rw [wronskianSub, map_sub, map_mul, map_mul, hA_c, hB_c]; ring
  -- Sweep `Z₂, Z₄` to kill `rename h13Collapse (wronskianSub P (w3Sub 2))`
  set Gtot := (G * G₁₃) * (∏ j : Fin 2, rename phi3Collapse5 (lowerA4 (polyFn P) (k j))) *
    (∏ j : Fin 2, lowerNC P phi3Collapse5 (k j) (v j) 0 1)
  have hGtot_ne : Gtot ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hG hG₁₃)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_k j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
  have hsw_all (a : InitialData 4 K) (ha : eval a Gtot ≠ 0) (c : K) (z : Fin 5 → K)
      (hz0 : z 0 = lowerZ P phi3Collapse5 a 0) (hz3 : z 3 = lowerZ P phi3Collapse5 a 3) :
      eval (update (sweepProf phi3Collapse5 a 1 z) (w3Sub 0) c) (wronskianSub P (w3Sub 2)) = 0 := by
    have hzf : ∀ m : Fin 5, m ≠ 1 → (∀ j, k j ≠ m) → z m = lowerZ P phi3Collapse5 a m := by
      intro m hm hmk
      have h03 : m = 0 ∨ m = 3 := by revert m hm hmk; decide
      rcases h03 with rfl | rfl
      · exact hz0
      · exact hz3
    have h1 := eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi3Collapse5 1 k (by decide) (by decide)
      v phi3_upper1_ne_sweep phi3_upper1_sweep_tri phi3_upper1_sweep_fixed (G * G₁₃)
      (fun _ ↦ 0) (fun _ ↦ 1)
      (aeval (fun w ↦ if w = w3Sub 0 then C c else X w) (wronskianSub P (w3Sub 2)))
      (fun a' ha' _ ↦ hW_c c a' ha') a ha z hzf
    rw [eval_aeval_eq] at h1
    have hsub : (fun w ↦ eval (sweepProf phi3Collapse5 a 1 z)
        (if w = w3Sub 0 then (C c : MvPolynomial NonTop4 K) else X w)) =
        update (sweepProf phi3Collapse5 a 1 z) (w3Sub 0) c := by
      funext w; by_cases hw : w = w3Sub 0
      · subst hw; simp
      · simp [hw]
    rwa [hsub] at h1
  let incl1 : NonTop4 → InitialVertex 4 := fun u ↦
    if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
      phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩
    else if u = w3Sub 0 then w1Init 0
    else if u = w3Sub 1 then w1Init 3
    else if u = w3Sub 2 then w2Init 0 2 (by decide)
    else w2Init 0 3 (by decide)
  have hren0 : rename incl1 (wronskianSub P (w3Sub 2)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGtot_ne fun a ha ↦ ?_
    rw [eval_rename]
    let z : Fin 5 → K := fun m ↦
      if m = 0 then lowerZ P phi3Collapse5 a 0
      else if m = 3 then lowerZ P phi3Collapse5 a 3
      else if m = 2 then a (incl1 (w3Sub 1))
      else a (incl1 (w3Sub 3))
    have h0 := hsw_all a ha (a (incl1 (w3Sub 0))) z (by simp [z]) (by simp [z])
    have heq_on (x : K) :
        update (a ∘ incl1) (w3Sub 2) x =
          update (update (sweepProf phi3Collapse5 a 1 z) (w3Sub 0) (a (incl1 (w3Sub 0)))) (w3Sub 2) x := by
      funext u
      by_cases hu2 : u = w3Sub 2
      · subst hu2; rw [update_self, update_self]
      · rw [update_of_ne hu2, update_of_ne hu2]
        by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
        · have hu0 : u ≠ w3Sub 0 := fun he ↦ by subst he; revert hw; decide
          rw [update_of_ne hu0]
          unfold sweepProf
          simp only [hw, ↓reduceDIte, comp_apply, incl1]
        · have hcase : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
              v ≠ w3Sub 2 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 3 := by decide
          rcases hcase u hw hu2 with rfl | rfl | rfl
          · rw [update_self]; rfl
          · rw [update_of_ne (by decide)]; unfold sweepProf
            have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) < 4 := by decide
            have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2 := by decide
            simp only [hnot, ↓reduceDIte, hm, z]; rfl
          · rw [update_of_ne (by decide)]; unfold sweepProf
            have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4 := by decide
            have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 4 := by decide
            simp only [hnot, ↓reduceDIte, hm, z]; rfl
    have hW_two (f : NonTop4 → K) : eval f (wronskianSub P (w3Sub 2)) =
        eval (update f (w3Sub 2) 1) (topASub P) * eval (update f (w3Sub 2) 0) (topBSub P) -
        eval (update f (w3Sub 2) 0) (topASub P) * eval (update f (w3Sub 2) 1) (topBSub P) := by
      have hA1 := eval_update_of_degreeOf_le_one (hAdeg (w3Sub 2)) f 1
      have hB1 := eval_update_of_degreeOf_le_one (hBdeg (w3Sub 2)) f 1
      have hAf := eval_update_of_degreeOf_le_one (hAdeg (w3Sub 2)) f (f (w3Sub 2))
      have hBf := eval_update_of_degreeOf_le_one (hBdeg (w3Sub 2)) f (f (w3Sub 2))
      rw [update_eq_self] at hAf hBf
      rw [wronskianSub, map_sub, map_mul, map_mul]
      linear_combination -(eval (update f (w3Sub 2) 0) (topBSub P)) * hA1 +
        (eval (update f (w3Sub 2) 0) (topASub P)) * hB1 -
        (eval f (pderiv (w3Sub 2) (topBSub P))) * hAf +
        (eval f (pderiv (w3Sub 2) (topASub P))) * hBf
    rw [hW_two, heq_on 0, heq_on 1, ← hW_two, h0]
  let proj1 : InitialVertex 4 → NonTop4 := fun w ↦
    if w = w1Init 1 then bSub
    else if w = w2Init 0 1 (by decide) then w1Sub 0
    else if w = w2Init 1 2 (by decide) then w1Sub 1
    else if w = w2Init 1 3 (by decide) then w1Sub 2
    else if w = edgeY5 3 4 (by decide) then w2Sub 0 1 (by decide)
    else if w = edgeY5 2 4 (by decide) then w2Sub 0 2 (by decide)
    else if w = edgeY5 2 3 (by decide) then w2Sub 0 3 (by decide)
    else if w = edgeY5 0 4 (by decide) then w2Sub 1 2 (by decide)
    else if w = edgeY5 0 3 (by decide) then w2Sub 1 3 (by decide)
    else if w = edgeY5 0 2 (by decide) then w2Sub 2 3 (by decide)
    else if w = w1Init 0 then w3Sub 0
    else if w = w1Init 3 then w3Sub 1
    else if w = w2Init 0 2 (by decide) then w3Sub 2
    else if w = w2Init 0 3 (by decide) then w3Sub 3
    else bSub
  have hcomp : proj1 ∘ incl1 = h13Collapse := funext (by decide)
  have h1 := congrArg (rename proj1) hren0
  rw [rename_rename, hcomp, map_zero] at h1
  exact h13Alive_y2 h h1

/-! ## 3. Transfer to `lower 0` (`S₁^{(2)}`) on `φ₃` -/

private theorem phi3_prof1_indep_e01 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (a : InitialData 4 K) (t : K) (u : NonTop4) (hu : u ≠ w3Sub 0) :
    collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 u =
      collapseUpperProf P phi3Collapse5 a 1 u := by
  unfold collapseUpperProf
  by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
  · simp only [hw, ↓reduceDIte]
    exact update_of_ne (phi3_upper1_ne_e01 u hw) t a
  · simp only [hw, ↓reduceDIte]
    set m := missCoord (Fin.insertNth (1 : Fin 5) true u.1)
    have hm0 : m ≠ 0 := by
      have : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
          v ≠ w3Sub 0 → missCoord (Fin.insertNth (1 : Fin 5) true v.1) ≠ 0 := by decide
      exact this u hw hu
    have hm1 : m ≠ 1 := by
      have : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
          missCoord (Fin.insertNth (1 : Fin 5) true v.1) ≠ 1 := by decide
      exact this u hw
    have hcomp : (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) ∘ lowerInitSub m =
        (a ∘ phi3Collapse5) ∘ lowerInitSub m := by
      funext w; exact update_of_ne (phi3_lower_ne_e01 m hm1 hm0 w) t a
    rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
      eval_rename, eval_rename, eval_rename, eval_rename, hcomp]

/-- **`A₀ ≠ 0` on `φ₃`**, unconditional (kills both `A₀ = B₀ = 0` and `A₀ = 0 ∧ B₀ ≠ 0`). -/
theorem stratum5c_phi3_lowerA0_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    rename phi3Collapse5 (lowerA4 (polyFn P) 0) ≠ 0 := by
  classical
  intro hA0
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hA0_eval (a : InitialData 4 K) : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 0) = 0 := by
    rw [← eval_rename, hA0, map_zero]
  have hA_ne (k : Fin 5) (hk : k ≠ 0) : rename phi3Collapse5 (lowerA4 (polyFn P) k) ≠ 0 :=
    phi3_lowerA_ne_zero_1234 h hy0S k hk
  have hW1 : rename (phi3Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl))
      (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y0 h)
  have hWup0 : clearedUpperW P phi3Collapse5 0 (upSlot 0 1) ≠ 0 :=
    phi3_upper0_W_ne_zero h hy0S (upSlot 0 1)
  set Gbase : MvPolynomial (InitialVertex 4) K :=
    (∏ k ∈ Finset.univ.erase (0 : Fin 5), rename phi3Collapse5 (lowerA4 (polyFn P) k)) *
      rename (phi3Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) *
      clearedUpperW P phi3Collapse5 0 (upSlot 0 1)
  have hGbase_ne : Gbase ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk ↦
      hA_ne k (Finset.mem_erase.mp hk).1) hW1) hWup0
  have hsplit (a : InitialData 4 K) (ha : eval a Gbase ≠ 0) :
      (∀ k : Fin 5, k ≠ 0 → eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0) ∧
      eval (a ∘ phi3Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 ∧
      eval (collapseUpperProf P phi3Collapse5 a 0) (wronskianSub P (upSlot 0 1)) ≠ 0 := by
    dsimp only [Gbase] at ha
    rw [map_mul, map_mul, map_prod, eval_rename] at ha
    have hlow : ∀ k : Fin 5, k ≠ 0 → eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      intro k hk
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 k
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      rwa [eval_rename] at h1
    have hWup0' := (mul_ne_zero_iff.mp ha).2
    rw [eval_clearedUpperW hMA phi3Collapse5 0 (upSlot 0 1) a hlow] at hWup0'
    exact ⟨hlow, (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2, right_ne_zero_of_mul hWup0'⟩
  have hpd_indep (a : InitialData 4 K) (t : K) (R : MvPolynomial NonTop4 K)
      (hR : R.degreeOf (w3Sub 0) ≤ 1) :
      eval (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
          (pderiv (w3Sub 0) R) =
        eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) R) := by
    have hEq : collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 =
        update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0)
          (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 (w3Sub 0)) := by
      funext u; by_cases hu : u = w3Sub 0
      · subst hu; rw [update_self]
      · rw [update_of_ne hu]; exact phi3_prof1_indep_e01 hMA a t u hu
    rw [hEq]
    exact eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hR) _ _
  by_cases hB0 : rename phi3Collapse5 (lowerB4 (polyFn P) 0) = 0
  · -- Branch 1: `A₀ = B₀ = 0` -> `c0_identity_collapse` kills `A, B` at all `c`, hence `∂_{y₀}(A, B) = 0`
    refine false_of_phi3_upper1_pderiv_zero h h5c hy0S Gbase hGbase_ne fun a ha ↦ ?_
    obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit a ha
    have hval_c (c : K) :
        eval (update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0) c) (topASub P) = 0 ∧
        eval (update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0) c) (topBSub P) = 0 := by
      refine eq_zero_of_parallel_upper_mover hMA phi3Collapse5 (r₁ := 0) (m := 1) (by decide)
        (edgeY5 0 1 (by decide)) phi3_upper0_ne_e01 (fun k hk0 hk1 ↦ phi3_lower_ne_e01 k hk1 hk0)
        (w3Sub 0) phi3_lower1_e01_iff 1 a (by simp) hlow_a hW1a hWup0a _ _ ?_
      intro t _ hlow_t
      have hc0 := c0_identity_collapse h phi3Collapse5 (j₀ := 0) (i := 1) (by decide)
        (update a (edgeY5 0 1 (by decide)) t) (hA0_eval _) (by rw [← eval_rename, hB0, map_zero])
        (fun k hk0 _ ↦ hlow_t k hk0) c
      rw [upSlot_one_zero] at hc0
      have hupd_eq : update (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
          (w3Sub 0) c = update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0) c := by
        funext u; by_cases hu : u = w3Sub 0
        · subst hu; rw [update_self, update_self]
        · rw [update_of_ne hu, update_of_ne hu]; exact phi3_prof1_indep_e01 hMA a t u hu
      rw [hupd_eq] at hc0
      have hEA := eval_upperA4_of_lowerA4_ne_zero hMA
        (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) 0 hlow_t
      have hEB := eval_upperB4_of_lowerA4_ne_zero hMA
        (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) 0 hlow_t
      dsimp only at hEA hEB
      have hprof0 : (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
            (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) ⟨_, hw⟩
          else -eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5)
              (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
            eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5)
              (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1)))) =
          collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0 := rfl
      rw [hprof0] at hEA hEB
      rw [hEA, hEB] at hc0
      have hprod_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
      refine mul_left_cancel₀ hprod_ne ?_
      linear_combination hc0
    have h0 := hval_c 0
    have h1 := hval_c 1
    constructor
    · have hl := eval_update_of_degreeOf_le_one (hAdeg (w3Sub 0))
        (collapseUpperProf P phi3Collapse5 a 1) 1
      rw [h1.1, h0.1, one_mul, add_zero] at hl; exact hl.symm
    · have hl := eval_update_of_degreeOf_le_one (hBdeg (w3Sub 0))
        (collapseUpperProf P phi3Collapse5 a 1) 1
      rw [h1.2, h0.2, one_mul, add_zero] at hl; exact hl.symm
  · -- Branch 2: `A₀ = 0, B₀ ≠ 0` -> `eval_clearedCollapseUpper_of_lowerA_zero` gives `∂_{y₀}(A, B) = 0`
    refine false_of_phi3_upper1_pderiv_zero h h5c hy0S
      (Gbase * rename phi3Collapse5 (lowerB4 (polyFn P) 0)) (mul_ne_zero hGbase_ne hB0) fun a ha ↦ ?_
    rw [map_mul] at ha
    obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit a (mul_ne_zero_iff.mp ha).1
    have hB0a : eval a (rename phi3Collapse5 (lowerB4 (polyFn P) 0)) ≠ 0 := (mul_ne_zero_iff.mp ha).2
    refine eq_zero_of_parallel_upper_mover hMA phi3Collapse5 (r₁ := 0) (m := 1) (by decide)
      (edgeY5 0 1 (by decide)) phi3_upper0_ne_e01 (fun k hk0 hk1 ↦ phi3_lower_ne_e01 k hk1 hk0)
      (w3Sub 0) phi3_lower1_e01_iff (rename phi3Collapse5 (lowerB4 (polyFn P) 0)) a hB0a
      hlow_a hW1a hWup0a _ _ ?_
    intro t hB0t hlow_t
    rw [eval_rename] at hB0t
    have hcross := congrArg (MvPolynomial.eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5))
      (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 1)
    rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
    have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA
      (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) 0 hlow_t
    have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA
      (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) 0 hlow_t
    dsimp only at hEA0 hEB0
    have hprof0 : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
          (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) ⟨_, hw⟩
        else -eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5)
            (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5)
            (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1)))) =
        collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0 := rfl
    rw [hprof0] at hEA0 hEB0
    have hEA1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (upperA4 (polyFn P) 1) =
        (-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerB4 (polyFn P) 0)) *
          (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
            eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) k)) *
          eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) (topASub P)) := by
      rw [← hpd_indep a t _ (hAdeg _), ← eval_rename,
        ← clearedCollapseUpper_eq_rename_upperA4 h phi3Collapse5 1, ← upSlot_one_zero]
      exact eval_clearedCollapseUpper_of_lowerA_zero phi3Collapse5 (r := 1) (j₀ := 0) (by decide)
        (topASub P) hAdeg _ (hA0_eval _) (fun k _ hk0 ↦ hlow_t k hk0)
    have hEB1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (upperB4 (polyFn P) 1) =
        (-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerB4 (polyFn P) 0)) *
          (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
            eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) k)) *
          eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) (topBSub P)) := by
      rw [← hpd_indep a t _ (hBdeg _), ← eval_rename,
        ← clearedCollapseUpper_eq_rename_upperB4 h phi3Collapse5 1, ← upSlot_one_zero]
      exact eval_clearedCollapseUpper_of_lowerA_zero phi3Collapse5 (r := 1) (j₀ := 0) (by decide)
        (topBSub P) hBdeg _ (hA0_eval _) (fun k _ hk0 ↦ hlow_t k hk0)
    rw [hEA0, hEB0, hEA1, hEB1] at hcross
    have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
    have hprod1_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_t k (Finset.mem_erase.mp hk).1
    have hfac_ne := mul_ne_zero hprod0_ne (mul_ne_zero (neg_ne_zero.mpr hB0t) hprod1_ne)
    refine mul_left_cancel₀ hfac_ne ?_
    linear_combination -hcross

/-- **Transferred solve on `φ₃` (`draft-1.md` §10):** `B₀ * A₃ = B₃ * A₀` on `φ₃` (so `Z₀ = Z₃`). -/
theorem stratum5c_phi3_lower0_solve [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    rename phi3Collapse5 (lowerB4 (polyFn P) 0) * rename phi3Collapse5 (lowerA4 (polyFn P) 3) =
      rename phi3Collapse5 (lowerB4 (polyFn P) 3) * rename phi3Collapse5 (lowerA4 (polyFn P) 0) := by
  classical
  by_contra hne
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hA0_ne := stratum5c_phi3_lowerA0_ne_zero h h5c hy0S
  have hA_ne (k : Fin 5) : rename phi3Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hA0_ne
    · exact phi3_lowerA_ne_zero_1234 h hy0S k hk
  obtain ⟨G₁₃, hG₁₃, hZ3zero⟩ := phi3_upper1_zero_at_Z3 h h5c hy0S
  set D03 := rename phi3Collapse5 (lowerB4 (polyFn P) 0) * rename phi3Collapse5 (lowerA4 (polyFn P) 3) -
    rename phi3Collapse5 (lowerB4 (polyFn P) 3) * rename phi3Collapse5 (lowerA4 (polyFn P) 0)
  have hD03_ne : D03 ≠ 0 := sub_ne_zero.mpr hne
  have hW1 : rename (phi3Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl))
      (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y0 h)
  have hWup0 : clearedUpperW P phi3Collapse5 0 (upSlot 0 1) ≠ 0 :=
    phi3_upper0_W_ne_zero h hy0S (upSlot 0 1)
  set Gaux := G₁₃ * D03 * rename phi3Collapse5 (lowerA4 (polyFn P) 0)
  have hGaux_ne : Gaux ≠ 0 := mul_ne_zero (mul_ne_zero hG₁₃ hD03_ne) hA0_ne
  set Gtot := (∏ k ∈ Finset.univ.erase (0 : Fin 5), rename phi3Collapse5 (lowerA4 (polyFn P) k)) *
    rename (phi3Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) *
    clearedUpperW P phi3Collapse5 0 (upSlot 0 1) * Gaux
  have hGtot_ne : Gtot ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k) hW1) hWup0) hGaux_ne
  refine false_of_phi3_upper1_pderiv_zero h h5c hy0S Gtot hGtot_ne fun a ha ↦ ?_
  dsimp only [Gtot] at ha
  rw [map_mul, map_mul, map_mul, map_prod, eval_rename] at ha
  have hlow_a : ∀ k : Fin 5, k ≠ 0 → eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
    intro k hk
    have h1 := Finset.prod_ne_zero_iff.mp
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1 k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    rwa [eval_rename] at h1
  have hW1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
  have hWup0a : eval (collapseUpperProf P phi3Collapse5 a 0) (wronskianSub P (upSlot 0 1)) ≠ 0 := by
    have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    rw [eval_clearedUpperW hMA phi3Collapse5 0 (upSlot 0 1) a hlow_a] at h1
    exact right_ne_zero_of_mul h1
  have hGauxa := (mul_ne_zero_iff.mp ha).2
  refine eq_zero_of_parallel_upper_mover hMA phi3Collapse5 (r₁ := 0) (m := 1) (by decide)
    (edgeY5 0 1 (by decide)) phi3_upper0_ne_e01 (fun k hk0 hk1 ↦ phi3_lower_ne_e01 k hk1 hk0)
    (w3Sub 0) phi3_lower1_e01_iff Gaux a hGauxa hlow_a hW1a hWup0a _ _ ?_
  intro t hGauxt hlow_t
  set a' := update a (edgeY5 0 1 (by decide)) t
  dsimp only [Gaux] at hGauxt
  rw [map_mul, map_mul] at hGauxt
  have hG13t := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxt).1).1
  have hD03t := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxt).1).2
  have hA0t : eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) 0) ≠ 0 := by
    have := (mul_ne_zero_iff.mp hGauxt).2; rwa [eval_rename] at this
  have hlow_all (k : Fin 5) : eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hA0t
    · exact hlow_t k hk
  have hA3t := hlow_t 3 (by decide)
  have hZ_ne : lowerZ P phi3Collapse5 a' 0 - lowerZ P phi3Collapse5 a' 3 ≠ 0 := by
    intro h0
    apply hD03t
    dsimp only [D03]
    rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename]
    have hZeq : lowerZ P phi3Collapse5 a' 0 = lowerZ P phi3Collapse5 a' 3 := sub_eq_zero.mp h0
    unfold lowerZ at hZeq
    have h1 := (div_eq_div_iff hA0t hA3t).mp hZeq
    linear_combination -h1
  -- Factor `eval prof1 A = (Z₀ - Z₃) * eval prof1 (∂_{y₀} A)` using `hZ3zero a' hG13t`
  obtain ⟨hzA, hzB⟩ := hZ3zero a' hG13t
  have hprof1_y0 : collapseUpperProf P phi3Collapse5 a' 1 (w3Sub 0) = lowerZ P phi3Collapse5 a' 0 := by
    unfold collapseUpperProf
    have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) < 4 := by decide
    have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0 := by decide
    simp only [hnot, ↓reduceDIte, hm]; rfl
  have hlin_fac (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1)
      (hz : eval (update (collapseUpperProf P phi3Collapse5 a' 1) (w3Sub 0)
        (lowerZ P phi3Collapse5 a' 3)) R = 0) :
      eval (collapseUpperProf P phi3Collapse5 a' 1) R =
        (lowerZ P phi3Collapse5 a' 0 - lowerZ P phi3Collapse5 a' 3) *
          eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) R) := by
    have h1 := eval_update_of_degreeOf_le_one hR (collapseUpperProf P phi3Collapse5 a' 1)
      (lowerZ P phi3Collapse5 a' 0)
    rw [← hprof1_y0, update_eq_self] at h1
    have h2 := eval_update_of_degreeOf_le_one hR (collapseUpperProf P phi3Collapse5 a' 1)
      (lowerZ P phi3Collapse5 a' 3)
    rw [hz] at h2
    have hpd_eq : eval (collapseUpperProf P phi3Collapse5 a' 1) (pderiv (w3Sub 0) R) =
        eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) R) := by
      have hEq : collapseUpperProf P phi3Collapse5 a' 1 =
          update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0)
            (collapseUpperProf P phi3Collapse5 a' 1 (w3Sub 0)) := by
        funext u; by_cases hu : u = w3Sub 0
        · subst hu; rw [update_self]
        · rw [update_of_ne hu]; exact phi3_prof1_indep_e01 hMA a t u hu
      rw [hEq]
      exact eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hR) _ _
    rw [hprof1_y0, hpd_eq] at h1
    rw [hpd_eq] at h2
    linear_combination h1 - h2
  have hcross := congrArg (MvPolynomial.eval (a' ∘ phi3Collapse5))
    (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 1)
  rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
  have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 0 (fun k hk ↦ hlow_all k)
  have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 0 (fun k hk ↦ hlow_all k)
  have hEA1 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 1 (fun k hk ↦ hlow_all k)
  have hEB1 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 1 (fun k hk ↦ hlow_all k)
  dsimp only at hEA0 hEB0 hEA1 hEB1
  have hp0 : (fun v : NonTop4 ↦
      if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then (a' ∘ phi3Collapse5) ⟨_, hw⟩
      else -eval (a' ∘ phi3Collapse5) (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
        eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1)))) =
      collapseUpperProf P phi3Collapse5 a' 0 := rfl
  have hp1 : (fun v : NonTop4 ↦
      if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then (a' ∘ phi3Collapse5) ⟨_, hw⟩
      else -eval (a' ∘ phi3Collapse5) (lowerB4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
        eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1)))) =
      collapseUpperProf P phi3Collapse5 a' 1 := rfl
  rw [hp0] at hEA0 hEB0; rw [hp1] at hEA1 hEB1
  rw [hlin_fac _ (hAdeg _) hzA] at hEA1
  rw [hlin_fac _ (hBdeg _) hzB] at hEB1
  rw [hEA0, hEB0, hEA1, hEB1] at hcross
  have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
      eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all j
  have hprod1_ne : (∏ j ∈ Finset.univ.erase (1 : Fin 5),
      eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all j
  have hfac_ne := mul_ne_zero (mul_ne_zero hprod0_ne hprod1_ne) hZ_ne
  refine mul_left_cancel₀ hfac_ne ?_
  linear_combination -hcross

/-! ## 4. Upper `4` degenerate on `φ₃` and pointwise `Λ₁₂` -/

theorem phi3_upper0_ne_e04 : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    phi3Collapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ edgeY5 0 4 (by decide) := by decide

theorem phi3_upper4_ne_e04 : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (4 : Fin 5) true u.1) < 4),
    phi3Collapse5 ⟨Fin.insertNth (4 : Fin 5) true u.1, hw⟩ ≠ edgeY5 0 4 (by decide) := by decide

theorem phi3_lower_ne_e04 : ∀ k : Fin 5, k ≠ 4 → k ≠ 0 → ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub k u) ≠ edgeY5 0 4 (by decide) := by decide

theorem phi3_lower4_e04_iff : ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub 4 u) = edgeY5 0 4 (by decide) ↔ u = w3Sub 0 := by decide

/-- **Upper `4` of `φ₃` is degenerate (`draft-1.md` §10 EDGE step).** -/
theorem stratum5c_phi3_upper4_degenerate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    clearedCollapseUpper P phi3Collapse5 4 (topASub P) = 0 ∧
      clearedCollapseUpper P phi3Collapse5 4 (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hA0_ne := stratum5c_phi3_lowerA0_ne_zero h h5c hy0S
  have hA_ne (k : Fin 5) : rename phi3Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hA0_ne
    · exact phi3_lowerA_ne_zero_1234 h hy0S k hk
  have hZ03 := stratum5c_phi3_lower0_solve h h5c hy0S
  have hW4 : rename (phi3Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective (h12Alive_y0 h)
  have hWup0 : clearedUpperW P phi3Collapse5 0 (upSlot 0 4) ≠ 0 :=
    phi3_upper0_W_ne_zero h hy0S (upSlot 0 4)
  set Gopen : MvPolynomial (InitialVertex 4) K :=
    (∏ k : Fin 5, rename phi3Collapse5 (lowerA4 (polyFn P) k)) *
      rename (phi3Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) *
      clearedUpperW P phi3Collapse5 0 (upSlot 0 4)
  have hGopen_ne : Gopen ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k) hW4) hWup0
  -- On `Gopen ≠ 0`, `collapseUpperProf 4` is independent of `edgeY5 0 4` (since `Z₀ = Z₃`)
  have hprof4_indep (a : InitialData 4 K) (t : K)
      (hA0a : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 0) ≠ 0)
      (hA3a : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) ≠ 0)
      (hA0t : eval (update a (edgeY5 0 4 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) 0) ≠ 0) :
      collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 4 (by decide)) t) 4 =
        collapseUpperProf P phi3Collapse5 a 4 := by
    have hcomp_m (m : Fin 5) (hm0 : m ≠ 0) (hm4 : m ≠ 4) :
        (update a (edgeY5 0 4 (by decide)) t ∘ phi3Collapse5) ∘ lowerInitSub m =
          (a ∘ phi3Collapse5) ∘ lowerInitSub m := by
      funext w; exact update_of_ne (phi3_lower_ne_e04 m hm4 hm0 w) t a
    have hZ_eq (m : Fin 5) (hm0 : m ≠ 0) (hm4 : m ≠ 4) :
        lowerZ P phi3Collapse5 (update a (edgeY5 0 4 (by decide)) t) m =
          lowerZ P phi3Collapse5 a m := by
      unfold lowerZ
      rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
        eval_rename, eval_rename, eval_rename, eval_rename, hcomp_m m hm0 hm4]
    have hA3t : eval (update a (edgeY5 0 4 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) ≠ 0 := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp_m 3 (by decide) (by decide),
        ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hA3a
    have hZ0_eq (b : InitialData 4 K) (h0 : eval (b ∘ phi3Collapse5) (lowerA4 (polyFn P) 0) ≠ 0)
        (h3 : eval (b ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) ≠ 0) :
        lowerZ P phi3Collapse5 b 0 = lowerZ P phi3Collapse5 b 3 := by
      have hev := congrArg (MvPolynomial.eval b) hZ03
      rw [map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hev
      unfold lowerZ; field_simp [h0, h3]; linear_combination -hev
    funext u
    unfold collapseUpperProf
    by_cases hw : Cube.weight (Fin.insertNth (4 : Fin 5) true u.1) < 4
    · simp only [hw, ↓reduceDIte]; exact update_of_ne (phi3_upper4_ne_e04 u hw) t a
    · simp only [hw, ↓reduceDIte]
      set m := missCoord (Fin.insertNth (4 : Fin 5) true u.1)
      have hm4 : m ≠ 4 := by
        have : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (4 : Fin 5) true v.1) < 4 →
            missCoord (Fin.insertNth (4 : Fin 5) true v.1) ≠ 4 := by decide
        exact this u hw
      change lowerZ P phi3Collapse5 (update a (edgeY5 0 4 (by decide)) t) m =
        lowerZ P phi3Collapse5 a m
      by_cases hm0 : m = 0
      · rw [hm0, hZ0_eq _ hA0t hA3t, hZ0_eq _ hA0a hA3a, hZ_eq 3 (by decide) (by decide)]
      · exact hZ_eq m hm0 hm4
  have hpt (a : InitialData 4 K) (ha : eval a Gopen ≠ 0) :
      eval (collapseUpperProf P phi3Collapse5 a 4) (topASub P) = 0 ∧
      eval (collapseUpperProf P phi3Collapse5 a 4) (topBSub P) = 0 := by
    dsimp only [Gopen] at ha
    rw [map_mul, map_mul, map_prod, eval_rename] at ha
    have hlow_all (k : Fin 5) : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 k
        (Finset.mem_univ k)
      rwa [eval_rename] at h1
    have hW4a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    have hWup0a : eval (collapseUpperProf P phi3Collapse5 a 0) (wronskianSub P (upSlot 0 4)) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp ha).2
      rw [eval_clearedUpperW hMA phi3Collapse5 0 (upSlot 0 4) a (fun k _ ↦ hlow_all k)] at h1
      exact right_ne_zero_of_mul h1
    refine eq_zero_of_parallel_upper_mover hMA phi3Collapse5 (r₁ := 0) (m := 4) (by decide)
      (edgeY5 0 4 (by decide)) phi3_upper0_ne_e04 (fun k hk0 hk4 ↦ phi3_lower_ne_e04 k hk4 hk0)
      (w3Sub 0) phi3_lower4_e04_iff (rename phi3Collapse5 (lowerA4 (polyFn P) 0)) a
      (by rw [eval_rename]; exact hlow_all 0) (fun k _ ↦ hlow_all k) hW4a hWup0a _ _ ?_
    intro t hA0t hlow_t
    rw [eval_rename] at hA0t
    set a' := update a (edgeY5 0 4 (by decide)) t
    have hlow_all' (k : Fin 5) : eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      by_cases hk : k = 0
      · exact hk ▸ hA0t
      · exact hlow_t k hk
    have hcross := congrArg (MvPolynomial.eval (a' ∘ phi3Collapse5))
      (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 4)
    rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
    have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 0 (fun k _ ↦ hlow_all' k)
    have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 0 (fun k _ ↦ hlow_all' k)
    have hEA4 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 4 (fun k _ ↦ hlow_all' k)
    have hEB4 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 4 (fun k _ ↦ hlow_all' k)
    dsimp only at hEA0 hEB0 hEA4 hEB4
    have hp0 : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then (a' ∘ phi3Collapse5) ⟨_, hw⟩
        else -eval (a' ∘ phi3Collapse5) (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
          eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1)))) =
        collapseUpperProf P phi3Collapse5 a' 0 := rfl
    have hp4 : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (4 : Fin 5) true v.1) < 4 then (a' ∘ phi3Collapse5) ⟨_, hw⟩
        else -eval (a' ∘ phi3Collapse5) (lowerB4 (polyFn P) (missCoord (Fin.insertNth (4 : Fin 5) true v.1))) /
          eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) (missCoord (Fin.insertNth (4 : Fin 5) true v.1)))) =
        collapseUpperProf P phi3Collapse5 a' 4 := rfl
    rw [hp0] at hEA0 hEB0
    rw [hp4, hprof4_indep a t (hlow_all 0) (hlow_all 3) hA0t] at hEA4 hEB4
    rw [hEA0, hEB0, hEA4, hEB4] at hcross
    have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all' j
    have hprod4_ne : (∏ j ∈ Finset.univ.erase (4 : Fin 5),
        eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all' j
    refine mul_left_cancel₀ (mul_ne_zero hprod0_ne hprod4_ne) ?_
    linear_combination -hcross
  constructor
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
    have hlow_all (k : Fin 5) : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_prod] at ha
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 k
        (Finset.mem_univ k)
      rwa [eval_rename] at h1
    rw [eval_clearedCollapseUpper phi3Collapse5 4 (topASub P) hAdeg a hlow_all, (hpt a ha).1, mul_zero]
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
    have hlow_all (k : Fin 5) : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_prod] at ha
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 k
        (Finset.mem_univ k)
      rwa [eval_rename] at h1
    rw [eval_clearedCollapseUpper phi3Collapse5 4 (topBSub P) hBdeg a hlow_all, (hpt a ha).2, mul_zero]

theorem phi3_upper4_ne_sweep : ∀ (j : Fin 2) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (4 : Fin 5) true u.1) < 4),
    phi3Collapse5 ⟨Fin.insertNth (4 : Fin 5) true u.1, hw⟩ ≠
      (![edgeY5 1 4 (by decide), edgeY5 2 4 (by decide)] : Fin 2 → InitialVertex 4) j := by decide

theorem phi3_upper4_sweep_tri : ∀ i j : Fin 2, i < j → ∀ u : NonTop4,
    phi3Collapse5 (lowerInitSub ((![1, 2] : Fin 2 → Fin 5) i) u) ≠
      (![edgeY5 1 4 (by decide), edgeY5 2 4 (by decide)] : Fin 2 → InitialVertex 4) j := by decide

theorem phi3_upper4_sweep_fixed : ∀ m : Fin 5, m ≠ 4 → (∀ j, (![1, 2] : Fin 2 → Fin 5) j ≠ m) →
    ∀ (j : Fin 2) (u : NonTop4), phi3Collapse5 (lowerInitSub m u) ≠
      (![edgeY5 1 4 (by decide), edgeY5 2 4 (by decide)] : Fin 2 → InitialVertex 4) j := by decide

theorem phi3_upper4_sweep_slot : ∀ (j : Fin 2) (u : NonTop4),
    phi3Collapse5 (lowerInitSub ((![1, 2] : Fin 2 → Fin 5) j) u) =
      (![edgeY5 1 4 (by decide), edgeY5 2 4 (by decide)] : Fin 2 → InitialVertex 4) j ↔
    u = w3Sub 3 := by decide

theorem fin5_unswept_12_of_four : ∀ m : Fin 5, m ≠ 4 → (∀ j, (![1, 2] : Fin 2 → Fin 5) j ≠ m) →
    m = 0 ∨ m = 3 := by decide

/-- **Pointwise `Λ₁₂` (`draft-1.md` §10):** `A = B = 0` at upper `4` of `φ₃` with `z 0 = Z₀`,
`z 3 = Z₃`, and arbitrary `z 1, z 2`. -/
theorem stratum5c_phi3_upper4_zero_at [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ ∀ a : InitialData 4 K, eval a G ≠ 0 →
      ∀ z : Fin 5 → K, z 0 = lowerZ P phi3Collapse5 a 0 → z 3 = lowerZ P phi3Collapse5 a 3 →
        eval (sweepProf phi3Collapse5 a 4 z) (topASub P) = 0 ∧
          eval (sweepProf phi3Collapse5 a 4 z) (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hA0_ne := stratum5c_phi3_lowerA0_ne_zero h h5c hy0S
  have hA_ne (k : Fin 5) : rename phi3Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hA0_ne
    · exact phi3_lowerA_ne_zero_1234 h hy0S k hk
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  obtain ⟨hdA, hdB⟩ := stratum5c_phi3_upper4_degenerate h h5c hy0S
  set k : Fin 2 → Fin 5 := ![1, 2]
  set v : Fin 2 → InitialVertex 4 := ![edgeY5 1 4 (by decide), edgeY5 2 4 (by decide)]
  set Gopen : MvPolynomial (InitialVertex 4) K :=
    ∏ m : Fin 5, rename phi3Collapse5 (lowerA4 (polyFn P) m) with hGopen
  have hGopen_ne : Gopen ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m
  have hNC (j : Fin 2) : lowerNC P phi3Collapse5 (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA phi3Collapse5 (k j) (v j) (w3Sub 3) (phi3_upper4_sweep_slot j) 0 1]
    refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
    fin_cases j
    · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl))
        (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y3 h)
    · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl))
        (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y3 h)
  have hvan (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (hcl : clearedCollapseUpper P phi3Collapse5 4 R = 0) :
      ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
        (∀ j, eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) (k j)) ≠ 0) →
        eval (collapseUpperProf P phi3Collapse5 a 4) R = 0 := by
    intro a hG _
    have hlow : ∀ m : Fin 5, eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      intro m
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [hGopen, map_prod] at hG) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have h2 := eval_clearedCollapseUpper phi3Collapse5 4 R hR a hlow
    rw [hcl, map_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m)
  refine ⟨Gopen * (∏ j, rename phi3Collapse5 (lowerA4 (polyFn P) (k j))) *
    (∏ j, lowerNC P phi3Collapse5 (k j) (v j) 0 1),
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_ne (k j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j), fun a ha z hz0 hz3 ↦ ?_⟩
  have hzf : ∀ m : Fin 5, m ≠ 4 → (∀ j, k j ≠ m) → z m = lowerZ P phi3Collapse5 a m := by
    intro m hm hmk
    rcases fin5_unswept_12_of_four m hm hmk with rfl | rfl
    · exact hz0
    · exact hz3
  exact ⟨eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi3Collapse5 4 k (by decide) (by decide) v
      phi3_upper4_ne_sweep phi3_upper4_sweep_tri phi3_upper4_sweep_fixed Gopen (fun _ ↦ 0)
      (fun _ ↦ 1) (topASub P) (hvan _ hAdeg hdA) a ha z hzf,
    eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi3Collapse5 4 k (by decide) (by decide) v
      phi3_upper4_ne_sweep phi3_upper4_sweep_tri phi3_upper4_sweep_fixed Gopen (fun _ ↦ 0)
      (fun _ ↦ 1) (topBSub P) (hvan _ hBdeg hdB) a ha z hzf⟩

end LeafBetaPhi3

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
