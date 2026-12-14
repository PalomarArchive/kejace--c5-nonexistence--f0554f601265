module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Graph
public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3Wall

/-!
# Regime `I₁`: the slot `y₀` is dead on `T₀` (`RegimeI1CruxY0`, O1 lane L8v)

Paper: `docs/conjectures/o1-level-inf-l8v.md`. Notation: `T₀ = {u₁ = u₂ = u₃}`,
`H₂₃ = {u₂ = u₃} ⊇ T₀`. A slot that is alive on `T₀` is alive on `H₂₃`
(`pairAlive_of_tripleAlive`). Two placements of `Q₅` are used:

* `phiCollapse5` (`a₃ = a₄`): lowers `0, 1, 2` lie on `H₂₃`, lowers `3, 4` are free;
* `thetaCollapse5` (`a₂ = a₃ = a₄`): lowers `0, 1` lie on `T₀`, lowers `2, 3, 4` on `H₂₃`.

Results, for every `AllDegCandidate P` over an infinite field:

* `pairAlive_y1_of_pairAlive_y0`: `y₀` alive on `H₂₃` gives `y₁` alive on `H₂₃`.
* `pairAlive_u1_of_theta`: `y₀` alive and `u₀` dead on `T₀` give `u₁` alive on `H₂₃`.
* `pairAlive_y2_of_pairAlive_y0_u1`: `y₀, u₁` alive on `H₂₃` give `y₂` alive on `H₂₃`.
* `false_of_pairDead_w23`: `y₀, y₂` alive and `w₂₃` dead on `H₂₃` is impossible.
* `pairDead_w23_of_theta`: `y₀` alive and `y₁, w₂₃` dead on `T₀` give `w₂₃` dead on `H₂₃`.
* `false_of_tripleAlive_y0`: `y₀` alive and `u₀, y₁, w₂₃` dead on `T₀` is impossible.
* `tripleDead_y0_of_inRegimeI1`: in Regime `I₁` the slot `y₀` is dead on `T₀`.
* `RegimeI1CruxY0Dead`, `HypRegimeI1CruxY0Dead K` (**open**): the exact residual, with
  `gapRegimeI1_iff_hypRegimeI1CruxY0Dead : GapRegimeI1 K ↔ HypRegimeI1CruxY0Dead K`.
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

section RegimeI1CruxY0

variable {K : Type*} [Field K]

/-! ## 1. Loci and placements -/

/-- The collapse `H₂₃ = {u₂ = u₃}` on `NonTop4`: `u₃ ↦ u₂`. -/
def pairCollapse23 : NonTop4 → NonTop4 := pairCollapse4 (w1Sub 2) (w1Sub 3)

/-- The slot `s` is alive on `H₂₃`. -/
def PairAlive (P : MvPolynomial (Vertex 4) K) (s : NonTop4) : Prop :=
  rename pairCollapse23 (wronskianSub P s) ≠ 0

/-- The slot `s` is dead on `H₂₃`. -/
def PairDead (P : MvPolynomial (Vertex 4) K) (s : NonTop4) : Prop :=
  rename pairCollapse23 (wronskianSub P s) = 0

/-- `Q₅` collapse `e₄ ↦ e₃` (lowers `0, 1, 2` on `H₂₃`, lowers `3, 4` free). -/
def phiCollapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 4 then w1Init 3 else w

/-- `Q₅` collapse `e₃, e₄ ↦ e₂` (lowers `0, 1` on `T₀`, lowers `2, 3, 4` on `H₂₃`). -/
def thetaCollapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 3 ∨ w = w1Init 4 then w1Init 2 else w

/-- Embedding that factors `φ ∘ lowerInitSub k` through a collapse `c` of `NonTop4`. -/
def collEmb (φ : InitialVertex 4 → InitialVertex 4) (c : NonTop4 → NonTop4) (k : Fin 5)
    (u : NonTop4) : InitialVertex 4 :=
  if c u = u then φ (lowerInitSub k u) else lowerInitSub k u

theorem tripleCollapse_pairCollapse23 : ∀ u : NonTop4,
    tripleCollapse (pairCollapse23 u) = tripleCollapse u := by decide

theorem phi_lower_fac : ∀ k : Fin 5, k.val < 3 → ∀ u : NonTop4,
    phiCollapse5 (lowerInitSub k u) =
      collEmb phiCollapse5 pairCollapse23 k (pairCollapse23 u) := by decide

theorem collEmb_phi_injective : ∀ k : Fin 5, k.val < 3 →
    Injective (collEmb phiCollapse5 pairCollapse23 k) := by decide

theorem phi_lower_injective : ∀ k : Fin 5, 3 ≤ k.val →
    Injective (fun u : NonTop4 ↦ phiCollapse5 (lowerInitSub k u)) := by decide

theorem theta_lower_facT : ∀ k : Fin 5, k.val < 2 → ∀ u : NonTop4,
    thetaCollapse5 (lowerInitSub k u) =
      collEmb thetaCollapse5 tripleCollapse k (tripleCollapse u) := by decide

theorem collEmb_thetaT_injective : ∀ k : Fin 5, k.val < 2 →
    Injective (collEmb thetaCollapse5 tripleCollapse k) := by decide

theorem theta_lower_facP : ∀ k : Fin 5, 2 ≤ k.val → ∀ u : NonTop4,
    thetaCollapse5 (lowerInitSub k u) =
      collEmb thetaCollapse5 pairCollapse23 k (pairCollapse23 u) := by decide

theorem collEmb_thetaP_injective : ∀ k : Fin 5, 2 ≤ k.val →
    Injective (collEmb thetaCollapse5 pairCollapse23 k) := by decide

/-- A slot alive on `T₀` is alive on `H₂₃ ⊇ T₀`. -/
theorem pairAlive_of_tripleAlive {P : MvPolynomial (Vertex 4) K} {s : NonTop4}
    (hs : TripleAlive P s) : PairAlive P s := by
  intro h0; apply hs
  have hc : tripleCollapse = tripleCollapse ∘ pairCollapse23 :=
    funext fun u ↦ (tripleCollapse_pairCollapse23 u).symm
  show rename tripleCollapse (wronskianSub P s) = 0
  rw [rename_comp_eq_rename_rename hc, h0, map_zero]

/-- `A ≢ 0` on `H₂₃` if `A ≢ 0` on `T₀`. -/
theorem pair_topASub_ne_zero_of_triple {P : MvPolynomial (Vertex 4) K}
    (hA : rename tripleCollapse (topASub P) ≠ 0) : rename pairCollapse23 (topASub P) ≠ 0 := by
  intro h0; apply hA
  have hc : tripleCollapse = tripleCollapse ∘ pairCollapse23 :=
    funext fun u ↦ (tripleCollapse_pairCollapse23 u).symm
  rw [rename_comp_eq_rename_rename hc, h0, map_zero]

/-- An alive slot on `H₂₃` (fixed by the collapse) shows `A ≢ 0` on `H₂₃`. -/
theorem pair_topASub_ne_zero_of_pairAlive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {s : NonTop4} (hs : ∀ w, pairCollapse23 w = s ↔ w = s)
    (hW : PairAlive P s) : rename pairCollapse23 (topASub P) ≠ 0 :=
  fun h0 ↦ hW (rename_wronskianSub_eq_zero_of_topA hMA hs h0)

/-! ## 2. Generic helpers for a collapse `φ` -/

/-- A polynomial on a lower face stays nonzero under `φ` when `φ ∘ lowerInitSub k` factors
through a collapse on which it is nonzero. -/
theorem lower_rename_ne_zero_of_fac {φ : InitialVertex 4 → InitialVertex 4} {k : Fin 5}
    {F : MvPolynomial NonTop4 K} {c : NonTop4 → NonTop4} {ι : NonTop4 → InitialVertex 4}
    (hfac : ∀ u, φ (lowerInitSub k u) = ι (c u)) (hι : Injective ι) (hF : rename c F ≠ 0) :
    rename (φ ∘ lowerInitSub k) F ≠ 0 :=
  rename_ne_zero_of_factor (funext hfac) hι hF

theorem lower_rename_ne_zero_of_inj {φ : InitialVertex 4 → InitialVertex 4} {k : Fin 5}
    {F : MvPolynomial NonTop4 K} (hinj : Injective (fun u : NonTop4 ↦ φ (lowerInitSub k u)))
    (hF : F ≠ 0) : rename (φ ∘ lowerInitSub k) F ≠ 0 :=
  fun h0 ↦ hF (rename_injective _ hinj (by rw [map_zero]; exact h0))

theorem rename_lowerA4_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (φ : InitialVertex 4 → InitialVertex 4) (k : Fin 5) :
    rename φ (lowerA4 (polyFn P) k) = rename (φ ∘ lowerInitSub k) (topASub P) := by
  rw [lowerA4_eq_rename_topASub hMA, rename_rename]

/-- The top of lower `k` does not depend on a vertex outside lower `k` (cross-multiplied). -/
theorem lowerIndep_of_not_mem [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (φ : InitialVertex 4 → InitialVertex 4) (k : Fin 5) (e : InitialVertex 4)
    (hne : ∀ u : NonTop4, φ (lowerInitSub k u) ≠ e) (a : InitialData 4 K) (t : K) :
    eval (update a e t ∘ φ) (lowerB4 (polyFn P) k) * eval (a ∘ φ) (lowerA4 (polyFn P) k) =
      eval (a ∘ φ) (lowerB4 (polyFn P) k) * eval (update a e t ∘ φ) (lowerA4 (polyFn P) k) := by
  have hc : ((update a e t ∘ φ) ∘ lowerInitSub k) = ((a ∘ φ) ∘ lowerInitSub k) :=
    funext fun u ↦ update_of_ne (hne u) _ _
  rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename,
    eval_rename, eval_rename, hc]

/-- The top of lower `k` does not depend on a vertex that is a dead slot of lower `k`
(cross-multiplied). -/
theorem lowerIndep_of_dead [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (φ : InitialVertex 4 → InitialVertex 4) (k : Fin 5) (e : InitialVertex 4)
    {c : NonTop4 → NonTop4} {ι : NonTop4 → InitialVertex 4}
    (hfac : ∀ u, φ (lowerInitSub k u) = ι (c u)) (v₀ : NonTop4)
    (hcv : ∀ y, c y = v₀ ↔ y = v₀) (hι : ∀ u, ι u = e ↔ u = v₀)
    (hW : rename c (wronskianSub P v₀) = 0) (a : InitialData 4 K) (t : K) :
    eval (update a e t ∘ φ) (lowerB4 (polyFn P) k) * eval (a ∘ φ) (lowerA4 (polyFn P) k) =
      eval (a ∘ φ) (lowerB4 (polyFn P) k) * eval (update a e t ∘ φ) (lowerA4 (polyFn P) k) := by
  have hf : φ ∘ lowerInitSub k = ι ∘ c := funext hfac
  have hb : (a ∘ φ) ∘ lowerInitSub k = (a ∘ ι) ∘ c := by
    rw [Function.comp_assoc, hf]; rfl
  have hu : (update a e t ∘ φ) ∘ lowerInitSub k = update (a ∘ ι) v₀ t ∘ c := by
    rw [Function.comp_assoc, hf, ← Function.comp_assoc, update_comp_of_iff hι]
  rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename,
    eval_rename, eval_rename, hb, hu]
  exact collapse_indep_of_wronskian_zero hMA hcv hW _ t

/-- Four-lower sweep of an upper face from nonvanishing Wronskians on the loci of the lowers. -/
theorem clearedUpperW_ne_zero_of_slots [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) (u : NonTop4)
    (k : Fin 4 → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ r)
    (hcover : ∀ m : Fin 5, m ≠ r → ∃ j, k j = m)
    (v : Fin 4 → InitialVertex 4)
    (hφ_inj : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv_not_up : ∀ (j : Fin 4) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin 4, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (s : Fin 4 → NonTop4)
    (hv_slot : ∀ (j : Fin 4) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hA : ∀ j, rename φ (lowerA4 (polyFn P) (k j)) ≠ 0)
    (hW : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0) :
    clearedUpperW P φ r u ≠ 0 := by
  have hP4 : (∏ j : Fin 4, rename φ (lowerA4 (polyFn P) (k j))) *
      ∏ j : Fin 4, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA j)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hW j)
  obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP4
  rw [map_mul, map_prod, map_prod] at hb
  have hb1 (j : Fin 4) : eval (b ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  have hb2 (j : Fin 4) : eval (b ∘ φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).2) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  exact clearedUpperW_ne_zero_of_sweep4 h φ r u k hk_inj hk_ne hcover v hφ_inj hv_not_up hv_tri b
    hb1 (fun j ↦ exists_nc_of_wronskian_at_slot h.multiAffine φ (k j) (v j) (s j) (hv_slot j) b
      (hb2 j))

/-- A nonzero cleared Wronskian of an upper face shows that the face is nondegenerate. -/
theorem clearedAB_ne_zero_of_clearedUpperW {P : MvPolynomial (Vertex 4) K}
    {φ : InitialVertex 4 → InitialVertex 4} {r : Fin 5} {u : NonTop4}
    (hW : clearedUpperW P φ r u ≠ 0) :
    clearedCollapseUpper P φ r (topASub P) ≠ 0 ∨ clearedCollapseUpper P φ r (topBSub P) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hW
  unfold clearedUpperW
  rw [hcon.1, hcon.2, mul_zero, zero_mul, sub_zero]

/-- Three-lower sweep (one lower skipped) from nonvanishing Wronskians on the loci. -/
theorem clearedAB_ne_zero_of_slots3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (r k_skip : Fin 5) (hkr : k_skip ≠ r)
    (k : Fin 3 → Fin 5) (hk_inj : Injective k)
    (hk_ne_r : ∀ i : Fin 3, k i ≠ r) (hk_ne_skip : ∀ i : Fin 3, k i ≠ k_skip)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Injective v)
    (hφ_inj : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv_not_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v i)
    (hv_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hA : ∀ m : Fin 5, rename φ (lowerA4 (polyFn P) m) ≠ 0)
    (hW : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0) :
    clearedCollapseUpper P φ r (topASub P) ≠ 0 ∨ clearedCollapseUpper P φ r (topBSub P) ≠ 0 := by
  have hP : (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
      ∏ j : Fin 3, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA m)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hW j)
  obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP
  rw [map_mul, map_prod, map_prod] at hb
  have hb1 (m : Fin 5) : eval (b ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1) m (Finset.mem_univ m)
    rwa [eval_rename] at h1
  have hb2 (j : Fin 3) : eval (b ∘ φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).2) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  exact exists_upper_AB_ne_zero_of_sweep3 h φ r k_skip hkr k hk_inj hk_ne_r hk_ne_skip v hv_inj
    hφ_inj hv_not_up hv_tri b hb1 (fun j ↦ exists_nc_of_wronskian_at_slot h.multiAffine φ (k j)
      (v j) (s j) (hv_slot j) b (hb2 j))

/-- Choose a point where the lowers have nonzero slope, upper `r₁` has a nonzero Wronskian at
`u₀` and upper `r₂` is nondegenerate. -/
theorem exists_good_point [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (φ : InitialVertex 4 → InitialVertex 4) (r₁ r₂ : Fin 5) (u₀ : NonTop4)
    (G : MvPolynomial (InitialVertex 4) K) (hG : G ≠ 0)
    (hA : ∀ k : Fin 5, rename φ (lowerA4 (polyFn P) k) ≠ 0)
    (hW1 : clearedUpperW P φ r₁ u₀ ≠ 0)
    (hAB2 : clearedCollapseUpper P φ r₂ (topASub P) ≠ 0 ∨
      clearedCollapseUpper P φ r₂ (topBSub P) ≠ 0) :
    ∃ a : InitialData 4 K, eval a G ≠ 0 ∧
      (∀ k : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) ∧
      eval (collapseUpperProf P φ a r₁) (wronskianSub P u₀) ≠ 0 ∧
      (eval (collapseUpperProf P φ a r₂) (topASub P) ≠ 0 ∨
        eval (collapseUpperProf P φ a r₂) (topBSub P) ≠ 0) := by
  classical
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  let G2 : MvPolynomial (InitialVertex 4) K :=
    if clearedCollapseUpper P φ r₂ (topASub P) ≠ 0 then clearedCollapseUpper P φ r₂ (topASub P)
    else clearedCollapseUpper P φ r₂ (topBSub P)
  have hG2 : G2 ≠ 0 := by
    dsimp only [G2]; split_ifs with h1
    · exact h1
    · exact hAB2.resolve_left h1
  have hprod : G * G2 * clearedUpperW P φ r₁ u₀ *
      ∏ k : Fin 5, rename φ (lowerA4 (polyFn P) k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hG hG2) hW1)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA k)
  obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod
  rw [map_mul, map_mul, map_mul, map_prod] at ha
  have hlow (k : Fin 5) : eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2) k (Finset.mem_univ k)
    rwa [eval_rename] at h1
  have h3 := (mul_ne_zero_iff.mp ha).1
  have h2 := (mul_ne_zero_iff.mp h3).1
  refine ⟨a, (mul_ne_zero_iff.mp h2).1, hlow, ?_, ?_⟩
  · have h1 := (mul_ne_zero_iff.mp h3).2
    rw [eval_clearedUpperW hMA φ r₁ u₀ a (fun m _ ↦ hlow m)] at h1
    exact right_ne_zero_of_mul h1
  · have hGa := (mul_ne_zero_iff.mp h2).2
    dsimp only [G2] at hGa; split_ifs at hGa with h1
    · rw [eval_clearedCollapseUpper φ r₂ _ hAdeg a hlow] at hGa
      exact Or.inl (right_ne_zero_of_mul hGa)
    · rw [eval_clearedCollapseUpper φ r₂ _ hBdeg a hlow] at hGa
      exact Or.inr (right_ne_zero_of_mul hGa)

/-- **Template (private vertex).** A vertex `e₀` that no lower top depends on, that is the single
direct slot `u₀` of upper `r₁` and does not occur in upper `r₂`, gives a contradiction when upper
`r₁` has a nonzero Wronskian at `u₀` and upper `r₂` is nondegenerate. -/
theorem false_of_private [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    {r₁ r₂ : Fin 5} (e₀ : InitialVertex 4) (u₀ : NonTop4)
    (hu₀_lt : Cube.weight (Fin.insertNth r₁ true u₀.1) < 4)
    (hφ_u₀ : φ ⟨Fin.insertNth r₁ true u₀.1, hu₀_lt⟩ = e₀)
    (hφ_up1_ne : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4),
      u ≠ u₀ → φ ⟨Fin.insertNth r₁ true u.1, hw⟩ ≠ e₀)
    (hφ_up2_ne : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₂ true u.1) < 4),
      φ ⟨Fin.insertNth r₂ true u.1, hw⟩ ≠ e₀)
    (hZ_indep : ∀ (k : Fin 5) (a : InitialData 4 K) (t : K),
      eval (update a e₀ t ∘ φ) (lowerB4 (polyFn P) k) * eval (a ∘ φ) (lowerA4 (polyFn P) k) =
      eval (a ∘ φ) (lowerB4 (polyFn P) k) * eval (update a e₀ t ∘ φ) (lowerA4 (polyFn P) k))
    (hA : ∀ k : Fin 5, rename φ (lowerA4 (polyFn P) k) ≠ 0)
    (hW1 : clearedUpperW P φ r₁ u₀ ≠ 0)
    (hAB2 : clearedCollapseUpper P φ r₂ (topASub P) ≠ 0 ∨
      clearedCollapseUpper P φ r₂ (topBSub P) ≠ 0) : False := by
  obtain ⟨a, -, hlow, hW1a, hAB2a⟩ :=
    exists_good_point h.multiAffine φ r₁ r₂ u₀ 1 one_ne_zero hA hW1 hAB2
  exact hW1a (wronskian_zero_at_collapseUpper_of_private_lt h φ e₀ u₀ hu₀_lt hφ_u₀ hφ_up1_ne
    hφ_up2_ne hZ_indep a hlow hAB2a)

/-- **Template (edge vertex).** The vertex `edgeY5 r₁ r₂` lies in lowers `r₁, r₂` only. If lower
`r₁` is dead at it, lower `r₂` alive at it and upper `r₂` nondegenerate, then upper `r₁` cannot
have a nonzero Wronskian at the slot of `Z_{r₂}`. -/
theorem false_of_edge [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    {r₁ r₂ : Fin 5} (hr : r₁ ≠ r₂)
    (hφ_e : ∀ w : InitialVertex 4, φ w = edgeY5 r₁ r₂ hr ↔ w = edgeY5 r₁ r₂ hr)
    (hZ1_indep : ∀ (a : InitialData 4 K) (t : K),
      eval (update a (edgeY5 r₁ r₂ hr) t ∘ φ) (lowerB4 (polyFn P) r₁) *
        eval (a ∘ φ) (lowerA4 (polyFn P) r₁) =
      eval (a ∘ φ) (lowerB4 (polyFn P) r₁) *
        eval (update a (edgeY5 r₁ r₂ hr) t ∘ φ) (lowerA4 (polyFn P) r₁))
    (hA : ∀ k : Fin 5, rename φ (lowerA4 (polyFn P) k) ≠ 0)
    (hW2 : rename (φ ∘ lowerInitSub r₂)
      (wronskianSub P ⟨lagW3 (dIdx r₂ r₁), lagW3_ne_top4V _⟩) ≠ 0)
    (hW1 : clearedUpperW P φ r₁ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ ≠ 0)
    (hAB2 : clearedCollapseUpper P φ r₂ (topASub P) ≠ 0 ∨
      clearedCollapseUpper P φ r₂ (topBSub P) ≠ 0) : False := by
  obtain ⟨a, hGa, hlow, hW1a, hAB2a⟩ :=
    exists_good_point h.multiAffine φ r₁ r₂ _ _ hW2 hA hW1 hAB2
  rw [eval_rename] at hGa
  exact hW1a (wronskian_zero_at_collapseUpper_of_edgeY5 h φ hr hφ_e hZ1_indep a hlow hGa hAB2a)

/-! ## 3. Placement facts -/

theorem fin5_two_le : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → 2 ≤ k.val := by decide

theorem phi_upper0_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4} ↦
      phiCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1.1, u.2⟩) := by decide

theorem phi_upper0_ne_edge : ∀ (j : Fin 4) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    phiCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠
      edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

theorem phi_lower_ne_edge0 : ∀ i j : Fin 4, i < j → ∀ u : NonTop4,
    phiCollapse5 (lowerInitSub i.succ u) ≠ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

theorem phi_lower_edge0_iff : ∀ (j : Fin 4) (u : NonTop4),
    phiCollapse5 (lowerInitSub j.succ u) = edgeY5 0 j.succ (Fin.succ_ne_zero j).symm ↔
      u = w3Sub 0 := by decide

theorem theta_upper0_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4} ↦
      thetaCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1.1, u.2⟩) := by decide

theorem theta_upper0_ne_edge : ∀ (j : Fin 4) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    thetaCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠
      edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

theorem theta_lower_ne_edge0 : ∀ i j : Fin 4, i < j → ∀ u : NonTop4,
    thetaCollapse5 (lowerInitSub i.succ u) ≠ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by
  decide

theorem theta_lower_edge0_iff : ∀ (j : Fin 4) (u : NonTop4),
    thetaCollapse5 (lowerInitSub j.succ u) = edgeY5 0 j.succ (Fin.succ_ne_zero j).symm ↔
      u = w3Sub 0 := by decide

theorem phi_emb_e12_iff : ∀ k : Fin 5, (k = 1 ∨ k = 2) → ∀ u : NonTop4,
    collEmb phiCollapse5 pairCollapse23 k u = edgeY5 1 2 (by decide) ↔ u = w3Sub 1 := by decide

theorem phi_lower_ne_e12 : ∀ k : Fin 5, ¬ (k = 1 ∨ k = 2) → ∀ u : NonTop4,
    phiCollapse5 (lowerInitSub k u) ≠ edgeY5 1 2 (by decide) := by decide

theorem phi_emb_e34_iff : ∀ k : Fin 5, k.val < 3 → ∀ u : NonTop4,
    collEmb phiCollapse5 pairCollapse23 k u = w2Init 3 4 (by decide) ↔
      u = w2Sub 2 3 (by decide) := by decide

theorem phi_lower_ne_e34 : ∀ k : Fin 5, 3 ≤ k.val → ∀ u : NonTop4,
    phiCollapse5 (lowerInitSub k u) ≠ w2Init 3 4 (by decide) := by decide

theorem theta_embP_e1_iff : ∀ k : Fin 5, 2 ≤ k.val → ∀ u : NonTop4,
    collEmb thetaCollapse5 pairCollapse23 k u = w1Init 1 ↔ u = w1Sub 1 := by decide

/-! ## 4. Nonvanishing on the lowers of the two placements -/

theorem phi_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hAP : rename pairCollapse23 (topASub P) ≠ 0) (k : Fin 5) :
    rename phiCollapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq hMA]
  by_cases hk : k.val < 3
  · exact lower_rename_ne_zero_of_fac (phi_lower_fac k hk) (collEmb_phi_injective k hk) hAP
  · exact lower_rename_ne_zero_of_inj (phi_lower_injective k (not_lt.mp hk))
      (fun h0 ↦ hAP (by rw [h0, map_zero]))

theorem phi_lowerW_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) (s : NonTop4) (hs : k.val < 3 → PairAlive P s) :
    rename (phiCollapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 := by
  by_cases hk : k.val < 3
  · exact lower_rename_ne_zero_of_fac (phi_lower_fac k hk) (collEmb_phi_injective k hk) (hs hk)
  · exact lower_rename_ne_zero_of_inj (phi_lower_injective k (not_lt.mp hk))
      (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)

theorem theta_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hAT : rename tripleCollapse (topASub P) ≠ 0) (k : Fin 5) :
    rename thetaCollapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq hMA]
  by_cases hk : k.val < 2
  · exact lower_rename_ne_zero_of_fac (theta_lower_facT k hk) (collEmb_thetaT_injective k hk) hAT
  · exact lower_rename_ne_zero_of_fac (theta_lower_facP k (not_lt.mp hk))
      (collEmb_thetaP_injective k (not_lt.mp hk)) (pair_topASub_ne_zero_of_triple hAT)

theorem theta_lowerW_ne_zero {P : MvPolynomial (Vertex 4) K} (k : Fin 5) (s : NonTop4)
    (hT : k.val < 2 → TripleAlive P s) (hP : 2 ≤ k.val → PairAlive P s) :
    rename (thetaCollapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 := by
  by_cases hk : k.val < 2
  · exact lower_rename_ne_zero_of_fac (theta_lower_facT k hk) (collEmb_thetaT_injective k hk)
      (hT hk)
  · exact lower_rename_ne_zero_of_fac (theta_lower_facP k (not_lt.mp hk))
      (collEmb_thetaP_injective k (not_lt.mp hk)) (hP (not_lt.mp hk))

/-- Under `phiCollapse5`, upper `0` is swept by the slots `y₀` of lowers `1, …, 4`. -/
theorem phi_clearedUpperW0_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAP : rename pairCollapse23 (topASub P) ≠ 0)
    (hy0 : PairAlive P (w3Sub 0)) (u : NonTop4) : clearedUpperW P phiCollapse5 0 u ≠ 0 :=
  clearedUpperW_ne_zero_of_slots h phiCollapse5 0 u (fun j : Fin 4 ↦ j.succ)
    (Fin.succ_injective 4) (fun j ↦ Fin.succ_ne_zero j) (by decide)
    (fun j : Fin 4 ↦ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) phi_upper0_inj
    phi_upper0_ne_edge phi_lower_ne_edge0 (fun _ ↦ w3Sub 0) phi_lower_edge0_iff
    (fun _ ↦ phi_lowerA_ne_zero h.multiAffine hAP _)
    (fun _ ↦ phi_lowerW_ne_zero h _ _ (fun _ ↦ hy0))

/-- Under `thetaCollapse5`, upper `0` is swept by the slots `y₀` of lowers `1, …, 4`. -/
theorem theta_clearedUpperW0_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAT : rename tripleCollapse (topASub P) ≠ 0)
    (hy0 : TripleAlive P (w3Sub 0)) (u : NonTop4) : clearedUpperW P thetaCollapse5 0 u ≠ 0 :=
  clearedUpperW_ne_zero_of_slots h thetaCollapse5 0 u (fun j : Fin 4 ↦ j.succ)
    (Fin.succ_injective 4) (fun j ↦ Fin.succ_ne_zero j) (by decide)
    (fun j : Fin 4 ↦ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) theta_upper0_inj
    theta_upper0_ne_edge theta_lower_ne_edge0 (fun _ ↦ w3Sub 0) theta_lower_edge0_iff
    (fun _ ↦ theta_lowerA_ne_zero h.multiAffine hAT _)
    (fun _ ↦ theta_lowerW_ne_zero _ _ (fun _ ↦ hy0) (fun _ ↦ pairAlive_of_tripleAlive hy0))

/-- Under `thetaCollapse5`, upper `1` is swept by `y₀` of lower `0` (on `T₀`) and the slots `y₁`
of lowers `2, 3, 4` (on `H₂₃`). -/
theorem theta_clearedUpperW1_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : TripleAlive P (w3Sub 0)) (hy1 : PairAlive P (w3Sub 1))
    (u : NonTop4) : clearedUpperW P thetaCollapse5 1 u ≠ 0 := by
  have hAT := topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hy0
  refine clearedUpperW_ne_zero_of_slots h thetaCollapse5 1 u ![0, 2, 3, 4] (by decide)
    (by decide) (by decide)
    ![edgeY5 1 0 (by decide), edgeY5 1 2 (by decide), edgeY5 1 3 (by decide),
      edgeY5 1 4 (by decide)] (by decide) (by decide) (by decide)
    ![w3Sub 0, w3Sub 1, w3Sub 1, w3Sub 1] (by decide)
    (fun _ ↦ theta_lowerA_ne_zero h.multiAffine hAT _) ?_
  intro j; fin_cases j
  · exact theta_lowerW_ne_zero 0 _ (fun _ ↦ hy0) (fun hk ↦ absurd hk (by decide))
  · exact theta_lowerW_ne_zero 2 _ (fun hk ↦ absurd hk (by decide)) (fun _ ↦ hy1)
  · exact theta_lowerW_ne_zero 3 _ (fun hk ↦ absurd hk (by decide)) (fun _ ↦ hy1)
  · exact theta_lowerW_ne_zero 4 _ (fun hk ↦ absurd hk (by decide)) (fun _ ↦ hy1)

/-! ## 5. Rules on `H₂₃` -/

/-- **`y₀` alive on `H₂₃` gives `y₁` alive on `H₂₃`.** Placement `a₃ = a₄`: the vertex `{0,3,4}`
lies in lowers `1, 2` only, at the slot `y₁` of both. If `y₁` is dead on `H₂₃`, no lower top
depends on it. Upper `1` does not contain it and is nondegenerate (sweep of lowers `0, 3, 4`),
upper `0` contains it at the slot `w₂₃` and has a dense profile. -/
theorem pairAlive_y1_of_pairAlive_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : PairAlive P (w3Sub 0)) : PairAlive P (w3Sub 1) := by
  intro hdead
  have hMA := h.multiAffine
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  refine false_of_private h phiCollapse5 (r₁ := 0) (r₂ := 1) (edgeY5 1 2 (by decide))
    (w2Sub 2 3 (by decide)) (by decide) (by decide) (by decide) (by decide) ?_
    (phi_lowerA_ne_zero hMA hAP) (phi_clearedUpperW0_ne_zero h hAP hy0 _) ?_
  · intro k a t
    by_cases hk : k = 1 ∨ k = 2
    · have hk3 : k.val < 3 := by rcases hk with rfl | rfl <;> decide
      exact lowerIndep_of_dead hMA phiCollapse5 k _ (phi_lower_fac k hk3) (w3Sub 1) (by decide)
        (phi_emb_e12_iff k hk) hdead a t
    · exact lowerIndep_of_not_mem hMA phiCollapse5 k _ (phi_lower_ne_e12 k hk) a t
  · refine clearedAB_ne_zero_of_slots3 h phiCollapse5 1 2 (by decide) ![0, 3, 4] (by decide)
      (by decide) (by decide)
      ![edgeY5 1 0 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)] (by decide)
      (by decide) (by decide) (by decide) ![w3Sub 0, w3Sub 1, w3Sub 1] (by decide)
      (phi_lowerA_ne_zero hMA hAP) ?_
    intro j; fin_cases j
    · exact phi_lowerW_ne_zero h 0 _ (fun _ ↦ hy0)
    · exact phi_lowerW_ne_zero h 3 _ (fun hk ↦ absurd hk (by decide))
    · exact phi_lowerW_ne_zero h 4 _ (fun hk ↦ absurd hk (by decide))

/-- **`u₁` is alive on `H₂₃`.** Placement `a₂ = a₃ = a₄`: the vertex `{1}` is the slot `u₀` of
lower `0` (on `T₀`, dead), the slot `u₁` of lowers `2, 3, 4` (on `H₂₃`), and the slot `b` of upper
`1` only. If `u₁` is dead on `H₂₃`, no lower top depends on it, upper `0` is nondegenerate and
upper `1` has a dense profile. -/
theorem pairAlive_u1_of_theta [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : TripleAlive P (w3Sub 0)) (hu0 : TripleDead P (w1Sub 0))
    (hy1 : PairAlive P (w3Sub 1)) : PairAlive P (w1Sub 1) := by
  intro hdead
  have hMA := h.multiAffine
  have hAT := topASub_ne_zero_of_tripleAlive hMA (by decide) hy0
  refine false_of_private h thetaCollapse5 (r₁ := 1) (r₂ := 0) (w1Init 1) bSub (by decide)
    (by decide) (by decide) (by decide) ?_ (theta_lowerA_ne_zero hMA hAT)
    (theta_clearedUpperW1_ne_zero h hy0 hy1 _)
    (clearedAB_ne_zero_of_clearedUpperW (theta_clearedUpperW0_ne_zero h hAT hy0 bSub))
  intro k a t
  by_cases hk0 : k = 0
  · subst hk0
    exact lowerIndep_of_dead hMA thetaCollapse5 0 _ (theta_lower_facT 0 (by decide)) (w1Sub 0)
      (by decide) (by decide) hu0 a t
  · by_cases hk1 : k = 1
    · subst hk1
      exact lowerIndep_of_not_mem hMA thetaCollapse5 1 _ (by decide) a t
    · have hk2 := fin5_two_le k hk0 hk1
      exact lowerIndep_of_dead hMA thetaCollapse5 k _ (theta_lower_facP k hk2) (w1Sub 1)
        (by decide) (theta_embP_e1_iff k hk2) hdead a t

/-- **`y₀, u₁` alive on `H₂₃` give `y₂` alive on `H₂₃`.** Placement `a₃ = a₄`: the vertex
`{1,2,4}` lies in lowers `0, 3` only, at the slot `y₂` of lower `0` (on `H₂₃`) and the slot `y₀` of
lower `3` (free). Upper `3` is nondegenerate (lowers `2, 1, 4` are swept by `{1}`, `{2}`,
`{0,1,2}`), and upper `0` has a dense profile. -/
theorem pairAlive_y2_of_pairAlive_y0_u1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : PairAlive P (w3Sub 0)) (hu1 : PairAlive P (w1Sub 1)) :
    PairAlive P (w3Sub 2) := by
  intro hdead
  have hMA := h.multiAffine
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  refine false_of_edge h phiCollapse5 (r₁ := 0) (r₂ := 3) (by decide) (by decide) ?_
    (phi_lowerA_ne_zero hMA hAP) ?_ (phi_clearedUpperW0_ne_zero h hAP hy0 _) ?_
  · intro a t
    exact lowerIndep_of_dead hMA phiCollapse5 0 _ (phi_lower_fac 0 (by decide)) (w3Sub 2)
      (by decide) (by decide) hdead a t
  · exact phi_lowerW_ne_zero h 3 _ (fun hk ↦ absurd hk (by decide))
  · refine clearedAB_ne_zero_of_slots3 h phiCollapse5 3 0 (by decide) ![2, 1, 4] (by decide)
      (by decide) (by decide) ![w1Init 1, w1Init 2, edgeY5 3 4 (by decide)] (by decide)
      (by decide) (by decide) (by decide) ![w1Sub 1, w1Sub 1, w3Sub 3] (by decide)
      (phi_lowerA_ne_zero hMA hAP) ?_
    intro j; fin_cases j
    · exact phi_lowerW_ne_zero h 2 _ (fun _ ↦ hu1)
    · exact phi_lowerW_ne_zero h 1 _ (fun _ ↦ hu1)
    · exact phi_lowerW_ne_zero h 4 _ (fun hk ↦ absurd hk (by decide))

/-- **`y₀, y₂` alive and `w₂₃` dead on `H₂₃` is impossible.** Placement `a₃ = a₄`: the vertex
`{3,4}` lies in lowers `0, 1, 2` only, at the slot `w₂₃` of each. It is the slot `u₃` of upper `3`,
whose profile is dense (slots `y₂` of lowers `0, 1, 2`), and upper `0` does not contain it. -/
theorem false_of_pairDead_w23 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : PairAlive P (w3Sub 0)) (hy2 : PairAlive P (w3Sub 2))
    (hw : PairDead P (w2Sub 2 3 (by decide))) : False := by
  have hMA := h.multiAffine
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  refine false_of_private h phiCollapse5 (r₁ := 3) (r₂ := 0) (w2Init 3 4 (by decide)) (w1Sub 3)
    (by decide) (by decide) (by decide) (by decide) ?_ (phi_lowerA_ne_zero hMA hAP) ?_
    (clearedAB_ne_zero_of_clearedUpperW (phi_clearedUpperW0_ne_zero h hAP hy0 bSub))
  · intro k a t
    by_cases hk : k.val < 3
    · exact lowerIndep_of_dead hMA phiCollapse5 k _ (phi_lower_fac k hk) (w2Sub 2 3 (by decide))
        (by decide) (phi_emb_e34_iff k hk) hw a t
    · exact lowerIndep_of_not_mem hMA phiCollapse5 k _ (phi_lower_ne_e34 k (not_lt.mp hk)) a t
  · refine clearedUpperW_ne_zero_of_slots h phiCollapse5 3 (w1Sub 3) ![0, 1, 2, 4] (by decide)
      (by decide) (by decide)
      ![edgeY5 3 0 (by decide), edgeY5 3 1 (by decide), edgeY5 3 2 (by decide),
        edgeY5 3 4 (by decide)] (by decide) (by decide) (by decide)
      ![w3Sub 2, w3Sub 2, w3Sub 2, w3Sub 3] (by decide)
      (fun _ ↦ phi_lowerA_ne_zero hMA hAP _) ?_
    intro j; fin_cases j
    · exact phi_lowerW_ne_zero h 0 _ (fun _ ↦ hy2)
    · exact phi_lowerW_ne_zero h 1 _ (fun _ ↦ hy2)
    · exact phi_lowerW_ne_zero h 2 _ (fun _ ↦ hy2)
    · exact phi_lowerW_ne_zero h 4 _ (fun hk ↦ absurd hk (by decide))

/-! ## 6. Tools for the two-vertex argument -/

/-- The shift `e ↦ e + 1` of the data. -/
def shiftAt (e : InitialVertex 4) (R : MvPolynomial (InitialVertex 4) K) :
    MvPolynomial (InitialVertex 4) K :=
  aeval (fun w ↦ if w = e then X w + 1 else X w) R

theorem eval_shiftAt (e : InitialVertex 4) (a : InitialData 4 K)
    (R : MvPolynomial (InitialVertex 4) K) :
    eval a (shiftAt e R) = eval (update a e (a e + 1)) R := by
  unfold shiftAt; rw [eval_aeval_eq]
  refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
  by_cases hw : w = e
  · subst hw; simp
  · simp [hw, update_of_ne hw]

theorem shiftAt_ne_zero [Infinite K] (e : InitialVertex 4)
    {R : MvPolynomial (InitialVertex 4) K} (hR : R ≠ 0) : shiftAt e R ≠ 0 := by
  obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr hR
  intro h0; apply hb
  have h1 := congrArg (MvPolynomial.eval (update b e (b e - 1))) h0
  rwa [eval_shiftAt, map_zero, update_self, update_idem, sub_add_cancel, update_eq_self] at h1

/-- The cross identity of two upper faces at a point where the lowers have nonzero slope. -/
theorem cross_at [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (φ : InitialVertex 4 → InitialVertex 4) (r₁ r₂ : Fin 5) (b : InitialData 4 K)
    (hb : ∀ k : Fin 5, eval (b ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) :
    eval (collapseUpperProf P φ b r₁) (topASub P) * eval (collapseUpperProf P φ b r₂) (topBSub P) =
    eval (collapseUpperProf P φ b r₁) (topBSub P) * eval (collapseUpperProf P φ b r₂) (topASub P) := by
  have hc0 : eval (b ∘ φ) (crossPoly4 (polyFn P) r₁ r₂) = 0 := by
    rw [crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent r₁ r₂,
      map_zero]
  rw [crossPoly4, map_sub, map_mul, map_mul,
    eval_upperA4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₁ (fun k _ ↦ hb k),
    eval_upperB4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₂ (fun k _ ↦ hb k),
    eval_upperB4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₁ (fun k _ ↦ hb k),
    eval_upperA4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₂ (fun k _ ↦ hb k)] at hc0
  have hprod_ne : (∏ k ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) k)) *
      (∏ k ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) k)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hb k)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hb k)
  have hmul : ((∏ k ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) k)) *
      (∏ k ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) k))) *
      (eval (collapseUpperProf P φ b r₁) (topASub P) *
          eval (collapseUpperProf P φ b r₂) (topBSub P) -
        eval (collapseUpperProf P φ b r₁) (topBSub P) *
          eval (collapseUpperProf P φ b r₂) (topASub P)) = 0 := by
    have hpeq (r : Fin 5) : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
          (b ∘ φ) ⟨Fin.insertNth r true v.1, hw⟩
        else -eval (b ∘ φ) (lowerB4 (polyFn P) (missCoord (Fin.insertNth r true v.1))) /
              eval (b ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1)))) =
        collapseUpperProf P φ b r := rfl
    rw [hpeq r₁, hpeq r₂] at hc0
    linear_combination -hc0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hprod_ne)

/-- Along a line of data, the lower slopes vanish at finitely many points only. -/
theorem finite_bad_update [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (φ : InitialVertex 4 → InitialVertex 4) (b : InitialData 4 K) (e : InitialVertex 4)
    (hb : ∀ k : Fin 5, eval (b ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) :
    {t : K | ∃ k : Fin 5, eval (update b e t ∘ φ) (lowerA4 (polyFn P) k) = 0}.Finite := by
  classical
  let sub1 : InitialVertex 4 → Polynomial K :=
    fun w ↦ if w = e then Polynomial.X else Polynomial.C (b w)
  let fAk (k : Fin 5) : Polynomial K := aeval sub1 (rename φ (lowerA4 (polyFn P) k))
  have hpoly_ev (R : MvPolynomial (InitialVertex 4) K) (t : K) :
      (aeval sub1 R).eval t = eval (update b e t) R := by
    have h1 : (aeval sub1 R).eval t = eval (fun w ↦ (sub1 w).eval t) R := by
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p s ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
    rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
    dsimp only [sub1]; by_cases hw : w = e
    · subst hw; simp
    · simp [hw, update_of_ne hw]
  have hfAk_ne (k : Fin 5) : fAk k ≠ 0 := fun h0 ↦ hb k (by
    have := congrArg (Polynomial.eval (b e)) h0
    rwa [Polynomial.eval_zero, hpoly_ev, update_eq_self, eval_rename] at this)
  refine (Set.finite_iUnion fun k : Fin 5 ↦
    ((fAk k).roots.toFinset.finite_toSet)).subset fun t ht ↦ ?_
  obtain ⟨k, hk⟩ := ht
  refine Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (hfAk_ne k)).mpr ?_))⟩
  show (fAk k).eval t = 0
  dsimp only [fAk]; rw [hpoly_ev, eval_rename]; exact hk

/-- `A` and `B` of lower `m` as affine functions of a vertex that is the slot `u₀` of lower `m`. -/
theorem lowerAB_update_slot [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (φ : InitialVertex 4 → InitialVertex 4) (b : InitialData 4 K) (m : Fin 5)
    (e : InitialVertex 4) (u₀ : NonTop4)
    (hiff : ∀ u : NonTop4, φ (lowerInitSub m u) = e ↔ u = u₀) (t : K) :
    eval (update b e t ∘ φ) (lowerA4 (polyFn P) m) =
        t * eval (b ∘ φ ∘ lowerInitSub m) (pderiv u₀ (topASub P)) +
          eval (update (b ∘ φ ∘ lowerInitSub m) u₀ 0) (topASub P) ∧
      eval (update b e t ∘ φ) (lowerB4 (polyFn P) m) =
        t * eval (b ∘ φ ∘ lowerInitSub m) (pderiv u₀ (topBSub P)) +
          eval (update (b ∘ φ ∘ lowerInitSub m) u₀ 0) (topBSub P) := by
  have hAdeg : (topASub P).degreeOf u₀ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u₀
  have hBdeg : (topBSub P).degreeOf u₀ ≤ 1 := degreeOf_restrictNonTop_le hMA u₀
  have hcomp : (update b e t ∘ φ) ∘ lowerInitSub m = update (b ∘ φ ∘ lowerInitSub m) u₀ t :=
    update_comp_of_iff (c := φ ∘ lowerInitSub m) hiff b t
  rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename,
    hcomp]
  exact ⟨eval_update_of_degreeOf_le_one hAdeg _ t, eval_update_of_degreeOf_le_one hBdeg _ t⟩

/-- At an alive slot the top of a lower face is an injective function of the vertex. -/
theorem lowerZ_update_inj [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (φ : InitialVertex 4 → InitialVertex 4) (b : InitialData 4 K) (m : Fin 5)
    (e : InitialVertex 4) (u₀ : NonTop4)
    (hiff : ∀ u : NonTop4, φ (lowerInitSub m u) = e ↔ u = u₀)
    (hW : eval (b ∘ φ ∘ lowerInitSub m) (wronskianSub P u₀) ≠ 0) {t t' : K}
    (ht : eval (update b e t ∘ φ) (lowerA4 (polyFn P) m) ≠ 0)
    (ht' : eval (update b e t' ∘ φ) (lowerA4 (polyFn P) m) ≠ 0)
    (heq : lowerZ P φ (update b e t) m = lowerZ P φ (update b e t') m) : t = t' := by
  have hAdeg : (topASub P).degreeOf u₀ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u₀
  have hBdeg : (topBSub P).degreeOf u₀ ≤ 1 := degreeOf_restrictNonTop_le hMA u₀
  set x : NonTop4 → K := b ∘ φ ∘ lowerInitSub m with hx
  obtain ⟨hAt, hBt⟩ := lowerAB_update_slot hMA φ b m e u₀ hiff t
  obtain ⟨hAt', hBt'⟩ := lowerAB_update_slot hMA φ b m e u₀ hiff t'
  unfold lowerZ at heq
  rw [div_eq_div_iff ht ht', hAt, hBt, hAt', hBt'] at heq
  have eA := eval_update_of_degreeOf_le_one hAdeg x (x u₀)
  have eB := eval_update_of_degreeOf_le_one hBdeg x (x u₀)
  rw [update_eq_self] at eA eB
  by_contra hne
  apply hW
  rw [wronskianSub, map_sub, map_mul, map_mul, eA, eB]
  have key : (t - t') * (eval x (pderiv u₀ (topASub P)) * eval (update x u₀ 0) (topBSub P) -
      eval (update x u₀ 0) (topASub P) * eval x (pderiv u₀ (topBSub P))) = 0 := by
    linear_combination heq
  have h0 := (mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr hne)
  linear_combination h0

theorem sweepProf_upSlot (φ : InitialVertex 4 → InitialVertex 4) (a : InitialData 4 K)
    {r m : Fin 5} (hm : m ≠ r) (z : Fin 5 → K) : sweepProf φ a r z (upSlot r m) = z m := by
  simp only [sweepProf, not_lt_upSlot hm, missCoord_upSlot hm, dite_false]

theorem theta_eval_lowerW_eq_zero {P : MvPolynomial (Vertex 4) K} (k : Fin 5) (hk : k.val < 2)
    {s : NonTop4} (hs : TripleDead P s) (a : InitialData 4 K) :
    eval (a ∘ thetaCollapse5 ∘ lowerInitSub k) (wronskianSub P s) = 0 := by
  have hf : thetaCollapse5 ∘ lowerInitSub k =
      collEmb thetaCollapse5 tripleCollapse k ∘ tripleCollapse := funext (theta_lower_facT k hk)
  have h0 : rename (thetaCollapse5 ∘ lowerInitSub k) (wronskianSub P s) = 0 := by
    rw [rename_comp_eq_rename_rename hf,
      show rename tripleCollapse (wronskianSub P s) = 0 from hs, map_zero]
  have h1 := congrArg (MvPolynomial.eval a) h0
  rwa [eval_rename, map_zero] at h1

theorem theta_lower0_e134_iff : ∀ u : NonTop4,
    thetaCollapse5 (lowerInitSub 0 u) = edgeY5 0 2 (by decide) ↔ u = w3Sub 1 := by decide

theorem theta_lower_ne_e134 : ∀ k : Fin 5, k ≠ 0 → k ≠ 2 → ∀ u : NonTop4,
    thetaCollapse5 (lowerInitSub k u) ≠ edgeY5 0 2 (by decide) := by decide

theorem theta_lower_e34_iff : ∀ k : Fin 5, k.val < 3 → ∀ u : NonTop4,
    thetaCollapse5 (lowerInitSub k u) = w2Init 3 4 (by decide) ↔ u = w2Sub 2 3 (by decide) := by
  decide

theorem theta_lower_ne_e34 : ∀ k : Fin 5, 3 ≤ k.val → ∀ u : NonTop4,
    thetaCollapse5 (lowerInitSub k u) ≠ w2Init 3 4 (by decide) := by decide

theorem theta_upper_ne_e34 : ∀ r : Fin 5, r.val < 2 → ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
    thetaCollapse5 ⟨Fin.insertNth r true u.1, hw⟩ ≠ w2Init 3 4 (by decide) := by decide

theorem theta_upper0_ne_e134 : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    thetaCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ edgeY5 0 2 (by decide) := by decide

theorem theta_upper1_e134_iff : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
    thetaCollapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ = edgeY5 0 2 (by decide) ↔
      u = w2Sub 2 3 (by decide) := by decide

theorem weight_insertNth_one_w23 :
    Cube.weight (Fin.insertNth (1 : Fin 5) true (w2Sub 2 3 (by decide)).1) < 4 := by decide

theorem w23_ne_upSlot_one_two : w2Sub 2 3 (by decide) ≠ upSlot 1 2 := by decide

/-! ## 7. `w₂₃` is dead on `H₂₃` -/

/-- **`w₂₃` is dead on `H₂₃`.** Placement `a₂ = a₃ = a₄`: the vertex `{3,4}` is the slot `w₂₃` of
lowers `0, 1` (on `T₀`, dead) and of lower `2` (on `H₂₃`), and occurs in neither upper `0` nor
upper `1`. The vertex `{1,3,4}` is the slot `y₁` of lower `0` (dead on `T₀`), the slot `y₀` of
lower `2`, and the slot `w₂₃` of upper `1`. If `w₂₃` is alive on `H₂₃`, moving `{3,4}` moves
`Z₂` through infinitely many values with everything else fixed, so the cross identity of uppers
`0, 1` holds for every value of their slot of `Z₂`. Comparing the data before and after a shift of
`{1,3,4}` shows that the top of upper `1` does not depend on its slot `w₂₃`, and the profile of
upper `1` is dense. -/
theorem pairDead_w23_of_theta [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : TripleAlive P (w3Sub 0)) (hy1 : TripleDead P (w3Sub 1))
    (hw23 : TripleDead P (w2Sub 2 3 (by decide))) (hy1P : PairAlive P (w3Sub 1)) :
    PairDead P (w2Sub 2 3 (by decide)) := by
  classical
  by_contra hlive
  have hMA := h.multiAffine
  have hAT := topASub_ne_zero_of_tripleAlive hMA (by decide) hy0
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  set eτ : InitialVertex 4 := w2Init 3 4 (by decide) with heτ
  set eσ : InitialVertex 4 := edgeY5 0 2 (by decide) with heσ
  set uσ : NonTop4 := w2Sub 2 3 (by decide) with huσ
  have hlowA := theta_lowerA_ne_zero hMA hAT
  have hW2 : rename (thetaCollapse5 ∘ lowerInitSub 2) (wronskianSub P uσ) ≠ 0 :=
    theta_lowerW_ne_zero 2 _ (fun hk ↦ absurd hk (by decide)) (fun _ ↦ hlive)
  let G : MvPolynomial (InitialVertex 4) K :=
    (∏ k : Fin 5, shiftAt eσ (rename thetaCollapse5 (lowerA4 (polyFn P) k))) *
      shiftAt eσ (rename (thetaCollapse5 ∘ lowerInitSub 2) (wronskianSub P uσ))
  have hG : G ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ shiftAt_ne_zero eσ (hlowA k))
      (shiftAt_ne_zero eσ hW2)
  obtain ⟨a, hGa, hlow, hW1a, hAB0⟩ := exists_good_point hMA thetaCollapse5 1 0 uσ G hG hlowA
    (theta_clearedUpperW1_ne_zero h hy0 hy1P uσ)
    (clearedAB_ne_zero_of_clearedUpperW (theta_clearedUpperW0_ne_zero h hAT hy0 bSub))
  apply hW1a
  dsimp only [G] at hGa
  rw [map_mul, map_prod] at hGa
  set a₁ : InitialData 4 K := update a eσ (a eσ + 1) with ha₁
  have hlow1 (k : Fin 5) : eval (a₁ ∘ thetaCollapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hGa).1) k (Finset.mem_univ k)
    rwa [eval_shiftAt, eval_rename] at h1
  have hW2a : eval (a₁ ∘ thetaCollapse5 ∘ lowerInitSub 2) (wronskianSub P uσ) ≠ 0 := by
    have h1 := (mul_ne_zero_iff.mp hGa).2
    rwa [eval_shiftAt, eval_rename] at h1
  -- the tops of the lowers `≠ 2` at `a₁` and along the line through `a₁`
  have hZ1 (k : Fin 5) (hk : k ≠ 2) : lowerZ P thetaCollapse5 a₁ k = lowerZ P thetaCollapse5 a k := by
    by_cases hk0 : k = 0
    · subst hk0
      exact lowerZ_update_of_wronskian_eq_zero hMA thetaCollapse5 a 0 eσ _ (w3Sub 1)
        theta_lower0_e134_iff (theta_eval_lowerW_eq_zero 0 (by decide) hy1 a) (hlow 0) (hlow1 0)
    · exact lowerZ_update_of_not_mem hMA thetaCollapse5 a k eσ _ (theta_lower_ne_e134 k hk0 hk)
  let d (t : K) : InitialData 4 K := update a₁ eτ t
  have hZd (t : K) (ht : ∀ k : Fin 5, eval (d t ∘ thetaCollapse5) (lowerA4 (polyFn P) k) ≠ 0)
      (k : Fin 5) (hk : k ≠ 2) : lowerZ P thetaCollapse5 (d t) k = lowerZ P thetaCollapse5 a k := by
    rw [← hZ1 k hk]
    by_cases hk3 : k.val < 3
    · have hk2 : k.val < 2 := by
        rcases Nat.lt_or_ge k.val 2 with h2 | h2
        · exact h2
        · exact absurd (Fin.ext (by omega : k.val = (2 : Fin 5).val)) hk
      exact lowerZ_update_of_wronskian_eq_zero hMA thetaCollapse5 a₁ k eτ t uσ
        (theta_lower_e34_iff k hk3) (theta_eval_lowerW_eq_zero k hk2 hw23 a₁) (hlow1 k) (ht k)
    · exact lowerZ_update_of_not_mem hMA thetaCollapse5 a₁ k eτ t
        (theta_lower_ne_e34 k (not_lt.mp hk3))
  set p0 := collapseUpperProf P thetaCollapse5 a 0 with hp0
  set p1 := collapseUpperProf P thetaCollapse5 a 1 with hp1
  set p1' := update p1 uσ (a eσ + 1) with hp1'
  set s0 := upSlot 0 2 with hs0
  set s1 := upSlot 1 2 with hs1
  have hZfun (t : K) (ht : ∀ k : Fin 5, eval (d t ∘ thetaCollapse5) (lowerA4 (polyFn P) k) ≠ 0) :
      lowerZ P thetaCollapse5 (d t) =
        update (lowerZ P thetaCollapse5 a) 2 (lowerZ P thetaCollapse5 (d t) 2) := by
    funext k
    by_cases hk : k = 2
    · subst hk; rw [update_self]
    · rw [update_of_ne hk, hZd t ht k hk]
  have hprof0 (t : K) (ht : ∀ k : Fin 5, eval (d t ∘ thetaCollapse5) (lowerA4 (polyFn P) k) ≠ 0) :
      collapseUpperProf P thetaCollapse5 (d t) 0 =
        update p0 s0 (lowerZ P thetaCollapse5 (d t) 2) := by
    rw [collapseUpperProf_eq_sweepProf, hZfun t ht, hp0, collapseUpperProf_eq_sweepProf]
    dsimp only [d]
    rw [sweepProf_update_data_of_not_up thetaCollapse5 a₁ 0 _ eτ t
        (theta_upper_ne_e34 0 (by decide)),
      ha₁, sweepProf_update_data_of_not_up thetaCollapse5 a 0 _ eσ _ theta_upper0_ne_e134,
      sweepProf_update thetaCollapse5 a 0 _ (by decide : (2 : Fin 5) ≠ 0), update_self]
  have hprof1 (t : K) (ht : ∀ k : Fin 5, eval (d t ∘ thetaCollapse5) (lowerA4 (polyFn P) k) ≠ 0) :
      collapseUpperProf P thetaCollapse5 (d t) 1 =
        update p1' s1 (lowerZ P thetaCollapse5 (d t) 2) := by
    rw [collapseUpperProf_eq_sweepProf, hZfun t ht, hp1', hp1, collapseUpperProf_eq_sweepProf]
    dsimp only [d]
    rw [sweepProf_update_data_of_not_up thetaCollapse5 a₁ 1 _ eτ t
        (theta_upper_ne_e34 1 (by decide)),
      ha₁, sweepProf_update_data_of_up thetaCollapse5 a 1 _ eσ _ uσ weight_insertNth_one_w23
        theta_upper1_e134_iff,
      sweepProf_update thetaCollapse5 a 1 _ (by decide : (2 : Fin 5) ≠ 1),
      update_comm w23_ne_upSlot_one_two, update_self]
  -- the polynomial in the common value `Y` of the two slots of `Z₂`
  have eA0 := eval_update_of_degreeOf_le_one (hAdeg s0) p0
  have eB0 := eval_update_of_degreeOf_le_one (hBdeg s0) p0
  have eA1 := eval_update_of_degreeOf_le_one (hAdeg s1) p1'
  have eB1 := eval_update_of_degreeOf_le_one (hBdeg s1) p1'
  let Q : Polynomial K :=
    (Polynomial.C (MvPolynomial.eval (update p0 s0 0) (topASub P)) +
        Polynomial.C (MvPolynomial.eval p0 (pderiv s0 (topASub P))) * Polynomial.X) *
      (Polynomial.C (MvPolynomial.eval (update p1' s1 0) (topBSub P)) +
        Polynomial.C (MvPolynomial.eval p1' (pderiv s1 (topBSub P))) * Polynomial.X) -
    (Polynomial.C (MvPolynomial.eval (update p0 s0 0) (topBSub P)) +
        Polynomial.C (MvPolynomial.eval p0 (pderiv s0 (topBSub P))) * Polynomial.X) *
      (Polynomial.C (MvPolynomial.eval (update p1' s1 0) (topASub P)) +
        Polynomial.C (MvPolynomial.eval p1' (pderiv s1 (topASub P))) * Polynomial.X)
  have hQ (Y : K) : Q.eval Y =
      eval (update p0 s0 Y) (topASub P) * eval (update p1' s1 Y) (topBSub P) -
        eval (update p0 s0 Y) (topBSub P) * eval (update p1' s1 Y) (topASub P) := by
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [eA0 Y, eB0 Y, eA1 Y, eB1 Y]; ring
  have hbad := finite_bad_update (P := P) thetaCollapse5 a₁ eτ hlow1
  have hgood_inf : ({t : K | ∃ k : Fin 5,
      eval (update a₁ eτ t ∘ thetaCollapse5) (lowerA4 (polyFn P) k) = 0}ᶜ).Infinite :=
    hbad.infinite_compl
  have hgood (t : K) (ht : t ∈ ({t : K | ∃ k : Fin 5,
      eval (update a₁ eτ t ∘ thetaCollapse5) (lowerA4 (polyFn P) k) = 0}ᶜ)) (k : Fin 5) :
      eval (d t ∘ thetaCollapse5) (lowerA4 (polyFn P) k) ≠ 0 := fun h0 ↦ ht ⟨k, h0⟩
  have hinj : Set.InjOn (fun t : K ↦ lowerZ P thetaCollapse5 (d t) 2) ({t : K | ∃ k : Fin 5,
      eval (update a₁ eτ t ∘ thetaCollapse5) (lowerA4 (polyFn P) k) = 0}ᶜ) := by
    intro t ht t' ht' heq
    exact lowerZ_update_inj hMA thetaCollapse5 a₁ 2 eτ uσ (theta_lower_e34_iff 2 (by decide)) hW2a
      (hgood t ht 2) (hgood t' ht' 2) heq
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q
      ((hgood_inf.image hinj).mono fun Y hY ↦ ?_)
    obtain ⟨t, ht, rfl⟩ := hY
    show Q.eval _ = 0
    rw [hQ, ← hprof0 t (hgood t ht), ← hprof1 t (hgood t ht)]
    exact sub_eq_zero.mpr (cross_at h thetaCollapse5 0 1 (d t) (hgood t ht))
  -- evaluate at the value of `Z₂` at `a`
  have hp0s : p0 s0 = lowerZ P thetaCollapse5 a 2 := by
    rw [hp0, collapseUpperProf_eq_sweepProf]
    exact sweepProf_upSlot thetaCollapse5 a (by decide) _
  have hp1s : p1' s1 = lowerZ P thetaCollapse5 a 2 := by
    rw [hp1', update_of_ne (Ne.symm w23_ne_upSlot_one_two), hp1, collapseUpperProf_eq_sweepProf]
    exact sweepProf_upSlot thetaCollapse5 a (by decide) _
  have h0e : update p0 s0 (lowerZ P thetaCollapse5 a 2) = p0 := by rw [← hp0s, update_eq_self]
  have h1e : update p1' s1 (lowerZ P thetaCollapse5 a 2) = p1' := by
    rw [← hp1s, update_eq_self]
  have hY := hQ (lowerZ P thetaCollapse5 a 2)
  rw [hQ0, Polynomial.eval_zero, h0e, h1e] at hY
  have hca := cross_at h thetaCollapse5 0 1 a hlow
  rw [← hp0, ← hp1] at hca
  -- `(A, B)` at `p1` and at `p1'` are both proportional to `(A, B)` at `p0`
  have hpar : eval p1 (topASub P) * eval p1' (topBSub P) =
      eval p1 (topBSub P) * eval p1' (topASub P) := by
    rcases hAB0 with hA0 | hB0
    · refine mul_left_cancel₀ hA0 ?_
      linear_combination -eval p1 (topASub P) * hY - eval p1' (topASub P) * hca
    · refine mul_left_cancel₀ hB0 ?_
      linear_combination -eval p1' (topBSub P) * hca - eval p1 (topBSub P) * hY
  have hp1u : p1 uσ = a eσ := by
    rw [hp1]; unfold collapseUpperProf
    rw [dif_pos weight_insertNth_one_w23,
      (theta_upper1_e134_iff uσ weight_insertNth_one_w23).mpr rfl]
  have fA := eval_update_of_degreeOf_le_one (hAdeg uσ) p1 (a eσ + 1)
  have fB := eval_update_of_degreeOf_le_one (hBdeg uσ) p1 (a eσ + 1)
  have gA := eval_update_of_degreeOf_le_one (hAdeg uσ) p1 (p1 uσ)
  have gB := eval_update_of_degreeOf_le_one (hBdeg uσ) p1 (p1 uσ)
  rw [update_eq_self, hp1u] at gA gB
  rw [wronskianSub, map_sub, map_mul, map_mul]
  rw [hp1', fA, fB] at hpar
  linear_combination -hpar - eval p1 (topASub P) * gB + eval p1 (topBSub P) * gA

/-! ## 8. `y₀` is dead on `T₀` -/

/-- **No candidate has `y₀` alive and `u₀, y₁, w₂₃` dead on `T₀`.** -/
theorem false_of_tripleAlive_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : TripleAlive P (w3Sub 0)) (hu0 : TripleDead P (w1Sub 0))
    (hy1 : TripleDead P (w3Sub 1)) (hw23 : TripleDead P (w2Sub 2 3 (by decide))) : False := by
  have hy0P := pairAlive_of_tripleAlive hy0
  have hy1P := pairAlive_y1_of_pairAlive_y0 h hy0P
  have hu1P := pairAlive_u1_of_theta h hy0 hu0 hy1P
  have hy2P := pairAlive_y2_of_pairAlive_y0_u1 h hy0P hu1P
  exact false_of_pairDead_w23 h hy0P hy2P (pairDead_w23_of_theta h hy0 hy1 hw23 hy1P)

/-- **In Regime `I₁` the slot `y₀` is dead on `T₀`.** -/
theorem tripleDead_y0_of_inRegimeI1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) : TripleDead P (w3Sub 0) := by
  by_contra hy0
  have hy0' : TripleAlive P (w3Sub 0) := hy0
  have hw23 : TripleDead P (w2Sub 2 3 (by decide)) := by
    by_contra hne; exact not_inRegimeI1_of_alive_w23 h hne hI1
  have hy1 : TripleDead P (w3Sub 1) := by
    by_contra hne; exact not_inRegimeI1_of_alive_y0_y1 h hy0' hne hI1
  exact false_of_tripleAlive_y0 h hy0' (tripleDead_u0_of_inRegimeI1 h.multiAffine hI1) hy1 hw23

/-- The residual dead patterns: `w₁₂, w₂₃, y₀` are dead on `T₀`, and the alive slots lie in
`{w₁₃, y₂}` or in `{b, w₀₁, w₀₂, w₀₃, y₁, y₂, y₃}`. -/
def RegimeI1CruxY0Dead (P : MvPolynomial (Vertex 4) K) : Prop :=
  TripleDead P (w2Sub 1 2 (by decide)) ∧ TripleDead P (w2Sub 2 3 (by decide)) ∧
  TripleDead P (w3Sub 0) ∧
  ((TripleDead P bSub ∧ TripleDead P (w2Sub 0 1 (by decide)) ∧
      TripleDead P (w2Sub 0 2 (by decide)) ∧ TripleDead P (w2Sub 0 3 (by decide)) ∧
      TripleDead P (w3Sub 1) ∧ TripleDead P (w3Sub 3)) ∨
    TripleDead P (w2Sub 1 3 (by decide)))

/-- **Open statement.** No `AllDegCandidate` in Regime `I₁` satisfies `RegimeI1CruxY0Dead`. -/
def HypRegimeI1CruxY0Dead (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → InRegimeI1 P → RegimeI1CruxY0Dead P → False

/-- Every `AllDegCandidate` in Regime `I₁` has the residual dead pattern. -/
theorem regimeI1CruxY0Dead_of_inRegimeI1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) : RegimeI1CruxY0Dead P := by
  have hy0 := tripleDead_y0_of_inRegimeI1 h hI1
  obtain ⟨d12, d23, hres⟩ := regimeI1ResidualDead_of_inRegimeI1 h hI1
  refine ⟨d12, d23, hy0, ?_⟩
  rcases hres with ⟨db, d01, d02, d03, dy1, dy3⟩ | ⟨d13, -, -, -⟩ | ⟨d13, -⟩
  · exact Or.inl ⟨db, d01, d02, d03, dy1, dy3⟩
  · exact Or.inr d13
  · exact Or.inr d13

theorem gapRegimeI1_of_hypRegimeI1CruxY0Dead [Infinite K] (H : HypRegimeI1CruxY0Dead K) :
    GapRegimeI1 K :=
  fun P h hI1 ↦ H P h hI1 (regimeI1CruxY0Dead_of_inRegimeI1 h hI1)

theorem gapRegimeI1_iff_hypRegimeI1CruxY0Dead [Infinite K] :
    GapRegimeI1 K ↔ HypRegimeI1CruxY0Dead K :=
  ⟨fun g P h hI1 _ ↦ g P h hI1, gapRegimeI1_of_hypRegimeI1CruxY0Dead⟩

end RegimeI1CruxY0

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
