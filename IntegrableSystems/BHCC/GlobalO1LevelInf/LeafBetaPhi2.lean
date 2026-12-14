module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaLambdaPoint

/-!
# The placement `φ₂`: upper `1` is dead at `y₀` (O1 lane BETA)

`docs/conjectures/o1-level-inf-beta.md`, §7.3 and §7.8.

`φ₂` (`phi2Collapse5`): `a₁ = a₃ = a₄`, `a₁₃ = a₁₄ = a₃₄`. It is the conjugate of `φ₁` by the swap
`1 ↔ 2` of the directions (`swap12`). The swap maps lower `2` to lower `1` and upper `1` to upper `2`
with the same local coordinates (the lists `0, 1, 3, 4` and `0, 2, 3, 4` are both increasing), so

* `lowerZ_phi2_two`: the solve of lower `2` at the data `a` of `φ₂` is the solve of lower `1` at the
  data `a ∘ swap12` of `φ₁`;
* `phi2_prof1_eq`: the profile of upper `1` of `φ₂` at `a` is the profile of upper `2` of `φ₁` at
  `a ∘ swap12`, with other values at the solved slots.

With `stratum5c_phi1_upper2_zero_at` (the locus `Λ`):

* `stratum5c_phi2_upper1_dead_y0`: Stratum 5c with `y₀` alive on `S₁`. At generic data of `φ₂`,
  `W_{y₀}(P)` vanishes at the profile of upper `1` (the profile lies in
  `Λ'' = H₂₃ ∩ {y₁ = g(b, u₂, w₂₃)}`, where `y₀` is dead).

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

section LeafBetaPhi2

variable {K : Type*} [Field K]

/-! ## 1. The swap `1 ↔ 2` and the placement `φ₂` -/

theorem swap12_weight : ∀ w : InitialVertex 4,
    Cube.weight (fun k : Fin 5 ↦ w.1 (Equiv.swap (1 : Fin 5) 2 k)) < 4 := by decide

/-- The swap `1 ↔ 2` of the directions, on the vertices of the initial data. -/
def swap12 (w : InitialVertex 4) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ w.1 (Equiv.swap (1 : Fin 5) 2 k), swap12_weight w⟩

theorem swap12_swap12 : ∀ w : InitialVertex 4, swap12 (swap12 w) = w := by decide

theorem swap12_injective : Injective swap12 := fun w w' hww ↦ by
  rw [← swap12_swap12 w, hww, swap12_swap12]

/-- The placement `φ₂`: `a₁ = a₃ = a₄`, `a₁₃ = a₁₄ = a₃₄`. -/
def phi2Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  swap12 (phi1Collapse5 (swap12 w))

theorem swap12_lowerInitSub_two : ∀ u : NonTop4, swap12 (lowerInitSub 2 u) = lowerInitSub 1 u := by
  decide

theorem phi2_upper1_eq : ∀ (v : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4)
    (hw' : Cube.weight (Fin.insertNth (2 : Fin 5) true v.1) < 4),
    phi2Collapse5 ⟨Fin.insertNth (1 : Fin 5) true v.1, hw⟩ =
      swap12 (phi1Collapse5 ⟨Fin.insertNth (2 : Fin 5) true v.1, hw'⟩) := by decide

theorem weight_upper12_iff : ∀ v : NonTop4,
    Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 ↔
      Cube.weight (Fin.insertNth (2 : Fin 5) true v.1) < 4 := by decide

theorem missCoord_upper12 : ∀ v : NonTop4,
    ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
    missCoord (Fin.insertNth (1 : Fin 5) true v.1) =
      Equiv.swap (1 : Fin 5) 2 (missCoord (Fin.insertNth (2 : Fin 5) true v.1)) := by decide

theorem phi2_lower2_comp (a : InitialData 4 K) :
    (a ∘ phi2Collapse5) ∘ lowerInitSub 2 = ((a ∘ swap12) ∘ phi1Collapse5) ∘ lowerInitSub 1 := by
  funext u
  simp only [comp_apply, phi2Collapse5, swap12_lowerInitSub_two]

/-- The solve of lower `2` of `φ₂` at `a` is the solve of lower `1` of `φ₁` at `a ∘ swap12`. -/
theorem lowerZ_phi2_two [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (a : InitialData 4 K) :
    lowerZ P phi2Collapse5 a 2 = lowerZ P phi1Collapse5 (a ∘ swap12) 1 := by
  have hA : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) 2) =
      eval ((a ∘ swap12) ∘ phi1Collapse5) (lowerA4 (polyFn P) 1) := by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename, phi2_lower2_comp,
      lowerA4_eq_rename_topASub hMA, eval_rename]
  have hB : eval (a ∘ phi2Collapse5) (lowerB4 (polyFn P) 2) =
      eval ((a ∘ swap12) ∘ phi1Collapse5) (lowerB4 (polyFn P) 1) := by
    rw [lowerB4_eq_rename_topBSub hMA, eval_rename, phi2_lower2_comp,
      lowerB4_eq_rename_topBSub hMA, eval_rename]
  unfold lowerZ
  rw [hA, hB]

/-- The profile of upper `1` of `φ₂` at `a` is the profile of upper `2` of `φ₁` at `a ∘ swap12`. -/
theorem phi2_prof1_eq (P : MvPolynomial (Vertex 4) K) (a : InitialData 4 K) :
    collapseUpperProf P phi2Collapse5 a 1 =
      sweepProf phi1Collapse5 (a ∘ swap12) 2
        (fun m ↦ lowerZ P phi2Collapse5 a (Equiv.swap (1 : Fin 5) 2 m)) := by
  funext v
  rw [collapseUpperProf_eq_sweepProf]
  unfold sweepProf
  by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4
  · have hw' := (weight_upper12_iff v).mp hw
    rw [dif_pos hw, dif_pos hw', comp_apply, phi2_upper1_eq v hw hw']
  · have hw' : ¬ Cube.weight (Fin.insertNth (2 : Fin 5) true v.1) < 4 := fun h' ↦
      hw ((weight_upper12_iff v).mpr h')
    rw [dif_neg hw, dif_neg hw', missCoord_upper12 v hw]

/-! ## 2. `y₀` is dead at the profile of upper `1` of `φ₂` -/

theorem upSlot_two_zero : upSlot 2 0 = w3Sub 0 := by decide

/-- **Upper `1` of `φ₂` is dead at `y₀`.** Stratum 5c with `y₀` alive on `S₁`: at generic data of
`φ₂`, `W_{y₀}(P)` vanishes at the profile of upper `1`. -/
theorem stratum5c_phi2_upper1_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ ∀ a : InitialData 4 K, eval a G ≠ 0 →
      eval (collapseUpperProf P phi2Collapse5 a 1) (wronskianSub P (w3Sub 0)) = 0 := by
  classical
  obtain ⟨G₁, hG₁, H⟩ := stratum5c_phi1_upper2_zero_at h h5c hy0S
  have hMA := h.multiAffine
  refine ⟨rename swap12 G₁, (map_ne_zero_iff _ (rename_injective _ swap12_injective)).mpr hG₁,
    fun a ha ↦ ?_⟩
  rw [eval_rename] at ha
  set z : Fin 5 → K := fun m ↦ lowerZ P phi2Collapse5 a (Equiv.swap (1 : Fin 5) 2 m) with hz
  have hz1 : z 1 = lowerZ P phi1Collapse5 (a ∘ swap12) 1 := by
    rw [hz]
    show lowerZ P phi2Collapse5 a (Equiv.swap (1 : Fin 5) 2 1) = _
    rw [Equiv.swap_apply_left]
    exact lowerZ_phi2_two hMA a
  obtain ⟨hA0, hB0⟩ := H (a ∘ swap12) ha
    (update z 0 (lowerZ P phi1Collapse5 (a ∘ swap12) 0)) (by rw [update_self])
    (by rw [update_of_ne (by decide)]; exact hz1)
  rw [sweepProf_update phi1Collapse5 (a ∘ swap12) 2 z (by decide : (0 : Fin 5) ≠ 2),
    upSlot_two_zero] at hA0 hB0
  rw [phi2_prof1_eq]
  exact eval_wronskianSub_eq_zero_of_common_root hMA (w3Sub 0) _ _ hA0 hB0

end LeafBetaPhi2

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
