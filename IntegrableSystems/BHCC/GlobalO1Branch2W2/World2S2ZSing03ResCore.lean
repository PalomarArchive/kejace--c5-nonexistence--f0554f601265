/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03ResPole
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RTotE47
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcFin10
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03PoleKill
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcBridge

/-!
# Sing cell `{0,3}`: the core `c = a = 0` at a generic point (`World2S2ZSing03ResCore`)

Section 12.4 of `docs/conjectures/o1-sing03-close.md` in Lean, for every `ρ = g3 / g0 ≠ 0` for which
the ten-slot structure statement `Cell03Exc.ExcFin10 ρ` holds (`excFin10` gives every `ρ ∉ {0, -1}`).

At a nondegenerate point of the core the first-order maps are the maps `loJ g0 g3` of the DPV cell
`{0,3}` (`s03_tauUp_eq_loJ_core`; the identification of the note's `J_i` with `tauUp`). The
structure statement `exc_vertex4` (with the cross identities of the faces `(0,4)` and `(0,3)`)
classifies the ratio of the leading forms as `c`, `c λ₁` or `1 / (c λ₁)` with
`λ₁ = g0 X_{l0} + g3 X_{l3} - g0 g3 X_{w12}`; this is the hypothesis `hcls` of the order induction
`sing_ratio_of_cls`. The class step `sing_pole_classes` then gives `Dr(z₀) = Dr(z₁)`,
`Dr(z₃) = Dr(z₄)`, and since `ν_{s1} = c1 = 0`, `s03_dr_eq_zero_of_classes` forces `Dr = 0`.

* `s03LamOne`, `linFormV_s03LamOne`: `λ₁` as a covector.
* `s03_tauUp_eq_loJ_core`: `tauUp = loJ g0 g3` for the gradient `(0, …, 0, g0, 0, 0, g3)`.
* `s03_core_pt`: the core at a point with `Dr ≠ 0` and some nonzero pole coefficient is impossible,
  given `ExcFin10 (g3 / g0)`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-- The form `λ₁ = g0 X_{l0} + g3 X_{l3} - g0 g3 X_{w12}` as a covector on the fifteen slots. -/
def s03LamOne (g0 g3 : K) : Fin 15 → K :=
  ![0, 0, 0, 0, 0, 0, 0, -(g0 * g3), 0, 0, 0, g0, 0, 0, g3]

private theorem v4Low_7_core : v4Low 7 = w2V 2 := by decide
private theorem v4Low_11_core : v4Low 11 = lagW3 0 := by decide
private theorem v4Low_12_core : v4Low 12 = lagW3 1 := by decide
private theorem v4Low_13_core : v4Low 13 = lagW3 2 := by decide
private theorem v4Low_14_core : v4Low 14 = lagW3 3 := by decide

/-- Evaluation of `linFormV` of an embedded covector. -/
theorem eval_linFormV_embedV4 (lam : Fin 15 → K) (w : Vertex 4 → K) :
    eval w (linFormV (embedV4 lam)) = ∑ s : Fin 15, lam s * w (v4Low s) := by
  classical
  rw [eval_linFormV]
  have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
    by_cases hvt : v = top4V
    · rw [hvt, show embedV4 lam top4V = 0 from embedV4_top _, zero_mul]
    · exfalso; apply hv; obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
      exact Finset.mem_image_of_mem v4Low (Finset.mem_univ s))]
  rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ v4Low_injective h)]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [embedV4_v4Low]

theorem linFormV_s03LamOne [CharZero K] (g0 g3 : K) :
    linFormV (embedV4 (s03LamOne g0 g3)) = Cell03LO04.lam1V g0 g3 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_linFormV_embedV4]
  simp [Fin.sum_univ_succ, s03LamOne, Cell03LO04.lam1V, v4Low_7_core, v4Low_11_core,
    v4Low_14_core]
  try ring

theorem s03LamOne_lagW3 (g0 g3 : K) :
    embedV4 (s03LamOne g0 g3) (lagW3 0) = g0 ∧ embedV4 (s03LamOne g0 g3) (lagW3 1) = 0 ∧
      embedV4 (s03LamOne g0 g3) (lagW3 2) = 0 ∧ embedV4 (s03LamOne g0 g3) (lagW3 3) = g3 := by
  rw [← v4Low_11_core, ← v4Low_12_core, ← v4Low_13_core, ← v4Low_14_core, embedV4_v4Low,
    embedV4_v4Low, embedV4_v4Low, embedV4_v4Low]
  simp [s03LamOne]

private theorem v4Low_lt11_weight : ∀ r : Fin 15, r.1 < 11 → Cube.weight (v4Low r) < 3 := by
  decide

private theorem v4Low_ge11 : ∀ r : Fin 15, ¬ r.1 < 11 →
    ∃ q : Fin 4, r = ⟨q.1 + 11, by omega⟩ ∧ v4Low r = lagW3 q := by decide

private theorem v5Init_tauLowCol_core : ∀ (i : Fin 5) (r : Fin 11),
    v5Init (tauLowCol i r) = Fin.insertNth i true (v4Low ⟨r.1, by omega⟩) := by decide

/-- **`tauUp = loJ` on the core**: for the gradient `(0, …, 0, g0, 0, 0, g3)` the first-order maps
are the maps `loJ g0 g3` of the DPV cell `{0, 3}`. -/
theorem s03_tauUp_eq_loJ_core {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K} {g0 g3 : K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) =
      tauMat (fun _ ↦ s03Nu 0 0 0 0 0 0 0 0 0 0 g0 g3) i *ᵥ restrictV5 η)
    (η : Vertex 5 → K) (i : Fin 5) : tauUp Q b η i = loJ g0 g3 i η := by
  classical
  funext v
  by_cases hvt : v = top4V
  · subst hvt; rw [tauUp_top, loJ_top]
  obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hvt
  have e := congrFun (hG η i) r
  simp only [restrictV4] at e
  rw [e]
  by_cases hr : r.1 < 11
  · have hrr : r = ⟨(⟨r.1, hr⟩ : Fin 11).1, by omega⟩ := rfl
    rw [hrr, tauMat_mulVec_lt11, loJ_of_weight_lt _ _ _ _ (v4Low_lt11_weight _ hr)]
    simp only [restrictV5]
    rw [v5Init_tauLowCol_core]
  · obtain ⟨q, rfl, hq⟩ := v4Low_ge11 r hr
    rw [tauMat_mulVec_w3, hq, loJ_lagW3]
    simp [Fin.sum_univ_succ, s03Nu, restrictV5, v5Init_tauW3Col, v4Low_11_core, v4Low_14_core]

set_option maxHeartbeats 800000 in
/-- **The core at a generic point.** At a nondegenerate point with `c = a = 0`, `Dr ≠ 0` and some
nonzero pole coefficient, `ExcFin10 (g3 / g0)` gives a contradiction. -/
theorem s03_core_pt [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hc : ∀ p, normC Q x p = 0) (ha : ∀ k, normA Q x k = 0)
    (hexc : Cell03Exc.ExcFin10 (normG Q x 3 / normG Q x 0))
    (hπ : ∃ v : Vertex 4, v ≠ bot4V ∧ v ≠ top4V ∧ s03Pi Q x v ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0) : False := by
  classical
  obtain ⟨hG, hg0, hg3⟩ := s03_E47_hG h hT hx hc (ha 0) (ha 2) (ha 3) (ha 5)
    (by rw [ha 4, ha 1, neg_zero])
  rw [ha 1, neg_zero] at hG
  set g0 := normG Q x 0
  set g3 := normG Q x 3
  have hJ := s03_tauUp_eq_loJ_core hG
  obtain ⟨hl0, hl1, hl2, hl3⟩ := s03LamOne_lagW3 g0 g3
  set lv : Vertex 4 → K := embedV4 (s03LamOne g0 g3) with hlv
  have hvinv (η : Vertex 5 → K) :
      ∑ w : Vertex 4, lv w * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η 4 w =
        ∑ w : Vertex 4, lv w * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η 0 w := by
    rw [← eval_linFormV, ← eval_linFormV, hlv, linFormV_s03LamOne, hJ, hJ]
    have e4 := eval_loJ_cell03Lam g0 g3 η (i := 4) (Or.inr rfl)
    have e0 := eval_loJ_cell03Lam g0 g3 η (i := 0) (Or.inl rfl)
    have hl : Cell03LO04.lam1V g0 g3 = cell03Lam g0 g3 := rfl
    rw [hl, e4, e0]
  have hcls : ∀ (H L : MvPolynomial (Vertex 4) K) (n a : ℕ), H.IsHomogeneous n →
      L.IsHomogeneous a → H ≠ 0 → L ≠ 0 → (∀ v, H.degreeOf v ≤ 1) → (∀ v, L.degreeOf v ≤ 1) →
      H.degreeOf top4V = 0 → L.degreeOf top4V = 0 →
      (∀ (i j : Fin 5) (η : Vertex 5 → K),
        eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) H *
            eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) L =
          eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) H *
            eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) L) →
      (∃ c : K, H = C c * L) ∨ (∃ c : K, c ≠ 0 ∧ H = C c * linFormV lv * L) ∨
        (∃ c : K, c ≠ 0 ∧ C c * L = linFormV lv * H) := by
    intro H L n a hH hL hH0 hL0 hHMA hLMA hHt hLt hpair
    have hLO4 : ∀ η : Vertex 5 → K, eval (loJ g0 g3 0 η) H * eval (loJ g0 g3 4 η) L =
        eval (loJ g0 g3 4 η) H * eval (loJ g0 g3 0 η) L := fun η ↦ by
      rw [← hJ, ← hJ]; exact hpair 0 4 η
    have hLO3 : ∀ η : Vertex 5 → K, eval (loJ g0 g3 0 η) H * eval (loJ g0 g3 3 η) L =
        eval (loJ g0 g3 3 η) H * eval (loJ g0 g3 0 η) L := fun η ↦ by
      rw [← hJ, ← hJ]; exact hpair 0 3 η
    rw [hlv, linFormV_s03LamOne]
    rcases Cell03Exc.exc_vertex4 hg0 hg3 hexc hH hL hH0 hL0 hHMA hLMA hHt hLt hLO4 hLO3 with
      h1 | ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl h1
    · refine Or.inr (Or.inl ⟨c, fun h0 ↦ hH0 ?_, hc⟩)
      rw [hc, h0, C_0, zero_mul, zero_mul]
    · refine Or.inr (Or.inr ⟨c, fun h0 ↦ ?_, hc⟩)
      rw [h0, C_0, zero_mul] at hc
      rcases mul_eq_zero.mp hc.symm with hl | hl
      · have e := congrArg (eval (Pi.single (lagW3 0) (1 : K))) hl
        simp [Cell03LO04.lam1V, Pi.single_apply, show lagW3 3 ≠ lagW3 0 by decide,
          show (w2V 2 : Vertex 4) ≠ lagW3 0 by decide] at e
        exact hg0 e
      · exact hH0 hl
  have hlv_top : lv top4V = 0 := embedV4_top _
  rcases sing_pole_classes h hx.1 hx.2.1 hG (s03Onto_face0 _ _ _ _ _ _ _ _ _ _ _ _ hg0)
      (s03Onto_face4 _ _ _ _ _ _ _ _ _ _ _ _ hg3) lv hlv_top hvinv (by rw [hl0]; exact hg0) hl1 hl2
      (by rw [hl3]; exact hg3) hcls hπ with hD | ⟨-, -, h01, h34⟩
  · exact hDr_ne hD
  · have hc1 : eval (splitProfX Q x) (pderiv (singV 1) Q) = 0 := by
      have e := hc 1
      simp only [normC, div_eq_zero_iff, neg_eq_zero] at e
      exact e.resolve_right hx.2.1
    exact hDr_ne (s03_dr_eq_zero_of_classes h hx.1 hx.2.1 hc1 h01 h34)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
