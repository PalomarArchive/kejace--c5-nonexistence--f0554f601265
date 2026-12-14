/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLF3Main
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02F1Cert
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSheet

/-!
# Sing cell `{0,2}`: the leaf `F1` with `a0 ≠ 0` by the sheet theorem (`World2S2ZSing02F1Main`)

On the leaf `F1` (`c = 0`, `a = a0 e_{w23} + a1 e_{w13}`, `docs/conjectures/o1-sing02-close.md`,
sections 19-20) with `a0 ≠ 0`:
* faces `0` and `1` are onto and share the slots `Σ₀ = {s0, w03, w02, w01, l1, l2, l3}` exactly
  (`regF_shareSig01`) and the form `λ = g2 e*_{w13} - e*_{l0}` to first order (`rlF1_lamEq`);
* `N = ker e*_Σ₀ ∩ ker λ` lies in `J₁ (ker J₀)` (`rlF1_ker*`);
* `im J₃ + N` is everything (`rlF1_J3`).
If face `3` is usable, Theorem R with sources `{0, 1, 3}` applies (`rlF1_closR3`). Otherwise the sheet
theorem (`RegCascade.sheet_theorem_of_order`) makes the lowest form invariant along `N`; it vanishes on
`im J₃`, so it is zero. Either way the point does not exist (`rl02_F1_pt`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function IntegrableSystems.Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.RegCascade (Ser linForm sigLamSub)

variable {K : Type*} [Field K]

/-! ### The slots shared by faces `0` and `1` -/

/-- The shared slots `Σ₀ = {s0, w03, w02, w01, l1, l2, l3}` of faces `0` and `1`. -/
def rlF1Sig : Finset (Fin 15) := {1, 8, 9, 10, 12, 13, 14}

private theorem insertNth_sig01 :
    ∀ r : Fin 15, r ∈ rlF1Sig →
      (Fin.insertNth 1 true (v4Low r) : Vertex 5) = Fin.insertNth 0 true (v4Low r) := by decide

theorem regF_shareSig01 (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (U : Vertex 4 → K)
    {r : Fin 15} (hr : r ∈ rlF1Sig) : regF Q b U 1 r = regF Q b U 0 r := by
  simp only [regF, regUpSer, insertNth_sig01 r hr]

/-- Membership in `N = ker e*_Σ₀ ∩ ker λ`. -/
theorem mem_rlF1N {g2 : K} {e : Fin 15 → K} :
    e ∈ sigLamSub rlF1Sig (rlF1Lam g2) ↔
      (e 1 = 0 ∧ e 8 = 0 ∧ e 9 = 0 ∧ e 10 = 0 ∧ e 12 = 0 ∧ e 13 = 0 ∧ e 14 = 0) ∧
        g2 * e 6 = e 11 := by
  rw [RegCascade.mem_sigLamSub]
  have hsum : ∑ v, rlF1Lam g2 v * e v = g2 * e 6 - e 11 := by
    simp [Fin.sum_univ_succ, rlF1Lam]
    ring
  rw [hsum, sub_eq_zero]
  simp only [rlF1Sig, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

private theorem dot_single_l (k : Fin 15) (w : Fin 15 → K) :
    ∑ r : Fin 15, (Pi.single k 1 : Fin 15 → K) r * w r = w k := by
  simp [Pi.single_apply]

private theorem dot_single_r (k : Fin 15) (w : Fin 15 → K) :
    ∑ r : Fin 15, w r * (Pi.single k 1 : Fin 15 → K) r = w k := by
  simp [Pi.single_apply]

/-- A vector is determined by its pairings. -/
private theorem vec_of_pair {ν : Fin 15 → K} {i : Fin 5} {x : Fin 26 → K} {y : Fin 15 → K}
    (h : ∀ U : Fin 15 → K, s03Pair U ν i x = ∑ r, U r * y r) : tauMat (fun _ ↦ ν) i *ᵥ x = y := by
  funext r
  have h1 := h (Pi.single r 1)
  rwa [s03Pair_eq_dot, dot_single_l, dot_single_l] at h1

variable [CharZero K]

private theorem ker_pair {a0 a1 g0 g2 : K} {x : Fin 26 → K} {y : Fin 15 → K}
    (h : ∀ U : Fin 15 → K, s03Pair U (rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 0 x = 0 ∧
      s03Pair U (rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 1 x = ∑ r, U r * y r) :
    tauMat (fun _ ↦ rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 0 *ᵥ x = 0 ∧
      tauMat (fun _ ↦ rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 1 *ᵥ x = y :=
  ⟨vec_of_pair fun U ↦ by rw [(h U).1]; simp, vec_of_pair fun U ↦ (h U).2⟩

/-- `N ⊆ J₁ (ker J₀)` on the vectors of `Fin 26`. -/
theorem rlF1_ker_all (a0 a1 g0 g2 : K) (ha0 : a0 ≠ 0) (hg0 : g0 ≠ 0) {e : Fin 15 → K}
    (he : e ∈ sigLamSub rlF1Sig (rlF1Lam g2)) :
    ∃ x : Fin 26 → K, tauMat (fun _ ↦ rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 0 *ᵥ x = 0 ∧
      tauMat (fun _ ↦ rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 1 *ᵥ x = e := by
  obtain ⟨⟨h1, h8, h9, h10, h12, h13, h14⟩, h11⟩ := mem_rlF1N.mp he
  have k : ∀ (v : Fin 15) (X : Fin 26 → K), (∀ U : Fin 15 → K,
      s03Pair U (rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 0 X = 0 ∧
        s03Pair U (rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 1 X = U v) →
      tauMat (fun _ ↦ rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 0 *ᵥ X = 0 ∧
        tauMat (fun _ ↦ rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 1 *ᵥ X = Pi.single v 1 :=
    fun v X hX ↦ ker_pair fun U ↦ by rw [dot_single_r]; exact hX U
  obtain ⟨k00, k01⟩ := k 0 _ (rlF1_ker0 a0 a1 g0 g2 ha0 hg0)
  obtain ⟨k20, k21⟩ := k 2 _ (rlF1_ker2 a0 a1 g0 g2 ha0 hg0)
  obtain ⟨k30, k31⟩ := k 3 _ (rlF1_ker3 a0 a1 g0 g2 ha0 hg0)
  obtain ⟨k40, k41⟩ := k 4 _ (rlF1_ker4 a0 a1 g0 g2 ha0 hg0)
  obtain ⟨k50, k51⟩ := k 5 _ (rlF1_ker5 a0 a1 g0 g2 ha0 hg0)
  obtain ⟨k70, k71⟩ := k 7 _ (rlF1_ker7 a0 a1 g0 g2 ha0 hg0)
  obtain ⟨k60, k61⟩ := ker_pair (y := Pi.single 6 1 + g2 • Pi.single 11 1) fun U ↦ by
    have h := rlF1_ker6 a0 a1 g0 g2 ha0 hg0 U
    refine ⟨h.1, ?_⟩
    rw [h.2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      dot_single_r]
    simp [Pi.single_apply, mul_comm]
  refine ⟨e 0 • rlF1X0 a0 a1 g0 g2 + e 2 • rlF1X2 a0 a1 g0 g2 + e 3 • rlF1X3 a0 a1 g0 g2 +
    e 4 • rlF1X4 a0 a1 g0 g2 + e 5 • rlF1X5 a0 a1 g0 g2 + e 7 • rlF1X7 a0 a1 g0 g2 +
    e 6 • rlF1X6 a0 a1 g0 g2, ?_, ?_⟩
  · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, k00, k20, k30, k40, k50, k60, k70,
      smul_zero, add_zero]
  · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, k01, k21, k31, k41, k51, k61, k71]
    funext r
    fin_cases r <;> simp [h1, h8, h9, h10, h12, h13, h14, ← h11, mul_comm]

/-- `im J₃ + N` is everything. -/
theorem rlF1_c3_all (a0 a1 g0 g2 : K) (ha0 : a0 ≠ 0) (hg0 : g0 ≠ 0) (hg2 : g2 ≠ 0)
    (y : Fin 15 → K) : ∃ x : Fin 26 → K,
      y - tauMat (fun _ ↦ rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 3 *ᵥ x ∈
        sigLamSub rlF1Sig (rlF1Lam g2) := by
  classical
  set N := sigLamSub rlF1Sig (rlF1Lam g2) with hN
  let E : Submodule K (Fin 15 → K) :=
    { carrier := {w | ∃ x : Fin 26 → K, w - tauMat (fun _ ↦ rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) 3 *ᵥ x ∈ N}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {w w'} ⟨x, hx⟩ ⟨x', hx'⟩ ↦ ⟨x + x', by
        rw [Matrix.mulVec_add, add_sub_add_comm]
        exact N.add_mem hx hx'⟩
      smul_mem' := fun c w ⟨x, hx⟩ ↦ ⟨c • x, by
        rw [Matrix.mulVec_smul, ← smul_sub]
        exact N.smul_mem c hx⟩ }
  have hNE : ∀ e ∈ N, e ∈ E := fun e he ↦ ⟨0, by simpa using he⟩
  have hy : y ∈ E := by
    by_contra hne
    obtain ⟨U, hU, hUy⟩ := s03_exists_covector hne
    apply hUy
    have hU0 : U = 0 := by
      refine rlF1_J3 a0 a1 g0 g2 ha0 hg0 hg2 U (fun col ↦ ?_) (fun v hv ↦ ?_) ?_
      · rw [s03Col_eq_dot_single]
        exact hU _ ⟨Pi.single col 1, by simp⟩
      · have h1 := hU (Pi.single v 1) (hNE _ (mem_rlF1N.mpr ?_))
        · rwa [dot_single_r] at h1
        · simp only [rlF1Free, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · have h1 := hU (Pi.single 6 1 + g2 • Pi.single 11 1) (hNE _ (mem_rlF1N.mpr ?_))
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
            dot_single_r, mul_left_comm _ g2, ← Finset.mul_sum] at h1
          exact h1
        · simp
    simp [hU0]
  exact hy

variable [IsAlgClosed K]

/-- **Leaf `F1` with `a0 ≠ 0`** for the explicit gradient: Theorem R if face `3` is usable, the sheet
theorem along `N = ker e*_Σ₀ ∩ ker λ` with the covering face `3` if not. -/
theorem rl02_F1_core {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    {a0 a1 g0 g2 : K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ rl02Nu 0 0 0 0 a0 a1 0 0 0 0 g0 g2) i *ᵥ restrictV5 η)
    (ha0 : a0 ≠ 0) (hg0 : g0 ≠ 0) (hg2 : g2 ≠ 0) : False := by
  classical
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcr⟩ := sing_reg_setup h hαx hAx
  refine RegCascade.sheet_split_false (regF Q (layB (x 0) (x 1) (x 2) (x 3))
      (layU Q (x 0) (x 1) (x 2) (x 3))) hF0 (regM Q (layB (x 0) (x 1) (x 2) (x 3))) hF1 hcop hA0 hB0
    hcr 0 1 3 (regM_onto hG (rlF1_onto0 a0 a1 g0 g2 ha0 hg0 hg2))
    (regM_onto hG (rlF1_onto1 a0 a1 g0 g2 ha0 hg0 hg2)) rlF1LamR3 ?_
    (sigLamSub rlF1Sig (rlF1Lam g2)) ?_ ?_ 14 (fun e he ↦ (mem_rlF1N.mp he).1.2.2.2.2.2.2) ?_
  · intro T hT e he
    obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG {0, 1} {0, 1, 3} T fun i hi j hj n hn ↦
      hT i (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp) j (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> simp) n hn
    refine hW2 e fun U hU ↦ ?_
    obtain ⟨t, rfl⟩ := rlF1_closR3 a0 a1 g0 g2 ha0 hg0 hg2 W hW1 U hU
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]
  · intro n
    refine ⟨fun u hu ↦ ?_, ?_⟩
    · rw [Pi.sub_apply, sub_eq_zero]
      exact RegCascade.act_eq_of_share (hF1 1) (hF1 0) (regF_shareSig01 Q _ _ hu) n
    · rw [act_regM, act_regM, hG, hG]
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [← s03Pair_eq_dot, ← s03Pair_eq_dot, sub_eq_zero]
      simp only [s03Pair, rlF1_lamEq]
  · intro e he
    obtain ⟨y, hy0, hy1⟩ := rlF1_ker_all a0 a1 g0 g2 ha0 hg0 he
    exact ⟨embedV5 y, by rw [regM_embedV5 hG, hy0], by rw [regM_embedV5 hG, hy1]⟩
  · intro y
    obtain ⟨z, hz⟩ := rlF1_c3_all a0 a1 g0 g2 ha0 hg0 hg2 y
    exact ⟨embedV5 z, by rwa [regM_embedV5 hG]⟩

/-- **Leaf `F1` with `a0 ≠ 0`**: no nondegenerate point of a Sing polynomial with `W₃` support
`{0,2}` has its gradient on `F1` with `a0 ≠ 0`. -/
theorem rl02_F1_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 2}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 2} x)
    (hF : S02F1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 2)
      (normA Q x 3) (normA Q x 4) (normA Q x 5))
    (ha0 : normA Q x 0 ≠ 0) : False := by
  obtain ⟨hG, hg0, hg2⟩ := rl02_hG h hT hx
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hF
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at hG
  exact rl02_F1_core h hx.1 hx.2.1 hG ha0 hg0 hg2

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
