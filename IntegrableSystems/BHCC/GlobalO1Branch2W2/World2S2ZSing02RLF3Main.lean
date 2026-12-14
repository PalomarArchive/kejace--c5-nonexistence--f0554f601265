/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLMain
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZRegRLMultiSplit

/-!
# Sing cell `{0,2}`: Theorem RL with the shared slots `w01, l2, l3` and Lemma U
(`World2S2ZSing02RLF3Main`)

The bridge from `RegCascade.rl_multi_split_false` (`World2S2ZRegRLMultiSplit`) to the Sing data,
for the scenario table of the leaf `F3` (`docs/conjectures/o1-sing02-close.md`, section 12.1):
onto target faces `0`, `2`; the faces `1`, `3`, `4`.

* `regF_shareSig`: the slots `w01`, `l2`, `l3` (rows `10, 13, 14`) are shared exactly by the
  upper faces `0, 1, 2`: the upper vertex `insertNth i true u` is the same vertex for `i < 3`.
* `sing_false_of_rl_F3` (**Theorem RL with several shared slots and Lemma U for the Sing cell**):
  at a nondegenerate point whose first-order maps are `tauMat (fun _ ↦ ν)`, with dual
  certificates for the four closures (sources `{0,2,3}`: a line; `{0,2,4}`: a line; `{0,1,2}`:
  `span (e*_Sig)`; `{0,2}`: `span (e*_Sig, λ)`), the column identities
  `λ ∘ J₂ = λ ∘ J₀ + κ e*_l2 ∘ J₀` (`κ ≠ 0`) and the test CII on face `3`: `False`.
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

/-! ### The shared slots `w01`, `l2`, `l3` -/

private theorem insertNth_sig012 :
    ∀ i : Fin 5, i.val < 3 → ∀ r : Fin 15, (r = 10 ∨ r = 13 ∨ r = 14) →
      (Fin.insertNth i true (v4Low r) : Vertex 5) = Fin.insertNth 0 true (v4Low r) := by decide

theorem regUpSer_shareSig (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) {i : Fin 5}
    (hi : i.val < 3) {r : Fin 15} (hr : r = 10 ∨ r = 13 ∨ r = 14) :
    regUpSer Q b i (v4Low r) = regUpSer Q b 0 (v4Low r) := by
  simp only [regUpSer, insertNth_sig012 i hi r hr]

theorem regF_shareSig (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (U : Vertex 4 → K)
    {i j : Fin 5} (hi : i.val < 3) (hj : j.val < 3) {r : Fin 15}
    (hr : r ∈ ({10, 13, 14} : Finset (Fin 15))) : regF Q b U i r = regF Q b U j r := by
  have hr' : r = 10 ∨ r = 13 ∨ r = 14 := by simpa using hr
  rw [regF, regF, regUpSer_shareSig Q b hi hr', regUpSer_shareSig Q b hj hr']

private theorem dot_single' (k : Fin 15) (w : Fin 15 → K) :
    ∑ r : Fin 15, (Pi.single k 1 : Fin 15 → K) r * w r = w k := by
  simp [Pi.single_apply]

variable [CharZero K] [IsAlgClosed K]

/-- **Theorem RL with the shared slots `w01, l2, l3` and Lemma U at a nondegenerate Sing point**
(the scenario table of the leaf `F3`, `docs/conjectures/o1-sing02-close.md`, section 12.1).
Onto target faces `0`, `2`. If face `3` is usable the closure with sources `{0,2,3}` lies on the
line of `λ_R3` (Theorem R), and likewise for face `4`. Otherwise, with face `1` usable, the
closure with sources `{0,1,2}` is `span (e*_Sig)`; with face `1` unusable, the closure with sources
`{0,2}` is `span (e*_Sig, λ)` and face `2` acts on `λ` by `λ ↦ λ + κ e*_l2` (Lemma U). In both RL
scenarios face `3` is unusable and passes the test CII. Then the point does not exist. -/
theorem sing_false_of_rl_F3 {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (hon0 : S03Onto ν 0) (hon2 : S03Onto ν 2) (lamR3 : Fin 15 → K)
    (hclosR3 : ∀ W : Set (Fin 15 → K), RLDualInv {0, 2} {0, 2, 3} ν W →
      ∀ U ∈ W, ∃ t : K, U = t • lamR3) (lamR4 : Fin 15 → K)
    (hclosR4 : ∀ W : Set (Fin 15 → K), RLDualInv {0, 2} {0, 2, 4} ν W →
      ∀ U ∈ W, ∃ t : K, U = t • lamR4)
    (hclosS1 : ∀ W : Set (Fin 15 → K), RLDualInv {0, 2} {0, 1, 2} ν W →
      ∀ U ∈ W, ∃ t1 t2 t3 : K, U = t1 • (Pi.single 10 1 : Fin 15 → K) +
        t2 • (Pi.single 13 1 : Fin 15 → K) + t3 • (Pi.single 14 1 : Fin 15 → K))
    (lam : Fin 15 → K)
    (hclosS0 : ∀ W : Set (Fin 15 → K), RLDualInv {0, 2} {0, 2} ν W →
      ∀ U ∈ W, ∃ t1 t2 t3 t4 : K, U = t1 • (Pi.single 10 1 : Fin 15 → K) +
        t2 • (Pi.single 13 1 : Fin 15 → K) + t3 • (Pi.single 14 1 : Fin 15 → K) + t4 • lam)
    (hlam : lam 10 = 0 ∧ lam 13 = 0 ∧ lam 14 = 0) {v0 : Fin 15} (hv0 : lam v0 ≠ 0) {κ : K}
    (hκ : κ ≠ 0)
    (hun : ∀ col : Fin 26, s03Col lam ν 2 col =
      s03Col lam ν 0 col + κ * s03Col (Pi.single 13 1 : Fin 15 → K) ν 0 col)
    (SpC : Finset (Fin 15)) (hSpC : ∀ u ∈ ({10, 13, 14} : Finset (Fin 15)), u ∉ SpC)
    (hcII : ∀ U : Fin 15 → K, (∀ col : Fin 26, s03Col U ν 3 col = 0) →
      (∀ v ∈ SpC, U v = 0) → U = 0) : False := by
  classical
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcr⟩ := sing_reg_setup h hαx hAx
  set b := layB (x 0) (x 1) (x 2) (x 3) with hb
  have hclT : ∀ (Src : Finset (Fin 5)) (SrcS : Set (Fin 5)), (∀ j ∈ Src, j ∈ SrcS) →
      ∀ T : Submodule K (Fin 15 → K),
      (∀ i ∈ ({0, 2} : Set (Fin 5)), ∀ j ∈ SrcS, ∀ n : Vertex 5 → K,
        RegCascade.act (regM Q b j) n ∈ T → RegCascade.act (regM Q b i) n ∈ T) →
      ∃ W : Set (Fin 15 → K), RLDualInv {0, 2} Src ν W ∧
        ∀ e : Fin 15 → K, (∀ U ∈ W, ∑ r : Fin 15, U r * e r = 0) → e ∈ T := by
    intro Src SrcS hS T hT
    obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG {0, 2} Src T fun i hi j hj n hn ↦
      hT i (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp) j (hS j hj) n hn
    exact ⟨W, hW1, hW2⟩
  have hsig : ∀ u ∈ ({10, 13, 14} : Finset (Fin 15)), u = 10 ∨ u = 13 ∨ u = 14 := by
    intro u hu
    simpa using hu
  refine RegCascade.rl_multi_split_false (regF Q b (layU Q (x 0) (x 1) (x 2) (x 3))) hF0
    (regM Q b) hF1 hcop hA0 hB0 hcr 0 1 2 3 4 ?_ lamR3 ?_ lamR4 ?_ {10, 13, 14} (s := 14)
    (by decide) ?_ ?_ lam ?_ ?_ hv0 (l := 13) (by decide) hκ ?_ ?_
  · rintro i (rfl | rfl)
    exacts [regM_onto hG hon0, regM_onto hG hon2]
  · intro T hT e he
    obtain ⟨W, hW1, hW2⟩ := hclT {0, 2, 3} _ (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp) T hT
    refine hW2 e fun U hU ↦ ?_
    obtain ⟨t, rfl⟩ := hclosR3 W hW1 U hU
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]
  · intro T hT e he
    obtain ⟨W, hW1, hW2⟩ := hclT {0, 2, 4} _ (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp) T hT
    refine hW2 e fun U hU ↦ ?_
    obtain ⟨t, rfl⟩ := hclosR4 W hW1 U hU
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]
  · intro i hi j hj v hv
    have hi' : i.val < 3 := by
      rcases hi with rfl | rfl | rfl <;> decide
    have hj' : j.val < 3 := by
      rcases hj with rfl | rfl | rfl <;> decide
    exact regF_shareSig Q b _ hi' hj' hv
  · intro T hT e he
    obtain ⟨W, hW1, hW2⟩ := hclT {0, 1, 2} _ (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp) T hT
    refine hW2 e fun U hU ↦ ?_
    obtain ⟨t1, t2, t3, rfl⟩ := hclosS1 W hW1 U hU
    have h10 := he.1 10 (by decide)
    have h13 := he.1 13 (by decide)
    have h14 := he.1 14 (by decide)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, dot_single', h10, h13, h14, mul_zero, add_zero]
  · intro T hT e he
    obtain ⟨W, hW1, hW2⟩ := hclT {0, 2} _ (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp) T hT
    refine hW2 e fun U hU ↦ ?_
    obtain ⟨t1, t2, t3, t4, rfl⟩ := hclosS0 W hW1 U hU
    have h10 := he.1 10 (by decide)
    have h13 := he.1 13 (by decide)
    have h14 := he.1 14 (by decide)
    have hl := he.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, dot_single', h10, h13, h14, hl, mul_zero, add_zero]
  · intro u hu
    rcases hsig u hu with rfl | rfl | rfl
    exacts [hlam.1, hlam.2.1, hlam.2.2]
  · intro n
    rw [act_regM, act_regM, hG, hG]
    set xx := restrictV5 n
    rw [← s03Pair_eq_dot, ← s03Pair_eq_dot]
    have h13 : (tauMat (fun _ ↦ ν) 0 *ᵥ xx) 13 = s03Pair (Pi.single 13 1 : Fin 15 → K) ν 0 xx := by
      rw [s03Pair_eq_dot, dot_single']
    rw [h13]
    simp only [s03Pair, hun, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  · intro y
    obtain ⟨n, hn⟩ := rl_c3_of_dual hG SpC hcII y
    exact ⟨n, fun u hu ↦ (hn u (hSpC u hu)).symm⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
