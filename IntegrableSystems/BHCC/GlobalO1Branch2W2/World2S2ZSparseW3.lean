module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseW3Alt

/-!
# World II, Subcase S2: Complete Unconditional Exclusion of All-`W₃` (`W₁ = 0`) Inside `Sing` (`World2S2ZSparseW3`)

Unconditionally eliminates **ALL** supports with `∀ q : Fin 4, g q ≠ 0` and `W₁ = 0` (arbitrary
`W₂` entries `a : Fin 6 → K`, BOTH `∑ q, g q ≠ 0` and `∑ q, g q = 0`) inside `Sing`
(`HypWorldIIS2FifthSingPerturbed K`), over any `[Field K] [CharZero K] [IsAlgClosed K]`
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `FlatBot` dependency!):

1. **`kerImgClosure_full_or_cov_or_wtLe2_of_w2_ne_zero`:**
   Extends `World2S2FlatBotRevS2AllW3Sub1a.kerImgClosure_full_or_uCov15_of_w2_ne_zero` to **ALL**
   `g : Fin 4 → K` with `∀ q, g q ≠ 0` (removing `g 0 + g 1 + g 2 + g 3 ≠ 0`!): when `a ≠ 0`,
   either `kerImgClosure Finset.univ Q b` is full 15D, contains `ker(v)` for a covector `v`
   agreeing with `uCov10 g` on `W₂ ∪ W₃` (hence nonzero on all 4 `lagW3 q` and satisfying
   `v · tauUp(embedEdge x) = uCov10 g · A10Mat g i x`), or (on the special locus
   `g = (g₀, -g₀, g₀, -g₀)`, `a = (0, a₁, a₂, 0, -a₁ - a₂, 0)`) contains all 11 weight-`≤ 2`
   coordinates (`bot4V`, `W₁`, `W₂`).
2. **`false_of_w3Only_of_sing`:**
   Unconditional `False` for pure `W₃`-only (`W₁ = 0, W₂ = 0`, `∀ q, g q ≠ 0`, BOTH `∑ g ≠ 0` and
   `∑ g = 0`), combining `multiaffine_gamma_semiInv_classify_all` (`World2S2ZSparseW3Alt`),
   `false_of_dr_sum_eq_of_three_w3_ne_zero` (`World2S2ZSparseBase`, for `P1Poly`), and the four
   unconditional `Dr` kills `false_of_dr_P2_uncond`, `false_of_dr_P2_P1_uncond`,
   `false_of_dr_P2Alt_uncond`, `false_of_dr_P2Alt_P1_uncond` (`World2S2ZSparseW3Alt`).
3. **`false_of_allW3_w1Zero_of_sing`:**
   Combines (1) + `false_of_invHyperplane_of_dr_w3_ge3` (`World2S2ZSparseBase`) + (2) to eliminate
   ALL 64 supports with `∀ q, g q ≠ 0` and `W₁ = 0` inside `Sing` unconditionally!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Closed Combinatorial Helpers & General Covector Hyperplane -/

private theorem w3SpillQ_eq_a_sw3 {a : Fin 6 → K} {u₅ : Vertex 5} (i : Fin 5) (q : Fin 4)
    (r₀ : Fin 6) (h : ∀ r : Fin 6, (Fin.insertNth (i.succAbove q) false (w2V r) : Vertex 5) = u₅ ↔ r = r₀) :
    w3SpillQ a u₅ i q = a r₀ := by
  unfold w3SpillQ
  rw [Finset.sum_eq_single r₀]
  · simp only [decide_eq_true_eq]; rw [ite_eq_left ((h r₀).mpr rfl)]
  · intro r _ hr; simp only [decide_eq_true_eq]; rw [ite_eq_right (fun heq ↦ hr ((h r).mp heq))]
  · intro hm; exact absurd (Finset.mem_univ r₀) hm

private theorem w3SpillQ_eq_zero_sw3 {a : Fin 6 → K} {u₅ : Vertex 5} (i : Fin 5) (q : Fin 4)
    (h : ∀ r : Fin 6, (Fin.insertNth (i.succAbove q) false (w2V r) : Vertex 5) ≠ u₅) :
    w3SpillQ a u₅ i q = 0 := by
  unfold w3SpillQ
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp only [decide_eq_true_eq]; rw [ite_eq_right (h r)]

private theorem w3Spill_eq_of_q_sw3 (a : Fin 6 → K) (u₅ : Vertex 5) (i : Fin 5) (c6 c7 c8 c9 : K)
    (h0 : w3SpillQ a u₅ i 0 = c6) (h1 : w3SpillQ a u₅ i 1 = c7)
    (h2 : w3SpillQ a u₅ i 2 = c8) (h3 : w3SpillQ a u₅ i 3 = c9) :
    w3Spill a u₅ i = ![0, 0, 0, 0, 0, 0, c6, c7, c8, c9] := by
  funext k; fin_cases k <;> simp [w3Spill, h0, h1, h2, h3]

private theorem v4_cases_ne_top_sw3 :
    ∀ v : Vertex 4, v ≠ top4V →
      v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) := by decide

private theorem v4_wt_le2_cases_sw3 :
    ∀ v : Vertex 4, v ≠ top4V → (∀ q : Fin 4, v ≠ lagW3 q) →
      v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ r : Fin 6, v = w2V r) := by decide

private theorem w2V_eq_w23V_sw3 : ∀ r : Fin 6, w2V r = w23V ⟨r.1, by omega⟩ := by decide

private theorem lagW3_eq_w23V_sw3 : ∀ q : Fin 4, lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := by decide

private theorem singV_not_w23_sw3 : ∀ (p : Fin 4) (k : Fin 10), singV p ≠ w23V k := by decide

private theorem bot4V_not_w23_sw3 : ∀ k : Fin 10, bot4V ≠ w23V k := by decide

private theorem top4V_not_w23_sw3 : ∀ k : Fin 10, top4V ≠ w23V k := by decide

private theorem top4V_wt_not_w23_sw3 : Cube.weight top4V ≠ 2 ∧ Cube.weight top4V ≠ 3 := by decide

private theorem bot4V_wt_not_w23_sw3 : Cube.weight bot4V ≠ 2 ∧ Cube.weight bot4V ≠ 3 := by decide

private theorem singV_wt_not_w23_sw3 :
    ∀ p : Fin 4, Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3 := by decide

private theorem wt_not_w23_of_ne_sw3 :
    ∀ v : Vertex 4, (∀ k : Fin 10, v ≠ w23V k) → Cube.weight v ≠ 2 ∧ Cube.weight v ≠ 3 := by decide

private theorem embed10_e10_eq_single_sw3 (k : Fin 10) :
    embed10 (e10 k : Fin 10 → K) = (Pi.single (w23V k) (1 : K) : Vertex 4 → K) := by
  unfold embed10
  rw [Finset.sum_eq_single k]
  · fin_cases k <;> simp [e10]
  · intro j _ hjk
    have h0 : (e10 k : Fin 10 → K) j = 0 := by
      fin_cases k <;> fin_cases j <;> first | exact absurd rfl hjk | rfl
    rw [h0, zero_smul]
  · intro h; exact absurd (Finset.mem_univ k) h

private theorem top4V_ne_singV_sw3 : ∀ p : Fin 4, top4V ≠ singV p := by decide

private theorem bot4V_ne_singV_sw3 : ∀ p : Fin 4, bot4V ≠ singV p := by decide

private theorem singV_inj_sw3 : Function.Injective singV := by decide

private theorem eq_top4V_of_wt4_sw3 : ∀ v : Vertex 4, Cube.weight v = 4 → v = top4V := by decide

private theorem wt_ins_false_top4V_sw3 :
    ∀ m : Fin 5, Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by decide

private theorem wt_ins_false_eq_sw3 :
    ∀ (m : Fin 5) (v : Vertex 4),
      Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by decide

private theorem wt_ins_true_eq_succ_sw3 :
    ∀ (i : Fin 5) (v : Vertex 4),
      Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by decide

private theorem exists_edgeV_of_wt3_sw3 :
    ∀ S : Vertex 5, Cube.weight S = 3 → ∃ s : Fin 10, S = edgeV s := by decide

private theorem wt_ins_true_w2V_lt4_sw3 :
    ∀ (m : Fin 5) (r : Fin 6),
      Cube.weight (Fin.insertNth m true (w2V r) : Vertex 5) < 4 := by decide

private theorem wt_ins_true_w2V_eq3_sw3 :
    ∀ (m : Fin 5) (r : Fin 6),
      Cube.weight (Fin.insertNth m true (w2V r) : Vertex 5) = 3 := by decide

private theorem singV_ne_lagW3_sw3 : ∀ (q r : Fin 4), singV q ≠ lagW3 r := by decide

private theorem bot4V_ne_lagW3_sw3 : ∀ r : Fin 4, bot4V ≠ lagW3 r := by decide

private theorem w23V_zero_ne_lagW3_sw3 : ∀ r : Fin 4, w23V 0 ≠ lagW3 r := by decide

private theorem eval_A10Poly_sw3 (g : Fin 4 → K) (i : Fin 5) (x : Fin 10 → K) (t : Fin 10) :
    eval x (A10Poly g i t) = A10Mat g i x t := by
  have h := eval_aeval_A10Poly g i (X t) x
  simpa only [aeval_X, eval_X] using h

private theorem botTopDisc_degreeOf_bot_top_sw3 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    (botTopDisc P).degreeOf bot4V = 0 ∧ (botTopDisc P).degreeOf top4V = 0 := by
  have h1 (u : Vertex 4) (h11 : (botTopC11 P).degreeOf u = 0)
      (h00 : (botTopC00 P).degreeOf u = 0) (h10 : (botTopC10 P).degreeOf u = 0)
      (h01 : (botTopC01 P).degreeOf u = 0) : (botTopDisc P).degreeOf u = 0 := by
    unfold botTopDisc
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le u _ _).trans (max_le ?_ ?_))
    · exact (degreeOf_mul_le u _ _).trans (by rw [h11, h00])
    · exact (degreeOf_mul_le u _ _).trans (by rw [h10, h01])
  have hpt : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hkt : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  constructor
  · refine h1 bot4V ?_ ?_ ?_ ?_
    · exact degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt top4V bot4V P).trans (hMA bot4V))
    · exact degreeOf_killVarBT_self bot4V _
    · exact degreeOf_pderiv_self_eq_zero_bt ((degreeOf_killVarBT_le top4V bot4V P).trans (hMA bot4V))
    · exact degreeOf_killVarBT_self bot4V _
  · refine h1 top4V ?_ ?_ ?_ ?_
    · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt bot4V top4V _).trans_eq hpt)
    · exact Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V _).trans_eq hkt)
    · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt bot4V top4V _).trans_eq hkt)
    · exact Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V _).trans_eq hpt)

def w23Idx : Vertex 4 → Option (Fin 10) := fun v ↦
  if v = w23V 0 then some 0
  else if v = w23V 1 then some 1
  else if v = w23V 2 then some 2
  else if v = w23V 3 then some 3
  else if v = w23V 4 then some 4
  else if v = w23V 5 then some 5
  else if v = w23V 6 then some 6
  else if v = w23V 7 then some 7
  else if v = w23V 8 then some 8
  else if v = w23V 9 then some 9
  else none

private theorem w23Idx_w23V : ∀ k : Fin 10, w23Idx (w23V k) = some k := by decide

private theorem w23Idx_none_iff :
    ∀ v : Vertex 4, w23Idx v = none ↔ (v = top4V ∨ v = bot4V ∨ ∃ p : Fin 4, v = singV p) := by
  decide

private theorem w23Idx_ne_none_exists :
    ∀ v : Vertex 4, w23Idx v ≠ none → ∃ k : Fin 10, v = w23V k := by decide

/-- General covector on `Vertex 4` vanishing at `bot4V, top4V`, taking values `d : Fin 4 → K` on
`singV p` and `uCov10 g k` on `w23V k`. -/
def w3Cov15 (g : Fin 4 → K) (d : Fin 4 → K) (v : Vertex 4) : K :=
  if v = singV 0 then d 0
  else if v = singV 1 then d 1
  else if v = singV 2 then d 2
  else if v = singV 3 then d 3
  else match w23Idx v with
    | some k => uCov10 g k
    | none => 0

private theorem w3Cov15_top (g d : Fin 4 → K) : w3Cov15 g d top4V = 0 := by
  unfold w3Cov15
  simp [top4V_ne_singV_sw3 0, top4V_ne_singV_sw3 1, top4V_ne_singV_sw3 2, top4V_ne_singV_sw3 3,
    (w23Idx_none_iff top4V).mpr (Or.inl rfl)]

private theorem w3Cov15_bot (g d : Fin 4 → K) : w3Cov15 g d bot4V = 0 := by
  unfold w3Cov15
  simp [bot4V_ne_singV_sw3 0, bot4V_ne_singV_sw3 1, bot4V_ne_singV_sw3 2, bot4V_ne_singV_sw3 3,
    (w23Idx_none_iff bot4V).mpr (Or.inr (Or.inl rfl))]

private theorem w3Cov15_singV (g d : Fin 4 → K) (p : Fin 4) : w3Cov15 g d (singV p) = d p := by
  fin_cases p <;> unfold w3Cov15 <;>
    simp [show singV 1 ≠ singV 0 by decide, show singV 2 ≠ singV 0 by decide,
      show singV 2 ≠ singV 1 by decide, show singV 3 ≠ singV 0 by decide,
      show singV 3 ≠ singV 1 by decide, show singV 3 ≠ singV 2 by decide]

private theorem w3Cov15_w23V (g d : Fin 4 → K) (k : Fin 10) :
    w3Cov15 g d (w23V k) = uCov10 g k := by
  unfold w3Cov15
  simp [Ne.symm (singV_not_w23_sw3 0 k), Ne.symm (singV_not_w23_sw3 1 k),
    Ne.symm (singV_not_w23_sw3 2 k), Ne.symm (singV_not_w23_sw3 3 k), w23Idx_w23V k]

private theorem w3Cov15_lagW3 (g d : Fin 4 → K) (q : Fin 4) :
    w3Cov15 g d (lagW3 q) = g q := by
  rw [lagW3_eq_w23V_sw3 q, w3Cov15_w23V]
  fin_cases q <;> rfl

private theorem sum_w3Cov15_eq (g d : Fin 4 → K) (e : Vertex 4 → K) :
    ∑ v : Vertex 4, w3Cov15 g d v * e v =
      (∑ p : Fin 4, d p * e (singV p)) + ∑ k : Fin 10, uCov10 g k * e (w23V k) := by
  have huniv : (Finset.univ : Finset (Vertex 4)) =
      Finset.univ.image singV ∪ (Finset.univ.image w23V ∪ {bot4V, top4V}) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, true_and, true_iff]
    by_cases hvt : v = top4V
    · exact Or.inr (Or.inr (Or.inr hvt))
    · rcases v4_cases_ne_top_sw3 v hvt with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
  have hdisj1 : Disjoint (Finset.univ.image singV) (Finset.univ.image w23V ∪ {bot4V, top4V}) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv1
    rcases Finset.mem_union.mp hv2 with hv2 | hv2
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hv2; exact singV_not_w23_sw3 p k hk.symm
    · rcases Finset.mem_insert.mp hv2 with h | h
      · exact bot4V_ne_singV_sw3 p h.symm
      · exact top4V_ne_singV_sw3 p (Finset.mem_singleton.mp h).symm
  have hdisj2 : Disjoint (Finset.univ.image w23V) ({bot4V, top4V} : Finset (Vertex 4)) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv1
    rcases Finset.mem_insert.mp hv2 with h | h
    · exact bot4V_not_w23_sw3 k h.symm
    · exact top4V_not_w23_sw3 k (Finset.mem_singleton.mp h).symm
  rw [huniv, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
    Finset.sum_image (fun p _ q _ h ↦ singV_inj_sw3 h),
    Finset.sum_image (fun k _ m _ h ↦ w23V_injective h),
    Finset.sum_pair (show bot4V ≠ top4V by decide),
    w3Cov15_bot, w3Cov15_top, zero_mul, zero_mul, add_zero, add_zero]
  simp only [w3Cov15_singV, w3Cov15_w23V]

private theorem decomp_ne_top_sw3 {e : Vertex 4 → K} (he_top : e top4V = 0) :
    e = e bot4V • Pi.single bot4V 1 +
      (∑ p : Fin 4, e (singV p) • Pi.single (singV p) 1) +
      embed10 (fun k ↦ e (w23V k)) := by
  funext v
  by_cases hvt : v = top4V
  · subst hvt
    simp [he_top, show top4V ≠ bot4V by decide, top4V_ne_singV_sw3,
      embed10_apply_of_not_w23 _ top4V_wt_not_w23_sw3]
  · rcases v4_cases_ne_top_sw3 v hvt with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
    · simp [bot4V_ne_singV_sw3, embed10_apply_of_not_w23 _ bot4V_wt_not_w23_sw3]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply,
        Ne.symm (bot4V_ne_singV_sw3 p), ↓reduceIte, mul_zero, zero_add,
        embed10_apply_of_not_w23 _ (singV_wt_not_w23_sw3 p), add_zero]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; rw [ite_eq_right (fun h ↦ hqp (singV_inj_sw3 h.symm)), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply,
        Ne.symm (bot4V_not_w23_sw3 k), ↓reduceIte, mul_zero, zero_add, embed10_apply_w23V]
      have h0 : ∑ p : Fin 4, e (singV p) * (if w23V k = singV p then (1 : K) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          rw [ite_eq_right (fun h ↦ singV_not_w23_sw3 p k h.symm), mul_zero]
      rw [h0, zero_add]

set_option maxHeartbeats 1200000 in
/-- **Sum-Free All-`W₃` (`a ≠ 0`) `kerImgClosure` Trichotomy:**
Removes `g 0 + g 1 + g 2 + g 3 ≠ 0` from `kerImgClosure_full_or_uCov15_of_w2_ne_zero`!
For ANY `g : Fin 4 → K` (`∀ q, g q ≠ 0`) and `a : Fin 6 → K` (`∃ r, a r ≠ 0`),
EITHER:
1. `kerImgClosure Finset.univ R b` is full 15D (`∀ e, e top4V = 0 → e ∈ kerImgClosure`), OR
2. `∃ d : Fin 4 → K`, `ker(w3Cov15 g d) ⊆ kerImgClosure Finset.univ R b`, OR
3. ALL 11 weight-`≤ 2` vectors (`bot4V`, `W₁`, `W₂`) lie in `kerImgClosure Finset.univ R b`! -/
theorem kerImgClosure_full_or_cov_or_wtLe2_of_w2_ne_zero (R : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) (a : Fin 6 → K) (g : Fin 4 → K)
    (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha_ne : ∃ r : Fin 6, a r ≠ 0) :
    (∀ e : Vertex 4 → K, e top4V = 0 → e ∈ kerImgClosure Finset.univ R b) ∨
    (∃ d : Fin 4 → K, ∀ e : Vertex 4 → K, e top4V = 0 →
      (∑ r : Vertex 4, w3Cov15 g d r * e r = 0) → e ∈ kerImgClosure Finset.univ R b) ∨
    (∀ e : Vertex 4 → K, e top4V = 0 → (∀ q : Fin 4, e (lagW3 q) = 0) →
      e ∈ kerImgClosure Finset.univ R b) := by
  by_cases hsum : g 0 + g 1 + g 2 + g 3 ≠ 0
  · rcases kerImgClosure_full_or_uCov15_of_w2_ne_zero R b a g hg hsum hW23 ha_ne with h1 | ⟨c, _, hc⟩
    · exact Or.inl h1
    · let d : Fin 4 → K := fun p ↦ match p with
        | 0 => -(c * g 1 * g 2 * g 3)
        | 1 => -(c * g 0 * g 2 * g 3)
        | 2 => -(c * g 0 * g 1 * g 3)
        | 3 => -(c * g 0 * g 1 * g 2)
      refine Or.inr (Or.inl ⟨d, fun e he_top hdot ↦ hc e he_top ?_⟩)
      have heq : (∑ r : Vertex 4, uCov15 g c r * e r) = ∑ r : Vertex 4, w3Cov15 g d r * e r := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hvt : v = top4V
        · subst hvt; rw [uCov15_top, w3Cov15_top]
        · rcases v4_cases_ne_top_sw3 v hvt with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
          · rw [uCov15_bot, w3Cov15_bot]
          · rw [uCov15_apply_singV, w3Cov15_singV]; rfl
          · rw [uCov15_apply_w23V, w3Cov15_w23V]
      rwa [heq]
  push Not at hsum
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have hg3 : g 3 = -(g 0 + g 1 + g 2) := by linear_combination hsum
  let U : Submodule K (Fin 10 → K) :=
    { carrier := {v | embed10 v ∈ kerImgClosure Finset.univ R b}
      add_mem' := fun {u v} hu hv ↦ by
        show embed10 (u + v) ∈ kerImgClosure Finset.univ R b
        rw [embed10_add]; exact Submodule.add_mem _ hu hv
      zero_mem' := by
        show embed10 (0 : Fin 10 → K) ∈ kerImgClosure Finset.univ R b
        rw [embed10_zero]; exact Submodule.zero_mem _
      smul_mem' := fun c {v} hv ↦ by
        show embed10 (c • v) ∈ kerImgClosure Finset.univ R b
        rw [embed10_smul]; exact Submodule.smul_mem _ c hv }
  have hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U := fun i j v hv ↦
    T10_mem_kerImgClosure_of_allW3 R b a g hg hW23 hv i j
  have hvw2 (u₅ : Vertex 5) (hu2 : Cube.weight u₅ = 2) (j i : Fin 5)
      (hj : u₅ j = false) (hi : u₅ i = false) : vw2Vec g a u₅ j i ∈ U :=
    vw2Vec_mem_kerImgClosure_of_allW3 R b a g hg hW23 hu2 hj hi
  have hbot : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure Finset.univ R b :=
    bot4V_mem_kerImgClosure_of_allW3 R b a g hW23
  let uL0 : Vertex 5 := ![true, true, false, false, false]
  let uL1 : Vertex 5 := ![true, false, true, false, false]
  let uL2 : Vertex 5 := ![true, false, false, true, false]
  let uL3 : Vertex 5 := ![true, false, false, false, true]
  have hL0 : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a uL0 2 0) ∈ kerImgClosure Finset.univ R b := by
    have hr : Fin.removeNth (0 : Fin 5) uL0 = singV 0 := by dsimp only [uL0]; decide
    rw [← hr]
    exact w1Lift_mem_kerImgClosure_of_allW3 R b a g hg hW23 (u₅ := uL0) (j := 2) (i := 0)
      (by dsimp only [uL0]; decide) (by dsimp only [uL0]; decide) (by dsimp only [uL0]; decide)
  have hL1 : (Pi.single (singV 1) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a uL1 1 0) ∈ kerImgClosure Finset.univ R b := by
    have hr : Fin.removeNth (0 : Fin 5) uL1 = singV 1 := by dsimp only [uL1]; decide
    rw [← hr]
    exact w1Lift_mem_kerImgClosure_of_allW3 R b a g hg hW23 (u₅ := uL1) (j := 1) (i := 0)
      (by dsimp only [uL1]; decide) (by dsimp only [uL1]; decide) (by dsimp only [uL1]; decide)
  have hL2 : (Pi.single (singV 2) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a uL2 1 0) ∈ kerImgClosure Finset.univ R b := by
    have hr : Fin.removeNth (0 : Fin 5) uL2 = singV 2 := by dsimp only [uL2]; decide
    rw [← hr]
    exact w1Lift_mem_kerImgClosure_of_allW3 R b a g hg hW23 (u₅ := uL2) (j := 1) (i := 0)
      (by dsimp only [uL2]; decide) (by dsimp only [uL2]; decide) (by dsimp only [uL2]; decide)
  have hL3 : (Pi.single (singV 3) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a uL3 1 0) ∈ kerImgClosure Finset.univ R b := by
    have hr : Fin.removeNth (0 : Fin 5) uL3 = singV 3 := by dsimp only [uL3]; decide
    rw [← hr]
    exact w1Lift_mem_kerImgClosure_of_allW3 R b a g hg hW23 (u₅ := uL3) (j := 1) (i := 0)
      (by dsimp only [uL3]; decide) (by dsimp only [uL3]; decide) (by dsimp only [uL3]; decide)
  -- Helper: from `seedS31 g ∈ U`, immediately obtain `ker(w3Cov15 g d) ⊆ kerImgClosure`!
  have hcov_of_s31 (hs31 : seedS31 g ∈ U) :
      ∃ d : Fin 4 → K, ∀ e : Vertex 4 → K, e top4V = 0 →
        (∑ r : Vertex 4, w3Cov15 g d r * e r = 0) → e ∈ kerImgClosure Finset.univ R b := by
    have hH9 : ∀ v : Fin 10 → K, (∑ k : Fin 10, uCov10 g k * v k = 0) →
        embed10 v ∈ kerImgClosure Finset.univ R b := H9_sub_of_seedS31 hg U hT hs31
    let vL : Fin 4 → (Fin 10 → K) :=
      ![vw2Vec g a uL0 2 0, vw2Vec g a uL1 1 0, vw2Vec g a uL2 1 0, vw2Vec g a uL3 1 0]
    have hLp (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) +
        embed10 (vL p) ∈ kerImgClosure Finset.univ R b := by
      fin_cases p; exact hL0; exact hL1; exact hL2; exact hL3
    let d : Fin 4 → K := fun p ↦ -(∑ k : Fin 10, uCov10 g k * vL p k)
    refine ⟨d, fun e he_top hdot ↦ ?_⟩
    rw [sum_w3Cov15_eq] at hdot
    let w10 : Fin 10 → K := (fun k ↦ e (w23V k)) - ∑ p : Fin 4, e (singV p) • vL p
    have hw10_dot : ∑ k : Fin 10, uCov10 g k * w10 k = 0 := by
      simp only [w10, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hre : (∑ p : Fin 4, ∑ k : Fin 10, uCov10 g k * (e (singV p) * vL p k)) =
          -(∑ p : Fin 4, d p * e (singV p)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [d]; rw [neg_mul, neg_neg, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hre]; linear_combination hdot
    have he_eq : e = e bot4V • Pi.single bot4V 1 +
        (∑ p : Fin 4, e (singV p) • ((Pi.single (singV p) (1 : K) : Vertex 4 → K) + embed10 (vL p))) +
        embed10 w10 := by
      have hsub_em : embed10 w10 = embed10 (fun k ↦ e (w23V k)) -
          ∑ p : Fin 4, e (singV p) • embed10 (vL p) := by
        funext v
        by_cases hv : ∃ k : Fin 10, v = w23V k
        · obtain ⟨k, rfl⟩ := hv
          simp [w10, embed10_apply_w23V, Finset.sum_apply]
        · push Not at hv
          simp [embed10_apply_of_not_w23 _ (wt_not_w23_of_ne_sw3 v hv), Finset.sum_apply]
      rw [hsub_em]
      have hsum_add : (∑ p : Fin 4, e (singV p) • ((Pi.single (singV p) (1 : K) : Vertex 4 → K) + embed10 (vL p))) =
          (∑ p : Fin 4, e (singV p) • Pi.single (singV p) 1) +
            ∑ p : Fin 4, e (singV p) • embed10 (vL p) := by
        simp only [smul_add, Finset.sum_add_distrib]
      rw [hsum_add]
      have hd := decomp_ne_top_sw3 he_top
      funext v; have hdv := congrFun hd v; simp only [Pi.add_apply, Pi.sub_apply] at hdv ⊢
      linear_combination hdv
    rw [he_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hbot)
      (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hLp p))) (hH9 w10 hw10_dot)
  -- Case 1: `a 0 ≠ 0` → `seedS0 ∈ U` → `seedS31 ∈ U`!
  by_cases ha0 : a 0 ≠ 0
  · let u := ![false, false, false, true, true]
    have hmem := hvw2 u (by dsimp only [u]; decide) 0 1 (by dsimp only [u]; decide) (by dsimp only [u]; decide)
    have hsp0 : w3Spill a u 0 = ![0, 0, 0, 0, 0, 0, a 0, a 0, 0, 0] :=
      w3Spill_eq_of_q_sw3 a u 0 (a 0) (a 0) 0 0
        (w3SpillQ_eq_a_sw3 0 0 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a_sw3 0 1 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero_sw3 0 2 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero_sw3 0 3 (by dsimp only [u]; decide))
    have hsp1 : w3Spill a u 1 = ![0, 0, 0, 0, 0, 0, a 0, a 0, 0, 0] :=
      w3Spill_eq_of_q_sw3 a u 1 (a 0) (a 0) 0 0
        (w3SpillQ_eq_a_sw3 1 0 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a_sw3 1 1 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero_sw3 1 2 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero_sw3 1 3 (by dsimp only [u]; decide))
    have hs0 : seedS0 g ∈ U := by
      have heq : seedS0 g = (-(g 0 / a 0)) • vw2Vec g a u 0 1 := by
        unfold vw2Vec; rw [hsp0, hsp1]
        funext r; fin_cases r <;> dsimp [seedS0, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
      rw [heq]; exact U.smul_mem _ hmem
    exact Or.inr (Or.inl (hcov_of_s31 (seedS31_mem_of_seedS0 hg U hT hs0)))
  push Not at ha0
  -- Case 2: `a 5 ≠ 0` → `seedS51 ∈ U` → `seedS31 ∈ U`!
  by_cases ha5 : a 5 ≠ 0
  · let u := ![true, true, false, false, false]
    have hmem := hvw2 u (by dsimp only [u]; decide) 4 3 (by dsimp only [u]; decide) (by dsimp only [u]; decide)
    have hsp4 : w3Spill a u 4 = ![0, 0, 0, 0, 0, 0, 0, 0, a 5, a 5] :=
      w3Spill_eq_of_q_sw3 a u 4 0 0 (a 5) (a 5)
        (w3SpillQ_eq_zero_sw3 4 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero_sw3 4 1 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a_sw3 4 2 5 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a_sw3 4 3 5 (by dsimp only [u]; decide))
    have hsp3 : w3Spill a u 3 = ![0, 0, 0, 0, 0, 0, 0, 0, a 5, a 5] :=
      w3Spill_eq_of_q_sw3 a u 3 0 0 (a 5) (a 5)
        (w3SpillQ_eq_zero_sw3 3 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero_sw3 3 1 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a_sw3 3 2 5 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a_sw3 3 3 5 (by dsimp only [u]; decide))
    have hs51 : seedS51 g ∈ U := by
      have heq : seedS51 g = (-(g 3 / a 5)) • vw2Vec g a u 4 3 := by
        unfold vw2Vec; rw [hsp4, hsp3]
        funext r; fin_cases r <;> dsimp [seedS51, T10, A10Mat, A10MatInv] <;> field_simp <;> ring
      rw [heq]; exact U.smul_mem _ hmem
    exact Or.inr (Or.inl (hcov_of_s31 (seedS31_mem_of_seedS51 hg U hT hs51)))
  push Not at ha5
  -- Case 3: `a 3 ≠ 0` → `vw2Vec ![true, false, false, false, true] 2 3 = (-a 3 / g 1) • seedS31`!
  by_cases ha3 : a 3 ≠ 0
  · let u := ![true, false, false, false, true]
    have hmem := hvw2 u (by dsimp only [u]; decide) 2 3 (by dsimp only [u]; decide) (by dsimp only [u]; decide)
    have hsp2 : w3Spill a u 2 = ![0, 0, 0, 0, 0, 0, 0, a 3, a 3, 0] :=
      w3Spill_eq_of_q_sw3 a u 2 0 (a 3) (a 3) 0
        (w3SpillQ_eq_zero_sw3 2 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a_sw3 2 1 3 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a_sw3 2 2 3 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero_sw3 2 3 (by dsimp only [u]; decide))
    have hsp3 : w3Spill a u 3 = ![0, 0, 0, 0, 0, 0, 0, a 3, a 3, 0] :=
      w3Spill_eq_of_q_sw3 a u 3 0 (a 3) (a 3) 0
        (w3SpillQ_eq_zero_sw3 3 0 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a_sw3 3 1 3 (by dsimp only [u]; decide))
        (w3SpillQ_eq_a_sw3 3 2 3 (by dsimp only [u]; decide))
        (w3SpillQ_eq_zero_sw3 3 3 (by dsimp only [u]; decide))
    have hs31 : seedS31 g ∈ U := by
      have heq : seedS31 g = (-(g 1 / a 3)) • vw2Vec g a u 2 3 := by
        unfold vw2Vec; rw [hsp2, hsp3]
        funext r; fin_cases r <;> dsimp [seedS31, T10, A10Mat, A10MatInv] <;> field_simp <;>
          (try rw [hg3]) <;> ring
      rw [heq]; exact U.smul_mem _ hmem
    exact Or.inr (Or.inl (hcov_of_s31 hs31))
  push Not at ha3
  -- Now `a 0 = a 3 = a 5 = 0`, so `a 1 ≠ 0 ∨ a 2 ≠ 0 ∨ a 4 ≠ 0`!
  -- In EVERY case we obtain `e10 0 ∈ U ∨ e10 5 ∈ U`!
  have he0_or_e5 : e10 0 ∈ U ∨ e10 5 ∈ U := by
    by_cases ha1 : a 1 ≠ 0
    · left
      let u := ![false, false, true, false, true]
      have hmem := hvw2 u (by dsimp only [u]; decide) 0 3 (by dsimp only [u]; decide) (by dsimp only [u]; decide)
      have hsp0 : w3Spill a u 0 = ![0, 0, 0, 0, 0, 0, a 1, 0, 0, 0] := by
        refine w3Spill_eq_of_q_sw3 a u 0 (a 1) 0 0 0 ?_ ?_ ?_ ?_
        · exact w3SpillQ_eq_a_sw3 0 0 1 (by dsimp only [u]; decide)
        · exact w3SpillQ_eq_zero_sw3 0 1 (by dsimp only [u]; decide)
        · rw [w3SpillQ_eq_a_sw3 0 2 0 (by dsimp only [u]; decide), ha0]
        · exact w3SpillQ_eq_zero_sw3 0 3 (by dsimp only [u]; decide)
      have hsp3 : w3Spill a u 3 = ![0, 0, 0, 0, 0, 0, a 1, a 1, 0, 0] := by
        refine w3Spill_eq_of_q_sw3 a u 3 (a 1) (a 1) 0 0 ?_ ?_ ?_ ?_
        · exact w3SpillQ_eq_a_sw3 3 0 1 (by dsimp only [u]; decide)
        · exact w3SpillQ_eq_a_sw3 3 1 1 (by dsimp only [u]; decide)
        · exact w3SpillQ_eq_zero_sw3 3 2 (by dsimp only [u]; decide)
        · exact w3SpillQ_eq_zero_sw3 3 3 (by dsimp only [u]; decide)
      have heq : e10 0 = (-(g 0 / a 1)) • vw2Vec g a u 0 3 := by
        unfold vw2Vec; rw [hsp0, hsp3]
        funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;> field_simp <;>
          (try rw [hg3]) <;> ring
      rw [heq]; exact U.smul_mem _ hmem
    push Not at ha1
    by_cases ha4 : a 4 ≠ 0
    · right
      let u := ![true, false, true, false, false]
      have hmem := hvw2 u (by dsimp only [u]; decide) 4 1 (by dsimp only [u]; decide) (by dsimp only [u]; decide)
      have hsp4 : w3Spill a u 4 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, a 4] := by
        refine w3Spill_eq_of_q_sw3 a u 4 0 0 0 (a 4) ?_ ?_ ?_ ?_
        · exact w3SpillQ_eq_zero_sw3 4 0 (by dsimp only [u]; decide)
        · rw [w3SpillQ_eq_a_sw3 4 1 5 (by dsimp only [u]; decide), ha5]
        · exact w3SpillQ_eq_zero_sw3 4 2 (by dsimp only [u]; decide)
        · exact w3SpillQ_eq_a_sw3 4 3 4 (by dsimp only [u]; decide)
      have hsp1 : w3Spill a u 1 = ![0, 0, 0, 0, 0, 0, 0, 0, a 4, a 4] := by
        refine w3Spill_eq_of_q_sw3 a u 1 0 0 (a 4) (a 4) ?_ ?_ ?_ ?_
        · exact w3SpillQ_eq_zero_sw3 1 0 (by dsimp only [u]; decide)
        · exact w3SpillQ_eq_zero_sw3 1 1 (by dsimp only [u]; decide)
        · exact w3SpillQ_eq_a_sw3 1 2 4 (by dsimp only [u]; decide)
        · exact w3SpillQ_eq_a_sw3 1 3 4 (by dsimp only [u]; decide)
      have heq : e10 5 = (-(g 3 / a 4)) • vw2Vec g a u 4 1 := by
        unfold vw2Vec; rw [hsp4, hsp1]
        funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;> field_simp <;>
          (try rw [hg3]) <;> ring
      rw [heq]; exact U.smul_mem _ hmem
    push Not at ha4
    have ha2 : a 2 ≠ 0 := by
      obtain ⟨r, hr⟩ := ha_ne; fin_cases r <;> simp_all
    right
    let u := ![false, true, true, false, false]
    have hmem := hvw2 u (by dsimp only [u]; decide) 3 0 (by dsimp only [u]; decide) (by dsimp only [u]; decide)
    have hsp3 : w3Spill a u 3 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, a 2] := by
      refine w3Spill_eq_of_q_sw3 a u 3 0 0 0 (a 2) ?_ ?_ ?_ ?_
      · rw [w3SpillQ_eq_a_sw3 3 0 5 (by dsimp only [u]; decide), ha5]
      · exact w3SpillQ_eq_zero_sw3 3 1 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_zero_sw3 3 2 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_a_sw3 3 3 2 (by dsimp only [u]; decide)
    have hsp0 : w3Spill a u 0 = ![0, 0, 0, 0, 0, 0, 0, 0, a 2, a 2] := by
      refine w3Spill_eq_of_q_sw3 a u 0 0 0 (a 2) (a 2) ?_ ?_ ?_ ?_
      · exact w3SpillQ_eq_zero_sw3 0 0 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_zero_sw3 0 1 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_a_sw3 0 2 2 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_a_sw3 0 3 2 (by dsimp only [u]; decide)
    have heq : e10 5 = (-(g 3 / a 2)) • vw2Vec g a u 3 0 := by
      unfold vw2Vec; rw [hsp3, hsp0]
      funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;> field_simp <;>
        (try rw [hg3]) <;> ring
    rw [heq]; exact U.smul_mem _ hmem
  -- Subcase 4a: `g 0 + g 1 ≠ 0` → 1 line from `e10 0` to `seedS0`, or from `e10 5` to `seedS51`!
  by_cases h01 : g 0 + g 1 ≠ 0
  · rcases he0_or_e5 with he0 | he5
    · have hs0 : seedS0 g ∈ U := by
        have heq : seedS0 g = (-(g 1 / (g 0 + g 1))) • (T10 g 0 1 (e10 0) - e10 0) := by
          funext r; fin_cases r <;> dsimp [seedS0, e10, T10, A10Mat, A10MatInv] <;>
            field_simp [h01] <;> (try rw [hg3]) <;> ring
        rw [heq]; exact U.smul_mem _ (U.sub_mem (hT 0 1 _ he0) he0)
      exact Or.inr (Or.inl (hcov_of_s31 (seedS31_mem_of_seedS0 hg U hT hs0)))
    · have hs51 : seedS51 g ∈ U := by
        have heq : seedS51 g = (g 2 / (g 0 + g 1)) • (T10 g 4 3 (e10 5) - e10 5) := by
          funext r; fin_cases r <;> dsimp [seedS51, e10, T10, A10Mat, A10MatInv] <;>
            field_simp [h01] <;> (try rw [hg3]) <;> ring
        rw [heq]; exact U.smul_mem _ (U.sub_mem (hT 4 3 _ he5) he5)
      exact Or.inr (Or.inl (hcov_of_s31 (seedS31_mem_of_seedS51 hg U hT hs51)))
  -- Subcase 4b: `g 1 = -g 0` and `g 3 = -g 2`! Both `e10 0` and `e10 5` give `e10 3 ∈ U`!
  push Not at h01
  have hg1 : g 1 = -g 0 := by linear_combination h01
  have hg3' : g 3 = -g 2 := by linear_combination hsum - h01
  have he3 : e10 3 ∈ U := by
    rcases he0_or_e5 with he0 | he5
    · have he1 : e10 1 ∈ U := by
        have heq : e10 1 = (-(g 2 / g 0)) • T10 g 0 3 (e10 0) := by
          funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
            (try simp only [hg1, hg3']) <;> field_simp <;> ring
        rw [heq]; exact U.smul_mem _ (hT 0 3 _ he0)
      have heq : e10 3 = (-(g 2 / g 0)) • (T10 g 2 3 (e10 0) - e10 0) - e10 1 := by
        funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
          (try simp only [hg1, hg3']) <;> field_simp <;> ring
      rw [heq]; exact U.sub_mem (U.smul_mem _ (U.sub_mem (hT 2 3 _ he0) he0)) he1
    · have he4 : e10 4 ∈ U := by
        have heq : e10 4 = (-(g 0 / g 2)) • T10 g 3 1 (e10 5) := by
          funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
            (try simp only [hg1, hg3']) <;> field_simp <;> ring
        rw [heq]; exact U.smul_mem _ (hT 3 1 _ he5)
      have heq : e10 3 = (T10 g 0 2 (e10 5) - e10 5) - e10 4 := by
        funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
          (try simp only [hg1, hg3']) <;> (try field_simp) <;> ring
      rw [heq]; exact U.sub_mem (U.sub_mem (hT 0 2 _ he5) he5) he4
  by_cases hg02 : g 0 ≠ g 2
  · have hdiff : g 2 - g 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hg02)
    have he8 : e10 8 ∈ U := by
      have heq : e10 8 = (g 2 / (g 0 * (g 2 - g 0))) • (T10 g 1 3 (e10 3) - (g 0 / g 2) • e10 3) := by
        funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
          (try simp only [hg1, hg3']) <;> field_simp [hdiff] <;> ring
      rw [heq]; exact U.smul_mem _ (U.sub_mem (hT 1 3 _ he3) (U.smul_mem _ he3))
    have hs31 : seedS31 g ∈ U := by
      have heq : seedS31 g = e10 3 - g 0 • e10 8 := by
        funext r; fin_cases r <;> dsimp [seedS31, e10] <;> simp [hg1]
      rw [heq]; exact U.sub_mem he3 (U.smul_mem _ he8)
    exact Or.inr (Or.inl (hcov_of_s31 hs31))
  -- Now `g = (g 0, -g 0, g 0, -g 0)`! From `e10 3 ∈ U` we immediately get ALL six `e10 0..5 ∈ U`!
  push Not at hg02
  have hg2' : g 2 = g 0 := hg02.symm
  have hg3'' : g 3 = -g 0 := by rw [hg3', hg2']
  have he1 : e10 1 ∈ U := by
    have heq : e10 1 = -(T10 g 2 0 (e10 3)) := by
      funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
        (try simp only [hg1, hg2', hg3'']) <;> (try field_simp) <;> ring
    rw [heq]; exact U.neg_mem (hT 2 0 _ he3)
  have he4 : e10 4 ∈ U := by
    have heq : e10 4 = -(T10 g 1 4 (e10 3)) := by
      funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
        (try simp only [hg1, hg2', hg3'']) <;> (try field_simp) <;> ring
    rw [heq]; exact U.neg_mem (hT 1 4 _ he3)
  have he0 : e10 0 ∈ U := by
    have heq : e10 0 = T10 g 0 1 (e10 3) - e10 1 - e10 3 := by
      funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
        (try simp only [hg1, hg2', hg3'']) <;> (try field_simp) <;> ring
    rw [heq]; exact U.sub_mem (U.sub_mem (hT 0 1 _ he3) he1) he3
  have he5 : e10 5 ∈ U := by
    have heq : e10 5 = T10 g 4 3 (e10 3) - e10 3 - e10 4 := by
      funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
        (try simp only [hg1, hg2', hg3'']) <;> (try field_simp) <;> ring
    rw [heq]; exact U.sub_mem (U.sub_mem (hT 4 3 _ he3) he3) he4
  have he2 : e10 2 ∈ U := by
    have heq : e10 2 = e10 0 - e10 4 - T10 g 0 4 (e10 3) := by
      funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
        (try simp only [hg1, hg2', hg3'']) <;> (try field_simp) <;> ring
    rw [heq]; exact U.sub_mem (U.sub_mem he0 he4) (hT 0 4 _ he3)
  by_cases ha124 : a 1 + a 2 + a 4 ≠ 0
  · let u := ![false, true, false, true, false]
    have hmem := hvw2 u (by dsimp only [u]; decide) 2 4 (by dsimp only [u]; decide) (by dsimp only [u]; decide)
    have hsp2 : w3Spill a u 2 = ![0, 0, 0, 0, 0, 0, a 4, 0, 0, a 1] := by
      refine w3Spill_eq_of_q_sw3 a u 2 (a 4) 0 0 (a 1) ?_ ?_ ?_ ?_
      · exact w3SpillQ_eq_a_sw3 2 0 4 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_zero_sw3 2 1 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_zero_sw3 2 2 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_a_sw3 2 3 1 (by dsimp only [u]; decide)
    have hsp4 : w3Spill a u 4 = ![0, 0, 0, 0, 0, 0, a 4, 0, a 2, 0] := by
      refine w3Spill_eq_of_q_sw3 a u 4 (a 4) 0 (a 2) 0 ?_ ?_ ?_ ?_
      · exact w3SpillQ_eq_a_sw3 4 0 4 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_zero_sw3 4 1 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_a_sw3 4 2 2 (by dsimp only [u]; decide)
      · exact w3SpillQ_eq_zero_sw3 4 3 (by dsimp only [u]; decide)
    have he8 : e10 8 ∈ U := by
      have heq : e10 8 = (a 1 + a 2 + a 4)⁻¹ • (vw2Vec g a u 2 4 - (a 4 / g 0) • e10 1) := by
        unfold vw2Vec; rw [hsp2, hsp4]
        funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
          (try simp only [hg1, hg2', hg3'']) <;> (try field_simp [ha124]) <;> ring
      rw [heq]; exact U.smul_mem _ (U.sub_mem hmem (U.smul_mem _ he1))
    have hs31 : seedS31 g ∈ U := by
      have heq : seedS31 g = e10 3 - g 0 • e10 8 := by
        funext r; fin_cases r <;> dsimp [seedS31, e10] <;> simp [hg1]
      rw [heq]; exact U.sub_mem he3 (U.smul_mem _ he8)
    exact Or.inr (Or.inl (hcov_of_s31 hs31))
  -- Special locus `g = (g 0, -g 0, g 0, -g 0)` and `a 0 = a 3 = a 5 = 0 ∧ a 1 + a 2 + a 4 = 0`!
  -- Every `vw2Vec uLp` lies in `span{e10 0..5} ⊆ U`, so ALL 11 weight-`≤ 2` coordinates lie in `kerImgClosure`!
  push Not at ha124
  have hsing_w2 (r : Fin 6) : (Pi.single (w2V r) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure Finset.univ R b := by
    rw [w2V_eq_w23V_sw3 r, ← embed10_e10_eq_single_sw3]
    fin_cases r; exact he0; exact he1; exact he2; exact he3; exact he4; exact he5
  have huL0_mem : vw2Vec g a uL0 2 0 ∈ U := by
    have hsp0 : w3Spill a uL0 0 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
      w3Spill_eq_of_q_sw3 a uL0 0 0 0 0 0
        (w3SpillQ_eq_zero_sw3 0 0 (by dsimp only [uL0]; decide))
        (by rw [w3SpillQ_eq_a_sw3 0 1 5 (by dsimp only [uL0]; decide), ha5])
        (by rw [w3SpillQ_eq_a_sw3 0 2 5 (by dsimp only [uL0]; decide), ha5])
        (by rw [w3SpillQ_eq_a_sw3 0 3 5 (by dsimp only [uL0]; decide), ha5])
    have hsp2 : w3Spill a uL0 2 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
      w3Spill_eq_of_q_sw3 a uL0 2 0 0 0 0
        (w3SpillQ_eq_zero_sw3 2 0 (by dsimp only [uL0]; decide))
        (w3SpillQ_eq_zero_sw3 2 1 (by dsimp only [uL0]; decide))
        (by rw [w3SpillQ_eq_a_sw3 2 2 5 (by dsimp only [uL0]; decide), ha5])
        (by rw [w3SpillQ_eq_a_sw3 2 3 5 (by dsimp only [uL0]; decide), ha5])
    have heq : vw2Vec g a uL0 2 0 = 0 := by
      unfold vw2Vec; rw [hsp0, hsp2]
      funext r; fin_cases r <;> dsimp [T10, A10Mat, A10MatInv] <;> ring
    rw [heq]; exact U.zero_mem
  have huL1_mem : vw2Vec g a uL1 1 0 ∈ U := by
    have hsp0 : w3Spill a uL1 0 = ![0, 0, 0, 0, 0, 0, 0, 0, a 4, a 4] :=
      w3Spill_eq_of_q_sw3 a uL1 0 0 0 (a 4) (a 4)
        (by rw [w3SpillQ_eq_a_sw3 0 0 5 (by dsimp only [uL1]; decide), ha5])
        (w3SpillQ_eq_zero_sw3 0 1 (by dsimp only [uL1]; decide))
        (w3SpillQ_eq_a_sw3 0 2 4 (by dsimp only [uL1]; decide))
        (w3SpillQ_eq_a_sw3 0 3 4 (by dsimp only [uL1]; decide))
    have hsp1 : w3Spill a uL1 1 = ![0, 0, 0, 0, 0, 0, 0, 0, a 4, a 4] :=
      w3Spill_eq_of_q_sw3 a uL1 1 0 0 (a 4) (a 4)
        (w3SpillQ_eq_zero_sw3 1 0 (by dsimp only [uL1]; decide))
        (w3SpillQ_eq_zero_sw3 1 1 (by dsimp only [uL1]; decide))
        (w3SpillQ_eq_a_sw3 1 2 4 (by dsimp only [uL1]; decide))
        (w3SpillQ_eq_a_sw3 1 3 4 (by dsimp only [uL1]; decide))
    have heq : vw2Vec g a uL1 1 0 = (a 4 / g 0) • (e10 1 + e10 2) := by
      unfold vw2Vec; rw [hsp0, hsp1]
      funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
        (try simp only [hg1, hg2', hg3'']) <;> field_simp <;> ring
    rw [heq]; exact U.smul_mem _ (U.add_mem he1 he2)
  have huL2_mem : vw2Vec g a uL2 1 0 ∈ U := by
    have hsp0 : w3Spill a uL2 0 = ![0, 0, 0, 0, 0, 0, a 4, a 4, 0, 0] :=
      w3Spill_eq_of_q_sw3 a uL2 0 (a 4) (a 4) 0 0
        (w3SpillQ_eq_a_sw3 0 0 4 (by dsimp only [uL2]; decide))
        (w3SpillQ_eq_a_sw3 0 1 4 (by dsimp only [uL2]; decide))
        (w3SpillQ_eq_zero_sw3 0 2 (by dsimp only [uL2]; decide))
        (by rw [w3SpillQ_eq_a_sw3 0 3 3 (by dsimp only [uL2]; decide), ha3])
    have hsp1 : w3Spill a uL2 1 = ![0, 0, 0, 0, 0, 0, 0, a 4, 0, 0] :=
      w3Spill_eq_of_q_sw3 a uL2 1 0 (a 4) 0 0
        (w3SpillQ_eq_zero_sw3 1 0 (by dsimp only [uL2]; decide))
        (w3SpillQ_eq_a_sw3 1 1 4 (by dsimp only [uL2]; decide))
        (w3SpillQ_eq_zero_sw3 1 2 (by dsimp only [uL2]; decide))
        (by rw [w3SpillQ_eq_a_sw3 1 3 3 (by dsimp only [uL2]; decide), ha3])
    have heq : vw2Vec g a uL2 1 0 = (a 4 / g 0) • e10 0 := by
      unfold vw2Vec; rw [hsp0, hsp1]
      funext r; fin_cases r <;> dsimp [e10, T10, A10Mat, A10MatInv] <;>
        (try simp only [hg1, hg2', hg3'']) <;> field_simp <;> ring
    rw [heq]; exact U.smul_mem _ he0
  have huL3_mem : vw2Vec g a uL3 1 0 ∈ U := by
    have hsp0 : w3Spill a uL3 0 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
      w3Spill_eq_of_q_sw3 a uL3 0 0 0 0 0
        (by rw [w3SpillQ_eq_a_sw3 0 0 3 (by dsimp only [uL3]; decide), ha3])
        (by rw [w3SpillQ_eq_a_sw3 0 1 3 (by dsimp only [uL3]; decide), ha3])
        (by rw [w3SpillQ_eq_a_sw3 0 2 3 (by dsimp only [uL3]; decide), ha3])
        (w3SpillQ_eq_zero_sw3 0 3 (by dsimp only [uL3]; decide))
    have hsp1 : w3Spill a uL3 1 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
      w3Spill_eq_of_q_sw3 a uL3 1 0 0 0 0
        (w3SpillQ_eq_zero_sw3 1 0 (by dsimp only [uL3]; decide))
        (by rw [w3SpillQ_eq_a_sw3 1 1 3 (by dsimp only [uL3]; decide), ha3])
        (by rw [w3SpillQ_eq_a_sw3 1 2 3 (by dsimp only [uL3]; decide), ha3])
        (w3SpillQ_eq_zero_sw3 1 3 (by dsimp only [uL3]; decide))
    have heq : vw2Vec g a uL3 1 0 = 0 := by
      unfold vw2Vec; rw [hsp0, hsp1]
      funext r; fin_cases r <;> dsimp [T10, A10Mat, A10MatInv] <;> ring
    rw [heq]; exact U.zero_mem
  have hsing_w1 (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure Finset.univ R b := by
    fin_cases p
    · have heq : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) =
          ((Pi.single (singV 0) 1) + embed10 (vw2Vec g a uL0 2 0)) - embed10 (vw2Vec g a uL0 2 0) := by
        ext v; simp
      exact heq ▸ Submodule.sub_mem _ hL0 huL0_mem
    · have heq : (Pi.single (singV 1) (1 : K) : Vertex 4 → K) =
          ((Pi.single (singV 1) 1) + embed10 (vw2Vec g a uL1 1 0)) - embed10 (vw2Vec g a uL1 1 0) := by
        ext v; simp
      exact heq ▸ Submodule.sub_mem _ hL1 huL1_mem
    · have heq : (Pi.single (singV 2) (1 : K) : Vertex 4 → K) =
          ((Pi.single (singV 2) 1) + embed10 (vw2Vec g a uL2 1 0)) - embed10 (vw2Vec g a uL2 1 0) := by
        ext v; simp
      exact heq ▸ Submodule.sub_mem _ hL2 huL2_mem
    · have heq : (Pi.single (singV 3) (1 : K) : Vertex 4 → K) =
          ((Pi.single (singV 3) 1) + embed10 (vw2Vec g a uL3 1 0)) - embed10 (vw2Vec g a uL3 1 0) := by
        ext v; simp
      exact heq ▸ Submodule.sub_mem _ hL3 huL3_mem
  right; right
  intro e he_top he_w3
  have hdecomp : e = e bot4V • Pi.single bot4V 1 +
      (∑ p : Fin 4, e (singV p) • Pi.single (singV p) 1) +
      ∑ r : Fin 6, e (w2V r) • Pi.single (w2V r) 1 := by
    funext v
    by_cases hvt : v = top4V
    · subst hvt
      simp [he_top, show top4V ≠ bot4V by decide, top4V_ne_singV_sw3,
        show ∀ r : Fin 6, top4V ≠ w2V r by decide]
    · by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
      · obtain ⟨q, rfl⟩ := hw3
        simp [he_w3 q, show ∀ q : Fin 4, lagW3 q ≠ bot4V by decide,
          show ∀ (q p : Fin 4), lagW3 q ≠ singV p by decide,
          show ∀ (q : Fin 4) (r : Fin 6), lagW3 q ≠ w2V r by decide]
      · push Not at hw3
        rcases v4_wt_le2_cases_sw3 v hvt hw3 with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩
        · simp [bot4V_ne_singV_sw3, show ∀ r : Fin 6, bot4V ≠ w2V r by decide]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply,
            Ne.symm (bot4V_ne_singV_sw3 p), ↓reduceIte, mul_zero, zero_add]
          have h0w2 : ∑ r : Fin 6, e (w2V r) * (if singV p = w2V r then (1 : K) else 0) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              rw [ite_eq_right (fun h ↦ singV_not_w23_sw3 p ⟨r.1, by omega⟩ (h.trans (w2V_eq_w23V_sw3 r))), mul_zero]
          rw [h0w2, add_zero, Finset.sum_eq_single p]
          · simp
          · intro q _ hqp; rw [ite_eq_right (fun h ↦ hqp (singV_inj_sw3 h.symm)), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ p) hm
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply]
          have hne_bot : w2V r ≠ bot4V := fun h ↦ bot4V_not_w23_sw3 ⟨r.1, by omega⟩
            ((w2V_eq_w23V_sw3 r).symm.trans h).symm
          rw [ite_eq_right hne_bot, mul_zero, zero_add]
          have h0w1 : ∑ p : Fin 4, e (singV p) * (if w2V r = singV p then (1 : K) else 0) = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [ite_eq_right (fun h ↦ singV_not_w23_sw3 p ⟨r.1, by omega⟩ (h.symm.trans (w2V_eq_w23V_sw3 r))), mul_zero]
          rw [h0w1, zero_add, Finset.sum_eq_single r]
          · simp
          · intro s _ hsr
            rw [ite_eq_right (fun h ↦ hsr (w2V_injective h.symm)), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ r) hm
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hbot)
    (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hsing_w1 p)))
    (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hsing_w2 r))

/-! ### Section 2: UFD / `rename w23V` Descent & Layered Setup Helpers -/

private theorem eval_aeval_sw3 {σ τ : Type*} (f : σ → MvPolynomial τ K) (x : τ → K)
    (P : MvPolynomial σ K) :
    eval x (aeval f P) = eval (fun s ↦ eval x (f s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem isHomogeneous_zero_eq_C_sw3 {σ : Type*} {F : MvPolynomial σ K}
    (hF : F.IsHomogeneous 0) : F = C (F.coeff 0) := by
  classical
  ext s
  rw [coeff_C]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs)]
    by_contra hne
    have h0 := hF hne
    simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum] at h0
    apply hs; ext k; rw [Finsupp.coe_zero, Pi.zero_apply]; by_contra hk
    have hle : s k ≤ ∑ j ∈ s.support, s j :=
      Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hk)
    omega

private theorem isHomogeneous_of_dvd_sw3 {σ : Type*} {F P : MvPolynomial σ K} {d : ℕ}
    (hF_hom : F.IsHomogeneous d) (hF_ne : F ≠ 0) (hP_dvd : P ∣ F) :
    ∃ dP : ℕ, P.IsHomogeneous dP := by
  classical
  obtain ⟨Q, hQ⟩ := hP_dvd
  have hP_ne : P ≠ 0 := fun h0 ↦ hF_ne (by rw [hQ, h0, zero_mul])
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hF_ne (by rw [hQ, h0, mul_zero])
  set dP := P.totalDegree
  set dQ := Q.totalDegree
  refine ⟨dP, ?_⟩
  have hexP : ∃ m, homogPartBT m P ≠ 0 := exists_homogPartBT_ne_zero hP_ne
  have hexQ : ∃ m, homogPartBT m Q ≠ 0 := exists_homogPartBT_ne_zero hQ_ne
  set pMin := Nat.find hexP
  set qMin := Nat.find hexQ
  have hpMin_ne : homogPartBT pMin P ≠ 0 := Nat.find_spec hexP
  have hqMin_ne : homogPartBT qMin Q ≠ 0 := Nat.find_spec hexQ
  have hpMin_lt : ∀ m < pMin, homogPartBT m P = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexP hm hne
  have hqMin_lt : ∀ m < qMin, homogPartBT m Q = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexQ hm hne
  have hmul_min : homogPartBT (pMin + qMin) F = homogPartBT pMin P * homogPartBT qMin Q := by
    rw [hQ]; ext s; rw [coeff_homogPartBT]
    by_cases hs : s.sum (fun _ e ↦ e) = pMin + qMin
    · rw [ite_eq_left hs, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [coeff_homogPartBT, coeff_homogPartBT]
      have hsum_ab : ab.1.sum (fun _ e ↦ e) + ab.2.sum (fun _ e ↦ e) = pMin + qMin := by
        rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hab, hs]
      by_cases h1 : ab.1.sum (fun _ e ↦ e) = pMin
      · have h2 : ab.2.sum (fun _ e ↦ e) = qMin := by omega
        rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right h1, zero_mul]
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have hc := congrArg (fun R ↦ R.coeff ab.1) (hpMin_lt _ hlt)
          rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          rw [hc, zero_mul]
        · have hc := congrArg (fun R ↦ R.coeff ab.2) (hqMin_lt (ab.2.sum fun _ e ↦ e) (by omega))
          rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          rw [hc, mul_zero]
    · rw [ite_eq_right hs]; symm; rw [coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [coeff_homogPartBT, coeff_homogPartBT]
      split_ifs with h1 h2
      · exfalso; apply hs
        rw [← hab, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2]
      · simp
      · simp
      · simp
  have hmin_eq_d : pMin + qMin = d := by
    have hne : homogPartBT (pMin + qMin) F ≠ 0 := by rw [hmul_min]; exact mul_ne_zero hpMin_ne hqMin_ne
    obtain ⟨s, hs⟩ : ∃ s, (homogPartBT (pMin + qMin) F).coeff s ≠ 0 := by
      by_contra hall; push_neg at hall; exact hne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
    rw [coeff_homogPartBT] at hs
    split_ifs at hs with hsum_s
    · have hF_s := hF_hom hs
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hF_s
      exact hsum_s.symm.trans hF_s
    · exact absurd rfl hs
  have hdeg_le_d : dP + dQ ≤ d := by
    have hPsupp : P.support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hP_ne (by ext s; rw [AddMonoidAlgebra.coeff_zero]; by_contra hne; exact absurd (h ▸ mem_support_iff.mpr hne) (Finset.notMem_empty s))
    have hQsupp : Q.support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hQ_ne (by ext s; rw [AddMonoidAlgebra.coeff_zero]; by_contra hne; exact absurd (h ▸ mem_support_iff.mpr hne) (Finset.notMem_empty s))
    obtain ⟨sP, hsP, hdP⟩ := Finset.exists_mem_eq_sup P.support hPsupp (fun s ↦ s.sum fun _ e ↦ e)
    obtain ⟨sQ, hsQ, hdQ⟩ := Finset.exists_mem_eq_sup Q.support hQsupp (fun s ↦ s.sum fun _ e ↦ e)
    have hpMax_ne : homogPartBT dP P ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun R ↦ R.coeff sP) h0
      rw [coeff_homogPartBT, ite_eq_left (by change sP.sum _ = dP; exact hdP.symm),
        AddMonoidAlgebra.coeff_zero] at hc
      exact mem_support_iff.mp hsP hc
    have hqMax_ne : homogPartBT dQ Q ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun R ↦ R.coeff sQ) h0
      rw [coeff_homogPartBT, ite_eq_left (by change sQ.sum _ = dQ; exact hdQ.symm),
        AddMonoidAlgebra.coeff_zero] at hc
      exact mem_support_iff.mp hsQ hc
    have hmul_max : homogPartBT (dP + dQ) F = homogPartBT dP P * homogPartBT dQ Q := by
      rw [hQ]; ext s; rw [coeff_homogPartBT]
      by_cases hs : s.sum (fun _ e ↦ e) = dP + dQ
      · rw [ite_eq_left hs, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ab hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        rw [coeff_homogPartBT, coeff_homogPartBT]
        have hsum_ab : ab.1.sum (fun _ e ↦ e) + ab.2.sum (fun _ e ↦ e) = dP + dQ := by
          rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hab, hs]
        by_cases h1 : ab.1.sum (fun _ e ↦ e) = dP
        · have h2 : ab.2.sum (fun _ e ↦ e) = dQ := by omega
          rw [ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right h1, zero_mul]
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have hc : Q.coeff ab.2 = 0 := by
              by_contra hne
              have hle : ab.2.sum (fun _ e ↦ e) ≤ dQ :=
                Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hne)
              omega
            rw [hc, mul_zero]
          · have hc : P.coeff ab.1 = 0 := by
              by_contra hne
              have hle : ab.1.sum (fun _ e ↦ e) ≤ dP :=
                Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hne)
              omega
            rw [hc, zero_mul]
      · rw [ite_eq_right hs]; symm; rw [coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        rw [coeff_homogPartBT, coeff_homogPartBT]
        split_ifs with h1 h2
        · exfalso; apply hs
          rw [← hab, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2]
        · simp
        · simp
        · simp
    have hne : homogPartBT (dP + dQ) F ≠ 0 := by rw [hmul_max]; exact mul_ne_zero hpMax_ne hqMax_ne
    obtain ⟨s, hs⟩ : ∃ s, (homogPartBT (dP + dQ) F).coeff s ≠ 0 := by
      by_contra hall; push_neg at hall; exact hne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
    rw [coeff_homogPartBT] at hs
    split_ifs at hs with hsum_s
    · have hF_s := hF_hom hs
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hF_s
      exact le_of_eq (hsum_s.symm.trans hF_s)
    · exact absurd rfl hs
  have hpMin_le : pMin ≤ dP := by
    obtain ⟨s, hs⟩ : ∃ s, (homogPartBT pMin P).coeff s ≠ 0 := by
      by_contra hall; push_neg at hall; exact hpMin_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
    rw [coeff_homogPartBT] at hs
    split_ifs at hs with hsum_s
    · rw [← hsum_s]; exact Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hs)
    · exact absurd rfl hs
  have hqMin_le : qMin ≤ dQ := by
    obtain ⟨s, hs⟩ : ∃ s, (homogPartBT qMin Q).coeff s ≠ 0 := by
      by_contra hall; push_neg at hall; exact hqMin_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
    rw [coeff_homogPartBT] at hs
    split_ifs at hs with hsum_s
    · rw [← hsum_s]; exact Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hs)
    · exact absurd rfl hs
  have hp_eq : pMin = dP := by omega
  intro s hs
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]
  have hle : s.sum (fun _ e ↦ e) ≤ dP :=
    Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hs)
  have hge : pMin ≤ s.sum (fun _ e ↦ e) := by
    by_contra hlt
    have h0 := congrArg (fun R ↦ R.coeff s) (hpMin_lt (s.sum fun _ e ↦ e) (by omega))
    rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at h0
    exact hs h0
  omega

private theorem degreeOf_eq_zero_of_relPrime_inv_sw3 [Infinite K]
    {P R : MvPolynomial (Vertex 4) K} (hP_ne : P ≠ 0)
    (hRP : IsRelPrime P R) {v : Vertex 4} (hP_deg : P.degreeOf v ≤ 1) (hR_deg : R.degreeOf v ≤ 1)
    (hinv : ∀ (w : Vertex 4 → K) (t : K),
      eval (w + t • Pi.single v 1) P * eval w R = eval w P * eval (w + t • Pi.single v 1) R) :
    P.degreeOf v = 0 ∧ R.degreeOf v = 0 := by
  have hpd_eq : pderiv v P * R = P * pderiv v R := by
    refine MvPolynomial.funext fun w ↦ ?_
    simp only [map_mul]
    have h1 := hinv w 1
    have hupd : w + (1 : K) • Pi.single v 1 = update w v (w v + 1) := by
      funext u; by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    rw [hupd] at h1
    have hP1 := eval_update_of_degreeOf_le_one hP_deg w (w v + 1)
    have hP0 := eval_update_of_degreeOf_le_one hP_deg w (w v)
    rw [update_eq_self] at hP0
    have hR1 := eval_update_of_degreeOf_le_one hR_deg w (w v + 1)
    have hR0 := eval_update_of_degreeOf_le_one hR_deg w (w v)
    rw [update_eq_self] at hR0
    linear_combination h1 - hP1 * eval w R + hP0 * eval w R + eval w P * hR1 - eval w P * hR0
  have hP0 : pderiv v P = 0 := by
    by_contra hne
    obtain ⟨Q, hQ⟩ := hRP.dvd_of_dvd_mul_right ⟨pderiv v R, hpd_eq⟩
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hne (by rw [hQ, h0, mul_zero])
    have hdeg_sum : (pderiv v P).degreeOf v = P.degreeOf v + Q.degreeOf v := by
      rw [hQ, MvPolynomial.degreeOf_mul_eq hP_ne hQ_ne]
    have hpd_zero : (pderiv v P).degreeOf v = 0 := by
      apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro m hm
      rw [mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hne' : P.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hm (by simp [h0])
      have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne')).trans hP_deg
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    have hP_deg0 : P.degreeOf v = 0 := by omega
    apply hne; ext m; rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv]
    have h0 : P.coeff (m + Finsupp.single v 1) = 0 := by
      by_contra hne'
      have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne')).trans_eq hP_deg0
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    simp [h0]
  have hR0 : pderiv v R = 0 := by
    rw [hP0, zero_mul] at hpd_eq
    exact (mul_eq_zero.mp hpd_eq.symm).resolve_left hP_ne
  constructor
  · apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro m hm
    by_contra hpos
    have h1 : m v = 1 := by have hle := (monomial_le_degreeOf v hm).trans hP_deg; omega
    have hc := congrArg (fun F ↦ F.coeff (m - Finsupp.single v 1)) hP0
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hc
    have hadd : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext u
      by_cases huv : u = v
      · subst huv; simp [h1]
      · simp [huv]
    rw [hadd] at hc; simp [h1] at hc; exact mem_support_iff.mp hm hc
  · apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro m hm
    by_contra hpos
    have h1 : m v = 1 := by have hle := (monomial_le_degreeOf v hm).trans hR_deg; omega
    have hc := congrArg (fun F ↦ F.coeff (m - Finsupp.single v 1)) hR0
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hc
    have hadd : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext u
      by_cases huv : u = v
      · subst huv; simp [h1]
      · simp [huv]
    rw [hadd] at hc; simp [h1] at hc; exact mem_support_iff.mp hm hc

private theorem exists_rename_w23V_sw3 {F : MvPolynomial (Vertex 4) K}
    (hdeg : ∀ v : Vertex 4, v = top4V ∨ v = bot4V ∨ (∃ p : Fin 4, v = singV p) → F.degreeOf v = 0) :
    ∃ p : MvPolynomial (Fin 10) K, rename w23V p = F := by
  classical
  let proj : Vertex 4 → MvPolynomial (Fin 10) K := fun v ↦
    match w23Idx v with | some k => X k | none => 0
  refine ⟨aeval proj F, ?_⟩
  have hcomp (v : Vertex 4) (hv : w23Idx v ≠ none) : rename w23V (proj v) = X v := by
    obtain ⟨k, rfl⟩ := w23Idx_ne_none_exists v hv; simp [proj, w23Idx_w23V k]
  conv_lhs => arg 2; rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [aeval_monomial, algebraMap_eq, map_mul, rename_C, Finsupp.prod, map_prod,
    monomial_eq, Finsupp.prod]
  congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv_ne : w23Idx v ≠ none := by
    intro hnone
    have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle := (monomial_le_degreeOf v hs).trans_eq (hdeg v ((w23Idx_none_iff v).mp hnone))
    omega
  rw [map_pow, hcomp v hv_ne]

private theorem isHomogeneous_of_rename_w23V_sw3 {p : MvPolynomial (Fin 10) K} {d : ℕ}
    (h : (rename w23V p).IsHomogeneous d) : p.IsHomogeneous d := by
  intro s hs
  have hs' : (rename w23V p).coeff (Finsupp.mapDomain w23V s) ≠ 0 := by
    rw [coeff_rename_mapDomain w23V w23V_injective]; exact hs
  have hsum := h hs'
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hsum ⊢
  rwa [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum

private theorem degreeOf_of_rename_w23V_sw3 {p : MvPolynomial (Fin 10) K} (k : Fin 10) :
    p.degreeOf k ≤ (rename w23V p).degreeOf (w23V k) := by
  rw [degreeOf_le_iff]; intro s hs
  have hs' : Finsupp.mapDomain w23V s ∈ (rename w23V p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain w23V w23V_injective]; exact mem_support_iff.mp hs
  have hle := monomial_le_degreeOf (w23V k) hs'
  have heq : (Finsupp.mapDomain w23V s) (w23V k) = s k := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_eq_single k]
    · simp
    · intro b _ hb; rw [Finsupp.single_apply]; exact ite_eq_right fun h ↦ absurd (w23V_injective h) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [heq] at hle

private theorem isRelPrime_of_rename_w23V_sw3 {p r : MvPolynomial (Fin 10) K}
    (hRP : IsRelPrime (rename w23V p) (rename w23V r)) : IsRelPrime p r := by
  let proj : Vertex 4 → MvPolynomial (Fin 10) K := fun v ↦
    match w23Idx v with | some k => X k | none => 0
  have hleft_inv (f : MvPolynomial (Fin 10) K) : aeval proj (rename w23V f) = f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a k ih =>
      rw [map_mul, map_mul, ih, rename_X, aeval_X]; dsimp only [proj]; rw [w23Idx_w23V k]
  intro d hdp hdr
  obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp (hRP (map_dvd (rename w23V) hdp) (map_dvd (rename w23V) hdr))
  refine isUnit_iff_exists_inv.mpr ⟨aeval proj u, ?_⟩
  have h1 := congrArg (aeval proj) hu_eq
  rw [map_mul, map_one, hleft_inv] at h1; exact h1

set_option maxHeartbeats 600000 in
private theorem isRelPrime_aeval_A10Poly_sw3 [Infinite K] {g : Fin 4 → K}
    (hg : ∀ q : Fin 4, g q ≠ 0) (i : Fin 5) {p r : MvPolynomial (Fin 10) K} (hRP : IsRelPrime p r) :
    IsRelPrime (aeval (A10Poly g i) p) (aeval (A10Poly g i) r) := by
  let invPoly : Fin 10 → MvPolynomial (Fin 10) K := fun k ↦
    ∑ s : Fin 10, C (A10MatInv g i (e10 s) k) * X s
  have heval_inv (y : Fin 10 → K) (k : Fin 10) : eval y (invPoly k) = A10MatInv g i y k := by
    dsimp only [invPoly]; rw [map_sum]
    have hlin : A10MatInv g i y k = ∑ s : Fin 10, A10MatInv g i (e10 s) k * y s := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      fin_cases i <;> fin_cases k <;> dsimp [A10MatInv, e10] <;> ring
    rw [hlin]; refine Finset.sum_congr rfl fun s _ ↦ by simp [eval_C, eval_X]
  have hcomp_left (f : MvPolynomial (Fin 10) K) :
      aeval invPoly (aeval (A10Poly g i) f) = f := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [eval_aeval_sw3, eval_aeval_sw3]
    have harg : (fun s ↦ eval (fun t ↦ eval y (invPoly t)) (A10Poly g i s)) = y := by
      funext k
      have hfn : (fun t ↦ eval y (invPoly t)) = A10MatInv g i y := funext (heval_inv y)
      rw [hfn, eval_A10Poly_sw3, A10Mat_A10MatInv hg i y]
    rw [harg]
  have hcomp_right (f : MvPolynomial (Fin 10) K) :
      aeval (A10Poly g i) (aeval invPoly f) = f := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_aeval_sw3, eval_aeval_sw3]
    have harg : (fun s ↦ eval (fun t ↦ eval x (A10Poly g i t)) (invPoly s)) = x := by
      funext k
      have hfn : (fun t ↦ eval x (A10Poly g i t)) = A10Mat g i x := funext (fun t ↦ eval_A10Poly_sw3 g i x t)
      rw [hfn, heval_inv, A10MatInv_A10Mat hg i x]
    rw [harg]
  intro d hdp hdr
  have hd_p : aeval invPoly d ∣ p := by rw [← hcomp_left p]; exact map_dvd (aeval invPoly) hdp
  have hd_r : aeval invPoly d ∣ r := by rw [← hcomp_left r]; exact map_dvd (aeval invPoly) hdr
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hRP hd_p hd_r)
  refine isUnit_iff_exists_inv.mpr ⟨aeval (A10Poly g i) u, ?_⟩
  have h1 := congrArg (aeval (A10Poly g i)) hu
  rw [map_mul, map_one, hcomp_right] at h1; exact h1

private theorem isHomogeneous_aeval_A10Poly_sw3 {g : Fin 4 → K} (i : Fin 5)
    {p : MvPolynomial (Fin 10) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (aeval (A10Poly g i) p).IsHomogeneous d := by
  have hlin (k : Fin 10) : (A10Poly g i k).IsHomogeneous 1 := by
    unfold A10Poly linPoly10
    refine IsHomogeneous.sum Finset.univ _ _ fun r _ ↦ ?_
    simpa using (isHomogeneous_C (σ := Fin 10) (A10Mat g i (e10 r) k)).mul (isHomogeneous_X K r)
  conv_lhs => rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum p.support _ _ fun s hs ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  have hsum : s.sum (fun _ e ↦ e) = d := by
    have h := hp (mem_support_iff.mp hs)
    simpa only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] using h
  have hprod : (s.prod fun k e ↦ A10Poly g i k ^ e).IsHomogeneous d := by
    rw [← hsum, Finsupp.prod, Finsupp.sum]
    have hgen : ∀ (t : Finset (Fin 10)),
        (∏ k ∈ t, A10Poly g i k ^ s k).IsHomogeneous (∑ k ∈ t, s k) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using isHomogeneous_one (Fin 10) K
      | cons a t ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have hpow : (A10Poly g i a ^ s a).IsHomogeneous (s a) := by simpa using (hlin a).pow (s a)
        exact hpow.mul ih
    exact hgen s.support
  simpa using (isHomogeneous_C (σ := Fin 10) (p.coeff s)).mul hprod

private theorem eq_C_mul_of_dvd_same_deg_sw3 {σ : Type*} {F G : MvPolynomial σ K} {d : ℕ}
    (hF_ne : F ≠ 0) (hG_ne : G ≠ 0) (hF_hom : F.IsHomogeneous d) (hG_hom : G.IsHomogeneous d)
    (hdvd : F ∣ G) : ∃ c : K, c ≠ 0 ∧ G = C c * F := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hG_ne (by rw [hQ, h0, mul_zero])
  obtain ⟨dQ, hQ_hom⟩ := isHomogeneous_of_dvd_sw3 hG_hom hG_ne ⟨F, by rw [hQ, mul_comm]⟩
  have hmul_hom : G.IsHomogeneous (d + dQ) := by rw [hQ]; exact hF_hom.mul hQ_hom
  have hdQ0 : dQ = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, G.coeff s ≠ 0 := by
      by_contra hall; push Not at hall; exact hG_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero]; exact hall t)
    have h1 := hG_hom hs; have h2 := hmul_hom hs; omega
  rw [hdQ0] at hQ_hom
  have hQC := isHomogeneous_zero_eq_C_sw3 hQ_hom
  refine ⟨Q.coeff 0, ?_, ?_⟩
  · intro h0; apply hQ_ne; rw [hQC, h0, map_zero]
  · calc G = F * Q := hQ
      _ = Q * F := mul_comm _ _
      _ = C (Q.coeff 0) * F := by rw [← hQC]

private theorem eval_allDegA_sw3 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA Q) =
      eval ![x₁, x₂, t] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, t] (allDegGamma Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_allDegB_sw3 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB Q) =
      eval ![x₁, x₂, t] (allDegBeta Q) * x₀ + eval ![x₁, x₂, t] (allDegDelta Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_layer_A_sw3 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ x₃ t : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) (pderiv top4V Q) =
      eval ![x₀, x₁, x₂, x₃] (allDegA Q) := by
  have h0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) (pderiv top4V Q) =
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) := by
    have hpd0 : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    rw [(pderiv top4V Q).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    have hne : v ≠ top4V := fun heq ↦ by
      subst heq; exact Finsupp.mem_support_iff.mp hv
        (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hpd0))
    have hle := Cube.CountingCompletion.weight_le v
    have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hne (eq_top4V_of_wt4_sw3 v h4)
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with
      h | h | h | h <;> simp [topProfile, h]
  rw [h0, ← eval_topA]
  exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1

private theorem eval_layer_B_sw3 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ x₃ t : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) (killVarBT top4V Q) =
      eval ![x₀, x₁, x₂, x₃] (allDegB Q) := by
  rw [eval_killVarBT]
  have hu0 : update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) top4V 0 = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
    · have hle := Cube.CountingCompletion.weight_le v
      have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_sw3 v h4)
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with
        h | h | h | h <;> simp [hv, topProfile, h]
  rw [hu0, ← eval_topB]
  exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).2

private theorem s2_layered_setup_sw3
    {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hαm : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hAx : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    (∀ m : Fin 5, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0) ∧
    (∀ i : Fin 5, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i = layU Q x₀ x₁ x₂ x₃) ∧
    eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 ∧
    eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  have hmid : midTriple x = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hlow (m : Fin 5) : lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      simp [lower4, ext0, wt_ins_false_top4V_sw3 m, topProfile, show Cube.weight top4V = 4 by decide]
    · simp only [lower4, ext0, layB, w3PerturbInit, wt_ins_false_eq_sw3 m v]
      have hle := Cube.CountingCompletion.weight_le v
      have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_sw3 v h4)
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 by omega) with h | h | h | h <;> simp [topProfile, h]
  have hreg (m : Fin 5) : eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    rw [hlow m, eval_layer_A_sw3 hMA]; exact hAx
  have hφ : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m; unfold lowVal
    rw [hlow m, eval_layer_A_sw3 hMA, eval_layer_B_sw3 hMA]
    have hN' := hAx; rw [eval_allDegA_sw3] at hN' ⊢; rw [eval_allDegB_sw3]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    have hφ_eq : φ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q) := by
      dsimp only [φ, x4Val]; rw [hmid]
    rw [hφ_eq, div_eq_div_iff hN' hαm]; linear_combination (-1 : K) * hd
  have hU (i : Fin 5) : upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    rw [hφ]
    funext v
    have hw := wt_ins_true_eq_succ_sw3 i v
    have hle := Cube.CountingCompletion.weight_le v
    unfold upLimB layU topProfile
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · rw [dite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4)]
      simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4)]
      simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4)]
      simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_right (by omega : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4),
        ite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4)]
      simp [h, φ, x]
    · rw [dite_eq_right (by omega : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4),
        ite_eq_right (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 4)]
      simp [h]
  have hshift : shift4Val Q x = ![x₁, x₂, x₃, φ] := rfl
  have hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hαm
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαx
    rw [hA1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_A_sw3 hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαx)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαx
    rw [hB1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_B_sw3 hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαx)
  exact ⟨hreg, hU, hAU, hBU⟩

private theorem degreeOf_shift_homog_le_sw3 {F : MvPolynomial (Vertex 4) K}
    (hMA : ∀ u : Vertex 4, F.degreeOf u ≤ 1) (U : Vertex 4 → K) (k : ℕ) (u : Vertex 4) :
    (homogPartBT k (shiftPolyBT U F)).degreeOf u ≤ 1 := by
  rw [degreeOf_le_iff]; intro s hs
  rw [mem_support_iff, coeff_homogPartBT] at hs
  split_ifs at hs with h
  · refine (monomial_le_degreeOf u (mem_support_iff.mpr hs)).trans ?_
    unfold shiftPolyBT; conv_lhs => rw [F.as_sum]; rw [eval₂_sum]
    refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [eval₂_monomial]; refine (degreeOf_mul_le u _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    refine (degreeOf_prod_le u _ _).trans ?_
    have hm1 : m u ≤ 1 := (monomial_le_degreeOf u hm).trans (hMA u)
    calc ∑ v ∈ m.support, ((X v + C (U v) : MvPolynomial (Vertex 4) K) ^ m v).degreeOf u
        ≤ ∑ v ∈ m.support, m v * (X v + C (U v) : MvPolynomial (Vertex 4) K).degreeOf u :=
          Finset.sum_le_sum fun v _ ↦ degreeOf_pow_le u (X v + C (U v)) (m v)
      _ ≤ ∑ v ∈ m.support, if v = u then m u else 0 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          by_cases hvu : v = u
          · subst hvu; rw [ite_eq_left rfl]
            have h1 : (X v + C (U v)).degreeOf v ≤ 1 :=
              (degreeOf_add_le v _ _).trans (max_le (by rw [degreeOf_X, ite_eq_left rfl]) (by rw [degreeOf_C]; omega))
            exact (Nat.mul_le_mul_left _ h1).trans_eq (mul_one _)
          · rw [ite_eq_right hvu]
            have h0 : (X v + C (U v)).degreeOf u = 0 := by
              apply Nat.eq_zero_of_le_zero
              refine (degreeOf_add_le u _ _).trans (max_le ?_ ?_)
              · rw [degreeOf_X, ite_eq_right (Ne.symm hvu)]
              · rw [degreeOf_C]
            rw [h0, mul_zero]
      _ ≤ m u := by
          by_cases hmem : u ∈ m.support
          · rw [Finset.sum_ite_eq' m.support u (fun _ ↦ m u), ite_eq_left hmem]
          · rw [Finset.sum_ite_eq' m.support u (fun _ ↦ m u), ite_eq_right hmem]; omega
      _ ≤ 1 := hm1
  · exact absurd rfl hs

private theorem degreeOf_shift_homog_zero_sw3 {F : MvPolynomial (Vertex 4) K} {u : Vertex 4}
    (h0 : F.degreeOf u = 0) (U : Vertex 4 → K) (k : ℕ) :
    (homogPartBT k (shiftPolyBT U F)).degreeOf u = 0 := by
  apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro s hs
  rw [mem_support_iff, coeff_homogPartBT] at hs
  split_ifs at hs with h
  · have hle_sh : (shiftPolyBT U F).degreeOf u ≤ 0 := by
      unfold shiftPolyBT; conv_lhs => rw [F.as_sum]; rw [eval₂_sum]
      refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      rw [eval₂_monomial]; refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add, Finsupp.prod]
      have hm0 : m u = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf u hm).trans_eq h0)
      refine (degreeOf_prod_le u _ _).trans (Finset.sum_nonpos fun v hv ↦ ?_)
      have hne_v : v ≠ u := fun heq ↦ by subst heq; exact Finsupp.mem_support_iff.mp hv hm0
      have hle1 := degreeOf_pow_le u (X v + C (U v)) (m v)
      have h0v : (X v + C (U v)).degreeOf u = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine (degreeOf_add_le u _ _).trans (max_le ?_ ?_)
        · rw [degreeOf_X, ite_eq_right hne_v.symm]
        · rw [degreeOf_C]
      rw [h0v, mul_zero] at hle1; omega
    exact (monomial_le_degreeOf u (mem_support_iff.mpr hs)).trans hle_sh
  · exact absurd rfl hs

private theorem pderiv_rename_w23V_sw3 (P : MvPolynomial (Fin 10) K) (k : Fin 10) :
    pderiv (w23V k) (rename w23V P) = rename w23V (pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : w23V j ≠ w23V k := fun h ↦ hjk (w23V_injective h)
      simp [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hne]

private theorem rename_w23V_P1Poly_eq_linFormV [Infinite K] (g : Fin 4 → K) :
    rename w23V (P1Poly g) = linFormV (w3Cov15 g 0) := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_rename, eval_linFormV, sum_w3Cov15_eq]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  unfold P1Poly; simp only [map_sum, map_mul, eval_C, eval_X]
  rfl

private theorem P1Poly_ne_w2Free {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0) :
    (P1Poly g).degreeOf 0 ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (e10 0)) (show pderiv 0 (P1Poly g) = 0 by
    ext m; rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv]
    have hc : (P1Poly g).coeff (m + Finsupp.single 0 1) = 0 := by
      by_contra hne
      have hle := (monomial_le_degreeOf 0 (mem_support_iff.mpr hne)).trans_eq h0
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    simp [hc])
  rw [map_zero] at h1
  have hv : eval (e10 0) (pderiv 0 (P1Poly g)) = -(g 0 * g 1) := by
    unfold P1Poly
    rw [map_sum, Finset.sum_eq_single (0 : Fin 10)]
    · simp [uCov10, Derivation.leibniz, pderiv_C, pderiv_X_self]
    · intro k _ hk; simp [Derivation.leibniz, pderiv_C, pderiv_X_of_ne hk.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hv] at h1
  exact neg_ne_zero.mpr (mul_ne_zero (hg 0) (hg 1)) h1

private theorem P2Poly_ne_w2Free {g₀ : K} (hg₀ : g₀ ≠ 0) :
    (P2Poly g₀).degreeOf 0 ≠ 0 := by
  intro h0
  have hcongr : eval (fun k : Fin 10 ↦ if k = 0 ∨ k = 9 then (1 : K) else 0) (P2Poly g₀) =
      eval (fun k : Fin 10 ↦ if k = 9 then (1 : K) else 0) (P2Poly g₀) := by
    rw [(P2Poly g₀).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun heq ↦ by
      subst heq
      have hle := (monomial_le_degreeOf 0 hs).trans_eq h0
      exact Finsupp.mem_support_iff.mp hk (Nat.eq_zero_of_le_zero hle)
    simp [hk0]
  have h1 : eval (fun k : Fin 10 ↦ if k = 0 ∨ k = 9 then (1 : K) else 0) (P2Poly g₀) = -g₀ := by
    simp [P2Poly]
  have h2 : eval (fun k : Fin 10 ↦ if k = 9 then (1 : K) else 0) (P2Poly g₀) = 0 := by
    simp [P2Poly]
  rw [h1, h2] at hcongr
  exact neg_ne_zero.mpr hg₀ hcongr

private theorem P2AltPoly_ne_w2Free {g₀ : K} (hg₀ : g₀ ≠ 0) :
    (P2AltPoly g₀).degreeOf 0 ≠ 0 := by
  intro h0
  have hcongr : eval (fun k : Fin 10 ↦ if k = 0 ∨ k = 9 then (1 : K) else 0) (P2AltPoly g₀) =
      eval (fun k : Fin 10 ↦ if k = 9 then (1 : K) else 0) (P2AltPoly g₀) := by
    rw [(P2AltPoly g₀).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun heq ↦ by
      subst heq
      have hle := (monomial_le_degreeOf 0 hs).trans_eq h0
      exact Finsupp.mem_support_iff.mp hk (Nat.eq_zero_of_le_zero hle)
    simp [hk0]
  have h1 : eval (fun k : Fin 10 ↦ if k = 0 ∨ k = 9 then (1 : K) else 0) (P2AltPoly g₀) = g₀ := by
    simp [P2AltPoly]
  have h2 : eval (fun k : Fin 10 ↦ if k = 9 then (1 : K) else 0) (P2AltPoly g₀) = 0 := by
    simp [P2AltPoly]
  rw [h1, h2] at hcongr
  exact hg₀ hcongr

private theorem eval_A10Mat_P1Poly_eq_sw3 (g : Fin 4 → K) (i j : Fin 5) (x : Fin 10 → K) :
    eval (A10Mat g i x) (P1Poly g) = eval (A10Mat g j x) (P1Poly g) := by
  have h (m : Fin 5) : eval (A10Mat g m x) (P1Poly g) =
      ∑ k : Fin 10, uCov10 g k * A10Mat g m x k := by
    unfold P1Poly; simp only [map_sum, map_mul, eval_C, eval_X]
  rw [h i, h j, uCov10_dot_A10Mat g i x, uCov10_dot_A10Mat g j x]

private theorem eval_A10Mat_P2Poly_eq_sw3 {g : Fin 4 → K}
    (hg01 : g 0 = g 1) (hg12 : g 1 = g 2) (hg23 : g 2 = g 3)
    (i j : Fin 5) (x : Fin 10 → K) :
    eval (A10Mat g i x) (P2Poly (g 0)) = eval (A10Mat g j x) (P2Poly (g 0)) := by
  have hg1 : g 1 = g 0 := hg01.symm
  have hg2 : g 2 = g 0 := by rw [← hg12, hg1]
  have hg3 : g 3 = g 0 := by rw [← hg23, hg2]
  have h (m : Fin 5) : eval (A10Mat g m x) (P2Poly (g 0)) = eval (A10Mat g 0 x) (P2Poly (g 0)) := by
    fin_cases m <;>
      (simp only [P2Poly, A10Mat, map_add, map_sub, map_mul, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue];
       try (rw [hg1, hg2, hg3]; ring))
  rw [h i, h j]

private theorem eval_A10Mat_P2AltPoly_eq_sw3 {g : Fin 4 → K}
    (hg1 : g 1 = -g 0) (hg2 : g 2 = g 0) (hg3 : g 3 = -g 0)
    (i j : Fin 5) (x : Fin 10 → K) :
    eval (A10Mat g i x) (P2AltPoly (g 0)) = eval (A10Mat g j x) (P2AltPoly (g 0)) := by
  have h (m : Fin 5) : eval (A10Mat g m x) (P2AltPoly (g 0)) = eval (A10Mat g 0 x) (P2AltPoly (g 0)) := by
    fin_cases m <;>
      (simp only [P2AltPoly, A10Mat, map_add, map_sub, map_mul, map_neg, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue];
       try (rw [hg1, hg2, hg3]; ring))
  rw [h i, h j]

/-! ### Section 3: Main Unconditional All-`W₃` (`W₁ = 0`) Exclusions Inside `Sing` -/

set_option maxHeartbeats 2500000 in
/-- **Main Unconditional Exclusion of `W₃`-Only (`W₁ = 0, W₂ = 0`) Inside `Sing`:**
Works for **ALL** `g : Fin 4 → K` with `∀ q, g q ≠ 0` (BOTH `∑ g ≠ 0` and `∑ g = 0`!), with ZERO
`hDr_van3` and ZERO `FlatBot` hypotheses! -/
theorem false_of_w3Only_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW3 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    False := by
  classical
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  set b := layB (x 0) (x 1) (x 2) (x 3) with hb_def
  set U := layU Q (x 0) (x 1) (x 2) (x 3) with hU_def
  have hx' : ![x 0, x 1, x 2, x 3] = x := by funext l; fin_cases l <;> rfl
  have hmid : ![x 1, x 2, x 3] = midTriple x := by funext l; fin_cases l <;> rfl
  obtain ⟨hreg, hU_all, hAU, hBU⟩ := s2_layered_setup_sw3 hC hΔ hA1 hB1
    (by rwa [hmid]) (by rwa [hx'])
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, (0 : K) * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
    intro η i q; simp [hW3 η i q]
  have hsurj : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ w : Vertex 4 → K, w top4V = 0 →
      ∃ η : Vertex 5 → K, tauUp Q b η i = w := fun i _ w hw ↦ by
    obtain ⟨η, hη⟩ := surj_all_of_allW3 Q b 0 g hg hW23 i w
    refine ⟨η, funext fun v ↦ ?_⟩
    by_cases hv : v = top4V
    · subst hv; rw [tauUp_top, hw]
    · exact hη v hv
  have hbot_mem : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure Finset.univ Q b :=
    bot4V_mem_kerImgClosure_of_allW3 Q b 0 g hW23
  have hsing_mem (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure Finset.univ Q b := by
    have hvw0 (u : Vertex 5) (j i : Fin 5) : vw2Vec g (0 : Fin 6 → K) u j i = 0 := by
      have hsp (m : Fin 5) : w3Spill (0 : Fin 6 → K) u m = 0 := by
        funext k; fin_cases k <;> simp [w3Spill, w3SpillQ]
      unfold vw2Vec; rw [hsp i, hsp j]
      funext k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [T10, A10Mat, A10MatInv]
    fin_cases p
    · have hr : Fin.removeNth (0 : Fin 5) (![true, true, false, false, false] : Vertex 5) = singV 0 := by decide
      have h := w1Lift_mem_kerImgClosure_of_allW3 Q b 0 g hg hW23
        (u₅ := ![true, true, false, false, false]) (j := 2) (i := 0) (by decide) (by decide) (by decide)
      rwa [hr, hvw0, embed10_zero, add_zero] at h
    · have hr : Fin.removeNth (0 : Fin 5) (![true, false, true, false, false] : Vertex 5) = singV 1 := by decide
      have h := w1Lift_mem_kerImgClosure_of_allW3 Q b 0 g hg hW23
        (u₅ := ![true, false, true, false, false]) (j := 1) (i := 0) (by decide) (by decide) (by decide)
      rwa [hr, hvw0, embed10_zero, add_zero] at h
    · have hr : Fin.removeNth (0 : Fin 5) (![true, false, false, true, false] : Vertex 5) = singV 2 := by decide
      have h := w1Lift_mem_kerImgClosure_of_allW3 Q b 0 g hg hW23
        (u₅ := ![true, false, false, true, false]) (j := 1) (i := 0) (by decide) (by decide) (by decide)
      rwa [hr, hvw0, embed10_zero, add_zero] at h
    · have hr : Fin.removeNth (0 : Fin 5) (![true, false, false, false, true] : Vertex 5) = singV 3 := by decide
      have h := w1Lift_mem_kerImgClosure_of_allW3 Q b 0 g hg hW23
        (u₅ := ![true, false, false, false, true]) (j := 1) (i := 0) (by decide) (by decide) (by decide)
      rwa [hr, hvw0, embed10_zero, add_zero] at h
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦
      hAx (by rw [← hx', ← eval_layer_A_sw3 hMA (x 0) (x 1) (x 2) (x 3) 0, h0, map_zero])))
  set a : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexA hm hne
  have ha1 : 1 ≤ a := by
    by_contra h0; have ha0 : a = 0 := by omega
    rw [ha0] at hLa_ne; exact hLa_ne (homogPart_zero_shift_eq_zero _ U hAU)
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V Q)) with hL_def
  set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c Q))
  have hH0 (c : K) : H c 0 = 0 := by
    apply homogPart_zero_shift_eq_zero; rw [hU_def]
    simp only [topAt, map_add, map_mul, eval_C, hAU, hBU, mul_zero, add_zero]
  have hpd_top_deg (u : Vertex 4) : (pderiv top4V Q).degreeOf u ≤ 1 := by
    rw [degreeOf_le_iff]; intro t ht
    rw [mem_support_iff, MvPolynomial.coeff_pderiv] at ht
    have hne : Q.coeff (t + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ ht (by simp [h0])
    exact (le_add_of_nonneg_right (Nat.zero_le _)).trans
      ((monomial_le_degreeOf u (mem_support_iff.mpr hne)).trans (hMA u))
  have hpd_top_zero : (pderiv top4V Q).degreeOf top4V = 0 := by
    apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro t ht
    rw [mem_support_iff, MvPolynomial.coeff_pderiv] at ht
    have hne : Q.coeff (t + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ ht (by simp [h0])
    have hle := (monomial_le_degreeOf top4V (mem_support_iff.mpr hne)).trans (hMA top4V)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  have hL_deg0 : L.degreeOf top4V = 0 := degreeOf_shift_homog_zero_sw3 hpd_top_zero U a
  have hL_top_upd (w : Vertex 4 → K) : eval w L = eval (update w top4V 0) L := by
    rw [L.as_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1; refine Finsupp.prod_congr fun u hu ↦ ?_
    have hne : u ≠ top4V := fun heq ↦ by
      subst heq; exact Finsupp.mem_support_iff.mp hu
        (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hL_deg0))
    rw [update_of_ne hne]
  have hL_deg (u : Vertex 4) : L.degreeOf u ≤ 1 := degreeOf_shift_homog_le_sw3 hpd_top_deg U a u
  have hH_deg (c : K) (k : ℕ) (u : Vertex 4) : (H c k).degreeOf u ≤ 1 := by
    refine degreeOf_shift_homog_le_sw3 (fun v ↦ ?_) U k u
    unfold topAt
    refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
    refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]; exact hpd_top_deg v
  have hL_nz : ∀ j : Fin 5, ∃ η : Vertex 5 → K, eval (tauUp Q b η j) L ≠ 0 := by
    intro j
    obtain ⟨w, hw⟩ : ∃ w : Vertex 4 → K, eval w L ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hLa_ne (MvPolynomial.funext fun w ↦ by rw [map_zero]; exact hall w)
    obtain ⟨η, hη⟩ := hsurj j (Finset.mem_univ j) (update w top4V 0) (update_self top4V 0 w)
    exact ⟨η, by rw [hη, ← hL_top_upd w]; exact hw⟩
  -- Power series setup:
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
  have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 (η : Vertex 5 → K) (i : Fin 5) (w : Vertex 4) :
      PowerSeries.coeff 0 (f η i w) = U w := by
    have h := congrFun (coeff_zero_offUpSer Q b η i) w
    dsimp only [f]; rw [h, hlim, hU_all i]
  have hf1 (η : Vertex 5 → K) (i : Fin 5) :
      (fun w ↦ PowerSeries.coeff 1 (f η i w)) = tauUp Q b η i :=
    funext fun w ↦ coeff_one_upSer Q b hreg η i w
  have hser (η : Vertex 5 → K) (i j : Fin 5) :
      eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η j) (pderiv top4V Q) =
      eval₂ PowerSeries.C (f η j) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η i) (pderiv top4V Q) :=
    off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i j
  have hpair_of (c : K) (k : ℕ) (hk : ∀ m < k, H c m = 0) :
      ∀ i j : Fin 5, ∀ η : Vertex 5 → K,
        eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) L := by
    intro i j η
    have h := lowestPart_degSlope_order Q c U k a hk hAmin (f η i) (f η j)
      (hf0 η i) (hf0 η j) (hser η i j)
    rw [hf1, hf1] at h; exact h
  -- `Dr` setup:
  set rBT := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
  set DrBT := homogPartBT rBT (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  have hr2 : 2 ≤ rBT := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
  have hDr_bot : DrBT.degreeOf bot4V = 0 :=
    degreeOf_shift_homog_zero_sw3 (botTopDisc_degreeOf_bot_top_sw3 hMA).1 _ rBT
  have hDr_top : DrBT.degreeOf top4V = 0 :=
    degreeOf_shift_homog_zero_sw3 (botTopDisc_degreeOf_bot_top_sw3 hMA).2 _ rBT
  -- Core classification step: every leading `H c k ≠ 0` satisfies `k = a ∧ ∃ ρ ≠ 0, H c k = C ρ * L`!
  have hclass (c : K) (k : ℕ) (hk : ∀ m < k, H c m = 0) (hHk_ne : H c k ≠ 0) :
      k = a ∧ ∃ ρ : K, ρ ≠ 0 ∧ H c k = C ρ * L := by
    have hkpos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hHk_ne; exact hHk_ne (hH0 c)
    have hpair := hpair_of c k hk
    let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
    obtain ⟨H₀, L₀, hH_fac, hL_fac, hgcd_u⟩ := extract_gcd (H c k) L
    set D : MvPolynomial (Vertex 4) K := gcd (H c k) L
    have hD_ne : D ≠ 0 := fun h0 ↦ hLa_ne (by rw [hL_fac, h0, zero_mul])
    have hH0_ne : H₀ ≠ 0 := fun h0 ↦ hHk_ne (by rw [hH_fac, h0, mul_zero])
    have hL0_ne : L₀ ≠ 0 := fun h0 ↦ hLa_ne (by rw [hL_fac, h0, mul_zero])
    have hRP : IsRelPrime H₀ L₀ := gcd_isUnit_iff_isRelPrime.mp hgcd_u
    have hH_hom : (H c k).IsHomogeneous k := homogPartBT_isHomogeneous k _
    have hL_hom : L.IsHomogeneous a := homogPartBT_isHomogeneous a _
    obtain ⟨dH, hH0_hom⟩ := isHomogeneous_of_dvd_sw3 hH_hom hHk_ne ⟨D, by rw [hH_fac, mul_comm]⟩
    obtain ⟨dL, hL0_hom⟩ := isHomogeneous_of_dvd_sw3 hL_hom hLa_ne ⟨D, by rw [hL_fac, mul_comm]⟩
    have hH0_deg (u : Vertex 4) : H₀.degreeOf u ≤ 1 := by
      have heq := MvPolynomial.degreeOf_mul_eq (n := u) hD_ne hH0_ne
      rw [← hH_fac] at heq; have hle := hH_deg c k u; omega
    have hL0_deg (u : Vertex 4) : L₀.degreeOf u ≤ 1 := by
      have heq := MvPolynomial.degreeOf_mul_eq (n := u) hD_ne hL0_ne
      rw [← hL_fac] at heq; have hle := hL_deg u; omega
    have hSURJ_univ : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q b η i v = w v := fun i _ w ↦ surj_all_of_allW3 Q b 0 g hg hW23 i w
    have hinv_e (v : Vertex 4) (hv : v = top4V ∨ v = bot4V ∨ (∃ p : Fin 4, v = singV p)) :
        ∀ (w : Vertex 4 → K) (t : K),
          eval (w + t • Pi.single v 1) H₀ * eval w L₀ =
            eval w H₀ * eval (w + t • Pi.single v 1) L₀ := by
      have hinv_HL : ∀ (w : Vertex 4 → K) (t : K),
          eval (w + t • Pi.single v 1) (H c k) * eval w L =
            eval w (H c k) * eval (w + t • Pi.single v 1) L := by
        rcases hv with rfl | rfl | ⟨p, rfl⟩
        · intro w t
          have hupd (F : MvPolynomial (Vertex 4) K) (hF : ∀ u, eval u F = eval (update u top4V 0) F) :
              eval (w + t • Pi.single top4V 1) F = eval w F := by
            rw [hF (w + t • Pi.single top4V 1), hF w]
            refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun u ↦ ?_)
            by_cases hu : u = top4V
            · subst hu; simp
            · simp [hu]
          rw [hupd (H c k) (fun u ↦ eval_homogPart_topAt_update hMA c U u k), hupd L hL_top_upd]
        · intro w t
          exact invariant_of_mem_kerImgClosure b hLa_ne
            (fun u ↦ eval_homogPart_topAt_update hMA c U u k) hL_top_upd
            hSURJ_univ (fun i _ j _ η ↦ hpair i j η) (Submodule.smul_mem _ t hbot_mem) w
        · intro w t
          exact invariant_of_mem_kerImgClosure b hLa_ne
            (fun u ↦ eval_homogPart_topAt_update hMA c U u k) hL_top_upd
            hSURJ_univ (fun i _ j _ η ↦ hpair i j η) (Submodule.smul_mem _ t (hsing_mem p)) w
      intro w t
      let shiftT : Vertex 4 → MvPolynomial (Vertex 4) K :=
        fun u ↦ X u + C (t * (Pi.single v (1 : K) : Vertex 4 → K) u)
      have hev_shift (F : MvPolynomial (Vertex 4) K) (u : Vertex 4 → K) :
          eval u (aeval shiftT F) = eval (u + t • Pi.single v 1) F := by
        rw [eval_aeval_sw3]
        exact congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun r ↦ by simp [shiftT])
      have hpoly_HL : aeval shiftT (H c k) * L = H c k * aeval shiftT L := by
        refine MvPolynomial.funext fun u ↦ ?_; simp only [map_mul, hev_shift]; exact hinv_HL u t
      rw [hH_fac, hL_fac, map_mul, map_mul] at hpoly_HL
      have hshD_ne : aeval shiftT D ≠ 0 := fun h0 ↦ hD_ne (MvPolynomial.funext fun u ↦ by
        rw [map_zero]; have h := congrArg (MvPolynomial.eval (u - t • Pi.single v 1)) h0
        rw [hev_shift, sub_add_cancel, map_zero] at h; exact h)
      have hpoly_0 : aeval shiftT H₀ * L₀ = H₀ * aeval shiftT L₀ :=
        mul_left_cancel₀ (mul_ne_zero hshD_ne hD_ne) (by linear_combination hpoly_HL)
      simpa only [map_mul, hev_shift] using congrArg (MvPolynomial.eval w) hpoly_0
    have hdeg_zero (v : Vertex 4) (hv : v = top4V ∨ v = bot4V ∨ (∃ p : Fin 4, v = singV p)) :
        H₀.degreeOf v = 0 ∧ L₀.degreeOf v = 0 :=
      degreeOf_eq_zero_of_relPrime_inv_sw3 hH0_ne hRP (hH0_deg v) (hL0_deg v) (hinv_e v hv)
    obtain ⟨p, hp_eq⟩ := exists_rename_w23V_sw3 (fun v hv ↦ (hdeg_zero v hv).1)
    obtain ⟨r, hr_eq⟩ := exists_rename_w23V_sw3 (fun v hv ↦ (hdeg_zero v hv).2)
    have hp_ne : p ≠ 0 := fun h0 ↦ hH0_ne (by rw [← hp_eq, h0, map_zero])
    have hr_ne : r ≠ 0 := fun h0 ↦ hL0_ne (by rw [← hr_eq, h0, map_zero])
    have hp_hom : p.IsHomogeneous dH := isHomogeneous_of_rename_w23V_sw3 (by rwa [hp_eq])
    have hr_hom : r.IsHomogeneous dL := isHomogeneous_of_rename_w23V_sw3 (by rwa [hr_eq])
    have hp_MA (m : Fin 10) : p.degreeOf m ≤ 1 := (degreeOf_of_rename_w23V_sw3 m).trans (by rw [hp_eq]; exact hH0_deg _)
    have hr_MA (m : Fin 10) : r.degreeOf m ≤ 1 := (degreeOf_of_rename_w23V_sw3 m).trans (by rw [hr_eq]; exact hL0_deg _)
    have hRP_pr : IsRelPrime p r := isRelPrime_of_rename_w23V_sw3 (by rw [hp_eq, hr_eq]; exact hRP)
    -- Pull `hpair` back to `Fin 10 → K` via `embedEdge`!
    have hpair_10 (i : Fin 5) :
        aeval (A10Poly g i) p * aeval (A10Poly g 0) r =
          aeval (A10Poly g 0) p * aeval (A10Poly g i) r := by
      let τP : Fin 5 → Vertex 4 → MvPolynomial (Vertex 5) K := fun m v ↦
        ∑ S : Vertex 5, C (tauUp Q b (Pi.single S 1) m v) * X S
      have hev_τP (m : Fin 5) (η : Vertex 5 → K) (F : MvPolynomial (Vertex 4) K) :
          eval η (aeval (τP m) F) = eval (tauUp Q b η m) F := by
        rw [eval_aeval_sw3]
        refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun v ↦ ?_)
        dsimp only [τP]; rw [map_sum]
        have hdec : η = ∑ S : Vertex 5, η S • Pi.single S (1 : K) := by
          funext T; simp [Finset.sum_apply, Pi.single_apply]
        have hlin := congrFun (_root_.map_sum (tauUpLin Q b m)
          (fun S : Vertex 5 ↦ η S • Pi.single S (1 : K)) Finset.univ) v
        rw [← hdec, Finset.sum_apply] at hlin
        change tauUp Q b η m v = _ at hlin
        rw [hlin]; refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [map_mul, eval_C, eval_X, (tauUpLin Q b m).map_smul]
        change tauUp Q b (Pi.single S 1) m v * η S = η S * tauUp Q b (Pi.single S 1) m v; ring
      have hD_τ_ne (m : Fin 5) : aeval (τP m) D ≠ 0 := by
        obtain ⟨η, hη⟩ := hL_nz m; intro h0
        have h1 := congrArg (MvPolynomial.eval η) h0; rw [hev_τP, map_zero] at h1
        exact hη (by rw [hL_fac, map_mul, h1, zero_mul])
      have hpoly_5 : aeval (τP i) (H c k) * aeval (τP 0) L =
          aeval (τP 0) (H c k) * aeval (τP i) L :=
        MvPolynomial.funext fun η ↦ by simp only [map_mul, hev_τP]; exact hpair i 0 η
      rw [hH_fac, hL_fac, map_mul, map_mul, map_mul, map_mul] at hpoly_5
      have hpoly_50 : aeval (τP i) H₀ * aeval (τP 0) L₀ = aeval (τP 0) H₀ * aeval (τP i) L₀ :=
        mul_left_cancel₀ (mul_ne_zero (hD_τ_ne i) (hD_τ_ne 0)) (by linear_combination hpoly_5)
      refine MvPolynomial.funext fun e ↦ ?_
      have h := congrArg (MvPolynomial.eval (embedEdge e)) hpoly_50
      simp only [map_mul, hev_τP] at h
      have hev_p (m : Fin 5) : eval (tauUp Q b (embedEdge e) m) H₀ = eval (A10Mat g m e) p := by
        rw [← hp_eq, eval_rename]
        exact congrArg (fun f ↦ MvPolynomial.eval f p) (funext fun t ↦ by
          dsimp only [Function.comp_apply]
          rw [tauUp_embedEdge_eq Q b 0 g hW23 e m, embed10_apply_w23V])
      have hev_r (m : Fin 5) : eval (tauUp Q b (embedEdge e) m) L₀ = eval (A10Mat g m e) r := by
        rw [← hr_eq, eval_rename]
        exact congrArg (fun f ↦ MvPolynomial.eval f r) (funext fun t ↦ by
          dsimp only [Function.comp_apply]
          rw [tauUp_embedEdge_eq Q b 0 g hW23 e m, embed10_apply_w23V])
      rw [hev_p i, hev_r 0, hev_p 0, hev_r i] at h
      simpa only [map_mul, eval_aeval_sw3, eval_A10Poly_sw3] using h
    have hsemi_of {P₁ P₂ : MvPolynomial (Fin 10) K} {d₁ : ℕ} (hP₁_ne : P₁ ≠ 0) (hP₁_hom : P₁.IsHomogeneous d₁)
        (hRP12 : IsRelPrime P₁ P₂)
        (hpr : ∀ i : Fin 5, aeval (A10Poly g i) P₁ * aeval (A10Poly g 0) P₂ =
          aeval (A10Poly g 0) P₁ * aeval (A10Poly g i) P₂) :
        ∃ c₁ : Fin 5 → K, (∀ i, c₁ i ≠ 0) ∧
          ∀ i : Fin 5, aeval (A10Poly g i) P₁ = C (c₁ i) * aeval (A10Poly g 0) P₁ := by
      have hne_i (m : Fin 5) : aeval (A10Poly g m) P₁ ≠ 0 := fun h0 ↦ hP₁_ne (MvPolynomial.funext fun y ↦ by
        rw [map_zero]
        have h1 := congrArg (MvPolynomial.eval (A10MatInv g m y)) h0
        simpa only [eval_aeval_sw3, eval_A10Poly_sw3, A10Mat_A10MatInv hg m y, map_zero] using h1)
      have hex (i : Fin 5) : ∃ ci : K, ci ≠ 0 ∧ aeval (A10Poly g i) P₁ = C ci * aeval (A10Poly g 0) P₁ := by
        have hRP0 := isRelPrime_aeval_A10Poly_sw3 hg 0 hRP12
        have hdvd : aeval (A10Poly g 0) P₁ ∣ aeval (A10Poly g i) P₁ :=
          hRP0.dvd_of_dvd_mul_right ⟨aeval (A10Poly g i) P₂, hpr i⟩
        exact eq_C_mul_of_dvd_same_deg_sw3 (hne_i 0) (hne_i i)
          (isHomogeneous_aeval_A10Poly_sw3 0 hP₁_hom) (isHomogeneous_aeval_A10Poly_sw3 i hP₁_hom) hdvd
      choose c₁ hc₁ hceq using hex
      exact ⟨c₁, hc₁, hceq⟩
    obtain ⟨cp, hcp_ne, hcp_eq⟩ := hsemi_of hp_ne hp_hom hRP_pr hpair_10
    obtain ⟨cr, hcr_ne, hcr_eq⟩ := hsemi_of hr_ne hr_hom hRP_pr.symm
      (fun i ↦ by linear_combination -(hpair_10 i))
    have hcp := multiaffine_gamma_semiInv_classify_all hg hp_ne hp_hom hp_MA hcp_ne hcp_eq
    have hcr := multiaffine_gamma_semiInv_classify_all hg hr_ne hr_hom hr_MA hcr_ne hcr_eq
    -- Universal helper: from `H c k = D * rename w23V p`, `L = D * rename w23V r`, extract the
    -- `DrBT` identity in `Fin 10 → K` (`p, r` coprime!) and kill every non-constant `(p, r)`!
    have hDr_poly (i j : Fin 5) (η : Vertex 5 → K) :
        ∑ q : Fin 4,
          (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) (H c k)) -
            eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
          eval (lowEta η (i.succAbove q)) DrBT =
        ∑ q : Fin 4,
          (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) (H c k)) -
            eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
          eval (lowEta η (j.succAbove q)) DrBT :=
      dr_pair_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx ha1 hkpos hAmin c hk i j η
    -- Cancel `D(tau_i) * D(tau_j)` from `hDr_poly` to get the pure `(p, r)` `DrBT` identity!
    have hDr_pr (i j : Fin 5) (η : Vertex 5 → K) :
        ∑ q : Fin 4,
          (eval (A10Mat g j (fun t ↦ η (edgeV t))) r *
              eval (A10Mat g i (fun t ↦ η (edgeV t))) (pderiv ⟨q.1 + 6, by omega⟩ p) -
            eval (A10Mat g j (fun t ↦ η (edgeV t))) p *
              eval (A10Mat g i (fun t ↦ η (edgeV t))) (pderiv ⟨q.1 + 6, by omega⟩ r)) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) DrBT =
        ∑ q : Fin 4,
          (eval (A10Mat g i (fun t ↦ η (edgeV t))) r *
              eval (A10Mat g j (fun t ↦ η (edgeV t))) (pderiv ⟨q.1 + 6, by omega⟩ p) -
            eval (A10Mat g i (fun t ↦ η (edgeV t))) p *
              eval (A10Mat g j (fun t ↦ η (edgeV t))) (pderiv ⟨q.1 + 6, by omega⟩ r)) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) DrBT := by
      -- First notice `eval (tauUp Q b η m) (rename w23V F) = eval (A10Mat g m (fun t ↦ η (edgeV t))) F`
      -- for EVERY `η : Vertex 5 → K` because `W₁ = 0, W₂ = 0`!
      have hτ_w23 (m : Fin 5) (ζ : Vertex 5 → K) (t : Fin 10) :
          tauUp Q b ζ m (w23V t) = A10Mat g m (fun s ↦ ζ (edgeV s)) t := by
        have hsplit : ζ = embedEdge (fun s ↦ ζ (edgeV s)) +
            (fun S ↦ if Cube.weight S = 3 then 0 else ζ S) := by
          funext S; simp only [Pi.add_apply]
          by_cases h3 : Cube.weight S = 3
          · rw [ite_eq_left h3, add_zero]
            obtain ⟨s, rfl⟩ := exists_edgeV_of_wt3_sw3 S h3
            rw [embedEdge_apply_edgeV]
          · rw [ite_eq_right h3, embedEdge_apply_of_wt_ne3 _ h3, zero_add]
        have hlin := congrFun ((tauUpLin Q b m).map_add (embedEdge (fun s ↦ ζ (edgeV s)))
          (fun S ↦ if Cube.weight S = 3 then 0 else ζ S)) (w23V t)
        rw [← hsplit] at hlin
        change tauUp Q b ζ m (w23V t) =
          tauUp Q b (embedEdge (fun s ↦ ζ (edgeV s))) m (w23V t) +
          tauUp Q b (fun S ↦ if Cube.weight S = 3 then 0 else ζ S) m (w23V t) at hlin
        rw [hlin, tauUp_embedEdge_eq Q b 0 g hW23 _ m, embed10_apply_w23V]
        have hzero : tauUp Q b (fun S ↦ if Cube.weight S = 3 then 0 else ζ S) m (w23V t) = 0 := by
          by_cases ht : t.1 < 6
          · have hw : w23V t = w2V ⟨t.1, ht⟩ :=
              (show ∀ u : Fin 10, ∀ h : u.1 < 6, w23V u = w2V ⟨u.1, h⟩ by decide) t ht
            rw [hw]; unfold tauUp
            rw [ite_eq_left (wt_ins_true_w2V_lt4_sw3 m _)]
            dsimp only
            rw [ite_eq_left (wt_ins_true_w2V_eq3_sw3 m _)]
          · have hw : w23V t = lagW3 ⟨t.1 - 6, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt ht) t.2⟩ :=
              (show ∀ u : Fin 10, ∀ h : ¬ u.1 < 6,
                w23V u = lagW3 ⟨u.1 - 6, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) u.2⟩ by decide) t ht
            rw [hw, hW3]
            exact Finset.sum_eq_zero fun q _ ↦ by
              rw [ins_false_lagW3_eq_edgeV]
              rw [ite_eq_left (wt_edgeV _), mul_zero]
        rw [hzero, add_zero]
      have hlow_Dr (m : Fin 5) (ζ : Vertex 5 → K) :
          eval (lowEta ζ m) DrBT = eval (fun v ↦ ζ (Fin.insertNth m false v)) DrBT := by
        rw [DrBT.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [eval_monomial, eval_monomial]; congr 1; refine Finsupp.prod_congr fun v hv ↦ ?_
        have hne : v ≠ top4V := fun heq ↦ by
          subst heq; exact Finsupp.mem_support_iff.mp hv
            (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hDr_top))
        simp [lowEta, hne]
      -- Now compare the two `MvPolynomial (Vertex 5) K` expressions after multiplying by `D(tau_i)*D(tau_j)`:
      let τP : Fin 5 → Vertex 4 → MvPolynomial (Vertex 5) K := fun m v ↦
        ∑ S : Vertex 5, C (tauUp Q b (Pi.single S 1) m v) * X S
      have hev_τP (m : Fin 5) (ζ : Vertex 5 → K) (F : MvPolynomial (Vertex 4) K) :
          eval ζ (aeval (τP m) F) = eval (tauUp Q b ζ m) F := by
        rw [eval_aeval_sw3]
        refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun v ↦ ?_)
        dsimp only [τP]; rw [map_sum]
        have hdec : ζ = ∑ S : Vertex 5, ζ S • Pi.single S (1 : K) := by
          funext T; simp [Finset.sum_apply, Pi.single_apply]
        have hlin := congrFun (_root_.map_sum (tauUpLin Q b m)
          (fun S : Vertex 5 ↦ ζ S • Pi.single S (1 : K)) Finset.univ) v
        rw [← hdec, Finset.sum_apply] at hlin
        change tauUp Q b ζ m v = _ at hlin
        rw [hlin]; refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [map_mul, eval_C, eval_X, (tauUpLin Q b m).map_smul]
        change tauUp Q b (Pi.single S 1) m v * ζ S = ζ S * tauUp Q b (Pi.single S 1) m v; ring
      have hD_τ_ne (m : Fin 5) : aeval (τP m) D ≠ 0 := by
        obtain ⟨ζ, hζ⟩ := hL_nz m; intro h0
        have h1 := congrArg (MvPolynomial.eval ζ) h0; rw [hev_τP, map_zero] at h1
        exact hζ (by rw [hL_fac, map_mul, h1, zero_mul])
      let E_side (m₁ m₂ : Fin 5) : MvPolynomial (Vertex 5) K :=
        ∑ q : Fin 4,
          (aeval (τP m₂) L₀ * aeval (τP m₁) (pderiv (lagW3 q) H₀) -
            aeval (τP m₂) H₀ * aeval (τP m₁) (pderiv (lagW3 q) L₀)) *
          aeval (fun v : Vertex 4 ↦ X (Fin.insertNth (m₁.succAbove q) false v)) DrBT
      have hpoly_eq : (aeval (τP i) D * aeval (τP j) D) * E_side i j =
          (aeval (τP i) D * aeval (τP j) D) * E_side j i := by
        refine MvPolynomial.funext fun ζ ↦ ?_
        have hterm (m₁ m₂ : Fin 5) (q : Fin 4) :
            eval (tauUp Q b ζ m₂) L * eval (tauUp Q b ζ m₁) (pderiv (lagW3 q) (H c k)) -
              eval (tauUp Q b ζ m₂) (H c k) * eval (tauUp Q b ζ m₁) (pderiv (lagW3 q) L) =
            (eval (tauUp Q b ζ m₁) D * eval (tauUp Q b ζ m₂) D) *
              (eval (tauUp Q b ζ m₂) L₀ * eval (tauUp Q b ζ m₁) (pderiv (lagW3 q) H₀) -
                eval (tauUp Q b ζ m₂) H₀ * eval (tauUp Q b ζ m₁) (pderiv (lagW3 q) L₀)) := by
          have hpH := congrArg (MvPolynomial.eval (tauUp Q b ζ m₁))
            (show pderiv (lagW3 q) (H c k) = pderiv (lagW3 q) D * H₀ + D * pderiv (lagW3 q) H₀ by
              rw [hH_fac, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring)
          have hpL := congrArg (MvPolynomial.eval (tauUp Q b ζ m₁))
            (show pderiv (lagW3 q) L = pderiv (lagW3 q) D * L₀ + D * pderiv (lagW3 q) L₀ by
              rw [hL_fac, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring)
          have hpair_ij := hpair m₁ m₂ ζ
          rw [hpH, hpL]
          rw [hH_fac, hL_fac] at hpair_ij ⊢
          simp only [map_add, map_mul] at hpair_ij ⊢
          have h00 : eval (tauUp Q b ζ m₁) H₀ * eval (tauUp Q b ζ m₂) L₀ =
              eval (tauUp Q b ζ m₂) H₀ * eval (tauUp Q b ζ m₁) L₀ := by
            have hp0 : aeval (τP m₁) H₀ * aeval (τP m₂) L₀ = aeval (τP m₂) H₀ * aeval (τP m₁) L₀ := by
              have h5 : aeval (τP m₁) (H c k) * aeval (τP m₂) L =
                  aeval (τP m₂) (H c k) * aeval (τP m₁) L :=
                MvPolynomial.funext fun ξ ↦ by simp only [map_mul, hev_τP]; exact hpair m₁ m₂ ξ
              rw [hH_fac, hL_fac, map_mul, map_mul, map_mul, map_mul] at h5
              exact mul_left_cancel₀ (mul_ne_zero (hD_τ_ne m₁) (hD_τ_ne m₂)) (by linear_combination h5)
            simpa only [map_mul, hev_τP] using congrArg (MvPolynomial.eval ζ) hp0
          linear_combination eval (tauUp Q b ζ m₂) D * eval (tauUp Q b ζ m₁) (pderiv (lagW3 q) D) * h00
        have hDrζ := hDr_poly i j ζ
        simp only [hlow_Dr, hterm] at hDrζ
        simp only [E_side, map_mul, map_sum, map_sub, hev_τP, eval_aeval_sw3, eval_X, Finset.mul_sum]
        calc ∑ q : Fin 4,
              eval (tauUp Q b ζ i) D * eval (tauUp Q b ζ j) D *
                ((eval (tauUp Q b ζ j) L₀ * eval (tauUp Q b ζ i) (pderiv (lagW3 q) H₀) -
                    eval (tauUp Q b ζ j) H₀ * eval (tauUp Q b ζ i) (pderiv (lagW3 q) L₀)) *
                  eval (fun v ↦ ζ (Fin.insertNth (i.succAbove q) false v)) DrBT)
            = ∑ q : Fin 4,
              (eval (tauUp Q b ζ i) D * eval (tauUp Q b ζ j) D *
                (eval (tauUp Q b ζ j) L₀ * eval (tauUp Q b ζ i) (pderiv (lagW3 q) H₀) -
                  eval (tauUp Q b ζ j) H₀ * eval (tauUp Q b ζ i) (pderiv (lagW3 q) L₀))) *
                eval (fun v ↦ ζ (Fin.insertNth (i.succAbove q) false v)) DrBT :=
              Finset.sum_congr rfl fun q _ ↦ by ring
          _ = ∑ q : Fin 4,
              (eval (tauUp Q b ζ j) D * eval (tauUp Q b ζ i) D *
                (eval (tauUp Q b ζ i) L₀ * eval (tauUp Q b ζ j) (pderiv (lagW3 q) H₀) -
                  eval (tauUp Q b ζ i) H₀ * eval (tauUp Q b ζ j) (pderiv (lagW3 q) L₀))) *
                eval (fun v ↦ ζ (Fin.insertNth (j.succAbove q) false v)) DrBT := hDrζ
          _ = ∑ q : Fin 4,
              eval (tauUp Q b ζ i) D * eval (tauUp Q b ζ j) D *
                ((eval (tauUp Q b ζ i) L₀ * eval (tauUp Q b ζ j) (pderiv (lagW3 q) H₀) -
                    eval (tauUp Q b ζ i) H₀ * eval (tauUp Q b ζ j) (pderiv (lagW3 q) L₀)) *
                  eval (fun v ↦ ζ (Fin.insertNth (j.succAbove q) false v)) DrBT) :=
              Finset.sum_congr rfl fun q _ ↦ by ring
      have hE_eq : E_side i j = E_side j i :=
        mul_left_cancel₀ (mul_ne_zero (hD_τ_ne i) (hD_τ_ne j)) hpoly_eq
      have hζ := congrArg (MvPolynomial.eval η) hE_eq
      simp only [E_side, map_sum, map_mul, map_sub, hev_τP, eval_aeval_sw3, eval_X] at hζ
      have hcomp_w23 (m : Fin 5) : (tauUp Q b η m) ∘ w23V = A10Mat g m (fun s ↦ η (edgeV s)) :=
        funext fun t ↦ hτ_w23 m η t
      have hev_H0 (m : Fin 5) : eval (tauUp Q b η m) H₀ = eval (A10Mat g m (fun s ↦ η (edgeV s))) p := by
        rw [← hp_eq, eval_rename, hcomp_w23]
      have hev_L0 (m : Fin 5) : eval (tauUp Q b η m) L₀ = eval (A10Mat g m (fun s ↦ η (edgeV s))) r := by
        rw [← hr_eq, eval_rename, hcomp_w23]
      have hev_pH0 (m : Fin 5) (q : Fin 4) : eval (tauUp Q b η m) (pderiv (lagW3 q) H₀) =
          eval (A10Mat g m (fun s ↦ η (edgeV s))) (pderiv ⟨q.1 + 6, by omega⟩ p) := by
        rw [← hp_eq, lagW3_eq_w23V_sw3 q, pderiv_rename_w23V_sw3, eval_rename, hcomp_w23]
      have hev_pL0 (m : Fin 5) (q : Fin 4) : eval (tauUp Q b η m) (pderiv (lagW3 q) L₀) =
          eval (A10Mat g m (fun s ↦ η (edgeV s))) (pderiv ⟨q.1 + 6, by omega⟩ r) := by
        rw [← hr_eq, lagW3_eq_w23V_sw3 q, pderiv_rename_w23V_sw3, eval_rename, hcomp_w23]
      simpa only [hev_H0, hev_L0, hev_pH0, hev_pL0] using hζ
    -- Helper: kill `P1Poly` (constant vs `P1Poly`) via `false_of_dr_sum_eq_of_three_w3_ne_zero`!
    have hkill_P1 (hsum_eq : ∀ (i j : Fin 5) (η : Vertex 5 → K),
        ∑ q : Fin 4, g q * eval (lowEta η (i.succAbove q)) DrBT =
          ∑ q : Fin 4, g q * eval (lowEta η (j.succAbove q)) DrBT) : False :=
      false_of_dr_sum_eq_of_three_w3_ne_zero hMA hα hΔ (midTriple x) (by omega) hDr_ne
        (v := w3Cov15 g 0)
        ⟨0, fun q _ ↦ by rw [w3Cov15_lagW3]; exact hg q⟩
        (fun i j η ↦ by
          have h := hsum_eq i j η
          simpa only [w3Cov15_lagW3] using h)
    have hDr_pr_P1_const {α₁ α₂ : K} (hα1 : α₁ ≠ 0) (hα2 : α₂ ≠ 0)
        (hp_is : (p = C α₁ * P1Poly g ∧ r = C α₂) ∨ (p = C α₂ ∧ r = C α₁ * P1Poly g)) : False := by
      refine hkill_P1 fun i j η ↦ ?_
      have h := hDr_pr i j η
      have hlow_Dr (m : Fin 5) : eval (lowEta η m) DrBT = eval (fun v ↦ η (Fin.insertNth m false v)) DrBT := by
        rw [DrBT.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [eval_monomial, eval_monomial]; congr 1; refine Finsupp.prod_congr fun v hv ↦ ?_
        have hne : v ≠ top4V := fun heq ↦ by
          subst heq; exact Finsupp.mem_support_iff.mp hv
            (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hDr_top))
        simp [lowEta, hne]
      have hpP1 (q : Fin 4) : pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g) = C (g q) := by
        unfold P1Poly
        rw [map_sum, Finset.sum_eq_single (⟨q.1 + 6, by omega⟩ : Fin 10)]
        · simp [Derivation.leibniz, pderiv_C, pderiv_X_self, show uCov10 g ⟨q.1 + 6, by omega⟩ = g q by
            fin_cases q <;> rfl]
        · intro k _ hk; simp [Derivation.leibniz, pderiv_C, pderiv_X_of_ne hk.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rcases hp_is with ⟨hpv, hrv⟩ | ⟨hpv, hrv⟩
      · rw [hpv, hrv] at h
        simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, zero_add, hpP1,
          map_mul, map_zero, eval_C, zero_mul, sub_zero] at h
        have hmul : (α₂ * α₁) * (∑ q : Fin 4, g q * eval (lowEta η (i.succAbove q)) DrBT) =
            (α₂ * α₁) * (∑ q : Fin 4, g q * eval (lowEta η (j.succAbove q)) DrBT) := by
          simp only [Finset.mul_sum, hlow_Dr]
          convert h using 2 <;> ring
        exact mul_left_cancel₀ (mul_ne_zero hα2 hα1) hmul
      · rw [hpv, hrv] at h
        simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, zero_add, hpP1,
          map_mul, map_zero, eval_C, zero_mul, zero_sub, neg_mul] at h
        have hmul : (-(α₂ * α₁)) * (∑ q : Fin 4, g q * eval (lowEta η (i.succAbove q)) DrBT) =
            (-(α₂ * α₁)) * (∑ q : Fin 4, g q * eval (lowEta η (j.succAbove q)) DrBT) := by
          simp only [Finset.mul_sum, hlow_Dr]
          convert h using 2 <;> ring
        exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hα2 hα1)) hmul
    -- Helper: kill `P2Poly` / `P2AltPoly` against `C` or `P1Poly` (either order!) via `World2S2ZSparseW3Alt`!
    have hRP_not_same {F : MvPolynomial (Fin 10) K} {αp αr : K}
        (hF0 : eval 0 F = 0) (hpv : p = C αp * F) (hrv : r = C αr * F) : False := by
      have hu : IsUnit F := hRP_pr ⟨C αp, by rw [hpv, mul_comm]⟩ ⟨C αr, by rw [hrv, mul_comm]⟩
      obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
      have h0 := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hu_eq
      rw [map_mul, map_one, hF0, zero_mul] at h0; exact zero_ne_one h0
    have hP1_ev0 : eval 0 (P1Poly g) = 0 := by simp [P1Poly]
    have hP2_ev0 (g₀ : K) : eval 0 (P2Poly g₀) = 0 := by simp [P2Poly]
    have hP2Alt_ev0 (g₀ : K) : eval 0 (P2AltPoly g₀) = 0 := by simp [P2AltPoly]
    -- Dispatch all 4 × 4 = 16 combinations from `multiaffine_gamma_semiInv_classify_all`:
    rcases hcp with ⟨_, αp, hαp, hpv⟩ | ⟨_, αp, hαp, hpv⟩ |
      ⟨_, hg01, hg12, hg23, αp, hαp, hpv⟩ | ⟨_, hg1a, hg2a, hg3a, αp, hαp, hpv⟩ <;>
      rcases hcr with ⟨_, αr, hαr, hrv⟩ | ⟨_, αr, hαr, hrv⟩ |
        ⟨_, hg01', hg12', hg23', αr, hαr, hrv⟩ | ⟨_, hg1a', hg2a', hg3a', αr, hαr, hrv⟩
    · -- `(C, C)`: `H c k = C (αp / αr) * L` and `k = a`!
      have hH_eq : H c k = C (αp / αr) * L := by
        have hC : (C (αp / αr) : MvPolynomial (Vertex 4) K) * C αr = C αp := by
          rw [← map_mul, div_mul_cancel₀ _ hαr]
        rw [hH_fac, hL_fac, ← hp_eq, ← hr_eq, hpv, hrv, rename_C, rename_C]
        calc D * C αp = D * (C (αp / αr) * C αr) := by rw [hC]
          _ = C (αp / αr) * (D * C αr) := by ring
      have hka : k = a := by
        obtain ⟨s, hs⟩ : ∃ s, L.coeff s ≠ 0 := by
          by_contra hall; push Not at hall
          exact hLa_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact hall t)
        have h1 := hL_hom hs
        have hs' : (H c k).coeff s ≠ 0 := by rw [hH_eq, coeff_C_mul]; exact mul_ne_zero (div_ne_zero hαp hαr) hs
        exact (hH_hom hs').symm.trans h1
      exact ⟨hka, αp / αr, div_ne_zero hαp hαr, hH_eq⟩
    · exact False.elim (hDr_pr_P1_const hαr hαp (Or.inr ⟨hpv, hrv⟩))
    · exfalso
      have hgeq' : ∀ q : Fin 4, g q = g 0 := fun q ↦ by
        fin_cases q
        · rfl
        · exact hg01'.symm
        · exact (hg01'.trans hg12').symm
        · exact ((hg01'.trans hg12').trans hg23').symm
      refine false_of_dr_P2_uncond (hg 0) hgeq' hr2 hDr_ne (homogPartBT_isHomogeneous rBT _)
        hDr_bot hDr_top fun i j η ↦ ?_
      have h := hDr_pr i j η
      rw [hpv, hrv] at h
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
        map_mul, map_zero, eval_C, zero_mul, zero_sub, neg_mul] at h
      have hmul : (-(αp * αr)) * (∑ q : Fin 4,
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) DrBT) =
        (-(αp * αr)) * (∑ q : Fin 4,
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) DrBT) := by
        simp only [Finset.mul_sum]; convert h using 2 <;> ring
      exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hαp hαr)) hmul
    · exfalso
      refine false_of_dr_P2Alt_uncond (hg 0) rfl hg1a' hg2a' hg3a' hr2 hDr_ne (homogPartBT_isHomogeneous rBT _)
        hDr_bot hDr_top fun i j η ↦ ?_
      have h := hDr_pr i j η
      rw [hpv, hrv] at h
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
        map_mul, map_zero, eval_C, zero_mul, zero_sub, neg_mul] at h
      have hmul : (-(αp * αr)) * (∑ q : Fin 4,
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0))) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) DrBT) =
        (-(αp * αr)) * (∑ q : Fin 4,
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0))) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) DrBT) := by
        simp only [Finset.mul_sum]; convert h using 2 <;> ring
      exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hαp hαr)) hmul
    · exact False.elim (hDr_pr_P1_const hαp hαr (Or.inl ⟨hpv, hrv⟩))
    · exact False.elim (hRP_not_same hP1_ev0 hpv hrv)
    · exfalso
      have hgeq' : ∀ q : Fin 4, g q = g 0 := fun q ↦ by
        fin_cases q
        · rfl
        · exact hg01'.symm
        · exact (hg01'.trans hg12').symm
        · exact ((hg01'.trans hg12').trans hg23').symm
      refine false_of_dr_P2_P1_uncond (hg 0) hgeq' hr2 hDr_ne (homogPartBT_isHomogeneous rBT _)
        hDr_bot hDr_top fun i j η ↦ ?_
      have h := hDr_pr i j η
      rw [hpv, hrv] at h
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, map_mul, eval_C] at h
      have hp1_eq := eval_A10Mat_P1Poly_eq_sw3 g i j (fun k ↦ η (edgeV k))
      have hp2_eq := eval_A10Mat_P2Poly_eq_sw3 hg01' hg12' hg23' i j (fun k ↦ η (edgeV k))
      have hmul : (-(αp * αr)) * (∑ q : Fin 4,
          eval (A10Mat g i (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) -
              P2Poly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) DrBT) =
        (-(αp * αr)) * (∑ q : Fin 4,
          eval (A10Mat g j (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) -
              P2Poly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) DrBT) := by
        simp only [Finset.mul_sum, map_sub, map_mul]
        rw [hp1_eq, hp2_eq] at h ⊢; convert h using 2 <;> ring
      exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hαp hαr)) hmul
    · exfalso
      refine false_of_dr_P2Alt_P1_uncond (hg 0) rfl hg1a' hg2a' hg3a' hr2 hDr_ne (homogPartBT_isHomogeneous rBT _)
        hDr_bot hDr_top fun i j η ↦ ?_
      have h := hDr_pr i j η
      rw [hpv, hrv] at h
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, map_mul, eval_C] at h
      have hp1_eq := eval_A10Mat_P1Poly_eq_sw3 g i j (fun k ↦ η (edgeV k))
      have hp2_eq := eval_A10Mat_P2AltPoly_eq_sw3 hg1a' hg2a' hg3a' i j (fun k ↦ η (edgeV k))
      have hmul : (-(αp * αr)) * (∑ q : Fin 4,
          eval (A10Mat g i (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0)) -
              P2AltPoly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) DrBT) =
        (-(αp * αr)) * (∑ q : Fin 4,
          eval (A10Mat g j (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0)) -
              P2AltPoly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) DrBT) := by
        simp only [Finset.mul_sum, map_sub, map_mul]
        rw [hp1_eq, hp2_eq] at h ⊢; convert h using 2 <;> ring
      exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hαp hαr)) hmul
    · exfalso
      have hgeq : ∀ q : Fin 4, g q = g 0 := fun q ↦ by
        fin_cases q
        · rfl
        · exact hg01.symm
        · exact (hg01.trans hg12).symm
        · exact ((hg01.trans hg12).trans hg23).symm
      refine false_of_dr_P2_uncond (hg 0) hgeq hr2 hDr_ne (homogPartBT_isHomogeneous rBT _)
        hDr_bot hDr_top fun i j η ↦ ?_
      have h := hDr_pr i j η
      rw [hpv, hrv] at h
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
        map_mul, map_zero, eval_C, zero_mul, sub_zero] at h
      have hmul : (αr * αp) * (∑ q : Fin 4,
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) DrBT) =
        (αr * αp) * (∑ q : Fin 4,
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) DrBT) := by
        simp only [Finset.mul_sum]; convert h using 2 <;> ring
      exact mul_left_cancel₀ (mul_ne_zero hαr hαp) hmul
    · exfalso
      have hgeq : ∀ q : Fin 4, g q = g 0 := fun q ↦ by
        fin_cases q
        · rfl
        · exact hg01.symm
        · exact (hg01.trans hg12).symm
        · exact ((hg01.trans hg12).trans hg23).symm
      refine false_of_dr_P2_P1_uncond (hg 0) hgeq hr2 hDr_ne (homogPartBT_isHomogeneous rBT _)
        hDr_bot hDr_top fun i j η ↦ ?_
      have h := hDr_pr i j η
      rw [hpv, hrv] at h
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, map_mul, eval_C] at h
      have hp1_eq := eval_A10Mat_P1Poly_eq_sw3 g i j (fun k ↦ η (edgeV k))
      have hp2_eq := eval_A10Mat_P2Poly_eq_sw3 hg01 hg12 hg23 i j (fun k ↦ η (edgeV k))
      have hmul : (αr * αp) * (∑ q : Fin 4,
          eval (A10Mat g i (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) -
              P2Poly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) DrBT) =
        (αr * αp) * (∑ q : Fin 4,
          eval (A10Mat g j (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) -
              P2Poly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) DrBT) := by
        simp only [Finset.mul_sum, map_sub, map_mul]
        rw [hp1_eq, hp2_eq] at h ⊢; convert h using 2 <;> ring
      exact mul_left_cancel₀ (mul_ne_zero hαr hαp) hmul
    · exact False.elim (hRP_not_same (hP2_ev0 (g 0)) hpv hrv)
    · exfalso
      have : (2 : K) * g 0 = 0 := by linear_combination hg01 + hg1a'
      exact mul_ne_zero two_ne_zero (hg 0) this
    · exfalso
      refine false_of_dr_P2Alt_uncond (hg 0) rfl hg1a hg2a hg3a hr2 hDr_ne (homogPartBT_isHomogeneous rBT _)
        hDr_bot hDr_top fun i j η ↦ ?_
      have h := hDr_pr i j η
      rw [hpv, hrv] at h
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
        map_mul, map_zero, eval_C, zero_mul, sub_zero] at h
      have hmul : (αr * αp) * (∑ q : Fin 4,
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0))) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) DrBT) =
        (αr * αp) * (∑ q : Fin 4,
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0))) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) DrBT) := by
        simp only [Finset.mul_sum]; convert h using 2 <;> ring
      exact mul_left_cancel₀ (mul_ne_zero hαr hαp) hmul
    · exfalso
      refine false_of_dr_P2Alt_P1_uncond (hg 0) rfl hg1a hg2a hg3a hr2 hDr_ne (homogPartBT_isHomogeneous rBT _)
        hDr_bot hDr_top fun i j η ↦ ?_
      have h := hDr_pr i j η
      rw [hpv, hrv] at h
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, map_mul, eval_C] at h
      have hp1_eq := eval_A10Mat_P1Poly_eq_sw3 g i j (fun k ↦ η (edgeV k))
      have hp2_eq := eval_A10Mat_P2AltPoly_eq_sw3 hg1a hg2a hg3a i j (fun k ↦ η (edgeV k))
      have hmul : (αr * αp) * (∑ q : Fin 4,
          eval (A10Mat g i (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0)) -
              P2AltPoly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) DrBT) =
        (αr * αp) * (∑ q : Fin 4,
          eval (A10Mat g j (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0)) -
              P2AltPoly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) DrBT) := by
        simp only [Finset.mul_sum, map_sub, map_mul]
        rw [hp1_eq, hp2_eq] at h ⊢; convert h using 2 <;> ring
      exact mul_left_cancel₀ (mul_ne_zero hαr hαp) hmul
    · exfalso
      have : (2 : K) * g 0 = 0 := by linear_combination hg01' + hg1a
      exact mul_ne_zero two_ne_zero (hg 0) this
    · exact False.elim (hRP_not_same (hP2Alt_ev0 (g 0)) hpv hrv)
  -- Order induction on `topAt c' Q`!
  have hbelow : ∀ m < a, H 0 m = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih => intro hma; by_contra hne; have hka := (hclass 0 m (fun j hj ↦ ih j hj (hj.trans hma)) hne).1; omega
  have hshift_add (P₁ P₂ : MvPolynomial (Vertex 4) K) :
      shiftPolyBT U (P₁ + P₂) = shiftPolyBT U P₁ + shiftPolyBT U P₂ := by
    unfold shiftPolyBT; rw [eval₂_add]
  have hshift_C_mul (c₁ : K) (P₁ : MvPolynomial (Vertex 4) K) :
      shiftPolyBT U (C c₁ * P₁) = C c₁ * shiftPolyBT U P₁ := by
    unfold shiftPolyBT; rw [eval₂_mul, eval₂_C]
  have hhom_add (m : ℕ) (P₁ P₂ : MvPolynomial (Vertex 4) K) :
      homogPartBT m (P₁ + P₂) = homogPartBT m P₁ + homogPartBT m P₂ := by
    ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_homogPartBT, coeff_homogPartBT]
    split_ifs <;> ring
  have hhom_C_mul (m : ℕ) (c₁ : K) (P₁ : MvPolynomial (Vertex 4) K) :
      homogPartBT m (C c₁ * P₁) = C c₁ * homogPartBT m P₁ := by
    ext s; rw [coeff_homogPartBT, coeff_C_mul, coeff_C_mul, coeff_homogPartBT]
    split_ifs <;> ring
  obtain ⟨c', hc'_eq⟩ : ∃ c' : K, H c' a = 0 := by
    by_cases hH0a : H 0 a = 0
    · exact ⟨0, hH0a⟩
    · obtain ⟨_, ρ, _, hHeq⟩ := hclass 0 a hbelow hH0a
      refine ⟨-ρ, ?_⟩
      have hlin : H (-ρ) a = H 0 a + C (-ρ) * L := by
        dsimp only [H, L]
        have htop : topAt (-ρ) Q = topAt 0 Q + C (-ρ) * pderiv top4V Q := by unfold topAt; simp
        rw [htop, hshift_add, hshift_C_mul, hhom_add, hhom_C_mul]
      rw [hlin, hHeq, map_neg]; ring
  have hbelow_c' : ∀ m < a, H c' m = 0 := by
    intro m hm
    have hlin : H c' m = H 0 m + C c' * homogPartBT m (shiftPolyBT U (pderiv top4V Q)) := by
      dsimp only [H]; have htop : topAt c' Q = topAt 0 Q + C c' * pderiv top4V Q := by unfold topAt; simp
      rw [htop, hshift_add, hshift_C_mul, hhom_add, hhom_C_mul]
    rw [hlin, hbelow m hm, hAmin m hm, mul_zero, add_zero]
  have hall_c' : ∀ m : ℕ, H c' m = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases lt_trichotomy m a with hlt | rfl | hgt
      · exact hbelow_c' m hlt
      · exact hc'_eq
      · by_contra hne; have hma := (hclass c' m ih hne).1; omega
  have htop_zero : topAt c' Q = 0 := by
    have hsh0 : shiftPolyBT U (topAt c' Q) = 0 := by
      by_contra hne; obtain ⟨m, hm⟩ := exists_homogPartBT_ne_zero hne; exact hm (hall_c' m)
    by_contra hne; exact shiftPolyBT_ne_zero U hne hsh0
  have hQ_fac : Q = (X top4V - C c') * pderiv top4V Q := by
    have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
    have hB : killVarBT top4V Q = -(C c' * pderiv top4V Q) := by unfold topAt at htop_zero; linear_combination htop_zero
    rw [hB] at hdecomp; linear_combination hdecomp
  rcases hC.irreducible.isUnit_or_isUnit hQ_fac with hu1 | hu2
  · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu1
    have h0 := congrArg (MvPolynomial.eval (fun _ ↦ c')) hu_eq; simp [map_mul, eval_X, eval_C] at h0
  · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu2
    have h0 := congrArg (MvPolynomial.eval U) hu_eq; rw [map_mul, map_one, hU_def, hAU, zero_mul] at h0
    exact zero_ne_one h0

set_option maxHeartbeats 1500000 in
/-- **Main Unconditional Exclusion of ALL All-`W₃`, `W₁ = 0` Supports Inside `Sing`:**
Eliminates ALL 64 supports with `∀ q, g q ≠ 0` and `W₁ = 0` (arbitrary `a : Fin 6 → K`, BOTH
`∑ g ≠ 0` and `∑ g = 0`!) inside `Sing`, with ZERO `FlatBot` dependency! -/
theorem false_of_allW3_w1Zero_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    {a : Fin 6 → K} {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    False := by
  classical
  by_cases ha_ne : ∃ r : Fin 6, a r ≠ 0
  · have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
    have hMA : IsMultiAffine Q := hC.multiAffine
    have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
      crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
    set b := layB (x 0) (x 1) (x 2) (x 3) with hb_def
    set U := layU Q (x 0) (x 1) (x 2) (x 3) with hU_def
    have hx' : ![x 0, x 1, x 2, x 3] = x := by funext l; fin_cases l <;> rfl
    have hmid : ![x 1, x 2, x 3] = midTriple x := by funext l; fin_cases l <;> rfl
    obtain ⟨hreg, hU_all, hAU, hBU⟩ := s2_layered_setup_sw3 hC hΔ hA1 hB1
      (by rwa [hmid]) (by rwa [hx'])
    have hsurj_all : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ w : Vertex 4 → K,
        ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v :=
      fun i _ w ↦ surj_all_of_allW3 Q b a g hg hW23 i w
    have hsurj : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ w : Vertex 4 → K, w top4V = 0 →
        ∃ η : Vertex 5 → K, tauUp Q b η i = w := fun i hi w hw ↦ by
      obtain ⟨η, hη⟩ := hsurj_all i hi w
      refine ⟨η, funext fun v ↦ ?_⟩
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, hw]
      · exact hη v hv
    rcases kerImgClosure_full_or_cov_or_wtLe2_of_w2_ne_zero Q b a g hg hW23 ha_ne with
        hFull | ⟨d, hCov⟩ | hWtLe2
    · exact false_of_kerImgClosure_full_on hC b hreg U (fun i _ ↦ hU_all i) hAU hBU hsurj_all hFull
    · -- Either `w3Cov15 g d · tau_i = w3Cov15 g d · tau_j` for all `i, j, η` → `false_of_invHyperplane_of_dr_w3_ge3`,
      -- or they differ → `kerImgClosure` becomes FULL 15D!
      by_cases hdot_eq : ∀ (i j : Fin 5) (η : Vertex 5 → K),
          ∑ r : Vertex 4, w3Cov15 g d r * tauUp Q b η i r =
            ∑ r : Vertex 4, w3Cov15 g d r * tauUp Q b η j r
      · refine false_of_invHyperplane_of_dr_w3_ge3 hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx hDr_ne
          (w3Cov15 g d) (w3Cov15_top g d) ⟨0, fun q _ ↦ by rw [w3Cov15_lagW3]; exact hg q⟩
          hdot_eq ?_ ?_
        · intro a_ord hLa _ j
          obtain ⟨w, hw⟩ : ∃ w : Vertex 4 → K, eval w (homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q))) ≠ 0 := by
            by_contra hall; push_neg at hall
            exact hLa (MvPolynomial.funext fun w ↦ by rw [map_zero]; exact hall w)
          obtain ⟨η, hη⟩ := hsurj j (Finset.mem_univ j) (update w top4V 0) (update_self top4V 0 w)
          have hpd0 : (pderiv top4V Q).degreeOf top4V = 0 := by
            apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro t ht
            rw [mem_support_iff, MvPolynomial.coeff_pderiv] at ht
            have hne : Q.coeff (t + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ ht (by simp [h0])
            have hle := (monomial_le_degreeOf top4V (mem_support_iff.mpr hne)).trans (hMA top4V)
            simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
          have hdeg0 := degreeOf_shift_homog_zero_sw3 hpd0 U a_ord
          have hupd : eval (update w top4V 0) (homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q))) =
              eval w (homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q))) := by
            rw [(homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q))).as_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [eval_monomial, eval_monomial]; congr 1; refine Finsupp.prod_congr fun u hu ↦ ?_
            have hne : u ≠ top4V := fun heq ↦ by
              subst heq; exact Finsupp.mem_support_iff.mp hu
                (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hdeg0))
            rw [update_of_ne hne]
          exact ⟨η, by rw [hη, hupd]; exact hw⟩
        · intro H_p L_p hL_ne _ hH_top hL_top hpair e he_top he_ker
          exact invariant_of_mem_kerImgClosure b hL_ne hH_top hL_top hsurj_all
            (fun i _ j _ η ↦ hpair i j η) (hCov e he_top he_ker)
      · -- `∃ i j η, w3Cov15 g d · tau_i η ≠ w3Cov15 g d · tau_j η`: subtract a scalar multiple of
        -- `embedEdge (A10MatInv g 0 (e10 6))` to zero out face `j` while keeping face `i` nonzero!
        push Not at hdot_eq
        obtain ⟨i, j, η, hne⟩ := hdot_eq
        let x₀ : Fin 10 → K := A10MatInv g 0 (e10 6)
        have hdot_x₀ (m : Fin 5) :
            ∑ r : Vertex 4, w3Cov15 g d r * tauUp Q b (embedEdge x₀) m r = g 0 := by
          rw [sum_w3Cov15_eq]
          have h0w1 : ∑ p : Fin 4, d p * tauUp Q b (embedEdge x₀) m (singV p) = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [tauUp_embedEdge_eq Q b a g hW23 x₀ m,
                embed10_apply_of_not_w23 _ (singV_wt_not_w23_sw3 p), mul_zero]
          rw [h0w1, zero_add]
          have h10 : ∑ k : Fin 10, uCov10 g k * tauUp Q b (embedEdge x₀) m (w23V k) =
              ∑ k : Fin 10, uCov10 g k * A10Mat g m x₀ k :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [tauUp_embedEdge_eq Q b a g hW23 x₀ m, embed10_apply_w23V]
          rw [h10, uCov10_dot_A10Mat g m x₀, ← uCov10_dot_A10Mat g 0 x₀, A10Mat_A10MatInv hg 0 (e10 6)]
          rw [Finset.sum_eq_single (6 : Fin 10)]
          · simp [uCov10, e10]
          · intro k _ hk; fin_cases k <;> simp_all [e10]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        set s : K := (∑ r : Vertex 4, w3Cov15 g d r * tauUp Q b η j r) / g 0
        let η₀ : Vertex 5 → K := η - s • embedEdge x₀
        have hdot_lin (m : Fin 5) :
            ∑ r : Vertex 4, w3Cov15 g d r * tauUp Q b η₀ m r =
              (∑ r : Vertex 4, w3Cov15 g d r * tauUp Q b η m r) - s * g 0 := by
          have hmap : tauUp Q b η₀ m = tauUp Q b η m - s • tauUp Q b (embedEdge x₀) m := by
            change tauUpLin Q b m (η - s • embedEdge x₀) = _
            rw [(tauUpLin Q b m).map_sub, (tauUpLin Q b m).map_smul]; rfl
          simp only [hmap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
            Finset.sum_sub_distrib, show ∀ r, w3Cov15 g d r * (s * tauUp Q b (embedEdge x₀) m r) =
              s * (w3Cov15 g d r * tauUp Q b (embedEdge x₀) m r) from fun _ ↦ by ring,
            ← Finset.mul_sum, hdot_x₀ m]
        have hj0 : ∑ r : Vertex 4, w3Cov15 g d r * tauUp Q b η₀ j r = 0 := by
          rw [hdot_lin j]; dsimp only [s]; field_simp [hg 0]; ring
        have hi_ne : ∑ r : Vertex 4, w3Cov15 g d r * tauUp Q b η₀ i r ≠ 0 := by
          rw [hdot_lin i]; intro h0; apply hne
          dsimp only [s] at h0; rw [div_mul_cancel₀ _ (hg 0)] at h0
          exact sub_eq_zero.mp h0
        have hτj_mem : tauUp Q b η₀ j ∈ kerImgClosure Finset.univ Q b :=
          hCov (tauUp Q b η₀ j) (tauUp_top Q b η₀ j) hj0
        have hτi_mem : tauUp Q b η₀ i ∈ kerImgClosure Finset.univ Q b := by
          rw [mem_kerImgClosure_iff] at hτj_mem ⊢
          obtain ⟨n, hn⟩ := hτj_mem
          refine ⟨n + 1, ?_⟩
          rw [kerImgStep, Submodule.mem_sup]
          refine ⟨0, Submodule.zero_mem _, tauUp Q b η₀ i, ?_, zero_add _⟩
          refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_univ i)
            (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_univ j) ⟨η₀, hn, rfl⟩)))
        have hFull : ∀ e : Vertex 4 → K, e top4V = 0 → e ∈ kerImgClosure Finset.univ Q b := by
          intro e he_top
          set t : K := (∑ r : Vertex 4, w3Cov15 g d r * e r) /
            (∑ r : Vertex 4, w3Cov15 g d r * tauUp Q b η₀ i r)
          have hsub_top : (e - t • tauUp Q b η₀ i) top4V = 0 := by
            simp [he_top, tauUp_top]
          have hsub_ker : ∑ r : Vertex 4, w3Cov15 g d r * (e - t • tauUp Q b η₀ i) r = 0 := by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
              show ∀ r, w3Cov15 g d r * (t * tauUp Q b η₀ i r) = t * (w3Cov15 g d r * tauUp Q b η₀ i r)
                from fun _ ↦ by ring, ← Finset.mul_sum]
            dsimp only [t]; field_simp [hi_ne]; ring
          have heq : e = (e - t • tauUp Q b η₀ i) + t • tauUp Q b η₀ i := by ext r; simp
          rw [heq]
          exact Submodule.add_mem _ (hCov _ hsub_top hsub_ker) (Submodule.smul_mem _ t hτi_mem)
        exact false_of_kerImgClosure_full_on hC b hreg U (fun i _ ↦ hU_all i) hAU hBU hsurj_all hFull
    · -- Special locus: ALL 11 weight-`≤ 2` coordinates lie in `kerImgClosure`!
      -- Hence coprime factors `(p, r)` are `W₂`-free (`p.degreeOf 0 = 0`, `r.degreeOf 0 = 0`) AND
      -- satisfy `A10Poly` semi-invariance on `embedEdge`! By `multiaffine_gamma_semiInv_classify_all`,
      -- neither `P1Poly`, `P2Poly`, nor `P2AltPoly` is `W₂`-free, forcing `p = C αp, r = C αr`!
      have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
        exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦
          hAx (by rw [← hx', ← eval_layer_A_sw3 hMA (x 0) (x 1) (x 2) (x 3) 0, h0, map_zero])))
      set a_ord : ℕ := Nat.find hexA
      have hLa_ne : homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
      have hAmin : ∀ m < a_ord, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 := fun m hm ↦ by
        by_contra hne; exact Nat.find_min hexA hm hne
      set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) with hL_def
      set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c Q))
      have hpd_top_deg (u : Vertex 4) : (pderiv top4V Q).degreeOf u ≤ 1 := by
        rw [degreeOf_le_iff]; intro t ht
        rw [mem_support_iff, MvPolynomial.coeff_pderiv] at ht
        have hne : Q.coeff (t + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ ht (by simp [h0])
        exact (le_add_of_nonneg_right (Nat.zero_le _)).trans
          ((monomial_le_degreeOf u (mem_support_iff.mpr hne)).trans (hMA u))
      have hpd_top_zero : (pderiv top4V Q).degreeOf top4V = 0 := by
        apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro t ht
        rw [mem_support_iff, MvPolynomial.coeff_pderiv] at ht
        have hne : Q.coeff (t + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ ht (by simp [h0])
        have hle := (monomial_le_degreeOf top4V (mem_support_iff.mpr hne)).trans (hMA top4V)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      have hL_deg0 : L.degreeOf top4V = 0 := degreeOf_shift_homog_zero_sw3 hpd_top_zero U a_ord
      have hL_top_upd (w : Vertex 4 → K) : eval w L = eval (update w top4V 0) L := by
        rw [L.as_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [eval_monomial, eval_monomial]; congr 1; refine Finsupp.prod_congr fun u hu ↦ ?_
        have hne : u ≠ top4V := fun heq ↦ by
          subst heq; exact Finsupp.mem_support_iff.mp hu
            (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hL_deg0))
        rw [update_of_ne hne]
      have hL_deg (u : Vertex 4) : L.degreeOf u ≤ 1 := degreeOf_shift_homog_le_sw3 hpd_top_deg U a_ord u
      have hH_deg (c : K) (k : ℕ) (u : Vertex 4) : (H c k).degreeOf u ≤ 1 := by
        refine degreeOf_shift_homog_le_sw3 (fun v ↦ ?_) U k u
        unfold topAt
        refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
        refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]; exact hpd_top_deg v
      have hL_nz : ∀ j : Fin 5, ∃ η : Vertex 5 → K, eval (tauUp Q b η j) L ≠ 0 := by
        intro j
        obtain ⟨w, hw⟩ : ∃ w : Vertex 4 → K, eval w L ≠ 0 := by
          by_contra hall; push_neg at hall
          exact hLa_ne (MvPolynomial.funext fun w ↦ by rw [map_zero]; exact hall w)
        obtain ⟨η, hη⟩ := hsurj j (Finset.mem_univ j) (update w top4V 0) (update_self top4V 0 w)
        exact ⟨η, by rw [hη, ← hL_top_upd w]; exact hw⟩
      set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
        fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
      have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
        funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
      have hf0 (η : Vertex 5 → K) (i : Fin 5) (w : Vertex 4) : PowerSeries.coeff 0 (f η i w) = U w := by
        have h := congrFun (coeff_zero_offUpSer Q b η i) w; dsimp only [f]; rw [h, hlim, hU_all i]
      have hf1 (η : Vertex 5 → K) (i : Fin 5) : (fun w ↦ PowerSeries.coeff 1 (f η i w)) = tauUp Q b η i :=
        funext fun w ↦ coeff_one_upSer Q b hreg η i w
      have hser (η : Vertex 5 → K) (i j : Fin 5) :
          eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (f η j) (pderiv top4V Q) =
          eval₂ PowerSeries.C (f η j) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (f η i) (pderiv top4V Q) :=
        off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
          (fun m hm ↦ absurd hm (hreg m)) i j
      have hclass (c : K) (k : ℕ) (hk : ∀ m < k, H c m = 0) (hHk_ne : H c k ≠ 0) :
          k = a_ord ∧ ∃ ρ : K, ρ ≠ 0 ∧ H c k = C ρ * L := by
        have hpair (i j : Fin 5) (η : Vertex 5 → K) :
            eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) L =
              eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) L := by
          have h := lowestPart_degSlope_order Q c U k a_ord hk hAmin (f η i) (f η j)
            (hf0 η i) (hf0 η j) (hser η i j)
          rw [hf1, hf1] at h; exact h
        let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
        obtain ⟨H₀, L₀, hH_fac, hL_fac, hgcd_u⟩ := extract_gcd (H c k) L
        set D := gcd (H c k) L
        have hD_ne : D ≠ 0 := fun h0 ↦ hLa_ne (by rw [hL_fac, h0, zero_mul])
        have hH0_ne : H₀ ≠ 0 := fun h0 ↦ hHk_ne (by rw [hH_fac, h0, mul_zero])
        have hL0_ne : L₀ ≠ 0 := fun h0 ↦ hLa_ne (by rw [hL_fac, h0, mul_zero])
        have hRP : IsRelPrime H₀ L₀ := gcd_isUnit_iff_isRelPrime.mp hgcd_u
        have hH_hom : (H c k).IsHomogeneous k := homogPartBT_isHomogeneous k _
        have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
        obtain ⟨dH, hH0_hom⟩ := isHomogeneous_of_dvd_sw3 hH_hom hHk_ne ⟨D, by rw [hH_fac, mul_comm]⟩
        obtain ⟨dL, hL0_hom⟩ := isHomogeneous_of_dvd_sw3 hL_hom hLa_ne ⟨D, by rw [hL_fac, mul_comm]⟩
        have hH0_deg (u : Vertex 4) : H₀.degreeOf u ≤ 1 := by
          have heq := MvPolynomial.degreeOf_mul_eq (n := u) hD_ne hH0_ne
          rw [← hH_fac] at heq; have hle := hH_deg c k u; omega
        have hL0_deg (u : Vertex 4) : L₀.degreeOf u ≤ 1 := by
          have heq := MvPolynomial.degreeOf_mul_eq (n := u) hD_ne hL0_ne
          rw [← hL_fac] at heq; have hle := hL_deg u; omega
        have hinv_e (v : Vertex 4) (hv : v = top4V ∨ ∀ q : Fin 4, v ≠ lagW3 q) :
            ∀ (w : Vertex 4 → K) (t : K),
              eval (w + t • Pi.single v 1) H₀ * eval w L₀ =
                eval w H₀ * eval (w + t • Pi.single v 1) L₀ := by
          have hinv_HL : ∀ (w : Vertex 4 → K) (t : K),
              eval (w + t • Pi.single v 1) (H c k) * eval w L =
                eval w (H c k) * eval (w + t • Pi.single v 1) L := by
            by_cases hvt : v = top4V
            · subst hvt; intro w t
              have hupd (F : MvPolynomial (Vertex 4) K) (hF : ∀ u, eval u F = eval (update u top4V 0) F) :
                  eval (w + t • Pi.single top4V 1) F = eval w F := by
                rw [hF (w + t • Pi.single top4V 1), hF w]
                refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun u ↦ ?_)
                by_cases hu : u = top4V
                · subst hu; simp
                · simp [hu]
              rw [hupd (H c k) (fun u ↦ eval_homogPart_topAt_update hMA c U u k), hupd L hL_top_upd]
            · intro w t
              have hnw3 : ∀ q : Fin 4, v ≠ lagW3 q := hv.resolve_left hvt
              have hmem : t • Pi.single v (1 : K) ∈ kerImgClosure Finset.univ Q b :=
                hWtLe2 _ (by simp [Ne.symm hvt]) (fun q ↦ by simp [Ne.symm (hnw3 q)])
              exact invariant_of_mem_kerImgClosure b hLa_ne
                (fun u ↦ eval_homogPart_topAt_update hMA c U u k) hL_top_upd
                hsurj_all (fun i _ j _ η ↦ hpair i j η) hmem w
          intro w t
          let shiftT : Vertex 4 → MvPolynomial (Vertex 4) K :=
        fun u ↦ X u + C (t * (Pi.single v (1 : K) : Vertex 4 → K) u)
          have hev_shift (F : MvPolynomial (Vertex 4) K) (u : Vertex 4 → K) :
              eval u (aeval shiftT F) = eval (u + t • Pi.single v 1) F := by
            rw [eval_aeval_sw3]
            exact congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun r ↦ by simp [shiftT])
          have hpoly_HL : aeval shiftT (H c k) * L = H c k * aeval shiftT L :=
            MvPolynomial.funext fun u ↦ by simp only [map_mul, hev_shift]; exact hinv_HL u t
          rw [hH_fac, hL_fac, map_mul, map_mul] at hpoly_HL
          have hshD_ne : aeval shiftT D ≠ 0 := fun h0 ↦ hD_ne (MvPolynomial.funext fun u ↦ by
            rw [map_zero]; have h := congrArg (MvPolynomial.eval (u - t • Pi.single v 1)) h0
            rw [hev_shift, sub_add_cancel, map_zero] at h; exact h)
          have hpoly_0 : aeval shiftT H₀ * L₀ = H₀ * aeval shiftT L₀ :=
            mul_left_cancel₀ (mul_ne_zero hshD_ne hD_ne) (by linear_combination hpoly_HL)
          simpa only [map_mul, hev_shift] using congrArg (MvPolynomial.eval w) hpoly_0
        have hdeg_zero (v : Vertex 4) (hv : v = top4V ∨ ∀ q : Fin 4, v ≠ lagW3 q) :
            H₀.degreeOf v = 0 ∧ L₀.degreeOf v = 0 :=
          degreeOf_eq_zero_of_relPrime_inv_sw3 hH0_ne hRP (hH0_deg v) (hL0_deg v) (hinv_e v hv)
        obtain ⟨p, hp_eq⟩ := exists_rename_w23V_sw3 fun v hv ↦ (hdeg_zero v (by
          rcases hv with rfl | rfl | ⟨q, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr bot4V_ne_lagW3_sw3
          · exact Or.inr (singV_ne_lagW3_sw3 q))).1
        obtain ⟨r, hr_eq⟩ := exists_rename_w23V_sw3 fun v hv ↦ (hdeg_zero v (by
          rcases hv with rfl | rfl | ⟨q, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr bot4V_ne_lagW3_sw3
          · exact Or.inr (singV_ne_lagW3_sw3 q))).2
        have hp_ne : p ≠ 0 := fun h0 ↦ hH0_ne (by rw [← hp_eq, h0, map_zero])
        have hr_ne : r ≠ 0 := fun h0 ↦ hL0_ne (by rw [← hr_eq, h0, map_zero])
        have hp_hom : p.IsHomogeneous dH := isHomogeneous_of_rename_w23V_sw3 (by rwa [hp_eq])
        have hr_hom : r.IsHomogeneous dL := isHomogeneous_of_rename_w23V_sw3 (by rwa [hr_eq])
        have hp_MA (m : Fin 10) : p.degreeOf m ≤ 1 := (degreeOf_of_rename_w23V_sw3 m).trans (by rw [hp_eq]; exact hH0_deg _)
        have hr_MA (m : Fin 10) : r.degreeOf m ≤ 1 := (degreeOf_of_rename_w23V_sw3 m).trans (by rw [hr_eq]; exact hL0_deg _)
        have hRP_pr : IsRelPrime p r := isRelPrime_of_rename_w23V_sw3 (by rw [hp_eq, hr_eq]; exact hRP)
        have hp_deg0 : p.degreeOf 0 = 0 := Nat.eq_zero_of_le_zero <|
          (degreeOf_of_rename_w23V_sw3 0).trans_eq (by rw [hp_eq]; exact (hdeg_zero (w23V 0) (Or.inr w23V_zero_ne_lagW3_sw3)).1)
        have hr_deg0 : r.degreeOf 0 = 0 := Nat.eq_zero_of_le_zero <|
          (degreeOf_of_rename_w23V_sw3 0).trans_eq (by rw [hr_eq]; exact (hdeg_zero (w23V 0) (Or.inr w23V_zero_ne_lagW3_sw3)).2)
        have hpair_10 (i : Fin 5) :
            aeval (A10Poly g i) p * aeval (A10Poly g 0) r =
              aeval (A10Poly g 0) p * aeval (A10Poly g i) r := by
          let τP : Fin 5 → Vertex 4 → MvPolynomial (Vertex 5) K := fun m v ↦
            ∑ S : Vertex 5, C (tauUp Q b (Pi.single S 1) m v) * X S
          have hev_τP (m : Fin 5) (η : Vertex 5 → K) (F : MvPolynomial (Vertex 4) K) :
              eval η (aeval (τP m) F) = eval (tauUp Q b η m) F := by
            rw [eval_aeval_sw3]
            refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun v ↦ ?_)
            dsimp only [τP]; rw [map_sum]
            have hdec : η = ∑ S : Vertex 5, η S • Pi.single S (1 : K) := by
              funext T; simp [Finset.sum_apply, Pi.single_apply]
            have hlin := congrFun (_root_.map_sum (tauUpLin Q b m)
              (fun S : Vertex 5 ↦ η S • Pi.single S (1 : K)) Finset.univ) v
            rw [← hdec, Finset.sum_apply] at hlin
            change tauUp Q b η m v = _ at hlin
            rw [hlin]; refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [map_mul, eval_C, eval_X, (tauUpLin Q b m).map_smul]
            change tauUp Q b (Pi.single S 1) m v * η S = η S * tauUp Q b (Pi.single S 1) m v; ring
          have hD_τ_ne (m : Fin 5) : aeval (τP m) D ≠ 0 := by
            obtain ⟨η, hη⟩ := hL_nz m; intro h0
            have h1 := congrArg (MvPolynomial.eval η) h0; rw [hev_τP, map_zero] at h1
            exact hη (by rw [hL_fac, map_mul, h1, zero_mul])
          have hpoly_5 : aeval (τP i) (H c k) * aeval (τP 0) L = aeval (τP 0) (H c k) * aeval (τP i) L :=
            MvPolynomial.funext fun η ↦ by simp only [map_mul, hev_τP]; exact hpair i 0 η
          rw [hH_fac, hL_fac, map_mul, map_mul, map_mul, map_mul] at hpoly_5
          have hpoly_50 : aeval (τP i) H₀ * aeval (τP 0) L₀ = aeval (τP 0) H₀ * aeval (τP i) L₀ :=
            mul_left_cancel₀ (mul_ne_zero (hD_τ_ne i) (hD_τ_ne 0)) (by linear_combination hpoly_5)
          refine MvPolynomial.funext fun e ↦ ?_
          have h := congrArg (MvPolynomial.eval (embedEdge e)) hpoly_50; simp only [map_mul, hev_τP] at h
          have hev_p (m : Fin 5) : eval (tauUp Q b (embedEdge e) m) H₀ = eval (A10Mat g m e) p := by
            rw [← hp_eq, eval_rename]
            exact congrArg (fun f ↦ MvPolynomial.eval f p) (funext fun t ↦ by
              dsimp only [Function.comp_apply]
              rw [tauUp_embedEdge_eq Q b a g hW23 e m, embed10_apply_w23V])
          have hev_r (m : Fin 5) : eval (tauUp Q b (embedEdge e) m) L₀ = eval (A10Mat g m e) r := by
            rw [← hr_eq, eval_rename]
            exact congrArg (fun f ↦ MvPolynomial.eval f r) (funext fun t ↦ by
              dsimp only [Function.comp_apply]
              rw [tauUp_embedEdge_eq Q b a g hW23 e m, embed10_apply_w23V])
          rw [hev_p i, hev_r 0, hev_p 0, hev_r i] at h
          simpa only [map_mul, eval_aeval_sw3, eval_A10Poly_sw3] using h
        have hsemi_of {P₁ P₂ : MvPolynomial (Fin 10) K} {d₁ : ℕ} (hP₁_ne : P₁ ≠ 0) (hP₁_hom : P₁.IsHomogeneous d₁)
            (hRP12 : IsRelPrime P₁ P₂)
            (hpr : ∀ i : Fin 5, aeval (A10Poly g i) P₁ * aeval (A10Poly g 0) P₂ =
              aeval (A10Poly g 0) P₁ * aeval (A10Poly g i) P₂) :
            ∃ c₁ : Fin 5 → K, (∀ i, c₁ i ≠ 0) ∧
              ∀ i : Fin 5, aeval (A10Poly g i) P₁ = C (c₁ i) * aeval (A10Poly g 0) P₁ := by
          have hne_i (m : Fin 5) : aeval (A10Poly g m) P₁ ≠ 0 := fun h0 ↦ hP₁_ne (MvPolynomial.funext fun y ↦ by
            rw [map_zero]
            have h1 := congrArg (MvPolynomial.eval (A10MatInv g m y)) h0
            simpa only [eval_aeval_sw3, eval_A10Poly_sw3, A10Mat_A10MatInv hg m y, map_zero] using h1)
          have hex (i : Fin 5) : ∃ ci : K, ci ≠ 0 ∧ aeval (A10Poly g i) P₁ = C ci * aeval (A10Poly g 0) P₁ := by
            have hRP0 := isRelPrime_aeval_A10Poly_sw3 hg 0 hRP12
            have hdvd : aeval (A10Poly g 0) P₁ ∣ aeval (A10Poly g i) P₁ :=
              hRP0.dvd_of_dvd_mul_right ⟨aeval (A10Poly g i) P₂, hpr i⟩
            exact eq_C_mul_of_dvd_same_deg_sw3 (hne_i 0) (hne_i i)
              (isHomogeneous_aeval_A10Poly_sw3 0 hP₁_hom) (isHomogeneous_aeval_A10Poly_sw3 i hP₁_hom) hdvd
          choose c₁ hc₁ hceq using hex; exact ⟨c₁, hc₁, hceq⟩
        obtain ⟨cp, hcp_ne, hcp_eq⟩ := hsemi_of hp_ne hp_hom hRP_pr hpair_10
        obtain ⟨cr, hcr_ne, hcr_eq⟩ := hsemi_of hr_ne hr_hom hRP_pr.symm
          (fun i ↦ by linear_combination -(hpair_10 i))
        have hconst_of {P₁ : MvPolynomial (Fin 10) K} {d₁ : ℕ} (hP₁_ne : P₁ ≠ 0)
            (hP₁_hom : P₁.IsHomogeneous d₁) (hP₁_MA : ∀ m, P₁.degreeOf m ≤ 1)
            (hP₁_d0 : P₁.degreeOf 0 = 0) {c₁ : Fin 5 → K} (hc₁ : ∀ i, c₁ i ≠ 0)
            (heq₁ : ∀ i, aeval (A10Poly g i) P₁ = C (c₁ i) * aeval (A10Poly g 0) P₁) :
            ∃ α₁ : K, α₁ ≠ 0 ∧ P₁ = C α₁ := by
          rcases multiaffine_gamma_semiInv_classify_all hg hP₁_ne hP₁_hom hP₁_MA hc₁ heq₁ with
            ⟨_, α₁, hα1, hP⟩ | ⟨_, α₁, hα1, hP⟩ | ⟨_, _, _, _, α₁, hα1, hP⟩ | ⟨_, _, _, _, α₁, hα1, hP⟩
          · exact ⟨α₁, hα1, hP⟩
          · exfalso; rw [hP, MvPolynomial.degreeOf_mul_eq (C_ne_zero.mpr hα1)
              (fun h0 ↦ P1Poly_ne_w2Free hg (by rw [h0, degreeOf_zero])), degreeOf_C, zero_add] at hP₁_d0
            exact P1Poly_ne_w2Free hg hP₁_d0
          · exfalso; rw [hP, MvPolynomial.degreeOf_mul_eq (C_ne_zero.mpr hα1)
              (fun h0 ↦ P2Poly_ne_w2Free (hg 0) (by rw [h0, degreeOf_zero])), degreeOf_C, zero_add] at hP₁_d0
            exact P2Poly_ne_w2Free (hg 0) hP₁_d0
          · exfalso; rw [hP, MvPolynomial.degreeOf_mul_eq (C_ne_zero.mpr hα1)
              (fun h0 ↦ P2AltPoly_ne_w2Free (hg 0) (by rw [h0, degreeOf_zero])), degreeOf_C, zero_add] at hP₁_d0
            exact P2AltPoly_ne_w2Free (hg 0) hP₁_d0
        obtain ⟨αp, hαp, hpv⟩ := hconst_of hp_ne hp_hom hp_MA hp_deg0 hcp_ne hcp_eq
        obtain ⟨αr, hαr, hrv⟩ := hconst_of hr_ne hr_hom hr_MA hr_deg0 hcr_ne hcr_eq
        have hH_eq : H c k = C (αp / αr) * L := by
          have hC : (C (αp / αr) : MvPolynomial (Vertex 4) K) * C αr = C αp := by
            rw [← map_mul, div_mul_cancel₀ _ hαr]
          rw [hH_fac, hL_fac, ← hp_eq, ← hr_eq, hpv, hrv, rename_C, rename_C]
          calc D * C αp = D * (C (αp / αr) * C αr) := by rw [hC]
            _ = C (αp / αr) * (D * C αr) := by ring
        have hka : k = a_ord := by
          obtain ⟨s, hs⟩ : ∃ s, L.coeff s ≠ 0 := by
            by_contra hall; push Not at hall
            exact hLa_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact hall t)
          have h1 := hL_hom hs
          have hs' : (H c k).coeff s ≠ 0 := by rw [hH_eq, coeff_C_mul]; exact mul_ne_zero (div_ne_zero hαp hαr) hs
          exact (hH_hom hs').symm.trans h1
        exact ⟨hka, αp / αr, div_ne_zero hαp hαr, hH_eq⟩
      have hbelow : ∀ m < a_ord, H 0 m = 0 := by
        intro m; induction m using Nat.strong_induction_on with
        | ind m ih => intro hma; by_contra hne; have hka := (hclass 0 m (fun j hj ↦ ih j hj (hj.trans hma)) hne).1; omega
      have hshift_add (P₁ P₂ : MvPolynomial (Vertex 4) K) :
          shiftPolyBT U (P₁ + P₂) = shiftPolyBT U P₁ + shiftPolyBT U P₂ := by
        unfold shiftPolyBT; rw [eval₂_add]
      have hshift_C_mul (c₁ : K) (P₁ : MvPolynomial (Vertex 4) K) :
          shiftPolyBT U (C c₁ * P₁) = C c₁ * shiftPolyBT U P₁ := by
        unfold shiftPolyBT; rw [eval₂_mul, eval₂_C]
      have hhom_add (m : ℕ) (P₁ P₂ : MvPolynomial (Vertex 4) K) :
          homogPartBT m (P₁ + P₂) = homogPartBT m P₁ + homogPartBT m P₂ := by
        ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_homogPartBT, coeff_homogPartBT]
        split_ifs <;> ring
      have hhom_C_mul (m : ℕ) (c₁ : K) (P₁ : MvPolynomial (Vertex 4) K) :
          homogPartBT m (C c₁ * P₁) = C c₁ * homogPartBT m P₁ := by
        ext s; rw [coeff_homogPartBT, coeff_C_mul, coeff_C_mul, coeff_homogPartBT]
        split_ifs <;> ring
      obtain ⟨c', hc'_eq⟩ : ∃ c' : K, H c' a_ord = 0 := by
        by_cases hH0a : H 0 a_ord = 0
        · exact ⟨0, hH0a⟩
        · obtain ⟨_, ρ, _, hHeq⟩ := hclass 0 a_ord hbelow hH0a
          refine ⟨-ρ, ?_⟩
          have hlin : H (-ρ) a_ord = H 0 a_ord + C (-ρ) * L := by
            dsimp only [H, L]
            have htop : topAt (-ρ) Q = topAt 0 Q + C (-ρ) * pderiv top4V Q := by unfold topAt; simp
            rw [htop, hshift_add, hshift_C_mul, hhom_add, hhom_C_mul]
          rw [hlin, hHeq, map_neg]; ring
      have hbelow_c' : ∀ m < a_ord, H c' m = 0 := by
        intro m hm
        have hlin : H c' m = H 0 m + C c' * homogPartBT m (shiftPolyBT U (pderiv top4V Q)) := by
          dsimp only [H]; have htop : topAt c' Q = topAt 0 Q + C c' * pderiv top4V Q := by unfold topAt; simp
          rw [htop, hshift_add, hshift_C_mul, hhom_add, hhom_C_mul]
        rw [hlin, hbelow m hm, hAmin m hm, mul_zero, add_zero]
      have hall_c' : ∀ m : ℕ, H c' m = 0 := by
        intro m; induction m using Nat.strong_induction_on with
        | ind m ih =>
          rcases lt_trichotomy m a_ord with hlt | rfl | hgt
          · exact hbelow_c' m hlt
          · exact hc'_eq
          · by_contra hne; have hma := (hclass c' m ih hne).1; omega
      have htop_zero : topAt c' Q = 0 := by
        have hsh0 : shiftPolyBT U (topAt c' Q) = 0 := by
          by_contra hne; obtain ⟨m, hm⟩ := exists_homogPartBT_ne_zero hne; exact hm (hall_c' m)
        by_contra hne; exact shiftPolyBT_ne_zero U hne hsh0
      have hQ_fac : Q = (X top4V - C c') * pderiv top4V Q := by
        have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
        have hB : killVarBT top4V Q = -(C c' * pderiv top4V Q) := by unfold topAt at htop_zero; linear_combination htop_zero
        rw [hB] at hdecomp; linear_combination hdecomp
      rcases hC.irreducible.isUnit_or_isUnit hQ_fac with hu1 | hu2
      · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu1
        have h0 := congrArg (MvPolynomial.eval (fun _ ↦ c')) hu_eq; simp [map_mul, eval_X, eval_C] at h0
      · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu2
        have h0 := congrArg (MvPolynomial.eval U) hu_eq; rw [map_mul, map_one, hU_def, hAU, zero_mul] at h0
        exact zero_ne_one h0
  · push Not at ha_ne
    refine false_of_w3Only_of_sing hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx hDr_ne hg ?_
    intro η i q
    rw [hW23 η i q]
    have h0 : ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [ha_ne r, zero_mul]
    rw [h0, zero_add]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
