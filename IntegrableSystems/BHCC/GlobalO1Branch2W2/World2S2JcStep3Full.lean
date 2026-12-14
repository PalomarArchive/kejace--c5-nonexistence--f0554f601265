module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcStep3Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcStep3S4

/-!
# World II, Subcase S2, `G ≡ 0` (`Q ∈ J_c`): Complete `s = 4` Step 1→2→3 Chain (`World2S2JcStep3Full`)

Completes the pure-kernel arbitrary-characteristic (`[Field K] [Infinite K]`) `s = 4` chain:

1. **`uni_eq_zero_of_mobius_eval_eq_zero`**:
   Any univariate polynomial `p : Polynomial K` (of ANY degree) vanishing on the image of a
   nonconstant Möbius map `t ↦ -(γ * t + δ) / (α * t + β)` (`α * δ - β * γ ≠ 0`) away from
   the roots of a nonzero polynomial `q ≠ 0` is identically zero.
2. **`step1_indep_lagW3_of_s4`**:
   3-slot diagonal Möbius sweep upgrading `polarity_kill_mobiusDisc_at_U0` to full vanishing
   `∀ w : Vertex 4 → K, w bot4V = 0 → eval w (mobiusDisc P (lagW3 q)) = 0`!
3. **`indep_lagW3_of_all_mobiusDisc_bot4V_zero`**:
   Chains `mobiusDisc P (lagW3 q)|_{bot4V = 0} = 0` across all 4 weight-3 slots `q = 0, 1, 2, 3`
   to prove `eval w₁ B * eval w₂ A = eval w₂ B * eval w₁ A` on `{bot4V = 0}` whenever `w₁ = w₂`
   on weight `≤ 2`.
4. **`s4_step123_reduction`**:
   Full composition of Step 1 + Step 2 (`step2_div_bot4V_of_indep_lagW3`) + Step 3
   (`step3_kill_div_bot4V_of_Wbot_ne` + `bot4V_Wbot_sing0_dichotomy`), reducing the `s = 4`
   vanishing stratum to EITHER `X bot4V * X (singV 0) ∣ topAt c₀ P` OR codimension-2 vanishing
   `∀ w, w bot4V = 0 → w (singV 0) = 0 → eval w P = 0`.
5. **`kill_div_sing0_topAt_of_W_w201_ne`** & **`s4_reduce_to_codim2`**:
   Eliminates `X (singV 0) ∣ topAt c₀ P` via `peel_four_lower_faces` on `Z = {initWt2F 0 1}`,
   `k_hit = 2` (since `Z` misses `U_2`, `L_0`, and `L_1` completely!), leaving ONLY codimension-2
   vanishing `{bot4V = 0, singV 0 = 0}`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

section Step3Full

universe u_K
variable {K : Type u_K} [Field K]

/-! ### 1. Combinatorial helpers and generic Möbius sweep -/

/-- Weight-1 initial vertex `e_i` of the 5-cube (definitionally equal to `initWt1` / `initWt1'`). -/
def initWt1F (i : Fin 5) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k = i), by revert i; decide⟩

/-- Weight-2 initial vertex `e_i + e_j` of the 5-cube (definitionally equal to `initWt2'`). -/
def initWt2F (i j : Fin 5) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k = i ∨ k = j), by revert i j; decide⟩

/-- Weight-3 initial vertex of the 5-cube with bits `i = false`, `j = false`, all others `true`. -/
def edge5F (i j : Fin 5) (hij : i ≠ j := by decide) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k ≠ i ∧ k ≠ j), by revert i j hij; decide⟩

/-- Weight-2 vertex of the 4-cube with bits `i, j = true`, others `false`. -/
def w2VF (i j : Fin 4) : Vertex 4 :=
  fun k ↦ decide (k = i ∨ k = j)

private theorem wt_ins_false_lt4_sf (l : Fin 5) (u : Vertex 4) (hu : u ≠ top4V) :
    Cube.weight (Fin.insertNth l false u : Vertex 5) < 4 := by
  revert l u hu; decide

private theorem not_wt_ins_false_top4V_lt4_sf (l : Fin 5) :
    ¬ Cube.weight (Fin.insertNth l false top4V : Vertex 5) < 4 := by
  revert l; decide

private theorem wt_ins_true_lt4_sf (i : Fin 5) (u : Vertex 4) (hu : Cube.weight u ≤ 2) :
    Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 := by
  revert i u hu; decide

private theorem eq_singV_or_w2_or_lagW3_or_top4V (u : Vertex 4) :
    u = bot4V ∨ (1 ≤ Cube.weight u ∧ Cube.weight u ≤ 2) ∨ Cube.weight u = 3 ∨ u = top4V := by
  revert u; decide

private theorem lagW3_wt4_ins_sf (i : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 := by
  revert i q; decide

private theorem lagW3_missCoord_ins_sf (i : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth i true (lagW3 q) : Vertex 5) = i.succAbove q := by
  revert i q; decide

private theorem eq_lagW3_of_wt3_sf (u : Vertex 4) (hu : Cube.weight u = 3) :
    ∃ r : Fin 4, u = lagW3 r := by
  revert u hu; decide

private theorem lagW3_inj_sf : Injective lagW3 := by
  intro a b h; revert a b h; decide

private theorem v5_ins_same_sf (i : Fin 5) (b : Bool) (u : Vertex 4) :
    (Fin.insertNth i b u : Vertex 5) i = b := by
  revert i b u; decide

private theorem v5_rem_ins_sf (i : Fin 5) (b : Bool) (u : Vertex 4) :
    Fin.removeNth i (Fin.insertNth i b u : Vertex 5) = u := by
  revert i b u; decide

private theorem initWt1F_wt1_false_iff (j : Fin 5) (M : InitialVertex 4) :
    (Cube.weight M.1 = 1 ∧ M.1 j = false) ↔ ∃ r : Fin 4, M = initWt1F (j.succAbove r) := by
  constructor
  · intro ⟨hw, hf⟩
    have hex : ∃ r : Fin 4, M.1 = (initWt1F (j.succAbove r)).1 := by revert j M hw hf; decide
    obtain ⟨r, hr⟩ := hex
    exact ⟨r, Subtype.ext hr⟩
  · rintro ⟨r, rfl⟩; revert j r; decide

private theorem ins_true_0_bot4V_eq_initWt1F0 :
    (Fin.insertNth (0 : Fin 5) true bot4V : Vertex 5) = (initWt1F 0).1 := by
  decide

private theorem ins_true_0_wt_ge2 (u : Vertex 4) (hu : 1 ≤ Cube.weight u) :
    Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) ≠ 1 := by
  revert u hu; decide

private theorem eval_aeval_sf {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ K) (a : τ → K) (Q : MvPolynomial σ K) :
    eval a (aeval f Q) = eval (fun s ↦ eval a (f s)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add p₁ p₂ h1 h2 => simp only [map_add, h1, h2]
  | mul_X p₁ s h1 => simp only [map_mul, aeval_X, eval_X, h1]

private noncomputable def lowSubSF (l : Fin 5) : Vertex 4 → MvPolynomial (InitialVertex 4) K :=
  fun u ↦ if hu : u = top4V then 0 else X ⟨Fin.insertNth l false u, wt_ins_false_lt4_sf l u hu⟩

private theorem eval_lowSubSF (l : Fin 5) (b : InitialData 4 K) (Q : MvPolynomial (Vertex 4) K) :
    eval b (aeval (lowSubSF (K := K) l) Q) = eval (lower4 b l) Q := by
  rw [eval_aeval_sf]
  congr 2; funext u
  dsimp only [lowSubSF]; unfold lower4 ext0
  by_cases hu : u = top4V
  · subst hu; rw [dite_eq_left rfl, dite_eq_right (not_wt_ins_false_top4V_lt4_sf l), map_zero]
  · rw [dite_eq_right hu, dite_eq_left (wt_ins_false_lt4_sf l u hu), eval_X]

/-- **Generic Univariate Möbius Sweep (`[Infinite K]`):**
If a univariate polynomial `p : Polynomial K` (of arbitrary degree) vanishes at
`-(γ * t + δ) / (α * t + β)` (`α * δ - β * γ ≠ 0`) for every `t : K` with `q.eval t ≠ 0`
(where `q ≠ 0`) and `α * t + β ≠ 0`, then `p = 0`. -/
theorem uni_eq_zero_of_mobius_eval_eq_zero [Infinite K]
    (p q : Polynomial K) (hq : q ≠ 0)
    (α β γ δ : K) (hdet : α * δ - β * γ ≠ 0)
    (hvan : ∀ t : K, q.eval t ≠ 0 → α * t + β ≠ 0 → p.eval (-(γ * t + δ) / (α * t + β)) = 0) :
    p = 0 := by
  classical
  by_contra hp_ne
  let lin : Polynomial K := Polynomial.C α * Polynomial.X + Polynomial.C β
  have hlin_ne : lin ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
    have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
    simp [lin] at hc0 hc1
    exact hdet (by rw [hc0, hc1]; ring)
  let bad : Finset K := q.roots.toFinset ∪ lin.roots.toFinset
  let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
  have hlin_eval (t : K) : lin.eval t = α * t + β := by simp [lin]
  have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
    have h1 : t ∉ q.roots.toFinset := fun h ↦ ht (Finset.mem_union_left _ h)
    have h2 : t ∉ lin.roots.toFinset := fun h ↦ ht (Finset.mem_union_right _ h)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq] at h1
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hlin_ne] at h2
    exact ⟨h1, by rwa [← hlin_eval]⟩
  have hinj : Set.InjOn f {t : K | t ∉ bad} := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hd1 : α * t₁ + β ≠ 0 := (hgood t₁ ht₁).2
    have hd2 : α * t₂ + β ≠ 0 := (hgood t₂ ht₂).2
    have hcr : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
      have h1 := congrArg (fun x ↦ x * (α * t₁ + β) * (α * t₂ + β)) heq
      dsimp only [f] at h1
      rw [div_mul_cancel₀ _ hd1] at h1
      have h2 : -(γ * t₂ + δ) / (α * t₂ + β) * (α * t₁ + β) * (α * t₂ + β) =
          -(γ * t₂ + δ) * (α * t₁ + β) := by
        rw [mul_right_comm, div_mul_cancel₀ _ hd2]
      rw [h2] at h1; exact h1
    have hmul : (α * δ - β * γ) * (t₁ - t₂) = 0 := by linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdet)
  have hmaps : Set.MapsTo f {t : K | t ∉ bad} (p.roots.toFinset : Set K) := by
    intro t ht
    obtain ⟨hqt, hlt⟩ := hgood t ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact hvan t hqt hlt
  have hinf : ({t : K | t ∉ bad} : Set K).Infinite :=
    (Set.infinite_univ.diff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)
  have hfin : (f '' {t : K | t ∉ bad}).Finite :=
    (Finset.finite_toSet p.roots.toFinset).subset (by rintro _ ⟨t, ht, rfl⟩; exact hmaps ht)
  exact (hinf.image hinj) hfin

/-! ### 2. 3-Slot Diagonal Möbius Sweep (`step1_indep_lagW3_of_s4`) -/

set_option maxHeartbeats 1200000 in
/-- **Step 1b (3-Slot Diagonal Möbius Sweep):**
Upgrades `polarity_kill_mobiusDisc_at_U0` (which kills `mobiusDisc P (lagW3 q)` at `U_0` on the
codimension-4 subspace `Z_j`, `j = 0.succAbove q`) to FULL vanishing on `{bot4V = 0}`:
`∀ w : Vertex 4 → K, w bot4V = 0 → eval w (mobiusDisc P (lagW3 q)) = 0`!

For each of the 3 remaining lower faces `L_m` (`m ∈ Fin 5 \ {0, j}`), we only need ONE sweep
vertex `v_m : InitialVertex 4` lying in `L_m`, outside `U_0`, outside `Z_j`, and outside the
other two faces `L_{m'}` (`m' ∈ Fin 5 \ {0, j, m}`), at which `mobiusDisc P (rem m v_m)` is
generically nonzero on `L_m|_{Z_j}` (e.g. `edge5F 0 m` giving `lagW3 0`, or the weight-2
vertex `e_k + e_l` with `{k, l} = Fin 5 \ {0, j, m}`). -/
theorem step1_indep_lagW3_of_s4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P)
    (hV4 : ∀ w : Vertex 4 → K, (∀ r : Fin 4, w (singV r) = 0) → eval w P = 0)
    (q : Fin 4)
    (hA_min4 : ∀ m : Fin 5, m ≠ (0 : Fin 5).succAbove q →
      ∃ b : InitialData 4 K, (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
        eval (lower4 b m) (pderiv top4V P) ≠ 0)
    (hUj_ne : ∃ b : InitialData 4 K,
      (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
      (∀ m : Fin 5, m ≠ (0 : Fin 5).succAbove q → eval (lower4 b m) (pderiv top4V P) ≠ 0) ∧
      (eval (upLimB b (lowVal P b) ((0 : Fin 5).succAbove q)) (pderiv top4V P) ≠ 0 ∨
       eval (upLimB b (lowVal P b) ((0 : Fin 5).succAbove q)) (killVarBT top4V P) ≠ 0))
    (hW_sweep : ∀ i : Fin 3,
      let m := (0 : Fin 5).succAbove (q.succAbove i)
      ∃ (v : InitialVertex 4) (b : InitialData 4 K),
        v.1 0 = false ∧ v.1 m = false ∧
        (∀ r : Fin 4, v ≠ initWt1F (((0 : Fin 5).succAbove q).succAbove r)) ∧
        (∀ i' : Fin 3, i' ≠ i → v.1 ((0 : Fin 5).succAbove (q.succAbove i')) = true) ∧
        (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
        eval (lower4 b m) (mobiusDisc P (Fin.removeNth m v.1)) ≠ 0) :
    ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (mobiusDisc P (lagW3 q)) = 0 := by
  classical
  set j : Fin 5 := (0 : Fin 5).succAbove q
  have hj0 : j ≠ 0 := Fin.succAbove_ne 0 q
  have hMA := hC.multiAffine
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V v P).trans (hMA v)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun v ↦ (degreeOf_killVarBT_le top4V v P).trans (hMA v)
  set W := mobiusDisc P (lagW3 q)
  have hW_degq : W.degreeOf (lagW3 q) = 0 := by
    have hWeq : W = pderiv (lagW3 q) (killVarBT top4V P) * killVarBT (lagW3 q) (pderiv top4V P) -
        killVarBT (lagW3 q) (killVarBT top4V P) * pderiv (lagW3 q) (pderiv top4V P) := by
      unfold W mobiusDisc
      have hAd := eq_killVarBT_add_X_mul_pderiv (hA_ma (lagW3 q))
      have hBd := eq_killVarBT_add_X_mul_pderiv (hB_ma (lagW3 q))
      linear_combination pderiv (lagW3 q) (killVarBT top4V P) * hAd - pderiv (lagW3 q) (pderiv top4V P) * hBd
    rw [hWeq]
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (lagW3 q) _ _).trans (max_le ?_ ?_))
    · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_pderiv_self_eq_zero_bt (hB_ma _), degreeOf_killVarBT_self])
    · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_killVarBT_self, degreeOf_pderiv_self_eq_zero_bt (hA_ma _)])
  have hW_top : W.degreeOf top4V = 0 := by
    unfold W mobiusDisc
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
    · exact (degreeOf_mul_le _ _ _).trans (by rw [hA_top, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hB_top))
    · exact (degreeOf_mul_le _ _ _).trans (by rw [hB_top, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hA_top))
  -- Choose sweep vertices `v : Fin 3 → InitialVertex 4` and witnesses `bW : Fin 3 → InitialData 4 K`
  let qSlot (i : Fin 3) : Fin 4 := q.succAbove i
  let mSlot (i : Fin 3) : Fin 5 := (0 : Fin 5).succAbove (q.succAbove i)
  have hqSlot_ne (i : Fin 3) : qSlot i ≠ q := Fin.succAbove_ne q i
  have hqSlot_inj : Injective qSlot := Fin.succAbove_right_injective
  have hmSlot_ne0 (i : Fin 3) : mSlot i ≠ 0 := Fin.succAbove_ne 0 _
  have hmSlot_nej (i : Fin 3) : mSlot i ≠ j := fun h ↦ hqSlot_ne i (Fin.succAbove_right_injective h)
  have hmSlot_inj : Injective mSlot := fun i₁ i₂ h ↦
    hqSlot_inj (Fin.succAbove_right_injective h)
  choose v bW hv0 hvm hvZ hv_other hbW_Z hbW_W using hW_sweep
  -- Projection `zSub : InitialData 4 K → InitialData 4 K` zeroing out `Z_j`!
  let zSub (a : InitialData 4 K) : InitialData 4 K :=
    fun M ↦ if Cube.weight M.1 = 1 ∧ M.1 j = false then 0 else a M
  have hzSub_Z (a : InitialData 4 K) (r : Fin 4) : zSub a (initWt1F (j.succAbove r)) = 0 := by
    dsimp only [zSub]
    rw [ite_eq_left ((initWt1F_wt1_false_iff j _).mpr ⟨r, rfl⟩)]
  have hzSub_eq_self (b : InitialData 4 K) (hb : ∀ r : Fin 4, b (initWt1F (j.succAbove r)) = 0) :
      zSub b = b := by
    funext M; dsimp only [zSub]
    by_cases h : Cube.weight M.1 = 1 ∧ M.1 j = false
    · rw [ite_eq_left h]
      obtain ⟨r, rfl⟩ := (initWt1F_wt1_false_iff j M).mp h
      exact (hb r).symm
    · rw [ite_eq_right h]
  have hzSub_update_of_notZ (a : InitialData 4 K) (M₀ : InitialVertex 4)
      (hM₀ : ∀ r : Fin 4, M₀ ≠ initWt1F (j.succAbove r)) (t : K) :
      zSub (update a M₀ t) = update (zSub a) M₀ t := by
    funext M; dsimp only [zSub]
    by_cases hM : M = M₀
    · subst hM
      have hnot : ¬ (Cube.weight M.1 = 1 ∧ M.1 j = false) := fun h ↦ by
        obtain ⟨r, hr⟩ := (initWt1F_wt1_false_iff j M).mp h
        exact hM₀ r hr
      rw [ite_eq_right hnot, update_self, update_self]
    · rw [update_of_ne hM, update_of_ne hM]
  let killZ (S : MvPolynomial (InitialVertex 4) K) : MvPolynomial (InitialVertex 4) K :=
    aeval (fun M : InitialVertex 4 ↦ if Cube.weight M.1 = 1 ∧ M.1 j = false then (0 : MvPolynomial (InitialVertex 4) K) else X M) S
  have hev_killZ (a : InitialData 4 K) (S : MvPolynomial (InitialVertex 4) K) :
      eval a (killZ S) = eval (zSub a) S := by
    dsimp only [killZ]; rw [eval_aeval_sf]
    congr 2; funext M; dsimp only [zSub]
    by_cases h : Cube.weight M.1 = 1 ∧ M.1 j = false
    · rw [ite_eq_left h, ite_eq_left h, map_zero]
    · rw [ite_eq_right h, ite_eq_right h, eval_X]
  -- Nonzero locus polynomial `H` on `InitialVertex 4` combining `A(L_k)` (`k ≠ j`) and `W_{rem m_i (v i)}(L_{m_i})` (`i : Fin 3`)!
  let H : MvPolynomial (InitialVertex 4) K :=
    (∏ k ∈ Finset.univ.erase j, killZ (aeval (lowSubSF (K := K) k) (pderiv top4V P))) *
    (∏ i : Fin 3, killZ (aeval (lowSubSF (K := K) (mSlot i)) (mobiusDisc P (Fin.removeNth (mSlot i) (v i).1))))
  have hH_ne : H ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    · obtain ⟨b₁, hb₁_Z, hb₁_A⟩ := hA_min4 k (Finset.mem_erase.mp hk).1
      intro h0
      have he := congrArg (MvPolynomial.eval b₁) h0
      rw [map_zero, hev_killZ, hzSub_eq_self b₁ hb₁_Z, eval_lowSubSF] at he
      exact hb₁_A he
    · intro h0
      have he := congrArg (MvPolynomial.eval (bW i)) h0
      rw [map_zero, hev_killZ, hzSub_eq_self (bW i) (hbW_Z i), eval_lowSubSF] at he
      exact hbW_W i he
  have hH_A (a : InitialData 4 K) (haH : eval a H ≠ 0) (k : Fin 5) (hkj : k ≠ j) :
      eval (lower4 (zSub a) k) (pderiv top4V P) ≠ 0 := by
    have h1 := left_ne_zero_of_mul (by dsimp only [H] at haH; rw [map_mul] at haH; exact haH)
    rw [map_prod] at h1
    have h2 := Finset.prod_ne_zero_iff.mp h1 k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    rwa [hev_killZ, eval_lowSubSF] at h2
  have hH_W (a : InitialData 4 K) (haH : eval a H ≠ 0) (i : Fin 3) :
      eval (lower4 (zSub a) (mSlot i)) (mobiusDisc P (Fin.removeNth (mSlot i) (v i).1)) ≠ 0 := by
    have h1 := right_ne_zero_of_mul (by dsimp only [H] at haH; rw [map_mul] at haH; exact haH)
    rw [map_prod] at h1
    have h2 := Finset.prod_ne_zero_iff.mp h1 i (Finset.mem_univ i)
    rwa [hev_killZ, eval_lowSubSF] at h2
  -- Base (0 slots freed): `polarity_kill_mobiusDisc_at_U0`!
  have hbase (a : InitialData 4 K) (haH : eval a H ≠ 0) :
      eval (update (upLimB (zSub a) (lowVal P (zSub a)) 0) (lagW3 q) 0) W = 0 :=
    polarity_kill_mobiusDisc_at_U0 hC hV4 q hA_min4 hUj_ne (zSub a) (hzSub_Z a) (hH_A a haH)
  -- Reusable 1-slot diagonal Möbius sweep: free `lagW3 (qSlot i)` for ANY `i : Fin 3`!
  have hsweep_one (i : Fin 3) (F : MvPolynomial (Vertex 4) K)
      (hF_top : F.degreeOf top4V = 0)
      (hvan : ∀ a : InitialData 4 K, eval a H ≠ 0 →
        eval (update (upLimB (zSub a) (lowVal P (zSub a)) 0) (lagW3 q) 0) F = 0) :
      ∀ (a : InitialData 4 K), eval a H ≠ 0 → ∀ z : K,
        eval (update (update (upLimB (zSub a) (lowVal P (zSub a)) 0) (lagW3 q) 0)
          (lagW3 (qSlot i)) z) F = 0 := by
    intro a haH z
    let s : Vertex 4 := Fin.removeNth (mSlot i) (v i).1
    have hs_top : s ≠ top4V := fun h1 ↦ by
      have h2 : Cube.weight (Fin.insertNth (mSlot i) false s : Vertex 5) = 4 := by
        rw [h1]; exact (by decide : ∀ k : Fin 5, Cube.weight (Fin.insertNth k false top4V : Vertex 5) = 4) (mSlot i)
      have h3 : (Fin.insertNth (mSlot i) false s : Vertex 5) = (v i).1 := by
        ext k; by_cases hk : k = mSlot i
        · subst hk; rw [v5_ins_same_sf, hvm i]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [s, Fin.insertNth_apply_succAbove, Fin.removeNth]
      have hlt := (v i).2
      rw [h3] at h2; omega
    have hlow_upd (t : K) :
        lower4 (update (zSub a) (v i) t) (mSlot i) = update (lower4 (zSub a) (mSlot i)) s t := by
      funext u; unfold lower4 ext0
      by_cases hu : u = s
      · subst hu
        have hlt : Cube.weight (Fin.insertNth (mSlot i) false s : Vertex 5) < 4 :=
          wt_ins_false_lt4_sf (mSlot i) s hs_top
        have heq : (⟨Fin.insertNth (mSlot i) false s, hlt⟩ : InitialVertex 4) = v i := by
          apply Subtype.ext; ext k
          by_cases hk : k = mSlot i
          · subst hk; dsimp only; rw [v5_ins_same_sf, hvm i]
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
            simp [s, Fin.insertNth_apply_succAbove, Fin.removeNth]
        rw [dite_eq_left hlt, heq, update_self, update_self]
      · rw [update_of_ne hu]
        by_cases hlt : Cube.weight (Fin.insertNth (mSlot i) false u : Vertex 5) < 4
        · rw [dite_eq_left hlt, dite_eq_left hlt]
          refine update_of_ne (fun h1 ↦ hu ?_) t (zSub a)
          have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth (mSlot i) x.1) h1
          simpa [s, v5_rem_ins_sf] using h2
        · rw [dite_eq_right hlt, dite_eq_right hlt]
    have hlow_other (i' : Fin 3) (hne : i' ≠ i) (t : K) :
        lower4 (update (zSub a) (v i) t) (mSlot i') = lower4 (zSub a) (mSlot i') := by
      funext u; unfold lower4 ext0
      by_cases hlt : Cube.weight (Fin.insertNth (mSlot i') false u : Vertex 5) < 4
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        refine update_of_ne (fun h1 ↦ ?_) t (zSub a)
        have h2 := congrArg (fun x : InitialVertex 4 ↦ x.1 (mSlot i')) h1
        dsimp only at h2; rw [v5_ins_same_sf, hv_other i i' hne] at h2
        exact Bool.noConfusion h2
      · rw [dite_eq_right hlt, dite_eq_right hlt]
    -- Compute linear coefficients `α, β, γ, δ` of `A(L_{m_i})` and `B(L_{m_i})` in `t`!
    set w0 := lower4 (zSub a) (mSlot i)
    set α := eval w0 (pderiv s (pderiv top4V P))
    set β := eval w0 (killVarBT s (pderiv top4V P))
    set γ := eval w0 (pderiv s (killVarBT top4V P))
    set δ := eval w0 (killVarBT s (killVarBT top4V P))
    have hdet : α * δ - β * γ ≠ 0 := by
      have hWeq : eval w0 (mobiusDisc P s) = -(α * δ - β * γ) := by
        unfold mobiusDisc
        have hAd := congrArg (MvPolynomial.eval w0) (eq_killVarBT_add_X_mul_pderiv (hA_ma s))
        have hBd := congrArg (MvPolynomial.eval w0) (eq_killVarBT_add_X_mul_pderiv (hB_ma s))
        simp only [map_sub, map_add, map_mul, eval_X] at hAd hBd ⊢
        rw [hAd, hBd]; dsimp only [α, β, γ, δ]; ring
      intro h0
      exact hH_W a haH i (by rw [hWeq, h0, neg_zero])
    have hAt (t : K) : eval (lower4 (update (zSub a) (v i) t) (mSlot i)) (pderiv top4V P) = α * t + β := by
      rw [hlow_upd t]
      have h1 := congrArg (MvPolynomial.eval (update w0 s t)) (eq_killVarBT_add_X_mul_pderiv (hA_ma s))
      simp only [map_add, map_mul, eval_X, update_self] at h1
      have hpd : eval (update w0 s t) (pderiv s (pderiv top4V P)) = α :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt (hA_ma s))
          (fun u hu ↦ update_of_ne hu t w0)
      have hkv : eval (update w0 s t) (killVarBT s (pderiv top4V P)) = β := by
        rw [eval_killVarBT, update_idem, ← eval_killVarBT]
      rw [h1, hpd, hkv]; ring
    have hBt (t : K) : eval (lower4 (update (zSub a) (v i) t) (mSlot i)) (killVarBT top4V P) = γ * t + δ := by
      rw [hlow_upd t]
      have h1 := congrArg (MvPolynomial.eval (update w0 s t)) (eq_killVarBT_add_X_mul_pderiv (hB_ma s))
      simp only [map_add, map_mul, eval_X, update_self] at h1
      have hpd : eval (update w0 s t) (pderiv s (killVarBT top4V P)) = γ :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt (hB_ma s))
          (fun u hu ↦ update_of_ne hu t w0)
      have hkv : eval (update w0 s t) (killVarBT s (killVarBT top4V P)) = δ := by
        rw [eval_killVarBT, update_idem, ← eval_killVarBT]
      rw [h1, hpd, hkv]; ring
    let qUni : Polynomial K :=
      aeval (fun M : InitialVertex 4 ↦ if M = v i then Polynomial.X else Polynomial.C (a M)) H
    have hev_q (t : K) : qUni.eval t = eval (update a (v i) t) H := by
      dsimp only [qUni]; generalize H = Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ h1 h2 => simp only [map_add, Polynomial.eval_add, h1, h2]
      | mul_X p₁ M h1 =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
        by_cases hM : M = v i
        · subst hM; simp
        · simp [hM, update_of_ne hM]
    have hq_ne : qUni ≠ 0 := fun h0 ↦ haH (by
      have he := congrArg (Polynomial.eval (a (v i))) h0
      rw [Polynomial.eval_zero, hev_q, update_eq_self] at he; exact he)
    let prof0 : Vertex 4 → K := update (upLimB (zSub a) (lowVal P (zSub a)) 0) (lagW3 q) 0
    let pUni : Polynomial K :=
      aeval (fun u : Vertex 4 ↦ if u = lagW3 (qSlot i) then Polynomial.X else Polynomial.C (prof0 u)) F
    have hev_p (zv : K) : pUni.eval zv = eval (update prof0 (lagW3 (qSlot i)) zv) F := by
      dsimp only [pUni]; clear hvan hF_top
      induction F using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ h1 h2 => simp only [map_add, Polynomial.eval_add, h1, h2]
      | mul_X p₁ u h1 =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
        by_cases hu : u = lagW3 (qSlot i)
        · subst hu; simp
        · simp [hu, update_of_ne hu]
    have hp0 : pUni = 0 := uni_eq_zero_of_mobius_eval_eq_zero pUni qUni hq_ne α β γ δ hdet fun t hqt _ ↦ by
      rw [hev_q] at hqt
      have hprof_eq : update (upLimB (zSub (update a (v i) t)) (lowVal P (zSub (update a (v i) t))) 0) (lagW3 q) 0 =
          update prof0 (lagW3 (qSlot i)) (-(γ * t + δ) / (α * t + β)) := by
        funext u
        by_cases huq : u = lagW3 q
        · subst huq
          have hne : lagW3 q ≠ lagW3 (qSlot i) := fun h ↦ (hqSlot_ne i) (lagW3_inj_sf h).symm
          rw [update_self, update_of_ne hne]; dsimp only [prof0]; rw [update_self]
        · rw [update_of_ne huq]
          by_cases hui : u = lagW3 (qSlot i)
          · subst hui
            rw [update_self]; unfold upLimB
            have h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 (qSlot i)) : Vertex 5) = 4 :=
              lagW3_wt4_ins_sf 0 (qSlot i)
            rw [dite_eq_right (by omega), ite_eq_left h4, lagW3_missCoord_ins_sf]
            unfold lowVal
            rw [hzSub_update_of_notZ a (v i) (hvZ i) t, hAt t, hBt t]
          · rw [update_of_ne hui]; dsimp only [prof0]; rw [update_of_ne huq]
            unfold upLimB
            by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4
            · rw [dite_eq_left hlt, dite_eq_left hlt, hzSub_update_of_notZ a (v i) (hvZ i) t]
              refine update_of_ne (fun h1 ↦ ?_) t (zSub a)
              have h2 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h1
              dsimp only at h2; rw [v5_ins_same_sf, hv0 i] at h2; exact Bool.noConfusion h2
            · rw [dite_eq_right hlt, dite_eq_right hlt]
              by_cases hw4 : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4
              · rw [ite_eq_left hw4, ite_eq_left hw4]
                have h3 : Cube.weight u = 3 :=
                  (by decide : ∀ u' : Vertex 4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u' : Vertex 5) < 4 →
                    Cube.weight (Fin.insertNth (0 : Fin 5) true u' : Vertex 5) = 4 → Cube.weight u' = 3) u hlt hw4
                obtain ⟨r, rfl⟩ := eq_lagW3_of_wt3_sf u h3
                rw [lagW3_missCoord_ins_sf]
                have hrq : r ≠ q := fun h ↦ huq (congrArg lagW3 h)
                obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hrq
                have hi'ne : i' ≠ i := fun h ↦ hui (congrArg (fun x ↦ lagW3 (q.succAbove x)) h)
                unfold lowVal
                rw [hzSub_update_of_notZ a (v i) (hvZ i) t, hlow_other i' hi'ne t]
              · rw [ite_eq_right hw4, ite_eq_right hw4]
      rw [hev_p, ← hprof_eq]
      exact hvan (update a (v i) t) hqt
    rw [← hev_p, hp0, Polynomial.eval_zero]
  -- Chain `hsweep_one` across all 3 slots `i = 0, 1, 2`!
  have hstep0 (a : InitialData 4 K) (haH : eval a H ≠ 0) (z₀ : K) :
      eval (update (update (upLimB (zSub a) (lowVal P (zSub a)) 0) (lagW3 q) 0)
        (lagW3 (qSlot 0)) z₀) W = 0 :=
    hsweep_one 0 W hW_top hbase a haH z₀
  have hstep1 (z₀ : K) (a : InitialData 4 K) (haH : eval a H ≠ 0) (z₁ : K) :
      eval (update (update (update (upLimB (zSub a) (lowVal P (zSub a)) 0) (lagW3 q) 0)
        (lagW3 (qSlot 0)) z₀) (lagW3 (qSlot 1)) z₁) W = 0 := by
    let F0 : MvPolynomial (Vertex 4) K :=
      aeval (fun u : Vertex 4 ↦ if u = lagW3 (qSlot 0) then C z₀ else X u) W
    have hev_F0 (x : Vertex 4 → K) : eval x F0 = eval (update x (lagW3 (qSlot 0)) z₀) W := by
      dsimp only [F0]; rw [eval_aeval_sf]
      congr 2; funext u
      by_cases hu : u = lagW3 (qSlot 0)
      · subst hu; rw [ite_eq_left rfl, eval_C, update_self]
      · rw [ite_eq_right hu, eval_X, update_of_ne hu]
    have hF0_top : F0.degreeOf top4V = 0 := by
      refine Nat.eq_zero_of_le_zero (by
        by_contra hpos
        have hm : top4V ∈ F0.vars := mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
        have h1 := MvPolynomial.vars_bind₁
          (fun u : Vertex 4 ↦ if u = lagW3 (qSlot 0) then (C z₀ : MvPolynomial (Vertex 4) K) else X u) W hm
        obtain ⟨u, huW, htu⟩ := Finset.mem_biUnion.mp h1
        by_cases hu : u = lagW3 (qSlot 0)
        · rw [ite_eq_left hu, vars_C] at htu; exact Finset.notMem_empty _ htu
        · rw [ite_eq_right hu, vars_X, Finset.mem_singleton] at htu
          subst htu; exact mem_vars_iff_degreeOf_ne_zero.mp huW hW_top)
    have h1 := hsweep_one 1 F0 hF0_top (fun b hbH ↦ by rw [hev_F0]; exact hstep0 b hbH z₀) a haH z₁
    rw [hev_F0, update_comm (fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (hqSlot_inj (lagW3_inj_sf h)))] at h1
    exact h1
  have hstep2 (z₀ z₁ : K) (a : InitialData 4 K) (haH : eval a H ≠ 0) (z₂ : K) :
      eval (update (update (update (update (upLimB (zSub a) (lowVal P (zSub a)) 0) (lagW3 q) 0)
        (lagW3 (qSlot 0)) z₀) (lagW3 (qSlot 1)) z₁) (lagW3 (qSlot 2)) z₂) W = 0 := by
    let F1 : MvPolynomial (Vertex 4) K :=
      aeval (fun u : Vertex 4 ↦
        if u = lagW3 (qSlot 0) then C z₀
        else if u = lagW3 (qSlot 1) then C z₁
        else X u) W
    have hev_F1 (x : Vertex 4 → K) :
        eval x F1 = eval (update (update x (lagW3 (qSlot 0)) z₀) (lagW3 (qSlot 1)) z₁) W := by
      dsimp only [F1]; rw [eval_aeval_sf]
      congr 2; funext u
      by_cases hu1 : u = lagW3 (qSlot 1)
      · subst hu1
        have h10 : lagW3 (qSlot 1) ≠ lagW3 (qSlot 0) := fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (hqSlot_inj (lagW3_inj_sf h))
        rw [ite_eq_right h10, ite_eq_left rfl, eval_C, update_self]
      · rw [update_of_ne hu1]
        by_cases hu0 : u = lagW3 (qSlot 0)
        · subst hu0; rw [ite_eq_left rfl, eval_C, update_self]
        · rw [ite_eq_right hu0, ite_eq_right hu1, eval_X, update_of_ne hu0]
    have hF1_top : F1.degreeOf top4V = 0 := by
      refine Nat.eq_zero_of_le_zero (by
        by_contra hpos
        have hm : top4V ∈ F1.vars := mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
        have h1 := MvPolynomial.vars_bind₁
          (fun u : Vertex 4 ↦
            if u = lagW3 (qSlot 0) then (C z₀ : MvPolynomial (Vertex 4) K)
            else if u = lagW3 (qSlot 1) then C z₁
            else X u) W hm
        obtain ⟨u, huW, htu⟩ := Finset.mem_biUnion.mp h1
        by_cases hu0 : u = lagW3 (qSlot 0)
        · rw [ite_eq_left hu0, vars_C] at htu; exact Finset.notMem_empty _ htu
        · rw [ite_eq_right hu0] at htu
          by_cases hu1 : u = lagW3 (qSlot 1)
          · rw [ite_eq_left hu1, vars_C] at htu; exact Finset.notMem_empty _ htu
          · rw [ite_eq_right hu1, vars_X, Finset.mem_singleton] at htu
            subst htu; exact mem_vars_iff_degreeOf_ne_zero.mp huW hW_top)
    have h1 := hsweep_one 2 F1 hF1_top (fun b hbH ↦ by rw [hev_F1]; exact hstep1 z₀ b hbH z₁) a haH z₂
    rw [hev_F1, update_comm (fun h ↦ (by decide : (2 : Fin 3) ≠ 0) (hqSlot_inj (lagW3_inj_sf h))),
      update_comm (fun h ↦ (by decide : (2 : Fin 3) ≠ 1) (hqSlot_inj (lagW3_inj_sf h)))] at h1
    exact h1
  -- Specialize to ANY `w : Vertex 4 → K` with `w bot4V = 0` via polynomial vanishing on `{H ≠ 0}`!
  intro w hw_bot
  set z₀ := w (lagW3 (qSlot 0))
  set z₁ := w (lagW3 (qSlot 1))
  set z₂ := w (lagW3 (qSlot 2))
  let W_emb : MvPolynomial (InitialVertex 4) K :=
    aeval (fun u : Vertex 4 ↦
      if u = lagW3 (qSlot 2) then C z₂
      else if u = lagW3 (qSlot 1) then C z₁
      else if u = lagW3 (qSlot 0) then C z₀
      else if u = lagW3 q then 0
      else if u = bot4V then 0
      else if hw : Cube.weight u ≤ 2 then X ⟨Fin.insertNth (0 : Fin 5) true u, wt_ins_true_lt4_sf 0 u hw⟩
      else 0) W
  have hW_emb_eq (a : InitialData 4 K) (haH : eval a H ≠ 0) : eval a W_emb = 0 := by
    have hcongr : eval a W_emb =
        eval (update (update (update (update (upLimB (zSub a) (lowVal P (zSub a)) 0) (lagW3 q) 0)
          (lagW3 (qSlot 0)) z₀) (lagW3 (qSlot 1)) z₁) (lagW3 (qSlot 2)) z₂) W := by
      dsimp only [W_emb]; rw [eval_aeval_sf]
      refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u huW ↦ ?_
      by_cases hu2 : u = lagW3 (qSlot 2)
      · subst hu2; rw [ite_eq_left rfl, eval_C, update_self]
      · rw [ite_eq_right hu2, update_of_ne hu2]
        by_cases hu1 : u = lagW3 (qSlot 1)
        · subst hu1; rw [ite_eq_left rfl, eval_C, update_self]
        · rw [ite_eq_right hu1, update_of_ne hu1]
          by_cases hu0 : u = lagW3 (qSlot 0)
          · subst hu0; rw [ite_eq_left rfl, eval_C, update_self]
          · rw [ite_eq_right hu0, update_of_ne hu0]
            by_cases huq : u = lagW3 q
            · subst huq; rw [ite_eq_left rfl, map_zero, update_self]
            · rw [ite_eq_right huq, update_of_ne huq]
              by_cases hub : u = bot4V
              · subst hub; rw [ite_eq_left rfl, map_zero]
                unfold upLimB
                have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true bot4V : Vertex 5) < 4 := by decide
                rw [dite_eq_left hlt]
                have heq : (⟨Fin.insertNth (0 : Fin 5) true bot4V, hlt⟩ : InitialVertex 4) = initWt1F 0 :=
                  Subtype.ext ins_true_0_bot4V_eq_initWt1F0
                rw [heq]; dsimp only [zSub]
                have hj0' : (initWt1F 0).1 j = false := by
                  have : (initWt1F 0).1 j = decide (j = 0) := rfl
                  rw [this, decide_eq_false_iff_not]; exact hj0
                rw [ite_eq_left ⟨by decide, hj0'⟩]
              · rw [ite_eq_right hub]
                rcases eq_singV_or_w2_or_lagW3_or_top4V u with rfl | ⟨hge1, hle2⟩ | hwt3 | rfl
                · exact absurd rfl hub
                · rw [dite_eq_left hle2, eval_X]
                  unfold upLimB
                  have hlt := wt_ins_true_lt4_sf 0 u hle2
                  rw [dite_eq_left hlt]; dsimp only [zSub]
                  rw [ite_eq_right (fun h ↦ ins_true_0_wt_ge2 u hge1 h.1)]
                · exfalso
                  obtain ⟨r, rfl⟩ := eq_lagW3_of_wt3_sf u hwt3
                  have hrq : r ≠ q := fun h ↦ huq (congrArg lagW3 h)
                  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hrq
                  fin_cases i
                  · exact hu0 rfl
                  · exact hu1 rfl
                  · exact hu2 rfl
                · exfalso; exact mem_vars_iff_degreeOf_ne_zero.mp huW hW_top
    rw [hcongr]; exact hstep2 z₀ z₁ a haH z₂
  have hW_emb_zero : W_emb = 0 :=
    CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hH_ne hW_emb_eq
  let a_w : InitialData 4 K := fun M ↦ if M.1 0 = true then w (Fin.removeNth 0 M.1) else 0
  have hev_aw : eval a_w W_emb = eval w W := by
    dsimp only [W_emb]; rw [eval_aeval_sf]
    refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u huW ↦ ?_
    by_cases hu2 : u = lagW3 (qSlot 2)
    · subst hu2; rw [ite_eq_left rfl, eval_C]
    · rw [ite_eq_right hu2]
      by_cases hu1 : u = lagW3 (qSlot 1)
      · subst hu1; rw [ite_eq_left rfl, eval_C]
      · rw [ite_eq_right hu1]
        by_cases hu0 : u = lagW3 (qSlot 0)
        · subst hu0; rw [ite_eq_left rfl, eval_C]
        · rw [ite_eq_right hu0]
          by_cases huq : u = lagW3 q
          · subst huq; exfalso; exact mem_vars_iff_degreeOf_ne_zero.mp huW hW_degq
          · rw [ite_eq_right huq]
            by_cases hub : u = bot4V
            · subst hub; rw [ite_eq_left rfl, map_zero, hw_bot]
            · rw [ite_eq_right hub]
              rcases eq_singV_or_w2_or_lagW3_or_top4V u with rfl | ⟨_, hle2⟩ | hwt3 | rfl
              · exact absurd rfl hub
              · rw [dite_eq_left hle2, eval_X]; dsimp only [a_w]
                rw [ite_eq_left (v5_ins_same_sf 0 true u), v5_rem_ins_sf]
              · exfalso
                obtain ⟨r, rfl⟩ := eq_lagW3_of_wt3_sf u hwt3
                have hrq : r ≠ q := fun h ↦ huq (congrArg lagW3 h)
                obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hrq
                fin_cases i
                · exact hu0 rfl
                · exact hu1 rfl
                · exact hu2 rfl
              · exfalso; exact mem_vars_iff_degreeOf_ne_zero.mp huW hW_top
  rw [← hev_aw, hW_emb_zero, map_zero]

/-! ### 3. Chaining `mobiusDisc P (lagW3 q)|_{bot4V = 0} = 0` → `hindep_lag` → Step 2 → Step 3 -/

/-- If `mobiusDisc P (lagW3 q)` vanishes on `{bot4V = 0}` for all `q : Fin 4` and `A` does not
vanish identically on `{bot4V = 0}`, then the top ratio `B / A` on `{bot4V = 0}` is independent
of all four weight-3 coordinates `lagW3 0..3`! -/
theorem indep_lagW3_of_all_mobiusDisc_bot4V_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hA_bot : ∃ w : Vertex 4 → K, w bot4V = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hW_all : ∀ q : Fin 4, ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (mobiusDisc P (lagW3 q)) = 0) :
    ∀ w₁ w₂ : Vertex 4 → K, w₁ bot4V = 0 →
      (∀ v : Vertex 4, Cube.weight v ≤ 2 → w₁ v = w₂ v) →
      eval w₁ (killVarBT top4V P) * eval w₂ (pderiv top4V P) =
        eval w₂ (killVarBT top4V P) * eval w₁ (pderiv top4V P) := by
  classical
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V v P).trans (hMA v)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun v ↦ (degreeOf_killVarBT_le top4V v P).trans (hMA v)
  -- Single-step cross-identity for shifting one coordinate `lagW3 q`!
  have hstep_q (q : Fin 4) (w : Vertex 4 → K) (hwb : w bot4V = 0) (t : K) :
      eval (update w (lagW3 q) t) (killVarBT top4V P) * eval w (pderiv top4V P) =
        eval w (killVarBT top4V P) * eval (update w (lagW3 q) t) (pderiv top4V P) := by
    have hA_t : eval (update w (lagW3 q) t) (pderiv top4V P) =
        eval w (pderiv top4V P) + (t - w (lagW3 q)) * eval w (pderiv (lagW3 q) (pderiv top4V P)) := by
      have h1 := congrArg (MvPolynomial.eval (update w (lagW3 q) t)) (eq_killVarBT_add_X_mul_pderiv (hA_ma (lagW3 q)))
      have h0 := congrArg (MvPolynomial.eval w) (eq_killVarBT_add_X_mul_pderiv (hA_ma (lagW3 q)))
      simp only [map_add, map_mul, eval_X, update_self, eval_killVarBT, update_idem] at h1 h0
      have hpd : eval (update w (lagW3 q) t) (pderiv (lagW3 q) (pderiv top4V P)) =
          eval w (pderiv (lagW3 q) (pderiv top4V P)) :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt (hA_ma (lagW3 q)))
          (fun u hu ↦ update_of_ne hu t w)
      rw [hpd] at h1; linear_combination h1 - h0
    have hB_t : eval (update w (lagW3 q) t) (killVarBT top4V P) =
        eval w (killVarBT top4V P) + (t - w (lagW3 q)) * eval w (pderiv (lagW3 q) (killVarBT top4V P)) := by
      set B := killVarBT top4V P
      have h1 := congrArg (MvPolynomial.eval (update w (lagW3 q) t)) (eq_killVarBT_add_X_mul_pderiv (hB_ma (lagW3 q)))
      have h0 := congrArg (MvPolynomial.eval w) (eq_killVarBT_add_X_mul_pderiv (hB_ma (lagW3 q)))
      change eval (update w (lagW3 q) t) B = eval (update w (lagW3 q) t) (killVarBT (lagW3 q) B + X (lagW3 q) * pderiv (lagW3 q) B) at h1
      change eval w B = eval w (killVarBT (lagW3 q) B + X (lagW3 q) * pderiv (lagW3 q) B) at h0
      simp only [map_add, map_mul, eval_X, update_self, eval_killVarBT, update_idem] at h1 h0
      have hpd : eval (update w (lagW3 q) t) (pderiv (lagW3 q) B) = eval w (pderiv (lagW3 q) B) :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt (hB_ma (lagW3 q)))
          (fun u hu ↦ update_of_ne hu t w)
      rw [hpd] at h1; linear_combination h1 - h0
    have hW := hW_all q w hwb
    unfold mobiusDisc at hW
    simp only [map_sub, map_mul] at hW
    rw [hA_t, hB_t]; linear_combination (t - w (lagW3 q)) * hW
  -- Chain across `q = 0, 1, 2, 3` using a polynomial identity in `MvPolynomial (Vertex 4 ⊕ Fin 4) K`!
  let subStep (k : Fin 5) : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Fin 4) K := fun u ↦
    if u = bot4V then 0
    else if u = lagW3 0 ∧ 1 ≤ k.1 then X (Sum.inr 0)
    else if u = lagW3 1 ∧ 2 ≤ k.1 then X (Sum.inr 1)
    else if u = lagW3 2 ∧ 3 ≤ k.1 then X (Sum.inr 2)
    else if u = lagW3 3 ∧ 4 ≤ k.1 then X (Sum.inr 3)
    else X (Sum.inl u)
  let Ak (k : Fin 5) : MvPolynomial (Vertex 4 ⊕ Fin 4) K := aeval (subStep k) (pderiv top4V P)
  let Bk (k : Fin 5) : MvPolynomial (Vertex 4 ⊕ Fin 4) K := aeval (subStep k) (killVarBT top4V P)
  let prodA : MvPolynomial (Vertex 4 ⊕ Fin 4) K := ∏ k : Fin 5, Ak k
  have hAk_ne (k : Fin 5) : Ak k ≠ 0 := by
    obtain ⟨w₀, hw₀b, hw₀A⟩ := hA_bot
    let z : Vertex 4 ⊕ Fin 4 → K := fun s ↦ match s with
      | Sum.inl u => w₀ u
      | Sum.inr r => w₀ (lagW3 r)
    intro h0
    have he := congrArg (MvPolynomial.eval z) h0
    rw [map_zero] at he
    have hev : eval z (Ak k) = eval w₀ (pderiv top4V P) := by
      dsimp only [Ak]; rw [eval_aeval_sf]
      congr 2; funext u; dsimp only [subStep]
      by_cases hb : u = bot4V
      · subst hb; rw [ite_eq_left rfl, map_zero, hw₀b]
      · rw [ite_eq_right hb]
        split_ifs with h1 h2 h3 h4
        · rw [eval_X]; exact congrArg w₀ h1.1.symm
        · rw [eval_X]; exact congrArg w₀ h2.1.symm
        · rw [eval_X]; exact congrArg w₀ h3.1.symm
        · rw [eval_X]; exact congrArg w₀ h4.1.symm
        · rw [eval_X]
    rw [hev] at he; exact hw₀A he
  have hprodA_ne : prodA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAk_ne k
  have hpoly_zero : Bk 0 * Ak 4 - Bk 4 * Ak 0 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprodA_ne fun z hz ↦ ?_
    let uStep (k : Fin 5) : Vertex 4 → K := fun u ↦ eval z (subStep k u)
    have hu_ev (k : Fin 5) (Q : MvPolynomial (Vertex 4) K) :
        eval z (aeval (subStep k) Q) = eval (uStep k) Q := eval_aeval_sf _ z Q
    have hu_bot (k : Fin 5) : uStep k bot4V = 0 := by
      dsimp only [uStep, subStep]; rw [ite_eq_left rfl, map_zero]
    have hA_ne (k : Fin 5) : eval (uStep k) (pderiv top4V P) ≠ 0 := by
      dsimp only [prodA] at hz; rw [map_prod] at hz
      have h1 := Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ k)
      rwa [hu_ev] at h1
    have hu_succ (r : Fin 4) :
        uStep r.succ = update (uStep r.castSucc) (lagW3 r) (z (Sum.inr r)) := by
      funext u; dsimp only [uStep, subStep]
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
      by_cases hb : u = bot4V
      · subst hb
        rcases hr with rfl | rfl | rfl | rfl <;> rw [ite_eq_left rfl, update_of_ne (by decide), ite_eq_left rfl]
      · by_cases hu : u = lagW3 r
        · subst hu
          rcases hr with rfl | rfl | rfl | rfl <;> simp [hb, lagW3_inj_sf.eq_iff]
        · rw [update_of_ne hu]
          rcases hr with rfl | rfl | rfl | rfl <;> simp [hb, hu, lagW3_inj_sf.eq_iff]
    have hcr_step (r : Fin 4) :
        eval (uStep r.succ) (killVarBT top4V P) * eval (uStep r.castSucc) (pderiv top4V P) =
          eval (uStep r.castSucc) (killVarBT top4V P) * eval (uStep r.succ) (pderiv top4V P) := by
      rw [hu_succ r]; exact hstep_q r (uStep r.castSucc) (hu_bot r.castSucc) (z (Sum.inr r))
    have h01 : eval (uStep 1) (killVarBT top4V P) * eval (uStep 0) (pderiv top4V P) =
        eval (uStep 0) (killVarBT top4V P) * eval (uStep 1) (pderiv top4V P) := hcr_step 0
    have h12 : eval (uStep 2) (killVarBT top4V P) * eval (uStep 1) (pderiv top4V P) =
        eval (uStep 1) (killVarBT top4V P) * eval (uStep 2) (pderiv top4V P) := hcr_step 1
    have h23 : eval (uStep 3) (killVarBT top4V P) * eval (uStep 2) (pderiv top4V P) =
        eval (uStep 2) (killVarBT top4V P) * eval (uStep 3) (pderiv top4V P) := hcr_step 2
    have h34 : eval (uStep 4) (killVarBT top4V P) * eval (uStep 3) (pderiv top4V P) =
        eval (uStep 3) (killVarBT top4V P) * eval (uStep 4) (pderiv top4V P) := hcr_step 3
    have hchain : eval (uStep 1) (pderiv top4V P) * eval (uStep 2) (pderiv top4V P) *
        eval (uStep 3) (pderiv top4V P) *
        (eval (uStep 0) (killVarBT top4V P) * eval (uStep 4) (pderiv top4V P) -
          eval (uStep 4) (killVarBT top4V P) * eval (uStep 0) (pderiv top4V P)) = 0 := by
      linear_combination
        -eval (uStep 2) (pderiv top4V P) * eval (uStep 3) (pderiv top4V P) * eval (uStep 4) (pderiv top4V P) * h01
        - eval (uStep 0) (pderiv top4V P) * eval (uStep 3) (pderiv top4V P) * eval (uStep 4) (pderiv top4V P) * h12
        - eval (uStep 0) (pderiv top4V P) * eval (uStep 1) (pderiv top4V P) * eval (uStep 4) (pderiv top4V P) * h23
        - eval (uStep 0) (pderiv top4V P) * eval (uStep 1) (pderiv top4V P) * eval (uStep 2) (pderiv top4V P) * h34
    have h04 := (mul_eq_zero.mp hchain).resolve_left
      (mul_ne_zero (mul_ne_zero (hA_ne 1) (hA_ne 2)) (hA_ne 3))
    simp only [map_sub, map_mul, Ak, Bk, hu_ev]
    exact h04
  -- Specialize `hpoly_zero` to any `w₁, w₂` with `w₁ bot4V = 0` and `w₁ = w₂` on weight `≤ 2`!
  intro w₁ w₂ hw₁b hle2
  let z : Vertex 4 ⊕ Fin 4 → K := fun s ↦ match s with
    | Sum.inl u => w₁ u
    | Sum.inr r => w₂ (lagW3 r)
  have he := congrArg (MvPolynomial.eval z) hpoly_zero
  rw [map_zero, map_sub, map_mul, map_mul] at he
  have hev0 (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) :
      eval z (aeval (subStep 0) Q) = eval w₁ Q := by
    rw [eval_aeval_sf]
    refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u _ ↦ ?_
    dsimp only [subStep]
    by_cases hb : u = bot4V
    · subst hb; rw [ite_eq_left rfl, map_zero, hw₁b]
    · simp [hb, z]
  have hev4 (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) :
      eval z (aeval (subStep 4) Q) = eval w₂ Q := by
    rw [eval_aeval_sf]
    refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u huQ ↦ ?_
    dsimp only [subStep]
    by_cases hb : u = bot4V
    · subst hb; rw [ite_eq_left rfl, map_zero, ← hle2 bot4V (by decide), hw₁b]
    · rw [ite_eq_right hb]
      rcases eq_singV_or_w2_or_lagW3_or_top4V u with rfl | ⟨_, h2⟩ | h3 | rfl
      · exact absurd rfl hb
      · have hne (r : Fin 4) : u ≠ lagW3 r := fun h ↦ by subst h; have : Cube.weight (lagW3 r) = 3 := (by decide : ∀ r' : Fin 4, Cube.weight (lagW3 r') = 3) r; omega
        simp [hne 0, hne 1, hne 2, hne 3, z, hle2 u h2]
      · obtain ⟨r, rfl⟩ := eq_lagW3_of_wt3_sf u h3
        fin_cases r <;> simp [lagW3_inj_sf.eq_iff, z]
      · exfalso; exact mem_vars_iff_degreeOf_ne_zero.mp huQ hQt
  dsimp only [Ak, Bk] at he
  rw [hev0 _ hB_top, hev0 _ hA_top, hev4 _ hB_top, hev4 _ hA_top] at he
  exact sub_eq_zero.mp he

/-- **Complete `s = 4` Step 1→2→3 Reduction (`[Field K] [Infinite K]`):**
Composes `step1_indep_lagW3_of_s4`, `indep_lagW3_of_all_mobiusDisc_bot4V_zero`,
`step2_div_bot4V_of_indep_lagW3`, `step3_kill_div_bot4V_of_Wbot_ne`, and
`bot4V_Wbot_sing0_dichotomy` to reduce any `AllDegCandidate P` vanishing on `{∀ r, singV r = 0}`
(with the minimal `s = 4` nondegeneracy hypotheses) to:
`∃ c₀, (∀ w, w bot4V = 0 → eval w (topAt c₀ P) = 0) ∧`
`((∀ w, w (singV 0) = 0 → eval w (topAt c₀ P) = 0) ∨`
` (∀ w, w bot4V = 0 → w (singV 0) = 0 → eval w P = 0))`. -/
theorem s4_step123_reduction [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P)
    (hV4 : ∀ w : Vertex 4 → K, (∀ r : Fin 4, w (singV r) = 0) → eval w P = 0)
    (hA_bot : ∃ w : Vertex 4 → K, w bot4V = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_sing0 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_min4 : ∀ (q : Fin 4) (m : Fin 5), m ≠ (0 : Fin 5).succAbove q →
      ∃ b : InitialData 4 K, (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
        eval (lower4 b m) (pderiv top4V P) ≠ 0)
    (hUj_ne : ∀ q : Fin 4, ∃ b : InitialData 4 K,
      (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
      (∀ m : Fin 5, m ≠ (0 : Fin 5).succAbove q → eval (lower4 b m) (pderiv top4V P) ≠ 0) ∧
      (eval (upLimB b (lowVal P b) ((0 : Fin 5).succAbove q)) (pderiv top4V P) ≠ 0 ∨
       eval (upLimB b (lowVal P b) ((0 : Fin 5).succAbove q)) (killVarBT top4V P) ≠ 0))
    (hW_sweep : ∀ (q : Fin 4) (i : Fin 3),
      let m := (0 : Fin 5).succAbove (q.succAbove i)
      ∃ (v : InitialVertex 4) (b : InitialData 4 K),
        v.1 0 = false ∧ v.1 m = false ∧
        (∀ r : Fin 4, v ≠ initWt1F (((0 : Fin 5).succAbove q).succAbove r)) ∧
        (∀ i' : Fin 3, i' ≠ i → v.1 ((0 : Fin 5).succAbove (q.succAbove i')) = true) ∧
        (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
        eval (lower4 b m) (mobiusDisc P (Fin.removeNth m v.1)) ≠ 0)
    (hA_up : ∀ i j : Fin 5, i ≠ j → ∃ b : InitialData 4 K,
      b (initWt1F i) = 0 ∧ b (initWt1F j) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) i) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) j) (pderiv top4V P) ≠ 0)
    (hA_U0_bot : ∃ b : InitialData 4 K, b (initWt1F 0) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
    (hU01_w201 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 1) (pderiv top4V P) ≠ 0) :
    ∃ c₀ : K, (∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0) ∧
      ((∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (topAt c₀ P) = 0) ∨
       (∀ w : Vertex 4 → K, w bot4V = 0 → w (singV 0) = 0 → eval w P = 0)) := by
  have hW_all : ∀ q : Fin 4, ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (mobiusDisc P (lagW3 q)) = 0 :=
    fun q ↦ step1_indep_lagW3_of_s4 hC hV4 q (hA_min4 q) (hUj_ne q) (hW_sweep q)
  have hindep : ∀ w₁ w₂ : Vertex 4 → K, w₁ bot4V = 0 →
      (∀ v : Vertex 4, Cube.weight v ≤ 2 → w₁ v = w₂ v) →
      eval w₁ (killVarBT top4V P) * eval w₂ (pderiv top4V P) =
        eval w₂ (killVarBT top4V P) * eval w₁ (pderiv top4V P) :=
    indep_lagW3_of_all_mobiusDisc_bot4V_zero hC.multiAffine hA_bot hW_all
  obtain ⟨c₀, hbot⟩ := step2_div_bot4V_of_indep_lagW3 hC hA_bot hindep hA_up
  refine ⟨c₀, hbot, ?_⟩
  by_cases hWbot : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (mobiusDisc P bot4V) ≠ 0
  · exact False.elim (step3_kill_div_bot4V_of_Wbot_ne hC hbot hA_sing0 hWbot hA_U0_bot hU01_w201)
  · push Not at hWbot
    exact bot4V_Wbot_sing0_dichotomy hC.multiAffine hbot hWbot

/-! ### 4. Elimination of `X (singV 0) ∣ topAt c₀ P` via `peel_four_lower_faces` on `Z = {initWt2F 0 1}` -/

/-- **Elimination of `X (singV 0) ∣ topAt c₀ P` (`[Field K] [Infinite K]`):**
If `topAt c₀ P` vanishes on `{singV 0 = 0}`, then on `{b (initWt2F 0 1) = 0}` we have
`topAt c₀ P(U_0) = 0`, which by the cross-identity pushes to `topAt c₀ P(U_2) = 0`.
Because `Z = {initWt2F 0 1}` is COMPLETELY DISJOINT from `U_2`, `L_0`, AND `L_1` (and restricts
only `w2VF 0 1 = 0` inside `L_3, L_4`), `peel_four_lower_faces` on `k_hit = 2` kills `topAt c₀ P = 0`
identically whenever `mobiusDisc P (lagW3 2)` does not vanish on `{w2VF 0 1 = 0}` — contradicting
`mobiusDisc_ne_zero_of_allDegCandidate`! -/
theorem kill_div_sing0_topAt_of_W_w201_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) {c₀ : K}
    (hs0 : ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (topAt c₀ P) = 0)
    (hA_U0_w201 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
    (hW_w201 : ∃ w : Vertex 4 → K, w (w2VF 0 1) = 0 ∧ eval w (mobiusDisc P (lagW3 2)) ≠ 0) :
    False := by
  classical
  have hMA := hC.multiAffine
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V v P).trans (hMA v)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun v ↦ (degreeOf_killVarBT_le top4V v P).trans (hMA v)
  have hT_ma : IsMultiAffine (topAt c₀ P) := fun v ↦ by
    unfold topAt
    exact (degreeOf_add_le v _ _).trans (max_le (hB_ma v) ((degreeOf_mul_le v _ _).trans
      (by rw [degreeOf_C, zero_add]; exact hA_ma v)))
  have hT_top : (topAt c₀ P).degreeOf top4V = 0 := by
    unfold topAt
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le top4V _ _).trans (max_le (le_of_eq hB_top)
      ((degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, zero_add, hA_top]))))
  -- Step 1: On `{b (initWt2F 0 1) = 0}`, `eval (upLimB b (lowVal P b) 2) (topAt c₀ P) = 0` for ALL regular `b`!
  have hvan_U2 : ∀ b : InitialData 4 K, b (initWt2F 0 1) = 0 →
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) →
      eval (upLimB b (lowVal P b) 2) (topAt c₀ P) = 0 := by
    -- Clear denominators of `eval (upLimB b (lowVal P b) 2) (topAt c₀ P)` on `{b (initWt2F 0 1) = 0}`!
    let cl2 : MvPolynomial (InitialVertex 4) K :=
      ∑ d ∈ (topAt c₀ P).support, C ((topAt c₀ P).coeff d) *
        ∏ u : Vertex 4,
          if hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u : Vertex 5) < 4 then
            (X ⟨Fin.insertNth 2 true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
          else if Cube.weight (Fin.insertNth (2 : Fin 5) true u : Vertex 5) = 4 then
            let m := missCoord (Fin.insertNth (2 : Fin 5) true u : Vertex 5)
            if d u = 1 then -aeval (lowSubSF (K := K) m) (killVarBT top4V P)
            else aeval (lowSubSF (K := K) m) (pderiv top4V P)
          else 1
    let cl0 : MvPolynomial (InitialVertex 4) K :=
      ∑ d ∈ (pderiv top4V P).support, C ((pderiv top4V P).coeff d) *
        ∏ u : Vertex 4,
          if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 then
            (X ⟨Fin.insertNth 0 true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
          else if Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) = 4 then
            let m := missCoord (Fin.insertNth (0 : Fin 5) true u : Vertex 5)
            if d u = 1 then -aeval (lowSubSF (K := K) m) (killVarBT top4V P)
            else aeval (lowSubSF (K := K) m) (pderiv top4V P)
          else 1
    have hev_cl (i : Fin 5) (Q : MvPolynomial (Vertex 4) K) (hQma : IsMultiAffine Q) (hQtop : Q.degreeOf top4V = 0)
        (b : InitialData 4 K) (hreg : ∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) :
        eval b (∑ d ∈ Q.support, C (Q.coeff d) *
          ∏ u : Vertex 4,
            if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
              (X ⟨Fin.insertNth i true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
            else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
              let m := missCoord (Fin.insertNth i true u : Vertex 5)
              if d u = 1 then -aeval (lowSubSF (K := K) m) (killVarBT top4V P)
              else aeval (lowSubSF (K := K) m) (pderiv top4V P)
            else 1) =
        (∏ m ∈ Finset.univ.erase i, eval (lower4 b m) (pderiv top4V P)) * eval (upLimB b (lowVal P b) i) Q := by
      conv_rhs => rw [Q.as_sum, map_sum]
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [eval_monomial, Finsupp.prod, map_mul, eval_C, map_prod]
      have hsub : d.support ⊆ Finset.univ := Finset.subset_univ _
      conv_rhs => rw [Finset.prod_subset hsub (fun u _ hu ↦ by simp [Finsupp.notMem_support_iff.mp hu])]
      have hden : (∏ u : Vertex 4,
          if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
          then eval (lower4 b (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) =
          ∏ m ∈ Finset.univ.erase i, eval (lower4 b m) (pderiv top4V P) := by
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image lagW3))]
        · rw [Finset.prod_image (fun a _ c _ h ↦ lagW3_inj_sf h)]
          have hbij : Finset.univ.erase i = Finset.univ.image i.succAbove := by
            ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
            exact ⟨fun h ↦ Fin.exists_succAbove_eq h, fun ⟨r, hr⟩ ↦ hr ▸ Fin.succAbove_ne i r⟩
          rw [hbij, Finset.prod_image (fun a _ c _ h ↦ Fin.succAbove_right_injective h)]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [ite_eq_left (lagW3_wt4_ins_sf i r), lagW3_missCoord_ins_sf]
        · intro u _ hnot
          have hne4 : Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4 := fun h4 ↦ by
            have h3 : Cube.weight u = 3 := by revert i u h4; decide
            obtain ⟨r, rfl⟩ := eq_lagW3_of_wt3_sf u h3
            exact hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
          rw [ite_eq_right hne4]
      have hpart : (∏ u : Vertex 4,
          eval b (if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
              (X ⟨Fin.insertNth i true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
            else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
              let m := missCoord (Fin.insertNth i true u : Vertex 5)
              if d u = 1 then -aeval (lowSubSF (K := K) m) (killVarBT top4V P)
              else aeval (lowSubSF (K := K) m) (pderiv top4V P)
            else 1)) =
          (∏ u : Vertex 4,
            if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
            then eval (lower4 b (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) *
          (∏ u : Vertex 4, (upLimB b (lowVal P b) i u) ^ d u) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        unfold upLimB
        by_cases hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4
        · rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_right (by omega), one_mul, map_pow, eval_X]
        · rw [dite_eq_right hlt, dite_eq_right hlt]
          by_cases hw4 : Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
          · rw [ite_eq_left hw4, ite_eq_left hw4, ite_eq_left hw4]
            have hle1 : d u ≤ 1 := (monomial_le_degreeOf u hd).trans (hQma u)
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hd0 | hd1
            · rw [ite_eq_right (by omega), hd0, pow_zero, mul_one, eval_lowSubSF]
            · rw [ite_eq_left hd1, hd1, pow_one, map_neg, eval_lowSubSF]; unfold lowVal
              exact ((mul_comm _ _).trans (div_mul_cancel₀ _ (hreg _))).symm
          · rw [ite_eq_right hw4, ite_eq_right hw4, ite_eq_right hw4, one_mul, map_one]
            have hut : u = top4V :=
              (by decide : ∀ (i' : Fin 5) (u' : Vertex 4),
                ¬ Cube.weight (Fin.insertNth i' true u' : Vertex 5) < 4 →
                ¬ Cube.weight (Fin.insertNth i' true u' : Vertex 5) = 4 → u' = top4V) i u hlt hw4
            subst hut
            have hd0 : d top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hd).trans (le_of_eq hQtop))
            rw [hd0, pow_zero]
      rw [hpart, hden]; ring
    -- `killVarBT (initWt2F 0 1) cl2 = 0` on the nonzero locus `killVarBT (initWt2F 0 1) (cl0 * ∏ l, A(L_l))`!
    let G0 : MvPolynomial (InitialVertex 4) K :=
      killVarBT (initWt2F 0 1) (cl0 * ∏ l : Fin 5, aeval (lowSubSF (K := K) l) (pderiv top4V P))
    have hG0_ne : G0 ≠ 0 := by
      obtain ⟨b₁, hb₁_z, hb₁_reg, hb₁_U0⟩ := hA_U0_w201
      intro h0
      have he := congrArg (MvPolynomial.eval b₁) h0
      have hupd : update b₁ (initWt2F 0 1) 0 = b₁ := by rw [← hb₁_z, update_eq_self]
      rw [map_zero] at he
      dsimp only [G0] at he
      rw [eval_killVarBT, hupd, map_mul, map_prod, hev_cl 0 _ hA_ma hA_top b₁ hb₁_reg] at he
      have hprod_l : (∏ l : Fin 5, eval b₁ (aeval (lowSubSF (K := K) l) (pderiv top4V P))) =
          ∏ l : Fin 5, eval (lower4 b₁ l) (pderiv top4V P) :=
        Finset.prod_congr rfl fun l _ ↦ eval_lowSubSF l b₁ _
      rw [hprod_l] at he
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hb₁_reg m) hb₁_U0)
        (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) he
    have hcl2_kill0 : killVarBT (initWt2F 0 1) cl2 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG0_ne fun a haG ↦ ?_
      set b' := update a (initWt2F 0 1) 0
      dsimp only [G0] at haG
      rw [eval_killVarBT, map_mul, map_prod] at haG
      have hreg : ∀ l : Fin 5, eval (lower4 b' l) (pderiv top4V P) ≠ 0 := fun l ↦ by
        have h1 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul haG) l (Finset.mem_univ l)
        rwa [eval_lowSubSF] at h1
      have hA_U0_ne : eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) ≠ 0 := by
        have h1 := left_ne_zero_of_mul haG
        rw [hev_cl 0 _ hA_ma hA_top b' hreg] at h1
        exact right_ne_zero_of_mul h1
      have hT_U0 : eval (upLimB b' (lowVal P b') 0) (topAt c₀ P) = 0 := by
        refine hs0 _ ?_
        unfold upLimB
        have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true (singV 0) : Vertex 5) < 4 := by decide
        rw [dite_eq_left hlt]
        have heq : (⟨Fin.insertNth (0 : Fin 5) true (singV 0), hlt⟩ : InitialVertex 4) = initWt2F 0 1 :=
          Subtype.ext (by decide : (Fin.insertNth (0 : Fin 5) true (singV 0) : Vertex 5) = (initWt2F 0 1).1)
        rw [heq]; exact update_self _ _ _
      have hcr := upLimB_topAt_cross_eq hMA (fun i l ↦ crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l) b' hreg c₀ 0 2
      rw [hT_U0, zero_mul] at hcr
      have hT_U2 : eval (upLimB b' (lowVal P b') 2) (topAt c₀ P) = 0 :=
        (mul_eq_zero.mp hcr.symm).resolve_right hA_U0_ne
      rw [eval_killVarBT, hev_cl 2 _ hT_ma hT_top b' hreg, hT_U2, mul_zero]
    intro b hbz hreg
    have he := congrArg (MvPolynomial.eval b) hcl2_kill0
    have hupd : update b (initWt2F 0 1) 0 = b := by rw [← hbz, update_eq_self]
    rw [map_zero, eval_killVarBT, hupd, hev_cl 2 _ hT_ma hT_top b hreg] at he
    exact (mul_eq_zero.mp he).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hreg m)
  -- Step 2: Apply `peel_four_lower_faces` on `k_hit = 2`, `Z = {initWt2F 0 1}` to prove `topAt c₀ P = 0`!
  let m4 : Fin 4 → Fin 5 := ![0, 1, 3, 4]
  let S4 : Fin 4 → InitialVertex 4 := ![edge5F 0 2, edge5F 1 2, edge5F 2 3, edge5F 2 4]
  have hT_zero : topAt c₀ P = 0 := by
    refine peel_four_lower_faces hMA hT_ma hT_top 2 {initWt2F 0 1}
      (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; decide)
      m4 (fun r ↦ by fin_cases r <;> decide) (fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
      S4 (fun r ↦ by fin_cases r <;> decide)
      (fun r h ↦ by rw [Finset.mem_singleton] at h; fin_cases r <;> exact absurd h (by decide))
      (fun r ↦ by fin_cases r <;> decide)
      (fun r s hrs ↦ by fin_cases r <;> fin_cases s <;> first | omega | decide)
      (fun r ↦ ?_)
      (fun b hbZ hreg ↦ hvan_U2 b (hbZ _ (Finset.mem_singleton_self _)) hreg)
    -- Construct witness `b₀` on `{b₀ (initWt2F 0 1) = 0}` with all `A(L_l) ≠ 0` and `W_{rem (m4 r) (S4 r)}(L_{m4 r}) ≠ 0`!
    obtain ⟨b₁, hb₁_z, hb₁_reg, _⟩ := hA_U0_w201
    let Hloc : MvPolynomial (InitialVertex 4) K :=
      killVarBT (initWt2F 0 1) (∏ l : Fin 5, aeval (lowSubSF (K := K) l) (pderiv top4V P)) *
      killVarBT (initWt2F 0 1) (aeval (lowSubSF (K := K) (m4 r)) (mobiusDisc P (Fin.removeNth (m4 r) (S4 r).1)))
    have hHloc_ne : Hloc ≠ 0 := by
      dsimp only [Hloc]
      refine mul_ne_zero ?_ ?_
      · intro h0
        have he := congrArg (MvPolynomial.eval b₁) h0
        have hupd : update b₁ (initWt2F 0 1) 0 = b₁ := by rw [← hb₁_z, update_eq_self]
        rw [map_zero, eval_killVarBT, hupd, map_prod] at he
        have hpr : (∏ l : Fin 5, eval b₁ (aeval (lowSubSF (K := K) l) (pderiv top4V P))) =
            ∏ l : Fin 5, eval (lower4 b₁ l) (pderiv top4V P) :=
          Finset.prod_congr rfl fun l _ ↦ eval_lowSubSF l b₁ _
        rw [hpr] at he
        exact Finset.prod_ne_zero_iff.mpr (fun l _ ↦ hb₁_reg l) he
      · -- Show `eval (lower4 b (m4 r)) (mobiusDisc P (rem (m4 r) (S4 r))) ≠ 0` for some `b` with `b (initWt2F 0 1) = 0`!
        have hW_ex : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧
            eval (lower4 b (m4 r)) (mobiusDisc P (Fin.removeNth (m4 r) (S4 r).1)) ≠ 0 := by
          fin_cases r
          · -- `m4 0 = 0`, `initWt2F 0 1` has bit `0 = true` (NOT in `L_0`!)
            have hne : mobiusDisc P (Fin.removeNth 0 (edge5F 0 2).1) ≠ 0 :=
              fun h0 ↦ mobiusDisc_ne_zero_of_allDegCandidate hC (v := Fin.removeNth 0 (edge5F 0 2).1) (by decide) h0
            obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
            let b : InitialData 4 K := fun M ↦ if M.1 0 = false then w₀ (Fin.removeNth 0 M.1) else 0
            refine ⟨b, by dsimp only [b]; rw [ite_eq_right (by decide)], ?_⟩
            have hlow_eq : eval (lower4 b 0) (mobiusDisc P (Fin.removeNth 0 (edge5F 0 2).1)) =
                eval w₀ (mobiusDisc P (Fin.removeNth 0 (edge5F 0 2).1)) := by
              refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u hu ↦ ?_
              have hut : u ≠ top4V := fun h ↦ by
                subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hu (by
                  unfold mobiusDisc
                  refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
                  · exact (degreeOf_mul_le _ _ _).trans (by rw [hA_top, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hB_top))
                  · exact (degreeOf_mul_le _ _ _).trans (by rw [hB_top, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hA_top)))
              unfold lower4 ext0; rw [dite_eq_left (wt_ins_false_lt4_sf 0 u hut)]
              dsimp only [b]; rw [ite_eq_left (v5_ins_same_sf 0 false u), v5_rem_ins_sf]
            change eval (lower4 b 0) (mobiusDisc P (Fin.removeNth 0 (edge5F 0 2).1)) ≠ 0
            rw [hlow_eq]; exact hw₀
          · -- `m4 1 = 1`, `initWt2F 0 1` has bit `1 = true` (NOT in `L_1`!)
            have hne : mobiusDisc P (Fin.removeNth 1 (edge5F 1 2).1) ≠ 0 :=
              fun h0 ↦ mobiusDisc_ne_zero_of_allDegCandidate hC (v := Fin.removeNth 1 (edge5F 1 2).1) (by decide) h0
            obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
            let b : InitialData 4 K := fun M ↦ if M.1 1 = false then w₀ (Fin.removeNth 1 M.1) else 0
            refine ⟨b, by dsimp only [b]; rw [ite_eq_right (by decide)], ?_⟩
            have hlow_eq : eval (lower4 b 1) (mobiusDisc P (Fin.removeNth 1 (edge5F 1 2).1)) =
                eval w₀ (mobiusDisc P (Fin.removeNth 1 (edge5F 1 2).1)) := by
              refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u hu ↦ ?_
              have hut : u ≠ top4V := fun h ↦ by
                subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hu (by
                  unfold mobiusDisc
                  refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
                  · exact (degreeOf_mul_le _ _ _).trans (by rw [hA_top, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hB_top))
                  · exact (degreeOf_mul_le _ _ _).trans (by rw [hB_top, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hA_top)))
              unfold lower4 ext0; rw [dite_eq_left (wt_ins_false_lt4_sf 1 u hut)]
              dsimp only [b]; rw [ite_eq_left (v5_ins_same_sf 1 false u), v5_rem_ins_sf]
            change eval (lower4 b 1) (mobiusDisc P (Fin.removeNth 1 (edge5F 1 2).1)) ≠ 0
            rw [hlow_eq]; exact hw₀
          · -- `m4 2 = 3`, `rem 3 (edge5F 2 3) = lagW3 2`, `rem 3 (initWt2F 0 1) = w2VF 0 1`!
            obtain ⟨w₀, hw₀_2, hw₀_W⟩ := hW_w201
            let b : InitialData 4 K := fun M ↦ if M.1 3 = false then w₀ (Fin.removeNth 3 M.1) else 0
            have hbz : b (initWt2F 0 1) = 0 := by
              dsimp only [b]; rw [ite_eq_left (by decide)]
              rw [show Fin.removeNth 3 (initWt2F 0 1).1 = w2VF 0 1 by decide]; exact hw₀_2
            refine ⟨b, hbz, ?_⟩
            have hrem : Fin.removeNth 3 (edge5F 2 3).1 = lagW3 2 := by decide
            have hlow_eq : eval (lower4 b 3) (mobiusDisc P (lagW3 2)) = eval w₀ (mobiusDisc P (lagW3 2)) := by
              refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u hu ↦ ?_
              have hut : u ≠ top4V := fun h ↦ by
                subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hu (by
                  unfold mobiusDisc
                  refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
                  · exact (degreeOf_mul_le _ _ _).trans (by rw [hA_top, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hB_top))
                  · exact (degreeOf_mul_le _ _ _).trans (by rw [hB_top, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hA_top)))
              unfold lower4 ext0; rw [dite_eq_left (wt_ins_false_lt4_sf 3 u hut)]
              dsimp only [b]; rw [ite_eq_left (v5_ins_same_sf 3 false u), v5_rem_ins_sf]
            simpa [m4, S4, hrem, hlow_eq] using hw₀_W
          · -- `m4 3 = 4`, `rem 4 (edge5F 2 4) = lagW3 2`, `rem 4 (initWt2F 0 1) = w2VF 0 1`!
            obtain ⟨w₀, hw₀_2, hw₀_W⟩ := hW_w201
            let b : InitialData 4 K := fun M ↦ if M.1 4 = false then w₀ (Fin.removeNth 4 M.1) else 0
            have hbz : b (initWt2F 0 1) = 0 := by
              dsimp only [b]; rw [ite_eq_left (by decide)]
              rw [show Fin.removeNth 4 (initWt2F 0 1).1 = w2VF 0 1 by decide]; exact hw₀_2
            refine ⟨b, hbz, ?_⟩
            have hrem : Fin.removeNth 4 (edge5F 2 4).1 = lagW3 2 := by decide
            have hlow_eq : eval (lower4 b 4) (mobiusDisc P (lagW3 2)) = eval w₀ (mobiusDisc P (lagW3 2)) := by
              refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u hu ↦ ?_
              have hut : u ≠ top4V := fun h ↦ by
                subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hu (by
                  unfold mobiusDisc
                  refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
                  · exact (degreeOf_mul_le _ _ _).trans (by rw [hA_top, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hB_top))
                  · exact (degreeOf_mul_le _ _ _).trans (by rw [hB_top, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hA_top)))
              unfold lower4 ext0; rw [dite_eq_left (wt_ins_false_lt4_sf 4 u hut)]
              dsimp only [b]; rw [ite_eq_left (v5_ins_same_sf 4 false u), v5_rem_ins_sf]
            simpa [m4, S4, hrem, hlow_eq] using hw₀_W
        obtain ⟨b, hbz, hbW⟩ := hW_ex
        intro h0
        have he := congrArg (MvPolynomial.eval b) h0
        have hupd : update b (initWt2F 0 1) 0 = b := by rw [← hbz, update_eq_self]
        rw [map_zero, eval_killVarBT, hupd, eval_lowSubSF] at he
        exact hbW he
    obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hHloc_ne
    set b₀ := update a (initWt2F 0 1) 0
    dsimp only [Hloc] at ha
    rw [map_mul, eval_killVarBT, eval_killVarBT, map_prod] at ha
    refine ⟨b₀, fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact update_self _ _ _,
      fun l ↦ ?_, ?_⟩
    · have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ha) l (Finset.mem_univ l)
      rwa [eval_lowSubSF] at h1
    · have h1 := right_ne_zero_of_mul ha
      rwa [eval_lowSubSF] at h1
  -- Step 3: `topAt c₀ P = 0` forces `mobiusDisc P bot4V = 0`, contradicting `mobiusDisc_ne_zero_of_allDegCandidate`!
  have hB_eq : killVarBT top4V P = -(C c₀ * pderiv top4V P) := by
    unfold topAt at hT_zero; exact eq_neg_of_add_eq_zero_left hT_zero
  have hW_zero : mobiusDisc P bot4V = 0 := by
    unfold mobiusDisc
    rw [hB_eq, map_neg, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    ring
  exact mobiusDisc_ne_zero_of_allDegCandidate hC (v := bot4V) (by decide) hW_zero

/-- **Complete `s = 4` → Codimension-2 Reduction (`[Field K] [Infinite K]`):**
Under the `s = 4` nondegeneracy hypotheses plus `W_{lagW3 2}|_{w2(0,1) = 0} ≠ 0`, any
`AllDegCandidate P` vanishing on `{∀ r, singV r = 0}` MUST vanish on the codimension-2
subspace `{bot4V = 0, singV 0 = 0}`! -/
theorem s4_reduce_to_codim2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P)
    (hV4 : ∀ w : Vertex 4 → K, (∀ r : Fin 4, w (singV r) = 0) → eval w P = 0)
    (hA_bot : ∃ w : Vertex 4 → K, w bot4V = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_sing0 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_min4 : ∀ (q : Fin 4) (m : Fin 5), m ≠ (0 : Fin 5).succAbove q →
      ∃ b : InitialData 4 K, (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
        eval (lower4 b m) (pderiv top4V P) ≠ 0)
    (hUj_ne : ∀ q : Fin 4, ∃ b : InitialData 4 K,
      (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
      (∀ m : Fin 5, m ≠ (0 : Fin 5).succAbove q → eval (lower4 b m) (pderiv top4V P) ≠ 0) ∧
      (eval (upLimB b (lowVal P b) ((0 : Fin 5).succAbove q)) (pderiv top4V P) ≠ 0 ∨
       eval (upLimB b (lowVal P b) ((0 : Fin 5).succAbove q)) (killVarBT top4V P) ≠ 0))
    (hW_sweep : ∀ (q : Fin 4) (i : Fin 3),
      let m := (0 : Fin 5).succAbove (q.succAbove i)
      ∃ (v : InitialVertex 4) (b : InitialData 4 K),
        v.1 0 = false ∧ v.1 m = false ∧
        (∀ r : Fin 4, v ≠ initWt1F (((0 : Fin 5).succAbove q).succAbove r)) ∧
        (∀ i' : Fin 3, i' ≠ i → v.1 ((0 : Fin 5).succAbove (q.succAbove i')) = true) ∧
        (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
        eval (lower4 b m) (mobiusDisc P (Fin.removeNth m v.1)) ≠ 0)
    (hA_up : ∀ i j : Fin 5, i ≠ j → ∃ b : InitialData 4 K,
      b (initWt1F i) = 0 ∧ b (initWt1F j) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) i) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) j) (pderiv top4V P) ≠ 0)
    (hA_U0_bot : ∃ b : InitialData 4 K, b (initWt1F 0) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
    (hU01_w201 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 1) (pderiv top4V P) ≠ 0)
    (hW_w201 : ∃ w : Vertex 4 → K, w (w2VF 0 1) = 0 ∧ eval w (mobiusDisc P (lagW3 2)) ≠ 0) :
    ∀ w : Vertex 4 → K, w bot4V = 0 → w (singV 0) = 0 → eval w P = 0 := by
  obtain ⟨c₀, _, hs0 | hcodim2⟩ :=
    s4_step123_reduction hC hV4 hA_bot hA_sing0 hA_min4 hUj_ne hW_sweep hA_up hA_U0_bot hU01_w201
  · obtain ⟨b, hbz, hreg, hA0, _⟩ := hU01_w201
    exact False.elim (kill_div_sing0_topAt_of_W_w201_ne hC hs0 ⟨b, hbz, hreg, hA0⟩ hW_w201)
  · exact hcodim2

end Step3Full

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
