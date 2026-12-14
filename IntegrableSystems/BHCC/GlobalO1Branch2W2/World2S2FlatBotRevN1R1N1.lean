module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1R1N0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PureLagR1

/-!
# World II, Subcase S2, `FlatPropBotPoleVanishRevN1`: Exclusion of `r = 1` at `n₀ = 1, 2` & Complete `r = 1` Closure (`World2S2FlatBotRevN1R1N1`)

Closes the remaining order-1 (`r = 1`) cases `n₀ = 1` and `n₀ = 2` of `FlatPropBotPoleVanishRevN1`,
completing the **100% exclusion of `r = 1` across ALL FOUR `n₀ ∈ {0, 1, 2, 3}`**:

1. **Universal `a + b ≠ 0` Rigidity at `n₀ = 1` (`rigid_n1_sum_ne_zero`):**
   Simultaneously covers `{02, 23}` (`b = 0`), `{03, 23}` (`a = 0`), and all 3-term zero-sum
   gradients `{02, 03, 23}` (`a, b, a+b ≠ 0`) with one parameterized 3-term linear shape
   `nn3 a b i η = a η(lo i 02) + b η(lo i 03) - (a + b) η(lo i 23)` and a single compensating
   scaling curve on `{34, 24, 23}` (every combinatorial side condition checked by `decide`).
2. **Elementary Multiaffine Rigidity for `a + b = 0` (`{02, 03}`) at `n₀ = 1` (`rigid_n1_02_03`):**
   Uses explicit surjectivity of faces `2` and `4` onto the two hyperplanes `{012 = 013 - 023}`
   and `{013 = 023}`, together with `F.degreeOf (vx4 [0,1,3]) ≤ 1`, to eliminate all 14 variables
   other than `lagW3 1 = vx4 [0,2,3]` with zero Zariski-density exceptions.
3. **Complete `r = 1` Exclusion (`two_le_globalMinOrderBT_of_revN1`,
   `eval_poleW0_pderiv_eq_zero_of_revN1`):**
   Combines `n₀ = 0, 3` (`World2S2FlatBotRevN1R1N0`) and `n₀ = 1, 2` (with `revDirPoly` transport)
   to prove unconditionally that in `FlatPropBotPoleVanishRevN1`, `2 ≤ globalMinOrderBT hR` and
   hence the entire pole gradient `eval (poleW0 (REV Q) x) (pderiv v (REV Q)) = 0` for ALL `v`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.PoleJetGood
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. Universal `a + b ≠ 0` Rigidity at `n₀ = 1` -/

def _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 : V4 := vx4 [0,2]
def _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 : V4 := vx4 [0,3]
def _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 : V4 := vx4 [2,3]

/-- The 3-term zero-sum linear form on `{02, 03, 23}` for `n₀ = 1`. -/
def nn3 (a b : K) (i : Fin 5) (η : V5 → K) : K :=
  a * η (lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1) + b * η (lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1) - (a + b) * η (lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1)

def thL3 (a b lam : K) (i : Fin 5) (η : V5 → K) : K := lam * nn3 a b i η

def phiL3 (a b lam : K) (j : Fin 5) (η : V5 → K) : V4 → K :=
  PoleJetGood.mt (fun e ↦ e) (thL3 a b lam) j η

def PhiL3 (a b : K) (j : Fin 5) (e : K × (V5 → K)) : V4 → K := phiL3 a b e.1 j e.2

/-- `nn3 a b i` is invariant under `shift · W` for ALL `(a, b)`. -/
def featFree3 (i : Fin 5) (W : Finset V5) : Prop :=
  (lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 ∈ W ↔ lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ∈ W) ∧ (lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ∈ W ↔ lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 ∈ W)

instance (i : Fin 5) (W : Finset V5) : Decidable (featFree3 i W) := by
  unfold featFree3; infer_instance

/-- `nn3 a b i` shifts by `±(a + b) t` under `shift · W` (nonzero for ALL `a + b ≠ 0`). -/
def featMove3 (i : Fin 5) (W : Finset V5) : Prop :=
  (lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 ∈ W ↔ lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ∈ W) ∧ ¬ (lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 ∈ W ↔ lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 ∈ W)

instance (i : Fin 5) (W : Finset V5) : Decidable (featMove3 i W) := by
  unfold featMove3; infer_instance

def slotFix3 (j : Fin 5) (W : Finset V5) (v : V4) : Prop :=
  if v = top4V then True else if Cube.weight v = 3 then featFree3 (j.succAbove (lagIdx v)) W
  else up j v ∉ W

instance (j : Fin 5) (W : Finset V5) (v : V4) : Decidable (slotFix3 j W v) := by
  unfold slotFix3; infer_instance

def moveOK3 (j : Fin 5) (W : Finset V5) (v : V4) : Prop :=
  v ≠ top4V ∧ ((Cube.weight v = 3 ∧ featMove3 (j.succAbove (lagIdx v)) W) ∨
    (Cube.weight v ≠ 3 ∧ up j v ∈ W))

instance (j : Fin 5) (W : Finset V5) (v : V4) : Decidable (moveOK3 j W v) := by
  unfold moveOK3; infer_instance

private theorem nn3_shift_of_featFree3 (a b : K) {i : Fin 5} {W : Finset V5}
    (h : featFree3 i W) (η : V5 → K) (t : K) :
    nn3 a b i (shift η W t) = nn3 a b i η := by
  unfold featFree3 at h
  unfold nn3 shift
  by_cases h1 : lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 ∈ W
  · have h2 : lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ∈ W := h.1.mp h1
    have h3 : lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 ∈ W := h.2.mp h2
    simp only [h1, h2, h3, ite_true]; ring
  · have h2 : lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ∉ W := fun hc ↦ h1 (h.1.mpr hc)
    have h3 : lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 ∉ W := fun hc ↦ h2 (h.2.mpr hc)
    simp only [h1, h2, h3, ite_false]; ring

private theorem phiL3_shift_of_slotFix3 (a b lam : K) {j : Fin 5} {W : Finset V5} {v : V4}
    (h : slotFix3 j W v) (η : V5 → K) (t : K) :
    phiL3 a b lam j (shift η W t) v = phiL3 a b lam j η v := by
  unfold slotFix3 at h
  unfold phiL3 PoleJetGood.mt
  rw [show PoleJetGood.top4 = top4V from rfl]
  split_ifs at h ⊢ with h1 h2
  · rfl
  · unfold thL3; rw [nn3_shift_of_featFree3 a b h η t]
  · exact shift_of_not_mem η t h

private theorem phiL3_shift_image_infinite {a b lam : K} (hab : a + b ≠ 0) (hl : lam ≠ 0)
    {j : Fin 5} {W : Finset V5} {u : V4} (hmv : moveOK3 j W u) (η : V5 → K)
    {T : Set K} (hT : T.Infinite) :
    ((fun t ↦ phiL3 a b lam j (shift η W t) u) '' T).Infinite := by
  obtain ⟨hu, hmv⟩ := hmv
  refine image_infinite_of_inj hT fun t₁ _ t₂ _ h ↦ ?_
  rcases hmv with ⟨hw, hmv⟩ | ⟨hw, hmv⟩
  · rw [phiL3, phiL3, mt_of_wt3 (fun e ↦ e) (thL3 a b lam) j _ hu hw rfl,
      mt_of_wt3 (fun e ↦ e) (thL3 a b lam) j _ hu hw rfl] at h
    unfold featMove3 at hmv
    unfold thL3 nn3 at h
    set i := j.succAbove (lagIdx u)
    by_cases h1 : lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 ∈ W
    · have h2 : lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ∈ W := hmv.1.mp h1
      have h3 : lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 ∉ W := fun hc ↦ hmv.2 ⟨fun _ ↦ hc, fun _ ↦ h1⟩
      rw [shift_of_mem η t₁ h1, shift_of_mem η t₂ h1, shift_of_mem η t₁ h2, shift_of_mem η t₂ h2,
        shift_of_not_mem η t₁ h3, shift_of_not_mem η t₂ h3] at h
      have hdiff : lam * (a + b) * (t₁ - t₂) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hl hab))
    · have h2 : lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ∉ W := fun hc ↦ h1 (hmv.1.mpr hc)
      have h3 : lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 ∈ W := by
        by_contra hc; exact hmv.2 ⟨fun h' ↦ absurd h' h1, fun h' ↦ absurd h' hc⟩
      rw [shift_of_not_mem η t₁ h1, shift_of_not_mem η t₂ h1, shift_of_not_mem η t₁ h2,
        shift_of_not_mem η t₂ h2, shift_of_mem η t₁ h3, shift_of_mem η t₂ h3] at h
      have hdiff : lam * (a + b) * (t₂ - t₁) = 0 := by linear_combination h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hl hab))).symm
  · rw [phiL3, phiL3, mt_of_dat (fun e ↦ e) (thL3 a b lam) j _ hu hw,
      mt_of_dat (fun e ↦ e) (thL3 a b lam) j _ hu hw,
      shift_of_mem η t₁ hmv, shift_of_mem η t₂ hmv] at h
    simpa using h

private theorem dense_insert_shift3 [Infinite K] {a b : K} (hab : a + b ≠ 0)
    (M : MvPolynomial V5 K) {j : Fin 5} {C : Finset V4} {u : V4} (W : Finset V5)
    (hS : DenseOn (PhiL3 a b j '' GoodL M) (C : Set V4))
    (hfix : ∀ v ∈ C, slotFix3 j W v) (hmv : moveOK3 j W u) :
    DenseOn (PhiL3 a b j '' GoodL M) ((insert u C : Finset V4) : Set V4) := by
  rw [Finset.coe_insert]
  refine denseOn_insert_img _ _ hS fun e he ↦ ⟨fun t ↦ (e.1, shift e.2 W t),
    {t | eval (shift e.2 W t) M ≠ 0}, fun t ht ↦ ⟨he.1, ht⟩,
    fun t _ v hv ↦ phiL3_shift_of_slotFix3 a b e.1 (hfix v hv) e.2 t, ?_⟩
  exact phiL3_shift_image_infinite hab he.1 hmv e.2 (infinite_shift_good e.2 W M he.2)

private theorem depOn_erase_shift3 [Infinite K] {a b : K} (hab : a + b ≠ 0)
    (M : MvPolynomial V5 K) {j j' : Fin 5} {F : MvPolynomial V4 K} {C : Finset V4} {u : V4}
    (W : Finset V5) (hF : DepOn F (C : Set V4))
    (hS : DenseOn (PhiL3 a b j '' GoodL M) (C : Set V4))
    (hinv : ∀ e, eval (PhiL3 a b j e) F = eval (PhiL3 a b j' e) F)
    (hfix : ∀ v ∈ C, v ≠ u → slotFix3 j W v) (hfix' : ∀ v ∈ C, slotFix3 j' W v)
    (hmv : moveOK3 j W u) : DepOn F ((C.erase u : Finset V4) : Set V4) := by
  rw [Finset.coe_erase]
  refine depOn_diff_img _ _ (GoodL M) Set.univ (Set.subset_univ _) hF hS (fun e _ ↦ hinv e)
    fun e he ↦ ⟨fun t ↦ (e.1, shift e.2 W t), {t | eval (shift e.2 W t) M ≠ 0},
      fun _ _ ↦ trivial, fun t _ v hv hvu ↦ phiL3_shift_of_slotFix3 a b e.1 (hfix v hv hvu) e.2 t,
      fun t _ v hv ↦ phiL3_shift_of_slotFix3 a b e.1 (hfix' v hv) e.2 t, ?_⟩
  exact phiL3_shift_image_infinite hab he.1 hmv e.2 (infinite_shift_good e.2 W M he.2)

/-! #### The compensating curve for `vx4 [1,2,3]` on `(1, 0)` -/

def cAnc3 (x : V5) : Option (V5 × V5) :=
  if x = vx5 [3,4] then some (vx5 [0,3], vx5 [0,4])
  else if x = vx5 [2,4] then some (vx5 [0,2], vx5 [0,4])
  else if x = vx5 [2,3] then some (vx5 [0,2], vx5 [0,3])
  else none

def cEta3 (a b s : K) (η : V5 → K) (x : V5) : K :=
  match cAnc3 x with
  | some (p, q) =>
    let avg := (a * η p + b * η q) / (a + b)
    avg - (avg - η x) / s
  | none => η x

def slotCurve3 (j : Fin 5) (v : V4) : Prop :=
  if v = top4V then True
  else if Cube.weight v = 3 then
    cAnc3 (lo (j.succAbove (lagIdx v)) _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1) =
        some (lo (j.succAbove (lagIdx v)) _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1, lo (j.succAbove (lagIdx v)) _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1) ∧
      cAnc3 (lo (j.succAbove (lagIdx v)) _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1) = none ∧
      cAnc3 (lo (j.succAbove (lagIdx v)) _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1) = none
  else cAnc3 (up j v) = none

instance (j : Fin 5) (v : V4) : Decidable (slotCurve3 j v) := by
  unfold slotCurve3; infer_instance

private theorem phiL3_curve_of_slotCurve3 {a b lam s : K} (hab : a + b ≠ 0) (hs : s ≠ 0)
    {j : Fin 5} {v : V4} (h : slotCurve3 j v) (η : V5 → K) :
    phiL3 a b (lam * s) j (cEta3 a b s η) v = phiL3 a b lam j η v := by
  unfold slotCurve3 at h
  unfold phiL3 PoleJetGood.mt
  rw [show PoleJetGood.top4 = top4V from rfl]
  split_ifs at h ⊢ with h1 h2
  · rfl
  · obtain ⟨hb, hp, hq⟩ := h
    unfold thL3 nn3 cEta3
    rw [hb, hp, hq]
    dsimp only
    field_simp [hab, hs]
    ring
  · dsimp only; unfold cEta3; rw [h]

private def M3 (a b : K) : MvPolynomial V5 K :=
  C a * (X (vx5 [1,3]) - X (vx5 [0,3])) + C b * (X (vx5 [1,4]) - X (vx5 [0,4]))

private theorem goodL_M3_nonempty {a b : K} (hab : a + b ≠ 0) :
    (GoodL (M3 a b)).Nonempty := by
  by_cases ha : a ≠ 0
  · refine ⟨(1, fun w ↦ if w = vx5 [1,3] then 1 else 0), one_ne_zero, ?_⟩
    simp [M3, show (vx5 [0,3] : V5) ≠ vx5 [1,3] by decide,
      show (vx5 [1,4] : V5) ≠ vx5 [1,3] by decide,
      show (vx5 [0,4] : V5) ≠ vx5 [1,3] by decide, ha]
  · push Not at ha
    have hb : b ≠ 0 := by intro hb; exact hab (by rw [ha, hb, add_zero])
    refine ⟨(1, fun w ↦ if w = vx5 [1,4] then 1 else 0), one_ne_zero, ?_⟩
    simp [M3, ha, show (vx5 [0,4] : V5) ≠ vx5 [1,4] by decide, hb]

private theorem curve_step3 [Infinite K] {a b : K} (hab : a + b ≠ 0)
    {F : MvPolynomial V4 K} {C : Finset V4} (hF : DepOn F (C : Set V4))
    (hS : DenseOn (PhiL3 a b 1 '' GoodL (M3 a b)) (C : Set V4))
    (hinv : ∀ e, eval (PhiL3 a b 1 e) F = eval (PhiL3 a b 0 e) F)
    (hfix : ∀ v ∈ C, v ≠ vx4 [1,2,3] → slotCurve3 1 v)
    (hfix' : ∀ v ∈ C, slotCurve3 0 v) :
    DepOn F ((C.erase (vx4 [1,2,3]) : Finset V4) : Set V4) := by
  rw [Finset.coe_erase]
  refine depOn_diff_img _ _ (GoodL (M3 a b)) Set.univ (Set.subset_univ _) hF hS (fun e _ ↦ hinv e)
    fun e he ↦ ⟨fun s ↦ (e.1 * s, cEta3 a b s e.2), {s : K | s ≠ 0}, fun _ _ ↦ trivial,
      fun s hs v hv hvu ↦ phiL3_curve_of_slotCurve3 hab hs (hfix v hv hvu) e.2,
      fun s hs v hv ↦ phiL3_curve_of_slotCurve3 hab hs (hfix' v hv) e.2, ?_⟩
  have hinf : ({s : K | s ≠ 0}).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
  refine image_infinite_of_inj hinf fun s₁ hs₁ s₂ hs₂ heq ↦ ?_
  have hne : e.1 ≠ 0 := he.1
  have hM : eval e.2 (M3 a b) ≠ 0 := he.2
  simp only [M3, map_add, map_mul, map_sub, eval_C, eval_X] at hM
  have heval (s : K) (hs : s ≠ 0) :
      PhiL3 a b 1 (e.1 * s, cEta3 a b s e.2) (vx4 [1,2,3]) =
        e.1 * s * (a * (e.2 (vx5 [1,3]) - e.2 (vx5 [0,3])) +
          b * (e.2 (vx5 [1,4]) - e.2 (vx5 [0,4]))) +
        e.1 * (a * e.2 (vx5 [0,3]) + b * e.2 (vx5 [0,4]) - (a + b) * e.2 (vx5 [3,4])) := by
    have hmt : PhiL3 a b 1 (e.1 * s, cEta3 a b s e.2) (vx4 [1,2,3]) =
        thL3 a b (e.1 * s) 0 (cEta3 a b s e.2) := by
      unfold PhiL3 phiL3
      exact mt_of_wt3 (fun e ↦ e) (thL3 a b (e.1 * s)) 1 (cEta3 a b s e.2)
        (by decide) (by decide) (by decide)
    rw [hmt]
    unfold thL3 nn3
    have h13 : lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [1,3] := by decide
    have h14 : lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [1,4] := by decide
    have h34 : lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 = vx5 [3,4] := by decide
    rw [h13, h14, h34]
    have h13n : cAnc3 (vx5 [1,3]) = none := by decide
    have h14n : cAnc3 (vx5 [1,4]) = none := by decide
    have h34s : cAnc3 (vx5 [3,4]) = some (vx5 [0,3], vx5 [0,4]) := by decide
    unfold cEta3
    rw [h13n, h14n, h34s]
    dsimp only
    field_simp [hab, hs]
    ring
  rw [heval s₁ hs₁, heval s₂ hs₂] at heq
  have hdiff : e.1 * (a * (e.2 (vx5 [1,3]) - e.2 (vx5 [0,3])) +
      b * (e.2 (vx5 [1,4]) - e.2 (vx5 [0,4]))) * (s₁ - s₂) = 0 := by
    linear_combination heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hne hM))

/-- **Universal `a + b ≠ 0` Rigidity at `n₀ = 1`:** covers `{02, 23}`, `{03, 23}`, and all
3-term zero-sum `{02, 03, 23}` simultaneously! -/
theorem rigid_n1_sum_ne_zero [Infinite K] {a b : K} (hab : a + b ≠ 0)
    (F : MvPolynomial V4 K) (htop : DepOn F {v | v ≠ top4V})
    (hinv : ∀ (lam : K) (η : V5 → K) (j j' : Fin 5), j.succAbove 1 = j'.succAbove 1 →
      eval (phiL3 a b lam j η) F = eval (phiL3 a b lam j' η) F) :
    DepOn F {vx4 [0,2,3]} := by
  have hne := goodL_M3_nonempty hab
  have R : DepOn F (({vx4 [], vx4 [3], vx4 [2], vx4 [2,3], vx4 [1], vx4 [1,3], vx4 [1,2], vx4 [1,2,3], vx4 [0], vx4 [0,3], vx4 [0,2], vx4 [0,2,3], vx4 [0,1], vx4 [0,1,3], vx4 [0,1,2]} : Finset V4) : Set V4) :=
    htop.mono fun v hv ↦ by
      have key : ∀ v : V4, v ≠ top4V → v ∈ ({vx4 [], vx4 [3], vx4 [2], vx4 [2,3], vx4 [1], vx4 [1,3], vx4 [1,2], vx4 [1,2,3], vx4 [0], vx4 [0,3], vx4 [0,2], vx4 [0,2,3], vx4 [0,1], vx4 [0,1,3], vx4 [0,1,2]} : Finset V4) := by decide
      exact Finset.mem_coe.mpr (key v hv)
  -- Step 1: faces 1 and 0
  have hinv0 : ∀ e : K × (V5 → K), eval (PhiL3 a b 1 e) F = eval (PhiL3 a b 0 e) F :=
    fun e ↦ hinv e.1 e.2 1 0 (by decide)
  have D0 : DenseOn (PhiL3 a b 1 '' GoodL (M3 a b)) (({vx4 [], vx4 [3], vx4 [2], vx4 [2,3], vx4 [1], vx4 [1,3], vx4 [1,2], vx4 [1,2,3], vx4 [0], vx4 [0,3], vx4 [0,2], vx4 [0,2,3], vx4 [0,1], vx4 [0,1,3], vx4 [0,1,2]} : Finset V4) : Set V4) := by
    have h0 : DenseOn (PhiL3 a b 1 '' GoodL (M3 a b)) ((∅ : Finset V4) : Set V4) := by
      rw [Finset.coe_empty]; exact denseOn_empty (hne.image _)
    have h1 := dense_insert_shift3 hab (M3 a b) (u := vx4 []) {vx5 [1]} h0 (by decide) (by decide)
    have h2 := dense_insert_shift3 hab (M3 a b) (u := vx4 [3]) {vx5 [1,4]} h1 (by decide) (by decide)
    have h3 := dense_insert_shift3 hab (M3 a b) (u := vx4 [2]) {vx5 [1,3]} h2 (by decide) (by decide)
    have h4 := dense_insert_shift3 hab (M3 a b) (u := vx4 [2,3]) {vx5 [1,3,4]} h3 (by decide) (by decide)
    have h5 := dense_insert_shift3 hab (M3 a b) (u := vx4 [1]) {vx5 [1,2]} h4 (by decide) (by decide)
    have h6 := dense_insert_shift3 hab (M3 a b) (u := vx4 [1,3]) {vx5 [1,2,4]} h5 (by decide) (by decide)
    have h7 := dense_insert_shift3 hab (M3 a b) (u := vx4 [1,2]) {vx5 [1,2,3]} h6 (by decide) (by decide)
    have h8 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0]) {vx5 [0,1]} h7 (by decide) (by decide)
    have h9 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,3]) {vx5 [0,1,4]} h8 (by decide) (by decide)
    have h10 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,2]) {vx5 [0,1,3]} h9 (by decide) (by decide)
    have h11 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,1]) {vx5 [0,1,2]} h10 (by decide) (by decide)
    have h12 := dense_insert_shift3 hab (M3 a b) (u := vx4 [1,2,3]) {vx5 [3,4]} h11 (by decide) (by decide)
    have h13 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,2,3]) {vx5 [0,3], vx5 [0,4]} h12 (by decide) (by decide)
    have h14 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,1,3]) {vx5 [2,4]} h13 (by decide) (by decide)
    have h15 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,1,2]) {vx5 [2,3]} h14 (by decide) (by decide)
    exact h15.mono (Finset.coe_subset.mpr (by decide))
  have R0_1 := depOn_erase_shift3 hab (M3 a b) (j := 1) (j' := 0) (u := vx4 []) {vx5 [1]} R
    (D0.mono (Finset.coe_subset.mpr (by decide))) hinv0 (by decide) (by decide) (by decide)
  have R0_2 := depOn_erase_shift3 hab (M3 a b) (j := 1) (j' := 0) (u := vx4 [2,3]) {vx5 [1,3,4]} R0_1
    (D0.mono (Finset.coe_subset.mpr (by decide))) hinv0 (by decide) (by decide) (by decide)
  have R0_3 := depOn_erase_shift3 hab (M3 a b) (j := 1) (j' := 0) (u := vx4 [1]) {vx5 [1,2]} R0_2
    (D0.mono (Finset.coe_subset.mpr (by decide))) hinv0 (by decide) (by decide) (by decide)
  have R0_4 := depOn_erase_shift3 hab (M3 a b) (j := 1) (j' := 0) (u := vx4 [1,3]) {vx5 [1,2,4]} R0_3
    (D0.mono (Finset.coe_subset.mpr (by decide))) hinv0 (by decide) (by decide) (by decide)
  have R0_5 := depOn_erase_shift3 hab (M3 a b) (j := 1) (j' := 0) (u := vx4 [1,2]) {vx5 [1,2,3]} R0_4
    (D0.mono (Finset.coe_subset.mpr (by decide))) hinv0 (by decide) (by decide) (by decide)
  have R0_6 := curve_step3 hab R0_5 (D0.mono (Finset.coe_subset.mpr (by decide))) hinv0
    (by decide) (by decide)
  have R0_7 := depOn_erase_shift3 hab (M3 a b) (j := 1) (j' := 0) (u := vx4 [3]) {vx5 [1,4]} R0_6
    (D0.mono (Finset.coe_subset.mpr (by decide))) hinv0 (by decide) (by decide) (by decide)
  have R0_8 := depOn_erase_shift3 hab (M3 a b) (j := 1) (j' := 0) (u := vx4 [2]) {vx5 [1,3]} R0_7
    (D0.mono (Finset.coe_subset.mpr (by decide))) hinv0 (by decide) (by decide) (by decide)
  -- Step 2: faces 2 and 3
  have hinv1 : ∀ e : K × (V5 → K), eval (PhiL3 a b 2 e) F = eval (PhiL3 a b 3 e) F :=
    fun e ↦ hinv e.1 e.2 2 3 (by decide)
  have D1 : DenseOn (PhiL3 a b 2 '' GoodL (M3 a b)) (({vx4 [0], vx4 [0,3], vx4 [0,2], vx4 [0,2,3], vx4 [0,1], vx4 [0,1,3], vx4 [0,1,2]} : Finset V4) : Set V4) := by
    have h0 : DenseOn (PhiL3 a b 2 '' GoodL (M3 a b)) ((∅ : Finset V4) : Set V4) := by
      rw [Finset.coe_empty]; exact denseOn_empty (hne.image _)
    have h1 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0]) {vx5 [0,2]} h0 (by decide) (by decide)
    have h2 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,3]) {vx5 [0,2,4]} h1 (by decide) (by decide)
    have h3 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,2]) {vx5 [0,2,3]} h2 (by decide) (by decide)
    have h4 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,1]) {vx5 [0,1,2]} h3 (by decide) (by decide)
    have h5 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,2,3]) {vx5 [3,4]} h4 (by decide) (by decide)
    have h6 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,1,3]) {vx5 [2,4]} h5 (by decide) (by decide)
    have h7 := dense_insert_shift3 hab (M3 a b) (u := vx4 [0,1,2]) {vx5 [2,3]} h6 (by decide) (by decide)
    exact h7.mono (Finset.coe_subset.mpr (by decide))
  have R1 : DepOn F (({vx4 [0], vx4 [0,3], vx4 [0,2], vx4 [0,2,3], vx4 [0,1], vx4 [0,1,3], vx4 [0,1,2]} : Finset V4) : Set V4) :=
    R0_8.mono (Finset.coe_subset.mpr (by decide))
  have R1_1 := depOn_erase_shift3 hab (M3 a b) (j := 2) (j' := 3) (u := vx4 [0,3]) {vx5 [0,2,4]} R1
    (D1.mono (Finset.coe_subset.mpr (by decide))) hinv1 (by decide) (by decide) (by decide)
  have R1_2 := depOn_erase_shift3 hab (M3 a b) (j := 2) (j' := 3) (u := vx4 [0,1]) {vx5 [0,1,2]} R1_1
    (D1.mono (Finset.coe_subset.mpr (by decide))) hinv1 (by decide) (by decide) (by decide)
  have R1_3 := depOn_erase_shift3 hab (M3 a b) (j := 2) (j' := 3) (u := vx4 [0,1,3]) {vx5 [2,4]} R1_2
    (D1.mono (Finset.coe_subset.mpr (by decide))) hinv1 (by decide) (by decide) (by decide)
  -- Step 3: faces 2 and 4
  have hinv2 : ∀ e : K × (V5 → K), eval (PhiL3 a b 2 e) F = eval (PhiL3 a b 4 e) F :=
    fun e ↦ hinv e.1 e.2 2 4 (by decide)
  have D2 : DenseOn (PhiL3 a b 2 '' GoodL (M3 a b)) (({vx4 [0], vx4 [0,2], vx4 [0,2,3], vx4 [0,1,2]} : Finset V4) : Set V4) :=
    D1.mono (Finset.coe_subset.mpr (by decide))
  have R2 : DepOn F (({vx4 [0], vx4 [0,2], vx4 [0,2,3], vx4 [0,1,2]} : Finset V4) : Set V4) :=
    R1_3.mono (Finset.coe_subset.mpr (by decide))
  have R2_1 := depOn_erase_shift3 hab (M3 a b) (j := 2) (j' := 4) (u := vx4 [0,2]) {vx5 [0,2,3]} R2
    (D2.mono (Finset.coe_subset.mpr (by decide))) hinv2 (by decide) (by decide) (by decide)
  have R2_2 := depOn_erase_shift3 hab (M3 a b) (j := 2) (j' := 4) (u := vx4 [0,1,2]) {vx5 [2,3]} R2_1
    (D2.mono (Finset.coe_subset.mpr (by decide))) hinv2 (by decide) (by decide) (by decide)
  have R2_3 := depOn_erase_shift3 hab (M3 a b) (j := 2) (j' := 4) (u := vx4 [0]) {vx5 [0,2]} R2_2
    (D2.mono (Finset.coe_subset.mpr (by decide))) hinv2 (by decide) (by decide) (by decide)
  refine R2_3.mono fun v hv ↦ Set.mem_singleton_iff.mpr ?_
  revert v; simp only [Finset.mem_coe]; decide

/-! ### 2. Elementary Multiaffine Rigidity for `a + b = 0` (`{02, 03}`) at `n₀ = 1` -/

/-- The `{02, 03}` linear form `η(lo i 02) - η(lo i 03)`. -/
def nn0203 (i : Fin 5) (η : V5 → K) : K := η (lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1) - η (lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1)

def phiL0203 (lam : K) (j : Fin 5) (η : V5 → K) : V4 → K :=
  PoleJetGood.mt (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) j η

private theorem eq_zero_of_two_hyperplanes [Infinite K] {G : MvPolynomial V4 K}
    (htop : G.degreeOf top4V = 0) (hdeg13 : G.degreeOf (vx4 [0,1,3]) ≤ 1)
    (hH1 : ∀ y : V4 → K, y top4V = 0 → y (vx4 [0,1,2]) = y (vx4 [0,1,3]) - y (vx4 [0,2,3]) →
      eval y G = 0)
    (hH2 : ∀ y : V4 → K, y top4V = 0 → y (vx4 [0,1,3]) = y (vx4 [0,2,3]) →
      eval y G = 0) :
    G = 0 := by
  set v013 : V4 := vx4 [0,1,3]
  set v012 : V4 := vx4 [0,1,2]
  set v023 : V4 := vx4 [0,2,3]
  have hv_top_ne : top4V ≠ v013 := by decide
  have hv12_ne : v012 ≠ v013 := by decide
  have hv23_ne : v023 ≠ v013 := by decide
  -- For every `y` with `y top4V = 0`, `eval y G = (y v013 - y v023) * eval y (pderiv v013 G)`!
  have hfac (y : V4 → K) (hy : y top4V = 0) :
      eval y G = (y v013 - y v023) * eval y (pderiv v013 G) := by
    have h1 := eval_update_of_degreeOf_le_one hdeg13 y (y v013)
    rw [update_eq_self] at h1
    have h2 := eval_update_of_degreeOf_le_one hdeg13 y (y v023)
    have h0 : eval (update y v013 (y v023)) G = 0 :=
      hH2 _ (by rw [update_of_ne hv_top_ne, hy]) (by rw [update_self, update_of_ne hv23_ne])
    rw [h0] at h2
    linear_combination h1 - h2
  -- Show `pderiv v013 G = 0` on the nonzero locus of `X v012`!
  have hpd0 : pderiv v013 G = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_ne_zero v012) fun w hw ↦ ?_
    rw [eval_X] at hw
    have hpd_top : (pderiv v013 G).degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v013 top4V G).trans_eq htop)
    have hpd_13 : (pderiv v013 G).degreeOf v013 = 0 := degreeOf_pderiv_self_eq_zero_bt hdeg13
    let y : V4 → K := update (update w top4V 0) v013 (w v012 + w v023)
    have hy_top : y top4V = 0 := by dsimp only [y]; rw [update_of_ne hv_top_ne, update_self]
    have hv12_top : v012 ≠ top4V := by decide
    have hv23_top : v023 ≠ top4V := by decide
    have hy_h1 : y v012 = y v013 - y v023 := by
      dsimp only [y]
      rw [update_of_ne hv12_ne, update_of_ne hv12_top, update_self,
        update_of_ne hv23_ne, update_of_ne hv23_top]
      ring
    have hgy0 : eval y G = 0 := hH1 y hy_top hy_h1
    rw [hfac y hy_top] at hgy0
    have hsub_eq : y v013 - y v023 = w v012 := by
      dsimp only [y]
      rw [update_self, update_of_ne hv23_ne, update_of_ne hv23_top]
      ring
    rw [hsub_eq] at hgy0
    have hevy : eval y (pderiv v013 G) = 0 := (mul_eq_zero.mp hgy0).resolve_left hw
    have heq1 : eval y (pderiv v013 G) = eval (update w top4V 0) (pderiv v013 G) :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hpd_13 fun u hu ↦ update_of_ne hu _ _
    have heq2 : eval (update w top4V 0) (pderiv v013 G) = eval w (pderiv v013 G) :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hpd_top fun u hu ↦ update_of_ne hu _ _
    rw [← heq2, ← heq1, hevy]
  refine MvPolynomial.funext fun y ↦ ?_
  rw [map_zero]
  have heq : eval y G = eval (update y top4V 0) G :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) htop fun u hu ↦ (update_of_ne hu _ _).symm
  rw [heq, hfac _ (update_self _ _ _), hpd0, map_zero, mul_zero]

private theorem eval_pderiv_eq_zero_of_shift_const [Infinite K]
    {F : MvPolynomial V4 K} {base : V4 → K} {v : V4}
    (hconst : ∀ t : K, eval (update base v (base v + t)) F = eval base F) :
    eval base (pderiv v F) = 0 := by
  let G : MvPolynomial V4 K := F - C (eval base F)
  have hG : ∀ t : K, eval (update base v t) G = 0 := fun t ↦ by
    dsimp only [G]; rw [map_sub, eval_C, sub_eq_zero]
    have h := hconst (t - base v)
    rwa [add_sub_cancel] at h
  have hpd := eval_pderiv_eq_zero_of_line_zero hG
  dsimp only [G] at hpd
  rwa [map_sub, pderiv_C, sub_zero] at hpd

/-- Explicit right-inverse lifting any `y` on `{y top4V = 0, y 012 = y 013 - y 023}` to `phiL0203 1 2`. -/
private def liftFace2 (y : V4 → K) (M : V5) : K :=
  if M 2 = true then y (Fin.removeNth 2 M)
  else if M = vx5 [1,3] then y (vx4 [1,2,3])
  else if M = vx5 [0,4] then y (vx4 [0]) - y (vx4 [0,1,3])
  else if M = vx5 [0,3] then y (vx4 [0]) - y (vx4 [0,1,3]) + y (vx4 [0,2,3])
  else 0

private theorem phiL0203_liftFace2 (y : V4 → K) (htop : y top4V = 0)
    (hH1 : y (vx4 [0,1,2]) = y (vx4 [0,1,3]) - y (vx4 [0,2,3])) :
    phiL0203 1 2 (liftFace2 y) = y := by
  funext v
  unfold phiL0203 PoleJetGood.mt
  rw [show PoleJetGood.top4 = top4V from rfl]
  by_cases hvtop : v = top4V
  · subst hvtop; simp [htop]
  · rw [ite_eq_right hvtop]
    by_cases hw3 : Cube.weight v = 3
    · rw [ite_eq_left hw3]; dsimp only; rw [one_mul]
      unfold nn0203
      have hcases : v = vx4 [1,2,3] ∨ v = vx4 [0,2,3] ∨ v = vx4 [0,1,3] ∨ v = vx4 [0,1,2] := by
        revert v hw3; decide
      rcases hcases with rfl | rfl | rfl | rfl
      · have h1 : (2 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 := by decide
        have hlo1 : lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [1,3] := by decide
        have hlo2 : lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [1,4] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace2
        rw [ite_eq_right (by decide), ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), sub_zero]
      · have h1 : (2 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 := by decide
        have hlo1 : lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] := by decide
        have hlo2 : lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace2
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
        ring
      · have h1 : (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3 := by decide
        have hlo1 : lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] := by decide
        have hlo2 : lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace2
        have hrem : Fin.removeNth 2 (vx5 [0,2]) = vx4 [0] := by decide
        rw [ite_eq_left (by decide), hrem, ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl]
        ring
      · have h1 : (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 := by decide
        have hlo1 : lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] := by decide
        have hlo2 : lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,3] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace2
        have hrem : Fin.removeNth 2 (vx5 [0,2]) = vx4 [0] := by decide
        rw [ite_eq_left (by decide), hrem, ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_left rfl, hH1]
        ring
    · rw [ite_eq_right hw3]
      dsimp only; unfold liftFace2 up
      have hsame : (Fin.insertNth 2 true v : V5) 2 = true := by simp
      rw [ite_eq_left hsame, Fin.removeNth_insertNth]

/-- Explicit right-inverse lifting any `y` on `{y top4 = 0, y 013 = y 023}` to `phiL0203 1 4`. -/
private def liftFace4 (y : V4 → K) (M : V5) : K :=
  if M 4 = true then y (Fin.removeNth 4 M)
  else if M = vx5 [1,3] then y (vx4 [1]) + y (vx4 [1,2,3])
  else if M = vx5 [0,3] then y (vx4 [0]) + y (vx4 [0,2,3])
  else if M = vx5 [0,2] then y (vx4 [0]) + y (vx4 [0,1,2])
  else 0

private theorem phiL0203_liftFace4 (y : V4 → K) (htop : y top4V = 0)
    (hH2 : y (vx4 [0,1,3]) = y (vx4 [0,2,3])) :
    phiL0203 1 4 (liftFace4 y) = y := by
  funext v
  unfold phiL0203 PoleJetGood.mt
  rw [show PoleJetGood.top4 = top4V from rfl]
  by_cases hvtop : v = top4V
  · subst hvtop; simp [htop]
  · rw [ite_eq_right hvtop]
    by_cases hw3 : Cube.weight v = 3
    · rw [ite_eq_left hw3]; dsimp only; rw [one_mul]
      unfold nn0203
      have hcases : v = vx4 [1,2,3] ∨ v = vx4 [0,2,3] ∨ v = vx4 [0,1,3] ∨ v = vx4 [0,1,2] := by
        revert v hw3; decide
      rcases hcases with rfl | rfl | rfl | rfl
      · have h1 : (4 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 := by decide
        have hlo1 : lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [1,3] := by decide
        have hlo2 : lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [1,4] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace4
        have hrem : Fin.removeNth 4 (vx5 [1,4]) = vx4 [1] := by decide
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left (by decide), hrem]
        ring
      · have h1 : (4 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 := by decide
        have hlo1 : lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] := by decide
        have hlo2 : lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace4
        have hrem : Fin.removeNth 4 (vx5 [0,4]) = vx4 [0] := by decide
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
          ite_eq_left (by decide), hrem]
        ring
      · have h1 : (4 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 2 := by decide
        have hlo1 : lo 2 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] := by decide
        have hlo2 : lo 2 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace4
        have hrem : Fin.removeNth 4 (vx5 [0,4]) = vx4 [0] := by decide
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
          ite_eq_left (by decide), hrem, hH2]
        ring
      · have h1 : (4 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 3 := by decide
        have hlo1 : lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] := by decide
        have hlo2 : lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace4
        have hrem : Fin.removeNth 4 (vx5 [0,4]) = vx4 [0] := by decide
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl, ite_eq_left (by decide), hrem]
        ring
    · rw [ite_eq_right hw3]
      dsimp only; unfold liftFace4 up
      have hsame : (Fin.insertNth 4 true v : V5) 4 = true := by simp
      rw [ite_eq_left hsame, Fin.removeNth_insertNth]

def featFree0203 (i : Fin 5) (W : Finset V5) : Prop :=
  (lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 ∈ W ↔ lo i _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ∈ W)

instance (i : Fin 5) (W : Finset V5) : Decidable (featFree0203 i W) := by
  unfold featFree0203; infer_instance

def slotFix0203 (j : Fin 5) (W : Finset V5) (v : V4) : Prop :=
  if v = top4V then True else if Cube.weight v = 3 then featFree0203 (j.succAbove (lagIdx v)) W
  else up j v ∉ W

instance (j : Fin 5) (W : Finset V5) (v : V4) : Decidable (slotFix0203 j W v) := by
  unfold slotFix0203; infer_instance

private theorem phiL0203_shift_of_slotFix (lam : K) {j : Fin 5} {W : Finset V5} {v : V4}
    (h : slotFix0203 j W v) (η : V5 → K) (t : K) :
    phiL0203 lam j (shift η W t) v = phiL0203 lam j η v := by
  unfold slotFix0203 at h
  unfold phiL0203 PoleJetGood.mt
  rw [show PoleJetGood.top4 = top4V from rfl]
  split_ifs at h ⊢ with h1 h2
  · rfl
  · unfold featFree0203 at h; unfold nn0203 shift
    by_cases hm : lo (j.succAbove (lagIdx v)) _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 ∈ W
    · simp [hm, h.mp hm]
    · simp [hm, (not_congr h).mp hm]
  · exact shift_of_not_mem η t h

private theorem pderiv_eq_zero_of_pair_shift [Infinite K]
    {F : MvPolynomial V4 K} (htop : F.degreeOf top4V = 0)
    (hdeg13 : F.degreeOf (vx4 [0,1,3]) ≤ 1)
    (hinv : ∀ (lam : K) (η : V5 → K) (j j' : Fin 5), j.succAbove 1 = j'.succAbove 1 →
      eval (phiL0203 lam j η) F = eval (phiL0203 lam j' η) F)
    {u : V4} (hu_wt : Cube.weight u ≠ 3) (hu_top : u ≠ top4V)
    {j₂ j₄ : Fin 5} (hj₂ : (2 : Fin 5).succAbove 1 = j₂.succAbove 1)
    (hj₄ : (4 : Fin 5).succAbove 1 = j₄.succAbove 1)
    (W₂ W₄ : Finset V5)
    (hW₂_u : up 2 u ∈ W₂) (hW₂_fix2 : ∀ v : V4, v ≠ u → slotFix0203 2 W₂ v)
    (hW₂_fixj : ∀ v : V4, slotFix0203 j₂ W₂ v)
    (hW₄_u : up 4 u ∈ W₄) (hW₄_fix4 : ∀ v : V4, v ≠ u → slotFix0203 4 W₄ v)
    (hW₄_fixj : ∀ v : V4, slotFix0203 j₄ W₄ v) :
    pderiv u F = 0 := by
  refine eq_zero_of_two_hyperplanes
    (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u top4V F).trans_eq htop))
    ((pderiv_degreeOf_le_bt u (vx4 [0,1,3]) F).trans hdeg13) ?_ ?_
  · intro y hy hH1
    refine eval_pderiv_eq_zero_of_shift_const fun t ↦ ?_
    have hshift : update y u (y u + t) = phiL0203 1 2 (shift (liftFace2 y) W₂ t) := by
      funext v
      by_cases hvu : v = u
      · subst hvu
        rw [update_self]
        conv_lhs => rw [← phiL0203_liftFace2 y hy hH1]
        unfold phiL0203
        rw [mt_of_dat (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ hu_top hu_wt,
          mt_of_dat (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ hu_top hu_wt,
          shift_of_mem _ t hW₂_u]
      · rw [update_of_ne hvu, phiL0203_shift_of_slotFix 1 (hW₂_fix2 v hvu),
          phiL0203_liftFace2 y hy hH1]
    rw [hshift, hinv 1 _ 2 j₂ hj₂]
    have hfix : phiL0203 1 j₂ (shift (liftFace2 y) W₂ t) = phiL0203 1 j₂ (liftFace2 y) :=
      funext fun v ↦ phiL0203_shift_of_slotFix 1 (hW₂_fixj v) _ t
    rw [hfix, ← hinv 1 _ 2 j₂ hj₂, phiL0203_liftFace2 y hy hH1]
  · intro y hy hH2
    refine eval_pderiv_eq_zero_of_shift_const fun t ↦ ?_
    have hshift : update y u (y u + t) = phiL0203 1 4 (shift (liftFace4 y) W₄ t) := by
      funext v
      by_cases hvu : v = u
      · subst hvu
        rw [update_self]
        conv_lhs => rw [← phiL0203_liftFace4 y hy hH2]
        unfold phiL0203
        rw [mt_of_dat (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 4 _ hu_top hu_wt,
          mt_of_dat (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 4 _ hu_top hu_wt,
          shift_of_mem _ t hW₄_u]
      · rw [update_of_ne hvu, phiL0203_shift_of_slotFix 1 (hW₄_fix4 v hvu),
          phiL0203_liftFace4 y hy hH2]
    rw [hshift, hinv 1 _ 4 j₄ hj₄]
    have hfix : phiL0203 1 j₄ (shift (liftFace4 y) W₄ t) = phiL0203 1 j₄ (liftFace4 y) :=
      funext fun v ↦ phiL0203_shift_of_slotFix 1 (hW₄_fixj v) _ t
    rw [hfix, ← hinv 1 _ 4 j₄ hj₄, phiL0203_liftFace4 y hy hH2]

private theorem degreeOf_eq_zero_of_pderiv_eq_zero [CharZero K]
    {F : MvPolynomial V4 K} {u : V4} (h : pderiv u F = 0) : F.degreeOf u = 0 := by
  classical
  by_contra hne
  have hpos : 0 < F.degreeOf u := Nat.pos_of_ne_zero hne
  rw [degreeOf_eq_sup] at hpos
  obtain ⟨m, hm, hmpos⟩ : ∃ m ∈ F.support, 0 < m u := by
    by_contra hall; push Not at hall
    have hle : F.support.sup (fun m ↦ m u) ≤ 0 := Finset.sup_le fun m hm ↦ hall m hm
    omega
  have hcoef := congrArg (fun p : MvPolynomial V4 K ↦ p.coeff (m - Finsupp.single u 1)) h
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_pderiv] at hcoef
  have hadd : m - Finsupp.single u 1 + Finsupp.single u 1 = m := by
    ext v; by_cases hv : v = u
    · subst hv; simp; omega
    · simp [hv]
  rw [hadd] at hcoef
  have hmu : (m u : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : F.coeff m ≠ 0 := mem_support_iff.mp hm
  have hnat : ((m - Finsupp.single u 1 : V4 →₀ ℕ) u) + 1 = m u := by simp; omega
  rw [show (((m - Finsupp.single u 1 : V4 →₀ ℕ) u : K) + 1) = (m u : K) by exact_mod_cast hnat] at hcoef
  exact mul_ne_zero hm_ne hmu hcoef

/-- Explicit lift onto face 1 matching `y` on all coordinates except `vx4 [2]` and `vx4 [3]`. -/
private def liftFace1Off23 (y : V4 → K) (M : V5) : K :=
  if M = vx5 [1,3] then y (vx4 [1,2,3])
  else if M = vx5 [1,4] then 0
  else if M 1 = true then y (Fin.removeNth 1 M)
  else if M = vx5 [0,3] then y (vx4 [0,2,3])
  else if M = vx5 [0,2] then y (vx4 [0,1,3])
  else 0

private theorem phiL0203_liftFace1Off23 (y : V4 → K) (htop : y top4V = 0)
    (hH1 : y (vx4 [0,1,2]) = y (vx4 [0,1,3]) - y (vx4 [0,2,3]))
    (v : V4) (hv2 : v ≠ vx4 [2]) (hv3 : v ≠ vx4 [3]) :
    phiL0203 1 1 (liftFace1Off23 y) v = y v := by
  unfold phiL0203 PoleJetGood.mt
  rw [show PoleJetGood.top4 = top4V from rfl]
  by_cases hvtop : v = top4V
  · subst hvtop; simp [htop]
  · rw [ite_eq_right hvtop]
    by_cases hw3 : Cube.weight v = 3
    · rw [ite_eq_left hw3]; dsimp only; rw [one_mul]
      unfold nn0203
      have hcases : v = vx4 [1,2,3] ∨ v = vx4 [0,2,3] ∨ v = vx4 [0,1,3] ∨ v = vx4 [0,1,2] := by
        revert v hw3; decide
      rcases hcases with rfl | rfl | rfl | rfl
      · have h1 : (1 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 := by decide
        have hlo1 : lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [1,3] := by decide
        have hlo2 : lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [1,4] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace1Off23
        rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, sub_zero]
      · have h1 : (1 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 2 := by decide
        have hlo1 : lo 2 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] := by decide
        have hlo2 : lo 2 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace1Off23
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), sub_zero]
      · have h1 : (1 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3 := by decide
        have hlo1 : lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] := by decide
        have hlo2 : lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace1Off23
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), sub_zero]
      · have h1 : (1 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 := by decide
        have hlo1 : lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] := by decide
        have hlo2 : lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,3] := by decide
        rw [h1, hlo1, hlo2]
        unfold liftFace1Off23
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hH1]
    · rw [ite_eq_right hw3]
      have hne13 : up 1 v ≠ vx5 [1,3] := fun h ↦ hv2 (by
        have := congrArg (Fin.removeNth 1) h; unfold up at this
        rw [Fin.removeNth_insertNth] at this; exact this.trans (by decide))
      have hne14 : up 1 v ≠ vx5 [1,4] := fun h ↦ hv3 (by
        have := congrArg (Fin.removeNth 1) h; unfold up at this
        rw [Fin.removeNth_insertNth] at this; exact this.trans (by decide))
      dsimp only; unfold liftFace1Off23 up; unfold up at hne13 hne14
      have hsame : (Fin.insertNth 1 true v : V5) 1 = true := by simp
      rw [ite_eq_right hne13, ite_eq_right hne14, ite_eq_left hsame, Fin.removeNth_insertNth]

private theorem eval_eq_of_deg0_outside_set {F : MvPolynomial V4 K} {S : Finset V4}
    (hdeg : ∀ v, v ∉ S → F.degreeOf v = 0) {y₁ y₂ : V4 → K}
    (hagree : ∀ v ∈ S, y₁ v = y₂ v) : eval y₁ F = eval y₂ F := by
  rw [F.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  refine Finsupp.prod_congr fun v hv ↦ ?_
  have hvS : v ∈ S := by
    by_contra hn
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle := (monomial_le_degreeOf v hm).trans_eq (hdeg v hn)
    omega
  rw [hagree v hvS]

/-- **Elementary Multiaffine Rigidity for `a + b = 0` (`{02, 03}`) at `n₀ = 1`:**
if `F.degreeOf top4 = 0`, `F.degreeOf (vx4 [0,1,3]) ≤ 1`, and `F` is invariant under
`phiL0203 lam j` across same-group faces for all `lam, η`, then `DepOn F {vx4 [0,2,3]}`! -/
theorem rigid_n1_02_03 [CharZero K] (F : MvPolynomial V4 K)
    (htop : F.degreeOf top4V = 0) (hdeg13 : F.degreeOf (vx4 [0,1,3]) ≤ 1)
    (hinv : ∀ (lam : K) (η : V5 → K) (j j' : Fin 5), j.succAbove 1 = j'.succAbove 1 →
      eval (phiL0203 lam j η) F = eval (phiL0203 lam j' η) F) :
    DepOn F {vx4 [0,2,3]} := by
  -- Step 1: Kill the 9 variables `{bot, 3, 2, 1, 13, 12, 03, 02, 01}` on both hyperplanes!
  have hd_bot : F.degreeOf (vx4 []) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <|
    pderiv_eq_zero_of_pair_shift (j₂ := 3) (j₄ := 2) htop hdeg13 hinv (by decide) (by decide) (by decide) (by decide)
      {vx5 [2]} {vx5 [4]} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd_3 : F.degreeOf (vx4 [3]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <|
    pderiv_eq_zero_of_pair_shift (j₂ := 3) (j₄ := 2) htop hdeg13 hinv (by decide) (by decide) (by decide) (by decide)
      {vx5 [2,4]} {vx5 [3,4]} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd_2 : F.degreeOf (vx4 [2]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <|
    pderiv_eq_zero_of_pair_shift (j₂ := 4) (j₄ := 3) htop hdeg13 hinv (by decide) (by decide) (by decide) (by decide)
      {vx5 [2,3]} {vx5 [2,4]} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd_1 : F.degreeOf (vx4 [1]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <|
    pderiv_eq_zero_of_pair_shift (j₂ := 3) (j₄ := 2) htop hdeg13 hinv (by decide) (by decide) (by decide) (by decide)
      {vx5 [1,2]} {vx5 [1,3], vx5 [1,4]} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd_13 : F.degreeOf (vx4 [1,3]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <|
    pderiv_eq_zero_of_pair_shift (j₂ := 3) (j₄ := 2) htop hdeg13 hinv (by decide) (by decide) (by decide) (by decide)
      {vx5 [1,2,4]} {vx5 [1,3,4]} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd_12 : F.degreeOf (vx4 [1,2]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <|
    pderiv_eq_zero_of_pair_shift (j₂ := 4) (j₄ := 3) htop hdeg13 hinv (by decide) (by decide) (by decide) (by decide)
      {vx5 [1,2,3]} {vx5 [1,2,4]} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd_03 : F.degreeOf (vx4 [0,3]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <|
    pderiv_eq_zero_of_pair_shift (j₂ := 3) (j₄ := 2) htop hdeg13 hinv (by decide) (by decide) (by decide) (by decide)
      {vx5 [0,2,4]} {vx5 [0,3,4]} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd_02 : F.degreeOf (vx4 [0,2]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <|
    pderiv_eq_zero_of_pair_shift (j₂ := 4) (j₄ := 3) htop hdeg13 hinv (by decide) (by decide) (by decide) (by decide)
      {vx5 [0,2,3]} {vx5 [0,2,4]} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd_01 : F.degreeOf (vx4 [0,1]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <|
    pderiv_eq_zero_of_pair_shift (j₂ := 3) (j₄ := 2) htop hdeg13 hinv (by decide) (by decide) (by decide) (by decide)
      {vx5 [0,1,2]} {vx5 [0,1,4]} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hagree_off23 {y₁ y₂ : V4 → K} (h : ∀ v, v ≠ vx4 [2] → v ≠ vx4 [3] → y₁ v = y₂ v) :
      eval y₁ F = eval y₂ F := by
    refine eval_eq_of_deg0_outside_set (S := Finset.univ.erase (vx4 [2]) |>.erase (vx4 [3])) ?_ ?_
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hv
      by_cases h3 : v = vx4 [3]
      · subst h3; exact hd_3
      · rw [hv h3]; exact hd_2
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
      exact h v hv.2 hv.1
  -- Step 2: Kill `vx4 [2,3]` and `vx4 [1,2,3]` on `{012 = 013 - 023}` via `(1, 0)`, then on `{013 = 023}` via `(4, 2)`!
  have h23_H1 : ∀ y : V4 → K, y top4V = 0 →
      y (vx4 [0,1,2]) = y (vx4 [0,1,3]) - y (vx4 [0,2,3]) →
      ∀ t : K, eval (update y (vx4 [2,3]) (y (vx4 [2,3]) + t)) F = eval y F := by
    intro y hy hH1 t
    have h1 : eval (update y (vx4 [2,3]) (y (vx4 [2,3]) + t)) F =
        eval (phiL0203 1 1 (shift (liftFace1Off23 y) {vx5 [1,3,4]} t)) F := by
      refine hagree_off23 fun v hv2 hv3 ↦ ?_
      by_cases hvu : v = vx4 [2,3]
      · subst hvu
        rw [update_self, ← phiL0203_liftFace1Off23 y hy hH1 (vx4 [2,3]) hv2 hv3]
        unfold phiL0203
        rw [mt_of_dat (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 1 _ (by decide) (by decide),
          mt_of_dat (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 1 _ (by decide) (by decide),
          shift_of_mem _ t (by decide)]
      · rw [update_of_ne hvu, phiL0203_shift_of_slotFix 1
          (by revert v hvu; decide : slotFix0203 1 {vx5 [1,3,4]} v),
          phiL0203_liftFace1Off23 y hy hH1 v hv2 hv3]
    have h0_fix : phiL0203 1 0 (shift (liftFace1Off23 y) {vx5 [1,3,4]} t) =
        phiL0203 1 0 (liftFace1Off23 y) :=
      funext fun v ↦ phiL0203_shift_of_slotFix 1 (by revert v; decide : slotFix0203 0 {vx5 [1,3,4]} v) _ t
    rw [h1, hinv 1 _ 1 0 (by decide), h0_fix, ← hinv 1 _ 1 0 (by decide)]
    exact hagree_off23 fun v hv2 hv3 ↦ phiL0203_liftFace1Off23 y hy hH1 v hv2 hv3
  have hd_23 : F.degreeOf (vx4 [2,3]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <| by
    refine eq_zero_of_two_hyperplanes
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ top4V F).trans_eq htop))
      ((pderiv_degreeOf_le_bt _ (vx4 [0,1,3]) F).trans hdeg13)
      (fun y hy hH1 ↦ eval_pderiv_eq_zero_of_shift_const (h23_H1 y hy hH1)) ?_
    intro y hy hH2
    refine eval_pderiv_eq_zero_of_shift_const fun t ↦ ?_
    have h4 : update y (vx4 [2,3]) (y (vx4 [2,3]) + t) =
        phiL0203 1 4 (shift (liftFace4 y) {vx5 [2,3,4]} t) := by
      funext v
      by_cases hvu : v = vx4 [2,3]
      · subst hvu
        rw [update_self]
        conv_lhs => rw [← phiL0203_liftFace4 y hy hH2]
        unfold phiL0203
        rw [mt_of_dat (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 4 _ (by decide) (by decide),
          mt_of_dat (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 4 _ (by decide) (by decide),
          shift_of_mem _ t (by decide)]
      · rw [update_of_ne hvu, phiL0203_shift_of_slotFix 1
          (by revert v hvu; decide : slotFix0203 4 {vx5 [2,3,4]} v), phiL0203_liftFace4 y hy hH2]
    have h2 : phiL0203 1 2 (shift (liftFace4 y) {vx5 [2,3,4]} t) =
        update (phiL0203 1 2 (liftFace4 y)) (vx4 [2,3]) (phiL0203 1 2 (liftFace4 y) (vx4 [2,3]) + t) := by
      funext v
      by_cases hvu : v = vx4 [2,3]
      · subst hvu; rw [update_self]
        unfold phiL0203
        rw [mt_of_dat (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ (by decide) (by decide),
          mt_of_dat (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ (by decide) (by decide),
          shift_of_mem _ t (by decide)]
      · rw [update_of_ne hvu, phiL0203_shift_of_slotFix 1
          (by revert v hvu; decide : slotFix0203 2 {vx5 [2,3,4]} v)]
    have h2_top : phiL0203 1 2 (liftFace4 y) top4V = 0 := by
      simp [phiL0203, PoleJetGood.mt, show PoleJetGood.top4 = top4V from rfl]
    have h2_H1 : phiL0203 1 2 (liftFace4 y) (vx4 [0,1,2]) =
        phiL0203 1 2 (liftFace4 y) (vx4 [0,1,3]) - phiL0203 1 2 (liftFace4 y) (vx4 [0,2,3]) := by
      unfold phiL0203
      rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4),
        mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3),
        mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1)]
      unfold nn0203
      have ha : lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] := by decide
      have hb : lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,3] := by decide
      have hc : lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] := by decide
      have hd : lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] := by decide
      have he : lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] := by decide
      have hf : lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] := by decide
      rw [ha, hb, hc, hd, he, hf]; ring
    rw [h4, hinv 1 _ 4 2 (by decide), h2, h23_H1 _ h2_top h2_H1 t, ← hinv 1 _ 4 2 (by decide),
      phiL0203_liftFace4 y hy hH2]
  have h123_H1 : ∀ y : V4 → K, y top4V = 0 →
      y (vx4 [0,1,2]) = y (vx4 [0,1,3]) - y (vx4 [0,2,3]) →
      ∀ t : K, eval (update y (vx4 [1,2,3]) (y (vx4 [1,2,3]) + t)) F = eval y F := by
    intro y hy hH1 t
    have h1 : eval (update y (vx4 [1,2,3]) (y (vx4 [1,2,3]) + t)) F =
        eval (phiL0203 1 1 (shift (liftFace1Off23 y) {vx5 [1,3]} t)) F := by
      refine hagree_off23 fun v hv2 hv3 ↦ ?_
      by_cases hvu : v = vx4 [1,2,3]
      · subst hvu
        rw [update_self, ← phiL0203_liftFace1Off23 y hy hH1 (vx4 [1,2,3]) hv2 hv3]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 1 _ (by decide) (by decide) (by decide : (1 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0),
          mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 1 _ (by decide) (by decide) (by decide : (1 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0)]
        unfold nn0203
        rw [show lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [1,3] by decide, show lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [1,4] by decide,
          shift_of_mem _ t (by decide), shift_of_not_mem _ t (by decide)]
        ring
      · rw [update_of_ne hvu, phiL0203_shift_of_slotFix 1
          (by revert v hv2 hvu; decide : slotFix0203 1 {vx5 [1,3]} v),
          phiL0203_liftFace1Off23 y hy hH1 v hv2 hv3]
    have h0_fix : phiL0203 1 0 (shift (liftFace1Off23 y) {vx5 [1,3]} t) =
        phiL0203 1 0 (liftFace1Off23 y) :=
      funext fun v ↦ phiL0203_shift_of_slotFix 1 (by revert v; decide : slotFix0203 0 {vx5 [1,3]} v) _ t
    rw [h1, hinv 1 _ 1 0 (by decide), h0_fix, ← hinv 1 _ 1 0 (by decide)]
    exact hagree_off23 fun v hv2 hv3 ↦ phiL0203_liftFace1Off23 y hy hH1 v hv2 hv3
  have hd_123 : F.degreeOf (vx4 [1,2,3]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero <| by
    refine eq_zero_of_two_hyperplanes
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ top4V F).trans_eq htop))
      ((pderiv_degreeOf_le_bt _ (vx4 [0,1,3]) F).trans hdeg13)
      (fun y hy hH1 ↦ eval_pderiv_eq_zero_of_shift_const (h123_H1 y hy hH1)) ?_
    intro y hy hH2
    refine eval_pderiv_eq_zero_of_shift_const fun t ↦ ?_
    have h4 : update y (vx4 [1,2,3]) (y (vx4 [1,2,3]) + t) =
        phiL0203 1 4 (shift (liftFace4 y) {vx5 [1,3]} t) := by
      funext v
      by_cases hvu : v = vx4 [1,2,3]
      · subst hvu
        rw [update_self]
        conv_lhs => rw [← phiL0203_liftFace4 y hy hH2]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 4 _ (by decide) (by decide) (by decide : (4 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0),
          mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 4 _ (by decide) (by decide) (by decide : (4 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0)]
        unfold nn0203
        rw [show lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [1,3] by decide, show lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [1,4] by decide,
          shift_of_mem _ t (by decide), shift_of_not_mem _ t (by decide)]
        ring
      · rw [update_of_ne hvu, phiL0203_shift_of_slotFix 1
          (by revert v hvu; decide : slotFix0203 4 {vx5 [1,3]} v), phiL0203_liftFace4 y hy hH2]
    have h2 : phiL0203 1 2 (shift (liftFace4 y) {vx5 [1,3]} t) =
        update (phiL0203 1 2 (liftFace4 y)) (vx4 [1,2,3]) (phiL0203 1 2 (liftFace4 y) (vx4 [1,2,3]) + t) := by
      funext v
      by_cases hvu : v = vx4 [1,2,3]
      · subst hvu; rw [update_self]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0),
          mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0)]
        unfold nn0203
        rw [show lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [1,3] by decide, show lo 0 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [1,4] by decide,
          shift_of_mem _ t (by decide), shift_of_not_mem _ t (by decide)]
        ring
      · rw [update_of_ne hvu, phiL0203_shift_of_slotFix 1
          (by revert v hvu; decide : slotFix0203 2 {vx5 [1,3]} v)]
    have h2_top : phiL0203 1 2 (liftFace4 y) top4V = 0 := by
      simp [phiL0203, PoleJetGood.mt, show PoleJetGood.top4 = top4V from rfl]
    have h2_H1 : phiL0203 1 2 (liftFace4 y) (vx4 [0,1,2]) =
        phiL0203 1 2 (liftFace4 y) (vx4 [0,1,3]) - phiL0203 1 2 (liftFace4 y) (vx4 [0,2,3]) := by
      unfold phiL0203
      rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4),
        mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3),
        mt_of_wt3 (fun e ↦ e) (fun i η ↦ (1 : K) * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1)]
      unfold nn0203
      rw [show lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] by decide, show lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,3] by decide,
        show lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] by decide, show lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] by decide,
        show lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] by decide, show lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] by decide]; ring
    rw [h4, hinv 1 _ 4 2 (by decide), h2, h123_H1 _ h2_top h2_H1 t, ← hinv 1 _ 4 2 (by decide),
      phiL0203_liftFace4 y hy hH2]
  -- Step 3: Now `F` depends ONLY on the 4 variables `S4 := {0, 012, 013, 023}`!
  let S4 : Finset V4 := {vx4 [0], vx4 [0,1,2], vx4 [0,1,3], vx4 [0,2,3]}
  have hdeg_out4 : ∀ v, v ∉ S4 → F.degreeOf v = 0 := by
    intro v hv
    have hcases : v = top4V ∨ v = vx4 [] ∨ v = vx4 [3] ∨ v = vx4 [2] ∨ v = vx4 [1] ∨
        v = vx4 [1,3] ∨ v = vx4 [1,2] ∨ v = vx4 [0,3] ∨ v = vx4 [0,2] ∨ v = vx4 [0,1] ∨
        v = vx4 [2,3] ∨ v = vx4 [1,2,3] := by
      revert v hv; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact htop
    · exact hd_bot
    · exact hd_3
    · exact hd_2
    · exact hd_1
    · exact hd_13
    · exact hd_12
    · exact hd_03
    · exact hd_02
    · exact hd_01
    · exact hd_23
    · exact hd_123
  -- Define 4-variable evaluation helper `ev4 u a b c`!
  let pt4 (u a b c : K) : V4 → K := fun v ↦
    if v = vx4 [0] then u
    else if v = vx4 [0,1,2] then a
    else if v = vx4 [0,1,3] then b
    else if v = vx4 [0,2,3] then c
    else 0
  have hev4_eq (y : V4 → K) :
      eval y F = eval (pt4 (y (vx4 [0])) (y (vx4 [0,1,2])) (y (vx4 [0,1,3])) (y (vx4 [0,2,3]))) F := by
    refine eval_eq_of_deg0_outside_set hdeg_out4 fun v hv ↦ ?_
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp only [pt4, ite_true]
    · simp only [pt4, show (vx4 [0,1,2] : V4) ≠ vx4 [0] by decide, ite_false, ite_true]
    · simp only [pt4, show (vx4 [0,1,3] : V4) ≠ vx4 [0] by decide,
        show (vx4 [0,1,3] : V4) ≠ vx4 [0,1,2] by decide, ite_false, ite_true]
    · simp only [pt4, show (vx4 [0,2,3] : V4) ≠ vx4 [0] by decide,
        show (vx4 [0,2,3] : V4) ≠ vx4 [0,1,2] by decide,
        show (vx4 [0,2,3] : V4) ≠ vx4 [0,1,3] by decide, ite_false, ite_true]
  -- Parameterize `η(u, w, y, lam)` (`lam ≠ 0`): `e04 = u, e03 = u + y/lam, e02 = u + w/lam`!
  have hM234 (u w y lam : K) (hlam : lam ≠ 0) :
      eval (pt4 (u + w / lam) (w - y) w y) F = eval (pt4 u w y y) F ∧
      eval (pt4 (u + y / lam) (w - y) y y) F = eval (pt4 u w y y) F := by
    let η : V5 → K := fun M ↦
      if M = vx5 [0,4] then u
      else if M = vx5 [0,3] then u + y / lam
      else if M = vx5 [0,2] then u + w / lam
      else 0
    have h4 : eval (phiL0203 lam 4 η) F = eval (pt4 u w y y) F := by
      refine eval_eq_of_deg0_outside_set hdeg_out4 fun v hv ↦ ?_
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simp only [pt4, ite_true]
        unfold phiL0203; rw [mt_of_dat (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 4 _ (by decide) (by decide)]
        have : up 4 (vx4 [0]) = vx5 [0,4] := by decide
        rw [this]; simp [η]
      · simp only [pt4, show (vx4 [0,1,2] : V4) ≠ vx4 [0] by decide, ite_false, ite_true]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 4 _ (by decide) (by decide) (by decide : (4 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 3)]
        unfold nn0203
        rw [show lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] by decide, show lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] by decide]
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
        field_simp [hlam]; ring
      · simp only [pt4, show (vx4 [0,1,3] : V4) ≠ vx4 [0] by decide,
          show (vx4 [0,1,3] : V4) ≠ vx4 [0,1,2] by decide, ite_false, ite_true]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 4 _ (by decide) (by decide) (by decide : (4 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 2)]
        unfold nn0203
        rw [show lo 2 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] by decide, show lo 2 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] by decide]
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
        field_simp [hlam]; ring
      · simp only [pt4, show (vx4 [0,2,3] : V4) ≠ vx4 [0] by decide,
          show (vx4 [0,2,3] : V4) ≠ vx4 [0,1,2] by decide,
          show (vx4 [0,2,3] : V4) ≠ vx4 [0,1,3] by decide, ite_false, ite_true]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 4 _ (by decide) (by decide) (by decide : (4 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1)]
        unfold nn0203
        rw [show lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] by decide, show lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] by decide]
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
        field_simp [hlam]; ring
    have h3 : eval (phiL0203 lam 3 η) F = eval (pt4 (u + y / lam) (w - y) y y) F := by
      refine eval_eq_of_deg0_outside_set hdeg_out4 fun v hv ↦ ?_
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simp only [pt4, ite_true]
        unfold phiL0203; rw [mt_of_dat (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 3 _ (by decide) (by decide)]
        have : up 3 (vx4 [0]) = vx5 [0,3] := by decide
        rw [this]; dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_left rfl]
      · simp only [pt4, show (vx4 [0,1,2] : V4) ≠ vx4 [0] by decide, ite_false, ite_true]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 3 _ (by decide) (by decide) (by decide : (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4)]
        unfold nn0203
        rw [show lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] by decide, show lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,3] by decide]
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_left rfl]
        field_simp [hlam]; ring
      · simp only [pt4, show (vx4 [0,1,3] : V4) ≠ vx4 [0] by decide,
          show (vx4 [0,1,3] : V4) ≠ vx4 [0,1,2] by decide, ite_false, ite_true]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 3 _ (by decide) (by decide) (by decide : (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 2)]
        unfold nn0203
        rw [show lo 2 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] by decide, show lo 2 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] by decide]
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
        field_simp [hlam]; ring
      · simp only [pt4, show (vx4 [0,2,3] : V4) ≠ vx4 [0] by decide,
          show (vx4 [0,2,3] : V4) ≠ vx4 [0,1,2] by decide,
          show (vx4 [0,2,3] : V4) ≠ vx4 [0,1,3] by decide, ite_false, ite_true]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 3 _ (by decide) (by decide) (by decide : (3 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1)]
        unfold nn0203
        rw [show lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] by decide, show lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] by decide]
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
        field_simp [hlam]; ring
    have h2 : eval (phiL0203 lam 2 η) F = eval (pt4 (u + w / lam) (w - y) w y) F := by
      refine eval_eq_of_deg0_outside_set hdeg_out4 fun v hv ↦ ?_
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simp only [pt4, ite_true]
        unfold phiL0203; rw [mt_of_dat (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 2 _ (by decide) (by decide)]
        have : up 2 (vx4 [0]) = vx5 [0,2] := by decide
        rw [this]; dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      · simp only [pt4, show (vx4 [0,1,2] : V4) ≠ vx4 [0] by decide, ite_false, ite_true]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4)]
        unfold nn0203
        rw [show lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] by decide, show lo 4 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,3] by decide]
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_left rfl]
        field_simp [hlam]; ring
      · simp only [pt4, show (vx4 [0,1,3] : V4) ≠ vx4 [0] by decide,
          show (vx4 [0,1,3] : V4) ≠ vx4 [0,1,2] by decide, ite_false, ite_true]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3)]
        unfold nn0203
        rw [show lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,2] by decide, show lo 3 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] by decide]
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
        field_simp [hlam]; ring
      · simp only [pt4, show (vx4 [0,2,3] : V4) ≠ vx4 [0] by decide,
          show (vx4 [0,2,3] : V4) ≠ vx4 [0,1,2] by decide,
          show (vx4 [0,2,3] : V4) ≠ vx4 [0,1,3] by decide, ite_false, ite_true]
        unfold phiL0203
        rw [mt_of_wt3 (fun e ↦ e) (fun i η ↦ lam * nn0203 i η) 2 _ (by decide) (by decide) (by decide : (2 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1)]
        unfold nn0203
        rw [show lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 = vx5 [0,3] by decide, show lo 1 _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 = vx5 [0,4] by decide]
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
        field_simp [hlam]; ring
    exact ⟨by rw [← h2, ← h4, hinv lam η 2 4 (by decide)],
      by rw [← h3, ← h4, hinv lam η 3 4 (by decide)]⟩
  -- Deduce `eval (pt4 u w y y) F = eval (pt4 0 0 y y) F` AND `eval (pt4 u (w - y) w y) F = eval (pt4 0 0 y y) F`!
  have hconst_H2 (u w y : K) : eval (pt4 u w y y) F = eval (pt4 0 0 y y) F := by
    -- First show polynomial identity in `u, w, y` by checking on `y ≠ 0`!
    let p_u (a₀ b₀ c₀ : K) : Polynomial K :=
      eval₂ Polynomial.C (fun v ↦
        if v = vx4 [0] then Polynomial.X else Polynomial.C (pt4 0 a₀ b₀ c₀ v)) F
    have hp_u (a₀ b₀ c₀ t : K) : (p_u a₀ b₀ c₀).eval t = eval (pt4 t a₀ b₀ c₀) F := by
      dsimp only [p_u]
      rw [eval_linePoly_r1n0]
      refine congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)
      by_cases hv : v = vx4 [0]
      · subst hv; simp [pt4]
      · simp [pt4, hv, update_of_ne hv]
    -- When `y ≠ 0`, `pt4 (u + y / lam) (w - y) y y = pt4 u w y y` for ALL `lam ≠ 0`, so `p_u (w - y) y y` is constant!
    have hu_indep (u₁ u₂ a₀ y₀ : K) (hy₀ : y₀ ≠ 0) :
        eval (pt4 u₁ a₀ y₀ y₀) F = eval (pt4 u₂ a₀ y₀ y₀) F := by
      have hconst_poly : p_u a₀ y₀ y₀ = Polynomial.C (eval (pt4 u₁ (a₀ + y₀) y₀ y₀) F) := by
        apply Polynomial.eq_of_infinite_eval_eq
        have hinf : ({t : K | t ≠ u₁}).Infinite := (Set.finite_singleton u₁).infinite_compl
        refine hinf.mono fun t ht ↦ ?_
        have hne : t - u₁ ≠ 0 := sub_ne_zero.mpr ht
        have hlam : y₀ / (t - u₁) ≠ 0 := div_ne_zero hy₀ hne
        have h34 := (hM234 u₁ (a₀ + y₀) y₀ (y₀ / (t - u₁)) hlam).2
        have hdiv : u₁ + y₀ / (y₀ / (t - u₁)) = t := by field_simp [hy₀, hne]; ring
        have hsub : a₀ + y₀ - y₀ = a₀ := by ring
        rw [hdiv, hsub] at h34
        simp only [Set.mem_ofPred_eq, hp_u, Polynomial.eval_C, h34]
      have e1 := congrArg (Polynomial.eval u₁) hconst_poly
      have e2 := congrArg (Polynomial.eval u₂) hconst_poly
      simp only [hp_u, Polynomial.eval_C] at e1 e2
      rw [e1, e2]
    -- When `y₀ ≠ 0`, `eval (pt4 0 (a₀ - y₀) y₀ y₀) F = eval (pt4 0 a₀ y₀ y₀) F`, so periodic with period `y₀` -> independent of `a₀`!
    have ha_indep (a₀ y₀ : K) (hy₀ : y₀ ≠ 0) :
        eval (pt4 0 a₀ y₀ y₀) F = eval (pt4 0 0 y₀ y₀) F := by
      have hstep (k : ℕ) : eval (pt4 0 (a₀ - (k : K) * y₀) y₀ y₀) F = eval (pt4 0 a₀ y₀ y₀) F := by
        induction k with
        | zero => simp
        | succ k ih =>
          have h34 := (hM234 0 (a₀ - (k : K) * y₀) y₀ 1 one_ne_zero).2
          rw [hu_indep (0 + y₀ / 1) 0 _ y₀ hy₀] at h34
          have heq : a₀ - (k : K) * y₀ - y₀ = a₀ - ((k + 1 : ℕ) : K) * y₀ := by push_cast; ring
          rw [heq] at h34
          exact h34.trans ih
      let pa : Polynomial K := eval₂ Polynomial.C (fun v ↦
        if v = vx4 [0,1,2] then Polynomial.X else Polynomial.C (pt4 0 0 y₀ y₀ v)) F
      have hpa (t : K) : pa.eval t = eval (pt4 0 t y₀ y₀) F := by
        dsimp only [pa]; rw [eval_linePoly_r1n0]
        refine congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)
        by_cases hv : v = vx4 [0,1,2]
        · subst hv; simp [pt4, show (vx4 [0,1,2] : V4) ≠ vx4 [0] by decide]
        · simp [pt4, hv, update_of_ne hv]
      have hpa_const : pa = Polynomial.C (eval (pt4 0 a₀ y₀ y₀) F) := by
        apply Polynomial.eq_of_infinite_eval_eq
        have hinf : (Set.range fun k : ℕ ↦ a₀ - (k : K) * y₀).Infinite := by
          refine Set.infinite_range_of_injective fun k₁ k₂ heq ↦ ?_
          have hdiff : ((k₁ : K) - (k₂ : K)) * y₀ = 0 := by linear_combination -heq
          have hcast : (k₁ : K) = (k₂ : K) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hy₀)
          exact Nat.cast_injective hcast
        refine hinf.mono ?_
        rintro _ ⟨k, rfl⟩
        simp only [Set.mem_ofPred_eq, hpa, Polynomial.eval_C, hstep k]
      have e0 := congrArg (Polynomial.eval 0) hpa_const
      simp only [hpa, Polynomial.eval_C] at e0
      exact e0.symm
    -- Now extend from `y ≠ 0` to ALL `y : K` via univariate polynomial in `y`!
    let py : Polynomial K :=
      eval₂ Polynomial.C (fun v ↦
        if v = vx4 [0] then Polynomial.C u
        else if v = vx4 [0,1,2] then Polynomial.C w
        else if v = vx4 [0,1,3] then Polynomial.X
        else if v = vx4 [0,2,3] then Polynomial.X
        else 0) F -
      eval₂ Polynomial.C (fun v ↦
        if v = vx4 [0] then 0
        else if v = vx4 [0,1,2] then 0
        else if v = vx4 [0,1,3] then Polynomial.X
        else if v = vx4 [0,2,3] then Polynomial.X
        else 0) F
    have hpy (t : K) : py.eval t = eval (pt4 u w t t) F - eval (pt4 0 0 t t) F := by
      have hev (g : V4 → Polynomial K) (p : MvPolynomial V4 K) :
          (eval₂ Polynomial.C g p).eval t = eval (fun v ↦ (g v).eval t) p := by
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
        | mul_X p v ih => simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
      dsimp only [py]; rw [Polynomial.eval_sub, hev, hev]
      congr 1
      · refine congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)
        dsimp only [pt4]; split_ifs <;> simp
      · refine congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)
        dsimp only [pt4]; split_ifs <;> simp
    have hpy0 : py = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hinf : ({t : K | t ≠ 0}).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
      refine hinf.mono fun t ht ↦ ?_
      simp only [Set.mem_ofPred_eq, hpy, Polynomial.eval_zero, sub_eq_zero]
      exact (hu_indep u 0 w t ht).trans (ha_indep w t ht)
    have h0 := congrArg (Polynomial.eval y) hpy0
    rw [hpy, Polynomial.eval_zero, sub_eq_zero] at h0
    exact h0
  -- Now compare `F` with `c(y) := eval (pt4 0 0 y y) F` on BOTH hyperplanes using `eq_zero_of_two_hyperplanes`!
  let F0 : MvPolynomial V4 K :=
    eval₂ C (fun v ↦ if v = vx4 [0,1,3] ∨ v = vx4 [0,2,3] then X (vx4 [0,2,3]) else 0) F
  have hF0_eval (y : V4 → K) : eval y F0 = eval (pt4 0 0 (y (vx4 [0,2,3])) (y (vx4 [0,2,3]))) F := by
    have hev (p : MvPolynomial V4 K) :
        eval y (eval₂ C (fun v ↦ if v = vx4 [0,1,3] ∨ v = vx4 [0,2,3] then X (vx4 [0,2,3]) else 0) p) =
          eval (fun v ↦ if v = vx4 [0,1,3] ∨ v = vx4 [0,2,3] then y (vx4 [0,2,3]) else 0) p := by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p v ih =>
        simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]
        split_ifs <;> simp
    rw [hev]
    refine congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)
    dsimp only [pt4]
    by_cases h0 : v = vx4 [0]
    · subst h0
      rw [ite_eq_left rfl, ite_eq_right (by decide)]
    · by_cases h12 : v = vx4 [0,1,2]
      · subst h12
        rw [ite_eq_right h0, ite_eq_left rfl, ite_eq_right (by decide)]
      · by_cases h13 : v = vx4 [0,1,3]
        · subst h13
          rw [ite_eq_right h0, ite_eq_right h12, ite_eq_left rfl, ite_eq_left (Or.inl rfl)]
        · by_cases h23 : v = vx4 [0,2,3]
          · subst h23
            rw [ite_eq_right h0, ite_eq_right h12, ite_eq_right h13, ite_eq_left rfl,
              ite_eq_left (Or.inr rfl)]
          · rw [ite_eq_right h0, ite_eq_right h12, ite_eq_right h13, ite_eq_right h23,
              ite_eq_right (not_or.mpr ⟨h13, h23⟩)]
  have hF0_deg (v : V4) (hv : v ≠ vx4 [0,2,3]) : F0.degreeOf v = 0 := by
    have hgen (p : MvPolynomial V4 K) :
        (eval₂ C (fun u ↦ if u = vx4 [0,1,3] ∨ u = vx4 [0,2,3] then X (vx4 [0,2,3]) else 0) p).degreeOf v = 0 := by
      induction p using MvPolynomial.induction_on with
      | C a => simp [degreeOf_C]
      | add p q hp hq =>
        rw [eval₂_add]
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (le_of_eq hp) (le_of_eq hq)))
      | mul_X p u ih =>
        rw [eval₂_mul, eval₂_X]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
        rw [ih, zero_add]
        split_ifs
        · rw [degreeOf_X, ite_eq_right hv]
        · rw [degreeOf_zero]
    exact hgen F
  have hdiff0 : F - F0 = 0 := by
    refine eq_zero_of_two_hyperplanes ?_ ?_ ?_ ?_
    · exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V F F0).trans
        (max_le (le_of_eq htop) (le_of_eq (hF0_deg top4V (by decide)))))
    · exact (degreeOf_sub_le (vx4 [0,1,3]) F F0).trans
        (max_le hdeg13 (le_of_eq (hF0_deg (vx4 [0,1,3]) (by decide)) |>.trans (Nat.zero_le 1)))
    · intro y _ hH1
      rw [map_sub, sub_eq_zero, hev4_eq y, hH1, hF0_eval y]
      have h24 := (hM234 (y (vx4 [0]) - y (vx4 [0,1,3])) (y (vx4 [0,1,3])) (y (vx4 [0,2,3])) 1 one_ne_zero).1
      have hu_eq : y (vx4 [0]) - y (vx4 [0,1,3]) + y (vx4 [0,1,3]) / 1 = y (vx4 [0]) := by ring
      rw [hu_eq] at h24
      exact h24.trans (hconst_H2 _ _ _)
    · intro y _ hH2
      rw [map_sub, sub_eq_zero, hev4_eq y, hH2, hF0_eval y]
      exact hconst_H2 _ _ _
  have hFeq : F = F0 := sub_eq_zero.mp hdiff0
  intro y₁ y₂ hagree
  rw [hFeq, hF0_eval y₁, hF0_eval y₂, hagree (vx4 [0,2,3]) (Set.mem_singleton _)]

/-! ### 3. Pure-Lag Defect Kill for ALL `n₀ = 1` Zero-Sum Gradients & Complete `r = 1` Closure -/

private theorem degreeOf_defectPoly_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (Y : Vertex 4 → K) {q v : Vertex 4} (hvq : v ≠ q) :
    (defY P Y q).degreeOf v ≤ 1 := by
  unfold defY defectPoly
  have hbar (G : MvPolynomial (Vertex 4) K) : (barMap q G).degreeOf v = 0 := by
    unfold barMap
    induction G using MvPolynomial.induction_on with
    | C a => simp [degreeOf_C]
    | add p r hp hr =>
      rw [map_add]
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (le_of_eq hp) (le_of_eq hr)))
    | mul_X p u ih =>
      rw [map_mul, aeval_X]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
      rw [ih, zero_add]
      split_ifs
      · rw [degreeOf_X, ite_eq_right hvq]
      · rw [degreeOf_zero]
  have hA : (asY P Y).degreeOf v ≤ 1 :=
    (degreeOf_shiftPolyBT_le Y _ v).trans ((pderiv_degreeOf_le_bt top4V v P).trans (hMA v))
  have hB : (bsY P Y).degreeOf v ≤ 1 :=
    (degreeOf_shiftPolyBT_le Y _ v).trans ((degreeOf_killVarBT_le top4V v P).trans (hMA v))
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le v _ _).trans ?_; rw [hbar, zero_add]; exact hA
  · refine (degreeOf_mul_le v _ _).trans ?_; rw [hbar, add_zero]; exact hB

private theorem degreeOf_wPart_homogPart_le (W : Finset (Vertex 4)) (D k : ℕ)
    (F : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (wPart W D (homogPartBT k F)).degreeOf v ≤ F.degreeOf v := by
  refine degreeOf_le_of_coeff v fun s hs ↦ ?_
  rw [coeff_wPart, coeff_homogPartBT] at hs
  split_ifs at hs with h1 h2
  · exact hs
  · exact absurd rfl hs
  · exact absurd rfl hs

private theorem w2_n0_one_filter :
    Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2 ∧ v (1 : Fin 4) = false) =
      {_p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1, _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1, _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1} := by
  decide

/-- **General `n₀ = 1` Order-1 Pure-Lag Theorem:** for ANY nonzero zero-sum gradient
`a e_{02} + b e_{03} - (a + b) e_{23}` (`a ≠ 0 ∨ b ≠ 0`) of `botTopDisc P` at `midProf (midTriple x)`,
the pure-lag defect `defY P (oneStepProfY P x 0) (lagW3 1)` vanishes identically! -/
theorem defY_eq_zero_of_n1_shape [Infinite K] [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K} (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hAY : MvPolynomial.eval (oneStepProfY P x 0) (pderiv top4V P) ≠ 0)
    (a b : K) (hab_nz : a ≠ 0 ∨ b ≠ 0)
    (hgrad : ∀ v, v ≠ top4V → MvPolynomial.eval (midProf (midTriple x)) (pderiv v (botTopDisc P)) =
      if v = _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 then a else if v = _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 then b else if v = _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 then -(a + b) else 0) :
    defY P (oneStepProfY P x 0) (lagW3 1) = 0 := by
  classical
  by_contra hne
  set Y := oneStepProfY P x 0 with hY
  set Ξ := defY P Y (lagW3 1) with hΞ
  have hex : ∃ k, homogPartBT k Ξ ≠ 0 := exists_homogPartBT_ne_zero hne
  set k := Nat.find hex with hkdef
  have hH : homogPartBT k Ξ ≠ 0 := Nat.find_spec hex
  have hk : ∀ m < k, homogPartBT m Ξ = 0 := fun m hm ↦ by
    by_contra h; exact Nat.find_min hex hm h
  set H := homogPartBT k Ξ with hHdef
  set W := (lagSlots : Finset (Vertex 4))
  set D := wDeg W H
  set HD := wPart W D H with hHDdef
  have hHD : HD ≠ 0 := wPart_wDeg_ne_zero W hH
  set α := MvPolynomial.eval (midTriple x) (allDegAlpha P) with hαdef
  set L0 : Vertex 4 → K := fun w ↦
    -(MvPolynomial.eval (poleW0 P x) (pderiv bot4V (pderiv w P))) / α
  set L1 : Vertex 4 → K := fun w ↦ -(MvPolynomial.eval (poleW0 P x) (pderiv w P)) / α
  set κ : K := -1 / α ^ 2 with hκ
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 hα)
  let lin (L : Vertex 4 → K) (η : Vertex 5 → K) (m : Fin 5) : K :=
    ∑ w : Vertex 4, if w = top4V then 0 else L w * η (Fin.insertNth m false w)
  have hL1 : ∀ η m, lin L1 η m = κ * nn3 a b m η := by
    intro η m
    have hw : ∀ w : Vertex 4, w ≠ top4V → L1 w =
        -(if w = _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 then a else if w = _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 then b else if w = _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 then -(a + b) else 0) / α ^ 2 := by
      intro w hwt
      have h := alpha_mul_pderiv_W0 hMA hΔ hα w
      rw [hgrad w hwt] at h
      simp only [L1]
      field_simp [hα]
      linear_combination -h
    have hsub : ({_p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1, _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1, _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1} : Finset (Vertex 4)) ⊆ Finset.univ := Finset.subset_univ _
    simp only [lin]
    rw [← Finset.sum_subset hsub]
    · simp only [Finset.sum_insert (by decide : _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 ∉ ({_p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1, _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1} : Finset (Vertex 4))),
        Finset.sum_pair (by decide : _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ≠ _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1)]
      have ht02 : _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 ≠ top4V := by decide
      have ht03 : _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ≠ top4V := by decide
      have ht23 : _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 ≠ top4V := by decide
      rw [ite_eq_right ht02, ite_eq_right ht03, ite_eq_right ht23,
        hw _ ht02, hw _ ht03, hw _ ht23,
        ite_eq_left rfl, ite_eq_right (by decide : _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ≠ _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1), ite_eq_left rfl,
        ite_eq_right (by decide : _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 ≠ _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1), ite_eq_right (by decide : _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 ≠ _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1),
        ite_eq_left rfl, nn3, hκ]
      simp only [PoleJetGood.lo]
      field_simp [hα]
      ring
    · intro w _ hnot
      by_cases hwt : w = top4V
      · rw [ite_eq_left hwt]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [ite_eq_right hwt, hw w hwt, ite_eq_right hnot.1, ite_eq_right hnot.2.1,
          ite_eq_right hnot.2.2]
        simp
  have hmem_lag (v : Vertex 4) : v ∈ W ↔ Cube.weight v = 3 := by simp [W, lagSlots]
  have hne_top_w3 {v : Vertex 4} (hw3 : Cube.weight v = 3) : v ≠ top4V := by
    rintro rfl; revert hw3; decide
  let cv (j : Fin 5) (η : Vertex 5 → K) (v : Vertex 4) : K :=
    if v = top4V then 0 else η (up j v)
  let av (L : Vertex 4 → K) (j : Fin 5) (η : Vertex 5 → K) (v : Vertex 4) : K :=
    lin L η (j.succAbove (lagIdx v))
  let pj (j : Fin 5) (η : Vertex 5 → K) : Polynomial K :=
    eval₂ Polynomial.C (affSub W (av L0 j η) (av L1 j η) (cv j η)) H
  have hpj : ∀ j η (s : K), s ≠ 0 → (pj j η).eval s⁻¹ =
      MvPolynomial.eval (PoleJetGood.mt (fun e ↦ e) (fun m e ↦ theta1 P (xShift0 P x s) e m) j η) H := by
    intro j η s hs
    simp only [pj]
    rw [poly_eval_eval₂]
    refine congrArg (fun z ↦ MvPolynomial.eval z H) (funext fun v ↦ ?_)
    simp only [affSub, PoleJetGood.mt, show PoleJetGood.top4 = top4V from rfl]
    by_cases hv3 : Cube.weight v = 3
    · rw [ite_eq_left ((hmem_lag v).mpr hv3), ite_eq_right (hne_top_w3 hv3), ite_eq_left hv3,
        theta1_xShift0 hMA hΔ hα hs]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        av, lin]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> ring
    · rw [ite_eq_right (fun h ↦ hv3 ((hmem_lag v).mp h))]
      simp only [Polynomial.eval_C, cv]
      split_ifs <;> rfl
  have hident : ∀ (η : Vertex 5 → K) (j l : Fin 5), j.succAbove 1 = l.succAbove 1 →
      MvPolynomial.eval (phiL3 a b κ j η) HD = MvPolynomial.eval (phiL3 a b κ l η) HD := by
    intro η j l hjl
    have hpoly : pj j η = pj l η := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hinf : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton 0).infinite_compl
      refine hinf.mono fun t ht ↦ ?_
      have ht0 : t ≠ 0 := ht
      have hs : t⁻¹ ≠ 0 := inv_ne_zero ht0
      simp only [Set.mem_setOf_eq]
      have e1 := hpj j η t⁻¹ hs
      have e2 := hpj l η t⁻¹ hs
      rw [inv_inv] at e1 e2
      rw [e1, e2]
      have hαs : MvPolynomial.eval (midTriple (xShift0 P x t⁻¹)) (allDegAlpha P) ≠ 0 := by
        rwa [midTriple_xShift0]
      have hAs : MvPolynomial.eval (xShift0 P x t⁻¹) (allDegA P) ≠ 0 := by
        rw [eval_allDegA_xShift0 P hα]; exact mul_ne_zero hα hs
      have hAYs : MvPolynomial.eval (oneStepProfY P (xShift0 P x t⁻¹) 0) (pderiv top4V P) ≠ 0 := by
        rwa [oneStepProfY_xShift0]
      have hks : ∀ m < k, homogPartBT m (defY P (oneStepProfY P (xShift0 P x t⁻¹) 0) (lagW3 1)) = 0 := by
        rw [oneStepProfY_xShift0]; exact hk
      have h := defect_identity_generic hMA hc hΔ hαs hAs hAYs 1 k hks η j l hjl
      rw [oneStepProfY_xShift0] at h
      exact h
    have hcoef := congrArg (fun p : Polynomial K ↦ p.coeff D) hpoly
    simp only [pj] at hcoef
    rw [coeff_wDeg_eval₂, coeff_wDeg_eval₂] at hcoef
    have htopPt : ∀ i, topPt W (av L1 i η) (cv i η) = phiL3 a b κ i η := by
      intro i
      funext v
      simp only [topPt, phiL3, PoleJetGood.mt, show PoleJetGood.top4 = top4V from rfl, av, cv]
      by_cases hv3 : Cube.weight v = 3
      · rw [ite_eq_left ((hmem_lag v).mpr hv3), ite_eq_right (hne_top_w3 hv3), ite_eq_left hv3, hL1]
        rfl
      · rw [ite_eq_right (fun h ↦ hv3 ((hmem_lag v).mp h))]
        split_ifs <;> rfl
    rw [htopPt, htopPt] at hcoef
    exact hcoef
  have hlam : ∀ (lam : K) (η : Vertex 5 → K) (j : Fin 5),
      MvPolynomial.eval (phiL3 a b lam j η) HD =
        (lam / κ) ^ D * MvPolynomial.eval (phiL3 a b κ j η) HD := by
    intro lam η j
    rw [← eval_wPart_scale]
    refine congrArg (fun z ↦ MvPolynomial.eval z HD) (funext fun v ↦ ?_)
    simp only [phiL3, PoleJetGood.mt, show PoleJetGood.top4 = top4V from rfl, thL3]
    by_cases hv3 : Cube.weight v = 3
    · have hvW : v ∈ W := (hmem_lag v).mpr hv3
      simp only [hvW, ite_true, hne_top_w3 hv3, ite_false, hv3]
      field_simp [hκ0]
    · have hvW : v ∉ W := fun h ↦ hv3 ((hmem_lag v).mp h)
      simp only [hvW, ite_false, hv3]
  have hinv : ∀ (lam : K) (η : Vertex 5 → K) (j j' : Fin 5), j.succAbove 1 = j'.succAbove 1 →
      MvPolynomial.eval (phiL3 a b lam j η) HD = MvPolynomial.eval (phiL3 a b lam j' η) HD := by
    intro lam η j j' hjj
    rw [hlam lam η j, hlam lam η j', hident η j j' hjj]
  have hdegTop : HD.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_wPart_homogPart_le W D k Ξ top4V).trans_eq
      (degreeOf_top_defY hMA Y 1))
  have hdep : DepOn HD {vx4 [0,2,3]} := by
    by_cases hab : a + b ≠ 0
    · have htop : DepOn HD {v | v ≠ top4V} := fun y y' hyy ↦ by
        rw [← eval₂_id, ← eval₂_id]
        exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdegTop fun w hw ↦ hyy w hw
      exact rigid_n1_sum_ne_zero hab HD htop hinv
    · push Not at hab
      have ha0 : a ≠ 0 := by
        intro h0
        have hb0 : b = 0 := by linear_combination hab - h0
        exact hab_nz.elim (fun h ↦ h h0) (fun h ↦ h hb0)
      have hb_eq : b = -a := by linear_combination hab
      have hdeg13 : HD.degreeOf (vx4 [0,1,3]) ≤ 1 :=
        (degreeOf_wPart_homogPart_le W D k Ξ (vx4 [0,1,3])).trans
          (degreeOf_defectPoly_le_one hMA Y (by decide))
      have hinv0203 : ∀ (lam : K) (η : V5 → K) (j j' : Fin 5), j.succAbove 1 = j'.succAbove 1 →
          MvPolynomial.eval (phiL0203 lam j η) HD = MvPolynomial.eval (phiL0203 lam j' η) HD := by
        intro lam η j j' hjj
        have hphi (i : Fin 5) : phiL0203 lam i η = phiL3 a b (lam / a) i η := by
          funext v; unfold phiL0203 phiL3 PoleJetGood.mt thL3 nn3 nn0203
          split_ifs
          · rfl
          · rw [hb_eq]; field_simp [ha0]; ring
          · rfl
        rw [hphi j, hphi j']
        exact hinv (lam / a) η j j' hjj
      exact rigid_n1_02_03 HD hdegTop hdeg13 hinv0203
  have hq_eq : (vx4 [0,2,3] : Vertex 4) = lagW3 1 := by decide
  rw [hq_eq] at hdep
  have hzero := eq_zero_of_depOn_q_of_barMap (lagW3 1) HD
    (fun y y' hyy ↦ hdep y y' fun v hv ↦ by rw [Set.mem_singleton_iff.mp hv]; exact hyy)
    (barMap_wPart_homogPart_defect (lagW3 1) _ _ W D k)
  exact hHD hzero

private theorem allDegAlpha_rev_ne_r1n1 {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  rw [allDegAlpha_complementPoly]
  intro h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_r1n1 {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

private theorem eq_single_of_sum_eq_one_r1n1 {s : Vertex 4 →₀ ℕ}
    (hs : s.sum (fun _ e ↦ e) = 1) : ∃ v : Vertex 4, s = Finsupp.single v 1 := by
  classical
  have hsne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; simp at hs
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hsne
  have hvpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hvle : s v ≤ 1 := by
    rw [← hs, Finsupp.sum]
    exact Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _) hv
  refine ⟨v, Finsupp.ext fun w ↦ ?_⟩
  by_cases hw : w = v
  · subst hw; rw [Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hw)]
    by_contra hne
    have hws : w ∈ s.support := Finsupp.mem_support_iff.mpr hne
    have hsub : ({v, w} : Finset (Vertex 4)) ⊆ s.support := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hv
      · rw [Finset.mem_singleton.mp hy]; exact hws
    have h2 := Finset.sum_le_sum_of_subset (f := fun y ↦ s y) hsub
    rw [Finset.sum_pair (Ne.symm hw)] at h2
    have hsum : s.sum (fun _ e ↦ e) = ∑ y ∈ s.support, s y := rfl
    omega

private theorem eq_top4V_of_wt4_r1n1 (v : Vertex 4) (h4 : Cube.weight v = 4) : v = top4V := by
  revert v h4; decide

private theorem not_w2_n0_disj_r1n1 (n₀ : Fin 4) (v : Vertex 4)
    (hv : ¬ (Cube.weight v = 2 ∧ v n₀ = false)) :
    Cube.weight v ≤ 1 ∨ v n₀ = true ∨ Cube.weight v = 3 ∨ v = top4V := by
  by_cases h2 : Cube.weight v = 2
  · refine Or.inr (Or.inl ?_)
    cases hvn : v n₀
    · exact absurd ⟨h2, hvn⟩ hv
    · rfl
  · have hle := Cube.CountingCompletion.weight_le v
    rcases show Cube.weight v ≤ 1 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 by omega with h1 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (eq_top4V_of_wt4_r1n1 v h4)))

/-- **Kernel-checked:** In `FlatPropBotPoleVanishRevN1`, `n₀ = 1` and `globalMinOrderBT hR = 1` is
impossible! -/
theorem false_of_revN1_n0_one_r1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (htopAB : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 1) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ 1 → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr1 : globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1 = 1) :
    False := by
  classical
  set R := complementPoly Q
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMA := hR.multiAffine
  have hαR := allDegAlpha_rev_ne_r1n1 hα
  have hΔR := allDegDisc_rev_r1n1 hΔ
  obtain ⟨Dp, hDp0, hDp⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hR
  have hprod0 : splitRegPoly R * rename Fin.succ Dp ≠ 0 :=
    mul_ne_zero hregR fun h0 ↦
      hDp0 (MvPolynomial.rename_injective _ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → K, MvPolynomial.eval x (splitRegPoly R * rename Fin.succ Dp) ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hprod0 (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
  rw [map_mul] at hx
  have hsr := (eval_splitRegPoly_ne_zero_iff R x).mp (left_ne_zero_of_mul hx)
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  have hDpx : MvPolynomial.eval (midTriple x) Dp ≠ 0 := by
    have := right_ne_zero_of_mul hx
    rwa [eval_rename, hmid] at this
  have hH1 := hDp _ hDpx
  rw [hr1] at hH1
  set m := midTriple x
  set a : K := MvPolynomial.eval (midProf m) (pderiv _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 (botTopDisc R))
  set b : K := MvPolynomial.eval (midProf m) (pderiv _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 (botTopDisc R))
  have hsum := homogPartBT_one_botTopDisc_w2_zeroSum_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1
    htopAB hregR hn₀ hother m
  rw [w2_n0_one_filter] at hsum
  simp only [Finset.sum_insert (by decide : _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 ∉ ({_p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1, _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1} : Finset (Vertex 4))),
    Finset.sum_pair (by decide : _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 ≠ _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1)] at hsum
  have hv23_eq : MvPolynomial.eval (midProf m) (pderiv _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 (botTopDisc R)) = -(a + b) := by
    linear_combination hsum
  have hgrad : ∀ v, v ≠ top4V → MvPolynomial.eval (midProf m) (pderiv v (botTopDisc R)) =
      if v = _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1 then a else if v = _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1 then b else if v = _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1 then -(a + b) else 0 := by
    intro v _
    split_ifs with h1 h2 h3
    · rw [h1]
    · rw [h2]
    · rw [h3]; exact hv23_eq
    · refine pderiv_botTopDisc_midProf_eq_zero_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1
        htopAB hregR hn₀ hother m v (not_w2_n0_disj_r1n1 1 v fun hv ↦ ?_)
      have hmem : v ∈ ({_p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v02_n1, _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v03_n1, _p_GlobalO1Branch2W2_World2S2FlatBotRevN1R1N1_v23_n1} : Finset (Vertex 4)) := by
        rw [← w2_n0_one_filter]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl
  have hab_nz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hcon; push Not at hcon
    obtain ⟨ha0, hb0⟩ := hcon
    apply hH1
    ext s
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_homogPartBT]
    split_ifs with hs1
    · obtain ⟨v, rfl⟩ := eq_single_of_sum_eq_one_r1n1 hs1
      rw [coeff_single_shiftPolyBT]
      by_cases hvt : v = top4V
      · subst hvt
        exact pderiv_botTopDisc_midProf_eq_zero_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1
          htopAB hregR hn₀ hother m top4V (Or.inr (Or.inr (Or.inr rfl)))
      · rw [hgrad v hvt, ha0, hb0]
        split_ifs <;> simp
    · rfl
  have hAY : MvPolynomial.eval (oneStepProfY R x 0) (pderiv top4V R) ≠ 0 := by
    have h1 := hsr.2.2.2
    have heq : MvPolynomial.eval (oneStepProfY R x 0) (pderiv top4V R) =
        MvPolynomial.eval (shift4Val R x) (allDegA R) := by
      unfold oneStepProfY
      rw [eval_pderiv_top4V_layer_allDeg hMA]
      refine congrArg (fun f ↦ MvPolynomial.eval f (allDegA R)) (funext fun i ↦ ?_)
      fin_cases i <;> rfl
    rw [heq]
    exact h1
  have hdef0 := defY_eq_zero_of_n1_shape hMA hR.consistent hΔR hsr.1 hAY a b hab_nz hgrad
  exact botTopDisc_ne_zero hR (botTopDisc_eq_zero_of_defY hMA _ 1 hAY hdef0)

/-- **Kernel-checked:** In `FlatPropBotPoleVanishRevN1`, `n₀ = 2` and `globalMinOrderBT hR = 1` is
impossible (by `revDirPoly` transport to `n₀ = 1, r = 1`). -/
theorem false_of_revN1_n0_two_r1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (htopAB : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 2) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ 2 → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr1 : globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1 = 1) :
    False := by
  have hQ' : IsBHCCPoly (revDirPoly Q) := isBHCCPoly_revDirPoly hQ
  have hα' : allDegAlpha (revDirPoly Q) ≠ 0 := by rwa [allDegAlpha_revDirPoly]
  have hΔ' : allDegDisc (revDirPoly Q) = 0 := by rw [allDegDisc_revDirPoly, hΔ]
  have hW0' : wronskian0 (revDirPoly Q) = 0 := by rw [wronskian0_revDirPoly, hW0]
  have hW0R' : wronskian0 (complementPoly (revDirPoly Q)) = 0 := by
    rw [wronskian0_complementPoly_revDirPoly, hW0R]
  have hα1' : clearedAlpha1 (revDirPoly Q) = 0 := by rw [clearedAlpha1_revDirPoly, hα1]
  have hA1' : clearedA1 (revDirPoly Q) = 0 := by rw [clearedA1_revDirPoly, hA1]
  have hB1' : clearedB1 (revDirPoly Q) = 0 := by rw [clearedB1_revDirPoly, hB1]
  have hrev_lag (n : Fin 4) : revVertex (lagW3 n) = lagW3 n.rev := by revert n; decide
  have htopAB' : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (revDirPoly Q) x₀ x₁ x₂ →
      topA (revDirPoly Q) x₀ x₁ x₂ = 0 ∧ topB (revDirPoly Q) x₀ x₁ x₂ = 0 := by
    intro x₀ x₁ x₂ hg
    rw [genericPoleTriple_revDirPoly_iff] at hg
    simp only [topA_revDirPoly, topB_revDirPoly, (htopAB x₀ x₁ x₂ hg).1, (htopAB x₀ x₁ x₂ hg).2,
      map_zero, and_self]
  have hregR' : splitRegPoly (complementPoly (revDirPoly Q)) ≠ 0 := by
    rw [complementPoly_revDirPoly, splitRegPoly_revDirPoly]; exact hregR
  have hn₀' : clearedGradY (complementPoly (revDirPoly Q)) (lagW3 1) ≠ 0 := by
    rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, hrev_lag]
    exact hn₀
  have hother' : ∀ n : Fin 4, n ≠ 1 → clearedGradY (complementPoly (revDirPoly Q)) (lagW3 n) = 0 := by
    intro n hn
    rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, hrev_lag]
    refine hother n.rev fun heq ↦ hn ?_
    have := congrArg Fin.rev heq
    simpa using this
  have hr1' : globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1 = 1 := by
    have hR_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
    have hR'_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1
    have heq : complementPoly (revDirPoly Q) = revDirPoly (complementPoly Q) :=
      complementPoly_revDirPoly Q
    have hgm : globalMinOrderBT hR'_cand = globalMinOrderBT (allDegCandidate_revDirPoly hR_cand) :=
      globalMinOrderBT_congr heq hR'_cand (allDegCandidate_revDirPoly hR_cand)
    rw [hgm, globalMinOrderBT_revDirPoly hR_cand, hr1]
  exact false_of_revN1_n0_one_r1 hQ' hα' hΔ' hW0' hW0R' hα1' hA1' hB1' htopAB'
    hregR' hn₀' hother' hr1'

/-- **GRAND FINALE FOR `r = 1` IN `FlatPropBotPoleVanishRevN1`:**
for EVERY `n₀ : Fin 4`, `2 ≤ globalMinOrderBT hR`! -/
theorem two_le_globalMinOrderBT_of_revN1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (htopAB : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1 := by
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hr_pos : 1 ≤ globalMinOrderBT hR :=
    globalMinOrderBT_pos hR (allDegAlpha_rev_ne_r1n1 hα) (allDegDisc_rev_r1n1 hΔ)
  by_contra hlt
  have hr1 : globalMinOrderBT hR = 1 := by omega
  fin_cases n₀
  · exact false_of_revN1_n0_zero_r1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1 htopAB hregR hn₀ hother hr1
  · exact false_of_revN1_n0_one_r1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1 htopAB hregR hn₀ hother hr1
  · exact false_of_revN1_n0_two_r1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1 htopAB hregR hn₀ hother hr1
  · exact false_of_revN1_n0_three_r1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1 htopAB hregR hn₀ hother hr1

/-- **Unconditional Pole-Gradient Vanishing in `FlatPropBotPoleVanishRevN1`:**
for EVERY `n₀ : Fin 4` and EVERY `x` with `eval (midTriple x) (allDegAlpha (REV Q)) ≠ 0`,
`eval (poleW0 (REV Q) x) (pderiv v (REV Q)) = 0` for ALL `v : Vertex 4`! -/
theorem eval_poleW0_pderiv_eq_zero_of_revN1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (htopAB : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    {x : Fin 4 → K} (hαR_x : MvPolynomial.eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (v : Vertex 4) :
    MvPolynomial.eval (poleW0 (complementPoly Q) x) (pderiv v (complementPoly Q)) = 0 :=
  eval_poleW0_pderiv_eq_zero_of_revN1_r2 hQ hΔ
    (two_le_globalMinOrderBT_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1 htopAB hregR hn₀ hother)
    hαR_x v

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
