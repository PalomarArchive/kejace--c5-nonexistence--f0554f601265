module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VPairs
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorRev
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VSinglePoleLine
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepRank2AllDeg

/-!
# World II, S2, case (T): direct `k = 1` `P_{v₂}` engine and equal-`t` classification (`World2S2VDirectK1`)

Provides the pure-kernel `k = 1` first-order exclusion engine for `HypWorldIIS2FifthTopPoleLine`:

1. **Elementary linear-form duality & finite-union avoidance** (`linear_form_mem_span_of_ker_le`,
   `exists_ker_and_ne_zero`) over any `[Infinite K]`.
2. **Direct `k = 1` fiber identity & single-edge kill** (`fibre_firstOrder_of_profile`,
   `tGrad_eq_zero_of_single_edge`, `tGrad_eq_zero_of_col_zero`): derives
   `eval (upLim Q x ζ j) (pderiv v₂ (topAt c Q)) = 0` directly from a single pair `(j, l)` and a
   single direction `ρ` avoiding `{j, l}` matching `col(Fin.insertNth j true v₂)` (no connected
   graph, no `W₁ = 0`, no `topAt c Q = 0`, no `k ≥ 2`).
3. **Exact weight-3 regularity `AWeight3Reg` and closed-form equal-`t` `hfib` structure theorem**
   (`AWeight3Reg`, `aWeight3Reg_of_supp`, `exists_eta_of_aWeight3Reg`, `equal_t_hfib_structure`):
   characterizes the exact weight-3 constraint kernel `d_p a_{q-1} + d_q a_p = 0, ∑ d = 0` and
   solves the equal-`t` first-order fiber system in closed form (`h_{ij} = κ a_r a_s`,
   `κ a_k δ_k = 0`, `h (singV m) = κ a_k (G_{km} + t D_{km})`).
4. **Polynomial-product contradiction engine** (`pG2Poly`, `aDiffPoly`,
   `false_of_cofinite_pointwise_kill`): reduces `False` to finding, at each generic pole point
   `(x₀, x₁, x₂, x₃)` with `g₂ ≠ 0`, co-finitely many `ζ` killing either an active `pG2Poly Q v₂`
   or an active `aDiffPoly Q r₁ r₂`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. Elementary linear-form duality and finite-union avoidance -/

/-- If a linear functional `L` vanishes on the joint kernel of finitely many linear functionals
`{C m | m ∈ S}`, then `L` is a `K`-linear combination of `{C m | m ∈ S}`. -/
theorem linear_form_mem_span_of_ker_le {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (C : ι → V →ₗ[K] K) (L : V →ₗ[K] K)
    (hker : ∀ v : V, (∀ m ∈ S, C m v = 0) → L v = 0) :
    ∃ c : ι → K, (∀ m, m ∉ S → c m = 0) ∧ ∀ v : V, L v = ∑ m ∈ S, c m * C m v := by
  classical
  induction S using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun v ↦ ?_⟩
    simp [hker v (fun _ hm ↦ absurd hm (Finset.notMem_empty _))]
  | @insert m₀ S hm₀ ih =>
    by_cases hC0 : ∀ v : V, (∀ m ∈ S, C m v = 0) → C m₀ v = 0
    · obtain ⟨c, hc0, hceq⟩ := ih L (fun v hv ↦ hker v (fun m hm ↦ by
        rcases Finset.mem_insert.mp hm with rfl | hmem
        · exact hC0 v hv
        · exact hv m hmem))
      refine ⟨c, fun m hm ↦ hc0 m (fun h ↦ hm (Finset.mem_insert_of_mem h)), fun v ↦ ?_⟩
      rw [Finset.sum_insert hm₀, hc0 m₀ hm₀, zero_mul, zero_add, hceq v]
    · push Not at hC0
      obtain ⟨v₀, hv₀S, hv₀ne⟩ := hC0
      set a : K := L v₀ / C m₀ v₀ with hadef
      set L' : V →ₗ[K] K := L - a • C m₀ with hL'def
      have hker' : ∀ v : V, (∀ m ∈ S, C m v = 0) → L' v = 0 := by
        intro v hv
        set w : V := v - (C m₀ v / C m₀ v₀) • v₀
        have hw : L w = 0 := hker w fun m hm ↦ by
          rcases Finset.mem_insert.mp hm with rfl | hmem
          · simp only [w, map_sub, map_smul, smul_eq_mul]
            field_simp [hv₀ne]; ring
          · simp only [w, map_sub, map_smul, smul_eq_mul, hv m hmem, hv₀S m hmem, mul_zero,
              sub_zero]
        simp only [w, map_sub, map_smul, smul_eq_mul] at hw
        simp only [hL'def, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hadef]
        have hmul : (L v₀ / C m₀ v₀) * C m₀ v = (C m₀ v / C m₀ v₀) * L v₀ := by
          field_simp [hv₀ne]
        rw [hmul]
        exact hw
      obtain ⟨c, hc0, hceq⟩ := ih L' hker'
      refine ⟨Function.update c m₀ a, fun m hm ↦ ?_, fun v ↦ ?_⟩
      · have hne : m ≠ m₀ := fun h ↦ hm (by rw [h]; exact Finset.mem_insert_self _ _)
        rw [Function.update_of_ne hne]
        exact hc0 m (fun h ↦ hm (Finset.mem_insert_of_mem h))
      · rw [Finset.sum_insert hm₀, Function.update_self]
        have hsum : ∑ m ∈ S, Function.update c m₀ a m * C m v = ∑ m ∈ S, c m * C m v := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Function.update_of_ne (fun h ↦ hm₀ (by rw [← h]; exact hm))]
        rw [hsum, ← hceq v]
        simp only [hL'def, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        ring

/-- Over an infinite field `K`, if none of finitely many linear functionals `{L i | i ∈ T}` lies
in the span of `{C m | m ∈ S}`, then there is a vector in `⋂_{m ∈ S} ker(C m)` on which every
`L i` (`i ∈ T`) is nonzero. -/
theorem exists_ker_and_ne_zero [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (C : ι → V →ₗ[K] K) (L : κ → V →ₗ[K] K)
    (hnot : ∀ i ∈ T, ¬ ∃ c : ι → K, (∀ m, m ∉ S → c m = 0) ∧ ∀ v : V, L i v = ∑ m ∈ S, c m * C m v) :
    ∃ η : V, (∀ m ∈ S, C m η = 0) ∧ (∀ i ∈ T, L i η ≠ 0) := by
  classical
  have hone : ∀ i ∈ T, ∃ v : V, (∀ m ∈ S, C m v = 0) ∧ L i v ≠ 0 := by
    intro i hi
    by_contra hall
    push Not at hall
    exact hnot i hi (linear_form_mem_span_of_ker_le S C (L i) hall)
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun m _ ↦ map_zero _, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | @insert i₀ T hi₀ ih =>
    obtain ⟨η₁, hη₁C, hη₁L⟩ := ih (fun i hi ↦ hnot i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hone i (Finset.mem_insert_of_mem hi))
    obtain ⟨v₀, hv₀C, hv₀L⟩ := hone i₀ (Finset.mem_insert_self _ _)
    set bad : Finset K :=
      insert (-L i₀ η₁ / L i₀ v₀) (T.image fun i ↦ -L i η₁ / L i v₀)
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad
    refine ⟨η₁ + s • v₀, fun m hm ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul, hη₁C m hm, hv₀C m hm, mul_zero, add_zero]
    · simp only [map_add, map_smul, smul_eq_mul]
      rcases Finset.mem_insert.mp hi with rfl | hmem
      · intro h0
        apply hs
        refine Finset.mem_insert.mpr (Or.inl ?_)
        rw [eq_div_iff hv₀L]; linear_combination h0
      · intro h0
        by_cases hv : L i v₀ = 0
        · rw [hv, mul_zero, add_zero] at h0
          exact hη₁L i hmem h0
        · apply hs
          refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, hmem, ?_⟩))
          rw [div_eq_iff hv]; linear_combination -h0

/-! ### 2. Direct `k = 1` fiber identity and single-edge kill -/

/-- `poleN` as a `K`-linear functional on `Vertex 5 → K`. -/
def poleNLin (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) :
    (Vertex 5 → K) →ₗ[K] K where
  toFun η := poleN Q x η m
  map_add' η Δ := by
    have h := poleN_lin Q x η Δ 1 m
    change poleN Q x (fun S ↦ η S + Δ S) m = poleN Q x η m + poleN Q x Δ m
    simpa only [one_mul] using h
  map_smul' s η := by
    have h := poleN_lin Q x (fun _ ↦ 0) η s m
    have h0 : poleN Q x (fun _ ↦ 0) m = 0 := by simp [poleN, lowEta]
    change poleN Q x (fun S ↦ s * η S) m = s * poleN Q x η m
    simpa only [h0, zero_add] using h

/-- `poleM` as a `K`-linear functional on `Vertex 5 → K`. -/
def poleMLin (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) :
    (Vertex 5 → K) →ₗ[K] K where
  toFun η := poleM Q x η m
  map_add' η Δ := by
    have h := poleM_lin Q x η Δ 1 m
    change poleM Q x (fun S ↦ η S + Δ S) m = poleM Q x η m + poleM Q x Δ m
    simpa only [one_mul] using h
  map_smul' s η := by
    have h := poleM_lin Q x (fun _ ↦ 0) η s m
    have h0 : poleM Q x (fun _ ↦ 0) m = 0 := by simp [poleM, lowEta]
    change poleM Q x (fun S ↦ s * η S) m = s * poleM Q x η m
    simpa only [h0, zero_add] using h

/-- The constraint form `Δ ↦ poleM Q x Δ m + ζ * poleN Q x Δ m` as a `K`-linear functional. -/
def poleConsLin (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ : K) (m : Fin 5) :
    (Vertex 5 → K) →ₗ[K] K :=
  poleMLin Q x m + ζ • poleNLin Q x m

@[simp] theorem poleConsLin_apply (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ : K)
    (m : Fin 5) (Δ : Vertex 5 → K) :
    poleConsLin Q x ζ m Δ = poleM Q x Δ m + ζ * poleN Q x Δ m := rfl

/-- Evaluating a constraint form on a single basis direction `Pi.single S 1` yields `poleCoefV5`. -/
theorem poleCons_single (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ : K)
    (m : Fin 5) (S : Vertex 5) :
    poleM Q x (Pi.single S (1 : K)) m + ζ * poleN Q x (Pi.single S (1 : K)) m =
      poleCoefV5 Q x ζ m S := by
  have h := poleCons_lowPlusDir Q x ζ 0 (fun _ ↦ 0) S 1 m
  have heq : lowPlusDir (0 : K) (fun _ ↦ 0) S 1 = Pi.single S (1 : K) := by
    funext V
    unfold lowPlusDir lowDir
    by_cases hV : V = S
    · subst hV; simp
    · simp [hV, Pi.single_eq_of_ne hV]
  rw [heq] at h
  simp only [mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_one] at h
  exact h

/-- Direct `k = 1` fiber identity from collapsed-profile vanishing (no `hreg` hypothesis needed). -/
theorem fibre_firstOrder_of_profile [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0) (c : K)
    (hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0) :
    (∀ (k : Fin 5) (v : Vertex 4), Cube.weight v ≠ 1 → Cube.weight v ≠ 2 →
      tGrad Q x η c k v = 0) ∧
    (∀ Δ' : Vertex 5 → K, (∀ m, poleM Q x Δ' m + poleLim Q x η m * poleN Q x Δ' m = 0) →
      ∀ k l : Fin 5,
        (∑ v, tGrad Q x η c k v * upVel Δ' k v) * tSlope Q x η l =
          (∑ v, tGrad Q x η c l v * upVel Δ' l v) * tSlope Q x η k) := by
  have hU1 : ∀ (k : Fin 5) (v : Vertex 4), Cube.weight v = 1 →
      upLim Q x (poleLim Q x η) k v = x 2 := fun k v h ↦ upLim_weight_one Q x _ k v h
  have hU2 : ∀ (k : Fin 5) (v : Vertex 4), Cube.weight v = 2 →
      upLim Q x (poleLim Q x η) k v = x 3 := fun k v h ↦ upLim_weight_two Q x _ k v h
  have hgrad : ∀ (k : Fin 5) (v : Vertex 4), Cube.weight v ≠ 1 → Cube.weight v ≠ 2 →
      tGrad Q x η c k v = 0 := by
    intro k v h1 h2
    have hupd : ∀ t : K,
        eval (Function.update (upLim Q x (poleLim Q x η) k) v t) (topAt c Q) = 0 := by
      intro t
      refine hprof _ (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      · rw [Function.update_of_ne (fun h : w = v ↦ h1 (by rw [← h]; exact hw)), hU1 k w hw]
      · rw [Function.update_of_ne (fun h : w = v ↦ h2 (by rw [← h]; exact hw)), hU2 k w hw]
    have h := eval_update_of_degreeOf_le_one (degreeOf_topAt_le hMA c v)
      (upLim Q x (poleLim Q x η) k) 1
    rw [hupd 1, hupd 0, one_mul, add_zero] at h
    exact h.symm
  refine ⟨hgrad, fun Δ' hΔ k l ↦ ?_⟩
  exact fibre_firstOrder_cross hMA hcross x hA0 hB0 η hN c
    (fun j ↦ hprof _ (hU1 j) (hU2 j))
    (fun j v hv ↦ hgrad j v (by omega) (by omega))
    Δ' hΔ k l

private theorem wt_ins_true_dk1 (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

private theorem ins_true_inj_dk1 (k : Fin 5) :
    Function.Injective (fun v : Vertex 4 ↦ (Fin.insertNth k true v : Vertex 5)) := by
  intro v w h
  funext i
  have := congrFun h (k.succAbove i)
  simpa only [Fin.insertNth_apply_succAbove] using this

/-- **Single-edge `k = 1` kill:** if a single direction `ρ` avoiding all pair/triple coordinates
through `j` or `l` matches `Pi.single (Fin.insertNth j true v₂) 1` on the five constraint forms
at `ζ = poleLim Q x η`, and `tSlope Q x η l ≠ 0`, then `tGrad Q x η c j v₂ = 0`. -/
theorem tGrad_eq_zero_of_single_edge [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0) (c : K)
    (hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (j l : Fin 5) (hlS : (Fin.insertNth j true v₂ : Vertex 5) l = false)
    (hAl : tSlope Q x η l ≠ 0)
    (ρ : Vertex 5 → K)
    (hρ : ∀ S : Vertex 5, 2 ≤ Cube.weight S → (S j = true ∨ S l = true) → ρ S = 0)
    (hρc : ∀ m : Fin 5, poleM Q x ρ m + poleLim Q x η m * poleN Q x ρ m =
      poleCoefV5 Q x (poleLim Q x η m) m (Fin.insertNth j true v₂)) :
    tGrad Q x η c j v₂ = 0 := by
  classical
  obtain ⟨hgrad0, hfib⟩ := fibre_firstOrder_of_profile hMA hcross x hA0 hB0 η hN c hprof
  set S₀ : Vertex 5 := Fin.insertNth j true v₂ with hS₀def
  set Δ' : Vertex 5 → K := fun S ↦ (Pi.single S₀ (1 : K) : Vertex 5 → K) S + (-1) * ρ S with hΔ'def
  have hker : ∀ m : Fin 5, poleM Q x Δ' m + poleLim Q x η m * poleN Q x Δ' m = 0 := by
    intro m
    rw [hΔ'def, poleM_lin, poleN_lin]
    have hs := poleCons_single Q x (poleLim Q x η m) m S₀
    have hr := hρc m
    linear_combination hs - hr
  have h := hfib Δ' hker j l
  have hsum_j : ∑ v, tGrad Q x η c j v * upVel Δ' j v = tGrad Q x η c j v₂ := by
    rw [Finset.sum_eq_single v₂]
    · have hlt : Cube.weight (Fin.insertNth j true v₂ : Vertex 5) < 4 := by
        rw [wt_ins_true_dk1, hv₂]; omega
      have hρ0 : ρ S₀ = 0 := hρ S₀ (by rw [hS₀def, wt_ins_true_dk1, hv₂]; omega)
        (Or.inl (by rw [hS₀def]; simp))
      unfold upVel
      rw [if_pos hlt, hΔ'def, ← hS₀def]
      dsimp only
      rw [Pi.single_eq_same, hρ0]
      ring
    · intro v _ hne
      by_cases hw : Cube.weight v = 1 ∨ Cube.weight v = 2
      · have hge2 : 2 ≤ Cube.weight (Fin.insertNth j true v : Vertex 5) := by
          rw [wt_ins_true_dk1]; omega
        have hρ0 : ρ (Fin.insertNth j true v) = 0 := hρ _ hge2 (Or.inl (by simp))
        have hSne : (Fin.insertNth j true v : Vertex 5) ≠ S₀ := fun heq ↦
          hne (ins_true_inj_dk1 j heq)
        unfold upVel
        split_ifs
        · rw [hΔ'def]; dsimp only; rw [Pi.single_eq_of_ne hSne, hρ0]; ring
        · ring
      · push Not at hw
        rw [hgrad0 j v hw.1 hw.2, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum_l : ∑ v, tGrad Q x η c l v * upVel Δ' l v = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hw : Cube.weight v = 1 ∨ Cube.weight v = 2
    · have hge2 : 2 ≤ Cube.weight (Fin.insertNth l true v : Vertex 5) := by
        rw [wt_ins_true_dk1]; omega
      have hρ0 : ρ (Fin.insertNth l true v) = 0 := hρ _ hge2 (Or.inr (by simp))
      have hSne : (Fin.insertNth l true v : Vertex 5) ≠ S₀ := by
        intro heq
        have h1 : (Fin.insertNth l true v : Vertex 5) l = true := by simp
        rw [heq, hlS] at h1
        exact Bool.noConfusion h1
      unfold upVel
      split_ifs
      · rw [hΔ'def]; dsimp only; rw [Pi.single_eq_of_ne hSne, hρ0]; ring
      · ring
    · push Not at hw
      rw [hgrad0 l v hw.1 hw.2, zero_mul]
  rw [hsum_j, hsum_l, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hAl

/-- Special `ρ = 0` case of `tGrad_eq_zero_of_single_edge`: when `col(Fin.insertNth j true v₂) = 0`,
no rank condition is needed at all. -/
theorem tGrad_eq_zero_of_col_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0) (c : K)
    (hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (j l : Fin 5) (hlS : (Fin.insertNth j true v₂ : Vertex 5) l = false)
    (hAl : tSlope Q x η l ≠ 0)
    (hcol0 : ∀ m : Fin 5, poleCoefV5 Q x (poleLim Q x η m) m (Fin.insertNth j true v₂) = 0) :
    tGrad Q x η c j v₂ = 0 :=
  tGrad_eq_zero_of_single_edge hMA hcross x hA0 hB0 η hN c hprof v₂ hv₂ j l hlS hAl
    (fun _ ↦ 0) (fun _ _ _ ↦ rfl) (fun m ↦ by
      rw [hcol0 m]; simp [poleM, poleN, lowEta])

/-! ### 3. Weight-3 regularity `AWeight3Reg` and closed-form equal-`t` `hfib` structure -/

/-- A weight-3 gradient vector `a : Fin 4 → K` is *weight-3 regular* if the homogeneous system
`∑ d = 0` and `d_p a_{q-1} + d_q a_p = 0` (`0 ≤ p < q ≤ 4`) has only the trivial solution `d = 0`. -/
def AWeight3Reg (a : Fin 4 → K) : Prop :=
  ∀ d : Fin 5 → K,
    d 0 + d 1 + d 2 + d 3 + d 4 = 0 →
    d 0 * a 0 + d 1 * a 0 = 0 →
    d 0 * a 1 + d 2 * a 0 = 0 →
    d 0 * a 2 + d 3 * a 0 = 0 →
    d 0 * a 3 + d 4 * a 0 = 0 →
    d 1 * a 1 + d 2 * a 1 = 0 →
    d 1 * a 2 + d 3 * a 1 = 0 →
    d 1 * a 3 + d 4 * a 1 = 0 →
    d 2 * a 2 + d 3 * a 2 = 0 →
    d 2 * a 3 + d 4 * a 2 = 0 →
    d 3 * a 3 + d 4 * a 3 = 0 →
    ∀ m : Fin 5, d m = 0

/-- Complete classification of `AWeight3Reg a`: holds for EVERY `a : Fin 4 → K` with at least
two nonzero entries EXCEPT the two alternating triples `a = (u, -u, u, 0)` and
`a = (0, u, -u, u)`. -/
theorem aWeight3Reg_of_two_nz {a : Fin 4 → K}
    (htwo : ∃ r₁ r₂ : Fin 4, r₁ ≠ r₂ ∧ a r₁ ≠ 0 ∧ a r₂ ≠ 0)
    (hnot1 : ¬ (a 3 = 0 ∧ a 0 ≠ 0 ∧ a 1 = -a 0 ∧ a 2 = a 0))
    (hnot2 : ¬ (a 0 = 0 ∧ a 1 ≠ 0 ∧ a 2 = -a 1 ∧ a 3 = a 1)) :
    AWeight3Reg a := by
  intro d hsum h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have finish (h0 : d 0 = 0) (h1 : d 1 = 0) (h2 : d 2 = 0) (h3 : d 3 = 0) (h4 : d 4 = 0) :
      ∀ m : Fin 5, d m = 0 := by
    intro m; fin_cases m <;> assumption
  by_cases ha0 : a 0 ≠ 0
  · have hd01 : d 1 = -d 0 := by
      have : a 0 * (d 0 + d 1) = 0 := by linear_combination h01
      have h := (mul_eq_zero.mp this).resolve_left ha0
      linear_combination h
    have hd2 : d 2 = -(a 1 / a 0) * d 0 := by
      have : a 0 * d 2 = -a 1 * d 0 := by linear_combination h02
      field_simp [ha0]; linear_combination this
    have hd3 : d 3 = -(a 2 / a 0) * d 0 := by
      have : a 0 * d 3 = -a 2 * d 0 := by linear_combination h03
      field_simp [ha0]; linear_combination this
    have hd4 : d 4 = -(a 3 / a 0) * d 0 := by
      have : a 0 * d 4 = -a 3 * d 0 := by linear_combination h04
      field_simp [ha0]; linear_combination this
    have hkill : d 0 = 0 → ∀ m : Fin 5, d m = 0 := by
      intro h0
      refine finish h0 ?_ ?_ ?_ ?_ <;> simp [hd01, hd2, hd3, hd4, h0]
    by_cases hd0 : d 0 = 0
    · exact hkill hd0
    · exfalso
      -- Substitute d 1..d 4 into hsum, h12, h13, h14, h23, h24, h34
      have hS : a 1 + a 2 + a 3 = 0 := by
        have h : (-(a 1 + a 2 + a 3) / a 0) * d 0 = 0 := by
          have := hsum
          rw [hd01, hd2, hd3, hd4] at this
          field_simp [ha0] at this ⊢
          linear_combination this
        have h' := (mul_eq_zero.mp h).resolve_right hd0
        exact neg_eq_zero.mp ((div_eq_zero_iff.mp h').resolve_right ha0)
      have h12' : a 1 * (a 0 + a 1) = 0 := by
        have h : (-a 1 * (a 0 + a 1) / a 0) * d 0 = 0 := by
          have := h12; rw [hd01, hd2] at this
          field_simp [ha0] at this ⊢; linear_combination this
        have h' := (mul_eq_zero.mp h).resolve_right hd0
        have h'' := (div_eq_zero_iff.mp h').resolve_right ha0
        linear_combination -h''
      have h13' : a 2 * (a 0 + a 1) = 0 := by
        have h : (-a 2 * (a 0 + a 1) / a 0) * d 0 = 0 := by
          have := h13; rw [hd01, hd3] at this
          field_simp [ha0] at this ⊢; linear_combination this
        have h' := (mul_eq_zero.mp h).resolve_right hd0
        have h'' := (div_eq_zero_iff.mp h').resolve_right ha0
        linear_combination -h''
      have h14' : a 3 * (a 0 + a 1) = 0 := by
        have h : (-a 3 * (a 0 + a 1) / a 0) * d 0 = 0 := by
          have := h14; rw [hd01, hd4] at this
          field_simp [ha0] at this ⊢; linear_combination this
        have h' := (mul_eq_zero.mp h).resolve_right hd0
        have h'' := (div_eq_zero_iff.mp h').resolve_right ha0
        linear_combination -h''
      have h23' : a 2 * (a 1 + a 2) = 0 := by
        have h : (-a 2 * (a 1 + a 2) / a 0) * d 0 = 0 := by
          have := h23; rw [hd2, hd3] at this
          field_simp [ha0] at this ⊢; linear_combination this
        have h' := (mul_eq_zero.mp h).resolve_right hd0
        have h'' := (div_eq_zero_iff.mp h').resolve_right ha0
        linear_combination -h''
      have h34' : a 3 * (a 2 + a 3) = 0 := by
        have h : (-a 3 * (a 2 + a 3) / a 0) * d 0 = 0 := by
          have := h34; rw [hd3, hd4] at this
          field_simp [ha0] at this ⊢; linear_combination this
        have h' := (mul_eq_zero.mp h).resolve_right hd0
        have h'' := (div_eq_zero_iff.mp h').resolve_right ha0
        linear_combination -h''
      have h24' : a 3 * a 1 + a 2 * a 3 = 0 := by
        have h : (-(a 3 * a 1 + a 2 * a 3) / a 0) * d 0 = 0 := by
          have := h24; rw [hd2, hd4] at this
          field_simp [ha0] at this ⊢; linear_combination this
        have h' := (mul_eq_zero.mp h).resolve_right hd0
        have h'' := (div_eq_zero_iff.mp h').resolve_right ha0
        linear_combination -h''
      -- Since |supp(a)| >= 2 and a 0 != 0, at least one of a 1, a 2, a 3 is nonzero
      have h123 : a 1 ≠ 0 ∨ a 2 ≠ 0 ∨ a 3 ≠ 0 := by
        obtain ⟨r₁, r₂, hne, hr₁, hr₂⟩ := htwo
        by_cases h1 : r₁ = 0
        · subst h1
          fin_cases r₂
          · exact absurd rfl hne
          · exact Or.inl hr₂
          · exact Or.inr (Or.inl hr₂)
          · exact Or.inr (Or.inr hr₂)
        · fin_cases r₁
          · exact absurd rfl h1
          · exact Or.inl hr₁
          · exact Or.inr (Or.inl hr₁)
          · exact Or.inr (Or.inr hr₁)
      have ha01 : a 0 + a 1 = 0 := by
        rcases h123 with h1 | h2 | h3
        · exact (mul_eq_zero.mp h12').resolve_left h1
        · exact (mul_eq_zero.mp h13').resolve_left h2
        · exact (mul_eq_zero.mp h14').resolve_left h3
      have ha1eq : a 1 = -a 0 := by linear_combination ha01
      have ha1ne : a 1 ≠ 0 := by rw [ha1eq]; exact neg_ne_zero.mpr ha0
      by_cases ha3 : a 3 = 0
      · have ha2eq : a 2 = a 0 := by linear_combination hS - ha3 - ha1eq
        exact hnot1 ⟨ha3, ha0, ha1eq, ha2eq⟩
      · have h12z : a 1 + a 2 = 0 := by
          have : a 3 * (a 1 + a 2) = 0 := by linear_combination h24'
          exact (mul_eq_zero.mp this).resolve_left ha3
        have : a 3 = 0 := by linear_combination hS - h12z
        exact ha3 this
  · push Not at ha0
    -- a 0 = 0; check a 1 != 0 vs a 1 = 0
    by_cases ha1 : a 1 ≠ 0
    · have hd0 : d 0 = 0 := by
        have : d 0 * a 1 = 0 := by rw [ha0, mul_zero, add_zero] at h02; exact h02
        exact (mul_eq_zero.mp this).resolve_right ha1
      have hd12 : d 2 = -d 1 := by
        have : a 1 * (d 1 + d 2) = 0 := by linear_combination h12
        have h := (mul_eq_zero.mp this).resolve_left ha1
        linear_combination h
      have hd3 : d 3 = -(a 2 / a 1) * d 1 := by
        have : a 1 * d 3 = -a 2 * d 1 := by linear_combination h13
        field_simp [ha1]; linear_combination this
      have hd4 : d 4 = -(a 3 / a 1) * d 1 := by
        have : a 1 * d 4 = -a 3 * d 1 := by linear_combination h14
        field_simp [ha1]; linear_combination this
      by_cases hd1 : d 1 = 0
      · refine finish hd0 hd1 ?_ ?_ ?_ <;> simp [hd12, hd3, hd4, hd1]
      · exfalso
        have hS : a 2 + a 3 = 0 := by
          have h : (-(a 2 + a 3) / a 1) * d 1 = 0 := by
            have := hsum; rw [hd0, hd12, hd3, hd4] at this
            field_simp [ha1] at this ⊢; linear_combination this
          have h' := (mul_eq_zero.mp h).resolve_right hd1
          exact neg_eq_zero.mp ((div_eq_zero_iff.mp h').resolve_right ha1)
        have h23' : a 2 * (a 1 + a 2) = 0 := by
          have h : (-a 2 * (a 1 + a 2) / a 1) * d 1 = 0 := by
            have := h23; rw [hd12, hd3] at this
            field_simp [ha1] at this ⊢; linear_combination this
          have h' := (mul_eq_zero.mp h).resolve_right hd1
          have h'' := (div_eq_zero_iff.mp h').resolve_right ha1
          linear_combination -h''
        have h24' : a 3 * (a 1 + a 2) = 0 := by
          have h : (-a 3 * (a 1 + a 2) / a 1) * d 1 = 0 := by
            have := h24; rw [hd12, hd4] at this
            field_simp [ha1] at this ⊢; linear_combination this
          have h' := (mul_eq_zero.mp h).resolve_right hd1
          have h'' := (div_eq_zero_iff.mp h').resolve_right ha1
          linear_combination -h''
        have h23nz : a 2 ≠ 0 ∨ a 3 ≠ 0 := by
          obtain ⟨r₁, r₂, hne, hr₁, hr₂⟩ := htwo
          fin_cases r₁ <;> fin_cases r₂ <;> simp_all
        have ha12 : a 1 + a 2 = 0 := by
          rcases h23nz with h2 | h3
          · exact (mul_eq_zero.mp h23').resolve_left h2
          · exact (mul_eq_zero.mp h24').resolve_left h3
        have ha2eq : a 2 = -a 1 := by linear_combination ha12
        have ha3eq : a 3 = a 1 := by linear_combination hS - ha2eq
        exact hnot2 ⟨ha0, ha1, ha2eq, ha3eq⟩
    · push Not at ha1
      -- a 0 = 0 and a 1 = 0, so a 2 != 0 and a 3 != 0
      have ha23 : a 2 ≠ 0 ∧ a 3 ≠ 0 := by
        obtain ⟨r₁, r₂, hne, hr₁, hr₂⟩ := htwo
        fin_cases r₁ <;> fin_cases r₂ <;> simp_all
      have hd0 : d 0 = 0 := by
        rw [ha0, mul_zero, add_zero] at h03
        exact (mul_eq_zero.mp h03).resolve_right ha23.1
      have hd1 : d 1 = 0 := by
        rw [ha1, mul_zero, add_zero] at h13
        exact (mul_eq_zero.mp h13).resolve_right ha23.1
      have hd23 : d 3 = -d 2 := by
        have : a 2 * (d 2 + d 3) = 0 := by linear_combination h23
        have h := (mul_eq_zero.mp this).resolve_left ha23.1
        linear_combination h
      have hd4 : d 4 = -(a 3 / a 2) * d 2 := by
        have : a 2 * d 4 = -a 3 * d 2 := by linear_combination h24
        field_simp [ha23.1]; linear_combination this
      have hd2 : d 2 = 0 := by
        have h : (-(a 3 / a 2)) * d 2 = 0 := by
          have := hsum; rw [hd0, hd1, hd23, hd4] at this
          field_simp [ha23.1] at this ⊢; linear_combination this
        refine (mul_eq_zero.mp h).resolve_left ?_
        exact neg_ne_zero.mpr (div_ne_zero ha23.2 ha23.1)
      refine finish hd0 hd1 hd2 ?_ ?_ <;> simp [hd23, hd4, hd2]

/-- The 5-cube weight-3 vertex missing `p` and `q` (`p ≠ q`). -/
def w3Miss (p q : Fin 5) : Vertex 5 := fun i ↦ decide (i ≠ p ∧ i ≠ q)

private theorem w3Miss_weight : ∀ p q : Fin 5, p < q → Cube.weight (w3Miss p q) = 3 := by decide

private theorem w3Miss_apply_lt : ∀ p q m : Fin 5, p < q →
    (w3Miss p q m = false ↔ m = p ∨ m = q) := by decide

/-- Evaluating `poleCoefV5` at `w3Miss p q` (`p < q`) when weight-3 `E` vanishes (`poleGradE = 0`). -/
theorem poleCoefV5_w3Miss_of_E3 {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f : K}
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (ζ : K) (p q m : Fin 5) (hpq : p < q) :
    poleCoefV5 Q x ζ m (w3Miss p q) =
      if m = p then (ζ - f) * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq)))
        (pderiv top4V Q))
      else if m = q then (ζ - f) * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq)))
        (pderiv top4V Q))
      else 0 := by
  have h1 : ∀ (p' q' : Fin 5) (h : p' < q'),
      Fin.removeNth p' (w3Miss p' q') = lagW3 (q'.pred (Fin.ne_zero_of_lt h)) := by decide
  have h2 : ∀ (p' q' : Fin 5) (h : p' < q'),
      Fin.removeNth q' (w3Miss p' q') = lagW3 (p'.castPred (Fin.ne_last_of_lt h)) := by decide
  have hlt : Cube.weight (w3Miss p q) < 4 := by rw [w3Miss_weight p q hpq]; omega
  unfold poleCoefV5
  by_cases hmp : m = p
  · subst hmp
    have hf : w3Miss m q m = false := (w3Miss_apply_lt m q m hpq).mpr (Or.inl rfl)
    rw [if_pos ⟨hf, hlt⟩, if_pos rfl, h1 m q hpq]
    unfold poleCoef; rw [hE3]; ring
  · by_cases hmq : m = q
    · subst hmq
      have hf : w3Miss p m m = false := (w3Miss_apply_lt p m m hpq).mpr (Or.inr rfl)
      rw [if_pos ⟨hf, hlt⟩, if_neg hmp, if_pos rfl, h2 p m hpq]
      unfold poleCoef; rw [hE3]; ring
    · have ht : w3Miss p q m = true := by
        cases h : w3Miss p q m
        · exfalso; rcases (w3Miss_apply_lt p q m hpq).mp h with rfl | rfl
          · exact hmp rfl
          · exact hmq rfl
        · rfl
      rw [if_neg (by simp [ht]), if_neg hmp, if_neg hmq]

private theorem rem_all_false_dk1 :
    ∀ m : Fin 5, Fin.removeNth m (fun _ : Fin 5 ↦ false) = bot4V := by decide

private theorem wt_ins_false_dk1 :
    ∀ (m : Fin 5) (v : Vertex 4), Cube.weight (Fin.insertNth m false v) = Cube.weight v := by decide

/-- **Unconditional 5-of-5 `exists_eta` under `AWeight3Reg a`:** for ANY target tuple `ζ : Fin 5 → K`
with `∀ m, ζ m ≠ f`, if `a` is weight-3 regular and `g₂ ≠ 0`, then there exists `η : Vertex 5 → K`
with `∀ m, poleN Q x η m ≠ 0` and `∀ m, poleLim Q x η m = ζ m`! -/
theorem exists_eta_of_aWeight3Reg [Infinite K] {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {f : K} (ζ : Fin 5 → K) (hζf : ∀ m : Fin 5, ζ m ≠ f)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (hreg : AWeight3Reg (fun r ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q))))
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (hg : eval (poleZ x) (pderiv v₂ (killVarBT top4V Q)) +
      f * eval (poleZ x) (pderiv v₂ (pderiv top4V Q)) ≠ 0) :
    ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧
      (∀ m : Fin 5, poleLim Q x η m = ζ m) := by
  classical
  set C : Fin 5 → (Vertex 5 → K) →ₗ[K] K := fun m ↦ poleConsLin Q x (ζ m) m
  set L : Fin 5 → (Vertex 5 → K) →ₗ[K] K := fun m ↦ poleNLin Q x m
  have hnot : ∀ m₀ ∈ (Finset.univ : Finset (Fin 5)),
      ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ (Finset.univ : Finset (Fin 5)) → c m = 0) ∧
        ∀ v, L m₀ v = ∑ m ∈ (Finset.univ : Finset (Fin 5)), c m * C m v := by
    intro m₀ _ ⟨c, _, hc⟩
    set d : Fin 5 → K := fun m ↦ c m * (ζ m - f) - if m = m₀ then 1 else 0 with hddef
    have hbot : d 0 + d 1 + d 2 + d 3 + d 4 = 0 := by
      have h := hc (Pi.single (fun _ ↦ false) (1 : K))
      have hL : L m₀ (Pi.single (fun _ ↦ false) (1 : K)) =
          eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
        have h0 := poleCons_single Q x 0 m₀ (fun _ ↦ false)
        have h1 := poleCons_single Q x 1 m₀ (fun _ ↦ false)
        have hN : poleN Q x (Pi.single (fun _ ↦ false) (1 : K)) m₀ =
            poleCoefV5 Q x 1 m₀ (fun _ ↦ false) - poleCoefV5 Q x 0 m₀ (fun _ ↦ false) := by
          linear_combination h1 - h0
        have hrem : Fin.removeNth m₀ (fun _ : Fin 5 ↦ false) = bot4V := rem_all_false_dk1 m₀
        have hlt : Cube.weight (fun _ : Fin 5 ↦ false) < 4 := by decide
        change poleN Q x (Pi.single (fun _ ↦ false) (1 : K)) m₀ = _
        rw [hN]; unfold poleCoefV5; simp [hlt, hrem, poleCoef]
      have hC : ∀ m : Fin 5, C m (Pi.single (fun _ ↦ false) (1 : K)) =
          (ζ m - f) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
        intro m
        change poleM Q x (Pi.single (fun _ ↦ false) (1 : K)) m +
          ζ m * poleN Q x (Pi.single (fun _ ↦ false) (1 : K)) m = _
        rw [poleCons_single]
        have hrem : Fin.removeNth m (fun _ : Fin 5 ↦ false) = bot4V := rem_all_false_dk1 m
        have hlt : Cube.weight (fun _ : Fin 5 ↦ false) < 4 := by decide
        unfold poleCoefV5; rw [if_pos ⟨rfl, hlt⟩, hrem, poleCoef_bot_eq hEb]
      rw [hL] at h
      simp_rw [hC] at h
      have hsum' : ∑ m : Fin 5, d m = 0 := by
        have hmul : (∑ m : Fin 5, d m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = 0 := by
          rw [Finset.sum_mul]
          have hsplit : ∑ m : Fin 5, d m * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
              (∑ m : Fin 5, c m * ((ζ m - f) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))) -
                eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
            have h1 : ∑ m : Fin 5, (if m = m₀ then (1 : K) else 0) *
                eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
                eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
              rw [Finset.sum_eq_single m₀]
              · simp
              · intro m _ hm; simp [hm]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            have h2 : ∑ m : Fin 5, d m * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
                (∑ m : Fin 5, c m * ((ζ m - f) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))) -
                (∑ m : Fin 5, (if m = m₀ then (1 : K) else 0) *
                  eval (poleZ x) (pderiv bot4V (pderiv top4V Q))) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp only [hddef]; ring
            rw [h2, h1]
          rw [hsplit, ← h, sub_self]
        exact (mul_eq_zero.mp hmul).resolve_right hα
      rw [Fin.sum_univ_five] at hsum'
      exact hsum'
    have hw3 : ∀ (p q : Fin 5) (hpq : p < q),
        d p * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq))) (pderiv top4V Q)) +
        d q * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq))) (pderiv top4V Q)) = 0 := by
      intro p q hpq
      have h := hc (Pi.single (w3Miss p q) (1 : K))
      have hC : ∀ m : Fin 5, C m (Pi.single (w3Miss p q) (1 : K)) =
          if m = p then (ζ m - f) * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq)))
              (pderiv top4V Q))
          else if m = q then (ζ m - f) * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq)))
              (pderiv top4V Q))
          else 0 := fun m ↦ by
        rw [show C m (Pi.single (w3Miss p q) (1 : K)) = poleCoefV5 Q x (ζ m) m (w3Miss p q) from
          poleCons_single Q x (ζ m) m (w3Miss p q)]
        exact poleCoefV5_w3Miss_of_E3 hE3 (ζ m) p q m hpq
      have hL : L m₀ (Pi.single (w3Miss p q) (1 : K)) =
          poleCoefV5 Q x 1 m₀ (w3Miss p q) - poleCoefV5 Q x 0 m₀ (w3Miss p q) := by
        have h0 := poleCons_single Q x 0 m₀ (w3Miss p q)
        have h1 := poleCons_single Q x 1 m₀ (w3Miss p q)
        change poleN Q x (Pi.single (w3Miss p q) (1 : K)) m₀ = _
        linear_combination h1 - h0
      rw [hL, poleCoefV5_w3Miss_of_E3 hE3 1 p q m₀ hpq, poleCoefV5_w3Miss_of_E3 hE3 0 p q m₀ hpq] at h
      simp_rw [hC] at h
      have hne : p ≠ q := ne_of_lt hpq
      have hsumC : ∑ m : Fin 5, c m *
          (if m = p then (ζ m - f) * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq)))
              (pderiv top4V Q))
          else if m = q then (ζ m - f) * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq)))
              (pderiv top4V Q))
          else 0) =
          c p * (ζ p - f) * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq))) (pderiv top4V Q)) +
          c q * (ζ q - f) * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq))) (pderiv top4V Q)) := by
        rw [Finset.sum_eq_add p q hne]
        · simp [hne, Ne.symm hne]; ring
        · intro m _ ⟨hm1, hm2⟩; simp [hm1, hm2]
        · intro hp; exact absurd (Finset.mem_univ p) hp
        · intro hq; exact absurd (Finset.mem_univ q) hq
      rw [hsumC] at h
      simp only [hddef]
      by_cases hmp : m₀ = p
      · subst hmp; simp [hne, Ne.symm hne] at h ⊢; linear_combination -h
      · by_cases hmq : m₀ = q
        · subst hmq; simp [hne, Ne.symm hne] at h ⊢; linear_combination -h
        · simp [hmp, hmq, Ne.symm hmp, Ne.symm hmq] at h ⊢; linear_combination -h
    have hd0 : ∀ m : Fin 5, d m = 0 :=
      hreg d hbot
        (hw3 0 1 (by decide)) (hw3 0 2 (by decide)) (hw3 0 3 (by decide)) (hw3 0 4 (by decide))
        (hw3 1 2 (by decide)) (hw3 1 3 (by decide)) (hw3 1 4 (by decide))
        (hw3 2 3 (by decide)) (hw3 2 4 (by decide)) (hw3 3 4 (by decide))
    -- Therefore c m = 0 for m ≠ m₀ and c m₀ = 1 / (ζ m₀ - f)
    have hc_eq : ∀ m : Fin 5, c m = if m = m₀ then (ζ m₀ - f)⁻¹ else 0 := by
      intro m
      have hm := hd0 m
      simp only [hddef] at hm
      have hzf : ζ m - f ≠ 0 := sub_ne_zero.mpr (hζf m)
      by_cases h : m = m₀
      · subst h; rw [if_pos rfl] at hm ⊢
        have : c m * (ζ m - f) = 1 := by linear_combination hm
        field_simp [hzf]; linear_combination this
      · rw [if_neg h] at hm ⊢
        have : c m * (ζ m - f) = 0 := by linear_combination hm
        exact (mul_eq_zero.mp this).resolve_right hzf
    -- Plug in S = Fin.insertNth m₀ false v₂: contradicts hg ≠ 0!
    set S₂ : Vertex 5 := Fin.insertNth m₀ false v₂
    have hS₂_lt : Cube.weight S₂ < 4 := by
      have : Cube.weight S₂ = Cube.weight v₂ := wt_ins_false_dk1 m₀ v₂
      omega
    have hS₂_f : S₂ m₀ = false := by simp [S₂]
    have hS₂_rem : Fin.removeNth m₀ S₂ = v₂ := by simp [S₂]
    have h2 := hc (Pi.single S₂ (1 : K))
    rw [Finset.sum_eq_single m₀] at h2
    · rw [hc_eq m₀, if_pos rfl] at h2
      have hCm₀ : C m₀ (Pi.single S₂ (1 : K)) = poleCoef Q x (ζ m₀) v₂ := by
        change poleM Q x (Pi.single S₂ 1) m₀ + ζ m₀ * poleN Q x (Pi.single S₂ 1) m₀ = _
        rw [poleCons_single]; unfold poleCoefV5; rw [if_pos ⟨hS₂_f, hS₂_lt⟩, hS₂_rem]
      have hLm₀ : L m₀ (Pi.single S₂ (1 : K)) = eval (poleZ x) (pderiv v₂ (pderiv top4V Q)) := by
        have h0 := poleCons_single Q x 0 m₀ S₂
        have h1 := poleCons_single Q x 1 m₀ S₂
        have hN : poleN Q x (Pi.single S₂ 1) m₀ =
            poleCoefV5 Q x 1 m₀ S₂ - poleCoefV5 Q x 0 m₀ S₂ := by linear_combination h1 - h0
        change poleN Q x (Pi.single S₂ 1) m₀ = _
        rw [hN]; unfold poleCoefV5; simp [hS₂_f, hS₂_lt, hS₂_rem, poleCoef]
      rw [hCm₀, hLm₀] at h2
      have hzf : ζ m₀ - f ≠ 0 := sub_ne_zero.mpr (hζf m₀)
      apply hg
      have h3 : (ζ m₀ - f) * eval (poleZ x) (pderiv v₂ (pderiv top4V Q)) = poleCoef Q x (ζ m₀) v₂ := by
        have := congrArg ((ζ m₀ - f) * ·) h2
        rw [← mul_assoc, mul_inv_cancel₀ hzf, one_mul] at this
        exact this
      unfold poleCoef at h3
      linear_combination -h3
    · intro m _ hne; rw [hc_eq m, if_neg hne, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ m₀) hmem
  obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero Finset.univ Finset.univ C L hnot
  refine ⟨η, fun m ↦ hηL m (Finset.mem_univ m), fun m ↦ ?_⟩
  have hNm : poleN Q x η m ≠ 0 := hηL m (Finset.mem_univ m)
  rw [poleLim_eq, div_eq_iff hNm]
  have hm := hηC m (Finset.mem_univ m)
  simp only [C, poleConsLin_apply] at hm
  linear_combination -hm

/-- Pair vertex `{i, j} ⊆ Fin 4` (`i ≠ j`). -/
def pairV (i j : Fin 4) : Vertex 4 := fun r ↦ decide (r = i ∨ r = j)

/-- Helper: weight-2 vertex missing `{r, s}` (`r ≠ s`). -/
def w2Miss (r s : Fin 4) : Vertex 4 := fun i ↦ decide (i ≠ r ∧ i ≠ s)

set_option maxHeartbeats 800000 in
/-- Pure algebraic solver for the equal-`t` weight-3 adjacent-face equations:
if `a` is weight-3 regular (or has `|supp(a)| ≤ 1`), then there exists `κ : K` such that
`h (w2Miss r s) = κ * a r * a s` for all `r < s`, AND for `AWeight3Reg a`, each adjacent
multiplier `ν k` equals `-κ * a k * (e_{k.succ} - e_{k.castSucc})`. -/
theorem solve_equal_t_w3_equations {a : Fin 4 → K} {h : Vertex 4 → K} {ν : Fin 4 → Fin 5 → K}
    (hsum : ∀ k : Fin 4, ν k 0 + ν k 1 + ν k 2 + ν k 3 + ν k 4 = 0)
    (heq : ∀ (k : Fin 4) (p q : Fin 5) (hpq : p < q),
      (if w3Miss p q k.succ = true then h (Fin.removeNth k.succ (w3Miss p q)) else 0) -
        (if w3Miss p q k.castSucc = true then h (Fin.removeNth k.castSucc (w3Miss p q)) else 0) =
      ν k p * a (q.pred (Fin.ne_zero_of_lt hpq)) + ν k q * a (p.castPred (Fin.ne_last_of_lt hpq))) :
    (a 0 = 0 → h (w2Miss 0 1) = 0 ∧ h (w2Miss 0 2) = 0 ∧ h (w2Miss 0 3) = 0) ∧
    (a 1 = 0 → h (w2Miss 0 1) = 0 ∧ h (w2Miss 1 2) = 0 ∧ h (w2Miss 1 3) = 0) ∧
    (a 2 = 0 → h (w2Miss 0 2) = 0 ∧ h (w2Miss 1 2) = 0 ∧ h (w2Miss 2 3) = 0) ∧
    (a 3 = 0 → h (w2Miss 0 3) = 0 ∧ h (w2Miss 1 3) = 0 ∧ h (w2Miss 2 3) = 0) ∧
    (AWeight3Reg a → ∃ κ : K,
      (∀ r s : Fin 4, r < s → h (w2Miss r s) = κ * a r * a s) ∧
      (∀ k : Fin 4, ∀ m : Fin 5,
        ν k m = if m = k.succ then -κ * a k else if m = k.castSucc then κ * a k else 0)) := by
  -- Unpack the 40 explicit equations cleanly using four exact `decide`-driven helpers
  have mk_z_none : ∀ (k : Fin 4) (p q : Fin 5) (hpq : p < q) (r₁ r₂ : Fin 4),
      w3Miss p q k.succ = false → w3Miss p q k.castSucc = false →
      q.pred (Fin.ne_zero_of_lt hpq) = r₁ → p.castPred (Fin.ne_last_of_lt hpq) = r₂ →
      0 = ν k p * a r₁ + ν k q * a r₂ := by
    intro k p q hpq r₁ r₂ hb ha hr₁ hr₂
    have := heq k p q hpq
    rw [hb, ha, hr₁, hr₂] at this
    simpa only [Bool.false_eq_true, ↓reduceIte, sub_self] using this
  have mk_z_both : ∀ (k : Fin 4) (p q : Fin 5) (hpq : p < q) (r₁ r₂ : Fin 4),
      w3Miss p q k.succ = true → w3Miss p q k.castSucc = true →
      Fin.removeNth k.succ (w3Miss p q) = Fin.removeNth k.castSucc (w3Miss p q) →
      q.pred (Fin.ne_zero_of_lt hpq) = r₁ → p.castPred (Fin.ne_last_of_lt hpq) = r₂ →
      0 = ν k p * a r₁ + ν k q * a r₂ := by
    intro k p q hpq r₁ r₂ hb ha hrem hr₁ hr₂
    have := heq k p q hpq
    rw [hb, ha, hrem, hr₁, hr₂] at this
    simpa only [↓reduceIte, sub_self] using this
  have mk_pos : ∀ (k : Fin 4) (p q : Fin 5) (hpq : p < q) (u v r₁ r₂ : Fin 4),
      w3Miss p q k.succ = true → w3Miss p q k.castSucc = false →
      Fin.removeNth k.succ (w3Miss p q) = w2Miss u v →
      q.pred (Fin.ne_zero_of_lt hpq) = r₁ → p.castPred (Fin.ne_last_of_lt hpq) = r₂ →
      h (w2Miss u v) = ν k p * a r₁ + ν k q * a r₂ := by
    intro k p q hpq u v r₁ r₂ hb ha hrem hr₁ hr₂
    have := heq k p q hpq
    rw [hb, ha, hrem, hr₁, hr₂] at this
    simpa only [↓reduceIte, Bool.false_eq_true, sub_zero] using this
  have mk_neg : ∀ (k : Fin 4) (p q : Fin 5) (hpq : p < q) (u v r₁ r₂ : Fin 4),
      w3Miss p q k.succ = false → w3Miss p q k.castSucc = true →
      Fin.removeNth k.castSucc (w3Miss p q) = w2Miss u v →
      q.pred (Fin.ne_zero_of_lt hpq) = r₁ → p.castPred (Fin.ne_last_of_lt hpq) = r₂ →
      -h (w2Miss u v) = ν k p * a r₁ + ν k q * a r₂ := by
    intro k p q hpq u v r₁ r₂ hb ha hrem hr₁ hr₂
    have := heq k p q hpq
    rw [hb, ha, hrem, hr₁, hr₂] at this
    simpa only [↓reduceIte, Bool.false_eq_true, zero_sub] using this
  have e001 : 0 = ν 0 0 * a 0 + ν 0 1 * a 0 :=
    mk_z_none 0 0 1 (by decide) 0 0 (by decide) (by decide) (by decide) (by decide)
  have e002 : h (w2Miss 0 1) = ν 0 0 * a 1 + ν 0 2 * a 0 :=
    mk_pos 0 0 2 (by decide) 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e003 : h (w2Miss 0 2) = ν 0 0 * a 2 + ν 0 3 * a 0 :=
    mk_pos 0 0 3 (by decide) 0 2 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e004 : h (w2Miss 0 3) = ν 0 0 * a 3 + ν 0 4 * a 0 :=
    mk_pos 0 0 4 (by decide) 0 3 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e012 : -h (w2Miss 0 1) = ν 0 1 * a 1 + ν 0 2 * a 1 :=
    mk_neg 0 1 2 (by decide) 0 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e013 : -h (w2Miss 0 2) = ν 0 1 * a 2 + ν 0 3 * a 1 :=
    mk_neg 0 1 3 (by decide) 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e014 : -h (w2Miss 0 3) = ν 0 1 * a 3 + ν 0 4 * a 1 :=
    mk_neg 0 1 4 (by decide) 0 3 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e023 : 0 = ν 0 2 * a 2 + ν 0 3 * a 2 :=
    mk_z_both 0 2 3 (by decide) 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e024 : 0 = ν 0 2 * a 3 + ν 0 4 * a 2 :=
    mk_z_both 0 2 4 (by decide) 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e034 : 0 = ν 0 3 * a 3 + ν 0 4 * a 3 :=
    mk_z_both 0 3 4 (by decide) 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e101 : h (w2Miss 0 1) = ν 1 0 * a 0 + ν 1 1 * a 0 :=
    mk_pos 1 0 1 (by decide) 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e102 : -h (w2Miss 0 1) = ν 1 0 * a 1 + ν 1 2 * a 0 :=
    mk_neg 1 0 2 (by decide) 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e103 : 0 = ν 1 0 * a 2 + ν 1 3 * a 0 :=
    mk_z_both 1 0 3 (by decide) 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e104 : 0 = ν 1 0 * a 3 + ν 1 4 * a 0 :=
    mk_z_both 1 0 4 (by decide) 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e112 : 0 = ν 1 1 * a 1 + ν 1 2 * a 1 :=
    mk_z_none 1 1 2 (by decide) 1 1 (by decide) (by decide) (by decide) (by decide)
  have e113 : h (w2Miss 1 2) = ν 1 1 * a 2 + ν 1 3 * a 1 :=
    mk_pos 1 1 3 (by decide) 1 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e114 : h (w2Miss 1 3) = ν 1 1 * a 3 + ν 1 4 * a 1 :=
    mk_pos 1 1 4 (by decide) 1 3 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e123 : -h (w2Miss 1 2) = ν 1 2 * a 2 + ν 1 3 * a 2 :=
    mk_neg 1 2 3 (by decide) 1 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e124 : -h (w2Miss 1 3) = ν 1 2 * a 3 + ν 1 4 * a 2 :=
    mk_neg 1 2 4 (by decide) 1 3 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e134 : 0 = ν 1 3 * a 3 + ν 1 4 * a 3 :=
    mk_z_both 1 3 4 (by decide) 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e201 : 0 = ν 2 0 * a 0 + ν 2 1 * a 0 :=
    mk_z_both 2 0 1 (by decide) 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e202 : h (w2Miss 0 2) = ν 2 0 * a 1 + ν 2 2 * a 0 :=
    mk_pos 2 0 2 (by decide) 0 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e203 : -h (w2Miss 0 2) = ν 2 0 * a 2 + ν 2 3 * a 0 :=
    mk_neg 2 0 3 (by decide) 0 2 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e204 : 0 = ν 2 0 * a 3 + ν 2 4 * a 0 :=
    mk_z_both 2 0 4 (by decide) 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e212 : h (w2Miss 1 2) = ν 2 1 * a 1 + ν 2 2 * a 1 :=
    mk_pos 2 1 2 (by decide) 1 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e213 : -h (w2Miss 1 2) = ν 2 1 * a 2 + ν 2 3 * a 1 :=
    mk_neg 2 1 3 (by decide) 1 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e214 : 0 = ν 2 1 * a 3 + ν 2 4 * a 1 :=
    mk_z_both 2 1 4 (by decide) 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e223 : 0 = ν 2 2 * a 2 + ν 2 3 * a 2 :=
    mk_z_none 2 2 3 (by decide) 2 2 (by decide) (by decide) (by decide) (by decide)
  have e224 : h (w2Miss 2 3) = ν 2 2 * a 3 + ν 2 4 * a 2 :=
    mk_pos 2 2 4 (by decide) 2 3 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e234 : -h (w2Miss 2 3) = ν 2 3 * a 3 + ν 2 4 * a 3 :=
    mk_neg 2 3 4 (by decide) 2 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e301 : 0 = ν 3 0 * a 0 + ν 3 1 * a 0 :=
    mk_z_both 3 0 1 (by decide) 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e302 : 0 = ν 3 0 * a 1 + ν 3 2 * a 0 :=
    mk_z_both 3 0 2 (by decide) 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e303 : h (w2Miss 0 3) = ν 3 0 * a 2 + ν 3 3 * a 0 :=
    mk_pos 3 0 3 (by decide) 0 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e304 : -h (w2Miss 0 3) = ν 3 0 * a 3 + ν 3 4 * a 0 :=
    mk_neg 3 0 4 (by decide) 0 3 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e312 : 0 = ν 3 1 * a 1 + ν 3 2 * a 1 :=
    mk_z_both 3 1 2 (by decide) 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e313 : h (w2Miss 1 3) = ν 3 1 * a 2 + ν 3 3 * a 1 :=
    mk_pos 3 1 3 (by decide) 1 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e314 : -h (w2Miss 1 3) = ν 3 1 * a 3 + ν 3 4 * a 1 :=
    mk_neg 3 1 4 (by decide) 1 3 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e323 : h (w2Miss 2 3) = ν 3 2 * a 2 + ν 3 3 * a 2 :=
    mk_pos 3 2 3 (by decide) 2 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e324 : -h (w2Miss 2 3) = ν 3 2 * a 3 + ν 3 4 * a 2 :=
    mk_neg 3 2 4 (by decide) 2 3 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e334 : 0 = ν 3 3 * a 3 + ν 3 4 * a 3 :=
    mk_z_none 3 3 4 (by decide) 3 3 (by decide) (by decide) (by decide) (by decide)
  -- The four `a r = 0` vanishing lemmas
  have hz0 : a 0 = 0 → h (w2Miss 0 1) = 0 ∧ h (w2Miss 0 2) = 0 ∧ h (w2Miss 0 3) = 0 := by
    intro h0
    have h01 : h (w2Miss 0 1) = 0 := by rw [e101, h0]; ring
    by_cases h1 : a 1 = 0
    · have h02 : h (w2Miss 0 2) = 0 := by rw [e202, h0, h1]; ring
      by_cases h2 : a 2 = 0
      · exact ⟨h01, h02, by rw [e303, h0, h2]; ring⟩
      · have hn : ν 0 0 = 0 := by
          have : ν 0 0 * a 2 = 0 := by linear_combination -e003 + h02 - ν 0 3 * h0
          exact (mul_eq_zero.mp this).resolve_right h2
        exact ⟨h01, h02, by rw [e004, h0, hn]; ring⟩
    · have hn : ν 0 0 = 0 := by
        have : ν 0 0 * a 1 = 0 := by linear_combination -e002 + h01 - ν 0 2 * h0
        exact (mul_eq_zero.mp this).resolve_right h1
      exact ⟨h01, by rw [e003, h0, hn]; ring, by rw [e004, h0, hn]; ring⟩
  have hz3 : a 3 = 0 → h (w2Miss 0 3) = 0 ∧ h (w2Miss 1 3) = 0 ∧ h (w2Miss 2 3) = 0 := by
    intro h3
    have h23 : h (w2Miss 2 3) = 0 := by linear_combination -e234 - (ν 2 3 + ν 2 4) * h3
    by_cases h2 : a 2 = 0
    · have h13 : h (w2Miss 1 3) = 0 := by linear_combination -e124 - ν 1 2 * h3 - ν 1 4 * h2
      by_cases h1 : a 1 = 0
      · exact ⟨by linear_combination -e014 - ν 0 1 * h3 - ν 0 4 * h1, h13, h23⟩
      · have hn : ν 3 4 = 0 := by
          have : ν 3 4 * a 1 = 0 := by linear_combination -e314 - h13 - ν 3 1 * h3
          exact (mul_eq_zero.mp this).resolve_right h1
        exact ⟨by linear_combination -e304 - ν 3 0 * h3 - a 0 * hn, h13, h23⟩
    · have hn : ν 3 4 = 0 := by
        have : ν 3 4 * a 2 = 0 := by linear_combination -e324 - h23 - ν 3 2 * h3
        exact (mul_eq_zero.mp this).resolve_right h2
      exact ⟨by linear_combination -e304 - ν 3 0 * h3 - a 0 * hn,
        by linear_combination -e314 - ν 3 1 * h3 - a 1 * hn, h23⟩
  have hz1 : a 1 = 0 → h (w2Miss 0 1) = 0 ∧ h (w2Miss 1 2) = 0 ∧ h (w2Miss 1 3) = 0 := by
    intro h1
    have h01 : h (w2Miss 0 1) = 0 := by linear_combination -e012 - (ν 0 1 + ν 0 2) * h1
    have h12 : h (w2Miss 1 2) = 0 := by rw [e212, h1]; ring
    by_cases h0 : a 0 = 0
    · by_cases h2 : a 2 = 0
      · exact ⟨h01, h12, by rw [e313, h1, h2]; ring⟩
      · have hn : ν 1 1 = 0 := by
          have : ν 1 1 * a 2 = 0 := by linear_combination -e113 + h12 - ν 1 3 * h1
          exact (mul_eq_zero.mp this).resolve_right h2
        exact ⟨h01, h12, by rw [e114, h1, hn]; ring⟩
    · have hn : ν 1 2 = 0 := by
        have : ν 1 2 * a 0 = 0 := by linear_combination -e102 - h01 - ν 1 0 * h1
        exact (mul_eq_zero.mp this).resolve_right h0
      by_cases h2 : a 2 = 0
      · exact ⟨h01, h12, by linear_combination -e124 - a 3 * hn - ν 1 4 * h2⟩
      · have hn1 : ν 1 1 = 0 := by
          have : ν 1 1 * a 2 = 0 := by linear_combination -e113 + h12 - ν 1 3 * h1
          exact (mul_eq_zero.mp this).resolve_right h2
        exact ⟨h01, h12, by rw [e114, h1, hn1]; ring⟩
  have hz2 : a 2 = 0 → h (w2Miss 0 2) = 0 ∧ h (w2Miss 1 2) = 0 ∧ h (w2Miss 2 3) = 0 := by
    intro h2
    have h12 : h (w2Miss 1 2) = 0 := by linear_combination -e123 - (ν 1 2 + ν 1 3) * h2
    have h23 : h (w2Miss 2 3) = 0 := by rw [e323, h2]; ring
    by_cases h3 : a 3 = 0
    · by_cases h1 : a 1 = 0
      · exact ⟨by linear_combination -e013 - ν 0 1 * h2 - ν 0 3 * h1, h12, h23⟩
      · have hn : ν 2 3 = 0 := by
          have : ν 2 3 * a 1 = 0 := by linear_combination -e213 - h12 - ν 2 1 * h2
          exact (mul_eq_zero.mp this).resolve_right h1
        exact ⟨by linear_combination -e203 - ν 2 0 * h2 - a 0 * hn, h12, h23⟩
    · have hn : ν 2 2 = 0 := by
        have : ν 2 2 * a 3 = 0 := by linear_combination -e224 + h23 - ν 2 4 * h2
        exact (mul_eq_zero.mp this).resolve_right h3
      by_cases h1 : a 1 = 0
      · exact ⟨by rw [e202, h1, hn]; ring, h12, h23⟩
      · have hn3 : ν 2 3 = 0 := by
          have : ν 2 3 * a 1 = 0 := by linear_combination -e213 - h12 - ν 2 1 * h2
          exact (mul_eq_zero.mp this).resolve_right h1
        exact ⟨by linear_combination -e203 - ν 2 0 * h2 - a 0 * hn3, h12, h23⟩
  refine ⟨hz0, hz1, hz2, hz3, fun hreg ↦ ?_⟩
  -- Once we have κ with `h (w2Miss r s) = κ * a r * a s`, `hreg` forces `ν k` in one shot!
  have hnu_of_kap : ∀ κ : K, (∀ r s : Fin 4, r < s → h (w2Miss r s) = κ * a r * a s) →
      ∀ k : Fin 4, ∀ m : Fin 5,
        ν k m = if m = k.succ then -κ * a k else if m = k.castSucc then κ * a k else 0 := by
    intro κ hκ k
    set d : Fin 5 → K := fun m ↦
      ν k m - (if m = k.succ then -κ * a k else if m = k.castSucc then κ * a k else 0) with hddef
    have hdsum : d 0 + d 1 + d 2 + d 3 + d 4 = 0 := by
      have hs := hsum k
      fin_cases k <;> (simp [hddef] at hs ⊢; linear_combination hs)
    have h01 := hκ 0 1 (by decide)
    have h02 := hκ 0 2 (by decide)
    have h03 := hκ 0 3 (by decide)
    have h12 := hκ 1 2 (by decide)
    have h13 := hκ 1 3 (by decide)
    have h23 := hκ 2 3 (by decide)
    have hd0 : ∀ m : Fin 5, d m = 0 := by
      fin_cases k
      · have hsucc : (0 : Fin 4).succ = 1 := by decide
        have hcast : (0 : Fin 4).castSucc = 0 := by decide
        refine hreg d hdsum ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · simp [hddef, hsucc, hcast]; linear_combination -e001
        · simp [hddef, hsucc, hcast]; linear_combination -e002 + h01
        · simp [hddef, hsucc, hcast]; linear_combination -e003 + h02
        · simp [hddef, hsucc, hcast]; linear_combination -e004 + h03
        · simp [hddef, hsucc, hcast]; linear_combination -e012 - h01
        · simp [hddef, hsucc, hcast]; linear_combination -e013 - h02
        · simp [hddef, hsucc, hcast]; linear_combination -e014 - h03
        · simp [hddef, hsucc, hcast]; linear_combination -e023
        · simp [hddef, hsucc, hcast]; linear_combination -e024
        · simp [hddef, hsucc, hcast]; linear_combination -e034
      · have hsucc : (1 : Fin 4).succ = 2 := by decide
        have hcast : (1 : Fin 4).castSucc = 1 := by decide
        refine hreg d hdsum ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · simp [hddef, hsucc, hcast]; linear_combination -e101 + h01
        · simp [hddef, hsucc, hcast]; linear_combination -e102 - h01
        · simp [hddef, hsucc, hcast]; linear_combination -e103
        · simp [hddef, hsucc, hcast]; linear_combination -e104
        · simp [hddef, hsucc, hcast]; linear_combination -e112
        · simp [hddef, hsucc, hcast]; linear_combination -e113 + h12
        · simp [hddef, hsucc, hcast]; linear_combination -e114 + h13
        · simp [hddef, hsucc, hcast]; linear_combination -e123 - h12
        · simp [hddef, hsucc, hcast]; linear_combination -e124 - h13
        · simp [hddef, hsucc, hcast]; linear_combination -e134
      · have hsucc : (2 : Fin 4).succ = 3 := by decide
        have hcast : (2 : Fin 4).castSucc = 2 := by decide
        refine hreg d hdsum ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · simp [hddef, hsucc, hcast]; linear_combination -e201
        · simp [hddef, hsucc, hcast]; linear_combination -e202 + h02
        · simp [hddef, hsucc, hcast]; linear_combination -e203 - h02
        · simp [hddef, hsucc, hcast]; linear_combination -e204
        · simp [hddef, hsucc, hcast]; linear_combination -e212 + h12
        · simp [hddef, hsucc, hcast]; linear_combination -e213 - h12
        · simp [hddef, hsucc, hcast]; linear_combination -e214
        · simp [hddef, hsucc, hcast]; linear_combination -e223
        · simp [hddef, hsucc, hcast]; linear_combination -e224 + h23
        · simp [hddef, hsucc, hcast]; linear_combination -e234 - h23
      · have hsucc : (3 : Fin 4).succ = 4 := by decide
        have hcast : (3 : Fin 4).castSucc = 3 := by decide
        refine hreg d hdsum ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · simp [hddef, hsucc, hcast]; linear_combination -e301
        · simp [hddef, hsucc, hcast]; linear_combination -e302
        · simp [hddef, hsucc, hcast]; linear_combination -e303 + h03
        · simp [hddef, hsucc, hcast]; linear_combination -e304 - h03
        · simp [hddef, hsucc, hcast]; linear_combination -e312
        · simp [hddef, hsucc, hcast]; linear_combination -e313 + h13
        · simp [hddef, hsucc, hcast]; linear_combination -e314 - h13
        · simp [hddef, hsucc, hcast]; linear_combination -e323 + h23
        · simp [hddef, hsucc, hcast]; linear_combination -e324 - h23
        · simp [hddef, hsucc, hcast]; linear_combination -e334
    intro m
    have hm := hd0 m
    simp only [hddef] at hm
    linear_combination hm
  -- Now construct κ and prove `h (w2Miss r s) = κ * a r * a s` across the support of `a`!
  have mk_kap : ∀ κ : K,
      h (w2Miss 0 1) = κ * a 0 * a 1 → h (w2Miss 0 2) = κ * a 0 * a 2 →
      h (w2Miss 0 3) = κ * a 0 * a 3 → h (w2Miss 1 2) = κ * a 1 * a 2 →
      h (w2Miss 1 3) = κ * a 1 * a 3 → h (w2Miss 2 3) = κ * a 2 * a 3 →
      ∃ κ' : K, (∀ r s : Fin 4, r < s → h (w2Miss r s) = κ' * a r * a s) ∧
        (∀ k : Fin 4, ∀ m : Fin 5,
          ν k m = if m = k.succ then -κ' * a k else if m = k.castSucc then κ' * a k else 0) := by
    intro κ h01 h02 h03 h12 h13 h23
    have hall : ∀ r s : Fin 4, r < s → h (w2Miss r s) = κ * a r * a s := by
      intro r s hrs; fin_cases r <;> fin_cases s <;> first | exact absurd hrs (by decide) | assumption
    exact ⟨κ, hall, hnu_of_kap κ hall⟩
  by_cases ha0 : a 0 = 0
  · obtain ⟨h01, h02, h03⟩ := hz0 ha0
    by_cases ha1 : a 1 = 0
    · obtain ⟨_, h12, h13⟩ := hz1 ha1
      by_cases ha2 : a 2 = 0
      · exact mk_kap 0 (by simp [h01, ha0]) (by simp [h02, ha0]) (by simp [h03, ha0])
          (by simp [h12, ha1]) (by simp [h13, ha1]) (by simp [(hz2 ha2).2.2, ha2])
      · by_cases ha3 : a 3 = 0
        · exact mk_kap 0 (by simp [h01, ha0]) (by simp [h02, ha0]) (by simp [h03, ha0])
            (by simp [h12, ha1]) (by simp [h13, ha1]) (by simp [(hz3 ha3).2.2, ha3])
        · refine mk_kap (h (w2Miss 2 3) / (a 2 * a 3)) (by simp [h01, ha0]) (by simp [h02, ha0])
            (by simp [h03, ha0]) (by simp [h12, ha1]) (by simp [h13, ha1]) ?_
          field_simp [ha2, ha3]
    · by_cases ha2 : a 2 = 0
      · obtain ⟨_, h12, h23⟩ := hz2 ha2
        by_cases ha3 : a 3 = 0
        · exact mk_kap 0 (by simp [h01, ha0]) (by simp [h02, ha0]) (by simp [h03, ha0])
            (by simp [h12, ha2]) (by simp [(hz3 ha3).2.1, ha3]) (by simp [h23, ha2])
        · refine mk_kap (h (w2Miss 1 3) / (a 1 * a 3)) (by simp [h01, ha0]) (by simp [h02, ha0])
            (by simp [h03, ha0]) (by simp [h12, ha2]) ?_ (by simp [h23, ha2])
          field_simp [ha1, ha3]
      · by_cases ha3 : a 3 = 0
        · obtain ⟨_, h13, h23⟩ := hz3 ha3
          refine mk_kap (h (w2Miss 1 2) / (a 1 * a 2)) (by simp [h01, ha0]) (by simp [h02, ha0])
            (by simp [h03, ha0]) ?_ (by simp [h13, ha3]) (by simp [h23, ha3])
          field_simp [ha1, ha2]
        · -- supp(a) = {1, 2, 3}, a 0 = 0
          have hs1 := hsum 1; have hs2 := hsum 2; have hs3 := hsum 3
          have hn10 : ν 1 0 = 0 := by
            have : ν 1 0 * a 2 = 0 := by linear_combination -e103 - ν 1 3 * ha0
            exact (mul_eq_zero.mp this).resolve_right ha2
          have hn112 : ν 1 1 + ν 1 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e112 : a 1 * (ν 1 1 + ν 1 2) = 0)).resolve_left ha1
          have hn134 : ν 1 3 + ν 1 4 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e134 : a 3 * (ν 1 3 + ν 1 4) = 0)).resolve_left ha3
          have hn30 : ν 3 0 = 0 := by
            have : ν 3 0 * a 1 = 0 := by linear_combination -e302 - ν 3 2 * ha0
            exact (mul_eq_zero.mp this).resolve_right ha1
          have hn312 : ν 3 1 + ν 3 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e312 : a 1 * (ν 3 1 + ν 3 2) = 0)).resolve_left ha1
          have hn334 : ν 3 3 + ν 3 4 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e334 : a 3 * (ν 3 3 + ν 3 4) = 0)).resolve_left ha3
          have h12_13 : (a 1 + a 2) * ν 1 3 = 0 := by
            linear_combination -(e113 + e123) - a 2 * hn112
          have h3_13 : (a 2 + a 3) * ν 3 2 = 0 := by
            linear_combination -(e323 + e324) - a 2 * hn334
          have hnot_alt : a 1 + a 2 ≠ 0 ∨ a 2 + a 3 ≠ 0 := by
            by_contra hall; push Not at hall
            have hd0 := hreg ![0, 1, -1, 1, -1] (by simp)
              (by simp [ha0]) (by simp [ha0]) (by simp [ha0]) (by simp [ha0])
              (by simp) (by simp; linear_combination hall.1) (by simp; linear_combination hall.2 - hall.1)
              (by simp) (by simp; linear_combination -hall.2) (by simp) 1
            simp at hd0
          -- Also use k = 2 to relate h12 and h23!
          have hn20 : ν 2 0 = 0 := by
            have : ν 2 0 * a 1 = 0 := by linear_combination -e202 + h02 - ν 2 2 * ha0
            exact (mul_eq_zero.mp this).resolve_right ha1
          have hn223 : ν 2 2 + ν 2 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e223 : a 2 * (ν 2 2 + ν 2 3) = 0)).resolve_left ha2
          have hn214 : ν 2 1 + ν 2 4 = 0 := by linear_combination hs2 - hn20 - hn223
          have hn21 : (a 3 - a 1) * ν 2 1 = 0 := by
            linear_combination -e214 - a 1 * hn214
          rcases hnot_alt with hne12 | hne23
          · have hn13 : ν 1 3 = 0 := (mul_eq_zero.mp h12_13).resolve_left hne12
            have hn14 : ν 1 4 = 0 := by linear_combination hn134 - hn13
            set κ : K := ν 1 1 / a 1
            have h12e : h (w2Miss 1 2) = κ * a 1 * a 2 := by
              dsimp only [κ]; field_simp [ha1]; linear_combination e113 + a 1 * hn13
            have h13e : h (w2Miss 1 3) = κ * a 1 * a 3 := by
              dsimp only [κ]; field_simp [ha1]; linear_combination e114 + a 1 * hn14
            have h23e : h (w2Miss 2 3) = κ * a 2 * a 3 := by
              -- From k = 3: e313, e314, e323, e324
              by_cases hne23' : a 2 + a 3 ≠ 0
              · have hn32 : ν 3 2 = 0 := (mul_eq_zero.mp h3_13).resolve_left hne23'
                have hn31 : ν 3 1 = 0 := by linear_combination hn312 - hn32
                have hrel : a 1 * h (w2Miss 2 3) = a 2 * h (w2Miss 1 3) := by
                  linear_combination a 1 * e323 - a 2 * e313 + a 1 * a 2 * hn32 - a 2 * a 2 * hn31
                rw [h13e] at hrel
                exact (mul_left_cancel₀ ha1 (by linear_combination hrel))
              · push Not at hne23'
                -- a 3 = -a 2, and a 1 + a 2 ≠ 0, so a 3 - a 1 = -(a 1 + a 2) ≠ 0 => ν 2 1 = 0!
                have h31 : a 3 - a 1 ≠ 0 := by
                  intro h; exact hne12 (by linear_combination -h + hne23')
                have hn21z : ν 2 1 = 0 := (mul_eq_zero.mp hn21).resolve_left h31
                have hn24z : ν 2 4 = 0 := by linear_combination hn214 - hn21z
                have hrel : a 1 * h (w2Miss 2 3) = a 3 * h (w2Miss 1 2) := by
                  linear_combination a 1 * e224 - a 3 * e212 - a 3 * a 1 * hn21z + a 1 * a 2 * hn24z
                rw [h12e] at hrel
                exact mul_left_cancel₀ ha1 (by linear_combination hrel)
            exact mk_kap κ (by simp [h01, ha0]) (by simp [h02, ha0]) (by simp [h03, ha0])
              h12e h13e h23e
          · have hn32 : ν 3 2 = 0 := (mul_eq_zero.mp h3_13).resolve_left hne23
            have hn31 : ν 3 1 = 0 := by linear_combination hn312 - hn32
            set κ : K := ν 3 3 / a 3
            have h13e : h (w2Miss 1 3) = κ * a 1 * a 3 := by
              dsimp only [κ]; field_simp [ha3]; linear_combination e313 + a 2 * hn31
            have h23e : h (w2Miss 2 3) = κ * a 2 * a 3 := by
              dsimp only [κ]; field_simp [ha3]; linear_combination e323 + a 2 * hn32
            have h12e : h (w2Miss 1 2) = κ * a 1 * a 2 := by
              by_cases hne12' : a 1 + a 2 ≠ 0
              · have hn13 : ν 1 3 = 0 := (mul_eq_zero.mp h12_13).resolve_left hne12'
                have hn14 : ν 1 4 = 0 := by linear_combination hn134 - hn13
                have hrel : a 3 * h (w2Miss 1 2) = a 2 * h (w2Miss 1 3) := by
                  linear_combination a 3 * e113 - a 2 * e114 + a 3 * a 1 * hn13 - a 2 * a 1 * hn14
                rw [h13e] at hrel
                exact mul_left_cancel₀ ha3 (by linear_combination hrel)
              · push Not at hne12'
                have h31 : a 3 - a 1 ≠ 0 := by
                  intro h; exact hne23 (by linear_combination h + hne12')
                have hn21z : ν 2 1 = 0 := (mul_eq_zero.mp hn21).resolve_left h31
                have hn24z : ν 2 4 = 0 := by linear_combination hn214 - hn21z
                have hrel : a 3 * h (w2Miss 1 2) = a 1 * h (w2Miss 2 3) := by
                  linear_combination a 3 * e212 - a 1 * e224 + a 3 * a 1 * hn21z - a 1 * a 2 * hn24z
                rw [h23e] at hrel
                exact mul_left_cancel₀ ha3 (by linear_combination hrel)
            exact mk_kap κ (by simp [h01, ha0]) (by simp [h02, ha0]) (by simp [h03, ha0])
              h12e h13e h23e
  · -- a 0 ≠ 0
    by_cases ha3 : a 3 = 0
    · obtain ⟨h03, h13, h23⟩ := hz3 ha3
      by_cases ha1 : a 1 = 0
      · obtain ⟨h01, h12, _⟩ := hz1 ha1
        by_cases ha2 : a 2 = 0
        · exact mk_kap 0 (by simp [h01, ha1]) (by simp [(hz2 ha2).1, ha2]) (by simp [h03, ha3])
            (by simp [h12, ha1]) (by simp [h13, ha3]) (by simp [h23, ha3])
        · refine mk_kap (h (w2Miss 0 2) / (a 0 * a 2)) (by simp [h01, ha1]) ?_
            (by simp [h03, ha3]) (by simp [h12, ha1]) (by simp [h13, ha3]) (by simp [h23, ha3])
          field_simp [ha0, ha2]
      · by_cases ha2 : a 2 = 0
        · obtain ⟨h02, h12, _⟩ := hz2 ha2
          refine mk_kap (h (w2Miss 0 1) / (a 0 * a 1)) ?_ (by simp [h02, ha2])
            (by simp [h03, ha3]) (by simp [h12, ha2]) (by simp [h13, ha3]) (by simp [h23, ha3])
          field_simp [ha0, ha1]
        · -- supp(a) = {0, 1, 2}, a 3 = 0 (mirror of {1, 2, 3})
          have hs0 := hsum 0; have hs1 := hsum 1; have hs2 := hsum 2
          have hn04 : ν 0 4 = 0 := by
            have : ν 0 4 * a 2 = 0 := by linear_combination -e024 - ν 0 2 * ha3
            exact (mul_eq_zero.mp this).resolve_right ha2
          have hn001 : ν 0 0 + ν 0 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e001 : a 0 * (ν 0 0 + ν 0 1) = 0)).resolve_left ha0
          have hn023 : ν 0 2 + ν 0 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e023 : a 2 * (ν 0 2 + ν 0 3) = 0)).resolve_left ha2
          have hn24 : ν 2 4 = 0 := by
            have : ν 2 4 * a 1 = 0 := by linear_combination -e214 - ν 2 1 * ha3
            exact (mul_eq_zero.mp this).resolve_right ha1
          have hn201 : ν 2 0 + ν 2 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e201 : a 0 * (ν 2 0 + ν 2 1) = 0)).resolve_left ha0
          have hn223 : ν 2 2 + ν 2 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e223 : a 2 * (ν 2 2 + ν 2 3) = 0)).resolve_left ha2
          have h0_01 : (a 0 + a 1) * ν 0 2 = 0 := by
            linear_combination -(e002 + e012) - a 1 * hn001
          have h2_12 : (a 1 + a 2) * ν 2 1 = 0 := by
            linear_combination -(e212 + e213) - a 1 * hn223
          have hnot_alt : a 0 + a 1 ≠ 0 ∨ a 1 + a 2 ≠ 0 := by
            by_contra hall; push Not at hall
            have hd0 := hreg ![1, -1, 1, -1, 0] (by simp)
              (by simp) (by simp; linear_combination hall.1) (by simp; linear_combination hall.2 - hall.1)
              (by simp [ha3]) (by simp) (by simp; linear_combination -hall.2) (by simp [ha3])
              (by simp) (by simp [ha3]) (by simp [ha3]) 0
            simp at hd0
          have hn14 : ν 1 4 = 0 := by
            have : ν 1 4 * a 0 = 0 := by linear_combination -e104 - ν 1 0 * ha3
            exact (mul_eq_zero.mp this).resolve_right ha0
          have hn112 : ν 1 1 + ν 1 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e112 : a 1 * (ν 1 1 + ν 1 2) = 0)).resolve_left ha1
          have hn103 : ν 1 0 + ν 1 3 = 0 := by linear_combination hs1 - hn14 - hn112
          have hn10 : (a 2 - a 0) * ν 1 0 = 0 := by
            linear_combination -e103 - a 0 * hn103
          rcases hnot_alt with hne01 | hne12
          · have hn02 : ν 0 2 = 0 := (mul_eq_zero.mp h0_01).resolve_left hne01
            have hn03 : ν 0 3 = 0 := by linear_combination hn023 - hn02
            set κ : K := ν 0 0 / a 0
            have h01e : h (w2Miss 0 1) = κ * a 0 * a 1 := by
              dsimp only [κ]; field_simp [ha0]; linear_combination e002 + a 0 * hn02
            have h02e : h (w2Miss 0 2) = κ * a 0 * a 2 := by
              dsimp only [κ]; field_simp [ha0]; linear_combination e003 + a 0 * hn03
            have h12e : h (w2Miss 1 2) = κ * a 1 * a 2 := by
              by_cases hne12' : a 1 + a 2 ≠ 0
              · have hn21 : ν 2 1 = 0 := (mul_eq_zero.mp h2_12).resolve_left hne12'
                have hn20 : ν 2 0 = 0 := by linear_combination hn201 - hn21
                have hrel : a 0 * h (w2Miss 1 2) = a 1 * h (w2Miss 0 2) := by
                  linear_combination a 0 * e212 - a 1 * e202 + a 0 * a 1 * hn21 - a 1 * a 1 * hn20
                rw [h02e] at hrel
                exact mul_left_cancel₀ ha0 (by linear_combination hrel)
              · push Not at hne12'
                have h20 : a 2 - a 0 ≠ 0 := by
                  intro h; exact hne01 (by linear_combination -h + hne12')
                have hn10z : ν 1 0 = 0 := (mul_eq_zero.mp hn10).resolve_left h20
                have hn13z : ν 1 3 = 0 := by linear_combination hn103 - hn10z
                have hrel : a 0 * h (w2Miss 1 2) = a 2 * h (w2Miss 0 1) := by
                  linear_combination a 0 * e113 - a 2 * e101 - a 2 * a 0 * hn10z + a 0 * a 1 * hn13z
                rw [h01e] at hrel
                exact mul_left_cancel₀ ha0 (by linear_combination hrel)
            exact mk_kap κ h01e h02e (by simp [h03, ha3]) h12e
              (by simp [h13, ha3]) (by simp [h23, ha3])
          · have hn21 : ν 2 1 = 0 := (mul_eq_zero.mp h2_12).resolve_left hne12
            have hn20 : ν 2 0 = 0 := by linear_combination hn201 - hn21
            set κ : K := ν 2 2 / a 2
            have h02e : h (w2Miss 0 2) = κ * a 0 * a 2 := by
              dsimp only [κ]; field_simp [ha2]; linear_combination e202 + a 1 * hn20
            have h12e : h (w2Miss 1 2) = κ * a 1 * a 2 := by
              dsimp only [κ]; field_simp [ha2]; linear_combination e212 + a 1 * hn21
            have h01e : h (w2Miss 0 1) = κ * a 0 * a 1 := by
              by_cases hne01' : a 0 + a 1 ≠ 0
              · have hn02 : ν 0 2 = 0 := (mul_eq_zero.mp h0_01).resolve_left hne01'
                have hn03 : ν 0 3 = 0 := by linear_combination hn023 - hn02
                have hrel : a 2 * h (w2Miss 0 1) = a 1 * h (w2Miss 0 2) := by
                  linear_combination a 2 * e002 - a 1 * e003 + a 2 * a 0 * hn02 - a 1 * a 0 * hn03
                rw [h02e] at hrel
                exact mul_left_cancel₀ ha2 (by linear_combination hrel)
              · push Not at hne01'
                have h20 : a 2 - a 0 ≠ 0 := by
                  intro h; exact hne12 (by linear_combination h + hne01')
                have hn10z : ν 1 0 = 0 := (mul_eq_zero.mp hn10).resolve_left h20
                have hn13z : ν 1 3 = 0 := by linear_combination hn103 - hn10z
                have hrel : a 2 * h (w2Miss 0 1) = a 0 * h (w2Miss 1 2) := by
                  linear_combination a 2 * e101 - a 0 * e113 + a 2 * a 0 * hn10z - a 0 * a 1 * hn13z
                rw [h12e] at hrel
                exact mul_left_cancel₀ ha2 (by linear_combination hrel)
            exact mk_kap κ h01e h02e (by simp [h03, ha3]) h12e
              (by simp [h13, ha3]) (by simp [h23, ha3])
    · -- a 0 ≠ 0 and a 3 ≠ 0
      by_cases ha1 : a 1 = 0
      · obtain ⟨h01, h12, h13⟩ := hz1 ha1
        by_cases ha2 : a 2 = 0
        · obtain ⟨h02, _, h23⟩ := hz2 ha2
          refine mk_kap (h (w2Miss 0 3) / (a 0 * a 3)) (by simp [h01, ha1]) (by simp [h02, ha2]) ?_
            (by simp [h12, ha1]) (by simp [h13, ha1]) (by simp [h23, ha2])
          field_simp [ha0, ha3]
        · -- supp(a) = {0, 2, 3}
          have hs0 := hsum 0
          have hn001 : ν 0 0 + ν 0 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e001 : a 0 * (ν 0 0 + ν 0 1) = 0)).resolve_left ha0
          have hn0234 : ν 0 2 + ν 0 3 + ν 0 4 = 0 := by linear_combination hs0 - hn001
          have hn04 : ν 0 4 = 0 :=
            (mul_eq_zero.mp (by linear_combination a 2 * hn0234 + e023 : a 2 * ν 0 4 = 0)).resolve_left ha2
          have hn02 : ν 0 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination a 3 * hn0234 + e034 : a 3 * ν 0 2 = 0)).resolve_left ha3
          have hn03 : ν 0 3 = 0 := by linear_combination hn0234 - hn02 - hn04
          set κ : K := ν 0 0 / a 0
          have h02e : h (w2Miss 0 2) = κ * a 0 * a 2 := by
            dsimp only [κ]; field_simp [ha0]; linear_combination e003 + a 0 * hn03
          have h03e : h (w2Miss 0 3) = κ * a 0 * a 3 := by
            dsimp only [κ]; field_simp [ha0]; linear_combination e004 + a 0 * hn04
          -- From k = 3: ν 3 0 = 0 (from e301/e302/e312? Use e302: a 0 * ν 3 2 = 0 => ν 3 2 = 0!)
          have hn32 : ν 3 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e302 - ν 3 0 * ha1 : a 0 * ν 3 2 = 0)).resolve_left ha0
          have hs3 := hsum 3
          have hn334 : ν 3 3 + ν 3 4 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e334 : a 3 * (ν 3 3 + ν 3 4) = 0)).resolve_left ha3
          have hn301 : ν 3 0 + ν 3 1 = 0 := by linear_combination hs3 - hn32 - hn334
          -- e313: h13 = a 2 * ν 3 1 => ν 3 1 = 0 => ν 3 0 = 0!
          have hn31 : ν 3 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e313 + h13 - ν 3 3 * ha1 : a 2 * ν 3 1 = 0)).resolve_left ha2
          have hn30 : ν 3 0 = 0 := by linear_combination hn301 - hn31
          have hrel : a 0 * h (w2Miss 2 3) = a 2 * h (w2Miss 0 3) := by
            linear_combination a 0 * e323 - a 2 * e303 + a 0 * a 2 * hn32 - a 2 * a 2 * hn30
          rw [h03e] at hrel
          have h23e : h (w2Miss 2 3) = κ * a 2 * a 3 :=
            mul_left_cancel₀ ha0 (by linear_combination hrel)
          exact mk_kap κ (by simp [h01, ha1]) h02e h03e (by simp [h12, ha1])
            (by simp [h13, ha1]) h23e
      · by_cases ha2 : a 2 = 0
        · -- supp(a) = {0, 1, 3}
          obtain ⟨h02, h12, h23⟩ := hz2 ha2
          have hs3 := hsum 3
          have hn334 : ν 3 3 + ν 3 4 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e334 : a 3 * (ν 3 3 + ν 3 4) = 0)).resolve_left ha3
          have hn3012 : ν 3 0 + ν 3 1 + ν 3 2 = 0 := by linear_combination hs3 - hn334
          have hn32 : ν 3 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination a 0 * hn3012 + e301 : a 0 * ν 3 2 = 0)).resolve_left ha0
          have hn30 : ν 3 0 = 0 :=
            (mul_eq_zero.mp (by linear_combination a 1 * hn3012 + e312 : a 1 * ν 3 0 = 0)).resolve_left ha1
          have hn31 : ν 3 1 = 0 := by linear_combination hn3012 - hn30 - hn32
          set κ : K := -ν 3 4 / a 3
          have h03e : h (w2Miss 0 3) = κ * a 0 * a 3 := by
            dsimp only [κ]; field_simp [ha3]; linear_combination -e304 - a 3 * hn30
          have h13e : h (w2Miss 1 3) = κ * a 1 * a 3 := by
            dsimp only [κ]; field_simp [ha3]; linear_combination -e314 - a 3 * hn31
          -- From k = 0: ν 0 2 = 0 (from e024), ν 0 3 = 0 (from e013), ν 0 4 = 0 (from sum)
          have hn02 : ν 0 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e024 - ν 0 4 * ha2 : a 3 * ν 0 2 = 0)).resolve_left ha3
          have hs0 := hsum 0
          have hn001 : ν 0 0 + ν 0 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e001 : a 0 * (ν 0 0 + ν 0 1) = 0)).resolve_left ha0
          have hn03 : ν 0 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e013 - h02 - ν 0 1 * ha2 : a 1 * ν 0 3 = 0)).resolve_left ha1
          have hn04 : ν 0 4 = 0 := by linear_combination hs0 - hn001 - hn02 - hn03
          have hrel : a 3 * h (w2Miss 0 1) = a 1 * h (w2Miss 0 3) := by
            linear_combination a 3 * e002 - a 1 * e004 + a 3 * a 0 * hn02 - a 1 * a 0 * hn04
          rw [h03e] at hrel
          have h01e : h (w2Miss 0 1) = κ * a 0 * a 1 :=
            mul_left_cancel₀ ha3 (by linear_combination hrel)
          exact mk_kap κ h01e (by simp [h02, ha2]) h03e (by simp [h12, ha2]) h13e
            (by simp [h23, ha2])
        · -- supp(a) = {0, 1, 2, 3}: ALL FOUR NONZERO!
          have hs0 := hsum 0; have hs1 := hsum 1; have hs3 := hsum 3
          have hn001 : ν 0 0 + ν 0 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e001 : a 0 * (ν 0 0 + ν 0 1) = 0)).resolve_left ha0
          have hn0234 : ν 0 2 + ν 0 3 + ν 0 4 = 0 := by linear_combination hs0 - hn001
          have hn04 : ν 0 4 = 0 :=
            (mul_eq_zero.mp (by linear_combination a 2 * hn0234 + e023 : a 2 * ν 0 4 = 0)).resolve_left ha2
          have hn02 : ν 0 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination a 3 * hn0234 + e034 : a 3 * ν 0 2 = 0)).resolve_left ha3
          have hn03 : ν 0 3 = 0 := by linear_combination hn0234 - hn02 - hn04
          have hn334 : ν 3 3 + ν 3 4 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e334 : a 3 * (ν 3 3 + ν 3 4) = 0)).resolve_left ha3
          have hn3012 : ν 3 0 + ν 3 1 + ν 3 2 = 0 := by linear_combination hs3 - hn334
          have hn32 : ν 3 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination a 0 * hn3012 + e301 : a 0 * ν 3 2 = 0)).resolve_left ha0
          have hn30 : ν 3 0 = 0 :=
            (mul_eq_zero.mp (by linear_combination a 1 * hn3012 + e312 : a 1 * ν 3 0 = 0)).resolve_left ha1
          have hn31 : ν 3 1 = 0 := by linear_combination hn3012 - hn30 - hn32
          have hn112 : ν 1 1 + ν 1 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e112 : a 1 * (ν 1 1 + ν 1 2) = 0)).resolve_left ha1
          have hn1034 : ν 1 0 + ν 1 3 + ν 1 4 = 0 := by linear_combination hs1 - hn112
          have hn10 : ν 1 0 = 0 :=
            (mul_eq_zero.mp (by linear_combination a 3 * hn1034 + e134 : a 3 * ν 1 0 = 0)).resolve_left ha3
          have hn14 : ν 1 4 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e104 - a 3 * hn10 : a 0 * ν 1 4 = 0)).resolve_left ha0
          have hn13 : ν 1 3 = 0 := by linear_combination hn1034 - hn10 - hn14
          set κ : K := ν 0 0 / a 0
          have h01e : h (w2Miss 0 1) = κ * a 0 * a 1 := by
            dsimp only [κ]; field_simp [ha0]; linear_combination e002 + a 0 * hn02
          have h02e : h (w2Miss 0 2) = κ * a 0 * a 2 := by
            dsimp only [κ]; field_simp [ha0]; linear_combination e003 + a 0 * hn03
          have h03e : h (w2Miss 0 3) = κ * a 0 * a 3 := by
            dsimp only [κ]; field_simp [ha0]; linear_combination e004 + a 0 * hn04
          have hkap3 : -ν 3 4 / a 3 = κ := by
            have : h (w2Miss 0 3) = (-ν 3 4 / a 3) * a 0 * a 3 := by
              field_simp [ha3]; linear_combination -e304 - a 3 * hn30
            have h1 : (-ν 3 4 / a 3 - κ) * (a 0 * a 3) = 0 := by linear_combination h03e - this
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_ne_zero ha0 ha3))
          have h13e : h (w2Miss 1 3) = κ * a 1 * a 3 := by
            rw [← hkap3]; field_simp [ha3]; linear_combination -e314 - a 3 * hn31
          have h23e : h (w2Miss 2 3) = κ * a 2 * a 3 := by
            rw [← hkap3]; field_simp [ha3]; linear_combination -e324 - a 3 * hn32
          have hkap1 : ν 1 1 / a 1 = κ := by
            have : h (w2Miss 0 1) = (ν 1 1 / a 1) * a 0 * a 1 := by
              field_simp [ha1]; linear_combination e101 + a 0 * hn10
            have h1 : (ν 1 1 / a 1 - κ) * (a 0 * a 1) = 0 := by linear_combination h01e - this
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_ne_zero ha0 ha1))
          have h12e : h (w2Miss 1 2) = κ * a 1 * a 2 := by
            rw [← hkap1]; field_simp [ha1]; linear_combination e113 + a 1 * hn13
          exact mk_kap κ h01e h02e h03e h12e h13e h23e

private theorem wt_singV5_lt_dk1 :
    ∀ k : Fin 4, Cube.weight (fun i : Fin 5 ↦ decide (i = k.castSucc)) < 4 := by decide

private theorem rem_castSucc_singV5_dk1 :
    ∀ k : Fin 4, Fin.removeNth k.castSucc (fun i : Fin 5 ↦ decide (i = k.castSucc)) = bot4V := by decide

private theorem rem_succ_singV5_dk1 :
    ∀ k : Fin 4, Fin.removeNth k.succ (fun i : Fin 5 ↦ decide (i = k.castSucc)) = singV k := by decide

private theorem wt_pair5_lt_dk1 :
    ∀ k m : Fin 4, Cube.weight (fun i : Fin 5 ↦ decide (i = k.castSucc ∨ i = faceOf k m)) < 4 := by decide

private theorem pair5_succ_false_dk1 :
    ∀ k m : Fin 4, k ≠ m → (fun i : Fin 5 ↦ decide (i = k.castSucc ∨ i = faceOf k m)) k.succ = false := by decide

private theorem rem_castSucc_pair5_dk1 :
    ∀ k m : Fin 4, k ≠ m → Fin.removeNth k.castSucc (fun i : Fin 5 ↦ decide (i = k.castSucc ∨ i = faceOf k m)) = singV m := by decide

private theorem rem_succ_pair5_dk1 :
    ∀ k m : Fin 4, k ≠ m → Fin.removeNth k.succ (fun i : Fin 5 ↦ decide (i = k.castSucc ∨ i = faceOf k m)) = pairV k m := by decide

/-- **Closed-form equal-`t` `hfib` structure theorem:** at an equal-`ζ` blown-up layered point
with `A₀ ≠ 0`, `ζ ≠ f`, and `AWeight3Reg a`, there exists `κ : K` such that:
1. `h (w2Miss r s) = κ * a r * a s` for all `r < s`,
2. `κ * a k * δ k = 0` for all `k : Fin 4`,
3. `h (singV m) = -κ * a k * (G_{km} + (ζ - f) * D_{km})` for all `k ≠ m : Fin 4`. -/
theorem equal_t_hfib_structure [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (f ζ c : K) (hζf : ζ ≠ f)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0)
    (hA : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0)
    (η : Vertex 5 → K) (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0)
    (hlim : ∀ m : Fin 5, poleLim Q x η m = ζ)
    (hreg : AWeight3Reg (fun r ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))) :
    let h := fun v : Vertex 4 ↦ eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv v (topAt c Q))
    let a := fun r : Fin 4 ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q))
    let δ := fun k : Fin 4 ↦ eval (poleZ x) (pderiv (singV k) (pderiv top4V Q))
    ∃ κ : K,
      (∀ r s : Fin 4, r < s → h (w2Miss r s) = κ * a r * a s) ∧
      (∀ k : Fin 4, κ * a k * δ k = 0) ∧
      (∀ k m : Fin 4, k ≠ m →
        (ζ - f) * h (singV m) = κ * a k * poleCoef Q x ζ (pairV k m)) := by
  classical
  dsimp only
  set h : Vertex 4 → K := fun v ↦ eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv v (topAt c Q)) with hhdef
  set a : Fin 4 → K := fun r ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) with hadef
  set δ : Fin 4 → K := fun k ↦ eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) with hδdef
  have hlimf : poleLim Q x η = fun _ ↦ ζ := funext hlim
  have hU : ∀ k : Fin 5, upLim Q x (poleLim Q x η) k = poleZ ![x 1, x 2, x 3, ζ] := by
    intro k; rw [hlimf, upLim_const]
  have htGrad_eq : ∀ (k : Fin 5) (v : Vertex 4), tGrad Q x η c k v = h v := by
    intro k v; unfold tGrad; rw [hU]
  have htSlope_eq : ∀ k : Fin 5, tSlope Q x η k = eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) := by
    intro k; unfold tSlope; rw [hU]
  obtain ⟨hgrad0, hfib⟩ := fibre_firstOrder_of_profile hMA hcross x hA0 hB0 η hN c hprof
  have hh0 : ∀ v : Vertex 4, Cube.weight v ≠ 1 → Cube.weight v ≠ 2 → h v = 0 := fun v h1 h2 ↦ by
    rw [← htGrad_eq 0 v]; exact hgrad0 0 v h1 h2
  -- For each k : Fin 4, build the linear functional L_k(Δ) = ∑ h v * (upVel Δ k.succ v - upVel Δ k.castSucc v)
  set C : Fin 5 → (Vertex 5 → K) →ₗ[K] K := fun m ↦ poleConsLin Q x ζ m
  have hex_lam : ∀ k : Fin 4, ∃ lam : Fin 5 → K, ∀ Δ : Vertex 5 → K,
      (∑ v, h v * upVel Δ k.succ v) - (∑ v, h v * upVel Δ k.castSucc v) =
        ∑ m : Fin 5, lam m * C m Δ := by
    intro k
    let Lk : (Vertex 5 → K) →ₗ[K] K :=
      { toFun := fun Δ ↦ (∑ v, h v * upVel Δ k.succ v) - (∑ v, h v * upVel Δ k.castSucc v)
        map_add' := fun Δ₁ Δ₂ ↦ by
          have h1 : ∀ j : Fin 5, ∑ v, h v * upVel (Δ₁ + Δ₂) j v =
              (∑ v, h v * upVel Δ₁ j v) + (∑ v, h v * upVel Δ₂ j v) := by
            intro j; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hu := upVel_lin Δ₁ Δ₂ 1 j v; simp only [one_mul] at hu
            change h v * upVel (fun S ↦ Δ₁ S + Δ₂ S) j v = _; rw [hu]; ring
          rw [h1, h1]; ring
        map_smul' := fun s Δ ↦ by
          have h1 : ∀ j : Fin 5, ∑ v, h v * upVel (s • Δ) j v = s * ∑ v, h v * upVel Δ j v := by
            intro j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hu := upVel_lin (fun _ ↦ (0 : K)) Δ s j v
            have h0 : upVel (fun _ ↦ (0 : K)) j v = 0 := by simp [upVel]
            rw [h0, zero_add] at hu
            change h v * upVel (fun S ↦ s * Δ S) j v = _
            have hfun : (fun S ↦ (0 : K) + s * Δ S) = fun S ↦ s * Δ S := by funext S; ring
            rw [hfun] at hu; rw [hu]; ring
          simp only [RingHom.id_apply, smul_eq_mul, h1]; ring }
    have hkerL : ∀ Δ : Vertex 5 → K, (∀ m ∈ (Finset.univ : Finset (Fin 5)), C m Δ = 0) → Lk Δ = 0 := by
      intro Δ hΔ
      have hf := hfib Δ (fun m ↦ by rw [hlim m]; exact hΔ m (Finset.mem_univ m)) k.succ k.castSucc
      simp_rw [htGrad_eq, htSlope_eq] at hf
      have hsub : ((∑ v, h v * upVel Δ k.succ v) - (∑ v, h v * upVel Δ k.castSucc v)) *
          eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) = 0 := by linear_combination hf
      exact (mul_eq_zero.mp hsub).resolve_right hA
    obtain ⟨lam, _, hlam⟩ := linear_form_mem_span_of_ker_le Finset.univ C Lk hkerL
    exact ⟨lam, hlam⟩
  choose lam hlam using hex_lam
  set t : K := ζ - f with htdef
  have htne : t ≠ 0 := sub_ne_zero.mpr hζf
  set ν : Fin 4 → Fin 5 → K := fun k m ↦ t * lam k m with hνdef
  -- Helper: evaluating ∑ v, h v * upVel (Pi.single S 1) j v
  have hup_single : ∀ (j : Fin 5) (S : Vertex 5), Cube.weight S < 4 →
      ∑ v, h v * upVel (Pi.single S (1 : K)) j v =
        if S j = true then h (Fin.removeNth j S) else 0 := by
    intro j S hlt
    by_cases hSj : S j = true
    · rw [if_pos hSj, Finset.sum_eq_single (Fin.removeNth j S)]
      · have hins : (Fin.insertNth j true (Fin.removeNth j S) : Vertex 5) = S := by
          funext i
          by_cases hi : i = j
          · subst hi; simp [hSj]
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
            simp [Fin.insertNth_apply_succAbove, Fin.removeNth]
        unfold upVel; rw [hins, if_pos hlt, Pi.single_eq_same, mul_one]
      · intro v _ hne
        have hSne : (Fin.insertNth j true v : Vertex 5) ≠ S := by
          intro heq; apply hne
          rw [← heq]; simp
        unfold upVel; split_ifs
        · rw [Pi.single_eq_of_ne hSne, mul_zero]
        · rw [mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [if_neg hSj]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hSne : (Fin.insertNth j true v : Vertex 5) ≠ S := by
        intro heq
        have h1 : (Fin.insertNth j true v : Vertex 5) j = true := by simp
        rw [heq] at h1; exact hSj h1
      unfold upVel; split_ifs
      · rw [Pi.single_eq_of_ne hSne, mul_zero]
      · rw [mul_zero]
  -- (a) Bot equation: ∑ m, ν k m = 0
  have hν_sum : ∀ k : Fin 4, ν k 0 + ν k 1 + ν k 2 + ν k 3 + ν k 4 = 0 := by
    intro k
    have h1 := hlam k (Pi.single (fun _ ↦ false) (1 : K))
    rw [hup_single _ _ (by decide), hup_single _ _ (by decide)] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, sub_self] at h1
    have hCbot : ∀ m : Fin 5, C m (Pi.single (fun _ ↦ false) (1 : K)) =
        t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
      intro m
      change poleM Q x (Pi.single (fun _ ↦ false) 1) m + ζ * poleN Q x (Pi.single (fun _ ↦ false) 1) m = _
      rw [poleCons_single]
      have hrem : Fin.removeNth m (fun _ : Fin 5 ↦ false) = bot4V := rem_all_false_dk1 m
      unfold poleCoefV5; rw [if_pos ⟨rfl, (by decide)⟩, hrem, poleCoef_bot_eq hEb]
    simp_rw [hCbot] at h1
    have h2 : (∑ m : Fin 5, ν k m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = 0 := by
      rw [Finset.sum_mul]
      have h3 : ∑ m : Fin 5, ν k m * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
          ∑ m : Fin 5, lam k m * (t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q))) :=
        Finset.sum_congr rfl fun m _ ↦ by simp only [hνdef]; ring
      rw [h3, ← h1]
    have h3 := (mul_eq_zero.mp h2).resolve_right hα
    rw [Fin.sum_univ_five] at h3
    exact h3
  -- (b) Weight-3 equations for `solve_equal_t_w3_equations`
  have hν_w3 : ∀ (k : Fin 4) (p q : Fin 5) (hpq : p < q),
      (if w3Miss p q k.succ = true then h (Fin.removeNth k.succ (w3Miss p q)) else 0) -
        (if w3Miss p q k.castSucc = true then h (Fin.removeNth k.castSucc (w3Miss p q)) else 0) =
      ν k p * a (q.pred (Fin.ne_zero_of_lt hpq)) + ν k q * a (p.castPred (Fin.ne_last_of_lt hpq)) := by
    intro k p q hpq
    have h1 := hlam k (Pi.single (w3Miss p q) (1 : K))
    have hlt : Cube.weight (w3Miss p q) < 4 := by rw [w3Miss_weight p q hpq]; omega
    rw [hup_single _ _ hlt, hup_single _ _ hlt] at h1
    have hC : ∀ m : Fin 5, C m (Pi.single (w3Miss p q) (1 : K)) =
        if m = p then (ζ - f) * eval (poleZ x) (pderiv (lagW3 (q.pred (Fin.ne_zero_of_lt hpq)))
          (pderiv top4V Q))
        else if m = q then (ζ - f) * eval (poleZ x) (pderiv (lagW3 (p.castPred (Fin.ne_last_of_lt hpq)))
          (pderiv top4V Q))
        else 0 := fun m ↦ by
      rw [show C m (Pi.single (w3Miss p q) (1 : K)) = poleCoefV5 Q x ζ m (w3Miss p q) from
        poleCons_single Q x ζ m (w3Miss p q)]
      exact poleCoefV5_w3Miss_of_E3 hE3 ζ p q m hpq
    simp_rw [hC] at h1
    have hne : p ≠ q := ne_of_lt hpq
    rw [Finset.sum_eq_add p q hne] at h1
    · simp only [↓reduceIte, hne, Ne.symm hne] at h1
      rw [h1]; simp only [hνdef, hadef, htdef]; ring
    · intro m _ ⟨hm1, hm2⟩; simp [hm1, hm2]
    · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro hq; exact absurd (Finset.mem_univ q) hq
  -- Solve the weight-3 equations
  obtain ⟨_, _, _, _, hsol⟩ := solve_equal_t_w3_equations hν_sum hν_w3
  obtain ⟨κ, hκh, hκν⟩ := hsol hreg
  have hlam_eq : ∀ k : Fin 4, ∀ m : Fin 5,
      lam k m = if m = k.succ then -(κ * a k) / t else if m = k.castSucc then (κ * a k) / t else 0 := by
    intro k m
    have hm := hκν k m
    simp only [hνdef] at hm
    split_ifs at hm ⊢
    · field_simp [htne]; linear_combination hm
    · field_simp [htne]; linear_combination hm
    · exact (mul_eq_zero.mp hm).resolve_left htne
  refine ⟨κ, hκh, fun k ↦ ?_, fun k m hkm ↦ ?_⟩
  · -- Weight-1 test `S = singV5 k.castSucc`: gives `κ * a k * δ k = 0`!
    set S₁ : Vertex 5 := fun i ↦ decide (i = k.castSucc)
    have h1 := hlam k (Pi.single S₁ (1 : K))
    have hlt : Cube.weight S₁ < 4 := wt_singV5_lt_dk1 k
    rw [hup_single _ _ hlt, hup_single _ _ hlt] at h1
    have hSk_s : S₁ k.succ = false := by
      have : k.succ ≠ k.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_succ (i := k))
      simp [S₁, this]
    have hSk_c : S₁ k.castSucc = true := by simp [S₁]
    have hrem_bot : Fin.removeNth k.castSucc S₁ = bot4V := rem_castSucc_singV5_dk1 k
    have hbot0 : h bot4V = 0 := hh0 bot4V (by decide) (by decide)
    rw [hSk_s, hSk_c] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, hrem_bot, hbot0, sub_self] at h1
    have hne : k.succ ≠ k.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_succ (i := k))
    rw [Finset.sum_eq_add k.succ k.castSucc hne] at h1
    · rw [hlam_eq k k.succ, if_pos rfl, hlam_eq k k.castSucc, if_neg hne.symm, if_pos rfl] at h1
      have hCc : C k.castSucc (Pi.single S₁ 1) = 0 := by
        change poleM Q x (Pi.single S₁ 1) k.castSucc + ζ * poleN Q x (Pi.single S₁ 1) k.castSucc = 0
        rw [poleCons_single]; unfold poleCoefV5; simp [hSk_c]
      have hCs : C k.succ (Pi.single S₁ 1) = t * δ k := by
        change poleM Q x (Pi.single S₁ 1) k.succ + ζ * poleN Q x (Pi.single S₁ 1) k.succ = t * δ k
        rw [poleCons_single]; unfold poleCoefV5
        have hrem_sing : Fin.removeNth k.succ S₁ = singV k := rem_succ_singV5_dk1 k
        rw [if_pos ⟨hSk_s, hlt⟩, hrem_sing, poleCoef_sing_eq (hE1 k)]
      rw [hCc, hCs, mul_zero, add_zero] at h1
      have h2 : -(κ * a k * δ k) = 0 := by
        have := h1; field_simp [htne] at this; linear_combination -this
      linear_combination -h2
    · intro m _ ⟨hm1, hm2⟩; rw [hlam_eq k m, if_neg hm1, if_neg hm2, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · -- Weight-2 test `S = {k.castSucc, faceOf k m}`: gives `(ζ - f) * h (singV m) = κ * a k * poleCoef Q x ζ (pairV k m)`!
    set S₂ : Vertex 5 := fun i ↦ decide (i = k.castSucc ∨ i = faceOf k m)
    have h1 := hlam k (Pi.single S₂ (1 : K))
    have hlt : Cube.weight S₂ < 4 := wt_pair5_lt_dk1 k m
    rw [hup_single _ _ hlt, hup_single _ _ hlt] at h1
    have hSk_s : S₂ k.succ = false := pair5_succ_false_dk1 k m hkm
    have hSk_c : S₂ k.castSucc = true := by simp [S₂]
    have hrem_c : Fin.removeNth k.castSucc S₂ = singV m := rem_castSucc_pair5_dk1 k m hkm
    have hrem_s : Fin.removeNth k.succ S₂ = pairV k m := rem_succ_pair5_dk1 k m hkm
    rw [hSk_s, hSk_c] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, hrem_c, zero_sub] at h1
    have hne : k.succ ≠ k.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_succ (i := k))
    rw [Finset.sum_eq_add k.succ k.castSucc hne] at h1
    · rw [hlam_eq k k.succ, if_pos rfl, hlam_eq k k.castSucc, if_neg hne.symm, if_pos rfl] at h1
      have hCc : C k.castSucc (Pi.single S₂ 1) = 0 := by
        change poleM Q x (Pi.single S₂ 1) k.castSucc + ζ * poleN Q x (Pi.single S₂ 1) k.castSucc = 0
        rw [poleCons_single]; unfold poleCoefV5; simp [hSk_c]
      have hCs : C k.succ (Pi.single S₂ 1) = poleCoef Q x ζ (pairV k m) := by
        change poleM Q x (Pi.single S₂ 1) k.succ + ζ * poleN Q x (Pi.single S₂ 1) k.succ = _
        rw [poleCons_single]; unfold poleCoefV5
        rw [if_pos ⟨hSk_s, hlt⟩, hrem_s]
      rw [hCc, hCs, mul_zero, add_zero] at h1
      have h2 := congrArg (t * ·) h1
      have ht2 : t * (-(κ * a k) / t * poleCoef Q x ζ (pairV k m)) =
          -(κ * a k * poleCoef Q x ζ (pairV k m)) := by
        field_simp [htne]
      rw [ht2] at h2
      linear_combination -h2
    · intro m' _ ⟨hm1, hm2⟩; rw [hlam_eq k m', if_neg hm1, if_neg hm2, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### 4. Polynomial-product contradiction engine (`pG2Poly`, `aDiffPoly`) -/

/-- Cleared weight-2 proportionality polynomial in `(x₀, x₁, x₂, x₃)`:
`α(x₁, x₂, x₃) · layeredGradB(v) - β(x₁, x₂, x₃) · layeredGradA(v)`. -/
def pG2Poly (Q : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegAlpha Q) * layeredGradBPoly Q v -
    rename Fin.succ (allDegBeta Q) * layeredGradAPoly Q v

/-- Difference of two weight-3 `∇A` polynomials in `(x₀, x₁, x₂, x₃)`. -/
def aDiffPoly (Q : MvPolynomial (Vertex 4) K) (r₁ r₂ : Fin 4) : MvPolynomial (Fin 4) K :=
  layeredGradAPoly Q (lagW3 r₁) - layeredGradAPoly Q (lagW3 r₂)

private theorem eval_rename_succ_dk1 (F : MvPolynomial (Fin 3) K) (p : Fin 4 → K) :
    eval p (rename Fin.succ F) = eval ![p 1, p 2, p 3] F := by
  rw [eval_rename]
  exact congrArg (fun g ↦ eval g F) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem eval_rename_castSucc_dk1 (F : MvPolynomial (Fin 3) K) (p : Fin 4 → K) :
    eval p (rename Fin.castSucc F) = eval ![p 0, p 1, p 2] F := by
  rw [eval_rename]
  exact congrArg (fun g ↦ eval g F) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem vec4_eta_dk1 (p : Fin 4 → K) : (![p 0, p 1, p 2, p 3] : Fin 4 → K) = p := by
  funext i; fin_cases i <;> rfl

theorem eval_pG2Poly (Q : MvPolynomial (Vertex 4) K) (v : Vertex 4) (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (pG2Poly Q v) =
      eval ![y₁, y₂, y₃] (allDegAlpha Q) * layeredGradB Q y₀ y₁ y₂ y₃ v -
        eval ![y₁, y₂, y₃] (allDegBeta Q) * layeredGradA Q y₀ y₁ y₂ y₃ v := by
  simp only [pG2Poly, map_sub, map_mul, eval_rename_succ_dk1, eval_layeredGradAPoly,
    eval_layeredGradBPoly]
  rfl

theorem eval_pG2Poly_genericPole [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    {y₀ y₁ y₂ : K} (hgen : GenericPoleTriple Q y₀ y₁ y₂) (y₃ : K) (v : Vertex 4) :
    eval ![y₀, y₁, y₂, y₃] (pG2Poly Q v) =
      layeredGradA Q y₀ y₁ y₂ y₃ bot4V * layeredGradB Q y₀ y₁ y₂ y₃ v -
        layeredGradB Q y₀ y₁ y₂ y₃ bot4V * layeredGradA Q y₀ y₁ y₂ y₃ v := by
  obtain ⟨hDA, hDB⟩ := layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen y₃
  rw [eval_pG2Poly, hDA, hDB]

theorem eval_aDiffPoly (Q : MvPolynomial (Vertex 4) K) (r₁ r₂ : Fin 4) (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (aDiffPoly Q r₁ r₂) =
      layeredGradA Q y₀ y₁ y₂ y₃ (lagW3 r₁) - layeredGradA Q y₀ y₁ y₂ y₃ (lagW3 r₂) := by
  simp only [aDiffPoly, map_sub, eval_layeredGradAPoly]

/-- Vanishing of `eval (poleZ ![x₁, x₂, x₃, ζ]) (pderiv v (topAt c Q))` with `c = -β/α`
immediately gives `eval ![x₁, x₂, x₃, ζ] (pG2Poly Q v) = 0`. -/
theorem eval_pG2Poly_eq_zero_of_pderiv_topAt {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x₁ x₂ x₃ ζ : K)
    (hα : eval ![x₂, x₃, ζ] (allDegAlpha Q) ≠ 0) (v : Vertex 4) (hv : v ≠ top4V)
    (h0 : eval (poleZ ![x₁, x₂, x₃, ζ])
      (pderiv v (topAt (-eval ![x₂, x₃, ζ] (allDegBeta Q) / eval ![x₂, x₃, ζ] (allDegAlpha Q)) Q)) = 0) :
    eval ![x₁, x₂, x₃, ζ] (pG2Poly Q v) = 0 := by
  rw [eval_pG2Poly]
  have hexp : eval (poleZ ![x₁, x₂, x₃, ζ])
      (pderiv v (topAt (-eval ![x₂, x₃, ζ] (allDegBeta Q) / eval ![x₂, x₃, ζ] (allDegAlpha Q)) Q)) =
      layeredGradB Q x₁ x₂ x₃ ζ v +
        (-eval ![x₂, x₃, ζ] (allDegBeta Q) / eval ![x₂, x₃, ζ] (allDegAlpha Q)) *
          layeredGradA Q x₁ x₂ x₃ ζ v := by
    simp only [topAt, map_add, Derivation.leibniz, pderiv_C, add_zero, smul_eq_mul,
      map_mul, eval_C, map_zero, mul_zero]
    rw [eval_poleZ_layeredGradB hMA _ _ _ _ _ hv, eval_poleZ_layeredGradA]
  rw [hexp] at h0
  have h1 := congrArg (eval ![x₂, x₃, ζ] (allDegAlpha Q) * ·) h0
  rw [mul_zero, mul_add] at h1
  have h2 : eval ![x₂, x₃, ζ] (allDegAlpha Q) *
      (-eval ![x₂, x₃, ζ] (allDegBeta Q) / eval ![x₂, x₃, ζ] (allDegAlpha Q) *
        layeredGradA Q x₁ x₂ x₃ ζ v) =
      -(eval ![x₂, x₃, ζ] (allDegBeta Q) * layeredGradA Q x₁ x₂ x₃ ζ v) := by
    field_simp [hα]
  rw [h2] at h1
  linear_combination h1

/-- Weight-2 zero-sum law at any generic pole point: `∑_{|v|=2} g_v = 0`. -/
theorem sum_g2_eq_zero_of_genericPole [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    {x₀ x₁ x₂ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂) (x₃ : K)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2),
      (layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v) = 0 := by
  obtain ⟨hDAe, hDBe⟩ := layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen x₃
  obtain ⟨hA0, _⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃] with hxdef
  have hmid : midTriple x = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hα : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid, ← hDAe]; exact hDA
  have hsum := sum_layer_pderiv_splitProfX_eq_wronskian hMA hΔ 1 hα
  rw [hxdef, hA0, zero_mul] at hsum
  have h0 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 1),
      eval (splitProfX Q x) (pderiv v Q) = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero 2 hα)
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 1) =
      Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; revert v; decide
  rw [hfilt] at h0
  have hmul := congrArg (eval (midTriple x) (allDegAlpha Q) * ·) h0
  rw [mul_zero, Finset.mul_sum] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hw2 : Cube.weight v = 2 := (Finset.mem_filter.mp hv).2
  have hvt : v ≠ top4V := fun h ↦ by rw [h] at hw2; exact absurd hw2 (by decide)
  rw [splitProfX_eq_update_poleZ, ← eval_pderiv_topAt_poleZ hMA _ _ v hvt]
  simp only [topAt, map_add, Derivation.leibniz, pderiv_C, add_zero, smul_eq_mul,
    map_mul, eval_C, map_zero, mul_zero]
  rw [hxdef, eval_poleZ_layeredGradB hMA _ _ _ _ _ hvt, eval_poleZ_layeredGradA, hDAe, hDBe]
  unfold x4Val
  rw [hmid]
  have hα' : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 := by rw [← hmid]; exact hα
  field_simp [hα']
  ring

private theorem lagW3_ne_top4V_dk1 : ∀ r : Fin 4, lagW3 r ≠ top4V := by decide

private theorem singV_ne_top4V_dk1 : ∀ k : Fin 4, singV k ≠ top4V := by decide

private theorem w2Miss_false_imp_dk1 :
    ∀ (r s r₀ : Fin 4), r < s → w2Miss r s r₀ = false → r = r₀ ∨ s = r₀ := by decide

private theorem wt2_ne_pairV_false_dk1 :
    ∀ (v : Vertex 4) (r₀ r₁ : Fin 4), Cube.weight v = 2 → r₁ ≠ r₀ → v ≠ pairV r₀ r₁ →
      v r₀ = false ∨ v r₁ = false := by decide

private theorem wt2_true_eq_pairV_dk1 :
    ∀ (v : Vertex 4) (r₀ : Fin 4), Cube.weight v = 2 → v r₀ = true →
      ∃ k : Fin 4, k ≠ r₀ ∧ v = pairV k r₀ := by decide

private theorem pairV_inj_right_dk1 :
    ∀ (k₁ k₂ r₀ : Fin 4), k₁ ≠ r₀ → k₂ ≠ r₀ → pairV k₁ r₀ = pairV k₂ r₀ → k₁ = k₂ := by decide

/-- Weight-3 `E = 0` identity at a generic pole point from `TopPropAt`. -/
theorem poleGradE_lagW3_eq_neg_f [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    {x₀ x₁ x₂ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂) (x₃ : K)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0) (r : Fin 4) :
    eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -(-layeredGradB Q x₀ x₁ x₂ x₃ bot4V / layeredGradA Q x₀ x₁ x₂ x₃ bot4V) *
        eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 r) (pderiv top4V Q)) := by
  obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  obtain ⟨hDAe, hDBe⟩ := layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen x₃
  have hdiag := eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃
  have hE := poleGradE_eq_zero_of_topPropAt hMA
    (by rw [hdiag.1]; exact hA0') (by rw [hdiag.2]; exact hB0')
    (hT (x₀ + 1) x₁ x₂) (hT (x₀ + 2) x₁ x₂) r
  rw [poleGradE_eq_allDeg hMA (by rw [hdiag.1]; exact hA0') (by rw [hdiag.2]; exact hB0') r,
    ← layeredGradB_lagW3 hMA, ← layeredGradA_lagW3 hMA, ← hDAe, ← hDBe] at hE
  have hne : lagW3 r ≠ top4V := lagW3_ne_top4V_dk1 r
  rw [eval_poleZ_layeredGradB hMA _ _ _ _ _ hne, eval_poleZ_layeredGradA]
  field_simp [hDA]
  linear_combination hE

private theorem eval_aeval_last_dk1 (F : MvPolynomial (Fin 4) K) (x₁ x₂ x₃ z : K) :
    (aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] F).eval z =
      eval ![x₁, x₂, x₃, z] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]
    fin_cases i <;> simp

private theorem eval_eq_zero_of_cofinite_last [Infinite K] (F : MvPolynomial (Fin 4) K)
    (x₁ x₂ x₃ : K) (bad : Finset K)
    (h : ∀ ζ : K, ζ ∉ bad → eval ![x₁, x₂, x₃, ζ] F = 0) (ζ : K) :
    eval ![x₁, x₂, x₃, ζ] F = 0 := by
  classical
  let q : Polynomial K := aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] F
  have hq : ∀ z : K, q.eval z = eval ![x₁, x₂, x₃, z] F := eval_aeval_last_dk1 F x₁ x₂ x₃
  have hq0 : q = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (q.roots.toFinset ∪ bad)
    have hnb : z ∉ bad := fun hb ↦ hz (Finset.mem_union_right _ hb)
    have hr : q.IsRoot z := by change q.eval z = 0; rw [hq]; exact h z hnb
    exact hz (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hr)))
  rw [← hq, hq0, Polynomial.eval_zero]

private theorem exists_ne_zero_dk1 [Infinite K] {σ : Type*} {F : MvPolynomial σ K} (hF : F ≠ 0) :
    ∃ y : σ → K, eval y F ≠ 0 := by
  by_contra hcon; push Not at hcon
  exact hF (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])

/-- **Master polynomial-product contradiction engine:**
if at every generic pole point `(x₀, x₁, x₂, x₃)` with `DA bot ≠ 0`, `g₂ ≠ 0`, and non-degenerate
`(x₁, x₂, x₃)` (`∃ ζ₀, A(x₁, x₂, x₃, ζ₀) ≠ 0 ∧ α(x₂, x₃, ζ₀) ≠ 0`), there is a finite set `bad`
such that every `ζ ∉ bad` kills either an active `pG2Poly Q v₂` or an active `aDiffPoly Q r₁ r₂`,
then `False`! -/
theorem false_of_cofinite_pointwise_kill [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hNonSing : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
        layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
          layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hpt : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0 →
      (∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
        layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
          layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0) →
      (∃ ζ₀ : K, eval ![x₁, x₂, x₃, ζ₀] (allDegA Q) ≠ 0 ∧
        eval ![x₂, x₃, ζ₀] (allDegAlpha Q) ≠ 0) →
      ∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
        (∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
          layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
            layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0 ∧
          eval ![x₁, x₂, x₃, ζ] (pG2Poly Q v₂) = 0) ∨
        (∃ r₁ r₂ : Fin 4,
          layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 r₁) ≠ layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 r₂) ∧
          eval ![x₁, x₂, x₃, ζ] (aDiffPoly Q r₁ r₂) = 0)) :
    False := by
  classical
  push Not at hNonSing
  obtain ⟨y₀, y₁, y₂, y₃, hgen0, v₂0, hv₂0, hg0⟩ := hNonSing
  -- Chart where g_{v₂0} ≠ 0 on the generic pole family
  have hne0 : eval ![y₀, y₁, y₂, y₃] (pG2Poly Q v₂0) ≠ 0 := by
    rw [eval_pG2Poly_genericPole hMA hΔ hW0R hgen0 y₃]; exact hg0
  obtain ⟨G₂, hG₂, hchart⟩ := exists_genericPole_chart (pG2Poly Q v₂0) hgen0 hne0
  -- Standard non-degeneracy polynomials in p = (x₁, x₂, x₃, ζ)
  set H₅ : MvPolynomial (Fin 4) K := allDegA Q
  set H₆ : MvPolynomial (Fin 4) K := rename Fin.succ (allDegAlpha Q)
  set H₂ : MvPolynomial (Fin 4) K := rename Fin.castSucc (allDegAlpha Q)
  obtain ⟨y, hy⟩ := exists_ne_zero_dk1 hα
  have hy3 : (![y 0, y 1, y 2] : Fin 3 → K) = y := by funext i; fin_cases i <;> rfl
  have hyα : eval ![y 0, y 1, y 2] (allDegAlpha Q) ≠ 0 := by rw [hy3]; exact hy
  have hH₅ : H₅ ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval ![(1 - eval ![y 0, y 1, y 2] (allDegGamma Q)) /
      eval ![y 0, y 1, y 2] (allDegAlpha Q), y 0, y 1, y 2]) h0
    have hs : ((![(1 - eval ![y 0, y 1, y 2] (allDegGamma Q)) /
        eval ![y 0, y 1, y 2] (allDegAlpha Q), y 0, y 1, y 2] : Fin 4 → K) ∘ Fin.succ) =
        ![y 0, y 1, y 2] := by funext i; fin_cases i <;> rfl
    simp only [H₅, allDegA, map_add, map_mul, eval_rename, eval_X, hs, map_zero] at h
    have h0v : (![(1 - eval ![y 0, y 1, y 2] (allDegGamma Q)) /
        eval ![y 0, y 1, y 2] (allDegAlpha Q), y 0, y 1, y 2] : Fin 4 → K) 0 =
        (1 - eval ![y 0, y 1, y 2] (allDegGamma Q)) / eval ![y 0, y 1, y 2] (allDegAlpha Q) := rfl
    rw [h0v] at h
    field_simp [hyα] at h
    simp at h
  have hH₆ : H₆ ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval ![0, y 0, y 1, y 2]) h0
    rw [eval_rename_succ_dk1, map_zero] at h; exact hyα h
  have hH₂ : H₂ ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval ![y 0, y 1, y 2, 0]) h0
    rw [eval_rename_castSucc_dk1, map_zero] at h; exact hyα h
  set Gt : MvPolynomial (Fin 4) K := G₂ * H₅ * H₆ * H₂ with hGtdef
  have hGt0 : Gt ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hG₂ hH₅) hH₆) hH₂
  -- Product R of all nonzero `pG2Poly Q v₂` (`wt v₂ = 2`) and all nonzero `aDiffPoly Q r₁ r₂`
  set S_g : Finset (Vertex 4) := Finset.univ.filter (fun v ↦ Cube.weight v = 2 ∧ pG2Poly Q v ≠ 0)
  set S_a : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun r ↦ aDiffPoly Q r.1 r.2 ≠ 0)
  set R : MvPolynomial (Fin 4) K :=
    (∏ v ∈ S_g, pG2Poly Q v) * (∏ r ∈ S_a, aDiffPoly Q r.1 r.2) with hRdef
  have hR0 : R ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2.2)
    (Finset.prod_ne_zero_iff.mpr fun r hr ↦ (Finset.mem_filter.mp hr).2)
  -- Show R * Gt = 0 by checking every (x₁, x₂, x₃, ζ)
  have hRGt : R * Gt = 0 := by
    refine MvPolynomial.funext fun p ↦ ?_
    rw [map_zero]
    rw [← vec4_eta_dk1 p]
    by_cases hex : ∃ ζ₀ : K, eval ![p 0, p 1, p 2, ζ₀] Gt ≠ 0
    · obtain ⟨ζ₀, hζ₀⟩ := hex
      set p₀ : Fin 4 → K := ![p 0, p 1, p 2, ζ₀] with hp₀def
      simp only [hGtdef, map_mul] at hζ₀
      have hp2 := right_ne_zero_of_mul hζ₀
      have hp6 := right_ne_zero_of_mul (left_ne_zero_of_mul hζ₀)
      have hp5 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hζ₀))
      have hpG := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hζ₀))
      obtain ⟨hαp, hMp⟩ := hchart p₀ hpG
      have hgp : GenericPoleTriple Q (genericPoleX0 Q p₀) (p 0) (p 1) :=
        genericPoleTriple_genericPoleX0 Q p₀ hαp
      set z₀ := genericPoleX0 Q p₀
      obtain ⟨hDAe, _⟩ := layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgp (p 2)
      have hα123 : eval ![p 0, p 1, p 2] (allDegAlpha Q) ≠ 0 := by
        rw [eval_rename_castSucc_dk1] at hp2; exact hp2
      have hDA : layeredGradA Q z₀ (p 0) (p 1) (p 2) bot4V ≠ 0 := by rw [hDAe]; exact hα123
      have hgp' : layeredGradA Q z₀ (p 0) (p 1) (p 2) bot4V * layeredGradB Q z₀ (p 0) (p 1) (p 2) v₂0 -
          layeredGradB Q z₀ (p 0) (p 1) (p 2) bot4V * layeredGradA Q z₀ (p 0) (p 1) (p 2) v₂0 ≠ 0 := by
        rw [← eval_pG2Poly_genericPole hMA hΔ hW0R hgp (p 2) v₂0]; exact hMp
      have hgoodζ : ∃ ζ₁ : K, eval ![p 0, p 1, p 2, ζ₁] (allDegA Q) ≠ 0 ∧
          eval ![p 1, p 2, ζ₁] (allDegAlpha Q) ≠ 0 := by
        refine ⟨ζ₀, hp5, ?_⟩
        rw [eval_rename_succ_dk1] at hp6; exact hp6
      obtain ⟨bad, hbad⟩ := hpt z₀ (p 0) (p 1) (p 2) hgp hDA ⟨v₂0, hv₂0, hgp'⟩ hgoodζ
      refine eval_eq_zero_of_cofinite_last (R * Gt) (p 0) (p 1) (p 2) bad (fun ζ hζ ↦ ?_) (p 3)
      rw [map_mul]
      have hRζ : eval ![p 0, p 1, p 2, ζ] R = 0 := by
        rw [hRdef, map_mul, map_prod, map_prod]
        rcases hbad ζ hζ with ⟨v₂, hv₂, hgv₂, hev0⟩ | ⟨r₁, r₂, hane, hev0⟩
        · have hv_ne : pG2Poly Q v₂ ≠ 0 := by
            intro h0
            have h := congrArg (MvPolynomial.eval ![z₀, p 0, p 1, p 2]) h0
            rw [eval_pG2Poly_genericPole hMA hΔ hW0R hgp (p 2) v₂, map_zero] at h
            exact hgv₂ h
          have hmem : v₂ ∈ S_g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂, hv_ne⟩
          rw [Finset.prod_eq_zero hmem hev0, zero_mul]
        · have hr_ne : aDiffPoly Q r₁ r₂ ≠ 0 := by
            intro h0
            have h := congrArg (MvPolynomial.eval ![z₀, p 0, p 1, p 2]) h0
            rw [eval_aDiffPoly, map_zero] at h
            exact hane (sub_eq_zero.mp h)
          have hmem : (r₁, r₂) ∈ S_a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_ne⟩
          rw [Finset.prod_eq_zero hmem hev0, mul_zero]
      rw [hRζ, zero_mul]
    · push Not at hex
      rw [map_mul, hex (p 3), mul_zero]
  exact hR0 ((mul_eq_zero.mp hRGt).resolve_right hGt0)

/-! ### 5. Equal-`t` `AWeight3Reg` classification into Corner 1 (`|supp(a)| = 3`) and Corner 2 (`|supp(a)| = 4`) -/

/-- Corner 1 (`|supp(a)| = 3`): `a r₀ = 0`, all `k ≠ r₀` have `a k ≠ 0`, `δ k = 0`,
`G₂ (pairV k₁ k₂) = D₂ (pairV k₁ k₂) = 0` (`k₁, k₂ ≠ r₀`), and there exist `γ ≠ 0, γ₂` with
`a k * G₂ (pairV k r₀) = γ`, `a k * D₂ (pairV k r₀) = γ₂` for all `k ≠ r₀`, and `∑_{k ≠ r₀} (a k)⁻¹ = 0`. -/
def Corner1At (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : K) (r₀ : Fin 4) : Prop :=
  let a := fun r : Fin 4 ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q))
  let δ := fun k : Fin 4 ↦ eval (poleZ x) (pderiv (singV k) (pderiv top4V Q))
  let G₂ := fun v : Vertex 4 ↦ eval (poleZ x) (pderiv v (killVarBT top4V Q)) +
    f * eval (poleZ x) (pderiv v (pderiv top4V Q))
  let D₂ := fun v : Vertex 4 ↦ eval (poleZ x) (pderiv v (pderiv top4V Q))
  a r₀ = 0 ∧ (∀ k : Fin 4, k ≠ r₀ → a k ≠ 0 ∧ δ k = 0) ∧
  (∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → k₁ ≠ r₀ → k₂ ≠ r₀ →
    G₂ (pairV k₁ k₂) = 0 ∧ D₂ (pairV k₁ k₂) = 0) ∧
  (∃ γ γ₂ : K, γ ≠ 0 ∧
    (∀ k : Fin 4, k ≠ r₀ → a k * G₂ (pairV k r₀) = γ ∧ a k * D₂ (pairV k r₀) = γ₂) ∧
    ∑ k ∈ Finset.univ.erase r₀, (a k)⁻¹ = 0)

/-- Corner 2 (`|supp(a)| = 4`): all `a k ≠ 0`, all `δ k = 0`, and there exist `γ ≠ 0, γ₂` with
`a k * a m * G₂ (pairV k m) = γ` and `a k * a m * D₂ (pairV k m) = γ₂` for all `k ≠ m`. -/
def Corner2At (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : K) : Prop :=
  let a := fun r : Fin 4 ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q))
  let δ := fun k : Fin 4 ↦ eval (poleZ x) (pderiv (singV k) (pderiv top4V Q))
  let G₂ := fun v : Vertex 4 ↦ eval (poleZ x) (pderiv v (killVarBT top4V Q)) +
    f * eval (poleZ x) (pderiv v (pderiv top4V Q))
  let D₂ := fun v : Vertex 4 ↦ eval (poleZ x) (pderiv v (pderiv top4V Q))
  (∀ k : Fin 4, a k ≠ 0 ∧ δ k = 0) ∧
  (∃ γ γ₂ : K, γ ≠ 0 ∧
    ∀ k m : Fin 4, k ≠ m →
      a k * a m * G₂ (pairV k m) = γ ∧ a k * a m * D₂ (pairV k m) = γ₂)

private theorem pairV_comm_dk1 (i j : Fin 4) : pairV i j = pairV j i := by
  revert i j; decide

private theorem pairV_weight_dk1 (i j : Fin 4) (h : i ≠ j) : Cube.weight (pairV i j) = 2 := by
  revert i j h; decide

private theorem w2Miss_weight_dk1 (r s : Fin 4) (h : r < s) : Cube.weight (w2Miss r s) = 2 := by
  revert r s h; decide

private theorem w2Miss_apply_dk1 : ∀ r s : Fin 4, r < s → w2Miss r s r = false ∧ w2Miss r s s = false := by
  decide

private theorem eq_w2Miss_of_weight_two (v : Vertex 4) (hv : Cube.weight v = 2) :
    ∃ r s : Fin 4, r < s ∧ v = w2Miss r s := by
  revert v hv; decide

private theorem eq_pairV_of_weight_two (v : Vertex 4) (hv : Cube.weight v = 2) :
    ∃ i j : Fin 4, i < j ∧ v = pairV i j := by
  revert v hv; decide

private theorem poleCoef_eq_add_mul {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} (f ζ : K)
    (v : Vertex 4) :
    poleCoef Q x ζ v =
      (eval (poleZ x) (pderiv v (killVarBT top4V Q)) + f * eval (poleZ x) (pderiv v (pderiv top4V Q))) +
        (ζ - f) * eval (poleZ x) (pderiv v (pderiv top4V Q)) := by
  unfold poleCoef; ring

/-- **Branch I classification:** at any generic pole point `(x₀, x₁, x₂, x₃)` where `AWeight3Reg a`
holds and `g₂ ≠ 0`, EITHER there is a finite set `bad` such that every `ζ ∉ bad` kills an active
`pG2Poly Q v₂`, OR the point lies in `Corner1At` (for some `r₀`) or `Corner2At`!
(In particular, 100% of `|supp(a)| = 2` is killed immediately!) -/
theorem aWeight3Reg_cofinite_kill_or_corner [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    (hC : AllDegCandidate Q)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hg_ex : ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hgoodζ : ∃ ζ₀ : K, eval ![x₁, x₂, x₃, ζ₀] (allDegA Q) ≠ 0 ∧
      eval ![x₂, x₃, ζ₀] (allDegAlpha Q) ≠ 0)
    (hreg : AWeight3Reg (fun r ↦ eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 r) (pderiv top4V Q)))) :
    let x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
    let f : K := -layeredGradB Q x₀ x₁ x₂ x₃ bot4V / layeredGradA Q x₀ x₁ x₂ x₃ bot4V
    (∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
      ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
        layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
          layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0 ∧
        eval ![x₁, x₂, x₃, ζ] (pG2Poly Q v₂) = 0) ∨
    (∃ r₀ : Fin 4, Corner1At Q x f r₀) ∨
    Corner2At Q x f := by
  classical
  dsimp only
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃] with hxdef
  set DAb := layeredGradA Q x₀ x₁ x₂ x₃ bot4V with hDAb
  set DBb := layeredGradB Q x₀ x₁ x₂ x₃ bot4V with hDBb
  set f : K := -DBb / DAb with hfdef
  set a : Fin 4 → K := fun r ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) with hadef
  set δ : Fin 4 → K := fun k ↦ eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) with hδdef
  set G₂ : Vertex 4 → K := fun v ↦ eval (poleZ x) (pderiv v (killVarBT top4V Q)) +
    f * eval (poleZ x) (pderiv v (pderiv top4V Q)) with hG₂def
  set D₂ : Vertex 4 → K := fun v ↦ eval (poleZ x) (pderiv v (pderiv top4V Q)) with hD₂def
  -- Basic point setup
  obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  have hA0 : eval (poleZ x) (pderiv top4V Q) = 0 := by rw [hxdef, eval_poleZ_pderiv_top hMA]; exact hA0'
  have hB0 : eval (poleZ x) (killVarBT top4V Q) = 0 := by rw [hxdef, eval_poleZ_killVar hMA]; exact hB0'
  have hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0 := by
    rw [hxdef, eval_poleZ_layeredGradA]; exact hDA
  have hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
    rw [hxdef, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (by decide),
      ← hDAb, ← hDBb, hfdef]; field_simp [hDA]
  have hE1 : ∀ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) := by
    intro k
    have hw1 := weight1_fact_of_rev hC hΔ hW0 hW0R hgen x₃ hDA k
    rw [hxdef, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (singV_ne_top4V_dk1 k),
      hfdef]
    field_simp [hDA]; linear_combination hw1
  have hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) :=
    fun r ↦ poleGradE_lagW3_eq_neg_f hMA hΔ hW0R hT hgen x₃ hDA r
  -- Relation between G₂ v and g_v = DAb * DB v - DBb * DA v
  have hG₂_rel : ∀ v : Vertex 4, v ≠ top4V →
      DAb * G₂ v = DAb * layeredGradB Q x₀ x₁ x₂ x₃ v - DBb * layeredGradA Q x₀ x₁ x₂ x₃ v := by
    intro v hv
    simp only [hG₂def, hxdef, eval_poleZ_layeredGradB hMA _ _ _ _ _ hv, eval_poleZ_layeredGradA, hfdef]
    field_simp [hDA]; ring
  obtain ⟨v₂0, hv₂0, hgv₂0⟩ := hg_ex
  have hG₂_v₂0 : G₂ v₂0 ≠ 0 := by
    intro h0; apply hgv₂0
    have := hG₂_rel v₂0 (fun h ↦ by rw [h] at hv₂0; exact absurd hv₂0 (by decide))
    rw [h0, mul_zero] at this; exact this.symm
  -- Build finite bad set where A(x₁, x₂, x₃, ζ) = 0 or α(x₂, x₃, ζ) = 0 or ζ = f
  let qA : Polynomial K := aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegA Q)
  let qα : Polynomial K := aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegAlpha Q)
  have hqA_eval : ∀ z : K, qA.eval z = eval ![x₁, x₂, x₃, z] (allDegA Q) := by
    intro z; dsimp only [qA]
    induction (allDegA Q) using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]; fin_cases i <;> simp
  have hqα_eval : ∀ z : K, qα.eval z = eval ![x₂, x₃, z] (allDegAlpha Q) := by
    intro z; dsimp only [qα]
    induction (allDegAlpha Q) using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]; fin_cases i <;> simp
  obtain ⟨ζ₀, hζ₀A, hζ₀α⟩ := hgoodζ
  have hqA0 : qA ≠ 0 := fun h ↦ hζ₀A (by rw [← hqA_eval, h, Polynomial.eval_zero])
  have hqα0 : qα ≠ 0 := fun h ↦ hζ₀α (by rw [← hqα_eval, h, Polynomial.eval_zero])
  set bad0 : Finset K := insert f (qA.roots.toFinset ∪ qα.roots.toFinset) with hbad0def
  have hgood_of_not_bad0 : ∀ ζ : K, ζ ∉ bad0 →
      ζ ≠ f ∧ eval ![x₁, x₂, x₃, ζ] (allDegA Q) ≠ 0 ∧ eval ![x₂, x₃, ζ] (allDegAlpha Q) ≠ 0 := by
    intro ζ hζ
    refine ⟨fun heq ↦ hζ (by rw [heq]; exact Finset.mem_insert_self _ _), fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · exact hζ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqA0).mpr (by change qA.eval ζ = 0; rw [hqA_eval]; exact h0)))))
    · exact hζ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqα0).mpr (by change qα.eval ζ = 0; rw [hqα_eval]; exact h0)))))
  -- At EVERY ζ ∉ bad0, `equal_t_hfib_structure` gives `κ`!
  have hstruct : ∀ ζ : K, ζ ∉ bad0 →
      ∃ κ : K,
        (∀ r s : Fin 4, r < s →
          (κ = 0 ∨ a r = 0 ∨ a s = 0) → eval ![x₁, x₂, x₃, ζ] (pG2Poly Q (w2Miss r s)) = 0) ∧
        (∀ k : Fin 4, κ * a k * δ k = 0) ∧
        (∀ m k₁ k₂ : Fin 4, k₁ ≠ m → k₂ ≠ m →
          κ * (a k₁ * poleCoef Q x ζ (pairV k₁ m) - a k₂ * poleCoef Q x ζ (pairV k₂ m)) = 0) := by
    intro ζ hζ
    obtain ⟨hζf, hAζ, hαζ⟩ := hgood_of_not_bad0 ζ hζ
    obtain ⟨η, hN, hlim⟩ := exists_eta_of_aWeight3Reg (fun _ ↦ ζ) (fun _ ↦ hζf) hα hEb hE3 hreg
      v₂0 hv₂0 hG₂_v₂0
    set c : K := -eval ![x₂, x₃, ζ] (allDegBeta Q) / eval ![x₂, x₃, ζ] (allDegAlpha Q)
    have hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
        (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0 :=
      fun P h1 h2 ↦ topAt_eq_zero_of_topPropAt hMA hΔ (fun b ↦ hT b x₂ x₃) hαζ P h1 h2
    have hA_pZ : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) ≠ 0 := by
      rw [eval_poleZ_pderiv_top hMA]; exact hAζ
    obtain ⟨κ, hκh, hκδ, hκs⟩ := equal_t_hfib_structure hMA hcross x hA0 hB0 f ζ c hζf
      hα hEb hE1 hE3 hprof hA_pZ η hN hlim hreg
    refine ⟨κ, fun r s hrs hzero ↦ ?_, hκδ, fun m k₁ k₂ hk₁ hk₂ ↦ ?_⟩
    · have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
      have hh0 : eval (poleZ ![x₁, x₂, x₃, ζ]) (pderiv (w2Miss r s) (topAt c Q)) = 0 := by
        have h1 := hκh r s hrs
        rw [hx123] at h1
        simp only [hadef] at hzero
        rcases hzero with h | h | h <;> simp [h] at h1 <;> exact h1
      have hvt : w2Miss r s ≠ top4V := by
        have hw := w2Miss_weight_dk1 r s hrs
        intro h; rw [h] at hw; exact absurd hw (by decide)
      exact eval_pG2Poly_eq_zero_of_pderiv_topAt hMA x₁ x₂ x₃ ζ hαζ (w2Miss r s) hvt hh0
    · have h1 := hκs k₁ m hk₁
      have h2 := hκs k₂ m hk₂
      linear_combination h2 - h1
  -- Helper: if some `r₀` has `a r₀ = 0` AND some `v₂` with `v₂ r₀ = false` has `G₂ v₂ ≠ 0`, KILLED!
  have hkill_of_zero_a_active : ∀ r₀ : Fin 4, a r₀ = 0 →
      (∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧ v₂ r₀ = false ∧ G₂ v₂ ≠ 0) →
      ∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
        ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
          DAb * layeredGradB Q x₀ x₁ x₂ x₃ v₂ - DBb * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0 ∧
          eval ![x₁, x₂, x₃, ζ] (pG2Poly Q v₂) = 0 := by
    intro r₀ har₀ ⟨v₂, hv₂, hvr₀, hG₂v⟩
    obtain ⟨r, s, hrs, rfl⟩ := eq_w2Miss_of_weight_two v₂ hv₂
    have hmem : r = r₀ ∨ s = r₀ := w2Miss_false_imp_dk1 r s r₀ hrs hvr₀
    refine ⟨bad0, fun ζ hζ ↦ ?_⟩
    obtain ⟨κ, hκh, _, _⟩ := hstruct ζ hζ
    have hvt : w2Miss r s ≠ top4V := by intro h; rw [h] at hv₂; exact absurd hv₂ (by decide)
    refine ⟨w2Miss r s, hv₂, ?_, hκh r s hrs ?_⟩
    · rw [← hG₂_rel (w2Miss r s) hvt]; exact mul_ne_zero hDA hG₂v
    · rcases hmem with rfl | rfl
      · exact Or.inr (Or.inl har₀)
      · exact Or.inr (Or.inr har₀)
  -- Helper: if ANY `k` has `a k ≠ 0 ∧ δ k ≠ 0`, then `κ = 0` for all `ζ ∉ bad0`, KILLED!
  by_cases hδ_bad : ∃ k : Fin 4, a k ≠ 0 ∧ δ k ≠ 0
  · left
    obtain ⟨k, hak, hδk⟩ := hδ_bad
    obtain ⟨r, s, hrs, rfl⟩ := eq_w2Miss_of_weight_two v₂0 hv₂0
    refine ⟨bad0, fun ζ hζ ↦ ?_⟩
    obtain ⟨κ, hκh, hκδ, _⟩ := hstruct ζ hζ
    have hκ0 : κ = 0 := by
      have h := hκδ k
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hδk)).resolve_right hak
    exact ⟨w2Miss r s, hv₂0, hgv₂0, hκh r s hrs (Or.inl hκ0)⟩
  push Not at hδ_bad
  -- Helper: if ANY `(m, k₁, k₂)` has `a k₁ * G₂(k₁,m) ≠ a k₂ * G₂(k₂,m)` OR `a k₁ * D₂(k₁,m) ≠ a k₂ * D₂(k₂,m)`,
  -- then `κ = 0` for all but at most 1 extra `ζ`, KILLED!
  by_cases hrel_bad : ∃ m k₁ k₂ : Fin 4, k₁ ≠ m ∧ k₂ ≠ m ∧
      (a k₁ * G₂ (pairV k₁ m) ≠ a k₂ * G₂ (pairV k₂ m) ∨
        a k₁ * D₂ (pairV k₁ m) ≠ a k₂ * D₂ (pairV k₂ m))
  · left
    obtain ⟨m, k₁, k₂, hk₁, hk₂, hne⟩ := hrel_bad
    set c₀ : K := a k₁ * G₂ (pairV k₁ m) - a k₂ * G₂ (pairV k₂ m)
    set c₁ : K := a k₁ * D₂ (pairV k₁ m) - a k₂ * D₂ (pairV k₂ m)
    set bad1 : Finset K := insert (f - c₀ / c₁) bad0
    obtain ⟨r, s, hrs, rfl⟩ := eq_w2Miss_of_weight_two v₂0 hv₂0
    refine ⟨bad1, fun ζ hζ ↦ ?_⟩
    have hζ0 : ζ ∉ bad0 := fun h ↦ hζ (Finset.mem_insert_of_mem h)
    obtain ⟨κ, hκh, _, hκp⟩ := hstruct ζ hζ0
    have hlin : a k₁ * poleCoef Q x ζ (pairV k₁ m) - a k₂ * poleCoef Q x ζ (pairV k₂ m) =
        c₀ + (ζ - f) * c₁ := by
      rw [poleCoef_eq_add_mul f ζ, poleCoef_eq_add_mul f ζ]
      dsimp only [c₀, c₁, G₂, D₂]; ring
    have hlin_ne : c₀ + (ζ - f) * c₁ ≠ 0 := by
      intro h0
      by_cases hc1 : c₁ = 0
      · rw [hc1, mul_zero, add_zero] at h0
        rcases hne with h | h
        · exact h (sub_eq_zero.mp h0)
        · exact h (sub_eq_zero.mp hc1)
      · apply hζ
        refine Finset.mem_insert.mpr (Or.inl ?_)
        field_simp [hc1]; linear_combination h0
    have hκ0 : κ = 0 := by
      have h := hκp m k₁ k₂ hk₁ hk₂
      rw [hlin] at h
      exact (mul_eq_zero.mp h).resolve_right hlin_ne
    exact ⟨w2Miss r s, hv₂0, hgv₂0, hκh r s hrs (Or.inl hκ0)⟩
  push Not at hrel_bad
  -- Now we have: ∀ k, a k ≠ 0 → δ k = 0, AND ∀ m k₁ k₂ (k₁≠m, k₂≠m), a k₁ * G₂ = a k₂ * G₂ ∧ a k₁ * D₂ = a k₂ * D₂!
  -- Also recall `∑_{|v|=2} G₂ v = 0`!
  have hsumG₂ : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), G₂ v = 0 := by
    have hs := sum_g2_eq_zero_of_genericPole hMA hΔ hW0R hgen x₃ hDA
    have hmul : DAb * ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), G₂ v = 0 := by
      rw [Finset.mul_sum, ← hs]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hw : Cube.weight v = 2 := (Finset.mem_filter.mp hv).2
      exact hG₂_rel v (fun h ↦ by rw [h] at hw; exact absurd hw (by decide))
    exact (mul_eq_zero.mp hmul).resolve_left hDA
  -- Split by whether all 4 `a k` are nonzero (`Corner2At`) or some `a r₀ = 0`!
  by_cases hall_a : ∀ k : Fin 4, a k ≠ 0
  · right; right
    refine ⟨fun k ↦ ⟨hall_a k, hδ_bad k (hall_a k)⟩, ?_⟩
    set γ : K := a 0 * a 1 * G₂ (pairV 0 1)
    set γ₂ : K := a 0 * a 1 * D₂ (pairV 0 1)
    have hconst : ∀ k m : Fin 4, k ≠ m →
        a k * a m * G₂ (pairV k m) = γ ∧ a k * a m * D₂ (pairV k m) = γ₂ := by
      have hstep : ∀ m k₁ k₂ : Fin 4, k₁ ≠ m → k₂ ≠ m →
          a k₁ * a m * G₂ (pairV k₁ m) = a k₂ * a m * G₂ (pairV k₂ m) ∧
          a k₁ * a m * D₂ (pairV k₁ m) = a k₂ * a m * D₂ (pairV k₂ m) := by
        intro m k₁ k₂ hk₁ hk₂
        obtain ⟨hG, hD⟩ := hrel_bad m k₁ k₂ hk₁ hk₂
        exact ⟨by linear_combination a m * hG, by linear_combination a m * hD⟩
      intro k m hkm
      have h01 : ∀ u : Fin 4, u ≠ 0 →
          a 0 * a u * G₂ (pairV 0 u) = γ ∧ a 0 * a u * D₂ (pairV 0 u) = γ₂ := by
        intro u hu
        have := hstep 0 u 1 hu (by decide)
        rw [pairV_comm_dk1 u 0, pairV_comm_dk1 1 0] at this
        exact ⟨by linear_combination this.1, by linear_combination this.2⟩
      by_cases hk0 : k = 0
      · subst hk0; exact h01 m hkm.symm
      · by_cases hm0 : m = 0
        · subst hm0; rw [pairV_comm_dk1 k 0]
          have := h01 k hk0
          exact ⟨by linear_combination this.1, by linear_combination this.2⟩
        · have h1 := hstep m k 0 hkm (Ne.symm hm0)
          have h2 := h01 m hm0
          exact ⟨by linear_combination h1.1 + h2.1, by linear_combination h1.2 + h2.2⟩
    have hγne : γ ≠ 0 := by
      intro hγ0
      obtain ⟨i, j, hij, rfl⟩ := eq_pairV_of_weight_two v₂0 hv₂0
      have h := (hconst i j (ne_of_lt hij)).1
      rw [hγ0] at h
      exact hG₂_v₂0 ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (hall_a i) (hall_a j)))
    exact ⟨γ, γ₂, hγne, hconst⟩
  · push Not at hall_a
    obtain ⟨r₀, har₀⟩ := hall_a
    -- Check if there is a second zero `a r₁ = 0` (`r₁ ≠ r₀`): then `|supp(a)| ≤ 2`, KILLED!
    by_cases hsecond : ∃ r₁ : Fin 4, r₁ ≠ r₀ ∧ a r₁ = 0
    · left
      obtain ⟨r₁, hr₁ne, har₁⟩ := hsecond
      -- Can BOTH r₀ and r₁ belong to EVERY active v₂? Only ONE weight-2 vertex contains both r₀ and r₁,
      -- namely `pairV r₀ r₁`! Since `∑ G₂ = 0` and `G₂ ≠ 0`, some active `v₂ ≠ pairV r₀ r₁`,
      -- so `v₂ r₀ = false` or `v₂ r₁ = false`!
      have hex_other : ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
          (v₂ r₀ = false ∨ v₂ r₁ = false) ∧ G₂ v₂ ≠ 0 := by
        by_contra hnone; push Not at hnone
        have honly : ∀ v : Vertex 4, Cube.weight v = 2 → v ≠ pairV r₀ r₁ → G₂ v = 0 := by
          intro v hv hne
          have hf : v r₀ = false ∨ v r₁ = false := wt2_ne_pairV_false_dk1 v r₀ r₁ hv hr₁ne hne
          exact hnone v hv hf
        have hpair_mem : pairV r₀ r₁ ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairV_weight_dk1 r₀ r₁ hr₁ne.symm⟩
        rw [Finset.sum_eq_single (pairV r₀ r₁)] at hsumG₂
        · by_cases hv0eq : v₂0 = pairV r₀ r₁
          · rw [hv0eq] at hG₂_v₂0; exact hG₂_v₂0 hsumG₂
          · exact hG₂_v₂0 (honly v₂0 hv₂0 hv0eq)
        · intro v hv hne; exact honly v (Finset.mem_filter.mp hv).2 hne
        · intro hm; exact absurd hpair_mem hm
      obtain ⟨v₂, hv₂, hmiss, hG₂v⟩ := hex_other
      rcases hmiss with h0 | h1
      · exact hkill_of_zero_a_active r₀ har₀ ⟨v₂, hv₂, h0, hG₂v⟩
      · exact hkill_of_zero_a_active r₁ har₁ ⟨v₂, hv₂, h1, hG₂v⟩
    · push Not at hsecond
      -- Exactly |supp(a)| = 3: `a r₀ = 0` and `∀ k ≠ r₀, a k ≠ 0`!
      by_cases hact_miss : ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧ v₂ r₀ = false ∧ G₂ v₂ ≠ 0
      · exact Or.inl (hkill_of_zero_a_active r₀ har₀ hact_miss)
      · push Not at hact_miss
        right; left; refine ⟨r₀, har₀, fun k hk ↦ ⟨hsecond k hk, hδ_bad k (hsecond k hk)⟩, ?_, ?_⟩
        · intro k₁ k₂ hk₁₂ hk₁ hk₂
          have hv2 : Cube.weight (pairV k₁ k₂) = 2 := pairV_weight_dk1 k₁ k₂ hk₁₂
          have hmf : pairV k₁ k₂ r₀ = false := by
            simp only [pairV, decide_eq_false_iff_not]; push Not; exact ⟨hk₁.symm, hk₂.symm⟩
          have hG0 : G₂ (pairV k₁ k₂) = 0 := hact_miss (pairV k₁ k₂) hv2 hmf
          have hD0 : D₂ (pairV k₁ k₂) = 0 := by
            have := (hrel_bad k₂ k₁ r₀ hk₁₂ hk₂.symm).2
            rw [har₀, zero_mul] at this
            exact (mul_eq_zero.mp this).resolve_left (hsecond k₁ hk₁)
          exact ⟨hG0, hD0⟩
        · -- Pick any k₀ ≠ r₀ to define γ, γ₂
          obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 4, k₀ ≠ r₀ := by fin_cases r₀ <;> decide
          set γ : K := a k₀ * G₂ (pairV k₀ r₀)
          set γ₂ : K := a k₀ * D₂ (pairV k₀ r₀)
          have hconst : ∀ k : Fin 4, k ≠ r₀ →
              a k * G₂ (pairV k r₀) = γ ∧ a k * D₂ (pairV k r₀) = γ₂ :=
            fun k hk ↦ hrel_bad r₀ k k₀ hk hk₀
          have hγne : γ ≠ 0 := by
            intro hγ0
            have hvr0 : v₂0 r₀ = true := by
              cases h : v₂0 r₀
              · exact absurd (hact_miss v₂0 hv₂0 h) hG₂_v₂0
              · rfl
            obtain ⟨k, hk, hveq⟩ : ∃ k : Fin 4, k ≠ r₀ ∧ v₂0 = pairV k r₀ :=
              wt2_true_eq_pairV_dk1 v₂0 r₀ hv₂0 hvr0
            have h := (hconst k hk).1
            rw [hγ0, ← hveq] at h
            exact hG₂_v₂0 ((mul_eq_zero.mp h).resolve_left (hsecond k hk))
          have hinv_sum : ∑ k ∈ Finset.univ.erase r₀, (a k)⁻¹ = 0 := by
            have hsum_eq : ∑ k ∈ Finset.univ.erase r₀, G₂ (pairV k r₀) = 0 := by
              rw [← hsumG₂]
              symm
              rw [← Finset.sum_subset (s₁ := (Finset.univ.erase r₀).image (fun k ↦ pairV k r₀))]
              · rw [Finset.sum_image]
                intro k₁ hk₁ k₂ hk₂ heq
                have h1 := (Finset.mem_erase.mp hk₁).1
                have h2 := (Finset.mem_erase.mp hk₂).1
                exact pairV_inj_right_dk1 k₁ k₂ r₀ h1 h2 heq
              · intro v hv
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  pairV_weight_dk1 k r₀ (Finset.mem_erase.mp hk).1⟩
              · intro v hv hnot
                have hw2 := (Finset.mem_filter.mp hv).2
                by_cases hvr : v r₀ = false
                · exact hact_miss v hw2 hvr
                · exfalso
                  have hvr' : v r₀ = true := by cases h : v r₀ <;> simp_all
                  obtain ⟨k, hk, rfl⟩ : ∃ k : Fin 4, k ≠ r₀ ∧ v = pairV k r₀ :=
                    wt2_true_eq_pairV_dk1 v r₀ hw2 hvr'
                  exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
            have hmul : γ * ∑ k ∈ Finset.univ.erase r₀, (a k)⁻¹ = 0 := by
              rw [Finset.mul_sum, ← hsum_eq]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkne := (Finset.mem_erase.mp hk).1
              have hak := hsecond k hkne
              rw [← (hconst k hkne).1]
              field_simp [hak]
            exact (mul_eq_zero.mp hmul).resolve_left hγne
          exact ⟨γ, γ₂, hγne, hconst, hinv_sum⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
