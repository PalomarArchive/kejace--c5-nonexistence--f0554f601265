module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleR2Defect
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2LayerSum
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PureLag12
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1GoodExt

/-!
# World II, stratum `(1,1)`: the case `r ≥ 2` of the pair `(1,2)` is empty (lane N11K)

**`hypN11Pair12R2`** (kernel-checked) discharges `HypN11Pair12R2 K`, the last input of
`HypWorldIIN11` after lane N11J, and **`hypWorldIIN11 : HypWorldIIN11 K`** follows with
`hypWorldIIN11_of_r2`.

Proof (§15.13 of `docs/conjectures/o1-branch2-world2.md`). With `r ≥ 2` the gradient of
`botTopDisc Q` vanishes along the middle layer family, so `G ≡ 0` on the generic pole families of
`Q` and of `REV Q`, and lane N11H's `layeredGradA_R1_shape_of_degHyp` gives the shape (R1) of
`∇(∂_top Q)` at the generic pole points of `Q`, and (applied to `REV Q` and transported through
`complementPoly`) the shape (R1) of `∇(∂_bot Q)` at the layered points with top value
`τ = −β/α`. The two families are parametrized by the middle triple `m` (`clear_genericPole`).
The weight-1 layer sum (`layer1_sum_layeredGradA`) identifies the coefficients `ψ′` and `φ′` of
the pole shape with `W₂(REV Q)(m)/α` and `W₂(Q)(m)/α`, nonzero for generic `m`
(`wronskian2_ne_zero_and_gradX_ne_zero_of_N1`). At a common generic `m` all hypotheses of
`false_of_poleR2` (`World2N1N1PoleR2Defect`) hold.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.PoleJetGood

variable {K : Type*} [Field K]

/-! ### Profiles -/

private theorem wt5_eq_m (v : Vertex 4) : (weightFin5 v : ℕ) = Cube.weight v := by
  revert v; decide

theorem topProfile_eq_wt (a b c d t : K) :
    topProfile a b c (fun _ ↦ d) t = fun v ↦ (![a, b, c, d, t] : Fin 5 → K) (weightFin5 v) := by
  funext v
  have hw : Cube.weight v = (weightFin5 v : ℕ) := (wt5_eq_m v).symm
  unfold topProfile
  generalize weightFin5 v = k at hw
  fin_cases k <;> simp_all

theorem poleZ_eq (a b c d : K) : poleZ ![a, b, c, d] = topProfile a b c (fun _ ↦ d) 0 := by
  rw [topProfile_eq_wt]; rfl

private theorem eval_aeval_r2m {σ τ : Type*} (g : σ → MvPolynomial τ K) (F : MvPolynomial σ K)
    (M : τ → K) : eval M (aeval g F) = eval (fun v ↦ eval M (g v)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p v ih => simp only [map_mul, ih, aeval_X, eval_X]

private theorem eval_allDegA_m (P : MvPolynomial (Vertex 4) K) (a b c d : K) :
    eval ![a, b, c, d] (allDegA P) =
      eval ![b, c, d] (allDegAlpha P) * a + eval ![b, c, d] (allDegGamma P) := by
  have hs : ((![a, b, c, d] : Fin 4 → K) ∘ Fin.succ) = ![b, c, d] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

/-! ### The weight-1 layer sum of `∇(∂_top P)` -/

/-- **Weight-1 layer sum.** -/
theorem layer1_sum_layeredGradA [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (y₀ y₁ y₂ y₃ : K) :
    ∑ v, (if Cube.weight v = 1 then (1 : K) else 0) * layeredGradA P y₀ y₁ y₂ y₃ v =
      eval ![y₁, y₂, y₃] (pderiv 0 (allDegAlpha P)) * y₀ +
        eval ![y₁, y₂, y₃] (pderiv 0 (allDegGamma P)) := by
  classical
  set W := topProfile y₀ y₁ y₂ (fun _ ↦ y₃) 0 with hW
  set σ : Vertex 4 → K := fun v ↦ if Cube.weight v = 1 then 1 else 0 with hσ
  set e : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0 with he
  set m : Fin 3 → K := ![y₁, y₂, y₃] with hm
  have hp : path2R2 (pderiv top4V P) W σ 0 =
      Polynomial.C y₀ * path2R2 (allDegAlpha P) m e 0 + path2R2 (allDegGamma P) m e 0 := by
    apply Polynomial.funext
    intro ε
    rw [eval_path2R2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_path2R2,
      eval_path2R2]
    have h1 : (fun v ↦ W v + ε * σ v + ε ^ 2 * (0 : Vertex 4 → K) v) =
        topProfile y₀ (y₁ + ε) y₂ (fun _ ↦ y₃) 0 := by
      funext v
      simp only [hW, hσ, topProfile, Pi.zero_apply, mul_zero, add_zero]
      split_ifs <;> simp_all
    have h2 : (fun i ↦ m i + ε * e i + ε ^ 2 * (0 : Fin 3 → K) i) = ![y₁ + ε, y₂, y₃] := by
      funext i; fin_cases i <;> simp [hm, he]
    rw [h1, h2, topProfile_eq_wt, eval_pderiv_top4V_layer_allDeg hMA]
    have h3 : (![(![y₀, y₁ + ε, y₂, y₃, 0] : Fin 5 → K) 0, (![y₀, y₁ + ε, y₂, y₃, 0] : Fin 5 → K) 1,
        (![y₀, y₁ + ε, y₂, y₃, 0] : Fin 5 → K) 2, (![y₀, y₁ + ε, y₂, y₃, 0] : Fin 5 → K) 3] :
          Fin 4 → K) = ![y₀, y₁ + ε, y₂, y₃] := by
      funext i; fin_cases i <;> rfl
    rw [h3, eval_allDegA_m]
    ring
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff 1) hp
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul] at hc
  rw [(coeff_zero_one_path2R2 _ _ _ _).2, (coeff_zero_one_path2R2 _ _ _ _).2,
    (coeff_zero_one_path2R2 _ _ _ _).2] at hc
  have hsum : ∀ F : MvPolynomial (Fin 3) K, ∑ i, e i * eval m (pderiv i F) = eval m (pderiv 0 F) := by
    intro F
    rw [Fin.sum_univ_three]
    simp [he]
  rw [hsum, hsum] at hc
  simp only [layeredGradA, hW, hσ, ite_mul, one_mul, zero_mul] at hc ⊢
  linear_combination hc

/-! ### `complementPoly` -/

private theorem vc_inj : Function.Injective (vertexComplement : Vertex 4 → Vertex 4) :=
  fun a b h ↦ by rw [← vertexComplement_involutive a, h, vertexComplement_involutive]

private theorem vc_bot : vertexComplement (bot4V : Vertex 4) = top4V := by decide

private theorem pderiv_rename_vc (u : Vertex 4) (F : MvPolynomial (Vertex 4) K) :
    pderiv (vertexComplement u) (rename vertexComplement F) =
      rename vertexComplement (pderiv u F) :=
  pderiv_rename vc_inj u F

/-- `∇(∂_top REV Q)` is `∇(∂_bot Q)` at the complemented profile. -/
theorem layeredGradA_complementPoly (Q : MvPolynomial (Vertex 4) K) (y₀ y₁ y₂ y₃ : K)
    (w : Vertex 4) :
    layeredGradA (complementPoly Q) y₀ y₁ y₂ y₃ (vertexComplement w) =
      eval (topProfile y₀ y₁ y₂ (fun _ ↦ y₃) 0 ∘ vertexComplement)
        (pderiv w (pderiv bot4V Q)) := by
  unfold layeredGradA complementPoly
  rw [← vc_bot, pderiv_rename_vc, pderiv_rename_vc, eval_rename]

theorem eval_pderiv_top_complementPoly (Q : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
    eval f (pderiv top4V (complementPoly Q)) = eval (f ∘ vertexComplement) (pderiv bot4V Q) := by
  unfold complementPoly
  rw [← vc_bot, pderiv_rename_vc, eval_rename]

private theorem wt5_vc (v : Vertex 4) : weightFin5 (vertexComplement v) = Fin.rev (weightFin5 v) := by
  revert v; decide

/-- The complemented REV profile agrees with `(Z, top = τ)` off the bottom. -/
theorem revProfile_eq (a b c d τ : K) (v : Vertex 4) (hv : v ≠ bot4V) :
    (topProfile τ d c (fun _ ↦ b) 0 ∘ vertexComplement) v =
      update (poleZ ![a, b, c, d]) top4V τ v := by
  simp only [comp_apply, topProfile_eq_wt, wt5_vc, poleZ]
  by_cases ht : v = top4V
  · subst ht; simp
  · rw [update_of_ne ht]
    unfold poleZ
    have h0 : weightFin5 v ≠ 0 := fun h ↦ hv (by
      have := (wt5_eq_m v).symm; rw [h] at this; revert this; revert v; decide)
    have h4 : weightFin5 v ≠ 4 := fun h ↦ ht ((weightFin5_eq_four_iff v).mp h)
    generalize weightFin5 v = k at h0 h4
    fin_cases k <;> simp_all

/-! ### The generic pole family, parametrized by the middle triple -/

/-- **Clearing the generic pole family.** -/
theorem clear_genericPole [CharZero K] {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P = 0)
    (hW0R : wronskian0 (complementPoly P) = 0) (M : MvPolynomial (Fin 4) K)
    (hM : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M = 0) :
    ∃ H : MvPolynomial (Fin 3) K, H ≠ 0 ∧ ∀ m : Fin 3 → K, eval m H ≠ 0 →
      eval m (allDegAlpha P) ≠ 0 ∧
        eval ![-eval m (allDegGamma P) / eval m (allDegAlpha P), m 0, m 1, m 2] M ≠ 0 := by
  classical
  set α := allDegAlpha P
  obtain ⟨n, H, hH⟩ := exists_cleared_mv α
    (![-allDegGamma P, X 0 * α, X 1 * α, X 2 * α] : Fin 4 → MvPolynomial (Fin 3) K) M
  have hpt : ∀ m : Fin 3 → K, eval m α ≠ 0 →
      (fun s ↦ eval m ((![-allDegGamma P, X 0 * α, X 1 * α, X 2 * α] :
        Fin 4 → MvPolynomial (Fin 3) K) s) / eval m α) =
        ![-eval m (allDegGamma P) / eval m α, m 0, m 1, m 2] := by
    intro m hm
    funext s
    fin_cases s <;> simp [hm]
  refine ⟨α * H, ?_, fun m hm ↦ ?_⟩
  · push_neg at hM
    obtain ⟨y₀, y₁, y₂, y₃, hg, hMy⟩ := hM
    obtain ⟨t₀, ht₀, hx0⟩ := hg
    have hs1 : pjSlice (3 : Fin 4) ![y₀, y₁, y₂, y₃] M ≠ 0 := by
      intro h0
      have := pjSlice_eval (3 : Fin 4) ![y₀, y₁, y₂, y₃] M y₃
      have e : update (![y₀, y₁, y₂, y₃] : Fin 4 → K) 3 y₃ = ![y₀, y₁, y₂, y₃] := by
        funext i; fin_cases i <;> rfl
      rw [h0, Polynomial.eval_zero, e] at this
      exact hMy this.symm
    have hs2 : pjSlice (2 : Fin 3) ![y₁, y₂, t₀] α ≠ 0 := by
      intro h0
      have := pjSlice_eval (2 : Fin 3) ![y₁, y₂, t₀] α t₀
      have e : update (![y₁, y₂, t₀] : Fin 3 → K) 2 t₀ = ![y₁, y₂, t₀] := by
        funext i; fin_cases i <;> rfl
      rw [h0, Polynomial.eval_zero, e] at this
      exact ht₀ this.symm
    obtain ⟨t, ht⟩ := (infinite_setOf_eval_ne (mul_ne_zero hs1 hs2)).nonempty
    simp only [Set.mem_setOf_eq, Polynomial.eval_mul, pjSlice_eval] at ht
    have e1 : update (![y₀, y₁, y₂, y₃] : Fin 4 → K) 3 t = ![y₀, y₁, y₂, t] := by
      funext i; fin_cases i <;> rfl
    have e2 : update (![y₁, y₂, t₀] : Fin 3 → K) 2 t = ![y₁, y₂, t] := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2] at ht
    have hαt : eval ![y₁, y₂, t] α ≠ 0 := right_ne_zero_of_mul ht
    have hMt : eval ![y₀, y₁, y₂, t] M ≠ 0 := left_ne_zero_of_mul ht
    have hA := (allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R ⟨t₀, ht₀, hx0⟩ t).1
    rw [eval_allDegA_m] at hA
    have hy₀ : -eval ![y₁, y₂, t] (allDegGamma P) / eval ![y₁, y₂, t] α = y₀ := by
      field_simp; linear_combination -hA
    intro h0
    have h1 := congrArg (MvPolynomial.eval ![y₁, y₂, t]) h0
    rw [map_mul, hH _ hαt, hpt _ hαt, map_zero] at h1
    have h2 : (![-eval ![y₁, y₂, t] (allDegGamma P) / eval ![y₁, y₂, t] α,
        (![y₁, y₂, t] : Fin 3 → K) 0, (![y₁, y₂, t] : Fin 3 → K) 1,
        (![y₁, y₂, t] : Fin 3 → K) 2] : Fin 4 → K) = ![y₀, y₁, y₂, t] := by
      rw [hy₀]; rfl
    rw [h2] at h1
    exact mul_ne_zero hαt (mul_ne_zero (pow_ne_zero _ hαt) hMt) h1
  · rw [map_mul] at hm
    have hαm := left_ne_zero_of_mul hm
    have hHm := right_ne_zero_of_mul hm
    rw [hH _ hαm, hpt _ hαm] at hHm
    exact ⟨hαm, right_ne_zero_of_mul hHm⟩

/-! ### `G ≡ 0` when `r ≥ 2` -/

theorem layeredGradG_eq_zero_of_r2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hr : 2 ≤ globalMinOrderBT h) :
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ u : Vertex 4,
      layeredGradG P x₀ x₁ x₂ x₃ u = 0 := by
  have hd (m : Fin 3 → K) (u : Vertex 4) : eval (midProf m) (pderiv u (botTopDisc P)) = 0 := by
    have h1 := homogPartBT_lt_globalMinOrderBT_eq_zero h (k := 1) (by omega) m
    have hc := congrArg (fun R ↦ R.coeff (Finsupp.single u 1)) h1
    simp only [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero] at hc
    rw [if_pos (by simp), coeff_single_shiftPolyBT] at hc
    exact hc
  intro x₀ x₁ x₂ x₃ hg u
  have hpole := poleTriple_of_genericPoleTriple h.multiAffine hΔ hW0R hg
  rw [layeredGradG_eq_eval_pderiv_botTopDisc_midProf h.multiAffine x₀ x₁ x₂ x₃
    (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃)]
  exact hd _ u

/-! ### Wronskians -/

private theorem pderiv_rename_rev (i : Fin 3) (p : MvPolynomial (Fin 3) K) :
    pderiv (Fin.rev i) (rename Fin.rev p) = rename Fin.rev (pderiv i p) :=
  pderiv_rename Fin.rev_injective i p

theorem wronskian2_complementPoly_eq (Q : MvPolynomial (Vertex 4) K) :
    wronskian2 (complementPoly Q) = rename Fin.rev
      (allDegAlpha Q * pderiv 0 (allDegGamma Q) - allDegGamma Q * pderiv 0 (allDegAlpha Q)) := by
  unfold wronskian2
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly]
  have h2 : (2 : Fin 3) = Fin.rev 0 := rfl
  rw [h2, pderiv_rename_rev, pderiv_rename_rev, map_sub, map_mul, map_mul]

private theorem eval_rev3 (p : MvPolynomial (Fin 3) K) (a b c : K) :
    eval ![a, b, c] (rename Fin.rev p) = eval ![c, b, a] p := by
  rw [eval_rename, show ((![a, b, c] : Fin 3 → K) ∘ Fin.rev) = ![c, b, a] from
    funext fun i ↦ by fin_cases i <;> rfl]

/-! ### Vertex bookkeeping for the pair `(1,2)` -/

private theorem pair12_b : ∀ b : Vertex 4, b ≠ vx4 [0,2] → Cube.weight b = 2 → b 1 = false →
    b 2 = true → b = vx4 [2,3] := by decide

private theorem pair21_b : ∀ b : Vertex 4, b ≠ vx4 [1,3] → Cube.weight b = 2 → b 2 = false →
    b 1 = true → b = vx4 [0,1] := by decide

private theorem vc_conds : ∀ w : Vertex 4, w ≠ top4V → w ≠ vx4 [0,2,3] → w ≠ vx4 [0,2] →
    w ≠ vx4 [2,3] → vertexComplement w ≠ bot4V ∧ vertexComplement w ≠ singV 1 ∧
      vertexComplement w ≠ vx4 [1,3] ∧ vertexComplement w ≠ vx4 [0,1] := by decide

private theorem vc_facts : vertexComplement (vx4 [0,2]) = vx4 [1,3] ∧
    vertexComplement (vx4 [2,3]) = vx4 [0,1] ∧ vertexComplement (vx4 [0,2,3]) = singV 1 := by
  decide

private theorem singV2 : singV 2 = vx4 [2] := by decide

private theorem sigma_facts :
    Cube.weight (bot4V : Vertex 4) ≠ 1 ∧ Cube.weight (vx4 [2]) = 1 ∧ Cube.weight (vx4 [0,2]) ≠ 1 ∧
      Cube.weight (vx4 [2,3]) ≠ 1 ∧ Cube.weight (singV 1) = 1 ∧ Cube.weight (vx4 [1,3]) ≠ 1 ∧
      Cube.weight (vx4 [0,1]) ≠ 1 ∧ Cube.weight (top4V : Vertex 4) ≠ 1 := by decide

private theorem dist_facts :
    bot4V ≠ vx4 [2] ∧ bot4V ≠ vx4 [0,2] ∧ bot4V ≠ vx4 [2,3] ∧ vx4 [2] ≠ vx4 [0,2] ∧
      vx4 [2] ≠ vx4 [2,3] ∧ vx4 [0,2] ≠ vx4 [2,3] ∧ bot4V ≠ singV 1 ∧ bot4V ≠ vx4 [1,3] ∧
      bot4V ≠ vx4 [0,1] ∧ singV 1 ≠ vx4 [1,3] ∧ singV 1 ≠ vx4 [0,1] ∧ vx4 [1,3] ≠ vx4 [0,1] := by
  decide

private theorem poleZ_midProf (a b c d : K) (v : Vertex 4) (hb : v ≠ bot4V) (ht : v ≠ top4V) :
    poleZ ![a, b, c, d] v = midProf ![b, c, d] v := by
  unfold poleZ midProf
  have h0 : weightFin5 v ≠ 0 := fun h ↦ hb ((weightFin5_eq_zero_iff v).mp h)
  have h4 : weightFin5 v ≠ 4 := fun h ↦ ht ((weightFin5_eq_four_iff v).mp h)
  generalize weightFin5 v = k at h0 h4
  fin_cases k <;> simp_all

/-! ### The theorem -/

/-- **Kernel-checked: `HypN11Pair12R2`.** The `(1,1)` stratum at the pair `(1,2)` with
`2 ≤ globalMinOrderBT` is empty. -/
theorem hypN11Pair12R2 [IsAlgClosed K] [CharZero K] : HypN11Pair12R2 K := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother' hr
  classical
  have h := (allDegCandidate_of_isBHCCPoly hQ).1
  have hQR : IsBHCCPoly (complementPoly Q) := isBHCCPoly_complementPoly_iff.mpr hQ
  have hR := (allDegCandidate_of_isBHCCPoly hQR).1
  have hMA := h.multiAffine
  have hMAR := hR.multiAffine
  have hαR : allDegAlpha (complementPoly Q) ≠ 0 := fun h0 ↦ hα
    (rename_injective _ Fin.rev_injective (by rw [← allDegAlpha_complementPoly, h0, map_zero]))
  have hΔR : allDegDisc (complementPoly Q) = 0 := by rw [allDegDisc_complementPoly, hΔ, map_zero]
  have hWRR : wronskian0 (complementPoly (complementPoly Q)) = 0 := by
    rw [complementPoly_involutive]; exact hW
  have hregRR : splitRegPoly (complementPoly (complementPoly Q)) ≠ 0 := by
    rw [complementPoly_involutive]; exact hreg
  have hn₀R : clearedGradY (complementPoly (complementPoly Q)) (lagW3 1) ≠ 0 := by
    rw [complementPoly_involutive]; exact hn₀
  have hotherR : ∀ n : Fin 4, n ≠ 1 →
      clearedGradY (complementPoly (complementPoly Q)) (lagW3 n) = 0 := by
    rw [complementPoly_involutive]; exact hother
  have hrR : 2 ≤ globalMinOrderBT hR := by rw [globalMinOrderBT_complementPoly h hR]; exact hr
  have hG := layeredGradG_eq_zero_of_r2 h hΔ hWR hr
  have hGR := layeredGradG_eq_zero_of_r2 hR hΔR hWRR hrR
  -- (R1) for `Q` and for `REV Q`
  obtain ⟨b, cp, M, hbv, hb2, hb0, hb1, -, hcp, hM, hpt⟩ :=
    layeredGradA_R1_shape_of_degHyp hQ hα hΔ hWR hreg hregR hn₀ hother hn₀' hother'
      (v := vx4 [0,2]) (by decide) (by decide) (by decide)
      (fun x₀ x₁ x₂ x₃ hg ↦ hG x₀ x₁ x₂ x₃ hg _)
  obtain rfl := pair12_b b hbv hb2 hb0 hb1
  obtain ⟨bR, _cpR, MR, hbvR, hb2R, hb0R, hb1R, -, -, hMR, hptR⟩ :=
    layeredGradA_R1_shape_of_degHyp hQR hαR hΔR hWRR hregR hregRR hn₀' hother' hn₀R hotherR
      (v := vx4 [1,3]) (by decide) (by decide) (by decide)
      (fun x₀ x₁ x₂ x₃ hg ↦ hGR x₀ x₁ x₂ x₃ hg _)
  obtain rfl := pair21_b bR hbvR hb2R hb0R hb1R
  -- the generic polynomials
  obtain ⟨HQ, hHQ0, hHQ⟩ := clear_genericPole hΔ hWR M hM
  obtain ⟨HR, hHR0, hHR⟩ := clear_genericPole hΔR hWRR MR hMR
  have hW2 := (wronskian2_ne_zero_and_gradX_ne_zero_of_N1 hMA h.consistent hΔ hreg 1 hn₀
    hother).2.1
  have hW2R := (wronskian2_ne_zero_and_gradX_ne_zero_of_N1 hMAR hR.consistent hΔR hregR 2 hn₀'
    hother').2.1
  set W2γ := allDegAlpha Q * pderiv 0 (allDegGamma Q) - allDegGamma Q * pderiv 0 (allDegAlpha Q)
    with hW2γdef
  have hW2γ : W2γ ≠ 0 := fun h0 ↦ hW2R (by rw [wronskian2_complementPoly_eq, ← hW2γdef, h0, map_zero])
  set A1p : MvPolynomial (Fin 3) K :=
    aeval (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (clearedA1 Q) with hA1pdef
  have hA1pev : ∀ m : Fin 3 → K, eval m A1p = eval ![0, m 0, m 1, m 2] (clearedA1 Q) := by
    intro m
    rw [hA1pdef, eval_aeval_r2m, show (fun v ↦ eval m ((![0, X 0, X 1, X 2] :
      Fin 4 → MvPolynomial (Fin 3) K) v)) = ![0, m 0, m 1, m 2] from
        funext fun i ↦ by fin_cases i <;> simp]
  have hA1p : A1p ≠ 0 := by
    obtain ⟨y, hy⟩ : ∃ y : Fin 4 → K, eval y (splitRegPoly Q) ≠ 0 := by
      by_contra hcon; push_neg at hcon
      exact hreg (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
    have hsr := (eval_splitRegPoly_ne_zero_iff Q y).mp hy
    intro h0
    have h1 := hA1pev (midTriple y)
    rw [h0, map_zero] at h1
    have hmid : midTriple (![0, midTriple y 0, midTriple y 1, midTriple y 2] : Fin 4 → K) =
        midTriple y := by funext i; fin_cases i <;> rfl
    have hsh : shift4Val Q (![0, midTriple y 0, midTriple y 1, midTriple y 2] : Fin 4 → K) =
        shift4Val Q y := by
      funext i; fin_cases i <;> first | rfl | simp [shift4Val, x4Val, hmid]
    rw [eval_clearedA1 Q _ (by rw [hmid]; exact hsr.1), hmid, hsh] at h1
    exact mul_ne_zero (pow_ne_zero _ hsr.1) hsr.2.2.2 h1.symm
  set Gp := HQ * rename Fin.rev HR * wronskian2 Q * W2γ * A1p with hGp
  have hGp0 : Gp ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hHQ0
    (fun h0 ↦ hHR0 (rename_injective _ Fin.rev_injective (h0.trans (map_zero _).symm)))) hW2)
    hW2γ) hA1p
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → K, eval m Gp ≠ 0 := by
    by_contra hcon; push_neg at hcon
    exact hGp0 (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
  obtain ⟨m0, m1, m2, rfl⟩ : ∃ a b c : K, m = ![a, b, c] :=
    ⟨m 0, m 1, m 2, by funext i; fin_cases i <;> rfl⟩
  simp only [hGp, map_mul] at hm
  have hHQm := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hm)))
  have hHRm := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hm)))
  have hW2m := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hm))
  have hW2γm := right_ne_zero_of_mul (left_ne_zero_of_mul hm)
  have hA1m := right_ne_zero_of_mul hm
  rw [eval_rev3] at hHRm
  obtain ⟨hαm, hMx⟩ := hHQ _ hHQm
  obtain ⟨-, hMRx⟩ := hHR _ hHRm
  set α := eval ![m0, m1, m2] (allDegAlpha Q) with hαdef
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    allDegAlpha_complementPoly, allDegGamma_complementPoly, eval_rev3] at hMx hMRx
  set x₀ := -eval ![m0, m1, m2] (allDegGamma Q) / α with hx₀
  set x : Fin 4 → K := ![x₀, m0, m1, m2] with hx
  have hmid : midTriple x = ![m0, m1, m2] := by funext i; fin_cases i <;> rfl
  set τ := x4Val Q x with hτdef
  have hτ : τ = -eval ![m0, m1, m2] (allDegBeta Q) / α := by
    rw [hτdef, x4Val, hmid]
  -- the generic pole points
  have hgQ : GenericPoleTriple Q x₀ m0 m1 := ⟨m2, hαm, by rw [hx₀]; field_simp; ring⟩
  have hgR : GenericPoleTriple (complementPoly Q) τ m2 m1 := ⟨m0, by
    rw [allDegAlpha_complementPoly, eval_rev3]; exact hαm, by
    rw [allDegAlpha_complementPoly, allDegGamma_complementPoly, eval_rev3, eval_rev3, hτ]
    field_simp; ring⟩
  rw [← hτ] at hMRx
  obtain ⟨hA0, -, hDAbot, -, hcx, -, hshape, h12⟩ := hpt x₀ m0 m1 m2 hgQ hMx
  obtain ⟨hA0R, -, -, -, -, -, hshapeR, h12R⟩ := hptR τ m2 m1 m0 hgR hMRx
  have hZ : poleZ x = topProfile x₀ m0 m1 (fun _ ↦ m2) 0 := poleZ_eq x₀ m0 m1 m2
  have hZτ : ∀ F : MvPolynomial (Vertex 4) K, F.degreeOf bot4V = 0 →
      eval (topProfile τ m2 m1 (fun _ ↦ m0) 0 ∘ vertexComplement) F =
        eval (update (poleZ x) top4V τ) F := fun F hF ↦ by
    rw [← eval₂_id, ← eval₂_id]
    exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF
      (fun w hw ↦ revProfile_eq x₀ m0 m1 m2 τ w hw)
  have hdegE : ∀ w, (pderiv w (pderiv bot4V Q)).degreeOf bot4V = 0 := fun w ↦
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt w bot4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMA bot4V)))
  have hDE : ∀ w, eval (update (poleZ x) top4V τ) (pderiv w (pderiv bot4V Q)) =
      layeredGradA (complementPoly Q) τ m2 m1 m0 (vertexComplement w) := fun w ↦ by
    rw [layeredGradA_complementPoly, hZτ _ (hdegE w)]
  obtain ⟨vc1, vc2, vcq⟩ := vc_facts
  have hshift : shiftPolyBT (poleZ x) (botTopDisc Q) = shiftPolyBT (midProf ![m0, m1, m2])
      (botTopDisc Q) :=
    shiftPolyBT_eq_of_bot_top (botTopDisc_deg_bot_top hMA).1 (botTopDisc_deg_bot_top hMA).2
      (fun v hb ht ↦ poleZ_midProf x₀ m0 m1 m2 v hb ht)
  -- the data
  have hdata : PoleR2Data Q (poleZ x) τ (eval ![m0, m1, m2] cp) := {
    hMA := hMA
    hα := by rw [hZ]; exact hDAbot
    hA0 := by rw [hZ]; exact hA0
    hE0 := by
      have := hA0R
      rw [eval_pderiv_top_complementPoly, hZτ _ (degreeOf_pderiv_self_eq_zero_bt (hMA bot4V))]
        at this
      exact this
    hD0 := by rw [hshift]; exact homogPartBT_lt_globalMinOrderBT_eq_zero h (by omega) _
    hD1 := by rw [hshift]; exact homogPartBT_lt_globalMinOrderBT_eq_zero h (by omega) _
    hD2 := by rw [hshift, hcp]
    hDA := fun w hb hs h1 h2 _ ↦ by
      rw [hZ]; exact hshape w hb (by rw [singV2]; exact hs) h1 h2
    hDA12 := by rw [hZ]; exact h12
    hDE := fun w hb hq h1 h2 ht ↦ by
      obtain ⟨c1, c2, c3, c4⟩ := vc_conds w ht hq h1 h2
      rw [hDE]; exact hshapeR _ c1 c2 c3 c4
    hDE12 := by rw [hDE, hDE, vc1, vc2]; exact h12R }
  obtain ⟨sb, ss, s1, s2, sR, sR1, sR2, st⟩ := sigma_facts
  obtain ⟨dbs, db1, db2, ds1, ds2, d12, dbR, dbR1, dbR2, dR1, dR2, dR12⟩ := dist_facts
  -- `ψ′ ≠ 0`
  have hDAs : layeredGradA Q x₀ m0 m1 m2 (vx4 [2]) ≠ 0 := by
    have hsum := layer1_sum_layeredGradA hMA x₀ m0 m1 m2
    rw [sum_shape (D := fun v ↦ (if Cube.weight v = 1 then (1 : K) else 0) *
        layeredGradA Q x₀ m0 m1 m2 v) dbs db1 db2 ds1 ds2 d12 (fun w hb hs h1 h2 ↦ by
          by_cases hwt : w = top4V
          · simp [hwt, st]
          · simp only [hshape w hb (by rw [singV2]; exact hs) h1 h2, mul_zero])] at hsum
    simp only [if_neg sb, if_pos ss, if_neg s1, if_neg s2,
      zero_mul, zero_add, one_mul, add_zero] at hsum
    intro h0
    rw [h0] at hsum
    apply hW2γm
    rw [hW2γdef, map_sub, map_mul, map_mul]
    rw [hx₀] at hsum
    field_simp at hsum
    linear_combination -hsum
  -- `φ′ ≠ 0`
  have hDEq : layeredGradA (complementPoly Q) τ m2 m1 m0 (singV 1) ≠ 0 := by
    have hsum := layer1_sum_layeredGradA hMAR τ m2 m1 m0
    rw [sum_shape (D := fun v ↦ (if Cube.weight v = 1 then (1 : K) else 0) *
        layeredGradA (complementPoly Q) τ m2 m1 m0 v) dbR dbR1 dbR2 dR1 dR2 dR12
        (fun w hb hs h1 h2 ↦ by
          by_cases hwt : w = top4V
          · simp [hwt, st]
          · simp only [hshapeR w hb hs h1 h2, mul_zero])] at hsum
    simp only [if_neg sb, if_pos sR, if_neg sR1, if_neg sR2, zero_mul, zero_add, one_mul,
      add_zero] at hsum
    have h0r : (0 : Fin 3) = Fin.rev 2 := rfl
    intro h0
    rw [h0] at hsum
    rw [allDegAlpha_complementPoly, allDegGamma_complementPoly, h0r, pderiv_rename_rev,
      pderiv_rename_rev, eval_rev3, eval_rev3, hτ] at hsum
    apply hW2m
    unfold wronskian2
    rw [map_sub, map_mul, map_mul]
    field_simp at hsum
    simp only [← hαdef]
    linear_combination -hsum
  -- the upper base profile is regular
  have hAY : eval (oneStepProfY Q x 0) (pderiv top4V Q) ≠ 0 := by
    have e := eval_pderiv_top4V_layer_allDeg hMA ![x 1, x 2, x 3, x4Val Q x, 0]
    have hY : oneStepProfY Q x 0 = fun v ↦ (![x 1, x 2, x 3, x4Val Q x, 0] : Fin 5 → K)
        (weightFin5 v) := rfl
    rw [hY, e]
    rw [hA1pev] at hA1m
    have hmid' : midTriple (![0, (![m0, m1, m2] : Fin 3 → K) 0, (![m0, m1, m2] : Fin 3 → K) 1,
        (![m0, m1, m2] : Fin 3 → K) 2] : Fin 4 → K) = ![m0, m1, m2] := by
      funext i; fin_cases i <;> rfl
    rw [eval_clearedA1 Q _ (by rw [hmid']; exact hαm)] at hA1m
    have h2 := right_ne_zero_of_mul hA1m
    convert h2 using 3
    funext i; fin_cases i <;> simp [shift4Val, x4Val, hmid', hx, hτdef, hmid, midTriple]
  have hαZ : eval (poleZ x) (botTopC11 Q) ≠ 0 := hdata.hα
  refine false_of_poleR2 h.consistent (botTopDisc_ne_zero h) hdata hAY ?_ ?_ ?_
  · simp only [poleR2Par]
    rw [hDE, vcq]
    exact div_ne_zero (neg_ne_zero.mpr hDEq) hαZ
  · simp only [poleR2Par]
    exact div_ne_zero hcx (pow_ne_zero 2 hαZ)
  · simp only [poleR2Par]
    rw [hZ]
    exact div_ne_zero (neg_ne_zero.mpr hDAs) (by rw [← hZ]; exact hαZ)

/-- **Kernel-checked: `HypWorldIIN11`.** -/
theorem hypWorldIIN11 [IsAlgClosed K] [CharZero K] : HypWorldIIN11 K :=
  hypWorldIIN11_of_r2 hypN11Pair12R2

end IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
