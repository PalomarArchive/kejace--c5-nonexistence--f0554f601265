module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSameLift
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZQuotientKill
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorRev
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1R2Setup

/-!
# World II, Subcase S2: Universal `Sing` `Dr`-Identity & Coupled `kerImgClosure` Base (`World2S2ZSparseBase`)

Provides the pure-kernel foundation (`[propext, Classical.choice, Quot.sound]`, zero `sorry`) for
closing all remaining sparse nonzero-gradient S2Z supports inside `HypWorldIIS2FifthSingPerturbed`:

1. **Universal `G_pole ≡ 0` & `2 ≤ globalMinOrderBT Q` inside `Sing` (Section 1):**
   - `eval_poleW0_pderiv_eq_zero_of_sing`: combining `hSing` (`W₂`), `weight1_fact_of_rev` (`W₁`),
     and `poleGradE_eq_zero_of_genericPoleTriple` (`W₃`), ALL 16 partial derivatives of `Q` vanish
     at `poleW0 Q x` (with ZERO `hflat` hypothesis!).
   - `two_le_globalMinOrderBT_of_sing`: consequently `2 ≤ globalMinOrderBT hC` for every `Q` in
     `HypWorldIIS2FifthSingPerturbed`.
   - `eval_homogPartBT_botTopDisc_midProf_eq_zero`: every homogeneous part `d ≥ 1` of
     `shiftPolyBT (midProf m) (botTopDisc Q)` vanishes on all layer-constant profiles `midProf u`.
2. **Universal `s = 1` vs `s = -1` `Dr`-Identity (Section 2):**
   - `tauUp_layB_eq_sum_splitProfX`: explicit formula for `tauUp Q (layB ...) η i (lagW3 q)` in
     terms of `eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q)`.
   - `dr_pair_of_sing`: for EVERY `Q` in `Sing`, EVERY regular layered point `x`, EVERY `c : K`,
     and EVERY `k ≥ 1` with `∀ m < k, [topAt c Q]_m = 0`, the lowest homogeneous parts `H` and `L`
     satisfy the order-`(k + a + r - 1)` `Dr`-identity across ALL pairs `i, j : Fin 5` and ALL
     `η : Vertex 5 → K`.
3. **Universal Codimension-1 `Dr` Escape-Hatch Killer (Section 3):**
   - `dr_sum_eq_of_mul_linFormV`: if `H = C ρ₁ * linFormV v * L` (or `L = C ρ₁ * linFormV v * H`,
     `ρ₁ ≠ 0`) and `v · τ_i = v · τ_j`, then `∑ q, v (lagW3 q) * Dr(lowEta η (i.succAbove q))` is
     equal on faces `i` and `j`.
   - `false_of_dr_sum_eq_of_three_w3_ne_zero`: if `∑ q, v (lagW3 q) * Dr(lowEta η (i.succAbove q))`
     is independent of `i : Fin 5` and at least THREE of the four weight-3 entries `v (lagW3 q)`
     are nonzero, then `Dr = 0` (`False`!).
   - `false_of_invHyperplane_of_dr_w3_ge3`: unconditionally closes ANY codimension-1 invariant
     hyperplane `ker(v)` with `≥ 3` nonzero `W₃` entries (eliminating the `hv_L` / `hv_low` escape
     hatch of `topAt_eq_zero_of_invHyperplane` completely!).
4. **Asymmetric / Coupled `kerImgClosure` (Section 4):**
   - `coupledKerImgStep` / `coupledKerImgClosure S_surj S_all Q b`: allows non-surjective source
     faces `j ∈ S_all` (requiring surjectivity ONLY on `i ∈ S_surj`, and ONLY `L ∘ tau_j ≠ 0` on
     `j ∈ S_all`!).
   - `invariant_of_mem_coupledKerImgClosure`, `false_of_coupledKerImgClosure_full`, and
     `false_of_coupledKerImgClosure_codim1_of_dr_w3_ge3`.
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

/-! ### Section 1: Universal `G_pole ≡ 0`, `2 ≤ globalMinOrderBT`, and `Dr` Layer-Vanishing -/

private theorem eq_bot4V_of_wt0_sb (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_wt4_sb (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem singV_singVIdx_sb (v : Vertex 4) (h : Cube.weight v = 1) :
    singV (singVIdx v) = v := by
  revert v h; decide

private theorem lagW3_lagW3Idx_sb (v : Vertex 4) (h : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by
  revert v h; decide

private theorem topProfile_update_top4V_sb (a b c : K) (y : Fin 4 → K) (d e : K) :
    update (topProfile a b c y d) top4V e = topProfile a b c y e := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
  · rw [update_of_ne hv]
    have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_sb v h4)
    have hle := Cube.CountingCompletion.weight_le v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 by omega) with h | h | h | h <;> simp [topProfile, h]

private theorem eval_aeval_sb {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (x : τ → K) :
    eval x (aeval f P) = eval (fun a ↦ eval x (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem eval_shiftPolyBT_sb {σ : Type*} [DecidableEq σ]
    (base : σ → K) (F : MvPolynomial σ K) (w : σ → K) :
    eval w (shiftPolyBT base F) = eval (fun v ↦ w v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

private theorem eval_eq_of_degreeOf_zero_outside_sb {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {P : σ → Prop}
    (hdeg : ∀ v, ¬ P v → F.degreeOf v = 0) {f g : σ → K}
    (hfg : ∀ v, P v → f v = g v) :
    eval f F = eval g F := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  by_cases hPv : P v
  · rw [hfg v hPv]
  · exfalso
    have hle := monomial_le_degreeOf v hs
    rw [hdeg v hPv] at hle
    exact Finsupp.mem_support_iff.mp hv (Nat.eq_zero_of_le_zero hle)

private theorem pderiv_top4V_ne_zero_sb {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q) :
    pderiv top4V Q ≠ 0 := by
  intro h0
  have hmem : top4V ∈ Q.vars := hC.fullSupport top4V
  rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
  obtain ⟨m, hm_supp, hm_pos⟩ := hmem
  have hm1 : m top4V = 1 :=
    le_antisymm ((MvPolynomial.monomial_le_degreeOf top4V hm_supp).trans (hC.multiAffine top4V))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos))
  have hcoeff : (pderiv top4V Q).coeff (m - Finsupp.single top4V 1) = Q.coeff m := by
    rw [MvPolynomial.coeff_pderiv]
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext v; by_cases hv : v = top4V
      · subst hv; simp [hm1]
      · simp [hv]
    rw [hadd]; simp [hm1]
  rw [h0] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hm_supp) hcoeff.symm

/-- **Universal `G_pole ≡ 0` inside `Sing`:** for EVERY `IsBHCCPoly Q` in World II satisfying
`hSing`, ALL 16 partial derivatives of `Q` vanish at the layered pole point `poleW0 Q x` (with
ZERO `hflat` hypothesis!). -/
theorem eval_poleW0_pderiv_eq_zero_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (v : Vertex 4) :
    eval (poleW0 Q x) (pderiv v Q) = 0 := by
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hCQ.consistent i j
  set u : Fin 3 → K := midTriple x with hu_def
  have hu_eq : (![u 0, u 1, u 2] : Fin 3 → K) = u := by funext i; fin_cases i <;> rfl
  have hαu : eval ![u 0, u 1, u 2] (allDegAlpha Q) ≠ 0 := by rwa [hu_eq]
  set x₀ : K := -eval ![u 0, u 1, u 2] (allDegGamma Q) / eval ![u 0, u 1, u 2] (allDegAlpha Q)
  set f : K := -eval u (allDegBeta Q) / eval u (allDegAlpha Q)
  have hgen : GenericPoleTriple Q x₀ (u 0) (u 1) := by
    refine ⟨u 2, hαu, ?_⟩; dsimp only [x₀]; rw [div_mul_cancel₀ _ hαu]; ring
  have hDA_bot : layeredGradA Q x₀ (u 0) (u 1) (u 2) bot4V ≠ 0 := by
    rw [(layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).1]; exact hαu
  have hW0_eq : poleW0 Q x = topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) f := by
    funext w
    rw [poleW0, splitProfX_eq_weightFin5]
    have hle := Cube.CountingCompletion.weight_le w
    rcases (show Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨
        Cube.weight w = 3 ∨ Cube.weight w = 4 by omega) with h | h | h | h | h
    · have hwf : weightFin5 w = 0 := Fin.ext (by simp [weightFin5, h])
      simp only [hwf, Matrix.cons_val_zero, xShift0, topProfile, h, ↓reduceIte, x₀, update_self,
        zero_sub, neg_div]
      rw [hu_eq, hu_def]
    · have hwf : weightFin5 w = 1 := Fin.ext (by simp [weightFin5, h])
      simp [hwf, xShift0, topProfile, h, u, midTriple]
    · have hwf : weightFin5 w = 2 := Fin.ext (by simp [weightFin5, h])
      simp [hwf, xShift0, topProfile, h, u, midTriple]
    · have hwf : weightFin5 w = 3 := Fin.ext (by simp [weightFin5, h])
      simp [hwf, xShift0, topProfile, h, u, midTriple]
    · have hwf : weightFin5 w = 4 := Fin.ext (by simp [weightFin5, h])
      simp [hwf, topProfile, h, x4Val, midTriple_xShift0, f, u]
  rw [hW0_eq]
  have hle := Cube.CountingCompletion.weight_le v
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
  · have hvb : v = bot4V := eq_bot4V_of_wt0_sb v h
    subst hvb
    have hupd := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt bot4V top4V Q).trans (hMA top4V))
      (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) f
    rw [topProfile_update_top4V_sb, topProfile_update_top4V_sb] at hupd
    rw [hupd]
    have h0 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv bot4V Q) =
        layeredGradB Q x₀ (u 0) (u 1) (u 2) bot4V := rfl
    have h1 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv top4V (pderiv bot4V Q)) =
        layeredGradA Q x₀ (u 0) (u 1) (u 2) bot4V := by rw [pderiv_comm_bt]; rfl
    rw [h0, h1, (layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).1,
      (layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).2, hu_eq]
    dsimp only [f]; field_simp [hα]; ring
  · rw [← singV_singVIdx_sb v h]
    have hupd := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt (singV (singVIdx v)) top4V Q).trans (hMA top4V))
      (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) f
    rw [topProfile_update_top4V_sb, topProfile_update_top4V_sb] at hupd
    rw [hupd]
    have h0 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv (singV (singVIdx v)) Q) =
        layeredGradB Q x₀ (u 0) (u 1) (u 2) (singV (singVIdx v)) := rfl
    have h1 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0)
        (pderiv top4V (pderiv (singV (singVIdx v)) Q)) =
        layeredGradA Q x₀ (u 0) (u 1) (u 2) (singV (singVIdx v)) := by rw [pderiv_comm_bt]; rfl
    rw [h0, h1]
    have hw1 := weight1_fact_of_rev hCQ hΔ hW0 hW0R hgen (u 2) hDA_bot (singVIdx v)
    rw [(layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).1,
      (layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).2, hu_eq] at hw1
    dsimp only [f]; field_simp [hα]; linear_combination hw1
  · have hupd := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt v top4V Q).trans (hMA top4V))
      (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) f
    rw [topProfile_update_top4V_sb, topProfile_update_top4V_sb] at hupd
    rw [hupd]
    have h0 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv v Q) =
        layeredGradB Q x₀ (u 0) (u 1) (u 2) v := rfl
    have h1 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv top4V (pderiv v Q)) =
        layeredGradA Q x₀ (u 0) (u 1) (u 2) v := by rw [pderiv_comm_bt]; rfl
    rw [h0, h1]
    have hs2 := hSing x₀ (u 0) (u 1) (u 2) hgen v h
    rw [(layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).1,
      (layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).2, hu_eq] at hs2
    dsimp only [f]; field_simp [hα]; linear_combination hs2
  · rw [← lagW3_lagW3Idx_sb v h]
    have hupd := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt (lagW3 (lagW3Idx v)) top4V Q).trans (hMA top4V))
      (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) f
    rw [topProfile_update_top4V_sb, topProfile_update_top4V_sb] at hupd
    rw [hupd]
    have h0 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv (lagW3 (lagW3Idx v)) Q) =
        layeredGradB Q x₀ (u 0) (u 1) (u 2) (lagW3 (lagW3Idx v)) := rfl
    have h1 : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0)
        (pderiv top4V (pderiv (lagW3 (lagW3Idx v)) Q)) =
        layeredGradA Q x₀ (u 0) (u 1) (u 2) (lagW3 (lagW3Idx v)) := by rw [pderiv_comm_bt]; rfl
    rw [h0, h1]
    have hpE := poleGradE_eq_zero_of_genericPoleTriple hMA hcross hΔ hW0R hgen (u 2) (lagW3Idx v)
    unfold poleGradE at hpE
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen
    rw [← layeredGradA_lagW3 hMA, ← layeredGradB_lagW3 hMA,
      ← layeredGradA_bot hMA (hpole.1 (u 2)), ← layeredGradB_bot hMA (hpole.2 (u 2)),
      (layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).1,
      (layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen (u 2)).2, hu_eq] at hpE
    dsimp only [f]; field_simp [hα]; linear_combination hpE
  · have hvt : v = top4V := eq_top4V_of_wt4_sb v h
    subst hvt
    have htop_indep : eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) f) (pderiv top4V Q) =
        eval (topProfile x₀ (u 0) (u 1) (fun _ ↦ u 2) 0) (pderiv top4V Q) :=
      eval_eq_of_degreeOf_zero_outside_sb (P := fun w ↦ w ≠ top4V)
        (fun w hw ↦ by rw [not_not] at hw; subst hw; exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
        (fun w hw ↦ by
          have hle' := Cube.CountingCompletion.weight_le w
          have hw4 : Cube.weight w ≠ 4 := fun h4 ↦ hw (eq_top4V_of_wt4_sb w h4)
          rcases (show Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨
              Cube.weight w = 3 by omega) with h' | h' | h' | h' <;> simp [topProfile, h'])
    rw [htop_indep, ← eval_topA]
    exact (poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen).1 (u 2)

/-- **Universal `2 ≤ globalMinOrderBT Q` inside `Sing`:** for EVERY `IsBHCCPoly Q` in World II
satisfying `hSing`, all first derivatives of `botTopDisc Q` vanish at every `midProf m`, hence
`2 ≤ globalMinOrderBT hC` (with ZERO `hflat` hypothesis!). -/
theorem two_le_globalMinOrderBT_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1 := by
  classical
  have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA := hCQ.multiAffine
  have hpos := globalMinOrderBT_pos hCQ hα hΔ
  by_contra hlt
  have hr1 : globalMinOrderBT hCQ = 1 := by omega
  obtain ⟨m, hm⟩ := globalMinOrderBT_spec hCQ
  rw [hr1] at hm
  apply hm
  ext s
  rw [coeff_homogPartBT]
  change (if s.sum (fun _ e ↦ e) = 1 then (shiftPolyBT (midProf m) (botTopDisc Q)).coeff s else 0) = 0
  split_ifs with hs
  swap; · rfl
  have hex_v : ∃ v : Vertex 4, s = Finsupp.single v 1 := by
    have hne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; simp at hs
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hsv : 1 ≤ s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    refine ⟨v, ?_⟩
    ext w
    by_cases hw : w = v
    · subst w
      have hle : s v ≤ s.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) hv
      simp; omega
    · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hw)]
      by_contra hne0
      have hw_mem : w ∈ s.support := Finsupp.mem_support_iff.mpr hne0
      have hsum_ge : s v + s w ≤ s.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum]
        have hsub : ({v, w} : Finset (Vertex 4)) ⊆ s.support := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv
          · rw [Finset.mem_singleton.mp hx']; exact hw_mem
        calc s v + s w = ∑ x ∈ ({v, w} : Finset (Vertex 4)), s x :=
              (Finset.sum_pair (Ne.symm hw)).symm
          _ ≤ ∑ x ∈ s.support, s x := Finset.sum_le_sum_of_subset hsub
      omega
  obtain ⟨v, rfl⟩ := hex_v
  have hcoeff_pd : ∀ m' : Fin 3 → K,
      (shiftPolyBT (midProf m') (botTopDisc Q)).coeff (Finsupp.single v 1) =
        eval (midProf m') (pderiv v (botTopDisc Q)) := fun m' ↦ by
    clear hm hr1 hpos hlt m
    have hne0 : (Finsupp.single v (1 : ℕ)) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hant1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    induction botTopDisc Q using MvPolynomial.induction_on with
    | C a =>
      simp only [shiftPolyBT, eval₂_C, coeff_C, pderiv_C, map_zero]
      exact ite_eq_right hne0.symm
    | add p q hp hq =>
      simp only [shiftPolyBT, eval₂_add, MvPolynomial.coeff_add, map_add]
      exact congrArg₂ (· + ·) hp hq
    | mul_X p w ih =>
      have hp0 : (shiftPolyBT (midProf m') p).coeff 0 = eval (midProf m') p := by
        rw [← constantCoeff_eq, ← MvPolynomial.eval_zero, eval_shiftPolyBT_sb]; simp
      have hmul : shiftPolyBT (midProf m') (p * X w) =
          shiftPolyBT (midProf m') p * (X w + C (midProf m' w)) := by simp [shiftPolyBT]
      rw [hmul, coeff_mul, Finsupp.antidiagonal_single, hant1, Finset.sum_map,
        Finset.sum_pair (show ((0, 1) : ℕ × ℕ) ≠ (1, 0) by decide)]
      change (shiftPolyBT (midProf m') p).coeff (Finsupp.single v 0) *
          (X w + C (midProf m' w)).coeff (Finsupp.single v 1) +
        (shiftPolyBT (midProf m') p).coeff (Finsupp.single v 1) *
          (X w + C (midProf m' w)).coeff (Finsupp.single v 0) = _
      rw [Finsupp.single_zero, hp0, ih]
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
        MvPolynomial.coeff_add, coeff_X', coeff_C, hne0.symm, ↓reduceIte, add_zero]
      by_cases hwv : w = v
      · subst w; simp [hne0.symm]; ring
      · have hne_s : Finsupp.single w (1 : ℕ) ≠ Finsupp.single v 1 := fun h ↦
          hwv (by have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f w) h
                  simp [Finsupp.single_apply, Ne.symm hwv] at this)
        simp [hne_s, hne0.symm, Pi.single_eq_of_ne hwv]; ring
  rw [hcoeff_pd m]
  let D : MvPolynomial (Fin 3) K :=
    aeval (fun w : Vertex 4 ↦
      if Cube.weight w = 1 then (X 0 : MvPolynomial (Fin 3) K)
      else if Cube.weight w = 2 then X 1
      else if Cube.weight w = 3 then X 2
      else 0) (pderiv v (botTopDisc Q))
  have hD_ev (u : Fin 3 → K) : eval u D = eval (midProf u) (pderiv v (botTopDisc Q)) := by
    dsimp only [D]; rw [eval_aeval_sb]
    refine congrArg (fun f ↦ eval f (pderiv v (botTopDisc Q))) (funext fun w ↦ ?_)
    have hle := Cube.CountingCompletion.weight_le w
    rcases (show Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨
        Cube.weight w = 3 ∨ Cube.weight w = 4 by omega) with h | h | h | h | h
    · have hwf : weightFin5 w = 0 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf, h]
    · have hwf : weightFin5 w = 1 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf, h]
    · have hwf : weightFin5 w = 2 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf, h]
    · have hwf : weightFin5 w = 3 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf, h]
    · have hwf : weightFin5 w = 4 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf, h]
  rw [← hD_ev m]
  suffices hD0 : D = 0 by rw [hD0, map_zero]
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun u hu ↦ ?_
  rw [hD_ev u]
  set x : Fin 4 → K := ![0, u 0, u 1, u 2]
  have hmid_x : midTriple x = u := by funext i; fin_cases i <;> rfl
  have hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rwa [hmid_x]
  rw [← hmid_x, ← alpha_mul_pderiv_W0 hMA hΔ hαx v,
    eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx v, mul_zero]

/-- Every homogeneous part `homogPartBT d (shiftPolyBT (midProf m) (botTopDisc Q))` vanishes on
every layer-constant perturbation `midProf u` (`(0; u 0⁴; u 1⁶; u 2⁴; 0)`). -/
theorem eval_homogPartBT_botTopDisc_midProf_eq_zero [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (m u : Fin 3 → K) (d : ℕ) :
    eval (midProf u) (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc Q))) = 0 := by
  classical
  let F := shiftPolyBT (midProf m) (botTopDisc Q)
  let p : Polynomial K := aeval (fun v ↦ Polynomial.C (midProf u v) * Polynomial.X) F
  have hp_eval (t : K) : p.eval t = eval (fun v ↦ t * midProf u v) F := by
    dsimp only [p]
    clear p
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
    | mul_X f v ih =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_X, ih]
      ring
  have hp0 : p = 0 := Polynomial.funext fun t ↦ by
    rw [hp_eval, Polynomial.eval_zero, eval_shiftPolyBT_sb]
    have hprof : (fun v ↦ t * midProf u v + midProf m v) = midProf (fun k ↦ t * u k + m k) := by
      funext v
      have hle := Cube.CountingCompletion.weight_le v
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
      · have hwf : weightFin5 v = 0 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf]
      · have hwf : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf]
      · have hwf : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf]
      · have hwf : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf]
      · have hwf : weightFin5 v = 4 := Fin.ext (by simp [weightFin5, h]); simp [midProf, hwf]
    rw [hprof]
    exact eval_midProf_botTopDisc_eq_zero hMA hα hΔ _
  have hcoeff : p.coeff d = eval (midProf u) (homogPartBT d F) := by
    dsimp only [p]
    conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff]
    unfold homogPartBT
    rw [map_sum]
    have hterm (s : Vertex 4 →₀ ℕ) :
        (aeval (fun v ↦ Polynomial.C (midProf u v) * Polynomial.X)
          (monomial s (F.coeff s))).coeff d =
          if s.sum (fun _ e ↦ e) = d then eval (midProf u) (monomial s (F.coeff s)) else 0 := by
      rw [aeval_monomial, Polynomial.algebraMap_eq, eval_monomial, Finsupp.prod, Finsupp.prod]
      have hprod : (∏ x ∈ s.support, (Polynomial.C (midProf u x) * Polynomial.X) ^ s x) =
          Polynomial.C (∏ x ∈ s.support, midProf u x ^ s x) *
            Polynomial.X ^ s.sum (fun _ e ↦ e) := by
        simp_rw [mul_pow, ← map_pow]
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]; rfl
      rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hsd : s.sum (fun _ e ↦ e) = d
      · rw [ite_eq_left hsd, ite_eq_left hsd.symm]
      · rw [ite_eq_right hsd, ite_eq_right (Ne.symm hsd)]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [← hcoeff, hp0, Polynomial.coeff_zero]

/-! ### Section 2: Universal `s = 1` vs `s = -1` `Dr`-Identity inside `Sing` -/

private theorem lower4_layB_sb (x₀ x₁ x₂ x₃ : K) (m : Fin 5) :
    lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw4 : Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by revert m; decide
    simp [lower4, ext0, hw4, topProfile, show Cube.weight top4V = 4 by decide]
  · have hlt : Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 := by revert m v hv; decide
    have hwt : Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
      revert m v; decide
    simp only [lower4, ext0, layB, w3PerturbInit, hwt]
    have hle := Cube.CountingCompletion.weight_le v
    have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_sb v h4)
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 by omega) with h | h | h | h <;> simp [topProfile, h]

private theorem eval_layer_A_sb {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (pderiv top4V Q) =
      eval ![a, b, c, t] (allDegA Q) := by
  rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).1

private theorem eval_layer_B_sb {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (killVarBT top4V Q) =
      eval ![a, b, c, t] (allDegB Q) := by
  rw [eval_killVarBT, topProfile_update_top4V_sb, ← eval_topB]
  exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).2

private theorem eval_allDegA_sb (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA Q) =
      eval ![x₁, x₂, t] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, t] (allDegGamma Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_allDegB_sb (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB Q) =
      eval ![x₁, x₂, t] (allDegBeta Q) * x₀ + eval ![x₁, x₂, t] (allDegDelta Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl

/-- Explicit `splitProfX` formula for `tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q)`. -/
theorem tauUp_layB_lagW3_eq_sum_splitProfX {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4) :
    tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
      ∑ v : Vertex 4, if v = top4V then 0 else
        (-eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q)) *
          η (Fin.insertNth (i.succAbove q) false v) := by
  classical
  have hx' : ![x 0, x 1, x 2, x 3] = x := by funext k; fin_cases k <;> rfl
  have hmid : ![x 1, x 2, x 3] = midTriple x := by funext k; fin_cases k <;> rfl
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set m := i.succAbove q
  have hwt4 : Cube.weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 := by
    revert i q; decide
  have hmiss : missCoord (Fin.insertNth i true (lagW3 q)) = m := by revert i q; decide
  unfold tauUp
  rw [if_neg (by omega), if_pos hwt4, hmiss, lower4_layB_sb,
    eval_layer_A_sb hMA, eval_layer_B_sb hMA, hx']
  have hB_eq : eval x (allDegB Q) = -x4Val Q x * eval x (allDegA Q) := by
    have hA_ev := eval_allDegA_sb Q (x 0) (x 1) (x 2) (x 3)
    have hB_ev := eval_allDegB_sb Q (x 0) (x 1) (x 2) (x 3)
    rw [hx', hmid] at hA_ev hB_ev
    have hd : eval (midTriple x) (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    rw [hA_ev, hB_ev]
    unfold x4Val; field_simp [hα]; linear_combination hd
  have hsp_eq (v : Vertex 4) (hv : v ≠ top4V) :
      eval (splitProfX Q x) (pderiv v Q) =
        eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v (killVarBT top4V Q)) +
        x4Val Q x * eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v (pderiv top4V Q)) := by
    have hprof : splitProfX Q x =
        update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) top4V (x4Val Q x) := by
      funext w
      rw [splitProfX_eq_weightFin5]
      by_cases hw : w = top4V
      · subst hw
        have hwf : weightFin5 top4V = 4 := Fin.ext (by decide)
        simp [hwf]
      · rw [update_of_ne hw]
        have hle := Cube.CountingCompletion.weight_le w
        have hw4 : Cube.weight w ≠ 4 := fun h4 ↦ hw (eq_top4V_of_wt4_sb w h4)
        rcases (show Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨
            Cube.weight w = 3 by omega) with h | h | h | h
        · have hwf : weightFin5 w = 0 := Fin.ext (by simp [weightFin5, h]); simp [hwf, topProfile, h]
        · have hwf : weightFin5 w = 1 := Fin.ext (by simp [weightFin5, h]); simp [hwf, topProfile, h]
        · have hwf : weightFin5 w = 2 := Fin.ext (by simp [weightFin5, h]); simp [hwf, topProfile, h]
        · have hwf : weightFin5 w = 3 := Fin.ext (by simp [weightFin5, h]); simp [hwf, topProfile, h]
    rw [hprof, eval_update_of_degreeOf_le_one ((pderiv_degreeOf_le_bt v top4V Q).trans (hMA top4V)),
      topProfile_update_top4V_sb, pderiv_comm_bt]
    have hkv : pderiv v (killVarBT top4V Q) = killVarBT top4V (pderiv v Q) := by
      unfold killVarBT
      have hcomm : ∀ F : MvPolynomial (Vertex 4) K,
          pderiv v (eval₂ C (update X top4V 0) F) =
            eval₂ C (update X top4V 0) (pderiv v F) := by
        intro F
        induction F using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
        | mul_X p w ih =>
          simp only [eval₂_mul, eval₂_X, Derivation.leibniz, pderiv_X, smul_eq_mul,
            eval₂_add, ih]
          by_cases hw : w = top4V
          · subst hw
            have hne : v ≠ top4V := hv
            simp [update_self, Pi.single_eq_of_ne hne.symm]
          · simp only [update_of_ne hw, pderiv_X]
            by_cases hvw : v = w
            · subst hvw; simp
            · simp [Pi.single_eq_of_ne (Ne.symm hvw)]
      exact hcomm Q
    rw [hkv, eval_killVarBT, topProfile_update_top4V_sb]
    ring
  unfold offM offN
  dsimp only [b]
  simp only [lower4_layB_sb]
  rw [hB_eq]
  have hnum : -((∑ v : Vertex 4,
        eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v (killVarBT top4V Q)) *
          lowEta η m v) * eval x (allDegA Q) -
      -x4Val Q x * eval x (allDegA Q) *
        ∑ v : Vertex 4,
          eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v (pderiv top4V Q)) *
            lowEta η m v) =
      ∑ v : Vertex 4,
        -(eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v (killVarBT top4V Q)) +
          x4Val Q x *
            eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv v (pderiv top4V Q))) *
          eval x (allDegA Q) * lowEta η m v := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v = top4V
  · subst hv
    have hlow_top : lowEta η m top4V = 0 := by unfold lowEta; rw [ite_eq_left rfl]
    rw [ite_eq_left rfl, hlow_top, mul_zero, zero_div]
  · have hlow_v : lowEta η m v = η (Fin.insertNth m false v) := by
      unfold lowEta; rw [ite_eq_right hv]
    rw [ite_eq_right hv, hlow_v, hsp_eq v hv]
    field_simp [hA]

private theorem wt_insertNth_true_sb :
    ∀ (m : Fin 5) (v : Vertex 4),
      Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 := by decide

private theorem missCoord_ins_lagW3_sb :
    ∀ (m : Fin 5) (q : Fin 4),
      missCoord (Fin.insertNth m true (lagW3 q)) = m.succAbove q := by decide

private theorem top4_eq_top4V_sb : PoleJetGood.top4 = top4V := by decide

private theorem lagW3_ne_top4V_sb : ∀ (k : Fin 4), lagW3 k ≠ top4V := by decide

private theorem lagIdx_lagW3_sb : ∀ q : Fin 4, PoleJetGood.lagIdx (lagW3 q) = q := by decide

private theorem up_eq_insertNth_true_sb :
    ∀ (m : Fin 5) (v : Vertex 4), PoleJetGood.up m v = Fin.insertNth m true v := by decide

private theorem ins_castSucc_false_self_sb :
    ∀ (k : Fin 4) (w : Vertex 4),
      (Fin.insertNth k.castSucc false w : Vertex 5) k.castSucc = false := by decide

private theorem ins_succ_false_castSucc_sb :
    ∀ (k : Fin 4) (u : Vertex 4),
      (Fin.insertNth k.succ false u : Vertex 5) k.castSucc = u k := by decide

/-- **Universal `s = 1` vs `s = -1` `Dr`-Identity inside `Sing`:**
for EVERY `IsBHCCPoly Q` in World II S2 satisfying `hSing`, EVERY regular layered point `x`,
EVERY `c : K`, and EVERY `k ≥ 1` with `∀ m < k, [topAt c Q]_m = 0`, the lowest homogeneous parts
`H = [topAt c Q]_k` and `L = [pderiv top4V Q]_a` at `U = layU Q (x 0) (x 1) (x 2) (x 3)` satisfy
the order-`(k + a + r - 1)` `Dr`-identity across ALL pairs `i, j : Fin 5` and ALL `η`. -/
theorem dr_pair_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {a k : ℕ} (ha1 : 1 ≤ a) (hk1 : 1 ≤ k)
    (ha_lt : ∀ m < a, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0)
    (c : K)
    (hk_lt : ∀ m < k, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (topAt c Q)) = 0)
    (i j : Fin 5) (η : Vertex 5 → K) :
    let b := layB (x 0) (x 1) (x 2) (x 3)
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    let L := homogPartBT a (shiftPolyBT U (pderiv top4V Q))
    let H := homogPartBT k (shiftPolyBT U (topAt c Q))
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    ∑ q : Fin 4,
      (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η j) H * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
      eval (lowEta η (i.succAbove q)) Dr =
    ∑ q : Fin 4,
      (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η i) H * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
      eval (lowEta η (j.succAbove q)) Dr := by
  classical
  intro b U L H r Dr
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
  have hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) = 0 :=
    fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero (allDegCandidate_of_isBHCCPoly hQ).1 hn (midTriple x)
  have hY_eq : oneStepProfY Q x 0 = U := by
    have hx' : ![x 0, x 1, x 2, x 3] = x := by funext l; fin_cases l <;> rfl
    funext v
    have hle := Cube.CountingCompletion.weight_le v
    unfold oneStepProfY U layU topProfile
    rw [hx']
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext h; simp [hw, h]
  have hAs_ne (s : K) (hs : s ≠ 0) : eval (xShift0 Q x s) (allDegA Q) ≠ 0 := by
    rw [eval_allDegA_xShift0 Q hαx s]; exact mul_ne_zero hαx hs
  have hαs_ne (s : K) : eval (midTriple (xShift0 Q x s)) (allDegAlpha Q) ≠ 0 := by
    rwa [midTriple_xShift0]
  have hYs (s : K) : oneStepProfY Q (xShift0 Q x s) 0 = U := by
    rw [oneStepProfY_xShift0, hY_eq]
  have hth_s (s : K) (hs : s ≠ 0) (m : Fin 5) :
      theta1 Q (xShift0 Q x s) η m =
        ∑ v : Vertex 4, if v = top4V then 0 else
          (-eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q)) *
            η (Fin.insertNth m false v) := by
    have hL0_eq (v : Vertex 4) :
        -eval (poleW0 Q x) (pderiv bot4V (pderiv v Q)) / eval (midTriple x) (allDegAlpha Q) =
          -eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q) := by
      have hxs : x = xShift0 Q x (x 0 + eval (midTriple x) (allDegGamma Q) /
          eval (midTriple x) (allDegAlpha Q)) := by funext l; fin_cases l <;> simp [xShift0]
      set t₀ := x 0 + eval (midTriple x) (allDegGamma Q) / eval (midTriple x) (allDegAlpha Q)
      have ht₀ : t₀ ≠ 0 := fun h0 ↦
        hAx (by rw [hxs, eval_allDegA_xShift0 Q hαx t₀, h0, mul_zero])
      have hAx_eq : eval x (allDegA Q) = eval (midTriple x) (allDegAlpha Q) * t₀ := by
        conv_lhs => rw [hxs]
        exact eval_allDegA_xShift0 Q hαx t₀
      have hdeg : (pderiv v Q).degreeOf bot4V ≤ 1 :=
        (pderiv_degreeOf_le_bt v bot4V Q).trans (hMA bot4V)
      have h1 := eval_update_of_degreeOf_le_one hdeg (poleW0 Q x) (poleW0 Q x bot4V + t₀)
      have h2 := eval_update_of_degreeOf_le_one hdeg (poleW0 Q x) (poleW0 Q x bot4V)
      rw [update_eq_self] at h2
      have hsp : splitProfX Q x = update (poleW0 Q x) bot4V (poleW0 Q x bot4V + t₀) := by
        conv_lhs => rw [hxs]
        exact splitProfX_xShift0 Q x t₀
      have hp0 := eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx v
      have hsp_val : eval (splitProfX Q x) (pderiv v Q) =
          t₀ * eval (poleW0 Q x) (pderiv bot4V (pderiv v Q)) := by
        rw [hsp, h1]; linear_combination -h2 + hp0
      rw [hsp_val, hAx_eq]; field_simp [hαx, ht₀]
    rw [theta1_xShift0 hMA hΔ hαx hs η m]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v = top4V
    · simp [hv]
    · rw [if_neg hv, if_neg hv, eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx v,
        neg_zero, zero_div, mul_zero, add_zero, hL0_eq v]
  have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
  let d_s (s : K) (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
    genUpSer Q (xShift0 Q x s) (etaSer η) m 0 v - PowerSeries.C (U v)
  let d_inf (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
    infUpSer Q x (etaSer η) m 0 v - PowerSeries.C (U v)
  have hd_coeff0 (s : K) (hs : s ≠ 0) (m : Fin 5) (v : Vertex 4) :
      PowerSeries.coeff 0 (d_s s m v) = 0 := by
    dsimp only [d_s]
    rw [map_sub, coeff_zero_genUpSer hMA hΔ (hαs_ne s) (hAs_ne s hs) hu0, hYs s,
      PowerSeries.coeff_zero_C, sub_self]
  have hd_coeff1 (s : K) (hs : s ≠ 0) (m : Fin 5) :
      (fun v ↦ PowerSeries.coeff 1 (d_s s m v)) = tauUp Q b η m := by
    funext v
    dsimp only [d_s]
    rw [coeff_one_genUpSer_sub]
    unfold PoleJetGood.mt
    have hle := Cube.CountingCompletion.weight_le v
    by_cases hv2 : Cube.weight v ≤ 2
    · have hlt4 : Cube.weight (Fin.insertNth m true v : Vertex 5) < 4 := by
        rw [wt_insertNth_true_sb]; omega
      have hv_top : v ≠ PoleJetGood.top4 := by
        rw [top4_eq_top4V_sb]; intro h; subst h
        have : Cube.weight top4V = 4 := by decide
        omega
      rw [ite_eq_right hv_top, ite_eq_right (show Cube.weight v ≠ 3 by omega),
        up_eq_insertNth_true_sb]
      unfold tauUp; rw [ite_eq_left hlt4]
    · by_cases hv3 : Cube.weight v = 3
      · have hexq : ∃ q : Fin 4, v = lagW3 q := by revert v hv3; decide
        obtain ⟨q, rfl⟩ := hexq
        have hv_top : lagW3 q ≠ PoleJetGood.top4 := by
          rw [top4_eq_top4V_sb]; exact lagW3_ne_top4V_sb q
        have hwt4 : Cube.weight (Fin.insertNth m true (lagW3 q) : Vertex 5) = 4 := by
          rw [wt_insertNth_true_sb, hv3]
        rw [ite_eq_right hv_top, ite_eq_left hv3, lagIdx_lagW3_sb]
        dsimp only [b]
        rw [hth_s s hs, tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hαx hAx η m q]
      · have hvt : v = top4V := by revert v hv2 hv3; decide
        subst hvt
        rw [ite_eq_left top4_eq_top4V_sb.symm, tauUp_top]
  have hcross_topAt (s : K) (hs : s ≠ 0) (i₁ i₂ : Fin 5) :
      eval₂ PowerSeries.C (d_s s i₁) (shiftPolyBT U (topAt c Q)) *
        eval₂ PowerSeries.C (d_s s i₂) (shiftPolyBT U (pderiv top4V Q)) =
      eval₂ PowerSeries.C (d_s s i₂) (shiftPolyBT U (topAt c Q)) *
        eval₂ PowerSeries.C (d_s s i₁) (shiftPolyBT U (pderiv top4V Q)) := by
    have hcr := allDeg_oneStep_general_series_cross_eq hMA hCQ.consistent (hAs_ne s hs)
      (etaSer η) hu0 i₁ i₂ 0
    unfold genUpBSer genUpASer at hcr
    have hdU (m : Fin 5) : genUpSer Q (xShift0 Q x s) (etaSer η) m 0 =
        fun v ↦ PowerSeries.C (U v) + d_s s m v := by funext v; simp [d_s]
    have htop_s (m : Fin 5) : genUpSer Q (xShift0 Q x s) (etaSer η) m 0 top4V = 0 := by
      unfold genUpSer
      have hw : Cube.weight (Fin.insertNth m true top4V : Vertex 5) = 5 := by revert m; decide
      rw [dite_eq_right (by omega), ite_eq_right (by omega), map_zero]
    have hB (m : Fin 5) : eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x s) (etaSer η) m 0) Q =
        eval₂ PowerSeries.C (d_s s m) (shiftPolyBT U (killVarBT top4V Q)) := by
      have h1 : eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x s) (etaSer η) m 0) (killVarBT top4V Q) =
          eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x s) (etaSer η) m 0) Q := by
        rw [eval₂_killVarBT]; congr 1; funext v
        by_cases hv : v = top4V
        · subst hv; rw [update_self, htop_s]
        · rw [update_of_ne hv]
      rw [← h1, ← eval₂_PS_eq_shiftPolyBT, ← hdU]
    have hA (m : Fin 5) :
        eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x s) (etaSer η) m 0) (pderiv top4V Q) =
        eval₂ PowerSeries.C (d_s s m) (shiftPolyBT U (pderiv top4V Q)) := by
      rw [← eval₂_PS_eq_shiftPolyBT, ← hdU]
    rw [hB i₁, hB i₂, hA i₁, hA i₂] at hcr
    have hsh_top (m : Fin 5) :
        eval₂ PowerSeries.C (d_s s m) (shiftPolyBT U (topAt c Q)) =
          eval₂ PowerSeries.C (d_s s m) (shiftPolyBT U (killVarBT top4V Q)) +
          PowerSeries.C c * eval₂ PowerSeries.C (d_s s m) (shiftPolyBT U (pderiv top4V Q)) := by
      have h : shiftPolyBT U (topAt c Q) =
          shiftPolyBT U (killVarBT top4V Q) + C c * shiftPolyBT U (pderiv top4V Q) := by
        unfold topAt shiftPolyBT; simp only [eval₂_add, eval₂_mul, eval₂_C]
      rw [h, eval₂_add, eval₂_mul, eval₂_C]
    rw [hsh_top i₁, hsh_top i₂]
    linear_combination hcr
  have hlow_eq (m : Fin 5) :
      (fun v : Vertex 4 ↦ if hv : v ≠ top4V then
        PowerSeries.coeff 1 (etaSer η ⟨Fin.insertNth m false v, lower4_of_ne_top m hv⟩) else 0) =
      lowEta η m := by
    funext v; unfold lowEta etaSer; by_cases hv : v = top4V <;> simp [hv]
  have hd_lt (s : K) (hs : s ≠ 0) (m : Fin 5) (v : Vertex 4) (n : ℕ) (hn : n < r) :
      PowerSeries.coeff n (d_s s m v) = PowerSeries.coeff n (d_inf m v) := by
    dsimp only [d_s, d_inf]; rw [map_sub, map_sub]; congr 1
    unfold genUpSer infUpSer
    split_ifs with hlt4 heq4
    · have hne0 : Cube.weight (Fin.insertNth m true v : Vertex 5) ≠ 0 := by
        have : Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 := by
          revert m v; decide
        omega
      rw [oneStepBg5_xShift0_eq Q x s ⟨Fin.insertNth m true v, hlt4⟩ hne0]
    · exact (coeff_genLowerZ_xShift0_le_r hMA hαx hDr_van hs hu0 _).1 n hn
    · rfl
  have hd_inf0 (m : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_inf m v) = 0 := by
    rw [← hd_lt 1 one_ne_zero m v 0 (by omega)]; exact hd_coeff0 1 one_ne_zero m v
  have hd_inf1 (m : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_inf m v)) = tauUp Q b η m := by
    funext v
    rw [← hd_lt 1 one_ne_zero m v 1 (by omega)]
    exact congrFun (hd_coeff1 1 one_ne_zero m) v
  have hd_r (s : K) (hs : s ≠ 0) (m : Fin 5) (v : Vertex 4) :
      PowerSeries.coeff r (d_s s m v) - PowerSeries.coeff r (d_inf m v) =
        if Cube.weight v = 3 then
          -(s⁻¹ * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
            eval (lowEta η (missCoord (Fin.insertNth m true v))) Dr)
        else 0 := by
    dsimp only [d_s, d_inf]
    have hsub : PowerSeries.coeff r (genUpSer Q (xShift0 Q x s) (etaSer η) m 0 v - PowerSeries.C (U v)) -
        PowerSeries.coeff r (infUpSer Q x (etaSer η) m 0 v - PowerSeries.C (U v)) =
        PowerSeries.coeff r (genUpSer Q (xShift0 Q x s) (etaSer η) m 0 v) -
        PowerSeries.coeff r (infUpSer Q x (etaSer η) m 0 v) := by simp only [map_sub]; ring
    rw [hsub]; unfold genUpSer infUpSer
    have hwt : Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 :=
      wt_insertNth_true_sb m v
    by_cases hw3 : Cube.weight v = 3
    · have hlt4 : ¬ Cube.weight (Fin.insertNth m true v : Vertex 5) < 4 := by omega
      have heq4 : Cube.weight (Fin.insertNth m true v : Vertex 5) = 4 := by omega
      rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4, ite_eq_left hw3]
      have hcr := (coeff_genLowerZ_xShift0_le_r hMA hαx hDr_van hs hu0
        (missCoord (Fin.insertNth m true v))).2
      rw [hlow_eq] at hcr; linear_combination hcr
    · rw [ite_eq_right hw3]
      have hle4 := Cube.CountingCompletion.weight_le v
      by_cases hlt4 : Cube.weight (Fin.insertNth m true v : Vertex 5) < 4
      · have hne0 : Cube.weight (Fin.insertNth m true v : Vertex 5) ≠ 0 := by omega
        rw [dite_eq_left hlt4, dite_eq_left hlt4,
          oneStepBg5_xShift0_eq Q x s ⟨Fin.insertNth m true v, hlt4⟩ hne0, sub_self]
      · have heq4 : Cube.weight (Fin.insertNth m true v : Vertex 5) ≠ 4 := by omega
        rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_right heq4, ite_eq_right heq4, sub_self]
  let SH (m : Fin 5) : K :=
    ∑ q : Fin 4, eval (tauUp Q b η m) (pderiv (lagW3 q) H) * eval (lowEta η (m.succAbove q)) Dr
  let SL (m : Fin 5) : K :=
    ∑ q : Fin 4, eval (tauUp Q b η m) (pderiv (lagW3 q) L) * eval (lowEta η (m.succAbove q)) Dr
  have hsum_w3 (m : Fin 5) (s : K) (hs : s ≠ 0) (F : MvPolynomial (Vertex 4) K) :
      (∑ v : Vertex 4, eval (tauUp Q b η m) (pderiv v F) *
        (PowerSeries.coeff r (d_s s m v) - PowerSeries.coeff r (d_inf m v))) =
      -(s⁻¹ * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
        ∑ q : Fin 4, eval (tauUp Q b η m) (pderiv (lagW3 q) F) *
          eval (lowEta η (m.succAbove q)) Dr) := by
    have hfilt :
        (∑ v : Vertex 4, eval (tauUp Q b η m) (pderiv v F) *
          (PowerSeries.coeff r (d_s s m v) - PowerSeries.coeff r (d_inf m v))) =
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
          eval (tauUp Q b η m) (pderiv v F) *
            (-(s⁻¹ * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
              eval (lowEta η (missCoord (Fin.insertNth m true v))) Dr)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hd_r s hs m v]; split_ifs <;> simp
    rw [hfilt]
    have hset : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) =
        Finset.image lagW3 Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      revert v; decide
    rw [hset, Finset.sum_image (fun a' _ b' _ hab ↦ by revert a' b' hab; decide),
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [missCoord_ins_lagW3_sb m q]; ring
  have hprod_diff (s : K) (hs : s ≠ 0) (i₁ i₂ : Fin 5) :
      PowerSeries.coeff (k + a + r - 1)
        (eval₂ PowerSeries.C (d_s s i₁) (shiftPolyBT U (topAt c Q)) *
          eval₂ PowerSeries.C (d_s s i₂) (shiftPolyBT U (pderiv top4V Q))) -
      PowerSeries.coeff (k + a + r - 1)
        (eval₂ PowerSeries.C (d_inf i₁) (shiftPolyBT U (topAt c Q)) *
          eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V Q))) =
      -(s⁻¹ * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
        (SH i₁ * eval (tauUp Q b η i₂) L + eval (tauUp Q b η i₁) H * SL i₂)) := by
    obtain ⟨hH_lt, hH_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (topAt c Q)) hk1 hr2 hk_lt
      (hd_coeff0 s hs i₁) (hd_inf0 i₁) (hd_lt s hs i₁)
    obtain ⟨hL_lt, hL_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (pderiv top4V Q)) ha1 hr2 ha_lt
      (hd_coeff0 s hs i₂) (hd_inf0 i₂) (hd_lt s hs i₂)
    obtain ⟨hHs_low, hHs_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 s hs i₁)
    obtain ⟨hHi_low, hHi_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_inf0 i₁)
    obtain ⟨hLs_low, hLs_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_coeff0 s hs i₂)
    obtain ⟨hLi_low, hLi_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_inf0 i₂)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
    have hpair_mem1 : (k + r - 1, a) ∈ Finset.antidiagonal (k + a + r - 1) :=
      Finset.mem_antidiagonal.mpr (by omega)
    have hpair_mem2 : (k, a + r - 1) ∈ Finset.antidiagonal (k + a + r - 1) :=
      Finset.mem_antidiagonal.mpr (by omega)
    have hpair_ne : (k + r - 1, a) ≠ (k, a + r - 1) := fun h ↦ by
      have := congrArg Prod.fst h; dsimp only at this; omega
    have hsub_pair : ({(k + r - 1, a), (k, a + r - 1)} : Finset (ℕ × ℕ)) ⊆
        Finset.antidiagonal (k + a + r - 1) := by
      intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hpair_mem1
      · rw [Finset.mem_singleton.mp hp]; exact hpair_mem2
    rw [← Finset.sum_sdiff hsub_pair]
    have hsdiff0 : ∑ p ∈ Finset.antidiagonal (k + a + r - 1) \ {(k + r - 1, a), (k, a + r - 1)},
        (PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_s s i₁) (shiftPolyBT U (topAt c Q))) *
            PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_s s i₂) (shiftPolyBT U (pderiv top4V Q))) -
          PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_inf i₁) (shiftPolyBT U (topAt c Q))) *
            PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V Q)))) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rcases p with ⟨p₁, p₂⟩; dsimp only at hp ⊢
      by_cases hp1 : p₁ < k
      · rw [hHs_low p₁ hp1, hHi_low p₁ hp1, zero_mul, zero_mul, sub_self]
      · by_cases hp2 : p₂ < a
        · rw [hLs_low p₂ hp2, hLi_low p₂ hp2, mul_zero, mul_zero, sub_self]
        · have hp1_lt : p₁ < k + r - 1 := by
            by_contra hge
            have hp2_eq : p₂ = a := by omega
            have hp1_eq : p₁ = k + r - 1 := by omega
            exact hp.2.1 (Prod.ext hp1_eq hp2_eq)
          have hp2_lt : p₂ < a + r - 1 := by
            by_contra hge
            have hp1_eq : p₁ = k := by omega
            have hp2_eq : p₂ = a + r - 1 := by omega
            exact hp.2.2 (Prod.ext hp1_eq hp2_eq)
          rw [hH_lt p₁ hp1_lt, hL_lt p₂ hp2_lt, sub_self]
    rw [hsdiff0, zero_add, Finset.sum_pair hpair_ne]
    rw [hLs_a, hLi_a, hHs_k, hHi_k, hd_coeff1 s hs i₁, hd_coeff1 s hs i₂,
      hd_inf1 i₁, hd_inf1 i₂, ← sub_mul, ← mul_sub, hH_top_d, hL_top_d,
      hd_inf1 i₁, hd_inf1 i₂, hsum_w3 i₁ s hs H, hsum_w3 i₂ s hs L]
    dsimp only [SH, SL]; ring
  have h1 := congrArg (PowerSeries.coeff (k + a + r - 1)) (hcross_topAt 1 one_ne_zero i j)
  have hm1 := congrArg (PowerSeries.coeff (k + a + r - 1))
    (hcross_topAt (-1) (neg_ne_zero.mpr one_ne_zero) i j)
  have hd1_ij := hprod_diff 1 one_ne_zero i j
  have hd1_ji := hprod_diff 1 one_ne_zero j i
  have hdm1_ij := hprod_diff (-1) (neg_ne_zero.mpr one_ne_zero) i j
  have hdm1_ji := hprod_diff (-1) (neg_ne_zero.mpr one_ne_zero) j i
  have hcomb : (2 : K) * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
      ((SH i * eval (tauUp Q b η j) L + eval (tauUp Q b η i) H * SL j) -
        (SH j * eval (tauUp Q b η i) L + eval (tauUp Q b η j) H * SL i)) = 0 := by
    simp only [inv_one, inv_neg] at hd1_ij hd1_ji hdm1_ij hdm1_ji
    linear_combination (hd1_ij - hd1_ji - h1) - (hdm1_ij - hdm1_ji - hm1)
  have hnz : (2 : K) * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 hαx))
  have heq_S : SH i * eval (tauUp Q b η j) L - SL i * eval (tauUp Q b η j) H =
      SH j * eval (tauUp Q b η i) L - SL j * eval (tauUp Q b η i) H := by
    have h0 := (mul_eq_zero.mp hcomb).resolve_left hnz
    linear_combination h0
  dsimp only [SH, SL] at heq_S
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib] at heq_S
  have hcongr (i₁ i₂ : Fin 5) :
      ∑ q : Fin 4,
        (eval (tauUp Q b η i₁) (pderiv (lagW3 q) H) * eval (lowEta η (i₁.succAbove q)) Dr *
            eval (tauUp Q b η i₂) L -
          eval (tauUp Q b η i₁) (pderiv (lagW3 q) L) * eval (lowEta η (i₁.succAbove q)) Dr *
            eval (tauUp Q b η i₂) H) =
      ∑ q : Fin 4,
        (eval (tauUp Q b η i₂) L * eval (tauUp Q b η i₁) (pderiv (lagW3 q) H) -
          eval (tauUp Q b η i₂) H * eval (tauUp Q b η i₁) (pderiv (lagW3 q) L)) *
        eval (lowEta η (i₁.succAbove q)) Dr :=
    Finset.sum_congr rfl fun q _ ↦ by ring
  rwa [hcongr i j, hcongr j i] at heq_S

/-! ### Section 3: Universal Codimension-1 `Dr` Escape-Hatch Killer -/

private theorem pderiv_linFormV_sb (v : Vertex 4 → K) (u : Vertex 4) :
    pderiv u (linFormV v) = C (v u) := by
  classical
  unfold linFormV
  rw [map_sum]
  rw [Finset.sum_eq_single u]
  · rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      Pi.single_eq_same, mul_one]
  · intro w _ hwu
    rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      Pi.single_eq_of_ne hwu, mul_zero]
  · intro h; exact absurd (Finset.mem_univ u) h

private theorem eval_linFormV_sb (v w : Vertex 4 → K) :
    eval w (linFormV v) = ∑ r : Vertex 4, v r * w r := by
  unfold linFormV
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, eval_C, eval_X]

private def tauUpPoly_sb (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5)
    (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
  ∑ S : Vertex 5, C (tauUp Q b (Pi.single S 1) i v) * X S

set_option maxHeartbeats 800000 in
private theorem eval_tauUpPoly_sb (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) :
    eval η (tauUpPoly_sb Q b i v) = tauUp Q b η i v := by
  classical
  unfold tauUpPoly_sb
  rw [map_sum]
  have hdec : η = ∑ S : Vertex 5, η S • Pi.single S (1 : K) := by
    funext T; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : tauUp Q b η i v = ∑ S : Vertex 5, (tauUpLin Q b i (η S • Pi.single S 1)) v := by
    have h := congrFun (_root_.map_sum (tauUpLin Q b i)
      (fun S : Vertex 5 ↦ η S • Pi.single S (1 : K)) Finset.univ) v
    rw [← hdec] at h
    exact h.trans (Finset.sum_apply v Finset.univ _)
  rw [hlin]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsmul : (tauUpLin Q b i (η S • Pi.single S 1)) v = η S * tauUp Q b (Pi.single S 1) i v := by
    rw [(tauUpLin Q b i).map_smul]; rfl
  rw [map_mul, eval_C, eval_X, hsmul, mul_comm]

private def lowEtaPoly_sb (m : Fin 5) (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
  if v = top4V then 0 else X (Fin.insertNth m false v)

private theorem eval_lowEtaPoly_sb (η : Vertex 5 → K) (m : Fin 5) (v : Vertex 4) :
    eval η (lowEtaPoly_sb m v) = lowEta η m v := by
  unfold lowEtaPoly_sb lowEta
  split_ifs <;> simp

/-- If `H = C ρ₁ * linFormV v * L` (`ρ₁ ≠ 0`), `v · τ_i = v · τ_j`, and `L ∘ τ_i ≠ 0`,
`L ∘ τ_j ≠ 0`, then `dr_pair_of_sing` cancels `ρ₁ · L(τ_i) · L(τ_j)` and yields exact equality of
the `Dr`-weighted `v`-sums on faces `i` and `j`. -/
theorem dr_sum_eq_of_mul_linFormV [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {H L Dr : MvPolynomial (Vertex 4) K} {v : Vertex 4 → K} {ρ₁ : K} (hρ₁ : ρ₁ ≠ 0)
    (hHL : H = C ρ₁ * linFormV v * L)
    {i j : Fin 5}
    (hv_eq : ∀ η : Vertex 5 → K,
      ∑ r : Vertex 4, v r * tauUp Q b η i r = ∑ r : Vertex 4, v r * tauUp Q b η j r)
    (hLi : ∃ η : Vertex 5 → K, eval (tauUp Q b η i) L ≠ 0)
    (hLj : ∃ η : Vertex 5 → K, eval (tauUp Q b η j) L ≠ 0)
    (hDr : ∀ η : Vertex 5 → K,
      ∑ q : Fin 4,
        (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) H) -
          eval (tauUp Q b η j) H * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) H) -
          eval (tauUp Q b η i) H * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
        eval (lowEta η (j.succAbove q)) Dr)
    (η : Vertex 5 → K) :
    ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η (j.succAbove q)) Dr := by
  let P : MvPolynomial (Vertex 5) K :=
    ∑ q : Fin 4, C (v (lagW3 q)) * aeval (lowEtaPoly_sb (i.succAbove q)) Dr -
    ∑ q : Fin 4, C (v (lagW3 q)) * aeval (lowEtaPoly_sb (j.succAbove q)) Dr
  let G : MvPolynomial (Vertex 5) K :=
    aeval (tauUpPoly_sb Q b i) L * aeval (tauUpPoly_sb Q b j) L
  have hGi : aeval (tauUpPoly_sb Q b i) L ≠ 0 := by
    obtain ⟨η₀, hη₀⟩ := hLi
    intro h0
    have hev := congrArg (MvPolynomial.eval η₀) h0
    rw [map_zero, eval_aeval_sb] at hev
    have hf : (fun r ↦ eval η₀ (tauUpPoly_sb Q b i r)) = tauUp Q b η₀ i :=
      funext fun r ↦ eval_tauUpPoly_sb Q b η₀ i r
    rw [hf] at hev; exact hη₀ hev
  have hGj : aeval (tauUpPoly_sb Q b j) L ≠ 0 := by
    obtain ⟨η₀, hη₀⟩ := hLj
    intro h0
    have hev := congrArg (MvPolynomial.eval η₀) h0
    rw [map_zero, eval_aeval_sb] at hev
    have hf : (fun r ↦ eval η₀ (tauUpPoly_sb Q b j r)) = tauUp Q b η₀ j :=
      funext fun r ↦ eval_tauUpPoly_sb Q b η₀ j r
    rw [hf] at hev; exact hη₀ hev
  have hG : G ≠ 0 := mul_ne_zero hGi hGj
  have hP0 : P = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG fun x hx ↦ ?_
    dsimp only [G, P] at hx ⊢
    rw [map_mul, eval_aeval_sb, eval_aeval_sb] at hx
    have hfi : (fun r ↦ eval x (tauUpPoly_sb Q b i r)) = tauUp Q b x i :=
      funext fun r ↦ eval_tauUpPoly_sb Q b x i r
    have hfj : (fun r ↦ eval x (tauUpPoly_sb Q b j r)) = tauUp Q b x j :=
      funext fun r ↦ eval_tauUpPoly_sb Q b x j r
    rw [hfi, hfj] at hx
    have hterm (m₁ m₂ : Fin 5) (q : Fin 4)
        (hvm : ∑ r, v r * tauUp Q b x m₁ r = ∑ r, v r * tauUp Q b x m₂ r) :
        eval (tauUp Q b x m₂) L * eval (tauUp Q b x m₁) (pderiv (lagW3 q) H) -
          eval (tauUp Q b x m₂) H * eval (tauUp Q b x m₁) (pderiv (lagW3 q) L) =
        ρ₁ * (eval (tauUp Q b x m₁) L * eval (tauUp Q b x m₂) L) * v (lagW3 q) := by
      rw [hHL]
      have hpd : pderiv (lagW3 q) (C ρ₁ * linFormV v * L) =
          C ρ₁ * C (v (lagW3 q)) * L + C ρ₁ * linFormV v * pderiv (lagW3 q) L := by
        rw [Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_linFormV_sb]
        simp only [smul_eq_mul, mul_zero, add_zero]; ring
      rw [hpd]
      simp only [map_add, map_mul, eval_C, eval_linFormV_sb, hvm]
      ring
    have hD := hDr x
    have hLhs : ∑ q : Fin 4,
        (eval (tauUp Q b x j) L * eval (tauUp Q b x i) (pderiv (lagW3 q) H) -
          eval (tauUp Q b x j) H * eval (tauUp Q b x i) (pderiv (lagW3 q) L)) *
        eval (lowEta x (i.succAbove q)) Dr =
        (ρ₁ * (eval (tauUp Q b x i) L * eval (tauUp Q b x j) L)) *
          ∑ q : Fin 4, v (lagW3 q) * eval (lowEta x (i.succAbove q)) Dr := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hterm i j q (hv_eq x)]; ring
    have hRhs : ∑ q : Fin 4,
        (eval (tauUp Q b x i) L * eval (tauUp Q b x j) (pderiv (lagW3 q) H) -
          eval (tauUp Q b x i) H * eval (tauUp Q b x j) (pderiv (lagW3 q) L)) *
        eval (lowEta x (j.succAbove q)) Dr =
        (ρ₁ * (eval (tauUp Q b x i) L * eval (tauUp Q b x j) L)) *
          ∑ q : Fin 4, v (lagW3 q) * eval (lowEta x (j.succAbove q)) Dr := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hterm j i q (hv_eq x).symm]; ring
    rw [hLhs, hRhs] at hD
    have hfac : ρ₁ * (eval (tauUp Q b x i) L * eval (tauUp Q b x j) L) ≠ 0 :=
      mul_ne_zero hρ₁ hx
    have hsum_eq := mul_left_cancel₀ hfac hD
    rw [map_sub, map_sum, map_sum, sub_eq_zero]
    have hev_s (m : Fin 5) :
        (∑ q : Fin 4, eval x (C (v (lagW3 q)) * aeval (lowEtaPoly_sb (m.succAbove q)) Dr)) =
        ∑ q : Fin 4, v (lagW3 q) * eval (lowEta x (m.succAbove q)) Dr := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_mul, eval_C, eval_aeval_sb]
      congr 1; exact congrArg (fun f ↦ eval f Dr) (funext fun r ↦ eval_lowEtaPoly_sb x _ r)
    rw [hev_s i, hev_s j]
    exact hsum_eq
  have hev := congrArg (MvPolynomial.eval η) hP0
  dsimp only [P] at hev
  rw [map_zero, map_sub, map_sum, map_sum, sub_eq_zero] at hev
  have hev_s (m : Fin 5) :
      (∑ q : Fin 4, eval η (C (v (lagW3 q)) * aeval (lowEtaPoly_sb (m.succAbove q)) Dr)) =
      ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η (m.succAbove q)) Dr := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul, eval_C, eval_aeval_sb]
    congr 1; exact congrArg (fun f ↦ eval f Dr) (funext fun r ↦ eval_lowEtaPoly_sb η _ r)
  rwa [hev_s i, hev_s j] at hev

private theorem succAbove_adj_eq_sb (k : Fin 4) (q : Fin 4) (hq : q ≠ k) :
    (k.castSucc : Fin 5).succAbove q = k.succ.succAbove q := by
  revert k q hq; decide

private theorem succAbove_castSucc_self_sb (k : Fin 4) :
    (k.castSucc : Fin 5).succAbove k = k.succ := by
  revert k; decide

private theorem succAbove_succ_self_sb (k : Fin 4) :
    k.succ.succAbove k = k.castSucc := by
  revert k; decide

private theorem ins_succ_false_self_sb :
    ∀ (k : Fin 4) (v : Vertex 4),
      (Fin.insertNth k.succ false v : Vertex 5) k.succ = false := by decide

private theorem removeNth_ins_succ_false_sb :
    ∀ (k : Fin 4) (v : Vertex 4) (r : Fin 4),
      Fin.removeNth k.succ (Fin.insertNth k.succ false v : Vertex 5) r = v r := by decide

/-- If `Dr(lowEta η k.succ) = Dr(lowEta η k.castSucc)` for all `η`, then `Dr` is independent of
every vertex `u : Vertex 4` with `u k = true`! -/
theorem degreeOf_eq_zero_of_dr_adj_eq [Infinite K]
    {Dr : MvPolynomial (Vertex 4) K} {k : Fin 4}
    (hDr_top : Dr.degreeOf top4V = 0)
    (heq : ∀ η : Vertex 5 → K, eval (lowEta η k.succ) Dr = eval (lowEta η k.castSucc) Dr)
    {u : Vertex 4} (hu : u k = true) :
    Dr.degreeOf u = 0 := by
  by_cases hutop : u = top4V
  · subst hutop; exact hDr_top
  -- It suffices to show `pderiv u Dr`? Even simpler: show `eval (update w u t) Dr = eval w Dr` for all `w, t`!
  -- Because `Fin.insertNth k.succ false u` has bit `k = true` and bit `k+1 = false`, it is NOT in
  -- the image of `Fin.insertNth k.castSucc false`!
  have hnot_in : ∀ w : Vertex 4,
      (Fin.insertNth k.castSucc false w : Vertex 5) ≠ (Fin.insertNth k.succ false u : Vertex 5) := by
    intro w h
    have hk := congrFun h k.castSucc
    rw [ins_castSucc_false_self_sb k w, ins_succ_false_castSucc_sb k u, hu] at hk
    exact Bool.false_ne_true hk
  have hins_inj : ∀ w₁ w₂ : Vertex 4,
      (Fin.insertNth k.succ false w₁ : Vertex 5) = (Fin.insertNth k.succ false w₂ : Vertex 5) →
        w₁ = w₂ := by
    intro w₁ w₂ h; funext r
    have hr := congrFun h (k.succ.succAbove r)
    simpa using hr
  have hconst : ∀ (w : Vertex 4 → K) (t : K), eval (update w u t) Dr = eval w Dr := by
    intro w t
    let η (S : Vertex 5) : K :=
      if S k.succ = false then w (Fin.removeNth k.succ S) else 0
    let η' (S : Vertex 5) : K :=
      update η (Fin.insertNth k.succ false u) t S
    have hlow_succ : lowEta η k.succ = update w top4V 0 := by
      funext v
      unfold lowEta
      by_cases hv : v = top4V
      · subst hv; simp
      · rw [ite_eq_right hv, update_of_ne hv]
        dsimp only [η]
        have hrem : Fin.removeNth k.succ (Fin.insertNth k.succ false v : Vertex 5) = v :=
          funext (removeNth_ins_succ_false_sb k v)
        rw [ite_eq_left (ins_succ_false_self_sb k v), hrem]
    have hlow_succ' : lowEta η' k.succ = update (update w u t) top4V 0 := by
      funext v
      unfold lowEta
      by_cases hv : v = top4V
      · subst hv; simp
      · rw [ite_eq_right hv, update_of_ne hv]
        dsimp only [η']
        by_cases hvu : v = u
        · subst hvu; rw [update_self, update_self]
        · have hne : (Fin.insertNth k.succ false v : Vertex 5) ≠
              (Fin.insertNth k.succ false u : Vertex 5) := fun h ↦ hvu (hins_inj v u h)
          rw [update_of_ne hne, update_of_ne hvu]
          dsimp only [η]
          have hrem : Fin.removeNth k.succ (Fin.insertNth k.succ false v : Vertex 5) = v :=
            funext (removeNth_ins_succ_false_sb k v)
          rw [ite_eq_left (ins_succ_false_self_sb k v), hrem]
    have hlow_cast : lowEta η' k.castSucc = lowEta η k.castSucc := by
      funext v
      unfold lowEta
      by_cases hv : v = top4V
      · subst hv; simp
      · rw [ite_eq_right hv, ite_eq_right hv]
        exact update_of_ne (hnot_in v) t η
    have htop_eq (f : Vertex 4 → K) : eval (update f top4V 0) Dr = eval f Dr :=
      eval_eq_of_degreeOf_zero_outside_sb (P := fun v ↦ v ≠ top4V)
        (fun v hv ↦ by rw [not_not] at hv; subst hv; exact hDr_top)
        (fun v hv ↦ update_of_ne hv 0 f)
    calc eval (update w u t) Dr
        = eval (update (update w u t) top4V 0) Dr := (htop_eq _).symm
      _ = eval (lowEta η' k.succ) Dr := by rw [hlow_succ']
      _ = eval (lowEta η' k.castSucc) Dr := heq η'
      _ = eval (lowEta η k.castSucc) Dr := by rw [hlow_cast]
      _ = eval (lowEta η k.succ) Dr := (heq η).symm
      _ = eval (update w top4V 0) Dr := by rw [hlow_succ]
      _ = eval w Dr := htop_eq w
  -- Now `eval (update w u t) Dr = eval w Dr` for all `w, t` implies `Dr.degreeOf u = 0`!
  by_contra hdeg
  have hpos : 0 < Dr.degreeOf u := Nat.pos_of_ne_zero hdeg
  -- Write `Dr` as a polynomial in `X u` via `finSuccEquiv`? Simpler: `Dr` is a sum of monomials,
  -- pick `w` where the leading coeff in `X u` is nonzero, then `t ↦ eval (update w u t) Dr` is a
  -- univariate polynomial of degree `Dr.degreeOf u ≥ 1` that is constant!
  let coeffTop : MvPolynomial (Vertex 4) K :=
    ∑ s ∈ Dr.support.filter (fun s ↦ s u = Dr.degreeOf u),
      monomial (s - Finsupp.single u (Dr.degreeOf u)) (Dr.coeff s)
  have hct_ne : coeffTop ≠ 0 := by
    have hex : ∃ s ∈ Dr.support, s u = Dr.degreeOf u := by
      rw [degreeOf_eq_sup] at hpos ⊢
      have hne_s : Dr.support.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp] at hpos; simp at hpos
      obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup Dr.support hne_s (fun m ↦ m u)
      exact ⟨s, hs, hmax.symm⟩
    obtain ⟨s₀, hs₀, hs₀u⟩ := hex
    intro h0
    have hc := congrArg (fun F : MvPolynomial (Vertex 4) K ↦
      F.coeff (s₀ - Finsupp.single u (Dr.degreeOf u))) h0
    rw [MvPolynomial.coeff_zero] at hc
    dsimp only [coeffTop] at hc
    rw [coeff_sum] at hc
    rw [Finset.sum_eq_single s₀] at hc
    · rw [coeff_monomial, if_pos rfl] at hc
      exact (mem_support_iff.mp hs₀) hc
    · intro s hs hne
      rw [Finset.mem_filter] at hs
      rw [coeff_monomial, if_neg]
      intro heq_sub
      apply hne
      ext r
      have hr := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f r) heq_sub
      by_cases hru : r = u
      · subst hru; rw [hs.2, hs₀u]
      · simp [hru] at hr; exact hr
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hs₀, hs₀u⟩) hnot
  obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hct_ne
  let p : Polynomial K := aeval (fun r ↦ if r = u then Polynomial.X else Polynomial.C (w r)) Dr
  have hp_eval (t : K) : p.eval t = eval (update w u t) Dr := by
    have hall : ∀ F : MvPolynomial (Vertex 4) K,
        Polynomial.eval t (aeval (fun r ↦ if r = u then Polynomial.X else Polynomial.C (w r)) F) =
          eval (update w u t) F := by
      intro F
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
      | mul_X f r ih =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
        by_cases hru : r = u
        · subst hru; simp
        · simp [hru]
    exact hall Dr
  have hp_const : p = Polynomial.C (eval w Dr) := Polynomial.funext fun t ↦ by
    rw [hp_eval, hconst w t, Polynomial.eval_C]
  set d : ℕ := Dr.degreeOf u with hd_def
  have hp_coeff : p.coeff d = eval w coeffTop := by
    dsimp only [p, coeffTop]
    rw [← hd_def]
    conv_lhs => arg 1; rw [Dr.as_sum, map_sum]
    rw [Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
    have hprod : (∏ r ∈ s.support, (if r = u then Polynomial.X else Polynomial.C (w r)) ^ s r) =
        Polynomial.C (∏ r ∈ s.support.erase u, w r ^ s r) * Polynomial.X ^ s u := by
      by_cases hu_mem : u ∈ s.support
      · rw [← Finset.mul_prod_erase s.support _ hu_mem, ite_eq_left rfl]
        have herase : (∏ r ∈ s.support.erase u,
            (if r = u then Polynomial.X else Polynomial.C (w r)) ^ s r) =
            Polynomial.C (∏ r ∈ s.support.erase u, w r ^ s r) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hr), map_pow]
        rw [herase]; ring
      · have hsu0 : s u = 0 := by simpa [Finsupp.mem_support_iff] using hu_mem
        rw [hsu0, pow_zero, mul_one, Finset.erase_eq_of_notMem hu_mem, map_prod]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hru : r ≠ u := fun h ↦ hu_mem (h ▸ hr)
        rw [ite_eq_right hru, map_pow]
    rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hsu : s u = d
    · rw [ite_eq_left hsu.symm, ite_eq_left hsu, eval_monomial, Finsupp.prod]
      congr 1
      have hsupp_sub : (s - Finsupp.single u d).support = s.support.erase u := by
        ext r; simp only [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.tsub_apply]
        by_cases hru : r = u
        · subst hru; simp [hsu]
        · simp [hru]
      rw [hsupp_sub]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hru : r ≠ u := Finset.ne_of_mem_erase hr
      simp [hru]
    · rw [ite_eq_right (Ne.symm hsu), ite_eq_right hsu]
  have hc0 : p.coeff d = 0 := by
    rw [hp_const, Polynomial.coeff_C, ite_eq_right (Nat.ne_of_gt hpos)]
  rw [hp_coeff] at hc0
  exact hw hc0

/-- **5-Line Universal `Dr` Killer (≥ 3 nonzero `W₃` entries in `v`):**
if `Dr = homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q)) ≠ 0` (`r ≥ 1`),
`∑ q, v (lagW3 q) * eval (lowEta η (i.succAbove q)) Dr` is independent of `i : Fin 5`, and at least
THREE of the four weight-3 entries `v (lagW3 q)` are nonzero (equivalently: `∃ k₀, ∀ k ≠ k₀, v (lagW3 k) ≠ 0`),
then `False`! -/
private theorem exists_bit_true_ne_sb :
    ∀ (k₀ : Fin 4) (u : Vertex 4), u ≠ singV k₀ → u ≠ bot4V →
      ∃ k : Fin 4, k ≠ k₀ ∧ u k = true := by decide

private theorem wt_singV_sb : ∀ (k : Fin 4), Cube.weight (singV k) = 1 := by decide

theorem false_of_dr_sum_eq_of_three_w3_ne_zero [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (m : Fin 3 → K) {r : ℕ} (hr1 : 1 ≤ r)
    (hDr_ne : homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q)) ≠ 0)
    {v : Vertex 4 → K}
    (h3 : ∃ k₀ : Fin 4, ∀ k : Fin 4, k ≠ k₀ → v (lagW3 k) ≠ 0)
    (hsum_eq : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4, v (lagW3 q) *
        eval (lowEta η (i.succAbove q)) (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))) =
      ∑ q : Fin 4, v (lagW3 q) *
        eval (lowEta η (j.succAbove q)) (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q)))) :
    False := by
  classical
  set Dr := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q)) with hDr_def
  obtain ⟨k₀, hk₀⟩ := h3
  have hDr_bot : Dr.degreeOf bot4V = 0 := by
    have h1 := (botTopDisc_deg_bot_top hMA).1
    have h2 := degreeOf_shiftPolyBT_eq_zero (midProf m) h1
    exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans_eq h2)
  have hDr_top : Dr.degreeOf top4V = 0 := by
    have h1 := (botTopDisc_deg_bot_top hMA).2
    have h2 := degreeOf_shiftPolyBT_eq_zero (midProf m) h1
    exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans_eq h2)
  have hadj (k : Fin 4) (hk : k ≠ k₀) (η : Vertex 5 → K) :
      eval (lowEta η k.succ) Dr = eval (lowEta η k.castSucc) Dr := by
    have hdiff := hsum_eq k.castSucc k.succ η
    have hsub : ∑ q : Fin 4, v (lagW3 q) *
        (eval (lowEta η (k.castSucc.succAbove q)) Dr -
          eval (lowEta η (k.succ.succAbove q)) Dr) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hdiff
    rw [Finset.sum_eq_single k] at hsub
    · rw [succAbove_castSucc_self_sb, succAbove_succ_self_sb] at hsub
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (hk₀ k hk))
    · intro q _ hqk
      rw [succAbove_adj_eq_sb k q hqk, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  -- Therefore `Dr.degreeOf u = 0` for EVERY vertex `u ≠ singV k₀`!
  have hdeg_zero : ∀ u : Vertex 4, u ≠ singV k₀ → Dr.degreeOf u = 0 := by
    intro u hu
    by_cases hub : u = bot4V
    · subst hub; exact hDr_bot
    · obtain ⟨k, hkk₀, huk⟩ := exists_bit_true_ne_sb k₀ u hu hub
      exact degreeOf_eq_zero_of_dr_adj_eq hDr_top (hadj k hkk₀) huk
  -- Since `Dr` is homogeneous of degree `r ≥ 1` and only depends on `singV k₀`,
  -- `Dr = C α * X (singV k₀) ^ r`, yet `eval (midProf ![1, 0, 0]) Dr = 0` forces `α = 0`!
  have hvan1 := eval_homogPartBT_botTopDisc_midProf_eq_zero hMA hα hΔ m ![1, 0, 0] r
  apply hDr_ne
  ext s
  rw [AddMonoidAlgebra.coeff_zero]
  by_cases hs : s = Finsupp.single (singV k₀) r
  · subst hs
    have hev_single : eval (midProf ![1, 0, 0]) Dr = Dr.coeff (Finsupp.single (singV k₀) r) := by
      conv_lhs => rw [Dr.as_sum, map_sum]
      rw [Finset.sum_eq_single (Finsupp.single (singV k₀) r)]
      · rw [eval_monomial, Finsupp.prod_single_index (by simp)]
        have hwt1 : Cube.weight (singV k₀) = 1 := wt_singV_sb k₀
        have hwf : weightFin5 (singV k₀) = 1 := Fin.ext (by simp [weightFin5, hwt1])
        simp [midProf, hwf]
      · intro t ht hne
        exfalso
        apply hne
        have ht_sum : t.sum (fun _ e ↦ e) = r := by
          rw [mem_support_iff, hDr_def, coeff_homogPartBT] at ht
          split_ifs at ht with h
          · exact h
          · exact absurd rfl ht
        have ht_other (u : Vertex 4) (hu : u ≠ singV k₀) : t u = 0 :=
          Nat.eq_zero_of_le_zero ((monomial_le_degreeOf u ht).trans_eq (hdeg_zero u hu))
        ext u
        by_cases hu : u = singV k₀
        · subst hu
          rw [Finsupp.single_eq_same, ← ht_sum, Finsupp.sum]
          by_cases hmem : singV k₀ ∈ t.support
          · rw [Finset.sum_eq_single (singV k₀)]
            · intro w hw hne'; exact absurd (ht_other w hne') (Finsupp.mem_support_iff.mp hw)
            · intro h; exact absurd hmem h
          · have h0 : t.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
              by_cases hwk : w = singV k₀
              · subst hwk; exact hmem hw
              · exact Finsupp.mem_support_iff.mp hw (ht_other w hwk)
            rw [Finsupp.sum, h0] at ht_sum; simp at ht_sum; omega
        · rw [Finsupp.single_eq_of_ne hu]; exact ht_other u hu
      · intro hnot
        rw [mem_support_iff, not_not] at hnot
        rw [hnot, eval_monomial, zero_mul]
    rw [← hev_single]; exact hvan1
  · by_contra hne0
    have hmem : s ∈ Dr.support := mem_support_iff.mpr hne0
    have hs_sum : s.sum (fun _ e ↦ e) = r := by
      rw [mem_support_iff, hDr_def, coeff_homogPartBT] at hmem
      split_ifs at hmem with h
      · exact h
      · exact absurd rfl hmem
    have hs_other (u : Vertex 4) (hu : u ≠ singV k₀) : s u = 0 :=
      Nat.eq_zero_of_le_zero ((monomial_le_degreeOf u hmem).trans_eq (hdeg_zero u hu))
    apply hs
    ext u
    by_cases hu : u = singV k₀
    · subst hu
      rw [Finsupp.single_eq_same, ← hs_sum, Finsupp.sum]
      by_cases hm : singV k₀ ∈ s.support
      · rw [Finset.sum_eq_single (singV k₀)]
        · intro w hw hne'; exact absurd (hs_other w hne') (Finsupp.mem_support_iff.mp hw)
        · intro h; exact absurd hm h
      · have h0 : s.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
          by_cases hwk : w = singV k₀
          · subst hwk; exact hm hw
          · exact Finsupp.mem_support_iff.mp hw (hs_other w hwk)
        rw [Finsupp.sum, h0] at hs_sum; simp at hs_sum; omega
    · rw [Finsupp.single_eq_of_ne hu]; exact hs_other u hu

private theorem degreeOf_shiftPolyBT_le_sb {σ : Type*} [DecidableEq σ] (U : σ → K)
    {F : MvPolynomial σ K} {u : σ} (hdeg : F.degreeOf u ≤ 1) :
    (shiftPolyBT U F).degreeOf u ≤ 1 := by
  classical
  unfold shiftPolyBT
  conv_lhs => rw [F.as_sum]
  rw [eval₂_sum]
  refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le u _ _).trans ?_
  rw [degreeOf_C, zero_add]
  have hm_le : m u ≤ 1 := (monomial_le_degreeOf u hm).trans hdeg
  rw [Finsupp.prod]
  refine (degreeOf_prod_le u _ _).trans ?_
  have hterm : ∀ v ∈ m.support, ((X v + C (U v) : MvPolynomial σ K) ^ m v).degreeOf u ≤
      if v = u then m u else 0 := by
    intro v _
    refine (degreeOf_pow_le u _ _).trans ?_
    by_cases hvu : v = u
    · subst hvu
      rw [ite_eq_left rfl]
      have h1 : (X v + C (U v) : MvPolynomial σ K).degreeOf v ≤ 1 := by
        refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
        · rw [degreeOf_X, ite_eq_left rfl]
        · rw [degreeOf_C]; exact Nat.zero_le _
      exact (Nat.mul_le_mul_left _ h1).trans (by omega)
    · rw [ite_eq_right hvu]
      have h0 : (X v + C (U v) : MvPolynomial σ K).degreeOf u = 0 := by
        refine Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (max_le ?_ ?_))
        · rw [degreeOf_X, ite_eq_right (Ne.symm hvu)]
        · rw [degreeOf_C]
      rw [h0, mul_zero]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs <;> omega

private theorem degreeOf_homogPartBT_le_one_sb (k : ℕ) {F : MvPolynomial (Vertex 4) K}
    {u : Vertex 4} (hdeg : F.degreeOf u ≤ 1) :
    (homogPartBT k F).degreeOf u ≤ 1 :=
  (degreeOf_homogPartBT_le k u F).trans hdeg

private theorem eval_homogPart_pderiv_top_update_sb [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (U w : Vertex 4 → K) (a : ℕ) :
    eval w (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) =
      eval (update w top4V 0) (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) := by
  have h1 := eval_homogPart_topAt_update hMA 1 U w a
  have h0 := eval_homogPart_topAt_update hMA 0 U w a
  rw [homogPart_topAt_eq Q U 1 a, map_add, map_mul, eval_C, one_mul,
    map_add, map_mul, eval_C, one_mul] at h1
  linear_combination h1 - h0

private theorem mul_linFormV_pow_of_invHyperplane_sb [Infinite K] [CharZero K]
    {H L : MvPolynomial (Vertex 4) K} {v : Vertex 4 → K}
    (hv_top : v top4V = 0) {u₀ : Vertex 4} (hu₀_top : u₀ ≠ top4V) (hvu₀ : v u₀ ≠ 0)
    {k a : ℕ} (hH_hom : ∀ s : K, ∀ w, eval (fun r ↦ s * w r) H = s ^ k * eval w H)
    (hL_hom : ∀ s : K, ∀ w, eval (fun r ↦ s * w r) L = s ^ a * eval w L)
    (hHtop : ∀ w, eval w H = eval (update w top4V 0) H)
    (hLtop : ∀ w, eval w L = eval (update w top4V 0) L)
    (hL_ne : L ≠ 0) (hH_ne : H ≠ 0)
    (hInv : ∀ e : Vertex 4 → K, e top4V = 0 → (∑ r : Vertex 4, v r * e r = 0) →
      ∀ w : Vertex 4 → K, eval (w + e) H * eval w L = eval w H * eval (w + e) L) :
    (a ≤ k ∧ ∃ ρ : K, ρ ≠ 0 ∧ H = C ρ * (linFormV v) ^ (k - a) * L) ∨
    (k < a ∧ ∃ ρ : K, ρ ≠ 0 ∧ L = C ρ * (linFormV v) ^ (a - k) * H) := by
  classical
  -- Evaluate along `w ↦ (v · w) / v u₀ • e_{u₀}`: since `w - ((v · w)/v u₀) e_{u₀} ∈ ker v`,
  -- `(H / L)(w) = (H / L)(t • e_{u₀}) = t^{k - a} * (H / L)(e_{u₀})`!
  let basePt : Vertex 4 → K := fun r ↦ if r = u₀ then (v u₀)⁻¹ else 0
  have hbase_top : basePt top4V = 0 := by simp [basePt, Ne.symm hu₀_top]
  have hv_base : ∑ r : Vertex 4, v r * basePt r = 1 := by
    rw [Finset.sum_eq_single u₀]
    · simp [basePt, hvu₀]
    · intro r _ hr; simp [basePt, hr]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  -- Pick `w₀` with `L(w₀) ≠ 0`, `H(w₀) ≠ 0`, and `v · w₀ ≠ 0`!
  have hlin_ne : linFormV v ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval basePt) h0
    rw [map_zero, eval_linFormV_sb, hv_base] at h1
    exact one_ne_zero h1
  obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero hL_ne hH_ne) hlin_ne)
  simp only [map_mul, mul_ne_zero_iff] at hw₀
  obtain ⟨⟨hLw₀, hHw₀⟩, hvw₀⟩ := hw₀
  set w₀' : Vertex 4 → K := update w₀ top4V 0
  have hLw₀' : eval w₀' L ≠ 0 := by rwa [← hLtop w₀]
  have hHw₀' : eval w₀' H ≠ 0 := by rwa [← hHtop w₀]
  set t₀ : K := ∑ r : Vertex 4, v r * w₀' r
  have ht₀ : t₀ ≠ 0 := by
    have heq : t₀ = eval w₀ (linFormV v) := by
      rw [eval_linFormV_sb]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r = top4V
      · subst hr; simp [hv_top]
      · simp [w₀', update_of_ne hr]
    rwa [heq]
  -- For ANY `w : Vertex 4 → K`, let `w' = update w top4V 0`, `t = ∑ r, v r * w' r`.
  -- Then `e := w' - (t / t₀) • w₀'` satisfies `e top4V = 0` and `∑ r, v r * e r = 0`!
  have hrel (w : Vertex 4 → K) :
      eval w H * eval w₀' L * t₀ ^ k * (eval w (linFormV v)) ^ a =
        eval w₀' H * eval w L * t₀ ^ a * (eval w (linFormV v)) ^ k := by
    set w' : Vertex 4 → K := update w top4V 0
    set t : K := ∑ r : Vertex 4, v r * w' r
    have ht_eq : t = eval w (linFormV v) := by
      rw [eval_linFormV_sb]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r = top4V
      · subst hr; simp [hv_top]
      · simp [w', update_of_ne hr]
    rw [← ht_eq, hHtop w, hLtop w]
    let e : Vertex 4 → K := fun r ↦ w' r - (t / t₀) * w₀' r
    have he_top : e top4V = 0 := by simp [e, w', w₀']
    have hve : ∑ r : Vertex 4, v r * e r = 0 := by
      have h1 : (∑ r : Vertex 4, v r * e r) =
          (∑ r : Vertex 4, v r * w' r) - (t / t₀) * (∑ r : Vertex 4, v r * w₀' r) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [e]; ring
      rw [h1]
      change t - t / t₀ * t₀ = 0
      field_simp [ht₀]; ring
    have hi := hInv e he_top hve (fun r ↦ (t / t₀) * w₀' r)
    have hadd : (fun r ↦ (t / t₀) * w₀' r) + e = w' := by
      funext r; dsimp only [e, Pi.add_apply]; ring
    rw [hadd, hH_hom (t / t₀) w₀', hL_hom (t / t₀) w₀'] at hi
    rw [div_pow, div_pow] at hi
    have htk : t₀ ^ k ≠ 0 := pow_ne_zero k ht₀
    have hta : t₀ ^ a ≠ 0 := pow_ne_zero a ht₀
    field_simp [htk, hta] at hi ⊢
    linear_combination hi
  rcases le_or_gt a k with hak | hka
  · left
    set ρ : K := eval w₀' H / (eval w₀' L * t₀ ^ (k - a))
    refine ⟨hak, ρ, div_ne_zero hHw₀' (mul_ne_zero hLw₀' (pow_ne_zero _ ht₀)), ?_⟩
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hlin_ne fun w hvw ↦ ?_)
    have h := hrel w
    rw [map_sub, map_mul, map_mul, eval_C, map_pow, sub_eq_zero]
    have hpow : t₀ ^ k = t₀ ^ a * t₀ ^ (k - a) := by rw [← pow_add, Nat.add_sub_of_le hak]
    have hpow2 : (eval w (linFormV v)) ^ k =
        (eval w (linFormV v)) ^ a * (eval w (linFormV v)) ^ (k - a) := by
      rw [← pow_add, Nat.add_sub_of_le hak]
    rw [hpow, hpow2] at h
    have hfa : t₀ ^ a * (eval w (linFormV v)) ^ a ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ht₀) (pow_ne_zero _ hvw)
    have hmul : eval w H * eval w₀' L * t₀ ^ (k - a) =
        eval w₀' H * eval w L * (eval w (linFormV v)) ^ (k - a) :=
      mul_right_cancel₀ hfa (by linear_combination h)
    dsimp only [ρ]
    field_simp [hLw₀', pow_ne_zero (k - a) ht₀]
    linear_combination hmul
  · right
    set ρ : K := eval w₀' L / (eval w₀' H * t₀ ^ (a - k))
    refine ⟨hka, ρ, div_ne_zero hLw₀' (mul_ne_zero hHw₀' (pow_ne_zero _ ht₀)), ?_⟩
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hlin_ne fun w hvw ↦ ?_)
    have h := hrel w
    rw [map_sub, map_mul, map_mul, eval_C, map_pow, sub_eq_zero]
    have hpow : t₀ ^ a = t₀ ^ k * t₀ ^ (a - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hka)]
    have hpow2 : (eval w (linFormV v)) ^ a =
        (eval w (linFormV v)) ^ k * (eval w (linFormV v)) ^ (a - k) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hka)]
    rw [hpow, hpow2] at h
    have hfk : t₀ ^ k * (eval w (linFormV v)) ^ k ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ht₀) (pow_ne_zero _ hvw)
    have hmul : eval w L * eval w₀' H * t₀ ^ (a - k) =
        eval w₀' L * eval w H * (eval w (linFormV v)) ^ (a - k) :=
      mul_right_cancel₀ hfk (by linear_combination -h)
    dsimp only [ρ]
    field_simp [hHw₀', pow_ne_zero (a - k) ht₀]
    linear_combination hmul

private theorem pow_le_one_of_mul_linFormV_pow_sb [Infinite K]
    {F G : MvPolynomial (Vertex 4) K} {v : Vertex 4 → K} {d : ℕ} {ρ : K}
    (hρ : ρ ≠ 0) (hF_ne : F ≠ 0) {u : Vertex 4} (hvu : v u ≠ 0)
    (hG1 : G.degreeOf u ≤ 1) (heq : G = C ρ * (linFormV v) ^ d * F) : d ≤ 1 := by
  have hlin_deg : (linFormV v).degreeOf u = 1 := by
    have hle : (linFormV v).degreeOf u ≤ 1 := by
      unfold linFormV
      refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun r _ ↦ ?_)
      refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add, degreeOf_X]
      split_ifs <;> omega
    have hge : 1 ≤ (linFormV v).degreeOf u := by
      have hc : (linFormV v).coeff (Finsupp.single u 1) = v u := by
        unfold linFormV
        rw [coeff_sum, Finset.sum_eq_single u]
        · rw [coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one]
        · intro r _ hru
          rw [coeff_C_mul, coeff_X, ite_eq_right, mul_zero]
          intro h
          have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f r) h
          simp [Ne.symm hru] at this
        · intro h; exact absurd (Finset.mem_univ u) h
      have hmem : Finsupp.single u 1 ∈ (linFormV v).support :=
        mem_support_iff.mpr (by rw [hc]; exact hvu)
      simpa using monomial_le_degreeOf u hmem
    omega
  have hlin_ne : linFormV v ≠ 0 := by intro h0; rw [h0, degreeOf_zero] at hlin_deg; omega
  have hpow_deg : ∀ n : ℕ, ((linFormV v) ^ n).degreeOf u = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, MvPolynomial.degreeOf_mul_eq (pow_ne_zero n hlin_ne) hlin_ne, ih, hlin_deg]
  have hG_deg : G.degreeOf u = d + F.degreeOf u := by
    rw [heq, MvPolynomial.degreeOf_mul_eq (mul_ne_zero (C_ne_zero.mpr hρ) (pow_ne_zero d hlin_ne)) hF_ne,
      MvPolynomial.degreeOf_mul_eq (C_ne_zero.mpr hρ) (pow_ne_zero d hlin_ne),
      degreeOf_C, zero_add, hpow_deg d]
  omega

private theorem upLimB_layB_sb (x₀ x₁ x₂ x₃ φ : K) (i : Fin 5) :
    upLimB (layB x₀ x₁ x₂ x₃) (fun _ ↦ φ) i = topProfile x₁ x₂ x₃ (fun _ ↦ φ) 0 := by
  funext v
  have hw : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by
    revert i v; decide
  have hle := Cube.CountingCompletion.weight_le v
  unfold upLimB topProfile
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
      Cube.weight v = 4 by omega) with h | h | h | h | h
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h]
  · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]

private theorem s2_layered_setup_sb {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    (∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0) ∧
    (∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i = layU Q x₀ x₁ x₂ x₃) ∧
    eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 ∧
    eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  have hreg : ∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    intro m; rw [lower4_layB_sb, eval_layer_A_sb hMA]; exact hN
  have hlow : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m; unfold lowVal
    rw [lower4_layB_sb, eval_layer_A_sb hMA, eval_layer_B_sb hMA]
    have hN' := hN; rw [eval_allDegA_sb] at hN' ⊢; rw [eval_allDegB_sb]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    show _ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q)
    rw [div_eq_div_iff hN' hα]; linear_combination (-1 : K) * hd
  have hU : ∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    intro i; rw [hlow, upLimB_layB_sb]; rfl
  have hmid : midTriple x = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hshift : shift4Val Q x = ![x₁, x₂, x₃, φ] := rfl
  have hαm : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hα
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαm
    rw [hA1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_A_sb hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαm
    rw [hB1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_B_sb hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  exact ⟨hreg, hU, hAU, hBU⟩

set_option maxHeartbeats 800000 in
/-- **Universal Codimension-1 Invariant-Hyperplane + `Dr` Exclusion (≥ 3 nonzero `W₃` entries):**
Inside `Sing`, if `Dr ≠ 0`, `v · τ_i = v · τ_j` across ALL `Fin 5`, at least THREE of the four
weight-3 entries `v (lagW3 q)` are nonzero, `L ∘ τ_j ≠ 0` for all `j : Fin 5`, and every
`hpair`-satisfying pair `(H, L)` is invariant under `ker(v)`, then `False`! (Eliminates the
`hv_L` / `hv_low` escape hatch of `topAt_eq_zero_of_invHyperplane` unconditionally!) -/
theorem false_of_invHyperplane_of_dr_w3_ge3 [CharZero K] [IsAlgClosed K]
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
    (v : Vertex 4 → K) (hv_top : v top4V = 0)
    (hv_w3 : ∃ k₀ : Fin 4, ∀ k : Fin 4, k ≠ k₀ → v (lagW3 k) ≠ 0)
    (hv_tau_eq : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ r : Vertex 4, v r * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i r =
        ∑ r : Vertex 4, v r * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j r)
    (hL_nz : ∀ a, homogPartBT a (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) ≠ 0 →
      (∀ m < a, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0) →
      ∀ j : Fin 5, ∃ η : Vertex 5 → K,
        eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j)
          (homogPartBT a (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q))) ≠ 0)
    (hInvHyp : ∀ (H L : MvPolynomial (Vertex 4) K), L ≠ 0 →
      (∀ j : Fin 5, ∃ η : Vertex 5 → K,
        eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) L ≠ 0) →
      (∀ w, eval w H = eval (update w top4V 0) H) →
      (∀ w, eval w L = eval (update w top4V 0) L) →
      (∀ i j : Fin 5, ∀ η : Vertex 5 → K,
        eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) H *
          eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) L =
        eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) H *
          eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) L) →
      ∀ e : Vertex 4 → K, e top4V = 0 → (∑ r : Vertex 4, v r * e r = 0) →
      ∀ w : Vertex 4 → K, eval (w + e) H * eval w L = eval w H * eval (w + e) L) :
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
  obtain ⟨hreg, hU_all, hAU, hBU⟩ := s2_layered_setup_sb hC hΔ hA1 hB1
    (by rwa [hmid]) (by rwa [hx'])
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_sb hC))
  set a : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 := by
    intro m hm; by_contra hne; exact Nat.find_min hexA hm hne
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hLa_ne; exact hLa_ne (homogPart_zero_shift_eq_zero _ U hAU)
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V Q)) with hL_def
  have hL_nz_all : ∀ j : Fin 5, ∃ η : Vertex 5 → K, eval (tauUp Q b η j) L ≠ 0 :=
    hL_nz a hLa_ne hAmin
  set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c Q))
  have hH0 (c : K) : H c 0 = 0 := by
    apply homogPart_zero_shift_eq_zero
    rw [hU_def]
    simp only [topAt, map_add, map_mul, eval_C, hAU, hBU, mul_zero, add_zero]
  -- Pick a nonzero `W₃` coordinate `u₀ = lagW3 k₁` with `v u₀ ≠ 0`
  obtain ⟨k₀, hk₀⟩ := hv_w3
  have hex_k1 : ∃ k₁ : Fin 4, k₁ ≠ k₀ := by
    rcases eq_or_ne (0 : Fin 4) k₀ with rfl | hne
    · exact ⟨1, by decide⟩
    · exact ⟨0, hne⟩
  obtain ⟨k₁, hk₁⟩ := hex_k1
  set u₀ : Vertex 4 := lagW3 k₁
  have hu₀_top : u₀ ≠ top4V := lagW3_ne_top4V_sb k₁
  have hvu₀ : v u₀ ≠ 0 := hk₀ k₁ hk₁
  have hL_deg (u : Vertex 4) : L.degreeOf u ≤ 1 :=
    degreeOf_homogPartBT_le_one_sb a
      (degreeOf_shiftPolyBT_le_sb U ((pderiv_degreeOf_le_bt top4V u Q).trans (hMA u)))
  have hH_deg (c : K) (k : ℕ) (u : Vertex 4) : (H c k).degreeOf u ≤ 1 := by
    refine degreeOf_homogPartBT_le_one_sb k (degreeOf_shiftPolyBT_le_sb U ?_)
    unfold topAt
    refine (degreeOf_add_le u _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_killVarBT_le top4V u Q).trans (hMA u)
    · refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact (pderiv_degreeOf_le_bt top4V u Q).trans (hMA u)
  -- Helper: from `∀ m < k, H c m = 0`, we get `hpair` on all `i, j : Fin 5`!
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
  have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 (η : Vertex 5 → K) (i : Fin 5) (w : Vertex 4) :
      PowerSeries.coeff 0 (f η i w) = U w := by
    have h := congrFun (coeff_zero_offUpSer Q b η i) w
    dsimp only [f]; rw [h, hlim, hU_all i]
  have hf1 (η : Vertex 5 → K) (i : Fin 5) :
      (fun w ↦ PowerSeries.coeff 1 (f η i w)) = tauUp Q b η i := by
    funext w; exact coeff_one_upSer Q b hreg η i w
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
  -- Core step: whenever `∀ m < k, H c m = 0` and `k ≠ a`, we MUST have `H c k = 0` (using `Dr` kill
  -- to eliminate `|k - a| = 1`, and multiaffinity to eliminate `|k - a| ≥ 2`)!
  have hkill_ne (c : K) (k : ℕ) (hkne : k ≠ a) (hk : ∀ m < k, H c m = 0) : H c k = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hH0 c
    by_contra hHk_ne
    have hInv := hInvHyp (H c k) L hLa_ne hL_nz_all
      (fun w ↦ eval_homogPart_topAt_update hMA c U w k)
      (fun w ↦ eval_homogPart_pderiv_top_update_sb hMA U w a)
      (hpair_of c k hk)
    rcases mul_linFormV_pow_of_invHyperplane_sb hv_top hu₀_top hvu₀
        (fun s w ↦ eval_smul_homogPartBT k _ s w)
        (fun s w ↦ eval_smul_homogPartBT a _ s w)
        (fun w ↦ eval_homogPart_topAt_update hMA c U w k)
        (fun w ↦ eval_homogPart_pderiv_top_update_sb hMA U w a)
        hLa_ne hHk_ne hInv with ⟨hak, ρ, hρ, hHeq⟩ | ⟨hka, ρ, hρ, hLeq⟩
    · have hle1 : k - a ≤ 1 :=
        pow_le_one_of_mul_linFormV_pow_sb hρ hLa_ne hvu₀ (hH_deg c k u₀) hHeq
      have hd1 : k - a = 1 := by omega
      rw [hd1, pow_one] at hHeq
      set rBT := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
      set DrBT := homogPartBT rBT (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
      have hDr_eq (i j : Fin 5) (η : Vertex 5 → K) :
          ∑ q : Fin 4,
            (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) (H c k)) -
              eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
            eval (lowEta η (i.succAbove q)) DrBT =
          ∑ q : Fin 4,
            (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) (H c k)) -
              eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
            eval (lowEta η (j.succAbove q)) DrBT :=
        dr_pair_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx ha1 hkpos hAmin c hk i j η
      have hsum_eq (i j : Fin 5) (η : Vertex 5 → K) :
          ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η (i.succAbove q)) DrBT =
          ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η (j.succAbove q)) DrBT :=
        dr_sum_eq_of_mul_linFormV hρ hHeq (hv_tau_eq i j) (hL_nz_all i) (hL_nz_all j)
          (hDr_eq i j) η
      have hr2 : 2 ≤ rBT := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
      exact false_of_dr_sum_eq_of_three_w3_ne_zero hMA hα hΔ (midTriple x) (by omega) hDr_ne
        ⟨k₀, hk₀⟩ hsum_eq
    · have hle1 : a - k ≤ 1 :=
        pow_le_one_of_mul_linFormV_pow_sb hρ hHk_ne hvu₀ (hL_deg u₀) hLeq
      have hd1 : a - k = 1 := by omega
      rw [hd1, pow_one] at hLeq
      -- Since `L = C ρ * linFormV v * H`, `H ∘ τ_j ≠ 0` follows from `L ∘ τ_j ≠ 0`!
      have hH_nz_all (j : Fin 5) : ∃ η : Vertex 5 → K, eval (tauUp Q b η j) (H c k) ≠ 0 := by
        obtain ⟨η, hη⟩ := hL_nz_all j
        refine ⟨η, fun h0 ↦ hη ?_⟩
        rw [hL_def, hLeq, map_mul, h0, mul_zero]
      set rBT := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
      set DrBT := homogPartBT rBT (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
      -- Swap roles of `H` and `L` in `dr_pair_of_sing` (just negate both sides)!
      have hDr_swap (i j : Fin 5) (η : Vertex 5 → K) :
          ∑ q : Fin 4,
            (eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) (pderiv (lagW3 q) L) -
              eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) (H c k))) *
            eval (lowEta η (i.succAbove q)) DrBT =
          ∑ q : Fin 4,
            (eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) (pderiv (lagW3 q) L) -
              eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) (H c k))) *
            eval (lowEta η (j.succAbove q)) DrBT := by
        have hDr :
            ∑ q : Fin 4,
              (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) (H c k)) -
                eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
              eval (lowEta η (i.succAbove q)) DrBT =
            ∑ q : Fin 4,
              (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) (H c k)) -
                eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
              eval (lowEta η (j.succAbove q)) DrBT :=
          dr_pair_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx ha1 hkpos hAmin c hk i j η
        have hneg (m₁ m₂ : Fin 5) :
            ∑ q : Fin 4,
              (eval (tauUp Q b η m₂) (H c k) * eval (tauUp Q b η m₁) (pderiv (lagW3 q) L) -
                eval (tauUp Q b η m₂) L * eval (tauUp Q b η m₁) (pderiv (lagW3 q) (H c k))) *
              eval (lowEta η (m₁.succAbove q)) DrBT =
            -(∑ q : Fin 4,
              (eval (tauUp Q b η m₂) L * eval (tauUp Q b η m₁) (pderiv (lagW3 q) (H c k)) -
                eval (tauUp Q b η m₂) (H c k) * eval (tauUp Q b η m₁) (pderiv (lagW3 q) L)) *
              eval (lowEta η (m₁.succAbove q)) DrBT) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
        rw [hneg i j, hneg j i, hDr]
      have hsum_eq (i j : Fin 5) (η : Vertex 5 → K) :
          ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η (i.succAbove q)) DrBT =
          ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η (j.succAbove q)) DrBT :=
        dr_sum_eq_of_mul_linFormV hρ hLeq (hv_tau_eq i j) (hH_nz_all i) (hH_nz_all j)
          (hDr_swap i j) η
      have hr2 : 2 ≤ rBT := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
      exact false_of_dr_sum_eq_of_three_w3_ne_zero hMA hα hΔ (midTriple x) (by omega) hDr_ne
        ⟨k₀, hk₀⟩ hsum_eq
  -- Now finish by exact order induction on `topAt c' Q`!
  have hbelow : ∀ m < a, H 0 m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hma
      exact hkill_ne 0 m (by omega) (fun r hr ↦ ih r hr (by omega))
  -- At `k = a`: either `H 0 a = 0` or `H 0 a = C ρ * L`!
  have hex_rho : ∃ ρ : K, H 0 a = C ρ * L := by
    by_cases h0 : H 0 a = 0
    · exact ⟨0, by rw [h0, map_zero, zero_mul]⟩
    · have hInv := hInvHyp (H 0 a) L hLa_ne hL_nz_all
        (fun w ↦ eval_homogPart_topAt_update hMA 0 U w a)
        (fun w ↦ eval_homogPart_pderiv_top_update_sb hMA U w a)
        (hpair_of 0 a hbelow)
      rcases mul_linFormV_pow_of_invHyperplane_sb hv_top hu₀_top hvu₀
          (fun s w ↦ eval_smul_homogPartBT a _ s w)
          (fun s w ↦ eval_smul_homogPartBT a _ s w)
          (fun w ↦ eval_homogPart_topAt_update hMA 0 U w a)
          (fun w ↦ eval_homogPart_pderiv_top_update_sb hMA U w a)
          hLa_ne h0 hInv with ⟨_, ρ, _, hHeq⟩ | ⟨hlt, _⟩
      · rw [Nat.sub_self, pow_zero, mul_one] at hHeq; exact ⟨ρ, hHeq⟩
      · exact absurd hlt (lt_irrefl a)
  obtain ⟨ρ, hρ⟩ := hex_rho
  set c' : K := -ρ
  have hHa : H c' a = 0 := by
    dsimp only [H]
    rw [homogPart_topAt_eq Q U c' a, show homogPartBT a (shiftPolyBT U (topAt 0 Q)) = H 0 a from rfl,
      hρ, ← hL_def]
    dsimp only [c']; simp only [map_neg]; ring
  have hle_a : ∀ m ≤ a, H c' m = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · dsimp only [H]
      rw [homogPart_topAt_eq Q U c' m, show homogPartBT m (shiftPolyBT U (topAt 0 Q)) = H 0 m from rfl,
        hbelow m hlt, hAmin m hlt, mul_zero, add_zero]
    · exact hHa
  have hall : ∀ k, H c' k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases le_or_gt k a with hle | hgt
      · exact hle_a k hle
      · exact hkill_ne c' k (by omega) ih
  exact false_of_topAt_eq_zero hC c' (eq_zero_of_homogPart_shift _ U hall)

/-! ### Section 4: Asymmetric / Coupled `kerImgClosure` (`S_surj ⊆ S_all`) -/

/-- Ascending chain `E_n(S_surj, S_all)` of translation-invariance subspaces in `Vertex 4 → K`:
`E_{n+1} = E_n ⊔ ⨆ i ∈ S_surj, ⨆ j ∈ S_all, τ_i(τ_j⁻¹(E_n))`.
Only faces `i ∈ S_surj` need surjectivity; faces `j ∈ S_all` only need `L ∘ τ_j ≠ 0`! -/
def coupledKerImgStep (S_surj S_all : Finset (Fin 5))
    (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) :
    ℕ → Submodule K (Vertex 4 → K)
  | 0 => ⊥
  | n + 1 =>
      coupledKerImgStep S_surj S_all Q b n ⊔
        ⨆ i ∈ S_surj, ⨆ j ∈ S_all,
          Submodule.map (tauUpLin Q b i)
            (Submodule.comap (tauUpLin Q b j) (coupledKerImgStep S_surj S_all Q b n))

/-- The iterated asymmetric/coupled kernel-image closure `E_∞(S_surj, S_all) = ⨆ n, E_n`. -/
def coupledKerImgClosure (S_surj S_all : Finset (Fin 5))
    (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) :
    Submodule K (Vertex 4 → K) :=
  ⨆ n : ℕ, coupledKerImgStep S_surj S_all Q b n

theorem coupledKerImgStep_mono (S_surj S_all : Finset (Fin 5))
    (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) :
    Monotone (coupledKerImgStep S_surj S_all Q b) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

theorem mem_coupledKerImgClosure_iff {S_surj S_all : Finset (Fin 5)}
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K} {e : Vertex 4 → K} :
    e ∈ coupledKerImgClosure S_surj S_all Q b ↔
      ∃ n : ℕ, e ∈ coupledKerImgStep S_surj S_all Q b n := by
  unfold coupledKerImgClosure
  exact Submodule.mem_iSup_of_directed (coupledKerImgStep S_surj S_all Q b) fun n m ↦ ⟨max n m,
    coupledKerImgStep_mono S_surj S_all Q b (le_max_left n m),
    coupledKerImgStep_mono S_surj S_all Q b (le_max_right n m)⟩

private theorem inv_neg_sb {H L : MvPolynomial (Vertex 4) K} {u : Vertex 4 → K}
    (hu : ∀ w, eval (w + u) H * eval w L = eval w H * eval (w + u) L) :
    ∀ w, eval (w + (-u)) H * eval w L = eval w H * eval (w + (-u)) L := by
  intro w
  have h := hu (w + (-u))
  have hcancel : w + -u + u = w := by abel
  rw [hcancel] at h
  linear_combination -h

/-- **Coupled Translation-Invariance Theorem:** every `e ∈ coupledKerImgClosure S_surj S_all Q b`
is a global ratio-invariance vector of `(H, L)` under ONLY surjectivity on `S_surj` and
`L ∘ τ_j ≠ 0` on `S_all`! -/
theorem invariant_of_mem_coupledKerImgClosure [Infinite K]
    {S_surj S_all : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K} (b : InitialData 4 K)
    {H L : MvPolynomial (Vertex 4) K} (hL : L ≠ 0)
    (hHtop : ∀ w, eval w H = eval (update w top4V 0) H)
    (hLtop : ∀ w, eval w L = eval (update w top4V 0) L)
    (hSURJ : ∀ i ∈ S_surj, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hL_nz : ∀ j ∈ S_all, ∃ η : Vertex 5 → K, eval (tauUp Q b η j) L ≠ 0)
    (hpair : ∀ i ∈ S_surj, ∀ j ∈ S_all, ∀ η : Vertex 5 → K,
      eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
        eval (tauUp Q b η j) H * eval (tauUp Q b η i) L)
    {e : Vertex 4 → K} (he : e ∈ coupledKerImgClosure S_surj S_all Q b) :
    ∀ w : Vertex 4 → K, eval (w + e) H * eval w L = eval w H * eval (w + e) L := by
  classical
  have hPullL_ne (j : Fin 5) (hj : j ∈ S_all) (y : Vertex 5 → K) :
      aeval (fun v ↦ tauUpPoly_sb Q b j v + C (tauUp Q b y j v)) L ≠ 0 := by
    obtain ⟨η₀, hη₀⟩ := hL_nz j hj
    intro h0
    have hev := congrArg (MvPolynomial.eval (η₀ - y)) h0
    rw [map_zero, eval_aeval_sb] at hev
    have hfun : (fun v ↦ eval (η₀ - y) (tauUpPoly_sb Q b j v + C (tauUp Q b y j v))) =
        tauUp Q b η₀ j := by
      have hsub := (tauUpLin Q b j).map_add (η₀ - y) y
      rw [sub_add_cancel] at hsub
      funext v
      rw [map_add, eval_C, eval_tauUpPoly_sb]
      exact (congrFun hsub v).symm
    rw [hfun] at hev
    exact hη₀ hev
  have hstep : ∀ n : ℕ, ∀ e ∈ coupledKerImgStep S_surj S_all Q b n,
      ∀ w : Vertex 4 → K, eval (w + e) H * eval w L = eval w H * eval (w + e) L := by
    intro n
    induction n with
    | zero =>
      intro e he w
      rw [coupledKerImgStep, Submodule.mem_bot] at he
      rw [he, add_zero]
    | succ n ih =>
      let Inv : AddSubgroup (Vertex 4 → K) :=
        { carrier := {e | ∀ w, eval (w + e) H * eval w L = eval w H * eval (w + e) L}
          zero_mem' := fun w ↦ by rw [add_zero]
          add_mem' := fun h1 h2 ↦ inv_add_of_inv hL h1 h2
          neg_mem' := fun h1 ↦ inv_neg_sb h1 }
      have hgen (i : Fin 5) (hi : i ∈ S_surj) (j : Fin 5) (hj : j ∈ S_all) (y : Vertex 5 → K)
          (hy : tauUp Q b y j ∈ coupledKerImgStep S_surj S_all Q b n) :
          tauUp Q b y i ∈ Inv := by
        let P : MvPolynomial (Vertex 5) K :=
          aeval (fun v ↦ tauUpPoly_sb Q b i v + C (tauUp Q b y i v)) H *
            aeval (tauUpPoly_sb Q b i) L -
          aeval (tauUpPoly_sb Q b i) H *
            aeval (fun v ↦ tauUpPoly_sb Q b i v + C (tauUp Q b y i v)) L
        let G : MvPolynomial (Vertex 5) K :=
          aeval (tauUpPoly_sb Q b j) L *
            aeval (fun v ↦ tauUpPoly_sb Q b j v + C (tauUp Q b y j v)) L
        have hG1 : aeval (tauUpPoly_sb Q b j) L ≠ 0 := by
          have h0 := hPullL_ne j hj (fun _ ↦ 0)
          have heq : (fun v ↦ tauUpPoly_sb Q b j v + C (tauUp Q b (fun _ ↦ 0) j v)) =
              tauUpPoly_sb Q b j := by
            funext v; rw [tauUp_zero, map_zero, add_zero]
          rwa [heq] at h0
        have hG : G ≠ 0 := mul_ne_zero hG1 (hPullL_ne j hj y)
        have hP0 : P = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG fun x hx ↦ ?_
          dsimp only [G, P] at hx ⊢
          rw [map_mul] at hx
          have hLx : eval (tauUp Q b x j) L ≠ 0 := by
            have h1 := left_ne_zero_of_mul hx
            rwa [eval_aeval_sb,
              show (fun v ↦ eval x (tauUpPoly_sb Q b j v)) = tauUp Q b x j from
                funext fun v ↦ eval_tauUpPoly_sb Q b x j v] at h1
          have hLxy : eval (tauUp Q b x j + tauUp Q b y j) L ≠ 0 := by
            have h2 := right_ne_zero_of_mul hx
            rw [eval_aeval_sb] at h2
            rwa [show (fun v ↦ eval x (tauUpPoly_sb Q b j v + C (tauUp Q b y j v))) =
              tauUp Q b x j + tauUp Q b y j from by
                funext v; simp [eval_tauUpPoly_sb]] at h2
          have hadd (k : Fin 5) : tauUp Q b (x + y) k = tauUp Q b x k + tauUp Q b y k :=
            (tauUpLin Q b k).map_add x y
          have h1 := hpair i hi j hj (x + y)
          rw [hadd i, hadd j] at h1
          have h2 := ih (tauUp Q b y j) hy (tauUp Q b x j)
          have h3 := hpair i hi j hj x
          rw [map_sub, map_mul, map_mul, eval_aeval_sb, eval_aeval_sb, eval_aeval_sb, eval_aeval_sb]
          have hfi : (fun v ↦ eval x (tauUpPoly_sb Q b i v)) = tauUp Q b x i :=
            funext fun v ↦ eval_tauUpPoly_sb Q b x i v
          have hfiy : (fun v ↦ eval x (tauUpPoly_sb Q b i v + C (tauUp Q b y i v))) =
              tauUp Q b x i + tauUp Q b y i := by
            funext v; simp [eval_tauUpPoly_sb]
          rw [hfi, hfiy, sub_eq_zero]
          refine mul_right_cancel₀ (mul_ne_zero hLx hLxy) ?_
          calc eval (tauUp Q b x i + tauUp Q b y i) H * eval (tauUp Q b x i) L *
                (eval (tauUp Q b x j) L * eval (tauUp Q b x j + tauUp Q b y j) L)
              = (eval (tauUp Q b x i + tauUp Q b y i) H * eval (tauUp Q b x j + tauUp Q b y j) L) *
                  eval (tauUp Q b x i) L * eval (tauUp Q b x j) L := by ring
            _ = (eval (tauUp Q b x j + tauUp Q b y j) H * eval (tauUp Q b x i + tauUp Q b y i) L) *
                  eval (tauUp Q b x i) L * eval (tauUp Q b x j) L := by rw [h1]
            _ = (eval (tauUp Q b x j + tauUp Q b y j) H * eval (tauUp Q b x j) L) *
                  eval (tauUp Q b x i + tauUp Q b y i) L * eval (tauUp Q b x i) L := by ring
            _ = (eval (tauUp Q b x j) H * eval (tauUp Q b x j + tauUp Q b y j) L) *
                  eval (tauUp Q b x i + tauUp Q b y i) L * eval (tauUp Q b x i) L := by rw [h2]
            _ = (eval (tauUp Q b x j) H * eval (tauUp Q b x i) L) *
                  eval (tauUp Q b x i + tauUp Q b y i) L * eval (tauUp Q b x j + tauUp Q b y j) L := by
                ring
            _ = (eval (tauUp Q b x i) H * eval (tauUp Q b x j) L) *
                  eval (tauUp Q b x i + tauUp Q b y i) L * eval (tauUp Q b x j + tauUp Q b y j) L := by
                rw [← h3]
            _ = eval (tauUp Q b x i) H * eval (tauUp Q b x i + tauUp Q b y i) L *
                  (eval (tauUp Q b x j) L * eval (tauUp Q b x j + tauUp Q b y j) L) := by ring
        intro w
        obtain ⟨x, hx⟩ := hSURJ i hi (update w top4V 0)
        have hτ : tauUp Q b x i = update w top4V 0 := by
          funext v
          by_cases hv : v = top4V
          · subst hv; rw [tauUp_top, update_self]
          · exact hx v hv
        have hτy : tauUp Q b x i + tauUp Q b y i = update (w + tauUp Q b y i) top4V 0 := by
          funext v
          by_cases hv : v = top4V
          · subst hv; rw [Pi.add_apply, tauUp_top, tauUp_top, add_zero, update_self]
          · simp [hτ, update_of_ne hv]
        have hev := congrArg (MvPolynomial.eval x) hP0
        dsimp only [P] at hev
        rw [map_zero, map_sub, map_mul, map_mul, eval_aeval_sb, eval_aeval_sb,
          eval_aeval_sb, eval_aeval_sb] at hev
        have hfi : (fun v ↦ eval x (tauUpPoly_sb Q b i v)) = tauUp Q b x i :=
          funext fun v ↦ eval_tauUpPoly_sb Q b x i v
        have hfiy : (fun v ↦ eval x (tauUpPoly_sb Q b i v + C (tauUp Q b y i v))) =
            tauUp Q b x i + tauUp Q b y i := by
          funext v; simp [eval_tauUpPoly_sb]
        rw [hfi, hfiy, hτy, hτ, ← hHtop (w + tauUp Q b y i), ← hLtop w, ← hHtop w,
          ← hLtop (w + tauUp Q b y i), sub_eq_zero] at hev
        exact hev
      intro e he
      rw [coupledKerImgStep, Submodule.mem_sup] at he
      rcases he with ⟨e₁, he₁, e₂, he₂, rfl⟩
      refine Inv.add_mem (ih e₁ he₁) ?_
      induction he₂ using Submodule.iSup_induction' with
      | mem i x hx =>
        induction hx using Submodule.iSup_induction' with
        | mem hi z hz =>
          induction hz using Submodule.iSup_induction' with
          | mem j u hu =>
            induction hu using Submodule.iSup_induction' with
            | mem hj v hv =>
              rcases hv with ⟨y, hy, rfl⟩
              exact hgen i hi j hj y hy
            | zero => exact Inv.zero_mem
            | add v₁ v₂ _ _ hv₁ hv₂ => exact Inv.add_mem hv₁ hv₂
          | zero => exact Inv.zero_mem
          | add u₁ u₂ _ _ hu₁ hu₂ => exact Inv.add_mem hu₁ hu₂
        | zero => exact Inv.zero_mem
        | add z₁ z₂ _ _ hz₁ hz₂ => exact Inv.add_mem hz₁ hz₂
      | zero => exact Inv.zero_mem
      | add x₁ x₂ _ _ hx₁ hx₂ => exact Inv.add_mem hx₁ hx₂
  obtain ⟨n, hn⟩ := mem_coupledKerImgClosure_iff.mp he
  exact hstep n e hn

/-- **Coupled Full `E_∞(S_surj, S_all)` Exclusion:** if `coupledKerImgClosure S_surj S_all Q b`
contains every `w` with `w top4V = 0`, and `L ∘ τ_j ≠ 0` on `S_all`, then `False`! -/
theorem false_of_coupledKerImgClosure_full [Infinite K] [CharZero K]
    {S_surj S_all : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i ∈ S_surj ∪ S_all, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ : ∀ i ∈ S_surj, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hL_nz : ∀ a, homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 →
      (∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0) →
      ∀ j ∈ S_all, ∃ η : Vertex 5 → K,
        eval (tauUp Q b η j) (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) ≠ 0)
    (hFull : ∀ w : Vertex 4 → K, w top4V = 0 → w ∈ coupledKerImgClosure S_surj S_all Q b) :
    False := by
  classical
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_sb hC))
  set a : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 := by
    intro m hm; by_contra hne; exact Nat.find_min hexA hm hne
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V Q)) with hL_def
  set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c Q))
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
  have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 (η : Vertex 5 → K) {i : Fin 5} (hi : i ∈ S_surj ∪ S_all) (v : Vertex 4) :
      PowerSeries.coeff 0 (f η i v) = U v := by
    have h := congrFun (coeff_zero_offUpSer Q b η i) v
    dsimp only [f]; rw [h, hlim, hU i hi]
  have hf1 (η : Vertex 5 → K) (i : Fin 5) :
      (fun v ↦ PowerSeries.coeff 1 (f η i v)) = tauUp Q b η i := by
    funext v; exact coeff_one_upSer Q b hreg η i v
  have hser (η : Vertex 5 → K) (i j : Fin 5) :
      eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η j) (pderiv top4V Q) =
      eval₂ PowerSeries.C (f η j) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η i) (pderiv top4V Q) :=
    off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i j
  have hH0 (c : K) : H c 0 = 0 := by
    apply homogPart_zero_shift_eq_zero
    simp only [topAt, map_add, map_mul, eval_C, hA, hB, mul_zero, add_zero]
  obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hLa_ne
  set w₀' : Vertex 4 → K := update w₀ top4V 0
  have hw₀' : eval w₀' L ≠ 0 := by rwa [← eval_homogPart_pderiv_top_update_sb hMA U w₀ a]
  have hstep (c : K) (k : ℕ) (hmin : ∀ m < k, H c m = 0) : ∃ ρ : K, H c k = C ρ * L := by
    have hpair : ∀ i ∈ S_surj, ∀ j ∈ S_all, ∀ η : Vertex 5 → K,
        eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) L := by
      intro i hi j hj η
      have h := lowestPart_degSlope_order Q c U k a hmin hAmin (f η i) (f η j)
        (hf0 η (Finset.mem_union_left S_all hi)) (hf0 η (Finset.mem_union_right S_surj hj))
        (hser η i j)
      rw [hf1, hf1] at h; exact h
    refine ⟨eval w₀' (H c k) / eval w₀' L, MvPolynomial.funext fun w ↦ ?_⟩
    rw [map_mul, eval_C]
    set w' : Vertex 4 → K := update w top4V 0
    have he_mem : w' - w₀' ∈ coupledKerImgClosure S_surj S_all Q b :=
      hFull (w' - w₀') (by simp [w', w₀'])
    have hinv := invariant_of_mem_coupledKerImgClosure b hLa_ne
      (fun u ↦ eval_homogPart_topAt_update hMA c U u k)
      (fun u ↦ eval_homogPart_pderiv_top_update_sb hMA U u a)
      hSURJ (hL_nz a hLa_ne hAmin) hpair he_mem w₀'
    have hsum : w₀' + (w' - w₀') = w' := by funext v; simp
    rw [hsum] at hinv
    rw [eval_homogPart_topAt_update hMA c U w k, eval_homogPart_pderiv_top_update_sb hMA U w a]
    change eval w' (H c k) = eval w₀' (H c k) / eval w₀' L * eval w' L
    field_simp [hw₀']; linear_combination hinv
  have hkill_ne (c : K) (k : ℕ) (hkne : k ≠ a) (hmin : ∀ m < k, H c m = 0) : H c k = 0 := by
    obtain ⟨ρ, hρ⟩ := hstep c k hmin
    have h2 : eval (fun v ↦ 2 * w₀' v) (H c k) = ρ * eval (fun v ↦ 2 * w₀' v) L := by
      have := congrArg (MvPolynomial.eval (fun v ↦ 2 * w₀' v)) hρ
      rwa [map_mul, eval_C] at this
    dsimp only [H] at h2
    rw [hL_def, eval_smul_homogPartBT, eval_smul_homogPartBT] at h2
    have h1 := congrArg (MvPolynomial.eval w₀') hρ
    rw [map_mul, eval_C] at h1
    dsimp only [H] at h1
    rw [hL_def] at h1
    rw [h1] at h2
    have hpow_ne : ((2 : K) ^ k - (2 : K) ^ a) ≠ 0 := by
      intro h0
      have heq_nat : (2 : ℕ) ^ k = (2 : ℕ) ^ a := by exact_mod_cast (sub_eq_zero.mp h0)
      exact hkne (Nat.pow_right_injective (by norm_num) heq_nat)
    have hρ0 : ρ = 0 := by
      have h3 : ρ * eval w₀' L * ((2 : K) ^ k - (2 : K) ^ a) = 0 := by
        rw [hL_def]; linear_combination h2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hpow_ne)).resolve_right hw₀'
    rw [hρ, hρ0, map_zero, zero_mul]
  have hbelow : ∀ m < a, H 0 m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hma
      rcases Nat.eq_zero_or_pos m with rfl | _
      · exact hH0 0
      · exact hkill_ne 0 m (by omega) (fun r hr ↦ ih r hr (by omega))
  obtain ⟨ρ, hρ⟩ := hstep 0 a hbelow
  set c' : K := -ρ
  have hHa : H c' a = 0 := by
    dsimp only [H]
    rw [homogPart_topAt_eq Q U c' a, show homogPartBT a (shiftPolyBT U (topAt 0 Q)) = H 0 a from rfl,
      hρ, ← hL_def]
    dsimp only [c']; simp only [map_neg]; ring
  have hle_a : ∀ m ≤ a, H c' m = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · dsimp only [H]
      rw [homogPart_topAt_eq Q U c' m, show homogPartBT m (shiftPolyBT U (topAt 0 Q)) = H 0 m from rfl,
        hbelow m hlt, hAmin m hlt, mul_zero, add_zero]
    · exact hHa
  have hall : ∀ k, H c' k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases le_or_gt k a with hle | hgt
      · exact hle_a k hle
      · exact hkill_ne c' k (by omega) ih
  exact false_of_topAt_eq_zero hC c' (eq_zero_of_homogPart_shift _ U hall)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

