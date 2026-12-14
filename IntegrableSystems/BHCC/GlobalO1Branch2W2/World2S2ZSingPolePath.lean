/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2RevDuality
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcBridge

/-!
# World II, Subcase S2, `Sing`: Universal `poleW0` Self-Duality & `polePath` Engine (`World2S2ZSingPolePath`)

Provides the completely unconditional (zero-genericity, zero-`hvanQ`/`hvanR`, zero-`layBPerturb`)
`poleW0` self-duality and `polePath` cross-identity engine for `SingData Q` (Open Input #2):

1. **`poleW0` Self-Duality & `poleThetaPoly` (Section 1):**
   - `poleW0_comp_vertexComplement`: under bit-complement `v ↦ vertexComplement v`, `poleW0 Q x`
     maps to `poleW0 (complementPoly Q) ![y₀, x 3, x 2, x 1]`.
   - `eval_splitProfX_complementPoly_pderiv_of_sing`: for every `v : Vertex 4`,
     `eval (splitProfX R ![y₀, x 3, x 2, x 1]) (pderiv (vertexComplement v) R) = (y₀ - x4Val Q x) * eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q))`.
   - `poleThetaPoly Q v : MvPolynomial (Fin 3) K`: 3-variable cleared polynomial satisfying
     `eval (midTriple x) (poleThetaPoly Q v) = eval (midTriple x) (allDegAlpha Q) * eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q))`.
   - `exists_s2GZeroNorm_complementPoly_of_poleThetaPoly_zero` (**Lemma 1.1**): if `poleThetaPoly Q v = 0`
     for all `v ≠ bot4V, top4V` (i.e. `poleC ≡ 0`), then `∀ w ≠ top4V, clearedGradX (complementPoly Q) w = 0`,
     and chaining `s2_rev_trichotomy` + `World2SmallNSetup` + `exists_s2GZeroNorm_of_G_zero` places
     `complementPoly Q` directly into **Lane `J_c`** (`∃ c, S2GZeroNorm (commonTranslatePoly c (complementPoly Q))`).
2. **Exact All-Order `polePath` Expansion (`coeff_poleUpSer_sub_infUpSer_of_sing`, Section 2):**
   - Uses `botTopC11 * killVarBT top4V Q - botTopC10 * pderiv top4V Q = botTopDisc Q` to prove the exact
     power-series difference `Z_pole - Z_inf = -divX D * u⁻¹ * (divX A)⁻¹`, yielding agreement of
     `d_pole` and `d_inf` for all orders `< r - 1` (hence constant `poleLim = x4Val Q x` for all `r ≥ 2`)
     and the exact order-`(r - 1)` `W₃`-shift `-Dr(m) / (α * (α * t + poleCSing Q x m η))`.
3. **Exact `polePath` Cross-Identities & Uniform `P₁` Specialization (Section 3):**
   - `polePath_cross_r2_of_sing`: exact rational cross-identity `H(t̃_i) L(t̃_j) = H(t̃_j) L(t̃_i)` at `r = 2`.
   - `polePath_cross_r_ge3_of_sing`: exact partial-fraction cross-identity at `r ≥ 3`.
   - `polePath_p1_sum_eq_of_sing` & `polePath_p1_sum_eq_of_sing_rev`: uniform `P₁` rational identity
     for **all `r ≥ 2`** and **all `(η, t)`** with `∀ m, α * t + poleCSing Q x m η ≠ 0`.
   - `partial_frac_sum_eq_zero_of_pole`: 1-variable partial-fraction pole-separation lemma extracting
     the residue sum over every equivalence class `{m | c m = c m₀}`.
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
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc (S2GZeroNorm exists_s2GZeroNorm_of_G_zero commonTranslatePoly)

variable {K : Type*} [Field K]

/-! ### 0. Small Combinatorial & Power-Series Helpers -/

/-- The all-`false` bottom vertex of the 5-cube. -/
def bot5V : Vertex 5 := fun _ ↦ false

private theorem weight_vertexComplement_pp (v : Vertex 4) :
    Cube.weight (vertexComplement v) = 4 - Cube.weight v := by
  revert v; decide

private theorem wt5_eq_pp (v : Vertex 4) : (weightFin5 v : ℕ) = Cube.weight v := by
  revert v; decide

private theorem wt_ins_false_pp (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
  revert m v; decide

private theorem wt_ins_true_pp (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 := by
  revert m v; decide

private theorem eq_bot4V_of_wt0_pp (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_wt4_pp (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem bot4V_ne_top4V_pp : (bot4V : Vertex 4) ≠ top4V := by decide

private theorem ins_false_bot4V_eq_bot5V_pp (m : Fin 5) :
    (Fin.insertNth m false bot4V : Vertex 5) = bot5V := by
  revert m; decide

private theorem ins_false_ne_bot5V_of_ne_bot4V_pp (m : Fin 5) (v : Vertex 4) (hv : v ≠ bot4V) :
    (Fin.insertNth m false v : Vertex 5) ≠ bot5V := by
  revert m v hv; decide

private theorem ins_true_ne_bot5V_pp (m : Fin 5) (v : Vertex 4) :
    (Fin.insertNth m true v : Vertex 5) ≠ bot5V := by
  revert m v; decide

private theorem lagW3_ne_top4V_pp (q : Fin 4) : lagW3 q ≠ top4V := by
  revert q; decide

private theorem lagW3_lagW3Idx_pp (v : Vertex 4) (hv : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by
  revert v hv; decide

private theorem lagW3_inj_pp {a b : Fin 4} (h : lagW3 a = lagW3 b) : a = b := by
  revert a b h; decide

private theorem lagW3Idx_lagW3_pp (q : Fin 4) : lagW3Idx (lagW3 q) = q := by
  revert q; decide

private theorem wt_lagW3_pp (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by
  revert q; decide

private theorem missCoord_ins_lagW3_pp (m : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth m true (lagW3 q)) = m.succAbove q := by
  revert m q; decide

private theorem top4_eq_top4V_pp : PoleJetGood.top4 = top4V := by decide
private theorem lagIdx_lagW3_pp (q : Fin 4) : PoleJetGood.lagIdx (lagW3 q) = q := by revert q; decide
private theorem up_eq_ins_true_pp (m : Fin 5) (v : Vertex 4) :
    PoleJetGood.up m v = Fin.insertNth m true v := by revert m v; decide

private theorem poleZ_xShift0_eq_topProfile_pp (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    poleZ (xShift0 Q x 0) =
      topProfile (-eval (midTriple x) (allDegGamma Q) / eval (midTriple x) (allDegAlpha Q))
        (x 1) (x 2) (fun _ ↦ x 3) 0 := by
  funext v
  unfold poleZ topProfile
  have hle := Cube.CountingCompletion.weight_le v
  have h5 := wt5_eq_pp v
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
      Cube.weight v = 4 by omega) with h | h | h | h | h
  · have hf : weightFin5 v = 0 := Fin.ext (by omega)
    simp [h, hf, xShift0, neg_div]
  · have hf : weightFin5 v = 1 := Fin.ext (by omega)
    simp [h, hf, xShift0]
  · have hf : weightFin5 v = 2 := Fin.ext (by omega)
    simp [h, hf, xShift0]
  · have hf : weightFin5 v = 3 := Fin.ext (by omega)
    simp [h, hf, xShift0]
  · have hf : weightFin5 v = 4 := Fin.ext (by omega)
    simp [h, hf, xShift0]

private theorem poleW0_eq_update_poleZ_pp (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    poleW0 Q x = update (poleZ (xShift0 Q x 0)) top4V (x4Val Q x) := by
  funext v
  rw [poleW0, splitProfX_eq_weightFin5]
  unfold poleZ
  by_cases hv : v = top4V
  · subst hv
    have hw : weightFin5 top4V = 4 := by decide
    simp [hw, update_self, x4Val, midTriple_xShift0]
  · rw [update_of_ne hv]
    have hle := Cube.CountingCompletion.weight_le v
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_pp v h4)
    have h5 := wt5_eq_pp v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 by omega) with h | h | h | h
    · have hf : weightFin5 v = 0 := Fin.ext (by omega); simp [hf]
    · have hf : weightFin5 v = 1 := Fin.ext (by omega); simp [hf]
    · have hf : weightFin5 v = 2 := Fin.ext (by omega); simp [hf]
    · have hf : weightFin5 v = 3 := Fin.ext (by omega); simp [hf]

private theorem eval_pderiv_top4V_poleW0_eq_poleZ_pp {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (v : Vertex 4) :
    eval (poleW0 Q x) (pderiv v (pderiv top4V Q)) =
      eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) := by
  have hdeg : (pderiv v (pderiv top4V Q)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
  exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun w hw ↦ by
    rw [poleW0_eq_update_poleZ_pp, update_of_ne hw]

private theorem coeff_mul_of_lt_left_pp {f g : PowerSeries K} {n : ℕ}
    (hf : ∀ k < n, PowerSeries.coeff k f = 0) :
    (∀ k < n, PowerSeries.coeff k (f * g) = 0) ∧
    PowerSeries.coeff n (f * g) = PowerSeries.coeff n f * PowerSeries.coeff 0 g := by
  constructor
  · intro k hk
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
    rw [hf ab.1 (by omega), zero_mul]
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
      have h1 : ab.1 < n := by
        by_contra hge; apply hne
        exact Prod.ext (by omega) (by omega)
      rw [hf ab.1 h1, zero_mul]
    · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr (add_zero n))

private theorem coeff_zero_inv_pp {f : PowerSeries K} (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.coeff 0 f⁻¹ = (PowerSeries.coeff 0 f)⁻¹ := by
  have h1 := congrArg (PowerSeries.coeff 0) (PowerSeries.mul_inv_cancel f hf)
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_one] at h1
  exact eq_inv_of_mul_eq_one_right h1

private theorem X_mul_cancel_pp {f g : PowerSeries K}
    (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext n
  have h1 := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using h1

/-! ### 1. `poleW0` Self-Duality, `poleThetaPoly`, and Lemma 1.1 (`poleC ≡ 0 → Lane J_c`) -/

/-- **`poleW0` Self-Duality:** Under bit-complement `v ↦ vertexComplement v`, `poleW0 Q x` maps
identically to `poleW0 (complementPoly Q) ![y₀, x 3, x 2, x 1]` for any `y₀ : K`. -/
theorem poleW0_comp_vertexComplement (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (y₀ : K) :
    (fun v ↦ poleW0 Q x (vertexComplement v)) =
      poleW0 (complementPoly Q) ![y₀, x 3, x 2, x 1] := by
  funext v
  rw [poleW0, poleW0, splitProfX_eq_weightFin5, splitProfX_eq_weightFin5]
  have hmid_rev : midTriple (![y₀, x 3, x 2, x 1] : Fin 4 → K) ∘ Fin.rev = midTriple x := by
    funext i; fin_cases i <;> rfl
  have hα_eq : eval (midTriple (![y₀, x 3, x 2, x 1] : Fin 4 → K)) (allDegAlpha (complementPoly Q)) =
      eval (midTriple x) (allDegAlpha Q) := by
    rw [allDegAlpha_complementPoly, eval_rename, hmid_rev]
  have hβ_eq : eval (midTriple (![y₀, x 3, x 2, x 1] : Fin 4 → K)) (allDegBeta (complementPoly Q)) =
      eval (midTriple x) (allDegGamma Q) := by
    rw [allDegBeta_complementPoly, eval_rename, hmid_rev]
  have hγ_eq : eval (midTriple (![y₀, x 3, x 2, x 1] : Fin 4 → K)) (allDegGamma (complementPoly Q)) =
      eval (midTriple x) (allDegBeta Q) := by
    rw [allDegGamma_complementPoly, eval_rename, hmid_rev]
  have hle := Cube.CountingCompletion.weight_le v
  have hwc := weight_vertexComplement_pp v
  have h5 := wt5_eq_pp v
  have h5c := wt5_eq_pp (vertexComplement v)
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
      Cube.weight v = 4 by omega) with h | h | h | h | h
  · have hf : weightFin5 v = 0 := Fin.ext (by omega)
    have hfc : weightFin5 (vertexComplement v) = 4 := Fin.ext (by omega)
    have hupd_mid : midTriple (xShift0 Q x 0) = midTriple x := midTriple_xShift0 Q x 0
    simp only [hf, hfc, Matrix.cons_val_zero, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, x4Val, hupd_mid]
    simp only [xShift0, update_self, zero_sub, neg_div]
    rw [hα_eq, hγ_eq]
  · have hf : weightFin5 v = 1 := Fin.ext (by omega)
    have hfc : weightFin5 (vertexComplement v) = 3 := Fin.ext (by omega)
    simp [hf, hfc, xShift0]
  · have hf : weightFin5 v = 2 := Fin.ext (by omega)
    have hfc : weightFin5 (vertexComplement v) = 2 := Fin.ext (by omega)
    simp [hf, hfc, xShift0]
  · have hf : weightFin5 v = 3 := Fin.ext (by omega)
    have hfc : weightFin5 (vertexComplement v) = 1 := Fin.ext (by omega)
    simp [hf, hfc, xShift0]
  · have hf : weightFin5 v = 4 := Fin.ext (by omega)
    have hfc : weightFin5 (vertexComplement v) = 0 := Fin.ext (by omega)
    have hupd_mid : midTriple (xShift0 (complementPoly Q) ![y₀, x 3, x 2, x 1] 0) =
        midTriple (![y₀, x 3, x 2, x 1] : Fin 4 → K) := midTriple_xShift0 _ _ 0
    simp only [hf, hfc, Matrix.cons_val_zero, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, x4Val, hupd_mid]
    simp only [xShift0, update_self, zero_sub, neg_div]
    rw [hα_eq, hβ_eq]

/-- **Layered `∇B + f · ∇A = 0` identity inside `Sing`:** for every `v ≠ top4V`,
`eval (poleZ (xShift0 Q x 0)) (pderiv v (killVarBT top4V Q)) + x4Val Q x * eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) = 0`. -/
theorem eval_poleZ_gradB_add_x4Val_gradA_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (v : Vertex 4) (hv : v ≠ top4V) :
    eval (poleZ (xShift0 Q x 0)) (pderiv v (killVarBT top4V Q)) +
      x4Val Q x * eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) = 0 := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
  have hp0 := eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx v
  have hupd := eval_update_of_degreeOf_le_one
    ((pderiv_degreeOf_le_bt v top4V Q).trans (hMA top4V)) (poleZ (xShift0 Q x 0)) (x4Val Q x)
  rw [← poleW0_eq_update_poleZ_pp] at hupd
  have htop0 : poleZ (xShift0 Q x 0) top4V = 0 := by
    have hw : weightFin5 top4V = 4 := by decide
    simp [poleZ, hw]
  have hupd0 : update (poleZ (xShift0 Q x 0)) top4V 0 = poleZ (xShift0 Q x 0) := by
    conv_lhs => rw [← htop0]
    exact update_eq_self _ _
  rw [hupd0] at hupd
  have hcomm : pderiv v (killVarBT top4V Q) = killVarBT top4V (pderiv v Q) := by
    ext s
    rw [MvPolynomial.coeff_pderiv, coeff_killVarBT, coeff_killVarBT, MvPolynomial.coeff_pderiv]
    have hst : (s + Finsupp.single v 1 : Vertex 4 →₀ ℕ) top4V = s top4V := by
      simp [Finsupp.add_apply, Finsupp.single_apply, hv]
    rw [hst]
    by_cases hs : s top4V = 0
    · simp [hs]
    · simp [hs]
  have hB : eval (poleZ (xShift0 Q x 0)) (pderiv v (killVarBT top4V Q)) =
      eval (poleZ (xShift0 Q x 0)) (pderiv v Q) := by
    rw [hcomm, eval_killVarBT, hupd0]
  have hA : eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) =
      eval (poleZ (xShift0 Q x 0)) (pderiv top4V (pderiv v Q)) := by
    rw [pderiv_comm_bt]
  rw [hB, hA]
  linear_combination -hupd + hp0

/-- **Dual `splitProfX` Gradient Identity (`Q ↦ R = complementPoly Q`) inside `Sing`:**
for every `v : Vertex 4` and every `y₀ : K`,
`eval (splitProfX R ![y₀, x 3, x 2, x 1]) (pderiv (vertexComplement v) R) = (y₀ - x4Val Q x) * eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q))`. -/
theorem eval_splitProfX_complementPoly_pderiv_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (y₀ : K) (v : Vertex 4) :
    eval (splitProfX (complementPoly Q) ![y₀, x 3, x 2, x 1])
        (pderiv (vertexComplement v) (complementPoly Q)) =
      (y₀ - x4Val Q x) * eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) := by
  set R := complementPoly Q
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
  have hMAR : IsMultiAffine R := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1.multiAffine
  set y : Fin 4 → K := ![y₀, x 3, x 2, x 1]
  have hmid_rev : midTriple y ∘ Fin.rev = midTriple x := by funext i; fin_cases i <;> rfl
  have hαR : eval (midTriple y) (allDegAlpha R) = eval (midTriple x) (allDegAlpha Q) := by
    rw [allDegAlpha_complementPoly, eval_rename, hmid_rev]
  have hγR : eval (midTriple y) (allDegGamma R) = eval (midTriple x) (allDegBeta Q) := by
    rw [allDegGamma_complementPoly, eval_rename, hmid_rev]
  have hy_bot : poleW0 R y bot4V = x4Val Q x := by
    rw [poleW0, splitProfX_eq_weightFin5]
    have hw : weightFin5 bot4V = 0 := by decide
    simp only [hw, Matrix.cons_val_zero, xShift0, update_self, zero_sub, neg_div, x4Val, hαR, hγR]
  have hy_eq : y = xShift0 R y (y₀ - x4Val Q x) := by
    funext i; fin_cases i
    · change y 0 = xShift0 R y (y₀ - x4Val Q x) 0
      unfold xShift0
      rw [update_self]
      change y₀ = (y₀ - x4Val Q x) - eval (midTriple y) (allDegGamma R) / eval (midTriple y) (allDegAlpha R)
      rw [hαR, hγR]; unfold x4Val; ring
    · simp [xShift0, y]
    · simp [xShift0, y]
    · simp [xShift0, y]
  have hsp : splitProfX R y = update (poleW0 R y) bot4V (poleW0 R y bot4V + (y₀ - x4Val Q x)) := by
    conv_lhs => rw [hy_eq]
    exact splitProfX_xShift0 R y (y₀ - x4Val Q x)
  have hdeg : (pderiv (vertexComplement v) R).degreeOf bot4V ≤ 1 :=
    (pderiv_degreeOf_le_bt (vertexComplement v) bot4V R).trans (hMAR bot4V)
  have h1 := eval_update_of_degreeOf_le_one hdeg (poleW0 R y) (poleW0 R y bot4V + (y₀ - x4Val Q x))
  have h0 := eval_update_of_degreeOf_le_one hdeg (poleW0 R y) (poleW0 R y bot4V)
  rw [update_eq_self] at h0
  have hW0_eval : eval (poleW0 R y) (pderiv (vertexComplement v) R) = 0 := by
    rw [pderiv_complementPoly, eval_complementPoly, ← poleW0_comp_vertexComplement Q x y₀]
    simp only [vertexComplement_involutive]
    exact eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx v
  have hW0_bot : eval (poleW0 R y) (pderiv bot4V (pderiv (vertexComplement v) R)) =
      eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) := by
    rw [pderiv_complementPoly, pderiv_complementPoly, vertexComplement_bot4V, eval_complementPoly,
      ← poleW0_comp_vertexComplement Q x y₀]
    simp only [vertexComplement_involutive]
    rw [pderiv_comm_bt, eval_pderiv_top4V_poleW0_eq_poleZ_pp hMA]
  rw [hsp, h1]
  have hdiff : eval (poleW0 R y) (pderiv (vertexComplement v) R) +
      (y₀ - x4Val Q x) * eval (poleW0 R y) (pderiv bot4V (pderiv (vertexComplement v) R)) =
      (y₀ - x4Val Q x) * eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) := by
    rw [hW0_eval, hW0_bot, zero_add]
  linear_combination -h0 + hdiff

/-- Substitution of middle layer variables `(w₁, w₂, w₃)` into `MvPolynomial (Fin 3) K`, setting
`bot4V` and `top4V` to `0`. -/
def midSubst3 (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  eval₂ C (fun w : Vertex 4 ↦
    if Cube.weight w = 1 then X 0
    else if Cube.weight w = 2 then X 1
    else if Cube.weight w = 3 then X 2
    else 0) F

/-- The 3-variable cleared polynomial for `θ_v(u) = eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q))`:
`eval (midTriple x) (poleThetaPoly Q v) = eval (midTriple x) (allDegAlpha Q) * eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q))`. -/
def poleThetaPoly (Q : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 3) K :=
  allDegAlpha Q * midSubst3 (killVarBT bot4V (pderiv v (pderiv top4V Q))) -
    allDegGamma Q * midSubst3 (pderiv bot4V (pderiv v (pderiv top4V Q)))

private theorem eval_midSubst3_pp (F : MvPolynomial (Vertex 4) K) (u : Fin 3 → K) :
    eval u (midSubst3 F) = eval (midProf u) F := by
  unfold midSubst3
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p w ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]
    congr 1
    unfold midProf
    have hle := Cube.CountingCompletion.weight_le w
    have h5 := wt5_eq_pp w
    rcases (show Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 ∨
        Cube.weight w = 4 by omega) with h | h | h | h | h
    · have hf : weightFin5 w = 0 := Fin.ext (by omega); simp [h, hf]
    · have hf : weightFin5 w = 1 := Fin.ext (by omega); simp [h, hf]
    · have hf : weightFin5 w = 2 := Fin.ext (by omega); simp [h, hf]
    · have hf : weightFin5 w = 3 := Fin.ext (by omega); simp [h, hf]
    · have hf : weightFin5 w = 4 := Fin.ext (by omega); simp [h, hf]

/-- Evaluation identity for `poleThetaPoly Q v`. -/
theorem eval_poleThetaPoly {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (v : Vertex 4) :
    eval (midTriple x) (poleThetaPoly Q v) =
      eval (midTriple x) (allDegAlpha Q) * eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) := by
  set F := pderiv v (pderiv top4V Q)
  have hF_bot : F.degreeOf bot4V ≤ 1 :=
    (pderiv_degreeOf_le_bt v bot4V _).trans ((pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V))
  have hF_top : F.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
  have hdec := eq_killVarBT_add_X_mul_pderiv hF_bot
  have hdeg0_bot : (killVarBT bot4V F).degreeOf bot4V = 0 := degreeOf_killVarBT_self bot4V F
  have hdeg0_top : (killVarBT bot4V F).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V F).trans_eq hF_top)
  have hdeg1_bot : (pderiv bot4V F).degreeOf bot4V = 0 := degreeOf_pderiv_self_eq_zero_bt hF_bot
  have hdeg1_top : (pderiv bot4V F).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt bot4V top4V F).trans_eq hF_top)
  have hmid_eq (G : MvPolynomial (Vertex 4) K) (hGb : G.degreeOf bot4V = 0)
      (hGt : G.degreeOf top4V = 0) :
      eval (poleZ (xShift0 Q x 0)) G = eval (midProf (midTriple x)) G := by
    have h1 : eval (poleZ (xShift0 Q x 0)) G =
        eval (update (poleZ (xShift0 Q x 0)) bot4V 0) G :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hGb fun w hw ↦ (update_of_ne hw _ _).symm
    rw [h1]
    refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hGt fun w hw ↦ ?_
    by_cases hwb : w = bot4V
    · subst hwb; simp [update_self, midProf, show weightFin5 bot4V = 0 by decide]
    · rw [update_of_ne hwb]
      unfold poleZ midProf
      have hle := Cube.CountingCompletion.weight_le w
      have h5 := wt5_eq_pp w
      have hne0 : Cube.weight w ≠ 0 := fun h0 ↦ hwb (eq_bot4V_of_wt0_pp w h0)
      have hne4 : Cube.weight w ≠ 4 := fun h4 ↦ hw (eq_top4V_of_wt4_pp w h4)
      rcases (show Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 by omega) with h | h | h
      · have hf : weightFin5 w = 1 := Fin.ext (by omega); simp [hf, xShift0, midTriple]
      · have hf : weightFin5 w = 2 := Fin.ext (by omega); simp [hf, xShift0, midTriple]
      · have hf : weightFin5 w = 3 := Fin.ext (by omega); simp [hf, xShift0, midTriple]
  have hEv := congrArg (MvPolynomial.eval (poleZ (xShift0 Q x 0))) hdec
  simp only [map_add, map_mul, eval_X] at hEv
  have hbot_val : poleZ (xShift0 Q x 0) bot4V =
      -eval (midTriple x) (allDegGamma Q) / eval (midTriple x) (allDegAlpha Q) := by
    unfold poleZ; have hf : weightFin5 bot4V = 0 := by decide
    simp [hf, xShift0, neg_div]
  rw [hEv, hbot_val, hmid_eq _ hdeg0_bot hdeg0_top, hmid_eq _ hdeg1_bot hdeg1_top]
  unfold poleThetaPoly
  simp only [map_sub, map_mul, eval_midSubst3_pp]
  change eval (midTriple x) (allDegAlpha Q) * eval (midProf (midTriple x)) (killVarBT bot4V F) -
      eval (midTriple x) (allDegGamma Q) * eval (midProf (midTriple x)) (pderiv bot4V F) = _
  field_simp [hαx]; ring

/-- If `poleThetaPoly Q v = 0` for all `v ≠ bot4V, top4V`, then `G_R ≡ 0` on `R := complementPoly Q`
(`∀ w ≠ top4V, clearedGradX R w = 0`). -/
theorem clearedGradX_complementPoly_eq_zero_of_poleThetaPoly_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hθ0 : ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V → poleThetaPoly Q v = 0) :
    ∀ w : Vertex 4, w ≠ top4V → clearedGradX (complementPoly Q) w = 0 := by
  set R := complementPoly Q
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
  have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hMAR : IsMultiAffine R := (allDegCandidate_of_isBHCCPoly hR).1.multiAffine
  have hαR : allDegAlpha R ≠ 0 := by
    intro h0; apply hα
    rw [allDegAlpha_complementPoly] at h0
    exact MvPolynomial.rename_injective Fin.rev Fin.rev_involutive.injective (h0.trans (map_zero _).symm)
  have hαR4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha R) ≠ 0 := fun h0 ↦
    hαR (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (h0.trans (map_zero _).symm))
  intro w hw_top
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hαR4 fun y hy ↦ ?_
  have hmid : (y ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple y := by funext i; fin_cases i <;> rfl
  rw [eval_rename, hmid] at hy
  rw [eval_clearedGradX R w y hy]
  by_cases hwb : w = bot4V
  · subst hwb
    rw [eval_pderiv_bot4V_splitProfX_eq_zero hMAR hy, mul_zero]
  · set v := vertexComplement w
    have hv_bot : v ≠ bot4V := fun h ↦ hw_top (by
      have := congrArg vertexComplement h
      rw [vertexComplement_involutive, vertexComplement_bot4V] at this; exact this)
    have hv_top : v ≠ top4V := fun h ↦ hwb (by
      have := congrArg vertexComplement h
      rw [vertexComplement_involutive, vertexComplement_top4V] at this; exact this)
    have hvw : vertexComplement v = w := vertexComplement_involutive w
    set x : Fin 4 → K := ![0, y 3, y 2, y 1]
    have hmid_rev : midTriple y ∘ Fin.rev = midTriple x := by funext i; fin_cases i <;> rfl
    have hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by
      rw [allDegAlpha_complementPoly, eval_rename, hmid_rev] at hy; exact hy
    have hy_vec : (![y 0, x 3, x 2, x 1] : Fin 4 → K) = y := by funext i; fin_cases i <;> rfl
    have hsp := eval_splitProfX_complementPoly_pderiv_of_sing hQ hΔ hW0 hW0R hSing hαx (y 0) v
    rw [hvw, hy_vec] at hsp
    have hθv := eval_poleThetaPoly hMA hαx v
    rw [hθ0 v hv_bot hv_top, map_zero] at hθv
    have hpz0 : eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) = 0 :=
      (mul_eq_zero.mp hθv.symm).resolve_left hαx
    rw [hsp, hpz0, mul_zero, mul_zero]

/-- **Lemma 1.1 (Unconditional `poleC ≡ 0 → Lane J_c` on `R = complementPoly Q`, zero circularity!):**
If `Q` satisfies the `SingData` hypotheses and `poleThetaPoly Q v = 0` for all `v ≠ bot4V, top4V`,
then `R := complementPoly Q` translates into **`S2GZeroNorm`** (`∃ c, S2GZeroNorm (commonTranslatePoly c R)`). -/
theorem exists_s2GZeroNorm_complementPoly_of_poleThetaPoly_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hθ0 : ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V → poleThetaPoly Q v = 0) :
    ∃ c : K, S2GZeroNorm (commonTranslatePoly c (complementPoly Q)) := by
  set R := complementPoly Q
  have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hR).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := by
    intro h0; apply hα
    rw [allDegAlpha_complementPoly] at h0
    exact MvPolynomial.rename_injective Fin.rev Fin.rev_involutive.injective (h0.trans (map_zero _).symm)
  have hΔR : allDegDisc R = 0 := by
    rw [allDegDisc_complementPoly, hΔ, map_zero]
  have hW0RR : wronskian0 (complementPoly R) = 0 := by
    show wronskian0 (complementPoly (complementPoly Q)) = 0
    rw [complementPoly_involutive]; exact hW0
  have hG0R : ∀ w : Vertex 4, w ≠ top4V → clearedGradX R w = 0 :=
    clearedGradX_complementPoly_eq_zero_of_poleThetaPoly_zero hQ hα hΔ hW0 hW0R hSing hθ0
  rcases s2_rev_trichotomy hQ hα hΔ hW0 hW0R with
    ⟨hα1R, hA1R, _, _⟩ | ⟨hregR, n₀, hn₀, hother⟩ | ⟨hregR, n₀, n₁, hlt, hn₀, hn₁, hother⟩
  · exact exists_s2GZeroNorm_of_G_zero hCR hαR hΔR hW0R hW0RR hα1R hA1R hG0R
  · exfalso
    have hgx := (wronskian2_ne_zero_and_gradX_ne_zero_of_N1 hMAR hCR.consistent hΔR hregR
      n₀ hn₀ hother).2.2
    exact hgx (hG0R (lagW3 n₀) (lagW3_ne_top4V_pp n₀))
  · exfalso
    have hgx := (gradY_v00_ne_zero_and_gradX_ne_zero_of_N2 hMAR hCR.consistent hΔR hregR
      hlt hn₀ hn₁ hother).2.2.1
    exact hgx (hG0R (lagW3 n₀) (lagW3_ne_top4V_pp n₀))

/-- Immediate Lane `J_c` contradiction corollary when `∀ Q', S2GZeroNorm Q' → False` is available. -/
theorem false_of_poleThetaPoly_zero_of_jc [CharZero K] [IsAlgClosed K]
    (hJc : ∀ Q' : MvPolynomial (Vertex 4) K, S2GZeroNorm Q' → False)
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hθ0 : ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V → poleThetaPoly Q v = 0) : False := by
  obtain ⟨c, hc⟩ :=
    exists_s2GZeroNorm_complementPoly_of_poleThetaPoly_zero hQ hα hΔ hW0 hW0R hSing hθ0
  exact hJc _ hc

/-! ### 2. Exact All-Order `polePath` Expansion (`poleCSing` & `d_pole` vs `d_inf`) -/

/-- The `W₁ ∪ W₂ ∪ W₃` linear form `poleC(m)` on lower face `m` along `polePath Q (xShift0 Q x 0) η`. -/
def poleCSing (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) (η : Vertex 5 → K) : K :=
  ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ v ≠ bot4V ∧ v ≠ top4V),
    eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) * η (Fin.insertNth m false v)

/-- `poleCSing` as a linear polynomial in `MvPolynomial (Vertex 5) K`. -/
def poleCSingPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) :
    MvPolynomial (Vertex 5) K :=
  ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ v ≠ bot4V ∧ v ≠ top4V),
    C (eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q))) * X (Fin.insertNth m false v)

theorem eval_poleCSingPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (η : Vertex 5 → K) :
    eval η (poleCSingPoly Q x m) = poleCSing Q x m η := by
  simp [poleCSingPoly, poleCSing]

theorem poleCSing_update_bot5V (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (η : Vertex 5 → K) (t : K) :
    poleCSing Q x m (update η bot5V t) = poleCSing Q x m η := by
  unfold poleCSing
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvb : v ≠ bot4V := (Finset.mem_filter.mp hv).2.1
  rw [update_of_ne (ins_false_ne_bot5V_of_ne_bot4V_pp m v hvb)]

theorem tauUp_layB_update_bot5V {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    (η : Vertex 5 → K) (t : K) (i : Fin 5) :
    tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) (update η bot5V t) i =
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i := by
  funext v
  have hle := Cube.CountingCompletion.weight_le v
  rcases (show Cube.weight v ≤ 2 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h2 | h3 | h4
  · have hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
      rw [wt_ins_true_pp]; omega
    unfold tauUp
    rw [ite_eq_left hlt4, ite_eq_left hlt4, update_of_ne (ins_true_ne_bot5V_pp i v)]
  · rw [← lagW3_lagW3Idx_pp v h3]
    rw [tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hαx hAx,
      tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hαx hAx]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwt : w = top4V
    · simp [hwt]
    · rw [if_neg hwt, if_neg hwt]
      by_cases hwb : w = bot4V
      · subst hwb
        rw [eval_pderiv_bot4V_splitProfX_eq_zero hMA hαx]; simp
      · rw [update_of_ne (ins_false_ne_bot5V_of_ne_bot4V_pp _ w hwb)]
  · rw [eq_top4V_of_wt4_pp v h4, tauUp_top, tauUp_top]

theorem eval_lowEta_Dr_update_bot5V {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m3 : Fin 3 → K) (r : ℕ) (m : Fin 5) (η : Vertex 5 → K) (t : K) :
    eval (lowEta (update η bot5V t) m) (homogPartBT r (shiftPolyBT (midProf m3) (botTopDisc Q))) =
      eval (lowEta η m) (homogPartBT r (shiftPolyBT (midProf m3) (botTopDisc Q))) := by
  have hdeg : (homogPartBT r (shiftPolyBT (midProf m3) (botTopDisc Q))).degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans
      ((degreeOf_shiftPolyBT_le _ _ bot4V).trans_eq (botTopDisc_deg_bot_top hMA).1))
  exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun w hw ↦ by
    unfold lowEta
    by_cases hwt : w = top4V
    · simp [hwt]
    · rw [ite_eq_right hwt, ite_eq_right hwt, update_of_ne (ins_false_ne_bot5V_of_ne_bot4V_pp m w hw)]

private theorem botTopC11_mul_B_sub_C10_mul_A_pp {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) :
    botTopC11 Q * killVarBT top4V Q - botTopC10 Q * pderiv top4V Q = botTopDisc Q := by
  rw [killVarBT_top4V_eq_botTop hMA, pderiv_top4V_eq_botTop hMA]
  unfold botTopDisc; ring

private theorem lowerCurveSer_eq_linSer_off_bot_pp (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (η : Vertex 5 → K) (m : Fin 5) (v : Vertex 4) (hvb : v ≠ bot4V) :
    lowerCurveSer Q x (etaSer η) m v = linSer (poleZ (xShift0 Q x 0)) (lowEta η m) v := by
  unfold lowerCurveSer linSer lowEta etaSer
  by_cases hvt : v = top4V
  · subst hvt; simp [poleZ, show weightFin5 top4V = 4 by decide]
  · rw [dite_eq_left hvt, ite_eq_right hvt]
    congr 1
    congr 1
    unfold oneStepBg5 poleZ
    have hle := Cube.CountingCompletion.weight_le v
    have h5 := wt5_eq_pp v
    have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hvb (eq_bot4V_of_wt0_pp v h0)
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hvt (eq_top4V_of_wt4_pp v h4)
    have hwi : Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v :=
      wt_ins_false_pp m v
    rcases (show Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with h | h | h
    · have hf : weightFin5 v = 1 := Fin.ext (by omega)
      have hwi1 : Cube.weight (Fin.insertNth m false v : Vertex 5) = 1 := hwi.trans h
      have hf5 : (⟨Cube.weight (Fin.insertNth m false v : Vertex 5), by omega⟩ : Fin 5) = 1 :=
        Fin.ext hwi1
      simp [hf, hf5, xShift0]
    · have hf : weightFin5 v = 2 := Fin.ext (by omega)
      have hwi2 : Cube.weight (Fin.insertNth m false v : Vertex 5) = 2 := hwi.trans h
      have hf5 : (⟨Cube.weight (Fin.insertNth m false v : Vertex 5), by omega⟩ : Fin 5) = 2 :=
        Fin.ext hwi2
      simp [hf, hf5, xShift0]
    · have hf : weightFin5 v = 3 := Fin.ext (by omega)
      have hwi3 : Cube.weight (Fin.insertNth m false v : Vertex 5) = 3 := hwi.trans h
      have hf5 : (⟨Cube.weight (Fin.insertNth m false v : Vertex 5), by omega⟩ : Fin 5) = 3 :=
        Fin.ext hwi3
      simp [hf, hf5, xShift0]

private theorem eval_poleZ_topA_topB_zero_pp [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    eval (poleZ (xShift0 Q x 0)) (pderiv top4V Q) = 0 ∧
    eval (poleZ (xShift0 Q x 0)) (killVarBT top4V Q) = 0 ∧
    eval (poleZ (xShift0 Q x 0)) (pderiv bot4V (pderiv top4V Q)) =
      eval (midTriple x) (allDegAlpha Q) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
  set u := midTriple x
  have hu_eq : (![u 0, u 1, u 2] : Fin 3 → K) = u := by funext i; fin_cases i <;> rfl
  have hαu : eval ![u 0, u 1, u 2] (allDegAlpha Q) ≠ 0 := by rwa [hu_eq]
  set x₀ := -eval u (allDegGamma Q) / eval u (allDegAlpha Q)
  have hgen : GenericPoleTriple Q x₀ (u 0) (u 1) := by
    refine ⟨u 2, hαu, ?_⟩
    rw [hu_eq]; dsimp only [x₀]; field_simp [hαx]; ring
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen
  have hprof := poleZ_xShift0_eq_topProfile_pp Q x
  have htop0 : poleZ (xShift0 Q x 0) top4V = 0 := by
    have hw : weightFin5 top4V = 4 := by decide
    simp [poleZ, hw]
  have hupd0 : update (poleZ (xShift0 Q x 0)) top4V 0 = poleZ (xShift0 Q x 0) := by
    conv_lhs => rw [← htop0]
    exact update_eq_self _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hprof, ← eval_topA]; exact hpole.1 (u 2)
  · rw [eval_killVarBT, hupd0, hprof, ← eval_topB]; exact hpole.2 (u 2)
  · change eval (poleZ (xShift0 Q x 0)) (botTopC11 Q) = eval u (allDegAlpha Q)
    rw [← eval_botTopC11_splitProfX hMA x]
    have h1 : eval (poleZ (xShift0 Q x 0)) (botTopC11 Q) =
        eval (update (poleZ (xShift0 Q x 0)) bot4V (splitProfX Q x bot4V)) (botTopC11 Q) :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (botTopC11_deg_bot_top hMA).1
        fun w hw ↦ (update_of_ne hw _ _).symm
    rw [h1]
    refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (botTopC11_deg_bot_top hMA).2 fun w hw ↦ ?_
    by_cases hwb : w = bot4V
    · subst hwb; simp [update_self]
    · rw [update_of_ne hwb]
      unfold poleZ; rw [splitProfX_eq_weightFin5]
      have hle := Cube.CountingCompletion.weight_le w
      have h5 := wt5_eq_pp w
      have hne0 : Cube.weight w ≠ 0 := fun h0 ↦ hwb (eq_bot4V_of_wt0_pp w h0)
      have hne4 : Cube.weight w ≠ 4 := fun h4 ↦ hw (eq_top4V_of_wt4_pp w h4)
      rcases (show Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 by omega) with h | h | h
      · have hf : weightFin5 w = 1 := Fin.ext (by omega); simp [hf, xShift0]
      · have hf : weightFin5 w = 2 := Fin.ext (by omega); simp [hf, xShift0]
      · have hf : weightFin5 w = 3 := Fin.ext (by omega); simp [hf, xShift0]

private theorem coeff_zero_poleQA_eq_poleCSing_pp [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (η : Vertex 5 → K) (m : Fin 5) :
    ∑ v : Vertex 4, eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) * lowEta η m v =
      eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x m η := by
  have hbot_eq := (eval_poleZ_topA_topB_zero_pp hQ hΔ hW0R hαx).2.2
  have hsplit : (Finset.univ : Finset (Vertex 4)) =
      insert bot4V (insert top4V (Finset.univ.filter (fun v : Vertex 4 ↦ v ≠ bot4V ∧ v ≠ top4V))) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases h1 : v = bot4V
    · exact Or.inl h1
    · by_cases h2 : v = top4V
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  rw [hsplit, Finset.sum_insert (by simp [bot4V_ne_top4V_pp]), Finset.sum_insert (by simp)]
  have hbot : eval (poleZ (xShift0 Q x 0)) (pderiv bot4V (pderiv top4V Q)) * lowEta η m bot4V =
      eval (midTriple x) (allDegAlpha Q) * η bot5V := by
    rw [hbot_eq]; unfold lowEta
    rw [if_neg bot4V_ne_top4V_pp, ins_false_bot4V_eq_bot5V_pp]
  have htop : eval (poleZ (xShift0 Q x 0)) (pderiv top4V (pderiv top4V Q)) * lowEta η m top4V = 0 := by
    unfold lowEta; simp
  have hmid : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ v ≠ bot4V ∧ v ≠ top4V),
      eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q)) * lowEta η m v =
      poleCSing Q x m η := by
    unfold poleCSing
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    unfold lowEta; rw [if_neg (Finset.mem_filter.mp hv).2.2]
  rw [hbot, htop, hmid, zero_add]

private theorem eval₂_PS_eq_of_degreeOf_zero_pp {Q : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    (hdeg : Q.degreeOf v = 0) {f g : Vertex 4 → PowerSeries K} (hfg : ∀ w, w ≠ v → f w = g w) :
    eval₂ PowerSeries.C f Q = eval₂ PowerSeries.C g Q := by
  classical
  simp only [MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  by_cases hwv : w = v
  · subst hwv
    have hle : s w ≤ Q.degreeOf w := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : Vertex 4 →₀ ℕ ↦ m w) hs
    have h0 : s w = 0 := Nat.eq_zero_of_le_zero (hle.trans_eq hdeg)
    simp [h0]
  · rw [hfg w hwv]

set_option maxHeartbeats 800000 in
/-- **Exact All-Order Lower & Upper `polePath` Comparison (`d_pole` vs `d_inf`) inside `Sing`:**
for every `Q` satisfying the `SingData` hypotheses, every regular `x`, and every `η` with
`∀ m, α * η bot5V + poleCSing Q x m η ≠ 0`, setting `r := globalMinOrderBT hCQ` (`2 ≤ r`),
`d_pole i v := poleUpSer (polePath Q (xShift0 Q x 0) η) ... i v - C (U v)`, and
`d_inf i v := infUpSer Q x (etaSer η) i 0 v - C (U v)`:
1. `coeff n (d_pole i v) = coeff n (d_inf i v)` for all `n < r - 1` (in particular `coeff 0 = 0`),
2. `coeff (r - 1) (d_pole i v) - coeff (r - 1) (d_inf i v) =`
   `if Cube.weight v = 3 then -(Dr(i.succAbove q) / (α * (α * η bot5V + poleCSing Q x (i.succAbove q) η))) else 0`,
3. `d_pole` satisfies the exact power-series cross-identity for `shiftPolyBT U (topAt c Q)` and
   `shiftPolyBT U (pderiv top4V Q)`. -/
theorem coeff_poleUpSer_sub_infUpSer_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x m η ≠ 0) :
    let x_pole := xShift0 Q x 0
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    let d_pole (i : Fin 5) (v : Vertex 4) : PowerSeries K :=
      poleUpSer (polePath Q x_pole η) (poleQA Q x_pole η) (poleQB Q x_pole η) i v - PowerSeries.C (U v)
    let d_inf (i : Fin 5) (v : Vertex 4) : PowerSeries K :=
      infUpSer Q x (etaSer η) i 0 v - PowerSeries.C (U v)
    (∀ i v, ∀ n < r - 1, PowerSeries.coeff n (d_pole i v) = PowerSeries.coeff n (d_inf i v)) ∧
    (∀ i v, PowerSeries.coeff (r - 1) (d_pole i v) - PowerSeries.coeff (r - 1) (d_inf i v) =
      if Cube.weight v = 3 then
        -(eval (lowEta η (missCoord (Fin.insertNth i true v))) Dr /
          (eval (midTriple x) (allDegAlpha Q) *
            (eval (midTriple x) (allDegAlpha Q) * η bot5V +
              poleCSing Q x (missCoord (Fin.insertNth i true v)) η)))
      else 0) ∧
    (∀ (c : K) (i j : Fin 5),
      eval₂ PowerSeries.C (d_pole i) (shiftPolyBT U (topAt c Q)) *
        eval₂ PowerSeries.C (d_pole j) (shiftPolyBT U (pderiv top4V Q)) =
      eval₂ PowerSeries.C (d_pole j) (shiftPolyBT U (topAt c Q)) *
        eval₂ PowerSeries.C (d_pole i) (shiftPolyBT U (pderiv top4V Q))) := by
  intro x_pole U r Dr d_pole d_inf
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hCQ.consistent i j
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
  have hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) = 0 :=
    fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCQ hn (midTriple x)
  obtain ⟨hA0_pt, hB0_pt, hDA_bot⟩ := eval_poleZ_topA_topB_zero_pp hQ hΔ hW0R hαx
  -- Lower-face exact power-series diff `Z_pole m - infLowerZ m = -divX D_m * u_m⁻¹ * (poleQA m)⁻¹`!
  have hlow_diff (m : Fin 5) :
      let Z_pole := -poleQB Q x_pole η m * (poleQA Q x_pole η m)⁻¹
      let Z_inf := infLowerZ Q x (etaSer η) m
      (∀ n < r - 1, PowerSeries.coeff n Z_pole = PowerSeries.coeff n Z_inf) ∧
      PowerSeries.coeff (r - 1) Z_pole - PowerSeries.coeff (r - 1) Z_inf =
        -(eval (lowEta η m) Dr /
          (eval (midTriple x) (allDegAlpha Q) *
            (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x m η))) := by
    intro Z_pole Z_inf
    set A_m := eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta η m)) (pderiv top4V Q)
    set B_m := eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta η m)) (killVarBT top4V Q)
    set u_m := eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta η m)) (botTopC11 Q)
    set w_m := eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta η m)) (botTopC10 Q)
    set D_m := eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta η m)) (botTopDisc Q)
    have hu_eq : u_m = eval₂ PowerSeries.C (lowerCurveSer Q x (etaSer η) m) (botTopC11 Q) :=
      eval₂_PS_eq_of_degreeOf_zero_pp (botTopC11_deg_bot_top hMA).1 fun v hv ↦
        (lowerCurveSer_eq_linSer_off_bot_pp Q x η m v hv).symm
    have hw_eq : w_m = eval₂ PowerSeries.C (lowerCurveSer Q x (etaSer η) m) (botTopC10 Q) :=
      eval₂_PS_eq_of_degreeOf_zero_pp (botTopC10_deg_bot_top hMA).1 fun v hv ↦
        (lowerCurveSer_eq_linSer_off_bot_pp Q x η m v hv).symm
    have hZ_inf_eq : Z_inf = -w_m * u_m⁻¹ := by
      dsimp only [Z_inf]; unfold infLowerZ; rw [← hu_eq, ← hw_eq]
    have hA0 : PowerSeries.coeff 0 A_m = 0 := by
      rw [coeff_zero_eval₂_PS_bt]
      have h0 : (fun v ↦ PowerSeries.coeff 0 (linSer (poleZ x_pole) (lowEta η m) v)) = poleZ x_pole := by
        funext v; simp [linSer]
      rw [h0]; exact hA0_pt
    have hB0 : PowerSeries.coeff 0 B_m = 0 := by
      rw [coeff_zero_eval₂_PS_bt]
      have h0 : (fun v ↦ PowerSeries.coeff 0 (linSer (poleZ x_pole) (lowEta η m) v)) = poleZ x_pole := by
        funext v; simp [linSer]
      rw [h0]; exact hB0_pt
    have hD_sh : D_m = eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (lowEta η m v) * PowerSeries.X)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) := by
      rw [← eval₂_PS_eq_shiftPolyBT]
      have h1 : D_m = eval₂ PowerSeries.C (update (linSer (poleZ x_pole) (lowEta η m)) bot4V
          (PowerSeries.C (midProf (midTriple x) bot4V) + PowerSeries.C (lowEta η m bot4V) * PowerSeries.X))
          (botTopDisc Q) :=
        eval₂_PS_eq_of_degreeOf_zero_pp (botTopDisc_deg_bot_top hMA).1 fun v hv ↦
          (update_of_ne hv _ _).symm
      rw [h1]
      refine eval₂_PS_eq_of_degreeOf_zero_pp (botTopDisc_deg_bot_top hMA).2 fun v hv ↦ ?_
      by_cases hvb : v = bot4V
      · subst hvb; simp [update_self]
      · rw [update_of_ne hvb]; unfold linSer poleZ midProf
        have hle := Cube.CountingCompletion.weight_le v
        have h5 := wt5_eq_pp v
        have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hvb (eq_bot4V_of_wt0_pp v h0)
        have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_pp v h4)
        rcases (show Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with h | h | h
        · have hf : weightFin5 v = 1 := Fin.ext (by omega); simp [hf, x_pole, xShift0, midTriple]
        · have hf : weightFin5 v = 2 := Fin.ext (by omega); simp [hf, x_pole, xShift0, midTriple]
        · have hf : weightFin5 v = 3 := Fin.ext (by omega); simp [hf, x_pole, xShift0, midTriple]
    have hD_ord : (∀ n < r, PowerSeries.coeff n D_m = 0) ∧
        PowerSeries.coeff r D_m = eval (lowEta η m) Dr := by
      rw [hD_sh]
      have hδ0 : ∀ v : Vertex 4, PowerSeries.coeff 0 (PowerSeries.C (lowEta η m v) * PowerSeries.X) = 0 :=
        fun v ↦ by simp
      have hres := coeff_eval₂_PS_of_minOrder hDr_van hδ0
      have hδ1 : (fun v : Vertex 4 ↦ PowerSeries.coeff 1 (PowerSeries.C (lowEta η m v) * PowerSeries.X)) =
          lowEta η m := by funext v; simp
      rw [hδ1] at hres
      exact hres
    have hD0 : PowerSeries.coeff 0 D_m = 0 := hD_ord.1 0 (by omega)
    have hid : u_m * B_m - w_m * A_m = D_m := by
      dsimp only [u_m, w_m, A_m, B_m, D_m]
      rw [← eval₂_mul, ← eval₂_mul, ← eval₂_sub, botTopC11_mul_B_sub_C10_mul_A_pp hMA]
    have hid_div : u_m * poleQB Q x_pole η m - w_m * poleQA Q x_pole η m = divX D_m := by
      apply X_mul_cancel_pp
      have h1 : PowerSeries.X * (u_m * poleQB Q x_pole η m - w_m * poleQA Q x_pole η m) =
          u_m * (PowerSeries.X * divX B_m) - w_m * (PowerSeries.X * divX A_m) := by
        dsimp only [poleQA, poleQB]; ring
      rw [h1, X_mul_divX hB0, X_mul_divX hA0, X_mul_divX hD0, hid]
    have hu0 : PowerSeries.coeff 0 u_m = eval (midTriple x) (allDegAlpha Q) := by
      rw [hu_eq, coeff_zero_eval₂_lowerCurveSer (botTopC11_deg_bot_top hMA).2 Q x (fun _ ↦ by simp [etaSer]) m,
        eval_botTopC11_splitProfX hMA]
    have hu_ne : PowerSeries.constantCoeff u_m ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]; exact hαx
    have hqA0 : PowerSeries.coeff 0 (poleQA Q x_pole η m) =
        eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x m η := by
      rw [coeff_zero_poleQA, coeff_zero_poleQA_eq_poleCSing_pp hQ hΔ hW0R hαx η m]
    have hqA_ne : PowerSeries.constantCoeff (poleQA Q x_pole η m) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hqA0]; exact hN m
    have hdiff_ser : Z_pole - Z_inf = -(divX D_m * (u_m⁻¹ * (poleQA Q x_pole η m)⁻¹)) := by
      rw [hZ_inf_eq]
      dsimp only [Z_pole]
      have hiu := PowerSeries.mul_inv_cancel u_m hu_ne
      have hiA := PowerSeries.mul_inv_cancel (poleQA Q x_pole η m) hqA_ne
      linear_combination -(u_m⁻¹ * (poleQA Q x_pole η m)⁻¹) * hid_div -
        (w_m * u_m⁻¹) * hiA +
        (poleQB Q x_pole η m * (poleQA Q x_pole η m)⁻¹) * hiu
    have hdivD_lt : ∀ n < r - 1, PowerSeries.coeff n (divX D_m) = 0 := fun n hn ↦ by
      rw [coeff_divX]; exact hD_ord.1 (n + 1) (by omega)
    have hdivD_r : PowerSeries.coeff (r - 1) (divX D_m) = eval (lowEta η m) Dr := by
      rw [coeff_divX, show r - 1 + 1 = r by omega]; exact hD_ord.2
    have hprod := coeff_mul_of_lt_left_pp (g := u_m⁻¹ * (poleQA Q x_pole η m)⁻¹) hdivD_lt
    constructor
    · intro n hn
      have hsub := congrArg (PowerSeries.coeff n) hdiff_ser
      rw [map_sub, map_neg, hprod.1 n hn, neg_zero] at hsub
      exact sub_eq_zero.mp hsub
    · have hsub := congrArg (PowerSeries.coeff (r - 1)) hdiff_ser
      rw [map_sub, map_neg, hprod.2, hdivD_r, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_mul PowerSeries.constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_zero_inv_pp hu_ne, coeff_zero_inv_pp hqA_ne, hu0, hqA0] at hsub
      rw [hsub]; field_simp [hαx, hN m]
  -- Lift from lower faces to `d_pole` vs `d_inf`:
  have h1 : ∀ i v, ∀ n < r - 1, PowerSeries.coeff n (d_pole i v) = PowerSeries.coeff n (d_inf i v) := by
    intro i v n hn
    dsimp only [d_pole, d_inf]; rw [map_sub, map_sub]; congr 1
    unfold poleUpSer infUpSer
    split_ifs with hlt4 heq4
    · have hne0 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by
        rw [wt_ins_true_pp]; omega
      unfold polePath etaSer
      rw [oneStepBg5_xShift0_eq Q x 0 ⟨Fin.insertNth i true v, hlt4⟩ hne0]
    · exact (hlow_diff (missCoord (Fin.insertNth i true v))).1 n hn
    · simp
  have h2 : ∀ i v, PowerSeries.coeff (r - 1) (d_pole i v) - PowerSeries.coeff (r - 1) (d_inf i v) =
      if Cube.weight v = 3 then
        -(eval (lowEta η (missCoord (Fin.insertNth i true v))) Dr /
          (eval (midTriple x) (allDegAlpha Q) *
            (eval (midTriple x) (allDegAlpha Q) * η bot5V +
              poleCSing Q x (missCoord (Fin.insertNth i true v)) η)))
      else 0 := by
    intro i v
    dsimp only [d_pole, d_inf]
    have hsub : PowerSeries.coeff (r - 1)
          (poleUpSer (polePath Q x_pole η) (poleQA Q x_pole η) (poleQB Q x_pole η) i v - PowerSeries.C (U v)) -
        PowerSeries.coeff (r - 1) (infUpSer Q x (etaSer η) i 0 v - PowerSeries.C (U v)) =
        PowerSeries.coeff (r - 1)
          (poleUpSer (polePath Q x_pole η) (poleQA Q x_pole η) (poleQB Q x_pole η) i v) -
        PowerSeries.coeff (r - 1) (infUpSer Q x (etaSer η) i 0 v) := by simp only [map_sub]; ring
    rw [hsub]; unfold poleUpSer infUpSer
    have hwt := wt_ins_true_pp i v
    by_cases hw3 : Cube.weight v = 3
    · have hlt4 : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
      have heq4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
      rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4, ite_eq_left hw3]
      exact (hlow_diff (missCoord (Fin.insertNth i true v))).2
    · rw [ite_eq_right hw3]
      have hle4 := Cube.CountingCompletion.weight_le v
      by_cases hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4
      · have hne0 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by omega
        rw [dite_eq_left hlt4, dite_eq_left hlt4]
        unfold polePath etaSer
        rw [oneStepBg5_xShift0_eq Q x 0 ⟨Fin.insertNth i true v, hlt4⟩ hne0, sub_self]
      · have heq4 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by omega
        rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_right heq4, ite_eq_right heq4]
        simp
  have h3 : ∀ (c : K) (i j : Fin 5),
      eval₂ PowerSeries.C (d_pole i) (shiftPolyBT U (topAt c Q)) *
        eval₂ PowerSeries.C (d_pole j) (shiftPolyBT U (pderiv top4V Q)) =
      eval₂ PowerSeries.C (d_pole j) (shiftPolyBT U (topAt c Q)) *
        eval₂ PowerSeries.C (d_pole i) (shiftPolyBT U (pderiv top4V Q)) := by
    intro c i j
    have hN_sum : ∀ m : Fin 5, ∑ v, eval (poleZ x_pole) (pderiv v (pderiv top4V Q)) * lowEta η m v ≠ 0 := by
      intro m; rw [coeff_zero_poleQA_eq_poleCSing_pp hQ hΔ hW0R hαx η m]; exact hN m
    have hcr := pole_series_cross hMA hcross x_pole hA0_pt hB0_pt η hN_sum i j
    have hdU (m : Fin 5) :
        poleUpSer (polePath Q x_pole η) (poleQA Q x_pole η) (poleQB Q x_pole η) m =
          fun v ↦ PowerSeries.C (U v) + d_pole m v := by funext v; simp [d_pole]
    have hB (m : Fin 5) :
        eval₂ PowerSeries.C (poleUpSer (polePath Q x_pole η) (poleQA Q x_pole η) (poleQB Q x_pole η) m)
          (killVarBT top4V Q) = eval₂ PowerSeries.C (d_pole m) (shiftPolyBT U (killVarBT top4V Q)) := by
      rw [← eval₂_PS_eq_shiftPolyBT, ← hdU]
    have hA (m : Fin 5) :
        eval₂ PowerSeries.C (poleUpSer (polePath Q x_pole η) (poleQA Q x_pole η) (poleQB Q x_pole η) m)
          (pderiv top4V Q) = eval₂ PowerSeries.C (d_pole m) (shiftPolyBT U (pderiv top4V Q)) := by
      rw [← eval₂_PS_eq_shiftPolyBT, ← hdU]
    rw [hB i, hB j, hA i, hA j] at hcr
    have hsh_top (m : Fin 5) :
        eval₂ PowerSeries.C (d_pole m) (shiftPolyBT U (topAt c Q)) =
          eval₂ PowerSeries.C (d_pole m) (shiftPolyBT U (killVarBT top4V Q)) +
          PowerSeries.C c * eval₂ PowerSeries.C (d_pole m) (shiftPolyBT U (pderiv top4V Q)) := by
      have h : shiftPolyBT U (topAt c Q) =
          shiftPolyBT U (killVarBT top4V Q) + C c * shiftPolyBT U (pderiv top4V Q) := by
        unfold topAt shiftPolyBT; simp only [eval₂_add, eval₂_mul, eval₂_C]
      rw [h, eval₂_add, eval₂_mul, eval₂_C]
    rw [hsh_top i, hsh_top j]
    linear_combination hcr
  exact ⟨h1, h2, h3⟩

/-! ### 3. Exact `polePath` Cross-Identities (`r = 2`, `r ≥ 3`, & Uniform `P₁` Specialization) -/

/-- The `r = 2` shifted upper-face velocity along `polePath Q (xShift0 Q x 0) η`. -/
def tildeTauSing (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (Dr : MvPolynomial (Vertex 4) K) (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) : K :=
  tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i v -
    if Cube.weight v = 3 then
      eval (lowEta η (missCoord (Fin.insertNth i true v))) Dr /
        (eval (midTriple x) (allDegAlpha Q) *
          (eval (midTriple x) (allDegAlpha Q) * η bot5V +
            poleCSing Q x (missCoord (Fin.insertNth i true v)) η))
    else 0

private theorem d_inf_coeff0_coeff1_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (η : Vertex 5 → K) :
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
    let d_inf (i : Fin 5) (v : Vertex 4) : PowerSeries K :=
      infUpSer Q x (etaSer η) i 0 v - PowerSeries.C (U v)
    let d_s1 (i : Fin 5) (v : Vertex 4) : PowerSeries K :=
      genUpSer Q (xShift0 Q x 1) (etaSer η) i 0 v - PowerSeries.C (U v)
    (∀ i v, PowerSeries.coeff 0 (d_inf i v) = 0) ∧
    (∀ i, (fun v ↦ PowerSeries.coeff 1 (d_inf i v)) = tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) ∧
    (∀ i v, PowerSeries.coeff 0 (d_s1 i v) = 0) ∧
    (∀ i v, ∀ n < r, PowerSeries.coeff n (d_s1 i v) = PowerSeries.coeff n (d_inf i v)) ∧
    (∀ (c : K) (i j : Fin 5),
      eval₂ PowerSeries.C (d_s1 i) (shiftPolyBT U (topAt c Q)) *
        eval₂ PowerSeries.C (d_s1 j) (shiftPolyBT U (pderiv top4V Q)) =
      eval₂ PowerSeries.C (d_s1 j) (shiftPolyBT U (topAt c Q)) *
        eval₂ PowerSeries.C (d_s1 i) (shiftPolyBT U (pderiv top4V Q))) := by
  classical
  intro U r d_inf d_s1
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
  have hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) = 0 :=
    fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCQ hn (midTriple x)
  have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
  have hY_eq : oneStepProfY Q x 0 = U := by
    have hx' : ![x 0, x 1, x 2, x 3] = x := by funext l; fin_cases l <;> rfl
    funext v; have hle := Cube.CountingCompletion.weight_le v
    unfold oneStepProfY U layU topProfile; rw [hx']
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext h; simp [hw, h]
  have hAs_ne : eval (xShift0 Q x 1) (allDegA Q) ≠ 0 := by
    rw [eval_allDegA_xShift0 Q hαx 1]; exact mul_ne_zero hαx one_ne_zero
  have hαs_ne : eval (midTriple (xShift0 Q x 1)) (allDegAlpha Q) ≠ 0 := by
    rwa [midTriple_xShift0]
  have hYs : oneStepProfY Q (xShift0 Q x 1) 0 = U := by rw [oneStepProfY_xShift0, hY_eq]
  have hd_s0 (i : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_s1 i v) = 0 := by
    dsimp only [d_s1]
    rw [map_sub, coeff_zero_genUpSer hMA hΔ hαs_ne hAs_ne hu0, hYs, PowerSeries.coeff_zero_C, sub_self]
  have hd_lt (i : Fin 5) (v : Vertex 4) (n : ℕ) (hn : n < r) :
      PowerSeries.coeff n (d_s1 i v) = PowerSeries.coeff n (d_inf i v) := by
    dsimp only [d_s1, d_inf]; rw [map_sub, map_sub]; congr 1
    unfold genUpSer infUpSer
    split_ifs with hlt4 heq4
    · have hne0 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by
        rw [wt_ins_true_pp]; omega
      rw [oneStepBg5_xShift0_eq Q x 1 ⟨Fin.insertNth i true v, hlt4⟩ hne0]
    · exact (coeff_genLowerZ_xShift0_le_r hMA hαx hDr_van one_ne_zero hu0 _).1 n hn
    · rfl
  have hd_inf0 (i : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_inf i v) = 0 := by
    rw [← hd_lt i v 0 (by omega)]; exact hd_s0 i v
  have hth_s1 (m : Fin 5) :
      theta1 Q (xShift0 Q x 1) η m =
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
        conv_lhs => rw [hxs]; exact eval_allDegA_xShift0 Q hαx t₀
      have hdeg : (pderiv v Q).degreeOf bot4V ≤ 1 :=
        (pderiv_degreeOf_le_bt v bot4V Q).trans (hMA bot4V)
      have h1 := eval_update_of_degreeOf_le_one hdeg (poleW0 Q x) (poleW0 Q x bot4V + t₀)
      have h2 := eval_update_of_degreeOf_le_one hdeg (poleW0 Q x) (poleW0 Q x bot4V)
      rw [update_eq_self] at h2
      have hsp : splitProfX Q x = update (poleW0 Q x) bot4V (poleW0 Q x bot4V + t₀) := by
        conv_lhs => rw [hxs]; exact splitProfX_xShift0 Q x t₀
      have hp0 := eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx v
      have hsp_val : eval (splitProfX Q x) (pderiv v Q) =
          t₀ * eval (poleW0 Q x) (pderiv bot4V (pderiv v Q)) := by
        rw [hsp, h1]; linear_combination -h2 + hp0
      rw [hsp_val, hAx_eq]; field_simp [hαx, ht₀]
    rw [theta1_xShift0 hMA hΔ hαx one_ne_zero η m]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v = top4V
    · simp [hv]
    · rw [if_neg hv, if_neg hv, eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx v,
        neg_zero, zero_div, mul_zero, add_zero, hL0_eq v]
  have hd_s1_c1 (i : Fin 5) :
      (fun v ↦ PowerSeries.coeff 1 (d_s1 i v)) = tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i := by
    funext v; dsimp only [d_s1]; rw [coeff_one_genUpSer_sub]
    unfold PoleJetGood.mt
    have hle := Cube.CountingCompletion.weight_le v
    by_cases hv2 : Cube.weight v ≤ 2
    · have hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
        rw [wt_ins_true_pp]; omega
      have hv_top : v ≠ PoleJetGood.top4 := by
        rw [top4_eq_top4V_pp]; intro h; subst h
        have : Cube.weight (top4V : Vertex 4) = 4 := by decide
        omega
      rw [ite_eq_right hv_top, ite_eq_right (show Cube.weight v ≠ 3 by omega), up_eq_ins_true_pp]
      unfold tauUp; rw [ite_eq_left hlt4]
    · by_cases hv3 : Cube.weight v = 3
      · rw [← lagW3_lagW3Idx_pp v hv3]
        have hv_top : lagW3 (lagW3Idx v) ≠ PoleJetGood.top4 := by
          rw [top4_eq_top4V_pp]; exact lagW3_ne_top4V_pp _
        rw [ite_eq_right hv_top, ite_eq_left (wt_lagW3_pp _), lagIdx_lagW3_pp]
        dsimp only
        rw [hth_s1, tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hαx hAx η i]
      · rw [eq_top4V_of_wt4_pp v (by omega), ite_eq_left top4_eq_top4V_pp.symm, tauUp_top]
  have hd_inf1 (i : Fin 5) :
      (fun v ↦ PowerSeries.coeff 1 (d_inf i v)) = tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i := by
    funext v; rw [← hd_lt i v 1 (by omega)]; exact congrFun (hd_s1_c1 i) v
  have hcr_s1 (c : K) (i j : Fin 5) :
      eval₂ PowerSeries.C (d_s1 i) (shiftPolyBT U (topAt c Q)) *
        eval₂ PowerSeries.C (d_s1 j) (shiftPolyBT U (pderiv top4V Q)) =
      eval₂ PowerSeries.C (d_s1 j) (shiftPolyBT U (topAt c Q)) *
        eval₂ PowerSeries.C (d_s1 i) (shiftPolyBT U (pderiv top4V Q)) := by
    have hcr := allDeg_oneStep_general_series_cross_eq hMA hCQ.consistent hAs_ne (etaSer η) hu0 i j 0
    unfold genUpBSer genUpASer at hcr
    have hdU (m : Fin 5) : genUpSer Q (xShift0 Q x 1) (etaSer η) m 0 =
        fun v ↦ PowerSeries.C (U v) + d_s1 m v := by funext v; simp [d_s1]
    have htop_s (m : Fin 5) : genUpSer Q (xShift0 Q x 1) (etaSer η) m 0 top4V = 0 := by
      unfold genUpSer
      have hw : Cube.weight (Fin.insertNth m true top4V : Vertex 5) = 5 := by revert m; decide
      rw [dite_eq_right (by omega), ite_eq_right (by omega), map_zero]
    have hB (m : Fin 5) : eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x 1) (etaSer η) m 0) Q =
        eval₂ PowerSeries.C (d_s1 m) (shiftPolyBT U (killVarBT top4V Q)) := by
      have h1 : eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x 1) (etaSer η) m 0) (killVarBT top4V Q) =
          eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x 1) (etaSer η) m 0) Q := by
        rw [eval₂_killVarBT]; congr 1; funext v
        by_cases hv : v = top4V
        · subst hv; rw [update_self, htop_s]
        · rw [update_of_ne hv]
      rw [← h1, ← eval₂_PS_eq_shiftPolyBT, ← hdU]
    have hA (m : Fin 5) :
        eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x 1) (etaSer η) m 0) (pderiv top4V Q) =
        eval₂ PowerSeries.C (d_s1 m) (shiftPolyBT U (pderiv top4V Q)) := by
      rw [← eval₂_PS_eq_shiftPolyBT, ← hdU]
    rw [hB i, hB j, hA i, hA j] at hcr
    have hsh_top (m : Fin 5) :
        eval₂ PowerSeries.C (d_s1 m) (shiftPolyBT U (topAt c Q)) =
          eval₂ PowerSeries.C (d_s1 m) (shiftPolyBT U (killVarBT top4V Q)) +
          PowerSeries.C c * eval₂ PowerSeries.C (d_s1 m) (shiftPolyBT U (pderiv top4V Q)) := by
      have h : shiftPolyBT U (topAt c Q) =
          shiftPolyBT U (killVarBT top4V Q) + C c * shiftPolyBT U (pderiv top4V Q) := by
        unfold topAt shiftPolyBT; simp only [eval₂_add, eval₂_mul, eval₂_C]
      rw [h, eval₂_add, eval₂_mul, eval₂_C]
    rw [hsh_top i, hsh_top j]; linear_combination hcr
  exact ⟨hd_inf0, hd_inf1, hd_s0, hd_lt, hcr_s1⟩

/-- **Theorem 1 (`r = 2`, Eq. (1.6)):** Exact rational cross-identity along `polePath` when
`globalMinOrderBT hCQ = 2`. -/
theorem polePath_cross_r2_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hr_eq : globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1 = 2)
    {a k : ℕ}
    (ha_lt : ∀ m < a, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0)
    (c : K)
    (hk_lt : ∀ m < k, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (topAt c Q)) = 0)
    (i j : Fin 5) (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x m η ≠ 0) :
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    let L := homogPartBT a (shiftPolyBT U (pderiv top4V Q))
    let H := homogPartBT k (shiftPolyBT U (topAt c Q))
    let Dr := homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    eval (tildeTauSing Q x Dr η i) H * eval (tildeTauSing Q x Dr η j) L =
      eval (tildeTauSing Q x Dr η j) H * eval (tildeTauSing Q x Dr η i) L := by
  classical
  intro U L H Dr
  obtain ⟨hp_lt, hp_r, hp_cr⟩ :=
    coeff_poleUpSer_sub_infUpSer_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx η hN
  obtain ⟨hinf0, hinf1, _, _, _⟩ :=
    d_inf_coeff0_coeff1_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx η
  set x_pole := xShift0 Q x 0
  let d_pole (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
    poleUpSer (polePath Q x_pole η) (poleQA Q x_pole η) (poleQB Q x_pole η) m v - PowerSeries.C (U v)
  have hd0 (m : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_pole m v) = 0 := by
    have h0 := hp_lt m v 0 (by omega)
    rw [h0]; exact hinf0 m v
  have hd1 (m : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_pole m v)) = tildeTauSing Q x Dr η m := by
    funext v
    have h1 := hp_r m v
    simp only [hr_eq, show (2 : ℕ) - 1 = 1 from rfl] at h1
    have hi1 := congrFun (hinf1 m) v
    unfold tildeTauSing
    dsimp only [d_pole, Dr] at h1 ⊢
    by_cases hw3 : Cube.weight v = 3
    · rw [ite_eq_left hw3] at h1 ⊢; linear_combination h1 + hi1
    · rw [ite_eq_right hw3] at h1 ⊢; linear_combination h1 + hi1
  have hprod (i₁ i₂ : Fin 5) :
      PowerSeries.coeff (k + a)
        (eval₂ PowerSeries.C (d_pole i₁) (shiftPolyBT U (topAt c Q)) *
          eval₂ PowerSeries.C (d_pole i₂) (shiftPolyBT U (pderiv top4V Q))) =
      eval (tildeTauSing Q x Dr η i₁) H * eval (tildeTauSing Q x Dr η i₂) L := by
    obtain ⟨hH_lt, hH_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd0 i₁)
    obtain ⟨hL_lt, hL_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd0 i₂)
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, a)]
    · rw [hH_k, hL_a, hd1 i₁, hd1 i₂]
    · rintro ⟨p₁, p₂⟩ hp hne
      have hsum : p₁ + p₂ = k + a := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p₁ < k
      · rw [hH_lt p₁ hp1, zero_mul]
      · have hp2 : p₂ < a := by by_contra hge; apply hne; exact Prod.ext (by omega) (by omega)
        rw [hL_lt p₂ hp2, mul_zero]
    · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)
  have hc' := congrArg (PowerSeries.coeff (k + a)) (hp_cr c i j)
  rw [hprod i j, hprod j i] at hc'
  exact hc'

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (`r ≥ 3`, Eq. (1.7)):** Exact partial-fraction cross-identity along `polePath` when
`3 ≤ globalMinOrderBT hCQ`. -/
theorem polePath_cross_r_ge3_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hr3 : 3 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
    {a k : ℕ} (ha1 : 1 ≤ a) (hk1 : 1 ≤ k)
    (ha_lt : ∀ m < a, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0)
    (c : K)
    (hk_lt : ∀ m < k, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (topAt c Q)) = 0)
    (i j : Fin 5) (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x m η ≠ 0) :
    let b := layB (x 0) (x 1) (x 2) (x 3)
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    let L := homogPartBT a (shiftPolyBT U (pderiv top4V Q))
    let H := homogPartBT k (shiftPolyBT U (topAt c Q))
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    ∑ q : Fin 4,
      (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η j) H * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
      eval (lowEta η (i.succAbove q)) Dr /
      (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x (i.succAbove q) η) =
    ∑ q : Fin 4,
      (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η i) H * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
      eval (lowEta η (j.succAbove q)) Dr /
      (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x (j.succAbove q) η) := by
  classical
  intro b U L H r Dr
  obtain ⟨hp_lt, hp_r, hp_cr⟩ :=
    coeff_poleUpSer_sub_infUpSer_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx η hN
  obtain ⟨hinf0, hinf1, hs0, hs_lt, hs_cr⟩ :=
    d_inf_coeff0_coeff1_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx η
  set x_pole := xShift0 Q x 0
  let d_pole (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
    poleUpSer (polePath Q x_pole η) (poleQA Q x_pole η) (poleQB Q x_pole η) m v - PowerSeries.C (U v)
  let d_inf (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
    infUpSer Q x (etaSer η) m 0 v - PowerSeries.C (U v)
  let d_s1 (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
    genUpSer Q (xShift0 Q x 1) (etaSer η) m 0 v - PowerSeries.C (U v)
  have hr'2 : 2 ≤ r - 1 := by omega
  have hr2 : 2 ≤ r := by omega
  have hd0 (m : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_pole m v) = 0 := by
    rw [hp_lt m v 0 (by omega)]; exact hinf0 m v
  have hd1 (m : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_pole m v)) = tauUp Q b η m := by
    funext v; rw [hp_lt m v 1 (by omega)]; exact congrFun (hinf1 m) v
  -- Step 1: `d_inf` and `d_s1` agree at order `k + a + (r - 1) - 1`, so `d_inf` satisfies cross at that order!
  have hinf_eq_s1 (i₁ i₂ : Fin 5) :
      PowerSeries.coeff (k + a + (r - 1) - 1)
        (eval₂ PowerSeries.C (d_s1 i₁) (shiftPolyBT U (topAt c Q)) *
          eval₂ PowerSeries.C (d_s1 i₂) (shiftPolyBT U (pderiv top4V Q))) =
      PowerSeries.coeff (k + a + (r - 1) - 1)
        (eval₂ PowerSeries.C (d_inf i₁) (shiftPolyBT U (topAt c Q)) *
          eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V Q))) := by
    obtain ⟨hH_eq, _⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (topAt c Q)) hk1 hr2 hk_lt
      (hs0 i₁) (hinf0 i₁) (hs_lt i₁)
    obtain ⟨hL_eq, _⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (pderiv top4V Q)) ha1 hr2 ha_lt
      (hs0 i₂) (hinf0 i₂) (hs_lt i₂)
    obtain ⟨hHs_low, _⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hs0 i₁)
    obtain ⟨hHi_low, _⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hinf0 i₁)
    obtain ⟨hLs_low, _⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hs0 i₂)
    obtain ⟨hLi_low, _⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hinf0 i₂)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hsum : p.1 + p.2 = k + a + (r - 1) - 1 := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 < k
    · rw [hHs_low p.1 hp1, hHi_low p.1 hp1, zero_mul, zero_mul]
    · by_cases hp2 : p.2 < a
      · rw [hLs_low p.2 hp2, hLi_low p.2 hp2, mul_zero, mul_zero]
      · rw [hH_eq p.1 (by omega), hL_eq p.2 (by omega)]
  have hinf_cr :
      PowerSeries.coeff (k + a + (r - 1) - 1)
        (eval₂ PowerSeries.C (d_inf i) (shiftPolyBT U (topAt c Q)) *
          eval₂ PowerSeries.C (d_inf j) (shiftPolyBT U (pderiv top4V Q))) =
      PowerSeries.coeff (k + a + (r - 1) - 1)
        (eval₂ PowerSeries.C (d_inf j) (shiftPolyBT U (topAt c Q)) *
          eval₂ PowerSeries.C (d_inf i) (shiftPolyBT U (pderiv top4V Q))) := by
    rw [← hinf_eq_s1 i j, ← hinf_eq_s1 j i]
    exact congrArg (PowerSeries.coeff (k + a + (r - 1) - 1)) (hs_cr c i j)
  -- Step 2: Compute `d_pole - d_inf` at order `k + a + (r - 1) - 1` via `coeff_eval₂_PS_diff_minOrder`:
  let SF (F : MvPolynomial (Vertex 4) K) (m : Fin 5) : K :=
    ∑ q : Fin 4, eval (tauUp Q b η m) (pderiv (lagW3 q) F) *
      eval (lowEta η (m.succAbove q)) Dr /
      (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x (m.succAbove q) η)
  have hsum_w3 (m : Fin 5) (F : MvPolynomial (Vertex 4) K) :
      (∑ v : Vertex 4, eval (tauUp Q b η m) (pderiv v F) *
        (PowerSeries.coeff (r - 1) (d_pole m v) - PowerSeries.coeff (r - 1) (d_inf m v))) =
      -(eval (midTriple x) (allDegAlpha Q))⁻¹ * SF F m := by
    have hfilt :
        (∑ v : Vertex 4, eval (tauUp Q b η m) (pderiv v F) *
          (PowerSeries.coeff (r - 1) (d_pole m v) - PowerSeries.coeff (r - 1) (d_inf m v))) =
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
          eval (tauUp Q b η m) (pderiv v F) *
            (-(eval (lowEta η (missCoord (Fin.insertNth m true v))) Dr /
              (eval (midTriple x) (allDegAlpha Q) *
                (eval (midTriple x) (allDegAlpha Q) * η bot5V +
                  poleCSing Q x (missCoord (Fin.insertNth m true v)) η)))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hp_r m v]; split_ifs <;> simp [Dr, r]
    rw [hfilt]
    have hset : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) =
        Finset.image lagW3 Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      revert v; decide
    rw [hset, Finset.sum_image (fun a' _ b' _ hab ↦ by revert a' b' hab; decide)]
    dsimp only [SF]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [missCoord_ins_lagW3_pp m q]
    field_simp [hαx, hN (m.succAbove q)]
  have hprod_diff (i₁ i₂ : Fin 5) :
      PowerSeries.coeff (k + a + (r - 1) - 1)
        (eval₂ PowerSeries.C (d_pole i₁) (shiftPolyBT U (topAt c Q)) *
          eval₂ PowerSeries.C (d_pole i₂) (shiftPolyBT U (pderiv top4V Q))) -
      PowerSeries.coeff (k + a + (r - 1) - 1)
        (eval₂ PowerSeries.C (d_inf i₁) (shiftPolyBT U (topAt c Q)) *
          eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V Q))) =
      -(eval (midTriple x) (allDegAlpha Q))⁻¹ *
        (SF H i₁ * eval (tauUp Q b η i₂) L + eval (tauUp Q b η i₁) H * SF L i₂) := by
    obtain ⟨hH_lt, hH_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (topAt c Q)) hk1 hr'2 hk_lt
      (hd0 i₁) (hinf0 i₁) (hp_lt i₁)
    obtain ⟨hL_lt, hL_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (pderiv top4V Q)) ha1 hr'2 ha_lt
      (hd0 i₂) (hinf0 i₂) (hp_lt i₂)
    obtain ⟨hHp_low, hHp_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd0 i₁)
    obtain ⟨hHi_low, hHi_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hinf0 i₁)
    obtain ⟨hLp_low, hLp_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd0 i₂)
    obtain ⟨hLi_low, hLi_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hinf0 i₂)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
    have hpair_mem1 : (k + (r - 1) - 1, a) ∈ Finset.antidiagonal (k + a + (r - 1) - 1) :=
      Finset.mem_antidiagonal.mpr (by omega)
    have hpair_mem2 : (k, a + (r - 1) - 1) ∈ Finset.antidiagonal (k + a + (r - 1) - 1) :=
      Finset.mem_antidiagonal.mpr (by omega)
    have hpair_ne : (k + (r - 1) - 1, a) ≠ (k, a + (r - 1) - 1) := fun h ↦ by
      have := congrArg Prod.fst h; dsimp only at this; omega
    have hsub_pair : ({(k + (r - 1) - 1, a), (k, a + (r - 1) - 1)} : Finset (ℕ × ℕ)) ⊆
        Finset.antidiagonal (k + a + (r - 1) - 1) := by
      intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hpair_mem1
      · rw [Finset.mem_singleton.mp hp]; exact hpair_mem2
    rw [← Finset.sum_sdiff hsub_pair]
    have hsdiff0 : ∑ p ∈ Finset.antidiagonal (k + a + (r - 1) - 1) \ {(k + (r - 1) - 1, a), (k, a + (r - 1) - 1)},
        (PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_pole i₁) (shiftPolyBT U (topAt c Q))) *
            PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_pole i₂) (shiftPolyBT U (pderiv top4V Q))) -
          PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_inf i₁) (shiftPolyBT U (topAt c Q))) *
            PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V Q)))) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rcases p with ⟨p₁, p₂⟩; dsimp only at hp ⊢
      by_cases hp1 : p₁ < k
      · rw [hHp_low p₁ hp1, hHi_low p₁ hp1, zero_mul, zero_mul, sub_self]
      · by_cases hp2 : p₂ < a
        · rw [hLp_low p₂ hp2, hLi_low p₂ hp2, mul_zero, mul_zero, sub_self]
        · have hp1_lt : p₁ < k + (r - 1) - 1 := by
            by_contra hge
            exact hp.2.1 (Prod.ext (by omega) (by omega))
          have hp2_lt : p₂ < a + (r - 1) - 1 := by
            by_contra hge
            exact hp.2.2 (Prod.ext (by omega) (by omega))
          rw [hH_lt p₁ hp1_lt, hL_lt p₂ hp2_lt, sub_self]
    rw [hsdiff0, zero_add, Finset.sum_pair hpair_ne]
    rw [hLp_a, hLi_a, hHp_k, hHi_k, hd1 i₁, hd1 i₂, hinf1 i₁, hinf1 i₂,
      ← sub_mul, ← mul_sub, hH_top_d, hL_top_d, hinf1 i₁, hinf1 i₂,
      hsum_w3 i₁ H, hsum_w3 i₂ L]
    ring
  have hp_cr_c := congrArg (PowerSeries.coeff (k + a + (r - 1) - 1)) (hp_cr c i j)
  have hd_ij := hprod_diff i j
  have hd_ji := hprod_diff j i
  have hmul0 : -(eval (midTriple x) (allDegAlpha Q))⁻¹ *
      ((SF H i * eval (tauUp Q b η j) L + eval (tauUp Q b η i) H * SF L j) -
        (SF H j * eval (tauUp Q b η i) L + eval (tauUp Q b η j) H * SF L i)) = 0 := by
    linear_combination hd_ji - hd_ij + hp_cr_c - hinf_cr
  have heq_S : SF H i * eval (tauUp Q b η j) L - SF L i * eval (tauUp Q b η j) H =
      SF H j * eval (tauUp Q b η i) L - SF L j * eval (tauUp Q b η i) H := by
    have h0 := (mul_eq_zero.mp hmul0).resolve_left (neg_ne_zero.mpr (inv_ne_zero hαx))
    linear_combination h0
  dsimp only [SF] at heq_S
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib] at heq_S
  have hcongr (i₁ i₂ : Fin 5) :
      ∑ q : Fin 4,
        (eval (tauUp Q b η i₁) (pderiv (lagW3 q) H) * eval (lowEta η (i₁.succAbove q)) Dr /
            (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x (i₁.succAbove q) η) *
          eval (tauUp Q b η i₂) L -
        eval (tauUp Q b η i₁) (pderiv (lagW3 q) L) * eval (lowEta η (i₁.succAbove q)) Dr /
            (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x (i₁.succAbove q) η) *
          eval (tauUp Q b η i₂) H) =
      ∑ q : Fin 4,
        (eval (tauUp Q b η i₂) L * eval (tauUp Q b η i₁) (pderiv (lagW3 q) H) -
          eval (tauUp Q b η i₂) H * eval (tauUp Q b η i₁) (pderiv (lagW3 q) L)) *
        eval (lowEta η (i₁.succAbove q)) Dr /
        (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x (i₁.succAbove q) η) :=
    Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hcongr i j, hcongr j i] at heq_S
  exact heq_S

/-- Multiaffine numerator clearing for `eval (tildeTauSing ... (update η bot5V t)) F` as a
1-variable polynomial in `t`, whose `t^4` coefficient is `α^4 * eval (tauUp ... η i) F`. -/
private theorem exists_cleared_poly_tildeTau_pp {F : MvPolynomial (Vertex 4) K}
    (hF_ma : IsMultiAffine F) (α : K) (τ : Vertex 4 → K) (δ C0 : Fin 4 → K) :
    ∃ p : Polynomial K,
      p.coeff 4 = α ^ 4 * eval τ F ∧
      ∀ t : K, (∀ q : Fin 4, α * t + C0 q ≠ 0) →
        p.eval t = (∏ q : Fin 4, (α * t + C0 q)) *
          eval (fun v ↦ τ v - if Cube.weight v = 3 then δ (lagW3Idx v) / (α * t + C0 (lagW3Idx v)) else 0) F := by
  classical
  let lin (q : Fin 4) : Polynomial K := Polynomial.C α * Polynomial.X + Polynomial.C (C0 q)
  let fac (d : Vertex 4 →₀ ℕ) (q : Fin 4) : Polynomial K :=
    if lagW3 q ∈ d.support then
      Polynomial.C (τ (lagW3 q)) * lin q - Polynomial.C (δ q)
    else lin q
  let numMon (d : Vertex 4 →₀ ℕ) : Polynomial K :=
    Polynomial.C (F.coeff d *
      (∏ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), τ v ^ d v)) *
      ∏ q : Fin 4, fac d q
  refine ⟨∑ d ∈ F.support, numMon d, ?_, ?_⟩
  · -- Compute `coeff 4`:
    rw [Polynomial.finsetSum_coeff]
    conv_rhs => rw [F.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    dsimp only [numMon]; rw [Polynomial.coeff_C_mul]
    have hfac_deg (q : Fin 4) : (fac d q).natDegree ≤ 1 := by
      dsimp only [fac, lin]
      split_ifs
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have hfac_c1 (q : Fin 4) : (fac d q).coeff 1 =
        α * (if lagW3 q ∈ d.support then τ (lagW3 q) else 1) := by
      dsimp only [fac, lin]
      split_ifs
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; ring
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    have hprod_c4 : (∏ q : Fin 4, fac d q).coeff 4 =
        ∏ q : Fin 4, (fac d q).coeff 1 := by
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      have hlin_c (p : Polynomial K) (hp : p.natDegree ≤ 1) :
          p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp [Polynomial.coeff_X, Polynomial.coeff_C]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X, Polynomial.coeff_C]
      rw [hlin_c (fac d 0) (hfac_deg 0), hlin_c (fac d 1) (hfac_deg 1),
        hlin_c (fac d 2) (hfac_deg 2), hlin_c (fac d 3) (hfac_deg 3)]
      set a0 := (fac d 0).coeff 1; set b0 := (fac d 0).coeff 0
      set a1 := (fac d 1).coeff 1; set b1 := (fac d 1).coeff 0
      set a2 := (fac d 2).coeff 1; set b2 := (fac d 2).coeff 0
      set a3 := (fac d 3).coeff 1; set b3 := (fac d 3).coeff 0
      have hexp : (Polynomial.C a0 * Polynomial.X + Polynomial.C b0) *
          (Polynomial.C a1 * Polynomial.X + Polynomial.C b1) *
          (Polynomial.C a2 * Polynomial.X + Polynomial.C b2) *
          (Polynomial.C a3 * Polynomial.X + Polynomial.C b3) =
          Polynomial.C (a0 * a1 * a2 * a3) * Polynomial.X ^ 4 +
          Polynomial.C (a0 * a1 * a2 * b3 + a0 * a1 * b2 * a3 + a0 * b1 * a2 * a3 + b0 * a1 * a2 * a3) * Polynomial.X ^ 3 +
          Polynomial.C (a0 * a1 * b2 * b3 + a0 * b1 * a2 * b3 + a0 * b1 * b2 * a3 + b0 * a1 * a2 * b3 + b0 * a1 * b2 * a3 + b0 * b1 * a2 * a3) * Polynomial.X ^ 2 +
          Polynomial.C (a0 * b1 * b2 * b3 + b0 * a1 * b2 * b3 + b0 * b1 * a2 * b3 + b0 * b1 * b2 * a3) * Polynomial.X +
          Polynomial.C (b0 * b1 * b2 * b3) := by
        simp only [map_mul, map_add]; ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, ↓reduceIte, show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 0 by decide,
        add_zero]
    rw [hprod_c4]; simp_rw [hfac_c1]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [eval_monomial, Finsupp.prod]
    have hsplit : d.support = d.support.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3) ∪
        d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h3 : Cube.weight v = 3 <;> simp [h3]
    have hdisj : Disjoint (d.support.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3))
        (d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    conv_rhs => rw [hsplit, Finset.prod_union hdisj]
    have hw3_prod : (∏ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), τ v ^ d v) =
        ∏ q : Fin 4, if lagW3 q ∈ d.support then τ (lagW3 q) else 1 := by
      rw [← Finset.prod_filter]
      have him : d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) =
          (Finset.univ.filter (fun q : Fin 4 ↦ lagW3 q ∈ d.support)).image lagW3 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, h3⟩; exact ⟨lagW3Idx v, by rwa [lagW3_lagW3Idx_pp v h3], lagW3_lagW3Idx_pp v h3⟩
        · rintro ⟨q, hq, rfl⟩; exact ⟨hq, wt_lagW3_pp q⟩
      rw [him, Finset.prod_image (fun a' _ b' _ hab ↦ lagW3_inj_pp hab)]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqm : lagW3 q ∈ d.support := (Finset.mem_filter.mp hq).2
      have hd1 : d (lagW3 q) = 1 := by
        have hle := (monomial_le_degreeOf (lagW3 q) hd).trans (hF_ma (lagW3 q))
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqm); omega
      rw [hd1, pow_one]
    rw [hw3_prod]; ring
  · -- Evaluate at `t`:
    intro t ht
    rw [Polynomial.eval_finsetSum]
    conv_rhs => rw [F.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    dsimp only [numMon]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    set τt : Vertex 4 → K :=
      fun v ↦ τ v - if Cube.weight v = 3 then δ (lagW3Idx v) / (α * t + C0 (lagW3Idx v)) else 0
    have hfac_ev (q : Fin 4) : (fac d q).eval t =
        (α * t + C0 q) * (if lagW3 q ∈ d.support then τt (lagW3 q) else 1) := by
      dsimp only [fac, lin, τt]
      by_cases hq : lagW3 q ∈ d.support
      · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left (wt_lagW3_pp q), lagW3Idx_lagW3_pp]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        have hqt := ht q; field_simp [hqt]
      · rw [ite_eq_right hq, ite_eq_right hq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
    simp_rw [hfac_ev]; rw [Finset.prod_mul_distrib]
    rw [eval_monomial, Finsupp.prod]
    have hsplit : d.support = d.support.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3) ∪
        d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h3 : Cube.weight v = 3 <;> simp [h3]
    have hdisj : Disjoint (d.support.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3))
        (d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    conv_rhs => rw [hsplit, Finset.prod_union hdisj]
    have hne3 : (∏ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), τt v ^ d v) =
        ∏ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), τ v ^ d v := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have h3 : Cube.weight v ≠ 3 := (Finset.mem_filter.mp hv).2
      simp [τt, h3]
    have hw3_prod : (∏ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), τt v ^ d v) =
        ∏ q : Fin 4, if lagW3 q ∈ d.support then τt (lagW3 q) else 1 := by
      rw [← Finset.prod_filter]
      have him : d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) =
          (Finset.univ.filter (fun q : Fin 4 ↦ lagW3 q ∈ d.support)).image lagW3 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, h3⟩; exact ⟨lagW3Idx v, by rwa [lagW3_lagW3Idx_pp v h3], lagW3_lagW3Idx_pp v h3⟩
        · rintro ⟨q, hq, rfl⟩; exact ⟨hq, wt_lagW3_pp q⟩
      rw [him, Finset.prod_image (fun a' _ b' _ hab ↦ lagW3_inj_pp hab)]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqm : lagW3 q ∈ d.support := (Finset.mem_filter.mp hq).2
      have hd1 : d (lagW3 q) = 1 := by
        have hle := (monomial_le_degreeOf (lagW3 q) hd).trans (hF_ma (lagW3 q))
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqm); omega
      rw [hd1, pow_one]
    rw [hne3, hw3_prod]; ring

/-- Polynomial lift of `tauUp Q (layB ...) · i` into `Vertex 4 → MvPolynomial (Vertex 5) K`. -/
private def tauUpLayBPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (i : Fin 5)
    (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
  if h : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 then
    X (Fin.insertNth i true v)
  else if Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 then
    ∑ w : Vertex 4, if w = top4V then 0 else
      C (-eval (splitProfX Q x) (pderiv w Q) / eval x (allDegA Q)) *
        X (Fin.insertNth (missCoord (Fin.insertNth i true v)) false w)
  else 0

private theorem eval_tauUpLayBPoly {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    (i : Fin 5) (η : Vertex 5 → K) (v : Vertex 4) :
    eval η (tauUpLayBPoly Q x i v) = tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i v := by
  unfold tauUpLayBPoly
  have hle := Cube.CountingCompletion.weight_le v
  have hwt := wt_ins_true_pp i v
  by_cases hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4
  · rw [dite_eq_left hlt4]; unfold tauUp; rw [ite_eq_left hlt4]; simp
  · rw [dite_eq_right hlt4]
    by_cases heq4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4
    · rw [ite_eq_left heq4]
      have hv3 : Cube.weight v = 3 := by omega
      rw [← lagW3_lagW3Idx_pp v hv3, missCoord_ins_lagW3_pp,
        tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hαx hAx η i]
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hwt' : w = top4V <;> simp [hwt']
    · rw [ite_eq_right heq4]
      rw [eq_top4V_of_wt4_pp v (by omega), tauUp_top, map_zero]

private theorem eval_eval₂_tauUpLayBPoly {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    (i : Fin 5) (F : MvPolynomial (Vertex 4) K) (η : Vertex 5 → K) :
    eval η (eval₂ C (tauUpLayBPoly Q x i) F) =
      eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih,
      eval_tauUpLayBPoly hMA hΔ hαx hAx i η v]

private theorem eval_eval₂_lowEtaPoly (Dr : MvPolynomial (Vertex 4) K) (m : Fin 5) (η : Vertex 5 → K) :
    eval η (eval₂ C (fun v : Vertex 4 ↦ if v = top4V then 0 else X (Fin.insertNth m false v)) Dr) =
      eval (lowEta η m) Dr := by
  induction Dr using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]
    congr 1; unfold lowEta; by_cases hv : v = top4V <;> simp [hv]

set_option maxHeartbeats 1200000 in
/-- **Uniform `P₁`-`polePath` Rational Identity (Eq. (1.8), ALL `r ≥ 2`, ALL `(η, t)`):**
Whenever `H = C ρ * linFormV v * L` (with `ρ ≠ 0`, `L ≠ 0`, `v top4V = 0`) OR `L = C ρ * linFormV v * H`
(with `ρ ≠ 0`, `H ≠ 0`, `v top4V = 0`) on surjective faces `i, j : Fin 5` with `v · τ_i = v · τ_j`,
for **every** `η : Vertex 5 → K` and **every** `t : K` with `∀ m : Fin 5, α * t + poleCSing Q x m η ≠ 0`:
`∑ q : Fin 4, v (lagW3 q) * Dr(i.succAbove q) / (α * t + poleCSing Q x (i.succAbove q) η) = (i ↔ j)`. -/
theorem polePath_p1_sum_eq_of_sing [CharZero K] [IsAlgClosed K]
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
    {i j : Fin 5}
    (hsurj_i : ∀ w : Vertex 4 → K, w top4V = 0 → ∃ η : Vertex 5 → K,
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i = w)
    (hsurj_j : ∀ w : Vertex 4 → K, w top4V = 0 → ∃ η : Vertex 5 → K,
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j = w)
    {ρ : K} (hρ : ρ ≠ 0) {v : Vertex 4 → K} (hv_top : v top4V = 0)
    (hvinv : ∀ η : Vertex 5 → K,
      ∑ w : Vertex 4, v w * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i w =
        ∑ w : Vertex 4, v w * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j w)
    (hHL :
      (homogPartBT k (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (topAt c Q)) =
          C ρ * linFormV v * homogPartBT a (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) ∧
        homogPartBT a (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) ≠ 0) ∨
      (homogPartBT a (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) =
          C ρ * linFormV v * homogPartBT k (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (topAt c Q)) ∧
        homogPartBT k (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (topAt c Q)) ≠ 0))
    (η : Vertex 5 → K) (t : K)
    (ht : ∀ m : Fin 5, eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x m η ≠ 0) :
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    ∑ q : Fin 4,
      v (lagW3 q) * eval (lowEta η (i.succAbove q)) Dr /
        (eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x (i.succAbove q) η) =
    ∑ q : Fin 4,
      v (lagW3 q) * eval (lowEta η (j.succAbove q)) Dr /
        (eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x (j.succAbove q) η) := by
  classical
  intro r Dr
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V Q))
  set H := homogPartBT k (shiftPolyBT U (topAt c Q))
  set α := eval (midTriple x) (allDegAlpha Q)
  have hL_ma : IsMultiAffine L := fun w ↦
    (degreeOf_homogPartBT_le a w _).trans
      ((degreeOf_shiftPolyBT_le U _ w).trans ((pderiv_degreeOf_le_bt top4V w Q).trans (hMA w)))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a top4V _).trans
      ((degreeOf_shiftPolyBT_le U _ top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  have hH_ma : IsMultiAffine H := fun w ↦
    (degreeOf_homogPartBT_le k w _).trans
      ((degreeOf_shiftPolyBT_le U _ w).trans
        ((degreeOf_add_le w _ _).trans (max_le
          ((degreeOf_killVarBT_le top4V w Q).trans (hMA w))
          ((degreeOf_mul_le w _ _).trans (by
            rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V w Q).trans (hMA w))))))
  have hH_top : H.degreeOf top4V = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans
      ((degreeOf_shiftPolyBT_le U _ top4V).trans ?_))
    unfold topAt
    refine (degreeOf_add_le top4V _ _).trans (max_le (le_of_eq (degreeOf_killVarBT_self top4V Q)) ?_)
    exact (degreeOf_mul_le top4V _ _).trans (by
      rw [degreeOf_C, zero_add, degreeOf_pderiv_self_eq_zero_bt (hMA top4V)])
  -- Build cleared-denominator polynomial `G_eq : MvPolynomial (Vertex 5) K` for Eq. (1.8)!
  let denM (m : Fin 5) : MvPolynomial (Vertex 5) K := C α * X bot5V + poleCSingPoly Q x m
  let DrM (m : Fin 5) : MvPolynomial (Vertex 5) K :=
    eval₂ C (fun w : Vertex 4 ↦ if w = top4V then 0 else X (Fin.insertNth m false w)) Dr
  let G_eq : MvPolynomial (Vertex 5) K :=
    (∑ q : Fin 4, C (v (lagW3 q)) * DrM (i.succAbove q) *
        ∏ m ∈ Finset.univ.erase (i.succAbove q), denM m) -
    (∑ q : Fin 4, C (v (lagW3 q)) * DrM (j.succAbove q) *
        ∏ m ∈ Finset.univ.erase (j.succAbove q), denM m)
  have hdenM_ev (m : Fin 5) (η' : Vertex 5 → K) :
      eval η' (denM m) = α * η' bot5V + poleCSing Q x m η' := by
    simp [denM, eval_poleCSingPoly]
  have hG_eq_eval (η' : Vertex 5 → K)
      (hN' : ∀ m : Fin 5, α * η' bot5V + poleCSing Q x m η' ≠ 0) :
      eval η' G_eq = (∏ m : Fin 5, (α * η' bot5V + poleCSing Q x m η')) *
        ((∑ q : Fin 4, v (lagW3 q) * eval (lowEta η' (i.succAbove q)) Dr /
            (α * η' bot5V + poleCSing Q x (i.succAbove q) η')) -
         (∑ q : Fin 4, v (lagW3 q) * eval (lowEta η' (j.succAbove q)) Dr /
            (α * η' bot5V + poleCSing Q x (j.succAbove q) η'))) := by
    dsimp only [G_eq, DrM]; simp only [map_sub, map_sum, map_mul, eval_C, map_prod, hdenM_ev,
      eval_eval₂_lowEtaPoly]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun q _ ↦ ?_
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i.succAbove q))]
      have hq := hN' (i.succAbove q); field_simp [hq]
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (j.succAbove q))]
      have hq := hN' (j.succAbove q); field_simp [hq]
  -- Pick `F ∈ {L, H}` that is the common nonzero factor:
  have hex_F : ∃ F : MvPolynomial (Vertex 4) K, IsMultiAffine F ∧ F.degreeOf top4V = 0 ∧ F ≠ 0 ∧
      ∀ η' : Vertex 5 → K,
        eval (tauUp Q b η' i) F ≠ 0 → eval (tauUp Q b η' j) F ≠ 0 →
        (∀ m : Fin 5, α * η' bot5V + poleCSing Q x m η' ≠ 0) →
        eval η' G_eq = 0 := by
    -- Helper: prove `eval η' G_eq = 0` at a point `η'` given `eval (tauUp_i) F ≠ 0`, `eval (tauUp_j) F ≠ 0`,
    -- and the pointwise identity for `r = 2` and `r ≥ 3`!
    have hcore (F : MvPolynomial (Vertex 4) K) (hF_ma : IsMultiAffine F) (hF_top : F.degreeOf top4V = 0)
        (hF_ne : F ≠ 0)
        (hr2_pt : ∀ (η' : Vertex 5 → K),
          r = 2 →
          (∀ m : Fin 5, α * η' bot5V + poleCSing Q x m η' ≠ 0) →
          eval (tildeTauSing Q x Dr η' i) F ≠ 0 →
          eval (tildeTauSing Q x Dr η' j) F ≠ 0 →
          eval (tildeTauSing Q x Dr η' i) (linFormV v) = eval (tildeTauSing Q x Dr η' j) (linFormV v))
        (hr3_pt : ∀ (η' : Vertex 5 → K),
          3 ≤ r →
          (∀ m : Fin 5, α * η' bot5V + poleCSing Q x m η' ≠ 0) →
          eval (tauUp Q b η' i) F ≠ 0 →
          eval (tauUp Q b η' j) F ≠ 0 →
          ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η' (i.succAbove q)) Dr /
              (α * η' bot5V + poleCSing Q x (i.succAbove q) η') =
          ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η' (j.succAbove q)) Dr /
              (α * η' bot5V + poleCSing Q x (j.succAbove q) η')) :
        ∀ η' : Vertex 5 → K,
          eval (tauUp Q b η' i) F ≠ 0 → eval (tauUp Q b η' j) F ≠ 0 →
          (∀ m : Fin 5, α * η' bot5V + poleCSing Q x m η' ≠ 0) →
          eval η' G_eq = 0 := by
      intro η' hFi hFj hN'
      rcases (show r = 2 ∨ 3 ≤ r by omega) with hr_eq | hr3
      · -- `r = 2`: vary `s := η' bot5V` via 1-variable polynomial!
        let pG : Polynomial K := eval₂ Polynomial.C
          (fun w : Vertex 5 ↦ if w = bot5V then Polynomial.X else Polynomial.C (η' w)) G_eq
        have hpG_ev (s : K) : pG.eval s = eval (update η' bot5V s) G_eq := by
          dsimp only [pG]
          induction G_eq using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
          | mul_X p w ih =>
            simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
            congr 1; by_cases hw : w = bot5V <;> simp [hw, update]
        obtain ⟨pFi, hpFi_c4, hpFi_ev⟩ := exists_cleared_poly_tildeTau_pp hF_ma α
          (tauUp Q b η' i) (fun q ↦ eval (lowEta η' (i.succAbove q)) Dr / α)
          (fun q ↦ poleCSing Q x (i.succAbove q) η')
        obtain ⟨pFj, hpFj_c4, hpFj_ev⟩ := exists_cleared_poly_tildeTau_pp hF_ma α
          (tauUp Q b η' j) (fun q ↦ eval (lowEta η' (j.succAbove q)) Dr / α)
          (fun q ↦ poleCSing Q x (j.succAbove q) η')
        have hpFi_ne : pFi ≠ 0 := fun h0 ↦ by
          rw [h0, Polynomial.coeff_zero] at hpFi_c4
          exact mul_ne_zero (pow_ne_zero 4 hαx) hFi hpFi_c4.symm
        have hpFj_ne : pFj ≠ 0 := fun h0 ↦ by
          rw [h0, Polynomial.coeff_zero] at hpFj_c4
          exact mul_ne_zero (pow_ne_zero 4 hαx) hFj hpFj_c4.symm
        have hpG_zero : pG = 0 := by
          by_contra hpG_ne
          let bad : Finset K :=
            pG.roots.toFinset ∪ pFi.roots.toFinset ∪ pFj.roots.toFinset ∪
              Finset.univ.image (fun m : Fin 5 ↦ -poleCSing Q x m η' / α)
          obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad
          simp only [bad, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hpG_ne,
            Polynomial.mem_roots hpFi_ne, Polynomial.mem_roots hpFj_ne, Finset.mem_image,
            Finset.mem_univ, true_and, not_or, not_exists] at hs
          have hNs : ∀ m : Fin 5, α * (update η' bot5V s) bot5V + poleCSing Q x m (update η' bot5V s) ≠ 0 := by
            intro m; rw [update_self, poleCSing_update_bot5V]
            intro h0; apply hs.2 m; rw [div_eq_iff hαx]; linear_combination -h0
          have hNs_q (l : Fin 5) (q : Fin 4) : α * s + poleCSing Q x (l.succAbove q) η' ≠ 0 := by
            have := hNs (l.succAbove q); rwa [update_self, poleCSing_update_bot5V] at this
          have htilde_eq (l : Fin 5) : tildeTauSing Q x Dr (update η' bot5V s) l =
              (fun w ↦ tauUp Q b η' l w - if Cube.weight w = 3 then
                (eval (lowEta η' (l.succAbove (lagW3Idx w))) Dr / α) /
                  (α * s + poleCSing Q x (l.succAbove (lagW3Idx w)) η') else 0) := by
            funext w; unfold tildeTauSing
            rw [tauUp_layB_update_bot5V hMA hΔ hαx hAx, update_self]
            by_cases hw3 : Cube.weight w = 3
            · rw [ite_eq_left hw3, ite_eq_left hw3]
              have hm : missCoord (Fin.insertNth l true w) = l.succAbove (lagW3Idx w) := by
                have := missCoord_ins_lagW3_pp l (lagW3Idx w)
                rwa [lagW3_lagW3Idx_pp w hw3] at this
              rw [hm, poleCSing_update_bot5V, eval_lowEta_Dr_update_bot5V hMA]
              have h1 := hNs_q l (lagW3Idx w)
              dsimp only [b, α, Dr, r] at h1 ⊢
              field_simp [hαx, h1]
            · rw [ite_eq_right hw3, ite_eq_right hw3]
          have hFis : eval (tildeTauSing Q x Dr (update η' bot5V s) i) F ≠ 0 := by
            intro h0; apply hs.1.1.2; rw [Polynomial.IsRoot.def, hpFi_ev s (hNs_q i), ← htilde_eq i, h0, mul_zero]
          have hFjs : eval (tildeTauSing Q x Dr (update η' bot5V s) j) F ≠ 0 := by
            intro h0; apply hs.1.2; rw [Polynomial.IsRoot.def, hpFj_ev s (hNs_q j), ← htilde_eq j, h0, mul_zero]
          have hlin := hr2_pt (update η' bot5V s) hr_eq hNs hFis hFjs
          have hlin_exp (l : Fin 5) :
              eval (tildeTauSing Q x Dr (update η' bot5V s) l) (linFormV v) =
                (∑ w : Vertex 4, v w * tauUp Q b (update η' bot5V s) l w) -
                α⁻¹ * ∑ q : Fin 4, v (lagW3 q) * eval (lowEta (update η' bot5V s) (l.succAbove q)) Dr /
                  (α * (update η' bot5V s) bot5V + poleCSing Q x (l.succAbove q) (update η' bot5V s)) := by
            rw [eval_linFormV]
            unfold tildeTauSing
            simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; congr 1
            have hfilt : (∑ w : Vertex 4, v w * if Cube.weight w = 3 then
                eval (lowEta (update η' bot5V s) (missCoord (Fin.insertNth l true w))) Dr /
                  (α * (α * (update η' bot5V s) bot5V +
                    poleCSing Q x (missCoord (Fin.insertNth l true w)) (update η' bot5V s))) else 0) =
                ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3),
                  v w * (eval (lowEta (update η' bot5V s) (missCoord (Fin.insertNth l true w))) Dr /
                    (α * (α * (update η' bot5V s) bot5V +
                      poleCSing Q x (missCoord (Fin.insertNth l true w)) (update η' bot5V s)))) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
            rw [hfilt]
            have hset : Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) =
                Finset.image lagW3 Finset.univ := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              revert w; decide
            rw [hset, Finset.sum_image (fun a' _ b' _ hab ↦ by revert a' b' hab; decide), Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [missCoord_ins_lagW3_pp l q]; have hq := hNs (l.succAbove q); field_simp [hαx, hq]
          rw [hlin_exp i, hlin_exp j, hvinv (update η' bot5V s)] at hlin
          have hsum_eq :
              ∑ q : Fin 4, v (lagW3 q) * eval (lowEta (update η' bot5V s) (i.succAbove q)) Dr /
                (α * (update η' bot5V s) bot5V + poleCSing Q x (i.succAbove q) (update η' bot5V s)) =
              ∑ q : Fin 4, v (lagW3 q) * eval (lowEta (update η' bot5V s) (j.succAbove q)) Dr /
                (α * (update η' bot5V s) bot5V + poleCSing Q x (j.succAbove q) (update η' bot5V s)) := by
            have hmul : α⁻¹ * ((∑ q : Fin 4, v (lagW3 q) * eval (lowEta (update η' bot5V s) (i.succAbove q)) Dr /
                (α * (update η' bot5V s) bot5V + poleCSing Q x (i.succAbove q) (update η' bot5V s))) -
              (∑ q : Fin 4, v (lagW3 q) * eval (lowEta (update η' bot5V s) (j.succAbove q)) Dr /
                (α * (update η' bot5V s) bot5V + poleCSing Q x (j.succAbove q) (update η' bot5V s)))) = 0 := by
              linear_combination -hlin
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hαx))
          apply hs.1.1.1
          rw [Polynomial.IsRoot.def, hpG_ev s, hG_eq_eval (update η' bot5V s) hNs, hsum_eq, sub_self, mul_zero]
        have hev := congrArg (Polynomial.eval (η' bot5V)) hpG_zero
        rw [hpG_ev, update_eq_self, Polynomial.eval_zero] at hev
        exact hev
      · -- `r ≥ 3`: direct!
        rw [hG_eq_eval η' hN', hr3_pt η' hr3 hN' hFi hFj, sub_self, mul_zero]
    rcases hHL with ⟨hHeq, hL_ne⟩ | ⟨hLeq, hH_ne⟩
    · refine ⟨L, hL_ma, hL_top, hL_ne, hcore L hL_ma hL_top hL_ne ?_ ?_⟩
      · intro η' hr_eq hN' hLi hLj
        have hcr := polePath_cross_r2_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx hr_eq ha_lt c hk_lt i j η' hN'
        have hDr_eq : homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) = Dr := by
          dsimp only [Dr]; rw [hr_eq]
        rw [hDr_eq] at hcr
        change eval (tildeTauSing Q x Dr η' i) H * eval (tildeTauSing Q x Dr η' j) L =
          eval (tildeTauSing Q x Dr η' j) H * eval (tildeTauSing Q x Dr η' i) L at hcr
        rw [hHeq] at hcr
        simp only [map_mul, eval_C] at hcr
        have hmul : (ρ * eval (tildeTauSing Q x Dr η' i) L * eval (tildeTauSing Q x Dr η' j) L) *
            (eval (tildeTauSing Q x Dr η' i) (linFormV v) - eval (tildeTauSing Q x Dr η' j) (linFormV v)) = 0 := by
          linear_combination hcr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero hρ hLi) hLj))
      · intro η' hr3 hN' hLi hLj
        have hcr := polePath_cross_r_ge3_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx hr3 ha1 hk1 ha_lt c hk_lt i j η' hN'
        have hpdH (q : Fin 4) : pderiv (lagW3 q) H =
            C ρ * (C (v (lagW3 q)) * L + linFormV v * pderiv (lagW3 q) L) := by
          rw [hHeq, pderiv_mul, pderiv_mul, pderiv_C, zero_mul, zero_add]
          have hpdv : pderiv (lagW3 q) (linFormV v) = C (v (lagW3 q)) := by
            unfold linFormV; rw [map_sum, Finset.sum_eq_single (lagW3 q)]
            · simp [pderiv_mul, pderiv_C, pderiv_X]
            · intro w _ hne; simp [pderiv_mul, pderiv_C, pderiv_X, Pi.single_eq_of_ne hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hpdv]; ring
        have hterm (i₁ i₂ : Fin 5) (hinv_12 : eval (tauUp Q b η' i₁) (linFormV v) = eval (tauUp Q b η' i₂) (linFormV v))
            (q : Fin 4) :
            eval (tauUp Q b η' i₂) L * eval (tauUp Q b η' i₁) (pderiv (lagW3 q) H) -
              eval (tauUp Q b η' i₂) H * eval (tauUp Q b η' i₁) (pderiv (lagW3 q) L) =
            ρ * eval (tauUp Q b η' i₁) L * eval (tauUp Q b η' i₂) L * v (lagW3 q) := by
          rw [hpdH q, hHeq]
          simp only [map_mul, map_add, eval_C]
          rw [hinv_12]; ring
        have hinv_ij : eval (tauUp Q b η' i) (linFormV v) = eval (tauUp Q b η' j) (linFormV v) := by
          rw [eval_linFormV, eval_linFormV]; exact hvinv η'
        change ∑ q : Fin 4, (eval (tauUp Q b η' j) L * eval (tauUp Q b η' i) (pderiv (lagW3 q) H) -
            eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) (pderiv (lagW3 q) L)) *
            eval (lowEta η' (i.succAbove q)) Dr / (α * η' bot5V + poleCSing Q x (i.succAbove q) η') =
          ∑ q : Fin 4, (eval (tauUp Q b η' i) L * eval (tauUp Q b η' j) (pderiv (lagW3 q) H) -
            eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) (pderiv (lagW3 q) L)) *
            eval (lowEta η' (j.succAbove q)) Dr / (α * η' bot5V + poleCSing Q x (j.succAbove q) η') at hcr
        simp_rw [hterm i j hinv_ij, hterm j i hinv_ij.symm] at hcr
        have hfac (l : Fin 5) :
            ∑ q : Fin 4, ρ * eval (tauUp Q b η' i) L * eval (tauUp Q b η' j) L * v (lagW3 q) *
              eval (lowEta η' (l.succAbove q)) Dr / (α * η' bot5V + poleCSing Q x (l.succAbove q) η') =
            (ρ * eval (tauUp Q b η' i) L * eval (tauUp Q b η' j) L) *
              ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η' (l.succAbove q)) Dr /
                (α * η' bot5V + poleCSing Q x (l.succAbove q) η') := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
        have hfac_j :
            ∑ q : Fin 4, ρ * eval (tauUp Q b η' j) L * eval (tauUp Q b η' i) L * v (lagW3 q) *
              eval (lowEta η' (j.succAbove q)) Dr / (α * η' bot5V + poleCSing Q x (j.succAbove q) η') =
            (ρ * eval (tauUp Q b η' i) L * eval (tauUp Q b η' j) L) *
              ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η' (j.succAbove q)) Dr /
                (α * η' bot5V + poleCSing Q x (j.succAbove q) η') := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
        rw [hfac i, hfac_j] at hcr
        exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hρ hLi) hLj) hcr
    · refine ⟨H, hH_ma, hH_top, hH_ne, hcore H hH_ma hH_top hH_ne ?_ ?_⟩
      · intro η' hr_eq hN' hHi hHj
        have hcr := polePath_cross_r2_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx hr_eq ha_lt c hk_lt i j η' hN'
        have hDr_eq : homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) = Dr := by
          dsimp only [Dr]; rw [hr_eq]
        rw [hDr_eq] at hcr
        change eval (tildeTauSing Q x Dr η' i) H * eval (tildeTauSing Q x Dr η' j) L =
          eval (tildeTauSing Q x Dr η' j) H * eval (tildeTauSing Q x Dr η' i) L at hcr
        rw [hLeq] at hcr
        simp only [map_mul, eval_C] at hcr
        have hmul : (ρ * eval (tildeTauSing Q x Dr η' i) H * eval (tildeTauSing Q x Dr η' j) H) *
            (eval (tildeTauSing Q x Dr η' i) (linFormV v) - eval (tildeTauSing Q x Dr η' j) (linFormV v)) = 0 := by
          linear_combination -hcr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero hρ hHi) hHj))
      · intro η' hr3 hN' hHi hHj
        have hcr := polePath_cross_r_ge3_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx hr3 ha1 hk1 ha_lt c hk_lt i j η' hN'
        have hpdL (q : Fin 4) : pderiv (lagW3 q) L =
            C ρ * (C (v (lagW3 q)) * H + linFormV v * pderiv (lagW3 q) H) := by
          rw [hLeq, pderiv_mul, pderiv_mul, pderiv_C, zero_mul, zero_add]
          have hpdv : pderiv (lagW3 q) (linFormV v) = C (v (lagW3 q)) := by
            unfold linFormV; rw [map_sum, Finset.sum_eq_single (lagW3 q)]
            · simp [pderiv_mul, pderiv_C, pderiv_X]
            · intro w _ hne; simp [pderiv_mul, pderiv_C, pderiv_X, Pi.single_eq_of_ne hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hpdv]; ring
        have hterm (i₁ i₂ : Fin 5) (hinv_12 : eval (tauUp Q b η' i₁) (linFormV v) = eval (tauUp Q b η' i₂) (linFormV v))
            (q : Fin 4) :
            eval (tauUp Q b η' i₂) L * eval (tauUp Q b η' i₁) (pderiv (lagW3 q) H) -
              eval (tauUp Q b η' i₂) H * eval (tauUp Q b η' i₁) (pderiv (lagW3 q) L) =
            -(ρ * eval (tauUp Q b η' i₁) H * eval (tauUp Q b η' i₂) H * v (lagW3 q)) := by
          rw [hpdL q, hLeq]
          simp only [map_mul, map_add, eval_C]
          rw [hinv_12]; ring
        have hinv_ij : eval (tauUp Q b η' i) (linFormV v) = eval (tauUp Q b η' j) (linFormV v) := by
          rw [eval_linFormV, eval_linFormV]; exact hvinv η'
        change ∑ q : Fin 4, (eval (tauUp Q b η' j) L * eval (tauUp Q b η' i) (pderiv (lagW3 q) H) -
            eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) (pderiv (lagW3 q) L)) *
            eval (lowEta η' (i.succAbove q)) Dr / (α * η' bot5V + poleCSing Q x (i.succAbove q) η') =
          ∑ q : Fin 4, (eval (tauUp Q b η' i) L * eval (tauUp Q b η' j) (pderiv (lagW3 q) H) -
            eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) (pderiv (lagW3 q) L)) *
            eval (lowEta η' (j.succAbove q)) Dr / (α * η' bot5V + poleCSing Q x (j.succAbove q) η') at hcr
        simp_rw [hterm i j hinv_ij, hterm j i hinv_ij.symm] at hcr
        have hfac_i :
            ∑ q : Fin 4, -(ρ * eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) H * v (lagW3 q)) *
              eval (lowEta η' (i.succAbove q)) Dr / (α * η' bot5V + poleCSing Q x (i.succAbove q) η') =
            -(ρ * eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) H) *
              ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η' (i.succAbove q)) Dr /
                (α * η' bot5V + poleCSing Q x (i.succAbove q) η') := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
        have hfac_j :
            ∑ q : Fin 4, -(ρ * eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) H * v (lagW3 q)) *
              eval (lowEta η' (j.succAbove q)) Dr / (α * η' bot5V + poleCSing Q x (j.succAbove q) η') =
            -(ρ * eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) H) *
              ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η' (j.succAbove q)) Dr /
                (α * η' bot5V + poleCSing Q x (j.succAbove q) η') := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
        rw [hfac_i, hfac_j] at hcr
        exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hρ hHi) hHj)) hcr
  -- Lift `G_eq = 0` from the nonzero polynomial locus `P_i * P_j * ∏ m, denM m ≠ 0` to ALL `η'`!
  obtain ⟨F, _, hF_top, hF_ne, hG_open⟩ := hex_F
  let Pi : MvPolynomial (Vertex 5) K := eval₂ C (tauUpLayBPoly Q x i) F
  let Pj : MvPolynomial (Vertex 5) K := eval₂ C (tauUpLayBPoly Q x j) F
  have hPi_ne : Pi ≠ 0 := by
    obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hF_ne
    obtain ⟨ηw, hηw⟩ := hsurj_i (update w top4V 0) (update_self top4V 0 w)
    intro h0
    have hev := congrArg (MvPolynomial.eval ηw) h0
    rw [map_zero, eval_eval₂_tauUpLayBPoly hMA hΔ hαx hAx, hηw] at hev
    have heq := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF_top
      (f := w) (g := update w top4V 0) (fun u hu ↦ (update_of_ne hu 0 w).symm)
    exact hw (heq.trans hev)
  have hPj_ne : Pj ≠ 0 := by
    obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hF_ne
    obtain ⟨ηw, hηw⟩ := hsurj_j (update w top4V 0) (update_self top4V 0 w)
    intro h0
    have hev := congrArg (MvPolynomial.eval ηw) h0
    rw [map_zero, eval_eval₂_tauUpLayBPoly hMA hΔ hαx hAx, hηw] at hev
    have heq := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF_top
      (f := w) (g := update w top4V 0) (fun u hu ↦ (update_of_ne hu 0 w).symm)
    exact hw (heq.trans hev)
  have hden_ne : (∏ m : Fin 5, denM m) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (update (0 : Vertex 5 → K) bot5V 1)) h0
    rw [map_zero, map_prod] at hev
    have hterm (m : Fin 5) : eval (update (0 : Vertex 5 → K) bot5V 1) (denM m) = α := by
      rw [hdenM_ev, update_self, poleCSing_update_bot5V]
      have hp0 : poleCSing Q x m 0 = 0 := by simp [poleCSing]
      rw [hp0, mul_one, add_zero]
    simp_rw [hterm] at hev
    rw [Finset.prod_const, Finset.card_fin] at hev
    exact pow_ne_zero 5 hαx hev
  have hG_zero : G_eq = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero hPi_ne hPj_ne) hden_ne) fun η' hη' ↦ ?_
    dsimp only [Pi, Pj] at hη'
    simp only [map_mul, map_prod, eval_eval₂_tauUpLayBPoly hMA hΔ hαx hAx, hdenM_ev] at hη'
    have hPi' := left_ne_zero_of_mul (left_ne_zero_of_mul hη')
    have hPj' := right_ne_zero_of_mul (left_ne_zero_of_mul hη')
    have hprod' := right_ne_zero_of_mul hη'
    have hN' : ∀ m : Fin 5, α * η' bot5V + poleCSing Q x m η' ≠ 0 := fun m hm ↦
      hprod' (Finset.prod_eq_zero (Finset.mem_univ m) hm)
    exact hG_open η' hPi' hPj' hN'
  -- Evaluate `G_eq = 0` at `update η bot5V t`!
  have hNt : ∀ m : Fin 5, α * (update η bot5V t) bot5V + poleCSing Q x m (update η bot5V t) ≠ 0 := by
    intro m; rw [update_self, poleCSing_update_bot5V]; exact ht m
  have hev := congrArg (MvPolynomial.eval (update η bot5V t)) hG_zero
  rw [map_zero, hG_eq_eval (update η bot5V t) hNt] at hev
  have hprod_ne : (∏ m : Fin 5, (α * (update η bot5V t) bot5V + poleCSing Q x m (update η bot5V t))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hNt m
  have hdiff0 := (mul_eq_zero.mp hev).resolve_left hprod_ne
  have hrew (l : Fin 5) :
      ∑ q : Fin 4, v (lagW3 q) * eval (lowEta (update η bot5V t) (l.succAbove q)) Dr /
        (α * (update η bot5V t) bot5V + poleCSing Q x (l.succAbove q) (update η bot5V t)) =
      ∑ q : Fin 4, v (lagW3 q) * eval (lowEta η (l.succAbove q)) Dr /
        (α * t + poleCSing Q x (l.succAbove q) η) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [update_self, poleCSing_update_bot5V, eval_lowEta_Dr_update_bot5V hMA]
  rw [hrew i, hrew j] at hdiff0
  exact sub_eq_zero.mp hdiff0

/-! ### 4. 1-Variable Partial-Fraction Pole Separation Lemma -/

/-- **Partial-Fraction Pole Separation:** If `∑ m : Fin 5, num m / (α * t + c m) = 0` for all
`t : K` with `∀ m, α * t + c m ≠ 0` (where `α ≠ 0` and `[Infinite K]`), then for every `m₀ : Fin 5`,
the sum of `num m` over the equivalence class `{m | c m = c m₀}` vanishes! -/
theorem partial_frac_sum_eq_zero_of_pole [Infinite K] [DecidableEq K] {α : K} (hα : α ≠ 0)
    (num c : Fin 5 → K)
    (hsum : ∀ t : K, (∀ m : Fin 5, α * t + c m ≠ 0) →
      ∑ m : Fin 5, num m / (α * t + c m) = 0)
    (m₀ : Fin 5) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin 5 ↦ c m = c m₀), num m = 0 := by
  classical
  set S := Finset.univ.filter (fun m : Fin 5 ↦ c m = c m₀)
  set S' := Finset.univ.filter (fun m : Fin 5 ↦ c m ≠ c m₀)
  let lin (m : Fin 5) : Polynomial K := Polynomial.C α * Polynomial.X + Polynomial.C (c m)
  let P : Polynomial K :=
    Polynomial.C (∑ m ∈ S, num m) * (∏ m ∈ S', lin m) +
    lin m₀ * ∑ m ∈ S', Polynomial.C (num m) * (∏ m' ∈ S'.erase m, lin m')
  have hP_zero : P = 0 := by
    by_contra hP_ne
    let bad : Finset K := P.roots.toFinset ∪ Finset.univ.image (fun m : Fin 5 ↦ -c m / α)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    simp only [bad, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
      Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at ht
    have hnt : ∀ m : Fin 5, α * t + c m ≠ 0 := fun m hm ↦ ht.2 m (by rw [div_eq_iff hα]; linear_combination -hm)
    have hsplit : (Finset.univ : Finset (Fin 5)) = S ∪ S' := by
      ext m; simp only [Finset.mem_univ, Finset.mem_union, S, S', Finset.mem_filter, true_and, true_iff]
      exact em (c m = c m₀)
    have hdisj : Disjoint S S' := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hst := hsum t hnt
    rw [hsplit, Finset.sum_union hdisj] at hst
    have hS_sum : ∑ m ∈ S, num m / (α * t + c m) = (∑ m ∈ S, num m) / (α * t + c m₀) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [(Finset.mem_filter.mp hm).2]
    rw [hS_sum] at hst
    have hP_ev : P.eval t = (α * t + c m₀) * (∏ m ∈ S', (α * t + c m)) *
        ((∑ m ∈ S, num m) / (α * t + c m₀) + ∑ m ∈ S', num m / (α * t + c m)) := by
      dsimp only [P, lin]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_prod, Polynomial.eval_finsetSum]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · have hm0 := hnt m₀; field_simp [hm0]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [← Finset.mul_prod_erase S' (fun m' ↦ α * t + c m') hm]
        have hm' := hnt m; field_simp [hm']
    apply ht.1
    rw [Polynomial.IsRoot.def, hP_ev, hst, mul_zero]
  have hev := congrArg (Polynomial.eval (-c m₀ / α)) hP_zero
  rw [Polynomial.eval_zero] at hev
  dsimp only [P, lin] at hev
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_finsetSum] at hev
  have hlin0 : α * (-c m₀ / α) + c m₀ = 0 := by field_simp [hα]; ring
  rw [hlin0, zero_mul, add_zero] at hev
  have hprod_ne : (∏ m ∈ S', (α * (-c m₀ / α) + c m)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦ (Finset.mem_filter.mp hm).2 ?_
    have h1 : c m - c m₀ = 0 := by field_simp [hα] at h0; linear_combination h0
    exact sub_eq_zero.mp h1
  exact (mul_eq_zero.mp hev).resolve_right hprod_ne

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
