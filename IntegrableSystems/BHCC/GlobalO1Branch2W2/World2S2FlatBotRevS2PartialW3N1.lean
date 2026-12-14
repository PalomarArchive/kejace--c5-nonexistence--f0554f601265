module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3N1Alg

/-!
# World II, Subcase S2, `DoublePoleVanish`: Complete `|supp(G_R[W₃])| = 3, n₀ = 1` Analysis (`World2S2FlatBotRevS2PartialW3N1`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`) analysis of the `n₀ = 1`
stratum (`clearedGradX R (lagW3 1) = 0`, `clearedGradX R (lagW3 q) ≠ 0` for `q ∈ {0, 2, 3}`) inside
`HypWorldIIS2DoublePoleVanish K`:

1. **Off-Special-Locus Full-15D Kill (`full_15D_of_n1_off_special`):**
   - For any `a : Fin 6 → K` outside the 1-parameter special locus
     `a 0 = a 3 = a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2`,
     either `kerImgClosure S1N1 R b` is already 15D full (5 explicit witnesses) or `g 2 = g 0 ∧ a 4 ≠ 0`
     where Face `2` is also surjective (`{0, 2, 3, 4}` is 15D full) → `false_of_kerImgClosure_full_on`.
2. **Unconditional `2 ≤ globalMinOrderBT hCR` (`two_le_globalMinOrderBT_of_n1`):**
   - If `globalMinOrderBT hCR = 1`, then `eval (poleW0 R x) (pderiv (w2V r₀) R) ≠ 0` for some `r₀ : Fin 6`
     (since `bot4V`, `singV p`, and `lagW3 q` all vanish at `poleW0 R x` by `hvanQ`/`hvanR`).
   - Varying `s` along `xShift0 R x s` keeps `U = layU R x` and `g` fixed while varying `a(s) = A0 + s⁻¹ A1`:
     either `a(s)` leaves the 1-parameter special locus (`full_15D_of_n1_off_special`), or `a(s) 2` varies
     strictly with `s`, producing two non-proportional codim-1 covectors `uCov15N1 g (a(s₁))`, `uCov15N1 g (a(s₂))`
     killed by `topAt_eq_zero_of_two_nonprop_codim1`.
3. **Unconditional `Dr` Support & Relation Extraction (`n1_Dr_data_of_doublePoleVanish`):**
   - With `2 ≤ globalMinOrderBT hCR`, on a Zariski-open locus of `m : Fin 3 → K`, `a` lies on the
     1-parameter special locus (either `a 2 ≠ 0` with codim-1 covector `uCov15N1`, or `a = 0` via
     `multiaffine_gamma_semiInv_classify_n1`).
   - In both cases, `hDr_pair` restricted ONLY to the surjective faces `S1N1 = {0, 3, 4}` yields:
     1. `∀ v : Vertex 4, v 3 = true → Dr.degreeOf v = 0` (from `(3, 4)`), and
     2. `∃ g0 g2 ≠ 0, ∀ η, g0 * Dr(lowEta η 1) + g2 * Dr(lowEta η 3) = g0 * Dr(lowEta η 0) + g2 * Dr(lowEta η 2)`
        (from `(0, 3)`).
4. **Universal Dual-Coordinate Kill (`false_of_n1_Dr_and_dual_coord`):**
   - Paired with ANY `q₀ : Fin 4` such that `∀ v, v q₀ = false → Dr.degreeOf v = 0` (from ANY nonempty
     dual coordinate set `TQ` on `Q`), the `n₁` `Dr` data immediately forces `False`!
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

variable {K : Type*} [Field K]

/-! ### 1. Pole-Locus Vanishing & `xShift0` Affine Decomposition -/

private theorem v4_cases_pn1 (v : Vertex 4) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ r : Fin 6, v = w2V r) ∨
      (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
  revert v; decide

private theorem v4_cases_aw3 (v : Vertex 4) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) ∨ v = top4V := by
  revert v; decide

private theorem isHomog_sum_eq_aw3 {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (h : P.IsHomogeneous d) {s : σ →₀ ℕ} (hs : P.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h hs

private theorem eval_aeval_aw3 {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (x : τ → K) :
    MvPolynomial.eval x (aeval f P) = MvPolynomial.eval (fun a ↦ MvPolynomial.eval x (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem eval_splitProfX_pderiv_bot4V_eq_zero_aw3
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0) :
    eval (splitProfX (complementPoly Q) x) (pderiv bot4V (complementPoly Q)) = 0 := by
  have heq : splitProfX (complementPoly Q) x =
      revPoleProf (x 0) (fun _ ↦ x 1) (x 2) (x 3) (x4Val (complementPoly Q) x) := by
    rw [splitProfX_eq_weightFin5]
    funext v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext h; simp [revPoleProf, hw, h]
  rw [heq]
  exact eval_revPoleProf_pderiv_bot4V_eq_zero hMA hvanQ hαR (x 0) (fun _ ↦ x 1)

private theorem eval_poleW0_pderiv_lagW3_eq_zero_pn1
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple R x₀ x₁ x₂ →
      topA R x₀ x₁ x₂ = 0 ∧ topB R x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (q : Fin 4) :
    eval (poleW0 R x) (pderiv (lagW3 q) R) = 0 := by
  set m := midTriple x
  set x₀_star : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
  have hm' : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) := by
    refine ⟨m 2, by rw [hm']; exact hαx, ?_⟩
    rw [hm']; dsimp only [x₀_star]; field_simp [hαx]; ring
  obtain ⟨hA0, hB0⟩ := hvanR x₀_star (m 0) (m 1) hgen
  have hpole_eq : poleW0 R x = topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) (x4Val R x) := by
    have h1 : poleW0 R x = splitProfX R (xShift0 R x 0) := by
      rw [splitProfX_xShift0, add_zero, update_eq_self]
    rw [h1, splitProfX_eq_weightFin5]
    have hxs0 : xShift0 R x 0 0 = x₀_star := by
      simp [xShift0, m, x₀_star]; ring
    have hxs1 : xShift0 R x 0 1 = m 0 := rfl
    have hxs2 : xShift0 R x 0 2 = m 1 := rfl
    have hxs3 : xShift0 R x 0 3 = m 2 := rfl
    have hφ : x4Val R (xShift0 R x 0) = x4Val R x := by
      unfold x4Val; rw [midTriple_xShift0]
    funext u
    have hle : Cube.weight u ≤ 4 := Cube.CountingCompletion.weight_le u
    rcases (show Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨
        Cube.weight u = 3 ∨ Cube.weight u = 4 by omega) with h | h | h | h | h
    · have hw' : weightFin5 u = 0 := Fin.ext h; simp [topProfile, hw', h, hxs0]
    · have hw' : weightFin5 u = 1 := Fin.ext h; simp [topProfile, hw', h, hxs1]
    · have hw' : weightFin5 u = 2 := Fin.ext h; simp [topProfile, hw', h, hxs2]
    · have hw' : weightFin5 u = 3 := Fin.ext h; simp [topProfile, hw', h, hxs3]
    · have hw' : weightFin5 u = 4 := Fin.ext h; simp [topProfile, hw', h, hφ]
  rw [hpole_eq]
  have hpd : pderiv (lagW3 q) R =
      killVarBT top4V (pderiv (lagW3 q) R) + X top4V * pderiv top4V (pderiv (lagW3 q) R) :=
    eq_killVarBT_add_X_mul_pderiv ((pderiv_degreeOf_le_bt (lagW3 q) top4V R).trans (hMAR top4V))
  have hcomm : pderiv top4V (pderiv (lagW3 q) R) = pderiv (lagW3 q) (pderiv top4V R) :=
    pderiv_comm_s1b top4V (lagW3 q) R
  have hkcomm : killVarBT top4V (pderiv (lagW3 q) R) = pderiv (lagW3 q) (killVarBT top4V R) := by
    ext s; rw [coeff_killVarBT, coeff_pderiv, coeff_pderiv, coeff_killVarBT]
    have hne : lagW3 q ≠ top4V := (by decide : ∀ q' : Fin 4, lagW3 q' ≠ top4V) q
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hne), add_zero]; split_ifs <;> simp
  rw [hpd, hkcomm, hcomm, map_add, map_mul, eval_X]
  have hA_g : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) (x4Val R x))
      (pderiv (lagW3 q) (pderiv top4V R)) = 0 := by
    have h := layeredGradA_lagW3 hMAR x₀_star (m 0) (m 1) (m 2) q
    rw [hA0] at h
    have hd0 : (pderiv (lagW3 q) (pderiv top4V R)).degreeOf top4V = 0 := by
      rw [← hcomm]
      exact degreeOf_pderiv_self_eq_zero_bt
        ((pderiv_degreeOf_le_bt (lagW3 q) top4V R).trans (hMAR top4V))
    have hkill : killVarBT top4V (pderiv (lagW3 q) (pderiv top4V R)) =
        pderiv (lagW3 q) (pderiv top4V R) := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs
      · rfl
      · by_contra hne
        have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne)); omega
    have h1 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) (x4Val R x))
        (pderiv (lagW3 q) (pderiv top4V R)) =
        eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0)
          (pderiv (lagW3 q) (pderiv top4V R)) := by
      rw [← hkill, eval_killVarBT, eval_killVarBT, topProfile_update_top4V, topProfile_update_top4V]
    rw [h1]; exact (by simpa [layeredGradA, diagTaylor1Vec] using h)
  have hB_g : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) (x4Val R x))
      (pderiv (lagW3 q) (killVarBT top4V R)) = 0 := by
    have h := layeredGradB_lagW3 hMAR x₀_star (m 0) (m 1) (m 2) q
    rw [hB0] at h
    have h1 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) (x4Val R x))
        (pderiv (lagW3 q) (killVarBT top4V R)) =
        eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0)
          (pderiv (lagW3 q) R) := by
      rw [← hkcomm, eval_killVarBT, topProfile_update_top4V]
    rw [h1]; exact (by simpa [layeredGradB, diagTaylor1Vec] using h)
  rw [hA_g, hB_g, mul_zero, add_zero]

private theorem eval_splitProfX_pderiv_xShift0_affine
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0)
    (v : Vertex 4) {s : K} (hs : s ≠ 0) :
    -eval (splitProfX R (xShift0 R x s)) (pderiv v R) / eval (xShift0 R x s) (allDegA R) =
      (-eval (poleW0 R x) (pderiv bot4V (pderiv v R)) / eval (midTriple x) (allDegAlpha R)) +
      s⁻¹ * (-eval (poleW0 R x) (pderiv v R) / eval (midTriple x) (allDegAlpha R)) := by
  have hlin := eval_update_of_degreeOf_le_one
    ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V + s)
  have hlin0 := eval_update_of_degreeOf_le_one
    ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V)
  rw [← splitProfX_xShift0] at hlin
  rw [update_eq_self] at hlin0
  rw [eval_allDegA_xShift0 R hαx s]
  have h1 : eval (splitProfX R (xShift0 R x s)) (pderiv v R) =
      eval (poleW0 R x) (pderiv v R) + s * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
    linear_combination hlin - hlin0
  rw [h1]; field_simp [hαx, hs]; ring

private theorem layU_xShift0_eq (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (s : K) :
    layU R (xShift0 R x s 0) (xShift0 R x s 1) (xShift0 R x s 2) (xShift0 R x s 3) =
      layU R (x 0) (x 1) (x 2) (x 3) := by
  have h1 : xShift0 R x s 1 = x 1 := rfl
  have h2 : xShift0 R x s 2 = x 2 := rfl
  have h3 : xShift0 R x s 3 = x 3 := rfl
  unfold layU; rw [h1, h2, h3]
  have hφ : x4Val R ![xShift0 R x s 0, x 1, x 2, x 3] = x4Val R ![x 0, x 1, x 2, x 3] := by
    unfold x4Val
    have hm : midTriple ![xShift0 R x s 0, x 1, x 2, x 3] = midTriple ![x 0, x 1, x 2, x 3] := by
      funext i; fin_cases i <;> rfl
    rw [hm]
  rw [hφ]

/-! ### 2. Off-Special-Locus Full-15D Kill (`full_15D_of_n1_off_special`) -/

private theorem uCov15N1_dot_embed10 (g : Fin 4 → K) (a : Fin 6 → K) (v : Fin 10 → K) :
    ∑ u : Vertex 4, uCov15N1 g a u * embed10 v u = ∑ k : Fin 10, uCov10 g k * v k := by
  have hpart : (Finset.univ : Finset (Vertex 4)) =
      ({bot4V, top4V} ∪ Finset.univ.image singV) ∪ Finset.univ.image w23V := by decide
  have hd1 : Disjoint ({bot4V, top4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
      (Finset.univ.image w23V) := by decide
  have hd2 : Disjoint ({bot4V, top4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have h01 : ∑ u ∈ ({bot4V, top4V} : Finset (Vertex 4)), uCov15N1 g a u * embed10 v u = 0 := by
    rw [Finset.sum_pair (by decide : bot4V ≠ top4V), uCov15N1_bot, uCov15N1_top]; ring
  have h02 : ∑ u ∈ Finset.univ.image singV, uCov15N1 g a u * embed10 v u = 0 := by
    rw [Finset.sum_image (fun p _ q _ h ↦ by revert p q h; decide)]
    exact Finset.sum_eq_zero fun p _ ↦ by
      rw [embed10_apply_of_not_w23 v (by revert p; decide : Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3),
        mul_zero]
  rw [h01, h02, zero_add, zero_add,
    Finset.sum_image (fun j _ k _ h ↦ w23V_injective h)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [uCov15N1_apply_w23V, embed10_apply_w23V]

private theorem uCov15N1_dot_w1Lift (g : Fin 4 → K) (a : Fin 6 → K) (p : Fin 4) (v : Fin 10 → K) :
    ∑ u : Vertex 4, uCov15N1 g a u * ((Pi.single (singV p) (1 : K) : Vertex 4 → K) + embed10 v) u =
      uCov15N1 g a (singV p) + ∑ k : Fin 10, uCov10 g k * v k := by
  simp_rw [Pi.add_apply, mul_add]
  rw [Finset.sum_add_distrib, uCov15N1_dot_embed10]
  congr 1
  rw [Finset.sum_eq_single (singV p)]
  · simp
  · intro u _ hu; simp [Pi.single_eq_of_ne hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Face `2` is surjective when `g 1 = 0`, `g 2 = g 0 ≠ 0`, `g 3 ≠ 0`, and `a` is on the
`a 4 ≠ 0` special locus (`a 0 = a 3 = 0`, `a 5 = a 2`, `a 1 * g 3 = (a 2 + a 4) * g 0`). -/
private theorem surj_face2_of_a4_ne_zero (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (_hg1 : g 1 = 0) (hg20 : g 2 = g 0) (h0 : g 0 ≠ 0)
    (_ha0 : a 0 = 0) (ha3 : a 3 = 0) (ha4 : a 4 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v : Vertex 4, v ≠ top4V → tauUp R b η 2 v = w v := by
  intro w
  let ηle2 : Vertex 5 → K := fun u₅ ↦
    if Cube.weight u₅ ≤ 3 ∧ u₅ 2 = true then w (Fin.removeNth 2 u₅) else 0
  let c0 : Vertex 5 := ![false, true, false, true, false]
  let c1 : Vertex 5 := ![true, false, false, true, false]
  let c2 : Vertex 5 := ![true, true, false, false, true]
  let c3 : Vertex 5 := ![true, true, false, true, false]
  let r0 : K := (w (lagW3 0) - tauUp R b ηle2 2 (lagW3 0)) / a 4
  let r1 : K := (w (lagW3 1) - tauUp R b ηle2 2 (lagW3 1)) / a 4
  let r2 : K := (w (lagW3 2) - tauUp R b ηle2 2 (lagW3 2)) / g 0
  let r3 : K := (w (lagW3 3) - tauUp R b ηle2 2 (lagW3 3) - a 1 * r0) / g 0
  let η : Vertex 5 → K :=
    ηle2 + r0 • Pi.single c0 1 + r1 • Pi.single c1 1 + r2 • Pi.single c2 1 + r3 • Pi.single c3 1
  refine ⟨η, fun v hv ↦ ?_⟩
  have hlin : ∀ (η₁ η₂ : Vertex 5 → K) (v' : Vertex 4),
      tauUp R b (η₁ + η₂) 2 v' = tauUp R b η₁ 2 v' + tauUp R b η₂ 2 v' := fun η₁ η₂ v' ↦
    congrFun ((tauUpLin R b 2).map_add η₁ η₂) v'
  have hsmul : ∀ (c : K) (η₁ : Vertex 5 → K) (v' : Vertex 4),
      tauUp R b (c • η₁) 2 v' = c * tauUp R b η₁ 2 v' := fun c η₁ v' ↦
    congrFun ((tauUpLin R b 2).map_smul c η₁) v'
  have hc_pos2 : c0 2 = false ∧ c1 2 = false ∧ c2 2 = false ∧ c3 2 = false := by decide
  rcases v4_cases_pn1 v with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨q, rfl⟩ | rfl
  · -- `bot4V`
    have hlt4 : Cube.weight (Fin.insertNth (2 : Fin 5) true bot4V : Vertex 5) < 4 := by decide
    have hle3 : Cube.weight (Fin.insertNth (2 : Fin 5) true bot4V : Vertex 5) ≤ 3 := by omega
    unfold tauUp; rw [ite_eq_left hlt4]
    dsimp only [η, ηle2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ite_eq_left ⟨hle3, by decide⟩,
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (by decide : Fin.insertNth (2 : Fin 5) true bot4V ≠ c0),
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (by decide : Fin.insertNth (2 : Fin 5) true bot4V ≠ c1),
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (by decide : Fin.insertNth (2 : Fin 5) true bot4V ≠ c2),
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (by decide : Fin.insertNth (2 : Fin 5) true bot4V ≠ c3)]
    rw [Fin.removeNth_insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true bot4V]; ring
  · -- `singV p`
    have hlt4 : Cube.weight (Fin.insertNth (2 : Fin 5) true (singV p) : Vertex 5) < 4 :=
      (by decide : ∀ p' : Fin 4, Cube.weight (Fin.insertNth (2 : Fin 5) true (singV p') : Vertex 5) < 4) p
    have hle3 : Cube.weight (Fin.insertNth (2 : Fin 5) true (singV p) : Vertex 5) ≤ 3 := by omega
    have ht2 : (Fin.insertNth (2 : Fin 5) true (singV p) : Vertex 5) 2 = true :=
      (by decide : ∀ p' : Fin 4, (Fin.insertNth (2 : Fin 5) true (singV p') : Vertex 5) 2 = true) p
    have hne0 : Fin.insertNth (2 : Fin 5) true (singV p) ≠ c0 :=
      (by decide : ∀ p' : Fin 4, Fin.insertNth (2 : Fin 5) true (singV p') ≠ ![false, true, false, true, false]) p
    have hne1 : Fin.insertNth (2 : Fin 5) true (singV p) ≠ c1 :=
      (by decide : ∀ p' : Fin 4, Fin.insertNth (2 : Fin 5) true (singV p') ≠ ![true, false, false, true, false]) p
    have hne2 : Fin.insertNth (2 : Fin 5) true (singV p) ≠ c2 :=
      (by decide : ∀ p' : Fin 4, Fin.insertNth (2 : Fin 5) true (singV p') ≠ ![true, true, false, false, true]) p
    have hne3 : Fin.insertNth (2 : Fin 5) true (singV p) ≠ c3 :=
      (by decide : ∀ p' : Fin 4, Fin.insertNth (2 : Fin 5) true (singV p') ≠ ![true, true, false, true, false]) p
    unfold tauUp; rw [ite_eq_left hlt4]
    dsimp only [η, ηle2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ite_eq_left ⟨hle3, ht2⟩, Fin.removeNth_insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true (singV p),
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne0,
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne1,
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne2,
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne3]; ring
  · -- `w2V r`
    have hlt4 : Cube.weight (Fin.insertNth (2 : Fin 5) true (w2V r) : Vertex 5) < 4 :=
      (by decide : ∀ r' : Fin 6, Cube.weight (Fin.insertNth (2 : Fin 5) true (w2V r') : Vertex 5) < 4) r
    have hle3 : Cube.weight (Fin.insertNth (2 : Fin 5) true (w2V r) : Vertex 5) ≤ 3 := by omega
    have ht2 : (Fin.insertNth (2 : Fin 5) true (w2V r) : Vertex 5) 2 = true :=
      (by decide : ∀ r' : Fin 6, (Fin.insertNth (2 : Fin 5) true (w2V r') : Vertex 5) 2 = true) r
    have hne0 : Fin.insertNth (2 : Fin 5) true (w2V r) ≠ c0 :=
      (by decide : ∀ r' : Fin 6, Fin.insertNth (2 : Fin 5) true (w2V r') ≠ ![false, true, false, true, false]) r
    have hne1 : Fin.insertNth (2 : Fin 5) true (w2V r) ≠ c1 :=
      (by decide : ∀ r' : Fin 6, Fin.insertNth (2 : Fin 5) true (w2V r') ≠ ![true, false, false, true, false]) r
    have hne2 : Fin.insertNth (2 : Fin 5) true (w2V r) ≠ c2 :=
      (by decide : ∀ r' : Fin 6, Fin.insertNth (2 : Fin 5) true (w2V r') ≠ ![true, true, false, false, true]) r
    have hne3 : Fin.insertNth (2 : Fin 5) true (w2V r) ≠ c3 :=
      (by decide : ∀ r' : Fin 6, Fin.insertNth (2 : Fin 5) true (w2V r') ≠ ![true, true, false, true, false]) r
    unfold tauUp; rw [ite_eq_left hlt4]
    dsimp only [η, ηle2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ite_eq_left ⟨hle3, ht2⟩, Fin.removeNth_insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true (w2V r),
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne0,
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne1,
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne2,
      Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne3]; ring
  · -- `lagW3 q`
    dsimp only [η]
    rw [hlin, hlin, hlin, hlin, hsmul, hsmul, hsmul, hsmul]
    have hev_c (u₅ : Vertex 5) (q' : Fin 4) :
        tauUp R b (Pi.single u₅ 1) 2 (lagW3 q') =
          (∑ r' : Fin 6, if Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove q') false (w2V r') = u₅ then a r' else 0) +
          (∑ p' : Fin 4, if Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove q') false (lagW3 p') = u₅ then g p' else 0) := by
      rw [hW23]
      congr 1
      · refine Finset.sum_congr rfl fun r' _ ↦ ?_
        by_cases heq : Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove q') false (w2V r') = u₅ <;>
          simp [heq]
      · refine Finset.sum_congr rfl fun p' _ ↦ ?_
        by_cases heq : Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove q') false (lagW3 p') = u₅ <;>
          simp [heq]
    have hsum6_none {P : Fin 6 → Prop} [DecidablePred P] (h : ∀ r', ¬P r') :
        (∑ r' : Fin 6, if P r' then a r' else 0) = 0 :=
      Finset.sum_eq_zero fun r' _ ↦ ite_eq_right (h r')
    have hsum4_none {P : Fin 4 → Prop} [DecidablePred P] (h : ∀ p', ¬P p') :
        (∑ p' : Fin 4, if P p' then g p' else 0) = 0 :=
      Finset.sum_eq_zero fun p' _ ↦ ite_eq_right (h p')
    have hsum6_one (r₀ : Fin 6) {P : Fin 6 → Prop} [DecidablePred P] (h : ∀ r', P r' ↔ r' = r₀) :
        (∑ r' : Fin 6, if P r' then a r' else 0) = a r₀ := by
      simp only [h]; rw [Finset.sum_ite_eq' Finset.univ r₀]; simp
    have hsum4_one (p₀ : Fin 4) {P : Fin 4 → Prop} [DecidablePred P] (h : ∀ p', P p' ↔ p' = p₀) :
        (∑ p' : Fin 4, if P p' then g p' else 0) = g p₀ := by
      simp only [h]; rw [Finset.sum_ite_eq' Finset.univ p₀]; simp
    fin_cases q
    · change tauUp R b ηle2 2 (lagW3 0) + r0 * tauUp R b (Pi.single c0 1) 2 (lagW3 0) +
          r1 * tauUp R b (Pi.single c1 1) 2 (lagW3 0) + r2 * tauUp R b (Pi.single c2 1) 2 (lagW3 0) +
          r3 * tauUp R b (Pi.single c3 1) 2 (lagW3 0) = w (lagW3 0)
      rw [hev_c c0 0, hev_c c1 0, hev_c c2 0, hev_c c3 0,
        hsum6_one 4 (by decide), hsum4_none (by decide),
        hsum6_none (by decide), hsum4_none (by decide),
        hsum6_none (by decide), hsum4_none (by decide),
        hsum6_none (by decide), hsum4_none (by decide)]
      dsimp only [r0]; field_simp [ha4]; ring
    · change tauUp R b ηle2 2 (lagW3 1) + r0 * tauUp R b (Pi.single c0 1) 2 (lagW3 1) +
          r1 * tauUp R b (Pi.single c1 1) 2 (lagW3 1) + r2 * tauUp R b (Pi.single c2 1) 2 (lagW3 1) +
          r3 * tauUp R b (Pi.single c3 1) 2 (lagW3 1) = w (lagW3 1)
      rw [hev_c c0 1, hev_c c1 1, hev_c c2 1, hev_c c3 1,
        hsum6_none (by decide), hsum4_none (by decide),
        hsum6_one 4 (by decide), hsum4_none (by decide),
        hsum6_none (by decide), hsum4_none (by decide),
        hsum6_none (by decide), hsum4_none (by decide)]
      dsimp only [r1]; field_simp [ha4]; ring
    · change tauUp R b ηle2 2 (lagW3 2) + r0 * tauUp R b (Pi.single c0 1) 2 (lagW3 2) +
          r1 * tauUp R b (Pi.single c1 1) 2 (lagW3 2) + r2 * tauUp R b (Pi.single c2 1) 2 (lagW3 2) +
          r3 * tauUp R b (Pi.single c3 1) 2 (lagW3 2) = w (lagW3 2)
      rw [hev_c c0 2, hev_c c1 2, hev_c c2 2, hev_c c3 2,
        hsum6_none (by decide), hsum4_none (by decide),
        hsum6_none (by decide), hsum4_none (by decide),
        hsum6_none (by decide), hsum4_one 2 (by decide),
        hsum6_none (by decide), hsum4_none (by decide), hg20]
      dsimp only [r2]; field_simp [h0]; ring
    · change tauUp R b ηle2 2 (lagW3 3) + r0 * tauUp R b (Pi.single c0 1) 2 (lagW3 3) +
          r1 * tauUp R b (Pi.single c1 1) 2 (lagW3 3) + r2 * tauUp R b (Pi.single c2 1) 2 (lagW3 3) +
          r3 * tauUp R b (Pi.single c3 1) 2 (lagW3 3) = w (lagW3 3)
      rw [hev_c c0 3, hev_c c1 3, hev_c c2 3, hev_c c3 3,
        hsum6_one 1 (by decide), hsum4_none (by decide),
        hsum6_one 3 (by decide), hsum4_none (by decide),
        hsum6_none (by decide), hsum4_none (by decide),
        hsum6_none (by decide), hsum4_one 2 (by decide), ha3, hg20]
      dsimp only [r3]; field_simp [h0]; ring
  · exact absurd rfl hv

private theorem kerImgClosure_mono_pn1 {S₁ S₂ : Finset (Fin 5)} (hsub : S₁ ⊆ S₂)
    (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) :
    kerImgClosure S₁ R b ≤ kerImgClosure S₂ R b := by
  intro w hw
  rw [mem_kerImgClosure_iff] at hw ⊢
  obtain ⟨n, hn⟩ := hw
  refine ⟨n, ?_⟩
  have hstep : ∀ k : ℕ, kerImgStep S₁ R b k ≤ kerImgStep S₂ R b k := by
    intro k; induction k with
    | zero => exact le_refl _
    | succ k ih =>
      simp only [kerImgStep]
      refine sup_le (ih.trans le_sup_left) ?_
      refine iSup₂_le fun i hi ↦ iSup₂_le fun j hj ↦ ?_
      refine le_trans ?_ le_sup_right
      refine le_trans ?_ (le_iSup₂_of_le i (hsub hi) (le_iSup₂_of_le j (hsub hj) (le_refl _)))
      exact Submodule.map_mono (Submodule.comap_mono ih)
  exact hstep n hn

private theorem w3Spill_eq_lookup_pn1 (a : Fin 6 → K) (u₅ : Vertex 5) (m : Fin 5)
    (c : Fin 4 → Option (Fin 6))
    (hc : ∀ (q : Fin 4) (r : Fin 6), Fin.insertNth (m.succAbove q) false (w2V r) = u₅ ↔ c q = some r) :
    w3Spill a u₅ m = ![0, 0, 0, 0, 0, 0, (c 0).elim 0 a, (c 1).elim 0 a, (c 2).elim 0 a, (c 3).elim 0 a] := by
  have hq (q : Fin 4) : w3SpillQ a u₅ m q = (c q).elim 0 a := by
    unfold w3SpillQ; simp only [decide_eq_true_eq]
    cases hcq : c q with
    | none =>
      refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun heq ↦ ?_
      have hnone := (hc q r).mp heq; rw [hcq] at hnone; cases hnone
    | some r₀ =>
      rw [Finset.sum_eq_single r₀]
      · exact ite_eq_left ((hc q r₀).mpr hcq)
      · intro r _ hne
        exact ite_eq_right fun heq ↦ hne (Option.some.inj (hcq.symm.trans ((hc q r).mp heq))).symm
      · intro h; exact absurd (Finset.mem_univ r₀) h
  funext k; fin_cases k <;> simp [w3Spill, hq]

private def ins5_pn1 (m : Fin 5) (val : Bool) (v : Vertex 4) : Vertex 5 :=
  match m with
  | 0 => ![val, v 0, v 1, v 2, v 3]
  | 1 => ![v 0, val, v 1, v 2, v 3]
  | 2 => ![v 0, v 1, val, v 2, v 3]
  | 3 => ![v 0, v 1, v 2, val, v 3]
  | 4 => ![v 0, v 1, v 2, v 3, val]

private theorem insertNth_eq_ins5_pn1 (m : Fin 5) (val : Bool) (v : Vertex 4) :
    Fin.insertNth (α := fun _ ↦ Bool) m val v = ins5_pn1 m val v := by
  revert m val v; decide

/-- **Complete Off-Special-Locus 15D Exclusion for `n₀ = 1`:**
whenever `a : Fin 6 → K` violates ANY of the 5 special-locus equations
`a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2`,
either `S1N1 = {0, 3, 4}` or `{0, 2, 3, 4}` has FULL 15D `kerImgClosure` → `False`! -/
theorem false_of_n1_off_special_locus [Infinite K] [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hCR : AllDegCandidate R)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V R) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i : Fin 5, upLimB b (lowVal R b) i = U)
    (hA : eval U (pderiv top4V R) = 0) (hB : eval U (killVarBT top4V R) = 0)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hoff : ¬ (a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2)) :
    False := by
  have ha_ne : ∃ r : Fin 6, a r ≠ 0 := by
    by_contra hall; push Not at hall
    apply hoff; refine ⟨hall 0, hall 3, hall 4, ?_, ?_⟩ <;> simp [hall]
  have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
  have hSURJ1 : ∀ i ∈ S1N1, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp R b η i v = w v := fun _ hi ↦
    surj_n1 R b a g hg1 h0 h2 h3 hW23 hi
  have hCodim := uCov15N1_codim1 R b a g hg1 h0 h2 h3 hW23 ha_ne
  -- Helper: one vector `v₀ ∈ kerImgClosure S` with `v₀ top4V = 0` and `uCov15N1 · v₀ ≠ 0` gives full 15D!
  have hfull_of_witness (S : Finset (Fin 5)) (hsub : S1N1 ⊆ S)
      (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp R b η i v = w v)
      (v₀ : Vertex 4 → K) (hv₀_mem : v₀ ∈ kerImgClosure S R b) (hv₀_top : v₀ top4V = 0)
      (hv₀_ne : ∑ u : Vertex 4, uCov15N1 g a u * v₀ u ≠ 0) : False := by
    refine false_of_kerImgClosure_full_on hCR b hreg U (fun i _ ↦ hU i) hA hB hSURJ_S ?_
    intro w hw_top
    set c : K := (∑ u : Vertex 4, uCov15N1 g a u * w u) / (∑ u : Vertex 4, uCov15N1 g a u * v₀ u)
    have hw' : w - c • v₀ ∈ kerImgClosure S R b := by
      refine kerImgClosure_mono_pn1 hsub R b (hCodim (w - c • v₀) ?_ ?_)
      · simp [hw_top, hv₀_top]
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
        have hpull : ∑ u : Vertex 4, uCov15N1 g a u * (c * v₀ u) =
            c * ∑ u : Vertex 4, uCov15N1 g a u * v₀ u := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
        rw [hpull]; dsimp only [c]; field_simp [hv₀_ne]; ring
    have heq : w = c • v₀ + (w - c • v₀) := by funext u; simp
    rw [heq]; exact Submodule.add_mem _ (Submodule.smul_mem _ c hv₀_mem) hw'
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  -- Case 1: `a 0 ≠ 0`
  by_cases ha0 : a 0 ≠ 0
  · let u₅ : Vertex 5 := ![false, false, true, false, true]
    refine hfull_of_witness S1N1 (Finset.Subset.refl _) hSURJ1 (embed10 (vw2Vec g a u₅ 0 3))
      (vw2Vec_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 hS3 hS0 (by decide) (by decide) (by decide))
      (embed10_apply_of_not_w23 _ (u := top4V) (by decide)) ?_
    have hs0 := w3Spill_eq_lookup_pn1 a u₅ 0 ![some 1, none, some 0, none] (by decide)
    have hs3 := w3Spill_eq_lookup_pn1 a u₅ 3 ![some 1, some 1, none, none] (by decide)
    rw [uCov15N1_dot_embed10, Fin.sum_univ_def, hfr10]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      vw2Vec, hs0, hs3, Option.elim]
    dsimp [uCov10, T10, A10Mat, A10MatInv]; rw [hg1]
    have hval : -(a 0 * g 2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha0 h2)
    convert hval using 1; field_simp [h0, h2, h3]; ring
  push Not at ha0
  -- Case 2: `a 3 ≠ 0`
  by_cases ha3 : a 3 ≠ 0
  · let u₅ : Vertex 5 := ![false, true, false, false, true]
    refine hfull_of_witness S1N1 (Finset.Subset.refl _) hSURJ1 (embed10 (vw2Vec g a u₅ 0 3))
      (vw2Vec_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 hS3 hS0 (by decide) (by decide) (by decide))
      (embed10_apply_of_not_w23 _ (u := top4V) (by decide)) ?_
    have hs0 := w3Spill_eq_lookup_pn1 a u₅ 0 ![none, some 1, some 1, none] (by decide)
    have hs3 := w3Spill_eq_lookup_pn1 a u₅ 3 ![some 3, none, some 1, none] (by decide)
    rw [uCov15N1_dot_embed10, Fin.sum_univ_def, hfr10]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      vw2Vec, hs0, hs3, Option.elim]
    dsimp [uCov10, T10, A10Mat, A10MatInv]; rw [hg1]
    have hval : a 3 * g 0 ≠ 0 := mul_ne_zero ha3 h0
    convert hval using 1; field_simp [h0, h2, h3]; ring
  push Not at ha3
  -- Case 3: `a 5 * g 0 ≠ a 2 * g 2`
  by_cases ha52 : a 5 * g 0 ≠ a 2 * g 2
  · let u₅ : Vertex 5 := ![false, true, true, false, false]
    refine hfull_of_witness S1N1 (Finset.Subset.refl _) hSURJ1 (embed10 (vw2Vec g a u₅ 0 3))
      (vw2Vec_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 hS3 hS0 (by decide) (by decide) (by decide))
      (embed10_apply_of_not_w23 _ (u := top4V) (by decide)) ?_
    have hs0 := w3Spill_eq_lookup_pn1 a u₅ 0 ![none, none, some 2, some 2] (by decide)
    have hs3 := w3Spill_eq_lookup_pn1 a u₅ 3 ![some 5, none, none, some 2] (by decide)
    rw [uCov15N1_dot_embed10, Fin.sum_univ_def, hfr10]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      vw2Vec, hs0, hs3, Option.elim]
    dsimp [uCov10, T10, A10Mat, A10MatInv]; rw [hg1]
    have hval : a 5 * g 0 - a 2 * g 2 ≠ 0 := sub_ne_zero.mpr ha52
    convert hval using 1; field_simp [h0, h2, h3]; ring
  push Not at ha52
  -- Case 4: `a 1 * g 3 ≠ a 2 * g 2 + a 4 * g 0`
  by_cases ha124 : a 1 * g 3 ≠ a 2 * g 2 + a 4 * g 0
  · let u₅ : Vertex 5 := ![false, true, false, true, false]
    refine hfull_of_witness S1N1 (Finset.Subset.refl _) hSURJ1 (embed10 (vw2Vec g a u₅ 0 4))
      (vw2Vec_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 hS4 hS0 (by decide) (by decide) (by decide))
      (embed10_apply_of_not_w23 _ (u := top4V) (by decide)) ?_
    have hs0 := w3Spill_eq_lookup_pn1 a u₅ 0 ![none, some 2, none, some 1] (by decide)
    have hs4 := w3Spill_eq_lookup_pn1 a u₅ 4 ![some 4, none, some 2, none] (by decide)
    rw [uCov15N1_dot_embed10, Fin.sum_univ_def, hfr10]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      vw2Vec, hs0, hs4, Option.elim]
    dsimp [uCov10, T10, A10Mat, A10MatInv]; rw [hg1]
    have hval : -(a 1 * g 3 - (a 2 * g 2 + a 4 * g 0)) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr ha124)
    convert hval using 1; field_simp [h0, h2, h3]; ring
  push Not at ha124
  -- Now we MUST have `a 4 ≠ 0`!
  have ha4 : a 4 ≠ 0 := by
    intro h40
    apply hoff; refine ⟨ha0, ha3, h40, ha52, ?_⟩
    rw [ha124, h40, zero_mul, add_zero]
  -- Case 5: `g 2 ≠ g 0` → difference of two `W₁` lifts of `singV 2`!
  by_cases hg20 : g 2 ≠ g 0
  · let uA : Vertex 5 := ![false, false, true, true, false]
    let uB : Vertex 5 := ![true, false, false, true, false]
    have hmA := w1Lift_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 hS3 hS0
      (u₅ := uA) (by decide) (by decide) (by decide)
    have hmB := w1Lift_mem_kerImgClosure_n1 R b a g hg1 h0 h2 h3 hW23 hS0 hS4
      (u₅ := uB) (by decide) (by decide) (by decide)
    have hrA : Fin.removeNth (3 : Fin 5) uA = singV 2 := by decide
    have hrB : Fin.removeNth (0 : Fin 5) uB = singV 2 := by decide
    rw [hrA] at hmA; rw [hrB] at hmB
    have hdiff : embed10 (vw2Vec g a uA 0 3 - vw2Vec g a uB 4 0) ∈ kerImgClosure S1N1 R b := by
      have hsub := Submodule.sub_mem (kerImgClosure S1N1 R b) hmA hmB
      have heq : ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uA 0 3)) -
          ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a uB 4 0)) =
          embed10 (vw2Vec g a uA 0 3 - vw2Vec g a uB 4 0) := by
        rw [embed10_sub]; funext u; simp
      rwa [heq] at hsub
    refine hfull_of_witness S1N1 (Finset.Subset.refl _) hSURJ1
      (embed10 (vw2Vec g a uA 0 3 - vw2Vec g a uB 4 0)) hdiff
      (embed10_apply_of_not_w23 _ (u := top4V) (by decide)) ?_
    have hsA0 := w3Spill_eq_lookup_pn1 a uA 0 ![some 2, none, none, some 0] (by decide)
    have hsA3 := w3Spill_eq_lookup_pn1 a uA 3 ![some 2, some 2, none, some 0] (by decide)
    have hsB4 := w3Spill_eq_lookup_pn1 a uB 4 ![none, some 4, some 4, none] (by decide)
    have hsB0 := w3Spill_eq_lookup_pn1 a uB 0 ![some 4, some 4, none, some 3] (by decide)
    rw [uCov15N1_dot_embed10, Fin.sum_univ_def, hfr10]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Pi.sub_apply,
      vw2Vec, hsA0, hsA3, hsB4, hsB0, Option.elim]
    dsimp [uCov10, T10, A10Mat, A10MatInv]; rw [hg1, ha0, ha3]
    have hval : a 4 * (g 2 - g 0) ≠ 0 := mul_ne_zero ha4 (sub_ne_zero.mpr hg20)
    convert hval using 1; field_simp [h0, h2, h3]; ring
  -- Case 6: `g 2 = g 0` AND `a 4 ≠ 0` → `S := {0, 2, 3, 4}` is surjective and 15D FULL!
  push Not at hg20
  let S2 : Finset (Fin 5) := {0, 2, 3, 4}
  have hsub2 : S1N1 ⊆ S2 := by decide
  have hSURJ2 : ∀ i ∈ S2, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp R b η i v = w v := by
    intro i hi
    have hcases : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i hi; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hSURJ1 0 hS0
    · exact surj_face2_of_a4_ne_zero R b a g hg1 hg20 h0 ha0 ha3 ha4 hW23
    · exact hSURJ1 3 hS3
    · exact hSURJ1 4 hS4
  -- Construct `η ∈ ker(tauUp 0)` from `u₅ = ![false, true, false, true, false]`, push by `tauUp 2`!
  let u₅ : Vertex 5 := ![false, true, false, true, false]
  let x : Fin 10 → K := A10MatInv g 0 (w3Spill a u₅ 0)
  let η : Vertex 5 → K := (Pi.single u₅ (1 : K) : Vertex 5 → K) - embedEdge x
  have htau_u5 (m : Fin 5) (hm : u₅ m = false) :
      tauUpLin R b m (Pi.single u₅ 1) = embed10 (w3Spill a u₅ m) := by
    funext v; change tauUp R b (Pi.single u₅ 1) m v = _
    rcases v4_cases_pn1 v with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨q, rfl⟩ | rfl
    · have hlt4 : Cube.weight (Fin.insertNth m true bot4V : Vertex 5) < 4 := by revert m; decide
      unfold tauUp; rw [ite_eq_left hlt4, embed10_apply_of_not_w23 _ (u := bot4V) (by decide)]
      have hne : Fin.insertNth m true bot4V ≠ u₅ := fun h ↦ by
        have := congrFun h m; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hm] at this
        exact Bool.noConfusion this
      exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
    · have hlt4 : Cube.weight (Fin.insertNth m true (singV p) : Vertex 5) < 4 :=
        (by decide : ∀ (m' : Fin 5) (p' : Fin 4), Cube.weight (Fin.insertNth m' true (singV p') : Vertex 5) < 4) m p
      unfold tauUp
      rw [ite_eq_left hlt4,
        embed10_apply_of_not_w23 _ ((by decide : ∀ p' : Fin 4, Cube.weight (singV p') ≠ 2 ∧ Cube.weight (singV p') ≠ 3) p)]
      have hne : Fin.insertNth m true (singV p) ≠ u₅ := fun h ↦ by
        have := congrFun h m; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hm] at this
        exact Bool.noConfusion this
      exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
    · have hlt4 : Cube.weight (Fin.insertNth m true (w2V r) : Vertex 5) < 4 :=
        (by decide : ∀ (m' : Fin 5) (r' : Fin 6), Cube.weight (Fin.insertNth m' true (w2V r') : Vertex 5) < 4) m r
      unfold tauUp; rw [ite_eq_left hlt4]
      have hne : Fin.insertNth m true (w2V r) ≠ u₅ := fun h ↦ by
        have := congrFun h m; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hm] at this
        exact Bool.noConfusion this
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne]
      have hw23 : w2V r = w23V ⟨r.1, by omega⟩ := by fin_cases r <;> rfl
      rw [hw23, embed10_apply_w23V]
      fin_cases r <;> rfl
    · rw [hW23]
      have h3_0 (p : Fin 4) : (Pi.single u₅ (1 : K) : Vertex 5 → K)
          (Fin.insertNth (m.succAbove q) false (lagW3 p)) = 0 := by
        have hne : Fin.insertNth (m.succAbove q) false (lagW3 p) ≠ u₅ :=
          (by decide : ∀ (m' : Fin 5) (q' p' : Fin 4),
            Fin.insertNth (m'.succAbove q') false (lagW3 p') ≠ ![false, true, false, true, false]) m q p
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
      simp only [h3_0, mul_zero, Finset.sum_const_zero, add_zero]
      have hw23 : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := by fin_cases q <;> rfl
      rw [hw23, embed10_apply_w23V]
      have hge6 : w3Spill a u₅ m ⟨q.1 + 6, by omega⟩ = w3SpillQ a u₅ m q := by
        fin_cases q <;> rfl
      rw [hge6]; unfold w3SpillQ
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases heq : Fin.insertNth (m.succAbove q) false (w2V r) = u₅
      · rw [heq, Pi.single_eq_same, mul_one]; simp only [decide_eq_true_eq, ite_true]
      · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) heq, mul_zero]; simp only [decide_eq_true_eq, ite_eq_right heq]
    · rw [tauUp_top, embed10_apply_of_not_w23 _ (u := top4V) (by decide)]
  have hη0 : tauUpLin R b 0 η = 0 := by
    rw [show η = Pi.single u₅ 1 - embedEdge x from rfl, map_sub, htau_u5 0 (by decide)]
    change _ - tauUp R b (embedEdge x) 0 = 0
    rw [tauUp_embedEdge_eq R b a g hW23 x 0, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hS0 (w3Spill a u₅ 0), sub_self]
  have hη2 : tauUpLin R b 2 η = embed10 (vw2Vec g a u₅ 0 2) := by
    rw [show η = Pi.single u₅ 1 - embedEdge x from rfl, map_sub, htau_u5 2 (by decide)]
    change _ - tauUp R b (embedEdge x) 2 = _
    rw [tauUp_embedEdge_eq R b a g hW23 x 2, ← embed10_sub]; rfl
  have hmem2 : embed10 (vw2Vec g a u₅ 0 2) ∈ kerImgClosure S2 R b := by
    rw [mem_kerImgClosure_iff]; refine ⟨1, ?_⟩
    rw [kerImgStep, Submodule.mem_sup]
    refine ⟨0, Submodule.zero_mem _, _, ?_, zero_add _⟩
    refine Submodule.mem_iSup_of_mem 2 (Submodule.mem_iSup_of_mem (by decide) ?_)
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by decide) ?_)
    exact ⟨η, by simp [kerImgStep, hη0], hη2⟩
  refine hfull_of_witness S2 hsub2 hSURJ2 (embed10 (vw2Vec g a u₅ 0 2)) hmem2
    (embed10_apply_of_not_w23 _ (u := top4V) (by decide)) ?_
  have hs0 := w3Spill_eq_lookup_pn1 a u₅ 0 ![none, some 2, none, some 1] (by decide)
  have hs2 := w3Spill_eq_lookup_pn1 a u₅ 2 ![some 4, none, none, some 1] (by decide)
  rw [uCov15N1_dot_embed10, Fin.sum_univ_def, hfr10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    vw2Vec, hs0, hs2, Option.elim]
  dsimp [uCov10, T10, A10Mat, A10MatInv]; rw [hg1, hg20]
  have hval : a 4 * g 0 ≠ 0 := mul_ne_zero ha4 h0
  convert hval using 1; field_simp [h0, h3]; ring

/-! ### 3. Unconditional `2 ≤ globalMinOrderBT hCR` for `n₀ = 1` -/

/-- **Unconditional `r ≥ 2` on `n₀ = 1`:** inside `DoublePoleVanish`, if `clearedGradX R (lagW3 1) = 0`
and `clearedGradX R (lagW3 q) ≠ 0` for `q ∈ {0, 2, 3}`, then `2 ≤ globalMinOrderBT hCR`! -/
theorem two_le_globalMinOrderBT_of_n1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0) (hB1R : clearedB1 (complementPoly Q) = 0)
    (hW2R : wronskian2 (complementPoly Q) ≠ 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0)
    (hg1 : clearedGradX (complementPoly Q) (lagW3 1) = 0)
    (hg0 : clearedGradX (complementPoly Q) (lagW3 0) ≠ 0)
    (hg2 : clearedGradX (complementPoly Q) (lagW3 2) ≠ 0)
    (hg3 : clearedGradX (complementPoly Q) (lagW3 3) ≠ 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1 := by
  classical
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 hΔ
  have hr_pos : 1 ≤ globalMinOrderBT hCR := globalMinOrderBT_pos hCR hαR hΔR
  by_contra hlt2
  have hr1 : globalMinOrderBT hCR = 1 := by omega
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  have hAR_ne : allDegA R ≠ 0 := allDegA_ne_zero_of_alpha_ne_zero hαR
  have hαR4_ne : rename Fin.succ (allDegAlpha R) ≠ 0 := fun h0 ↦
    hαR (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hW2R4_ne : rename Fin.succ (wronskian2 R) ≠ 0 := fun h0 ↦
    hW2R (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hDp4_ne : rename Fin.succ Dp ≠ 0 := fun h0 ↦
    hDp_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  let P_nz : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha R) * allDegA R * rename Fin.succ (wronskian2 R) *
      rename Fin.succ Dp *
      (clearedGradX R (lagW3 0) * clearedGradX R (lagW3 2) * clearedGradX R (lagW3 3))
  have hP_ne : P_nz ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hαR4_ne hAR_ne) hW2R4_ne) hDp4_ne)
      (mul_ne_zero (mul_ne_zero hg0 hg2) hg3)
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_nz, map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨hαx, hAx⟩, hW2x⟩, hDpx⟩, ⟨⟨hg0x, hg2x⟩, hg3x⟩⟩ := hx
  set m := midTriple x
  have hDne : homogPartBT 1 (shiftPolyBT (midProf m) (botTopDisc R)) ≠ 0 := by
    rw [← hr1]; exact hDp_spec m hDpx
  -- Since `bot4V`, `singV p`, and `lagW3 q` all vanish at `poleW0 R x`, SOME `w2V r₀` must be nonzero at `poleW0 R x`!
  have hex_r0 : ∃ r₀ : Fin 6, eval (poleW0 R x) (pderiv (w2V r₀) R) ≠ 0 := by
    by_contra hno; push Not at hno
    have hpole_zero (v : Vertex 4) (hv : v ≠ top4V) : eval (poleW0 R x) (pderiv v R) = 0 := by
      have h_of_split (hsp : ∀ s : K, eval (splitProfX R (xShift0 R x s)) (pderiv v R) = 0) :
          eval (poleW0 R x) (pderiv v R) = 0 := by
        have h0 := hsp 0; rwa [splitProfX_xShift0, add_zero, update_eq_self] at h0
      rcases v4_cases_pn1 v with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨q, rfl⟩ | rfl
      · exact h_of_split fun s ↦
          eval_splitProfX_pderiv_bot4V_eq_zero_aw3 hCQ.multiAffine hvanQ (by rwa [midTriple_xShift0])
      · exact h_of_split fun s ↦
          eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine hvanQ
            (by rwa [midTriple_xShift0]) p
      · exact hno r
      · exact eval_poleW0_pderiv_lagW3_eq_zero_pn1 hMAR hvanR hαx q
      · exact absurd rfl hv
    apply hDne
    ext s; rw [coeff_homogPartBT]; change _ = (0 : K)
    split_ifs with hs1
    · have hsingle : ∃ v : Vertex 4, s = Finsupp.single v 1 := by
        have hsne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs1; simp at hs1
        obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hsne
        have hvpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hvle : s v ≤ 1 := by
          rw [← hs1, Finsupp.sum]
          exact Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _) hv
        refine ⟨v, Finsupp.ext fun w ↦ ?_⟩
        by_cases hw : w = v
        · subst hw; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hw)]
          by_contra hne
          have hws : w ∈ s.support := Finsupp.mem_support_iff.mpr hne
          have hsub : ({v, w} : Finset (Vertex 4)) ⊆ s.support := by
            intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
            · exact hv
            · rw [Finset.mem_singleton.mp hy]; exact hws
          have h2 := Finset.sum_le_sum_of_subset (f := fun y ↦ s y) hsub
          rw [Finset.sum_pair (Ne.symm hw)] at h2
          have hsum : s.sum (fun _ e ↦ e) = ∑ y ∈ s.support, s y := rfl
          omega
      obtain ⟨v, rfl⟩ := hsingle
      have hcoeff_pd : (shiftPolyBT (midProf m) (botTopDisc R)).coeff (Finsupp.single v 1) =
          eval (midProf m) (pderiv v (botTopDisc R)) := by
        have hgen (F : MvPolynomial (Vertex 4) K) :
            (shiftPolyBT (midProf m) F).coeff (Finsupp.single v 1) = eval (midProf m) (pderiv v F) := by
          induction F using MvPolynomial.induction_on with
          | C a =>
            simp only [shiftPolyBT, eval₂_C, coeff_C, pderiv_C, map_zero]
            rw [ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]
          | add p q hp hq =>
            simp only [shiftPolyBT, eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add] at hp hq ⊢
            rw [hp, hq]
          | mul_X p u ih =>
            have hsh : shiftPolyBT (midProf m) (p * X u) =
                shiftPolyBT (midProf m) p * (X u + C (midProf m u)) := by
              unfold shiftPolyBT; simp only [eval₂_mul, eval₂_X]
            have h0 (G : MvPolynomial (Vertex 4) K) : (shiftPolyBT (midProf m) G).coeff 0 = eval (midProf m) G := by
              rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, eval_shiftPolyBT_eq]; simp
            rw [hsh, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_X',
              mul_comm (shiftPolyBT (midProf m) p) (C (midProf m u)), coeff_C_mul, pderiv_mul,
              map_add, map_mul, map_mul, pderiv_X, eval_X, ih]
            by_cases huv : u = v
            · subst huv
              simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
                not_false_eq_true, ↓reduceIte, tsub_self, h0, Pi.single_eq_same, map_one, mul_one]; ring
            · simp only [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne huv, ne_eq,
                not_true_eq_false, ↓reduceIte, zero_add,
                Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) huv, map_zero,
                mul_zero, add_zero]; ring
        exact hgen (botTopDisc R)
      rw [hcoeff_pd]
      by_cases hvt : v = top4V
      · subst hvt
        rw [pderiv_eq_zero_of_degreeOf_eq_zero (botTopDisc_deg_bot_top hMAR).2, map_zero]
      · rw [← alpha_mul_pderiv_W0 hMAR hΔR hαx v, hpole_zero v hvt, mul_zero]
    · rfl
  obtain ⟨r₀, hr₀⟩ := hex_r0
  -- Set up the `s`-family `x_s := xShift0 R x s` (`s ≠ 0`), sharing fixed `U` and fixed `g`!
  set U := layU R (x 0) (x 1) (x 2) (x 3)
  set g : Fin 4 → K := fun q ↦ -eval (poleW0 R x) (pderiv bot4V (pderiv (lagW3 q) R)) / eval m (allDegAlpha R)
  set A0 : Fin 6 → K := fun r ↦ -eval (poleW0 R x) (pderiv bot4V (pderiv (w2V r) R)) / eval m (allDegAlpha R)
  set A1 : Fin 6 → K := fun r ↦ -eval (poleW0 R x) (pderiv (w2V r) R) / eval m (allDegAlpha R)
  have hA1_r0 : A1 r₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hr₀) hαx
  have hxs_eq : x = xShift0 R x (x 0 + eval m (allDegGamma R) / eval m (allDegAlpha R)) := by
    funext i; fin_cases i <;> simp [xShift0, m]
  set s_init : K := x 0 + eval m (allDegGamma R) / eval m (allDegAlpha R)
  have hs_init : s_init ≠ 0 := fun h0 ↦ hAx (by rw [hxs_eq, eval_allDegA_xShift0 R hαx s_init, h0, mul_zero])
  have hg_at (q : Fin 4) (s : K) (hs : s ≠ 0) :
      -eval (splitProfX R (xShift0 R x s)) (pderiv (lagW3 q) R) / eval (xShift0 R x s) (allDegA R) = g q := by
    rw [eval_splitProfX_pderiv_xShift0_affine hMAR hαx (lagW3 q) hs,
      eval_poleW0_pderiv_lagW3_eq_zero_pn1 hMAR hvanR hαx q, neg_zero, zero_div, mul_zero, add_zero]
  have hg_val1 : g 1 = 0 := by
    rw [← hg_at 1 s_init hs_init, ← hxs_eq]
    have hcg := congrArg (MvPolynomial.eval x) hg1
    rw [map_zero, eval_clearedGradX R (lagW3 1) x hαx] at hcg
    have hsp1 : eval (splitProfX R x) (pderiv (lagW3 1) R) = 0 :=
      (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαx)
    rw [hsp1, neg_zero, zero_div]
  have hg_val0 : g 0 ≠ 0 := by
    rw [← hg_at 0 s_init hs_init, ← hxs_eq]
    rw [eval_clearedGradX R (lagW3 0) x hαx] at hg0x
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hg0x)) hAx
  have hg_val2 : g 2 ≠ 0 := by
    rw [← hg_at 2 s_init hs_init, ← hxs_eq]
    rw [eval_clearedGradX R (lagW3 2) x hαx] at hg2x
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hg2x)) hAx
  have hg_val3 : g 3 ≠ 0 := by
    rw [← hg_at 3 s_init hs_init, ← hxs_eq]
    rw [eval_clearedGradX R (lagW3 3) x hαx] at hg3x
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hg3x)) hAx
  -- Package the `s`-point data `b_s`, `a_s`, `hW23_s`, `hreg_s`, `hU_s`!
  let a_s (s : K) : Fin 6 → K := fun r ↦ A0 r + s⁻¹ * A1 r
  let b_s (s : K) : InitialData 4 K :=
    layB (xShift0 R x s 0) (xShift0 R x s 1) (xShift0 R x s 2) (xShift0 R x s 3)
  have hline (t : K) := eval_update_layU_bot4V_eq_zero hMAR hW0R hA1R hB1R hαx t
  have hA_U : eval U (pderiv top4V R) = 0 := by have := (hline (U bot4V)).1; rwa [update_eq_self] at this
  have hB_U : eval U (killVarBT top4V R) = 0 := by have := (hline (U bot4V)).2; rwa [update_eq_self] at this
  have hAs (s : K) (hs : s ≠ 0) : eval (xShift0 R x s) (allDegA R) ≠ 0 := by
    rw [eval_allDegA_xShift0 R hαx s]; exact mul_ne_zero hαx hs
  have hαs (s : K) : eval (midTriple (xShift0 R x s)) (allDegAlpha R) ≠ 0 := by rwa [midTriple_xShift0]
  have hreg_s (s : K) (hs : s ≠ 0) (j : Fin 5) : eval (lower4 (b_s s) j) (pderiv top4V R) ≠ 0 := by
    rw [(eval_layB_A_B hMAR (xShift0 R x s) j).1]; exact hAs s hs
  have hU_s (s : K) (hs : s ≠ 0) (i : Fin 5) : upLimB (b_s s) (lowVal R (b_s s)) i = U := by
    rw [upLimB_layB_eq_layU hMAR hΔR (hαs s) (hAs s hs) i, layU_xShift0_eq]
  have hW23_s (s : K) (hs : s ≠ 0) (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4) :
      tauUp R (b_s s) η i (lagW3 q) =
        ∑ r : Fin 6, a_s s r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
    have h := tauUp_layB_lagW3_eq_w23 hCQ.multiAffine hΔ hvanQ (hαs s) (hAs s hs) η i q
    refine h.trans ?_
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [eval_splitProfX_pderiv_xShift0_affine hMAR hαx (w2V r) hs]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hg_at p s hs]
  -- Helper: pick `s ≠ 0` avoiding a single linear root `c0 + s⁻¹ * c1 = 0` (`c1 ≠ 0`)!
  have exists_s_ne_root (c0 c1 : K) (hc1 : c1 ≠ 0) : ∃ s : K, s ≠ 0 ∧ c0 + s⁻¹ * c1 ≠ 0 := by
    by_cases h1 : c0 + (1 : K)⁻¹ * c1 ≠ 0
    · exact ⟨1, one_ne_zero, h1⟩
    · push Not at h1
      refine ⟨2, two_ne_zero, fun h2 ↦ ?_⟩
      have hdiff : ((1 : K)⁻¹ - (2 : K)⁻¹) * c1 = 0 := by linear_combination h1 - h2
      have hhalf : (1 : K)⁻¹ - (2 : K)⁻¹ ≠ 0 := by norm_num
      exact mul_ne_zero hhalf hc1 hdiff
  -- Case split on whether `A1` lies on the 1-parameter special locus!
  by_cases hA1_0 : A1 0 ≠ 0
  · obtain ⟨s, hs, hne⟩ := exists_s_ne_root (A0 0) (A1 0) hA1_0
    exact false_of_n1_off_special_locus hCR (b_s s) (hreg_s s hs) U (hU_s s hs) hA_U hB_U
      (a_s s) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s hs) (fun h ↦ hne h.1)
  push Not at hA1_0
  by_cases hA1_3 : A1 3 ≠ 0
  · obtain ⟨s, hs, hne⟩ := exists_s_ne_root (A0 3) (A1 3) hA1_3
    exact false_of_n1_off_special_locus hCR (b_s s) (hreg_s s hs) U (hU_s s hs) hA_U hB_U
      (a_s s) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s hs) (fun h ↦ hne h.2.1)
  push Not at hA1_3
  by_cases hA1_4 : A1 4 ≠ 0
  · obtain ⟨s, hs, hne⟩ := exists_s_ne_root (A0 4) (A1 4) hA1_4
    exact false_of_n1_off_special_locus hCR (b_s s) (hreg_s s hs) U (hU_s s hs) hA_U hB_U
      (a_s s) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s hs) (fun h ↦ hne h.2.2.1)
  push Not at hA1_4
  by_cases hA1_52 : A1 5 * g 0 - A1 2 * g 2 ≠ 0
  · obtain ⟨s, hs, hne⟩ := exists_s_ne_root (A0 5 * g 0 - A0 2 * g 2) (A1 5 * g 0 - A1 2 * g 2) hA1_52
    refine false_of_n1_off_special_locus hCR (b_s s) (hreg_s s hs) U (hU_s s hs) hA_U hB_U
      (a_s s) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s hs) fun h ↦ hne ?_
    have := h.2.2.2.1; dsimp only [a_s] at this; linear_combination this
  push Not at hA1_52
  by_cases hA1_12 : A1 1 * g 3 - A1 2 * g 2 ≠ 0
  · obtain ⟨s, hs, hne⟩ := exists_s_ne_root (A0 1 * g 3 - A0 2 * g 2) (A1 1 * g 3 - A1 2 * g 2) hA1_12
    refine false_of_n1_off_special_locus hCR (b_s s) (hreg_s s hs) U (hU_s s hs) hA_U hB_U
      (a_s s) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s hs) fun h ↦ hne ?_
    have := h.2.2.2.2; dsimp only [a_s] at this; linear_combination this
  push Not at hA1_12
  -- Now `A1` IS on the 1-parameter special locus, so `A1 2 ≠ 0`!
  have hA1_2 : A1 2 ≠ 0 := by
    intro h20
    have hA1_5 : A1 5 = 0 := by
      have : A1 5 * g 0 = 0 := by rw [h20, zero_mul, sub_zero] at hA1_52; exact hA1_52
      exact (mul_eq_zero.mp this).resolve_right hg_val0
    have hA1_1 : A1 1 = 0 := by
      have : A1 1 * g 3 = 0 := by rw [h20, zero_mul, sub_zero] at hA1_12; exact hA1_12
      exact (mul_eq_zero.mp this).resolve_right hg_val3
    fin_cases r₀
    · exact hA1_r0 hA1_0
    · exact hA1_r0 hA1_1
    · exact hA1_r0 h20
    · exact hA1_r0 hA1_3
    · exact hA1_r0 hA1_4
    · exact hA1_r0 hA1_5
  -- Pick TWO distinct nonzero `s₁ ≠ s₂` with `a_s s₁ 2 ≠ 0` and `a_s s₂ 2 ≠ 0`!
  have hex_two : ∃ s₁ s₂ : K, s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₁ ≠ s₂ ∧ a_s s₁ 2 ≠ 0 ∧ a_s s₂ 2 ≠ 0 := by
    -- Among `{1, 2, 3}`, at most one satisfies `A0 2 + s⁻¹ * A1 2 = 0`!
    have h12 : (1 : K) ≠ 2 := by norm_num
    have h13 : (1 : K) ≠ 3 := by norm_num
    have h23 : (2 : K) ≠ 3 := by norm_num
    have h3ne : (3 : K) ≠ 0 := by norm_num
    have hdiff_ne (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
        (h1 : a_s u 2 = 0) (h2 : a_s v 2 = 0) : False := by
      dsimp only [a_s] at h1 h2
      have hd : (u⁻¹ - v⁻¹) * A1 2 = 0 := by linear_combination h1 - h2
      have hinv : u⁻¹ - v⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (inv_injective h))
      exact mul_ne_zero hinv hA1_2 hd
    by_cases ha1 : a_s 1 2 = 0
    · exact ⟨2, 3, two_ne_zero, h3ne, h23, fun h ↦ hdiff_ne 1 2 one_ne_zero two_ne_zero h12 ha1 h,
        fun h ↦ hdiff_ne 1 3 one_ne_zero h3ne h13 ha1 h⟩
    · by_cases ha2 : a_s 2 2 = 0
      · exact ⟨1, 3, one_ne_zero, h3ne, h13, ha1, fun h ↦ hdiff_ne 2 3 two_ne_zero h3ne h23 ha2 h⟩
      · exact ⟨1, 2, one_ne_zero, two_ne_zero, h12, ha1, ha2⟩
  obtain ⟨s₁, s₂, hs₁, hs₂, hs₁₂, ha1_2, ha2_2⟩ := hex_two
  -- If either `a_s s₁` or `a_s s₂` is off the 1-parameter special locus, killed immediately!
  by_cases hsp₁ : a_s s₁ 0 = 0 ∧ a_s s₁ 3 = 0 ∧ a_s s₁ 4 = 0 ∧
      a_s s₁ 5 * g 0 = a_s s₁ 2 * g 2 ∧ a_s s₁ 1 * g 3 = a_s s₁ 2 * g 2
  · by_cases hsp₂ : a_s s₂ 0 = 0 ∧ a_s s₂ 3 = 0 ∧ a_s s₂ 4 = 0 ∧
        a_s s₂ 5 * g 0 = a_s s₂ 2 * g 2 ∧ a_s s₂ 1 * g 3 = a_s s₂ 2 * g 2
    · -- BOTH on 1-param special locus with `a_s s₁ 2 ≠ a_s s₂ 2` → `topAt_eq_zero_of_two_nonprop_codim1`!
      have hne_a2 : a_s s₁ 2 ≠ a_s s₂ 2 := by
        intro heq; dsimp only [a_s] at heq
        have hd : (s₁⁻¹ - s₂⁻¹) * A1 2 = 0 := by linear_combination heq
        exact mul_ne_zero (sub_ne_zero.mpr fun h ↦ hs₁₂ (inv_injective h)) hA1_2 hd
      have hu_sing1 (s : K) (hsp : a_s s 0 = 0 ∧ a_s s 3 = 0 ∧ a_s s 4 = 0 ∧
          a_s s 5 * g 0 = a_s s 2 * g 2 ∧ a_s s 1 * g 3 = a_s s 2 * g 2) :
          uCov15N1 g (a_s s) (singV 1) = -(a_s s 2 * g 2) := by
        have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
        have hs13 := w3Spill_eq_lookup_pn1 (a_s s) ![true, false, true, false, false] 3 ![none, some 5, none, some 4] (by decide)
        have hs10 := w3Spill_eq_lookup_pn1 (a_s s) ![true, false, true, false, false] 0 ![some 5, none, some 4, some 4] (by decide)
        unfold uCov15N1
        rw [ite_eq_right (by decide), ite_eq_left rfl, Fin.sum_univ_def, hfr10]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          vw2Vec, hs13, hs10, Option.elim]
        dsimp [uCov10, T10, A10Mat, A10MatInv]
        have h5 : a_s s 5 = a_s s 2 * g 2 / g 0 := eq_div_of_mul_eq hg_val0 hsp.2.2.2.1
        rw [hg_val1, hsp.2.2.1, h5]; field_simp [hg_val0, hg_val2, hg_val3]; ring
      have hu_lag3 (s : K) : uCov15N1 g (a_s s) (lagW3 3) = g 3 := by
        rw [show lagW3 3 = w23V 9 from rfl, uCov15N1_apply_w23V]; rfl
      let u_sep : Vertex 4 → K :=
        Pi.single (singV 1) (g 3) + Pi.single (lagW3 3) (a_s s₁ 2 * g 2)
      have hdot_sep (s : K) (hsp : a_s s 0 = 0 ∧ a_s s 3 = 0 ∧ a_s s 4 = 0 ∧
          a_s s 5 * g 0 = a_s s 2 * g 2 ∧ a_s s 1 * g 3 = a_s s 2 * g 2) :
          ∑ r : Vertex 4, uCov15N1 g (a_s s) r * u_sep r =
            (a_s s₁ 2 - a_s s 2) * g 2 * g 3 := by
        have hne : (singV 1 : Vertex 4) ≠ lagW3 3 := by decide
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (singV 1)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (lagW3 3)⟩)]
        have hrest : ∑ r ∈ (Finset.univ.erase (singV 1)).erase (lagW3 3),
            uCov15N1 g (a_s s) r * u_sep r = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr1 : r ≠ singV 1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          have hr3 : r ≠ lagW3 3 := Finset.ne_of_mem_erase hr
          dsimp only [u_sep, Pi.add_apply]
          rw [Pi.single_eq_of_ne hr1, Pi.single_eq_of_ne hr3, add_zero, mul_zero]
        rw [hrest, add_zero]
        dsimp only [u_sep, Pi.add_apply]
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm, Pi.single_eq_same,
          add_zero, zero_add, hu_sing1 s hsp, hu_lag3 s]; ring
      have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn R) i l = 0 := fun i l ↦
        crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMAR) hCR.consistent i l
      obtain ⟨c, hc⟩ := topAt_eq_zero_of_two_nonprop_codim1 hMAR hcross (pderiv_top4V_ne_zero_aw3 hCR)
        U hA_U hB_U (b_s s₁) (b_s s₂) (hreg_s s₁ hs₁) (hreg_s s₂ hs₂)
        (fun i _ ↦ hU_s s₁ hs₁ i) (fun i _ ↦ hU_s s₂ hs₂ i)
        (fun _ hi ↦ surj_n1 R (b_s s₁) (a_s s₁) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s₁ hs₁) hi)
        (fun _ hi ↦ surj_n1 R (b_s s₂) (a_s s₂) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s₂ hs₂) hi)
        (uCov15N1 g (a_s s₁)) (uCov15N1 g (a_s s₂)) (uCov15N1_top _ _) (uCov15N1_top _ _)
        (uCov15N1_codim1 R (b_s s₁) (a_s s₁) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s₁ hs₁) ⟨2, ha1_2⟩)
        (uCov15N1_codim1 R (b_s s₂) (a_s s₂) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s₂ hs₂) ⟨2, ha2_2⟩)
        ⟨u_sep, by rw [hdot_sep s₁ hsp₁]; ring,
          by rw [hdot_sep s₂ hsp₂]; exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne_a2) hg_val2) hg_val3⟩
        ⟨lagW3 3, by rw [hu_lag3 s₁]; exact hg_val3⟩
      exact false_of_topAt_eq_zero hCR c hc
    · exact false_of_n1_off_special_locus hCR (b_s s₂) (hreg_s s₂ hs₂) U (hU_s s₂ hs₂) hA_U hB_U
        (a_s s₂) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s₂ hs₂) hsp₂
  · exact false_of_n1_off_special_locus hCR (b_s s₁) (hreg_s s₁ hs₁) U (hU_s s₁ hs₁) hA_U hB_U
      (a_s s₁) g hg_val1 hg_val0 hg_val2 hg_val3 (hW23_s s₁ hs₁) hsp₁

/-! ### 4. Unconditional `Dr` Data Extraction (`S1N1 = {0, 3, 4}` Only) & Dual-Coordinate Kill -/

private theorem degreeOf_eq_zero_of_lowEta_34_eq [Infinite K]
    {F : MvPolynomial (Vertex 4) K} (hF_top : F.degreeOf top4V = 0)
    (heq : ∀ η : Vertex 5 → K, eval (lowEta η 3) F = eval (lowEta η 4) F)
    (v₀ : Vertex 4) (hv3 : v₀ 3 = true) : F.degreeOf v₀ = 0 := by
  by_cases hvt : v₀ = top4V
  · subst hvt; exact hF_top
  refine Nat.eq_zero_of_le_zero ?_
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
  by_contra hpos
  have hv₀_mem : v₀ ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
  -- Polynomial identity `aeval (sub 3) F = aeval (sub 4) F`, where `s.mapDomain (insertNth 4 false)` is NOT in `range (insertNth 3 false)`!
  let sub (m : Fin 5) (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
    if v = top4V then 0 else X (Fin.insertNth m false v)
  have hev_sub (m : Fin 5) (η : Vertex 5 → K) (G : MvPolynomial (Vertex 4) K) :
      eval η (aeval (sub m) G) = eval (lowEta η m) G := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p u ih =>
      simp only [map_mul, aeval_X, eval_X, ih]; congr 1
      dsimp only [sub, lowEta]; split_ifs <;> simp
  have hpoly : aeval (sub 3) F = aeval (sub 4) F :=
    MvPolynomial.funext fun η ↦ by rw [hev_sub 3 η F, hev_sub 4 η F, heq η]
  have hinj (m : Fin 5) : Function.Injective (Fin.insertNth (α := fun _ ↦ Bool) m false) := by
    intro u₁ u₂ h; funext k; have h' := congrArg (Fin.removeNth m) h; simpa using congrFun h' k
  have hcf_sub (m : Fin 5) (t₅ : Vertex 5 →₀ ℕ) :
      (aeval (sub m) F).coeff t₅ =
        ∑ t ∈ F.support, if Finsupp.mapDomain (Fin.insertNth m false) t = t₅ then F.coeff t else 0 := by
    conv_lhs => rw [F.as_sum, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_top : t top4V = 0 := by
      have := monomial_le_degreeOf top4V ht; omega
    have hmon : aeval (sub m) (monomial t (F.coeff t)) =
        monomial (Finsupp.mapDomain (Fin.insertNth m false) t) (F.coeff t) := by
      rw [MvPolynomial.monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.monomial_eq, Finsupp.prod, map_prod,
        Finsupp.prod_mapDomain_index_inj (hinj m), Finsupp.prod]
      congr 1; refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hu_top : u ≠ top4V := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hu ht_top
      rw [map_pow, aeval_X]; dsimp only [sub]; rw [ite_eq_right hu_top]
    rw [hmon, coeff_monomial]
  let s₅ : Vertex 5 →₀ ℕ := Finsupp.mapDomain (Fin.insertNth (4 : Fin 5) false) s
  have hcf := congrArg (fun P : MvPolynomial (Vertex 5) K ↦ P.coeff s₅) hpoly
  rw [hcf_sub 3 s₅, hcf_sub 4 s₅] at hcf
  have h3_zero : ∑ t ∈ F.support,
      (if Finsupp.mapDomain (Fin.insertNth (3 : Fin 5) false) t = s₅ then F.coeff t else 0) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun heq' ↦ ?_
    let u₀ : Vertex 5 := Fin.insertNth 4 false v₀
    have hu₀_pos : s₅ u₀ ≠ 0 := by
      dsimp only [s₅, u₀]; rw [Finsupp.mapDomain_apply_of_injective (hinj 4)]
      exact Finsupp.mem_support_iff.mp hv₀_mem
    have hu₀_3 : u₀ 3 = true :=
      (by decide : ∀ v : Vertex 4, v 3 = true → (Fin.insertNth (α := fun _ ↦ Bool) (4 : Fin 5) false v) 3 = true) v₀ hv3
    have hnotmem : u₀ ∉ Set.range (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false) := by
      rintro ⟨v, hv⟩; have := congrFun hv 3
      rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hu₀_3] at this; exact Bool.noConfusion this
    have hlhs0 : Finsupp.mapDomain (Fin.insertNth (3 : Fin 5) false) t u₀ = 0 := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply]
      exact Finset.sum_eq_zero fun v _ ↦ Finsupp.single_eq_of_ne fun h ↦ hnotmem ⟨v, h.symm⟩
    have hval := congrFun (congrArg DFunLike.coe heq') u₀
    rw [hlhs0] at hval; exact hu₀_pos hval.symm
  have h4_eq : ∑ t ∈ F.support,
      (if Finsupp.mapDomain (Fin.insertNth (4 : Fin 5) false) t = s₅ then F.coeff t else 0) = F.coeff s := by
    rw [Finset.sum_eq_single s]
    · exact ite_eq_left rfl
    · intro t _ hts; exact ite_eq_right fun h ↦ hts (Finsupp.mapDomain_injective (hinj 4) h)
    · intro h; exact absurd hs h
  rw [h3_zero, h4_eq] at hcf
  exact mem_support_iff.mp hs hcf.symm

private theorem eval_tauUp_uCov15N1_special (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (ha0 : a 0 = 0) (ha3 : a 3 = 0) (ha4 : a 4 = 0)
    (ha5 : a 5 * g 0 = a 2 * g 2) (ha1 : a 1 * g 3 = a 2 * g 2)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (i : Fin 5) (η : Vertex 5 → K) :
    eval (tauUp R b η i) (linFormV (uCov15N1 g a)) =
      eval (tauUp R b η 0) (linFormV (uCov15N1 g a)) := by
  have hu_sing (p : Fin 4) : uCov15N1 g a (singV p) = if p = 1 then -(a 2 * g 2) else 0 := by
    have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    have h5' : a 5 = a 2 * g 2 / g 0 := eq_div_of_mul_eq h0 ha5
    have hs03 := w3Spill_eq_lookup_pn1 a ![true, true, false, false, false] 3 ![none, none, some 5, some 5] (by decide)
    have hs00 := w3Spill_eq_lookup_pn1 a ![true, true, false, false, false] 0 ![none, some 5, some 5, some 5] (by decide)
    have hs13 := w3Spill_eq_lookup_pn1 a ![true, false, true, false, false] 3 ![none, some 5, none, some 4] (by decide)
    have hs10 := w3Spill_eq_lookup_pn1 a ![true, false, true, false, false] 0 ![some 5, none, some 4, some 4] (by decide)
    have hs24 := w3Spill_eq_lookup_pn1 a ![true, false, false, true, false] 4 ![none, some 4, some 4, none] (by decide)
    have hs20 := w3Spill_eq_lookup_pn1 a ![true, false, false, true, false] 0 ![some 4, some 4, none, some 3] (by decide)
    have hs33 := w3Spill_eq_lookup_pn1 a ![true, false, false, false, true] 3 ![none, some 3, some 3, none] (by decide)
    have hs30 := w3Spill_eq_lookup_pn1 a ![true, false, false, false, true] 0 ![some 3, some 3, some 3, none] (by decide)
    fin_cases p
    · change uCov15N1 g a (singV 0) = 0; unfold uCov15N1
      rw [ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs03, hs00, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, h5']; field_simp [h0, h2, h3]; ring
    · change uCov15N1 g a (singV 1) = -(a 2 * g 2); unfold uCov15N1
      rw [ite_eq_right (by decide), ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs13, hs10, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, ha4, h5']; field_simp [h0, h2, h3]; ring
    · change uCov15N1 g a (singV 2) = 0; unfold uCov15N1
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs24, hs20, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, ha3, ha4]; field_simp [h0, h2, h3]; ring
    · change uCov15N1 g a (singV 3) = 0; unfold uCov15N1
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs33, hs30, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, ha3]; field_simp [h0, h2, h3]; ring
  have hev_m (m : Fin 5) :
      eval (tauUp R b η m) (linFormV (uCov15N1 g a)) =
        -(a 2 * g 2) * tauUp R b η m (singV 1) +
        ∑ k : Fin 10, uCov10 g k * tauUp R b η m (w23V k) := by
    rw [eval_linFormV]
    have hpart : (Finset.univ : Finset (Vertex 4)) =
        ({bot4V, top4V} ∪ Finset.univ.image singV) ∪ Finset.univ.image w23V := by decide
    have hd1 : Disjoint ({bot4V, top4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
        (Finset.univ.image w23V) := by decide
    have hd2 : Disjoint ({bot4V, top4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
    have h01 : ∑ u ∈ ({bot4V, top4V} : Finset (Vertex 4)), uCov15N1 g a u * tauUp R b η m u = 0 := by
      rw [Finset.sum_pair (by decide : bot4V ≠ top4V), uCov15N1_bot, uCov15N1_top]; ring
    have h02 : ∑ u ∈ Finset.univ.image singV, uCov15N1 g a u * tauUp R b η m u =
        -(a 2 * g 2) * tauUp R b η m (singV 1) := by
      rw [Finset.sum_image (fun p _ q _ h ↦ by revert p q h; decide), Fin.sum_univ_four]
      simp [hu_sing]
    rw [h01, h02, zero_add, Finset.sum_image (fun j _ k _ h ↦ w23V_injective h)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [uCov15N1_apply_w23V]
  rw [hev_m i, hev_m 0]
  have htau_le2 (m : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
      tauUp R b η m v = η (Fin.insertNth m true v) := by
    have hlt4 : Cube.weight (Fin.insertNth m true v : Vertex 5) < 4 := by revert m v hv; decide
    unfold tauUp; rw [ite_eq_left hlt4]
  have h1' : a 1 = a 2 * g 2 / g 3 := eq_div_of_mul_eq h3 ha1
  have h5' : a 5 = a 2 * g 2 / g 0 := eq_div_of_mul_eq h0 ha5
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [Fin.sum_univ_def, hfr10, Fin.sum_univ_def, hfr10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, w23V]
  simp only [htau_le2 _ (singV 1) (by decide), htau_le2 _ (w2V 0) (by decide),
    htau_le2 _ (w2V 1) (by decide), htau_le2 _ (w2V 2) (by decide),
    htau_le2 _ (w2V 3) (by decide), htau_le2 _ (w2V 4) (by decide),
    htau_le2 _ (w2V 5) (by decide), hW23, Fin.sum_univ_six, Fin.sum_univ_four,
    insertNth_eq_ins5_pn1]
  dsimp [uCov10]
  rw [hg1, ha0, ha3, ha4, h1', h5']
  fin_cases i
  · rfl
  · simp [ins5_pn1, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring
  · simp [ins5_pn1, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring
  · simp [ins5_pn1, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring
  · simp [ins5_pn1, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring

set_option maxHeartbeats 1600000 in
/-- **Pure `S1N1 = {0, 3, 4}` Classification when ONE Partial Vanishes:**
if `P ∈ K[Fin 10]` is nonzero, multiaffine, homogeneous of degree `d`, semi-invariant under
`T10Poly g i j` for `i, j ∈ S1N1 = {0, 3, 4}`, and satisfies `pderiv k₀ P = 0` for SOME `k₀ : Fin 10`,
then `H9 = uCov10(g)⊥` kills `grad P`, so by multiaffinity and Euler's identity
`P = C α` (`d = 0`) OR `P = C α * P1Poly g` (`d = 1`)! -/
private theorem multiaffine_S1N1_semiInv_of_pderiv_eq_zero [CharZero K]
    {g : Fin 4 → K} (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {d : ℕ}
    (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hTsemi : ∀ i ∈ S1N1, ∀ j ∈ S1N1, aeval (T10Poly g i j) P = C (c i / c j) * P)
    (k₀ : Fin 10) (hpk0 : pderiv k₀ P = 0) :
    (d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) := by
  have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  -- Linearity & invertibility of `T10Poly g i j` on `S1N1`:
  have hT_exp {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) (v : Fin 10 → K) (a : Fin 10) :
      T10 g i j v a = ∑ k : Fin 10, v k * T10 g i j (e10 k) a := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hi (by decide) | exact absurd hj (by decide) |
      (rw [Fin.sum_univ_def, hfr10];
       simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero];
       fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> ring)
  have hT_inv {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) (F : MvPolynomial (Fin 10) K) :
      aeval (T10Poly g j i) (aeval (T10Poly g i j) F) = F := by
    refine MvPolynomial.funext fun w ↦ ?_
    have hev (i' j' : Fin 5) (hi' : i' ∈ S1N1) (hj' : j' ∈ S1N1) (w' : Fin 10 → K) (a : Fin 10) :
        eval w' (T10Poly g i' j' a) = T10 g i' j' w' a := by
      unfold T10Poly linPoly10
      rw [map_sum]; simp only [map_mul, eval_C, eval_X]
      rw [hT_exp hi' hj' w' a]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [eval_aeval_aw3]
    have h1' : (fun a ↦ eval w (T10Poly g j i a)) = T10 g j i w := funext (hev j i hj hi w)
    rw [h1', eval_aeval_aw3]
    have h2' : (fun a ↦ eval (T10 g j i w) (T10Poly g i j a)) = T10 g i j (T10 g j i w) :=
      funext (hev i j hi hj _)
    rw [h2']
    have hcomp : T10 g i j (T10 g j i w) = w := by
      unfold T10
      rw [A10MatInv_A10Mat_n1 hg1 h0 h2 h3 hj, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hi]
    rw [hcomp]
  -- Submodule `V := {v | ∑ a, C (v a) * pderiv a P = 0}` closed under `T10 g i j` (`i, j ∈ S1N1`)!
  let V : Submodule K (Fin 10 → K) :=
    { carrier := {v | ∑ a : Fin 10, C (v a) * pderiv a P = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        show ∑ a : Fin 10, C (u a + v a) * pderiv a P = 0
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
        rw [hu, hv, add_zero]
      smul_mem' := fun r {v} hv ↦ by
        show ∑ a : Fin 10, C (r * v a) * pderiv a P = 0
        simp_rw [map_mul, mul_assoc, ← Finset.mul_sum]
        rw [hv, mul_zero] }
  have hT {v : Fin 10 → K} (hv : v ∈ V) {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) :
      T10 g i j v ∈ V := by
    change ∑ a : Fin 10, C (T10 g i j v a) * pderiv a P = 0
    have hsum_k (k : Fin 10) :
        ∑ a : Fin 10, C (T10 g i j (e10 k) a) * pderiv a P =
          C (c i / c j) * aeval (T10Poly g j i) (pderiv k P) := by
      have h1 := congrArg (pderiv k) (hTsemi i hi j hj)
      rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        T10Poly, pderiv_aeval_linPoly10] at h1
      have hpull := congrArg (aeval (T10Poly g j i)) h1
      rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_sum] at hpull
      refine Eq.trans ?_ hpull
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
      change C (T10 g i j (e10 k) a) * pderiv a P =
        C (T10 g i j (e10 k) a) * aeval (T10Poly g j i) (aeval (T10Poly g i j) (pderiv a P))
      rw [hT_inv hi hj]
    have hLHS : ∑ a : Fin 10, C (T10 g i j v a) * pderiv a P =
        ∑ k : Fin 10, C (v k) * (∑ a : Fin 10, C (T10 g i j (e10 k) a) * pderiv a P) := by
      simp_rw [hT_exp hi hj v, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hLHS]
    simp_rw [hsum_k]
    have hRHS : ∑ k : Fin 10, C (v k) * (C (c i / c j) * aeval (T10Poly g j i) (pderiv k P)) =
        C (c i / c j) * aeval (T10Poly g j i) (∑ k : Fin 10, C (v k) * pderiv k P) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; ring
    rw [hRHS, hv, map_zero, mul_zero]
  have hsmul_inv {α : K} (hα : α ≠ 0) {v : Fin 10 → K} (hv : α • v ∈ V) : v ∈ V := by
    have := V.smul_mem α⁻¹ hv; rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this
  have hek0 : e10 k₀ ∈ V := by
    change ∑ a : Fin 10, C (e10 k₀ a) * pderiv a P = 0
    rw [Finset.sum_eq_single k₀]
    · have h1 : (e10 k₀ k₀ : K) = 1 := by fin_cases k₀ <;> rfl
      rw [h1, map_one, one_mul, hpk0]
    · intro a _ ha
      have h0' : (e10 k₀ a : K) = 0 := by fin_cases k₀ <;> fin_cases a <;> first | exact absurd rfl ha | rfl
      rw [h0', map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  -- Same 9 basis vectors of `H9` as in `H9_sub_kerImgClosure_n1`!
  let b1 : Fin 10 → K := e10 1 + g 2 • e10 6
  let b2 : Fin 10 → K := e10 2 + g 3 • e10 6
  let b5 : Fin 10 → K := g 0 • e10 5 + (g 2 * g 3) • e10 6
  let b8 : Fin 10 → K := g 2 • e10 6 - g 0 • e10 8
  let b9 : Fin 10 → K := g 3 • e10 6 - g 0 • e10 9
  let v59 : Fin 10 → K := e10 5 + g 2 • e10 9
  let v29 : Fin 10 → K := e10 2 + g 0 • e10 9
  have h_e7_to_e4 (h : e10 7 ∈ V) : e10 4 ∈ V := by
    have h1 := V.sub_mem (hT h hS3 hS4) h
    have heq : T10 g 3 4 (e10 7) - e10 7 = (g 3)⁻¹ • e10 4 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10, hg1] <;> (try field_simp [h3]) <;> ring
    rw [heq] at h1; exact hsmul_inv (inv_ne_zero h3) h1
  have h_b1_to_e4 (h : b1 ∈ V) : e10 4 ∈ V := by
    have h1 := hT h hS3 hS0
    have heq : T10 g 3 0 b1 = g 2 • e10 7 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, e10, hg1] <;> (try field_simp [h0]) <;> ring
    rw [heq] at h1; exact h_e7_to_e4 (hsmul_inv h2 h1)
  have h_b2_to_e4 (h : b2 ∈ V) : e10 4 ∈ V := by
    have h1 := hT h hS4 hS0
    have heq : T10 g 4 0 b2 = g 3 • e10 7 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b2, e10, hg1] <;> (try field_simp [h0]) <;> ring
    rw [heq] at h1; exact h_e7_to_e4 (hsmul_inv h3 h1)
  have h_e3_to_e4 (h : e10 3 ∈ V) : e10 4 ∈ V := by
    have h1 := hT h hS3 hS0
    have heq : T10 g 3 0 (e10 3) = (-(g 2 / g 0)) • b1 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, e10, hg1] <;> (try field_simp [h0]) <;> ring
    rw [heq] at h1; exact h_b1_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero h2 h0)) h1)
  have h_e0_to_e4 (h : e10 0 ∈ V) : e10 4 ∈ V := by
    have h1 := hT h hS3 hS0
    have heq : T10 g 3 0 (e10 0) = e10 3 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10, hg1]
    rw [heq] at h1; exact h_e3_to_e4 h1
  have h_v59_to_e4 (h : v59 ∈ V) : e10 4 ∈ V := by
    have h1 := hT h hS4 hS0
    have heq : T10 g 4 0 v59 = (-(g 3 / g 0)) • b2 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, v59, b2, e10, hg1] <;> (try field_simp [h0]) <;> ring
    rw [heq] at h1; exact h_b2_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h0)) h1)
  have h_v29_to_e4 (h : v29 ∈ V) : e10 4 ∈ V := by
    have h1 := hT h hS4 hS0
    have heq : T10 g 4 0 v29 = (-(g 3 / g 0)) • e10 0 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, v29, e10, hg1] <;> (try field_simp [h0]) <;> ring
    rw [heq] at h1; exact h_e0_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h0)) h1)
  have h_e2_to_e4 (h : e10 2 ∈ V) : e10 4 ∈ V := by
    have h1 := V.sub_mem (hT h hS3 hS0) (hT h hS4 hS0)
    have heq : T10 g 3 0 (e10 2) - T10 g 4 0 (e10 2) = e10 4 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10, hg1] <;> (try field_simp [h0]) <;> ring
    rwa [heq] at h1
  -- All 10 choices of `k₀` yield `e10 4 ∈ V`!
  have he4 : e10 4 ∈ V := by
    fin_cases k₀
    · exact h_e0_to_e4 hek0
    · change e10 1 ∈ V at hek0
      have h1 := V.sub_mem (hT hek0 hS3 hS4) hek0
      have heq : T10 g 3 4 (e10 1) - e10 1 = (-(g 0 / g 3)) • v59 := by
        funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, v59, e10, hg1] <;> (try field_simp [h3]) <;> ring
      rw [heq] at h1; exact h_v59_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero h0 h3)) h1)
    · exact h_e2_to_e4 hek0
    · exact h_e3_to_e4 hek0
    · exact hek0
    · change e10 5 ∈ V at hek0
      by_cases h23 : g 2 + g 3 = 0
      · have hg2 : g 2 = -g 3 := by linear_combination h23
        have h1 := hT hek0 hS3 hS0
        have heq : T10 g 3 0 (e10 5) = (-(g 3 / g 0)) • e10 2 := by
          funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10, hg1, hg2] <;>
            (try field_simp [h0]) <;> ring
        rw [heq] at h1; exact h_e2_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h0)) h1)
      · have h1 := V.sub_mem (hT hek0 hS3 hS4) hek0
        have heq : T10 g 3 4 (e10 5) - e10 5 = (-((g 2 + g 3) / g 3)) • v59 := by
          funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, v59, e10, hg1] <;> (try field_simp [h3]) <;> ring
        rw [heq] at h1; exact h_v59_to_e4 (hsmul_inv (neg_ne_zero.mpr (div_ne_zero h23 h3)) h1)
    · change e10 6 ∈ V at hek0
      have h1 := V.sub_mem (hT hek0 hS3 hS4) hek0
      have heq : T10 g 3 4 (e10 6) - e10 6 = (g 3)⁻¹ • v29 := by
        funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, v29, e10, hg1] <;> (try field_simp [h3]) <;> ring
      rw [heq] at h1; exact h_v29_to_e4 (hsmul_inv (inv_ne_zero h3) h1)
    · exact h_e7_to_e4 hek0
    · change e10 8 ∈ V at hek0
      have h1 := V.sub_mem (hT hek0 hS3 hS4) hek0
      have heq : T10 g 3 4 (e10 8) - e10 8 = (g 3)⁻¹ • v59 := by
        funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, v59, e10, hg1] <;> (try field_simp [h3]) <;> ring
      rw [heq] at h1; exact h_v59_to_e4 (hsmul_inv (inv_ne_zero h3) h1)
    · change e10 9 ∈ V at hek0
      have h1 := V.sub_mem (hT hek0 hS3 hS0) hek0
      have heq : T10 g 3 0 (e10 9) - e10 9 = (g 0)⁻¹ • b2 := by
        funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b2, e10, hg1] <;> (try field_simp [h0]) <;> ring
      rw [heq] at h1; exact h_b2_to_e4 (hsmul_inv (inv_ne_zero h0) h1)
  -- Generate all 9 basis vectors of `H9` in `V`!
  have hb1 : b1 ∈ V := by
    have h1 := hT he4 hS4 hS0
    have heq : T10 g 4 0 (e10 4) = (-(g 3 / g 0)) • b1 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, e10, hg1] <;> (try field_simp [h0]) <;> ring
    rw [heq] at h1; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h3 h0)) h1
  have he7 : e10 7 ∈ V := by
    have h1 := hT hb1 hS3 hS0
    have heq : T10 g 3 0 b1 = g 2 • e10 7 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, e10, hg1] <;> (try field_simp [h0]) <;> ring
    rw [heq] at h1; exact hsmul_inv h2 h1
  have he3 : e10 3 ∈ V := by
    have h1 := hT hb1 hS0 hS3
    have heq : T10 g 0 3 b1 = (-(g 0 / g 2)) • e10 3 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, e10, hg1] <;> (try field_simp [h2]) <;> ring
    rw [heq] at h1; exact hsmul_inv (neg_ne_zero.mpr (div_ne_zero h0 h2)) h1
  have he0 : e10 0 ∈ V := by
    have h1 := hT he3 hS0 hS3
    have heq : T10 g 0 3 (e10 3) = e10 0 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, e10, hg1]
    rwa [heq] at h1
  have hb2 : b2 ∈ V := by
    have h1 := hT he7 hS0 hS4
    have heq : T10 g 0 4 (e10 7) = (g 3)⁻¹ • b2 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b2, e10, hg1] <;> (try field_simp [h3]) <;> ring
    rw [heq] at h1; exact hsmul_inv (inv_ne_zero h3) h1
  have hb8 : b8 ∈ V := by
    have h1 := hT he7 hS3 hS0
    have heq : T10 g 3 0 (e10 7) = (g 0)⁻¹ • (b1 - b8) := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, b8, e10, hg1] <;> (try field_simp [h0]) <;> ring
    rw [heq] at h1
    have hsub := hsmul_inv (inv_ne_zero h0) h1
    have h2' := V.sub_mem hb1 hsub
    rwa [sub_sub_cancel] at h2'
  have hb9 : b9 ∈ V := by
    have h1 := hT hb2 hS4 hS3
    have heq : T10 g 4 3 b2 = b9 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b2, b9, e10, hg1] <;> (try field_simp [h2, h3]) <;> ring
    rwa [heq] at h1
  have hb5 : b5 ∈ V := by
    have h1 := V.sub_mem (hT hb1 hS4 hS3) hb1
    have heq : T10 g 4 3 b1 - b1 = b2 - (g 2)⁻¹ • b5 := by
      funext k; fin_cases k <;> simp [T10, A10Mat, A10MatInv, b1, b2, b5, e10, hg1, h2] <;> (try field_simp [h2]) <;> ring
    rw [heq] at h1; have h2' := V.sub_mem hb2 h1; rw [sub_sub_cancel] at h2'
    exact hsmul_inv (inv_ne_zero h2) h2'
  -- Read off all 10 partial derivatives of `P` as multiples of `pderiv 6 P`!
  have hread (v : Fin 10 → K) (hv : v ∈ V) :
      C (v 0) * pderiv 0 P + C (v 1) * pderiv 1 P + C (v 2) * pderiv 2 P + C (v 3) * pderiv 3 P +
        C (v 4) * pderiv 4 P + C (v 5) * pderiv 5 P + C (v 6) * pderiv 6 P + C (v 7) * pderiv 7 P +
        C (v 8) * pderiv 8 P + C (v 9) * pderiv 9 P = 0 := by
    change ∑ a : Fin 10, C (v a) * pderiv a P = 0 at hv
    rw [Fin.sum_univ_def, hfr10] at hv
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hv
    linear_combination hv
  have hp0 : pderiv 0 P = 0 := by
    have h := hread (e10 0) he0; dsimp [e10] at h; simp only [map_zero, zero_mul, one_mul, add_zero] at h; exact h
  have hp3 : pderiv 3 P = 0 := by
    have h := hread (e10 3) he3; dsimp [e10] at h; simp only [map_zero, zero_mul, one_mul, add_zero, zero_add] at h; exact h
  have hp4 : pderiv 4 P = 0 := by
    have h := hread (e10 4) he4; dsimp [e10] at h; simp only [map_zero, zero_mul, one_mul, add_zero, zero_add] at h; exact h
  have hp7 : pderiv 7 P = 0 := by
    have h := hread (e10 7) he7; dsimp [e10] at h; simp only [map_zero, zero_mul, one_mul, add_zero, zero_add] at h; exact h
  have hp1 : pderiv 1 P = C (-g 2) * pderiv 6 P := by
    have h := hread b1 hb1; dsimp [b1, e10] at h; simp only [mul_zero, mul_one, add_zero, zero_add, map_zero, map_one, zero_mul, one_mul] at h
    rw [map_neg]; linear_combination h
  have hp2 : pderiv 2 P = C (-g 3) * pderiv 6 P := by
    have h := hread b2 hb2; dsimp [b2, e10] at h; simp only [mul_zero, mul_one, add_zero, zero_add, map_zero, map_one, zero_mul, one_mul] at h
    rw [map_neg]; linear_combination h
  have hp5 : pderiv 5 P = C (-(g 2 * g 3 / g 0)) * pderiv 6 P := by
    have h := hread b5 hb5; dsimp [b5, e10] at h; simp only [mul_zero, mul_one, add_zero, zero_add, map_zero, zero_mul] at h
    have hmul : C (g 0) * (pderiv 5 P - C (-(g 2 * g 3 / g 0)) * pderiv 6 P) = 0 := by
      have hc : (C (g 0) : MvPolynomial (Fin 10) K) * C (-(g 2 * g 3 / g 0)) = -C (g 2 * g 3) := by
        rw [← map_mul, ← map_neg]; congr 1; field_simp [h0]
      linear_combination h - pderiv 6 P * hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mt C_eq_zero.mp h0))
  have hp8 : pderiv 8 P = C (g 2 / g 0) * pderiv 6 P := by
    have h := hread b8 hb8; dsimp [b8, e10] at h; simp only [mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, map_zero, map_neg, zero_mul] at h
    have hmul : C (g 0) * (pderiv 8 P - C (g 2 / g 0) * pderiv 6 P) = 0 := by
      have hc : (C (g 0) : MvPolynomial (Fin 10) K) * C (g 2 / g 0) = C (g 2) := by rw [← map_mul]; congr 1; field_simp [h0]
      linear_combination -h - pderiv 6 P * hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mt C_eq_zero.mp h0))
  have hp9 : pderiv 9 P = C (g 3 / g 0) * pderiv 6 P := by
    have h := hread b9 hb9; dsimp [b9, e10] at h; simp only [mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, map_zero, map_neg, zero_mul] at h
    have hmul : C (g 0) * (pderiv 9 P - C (g 3 / g 0) * pderiv 6 P) = 0 := by
      have hc : (C (g 0) : MvPolynomial (Fin 10) K) * C (g 3 / g 0) = C (g 3) := by rw [← map_mul]; congr 1; field_simp [h0]
      linear_combination -h - pderiv 6 P * hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mt C_eq_zero.mp h0))
  -- By multiaffinity (`pderiv 6 (pderiv 6 P) = 0`), ALL 10 partials of `pderiv 6 P` vanish → `pderiv 6 P = C β`!
  have hpd66 : pderiv 6 (pderiv 6 P) = 0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (degreeOf_pderiv_self_eq_zero_bt (hMA 6))
  have hpd6_all (k : Fin 10) : pderiv k (pderiv 6 P) = 0 := by
    rw [pderiv_comm_s1b k 6 P]
    fin_cases k
    · change pderiv 6 (pderiv 0 P) = 0; rw [hp0, map_zero]
    · change pderiv 6 (pderiv 1 P) = 0
      rw [hp1, Derivation.leibniz, pderiv_C]; simp only [smul_eq_mul, mul_zero, add_zero, hpd66]
    · change pderiv 6 (pderiv 2 P) = 0
      rw [hp2, Derivation.leibniz, pderiv_C]; simp only [smul_eq_mul, mul_zero, add_zero, hpd66]
    · change pderiv 6 (pderiv 3 P) = 0; rw [hp3, map_zero]
    · change pderiv 6 (pderiv 4 P) = 0; rw [hp4, map_zero]
    · change pderiv 6 (pderiv 5 P) = 0
      rw [hp5, Derivation.leibniz, pderiv_C]; simp only [smul_eq_mul, mul_zero, add_zero, hpd66]
    · exact hpd66
    · change pderiv 6 (pderiv 7 P) = 0; rw [hp7, map_zero]
    · change pderiv 6 (pderiv 8 P) = 0
      rw [hp8, Derivation.leibniz, pderiv_C]; simp only [smul_eq_mul, mul_zero, add_zero, hpd66]
    · change pderiv 6 (pderiv 9 P) = 0
      rw [hp9, Derivation.leibniz, pderiv_C]; simp only [smul_eq_mul, mul_zero, add_zero, hpd66]
  set β : K := (pderiv 6 P).coeff 0
  have hp6_C : pderiv 6 P = C β := by
    ext s; rw [coeff_C]
    by_cases hs : s = 0
    · subst hs; simp [β]
    · rw [ite_eq_right (Ne.symm hs)]
      obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hs
      have hdeg0 : (pderiv 6 P).degreeOf k = 0 := by
        by_contra hpos
        obtain ⟨t, ht⟩ := Finset.exists_mem_eq_sup (pderiv 6 P).support
          (MvPolynomial.support_nonempty.mpr fun h0' ↦ by rw [h0', degreeOf_zero] at hpos; exact hpos rfl)
          (fun m : Fin 10 →₀ ℕ ↦ m k)
        have htk : 0 < t k := by rw [degreeOf_eq_sup] at hpos; omega
        set t₀ : Fin 10 →₀ ℕ := t - Finsupp.single k (1 : ℕ)
        have hadd : t₀ + Finsupp.single k (1 : ℕ) = t := by
          ext r; dsimp only [t₀]; by_cases hr : r = k
          · subst hr; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp [hr]
        have hc := congrArg (fun F : MvPolynomial (Fin 10) K ↦ F.coeff t₀) (hpd6_all k)
        rw [coeff_pderiv, hadd, AddMonoidAlgebra.coeff_zero] at hc
        have hcast : ((t₀ k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (t₀ k)
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ht.1) hcast hc
      by_contra hne
      have := monomial_le_degreeOf k (MvPolynomial.mem_support_iff.mpr hne)
      have := Finsupp.mem_support_iff.mp hk; omega
  -- Euler's identity for homogeneous `P` of degree `d`!
  have heuler : ∑ k : Fin 10, X k * pderiv k P = C (d : K) * P := by
    ext s
    rw [coeff_sum, coeff_C_mul]
    have hterm (k : Fin 10) : (X k * pderiv k P).coeff s = (s k : K) * P.coeff s := by
      rw [mul_comm, coeff_mul_X']
      by_cases hk : k ∈ s.support
      · rw [ite_eq_left hk, coeff_pderiv]
        have hadd : s - Finsupp.single k (1 : ℕ) + Finsupp.single k (1 : ℕ) = s := by
          ext r; by_cases hr : r = k
          · subst hr; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk); omega
          · simp [hr]
        have hsub : ((s - Finsupp.single k (1 : ℕ)) k : K) + 1 = (s k : K) := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
          exact_mod_cast Nat.sub_add_cancel this
        rw [hadd, hsub]; ring
      · rw [ite_eq_right hk, Finsupp.notMem_support_iff.mp hk, Nat.cast_zero, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul]
    by_cases hs : P.coeff s = 0
    · rw [hs, mul_zero, mul_zero]
    · have hsd : ∑ k : Fin 10, s k = d := by
        have := isHomog_sum_eq_aw3 hPhom hs
        rw [← this, Finsupp.sum]
        exact (Finset.sum_subset (Finset.subset_univ s.support) fun k _ hk ↦
          Finsupp.notMem_support_iff.mp hk).symm
      rw [← Nat.cast_sum, hsd]
  by_cases hd0 : d = 0
  · left; refine ⟨hd0, P.coeff 0, ?_, ?_⟩
    · intro h0'; apply hP_ne; ext s
      by_cases hs : s = 0
      · subst hs; simp [h0']
      · rw [AddMonoidAlgebra.coeff_zero]; by_contra hne
        have hsd := isHomog_sum_eq_aw3 hPhom hne
        rw [hd0] at hsd
        obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hs
        have hle := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
        have hsum_eq : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl
        omega
    · ext s; rw [coeff_C]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
        have hsd := isHomog_sum_eq_aw3 hPhom hne
        rw [hd0] at hsd
        obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hs
        have hle := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
        have hsum_eq : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl
        omega
  · -- `d ≥ 1`: Euler's identity gives `P = C (β / (d * g 0)) * P1Poly g` and `d = 1`!
    have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    have hsum_P1 : ∑ k : Fin 10, X k * pderiv k P = C (β / g 0) * P1Poly g := by
      rw [Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hp0, hp1, hp2, hp3, hp4, hp5, hp7, hp8, hp9, hp6_C]
      unfold P1Poly uCov10
      rw [Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hg1]
      have hc1 : (C (-g 2) : MvPolynomial (Fin 10) K) * C β = C (β / g 0) * C (-(g 0 * g 2)) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [h0]
      have hc2 : (C (-g 3) : MvPolynomial (Fin 10) K) * C β = C (β / g 0) * C (-(g 0 * g 3)) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [h0]
      have hc5 : (C (-(g 2 * g 3 / g 0)) : MvPolynomial (Fin 10) K) * C β = C (β / g 0) * C (-(g 2 * g 3)) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [h0]
      have hc6 : (C β : MvPolynomial (Fin 10) K) = C (β / g 0) * C (g 0) := by
        rw [← map_mul]; congr 1; field_simp [h0]
      have hc8 : (C (g 2 / g 0) : MvPolynomial (Fin 10) K) * C β = C (β / g 0) * C (g 2) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [h0]
      have hc9 : (C (g 3 / g 0) : MvPolynomial (Fin 10) K) * C β = C (β / g 0) * C (g 3) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [h0]
      simp only [mul_zero, zero_add, neg_zero, map_zero, zero_mul]
      linear_combination X 1 * hc1 + X 2 * hc2 + X 5 * hc5 + X 6 * hc6 + X 8 * hc8 + X 9 * hc9
    rw [hsum_P1] at heuler
    have hP_eq : P = C (β / ((d : K) * g 0)) * P1Poly g := by
      have hmul : C (d : K) * P = C (d : K) * (C (β / ((d : K) * g 0)) * P1Poly g) := by
        rw [← heuler, ← mul_assoc, ← map_mul]
        congr 2; field_simp [hdK, h0]
      exact mul_left_cancel₀ (mt C_eq_zero.mp hdK) hmul
    have hα_ne : β / ((d : K) * g 0) ≠ 0 := fun h0' ↦ hP_ne (by rw [hP_eq, h0', map_zero, zero_mul])
    have hP1_hom : (P1Poly g).IsHomogeneous 1 := by
      unfold P1Poly
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
      simpa using (isHomogeneous_C (Fin 10) (uCov10 g k)).mul (isHomogeneous_X K k)
    have hP_hom1 : P.IsHomogeneous 1 := by
      rw [hP_eq]; simpa using (isHomogeneous_C (Fin 10) (β / ((d : K) * g 0))).mul hP1_hom
    have hd1 : d = 1 := by
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hP_ne
      have h1 := isHomog_sum_eq_aw3 hPhom (MvPolynomial.mem_support_iff.mp hs)
      have h2' := isHomog_sum_eq_aw3 hP_hom1 (MvPolynomial.mem_support_iff.mp hs)
      omega
    exact Or.inr ⟨hd1, β / ((d : K) * g 0), hα_ne, hP_eq⟩

set_option maxHeartbeats 600000 in
private theorem exists_P_open_n1 [IsAlgClosed K] [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hαR : allDegAlpha R ≠ 0) (hW2R : wronskian2 R ≠ 0)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple R x₀ x₁ x₂ → topA R x₀ x₁ x₂ = 0 ∧ topB R x₀ x₁ x₂ = 0)
    (hg0 : clearedGradX R (lagW3 0) ≠ 0)
    (hg2 : clearedGradX R (lagW3 2) ≠ 0)
    (hg3 : clearedGradX R (lagW3 3) ≠ 0) :
    ∃ P_open : MvPolynomial (Fin 3) K, P_open ≠ 0 ∧
      ∀ m : Fin 3 → K, eval m P_open ≠ 0 →
        eval m (allDegAlpha R) ≠ 0 ∧ eval m (wronskian2 R) ≠ 0 ∧
        eval (xShift0 R ![0, m 0, m 1, m 2] 1) (clearedGradX R (lagW3 0)) ≠ 0 ∧
        eval (xShift0 R ![0, m 0, m 1, m 2] 1) (clearedGradX R (lagW3 2)) ≠ 0 ∧
        eval (xShift0 R ![0, m 0, m 1, m 2] 1) (clearedGradX R (lagW3 3)) ≠ 0 := by
  let sub0 : Fin 4 → MvPolynomial (Fin 3) K := ![0, X 0, X 1, X 2]
  let P_g (q : Fin 4) : MvPolynomial (Fin 3) K := aeval sub0 (pderiv 0 (clearedGradX R (lagW3 q)))
  have hPg_eval (q : Fin 4) (m : Fin 3 → K) (hαm : eval m (allDegAlpha R) ≠ 0) :
      eval m (P_g q) = eval (xShift0 R ![0, m 0, m 1, m 2] 1) (clearedGradX R (lagW3 q)) := by
    let x₀_base : Fin 4 → K := ![0, m 0, m 1, m 2]
    have hmid_b : midTriple x₀_base = m := by funext i; fin_cases i <;> rfl
    have hαb : eval (midTriple x₀_base) (allDegAlpha R) ≠ 0 := by rwa [hmid_b]
    let f : Polynomial K :=
      MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (m 0), Polynomial.C (m 1), Polynomial.C (m 2)]
        (clearedGradX R (lagW3 q))
    have hf_ev (t : K) : f.eval t = eval ![t, m 0, m 1, m 2] (clearedGradX R (lagW3 q)) := by
      have hgen (F : MvPolynomial (Fin 4) K) :
          (MvPolynomial.eval₂ Polynomial.C
            ![Polynomial.X, Polynomial.C (m 0), Polynomial.C (m 1), Polynomial.C (m 2)] F).eval t =
            eval ![t, m 0, m 1, m 2] F := by
        induction F using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
        | mul_X a i ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
          fin_cases i <;> simp
      exact hgen (clearedGradX R (lagW3 q))
    have hf_deriv : (f.derivative).eval 0 = eval m (P_g q) := by
      have hgen (F : MvPolynomial (Fin 4) K) :
          (MvPolynomial.eval₂ Polynomial.C
            ![Polynomial.X, Polynomial.C (m 0), Polynomial.C (m 1), Polynomial.C (m 2)] F).derivative.eval 0 =
            eval m (aeval sub0 (pderiv 0 F)) := by
        induction F using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
        | mul_X a i ih =>
          have hev0 (G : MvPolynomial (Fin 4) K) :
              (MvPolynomial.eval₂ Polynomial.C
                ![Polynomial.X, Polynomial.C (m 0), Polynomial.C (m 1), Polynomial.C (m 2)] G).eval 0 =
                eval m (aeval sub0 G) := by
            induction G using MvPolynomial.induction_on with
            | C b => simp
            | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
            | mul_X p j ih' =>
              simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, aeval_X, ih']
              fin_cases j <;> simp [sub0]
          simp only [eval₂_mul, eval₂_X, Polynomial.derivative_mul, Polynomial.eval_add,
            Polynomial.eval_mul, pderiv_mul, map_add, map_mul, aeval_X, ih, hev0]
          fin_cases i <;> simp [sub0, pderiv_X]
      exact hgen (clearedGradX R (lagW3 q))
    set c_slope : K := (eval m (allDegAlpha R)) ^ (allDegLayerGrad R (lagW3 q)).totalDegree *
      eval (poleW0 R x₀_base) (pderiv bot4V (pderiv (lagW3 q) R))
    set x_star : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
    have hf_lin (t : K) : f.eval t = c_slope * (t - x_star) := by
      rw [hf_ev t]
      have hxt : ![t, m 0, m 1, m 2] = xShift0 R x₀_base (t - x_star) := by
        funext i; fin_cases i <;> simp [xShift0, x₀_base, hmid_b, x_star]; ring
      rw [hxt, eval_clearedGradX R (lagW3 q) _ (by rwa [midTriple_xShift0]), midTriple_xShift0, hmid_b]
      have hlin := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt (lagW3 q) bot4V R).trans (hMAR bot4V))
        (poleW0 R x₀_base) (poleW0 R x₀_base bot4V + (t - x_star))
      have hlin0 := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt (lagW3 q) bot4V R).trans (hMAR bot4V))
        (poleW0 R x₀_base) (poleW0 R x₀_base bot4V)
      rw [← splitProfX_xShift0] at hlin
      rw [update_eq_self, eval_poleW0_pderiv_lagW3_eq_zero_pn1 hMAR hvanR hαb q] at hlin0
      dsimp only [c_slope]
      linear_combination (eval m (allDegAlpha R)) ^ (allDegLayerGrad R (lagW3 q)).totalDegree * (hlin - hlin0)
    have hf_eq : f = Polynomial.C c_slope * (Polynomial.X - Polynomial.C x_star) :=
      Polynomial.funext fun t ↦ by
        rw [hf_lin t, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
    rw [← hf_deriv, hf_eq]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, mul_one, Polynomial.eval_C]
    have hx1 : xShift0 R x₀_base 1 = ![x_star + 1, m 0, m 1, m 2] := by
      funext i; fin_cases i <;> simp [xShift0, x₀_base, hmid_b, x_star]; ring
    rw [hx1, ← hf_ev (x_star + 1), hf_lin (x_star + 1)]; ring
  have hPg_ne (q : Fin 4) (hgq : clearedGradX R (lagW3 q) ≠ 0) : P_g q ≠ 0 := by
    intro h0
    have hαR4_ne : rename Fin.succ (allDegAlpha R) ≠ 0 := fun h ↦
      hαR (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h.trans (map_zero _).symm))
    have hAR_ne : allDegA R ≠ 0 := allDegA_ne_zero_of_alpha_ne_zero hαR
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
      (mul_ne_zero (mul_ne_zero hαR4_ne hAR_ne) hgq)
    have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
    obtain ⟨⟨hαx, hAx⟩, hgx⟩ := hx
    set m := midTriple x
    have hmid_b : midTriple (![0, m 0, m 1, m 2] : Fin 4 → K) = m := by funext i; fin_cases i <;> rfl
    have hαb : eval (midTriple (![0, m 0, m 1, m 2] : Fin 4 → K)) (allDegAlpha R) ≠ 0 := by rwa [hmid_b]
    have h1 := hPg_eval q m hαx
    rw [h0, map_zero] at h1
    rw [eval_clearedGradX R (lagW3 q) _ (by rwa [midTriple_xShift0])] at h1
    have hsp0 : eval (splitProfX R (xShift0 R ![0, m 0, m 1, m 2] 1)) (pderiv (lagW3 q) R) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (by rwa [midTriple_xShift0]))
    have hxs_eq : x = xShift0 R ![0, m 0, m 1, m 2] (x 0 + eval m (allDegGamma R) / eval m (allDegAlpha R)) := by
      funext i; fin_cases i <;> simp [xShift0, m, midTriple]
    set s₀ := x 0 + eval m (allDegGamma R) / eval m (allDegAlpha R)
    have hlin0 := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt (lagW3 q) bot4V R).trans (hMAR bot4V))
      (poleW0 R ![0, m 0, m 1, m 2]) (poleW0 R ![0, m 0, m 1, m 2] bot4V)
    rw [update_eq_self, eval_poleW0_pderiv_lagW3_eq_zero_pn1 hMAR hvanR hαb q] at hlin0
    have hlin1 := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt (lagW3 q) bot4V R).trans (hMAR bot4V))
      (poleW0 R ![0, m 0, m 1, m 2]) (poleW0 R ![0, m 0, m 1, m 2] bot4V + 1)
    rw [← splitProfX_xShift0, hsp0] at hlin1
    have hpd0 : eval (poleW0 R ![0, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 q) R)) = 0 := by
      linear_combination -(hlin1 - hlin0)
    have hlin2 := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt (lagW3 q) bot4V R).trans (hMAR bot4V))
      (poleW0 R ![0, m 0, m 1, m 2]) (poleW0 R ![0, m 0, m 1, m 2] bot4V + s₀)
    rw [← splitProfX_xShift0, ← hxs_eq, hpd0] at hlin2
    rw [hpd0] at hlin0
    rw [eval_clearedGradX R (lagW3 q) x hαx] at hgx
    exact hgx (by rw [show eval (splitProfX R x) (pderiv (lagW3 q) R) = 0 by linear_combination hlin2 - hlin0, mul_zero])
  let P_open : MvPolynomial (Fin 3) K := allDegAlpha R * wronskian2 R * P_g 0 * P_g 2 * P_g 3
  have hP_open_ne : P_open ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hαR hW2R) (hPg_ne 0 hg0)) (hPg_ne 2 hg2)) (hPg_ne 3 hg3)
  refine ⟨P_open, hP_open_ne, fun m hm ↦ ?_⟩
  simp only [P_open, map_mul, mul_ne_zero_iff] at hm
  obtain ⟨⟨⟨⟨hαm, hW2m⟩, hPg0⟩, hPg2⟩, hPg3⟩ := hm
  exact ⟨hαm, hW2m,
    by rw [← hPg_eval 0 m hαm]; exact hPg0,
    by rw [← hPg_eval 2 m hαm]; exact hPg2,
    by rw [← hPg_eval 3 m hαm]; exact hPg3⟩

set_option maxHeartbeats 600000 in
private theorem cross_topAt_xShift0_pn1 [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    {x : Fin 4 → K} {U : Vertex 4 → K}
    {s : K} (hAs_ne : eval (xShift0 R x s) (allDegA R) ≠ 0)
    (c : K) (η : Vertex 5 → K) (i j : Fin 5) :
    let d (m' : Fin 5) (v : Vertex 4) : PowerSeries K :=
      genUpSer R (xShift0 R x s) (etaSer η) m' 0 v - PowerSeries.C (U v)
    eval₂ PowerSeries.C (d i) (shiftPolyBT U (topAt c R)) *
        eval₂ PowerSeries.C (d j) (shiftPolyBT U (pderiv top4V R)) =
      eval₂ PowerSeries.C (d j) (shiftPolyBT U (topAt c R)) *
        eval₂ PowerSeries.C (d i) (shiftPolyBT U (pderiv top4V R)) := by
  intro d
  have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
  have hcr := allDeg_oneStep_general_series_cross_eq hMAR hcons hAs_ne (etaSer η) hu0 i j 0
  unfold genUpBSer genUpASer at hcr
  have hdU (m' : Fin 5) : genUpSer R (xShift0 R x s) (etaSer η) m' 0 =
      fun v ↦ PowerSeries.C (U v) + d m' v := by funext v; simp [d]
  have htop_s (m' : Fin 5) : genUpSer R (xShift0 R x s) (etaSer η) m' 0 top4V = 0 := by
    unfold genUpSer
    have hw : Cube.weight (Fin.insertNth m' true top4V : Vertex 5) = 5 :=
      (by decide : ∀ m'' : Fin 5, Cube.weight (Fin.insertNth m'' true top4V : Vertex 5) = 5) m'
    rw [dite_eq_right (by omega), ite_eq_right (by omega), map_zero]
  have hB (m' : Fin 5) : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) m' 0) R =
      eval₂ PowerSeries.C (d m') (shiftPolyBT U (killVarBT top4V R)) := by
    have hf_upd : update (genUpSer R (xShift0 R x s) (etaSer η) m' 0) top4V 0 =
        genUpSer R (xShift0 R x s) (etaSer η) m' 0 := funext fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; rw [update_self, htop_s]
      · rw [update_of_ne hv]
    have h1 : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) m' 0) (killVarBT top4V R) =
        eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) m' 0) R := by
      rw [eval₂_killVarBT, hf_upd]
    rw [← h1, ← eval₂_PS_eq_shiftPolyBT, ← hdU]
  have hA (m' : Fin 5) : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) m' 0) (pderiv top4V R) =
      eval₂ PowerSeries.C (d m') (shiftPolyBT U (pderiv top4V R)) := by
    rw [← eval₂_PS_eq_shiftPolyBT, ← hdU]
  rw [hB i, hB j, hA i, hA j] at hcr
  have hsh_top (m' : Fin 5) :
      eval₂ PowerSeries.C (d m') (shiftPolyBT U (topAt c R)) =
        eval₂ PowerSeries.C (d m') (shiftPolyBT U (killVarBT top4V R)) +
        PowerSeries.C c * eval₂ PowerSeries.C (d m') (shiftPolyBT U (pderiv top4V R)) := by
    have h : shiftPolyBT U (topAt c R) =
        shiftPolyBT U (killVarBT top4V R) + C c * shiftPolyBT U (pderiv top4V R) := by
      unfold topAt shiftPolyBT; simp only [eval₂_add, eval₂_mul, eval₂_C]
    rw [h, eval₂_add, eval₂_mul, eval₂_C]
  rw [hsh_top i, hsh_top j]; linear_combination hcr

set_option maxHeartbeats 2400000 in
private theorem n1_Dr_data_at_point [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (_hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0) (hB1R : clearedB1 (complementPoly Q) = 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hg1 : clearedGradX (complementPoly Q) (lagW3 1) = 0)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1)
    (m : Fin 3 → K)
    (hαm : eval m (allDegAlpha (complementPoly Q)) ≠ 0)
    (hgx0 : eval (xShift0 (complementPoly Q) ![0, m 0, m 1, m 2] 1) (clearedGradX (complementPoly Q) (lagW3 0)) ≠ 0)
    (hgx2 : eval (xShift0 (complementPoly Q) ![0, m 0, m 1, m 2] 1) (clearedGradX (complementPoly Q) (lagW3 2)) ≠ 0)
    (hgx3 : eval (xShift0 (complementPoly Q) ![0, m 0, m 1, m 2] 1) (clearedGradX (complementPoly Q) (lagW3 3)) ≠ 0) :
    let hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
    let Dr := homogPartBT (globalMinOrderBT hCR)
      (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))
    (∀ v : Vertex 4, v 3 = true → Dr.degreeOf v = 0) ∧
    ∃ g0 g2 : K, g0 ≠ 0 ∧ g2 ≠ 0 ∧ ∀ η : Vertex 5 → K,
      g0 * eval (lowEta η 1) Dr + g2 * eval (lowEta η 3) Dr =
        g0 * eval (lowEta η 0) Dr + g2 * eval (lowEta η 2) Dr := by
  classical
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 hΔ
  set x : Fin 4 → K := xShift0 R ![0, m 0, m 1, m 2] 1
  have hmid : midTriple x = m := by funext i; fin_cases i <;> rfl
  have hαx : eval (midTriple x) (allDegAlpha R) ≠ 0 := by rwa [hmid]
  have hAx : eval x (allDegA R) ≠ 0 := by
    have hmb : midTriple (![0, m 0, m 1, m 2] : Fin 4 → K) = m := by funext i; fin_cases i <;> rfl
    rw [show x = xShift0 R ![0, m 0, m 1, m 2] 1 from rfl,
      eval_allDegA_xShift0 R (by rwa [hmb]) 1, hmb, mul_one]; exact hαm
  set r := globalMinOrderBT hCR
  set Dr := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))
  have hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf m) (botTopDisc R)) = 0 :=
    fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hn m
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).2))
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU R (x 0) (x 1) (x 2) (x 3)
  set a : Fin 6 → K := fun k ↦ -eval (splitProfX R x) (pderiv (w2V k) R) / eval x (allDegA R)
  set g : Fin 4 → K := fun q ↦ -eval (splitProfX R x) (pderiv (lagW3 q) R) / eval x (allDegA R)
  have hg_1 : g 1 = 0 := by
    have hcg := congrArg (MvPolynomial.eval x) hg1
    rw [map_zero, eval_clearedGradX R (lagW3 1) x hαx] at hcg
    have hsp1 : eval (splitProfX R x) (pderiv (lagW3 1) R) = 0 :=
      (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαx)
    rw [show g 1 = -eval (splitProfX R x) (pderiv (lagW3 1) R) / eval x (allDegA R) from rfl,
      hsp1, neg_zero, zero_div]
  have hg_0 : g 0 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 0) x hαx] at hgx0
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx0)) hAx
  have hg_2 : g 2 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 2) x hαx] at hgx2
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx2)) hAx
  have hg_3 : g 3 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 3) x hαx] at hgx3
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx3)) hAx
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
    tauUp_layB_lagW3_eq_w23 hCQ.multiAffine hΔ hvanQ hαx hAx
  have hline (t : K) := eval_update_layU_bot4V_eq_zero hMAR hW0R hA1R hB1R hαx t
  have hA0 : eval U (pderiv top4V R) = 0 := by have := (hline (U bot4V)).1; rwa [update_eq_self] at this
  have hB0 : eval U (killVarBT top4V R) = 0 := by have := (hline (U bot4V)).2; rwa [update_eq_self] at this
  have hreg (j : Fin 5) : eval (lower4 b j) (pderiv top4V R) ≠ 0 := by
    rw [(eval_layB_A_B hMAR x j).1]; exact hAx
  have hU_eq (i : Fin 5) : upLimB b (lowVal R b) i = U := upLimB_layB_eq_layU hMAR hΔR hαx hAx i
  -- If `a` is off the 1-parameter special locus, immediate contradiction!
  by_cases hsp : a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2
  · obtain ⟨ha0, ha3, ha4, ha52, ha12⟩ := hsp
    have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
    have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
    have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
    have hSURJ : ∀ i ∈ S1N1, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp R b η i v = w v := fun _ hi ↦
      surj_n1 R b a g hg_1 hg_0 hg_2 hg_3 hW23 hi
    -- Setup `d_s`, `hd_coeff0`, `hd_coeff1`, `hcross_topAt` (using `eval_poleW0_pderiv_eq_zero_of_revN1_r2`)!
    have hY_eq : oneStepProfY R x 0 = U := by
      have hx' : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
      funext v; have hle := Cube.CountingCompletion.weight_le v
      dsimp only [U]; unfold oneStepProfY layU topProfile; rw [hx']
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
      · have hw : weightFin5 v = 0 := Fin.ext h; simp [hw, h]
      · have hw : weightFin5 v = 1 := Fin.ext h; simp [hw, h]
      · have hw : weightFin5 v = 2 := Fin.ext h; simp [hw, h]
      · have hw : weightFin5 v = 3 := Fin.ext h; simp [hw, h]
      · have hw : weightFin5 v = 4 := Fin.ext h; simp [hw, h]
    have hAs_ne (s : K) (hs : s ≠ 0) : eval (xShift0 R x s) (allDegA R) ≠ 0 := by
      rw [eval_allDegA_xShift0 R hαx s]; exact mul_ne_zero hαx hs
    have hαs_ne (s : K) : eval (midTriple (xShift0 R x s)) (allDegAlpha R) ≠ 0 := by
      rwa [midTriple_xShift0]
    have hYs (s : K) : oneStepProfY R (xShift0 R x s) 0 = U := by rw [oneStepProfY_xShift0, hY_eq]
    have hth_s (s : K) (hs : s ≠ 0) (η : Vertex 5 → K) (m' : Fin 5) :
        theta1 R (xShift0 R x s) η m' =
          ∑ k : Fin 6, a k * η (Fin.insertNth m' false (w2V k)) +
          ∑ p : Fin 4, g p * η (Fin.insertNth m' false (lagW3 p)) := by
      have hL0_eq (v : Vertex 4) :
          -eval (poleW0 R x) (pderiv bot4V (pderiv v R)) / eval (midTriple x) (allDegAlpha R) =
            -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R) := by
        have hxs : x = xShift0 R x (x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)) := by
          funext i; fin_cases i <;> simp [xShift0]
        set t₀ := x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)
        have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 R hαx t₀, h0, mul_zero])
        have hAt : eval x (allDegA R) = eval (midTriple x) (allDegAlpha R) * t₀ := by
          conv_lhs => rw [hxs]; exact eval_allDegA_xShift0 R hαx t₀
        have hsp' : eval (splitProfX R x) (pderiv v R) =
            t₀ * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
          have hlin := eval_update_of_degreeOf_le_one
            ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V + t₀)
          have hlin0 := eval_update_of_degreeOf_le_one
            ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V)
          have h1 : splitProfX R x = update (poleW0 R x) bot4V (poleW0 R x bot4V + t₀) := by
            conv_lhs => rw [hxs]; exact splitProfX_xShift0 R x t₀
          rw [← h1] at hlin
          rw [update_eq_self, eval_poleW0_pderiv_eq_zero_of_revN1_r2 hQ hΔ hr2 hαx v] at hlin0
          linear_combination hlin - hlin0
        rw [hAt, hsp']; field_simp [hαx, ht₀]
      rw [theta1_xShift0 hMAR hΔR hαx hs η m']
      have hrew : (∑ v : Vertex 4, if v = top4V then (0 : K) else
          (-(eval (poleW0 R x) (pderiv bot4V (pderiv v R))) / eval (midTriple x) (allDegAlpha R) +
            s⁻¹ * (-(eval (poleW0 R x) (pderiv v R)) / eval (midTriple x) (allDegAlpha R))) *
            η (Fin.insertNth m' false v)) =
          ∑ v ∈ Finset.univ.erase top4V,
            (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η (Fin.insertNth m' false v) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ top4V), ite_eq_left rfl, add_zero]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hv),
          eval_poleW0_pderiv_eq_zero_of_revN1_r2 hQ hΔ hr2 hαx v,
          neg_zero, zero_div, mul_zero, add_zero, hL0_eq v]
      rw [hrew]
      have hpart : (Finset.univ.erase top4V : Finset (Vertex 4)) =
          ({bot4V} ∪ Finset.univ.image singV) ∪ (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
      have hd1 : Disjoint ({bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
          (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
      have hd2 : Disjoint ({bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
      have hd3 : Disjoint (Finset.univ.image w2V : Finset (Vertex 4)) (Finset.univ.image lagW3) := by decide
      rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
      have h0_bot : ∑ v ∈ ({bot4V} : Finset (Vertex 4)),
          (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η (Fin.insertNth m' false v) = 0 := by
        rw [Finset.sum_singleton, eval_splitProfX_pderiv_bot4V_eq_zero_aw3 hCQ.multiAffine hvanQ hαx]; ring
      have h0_w1 : ∑ v ∈ Finset.univ.image singV,
          (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η (Fin.insertNth m' false v) = 0 := by
        rw [Finset.sum_image (fun a' _ b' _ h ↦ (by decide : ∀ p q : Fin 4, singV p = singV q → p = q) a' b' h)]
        exact Finset.sum_eq_zero fun p _ ↦ by
          rw [eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine hvanQ hαx p]; ring
      rw [h0_bot, h0_w1, zero_add, zero_add,
        Finset.sum_image (fun a' _ b' _ h ↦ (by decide : ∀ p q : Fin 6, w2V p = w2V q → p = q) a' b' h),
        Finset.sum_image (fun a' _ b' _ h ↦ (by decide : ∀ p q : Fin 4, lagW3 p = lagW3 q → p = q) a' b' h)]
    have hd_coeff0 (s : K) (hs : s ≠ 0) (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) :
        PowerSeries.coeff 0 (genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (U v)) = 0 := by
      have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
      rw [map_sub, coeff_zero_genUpSer hMAR hΔR (hαs_ne s) (hAs_ne s hs) hu0, hYs s,
        PowerSeries.coeff_zero_C, sub_self]
    have hd_coeff1 (s : K) (hs : s ≠ 0) (η : Vertex 5 → K) (i : Fin 5) :
        (fun v ↦ PowerSeries.coeff 1
          (genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (U v))) = tauUp R b η i := by
      funext v; rw [coeff_one_genUpSer_sub]; unfold PoleJetGood.mt
      by_cases hvt : v = top4V
      · subst hvt; rw [ite_eq_left (show top4V = PoleJetGood.top4 from rfl), tauUp_top]
      · rw [ite_eq_right (show v ≠ PoleJetGood.top4 from hvt)]
        by_cases hv3 : Cube.weight v = 3
        · have hexq : ∃ q : Fin 4, v = lagW3 q :=
            (by decide : ∀ v' : Vertex 4, Cube.weight v' = 3 → ∃ q : Fin 4, v' = lagW3 q) v hv3
          obtain ⟨q, rfl⟩ := hexq
          have hidx : PoleJetGood.lagIdx (lagW3 q) = q :=
            (by decide : ∀ q' : Fin 4, PoleJetGood.lagIdx (lagW3 q') = q') q
          rw [ite_eq_left hv3, hidx]; dsimp only; rw [hth_s s hs η, hW23]
        · have hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 :=
            (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), v' ≠ top4V → Cube.weight v' ≠ 3 →
              Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) i v hvt hv3
          rw [ite_eq_right hv3]; unfold tauUp; rw [ite_eq_left hlt4]; rfl
    have hcross_topAt (c : K) (s : K) (hs : s ≠ 0) (η : Vertex 5 → K) (i j : Fin 5) :
        let d (m' : Fin 5) (v : Vertex 4) : PowerSeries K :=
          genUpSer R (xShift0 R x s) (etaSer η) m' 0 v - PowerSeries.C (U v)
        eval₂ PowerSeries.C (d i) (shiftPolyBT U (topAt c R)) *
            eval₂ PowerSeries.C (d j) (shiftPolyBT U (pderiv top4V R)) =
          eval₂ PowerSeries.C (d j) (shiftPolyBT U (topAt c R)) *
            eval₂ PowerSeries.C (d i) (shiftPolyBT U (pderiv top4V R)) :=
      cross_topAt_xShift0_pn1 hMAR hCR.consistent (hAs_ne s hs) c η i j
    -- Minimal order `a_ord` and leading part `L` of `shiftPolyBT U (pderiv top4V R)`
    have hexA : ∃ n : ℕ, homogPartBT n (shiftPolyBT U (pderiv top4V R)) ≠ 0 :=
      exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_aw3 hCR))
    set a_ord : ℕ := Nat.find hexA
    have hL_ne : homogPartBT a_ord (shiftPolyBT U (pderiv top4V R)) ≠ 0 := Nat.find_spec hexA
    have ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT U (pderiv top4V R)) = 0 := fun n hn ↦ by
      by_contra hne; exact Nat.find_min hexA hn hne
    have ha1 : 1 ≤ a_ord := by
      by_contra h0; have : a_ord = 0 := by omega
      rw [this] at hL_ne; exact hL_ne (homogPart_zero_shift_eq_zero _ U hA0)
    set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
    have hLhom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
    have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
      (degreeOf_homogPartBT_le a_ord v _).trans
        (degreeOf_shiftPolyBT_le_aw3 U ((pderiv_degreeOf_le_bt top4V v R).trans (hMAR v)))
    have hL_top : L.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans_eq
        (degreeOf_shiftPolyBT_eq_zero U (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))))
    have hL_top_ev (w : Vertex 4 → K) : eval w L = eval (update w top4V 0) L := by
      have hk : killVarBT top4V L = L := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne
          have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne)); omega
      conv_lhs => rw [← hk, eval_killVarBT]
    -- Target conclusion as a proposition!
    let GoalDr : Prop :=
      (∀ v : Vertex 4, v 3 = true → Dr.degreeOf v = 0) ∧
      ∃ g0 g2 : K, g0 ≠ 0 ∧ g2 ≠ 0 ∧ ∀ η : Vertex 5 → K,
        g0 * eval (lowEta η 1) Dr + g2 * eval (lowEta η 3) Dr =
          g0 * eval (lowEta η 0) Dr + g2 * eval (lowEta η 2) Dr
    -- Unified `Λ := linFormV (uCov15N1 g a)` (which equals `rename w23V (P1Poly g)` when `a 2 = 0`!)
    set Λ : MvPolynomial (Vertex 4) K := linFormV (uCov15N1 g a)
    have hΛ_inv (i : Fin 5) (η : Vertex 5 → K) : eval (tauUp R b η i) Λ = eval (tauUp R b η 0) Λ :=
      eval_tauUp_uCov15N1_special R b a g hg_1 hg_0 hg_2 hg_3 ha0 ha3 ha4 ha52 ha12 hW23 i η
    have hΛ_pderiv (q : Fin 4) : pderiv (lagW3 q) Λ = C (g q) := by
      dsimp only [Λ, linFormV]
      rw [map_sum, Finset.sum_eq_single (lagW3 q)]
      · simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero,
          Pi.single_eq_same, mul_one]
        rw [show lagW3 q = w23V ⟨q.1 + 6, by omega⟩ from by fin_cases q <;> rfl,
          uCov15N1_apply_w23V]
        fin_cases q <;> rfl
      · intro v _ hv
        simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero,
          Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) hv, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hΛ_deg3 : Λ.degreeOf (lagW3 3) = 1 := by
      have hne : (pderiv (lagW3 3) Λ) ≠ 0 := by rw [hΛ_pderiv 3]; exact mt C_eq_zero.mp hg_3
      have hle1 : Λ.degreeOf (lagW3 3) ≤ 1 := by
        dsimp only [Λ, linFormV]
        refine (degreeOf_sum_le (lagW3 3) _ _).trans (Finset.sup_le fun v _ ↦ ?_)
        refine (degreeOf_mul_le (lagW3 3) _ _).trans ?_
        rw [degreeOf_C, zero_add]
        by_cases hv : v = lagW3 3
        · subst hv; rw [degreeOf_X]; simp
        · rw [degreeOf_X_of_ne (Ne.symm hv)]; omega
      have hpos : Λ.degreeOf (lagW3 3) ≠ 0 := fun h0 ↦
        hne (pderiv_eq_zero_of_degreeOf_eq_zero h0)
      omega
    have hΛ_ne : Λ ≠ 0 := fun h0 ↦ by rw [h0, degreeOf_zero] at hΛ_deg3; omega
    -- Core dichotomy for any `c, k`: EITHER `GoalDr` holds OR `∃ μ ≠ 0, H = C μ * L`!
    have hcore (c : K) (k : ℕ)
        (hHk_ne : homogPartBT k (shiftPolyBT U (topAt c R)) ≠ 0)
        (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT U (topAt c R)) = 0) :
        GoalDr ∨ ∃ μ : K, μ ≠ 0 ∧ homogPartBT k (shiftPolyBT U (topAt c R)) = C μ * L := by
      set H := homogPartBT k (shiftPolyBT U (topAt c R))
      have hk1 : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        have htop_U : eval U (topAt c R) = 0 := by
          unfold topAt; simp only [map_add, map_mul, eval_C, hB0, hA0, mul_zero, add_zero]
        dsimp only [H] at hHk_ne; rw [this] at hHk_ne; exact hHk_ne (homogPart_zero_shift_eq_zero _ U htop_U)
      have hHhom : H.IsHomogeneous k := homogPartBT_isHomogeneous k _
      have hH_top : H.degreeOf top4V = 0 := by
        have htop0 : (topAt c R).degreeOf top4V = 0 := by
          unfold topAt
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le top4V _ _).trans (max_le ?_ ?_))
          · rw [degreeOf_killVarBT_self]
          · refine (degreeOf_mul_le top4V _ _).trans ?_
            rw [degreeOf_C, zero_add, degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)]
        exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans_eq
          (degreeOf_shiftPolyBT_eq_zero U htop0))
      have hH_top_ev (w : Vertex 4 → K) : eval w H = eval (update w top4V 0) H := by
        have hk : killVarBT top4V H = H := by
          ext s; rw [coeff_killVarBT]; split_ifs with hs
          · rfl
          · by_contra hne
            have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne)); omega
        conv_lhs => rw [← hk, eval_killVarBT]
      have hH_MA (v : Vertex 4) : H.degreeOf v ≤ 1 := by
        have h1 : (topAt c R).degreeOf v ≤ 1 := by
          unfold topAt
          refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v R).trans (hMAR v)) ?_)
          refine (degreeOf_mul_le v _ _).trans ?_
          rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v R).trans (hMAR v)
        exact (degreeOf_homogPartBT_le k v _).trans (degreeOf_shiftPolyBT_le_aw3 U h1)
      -- Order-`(k + a_ord)` cross-identity on ALL 5 faces!
      have hpair_all : ∀ (i j : Fin 5) (η : Vertex 5 → K),
          eval (tauUp R b η i) H * eval (tauUp R b η j) L =
            eval (tauUp R b η j) H * eval (tauUp R b η i) L := by
        intro i j η
        have hcr := congrArg (PowerSeries.coeff (k + a_ord)) (hcross_topAt c 1 one_ne_zero η i j)
        have hmul_ka (i₁ i₂ : Fin 5) :
            PowerSeries.coeff (k + a_ord)
              (eval₂ PowerSeries.C (fun v ↦ genUpSer R (xShift0 R x 1) (etaSer η) i₁ 0 v - PowerSeries.C (U v))
                  (shiftPolyBT U (topAt c R)) *
                eval₂ PowerSeries.C (fun v ↦ genUpSer R (xShift0 R x 1) (etaSer η) i₂ 0 v - PowerSeries.C (U v))
                  (shiftPolyBT U (pderiv top4V R))) =
            eval (tauUp R b η i₁) H * eval (tauUp R b η i₂) L := by
          obtain ⟨hH_low, hH_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 1 one_ne_zero η i₁)
          obtain ⟨hL_low, hL_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_coeff0 1 one_ne_zero η i₂)
          rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, a_ord)]
          · rw [hH_k, hL_a, hd_coeff1 1 one_ne_zero η i₁, hd_coeff1 1 one_ne_zero η i₂]
          · rintro ⟨p, q⟩ hpq hne
            have hsum := Finset.mem_antidiagonal.mp hpq
            by_cases hp : p < k
            · rw [hH_low p hp, zero_mul]
            · have hq : q < a_ord := by simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
              rw [hL_low q hq, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
        rw [hmul_ka i j, hmul_ka j i] at hcr; exact hcr
      -- Order-`(k + a_ord + r - 1)` `Dr` identity on ALL 5 faces!
      have hDr_pair : ∀ (i j : Fin 5) (η : Vertex 5 → K),
          ∑ q : Fin 4,
            (eval (tauUp R b η j) L * eval (tauUp R b η i) (pderiv (lagW3 q) H) -
              eval (tauUp R b η j) H * eval (tauUp R b η i) (pderiv (lagW3 q) L)) *
            eval (lowEta η (i.succAbove q)) Dr =
          ∑ q : Fin 4,
            (eval (tauUp R b η i) L * eval (tauUp R b η j) (pderiv (lagW3 q) H) -
              eval (tauUp R b η i) H * eval (tauUp R b η j) (pderiv (lagW3 q) L)) *
            eval (lowEta η (j.succAbove q)) Dr := by
        intro i j η
        have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
        let d_s (s : K) (m' : Fin 5) (v : Vertex 4) : PowerSeries K :=
          genUpSer R (xShift0 R x s) (etaSer η) m' 0 v - PowerSeries.C (U v)
        let d_inf (m' : Fin 5) (v : Vertex 4) : PowerSeries K :=
          infUpSer R x (etaSer η) m' 0 v - PowerSeries.C (U v)
        have hlow_eq (m' : Fin 5) :
            (fun v : Vertex 4 ↦ if hv : v ≠ top4V then
              PowerSeries.coeff 1 (etaSer η ⟨Fin.insertNth m' false v, lower4_of_ne_top m' hv⟩) else 0) =
            lowEta η m' := by funext v; unfold lowEta etaSer; by_cases hv : v = top4V <;> simp [hv]
        have hd_lt (s : K) (hs : s ≠ 0) (m' : Fin 5) (v : Vertex 4) (n : ℕ) (hn : n < r) :
            PowerSeries.coeff n (d_s s m' v) = PowerSeries.coeff n (d_inf m' v) := by
          dsimp only [d_s, d_inf]; rw [map_sub, map_sub]; congr 1
          unfold genUpSer infUpSer
          split_ifs with hlt4 heq4
          · have hne0 : Cube.weight (Fin.insertNth m' true v : Vertex 5) ≠ 0 := by
              have : Cube.weight (Fin.insertNth m' true v : Vertex 5) = Cube.weight v + 1 :=
                (by decide : ∀ (m'' : Fin 5) (v' : Vertex 4),
                  Cube.weight (Fin.insertNth m'' true v' : Vertex 5) = Cube.weight v' + 1) m' v
              omega
            rw [oneStepBg5_xShift0_eq R x s ⟨Fin.insertNth m' true v, hlt4⟩ hne0]
          · have hDr_van' : ∀ n' < r, homogPartBT n' (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 := by
              rw [hmid]; exact hDr_van
            exact (coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van' hs hu0 _).1 n hn
          · rfl
        have hd_inf0 (m' : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_inf m' v) = 0 := by
          rw [← hd_lt 1 one_ne_zero m' v 0 (by omega)]; exact hd_coeff0 1 one_ne_zero η m' v
        have hd_inf1 (m' : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_inf m' v)) = tauUp R b η m' := by
          funext v; rw [← hd_lt 1 one_ne_zero m' v 1 (by omega)]
          exact congrFun (hd_coeff1 1 one_ne_zero η m') v
        have hd_r (s : K) (hs : s ≠ 0) (m' : Fin 5) (v : Vertex 4) :
            PowerSeries.coeff r (d_s s m' v) - PowerSeries.coeff r (d_inf m' v) =
              if Cube.weight v = 3 then
                -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
                  eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr)
              else 0 := by
          dsimp only [d_s, d_inf]
          have hsub : PowerSeries.coeff r (genUpSer R (xShift0 R x s) (etaSer η) m' 0 v - PowerSeries.C (U v)) -
              PowerSeries.coeff r (infUpSer R x (etaSer η) m' 0 v - PowerSeries.C (U v)) =
              PowerSeries.coeff r (genUpSer R (xShift0 R x s) (etaSer η) m' 0 v) -
              PowerSeries.coeff r (infUpSer R x (etaSer η) m' 0 v) := by simp only [map_sub]; ring
          rw [hsub]; unfold genUpSer infUpSer
          have hwt : Cube.weight (Fin.insertNth m' true v : Vertex 5) = Cube.weight v + 1 :=
            (by decide : ∀ (m'' : Fin 5) (v' : Vertex 4),
              Cube.weight (Fin.insertNth m'' true v' : Vertex 5) = Cube.weight v' + 1) m' v
          by_cases hw3 : Cube.weight v = 3
          · have hlt4 : ¬ Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4 := by omega
            have heq4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) = 4 := by omega
            rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4, ite_eq_left hw3]
            have hDr_van' : ∀ n' < r, homogPartBT n' (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 := by
              rw [hmid]; exact hDr_van
            have hcr := (coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van' hs hu0
              (missCoord (Fin.insertNth m' true v))).2
            rw [hlow_eq, hmid] at hcr; rw [hmid]; dsimp only [Dr]; linear_combination hcr
          · rw [ite_eq_right hw3]
            have hle4 := Cube.CountingCompletion.weight_le v
            by_cases hlt4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4
            · have hne0 : Cube.weight (Fin.insertNth m' true v : Vertex 5) ≠ 0 := by omega
              rw [dite_eq_left hlt4, dite_eq_left hlt4,
                oneStepBg5_xShift0_eq R x s ⟨Fin.insertNth m' true v, hlt4⟩ hne0, sub_self]
            · have heq4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) ≠ 4 := by omega
              rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_right heq4, ite_eq_right heq4, sub_self]
        let SH (m' : Fin 5) : K :=
          ∑ q : Fin 4, eval (tauUp R b η m') (pderiv (lagW3 q) H) * eval (lowEta η (m'.succAbove q)) Dr
        let SL (m' : Fin 5) : K :=
          ∑ q : Fin 4, eval (tauUp R b η m') (pderiv (lagW3 q) L) * eval (lowEta η (m'.succAbove q)) Dr
        have hsum_w3 (m' : Fin 5) (s : K) (hs : s ≠ 0) (F : MvPolynomial (Vertex 4) K) :
            (∑ v : Vertex 4, eval (tauUp R b η m') (pderiv v F) *
              (PowerSeries.coeff r (d_s s m' v) - PowerSeries.coeff r (d_inf m' v))) =
            -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
              ∑ q : Fin 4, eval (tauUp R b η m') (pderiv (lagW3 q) F) *
                eval (lowEta η (m'.succAbove q)) Dr) := by
          have hfilt :
              (∑ v : Vertex 4, eval (tauUp R b η m') (pderiv v F) *
                (PowerSeries.coeff r (d_s s m' v) - PowerSeries.coeff r (d_inf m' v))) =
              ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
                eval (tauUp R b η m') (pderiv v F) *
                  (-(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
                    eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr)) := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [hd_r s hs m' v]; split_ifs <;> simp
          rw [hfilt]
          have hset : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) =
              Finset.image lagW3 Finset.univ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact (by decide : ∀ v' : Vertex 4, Cube.weight v' = 3 ↔ ∃ q : Fin 4, lagW3 q = v') v
          rw [hset, Finset.sum_image (fun a' _ b' _ hab ↦ (by decide : ∀ p q : Fin 4, lagW3 p = lagW3 q → p = q) a' b' hab),
            Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hmiss : missCoord (Fin.insertNth m' true (lagW3 q)) = m'.succAbove q :=
            (by decide : ∀ (m'' : Fin 5) (q' : Fin 4),
              missCoord (Fin.insertNth m'' true (lagW3 q')) = m''.succAbove q') m' q
          rw [hmiss]; ring
        have hprod_diff (s : K) (hs : s ≠ 0) (i₁ i₂ : Fin 5) :
            PowerSeries.coeff (k + a_ord + r - 1)
              (eval₂ PowerSeries.C (d_s s i₁) (shiftPolyBT U (topAt c R)) *
                eval₂ PowerSeries.C (d_s s i₂) (shiftPolyBT U (pderiv top4V R))) -
            PowerSeries.coeff (k + a_ord + r - 1)
              (eval₂ PowerSeries.C (d_inf i₁) (shiftPolyBT U (topAt c R)) *
                eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V R))) =
            -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
              (SH i₁ * eval (tauUp R b η i₂) L + eval (tauUp R b η i₁) H * SL i₂)) := by
          obtain ⟨hH_lt, hH_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (topAt c R)) hk1 hr2 hk_lt
            (hd_coeff0 s hs η i₁) (hd_inf0 i₁) (hd_lt s hs i₁)
          obtain ⟨hL_lt, hL_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (pderiv top4V R)) ha1 hr2 ha_lt
            (hd_coeff0 s hs η i₂) (hd_inf0 i₂) (hd_lt s hs i₂)
          obtain ⟨hHs_low, hHs_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 s hs η i₁)
          obtain ⟨hHi_low, hHi_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_inf0 i₁)
          obtain ⟨hLs_low, hLs_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_coeff0 s hs η i₂)
          obtain ⟨hLi_low, hLi_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_inf0 i₂)
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
          have hpair_mem1 : (k + r - 1, a_ord) ∈ Finset.antidiagonal (k + a_ord + r - 1) :=
            Finset.mem_antidiagonal.mpr (by omega)
          have hpair_mem2 : (k, a_ord + r - 1) ∈ Finset.antidiagonal (k + a_ord + r - 1) :=
            Finset.mem_antidiagonal.mpr (by omega)
          have hpair_ne : (k + r - 1, a_ord) ≠ (k, a_ord + r - 1) := fun h ↦ by
            have := congrArg Prod.fst h; dsimp only at this; omega
          have hsub_pair : ({(k + r - 1, a_ord), (k, a_ord + r - 1)} : Finset (ℕ × ℕ)) ⊆
              Finset.antidiagonal (k + a_ord + r - 1) := by
            intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
            · exact hpair_mem1
            · rw [Finset.mem_singleton.mp hp]; exact hpair_mem2
          rw [← Finset.sum_sdiff hsub_pair]
          have hsdiff0 : ∑ p ∈ Finset.antidiagonal (k + a_ord + r - 1) \ {(k + r - 1, a_ord), (k, a_ord + r - 1)},
              (PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_s s i₁) (shiftPolyBT U (topAt c R))) *
                  PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_s s i₂) (shiftPolyBT U (pderiv top4V R))) -
                PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_inf i₁) (shiftPolyBT U (topAt c R))) *
                  PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V R)))) = 0 := by
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
            rcases p with ⟨p₁, p₂⟩; dsimp only at hp ⊢
            by_cases hp1 : p₁ < k
            · rw [hHs_low p₁ hp1, hHi_low p₁ hp1, zero_mul, zero_mul, sub_self]
            · by_cases hp2 : p₂ < a_ord
              · rw [hLs_low p₂ hp2, hLi_low p₂ hp2, mul_zero, mul_zero, sub_self]
              · have hp1_lt : p₁ < k + r - 1 := by
                  by_contra hge; exact hp.2.1 (Prod.ext (by omega) (by omega))
                have hp2_lt : p₂ < a_ord + r - 1 := by
                  by_contra hge; exact hp.2.2 (Prod.ext (by omega) (by omega))
                rw [hH_lt p₁ hp1_lt, hL_lt p₂ hp2_lt, sub_self]
          rw [hsdiff0, zero_add, Finset.sum_pair hpair_ne,
            hLs_a, hLi_a, hHs_k, hHi_k, hd_coeff1 s hs η i₁, hd_coeff1 s hs η i₂,
            hd_inf1 i₁, hd_inf1 i₂, ← sub_mul, ← mul_sub, hH_top_d, hL_top_d,
            hd_inf1 i₁, hd_inf1 i₂, hsum_w3 i₁ s hs H, hsum_w3 i₂ s hs L]
          dsimp only [SH, SL]; ring
        have h1 := congrArg (PowerSeries.coeff (k + a_ord + r - 1)) (hcross_topAt c 1 one_ne_zero η i j)
        have hm1 := congrArg (PowerSeries.coeff (k + a_ord + r - 1))
          (hcross_topAt c (-1) (neg_ne_zero.mpr one_ne_zero) η i j)
        have hd1_ij := hprod_diff 1 one_ne_zero i j
        have hd1_ji := hprod_diff 1 one_ne_zero j i
        have hdm1_ij := hprod_diff (-1) (neg_ne_zero.mpr one_ne_zero) i j
        have hdm1_ji := hprod_diff (-1) (neg_ne_zero.mpr one_ne_zero) j i
        have hcomb : (2 : K) * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
            ((SH i * eval (tauUp R b η j) L + eval (tauUp R b η i) H * SL j) -
              (SH j * eval (tauUp R b η i) L + eval (tauUp R b η j) H * SL i)) = 0 := by
          simp only [inv_one, inv_neg] at hd1_ij hd1_ji hdm1_ij hdm1_ji
          linear_combination (hd1_ij - hd1_ji - h1) - (hdm1_ij - hdm1_ji - hm1)
        have hnz : (2 : K) * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ ≠ 0 :=
          mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 hαx))
        have heq_S : SH i * eval (tauUp R b η j) L - SL i * eval (tauUp R b η j) H =
            SH j * eval (tauUp R b η i) L - SL j * eval (tauUp R b η i) H := by
          linear_combination (mul_eq_zero.mp hcomb).resolve_left hnz
        dsimp only [SH, SL] at heq_S
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
          Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib] at heq_S
        have hcongr (i₁ i₂ : Fin 5) :
            ∑ q : Fin 4,
              (eval (tauUp R b η i₁) (pderiv (lagW3 q) H) * eval (lowEta η (i₁.succAbove q)) Dr *
                  eval (tauUp R b η i₂) L -
                eval (tauUp R b η i₁) (pderiv (lagW3 q) L) * eval (lowEta η (i₁.succAbove q)) Dr *
                  eval (tauUp R b η i₂) H) =
            ∑ q : Fin 4,
              (eval (tauUp R b η i₂) L * eval (tauUp R b η i₁) (pderiv (lagW3 q) H) -
                eval (tauUp R b η i₂) H * eval (tauUp R b η i₁) (pderiv (lagW3 q) L)) *
              eval (lowEta η (i₁.succAbove q)) Dr :=
          Finset.sum_congr rfl fun q _ ↦ by ring
        rwa [hcongr i j, hcongr j i] at heq_S
      -- Factor `G := gcd(H, L)`!
      let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
      obtain ⟨H', L', hH_eq, hL_eq, hgcd_u⟩ := extract_gcd H L
      set G := gcd H L
      have hrel : IsRelPrime H' L' := gcd_isUnit_iff_isRelPrime.mp hgcd_u
      have hG_ne : G ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, zero_mul])
      have hH'_ne : H' ≠ 0 := fun h0 ↦ hHk_ne (by rw [hH_eq, h0, mul_zero])
      have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, mul_zero])
      obtain ⟨dG_H, dH', hdGH, _, hH'hom⟩ :=
        isHomogeneous_of_mul_isHomogeneous hG_ne hH'_ne (by rw [← hH_eq]; exact hHhom)
      obtain ⟨dG_L, dL', hdGL, _, hL'hom⟩ :=
        isHomogeneous_of_mul_isHomogeneous hG_ne hL'_ne (by rw [← hL_eq]; exact hLhom)
      have hH'_MA (v : Vertex 4) : H'.degreeOf v ≤ 1 := by
        have h1 := hH_MA v; rw [hH_eq, degreeOf_mul_eq_aw3 v hG_ne hH'_ne] at h1; omega
      have hL'_MA (v : Vertex 4) : L'.degreeOf v ≤ 1 := by
        have h1 := hL_MA v; rw [hL_eq, degreeOf_mul_eq_aw3 v hG_ne hL'_ne] at h1; omega
      have hG_top : G.degreeOf top4V = 0 := by
        have h1 := hL_top; rw [hL_eq, degreeOf_mul_eq_aw3 top4V hG_ne hL'_ne] at h1; omega
      have hH'_top : H'.degreeOf top4V = 0 := by
        have h1 := hH_top; rw [hH_eq, degreeOf_mul_eq_aw3 top4V hG_ne hH'_ne] at h1; omega
      have hL'_top : L'.degreeOf top4V = 0 := by
        have h1 := hL_top; rw [hL_eq, degreeOf_mul_eq_aw3 top4V hG_ne hL'_ne] at h1; omega
      -- Helper: from `(H', L')` equal to `(C αH, C αL * Λ)` or `(C αH * Λ, C αL)`, derive `GoalDr` using ONLY `S1N1 = {0, 3, 4}`!
      have hGoal_of_Λ (β : K) (hβ : β ≠ 0)
          (hH'_inv : ∀ i ∈ S1N1, ∀ η : Vertex 5 → K, eval (tauUp R b η i) H' = eval (tauUp R b η 0) H')
          (hL'_inv : ∀ i ∈ S1N1, ∀ η : Vertex 5 → K, eval (tauUp R b η i) L' = eval (tauUp R b η 0) L')
          (hD_eq : ∀ q : Fin 4, L' * pderiv (lagW3 q) H' - H' * pderiv (lagW3 q) L' = C (β * g q)) :
          GoalDr := by
        have hG_poly_ne (m' : Fin 5) (hm' : m' ∈ S1N1) : aeval (tauUpPoly R b m') G ≠ 0 := by
          obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
          obtain ⟨η, hη⟩ := hSURJ m' hm' w
          intro h0
          have hev := congrArg (MvPolynomial.eval η) h0
          rw [map_zero, eval_aeval_aw3] at hev
          have hτ_eq : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
            funext fun v ↦ eval_tauUpPoly R b η m' v
          rw [hτ_eq] at hev
          have hG_top_ev : eval (tauUp R b η m') G = eval w G := by
            rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
            congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
            by_cases hvt : v = top4V
            · subst hvt; have := monomial_le_degreeOf top4V hs; rw [hG_top] at this
              have h0' : s top4V = 0 := by omega
              rw [h0', pow_zero, pow_zero]
            · rw [hη v hvt]
          rw [hG_top_ev] at hev; exact hw hev
        have hDr_low (η : Vertex 5 → K) (m' : Fin 5) :
            eval (lowEta η m') Dr = eval (fun v ↦ η (Fin.insertNth m' false v)) Dr := by
          have hk : killVarBT top4V Dr = Dr := by
            ext s; rw [coeff_killVarBT]; split_ifs with hs
            · rfl
            · by_contra hne
              have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne)); omega
          rw [← hk, eval_killVarBT, eval_killVarBT]
          refine congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun v ↦ ?_)
          by_cases hv : v = top4V
          · subst hv; simp [update_self]
          · rw [update_of_ne hv, update_of_ne hv]; unfold lowEta; rw [ite_eq_right hv]
        have hsum_eq (i j : Fin 5) (hi : i ∈ S1N1) (hj : j ∈ S1N1) (η : Vertex 5 → K) :
            ∑ q : Fin 4, g q * eval (lowEta η (i.succAbove q)) Dr =
              ∑ q : Fin 4, g q * eval (lowEta η (j.succAbove q)) Dr := by
          let mkSum (m' : Fin 5) : MvPolynomial (Vertex 5) K :=
            ∑ q : Fin 4, C (β * g q) *
              aeval (fun v ↦ (X (Fin.insertNth (m'.succAbove q) false v) : MvPolynomial (Vertex 5) K)) Dr
          have hmk_ev (m' : Fin 5) (η' : Vertex 5 → K) :
              eval η' (mkSum m') = ∑ q : Fin 4, (β * g q) * eval (lowEta η' (m'.succAbove q)) Dr := by
            dsimp only [mkSum]; simp only [map_sum, map_mul, eval_C, eval_aeval_aw3]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [hDr_low η' (m'.succAbove q)]; congr 1
            exact congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun v ↦ by simp)
          have hpoly_eq : mkSum i = mkSum j := by
            have hmul0 : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b j) G) * (mkSum i - mkSum j) = 0 := by
              refine MvPolynomial.funext fun η' ↦ ?_
              rw [map_zero, map_mul, map_mul, map_sub, hmk_ev i η', hmk_ev j η']
              have hGi : eval η' (aeval (tauUpPoly R b i) G) = eval (tauUp R b η' i) G := by
                rw [eval_aeval_aw3]
                exact congrArg (fun f ↦ MvPolynomial.eval f G) (funext fun v ↦ eval_tauUpPoly R b η' i v)
              have hGj : eval η' (aeval (tauUpPoly R b j) G) = eval (tauUp R b η' j) G := by
                rw [eval_aeval_aw3]
                exact congrArg (fun f ↦ MvPolynomial.eval f G) (funext fun v ↦ eval_tauUpPoly R b η' j v)
              rw [hGi, hGj]
              have hH'ij : eval (tauUp R b η' j) H' = eval (tauUp R b η' i) H' :=
                (hH'_inv j hj η').trans (hH'_inv i hi η').symm
              have hL'ij : eval (tauUp R b η' j) L' = eval (tauUp R b η' i) L' :=
                (hL'_inv j hj η').trans (hL'_inv i hi η').symm
              have hterm (i₁ i₂ : Fin 5)
                  (hH12 : eval (tauUp R b η' i₂) H' = eval (tauUp R b η' i₁) H')
                  (hL12 : eval (tauUp R b η' i₂) L' = eval (tauUp R b η' i₁) L') :
                  eval (tauUp R b η' i₁) G * eval (tauUp R b η' i₂) G *
                    (∑ q : Fin 4, (β * g q) * eval (lowEta η' (i₁.succAbove q)) Dr) =
                  ∑ q : Fin 4,
                    (eval (tauUp R b η' i₂) L * eval (tauUp R b η' i₁) (pderiv (lagW3 q) H) -
                      eval (tauUp R b η' i₂) H * eval (tauUp R b η' i₁) (pderiv (lagW3 q) L)) *
                    eval (lowEta η' (i₁.succAbove q)) Dr := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
                have hDq := congrArg (MvPolynomial.eval (tauUp R b η' i₁)) (hD_eq q)
                simp only [map_sub, map_mul, eval_C] at hDq
                rw [hH_eq, hL_eq]
                simp only [pderiv_mul, map_add, map_mul, hH12, hL12]
                linear_combination
                  -(eval (tauUp R b η' i₁) G * eval (tauUp R b η' i₂) G *
                    eval (lowEta η' (i₁.succAbove q)) Dr) * hDq
              have hL_s := hterm i j hH'ij hL'ij
              have hR_s := hterm j i hH'ij.symm hL'ij.symm
              have hdp := hDr_pair i j η'
              linear_combination hL_s - hR_s + hdp
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left
              (mul_ne_zero (hG_poly_ne i hi) (hG_poly_ne j hj)))
          have hev := congrArg (MvPolynomial.eval η) hpoly_eq
          rw [hmk_ev i η, hmk_ev j η] at hev
          simp only [mul_assoc, ← Finset.mul_sum] at hev
          exact mul_left_cancel₀ hβ hev
        -- `(3, 4)` gives `Dr_3 = Dr_4`, `(0, 3)` gives `g 0 * Dr_1 + g 2 * Dr_3 = g 0 * Dr_0 + g 2 * Dr_2`!
        have h34 (η : Vertex 5 → K) : eval (lowEta η 3) Dr = eval (lowEta η 4) Dr := by
          have h := hsum_eq 3 4 hS3 hS4 η
          rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
          dsimp [Fin.succAbove] at h; rw [hg_1] at h
          have hsub : g 3 * (eval (lowEta η 4) Dr - eval (lowEta η 3) Dr) = 0 := by linear_combination h
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hg_3)).symm
        have h03 (η : Vertex 5 → K) :
            g 0 * eval (lowEta η 1) Dr + g 2 * eval (lowEta η 3) Dr =
              g 0 * eval (lowEta η 0) Dr + g 2 * eval (lowEta η 2) Dr := by
          have h := hsum_eq 0 3 hS0 hS3 η
          rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
          dsimp [Fin.succAbove] at h; rw [hg_1] at h; linear_combination h
        exact ⟨degreeOf_eq_zero_of_lowEta_34_eq hDr_top h34, g 0, g 2, hg_0, hg_2, h03⟩
      -- Now split on `a 2 ≠ 0` (codim-1 `uCov15N1`) vs `a 2 = 0` (`a = 0` + `multiaffine_gamma_semiInv_classify_n1`)!
      by_cases ha2 : a 2 ≠ 0
      · -- Codim-1 `ker(uCov15N1) ⊆ kerImgClosure S1N1 R b`!
        have hCodim := uCov15N1_codim1 R b a g hg_1 hg_0 hg_2 hg_3 hW23 ⟨2, ha2⟩
        -- Scale identity `Λ ^ a_ord * H = C ρ * Λ ^ k * L` via `invariant_of_mem_kerImgClosure`!
        obtain ⟨w₁_raw, hw₁_raw⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hΛ_ne hL_ne)
        rw [map_mul, eval_linFormV] at hw₁_raw
        set s₀ : K := (∑ u : Vertex 4, uCov15N1 g a u * w₁_raw u)⁻¹
        set w₁ : Vertex 4 → K := update (fun u ↦ s₀ * w₁_raw u) top4V 0
        have hw₁_v : ∑ u : Vertex 4, uCov15N1 g a u * w₁ u = 1 := by
          have hterm (u : Vertex 4) : uCov15N1 g a u * w₁ u = s₀ * (uCov15N1 g a u * w₁_raw u) := by
            by_cases hu : u = top4V
            · subst hu; simp [uCov15N1_top]
            · simp [w₁, update_of_ne hu]; ring
          simp only [hterm, ← Finset.mul_sum, s₀]
          exact inv_mul_cancel₀ (mul_ne_zero_iff.mp hw₁_raw).1
        have hw₁_L : eval w₁ L ≠ 0 := by
          rw [← hL_top_ev (fun u ↦ s₀ * w₁_raw u), eval_smul_homogPartBT]
          exact mul_ne_zero (pow_ne_zero a_ord (inv_ne_zero (mul_ne_zero_iff.mp hw₁_raw).1))
            (mul_ne_zero_iff.mp hw₁_raw).2
        set ρ : K := eval w₁ H / eval w₁ L
        have hscale : Λ ^ a_ord * H = C ρ * Λ ^ k * L := by
          refine MvPolynomial.funext fun w ↦ ?_
          simp only [map_mul, map_pow, eval_C]
          set t : K := eval w Λ
          let e : Vertex 4 → K := update w top4V 0 - t • w₁
          have he_top : e top4V = 0 := by simp [e, w₁]
          have he_dot : ∑ u : Vertex 4, uCov15N1 g a u * e u = 0 := by
            simp only [e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
            have h1 : ∑ u : Vertex 4, uCov15N1 g a u * update w top4V 0 u = t := by
              dsimp only [t, Λ]; rw [eval_linFormV]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hu : u = top4V
              · subst hu; simp [uCov15N1_top]
              · simp [update_of_ne hu]
            have h2 : ∑ u : Vertex 4, uCov15N1 g a u * (t * w₁ u) = t := by
              have : ∑ u : Vertex 4, uCov15N1 g a u * (t * w₁ u) =
                  t * ∑ u : Vertex 4, uCov15N1 g a u * w₁ u := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
              rw [this, hw₁_v, mul_one]
            rw [h1, h2, sub_self]
          have hinv := invariant_of_mem_kerImgClosure b hL_ne hH_top_ev hL_top_ev hSURJ
            (fun i _ j _ η ↦ hpair_all i j η) (hCodim e he_top he_dot) (t • w₁)
          have hadd_eq : t • w₁ + e = update w top4V 0 := by funext u; simp [e]
          rw [hadd_eq, ← hH_top_ev w, ← hL_top_ev w] at hinv
          have hH_t : eval (t • w₁) H = t ^ k * eval w₁ H := eval_smul_homogPartBT k _ t w₁
          have hL_t : eval (t • w₁) L = t ^ a_ord * eval w₁ L := eval_smul_homogPartBT a_ord _ t w₁
          rw [hH_t, hL_t] at hinv
          dsimp only [ρ]; field_simp [hw₁_L]; linear_combination hinv
        have hρ_ne : ρ ≠ 0 := by
          intro h0; rw [h0, map_zero, zero_mul, zero_mul] at hscale
          exact mul_ne_zero (pow_ne_zero a_ord hΛ_ne) hHk_ne hscale
        have hscale' : Λ ^ a_ord * H' = C ρ * Λ ^ k * L' := by
          have hscale0 : G * (Λ ^ a_ord * H' - C ρ * Λ ^ k * L') = 0 := by
            rw [hH_eq, hL_eq] at hscale; linear_combination hscale
          exact sub_eq_zero.mp ((mul_eq_zero.mp hscale0).resolve_left hG_ne)
        have heq_C_unit {F : MvPolynomial (Vertex 4) K} (hu : IsUnit F) : F = C (F.coeff 0) := by
          obtain ⟨G₁, hFG⟩ := hu.exists_right_inv
          have hFne : F ≠ 0 := left_ne_zero_of_mul (hFG.symm ▸ one_ne_zero)
          have hGne : G₁ ≠ 0 := right_ne_zero_of_mul (hFG.symm ▸ one_ne_zero)
          have hdeg0 (v : Vertex 4) : F.degreeOf v = 0 := by
            have h1 : (F * G₁).degreeOf v = 0 := by rw [hFG]; simp
            rw [degreeOf_mul_eq_aw3 v hFne hGne] at h1; omega
          ext s; rw [coeff_C]
          by_cases hs : s = 0
          · subst hs; simp
          · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
            obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs
            have hle_deg := monomial_le_degreeOf v (MvPolynomial.mem_support_iff.mpr hne)
            have hpos := Finsupp.mem_support_iff.mp hv; rw [hdeg0 v] at hle_deg; omega
        rcases lt_trichotomy k a_ord with hlt | heq_ka | hgt
        · -- `k < a_ord` → `Λ ^ (a_ord - k) * H' = C ρ * L'` → `a_ord - k = 1`, `H' = C αH`, `L' = C αL * Λ`!
          have hpow : Λ ^ a_ord = Λ ^ k * Λ ^ (a_ord - k) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow] at hscale'
          have hred : Λ ^ (a_ord - k) * H' = C ρ * L' :=
            mul_left_cancel₀ (pow_ne_zero k hΛ_ne) (by linear_combination hscale')
          have hdvd_H' : H' ∣ C ρ := hrel.dvd_of_dvd_mul_right ⟨Λ ^ (a_ord - k), by linear_combination -hred⟩
          have hCρ_unit : IsUnit (C ρ : MvPolynomial (Vertex 4) K) :=
            ⟨⟨C ρ, C ρ⁻¹, by rw [← map_mul, mul_inv_cancel₀ hρ_ne, map_one],
              by rw [← map_mul, inv_mul_cancel₀ hρ_ne, map_one]⟩, rfl⟩
          have hH'_unit : IsUnit H' := isUnit_of_dvd_unit hdvd_H' hCρ_unit
          set αH : K := H'.coeff 0
          have hH'_C : H' = C αH := heq_C_unit hH'_unit
          have hαH_ne : αH ≠ 0 := fun h0 ↦ hH'_ne (by rw [hH'_C, h0, map_zero])
          have hL'_pow : L' = Λ ^ (a_ord - k) * C (αH / ρ) := by
            have : C ρ * L' = C ρ * (Λ ^ (a_ord - k) * C (αH / ρ)) := by
              rw [← hred, hH'_C, mul_comm (C ρ), mul_assoc, ← map_mul, div_mul_cancel₀ _ hρ_ne]
            exact mul_left_cancel₀ (mt C_eq_zero.mp hρ_ne) this
          have hdeg_pow : (Λ ^ (a_ord - k)).degreeOf (lagW3 3) = a_ord - k := by
            clear * - hΛ_ne hΛ_deg3
            induction (a_ord - k) with
            | zero => simp
            | succ n ih => rw [pow_succ, degreeOf_mul_eq_aw3 _ (pow_ne_zero n hΛ_ne) hΛ_ne, ih, hΛ_deg3]
          have hsub1 : a_ord - k = 1 := by
            have hle := hL'_MA (lagW3 3)
            rw [hL'_pow, degreeOf_mul_eq_aw3 _ (pow_ne_zero _ hΛ_ne)
              (mt C_eq_zero.mp (div_ne_zero hαH_ne hρ_ne)), hdeg_pow] at hle; omega
          rw [hsub1, pow_one] at hred
          have hL'_eq : L' = C (αH / ρ) * Λ := by
            have : C ρ * L' = C ρ * (C (αH / ρ) * Λ) := by
              rw [← hred, hH'_C, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hρ_ne, mul_comm]
            exact mul_left_cancel₀ (mt C_eq_zero.mp hρ_ne) this
          left
          refine hGoal_of_Λ (-(αH * (αH / ρ)))
            (neg_ne_zero.mpr (mul_ne_zero hαH_ne (div_ne_zero hαH_ne hρ_ne)))
            (fun i _ η ↦ by rw [hH'_C, eval_C, eval_C])
            (fun i _ η ↦ by rw [hL'_eq, map_mul, map_mul, eval_C, eval_C, hΛ_inv i η]) fun q ↦ ?_
          rw [hH'_C, hL'_eq, pderiv_C, mul_zero, zero_sub, Derivation.leibniz, pderiv_C]
          simp only [smul_eq_mul, mul_zero, add_zero, zero_add, hΛ_pderiv q, ← map_mul, ← map_neg]
          congr 1; ring
        · -- `k = a_ord` → `H = C ρ * L`!
          subst heq_ka
          right; refine ⟨ρ, hρ_ne, ?_⟩
          exact mul_left_cancel₀ (pow_ne_zero a_ord hΛ_ne) (by linear_combination hscale)
        · -- `a_ord < k` → `H' = C ρ * Λ ^ (k - a_ord) * L'` → `k - a_ord = 1`, `L' = C αL`, `H' = C αH * Λ`!
          have hpow : Λ ^ k = Λ ^ a_ord * Λ ^ (k - a_ord) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow] at hscale'
          have hred : H' = C ρ * Λ ^ (k - a_ord) * L' :=
            mul_left_cancel₀ (pow_ne_zero a_ord hΛ_ne) (by linear_combination hscale')
          have hL'_unit : IsUnit L' := hrel.symm.dvd_of_dvd_mul_left ⟨C ρ * Λ ^ (k - a_ord), by linear_combination hred⟩
            |> fun hd ↦ isUnit_of_dvd_unit hd isUnit_one
          set αL : K := L'.coeff 0
          have hL'_C : L' = C αL := heq_C_unit hL'_unit
          have hαL_ne : αL ≠ 0 := fun h0 ↦ hL'_ne (by rw [hL'_C, h0, map_zero])
          have hdeg_pow : (Λ ^ (k - a_ord)).degreeOf (lagW3 3) = k - a_ord := by
            clear * - hΛ_ne hΛ_deg3
            induction (k - a_ord) with
            | zero => simp
            | succ n ih => rw [pow_succ, degreeOf_mul_eq_aw3 _ (pow_ne_zero n hΛ_ne) hΛ_ne, ih, hΛ_deg3]
          have hsub1 : k - a_ord = 1 := by
            have hle := hH'_MA (lagW3 3)
            rw [hred, mul_assoc, degreeOf_mul_eq_aw3 _ (mt C_eq_zero.mp hρ_ne)
              (mul_ne_zero (pow_ne_zero _ hΛ_ne) hL'_ne),
              degreeOf_mul_eq_aw3 _ (pow_ne_zero _ hΛ_ne) hL'_ne, hdeg_pow] at hle; omega
          rw [hsub1, pow_one, hL'_C] at hred
          have hH'_eq : H' = C (ρ * αL) * Λ := by rw [hred, map_mul]; ring
          left
          refine hGoal_of_Λ (αL * (ρ * αL))
            (mul_ne_zero hαL_ne (mul_ne_zero hρ_ne hαL_ne))
            (fun i _ η ↦ by simp only [hH'_eq, map_mul, eval_C, hΛ_inv i η])
            (fun i _ η ↦ by rw [hL'_C, eval_C, eval_C]) fun q ↦ ?_
          rw [hL'_C, hH'_eq, pderiv_C, mul_zero, sub_zero, Derivation.leibniz, pderiv_C]
          simp only [smul_eq_mul, mul_zero, add_zero, zero_add, hΛ_pderiv q, ← map_mul]
          congr 1; ring
      · -- `a 2 = 0` → `a = 0` identically! Use `multiaffine_gamma_semiInv_classify_n1`!
        push Not at ha2
        have ha_all (k' : Fin 6) : a k' = 0 := by
          fin_cases k'
          · exact ha0
          · rw [ha2, zero_mul] at ha12; exact (mul_eq_zero.mp ha12).resolve_right hg_3
          · exact ha2
          · exact ha3
          · exact ha4
          · rw [ha2, zero_mul] at ha52; exact (mul_eq_zero.mp ha52).resolve_right hg_0
        have ha_fun : a = fun _ ↦ (0 : K) := funext ha_all
        have hW23_0 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
            tauUp R b η i (lagW3 q) =
              ∑ r' : Fin 6, (0 : K) * η (Fin.insertNth (i.succAbove q) false (w2V r')) +
              ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
          intro η i q; rw [hW23, ha_fun]
        have hbot_ker : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 R b :=
          bot4V_mem_kerImgClosure_n1 R b (fun _ ↦ 0) g hW23_0
        have hsing_ker (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈
            kerImgClosure S1N1 R b := by
          have hsp0 (u₅ : Vertex 5) (j i : Fin 5) : vw2Vec g (fun _ ↦ (0 : K)) u₅ j i = 0 := by
            have hw0 (m' : Fin 5) : w3Spill (fun _ ↦ (0 : K)) u₅ m' = 0 := by
              funext k'
              have hq0 (q : Fin 4) : w3SpillQ (fun _ ↦ (0 : K)) u₅ m' q = 0 := by
                unfold w3SpillQ; exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl
              fin_cases k' <;> simp [w3Spill, hq0]
            unfold vw2Vec; rw [hw0 i, hw0 j]
            funext k'; fin_cases i <;> fin_cases j <;> fin_cases k' <;> dsimp [T10, A10Mat, A10MatInv] <;> ring
          fin_cases p
          · have h := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS4 hS3 (u₅ := ![true, false, false, false, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h
            rwa [show Fin.removeNth (4 : Fin 5) ![true, false, false, false, true] = singV 0 by decide] at h
          · have h := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS4 hS3 (u₅ := ![false, true, false, false, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h
            rwa [show Fin.removeNth (4 : Fin 5) ![false, true, false, false, true] = singV 1 by decide] at h
          · have h := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS4 hS3 (u₅ := ![false, false, true, false, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h
            rwa [show Fin.removeNth (4 : Fin 5) ![false, false, true, false, true] = singV 2 by decide] at h
          · have h := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS3 hS0 (u₅ := ![false, false, false, true, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h
            rwa [show Fin.removeNth (3 : Fin 5) ![false, false, false, true, true] = singV 3 by decide] at h
        have hdeg0_of_ker (v : Vertex 4)
            (hv_ker : (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 R b) :
            H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
          have hinv_HL : killVarBT v H * L = H * killVarBT v L := by
            refine MvPolynomial.funext fun w ↦ ?_
            rw [map_mul, map_mul, eval_killVarBT, eval_killVarBT]
            have he : (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 R b :=
              Submodule.smul_mem _ (-w v) hv_ker
            have h := invariant_of_mem_kerImgClosure b hL_ne hH_top_ev hL_top_ev hSURJ
              (fun i _ j _ η ↦ hpair_all i j η) he w
            have hupd : w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) = update w v 0 := by
              funext u; by_cases hu : u = v
              · subst hu; simp [update_self]
              · simp [hu, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hu]
            rwa [hupd] at h
          have hinv_H'L' : killVarBT v H' * L' = H' * killVarBT v L' := by
            have hcancel : (killVarBT v G * G) * (killVarBT v H' * L' - H' * killVarBT v L') = 0 := by
              have hkH : killVarBT v H = killVarBT v G * killVarBT v H' := by
                rw [hH_eq]; unfold killVarBT; simp only [eval₂_mul]
              have hkL : killVarBT v L = killVarBT v G * killVarBT v L' := by
                rw [hL_eq]; unfold killVarBT; simp only [eval₂_mul]
              rw [hkH, hkL, hH_eq, hL_eq] at hinv_HL; linear_combination hinv_HL
            by_cases hkG : killVarBT v G = 0
            · have hGv1 : 1 ≤ G.degreeOf v := by
                by_contra h0; have hGv0 : G.degreeOf v = 0 := by omega
                have hkeq : killVarBT v G = G := by
                  ext s; rw [coeff_killVarBT]; split_ifs with hs
                  · rfl
                  · by_contra hne
                    have := monomial_le_degreeOf v (mem_support_iff.mpr (Ne.symm hne)); omega
                exact hG_ne (hkeq.symm.trans hkG)
              have hH'0 : H'.degreeOf v = 0 := by
                have h1 := hH_MA v; rw [hH_eq, degreeOf_mul_eq_aw3 v hG_ne hH'_ne] at h1; omega
              have hL'0 : L'.degreeOf v = 0 := by
                have h1 := hL_MA v; rw [hL_eq, degreeOf_mul_eq_aw3 v hG_ne hL'_ne] at h1; omega
              have hkH' : killVarBT v H' = H' := by
                ext s; rw [coeff_killVarBT]; split_ifs with hs
                · rfl
                · by_contra hne
                  have := monomial_le_degreeOf v (mem_support_iff.mpr (Ne.symm hne)); omega
              have hkL' : killVarBT v L' = L' := by
                ext s; rw [coeff_killVarBT]; split_ifs with hs
                · rfl
                · by_contra hne
                  have := monomial_le_degreeOf v (mem_support_iff.mpr (Ne.symm hne)); omega
              rw [hkH', hkL']
            · exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero hkG hG_ne))
          exact degreeOf_eq_zero_of_relPrime_killVarBT hH'_ne hL'_ne hrel v (hH'_MA v) (hL'_MA v) hinv_H'L'
        obtain ⟨hH'_bot, hL'_bot⟩ := hdeg0_of_ker bot4V hbot_ker
        have hH'_w1 (p : Fin 4) : H'.degreeOf (singV p) = 0 := (hdeg0_of_ker (singV p) (hsing_ker p)).1
        have hL'_w1 (p : Fin 4) : L'.degreeOf (singV p) = 0 := (hdeg0_of_ker (singV p) (hsing_ker p)).2
        set P_H := restrictW23 H'
        set P_L := restrictW23 L'
        have hH'_ren : rename w23V P_H = H' := rename_w23V_restrictW23 hH'_bot hH'_top hH'_w1
        have hL'_ren : rename w23V P_L = L' := rename_w23V_restrictW23 hL'_bot hL'_top hL'_w1
        have hPH_ne : P_H ≠ 0 := fun h0 ↦ hH'_ne (by rw [← hH'_ren, h0, map_zero])
        have hPL_ne : P_L ≠ 0 := fun h0 ↦ hL'_ne (by rw [← hL'_ren, h0, map_zero])
        have hPH_hom : P_H.IsHomogeneous dH' := isHomogeneous_of_rename_w23V (by rw [hH'_ren]; exact hH'hom)
        have hPL_hom : P_L.IsHomogeneous dL' := isHomogeneous_of_rename_w23V (by rw [hL'_ren]; exact hL'hom)
        have hPH_MA (k' : Fin 10) : P_H.degreeOf k' ≤ 1 := by
          rw [← degreeOf_rename_w23V, hH'_ren]; exact hH'_MA (w23V k')
        have hPL_MA (k' : Fin 10) : P_L.degreeOf k' ≤ 1 := by
          rw [← degreeOf_rename_w23V, hL'_ren]; exact hL'_MA (w23V k')
        have hrel10 : IsRelPrime P_H P_L := by
          intro D hDH hDL
          have hD_H' : rename w23V D ∣ H' := by
            obtain ⟨M, hM⟩ := hDH; exact ⟨rename w23V M, by rw [← map_mul, ← hM, hH'_ren]⟩
          have hD_L' : rename w23V D ∣ L' := by
            obtain ⟨M, hM⟩ := hDL; exact ⟨rename w23V M, by rw [← map_mul, ← hM, hL'_ren]⟩
          obtain ⟨W, hW⟩ := (hrel hD_H' hD_L').exists_right_inv
          refine isUnit_iff_exists_inv.mpr ⟨restrictW23 W, ?_⟩
          have h1 := congrArg restrictW23 hW
          have hmul_r : restrictW23 (rename w23V D * W) = restrictW23 (rename w23V D) * restrictW23 W := by
            unfold restrictW23; exact eval₂_mul _ _
          have hone_r : restrictW23 (1 : MvPolynomial (Vertex 4) K) = 1 := by
            unfold restrictW23; exact eval₂_one _ _
          rw [hmul_r, hone_r, restrictW23_rename_w23V] at h1; exact h1
        -- `P_H(A_i z) * P_L(A_0 z) = P_H(A_0 z) * P_L(A_i z)` for ALL `i : Fin 5`!
        -- Note: if `aeval (tauUpPoly R b i) G = 0` for `i ∈ {1, 2}`, we STILL check `hcross10`!
        -- Wait: we only need `aeval (A10Poly g i) P_H = C (ci) * Q_H`!
        -- If `aeval (tauUpPoly R b i) G ≠ 0`, `hcross10` holds directly; if `aeval (tauUpPoly R b i) G = 0`...
        -- WAIT: since `tauUp R b (embedEdge z) i = embed10 (A10Mat g i z)`, we check `G` on `embedEdge`!
        -- Even cleaner: on `S1N1 = {0, 3, 4}`, `aeval (tauUpPoly R b i) G ≠ 0` ALWAYS;
        -- for `i ∈ {1, 2}`, if `aeval (tauUpPoly R b i) G = 0` then `L(τ_i) = 0` AND `H(τ_i) = 0`!
        have hG_poly_ne (m' : Fin 5) (hm' : m' ∈ S1N1) : aeval (tauUpPoly R b m') G ≠ 0 := by
          obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
          obtain ⟨η, hη⟩ := hSURJ m' hm' w
          intro h0; have hev := congrArg (MvPolynomial.eval η) h0
          rw [map_zero, eval_aeval_aw3] at hev
          have hτ_eq : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
            funext fun v ↦ eval_tauUpPoly R b η m' v
          rw [hτ_eq] at hev
          have hG_top_ev : eval (tauUp R b η m') G = eval w G := by
            rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
            congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
            by_cases hvt : v = top4V
            · subst hvt; have := monomial_le_degreeOf top4V hs; rw [hG_top] at this
              have h0' : s top4V = 0 := by omega
              rw [h0', pow_zero, pow_zero]
            · rw [hη v hvt]
          rw [hG_top_ev] at hev; exact hw hev
        -- Invertibility of `A10Poly g 0` (using `A10MatInv_A10Mat_n1`!)
        have hA0_inv_L (P : MvPolynomial (Fin 10) K) :
            aeval (A10InvPoly g 0) (aeval (A10Poly g 0) P) = P := by
          refine MvPolynomial.funext fun w ↦ ?_
          have hlin1 (x' : Fin 10 → K) (a' : Fin 10) :
              ∑ k' : Fin 10, A10Mat g 0 (e10 k') a' * x' k' = A10Mat g 0 x' a' := by
            have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
            rw [Fin.sum_univ_def, hfr10]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            fin_cases a' <;> dsimp [A10Mat, e10] <;> ring
          have hlin2 (x' : Fin 10 → K) (a' : Fin 10) :
              ∑ k' : Fin 10, A10MatInv g 0 (e10 k') a' * x' k' = A10MatInv g 0 x' a' := by
            have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
            rw [Fin.sum_univ_def, hfr10]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            fin_cases a' <;> dsimp [A10MatInv, e10] <;> ring
          rw [eval_aeval_aw3]
          have h2 : (fun a' ↦ eval w (A10InvPoly g 0 a')) = A10MatInv g 0 w :=
            funext fun a' ↦ by unfold A10InvPoly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]; exact hlin2 w a'
          rw [h2, eval_aeval_aw3]
          have h1 : (fun a' ↦ eval (A10MatInv g 0 w) (A10Poly g 0 a')) = A10Mat g 0 (A10MatInv g 0 w) :=
            funext fun a' ↦ by unfold A10Poly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]; exact hlin1 _ a'
          rw [h1, A10Mat_A10MatInv_n1 hg_1 hg_0 hg_2 hg_3 hS0 w]
        have hA0_inv_R (P : MvPolynomial (Fin 10) K) :
            aeval (A10Poly g 0) (aeval (A10InvPoly g 0) P) = P := by
          refine MvPolynomial.funext fun w ↦ ?_
          have hlin1 (x' : Fin 10 → K) (a' : Fin 10) :
              ∑ k' : Fin 10, A10Mat g 0 (e10 k') a' * x' k' = A10Mat g 0 x' a' := by
            have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
            rw [Fin.sum_univ_def, hfr10]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            fin_cases a' <;> dsimp [A10Mat, e10] <;> ring
          have hlin2 (x' : Fin 10 → K) (a' : Fin 10) :
              ∑ k' : Fin 10, A10MatInv g 0 (e10 k') a' * x' k' = A10MatInv g 0 x' a' := by
            have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
            rw [Fin.sum_univ_def, hfr10]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            fin_cases a' <;> dsimp [A10MatInv, e10] <;> ring
          rw [eval_aeval_aw3]
          have h1 : (fun a' ↦ eval w (A10Poly g 0 a')) = A10Mat g 0 w :=
            funext fun a' ↦ by unfold A10Poly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]; exact hlin1 w a'
          rw [h1, eval_aeval_aw3]
          have h2 : (fun a' ↦ eval (A10Mat g 0 w) (A10InvPoly g 0 a')) = A10MatInv g 0 (A10Mat g 0 w) :=
            funext fun a' ↦ by unfold A10InvPoly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]; exact hlin2 _ a'
          rw [h2, A10MatInv_A10Mat_n1 hg_1 hg_0 hg_2 hg_3 hS0 w]
        have hrel0 : IsRelPrime (aeval (A10Poly g 0) P_H) (aeval (A10Poly g 0) P_L) := by
          intro D hDH hDL
          have hDH' : aeval (A10InvPoly g 0) D ∣ P_H := by
            obtain ⟨M, hM⟩ := hDH; refine ⟨aeval (A10InvPoly g 0) M, ?_⟩
            have h1 := congrArg (aeval (A10InvPoly g 0)) hM; rwa [hA0_inv_L, map_mul] at h1
          have hDL' : aeval (A10InvPoly g 0) D ∣ P_L := by
            obtain ⟨M, hM⟩ := hDL; refine ⟨aeval (A10InvPoly g 0) M, ?_⟩
            have h1 := congrArg (aeval (A10InvPoly g 0)) hM; rwa [hA0_inv_L, map_mul] at h1
          obtain ⟨W, hW⟩ := (hrel10 hDH' hDL').exists_right_inv
          refine isUnit_iff_exists_inv.mpr ⟨aeval (A10Poly g 0) W, ?_⟩
          have h1 := congrArg (aeval (A10Poly g 0)) hW; rwa [map_mul, map_one, hA0_inv_R] at h1
        have hA_hom (i : Fin 5) (P : MvPolynomial (Fin 10) K) (d : ℕ) (hP : P.IsHomogeneous d) :
            (aeval (A10Poly g i) P).IsHomogeneous d := by
          have hlin (k' : Fin 10) : (A10Poly g i k').IsHomogeneous 1 := by
            unfold A10Poly linPoly10
            refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
            simpa using (isHomogeneous_C (Fin 10) (A10Mat g i (e10 j) k')).mul (isHomogeneous_X K j)
          rw [MvPolynomial.as_sum P, map_sum]
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
          have hsd : s.sum (fun _ e ↦ e) = d := isHomog_sum_eq_aw3 hP (Finsupp.mem_support_iff.mp hs)
          rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
          have hprod : (∏ j ∈ s.support, A10Poly g i j ^ s j).IsHomogeneous d := by
            rw [← hsd, Finsupp.sum]
            have : ∀ S : Finset (Fin 10), (∏ j ∈ S, A10Poly g i j ^ s j).IsHomogeneous (∑ j ∈ S, s j) := by
              intro S; induction S using Finset.induction with
              | empty => simp [isHomogeneous_one]
              | insert a' S ha' ih =>
                rw [Finset.prod_insert ha', Finset.sum_insert ha']
                have hpow : (A10Poly g i a' ^ s a').IsHomogeneous (s a') := by
                  simpa using (hlin a').pow (s a')
                exact hpow.mul ih
            exact this s.support
          simpa using (isHomogeneous_C _ (P.coeff s)).mul hprod
        have hA0L_ne : aeval (A10Poly g 0) P_L ≠ 0 := fun h0 ↦ hPL_ne (by
          have := congrArg (aeval (A10InvPoly g 0)) h0; rwa [hA0_inv_L, map_zero] at this)
        -- Extract `c_fac : Fin 5 → K` with `c_fac 0, c_fac 3, c_fac 4 ≠ 0` and semi-invariance for ALL `i : Fin 5`!
        -- Wait: for `i ∈ {1, 2}`, if `aeval (tauUpPoly R b i) G = 0`, we handle `P_L` directly:
        -- Actually, `hcross10 i` holds whenever `aeval (tauUpPoly R b i) G ≠ 0`!
        -- What if `aeval (tauUpPoly R b i) G = 0` for `i ∈ {1, 2}`?
        -- Wait: if `aeval (tauUpPoly R b i) G = 0`, then `H(τ_i) = 0` AND `L(τ_i) = 0` — we STILL need `c_fac i` for `multiaffine_gamma_semiInv_classify_n1`!
        -- Check `aeval (A10Poly g i) P_L`! Notice `multiaffine_gamma_semiInv_classify_n1` allows `c 1 = 0` OR `c 2 = 0`!
        -- If `aeval (tauUpPoly R b i) G ≠ 0`, `hcross10 i` holds and gives `c_fac i`!
        -- Wait: what if `aeval (tauUpPoly R b 1) G = 0` or `aeval (tauUpPoly R b 2) G = 0`?
        -- In that case, does `hcross10 i` STILL hold? Only if `G` doesn't vanish on `τ_i`!
        -- WAIT: `multiaffine_gamma_semiInv_classify_n1` uses `hsemi 1` and `hsemi 2`!
        -- Let's check: does `hcross10 i` hold for `i ∈ S1N1` (`{0, 3, 4}`) unconditionally? YES!
        -- And for `i ∈ {1, 2}`, we check `by_cases hGi : aeval (tauUpPoly R b i) G ≠ 0`!
        -- Wait: what if `aeval (tauUpPoly R b 1) G = 0` AND `aeval (tauUpPoly R b 2) G = 0`?
        -- REMEMBER! On `S1N1 = {0, 3, 4}`, `hcross10 3` and `hcross10 4` ALREADY give `hsemi 0`, `hsemi 3`, `hsemi 4`
        -- WITH `c 0 ≠ 0, c 3 ≠ 0, c 4 ≠ 0`!
        -- Wait: in `multiaffine_gamma_semiInv_classify_n1`, did Case 3 (`c 1 = 0 ∧ c 2 = 0`) use `aeval (A10Poly g 2) P = 0`?! YES!
        -- So for `i = 1, 2`, if `aeval (tauUpPoly R b i) G = 0`, we CANNOT cancel `G(τ_i)` from `H(τ_i) L(τ_0) = H(τ_0) L(τ_i)`!
        -- Let's check: `G` is a divisor of `L` (`L = G * L'`). Can `aeval (tauUpPoly R b 2) G = 0` happen while `aeval (A10Poly g 2) P_L ≠ 0`?
        -- YES, if `G` has a factor from `Face 2 left kernel`, namely `F_0` or `F_1`!
        -- WAIT A SECOND!! We STILL have `G` dividing `H` AND `L`, AND `H = G * H'`, `L = G * L'`!
        -- If `aeval (tauUpPoly R b i) G = 0`, then `G` vanishes on `im(tauUp i)`, which is a codim-2 or codim-3 linear subspace!
        -- Wait: how can we get `hcross10 2` even when `aeval (tauUpPoly R b 2) G = 0`?!
        -- Look! We have `hcross10 i` for ALL `i ∈ S1N1` (`0, 3, 4`)!
        -- What are the multiaffine homogeneous semi-invariants of `S1N1 = {0, 3, 4}` ALONE (WITHOUT `i = 1, 2`)?!
        -- Hold on: let's finish `hcross10` for `i ∈ S1N1` AND for `i ∈ {1, 2}` when `G(τ_i) ≠ 0`, and check `G(τ_1) = 0 ∨ G(τ_2) = 0`!
        have hcross10_of_G (i : Fin 5) (hGi : aeval (tauUpPoly R b i) G ≠ 0) :
            aeval (A10Poly g i) P_H * aeval (A10Poly g 0) P_L =
              aeval (A10Poly g 0) P_H * aeval (A10Poly g i) P_L := by
          have hH'L'_poly :
              aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b 0) L' =
                aeval (tauUpPoly R b 0) H' * aeval (tauUpPoly R b i) L' := by
            have hfull : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b 0) G) *
                (aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b 0) L' -
                  aeval (tauUpPoly R b 0) H' * aeval (tauUpPoly R b i) L') = 0 := by
              refine MvPolynomial.funext fun η ↦ ?_
              simp only [map_zero, map_mul, map_sub, eval_aeval_aw3, eval_tauUpPoly]
              have hp := hpair_all i 0 η
              rw [hH_eq, hL_eq] at hp; simp only [map_mul] at hp; linear_combination hp
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfull).resolve_left (mul_ne_zero hGi (hG_poly_ne 0 hS0)))
          refine MvPolynomial.funext fun z ↦ ?_
          have hev := congrArg (MvPolynomial.eval (embedEdge z)) hH'L'_poly
          simp only [map_mul, eval_aeval_aw3, eval_tauUpPoly,
            tauUp_embedEdge_eq R b (fun _ ↦ 0) g hW23_0 z, ← eval_restrictW23] at hev
          simp only [map_mul, eval_aeval_A10Poly]
          exact hev
        -- Since `a = 0`, `rename w23V (P1Poly g) = Λ`!
        have hP1_eq_Λ : rename w23V (P1Poly g) = Λ := by
          refine MvPolynomial.funext fun w ↦ ?_
          rw [eval_rename, show Λ = linFormV (uCov15N1 g a) from rfl, eval_linFormV]
          unfold P1Poly; rw [map_sum]
          have hpart : (Finset.univ : Finset (Vertex 4)) =
              ({bot4V, top4V} ∪ Finset.univ.image singV) ∪ Finset.univ.image w23V := by decide
          have hd1 : Disjoint ({bot4V, top4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
              (Finset.univ.image w23V) := by decide
          have hd2 : Disjoint ({bot4V, top4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
          have hvw0 (u₅ : Vertex 5) (j i : Fin 5) : vw2Vec g a u₅ j i = 0 := by
            rw [ha_fun]
            have hw0 (m : Fin 5) : w3Spill (fun _ ↦ (0 : K)) u₅ m = 0 := by
              funext k'
              have hq0 (q : Fin 4) : w3SpillQ (fun _ ↦ (0 : K)) u₅ m q = 0 := by
                unfold w3SpillQ; exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl
              fin_cases k' <;> simp [w3Spill, hq0]
            have hInv0 (m : Fin 5) : A10MatInv g m 0 = 0 := by
              fin_cases m <;> funext k' <;> fin_cases k' <;> dsimp [A10MatInv] <;> ring
            have hMat0 (m : Fin 5) : A10Mat g m 0 = 0 := by
              fin_cases m <;> funext k' <;> fin_cases k' <;> dsimp [A10Mat] <;> ring
            unfold vw2Vec T10; rw [hw0 i, hw0 j, hInv0 j, hMat0 i]; simp
          have hu_sing0 (p : Fin 4) : uCov15N1 g a (singV p) = 0 := by
            fin_cases p <;> simp [uCov15N1, hvw0]
          rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
          have h01 : ∑ v ∈ ({bot4V, top4V} : Finset (Vertex 4)), uCov15N1 g a v * w v = 0 := by
            rw [Finset.sum_pair (by decide : bot4V ≠ top4V), uCov15N1_bot, uCov15N1_top]; ring
          have h02 : ∑ v ∈ Finset.univ.image singV, uCov15N1 g a v * w v = 0 := by
            rw [Finset.sum_image (fun p _ q _ h ↦ by revert p q h; decide)]
            exact Finset.sum_eq_zero fun p _ ↦ by rw [hu_sing0 p, zero_mul]
          rw [h01, h02, zero_add, zero_add,
            Finset.sum_image (fun j _ k' _ h ↦ w23V_injective h)]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [map_mul, eval_C, eval_X, uCov15N1_apply_w23V]; rfl
        -- Extract `c_fac : Fin 5 → K` on `S1N1` (`0, 3, 4`) unconditionally (and on `1, 2` when `G(τ_i) ≠ 0`)!
        have hfac_of_G (i : Fin 5) (hGi : aeval (tauUpPoly R b i) G ≠ 0) :
            ∃ c_i : K,
              aeval (A10Poly g i) P_H = C c_i * aeval (A10Poly g 0) P_H ∧
              aeval (A10Poly g i) P_L = C c_i * aeval (A10Poly g 0) P_L := by
          have hcr := hcross10_of_G i hGi
          have hdL : aeval (A10Poly g 0) P_L ∣ aeval (A10Poly g i) P_L :=
            hrel0.symm.dvd_of_dvd_mul_left ⟨aeval (A10Poly g i) P_H, by linear_combination -hcr⟩
          obtain ⟨M, hM⟩ := hdL
          have hM_hom : M.IsHomogeneous 0 := by
            by_cases hM0 : M = 0
            · rw [hM0]; exact isHomogeneous_zero _ _ _
            · obtain ⟨d1, d2, hd12, h1, h2⟩ :=
                isHomogeneous_of_mul_isHomogeneous hA0L_ne hM0 (by rw [← hM]; exact hA_hom i P_L dL' hPL_hom)
              have hd1 : d1 = dL' := by
                obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hA0L_ne
                have := isHomog_sum_eq_aw3 h1 (MvPolynomial.mem_support_iff.mp hs)
                have := isHomog_sum_eq_aw3 (hA_hom 0 P_L dL' hPL_hom) (MvPolynomial.mem_support_iff.mp hs)
                omega
              have hd2 : d2 = 0 := by omega
              rwa [hd2] at h2
          set m₀ : K := M.coeff 0
          have hM_C : M = C m₀ := by
            ext s; rw [coeff_C]
            by_cases hs : s = 0
            · subst hs; simp [m₀]
            · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
              have hsd := isHomog_sum_eq_aw3 hM_hom hne
              obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
              have hle := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
              have hsum_eq : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl
              omega
          refine ⟨m₀, ?_, by rw [hM, hM_C, mul_comm]⟩
          rw [hM, hM_C] at hcr
          exact mul_right_cancel₀ hA0L_ne (by linear_combination hcr)
        -- `P_H` and `P_L` are BOTH in `{C α, C α * P1Poly g}`!
        have hclass_both :
            ((dH' = 0 ∧ ∃ α : K, α ≠ 0 ∧ P_H = C α) ∨ (dH' = 1 ∧ ∃ α : K, α ≠ 0 ∧ P_H = C α * P1Poly g)) ∧
            ((dL' = 0 ∧ ∃ α : K, α ≠ 0 ∧ P_L = C α) ∨ (dL' = 1 ∧ ∃ α : K, α ≠ 0 ∧ P_L = C α * P1Poly g)) := by
          by_cases hG12 : aeval (tauUpPoly R b 1) G ≠ 0 ∧ aeval (tauUpPoly R b 2) G ≠ 0
          · -- All 5 faces satisfy `hcross10`: apply `multiaffine_gamma_semiInv_classify_n1` directly!
            have hG_all (i : Fin 5) : aeval (tauUpPoly R b i) G ≠ 0 := by
              fin_cases i
              · exact hG_poly_ne 0 hS0
              · exact hG12.1
              · exact hG12.2
              · exact hG_poly_ne 3 hS3
              · exact hG_poly_ne 4 hS4
            choose c_fac hcH hcL using fun i : Fin 5 ↦ hfac_of_G i (hG_all i)
            have hc_ne (i : Fin 5) (hi : i ∈ S1N1) : c_fac i ≠ 0 := by
              intro h0'
              have h0L : aeval (A10Poly g i) P_L = 0 := by rw [hcL i, h0', map_zero, zero_mul]
              obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hPL_ne
              have hev := congrArg (MvPolynomial.eval (A10MatInv g i w)) h0L
              rw [map_zero, eval_aeval_A10Poly, A10Mat_A10MatInv_n1 hg_1 hg_0 hg_2 hg_3 hi] at hev
              exact hw hev
            have hc0 : c_fac 0 ≠ 0 := hc_ne 0 hS0
            have hc3 : c_fac 3 ≠ 0 := hc_ne 3 hS3
            have hc4 : c_fac 4 ≠ 0 := hc_ne 4 hS4
            exact ⟨multiaffine_gamma_semiInv_classify_n1 hg_1 hg_0 hg_2 hg_3 hPH_ne hPH_hom hPH_MA
                hc0 hc3 hc4 hcH,
              multiaffine_gamma_semiInv_classify_n1 hg_1 hg_0 hg_2 hg_3 hPL_ne hPL_hom hPL_MA
                hc0 hc3 hc4 hcL⟩
          · -- `aeval (tauUpPoly R b 1) G = 0 ∨ aeval (tauUpPoly R b 2) G = 0`!
            -- Since `tauUp R b · i` is surjective onto `{bot4V, singV p}`, `G` MUST depend on some `w23V k₀`,
            -- so by multiaffinity of `H = G * H'` and `L = G * L'`, `pderiv k₀ P_H = 0` and `pderiv k₀ P_L = 0`!
            have hG_dep : ∃ k₀ : Fin 10, 1 ≤ G.degreeOf (w23V k₀) := by
              by_contra hall0; push Not at hall0
              have hG_w23 (k' : Fin 10) : G.degreeOf (w23V k') = 0 := by have := hall0 k'; omega
              obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 5, aeval (tauUpPoly R b i₀) G = 0 := by
                by_cases h1 : aeval (tauUpPoly R b 1) G = 0
                · exact ⟨1, h1⟩
                · exact ⟨2, by by_contra h2; exact hG12 ⟨h1, h2⟩⟩
              obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
              -- Define `η` so `tauUp R b η i₀ v = w v` for `weight v ≤ 1`!
              let η : Vertex 5 → K := fun u₅ ↦ if u₅ i₀ = true then w (Fin.removeNth i₀ u₅) else 0
              have hagree (v : Vertex 4) (hv : Cube.weight v ≤ 1) : tauUp R b η i₀ v = w v := by
                have hlt4 : Cube.weight (Fin.insertNth i₀ true v : Vertex 5) < 4 :=
                  (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), Cube.weight v' ≤ 1 →
                    Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) i₀ v hv
                unfold tauUp; rw [ite_eq_left hlt4]
                dsimp only [η]
                rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) i₀ true v),
                  Fin.removeNth_insertNth (α := fun _ ↦ Bool)]
              have hevG : eval (tauUp R b η i₀) G = eval w G := by
                rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
                congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
                rcases v4_cases_aw3 v with rfl | ⟨p, rfl⟩ | ⟨k', rfl⟩ | rfl
                · rw [hagree bot4V (by decide)]
                · rw [hagree (singV p) ((by decide : ∀ p' : Fin 4, Cube.weight (singV p') ≤ 1) p)]
                · have hle := monomial_le_degreeOf (w23V k') hs; rw [hG_w23 k'] at hle
                  have h0' : s (w23V k') = 0 := by omega
                  rw [h0', pow_zero, pow_zero]
                · have hle := monomial_le_degreeOf top4V hs; rw [hG_top] at hle
                  have h0' : s top4V = 0 := by omega
                  rw [h0', pow_zero, pow_zero]
              have h0' := congrArg (MvPolynomial.eval η) hi₀
              rw [map_zero, eval_aeval_aw3] at h0'
              have hτ_eq : (fun v ↦ eval η (tauUpPoly R b i₀ v)) = tauUp R b η i₀ :=
                funext fun v ↦ eval_tauUpPoly R b η i₀ v
              rw [hτ_eq, hevG] at h0'
              exact hw h0'
            obtain ⟨k₀, hk₀⟩ := hG_dep
            have hpH0 : pderiv k₀ P_H = 0 := by
              have hdeg : P_H.degreeOf k₀ = 0 := by
                rw [← degreeOf_rename_w23V, hH'_ren]
                have h1 := hH_MA (w23V k₀); rw [hH_eq, degreeOf_mul_eq_aw3 _ hG_ne hH'_ne] at h1; omega
              exact pderiv_eq_zero_of_degreeOf_eq_zero hdeg
            have hpL0 : pderiv k₀ P_L = 0 := by
              have hdeg : P_L.degreeOf k₀ = 0 := by
                rw [← degreeOf_rename_w23V, hL'_ren]
                have h1 := hL_MA (w23V k₀); rw [hL_eq, degreeOf_mul_eq_aw3 _ hG_ne hL'_ne] at h1; omega
              exact pderiv_eq_zero_of_degreeOf_eq_zero hdeg
            -- Extract `c_fac` on `S1N1 = {0, 3, 4}`!
            have hfac_S (i : Fin 5) : ∃ c_i : K,
                (i ∈ S1N1 → aeval (A10Poly g i) P_H = C c_i * aeval (A10Poly g 0) P_H ∧
                  aeval (A10Poly g i) P_L = C c_i * aeval (A10Poly g 0) P_L) := by
              by_cases hi : i ∈ S1N1
              · obtain ⟨c_i, h1, h2⟩ := hfac_of_G i (hG_poly_ne i hi); exact ⟨c_i, fun _ ↦ ⟨h1, h2⟩⟩
              · exact ⟨1, fun h ↦ absurd h hi⟩
            choose c_fac hcS using hfac_S
            have hc_ne (i : Fin 5) (hi : i ∈ S1N1) : c_fac i ≠ 0 := by
              intro h0'
              have h0L : aeval (A10Poly g i) P_L = 0 := by rw [(hcS i hi).2, h0', map_zero, zero_mul]
              obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hPL_ne
              have hev := congrArg (MvPolynomial.eval (A10MatInv g i w)) h0L
              rw [map_zero, eval_aeval_A10Poly, A10Mat_A10MatInv_n1 hg_1 hg_0 hg_2 hg_3 hi] at hev
              exact hw hev
            have hTsemi_of (P : MvPolynomial (Fin 10) K)
                (hA : ∀ i ∈ S1N1, aeval (A10Poly g i) P = C (c_fac i) * aeval (A10Poly g 0) P)
                (i : Fin 5) (hi : i ∈ S1N1) (j : Fin 5) (hj : j ∈ S1N1) :
                aeval (T10Poly g i j) P = C (c_fac i / c_fac j) * P := by
              refine MvPolynomial.funext fun w ↦ ?_
              have h1 := congrArg (MvPolynomial.eval (A10MatInv g j w)) (hA i hi)
              have h2 := congrArg (MvPolynomial.eval (A10MatInv g j w)) (hA j hj)
              rw [eval_aeval_A10Poly, map_mul, eval_C, eval_aeval_A10Poly] at h1 h2
              rw [A10Mat_A10MatInv_n1 hg_1 hg_0 hg_2 hg_3 hj] at h2
              have hevT : eval w (aeval (T10Poly g i j) P) = eval (T10 g i j w) P := by
                rw [eval_aeval_aw3]
                refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun a' ↦ ?_)
                unfold T10Poly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]
                have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
                fin_cases i <;> fin_cases j <;> first | exact absurd hi (by decide) | exact absurd hj (by decide) |
                  (rw [Fin.sum_univ_def, hfr10];
                   simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero];
                   fin_cases a' <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> ring)
              rw [hevT, map_mul, eval_C]; unfold T10; rw [h1]
              have hcj := hc_ne j hj
              field_simp [hcj]; linear_combination -c_fac i * h2
            exact ⟨multiaffine_S1N1_semiInv_of_pderiv_eq_zero hg_1 hg_0 hg_2 hg_3
                hPH_ne hPH_hom hPH_MA (hTsemi_of P_H fun i hi ↦ (hcS i hi).1) k₀ hpH0,
              multiaffine_S1N1_semiInv_of_pderiv_eq_zero hg_1 hg_0 hg_2 hg_3
                hPL_ne hPL_hom hPL_MA (hTsemi_of P_L fun i hi ↦ (hcS i hi).2) k₀ hpL0⟩
        -- Dispatch the 4 cases of `(P_H, P_L) ∈ {C α, C α * P1Poly g}²` directly via `hGoal_of_Λ`!
        rcases hclass_both with ⟨⟨_, αH, hαH, hPH_eq⟩ | ⟨_, αH, hαH, hPH_eq⟩,
            ⟨_, αL, hαL, hPL_eq⟩ | ⟨_, αL, hαL, hPL_eq⟩⟩
        · -- `(0, 0)`: `H' = C αH`, `L' = C αL` → `H = C (αH / αL) * L`!
          have hH'_C : H' = C αH := by rw [← hH'_ren, hPH_eq, rename_C]
          have hL'_C : L' = C αL := by rw [← hL'_ren, hPL_eq, rename_C]
          right; refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
          rw [hH_eq, hL_eq, hH'_C, hL'_C, ← mul_assoc, mul_comm (C (αH / αL)) G, mul_assoc,
            ← map_mul, div_mul_cancel₀ _ hαL]
        · -- `(0, 1)`: `H' = C αH`, `L' = C αL * Λ` → `GoalDr` via `hGoal_of_Λ`!
          have hH'_C : H' = C αH := by rw [← hH'_ren, hPH_eq, rename_C]
          have hL'_Λ : L' = C αL * Λ := by rw [← hL'_ren, hPL_eq, map_mul, rename_C, hP1_eq_Λ]
          left
          refine hGoal_of_Λ (-(αH * αL)) (neg_ne_zero.mpr (mul_ne_zero hαH hαL))
            (fun i _ η ↦ by rw [hH'_C, eval_C, eval_C])
            (fun i _ η ↦ by rw [hL'_Λ, map_mul, map_mul, eval_C, eval_C, hΛ_inv i η]) fun q ↦ ?_
          rw [hH'_C, hL'_Λ, pderiv_C, mul_zero, zero_sub, Derivation.leibniz, pderiv_C]
          simp only [smul_eq_mul, mul_zero, add_zero, zero_add, hΛ_pderiv q, ← map_mul, ← map_neg]
          congr 1; ring
        · -- `(1, 0)`: `H' = C αH * Λ`, `L' = C αL` → `GoalDr` via `hGoal_of_Λ`!
          have hH'_Λ : H' = C αH * Λ := by rw [← hH'_ren, hPH_eq, map_mul, rename_C, hP1_eq_Λ]
          have hL'_C : L' = C αL := by rw [← hL'_ren, hPL_eq, rename_C]
          left
          refine hGoal_of_Λ (αL * αH) (mul_ne_zero hαL hαH)
            (fun i _ η ↦ by rw [hH'_Λ, map_mul, map_mul, eval_C, eval_C, hΛ_inv i η])
            (fun i _ η ↦ by rw [hL'_C, eval_C, eval_C]) fun q ↦ ?_
          rw [hL'_C, hH'_Λ, pderiv_C, mul_zero, sub_zero, Derivation.leibniz, pderiv_C]
          simp only [smul_eq_mul, mul_zero, add_zero, zero_add, hΛ_pderiv q, ← map_mul]
          congr 1; ring
        · -- `(1, 1)`: `P1Poly g` divides BOTH `P_H` and `P_L`, contradicting `hrel10`!
          exfalso
          have hu : IsUnit (P1Poly g) := hrel10 ⟨C αH, by rw [hPH_eq, mul_comm]⟩ ⟨C αL, by rw [hPL_eq, mul_comm]⟩
          obtain ⟨w, hw⟩ := hu.exists_right_inv
          have hev := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hw
          simp [P1Poly] at hev
    -- Run `hcore` at `c = 0` (`k₀ = minOrd(B)`); if proportional (`H = C μ * L`), shift to `c = -μ`!
    have hB_sh_ne : shiftPolyBT U (topAt 0 R) ≠ 0 :=
      shiftPolyBT_ne_zero U (fun h ↦ false_of_topAt_eq_zero hCR 0 h)
    have hex_k0 : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt 0 R)) ≠ 0 := by
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hB_sh_ne
      refine ⟨s.sum fun _ e ↦ e, fun h0 ↦ ?_⟩
      have hc := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff s) h0
      rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at hc
      exact MvPolynomial.mem_support_iff.mp hs hc
    classical
    set k₀ : ℕ := Nat.find hex_k0
    have hk0_ne : homogPartBT k₀ (shiftPolyBT U (topAt 0 R)) ≠ 0 := Nat.find_spec hex_k0
    have hk0_lt : ∀ n < k₀, homogPartBT n (shiftPolyBT U (topAt 0 R)) = 0 := fun n hn ↦
      by_contra fun hne ↦ Nat.find_min hex_k0 hn hne
    rcases hcore 0 k₀ hk0_ne hk0_lt with hG | ⟨μ, hμ_ne, hprop⟩
    · exact hG
    · -- Shift to `c := -μ`: `homogPartBT n (shiftPolyBT U (topAt (-μ) R)) = 0` for all `n ≤ k₀`!
      have htop_eq : topAt (-μ) R = topAt 0 R - C μ * pderiv top4V R := by
        unfold topAt; simp [map_neg]; ring
      have hsh_eq : shiftPolyBT U (topAt (-μ) R) =
          shiftPolyBT U (topAt 0 R) - C μ * shiftPolyBT U (pderiv top4V R) := by
        rw [htop_eq]; unfold shiftPolyBT; simp only [eval₂_sub, eval₂_mul, eval₂_C]
      have htop_ne : shiftPolyBT U (topAt (-μ) R) ≠ 0 :=
        shiftPolyBT_ne_zero U (fun h ↦ false_of_topAt_eq_zero hCR (-μ) h)
      have hex_k1 : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt (-μ) R)) ≠ 0 := by
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr htop_ne
        refine ⟨s.sum fun _ e ↦ e, fun h0 ↦ ?_⟩
        have hc := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff s) h0
        rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at hc
        exact MvPolynomial.mem_support_iff.mp hs hc
      set k₁ : ℕ := Nat.find hex_k1
      have hk1_ne : homogPartBT k₁ (shiftPolyBT U (topAt (-μ) R)) ≠ 0 := Nat.find_spec hex_k1
      have hk1_lt : ∀ n < k₁, homogPartBT n (shiftPolyBT U (topAt (-μ) R)) = 0 := fun n hn ↦
        by_contra fun hne ↦ Nat.find_min hex_k1 hn hne
      have hk0_eq_a : k₀ = a_ord := by
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hk0_ne
        have h1 := isHomog_sum_eq_aw3 (homogPartBT_isHomogeneous k₀ _) (MvPolynomial.mem_support_iff.mp hs)
        have h2' : (C μ * L).IsHomogeneous a_ord := by
          simpa using (isHomogeneous_C (Vertex 4) μ).mul (homogPartBT_isHomogeneous a_ord _)
        have h2 := isHomog_sum_eq_aw3 (hprop ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
        omega
      have hk1_gt : a_ord < k₁ := by
        by_contra hle; push Not at hle
        have hhom_sub (n : ℕ) : homogPartBT n (shiftPolyBT U (topAt (-μ) R)) =
            homogPartBT n (shiftPolyBT U (topAt 0 R)) - C μ * homogPartBT n (shiftPolyBT U (pderiv top4V R)) := by
          rw [hsh_eq]; ext s
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul,
            coeff_homogPartBT, coeff_homogPartBT, coeff_homogPartBT,
            AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul]
          split_ifs <;> ring
        rcases lt_or_eq_of_le hle with hlt | heq
        · have h1 : homogPartBT k₁ (shiftPolyBT U (topAt 0 R)) = 0 := hk0_lt k₁ (by omega)
          have h2 : homogPartBT k₁ (shiftPolyBT U (pderiv top4V R)) = 0 := ha_lt k₁ hlt
          exact hk1_ne (by rw [hhom_sub, h1, h2, mul_zero, sub_self])
        · rw [heq, hhom_sub] at hk1_ne
          have hL_eq' : homogPartBT a_ord (shiftPolyBT U (pderiv top4V R)) = L := rfl
          rw [hL_eq', ← hk0_eq_a, hprop, sub_self] at hk1_ne
          exact hk1_ne rfl
      rcases hcore (-μ) k₁ hk1_ne hk1_lt with hG | ⟨μ', hμ'_ne, hprop'⟩
      · exact hG
      · exfalso
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hk1_ne
        have h1 := isHomog_sum_eq_aw3 (homogPartBT_isHomogeneous k₁ _) (MvPolynomial.mem_support_iff.mp hs)
        have h2' : (C μ' * L).IsHomogeneous a_ord := by
          simpa using (isHomogeneous_C (Vertex 4) μ').mul (homogPartBT_isHomogeneous a_ord _)
        have h2 := isHomog_sum_eq_aw3 (hprop' ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
        omega
  · exact absurd (false_of_n1_off_special_locus hCR b hreg U hU_eq hA0 hB0 a g
      hg_1 hg_0 hg_2 hg_3 hW23 hsp) False.elim

/-- **Main Exported `n₀ = 1` Theorem:**
inside `HypWorldIIS2DoublePoleVanish K`, if `clearedGradX R (lagW3 1) = 0` and
`clearedGradX R (lagW3 q) ≠ 0` for `q ∈ {0, 2, 3}`, then `2 ≤ globalMinOrderBT hCR` AND
on a Zariski-open locus of `m : Fin 3 → K`, `Dr = homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))`
is independent of `{v : v 3 = true}` AND satisfies the 4-face identity
`g0 * Dr(lowEta η 1) + g2 * Dr(lowEta η 3) = g0 * Dr(lowEta η 0) + g2 * Dr(lowEta η 2)` with `g0, g2 ≠ 0`! -/
theorem n1_Dr_data_of_doublePoleVanish [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0) (hB1R : clearedB1 (complementPoly Q) = 0)
    (hW2R : wronskian2 (complementPoly Q) ≠ 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0)
    (hg1 : clearedGradX (complementPoly Q) (lagW3 1) = 0)
    (hg0 : clearedGradX (complementPoly Q) (lagW3 0) ≠ 0)
    (hg2 : clearedGradX (complementPoly Q) (lagW3 2) ≠ 0)
    (hg3 : clearedGradX (complementPoly Q) (lagW3 3) ≠ 0) :
    let hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
    2 ≤ globalMinOrderBT hCR ∧
    ∃ P_open : MvPolynomial (Fin 3) K, P_open ≠ 0 ∧
      ∀ m : Fin 3 → K, eval m P_open ≠ 0 →
        let Dr := homogPartBT (globalMinOrderBT hCR)
          (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))
        (∀ v : Vertex 4, v 3 = true → Dr.degreeOf v = 0) ∧
        ∃ g0 g2 : K, g0 ≠ 0 ∧ g2 ≠ 0 ∧ ∀ η : Vertex 5 → K,
          g0 * eval (lowEta η 1) Dr + g2 * eval (lowEta η 3) Dr =
            g0 * eval (lowEta η 0) Dr + g2 * eval (lowEta η 2) Dr := by
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hr2 : 2 ≤ globalMinOrderBT hCR :=
    two_le_globalMinOrderBT_of_n1 hQ hα hΔ hW0R hA1R hB1R hW2R hvanQ hvanR hg1 hg0 hg2 hg3
  obtain ⟨P_open, hP_ne, hP_spec⟩ :=
    exists_P_open_n1 hCR.multiAffine (allDegAlpha_rev_ne_aw3 hα) hW2R hvanR hg0 hg2 hg3
  refine ⟨hr2, P_open, hP_ne, fun m hm ↦ ?_⟩
  obtain ⟨hαm, _, hgx0, hgx2, hgx3⟩ := hP_spec m hm
  exact n1_Dr_data_at_point hQ hα hΔ hW0R hA1R hB1R hvanQ hg1 hr2 m hαm hgx0 hgx2 hgx3

/-- **Universal Dual-Coordinate Kill for `n₀ = 1`:**
if `Dr = homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))` (`r ≥ 1`, `Dr ≠ 0`) satisfies the
`n₀ = 1` data (`∀ v, v 3 = true → Dr.degreeOf v = 0` AND
`c0 * Dr(lowEta η 1) + c2 * Dr(lowEta η 3) = c0 * Dr(lowEta η 0) + c2 * Dr(lowEta η 2)` with `c0, c2 ≠ 0`),
AND ALSO satisfies ANY single dual-coordinate vanishing `∀ v, v q₀ = false → Dr.degreeOf v = 0`
(for ANY `q₀ : Fin 4`), then `False`! -/
theorem false_of_n1_Dr_and_dual_coord [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hαR : allDegAlpha R ≠ 0) (hΔR : allDegDisc R = 0)
    (m : Fin 3 → K) {r : ℕ} (hr : 1 ≤ r)
    (hDr_ne : homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R)) ≠ 0)
    (hTR3 : ∀ v : Vertex 4, v 3 = true →
      (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))).degreeOf v = 0)
    {c0 c2 : K} (hc0 : c0 ≠ 0) (hc2 : c2 ≠ 0)
    (h03 : ∀ η : Vertex 5 → K,
      c0 * eval (lowEta η 1) (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))) +
        c2 * eval (lowEta η 3) (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))) =
      c0 * eval (lowEta η 0) (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))) +
        c2 * eval (lowEta η 2) (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))))
    (q₀ : Fin 4)
    (hTQ : ∀ v : Vertex 4, v q₀ = false →
      (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))).degreeOf v = 0) :
    False := by
  set Dr := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))
  have hDr_hom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
  have hDr_0 : eval (0 : Vertex 4 → K) Dr = 0 := by
    rw [eval_eq']
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsd := isHomog_sum_eq_aw3 hDr_hom (MvPolynomial.mem_support_iff.mp hs)
    have hsne : s ≠ 0 := fun h0 ↦ by rw [h0] at hsd; simp at hsd; omega
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hsne
    have hpow0 : (0 : K) ^ s v = 0 := zero_pow (Finsupp.mem_support_iff.mp hv)
    have hprod0 : (∏ u : Vertex 4, (0 : K) ^ s u) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) hpow0
    simp only [Pi.zero_apply]; rw [hprod0, mul_zero]
  have heval_agree {w₁ w₂ : Vertex 4 → K}
      (h : ∀ v : Vertex 4, Dr.degreeOf v ≠ 0 → w₁ v = w₂ v) : eval w₁ Dr = eval w₂ Dr := by
    rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hd : Dr.degreeOf v = 0
    · have hle := monomial_le_degreeOf v hs; rw [hd] at hle
      have h0 : s v = 0 := by omega
      rw [h0, pow_zero, pow_zero]
    · rw [h v hd]
  have hDr_top : Dr.degreeOf top4V = 0 := hTR3 top4V (by decide)
  fin_cases q₀
  · -- `q₀ = 0`: `u 0 = false` isolates `lowEta η 0`!
    apply hDr_ne; refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]
    let η : Vertex 5 → K := fun u ↦ if u 0 = false then w (Fin.removeNth 0 u) else 0
    have h0 : eval (lowEta η 0) Dr = eval w Dr := heval_agree fun v hv ↦ by
      have hv0 : v 0 = true := by cases h : v 0 with | false => exact absurd (hTQ v h) hv | true => rfl
      have hvt : v ≠ top4V := fun h ↦ hv (h ▸ hDr_top)
      simp [lowEta, hvt, η]
    have hpos (j : Fin 5) (hj : j = 1 ∨ j = 2 ∨ j = 3) : eval (lowEta η j) Dr = 0 := by
      rw [← hDr_0]; refine heval_agree fun v hv ↦ ?_
      have hv0 : v 0 = true := by cases h : v 0 with | false => exact absurd (hTQ v h) hv | true => rfl
      have hvt : v ≠ top4V := fun h ↦ hv (h ▸ hDr_top)
      have htrue : (Fin.insertNth (α := fun _ ↦ Bool) j false v) 0 = true := by
        rcases hj with rfl | rfl | rfl <;> simp [insertNth_eq_ins5_pn1, ins5_pn1, hv0]
      simp [lowEta, hvt, η, htrue]
    have h := h03 η
    rw [h0, hpos 1 (Or.inl rfl), hpos 2 (Or.inr (Or.inl rfl)), hpos 3 (Or.inr (Or.inr rfl))] at h
    have hmul : c0 * eval w Dr = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hmul).resolve_left hc0
  · -- `q₀ = 1`: allowed variables are `{singV 1, w2V 2, w2V 5, lagW3 3}`!
    have hall_4 (v : Vertex 4) (hv : Dr.degreeOf v ≠ 0) :
        v = singV 1 ∨ v = w2V 2 ∨ v = w2V 5 ∨ v = lagW3 3 := by
      have hv1 : v 1 = true := by cases h : v 1 with | false => exact absurd (hTQ v h) hv | true => rfl
      have hv3 : v 3 = false := by cases h : v 3 with | true => exact absurd (hTR3 v h) hv | false => rfl
      exact (by decide : ∀ v' : Vertex 4, v' 1 = true → v' 3 = false →
        v' = singV 1 ∨ v' = w2V 2 ∨ v' = w2V 5 ∨ v' = lagW3 3) v hv1 hv3
    -- Step 1: isolate `m = 1` vs `m = 0` to kill `w2V 5` and `lagW3 3`!
    have hind_53 (w : Vertex 4 → K) :
        eval w Dr = eval (update (update w (w2V 5) 0) (lagW3 3) 0) Dr := by
      let η : Vertex 5 → K := fun u ↦
        if u = ![false, false, true, false, false] then w (singV 1)
        else if u = ![false, false, true, true, false] then w (w2V 2)
        else if u = ![true, false, true, false, false] then w (w2V 5)
        else if u = ![true, false, true, true, false] then w (lagW3 3)
        else 0
      have h1 : eval (lowEta η 1) Dr = eval w Dr := heval_agree fun v hv ↦ by
        rcases hall_4 v hv with rfl | rfl | rfl | rfl <;>
          simp [lowEta, η, show singV 1 ≠ top4V by decide, show w2V 2 ≠ top4V by decide,
            show w2V 5 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
            show Fin.insertNth (1 : Fin 5) false (singV 1) = ![false, false, true, false, false] by decide,
            show Fin.insertNth (1 : Fin 5) false (w2V 2) = ![false, false, true, true, false] by decide,
            show Fin.insertNth (1 : Fin 5) false (w2V 5) = ![true, false, true, false, false] by decide,
            show Fin.insertNth (1 : Fin 5) false (lagW3 3) = ![true, false, true, true, false] by decide]
      have h0 : eval (lowEta η 0) Dr = eval (update (update w (w2V 5) 0) (lagW3 3) 0) Dr := heval_agree fun v hv ↦ by
        rcases hall_4 v hv with rfl | rfl | rfl | rfl <;>
          simp [lowEta, η, update, show singV 1 ≠ top4V by decide, show w2V 2 ≠ top4V by decide,
            show w2V 5 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
            show singV 1 ≠ w2V 5 by decide, show singV 1 ≠ lagW3 3 by decide,
            show w2V 2 ≠ w2V 5 by decide, show w2V 2 ≠ lagW3 3 by decide,
            show w2V 5 ≠ lagW3 3 by decide,
            show Fin.insertNth (0 : Fin 5) false (singV 1) = ![false, false, true, false, false] by decide,
            show Fin.insertNth (0 : Fin 5) false (w2V 2) = ![false, false, true, true, false] by decide,
            show Fin.insertNth (0 : Fin 5) false (w2V 5) = ![false, true, true, false, false] by decide,
            show Fin.insertNth (0 : Fin 5) false (lagW3 3) = ![false, true, true, true, false] by decide]
      have h2 : eval (lowEta η 2) Dr = 0 := by
        rw [← hDr_0]; refine heval_agree fun v hv ↦ ?_
        rcases hall_4 v hv with rfl | rfl | rfl | rfl <;>
          simp [lowEta, η, show singV 1 ≠ top4V by decide, show w2V 2 ≠ top4V by decide,
            show w2V 5 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
            show Fin.insertNth (2 : Fin 5) false (singV 1) = ![false, true, false, false, false] by decide,
            show Fin.insertNth (2 : Fin 5) false (w2V 2) = ![false, true, false, true, false] by decide,
            show Fin.insertNth (2 : Fin 5) false (w2V 5) = ![true, true, false, false, false] by decide,
            show Fin.insertNth (2 : Fin 5) false (lagW3 3) = ![true, true, false, true, false] by decide]
      have h3 : eval (lowEta η 3) Dr = 0 := by
        rw [← hDr_0]; refine heval_agree fun v hv ↦ ?_
        rcases hall_4 v hv with rfl | rfl | rfl | rfl <;>
          simp [lowEta, η, show singV 1 ≠ top4V by decide, show w2V 2 ≠ top4V by decide,
            show w2V 5 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
            show Fin.insertNth (3 : Fin 5) false (singV 1) = ![false, true, false, false, false] by decide,
            show Fin.insertNth (3 : Fin 5) false (w2V 2) = ![false, true, true, false, false] by decide,
            show Fin.insertNth (3 : Fin 5) false (w2V 5) = ![true, true, false, false, false] by decide,
            show Fin.insertNth (3 : Fin 5) false (lagW3 3) = ![true, true, true, false, false] by decide]
      have h := h03 η
      rw [h1, h0, h2, h3, mul_zero, add_zero, add_zero] at h
      exact mul_left_cancel₀ hc0 h
    have hdeg_w25 : Dr.degreeOf (w2V 5) = 0 := by
      have hkill : killVarBT (w2V 5) Dr = Dr := by
        refine MvPolynomial.funext fun w ↦ ?_
        rw [eval_killVarBT, hind_53 w, hind_53 (update w (w2V 5) 0)]
        refine congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun u ↦ ?_)
        by_cases hu3 : u = lagW3 3
        · subst hu3; simp [update_self]
        · by_cases hu5 : u = w2V 5
          · subst hu5; simp [update_of_ne hu3, update_self]
          · simp [update_of_ne hu3, update_of_ne hu5]
      rw [← hkill]; exact degreeOf_killVarBT_self _ _
    have hdeg_lag3 : Dr.degreeOf (lagW3 3) = 0 := by
      have hkill : killVarBT (lagW3 3) Dr = Dr := by
        refine MvPolynomial.funext fun w ↦ ?_
        rw [eval_killVarBT, hind_53 w, hind_53 (update w (lagW3 3) 0)]
        refine congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun u ↦ ?_)
        by_cases hu3 : u = lagW3 3
        · subst hu3; simp [update_self]
        · by_cases hu5 : u = w2V 5
          · subst hu5; simp [update_of_ne hu3, update_self]
          · simp [update_of_ne hu3, update_of_ne hu5]
      rw [← hkill]; exact degreeOf_killVarBT_self _ _
    -- Step 2: isolate `m = 2` vs `m = 3` to kill `w2V 2`!
    have hind_2 (w : Vertex 4 → K) : eval w Dr = eval (update w (w2V 2) 0) Dr := by
      let η : Vertex 5 → K := fun u ↦
        if u = ![false, true, false, false, false] then w (singV 1)
        else if u = ![false, true, false, true, false] then w (w2V 2)
        else 0
      have hall_2 (v : Vertex 4) (hv : Dr.degreeOf v ≠ 0) : v = singV 1 ∨ v = w2V 2 := by
        rcases hall_4 v hv with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h ▸ hdeg_w25) hv
        · exact absurd (h ▸ hdeg_lag3) hv
      have h2 : eval (lowEta η 2) Dr = eval w Dr := heval_agree fun v hv ↦ by
        rcases hall_2 v hv with rfl | rfl <;>
          simp [lowEta, η, show singV 1 ≠ top4V by decide, show w2V 2 ≠ top4V by decide,
            show Fin.insertNth (2 : Fin 5) false (singV 1) = ![false, true, false, false, false] by decide,
            show Fin.insertNth (2 : Fin 5) false (w2V 2) = ![false, true, false, true, false] by decide]
      have h3 : eval (lowEta η 3) Dr = eval (update w (w2V 2) 0) Dr := heval_agree fun v hv ↦ by
        rcases hall_2 v hv with rfl | rfl <;>
          simp [lowEta, η, update, show singV 1 ≠ top4V by decide, show w2V 2 ≠ top4V by decide,
            show singV 1 ≠ w2V 2 by decide,
            show Fin.insertNth (3 : Fin 5) false (singV 1) = ![false, true, false, false, false] by decide,
            show Fin.insertNth (3 : Fin 5) false (w2V 2) = ![false, true, true, false, false] by decide]
      have h0 : eval (lowEta η 0) Dr = 0 := by
        rw [← hDr_0]; refine heval_agree fun v hv ↦ ?_
        rcases hall_2 v hv with rfl | rfl <;>
          simp [lowEta, η, show singV 1 ≠ top4V by decide, show w2V 2 ≠ top4V by decide,
            show Fin.insertNth (0 : Fin 5) false (singV 1) = ![false, false, true, false, false] by decide,
            show Fin.insertNth (0 : Fin 5) false (w2V 2) = ![false, false, true, true, false] by decide]
      have h1 : eval (lowEta η 1) Dr = 0 := by
        rw [← hDr_0]; refine heval_agree fun v hv ↦ ?_
        rcases hall_2 v hv with rfl | rfl <;>
          simp [lowEta, η, show singV 1 ≠ top4V by decide, show w2V 2 ≠ top4V by decide,
            show Fin.insertNth (1 : Fin 5) false (singV 1) = ![false, false, true, false, false] by decide,
            show Fin.insertNth (1 : Fin 5) false (w2V 2) = ![false, false, true, true, false] by decide]
      have h := h03 η
      rw [h0, h1, h2, h3, mul_zero, zero_add, zero_add] at h
      exact (mul_left_cancel₀ hc2 h).symm
    have hdeg_w22 : Dr.degreeOf (w2V 2) = 0 := by
      have hkill : killVarBT (w2V 2) Dr = Dr := by
        refine MvPolynomial.funext fun w ↦ ?_
        rw [eval_killVarBT, hind_2 w]
      rw [← hkill]; exact degreeOf_killVarBT_self _ _
    -- Step 3: `Dr` depends ONLY on `singV 1`, so `Dr = C α * X (singV 1) ^ r`; killed by `allDegDisc R = 0`!
    have honly1 (v : Vertex 4) (hv : v ≠ singV 1) : Dr.degreeOf v = 0 := by
      by_contra hne
      rcases hall_4 v hne with h | h | h | h
      · exact hv h
      · exact hne (h ▸ hdeg_w22)
      · exact hne (h ▸ hdeg_w25)
      · exact hne (h ▸ hdeg_lag3)
    have hDr_mono : Dr = C (Dr.coeff (Finsupp.single (singV 1) r)) * X (singV 1) ^ r := by
      ext s; rw [coeff_C_mul, coeff_X_pow]
      by_cases hs : s = Finsupp.single (singV 1) r
      · subst hs; simp
      · rw [ite_eq_right (Ne.symm hs), mul_zero]; by_contra hne
        have hsd := isHomog_sum_eq_aw3 hDr_hom hne
        have hsupp (v : Vertex 4) (hv : v ≠ singV 1) : s v = 0 := by
          have := monomial_le_degreeOf v (MvPolynomial.mem_support_iff.mpr hne)
          rw [honly1 v hv] at this; omega
        apply hs; ext v; by_cases hv : v = singV 1
        · subst hv; rw [Finsupp.single_eq_same, ← hsd, Finsupp.sum]
          have hsub : s.support ⊆ {singV 1} := fun u hu ↦ by
            rw [Finset.mem_singleton]; by_contra hne'
            exact Finsupp.mem_support_iff.mp hu (hsupp u hne')
          have hsum_eq : ∑ u ∈ s.support, s u = ∑ u ∈ ({singV 1} : Finset (Vertex 4)), s u :=
            Finset.sum_subset hsub fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu
          rw [hsum_eq, Finset.sum_singleton]
        · rw [Finsupp.single_eq_of_ne hv]; exact hsupp v hv
    have hcoeff_ne : Dr.coeff (Finsupp.single (singV 1) r) ≠ 0 := fun h0 ↦
      hDr_ne (by rw [hDr_mono, h0, map_zero, zero_mul])
    -- Evaluate `Dr` at the weight-1 indicator `y₁ v := if Cube.weight v = 1 then 1 else 0`!
    let y₁ : Vertex 4 → K := fun v ↦ if Cube.weight v = 1 then 1 else 0
    have hy1_eval : eval y₁ Dr = 0 := by
      let q : Polynomial K :=
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y₁ v) * Polynomial.X)
          (shiftPolyBT (midProf m) (botTopDisc R))
      have hq_eval (t : K) : q.eval t = 0 := by
        have hgen (F : MvPolynomial (Vertex 4) K) :
            (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y₁ v) * Polynomial.X) F).eval t =
              eval (fun v ↦ t * y₁ v) F := by
          induction F using MvPolynomial.induction_on with
          | C a => simp
          | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
          | mul_X a v ih =>
            simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              map_mul, eval_X, ih]; ring
        rw [hgen, eval_shiftPolyBT_eq]
        have hmid_eq : (fun v ↦ t * y₁ v + midProf m v) = midProf ![m 0 + t, m 1, m 2] := by
          funext v
          have hle := Cube.CountingCompletion.weight_le v
          rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
              Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
          · have hw : weightFin5 v = 0 := Fin.ext h; simp [y₁, midProf, h, hw]
          · have hw : weightFin5 v = 1 := Fin.ext h; simp [y₁, midProf, h, hw]; ring
          · have hw : weightFin5 v = 2 := Fin.ext h; simp [y₁, midProf, h, hw]
          · have hw : weightFin5 v = 3 := Fin.ext h; simp [y₁, midProf, h, hw]
          · have hw : weightFin5 v = 4 := Fin.ext h; simp [y₁, midProf, h, hw]
        rw [hmid_eq]; exact eval_midProf_botTopDisc_eq_zero hMAR hαR hΔR _
      have hq0 : q = 0 := Polynomial.funext fun t ↦ by rw [hq_eval t, Polynomial.eval_zero]
      have hq_coeff (F : MvPolynomial (Vertex 4) K) (d : ℕ) :
          (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y₁ v) * Polynomial.X) F).coeff d =
            eval y₁ (homogPartBT d F) := by
        have hsum_ev :
            MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y₁ v) * Polynomial.X) F =
              ∑ s ∈ F.support, MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y₁ v) * Polynomial.X)
                (monomial s (F.coeff s)) := by
          conv_lhs => rw [MvPolynomial.as_sum F]
          exact map_sum (MvPolynomial.eval₂Hom Polynomial.C (fun v ↦ Polynomial.C (y₁ v) * Polynomial.X)) _ _
        rw [hsum_ev, Polynomial.finsetSum_coeff, eval_eq']
        have hmon (s : Vertex 4 →₀ ℕ) :
            (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y₁ v) * Polynomial.X)
              (monomial s (F.coeff s))).coeff d =
            if s.sum (fun _ e ↦ e) = d then F.coeff s * ∏ v ∈ s.support, y₁ v ^ s v else 0 := by
          rw [eval₂_monomial, Finsupp.prod]
          have hprod : (∏ v ∈ s.support, (Polynomial.C (y₁ v) * Polynomial.X) ^ s v) =
              Polynomial.C (∏ v ∈ s.support, y₁ v ^ s v) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
            simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]; rfl
          rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
          by_cases hsd : s.sum (fun _ e ↦ e) = d
          · rw [ite_eq_left hsd.symm, ite_eq_left hsd]
          · rw [ite_eq_right (Ne.symm hsd), ite_eq_right hsd]
        simp_rw [hmon]; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun s hs ↦ ?_
        · ext s; simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, coeff_homogPartBT]
          by_cases hsd : s.sum (fun _ e ↦ e) = d <;> simp [hsd]
        · have hsd : s.sum (fun _ e ↦ e) = d :=
            isHomog_sum_eq_aw3 (homogPartBT_isHomogeneous d F) (MvPolynomial.mem_support_iff.mp hs)
          rw [coeff_homogPartBT, ite_eq_left hsd]; congr 1
          exact Finset.prod_subset (Finset.subset_univ s.support) fun v _ hv ↦ by
            rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
      dsimp only [q] at hq0
      rw [← hq_coeff, hq0, Polynomial.coeff_zero]
    rw [hDr_mono, map_mul, eval_C, map_pow, eval_X] at hy1_eval
    have hy1_s1 : y₁ (singV 1) = 1 := by simp [y₁, show Cube.weight (singV 1) = 1 by decide]
    rw [hy1_s1, one_pow, mul_one] at hy1_eval
    exact hcoeff_ne hy1_eval
  · -- `q₀ = 2`: `u 3 = false` isolates `lowEta η 3`!
    apply hDr_ne; refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]
    let η : Vertex 5 → K := fun u ↦ if u 3 = false then w (Fin.removeNth 3 u) else 0
    have h3 : eval (lowEta η 3) Dr = eval w Dr := heval_agree fun v hv ↦ by
      have hvt : v ≠ top4V := fun h ↦ hv (h ▸ hDr_top)
      simp [lowEta, hvt, η]
    have hlt3 (j : Fin 5) (hj : j = 0 ∨ j = 1 ∨ j = 2) : eval (lowEta η j) Dr = 0 := by
      rw [← hDr_0]; refine heval_agree fun v hv ↦ ?_
      have hv2 : v 2 = true := by cases h : v 2 with | false => exact absurd (hTQ v h) hv | true => rfl
      have hvt : v ≠ top4V := fun h ↦ hv (h ▸ hDr_top)
      have htrue : (Fin.insertNth (α := fun _ ↦ Bool) j false v) 3 = true := by
        rcases hj with rfl | rfl | rfl <;> simp [insertNth_eq_ins5_pn1, ins5_pn1, hv2]
      simp [lowEta, hvt, η, htrue]
    have h := h03 η
    rw [h3, hlt3 0 (Or.inl rfl), hlt3 1 (Or.inr (Or.inl rfl)), hlt3 2 (Or.inr (Or.inr rfl))] at h
    have hmul : c2 * eval w Dr = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left hc2
  · -- `q₀ = 3`: EVERY `v : Vertex 4` has `v 3 = true ∨ v 3 = false` → `Dr = 0`!
    apply hDr_ne; refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero, ← hDr_0]
    refine heval_agree fun v hv ↦ ?_
    cases h : v 3 with
    | true => exact absurd (hTR3 v h) hv
    | false => exact absurd (hTQ v h) hv

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
