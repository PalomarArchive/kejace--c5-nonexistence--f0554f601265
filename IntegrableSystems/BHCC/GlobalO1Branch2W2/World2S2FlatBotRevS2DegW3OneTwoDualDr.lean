module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleR2Theta

/-!
# World II, Subcase S2, `DoublePoleVanish`: Self-Duality, `P1PolyV4` & Dual `Dr` Annihilation (`World2S2FlatBotRevS2DegW3OneTwoDualDr`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`) unified duality and `Dr`
annihilation machinery for `|supp(G_R[W₃])| ∈ {1, 2}` inside `HypWorldIIS2DoublePoleVanish K`:

1. **`DoublePoleVanishData` Self-Duality & Layered-Diagonal Vanishing (`Section 1`):**
   - `doublePoleVanishData_complementPoly`: `Q ↔ complementPoly Q` preserves `DoublePoleVanishData`.
   - `eval_homogPartBT_botTopDisc_diag_eq_zero`: from `allDegDisc P = 0`, the `r`-th homogeneous
     part `Dr = homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))` vanishes on every layered
     displacement `(0; t₁,...,t₁; t₂,...,t₂; t₃,...,t₃; 0)`.
2. **Coordinate-Killing & Grand Combinatorial `Dr_R ∩ Dr_Q` Annihilation (`Section 2`):**
   - `degreeOf_eq_zero_of_lowEta_castSucc_eq_succ`: if `eval (lowEta η q.castSucc) F =
     eval (lowEta η q.succ) F` for all `η` (and `F.degreeOf top4V = 0`), then `F.degreeOf v = 0`
     for every `v : Vertex 4` with `v q = true`.
   - `eq_zero_of_botTopDisc_dual_support_card_ge_three`: if `D` has `deg_bot = deg_top = 0`,
     vanishes on all layered displacements, has `D.degreeOf v = 0` whenever `∃ q ∈ TR, v q = true`
     or `∃ q ∈ TQ, v q = false`, and `¬ Disjoint TR TQ ∨ 3 ≤ TR.card + TQ.card`, then `D = 0`!
   - `false_of_doublePoleVanish_dual_Dr_support`: applies `botTopDisc_complementPoly` +
     `shiftPolyBT_vertexComplement` + `homogPartBT_rename_vertexComplement` to kill EVERY
     `DoublePoleVanishData Q` whose `Dr_R` and `Dr_Q` satisfy the `TR`/`TQ` coordinate-vanishing
     property with `¬ Disjoint TR TQ ∨ 3 ≤ TR.card + TQ.card` (covering ALL FOUR `|Tg| = 2` orbits
     paired with ANY `|Tg(Q)| ≥ 1`, plus every intersecting `|Tg(R)| = |Tg(Q)| = 1` pair!).
3. **Universal `P1PolyV4` Identity & `hDr_pair` Cancellation (`Section 3`):**
   - `P1PolyV4 g`: the universal linear form `∑ q, g q * X (lagW3 q) - ∑ p < q, g p * g q * X (w2V ...)`
     that collapses to `g q * X (lagW3 q)` for `|Tg| = 1`, to `g p * X (lagW3 p) + g q * X (lagW3 q)
     - g p * g q * X (w2V ...)` for `|Tg| = 2`, and to `P1Poly g` for `|Tg| = 4`!
   - `eval_tauUp_P1PolyV4_eq`: at `a = 0`, `eval (tauUp R b η i) (P1PolyV4 g)` is invariant across
     ALL FIVE faces `i : Fin 5` for ARBITRARY `g : Fin 4 → K`!
   - `lowEta_castSucc_eq_succ_of_P1PolyV4_Dr_sum`: in the `P1PolyV4` `Dr`-sum difference between
     faces `q.castSucc` and `q.succ`, ALL three terms `p ≠ q` cancel identically, yielding
     `eval (lowEta η q.castSucc) Dr = eval (lowEta η q.succ) Dr` in one shot whenever `g q ≠ 0`!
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

variable {K : Type*} [Field K]

/-! ### Section 1: Self-Duality of `DoublePoleVanishData` & Layered-Diagonal Vanishing of `Dr` -/

theorem allDegAlpha_rev_ne_dd {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

theorem allDegDisc_rev_dd {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

/-- **Self-duality:** `complementPoly` preserves `DoublePoleVanishData`. -/
theorem doublePoleVanishData_complementPoly [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K}
    (h : DoublePoleVanishData Q) : DoublePoleVanishData (complementPoly Q) := {
  hQ := isBHCCPoly_complementPoly_iff.mpr h.hQ
  hα := allDegAlpha_rev_ne_dd h.hα
  hΔ := allDegDisc_rev_dd h.hΔ
  hW0 := h.hW0R
  hW0R := by rw [complementPoly_involutive]; exact h.hW0
  hα1 := h.hα1R
  hA1 := h.hA1R
  hB1 := h.hB1R
  hα1R := by rw [complementPoly_involutive]; exact h.hα1
  hA1R := by rw [complementPoly_involutive]; exact h.hA1
  hB1R := by rw [complementPoly_involutive]; exact h.hB1
  hW2Q := h.hW2R
  hW2R := by rw [complementPoly_involutive]; exact h.hW2Q
  hvanQ := h.hvanR
  hvanR := by rw [complementPoly_involutive]; exact h.hvanQ
  hS2ZQ := h.hS2ZR
  hS2ZR := by rw [complementPoly_involutive]; exact h.hS2ZQ
}

private theorem eval_shiftPolyBT_dd {σ : Type*} [DecidableEq σ] (base y : σ → K)
    (F : MvPolynomial σ K) :
    eval y (shiftPolyBT base F) = eval (fun v ↦ y v + base v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [shiftPolyBT]
  | add p q hp hq => simp only [shiftPolyBT, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [shiftPolyBT, eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C] at ih ⊢
    rw [ih]

private theorem poly_eval_homogPartBT_sum_dd
    (F : MvPolynomial (Vertex 4) K) (y : Vertex 4 → K) (N : ℕ)
    (hN : ∀ s ∈ F.support, s.sum (fun _ e ↦ e) ≤ N)
    (t : K) :
    (∑ d ∈ Finset.range (N + 1), Polynomial.C (eval y (homogPartBT d F)) * Polynomial.X ^ d).eval t =
      eval (fun v ↦ t * y v) F := by
  rw [Polynomial.eval_finsetSum]
  have hlhs :
      ∑ d ∈ Finset.range (N + 1),
        (Polynomial.C (eval y (homogPartBT d F)) * Polynomial.X ^ d).eval t =
      ∑ d ∈ Finset.range (N + 1), eval (fun v ↦ t * y v) (homogPartBT d F) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsm := eval_smul_homogPartBT d F t y
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hsm.symm
  rw [hlhs, ← map_sum]
  congr 1
  ext s
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_homogPartBT]
  by_cases hs : s ∈ F.support
  · have hle := hN s hs
    rw [Finset.sum_eq_single (s.sum fun _ e ↦ e)]
    · simp
    · intro d _ hne; exact ite_eq_right (Ne.symm hne)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have h0 : F.coeff s = 0 := Classical.not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hs)
    rw [h0]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs <;> rfl

/-- **Layered-diagonal vanishing of `Dr`:** from `allDegDisc P = 0`, EVERY homogeneous part
`homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))` vanishes on every layered vector
`v ↦ ![0, t₁, t₂, t₃, 0] (weightFin5 v)`. -/
theorem eval_homogPartBT_botTopDisc_diag_eq_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (m : Fin 3 → K) (r : ℕ) (t₁ t₂ t₃ : K) :
    eval (fun v : Vertex 4 ↦ (![0, t₁, t₂, t₃, 0] : Fin 5 → K) (weightFin5 v))
      (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))) = 0 := by
  classical
  set F := shiftPolyBT (midProf m) (botTopDisc P)
  set y : Vertex 4 → K := fun v ↦ (![0, t₁, t₂, t₃, 0] : Fin 5 → K) (weightFin5 v)
  let N : ℕ := max r (F.support.sup fun s ↦ s.sum fun _ e ↦ e)
  have hN : ∀ s ∈ F.support, s.sum (fun _ e ↦ e) ≤ N := fun s hs ↦
    le_trans (Finset.le_sup (f := fun s : Vertex 4 →₀ ℕ ↦ s.sum fun _ e ↦ e) hs) (le_max_right _ _)
  let q : Polynomial K :=
    ∑ d ∈ Finset.range (N + 1), Polynomial.C (eval y (homogPartBT d F)) * Polynomial.X ^ d
  have hq_eval (t : K) : q.eval t = 0 := by
    rw [poly_eval_homogPartBT_sum_dd F y N hN t, eval_shiftPolyBT_dd]
    have hprof : (fun v ↦ t * y v + midProf m v) =
        midProf ![t * t₁ + m 0, t * t₂ + m 1, t * t₃ + m 2] := by
      funext v
      dsimp only [y, midProf]
      generalize weightFin5 v = k
      fin_cases k <;> simp
    rw [hprof]
    exact eval_midProf_botTopDisc_eq_zero hMA hα hΔ _
  have hq0 : q = 0 := by
    by_contra hne
    have hinf : Set.Infinite (Set.univ : Set K) := Set.infinite_univ
    have hfin : {t : K | q.eval t = 0}.Finite := by
      simpa [Polynomial.IsRoot] using q.roots.toFinset.finite_toSet.subset (fun t ht ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]; exact ht)
    exact hinf (hfin.subset fun t _ ↦ hq_eval t)
  have hcoeff : q.coeff r = 0 := by rw [hq0, Polynomial.coeff_zero]
  have hq_coeff : q.coeff r = eval y (homogPartBT r F) := by
    dsimp only [q]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro d _ hne
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [← hq_coeff, hcoeff]

/-! ### Section 2: Coordinate-Killing & Grand Combinatorial `Dr_R ∩ Dr_Q` Annihilation -/

private theorem ins_false_castSucc_ne_succ_of_true (q : Fin 4) (v : Vertex 4) (hv : v q = true)
    (w : Vertex 4) :
    (Fin.insertNth q.castSucc false v : Vertex 5) ≠ Fin.insertNth q.succ false w := by
  revert q v hv w; decide

private theorem ins_false_injective_dd (m : Fin 5) :
    Function.Injective (fun v : Vertex 4 ↦ (Fin.insertNth m false v : Vertex 5)) := by
  intro a b h
  have := congrArg (Fin.removeNth m) h
  simpa using this

private theorem eval_update_eq_of_lowEta_castSucc_eq_succ {F : MvPolynomial (Vertex 4) K}
    (hF_top : F.degreeOf top4V = 0) {q : Fin 4}
    (heq : ∀ η : Vertex 5 → K, eval (lowEta η q.castSucc) F = eval (lowEta η q.succ) F)
    {v : Vertex 4} (hv : v q = true) (y : Vertex 4 → K) (t : K) :
    eval (update y v t) F = eval y F := by
  classical
  have hv_top_or : v = top4V ∨ v ≠ top4V := eq_or_ne v top4V
  rcases hv_top_or with rfl | hv_nt
  · have hk : killVarBT top4V F = F := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs
      · rfl
      · by_contra hne
        have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))
        omega
    rw [← hk, eval_killVarBT, eval_killVarBT]
    exact congrArg (fun f ↦ eval f F) (funext fun u ↦ by by_cases hu : u = top4V <;> simp [hu])
  · let η₀ : Vertex 5 → K := fun u₅ ↦
      if u₅ q.castSucc = false then y (Fin.removeNth q.castSucc u₅) else 0
    let u₀ : Vertex 5 := Fin.insertNth q.castSucc false v
    let η₁ : Vertex 5 → K := update η₀ u₀ t
    have hlow_succ : lowEta η₁ q.succ = lowEta η₀ q.succ := by
      funext w
      unfold lowEta
      by_cases hwt : w = top4V
      · simp [hwt]
      · simp only [hwt, ↓reduceIte, η₁]
        exact update_of_ne (Ne.symm (ins_false_castSucc_ne_succ_of_true q v hv w)) _ _
    have hlow0 (w : Vertex 4) (hwt : w ≠ top4V) : lowEta η₀ q.castSucc w = y w := by
      unfold lowEta
      rw [ite_eq_right hwt]
      dsimp only [η₀]
      rw [ite_eq_left (by simp : (Fin.insertNth q.castSucc false w : Vertex 5) q.castSucc = false),
        Fin.removeNth_insertNth]
    have hlow1 (w : Vertex 4) (hwt : w ≠ top4V) : lowEta η₁ q.castSucc w = update y v t w := by
      unfold lowEta
      rw [ite_eq_right hwt]
      dsimp only [η₁]
      by_cases hwv : w = v
      · subst hwv; simp [u₀]
      · have hne : (Fin.insertNth q.castSucc false w : Vertex 5) ≠ u₀ := fun h ↦
          hwv (ins_false_injective_dd q.castSucc h)
        rw [update_of_ne hne, update_of_ne hwv]
        dsimp only [η₀]
        rw [ite_eq_left (by simp : (Fin.insertNth q.castSucc false w : Vertex 5) q.castSucc = false),
          Fin.removeNth_insertNth]
    have htop_ev (a b : Vertex 4 → K) (hag : ∀ w, w ≠ top4V → a w = b w) : eval a F = eval b F := by
      have hk : killVarBT top4V F = F := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne
          have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))
          omega
      rw [← hk, eval_killVarBT, eval_killVarBT]
      refine congrArg (fun f ↦ eval f F) (funext fun w ↦ ?_)
      by_cases hwt : w = top4V
      · subst hwt; simp
      · simp [hwt, hag w hwt]
    calc eval (update y v t) F
        = eval (lowEta η₁ q.castSucc) F := htop_ev _ _ fun w hwt ↦ (hlow1 w hwt).symm
      _ = eval (lowEta η₁ q.succ) F := heq η₁
      _ = eval (lowEta η₀ q.succ) F := by rw [hlow_succ]
      _ = eval (lowEta η₀ q.castSucc) F := (heq η₀).symm
      _ = eval y F := htop_ev _ _ hlow0

/-- **Universal coordinate-killing lemma:** if `F.degreeOf top4V = 0` and
`∀ η, eval (lowEta η q.castSucc) F = eval (lowEta η q.succ) F`, then `F.degreeOf v = 0` for
every vertex `v : Vertex 4` with `v q = true`! -/
theorem degreeOf_eq_zero_of_lowEta_castSucc_eq_succ [Infinite K]
    {F : MvPolynomial (Vertex 4) K} (hF_top : F.degreeOf top4V = 0) {q : Fin 4}
    (heq : ∀ η : Vertex 5 → K, eval (lowEta η q.castSucc) F = eval (lowEta η q.succ) F)
    {v : Vertex 4} (hv : v q = true) :
    F.degreeOf v = 0 := by
  have hk : killVarBT v F = F := MvPolynomial.funext fun y ↦ by
    rw [eval_killVarBT]
    exact eval_update_eq_of_lowEta_castSucc_eq_succ hF_top heq hv y 0
  rw [← hk, degreeOf_killVarBT_self]

private theorem dual_allow_weight_injective
    (TR TQ : Finset (Fin 4)) (hcard : ¬ Disjoint TR TQ ∨ 3 ≤ TR.card + TQ.card)
    (u v : Vertex 4)
    (huR : ∀ q ∈ TR, u q = false) (huQ : ∀ q ∈ TQ, u q = true)
    (hvR : ∀ q ∈ TR, v q = false) (hvQ : ∀ q ∈ TQ, v q = true)
    (hw : Cube.weight u = Cube.weight v) : u = v := by
  classical
  rcases hcard with hnd | hle
  · rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨q, hqR, hqQ⟩
    have h1 := huR q hqR
    have h2 := huQ q hqQ
    rw [h1] at h2; exact absurd h2 (by decide)
  · by_cases hdisj : Disjoint TR TQ
    · have hunion : 3 ≤ (TR ∪ TQ).card := by rw [Finset.card_union_of_disjoint hdisj]; exact hle
      have hagree : ∀ i ∈ TR ∪ TQ, u i = v i := fun i hi ↦ by
        rcases Finset.mem_union.mp hi with hiR | hiQ
        · rw [huR i hiR, hvR i hiR]
        · rw [huQ i hiQ, hvQ i hiQ]
      have hcompl_card : (Finset.univ \ (TR ∪ TQ)).card ≤ 1 := by
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (TR ∪ TQ))
        have hu4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
        omega
      by_cases h0 : (Finset.univ \ (TR ∪ TQ)).card = 0
      · funext i
        have hi : i ∈ TR ∪ TQ := by
          by_contra hnot
          have hmem : i ∈ Finset.univ \ (TR ∪ TQ) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
          have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        exact hagree i hi
      · have h1 : (Finset.univ \ (TR ∪ TQ)).card = 1 := by omega
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
        have hne_ag : ∀ i : Fin 4, i ≠ k → u i = v i := fun i hik ↦ by
          have hi : i ∈ TR ∪ TQ := by
            by_contra hnot
            have hmem : i ∈ Finset.univ \ (TR ∪ TQ) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
            rw [hk, Finset.mem_singleton] at hmem
            exact hik hmem
          exact hagree i hi
        have hwt_eq (w : Vertex 4) : Cube.weight w = ∑ i : Fin 4, if w i = true then 1 else 0 := by
          unfold Cube.weight
          rw [Finset.card_filter]
        rw [hwt_eq u, hwt_eq v,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hw
        have hrest :
            ∑ i ∈ Finset.univ.erase k, (if u i = true then 1 else 0) =
            ∑ i ∈ Finset.univ.erase k, (if v i = true then 1 else 0) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hne_ag i (Finset.ne_of_mem_erase hi)]
        rw [hrest] at hw
        have hk_wt : (if u k = true then 1 else 0) = (if v k = true then 1 else 0) := by omega
        have huk : u k = v k := by
          cases hu' : u k <;> cases hv' : v k <;> simp [hu', hv'] at hk_wt ⊢
        funext i
        by_cases hik : i = k
        · subst hik; exact huk
        · exact hne_ag i hik
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨q, hqR, hqQ⟩
      have h1 := huR q hqR
      have h2 := huQ q hqQ
      rw [h1] at h2; exact absurd h2 (by decide)

private theorem weight_mem_123_of_ne_bot_top_dd :
    ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V →
      Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by
  decide

private theorem eval_eq_of_degreeOf_zero_outside {D : MvPolynomial (Vertex 4) K}
    {S : Finset (Vertex 4)} (hD : ∀ v : Vertex 4, v ∉ S → D.degreeOf v = 0)
    {x y : Vertex 4 → K} (hxy : ∀ v ∈ S, x v = y v) :
    eval x D = eval y D := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hvS : v ∈ S
  · rw [hxy v hvS]
  · have hle := MvPolynomial.monomial_le_degreeOf v hs
    rw [hD v hvS] at hle
    rw [Nat.eq_zero_of_le_zero hle]
    simp

/-- **Grand Combinatorial `Dr_R ∩ Dr_Q` Annihilation Theorem:**
if `D` has `deg_bot = deg_top = 0`, vanishes on every layered vector `(0; t₁; t₂; t₃; 0)`, has
`D.degreeOf v = 0` whenever `∃ q ∈ TR, v q = true` or `∃ q ∈ TQ, v q = false`, and
`¬ Disjoint TR TQ ∨ 3 ≤ TR.card + TQ.card`, then **`D = 0`**! -/
theorem eq_zero_of_botTopDisc_dual_support_card_ge_three [Infinite K]
    {D : MvPolynomial (Vertex 4) K}
    (hD_bot : D.degreeOf bot4V = 0) (hD_top : D.degreeOf top4V = 0)
    (hdiag : ∀ t₁ t₂ t₃ : K,
      eval (fun v : Vertex 4 ↦ (![0, t₁, t₂, t₃, 0] : Fin 5 → K) (weightFin5 v)) D = 0)
    {TR TQ : Finset (Fin 4)}
    (hR_supp : ∀ q ∈ TR, ∀ v : Vertex 4, v q = true → D.degreeOf v = 0)
    (hQ_supp : ∀ q ∈ TQ, ∀ v : Vertex 4, v q = false → D.degreeOf v = 0)
    (hcard : ¬ Disjoint TR TQ ∨ 3 ≤ TR.card + TQ.card) :
    D = 0 := by
  classical
  set S : Finset (Vertex 4) := Finset.univ.filter fun v : Vertex 4 ↦
    v ≠ bot4V ∧ v ≠ top4V ∧ (∀ q ∈ TR, v q = false) ∧ (∀ q ∈ TQ, v q = true)
  have hD_out (v : Vertex 4) (hv : v ∉ S) : D.degreeOf v = 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not, not_forall] at hv
    rcases hv with rfl | rfl | ⟨q, hq, hvt⟩ | ⟨q, hq, hvf⟩
    · exact hD_bot
    · exact hD_top
    · exact hR_supp q hq v (Bool.eq_true_of_not_eq_false hvt)
    · exact hQ_supp q hq v (Bool.eq_false_of_not_eq_true hvf)
  refine MvPolynomial.funext fun y ↦ ?_
  rw [map_zero]
  let pick (w : ℕ) : K :=
    if h : ∃ v ∈ S, Cube.weight v = w then y h.choose else 0
  have hmatch (v : Vertex 4) (hv : v ∈ S) :
      (![0, pick 1, pick 2, pick 3, 0] : Fin 5 → K) (weightFin5 v) = y v := by
    have hv' := (Finset.mem_filter.mp hv).2
    have hw_cases : Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 :=
      weight_mem_123_of_ne_bot_top_dd v hv'.1 hv'.2.1
    have hpick_eq (w : ℕ) (hw : Cube.weight v = w) : pick w = y v := by
      dsimp only [pick]
      have hex : ∃ u ∈ S, Cube.weight u = w := ⟨v, hv, hw⟩
      rw [dite_eq_left hex]
      congr 1
      have hu := (Finset.mem_filter.mp hex.choose_spec.1).2
      exact dual_allow_weight_injective TR TQ hcard hex.choose v
        hu.2.2.1 hu.2.2.2 hv'.2.2.1 hv'.2.2.2
        (hex.choose_spec.2.trans hw.symm)
    rcases hw_cases with hw | hw | hw
    · have hwf : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, hw])
      rw [hwf]; exact hpick_eq 1 hw
    · have hwf : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, hw])
      rw [hwf]; exact hpick_eq 2 hw
    · have hwf : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, hw])
      rw [hwf]; exact hpick_eq 3 hw
  rw [eval_eq_of_degreeOf_zero_outside hD_out (fun v hv ↦ (hmatch v hv).symm)]
  exact hdiag (pick 1) (pick 2) (pick 3)

private theorem botTopDisc_degreeOf_bot_top_dd {P : MvPolynomial (Vertex 4) K}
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

private theorem degreeOf_shiftPolyBT_zero_dd [Infinite K] {σ : Type*} [DecidableEq σ] (base : σ → K)
    (u : σ) {F : MvPolynomial σ K} (hF : F.degreeOf u = 0) :
    (shiftPolyBT base F).degreeOf u = 0 := by
  have hk : killVarBT u (shiftPolyBT base F) = shiftPolyBT base F := MvPolynomial.funext fun w ↦ by
    rw [eval_killVarBT, eval_shiftPolyBT_dd, eval_shiftPolyBT_dd]
    have hF0 : killVarBT u F = F := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs
      · rfl
      · by_contra hne
        have := monomial_le_degreeOf u (mem_support_iff.mpr (Ne.symm hne))
        omega
    rw [← hF0, eval_killVarBT, eval_killVarBT]
    exact congrArg (fun f ↦ eval f F) (funext fun v ↦ by by_cases hv : v = u <;> simp [hv])
  rw [← hk, degreeOf_killVarBT_self]

private theorem degreeOf_rename_vertexComplement_dd (F : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (rename vertexComplement F).degreeOf (vertexComplement v) = F.degreeOf v := by
  have hinv : Function.Involutive (vertexComplement : Vertex 4 → Vertex 4) := by
    intro w; funext i; simp [vertexComplement]
  have hinj : Function.Injective (vertexComplement : Vertex 4 → Vertex 4) := hinv.injective
  have hle (G : MvPolynomial (Vertex 4) K) (u : Vertex 4) :
      (rename vertexComplement G).degreeOf (vertexComplement u) ≤ G.degreeOf u := by
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne : (rename vertexComplement G).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hc : (rename vertexComplement G).coeff s = G.coeff (s.mapDomain vertexComplement) := by
      classical
      have h1 : ∀ t : Vertex 4 →₀ ℕ,
          t.mapDomain vertexComplement = s ↔ t = s.mapDomain vertexComplement := fun t ↦ by
        constructor <;> intro h
        · have := congrArg (Finsupp.mapDomain vertexComplement) h
          rw [← Finsupp.mapDomain_comp, show vertexComplement ∘ vertexComplement = id from
            funext hinv, Finsupp.mapDomain_id] at this; exact this
        · rw [h, ← Finsupp.mapDomain_comp, show vertexComplement ∘ vertexComplement = id from
            funext hinv, Finsupp.mapDomain_id]
      nth_rw 1 [G.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      simp_rw [rename_monomial, coeff_monomial]
      by_cases hmem : s.mapDomain vertexComplement ∈ G.support
      · rw [Finset.sum_eq_single (s.mapDomain vertexComplement)]
        · exact ite_eq_left ((h1 _).mpr rfl)
        · intro t _ hne'; exact ite_eq_right (fun h ↦ hne' ((h1 t).mp h))
        · intro h; exact absurd hmem h
      · rw [show G.coeff (s.mapDomain vertexComplement) = 0 from
          Classical.not_not.mp (by simpa [mem_support_iff] using hmem)]
        exact Finset.sum_eq_zero fun t ht ↦ ite_eq_right (fun h ↦ hmem ((h1 t).mp h ▸ ht))
    rw [hc] at hne
    have hsupp : s.mapDomain vertexComplement ∈ G.support := MvPolynomial.mem_support_iff.mpr hne
    have hval : (s.mapDomain vertexComplement) u = s (vertexComplement u) := by
      have := Finsupp.mapDomain_apply_of_injective hinj s (vertexComplement u)
      rwa [hinv u] at this
    rw [← hval]
    exact MvPolynomial.monomial_le_degreeOf u hsupp
  refine le_antisymm (hle F v) ?_
  have h2 := hle (rename vertexComplement F) (vertexComplement v)
  rw [rename_rename, show vertexComplement ∘ vertexComplement = id from funext hinv,
    rename_id, hinv v] at h2
  exact h2

/-- **Master `Q ↔ R` Dual `Dr` Contradiction:**
Inside `DoublePoleVanishData Q`, if at a Zariski-open locus of `m` (where `Dr_R ≠ 0`) BOTH:
- `Dr_R` is independent of `{v : v q = true}` for all `q ∈ TR`, and
- `Dr_Q` (at `m ∘ Fin.rev`) is independent of `{v : v q = true}` for all `q ∈ TQ`,
with `¬ Disjoint TR TQ ∨ 3 ≤ TR.card + TQ.card`, then `False`! -/
theorem false_of_doublePoleVanish_dual_Dr_support [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    {TR TQ : Finset (Fin 4)}
    (hcard : ¬ Disjoint TR TQ ∨ 3 ≤ TR.card + TQ.card)
    (P_open : MvPolynomial (Fin 3) K) (hP_ne : P_open ≠ 0)
    (hR_supp : ∀ m : Fin 3 → K, eval m P_open ≠ 0 →
      ∀ q ∈ TR, ∀ v : Vertex 4, v q = true →
        (homogPartBT
          (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
          (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))).degreeOf v = 0)
    (hQ_supp : ∀ m : Fin 3 → K, eval m P_open ≠ 0 →
      ∀ q ∈ TQ, ∀ v : Vertex 4, v q = true →
        (homogPartBT
          (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
          (shiftPolyBT (midProf (m ∘ Fin.rev)) (botTopDisc Q))).degreeOf v = 0) :
    False := by
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_dd h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_dd h.hΔ
  have hr_eq : globalMinOrderBT hCR = globalMinOrderBT hCQ :=
    globalMinOrderBT_complementPoly hCQ hCR
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hDp_ne hP_ne)
  simp only [map_mul, mul_ne_zero_iff] at hm
  set r := globalMinOrderBT hCR
  set DR := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))
  have hDR_ne : DR ≠ 0 := hDp_spec m hm.1
  have hbot_top := botTopDisc_degreeOf_bot_top_dd hCR.multiAffine
  have hDR_bot : DR.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans_eq
      (degreeOf_shiftPolyBT_zero_dd (midProf m) bot4V hbot_top.1))
  have hDR_top : DR.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans_eq
      (degreeOf_shiftPolyBT_zero_dd (midProf m) top4V hbot_top.2))
  have hDR_eq_Q : DR = rename vertexComplement
      (homogPartBT (globalMinOrderBT hCQ) (shiftPolyBT (midProf (m ∘ Fin.rev)) (botTopDisc Q))) := by
    have hm_rev : (m ∘ Fin.rev) ∘ Fin.rev = m := funext fun i ↦ by simp [Fin.rev_rev]
    dsimp only [DR, R]
    rw [hr_eq, botTopDisc_complementPoly]
    nth_rw 1 [← hm_rev]
    rw [shiftPolyBT_vertexComplement, homogPartBT_rename_vertexComplement]
  have hQ_to_R (q : Fin 4) (hq : q ∈ TQ) (v : Vertex 4) (hvf : v q = false) :
      DR.degreeOf v = 0 := by
    have hinv : vertexComplement (vertexComplement v) = v := by funext i; simp [vertexComplement]
    have hvt : (vertexComplement v) q = true := by simp [vertexComplement, hvf]
    rw [hDR_eq_Q, ← hinv, degreeOf_rename_vertexComplement_dd]
    exact hQ_supp m hm.2 q hq (vertexComplement v) hvt
  exact hDR_ne (eq_zero_of_botTopDisc_dual_support_card_ge_three hDR_bot hDR_top
    (eval_homogPartBT_botTopDisc_diag_eq_zero hCR.multiAffine hαR hΔR m r)
    (hR_supp m hm.2) hQ_to_R hcard)

/-! ### Section 3: Universal `P1PolyV4` & `hDr_pair` Cancellation -/

/-- Universal linear form `P₁(g)` on `Vertex 4` (`W₂ ∪ W₃`), specializing uniformly to every
`W₃`-gradient support `Tg ⊆ Fin 4` (`|Tg| = 1, 2, 3, 4`). -/
def P1PolyV4 (g : Fin 4 → K) : MvPolynomial (Vertex 4) K :=
  C (g 0) * X (lagW3 0) + C (g 1) * X (lagW3 1) + C (g 2) * X (lagW3 2) + C (g 3) * X (lagW3 3) -
  C (g 0 * g 1) * X (w2V 0) - C (g 0 * g 2) * X (w2V 1) - C (g 0 * g 3) * X (w2V 2) -
  C (g 1 * g 2) * X (w2V 3) - C (g 1 * g 3) * X (w2V 4) - C (g 2 * g 3) * X (w2V 5)

theorem pderiv_lagW3_P1PolyV4 (g : Fin 4 → K) (q : Fin 4) :
    pderiv (lagW3 q) (P1PolyV4 g) = C (g q) := by
  have hne_w2 : ∀ (p : Fin 4) (r : Fin 6), w2V r ≠ lagW3 p := by decide
  have hne_w3 : ∀ (p p' : Fin 4), p ≠ p' → lagW3 p' ≠ lagW3 p := by decide
  unfold P1PolyV4
  fin_cases q
  · change pderiv (lagW3 0) _ = C (g 0)
    simp only [map_sub, map_add, pderiv_C_mul, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w2 0 _),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 0 1 (by decide)),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 0 2 (by decide)),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 0 3 (by decide))]
    ring
  · change pderiv (lagW3 1) _ = C (g 1)
    simp only [map_sub, map_add, pderiv_C_mul, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w2 1 _),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 1 0 (by decide)),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 1 2 (by decide)),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 1 3 (by decide))]
    ring
  · change pderiv (lagW3 2) _ = C (g 2)
    simp only [map_sub, map_add, pderiv_C_mul, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w2 2 _),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 2 0 (by decide)),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 2 1 (by decide)),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 2 3 (by decide))]
    ring
  · change pderiv (lagW3 3) _ = C (g 3)
    simp only [map_sub, map_add, pderiv_C_mul, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w2 3 _),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 3 0 (by decide)),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 3 1 (by decide)),
      Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (hne_w3 3 2 (by decide))]
    ring

private theorem tauUp_w2V_eq_dd (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) (r : Fin 6) :
    tauUp R b η i (w2V r) = η (Fin.insertNth i true (w2V r)) := by
  unfold tauUp
  have hlt : Cube.weight (Fin.insertNth i true (w2V r) : Vertex 5) < 4 := by revert i r; decide
  rw [ite_eq_left hlt]

private theorem ins_true_w2V_wt3_dd (i : Fin 5) (r : Fin 6) :
    Cube.weight (Fin.insertNth i true (w2V r) : Vertex 5) = 3 := by
  revert i r; decide

private theorem ins_false_lagW3_wt3_dd (m : Fin 5) (p : Fin 4) :
    Cube.weight (Fin.insertNth m false (lagW3 p) : Vertex 5) = 3 := by
  revert m p; decide

private theorem eq_edgeV_of_wt3_dd :
    ∀ u : Vertex 5, Cube.weight u = 3 → ∃ k : Fin 10, u = edgeV k := by
  decide

private theorem eval_P1PolyV4_eq_uCov10_dot (g : Fin 4 → K) (w : Vertex 4 → K) :
    eval w (P1PolyV4 g) = ∑ k : Fin 10, uCov10 g k * w (w23V k) := by
  simp [P1PolyV4, Fin.sum_univ_succ, uCov10, w23V]
  ring

/-- **Universal invariance of `P1PolyV4 g` across ALL FIVE faces at `a = 0`** (works for ANY
`g : Fin 4 → K`, including `|supp(g)| ∈ {1, 2, 3, 4}`!). -/
theorem eval_tauUp_P1PolyV4_eq (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (g : Fin 4 → K)
    (hW3 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (η : Vertex 5 → K) (i j : Fin 5) :
    eval (tauUp R b η i) (P1PolyV4 g) = eval (tauUp R b η j) (P1PolyV4 g) := by
  have hW23 : ∀ (η' : Vertex 5 → K) (m : Fin 5) (q : Fin 4),
      tauUp R b η' m (lagW3 q) =
        ∑ r : Fin 6, (0 : K) * η' (Fin.insertNth (m.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η' (Fin.insertNth (m.succAbove q) false (lagW3 p)) := by
    intro η' m q; rw [hW3]; simp
  set x : Fin 10 → K := fun t ↦ η (edgeV t)
  have h_embed_wt3 (u : Vertex 5) (hu : Cube.weight u = 3) : embedEdge x u = η u := by
    obtain ⟨k, rfl⟩ := eq_edgeV_of_wt3_dd u hu
    rw [embedEdge_apply_edgeV]
  have htau_eq (m : Fin 5) (k : Fin 10) : tauUp R b η m (w23V k) = A10Mat g m x k := by
    have h1 := congrFun (tauUp_embedEdge_eq R b (fun _ ↦ 0) g hW23 x m) (w23V k)
    rw [embed10_apply_w23V] at h1
    rw [← h1]
    have hk_cases : (∃ r : Fin 6, w23V k = w2V r) ∨ (∃ q : Fin 4, w23V k = lagW3 q) :=
      (show ∀ t : Fin 10, (∃ r : Fin 6, w23V t = w2V r) ∨ (∃ q : Fin 4, w23V t = lagW3 q) from
        by decide) k
    rcases hk_cases with ⟨r, hr⟩ | ⟨q, hq⟩
    · rw [hr, tauUp_w2V_eq_dd, tauUp_w2V_eq_dd, h_embed_wt3 _ (ins_true_w2V_wt3_dd m r)]
    · rw [hq, hW3, hW3]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [h_embed_wt3 _ (ins_false_lagW3_wt3_dd _ p)]
  rw [eval_P1PolyV4_eq_uCov10_dot, eval_P1PolyV4_eq_uCov10_dot]
  simp_rw [htau_eq]
  rw [uCov10_dot_A10Mat g i x, uCov10_dot_A10Mat g j x]

private theorem succAbove_castSucc_eq_succ_of_ne (q p : Fin 4) (hpq : p ≠ q) :
    q.castSucc.succAbove p = q.succ.succAbove p := by
  revert q p hpq; decide

private theorem succAbove_castSucc_self (q : Fin 4) : q.castSucc.succAbove q = q.succ := by
  revert q; decide

private theorem succAbove_succ_self (q : Fin 4) : q.succ.succAbove q = q.castSucc := by
  revert q; decide

/-- **Universal 1-line `P1PolyV4` `Dr`-sum cancellation:** comparing faces `q.castSucc` and `q.succ`
in `∑ p : Fin 4, g p * eval (lowEta η (m.succAbove p)) Dr` cancels all three terms `p ≠ q`
identically, forcing `eval (lowEta η q.castSucc) Dr = eval (lowEta η q.succ) Dr` whenever `g q ≠ 0`! -/
theorem lowEta_castSucc_eq_succ_of_P1PolyV4_Dr_sum {g : Fin 4 → K} {Dr : MvPolynomial (Vertex 4) K}
    {q : Fin 4} (hgq : g q ≠ 0)
    (hsum : ∀ η : Vertex 5 → K,
      (∑ p : Fin 4, g p * eval (lowEta η (q.castSucc.succAbove p)) Dr) =
        ∑ p : Fin 4, g p * eval (lowEta η (q.succ.succAbove p)) Dr)
    (η : Vertex 5 → K) :
    eval (lowEta η q.castSucc) Dr = eval (lowEta η q.succ) Dr := by
  have hdiff :
      ∑ p : Fin 4,
        (g p * eval (lowEta η (q.castSucc.succAbove p)) Dr -
          g p * eval (lowEta η (q.succ.succAbove p)) Dr) = 0 := by
    rw [Finset.sum_sub_distrib, hsum η, sub_self]
  rw [Finset.sum_eq_single q] at hdiff
  · rw [succAbove_castSucc_self, succAbove_succ_self] at hdiff
    have hmul : g q * (eval (lowEta η q.succ) Dr - eval (lowEta η q.castSucc) Dr) = 0 := by
      linear_combination hdiff
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hgq)).symm
  · intro p _ hpq
    rw [succAbove_castSucc_eq_succ_of_ne q p hpq, sub_self]
  · intro hnot; exact absurd (Finset.mem_univ q) hnot

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
