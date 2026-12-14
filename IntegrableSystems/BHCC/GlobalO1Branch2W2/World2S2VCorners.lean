module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VDirectK1

/-!
# World II, S2, case (T): 4-equal-`ζ` + 1-unequal-`s` setup, Corner 1, and Corner 2 (`World2S2VCorners`)

Closes `Corner1At` (`|supp(a)| = 3`) and `Corner2At` (`|supp(a)| = 4`) directly at `s = 0, k = 1`:

1. **4-equal-`ζ` + 1-unequal-`s` upper-limit setup** (`upLim_update_self`, `upLim_update_other`,
   `eval_pderiv_top_upLim_update`, `exists_s_tSlope_ne_zero`, `linCombDir`, `poleCons_linCombDir`,
   `eval_pG2Poly_eq_zero_of_update_linComb`): keeps `upLim Q x (update (fun _ ↦ ζ) j s) j`
   on the exact layered point `poleZ ![x 1, x 2, x 3, ζ]` while `tSlope` at any `l ≠ j` is affine
   in `s` and nonzero at `s = ζ`, hence nonzero for all but at most one `s`.
2. **Corner 1 (`|supp(a)| = 3`, `Corner1At`)** (`corner1_cofinite_kill`): explicit 5-term `ρ`
   directions for all four `r₀ ∈ Fin 4`, closing `Corner1At` via `exists_eta_of_aWeight3Reg` and
   `tGrad_eq_zero_of_single_edge`.
3. **Corner 2 (`|supp(a)| = 4`, `Corner2At`)** (`corner2_cofinite_kill`): explicit 5-term `ρ`
   directions for `(j, l) ∈ {(1, 3), (2, 4), (0, 3)}`, at least one of whose denominators
   `b₁ + 2 b₂`, `2 b₀ + b₁`, `b₀ b₁ + b₀ b₂ + b₁ b₂` is nonzero in characteristic zero.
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

/-! ### 1. 4-equal-`ζ` + 1-unequal-`s` upper limits and linear-combination direction helper -/

private theorem wt_ins_true_c :
    ∀ (j : Fin 5) (v : Vertex 4),
      Cube.weight (Fin.insertNth j true v : Vertex 5) = Cube.weight v + 1 := by decide

private theorem wt3_eq_lagW3_c :
    ∀ v : Vertex 4, Cube.weight v = 3 → ∃ r : Fin 4, v = lagW3 r := by decide

private theorem wt_ins_lagW3_c :
    ∀ (l : Fin 5) (r : Fin 4),
      Cube.weight (Fin.insertNth l true (lagW3 r) : Vertex 5) = 4 := by decide

private theorem wtFin5_lagW3_c :
    ∀ r : Fin 4, weightFin5 (lagW3 r) = 3 := by decide

private theorem pairV_wt_c :
    ∀ (k r₀ : Fin 4), k ≠ r₀ → Cube.weight (pairV k r₀) = 2 := by decide

/-- When `ζvec = update (fun _ ↦ ζ) j s`, upper face `j` does not see `ζvec j`, so its limit
point is the exact layered point `poleZ ![x 1, x 2, x 3, ζ]`. -/
theorem upLim_update_self (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ s : K) (j : Fin 5) :
    upLim Q x (Function.update (fun _ : Fin 5 ↦ ζ) j s) j = poleZ ![x 1, x 2, x 3, ζ] := by
  rw [← upLim_const Q x ζ j]
  funext v
  unfold upLim
  split_ifs with hlt h4
  · rfl
  · have hw3 : Cube.weight v = 3 := by
      have := wt_ins_true_c j v; omega
    obtain ⟨r, rfl⟩ := wt3_eq_lagW3_c v hw3
    rw [missCoord_insertNth_lagW3, Function.update_of_ne (Fin.succAbove_ne j r)]
  · rfl

/-- When `ζvec = update (fun _ ↦ ζ) j s` and `l ≠ j`, upper face `l` agrees with the layered
point `poleZ ![x 1, x 2, x 3, ζ]` everywhere except at `lagW3 r` (where `l.succAbove r = j`),
where it takes the value `s`. -/
theorem upLim_update_other (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ s : K)
    {j l : Fin 5} (hlj : l ≠ j) :
    ∃ r : Fin 4, l.succAbove r = j ∧
      upLim Q x (Function.update (fun _ : Fin 5 ↦ ζ) j s) l =
        Function.update (poleZ ![x 1, x 2, x 3, ζ]) (lagW3 r) s := by
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hlj.symm
  refine ⟨r, hr, ?_⟩
  funext v
  by_cases hvr : v = lagW3 r
  · subst hvr
    rw [Function.update_self]
    have h4 : Cube.weight (Fin.insertNth l true (lagW3 r) : Vertex 5) = 4 := wt_ins_lagW3_c l r
    unfold upLim
    rw [dif_neg (by omega), if_pos h4, missCoord_insertNth_lagW3, hr, Function.update_self]
  · rw [Function.update_of_ne hvr, ← upLim_const Q x ζ l]
    unfold upLim
    split_ifs with hlt h4
    · rfl
    · have hw3 : Cube.weight v = 3 := by
        have := wt_ins_true_c l v; omega
      obtain ⟨r', rfl⟩ := wt3_eq_lagW3_c v hw3
      have hrne : r' ≠ r := fun h ↦ hvr (by rw [h])
      have hne : l.succAbove r' ≠ j := by
        rw [← hr]; exact fun h ↦ hrne (Fin.succAbove_right_injective h)
      rw [missCoord_insertNth_lagW3, Function.update_of_ne hne]
    · rfl

/-- Exact affine formula for `eval (upLim Q x (update (fun _ ↦ ζ) j s) l) (pderiv top4V Q)` in `s`:
equals `eval ![x 1, x 2, x 3, ζ] (allDegA Q) + (s - ζ) * layeredGradA Q (x 1) (x 2) (x 3) ζ (lagW3 r)`. -/
theorem eval_pderiv_top_upLim_update {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (ζ s : K) {j l : Fin 5} (hlj : l ≠ j) :
    ∃ r : Fin 4, l.succAbove r = j ∧
      eval (upLim Q x (Function.update (fun _ : Fin 5 ↦ ζ) j s) l) (pderiv top4V Q) =
        eval ![x 1, x 2, x 3, ζ] (allDegA Q) +
          (s - ζ) * layeredGradA Q (x 1) (x 2) (x 3) ζ (lagW3 r) := by
  obtain ⟨r, hr, hU⟩ := upLim_update_other Q x ζ s hlj
  refine ⟨r, hr, ?_⟩
  rw [hU]
  have hdeg : (pderiv top4V Q).degreeOf (lagW3 r) ≤ 1 :=
    (IntegrableSystems.BHCC.GlobalO1LevelIdeal.degreeOf_pderiv_le' top4V (lagW3 r) Q).trans (hMA _)
  have hs := eval_update_of_degreeOf_le_one hdeg (poleZ ![x 1, x 2, x 3, ζ]) s
  have hζ := eval_update_of_degreeOf_le_one hdeg (poleZ ![x 1, x 2, x 3, ζ]) ζ
  have hval : poleZ ![x 1, x 2, x 3, ζ] (lagW3 r) = ζ := by
    unfold poleZ
    rw [wtFin5_lagW3_c r]; rfl
  have hζ' : eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv top4V Q) =
      ζ * eval (poleZ ![x 1, x 2, x 3, ζ]) (pderiv (lagW3 r) (pderiv top4V Q)) +
        eval (Function.update (poleZ ![x 1, x 2, x 3, ζ]) (lagW3 r) 0) (pderiv top4V Q) := by
    have hupd : Function.update (poleZ ![x 1, x 2, x 3, ζ]) (lagW3 r) ζ = poleZ ![x 1, x 2, x 3, ζ] :=
      Function.update_eq_self_iff.mpr hval.symm
    rwa [hupd] at hζ
  rw [hs, eval_poleZ_layeredGradA]
  have h0 : eval (Function.update (poleZ ![x 1, x 2, x 3, ζ]) (lagW3 r) 0) (pderiv top4V Q) =
      eval ![x 1, x 2, x 3, ζ] (allDegA Q) -
        ζ * layeredGradA Q (x 1) (x 2) (x 3) ζ (lagW3 r) := by
    rw [← eval_poleZ_pderiv_top hMA, ← eval_poleZ_layeredGradA]
    linear_combination -hζ'
  rw [h0]; ring

/-- Over an infinite field `K`, given `A₀ = eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0`, `j ≠ l`,
and any finite forbidden set `forbid : Finset K`, there exists `s ∉ forbid` such that
`eval (upLim Q x (update (fun _ ↦ ζ) j s) l) (pderiv top4V Q) ≠ 0`. -/
theorem exists_s_tSlope_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (ζ : K)
    (hA : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0) {j l : Fin 5} (hlj : l ≠ j)
    (forbid : Finset K) :
    ∃ s : K, s ∉ forbid ∧
      eval (upLim Q x (Function.update (fun _ : Fin 5 ↦ ζ) j s) l) (pderiv top4V Q) ≠ 0 := by
  classical
  obtain ⟨r, hr, -⟩ := eval_pderiv_top_upLim_update hMA x ζ 0 hlj
  set B := layeredGradA Q (x 1) (x 2) (x 3) ζ (lagW3 r)
  set A₀ := eval ![x 1, x 2, x 3, ζ] (allDegA Q)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (insert (ζ - A₀ / B) forbid)
  refine ⟨s, fun hf ↦ hs (Finset.mem_insert_of_mem hf), ?_⟩
  obtain ⟨r', hr', haffs⟩ := eval_pderiv_top_upLim_update hMA x ζ s hlj
  have hrr : r' = r := Fin.succAbove_right_injective (hr'.trans hr.symm)
  rw [haffs, hrr]
  intro h0
  change A₀ + (s - ζ) * B = 0 at h0
  by_cases hB : B = 0
  · rw [hB, mul_zero, add_zero] at h0; exact hA h0
  · apply hs
    refine Finset.mem_insert.mpr (Or.inl ?_)
    field_simp [hB]; linear_combination h0

/-- A finite linear combination of single-vertex directions `∑ i, c i • Pi.single (S i) 1`. -/
def linCombDir {n : ℕ} (S : Fin n → Vertex 5) (c : Fin n → K) : Vertex 5 → K :=
  fun V ↦ ∑ i : Fin n, c i * (Pi.single (S i) (1 : K) : Vertex 5 → K) V

theorem poleCons_linCombDir {n : ℕ} (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ : K)
    (m : Fin 5) (S : Fin n → Vertex 5) (c : Fin n → K) :
    poleM Q x (linCombDir S c) m + ζ * poleN Q x (linCombDir S c) m =
      ∑ i : Fin n, c i * poleCoefV5 Q x ζ m (S i) := by
  have heq : linCombDir S c = ∑ i : Fin n, c i • Pi.single (S i) (1 : K) := by
    funext V; simp [linCombDir, Finset.sum_apply, smul_eq_mul]
  change poleConsLin Q x ζ m (linCombDir S c) = _
  rw [heq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, poleConsLin_apply, poleCons_single]

theorem linCombDir_zero_of_seen {n : ℕ} (S : Fin n → Vertex 5) (c : Fin n → K) (j l : Fin 5)
    (havoid : ∀ i : Fin n, 2 ≤ Cube.weight (S i) → S i j = false ∧ S i l = false)
    (V : Vertex 5) (hV : 2 ≤ Cube.weight V) (hseen : V j = true ∨ V l = true) :
    linCombDir S c V = 0 := by
  unfold linCombDir
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : V ≠ S i := by
    intro heq; subst heq
    have ha := havoid i hV
    rcases hseen with h | h
    · rw [ha.1] at h; exact Bool.noConfusion h
    · rw [ha.2] at h; exact Bool.noConfusion h
  rw [Pi.single_eq_of_ne hne, mul_zero]

/-- Explicit 5-cube vertex from a list of indices in `Fin 5`. -/
def v5Of (L : List (Fin 5)) : Vertex 5 := fun i ↦ decide (i ∈ L)

/-- Evaluate `poleCoefV5` when `S m = false`, `weight S < 4`, and `removeNth m S = v`. -/
theorem poleCoefV5_eq_of_false (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (z : K)
    (m : Fin 5) (S : Vertex 5) (v : Vertex 4)
    (h1 : S m = false) (h2 : Cube.weight S < 4) (h3 : Fin.removeNth m S = v) :
    poleCoefV5 Q x z m S = poleCoef Q x z v := by
  unfold poleCoefV5; simp [h1, h2, h3]

/-- Evaluate `poleCoefV5` to `0` when `S m = true`. -/
theorem poleCoefV5_eq_zero_of_true (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (z : K)
    (m : Fin 5) (S : Vertex 5) (h1 : S m = true) :
    poleCoefV5 Q x z m S = 0 := by
  unfold poleCoefV5; simp [h1]

/-- Helper: building a single-edge kill from `Corner1At` / `Corner2At` / `altTriple` once a
linear combination `ρ = linCombDir S c` matching `poleCoefV5` at `ζvec = update (fun _ ↦ ζ) j s`
is supplied. -/
theorem eval_pG2Poly_eq_zero_of_update_linComb [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hΔ : allDegDisc Q = 0) (hT : ∀ p q r : K, TopPropAt Q p q r)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0)
    (ζ s : K) (hαζ : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (j l : Fin 5) (hlS : (Fin.insertNth j true v₂ : Vertex 5) l = false)
    (η : Vertex 5 → K) (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0)
    (hlim : ∀ m : Fin 5, poleLim Q x η m = Function.update (fun _ : Fin 5 ↦ ζ) j s m)
    (hAl : eval (upLim Q x (Function.update (fun _ : Fin 5 ↦ ζ) j s) l) (pderiv top4V Q) ≠ 0)
    {n : ℕ} (S : Fin n → Vertex 5) (c : Fin n → K)
    (havoid : ∀ i : Fin n, 2 ≤ Cube.weight (S i) → S i j = false ∧ S i l = false)
    (hmatch : ∀ m : Fin 5,
      ∑ i : Fin n, c i * poleCoefV5 Q x (Function.update (fun _ : Fin 5 ↦ ζ) j s m) m (S i) =
        poleCoefV5 Q x (Function.update (fun _ : Fin 5 ↦ ζ) j s m) m (Fin.insertNth j true v₂)) :
    eval ![x 1, x 2, x 3, ζ] (pG2Poly Q v₂) = 0 := by
  set cQ : K := -eval ![x 2, x 3, ζ] (allDegBeta Q) / eval ![x 2, x 3, ζ] (allDegAlpha Q)
  have hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt cQ Q) = 0 :=
    fun P h1 h2 ↦ topAt_eq_zero_of_topPropAt hMA hΔ (fun b ↦ hT b (x 2) (x 3)) hαζ P h1 h2
  have hlimf : poleLim Q x η = Function.update (fun _ : Fin 5 ↦ ζ) j s := funext hlim
  have hAl' : tSlope Q x η l ≠ 0 := by unfold tSlope; rw [hlimf]; exact hAl
  have hgrad := tGrad_eq_zero_of_single_edge hMA hcross x hA0 hB0 η hN cQ hprof v₂ hv₂ j l hlS hAl'
    (linCombDir S c) (linCombDir_zero_of_seen S c j l havoid) (fun m ↦ by
      rw [poleCons_linCombDir, hlim m]; exact hmatch m)
  unfold tGrad at hgrad
  rw [hlimf, upLim_update_self] at hgrad
  have hvt : v₂ ≠ top4V := fun h ↦ by rw [h] at hv₂; exact absurd hv₂ (by decide)
  exact eval_pG2Poly_eq_zero_of_pderiv_topAt hMA (x 1) (x 2) (x 3) ζ hαζ v₂ hvt hgrad

private theorem eval_aeval_4_c (F : MvPolynomial (Fin 4) K) (x₁ x₂ x₃ z : K) :
    (aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] F).eval z =
      eval ![x₁, x₂, x₃, z] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]
    fin_cases i <;> simp

private theorem eval_aeval_3_c (F : MvPolynomial (Fin 3) K) (x₂ x₃ z : K) :
    (aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] F).eval z =
      eval ![x₂, x₃, z] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]
    fin_cases i <;> simp

/-! ### 2. Corner 1 (`|supp(a)| = 3`) kill via 4-equal-`ζ` + 1-unequal-`s` -/

set_option maxHeartbeats 800000 in
/-- **Corner 1 kill (`|supp(a)| = 3`):** at any generic pole point satisfying `Corner1At Q x f r₀`
(for any `r₀ : Fin 4`), there exists a finite set `bad` such that every `ζ ∉ bad` kills an active
`pG2Poly Q v₂`! -/
theorem corner1_cofinite_kill [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hgoodζ : ∃ ζ₀ : K, eval ![x₁, x₂, x₃, ζ₀] (allDegA Q) ≠ 0 ∧
      eval ![x₂, x₃, ζ₀] (allDegAlpha Q) ≠ 0)
    (r₀ : Fin 4)
    (hc1 : Corner1At Q ![x₀, x₁, x₂, x₃]
      (-layeredGradB Q x₀ x₁ x₂ x₃ bot4V / layeredGradA Q x₀ x₁ x₂ x₃ bot4V) r₀) :
    ∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
      ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
        layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
          layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0 ∧
        eval ![x₁, x₂, x₃, ζ] (pG2Poly Q v₂) = 0 := by
  classical
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃] with hxdef
  set DAb := layeredGradA Q x₀ x₁ x₂ x₃ bot4V with hDAb
  set DBb := layeredGradB Q x₀ x₁ x₂ x₃ bot4V with hDBb
  set f : K := -DBb / DAb with hfdef
  set a : Fin 4 → K := fun r ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) with hadef
  set alp : K := eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) with halpdef
  have halp : alp ≠ 0 := by rw [halpdef, hxdef, eval_poleZ_layeredGradA]; exact hDA
  dsimp only [Corner1At] at hc1
  obtain ⟨har₀, ha_nz, hGD0, γ, γ₂, hγne, hγeq, hinv_sum⟩ := hc1
  obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  have hA0 : eval (poleZ x) (pderiv top4V Q) = 0 := by rw [hxdef, eval_poleZ_pderiv_top hMA]; exact hA0'
  have hB0 : eval (poleZ x) (killVarBT top4V Q) = 0 := by rw [hxdef, eval_poleZ_killVar hMA]; exact hB0'
  have hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
    rw [hxdef, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (by decide),
      ← hDAb, ← hDBb, hfdef]; field_simp [hDA]
  have hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) :=
    fun r ↦ poleGradE_lagW3_eq_neg_f hMA hΔ hW0R hT hgen x₃ hDA r
  have hreg : AWeight3Reg a := by
    refine aWeight3Reg_of_two_nz ?_ ?_ ?_
    · fin_cases r₀
      · exact ⟨1, 2, by decide, (ha_nz 1 (by decide)).1, (ha_nz 2 (by decide)).1⟩
      · exact ⟨0, 2, by decide, (ha_nz 0 (by decide)).1, (ha_nz 2 (by decide)).1⟩
      · exact ⟨0, 1, by decide, (ha_nz 0 (by decide)).1, (ha_nz 1 (by decide)).1⟩
      · exact ⟨0, 1, by decide, (ha_nz 0 (by decide)).1, (ha_nz 1 (by decide)).1⟩
    · rintro ⟨h3, ha0, ha1, ha2⟩
      have hr3 : r₀ = 3 := by by_contra hne; exact (ha_nz 3 (Ne.symm hne)).1 h3
      subst hr3
      have hsum := hinv_sum
      have her : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
      rw [her] at hsum
      simp [Finset.sum_insert, Finset.sum_singleton] at hsum
      dsimp only [a] at ha1 ha2
      rw [ha1, ha2] at hsum
      have hinv : (a 0)⁻¹ = 0 := by
        have h1 : (a 0)⁻¹ + ((-a 0)⁻¹ + (a 0)⁻¹) = (a 0)⁻¹ := by rw [inv_neg]; ring
        rw [← h1]; exact hsum
      exact inv_ne_zero ha0 hinv
    · rintro ⟨h0, ha1, ha2, ha3⟩
      have hr0 : r₀ = 0 := by by_contra hne; exact (ha_nz 0 (Ne.symm hne)).1 h0
      subst hr0
      have hsum := hinv_sum
      have her : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
      rw [her] at hsum
      simp [Finset.sum_insert, Finset.sum_singleton] at hsum
      dsimp only [a] at ha2 ha3
      rw [ha2, ha3] at hsum
      have hinv : (a 1)⁻¹ = 0 := by
        have h1 : (a 1)⁻¹ + ((-a 1)⁻¹ + (a 1)⁻¹) = (a 1)⁻¹ := by rw [inv_neg]; ring
        rw [← h1]; exact hsum
      exact inv_ne_zero ha1 hinv
  set b : Fin 4 → K := fun k ↦ (a k)⁻¹ with hbdef
  have hb_nz : ∀ k : Fin 4, k ≠ r₀ → b k ≠ 0 := fun k hk ↦ inv_ne_zero (ha_nz k hk).1
  have hpc_bot : ∀ z : K, poleCoef Q x z bot4V = (z - f) * alp := fun z ↦ poleCoef_bot_eq hEb
  have hpc_w2_off : ∀ (z : K) (k₁ k₂ : Fin 4), k₁ ≠ k₂ → k₁ ≠ r₀ → k₂ ≠ r₀ →
      poleCoef Q x z (pairV k₁ k₂) = 0 := by
    intro z k₁ k₂ h12 h1 h2
    have ⟨hG, hD⟩ := hGD0 k₁ k₂ h12 h1 h2
    unfold poleCoef; linear_combination hG + (z - f) * hD
  have hpc_w2_on : ∀ (z : K) (k : Fin 4), k ≠ r₀ →
      poleCoef Q x z (pairV k r₀) = (γ + (z - f) * γ₂) * b k := by
    intro z k hk
    have ⟨hG, hD⟩ := hγeq k hk
    have hak : a k ≠ 0 := (ha_nz k hk).1
    unfold poleCoef
    have hmul : a k * (eval (poleZ x) (pderiv (pairV k r₀) (killVarBT top4V Q)) +
        z * eval (poleZ x) (pderiv (pairV k r₀) (pderiv top4V Q))) = γ + (z - f) * γ₂ := by
      dsimp only [a]; linear_combination hG + (z - f) * hD
    dsimp only [b]; field_simp [hak]; linear_combination hmul
  have hpc_w3 : ∀ (z : K) (r : Fin 4), poleCoef Q x z (lagW3 r) = (z - f) * a r := by
    intro z r; unfold poleCoef; rw [hE3 r]; ring
  have hg_act : ∀ k : Fin 4, k ≠ r₀ →
      DAb * layeredGradB Q x₀ x₁ x₂ x₃ (pairV k r₀) -
        DBb * layeredGradA Q x₀ x₁ x₂ x₃ (pairV k r₀) ≠ 0 := by
    intro k hk
    have hv2 : Cube.weight (pairV k r₀) = 2 := pairV_wt_c k r₀ hk
    have hvt : pairV k r₀ ≠ top4V := fun h ↦ by rw [h] at hv2; exact absurd hv2 (by decide)
    have hG := (hγeq k hk).1
    have hGne : eval (poleZ x) (pderiv (pairV k r₀) (killVarBT top4V Q)) +
        f * eval (poleZ x) (pderiv (pairV k r₀) (pderiv top4V Q)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hG; exact hγne hG.symm
    have hrel : DAb * (eval (poleZ x) (pderiv (pairV k r₀) (killVarBT top4V Q)) +
        f * eval (poleZ x) (pderiv (pairV k r₀) (pderiv top4V Q))) =
        DAb * layeredGradB Q x₀ x₁ x₂ x₃ (pairV k r₀) -
          DBb * layeredGradA Q x₀ x₁ x₂ x₃ (pairV k r₀) := by
      rw [hxdef, eval_poleZ_layeredGradB hMA _ _ _ _ _ hvt, eval_poleZ_layeredGradA, hfdef]
      field_simp [hDA]; ring
    rw [← hrel]; exact mul_ne_zero hDA hGne
  let qA : Polynomial K := aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegA Q)
  let qα : Polynomial K := aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegAlpha Q)
  have hqA_eval : ∀ z : K, qA.eval z = eval ![x₁, x₂, x₃, z] (allDegA Q) := eval_aeval_4_c (allDegA Q) x₁ x₂ x₃
  have hqα_eval : ∀ z : K, qα.eval z = eval ![x₂, x₃, z] (allDegAlpha Q) := eval_aeval_3_c (allDegAlpha Q) x₂ x₃
  obtain ⟨ζ₀, hζ₀A, hζ₀α⟩ := hgoodζ
  have hqA0 : qA ≠ 0 := fun h ↦ hζ₀A (by rw [← hqA_eval, h, Polynomial.eval_zero])
  have hqα0 : qα ≠ 0 := fun h ↦ hζ₀α (by rw [← hqα_eval, h, Polynomial.eval_zero])
  set bad : Finset K := insert f (insert (f - γ / γ₂) (qA.roots.toFinset ∪ qα.roots.toFinset))
  refine ⟨bad, fun ζ hζ ↦ ?_⟩
  have hζf : ζ ≠ f := fun h ↦ hζ (by rw [h]; exact Finset.mem_insert_self _ _)
  have hγt : γ + (ζ - f) * γ₂ ≠ 0 := by
    intro h0
    by_cases hγ2 : γ₂ = 0
    · rw [hγ2, mul_zero, add_zero] at h0; exact hγne h0
    · apply hζ
      refine Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl ?_))
      field_simp [hγ2]; linear_combination h0
  have hAζ : eval ![x₁, x₂, x₃, ζ] (allDegA Q) ≠ 0 := fun h0 ↦
    hζ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqA0).mpr (by change qA.eval ζ = 0; rw [hqA_eval]; exact h0))))))
  have hαζ : eval ![x₂, x₃, ζ] (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hζ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqα0).mpr (by change qα.eval ζ = 0; rw [hqα_eval]; exact h0))))))
  have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
  have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
  have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
  have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
  set t : K := ζ - f
  set gT : K := γ + γ₂ * t
  have hgT : gT ≠ 0 := fun h ↦ hγt (by dsimp only [gT, t] at h; linear_combination h)
  rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 by fin_cases r₀ <;> simp) with rfl | rfl | rfl | rfl
  · -- r₀ = 0: j = 2, l = 3, v₂ = pairV 1 0 = {0, 1}, S₀ = {0, 1, 2}
    obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 2) (l := 3) (by decide) {f, ζ}
    have hsf : s ≠ f := fun h ↦ hs_not (by rw [h]; simp)
    have hsζ : s ≠ ζ := fun h ↦ hs_not (by rw [h]; simp)
    set u : K := s - f
    set du : K := u - t
    have hdu : du ≠ 0 := by dsimp only [du, u, t]; intro h; apply hsζ; linear_combination h
    have hζvec_ne : ∀ m : Fin 5, Function.update (fun _ : Fin 5 ↦ ζ) 2 s m ≠ f := by
      intro m; fin_cases m <;> simp [Function.update, hsf, hζf]
    have hG2_ne : eval (poleZ x) (pderiv (pairV 1 0) (killVarBT top4V Q)) +
        f * eval (poleZ x) (pderiv (pairV 1 0) (pderiv top4V Q)) ≠ 0 := by
      intro h0; have h := (hγeq 1 (by decide)).1; rw [h0, mul_zero] at h; exact hγne h.symm
    obtain ⟨η, hN, hlim⟩ := exists_eta_of_aWeight3Reg (Function.update (fun _ ↦ ζ) 2 s) hζvec_ne
      halp hEb hE3 hreg (pairV 1 0) (by decide) hG2_ne
    have hb1 : b 1 ≠ 0 := hb_nz 1 (by decide)
    have hb2 : b 2 ≠ 0 := hb_nz 2 (by decide)
    have hb3 : b 3 ≠ 0 := hb_nz 3 (by decide)
    have hb1_eq : b 1 = -b 2 - b 3 := by
      have hsum := hinv_sum
      have her : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
      rw [her] at hsum
      simp [Finset.sum_insert, Finset.sum_singleton] at hsum; dsimp only [b, a]; linear_combination hsum
    have ha2 : a 2 = (b 2)⁻¹ := by simp [b]
    have ha3 : a 3 = (b 3)⁻¹ := by simp [b]
    have h2ne : (2 : K) ≠ 0 := by norm_num
    let S : Fin 5 → Vertex 5 := ![v5Of [], v5Of [0, 1], v5Of [0, 4], v5Of [1, 4], v5Of [0, 1, 4]]
    let c : Fin 5 → K := ![
      -t * (γ + γ₂ * u) / (2 * alp * b 3 * γ * du),
      t * (2 * γ * u - γ * t + γ₂ * u * t) / (2 * b 1 * b 3 * γ * gT * du),
      t ^ 2 * (γ + γ₂ * u) / (2 * b 3 ^ 2 * γ * gT * du),
      t ^ 2 * (γ + γ₂ * u) / (2 * b 3 ^ 2 * γ * gT * du),
      -b 2 * t * (γ + γ₂ * u) / (2 * b 3 * γ * du)]
    refine ⟨pairV 1 0, by decide, hg_act 1 (by decide), ?_⟩
    rw [← hx123]
    refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
      (pairV 1 0) (by decide) 2 3 (by decide) η hN hlim hAl S c
      (by intro i hi; fin_cases i <;>
        simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;>
        first | exact absurd hi (by decide) | decide) ?_
    intro m; rw [Fin.sum_univ_five]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with
      rfl | rfl | rfl | rfl | rfl
    · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 2 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 4]) (pairV 3 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 _ (by decide),
        hpc_bot, hpc_w2_on _ 3 (by decide)]
      field_simp [h2ne, halp, hb1, hb2, hb3, hγne, hgT, hdu]; dsimp only [gT, du, t, u]; (try rw [hb1_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 2 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 4]) (pairV 3 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 _ (by decide),
        hpc_bot, hpc_w2_on _ 3 (by decide)]
      field_simp [h2ne, halp, hb1, hb2, hb3, hγne, hgT, hdu]; dsimp only [gT, du, t, u]; (try rw [hb1_eq]); ring
    · simp only [S, c, Function.update_self,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x s 2 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 1]) (pairV 1 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 4]) (pairV 3 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x s 2 _ (by decide),
        hpc_bot, hpc_w2_on _ 1 (by decide), hpc_w2_on _ 3 (by decide),
        hpc_w2_off _ 1 3 (by decide) (by decide) (by decide), hpc_w3, ha2]
      field_simp [h2ne, halp, hb1, hb2, hb3, hγne, hgT, hdu]; dsimp only [gT, du, t, u]; (try rw [hb1_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 2 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 1]) (pairV 1 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 4]) (pairV 3 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 1, 4]) (lagW3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2_on _ 1 (by decide), hpc_w2_on _ 3 (by decide),
        hpc_w2_off _ 1 3 (by decide) (by decide) (by decide), hpc_w3, hpc_w3, ha2, ha3]
      field_simp [h2ne, halp, hb1, hb2, hb3, hγne, hgT, hdu]; dsimp only [gT, du, t, u]; (try rw [hb1_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 2 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 1]) (pairV 1 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [1, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 1, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2_on _ 1 (by decide), hpc_w3, ha3]
      field_simp [h2ne, halp, hb1, hb2, hb3, hγne, hgT, hdu]; dsimp only [gT, du, t, u]; (try rw [hb1_eq]); ring
  · -- r₀ = 1: j = 0, l = 3, v₂ = pairV 0 1, S₀ = {0, 1, 2}
    obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 0) (l := 3) (by decide) {f, ζ}
    have hsf : s ≠ f := fun h ↦ hs_not (by rw [h]; simp)
    have hsζ : s ≠ ζ := fun h ↦ hs_not (by rw [h]; simp)
    set u : K := s - f
    set du : K := u - t
    have hdu : du ≠ 0 := by dsimp only [du, u, t]; intro h; apply hsζ; linear_combination h
    have hζvec_ne : ∀ m : Fin 5, Function.update (fun _ : Fin 5 ↦ ζ) 0 s m ≠ f := by
      intro m; fin_cases m <;> simp [Function.update, hsf, hζf]
    have hG2_ne : eval (poleZ x) (pderiv (pairV 0 1) (killVarBT top4V Q)) +
        f * eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) ≠ 0 := by
      intro h0; have h := (hγeq 0 (by decide)).1; rw [h0, mul_zero] at h; exact hγne h.symm
    obtain ⟨η, hN, hlim⟩ := exists_eta_of_aWeight3Reg (Function.update (fun _ ↦ ζ) 0 s) hζvec_ne
      halp hEb hE3 hreg (pairV 0 1) (by decide) hG2_ne
    have hb0 : b 0 ≠ 0 := hb_nz 0 (by decide)
    have hb2 : b 2 ≠ 0 := hb_nz 2 (by decide)
    have hb3 : b 3 ≠ 0 := hb_nz 3 (by decide)
    have hb3_eq : b 3 = -b 0 - b 2 := by
      have hsum := hinv_sum
      have her : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
      rw [her] at hsum
      simp [Finset.sum_insert, Finset.sum_singleton] at hsum; dsimp only [b, a]; linear_combination hsum
    set D02 : K := b 0 + b 2
    have hD02 : D02 ≠ 0 := by dsimp only [D02]; intro h0; exact hb3 (by linear_combination hb3_eq - h0)
    have ha0 : a 0 = (b 0)⁻¹ := by simp [b]
    have ha2 : a 2 = (b 2)⁻¹ := by simp [b]
    have ha3 : a 3 = (b 3)⁻¹ := by simp [b]
    let S : Fin 5 → Vertex 5 := ![v5Of [], v5Of [1, 2], v5Of [1, 4], v5Of [2, 4], v5Of [1, 2, 4]]
    let c : Fin 5 → K := ![
      -b 0 * t * (γ + γ₂ * u) / (alp * b 3 * γ * D02 * du),
      t * (b 0 * γ * u + b 0 * γ₂ * u * t + b 2 * γ * u - b 2 * γ * t) /
        (b 2 * b 3 * γ * D02 * gT * du),
      b 0 * t ^ 2 * (γ + γ₂ * u) / (b 3 ^ 2 * γ * D02 * gT * du),
      b 0 * t ^ 2 * (γ + γ₂ * u) / (b 3 ^ 2 * γ * D02 * gT * du),
      -b 0 ^ 2 * t * (γ + γ₂ * u) / (b 3 * γ * D02 * du)]
    refine ⟨pairV 0 1, by decide, hg_act 0 (by decide), ?_⟩
    rw [← hx123]
    refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
      (pairV 0 1) (by decide) 0 3 (by decide) η hN hlim hAl S c
      (by intro i hi; fin_cases i <;>
        simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;>
        first | exact absurd hi (by decide) | decide) ?_
    intro m; rw [Fin.sum_univ_five]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with
      rfl | rfl | rfl | rfl | rfl
    · simp only [S, c, Function.update_self,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x s 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [2, 4]) (pairV 3 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [1, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x s 0 _ (by decide),
        hpc_bot, hpc_w2_on _ 0 (by decide), hpc_w2_off _ 0 3 (by decide) (by decide) (by decide),
        hpc_w2_on _ 3 (by decide), hpc_w3, ha2]
      field_simp [halp, hb0, hb2, hb3, hD02, hγne, hgT, hdu]; dsimp only [gT, du, D02, t, u]; (try rw [hb3_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [2, 4]) (pairV 3 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 _ (by decide),
        hpc_bot, hpc_w2_on _ 3 (by decide)]
      field_simp [halp, hb0, hb2, hb3, hD02, hγne, hgT, hdu]; dsimp only [gT, du, D02, t, u]; (try rw [hb3_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (2 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 2 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 2 (v5Of [1, 4]) (pairV 3 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 _ (by decide),
        hpc_bot, hpc_w2_on _ 3 (by decide)]
      field_simp [halp, hb0, hb2, hb3, hD02, hγne, hgT, hdu]; dsimp only [gT, du, D02, t, u]; (try rw [hb3_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [1, 2]) (pairV 2 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [1, 4]) (pairV 3 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [1, 2, 4]) (lagW3 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2_on _ 2 (by decide), hpc_w2_on _ 3 (by decide),
        hpc_w2_off _ 2 3 (by decide) (by decide) (by decide), hpc_w3, hpc_w3, ha0, ha3]
      field_simp [halp, hb0, hb2, hb3, hD02, hγne, hgT, hdu]; dsimp only [gT, du, D02, t, u]; (try rw [hb3_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 (v5Of [1, 2]) (pairV 2 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [1, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [1, 2, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2_on _ 2 (by decide), hpc_w3, ha3]
      field_simp [halp, hb0, hb2, hb3, hD02, hγne, hgT, hdu]; dsimp only [gT, du, D02, t, u]; (try rw [hb3_eq]); ring
  · -- r₀ = 2: j = 0, l = 1, v₂ = pairV 1 2, S₀ = {0, 2, 3}
    obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 0) (l := 1) (by decide) {f, ζ}
    have hsf : s ≠ f := fun h ↦ hs_not (by rw [h]; simp)
    have hsζ : s ≠ ζ := fun h ↦ hs_not (by rw [h]; simp)
    set u : K := s - f
    set du : K := u - t
    have hdu : du ≠ 0 := by dsimp only [du, u, t]; intro h; apply hsζ; linear_combination h
    have hζvec_ne : ∀ m : Fin 5, Function.update (fun _ : Fin 5 ↦ ζ) 0 s m ≠ f := by
      intro m; fin_cases m <;> simp [Function.update, hsf, hζf]
    have hG2_ne : eval (poleZ x) (pderiv (pairV 1 2) (killVarBT top4V Q)) +
        f * eval (poleZ x) (pderiv (pairV 1 2) (pderiv top4V Q)) ≠ 0 := by
      intro h0; have h := (hγeq 1 (by decide)).1; rw [h0, mul_zero] at h; exact hγne h.symm
    obtain ⟨η, hN, hlim⟩ := exists_eta_of_aWeight3Reg (Function.update (fun _ ↦ ζ) 0 s) hζvec_ne
      halp hEb hE3 hreg (pairV 1 2) (by decide) hG2_ne
    have hb0 : b 0 ≠ 0 := hb_nz 0 (by decide)
    have hb1 : b 1 ≠ 0 := hb_nz 1 (by decide)
    have hb3 : b 3 ≠ 0 := hb_nz 3 (by decide)
    have hb0_eq : b 0 = -b 1 - b 3 := by
      have hsum := hinv_sum
      have her : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
      rw [her] at hsum
      simp [Finset.sum_insert, Finset.sum_singleton] at hsum; dsimp only [b, a]; linear_combination hsum
    set D13 : K := b 1 + b 3
    have hD13 : D13 ≠ 0 := by dsimp only [D13]; intro h0; exact hb0 (by linear_combination hb0_eq - h0)
    have ha0 : a 0 = (b 0)⁻¹ := by simp [b]
    have ha1 : a 1 = (b 1)⁻¹ := by simp [b]
    have ha3 : a 3 = (b 3)⁻¹ := by simp [b]
    let S : Fin 5 → Vertex 5 := ![v5Of [], v5Of [2, 3], v5Of [2, 4], v5Of [3, 4], v5Of [2, 3, 4]]
    let c : Fin 5 → K := ![
      -t * (γ + γ₂ * u) / (alp * γ * D13 * du),
      t * (b 1 * γ * u + b 1 * γ₂ * u * t + b 3 * γ * u - b 3 * γ * t) /
        (b 1 * b 3 * γ * D13 * gT * du),
      t ^ 2 * (γ + γ₂ * u) / (b 3 * γ * D13 * gT * du),
      t ^ 2 * (γ + γ₂ * u) / (b 3 * γ * D13 * gT * du),
      -b 0 * b 1 * t * (γ + γ₂ * u) / (b 3 * γ * D13 * du)]
    refine ⟨pairV 1 2, by decide, hg_act 1 (by decide), ?_⟩
    rw [← hx123]
    refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
      (pairV 1 2) (by decide) 0 1 (by decide) η hN hlim hAl S c
      (by intro i hi; fin_cases i <;>
        simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;>
        first | exact absurd hi (by decide) | decide) ?_
    intro m; rw [Fin.sum_univ_five]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with
      rfl | rfl | rfl | rfl | rfl
    · simp only [S, c, Function.update_self,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x s 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [3, 4]) (pairV 3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [2, 3, 4]) (lagW3 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x s 0 _ (by decide),
        hpc_bot, hpc_w2_on _ 1 (by decide), hpc_w2_off _ 1 3 (by decide) (by decide) (by decide),
        hpc_w2_on _ 3 (by decide), hpc_w3, ha0]
      field_simp [halp, hb0, hb1, hb3, hD13, hγne, hgT, hdu]; dsimp only [gT, du, D13, t, u]; (try rw [hb0_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [3, 4]) (pairV 3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [2, 3, 4]) (lagW3 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2_on _ 1 (by decide), hpc_w2_off _ 1 3 (by decide) (by decide) (by decide),
        hpc_w2_on _ 3 (by decide), hpc_w3, hpc_w3, ha0, ha3]
      field_simp [halp, hb0, hb1, hb3, hD13, hγne, hgT, hdu]; dsimp only [gT, du, D13, t, u]; (try rw [hb0_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (2 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 2 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 2 (v5Of [3, 4]) (pairV 3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 3, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 _ (by decide),
        hpc_bot, hpc_w2_on _ 3 (by decide)]
      field_simp [halp, hb0, hb1, hb3, hD13, hγne, hgT, hdu]; dsimp only [gT, du, D13, t, u]; (try rw [hb0_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [2, 3]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [2, 4]) (pairV 3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [3, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [2, 3, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 _ (by decide),
        hpc_bot, hpc_w2_on _ 3 (by decide)]
      field_simp [halp, hb0, hb1, hb3, hD13, hγne, hgT, hdu]; dsimp only [gT, du, D13, t, u]; (try rw [hb0_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 (v5Of [2, 3]) (pairV 3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [3, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 3, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 1) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2_on _ 3 (by decide), hpc_w3, ha1]
      field_simp [halp, hb0, hb1, hb3, hD13, hγne, hgT, hdu]; dsimp only [gT, du, D13, t, u]; (try rw [hb0_eq]); ring
  · -- r₀ = 3: j = 0, l = 1, v₂ = pairV 2 3, S₀ = {0, 3, 4}
    obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 0) (l := 1) (by decide) {f, ζ}
    have hsf : s ≠ f := fun h ↦ hs_not (by rw [h]; simp)
    have hsζ : s ≠ ζ := fun h ↦ hs_not (by rw [h]; simp)
    set u : K := s - f
    set du : K := u - t
    have hdu : du ≠ 0 := by dsimp only [du, u, t]; intro h; apply hsζ; linear_combination h
    have hζvec_ne : ∀ m : Fin 5, Function.update (fun _ : Fin 5 ↦ ζ) 0 s m ≠ f := by
      intro m; fin_cases m <;> simp [Function.update, hsf, hζf]
    have hG2_ne : eval (poleZ x) (pderiv (pairV 2 3) (killVarBT top4V Q)) +
        f * eval (poleZ x) (pderiv (pairV 2 3) (pderiv top4V Q)) ≠ 0 := by
      intro h0; have h := (hγeq 2 (by decide)).1; rw [h0, mul_zero] at h; exact hγne h.symm
    obtain ⟨η, hN, hlim⟩ := exists_eta_of_aWeight3Reg (Function.update (fun _ ↦ ζ) 0 s) hζvec_ne
      halp hEb hE3 hreg (pairV 2 3) (by decide) hG2_ne
    have hb0 : b 0 ≠ 0 := hb_nz 0 (by decide)
    have hb1 : b 1 ≠ 0 := hb_nz 1 (by decide)
    have hb2 : b 2 ≠ 0 := hb_nz 2 (by decide)
    have hb0_eq : b 0 = -b 1 - b 2 := by
      have hsum := hinv_sum
      have her : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
      rw [her] at hsum
      simp [Finset.sum_insert, Finset.sum_singleton] at hsum; dsimp only [b, a]; linear_combination hsum
    set D12 : K := b 1 + b 2
    have hD12 : D12 ≠ 0 := by dsimp only [D12]; intro h0; exact hb0 (by linear_combination hb0_eq - h0)
    have ha0 : a 0 = (b 0)⁻¹ := by simp [b]
    have ha1 : a 1 = (b 1)⁻¹ := by simp [b]
    let S : Fin 5 → Vertex 5 := ![v5Of [], v5Of [2, 3], v5Of [2, 4], v5Of [3, 4], v5Of [2, 3, 4]]
    let c : Fin 5 → K := ![
      -b 2 * t * (γ + γ₂ * u) / (alp * b 1 * γ * D12 * du),
      t ^ 2 * (γ + γ₂ * u) / (b 1 * γ * D12 * gT * du),
      t ^ 2 * (γ + γ₂ * u) / (b 1 * γ * D12 * gT * du),
      t * (b 1 * γ * u - b 1 * γ * t + b 2 * γ * u + b 2 * γ₂ * u * t) /
        (b 1 * b 2 * γ * D12 * gT * du),
      -b 0 * t * (γ + γ₂ * u) / (γ * D12 * du)]
    refine ⟨pairV 2 3, by decide, hg_act 2 (by decide), ?_⟩
    rw [← hx123]
    refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
      (pairV 2 3) (by decide) 0 1 (by decide) η hN hlim hAl S c
      (by intro i hi; fin_cases i <;>
        simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;>
        first | exact absurd hi (by decide) | decide) ?_
    intro m; rw [Fin.sum_univ_five]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with
      rfl | rfl | rfl | rfl | rfl
    · simp only [S, c, Function.update_self,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x s 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [3, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [2, 3, 4]) (lagW3 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x s 0 _ (by decide),
        hpc_bot, hpc_w2_off _ 1 2 (by decide) (by decide) (by decide),
        hpc_w2_on _ 1 (by decide), hpc_w2_on _ 2 (by decide), hpc_w3, ha0]
      field_simp [halp, hb0, hb1, hb2, hD12, hγne, hgT, hdu]; dsimp only [gT, du, D12, t, u]; (try rw [hb0_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [2, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [3, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [2, 3, 4]) (lagW3 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 _ (lagW3 1) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2_off _ 1 2 (by decide) (by decide) (by decide),
        hpc_w2_on _ 1 (by decide), hpc_w2_on _ 2 (by decide), hpc_w3, hpc_w3, ha0, ha1]
      field_simp [halp, hb0, hb1, hb2, hD12, hγne, hgT, hdu]; dsimp only [gT, du, D12, t, u]; (try rw [hb0_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (2 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 2 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 2 (v5Of [3, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 3, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 2 _ (lagW3 1) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2_on _ 2 (by decide), hpc_w3, ha1]
      field_simp [halp, hb0, hb1, hb2, hD12, hγne, hgT, hdu]; dsimp only [gT, du, D12, t, u]; (try rw [hb0_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [2, 3]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [3, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [2, 3, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 _ (by decide),
        hpc_bot, hpc_w2_on _ 2 (by decide)]
      field_simp [halp, hb0, hb1, hb2, hD12, hγne, hgT, hdu]; dsimp only [gT, du, D12, t, u]; (try rw [hb0_eq]); ring
    · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 (v5Of [2, 3]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [3, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 3, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 _ (by decide),
        hpc_bot, hpc_w2_on _ 2 (by decide)]
      field_simp [halp, hb0, hb1, hb2, hD12, hγne, hgT, hdu]; dsimp only [gT, du, D12, t, u]; (try rw [hb0_eq]); ring

/-! ### 3. Corner 2 (`|supp(a)| = 4`) kill via 4-equal-`ζ` + 1-unequal-`s` -/

set_option maxHeartbeats 800000 in
/-- **Corner 2 kill (`|supp(a)| = 4`):** at any generic pole point satisfying `Corner2At Q x f`,
there exists a finite set `bad` such that every `ζ ∉ bad` kills `pG2Poly Q (pairV 0 1)`! -/
theorem corner2_cofinite_kill [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hgoodζ : ∃ ζ₀ : K, eval ![x₁, x₂, x₃, ζ₀] (allDegA Q) ≠ 0 ∧
      eval ![x₂, x₃, ζ₀] (allDegAlpha Q) ≠ 0)
    (hc2 : Corner2At Q ![x₀, x₁, x₂, x₃]
      (-layeredGradB Q x₀ x₁ x₂ x₃ bot4V / layeredGradA Q x₀ x₁ x₂ x₃ bot4V)) :
    ∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
      ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
        layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
          layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0 ∧
        eval ![x₁, x₂, x₃, ζ] (pG2Poly Q v₂) = 0 := by
  classical
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃] with hxdef
  set DAb := layeredGradA Q x₀ x₁ x₂ x₃ bot4V with hDAb
  set DBb := layeredGradB Q x₀ x₁ x₂ x₃ bot4V with hDBb
  set f : K := -DBb / DAb with hfdef
  set a : Fin 4 → K := fun r ↦ eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) with hadef
  set alp : K := eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) with halpdef
  have halp : alp ≠ 0 := by rw [halpdef, hxdef, eval_poleZ_layeredGradA]; exact hDA
  dsimp only [Corner2At] at hc2
  obtain ⟨ha_all, γ, γ₂, hγne, hγeq⟩ := hc2
  obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  have hA0 : eval (poleZ x) (pderiv top4V Q) = 0 := by rw [hxdef, eval_poleZ_pderiv_top hMA]; exact hA0'
  have hB0 : eval (poleZ x) (killVarBT top4V Q) = 0 := by rw [hxdef, eval_poleZ_killVar hMA]; exact hB0'
  have hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
    rw [hxdef, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (by decide),
      ← hDAb, ← hDBb, hfdef]; field_simp [hDA]
  have hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)) :=
    fun r ↦ poleGradE_lagW3_eq_neg_f hMA hΔ hW0R hT hgen x₃ hDA r
  have hreg : AWeight3Reg a :=
    aWeight3Reg_of_two_nz ⟨0, 1, by decide, (ha_all 0).1, (ha_all 1).1⟩
      (fun h ↦ (ha_all 3).1 h.1) (fun h ↦ (ha_all 0).1 h.1)
  set b : Fin 4 → K := fun k ↦ (a k)⁻¹ with hbdef
  have hb0 : b 0 ≠ 0 := inv_ne_zero (ha_all 0).1
  have hb1 : b 1 ≠ 0 := inv_ne_zero (ha_all 1).1
  have hb2 : b 2 ≠ 0 := inv_ne_zero (ha_all 2).1
  have hb3 : b 3 ≠ 0 := inv_ne_zero (ha_all 3).1
  have ha0 : a 0 = (b 0)⁻¹ := by simp [b]
  have ha1 : a 1 = (b 1)⁻¹ := by simp [b]
  have ha2 : a 2 = (b 2)⁻¹ := by simp [b]
  have ha3 : a 3 = (b 3)⁻¹ := by simp [b]
  have hpc_bot : ∀ z : K, poleCoef Q x z bot4V = (z - f) * alp := fun z ↦ poleCoef_bot_eq hEb
  have hpc_w2 : ∀ (z : K) (k m : Fin 4), k ≠ m →
      poleCoef Q x z (pairV k m) = (γ + (z - f) * γ₂) * b k * b m := by
    intro z k m hkm
    have ⟨hG, hD⟩ := hγeq k m hkm
    have hak : a k ≠ 0 := (ha_all k).1; have ham : a m ≠ 0 := (ha_all m).1
    unfold poleCoef
    have hmul : a k * a m * (eval (poleZ x) (pderiv (pairV k m) (killVarBT top4V Q)) +
        z * eval (poleZ x) (pderiv (pairV k m) (pderiv top4V Q))) = γ + (z - f) * γ₂ := by
      dsimp only [a]; linear_combination hG + (z - f) * hD
    dsimp only [b]; field_simp [hak, ham]; linear_combination hmul
  have hpc_w3 : ∀ (z : K) (r : Fin 4), poleCoef Q x z (lagW3 r) = (z - f) * a r := by
    intro z r; unfold poleCoef; rw [hE3 r]; ring
  have hG2_ne : eval (poleZ x) (pderiv (pairV 0 1) (killVarBT top4V Q)) +
      f * eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q)) ≠ 0 := by
    intro h0; have h := (hγeq 0 1 (by decide)).1; rw [h0, mul_zero] at h; exact hγne h.symm
  have hg_act : DAb * layeredGradB Q x₀ x₁ x₂ x₃ (pairV 0 1) -
      DBb * layeredGradA Q x₀ x₁ x₂ x₃ (pairV 0 1) ≠ 0 := by
    have hrel : DAb * (eval (poleZ x) (pderiv (pairV 0 1) (killVarBT top4V Q)) +
        f * eval (poleZ x) (pderiv (pairV 0 1) (pderiv top4V Q))) =
        DAb * layeredGradB Q x₀ x₁ x₂ x₃ (pairV 0 1) -
          DBb * layeredGradA Q x₀ x₁ x₂ x₃ (pairV 0 1) := by
      rw [hxdef, eval_poleZ_layeredGradB hMA _ _ _ _ _ (by decide), eval_poleZ_layeredGradA, hfdef]
      field_simp [hDA]; ring
    rw [← hrel]; exact mul_ne_zero hDA hG2_ne
  let qA : Polynomial K := aeval ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegA Q)
  let qα : Polynomial K := aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (allDegAlpha Q)
  have hqA_eval : ∀ z : K, qA.eval z = eval ![x₁, x₂, x₃, z] (allDegA Q) := eval_aeval_4_c (allDegA Q) x₁ x₂ x₃
  have hqα_eval : ∀ z : K, qα.eval z = eval ![x₂, x₃, z] (allDegAlpha Q) := eval_aeval_3_c (allDegAlpha Q) x₂ x₃
  obtain ⟨ζ₀, hζ₀A, hζ₀α⟩ := hgoodζ
  have hqA0 : qA ≠ 0 := fun h ↦ hζ₀A (by rw [← hqA_eval, h, Polynomial.eval_zero])
  have hqα0 : qα ≠ 0 := fun h ↦ hζ₀α (by rw [← hqα_eval, h, Polynomial.eval_zero])
  set bad : Finset K := insert f (insert (f - γ / γ₂) (qA.roots.toFinset ∪ qα.roots.toFinset))
  refine ⟨bad, fun ζ hζ ↦ ?_⟩
  have hζf : ζ ≠ f := fun h ↦ hζ (by rw [h]; exact Finset.mem_insert_self _ _)
  have hγt : γ + (ζ - f) * γ₂ ≠ 0 := by
    intro h0
    by_cases hγ2 : γ₂ = 0
    · rw [hγ2, mul_zero, add_zero] at h0; exact hγne h0
    · apply hζ
      refine Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl ?_))
      field_simp [hγ2]; linear_combination h0
  have hAζ : eval ![x₁, x₂, x₃, ζ] (allDegA Q) ≠ 0 := fun h0 ↦
    hζ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqA0).mpr (by change qA.eval ζ = 0; rw [hqA_eval]; exact h0))))))
  have hαζ : eval ![x₂, x₃, ζ] (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hζ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqα0).mpr (by change qα.eval ζ = 0; rw [hqα_eval]; exact h0))))))
  have hx123 : ![x 1, x 2, x 3, ζ] = ![x₁, x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
  have hx23 : ![x 2, x 3, ζ] = ![x₂, x₃, ζ] := by funext i; fin_cases i <;> rfl
  have hAζ' : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0 := by rw [hx123]; exact hAζ
  have hαζ' : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0 := by rw [hx23]; exact hαζ
  set t : K := ζ - f
  set gT : K := γ + γ₂ * t
  have hgT : gT ≠ 0 := fun h ↦ hγt (by dsimp only [gT, t] at h; linear_combination h)
  have htri : b 1 + 2 * b 2 ≠ 0 ∨ 2 * b 0 + b 1 ≠ 0 ∨ b 0 * b 1 + b 0 * b 2 + b 1 * b 2 ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨h1, h2, h3⟩ := hall
    have h02 : b 0 = b 2 := by
      have : (2 : K) * (b 0 - b 2) = 0 := by linear_combination h2 - h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
    have hb1e : b 1 = -2 * b 0 := by linear_combination h2
    have hsq : (-3 : K) * b 0 ^ 2 = 0 := by rw [← h02, hb1e] at h3; linear_combination h3
    exact pow_ne_zero 2 hb0 ((mul_eq_zero.mp hsq).resolve_left (by norm_num))
  refine ⟨pairV 0 1, by decide, hg_act, ?_⟩
  rw [← hx123]
  rcases htri with hd1 | hd2 | hd3
  · -- Case (1, 3): `b 1 + 2 * b 2 ≠ 0`, j = 1, l = 3, S₀ = {0, 1, 2}
    obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 1) (l := 3) (by decide) {f, ζ}
    have hsf : s ≠ f := fun h ↦ hs_not (by rw [h]; simp)
    have hsζ : s ≠ ζ := fun h ↦ hs_not (by rw [h]; simp)
    set u : K := s - f
    set du : K := u - t
    have hdu : du ≠ 0 := by dsimp only [du, u, t]; intro h; apply hsζ; linear_combination h
    have hζvec_ne : ∀ m : Fin 5, Function.update (fun _ : Fin 5 ↦ ζ) 1 s m ≠ f := by
      intro m; fin_cases m <;> simp [Function.update, hsf, hζf]
    obtain ⟨η, hN, hlim⟩ := exists_eta_of_aWeight3Reg (Function.update (fun _ ↦ ζ) 1 s) hζvec_ne
      halp hEb hE3 hreg (pairV 0 1) (by decide) hG2_ne
    set D13 : K := b 1 + 2 * b 2
    have hD13 : D13 ≠ 0 := hd1
    let S : Fin 5 → Vertex 5 := ![v5Of [], v5Of [0, 2], v5Of [0, 4], v5Of [2, 4], v5Of [0, 2, 4]]
    let c : Fin 5 → K := ![
      -b 1 * t * (γ + γ₂ * u) / (alp * b 3 * γ * D13 * du),
      t * (b 1 * γ * u + b 1 * γ₂ * u * t + 2 * b 2 * γ * u - 2 * b 2 * γ * t) /
        (b 0 * b 2 * b 3 * γ * D13 * gT * du),
      b 1 * t ^ 2 * (γ + γ₂ * u) / (b 0 * b 3 ^ 2 * γ * D13 * gT * du),
      t ^ 2 * (γ + γ₂ * u) / (b 3 ^ 2 * γ * D13 * gT * du),
      -b 1 * t * (b 1 + b 2) * (γ + γ₂ * u) / (b 3 * γ * D13 * du)]
    refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
      (pairV 0 1) (by decide) 1 3 (by decide) η hN hlim hAl S c
      (by intro i hi; fin_cases i <;>
        simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;>
        first | exact absurd hi (by decide) | decide) ?_
    intro m; rw [Fin.sum_univ_five]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with
      rfl | rfl | rfl | rfl | rfl
    · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 1 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 _ (by decide),
        hpc_bot, hpc_w2 _ 1 3 (by decide)]
      field_simp [halp, hb0, hb1, hb2, hb3, hD13, hγne, hgT, hdu]; dsimp only [gT, du, D13, t, u]; ring
    · simp only [S, c, Function.update_self,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x s 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 1 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 1 (v5Of [0, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x s 1 _ (by decide),
        hpc_bot, hpc_w2 _ 0 1 (by decide), hpc_w2 _ 0 3 (by decide), hpc_w2 _ 1 3 (by decide),
        hpc_w3, ha2]
      field_simp [halp, hb0, hb1, hb2, hb3, hD13, hγne, hgT, hdu]; dsimp only [gT, du, D13, t, u]; ring
    · simp only [S, c, Function.update_of_ne (show (2 : Fin 5) ≠ 1 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 2 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 2 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [0, 2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 _ (by decide),
        hpc_bot, hpc_w2 _ 0 3 (by decide)]
      field_simp [halp, hb0, hb1, hb2, hb3, hD13, hγne, hgT, hdu]; dsimp only [gT, du, D13, t, u]; ring
    · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 1 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 2, 4]) (lagW3 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2 _ 0 2 (by decide), hpc_w2 _ 0 3 (by decide), hpc_w2 _ 2 3 (by decide),
        hpc_w3, hpc_w3, ha1, ha3]
      field_simp [halp, hb0, hb1, hb2, hb3, hD13, hγne, hgT, hdu]; dsimp only [gT, du, D13, t, u]; ring
    · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 1 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [0, 2, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2 _ 0 2 (by decide), hpc_w3, ha3]
      field_simp [halp, hb0, hb1, hb2, hb3, hD13, hγne, hgT, hdu]; dsimp only [gT, du, D13, t, u]; ring
  · -- Case (2, 4): `2 * b 0 + b 1 ≠ 0`, j = 2, l = 4, S₀ = {0, 1, 2}
    obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 2) (l := 4) (by decide) {f, ζ}
    have hsf : s ≠ f := fun h ↦ hs_not (by rw [h]; simp)
    have hsζ : s ≠ ζ := fun h ↦ hs_not (by rw [h]; simp)
    set u : K := s - f
    set du : K := u - t
    have hdu : du ≠ 0 := by dsimp only [du, u, t]; intro h; apply hsζ; linear_combination h
    have hζvec_ne : ∀ m : Fin 5, Function.update (fun _ : Fin 5 ↦ ζ) 2 s m ≠ f := by
      intro m; fin_cases m <;> simp [Function.update, hsf, hζf]
    obtain ⟨η, hN, hlim⟩ := exists_eta_of_aWeight3Reg (Function.update (fun _ ↦ ζ) 2 s) hζvec_ne
      halp hEb hE3 hreg (pairV 0 1) (by decide) hG2_ne
    set D24 : K := 2 * b 0 + b 1
    have hD24 : D24 ≠ 0 := hd2
    let S : Fin 5 → Vertex 5 := ![v5Of [], v5Of [0, 1], v5Of [0, 3], v5Of [1, 3], v5Of [0, 1, 3]]
    let c : Fin 5 → K := ![
      -b 0 * t * (γ + γ₂ * u) / (alp * b 3 * γ * D24 * du),
      t * (2 * b 0 * γ * u - b 0 * γ * t + b 0 * γ₂ * u * t + b 1 * γ * u - b 1 * γ * t) /
        (b 0 * b 1 * b 3 * γ * D24 * gT * du),
      t ^ 2 * (γ + γ₂ * u) / (b 2 * b 3 * γ * D24 * gT * du),
      t ^ 2 * (γ + γ₂ * u) / (b 2 * b 3 * γ * D24 * gT * du),
      -t * (b 0 + b 1) * (γ + γ₂ * u) / (γ * D24 * du)]
    refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
      (pairV 0 1) (by decide) 2 4 (by decide) η hN hlim hAl S c
      (by intro i hi; fin_cases i <;>
        simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;>
        first | exact absurd hi (by decide) | decide) ?_
    intro m; rw [Fin.sum_univ_five]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with
      rfl | rfl | rfl | rfl | rfl
    · simp only [S, c, Function.update_of_ne (show (0 : Fin 5) ≠ 2 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 (v5Of [0, 1, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 0 _ (by decide),
        hpc_bot, hpc_w2 _ 0 2 (by decide)]
      field_simp [halp, hb0, hb1, hb2, hb3, hD24, hγne, hgT, hdu]; dsimp only [gT, du, D24, t, u]; ring
    · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 2 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [0, 1, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 _ (by decide),
        hpc_bot, hpc_w2 _ 0 2 (by decide)]
      field_simp [halp, hb0, hb1, hb2, hb3, hD24, hγne, hgT, hdu]; dsimp only [gT, du, D24, t, u]; ring
    · simp only [S, c, Function.update_self,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x s 2 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 2 (v5Of [0, 1, 3]) (lagW3 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x s 2 _ (by decide),
        hpc_bot, hpc_w2 _ 0 1 (by decide), hpc_w2 _ 0 2 (by decide), hpc_w2 _ 1 2 (by decide),
        hpc_w3, ha3]
      field_simp [halp, hb0, hb1, hb2, hb3, hD24, hγne, hgT, hdu]; dsimp only [gT, du, D24, t, u]; ring
    · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 2 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [1, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 3 (v5Of [0, 1, 3]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2 _ 0 1 (by decide), hpc_w3, ha3]
      field_simp [halp, hb0, hb1, hb2, hb3, hD24, hγne, hgT, hdu]; dsimp only [gT, du, D24, t, u]; ring
    · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 2 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 1]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 (v5Of [0, 1, 3]) (lagW3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2 _ 0 1 (by decide), hpc_w2 _ 0 3 (by decide), hpc_w2 _ 1 3 (by decide),
        hpc_w3, hpc_w3, ha2, ha3]
      field_simp [halp, hb0, hb1, hb2, hb3, hD24, hγne, hgT, hdu]; dsimp only [gT, du, D24, t, u]; ring
  · -- Case (0, 3): `b 0 * b 1 + b 0 * b 2 + b 1 * b 2 ≠ 0`, j = 0, l = 3, S₀ = {0, 1, 2}
    obtain ⟨s, hs_not, hAl⟩ := exists_s_tSlope_ne_zero hMA x ζ hAζ' (j := 0) (l := 3) (by decide) {f, ζ}
    have hsf : s ≠ f := fun h ↦ hs_not (by rw [h]; simp)
    have hsζ : s ≠ ζ := fun h ↦ hs_not (by rw [h]; simp)
    set u : K := s - f
    set du : K := u - t
    have hdu : du ≠ 0 := by dsimp only [du, u, t]; intro h; apply hsζ; linear_combination h
    have hζvec_ne : ∀ m : Fin 5, Function.update (fun _ : Fin 5 ↦ ζ) 0 s m ≠ f := by
      intro m; fin_cases m <;> simp [Function.update, hsf, hζf]
    obtain ⟨η, hN, hlim⟩ := exists_eta_of_aWeight3Reg (Function.update (fun _ ↦ ζ) 0 s) hζvec_ne
      halp hEb hE3 hreg (pairV 0 1) (by decide) hG2_ne
    set D03 : K := b 0 * b 1 + b 0 * b 2 + b 1 * b 2
    have hD03 : D03 ≠ 0 := hd3
    let S : Fin 5 → Vertex 5 := ![v5Of [], v5Of [1, 2], v5Of [1, 4], v5Of [2, 4], v5Of [1, 2, 4]]
    let c : Fin 5 → K := ![
      -b 0 * b 1 * t * (γ + γ₂ * u) / (alp * b 3 * γ * du * D03),
      t * (b 0 * b 1 * γ * u + b 0 * b 1 * γ₂ * u * t + b 0 * b 2 * γ * u - b 0 * b 2 * γ * t +
        b 1 * b 2 * γ * u - b 1 * b 2 * γ * t) /
        (b 1 * b 2 * b 3 * γ * gT * du * D03),
      b 0 * t ^ 2 * (γ + γ₂ * u) / (b 3 ^ 2 * γ * gT * du * D03),
      b 0 * t ^ 2 * (γ + γ₂ * u) / (b 3 ^ 2 * γ * gT * du * D03),
      -b 0 ^ 2 * t * (b 1 + b 2) * (γ + γ₂ * u) / (b 3 * γ * du * D03)]
    refine eval_pG2Poly_eq_zero_of_update_linComb hMA hcross hΔ hT x hA0 hB0 ζ s hαζ'
      (pairV 0 1) (by decide) 0 3 (by decide) η hN hlim hAl S c
      (by intro i hi; fin_cases i <;>
        simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi ⊢ <;>
        first | exact absurd hi (by decide) | decide) ?_
    intro m; rw [Fin.sum_univ_five]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by fin_cases m <;> simp) with
      rfl | rfl | rfl | rfl | rfl
    · simp only [S, c, Function.update_self,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x s 0 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [1, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [1, 4]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x s 0 (v5Of [1, 2, 4]) (lagW3 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x s 0 _ (by decide),
        hpc_bot, hpc_w2 _ 0 1 (by decide), hpc_w2 _ 0 3 (by decide), hpc_w2 _ 1 3 (by decide),
        hpc_w3, ha2]
      field_simp [halp, hb0, hb1, hb2, hb3, hD03, hγne, hgT, hdu]; dsimp only [gT, du, D03, t, u]; ring
    · simp only [S, c, Function.update_of_ne (show (1 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 1 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 1 (v5Of [2, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 (v5Of [1, 2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 1 _ (by decide),
        hpc_bot, hpc_w2 _ 1 3 (by decide)]
      field_simp [halp, hb0, hb1, hb2, hb3, hD03, hγne, hgT, hdu]; dsimp only [gT, du, D03, t, u]; ring
    · simp only [S, c, Function.update_of_ne (show (2 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 2 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 2 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 (v5Of [1, 2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 2 _ (by decide),
        hpc_bot, hpc_w2 _ 1 3 (by decide)]
      field_simp [halp, hb0, hb1, hb2, hb3, hD03, hγne, hgT, hdu]; dsimp only [gT, du, D03, t, u]; ring
    · simp only [S, c, Function.update_of_ne (show (3 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 3 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [1, 4]) (pairV 1 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [2, 4]) (pairV 2 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 (v5Of [1, 2, 4]) (lagW3 0) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 3 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2 _ 1 2 (by decide), hpc_w2 _ 1 3 (by decide), hpc_w2 _ 2 3 (by decide),
        hpc_w3, hpc_w3, ha0, ha3]
      field_simp [halp, hb0, hb1, hb2, hb3, hD03, hγne, hgT, hdu]; dsimp only [gT, du, D03, t, u]; ring
    · simp only [S, c, Function.update_of_ne (show (4 : Fin 5) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [poleCoefV5_eq_of_false Q x ζ 4 (v5Of []) bot4V (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 (v5Of [1, 2]) (pairV 1 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [1, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [2, 4]) (by decide),
        poleCoefV5_eq_zero_of_true Q x ζ 4 (v5Of [1, 2, 4]) (by decide),
        poleCoefV5_eq_of_false Q x ζ 4 _ (lagW3 3) (by decide) (by decide) (by decide),
        hpc_bot, hpc_w2 _ 1 2 (by decide), hpc_w3, ha3]
      field_simp [halp, hb0, hb1, hb2, hb3, hD03, hγne, hgT, hdu]; dsimp only [gT, du, D03, t, u]; ring

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
