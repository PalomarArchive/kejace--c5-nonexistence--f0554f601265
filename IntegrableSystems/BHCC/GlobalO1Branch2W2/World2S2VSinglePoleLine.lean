module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VPairs
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorRev
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VOffMain

/-!
# World II, S2, case (T): uniform `s = 0` single-pole-line exclusion (`World2S2VSinglePoleLine`)

Discharges **3,876 / 4,032 (96.13%)** of all single-pole-line `(g₂, D_{Bit(n)})` support patterns
uniformly across **all four** directions `n ∈ Fin 4` (both boundary `n ∈ {0, 3}` and interior
`n ∈ {1, 2}`), directly at the pure layered pole point `s = 0`, using only `World2S2VPairs`:

1. **Case 1 (`PoleLineBitZero Q n`):** Every weight-2 `g`-entry and every weight-2/3 `∇A`-entry
   containing direction `n` vanishes on the generic pole family. Together with `TopPropAt`
   (`poleGradE = 0`) and `weight1_fact_of_rev`, lower faces `a := n.castSucc` and `b := n.succ`
   have identical `poleN` and `poleM` for every direction `η`, so setting `ζ_a = ζ_b` lets the
   rank-4 Branch-1 miracle (`exists_solve_faces_branch1_miracle_n`) solve the `5 × 5` system in
   the low block alone, while upper face `a` still varies over all 4 independent weight-3 limits
   `y : Fin 4 → K` (`upLim_insertNth_self`). Proves `W₁ = 0` and `topAt c Q = 0`, hence `False`.
2. **Case 2 (`¬ PoleLineBitZero Q n`, not star-collapsed onto any `k ≠ n`):** Taking `ζ_a ≠ ζ_b`
   keeps upper face `a` completely independent of `ζ_a` while unlocking pair/triple columns
   `S = Fin.insertNth a false v`, `Fin.insertNth b false v` connecting `{a, b}` to all three
   remaining faces `{faceOf n k | k ≠ n}` (`K_{2,3}` connected graph). Wires
   `World2S2VPairs.homogPart_upLim_eq_zero_of_pairs` directly into `W₁ = 0` and `topAt c Q = 0`,
   hence `False`.
3. **Strictly narrower residual `HypWorldIIS2FifthTopPoleLineStar`:** reduces
   `HypWorldIIS2FifthTopPoleLineNarrow` to either two simultaneous weight-1 pole lines (`n₁ ≠ n₂`)
   or a single star-collapsed pole line (`PoleLineStarCollapsed Q n k`: 7 global vanishing
   identities on `GenericPoleTriple` with `¬ PoleLineBitZero Q n`), plus `S2ZClosureBlocked Q`.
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
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-! ### 1. Uniform `n : Fin 4` low-block and extra-coordinate linear algebra -/

/-- **Uniform `n : Fin 4` Branch-1 rank-4 miracle:** when `δ n = 0`, `α ≠ 0`, `δ k ≠ 0` (`k ≠ n`),
every `T : Fin 5 → K` with `T n.castSucc = T n.succ` is attained by `α r₀ + ∑ δ_k r(m.succAbove k)`. -/
theorem exists_solve_faces_branch1_miracle_n (n : Fin 4) (α : K) (δ : Fin 4 → K)
    (hα : α ≠ 0) (hδn : δ n = 0) (hδne : ∀ k : Fin 4, k ≠ n → δ k ≠ 0)
    (T : Fin 5 → K) (hTab : T n.castSucc = T n.succ) :
    ∃ (r₀ : K) (r : Fin 5 → K),
      ∀ m : Fin 5, α * r₀ + ∑ k : Fin 4, δ k * r (m.succAbove k) = T m := by
  fin_cases n
  · change δ 0 = 0 at hδn; change T 0 = T 1 at hTab
    have h1 : δ 1 ≠ 0 := hδne 1 (by decide)
    have h2 : δ 2 ≠ 0 := hδne 2 (by decide)
    have h3 : δ 3 ≠ 0 := hδne 3 (by decide)
    set d1 := (T 1 - T 2) / δ 1
    set d2 := (T 2 - T 3) / δ 2
    set d3 := (T 3 - T 4) / δ 3
    let r : Fin 5 → K := ![0, 0, d1, d1 + d2, d1 + d2 + d3]
    refine ⟨(T 0 - (δ 1 * d1 + δ 2 * (d1 + d2) + δ 3 * (d1 + d2 + d3))) / α, r, fun m ↦ ?_⟩
    fin_cases m <;> simp only [r, Fin.sum_univ_four, Fin.succAbove, hδn, d1, d2, d3] <;>
      norm_num <;> simp only [hTab] <;> field_simp [hα, h1, h2, h3] <;> ring
  · change δ 1 = 0 at hδn; change T 1 = T 2 at hTab
    have h0 : δ 0 ≠ 0 := hδne 0 (by decide)
    have h2 : δ 2 ≠ 0 := hδne 2 (by decide)
    have h3 : δ 3 ≠ 0 := hδne 3 (by decide)
    set d0 := (T 0 - T 1) / δ 0
    set d2 := (T 2 - T 3) / δ 2
    set d3 := (T 3 - T 4) / δ 3
    let r : Fin 5 → K := ![0, d0, 0, d2, d2 + d3]
    refine ⟨(T 0 - (δ 0 * d0 + δ 2 * d2 + δ 3 * (d2 + d3))) / α, r, fun m ↦ ?_⟩
    fin_cases m <;> simp only [r, Fin.sum_univ_four, Fin.succAbove, hδn, d0, d2, d3] <;>
      norm_num <;> simp only [hTab] <;> field_simp [hα, h0, h2, h3] <;> ring
  · change δ 2 = 0 at hδn; change T 2 = T 3 at hTab
    have h0 : δ 0 ≠ 0 := hδne 0 (by decide)
    have h1 : δ 1 ≠ 0 := hδne 1 (by decide)
    have h3 : δ 3 ≠ 0 := hδne 3 (by decide)
    set d0 := (T 0 - T 1) / δ 0
    set d1 := (T 1 - T 2) / δ 1
    set d3 := (T 3 - T 4) / δ 3
    let r : Fin 5 → K := ![0, d0, d0 + d1, 0, d3]
    refine ⟨(T 0 - (δ 0 * d0 + δ 1 * (d0 + d1) + δ 3 * d3)) / α, r, fun m ↦ ?_⟩
    fin_cases m <;> simp only [r, Fin.sum_univ_four, Fin.succAbove, hδn, d0, d1, d3] <;>
      norm_num <;> simp only [hTab] <;> field_simp [hα, h0, h1, h3] <;> ring
  · change δ 3 = 0 at hδn; change T 3 = T 4 at hTab
    have h0 : δ 0 ≠ 0 := hδne 0 (by decide)
    have h1 : δ 1 ≠ 0 := hδne 1 (by decide)
    have h2 : δ 2 ≠ 0 := hδne 2 (by decide)
    set d0 := (T 0 - T 1) / δ 0
    set d1 := (T 1 - T 2) / δ 1
    set d2 := (T 2 - T 3) / δ 2
    let r : Fin 5 → K := ![0, d0, d0 + d1, d0 + d1 + d2, 0]
    refine ⟨(T 0 - (δ 0 * d0 + δ 1 * (d0 + d1) + δ 2 * (d0 + d1 + d2))) / α, r, fun m ↦ ?_⟩
    fin_cases m <;> simp only [r, Fin.sum_univ_four, Fin.succAbove, hδn, d0, d1, d2] <;>
      norm_num <;> simp only [hTab] <;> field_simp [hα, h0, h1, h2] <;> ring

/-- **Uniform `n : Fin 4` `5 × 5` solvability with one extra column `w`:** whenever
`w n.succ - w n.castSucc ≠ 0`, every `T : Fin 5 → K` is attained. -/
theorem exists_solve_faces_poleLine_n_with_extra (n : Fin 4) (α : K) (δ : Fin 4 → K)
    (w : Fin 5 → K) (hα : α ≠ 0) (hδn : δ n = 0) (hδne : ∀ k : Fin 4, k ≠ n → δ k ≠ 0)
    (hw : w n.succ - w n.castSucc ≠ 0) (T : Fin 5 → K) :
    ∃ (r₀ p : K) (r : Fin 5 → K),
      ∀ m : Fin 5, α * r₀ + (∑ k : Fin 4, δ k * r (m.succAbove k)) + w m * p = T m := by
  set p := (T n.succ - T n.castSucc) / (w n.succ - w n.castSucc)
  set T' : Fin 5 → K := fun m ↦ T m - w m * p
  have hTab : T' n.castSucc = T' n.succ := by
    dsimp only [T', p]
    field_simp [hw]
    ring
  obtain ⟨r₀, r, hr⟩ := exists_solve_faces_branch1_miracle_n n α δ hα hδn hδne T' hTab
  exact ⟨r₀, p, r, fun m ↦ by linear_combination hr m⟩

/-- Constraint-form coefficient of `v : Vertex 4` at `(poleZ x, ζ)`. -/
def poleCoef (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ : K) (v : Vertex 4) : K :=
  eval (poleZ x) (pderiv v (killVarBT top4V Q)) + ζ * eval (poleZ x) (pderiv v (pderiv top4V Q))

/-- Constraint-form coefficient of the 5-cube vertex `S` on lower face `m` at `(poleZ x, ζ)`. -/
def poleCoefV5 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ : K) (m : Fin 5)
    (S : Vertex 5) : K :=
  if S m = false ∧ Cube.weight S < 4 then poleCoef Q x ζ (Fin.removeNth m S) else 0

private theorem insertNth_false_eq_iff_sp : ∀ (m : Fin 5) (v : Vertex 4) (S : Vertex 5),
    v ≠ top4V →
    ((Fin.insertNth m false v : Vertex 5) = S ↔
      S m = false ∧ Cube.weight S < 4 ∧ v = Fin.removeNth m S) := by decide

theorem poleCons_lowPlusDir (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ : K)
    (r₀ : K) (r : Fin 5 → K) (S : Vertex 5) (p : K) (m : Fin 5) :
    poleM Q x (lowPlusDir r₀ r S p) m + ζ * poleN Q x (lowPlusDir r₀ r S p) m =
      poleCoef Q x ζ bot4V * r₀ +
        (∑ k : Fin 4, poleCoef Q x ζ (singV k) * r (m.succAbove k)) +
        poleCoefV5 Q x ζ m S * p := by
  classical
  have hlin : lowPlusDir r₀ r S p = fun V ↦ lowDir r₀ r V + 1 * (if V = S then p else 0) := by
    funext V; simp [lowPlusDir]
  rw [hlin, poleM_lin, poleN_lin]
  simp only [one_mul]
  have hdelta : poleM Q x (fun V ↦ if V = S then p else 0) m +
      ζ * poleN Q x (fun V ↦ if V = S then p else 0) m = poleCoefV5 Q x ζ m S * p := by
    unfold poleM poleN
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ v : Vertex 4,
        eval (poleZ x) (pderiv v (killVarBT top4V Q)) * lowEta (fun V ↦ if V = S then p else 0) m v +
          ζ * (eval (poleZ x) (pderiv v (pderiv top4V Q)) *
            lowEta (fun V ↦ if V = S then p else 0) m v) =
        if S m = false ∧ Cube.weight S < 4 ∧ v = Fin.removeNth m S then
          poleCoef Q x ζ v * p else 0 := by
      intro v
      unfold lowEta
      by_cases hvt : v = top4V
      · subst hvt
        have htop_not : ¬ (S m = false ∧ Cube.weight S < 4 ∧ (top4V : Vertex 4) = Fin.removeNth m S) := by
          intro ⟨_, hlt, heq⟩
          have hwt : Cube.weight (Fin.removeNth m S) = 4 := by rw [← heq]; decide
          have hle : Cube.weight (Fin.removeNth m S) ≤ Cube.weight S :=
            (by decide : ∀ (m : Fin 5) (S : Vertex 5), Cube.weight (Fin.removeNth m S) ≤ Cube.weight S) m S
          omega
        simp [htop_not]
      · simp only [hvt, ite_false]
        by_cases hcond : S m = false ∧ Cube.weight S < 4 ∧ v = Fin.removeNth m S
        · have heq : (Fin.insertNth m false v : Vertex 5) = S := (insertNth_false_eq_iff_sp m v S hvt).mpr hcond
          rw [ite_eq_left heq, ite_eq_left hcond]; unfold poleCoef; ring
        · have hne : (Fin.insertNth m false v : Vertex 5) ≠ S := fun h ↦ hcond ((insertNth_false_eq_iff_sp m v S hvt).mp h)
          rw [ite_eq_right hne, ite_eq_right hcond]; ring
    simp_rw [hterm]
    unfold poleCoefV5
    by_cases hS : S m = false ∧ Cube.weight S < 4
    · rw [ite_eq_left hS]
      rw [Finset.sum_eq_single (Fin.removeNth m S)]
      · simp [hS]
      · intro v _ hv; simp [hv]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hS, zero_mul]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hnot : ¬ (S m = false ∧ Cube.weight S < 4 ∧ v = Fin.removeNth m S) :=
        fun ⟨h1, h2, _⟩ ↦ hS ⟨h1, h2⟩
      rw [ite_eq_right hnot]
  rw [poleM_lowDir, poleN_lowDir]
  have hsum : (∑ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) * r (m.succAbove k)) +
      ζ * (∑ k : Fin 4, eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) * r (m.succAbove k)) =
      ∑ k : Fin 4, poleCoef Q x ζ (singV k) * r (m.succAbove k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold poleCoef; ring
  linear_combination hdelta + hsum + (by unfold poleCoef; ring :
    eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) * r₀ +
      ζ * (eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) * r₀) - poleCoef Q x ζ bot4V * r₀ = 0)

theorem poleCoef_bot_eq {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f ζ : K}
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q))) :
    poleCoef Q x ζ bot4V = (ζ - f) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
  unfold poleCoef; rw [hEb]; ring

theorem poleCoef_sing_eq {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f ζ : K} {k : Fin 4}
    (hE1 : eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q))) :
    poleCoef Q x ζ (singV k) = (ζ - f) * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) := by
  unfold poleCoef; rw [hE1]; ring

/-- Per-pair Branch-1 solver: returns `ρ = lowDir r₀ r` (`ρ S = 0` for all `2 ≤ weight S`). -/
theorem exists_branch1Dir_poleLine_n (n : Fin 4) (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (f : K) (ζ : Fin 5 → K)
    (hζf : ∀ m : Fin 5, ζ m ≠ f) (hζab : ζ n.castSucc = ζ n.succ)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hδn : eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) = 0)
    (hδne : ∀ k : Fin 4, k ≠ n → eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)))
    (Δ : Vertex 5 → K)
    (hNab : poleN Q x Δ n.castSucc = poleN Q x Δ n.succ)
    (hMab : poleM Q x Δ n.castSucc = poleM Q x Δ n.succ) :
    ∃ ρ : Vertex 5 → K,
      (∀ S : Vertex 5, 2 ≤ Cube.weight S → ρ S = 0) ∧
      ∀ m : Fin 5, poleM Q x ρ m + ζ m * poleN Q x ρ m =
        poleM Q x Δ m + ζ m * poleN Q x Δ m := by
  set T : Fin 5 → K := fun m ↦ (poleM Q x Δ m + ζ m * poleN Q x Δ m) / (ζ m - f)
  have hTab : T n.castSucc = T n.succ := by
    dsimp only [T]; rw [hMab, hNab, hζab]
  obtain ⟨r₀, r, hr⟩ := exists_solve_faces_branch1_miracle_n n
    (eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (fun k ↦ eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)))
    hα hδn hδne T hTab
  refine ⟨lowDir r₀ r, fun S hS ↦ lowDir_of_two_le r₀ r S hS, fun m ↦ ?_⟩
  have hzf : ζ m - f ≠ 0 := sub_ne_zero.mpr (hζf m)
  have h1 := poleCons_lowPlusDir Q x (ζ m) r₀ r (fun _ ↦ false) 0 m
  have hlow_eq : lowPlusDir r₀ r (fun _ ↦ false) 0 = lowDir r₀ r := by
    funext V; simp [lowPlusDir]
  rw [hlow_eq, mul_zero, add_zero, poleCoef_bot_eq hEb] at h1
  simp_rw [poleCoef_sing_eq (hE1 _)] at h1
  rw [h1]
  have hm := hr m
  dsimp only [T] at hm
  have h2 : (ζ m - f) * (eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) * r₀ +
      ∑ k : Fin 4, eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) * r (m.succAbove k)) =
      poleM Q x Δ m + ζ m * poleN Q x Δ m := by
    rw [hm]; exact mul_div_cancel₀ _ hzf
  rw [← h2, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Per-pair solver using one extra 5-cube coordinate `S` invisible to faces `j, l`. -/
theorem exists_pairDir_poleLine_n (n : Fin 4) (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (f : K) (ζ : Fin 5 → K) (hζf : ∀ m : Fin 5, ζ m ≠ f)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hδn : eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) = 0)
    (hδne : ∀ k : Fin 4, k ≠ n → eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)))
    (j l : Fin 5) (S : Vertex 5) (hSj : S j = false) (hSl : S l = false)
    (hw : poleCoefV5 Q x (ζ n.succ) n.succ S / (ζ n.succ - f) -
      poleCoefV5 Q x (ζ n.castSucc) n.castSucc S / (ζ n.castSucc - f) ≠ 0)
    (Δ : Vertex 5 → K) :
    ∃ ρ : Vertex 5 → K,
      (∀ V : Vertex 5, 2 ≤ Cube.weight V → (V j = true ∨ V l = true) → ρ V = 0) ∧
      ∀ m : Fin 5, poleM Q x ρ m + ζ m * poleN Q x ρ m =
        poleM Q x Δ m + ζ m * poleN Q x Δ m := by
  set w : Fin 5 → K := fun m ↦ poleCoefV5 Q x (ζ m) m S / (ζ m - f)
  set T : Fin 5 → K := fun m ↦ (poleM Q x Δ m + ζ m * poleN Q x Δ m) / (ζ m - f)
  obtain ⟨r₀, p, r, hr⟩ := exists_solve_faces_poleLine_n_with_extra n
    (eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (fun k ↦ eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)))
    w hα hδn hδne hw T
  refine ⟨lowPlusDir r₀ r S p,
    fun V hV hseen ↦ lowPlusDir_zero_of_seen r₀ r S p j l hSj hSl V hV hseen, fun m ↦ ?_⟩
  have hzf : ζ m - f ≠ 0 := sub_ne_zero.mpr (hζf m)
  rw [poleCons_lowPlusDir, poleCoef_bot_eq hEb]
  simp_rw [poleCoef_sing_eq (hE1 _)]
  have hm := hr m
  dsimp only [w, T] at hm
  have h2 := congrArg ((ζ m - f) * ·) hm
  rw [mul_div_cancel₀ _ hzf, mul_add, mul_add, Finset.mul_sum,
    show (ζ m - f) * (poleCoefV5 Q x (ζ m) m S / (ζ m - f) * p) =
      poleCoefV5 Q x (ζ m) m S * p by field_simp [hzf]] at h2
  rw [← h2]
  congr 1
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### 2. Combinatorial `Fin.insertNth` lemmas and `K_{2,3}` connectivity -/

/-- The face index `≠ n.castSucc, n.succ` corresponding to `k ≠ n`. -/
def faceOf (n k : Fin 4) : Fin 5 := n.castSucc.succAbove k

theorem faceOf_eq_succ : ∀ (n k : Fin 4), k ≠ n → faceOf n k = n.succ.succAbove k := by decide

theorem succAbove_castSucc_self : ∀ n : Fin 4, n.castSucc.succAbove n = n.succ := by decide

theorem missCoord_insertNth_lagW3 : ∀ (a : Fin 5) (r : Fin 4),
    missCoord (Fin.insertNth a true (lagW3 r) : Vertex 5) = a.succAbove r := by decide

theorem insertNth_poleLine_false : ∀ (n : Fin 4) (v : Vertex 4), v n = false →
    (Fin.insertNth n.castSucc false v : Vertex 5) = Fin.insertNth n.succ false v := by decide

theorem insertNth_poleLine_true_a : ∀ (n : Fin 4) (v : Vertex 4), v n = true →
    (Fin.insertNth n.castSucc false v : Vertex 5) n.castSucc = false ∧
    (Fin.insertNth n.castSucc false v : Vertex 5) n.succ = true ∧
    Fin.removeNth n.castSucc (Fin.insertNth n.castSucc false v : Vertex 5) = v := by decide

theorem insertNth_poleLine_true_b : ∀ (n : Fin 4) (v : Vertex 4), v n = true →
    (Fin.insertNth n.succ false v : Vertex 5) n.castSucc = true ∧
    (Fin.insertNth n.succ false v : Vertex 5) n.succ = false ∧
    Fin.removeNth n.succ (Fin.insertNth n.succ false v : Vertex 5) = v := by decide

theorem insertNth_poleLine_faceOf_false : ∀ (n k : Fin 4) (v : Vertex 4), k ≠ n → v k = false →
    (Fin.insertNth n.castSucc false v : Vertex 5) (faceOf n k) = false ∧
    (Fin.insertNth n.succ false v : Vertex 5) (faceOf n k) = false := by decide

theorem insertNth_false_wt : ∀ (m : Fin 5) (v : Vertex 4),
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by decide

private theorem insertNth_apply_same_v5 : ∀ (m : Fin 5) (v : Vertex 4),
    (Fin.insertNth m false v : Vertex 5) m = false := by decide

private theorem removeNth_insertNth_v5 : ∀ (m : Fin 5) (v : Vertex 4),
    Fin.removeNth m (Fin.insertNth m false v : Vertex 5) = v := by decide

private theorem insertNth_removeNth_v5 : ∀ (m : Fin 5) (S : Vertex 5),
    S m = false → (Fin.insertNth m false (Fin.removeNth m S) : Vertex 5) = S := by decide

private theorem sum_low_sp {f : Vertex 4 → K}
    (hf : ∀ v : Vertex 4, v ≠ bot4V → (∀ k : Fin 4, v ≠ singV k) → f v = 0) :
    (∑ v : Vertex 4, f v) = f bot4V + ∑ k : Fin 4, f (singV k) := by
  have hsub : Finset.univ.filter (fun v : Vertex 4 ↦ v = bot4V ∨ ∃ k : Fin 4, v = singV k) =
      {bot4V, singV 0, singV 1, singV 2, singV 3} := by decide
  have hzero : ∀ v : Vertex 4, v ∉ ({bot4V, singV 0, singV 1, singV 2, singV 3} : Finset (Vertex 4)) → f v = 0 := by
    intro v hv
    refine hf v (fun hb ↦ hv (by simp [hb])) (fun k hk ↦ hv (by fin_cases k <;> simp [hk]))
  rw [← Finset.sum_subset (Finset.subset_univ ({bot4V, singV 0, singV 1, singV 2, singV 3} : Finset (Vertex 4)))
    (fun v _ hv ↦ hzero v hv)]
  have hcard : ({bot4V, singV 0, singV 1, singV 2, singV 3} : Finset (Vertex 4)).card = 5 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_four]
  ring

theorem exists_k_of_ne_ab (n : Fin 4) (j : Fin 5) (hja : j ≠ n.castSucc) (hjb : j ≠ n.succ) :
    ∃ k : Fin 4, k ≠ n ∧ faceOf n k = j := by
  revert n j hja hjb; decide

/-- `K_{2,3}` bipartite connectivity: if `a := n.castSucc` and `b := n.succ` are each adjacent to
all three `faceOf n k` (`k ≠ n`), then `Adj` is connected on `Fin 5`. -/
theorem poleLine_k23_conn (n : Fin 4) (Adj : Fin 5 → Fin 5 → Prop)
    (hsym : ∀ j l, Adj j l → Adj l j)
    (hedge : ∀ k : Fin 4, k ≠ n → Adj n.castSucc (faceOf n k) ∧ Adj n.succ (faceOf n k)) :
    ∀ j l : Fin 5, Relation.ReflTransGen Adj j l := by
  let k₀ : Fin 4 := if n = 0 then 1 else 0
  have hk₀ : k₀ ≠ n := (by decide : ∀ n : Fin 4, (if n = 0 then (1 : Fin 4) else 0) ≠ n) n
  have hba : Relation.ReflTransGen Adj n.succ n.castSucc :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hedge k₀ hk₀).2)
      (Relation.ReflTransGen.single (hsym _ _ (hedge k₀ hk₀).1))
  have hto_a : ∀ j : Fin 5, Relation.ReflTransGen Adj j n.castSucc := by
    intro j
    by_cases hja : j = n.castSucc
    · subst hja; exact Relation.ReflTransGen.refl
    · by_cases hjb : j = n.succ
      · subst hjb; exact hba
      · obtain ⟨k, hkn, rfl⟩ := exists_k_of_ne_ab n j hja hjb
        exact Relation.ReflTransGen.single (hsym _ _ (hedge k hkn).1)
  have hfrom_a : ∀ l : Fin 5, Relation.ReflTransGen Adj n.castSucc l := by
    intro l
    by_cases hla : l = n.castSucc
    · subst hla; exact Relation.ReflTransGen.refl
    · by_cases hlb : l = n.succ
      · subst hlb
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hedge k₀ hk₀).1)
          (Relation.ReflTransGen.single (hsym _ _ (hedge k₀ hk₀).2))
      · obtain ⟨k, hkn, rfl⟩ := exists_k_of_ne_ab n l hla hlb
        exact Relation.ReflTransGen.single (hedge k hkn).1
  intro j l
  exact Relation.ReflTransGen.trans (hto_a j) (hfrom_a l)

/-- Under `Bit(n) = 0` (`D = E = 0` on all weight-1,2,3 vertices with `v n = true`), `poleN` and
`poleM` agree on lower faces `n.castSucc` and `n.succ` for every `η : Vertex 5 → K`. -/
theorem poleNM_eq_ab_of_bitZero (n : Fin 4) (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (hδn : eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) = 0)
    (hE1n : eval (poleZ x) (pderiv (singV n) (killVarBT top4V Q)) = 0)
    (hBitD : ∀ v : Vertex 4, (Cube.weight v = 2 ∨ Cube.weight v = 3) → v n = true →
      eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0)
    (hBitE : ∀ v : Vertex 4, (Cube.weight v = 2 ∨ Cube.weight v = 3) → v n = true →
      eval (poleZ x) (pderiv v (killVarBT top4V Q)) = 0)
    (η : Vertex 5 → K) :
    poleN Q x η n.castSucc = poleN Q x η n.succ ∧
    poleM Q x η n.castSucc = poleM Q x η n.succ := by
  have hcommon : ∀ (F : MvPolynomial (Vertex 4) K),
      (∀ v : Vertex 4, v ≠ top4V → v n = true → eval (poleZ x) (pderiv v F) = 0) →
      (∑ v : Vertex 4, eval (poleZ x) (pderiv v F) * lowEta η n.castSucc v) =
      (∑ v : Vertex 4, eval (poleZ x) (pderiv v F) * lowEta η n.succ v) := by
    intro F hF
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvt : v = top4V
    · subst hvt; simp [lowEta]
    · by_cases hvn : v n = true
      · rw [hF v hvt hvn, zero_mul, zero_mul]
      · have hvnf : v n = false := by cases h : v n <;> simp_all
        simp only [lowEta, hvt, ite_false, insertNth_poleLine_false n v hvnf]
  have hwt_true : ∀ v : Vertex 4, v ≠ top4V → v n = true →
      v = singV n ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 :=
    (by decide : ∀ (n : Fin 4) (v : Vertex 4), v ≠ top4V → v n = true →
      v = singV n ∨ Cube.weight v = 2 ∨ Cube.weight v = 3) n
  constructor
  · exact hcommon (pderiv top4V Q) fun v hvt hvn ↦ by
      rcases hwt_true v hvt hvn with rfl | h2 | h3
      · exact hδn
      · exact hBitD v (Or.inl h2) hvn
      · exact hBitD v (Or.inr h3) hvn
  · exact hcommon (killVarBT top4V Q) fun v hvt hvn ↦ by
      rcases hwt_true v hvt hvn with rfl | h2 | h3
      · exact hE1n
      · exact hBitE v (Or.inl h2) hvn
      · exact hBitE v (Or.inr h3) hvn

/-! ### 3. `exists_eta` for Case 1 (Branch-1) and Case 2 (Pair-Graph) -/

/-- Branch-1 `exists_eta`: constructs `η` with `poleN ≠ 0` and `poleLim = ζ` whenever `ζ a = ζ b`
and `Bit(n) = 0`. -/
theorem exists_eta_poleLine_branch1 [Infinite K] (n : Fin 4) (Q : MvPolynomial (Vertex 4) K)
    (x : Fin 4 → K) (f : K) (ζ : Fin 5 → K)
    (hζf : ∀ m : Fin 5, ζ m ≠ f) (hζab : ζ n.castSucc = ζ n.succ)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hδn : eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) = 0)
    (hδne : ∀ k : Fin 4, k ≠ n → eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)))
    (hBitD : ∀ v : Vertex 4, (Cube.weight v = 2 ∨ Cube.weight v = 3) → v n = true →
      eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0)
    (hBitE : ∀ v : Vertex 4, (Cube.weight v = 2 ∨ Cube.weight v = 3) → v n = true →
      eval (poleZ x) (pderiv v (killVarBT top4V Q)) = 0)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (hg : poleCoef Q x f v₂ ≠ 0) :
    ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧ ∀ m : Fin 5, poleLim Q x η m = ζ m := by
  classical
  have hE1n : eval (poleZ x) (pderiv (singV n) (killVarBT top4V Q)) = 0 := by
    rw [hE1 n, hδn, mul_zero]
  set Gf : Fin 5 → MvPolynomial (Vertex 5) K := fun m ↦
    ∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then
      C (poleCoefV5 Q x f m S) * X S else 0
  have hGf_ne (m : Fin 5) : Gf m ≠ 0 := by
    set S₀ : Vertex 5 := Fin.insertNth m false v₂
    have hwt : 2 ≤ Cube.weight S₀ ∧ Cube.weight S₀ < 4 := by
      rw [insertNth_false_wt, hv₂]; omega
    have hS0m : S₀ m = false := insertNth_apply_same_v5 m v₂
    have hrem : Fin.removeNth m S₀ = v₂ := removeNth_insertNth_v5 m v₂
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single S₀ (1 : K))) h0
    rw [map_zero] at hev
    dsimp only [Gf] at hev
    rw [map_sum, Finset.sum_eq_single S₀] at hev
    · simp only [hwt, and_self, ite_true, map_mul, eval_C, eval_X, Pi.single_eq_same, mul_one,
        poleCoefV5, hS0m, hwt.2, hrem] at hev
      exact hg hev
    · intro S _ hne
      split_ifs
      · simp [Pi.single_eq_of_ne hne]
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hprod_ne : (∏ m : Fin 5, Gf m) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hGf_ne m
  obtain ⟨σ, hσ⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  rw [map_prod] at hσ
  have hσm (m : Fin 5) : eval σ (Gf m) ≠ 0 := Finset.prod_ne_zero_iff.mp hσ m (Finset.mem_univ m)
  let π : Vertex 5 → K := fun S ↦ if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then σ S else 0
  have hNMab := poleNM_eq_ab_of_bitZero n Q x hδn hE1n hBitD hBitE π
  obtain ⟨ρ, hρ2, hρeq⟩ := exists_branch1Dir_poleLine_n n Q x f ζ hζf hζab hα hδn hδne hEb hE1 π
    hNMab.1 hNMab.2
  let η : Vertex 5 → K := fun S ↦ π S + (-1) * ρ S
  have hcons0 (m : Fin 5) : poleM Q x η m + ζ m * poleN Q x η m = 0 := by
    change poleM Q x (fun S ↦ π S + (-1) * ρ S) m + ζ m * poleN Q x (fun S ↦ π S + (-1) * ρ S) m = 0
    rw [poleM_lin, poleN_lin]
    linear_combination -hρeq m
  have hGη (m : Fin 5) : poleM Q x η m + f * poleN Q x η m = eval σ (Gf m) := by
    have hlow_zero : poleM Q x ρ m + f * poleN Q x ρ m = 0 := by
      have h1 : poleM Q x ρ m + f * poleN Q x ρ m =
          eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) * ρ (fun _ ↦ false) +
          ∑ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) *
            ρ (Fin.insertNth m false (singV k)) +
          f * (eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) * ρ (fun _ ↦ false) +
            ∑ k : Fin 4, eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) *
              ρ (Fin.insertNth m false (singV k))) := by
        unfold poleM poleN
        have hsum0 (F : MvPolynomial (Vertex 4) K) :
            (∑ v : Vertex 4, eval (poleZ x) (pderiv v F) * lowEta ρ m v) =
              eval (poleZ x) (pderiv bot4V F) * ρ (fun _ ↦ false) +
              ∑ k : Fin 4, eval (poleZ x) (pderiv (singV k) F) * ρ (Fin.insertNth m false (singV k)) := by
          have hhi : ∀ v : Vertex 4, v ≠ bot4V → (∀ k : Fin 4, v ≠ singV k) → lowEta ρ m v = 0 := by
            intro v hvb hvs
            unfold lowEta
            split_ifs with hvt
            · rfl
            · refine hρ2 _ ?_
              rw [insertNth_false_wt]
              exact (by decide : ∀ v : Vertex 4, v ≠ bot4V → (∀ k : Fin 4, v ≠ singV k) →
                v ≠ top4V → 2 ≤ Cube.weight v) v hvb hvs hvt
          rw [sum_low_sp (fun v hvb hvs ↦ by rw [hhi v hvb hvs, mul_zero])]
          have hb_ne : (bot4V : Vertex 4) ≠ top4V := by decide
          have hs_ne (k : Fin 4) : singV k ≠ top4V := by revert k; decide
          have hins_b : (Fin.insertNth m false bot4V : Vertex 5) = fun _ ↦ false :=
            (by decide : ∀ m : Fin 5, (Fin.insertNth m false bot4V : Vertex 5) = fun _ ↦ false) m
          simp only [lowEta, hb_ne, hs_ne, ite_false, hins_b]
        rw [hsum0, hsum0]
      rw [h1, hEb]
      simp_rw [hE1]
      rw [mul_add, Finset.mul_sum]
      have hsz : (∑ k : Fin 4,
            -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) * ρ (Fin.insertNth m false (singV k))) +
          (∑ k : Fin 4,
            f * (eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) * ρ (Fin.insertNth m false (singV k)))) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun k _ ↦ by ring
      linear_combination hsz
    have hπf : poleM Q x π m + f * poleN Q x π m = eval σ (Gf m) := by
      unfold poleM poleN
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      dsimp only [Gf]
      rw [map_sum]
      have hterm_π (v : Vertex 4) :
          eval (poleZ x) (pderiv v (killVarBT top4V Q)) * lowEta π m v +
            f * (eval (poleZ x) (pderiv v (pderiv top4V Q)) * lowEta π m v) =
          if 2 ≤ Cube.weight v ∧ Cube.weight v < 4 then
            poleCoef Q x f v * σ (Fin.insertNth m false v) else 0 := by
        unfold lowEta
        by_cases hvt : v = top4V
        · subst hvt; simp [(by decide : ¬ (2 ≤ Cube.weight (top4V : Vertex 4) ∧ Cube.weight (top4V : Vertex 4) < 4))]
        · simp only [hvt, ite_false, π, insertNth_false_wt]
          split_ifs with hw
          · unfold poleCoef; ring
          · ring
      simp_rw [hterm_π]
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun v : Vertex 4 ↦ 2 ≤ Cube.weight v ∧ Cube.weight v < 4)]
      have hrhs : (∑ S : Vertex 5, eval σ (if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then
            (C (poleCoefV5 Q x f m S) * X S : MvPolynomial (Vertex 5) K) else 0)) =
          ∑ S ∈ Finset.univ.filter (fun S : Vertex 5 ↦ S m = false ∧ 2 ≤ Cube.weight S ∧ Cube.weight S < 4),
            poleCoef Q x f (Fin.removeNth m S) * σ S := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hcond : S m = false ∧ 2 ≤ Cube.weight S ∧ Cube.weight S < 4
        · simp [hcond, poleCoefV5]
        · by_cases h2 : 2 ≤ Cube.weight S ∧ Cube.weight S < 4
          · have hSm : S m ≠ false := fun hf ↦ hcond ⟨hf, h2⟩
            simp [hcond, h2, poleCoefV5, hSm]
          · simp [hcond, h2]
      rw [hrhs]
      refine Finset.sum_bij (fun v _ ↦ Fin.insertNth m false v) ?_ ?_ ?_ ?_
      · intro v hv
        have hw := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, insertNth_apply_same_v5 m v,
          by rw [insertNth_false_wt]; exact hw⟩
      · intro v₁ _ v₂ _ heq
        have := congrArg (Fin.removeNth m) heq
        rwa [removeNth_insertNth_v5, removeNth_insertNth_v5] at this
      · intro S hS
        obtain ⟨hSm, h2, h4⟩ := (Finset.mem_filter.mp hS).2
        have hins : (Fin.insertNth m false (Fin.removeNth m S) : Vertex 5) = S :=
          insertNth_removeNth_v5 m S hSm
        exact ⟨Fin.removeNth m S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [← insertNth_false_wt m, hins]; exact ⟨h2, h4⟩⟩, hins⟩
      · intro v _
        rw [removeNth_insertNth_v5]
    change poleM Q x (fun S ↦ π S + (-1) * ρ S) m + f * poleN Q x (fun S ↦ π S + (-1) * ρ S) m = _
    rw [poleM_lin, poleN_lin]
    linear_combination hπf - hlow_zero
  have hN (m : Fin 5) : poleN Q x η m ≠ 0 := by
    intro h0
    apply hσm m
    linear_combination -(hGη m) + hcons0 m - (ζ m - f) * h0
  refine ⟨η, hN, fun m ↦ ?_⟩
  rw [poleLim_eq, div_eq_iff (hN m)]
  linear_combination -hcons0 m

/-- Pair-graph `exists_eta`: constructs `η` with `poleN ≠ 0` and `poleLim = ζ` using one extra
5-cube pivot `S₁` (`L_delta S₁ ≠ 0`) and one witness `S` per face `m` where the reduced linear
form `F_m m S` is nonzero. -/
theorem exists_eta_poleLine_pairGraph [Infinite K] (n : Fin 4) (Q : MvPolynomial (Vertex 4) K)
    (x : Fin 4 → K) (f : K) (ζ : Fin 5 → K) (hζf : ∀ m : Fin 5, ζ m ≠ f)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hδn : eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) = 0)
    (hδne : ∀ k : Fin 4, k ≠ n → eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)))
    (S₁ : Vertex 5)
    (hL1 : poleCoefV5 Q x (ζ n.succ) n.succ S₁ / (ζ n.succ - f) -
      poleCoefV5 Q x (ζ n.castSucc) n.castSucc S₁ / (ζ n.castSucc - f) ≠ 0)
    (hwit : ∀ m : Fin 5, ∃ S : Vertex 5, 2 ≤ Cube.weight S ∧ Cube.weight S < 4 ∧
      poleCoefV5 Q x f m S -
        ((poleCoefV5 Q x (ζ n.succ) n.succ S / (ζ n.succ - f) -
          poleCoefV5 Q x (ζ n.castSucc) n.castSucc S / (ζ n.castSucc - f)) /
         (poleCoefV5 Q x (ζ n.succ) n.succ S₁ / (ζ n.succ - f) -
          poleCoefV5 Q x (ζ n.castSucc) n.castSucc S₁ / (ζ n.castSucc - f))) *
        poleCoefV5 Q x f m S₁ ≠ 0) :
    ∃ η : Vertex 5 → K, (∀ m : Fin 5, poleN Q x η m ≠ 0) ∧ ∀ m : Fin 5, poleLim Q x η m = ζ m := by
  classical
  set L : Vertex 5 → K := fun S ↦
    poleCoefV5 Q x (ζ n.succ) n.succ S / (ζ n.succ - f) -
      poleCoefV5 Q x (ζ n.castSucc) n.castSucc S / (ζ n.castSucc - f)
  set Fm : Fin 5 → Vertex 5 → K := fun m S ↦
    poleCoefV5 Q x f m S - (L S / L S₁) * poleCoefV5 Q x f m S₁
  set etaForm : Fin 5 → MvPolynomial (Vertex 5) K := fun m ↦
    ∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then C (Fm m S) * X S else 0
  have hForm_ne (m : Fin 5) : etaForm m ≠ 0 := by
    obtain ⟨S, h2, h4, hne⟩ := hwit m
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single S (1 : K))) h0
    rw [map_zero] at hev
    dsimp only [etaForm] at hev
    rw [map_sum, Finset.sum_eq_single S] at hev
    · simp only [h2, h4, and_self, ite_true, map_mul, eval_C, eval_X, Pi.single_eq_same, mul_one] at hev
      exact hne hev
    · intro S' _ hS'
      split_ifs
      · simp [Pi.single_eq_of_ne hS']
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  obtain ⟨σ, hσ⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hForm_ne m)
  rw [map_prod] at hσ
  have hσm (m : Fin 5) : eval σ (etaForm m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hσ m (Finset.mem_univ m)
  let π : Vertex 5 → K := fun S ↦ if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then σ S else 0
  -- Solve `poleCons (lowPlusDir r₀ r S₁ p) m = -(poleM π m + ζ m * poleN π m)`
  set w : Fin 5 → K := fun m ↦ poleCoefV5 Q x (ζ m) m S₁ / (ζ m - f)
  set T : Fin 5 → K := fun m ↦ -(poleM Q x π m + ζ m * poleN Q x π m) / (ζ m - f)
  obtain ⟨r₀, p, r, hr⟩ := exists_solve_faces_poleLine_n_with_extra n
    (eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (fun k ↦ eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)))
    w hα hδn hδne hL1 T
  -- Identify `p = -(∑_{2 ≤ wt S < 4} L S * σ S) / L S₁`
  have hp_eq : p = -(∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then L S * σ S else 0) / L S₁ := by
    have hr_sub : (w n.succ - w n.castSucc) * p = T n.succ - T n.castSucc := by
      have ha := hr n.castSucc
      have hb := hr n.succ
      have hsum_ab : (∑ k : Fin 4, eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) *
            r (n.castSucc.succAbove k)) =
          ∑ k : Fin 4, eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) *
            r (n.succ.succAbove k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkn : k = n
        · subst hkn; rw [hδn, zero_mul, zero_mul]
        · rw [← faceOf, faceOf_eq_succ n k hkn]
      linear_combination hb - ha + hsum_ab
    have hπ_cons (m : Fin 5) : poleM Q x π m + ζ m * poleN Q x π m =
        ∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then
          poleCoefV5 Q x (ζ m) m S * σ S else 0 := by
      unfold poleM poleN
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm (v : Vertex 4) :
          eval (poleZ x) (pderiv v (killVarBT top4V Q)) * lowEta π m v +
            ζ m * (eval (poleZ x) (pderiv v (pderiv top4V Q)) * lowEta π m v) =
          if 2 ≤ Cube.weight v ∧ Cube.weight v < 4 then
            poleCoef Q x (ζ m) v * σ (Fin.insertNth m false v) else 0 := by
        unfold lowEta
        by_cases hvt : v = top4V
        · subst hvt; simp [(by decide : ¬ (2 ≤ Cube.weight (top4V : Vertex 4) ∧ Cube.weight (top4V : Vertex 4) < 4))]
        · simp only [hvt, ite_false, π, insertNth_false_wt]
          split_ifs with hw
          · unfold poleCoef; ring
          · ring
      simp_rw [hterm]
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun v : Vertex 4 ↦ 2 ≤ Cube.weight v ∧ Cube.weight v < 4)]
      have hrhs : (∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then
            poleCoefV5 Q x (ζ m) m S * σ S else 0) =
          ∑ S ∈ Finset.univ.filter (fun S : Vertex 5 ↦ S m = false ∧ 2 ≤ Cube.weight S ∧ Cube.weight S < 4),
            poleCoef Q x (ζ m) (Fin.removeNth m S) * σ S := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hcond : S m = false ∧ 2 ≤ Cube.weight S ∧ Cube.weight S < 4
        · simp [hcond, poleCoefV5]
        · by_cases h2 : 2 ≤ Cube.weight S ∧ Cube.weight S < 4
          · have hSm : S m ≠ false := fun hf ↦ hcond ⟨hf, h2⟩
            simp [hcond, h2, poleCoefV5, hSm]
          · simp [hcond, h2]
      rw [hrhs]
      refine Finset.sum_bij (fun v _ ↦ Fin.insertNth m false v) ?_ ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, insertNth_apply_same_v5 m v,
          by rw [insertNth_false_wt]; exact (Finset.mem_filter.mp hv).2⟩
      · intro v₁ _ v₂ _ heq
        have := congrArg (Fin.removeNth m) heq
        rwa [removeNth_insertNth_v5, removeNth_insertNth_v5] at this
      · intro S hS
        obtain ⟨hSm, h2, h4⟩ := (Finset.mem_filter.mp hS).2
        have hins : (Fin.insertNth m false (Fin.removeNth m S) : Vertex 5) = S :=
          insertNth_removeNth_v5 m S hSm
        exact ⟨Fin.removeNth m S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [← insertNth_false_wt m, hins]; exact ⟨h2, h4⟩⟩, hins⟩
      · intro v _; rw [removeNth_insertNth_v5]
    have hTsub : T n.succ - T n.castSucc =
        -(∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then L S * σ S else 0) := by
      dsimp only [T]
      rw [hπ_cons n.succ, hπ_cons n.castSucc]
      have hcomb : (∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then L S * σ S else 0) =
          (∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then
            poleCoefV5 Q x (ζ n.succ) n.succ S * σ S else 0) / (ζ n.succ - f) -
          (∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then
            poleCoefV5 Q x (ζ n.castSucc) n.castSucc S * σ S else 0) / (ζ n.castSucc - f) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        split_ifs
        · dsimp only [L]; ring
        · simp
      rw [hcomb]; ring
    have hLw : w n.succ - w n.castSucc = L S₁ := rfl
    rw [hLw, hTsub] at hr_sub
    exact eq_div_of_mul_eq hL1 (by linear_combination hr_sub)
  let ρ : Vertex 5 → K := lowPlusDir r₀ r S₁ p
  let η : Vertex 5 → K := fun S ↦ π S + 1 * ρ S
  have hcons0 (m : Fin 5) : poleM Q x η m + ζ m * poleN Q x η m = 0 := by
    have hzf : ζ m - f ≠ 0 := sub_ne_zero.mpr (hζf m)
    change poleM Q x (fun S ↦ π S + 1 * ρ S) m + ζ m * poleN Q x (fun S ↦ π S + 1 * ρ S) m = 0
    rw [poleM_lin, poleN_lin, one_mul, one_mul]
    have hρm := poleCons_lowPlusDir Q x (ζ m) r₀ r S₁ p m
    rw [poleCoef_bot_eq hEb] at hρm
    simp_rw [poleCoef_sing_eq (hE1 _)] at hρm
    have hm := congrArg ((ζ m - f) * ·) (hr m)
    dsimp only [w, T] at hm
    rw [mul_div_cancel₀ _ hzf, mul_add, mul_add, Finset.mul_sum,
      show (ζ m - f) * (poleCoefV5 Q x (ζ m) m S₁ / (ζ m - f) * p) =
        poleCoefV5 Q x (ζ m) m S₁ * p by field_simp [hzf]] at hm
    have hρ_val : poleM Q x ρ m + ζ m * poleN Q x ρ m = -(poleM Q x π m + ζ m * poleN Q x π m) := by
      dsimp only [ρ]; rw [hρm, ← hm]
      congr 1; congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    linear_combination hρ_val
  have hGf (m : Fin 5) : poleM Q x η m + f * poleN Q x η m = eval σ (etaForm m) := by
    have hρf : poleM Q x ρ m + f * poleN Q x ρ m = poleCoefV5 Q x f m S₁ * p := by
      dsimp only [ρ]
      rw [poleCons_lowPlusDir, poleCoef_bot_eq hEb]
      simp_rw [poleCoef_sing_eq (hE1 _)]
      simp
    have hπf : poleM Q x π m + f * poleN Q x π m =
        ∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then
          poleCoefV5 Q x f m S * σ S else 0 := by
      unfold poleM poleN
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm (v : Vertex 4) :
          eval (poleZ x) (pderiv v (killVarBT top4V Q)) * lowEta π m v +
            f * (eval (poleZ x) (pderiv v (pderiv top4V Q)) * lowEta π m v) =
          if 2 ≤ Cube.weight v ∧ Cube.weight v < 4 then
            poleCoef Q x f v * σ (Fin.insertNth m false v) else 0 := by
        unfold lowEta
        by_cases hvt : v = top4V
        · subst hvt; simp [(by decide : ¬ (2 ≤ Cube.weight (top4V : Vertex 4) ∧ Cube.weight (top4V : Vertex 4) < 4))]
        · simp only [hvt, ite_false, π, insertNth_false_wt]
          split_ifs with hw
          · unfold poleCoef; ring
          · ring
      simp_rw [hterm]
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun v : Vertex 4 ↦ 2 ≤ Cube.weight v ∧ Cube.weight v < 4)]
      have hrhs : (∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then
            poleCoefV5 Q x f m S * σ S else 0) =
          ∑ S ∈ Finset.univ.filter (fun S : Vertex 5 ↦ S m = false ∧ 2 ≤ Cube.weight S ∧ Cube.weight S < 4),
            poleCoef Q x f (Fin.removeNth m S) * σ S := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hcond : S m = false ∧ 2 ≤ Cube.weight S ∧ Cube.weight S < 4
        · simp [hcond, poleCoefV5]
        · by_cases h2 : 2 ≤ Cube.weight S ∧ Cube.weight S < 4
          · have hSm : S m ≠ false := fun hf ↦ hcond ⟨hf, h2⟩
            simp [hcond, h2, poleCoefV5, hSm]
          · simp [hcond, h2]
      rw [hrhs]
      refine Finset.sum_bij (fun v _ ↦ Fin.insertNth m false v) ?_ ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, insertNth_apply_same_v5 m v,
          by rw [insertNth_false_wt]; exact (Finset.mem_filter.mp hv).2⟩
      · intro v₁ _ v₂ _ heq
        have := congrArg (Fin.removeNth m) heq
        rwa [removeNth_insertNth_v5, removeNth_insertNth_v5] at this
      · intro S hS
        obtain ⟨hSm, h2, h4⟩ := (Finset.mem_filter.mp hS).2
        have hins : (Fin.insertNth m false (Fin.removeNth m S) : Vertex 5) = S :=
          insertNth_removeNth_v5 m S hSm
        exact ⟨Fin.removeNth m S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [← insertNth_false_wt m, hins]; exact ⟨h2, h4⟩⟩, hins⟩
      · intro v _; rw [removeNth_insertNth_v5]
    change poleM Q x (fun S ↦ π S + 1 * ρ S) m + f * poleN Q x (fun S ↦ π S + 1 * ρ S) m = _
    rw [poleM_lin, poleN_lin, one_mul, one_mul]
    have hsum_eval : eval σ (etaForm m) =
        (∑ S : Vertex 5, if 2 ≤ Cube.weight S ∧ Cube.weight S < 4 then poleCoefV5 Q x f m S * σ S else 0) +
        poleCoefV5 Q x f m S₁ * p := by
      rw [hp_eq]
      dsimp only [etaForm]
      rw [map_sum, ← mul_div_assoc, mul_neg, neg_div, Finset.mul_sum, Finset.sum_div,
        ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs
      · simp only [map_mul, eval_C, eval_X, Fm]; ring
      · simp
    linear_combination hπf + hρf - hsum_eval
  have hN (m : Fin 5) : poleN Q x η m ≠ 0 := by
    intro h0
    apply hσm m
    linear_combination -(hGf m) + hcons0 m - (ζ m - f) * h0
  refine ⟨η, hN, fun m ↦ ?_⟩
  rw [poleLim_eq, div_eq_iff (hN m)]
  linear_combination -hcons0 m

/-! ### 4. Core upper-limit helpers and unified Case 1 / Case 2 `W₁ = 0` & `topAt = 0` -/

theorem eval_pderiv_eq_zero_of_homogPartBT_one {F : MvPolynomial (Vertex 4) K}
    {P : Vertex 4 → K} (h : homogPartBT 1 (shiftPolyBT P F) = 0) (v : Vertex 4) :
    eval P (pderiv v F) = 0 := by
  have hc := congrArg (fun H : MvPolynomial (Vertex 4) K ↦ H.coeff (Finsupp.single v 1)) h
  rw [coeff_homogPartBT] at hc
  have hdeg1 : (Finsupp.single v 1 : Vertex 4 →₀ ℕ).sum (fun _ e ↦ e) = 1 := by simp
  rw [ite_eq_left hdeg1, MvPolynomial.coeff_zero] at hc
  have hlin : (shiftPolyBT P F).coeff (Finsupp.single v 1) = eval P (pderiv v F) := by
    clear hc h
    induction F using MvPolynomial.induction_on with
    | C a =>
      simp only [shiftPolyBT, eval₂_C, MvPolynomial.coeff_C, pderiv_C, map_zero]
      split_ifs with h0
      · exfalso; have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) h0; simp at this
      · rfl
    | add p q hp hq =>
      have hadd : shiftPolyBT P (p + q) = shiftPolyBT P p + shiftPolyBT P q := by
        unfold shiftPolyBT; exact eval₂_add _ _
      rw [hadd, MvPolynomial.coeff_add, hp, hq, map_add, map_add]
    | mul_X p w ih =>
      have hconst : (shiftPolyBT P p).coeff 0 = eval P p := by
        rw [← constantCoeff_eq, ← MvPolynomial.eval_zero, eval_shiftPolyBT]
        simp
      have hev : shiftPolyBT P (p * X w) = shiftPolyBT P p * X w + C (P w) * shiftPolyBT P p := by
        simp only [shiftPolyBT, eval₂_mul, eval₂_X]; ring
      rw [hev, MvPolynomial.coeff_add, coeff_mul_X', coeff_C_mul]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X]
      by_cases hvw : w = v
      · subst hvw
        have hmem : w ∈ (Finsupp.single w 1 : Vertex 4 →₀ ℕ).support := by simp
        rw [ite_eq_left hmem, tsub_self, hconst, ih, pderiv_X_self, map_one, mul_one]
      · have hnot : w ∉ (Finsupp.single v 1 : Vertex 4 →₀ ℕ).support := by
          simp [Finsupp.mem_support_iff, hvw]
        rw [ite_eq_right hnot, zero_add, ih, pderiv_X_of_ne (Ne.symm hvw), map_zero, mul_zero,
          zero_add]
  rw [← hlin]; exact hc

theorem upLim_insertNth_self (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (a : Fin 5) (ζ_a : K) (y : Fin 4 → K) :
    upLim Q x (Fin.insertNth a ζ_a y) a = topProfile (x 1) (x 2) (x 3) y 0 := by
  funext v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · rw [upLim_weight_zero Q x _ a v h]
    have hb : v = bot4V := (by decide : ∀ v : Vertex 4, Cube.weight v = 0 → v = bot4V) v h
    subst hb; rfl
  · rw [upLim_weight_one Q x _ a v h]
    unfold topProfile; simp [h]
  · rw [upLim_weight_two Q x _ a v h]
    unfold topProfile; simp [h]
  · have hex : ∃ r : Fin 4, v = lagW3 r :=
      (by decide : ∀ v : Vertex 4, Cube.weight v = 3 → ∃ r : Fin 4, v = lagW3 r) v h
    obtain ⟨r, rfl⟩ := hex
    unfold upLim topProfile
    have hnotlt : ¬ Cube.weight (Fin.insertNth a true (lagW3 r) : Vertex 5) < 4 :=
      (by decide : ∀ (a : Fin 5) (r : Fin 4), ¬ Cube.weight (Fin.insertNth a true (lagW3 r) : Vertex 5) < 4) a r
    have hwt4 : Cube.weight (Fin.insertNth a true (lagW3 r) : Vertex 5) = 4 :=
      (by decide : ∀ (a : Fin 5) (r : Fin 4), Cube.weight (Fin.insertNth a true (lagW3 r) : Vertex 5) = 4) a r
    have hwt3 : Cube.weight (lagW3 r) = 3 :=
      (by decide : ∀ r : Fin 4, Cube.weight (lagW3 r) = 3) r
    have hidx : GlobalO1LevelIdeal.lagW3Idx (lagW3 r) = r :=
      (by decide : ∀ r : Fin 4, GlobalO1LevelIdeal.lagW3Idx (lagW3 r) = r) r
    rw [dite_eq_right hnotlt, ite_eq_left hwt4, missCoord_insertNth_lagW3,
      Fin.insertNth_apply_succAbove]
    simp [hwt3, hidx]
  · have ht : v = top4V := (by decide : ∀ v : Vertex 4, Cube.weight v = 4 → v = top4V) v h
    subst ht
    unfold upLim topProfile
    have hnotlt : ¬ Cube.weight (Fin.insertNth a true top4V : Vertex 5) < 4 :=
      (by decide : ∀ a : Fin 5, ¬ Cube.weight (Fin.insertNth a true top4V : Vertex 5) < 4) a
    have hne4 : Cube.weight (Fin.insertNth a true top4V : Vertex 5) ≠ 4 :=
      (by decide : ∀ a : Fin 5, Cube.weight (Fin.insertNth a true top4V : Vertex 5) ≠ 4) a
    rw [dite_eq_right hnotlt, ite_eq_right hne4]
    simp [(by decide : Cube.weight (top4V : Vertex 4) = 4)]

theorem upLim_update_const_self (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (a : Fin 5) (ζs ζ_a : K) :
    upLim Q x (update (fun _ ↦ ζs) a ζ_a) a = poleZ ![x 1, x 2, x 3, ζs] := by
  have heq : update (fun _ ↦ ζs) a ζ_a = Fin.insertNth a ζ_a (fun _ ↦ ζs) := by
    funext m
    by_cases hm : m = a
    · subst hm; simp
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hm
      simp [Fin.succAbove_ne]
  rw [heq, upLim_insertNth_self, poleZ_eq_topProfile]

/-- Helper: `upLim Q x (Fin.insertNth a ζ_a y) j` as a polynomial in `(y, ζ_a) : Fin 5 → K`. -/
private def upLimPoly5 (x : Fin 4 → K) (a j : Fin 5) (v : Vertex 4) : MvPolynomial (Fin 5) K :=
  if Cube.weight v = 0 then C (x 1)
  else if Cube.weight v = 1 then C (x 2)
  else if Cube.weight v = 2 then C (x 3)
  else if Cube.weight v = 3 then
    let m := missCoord (Fin.insertNth j true v : Vertex 5)
    if hm : m = a then X 4
    else X (Classical.choose (Fin.exists_succAbove_eq hm)).castSucc
  else 0

private theorem eval_upLimPoly5 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (a j : Fin 5) (y : Fin 4 → K) (ζ_a : K) (v : Vertex 4) :
    eval (Fin.snoc y ζ_a) (upLimPoly5 x a j v) = upLim Q x (Fin.insertNth a ζ_a y) j v := by
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  unfold upLimPoly5
  rcases hcases with h | h | h | h | h
  · rw [ite_eq_left h, eval_C, upLim_weight_zero Q x _ j v h]
  · rw [ite_eq_right (by omega), ite_eq_left h, eval_C, upLim_weight_one Q x _ j v h]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, eval_C,
      upLim_weight_two Q x _ j v h]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    unfold upLim
    have hwt : Cube.weight (Fin.insertNth j true v : Vertex 5) = 4 :=
      (by decide : ∀ (j : Fin 5) (v : Vertex 4), Cube.weight v = 3 →
        Cube.weight (Fin.insertNth j true v : Vertex 5) = 4) j v h
    have hnotlt : ¬ Cube.weight (Fin.insertNth j true v : Vertex 5) < 4 := by omega
    rw [dite_eq_right hnotlt, ite_eq_left hwt]
    dsimp only
    split_ifs with hm
    · rw [hm, eval_X, show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last,
        Fin.insertNth_apply_same]
    · set r := Classical.choose (Fin.exists_succAbove_eq hm)
      have hr : a.succAbove r = missCoord (Fin.insertNth j true v : Vertex 5) :=
        Classical.choose_spec (Fin.exists_succAbove_eq hm)
      rw [eval_X, Fin.snoc_castSucc, ← hr, Fin.insertNth_apply_succAbove]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), map_zero]
    unfold upLim
    have hwt : Cube.weight (Fin.insertNth j true v : Vertex 5) = 5 :=
      (by decide : ∀ (j : Fin 5) (v : Vertex 4), Cube.weight v = 4 →
        Cube.weight (Fin.insertNth j true v : Vertex 5) = 5) j v h
    have hnotlt : ¬ Cube.weight (Fin.insertNth j true v : Vertex 5) < 4 := by omega
    have hne4 : Cube.weight (Fin.insertNth j true v : Vertex 5) ≠ 4 := by omega
    rw [dite_eq_right hnotlt, ite_eq_right hne4]

/-- Helper: `poleCoefV5 Q x (ζ m) m S` for `S` built from `v : Vertex 4` in Case 2, and
the exact 2-variable numerator polynomial `N_m(ζ_a, ζ_b)` for `exists_eta_poleLine_pairGraph`. -/
private noncomputable def pairGraphNumPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : K)
    (m : Fin 5) (S₁ S₂ : Vertex 5) (vStar v₂ : Vertex 4) (isSub1 : Bool) :
    MvPolynomial (Fin 2) K :=
  letI := Classical.decEq K
  if poleCoefV5 Q x f m S₁ = 0 then 1
  else if isSub1 = true then
    C (poleCoefV5 Q x f m S₂) *
      (C (eval (poleZ x) (pderiv vStar (killVarBT top4V Q))) +
        (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * C (eval (poleZ x) (pderiv vStar (pderiv top4V Q)))) *
      ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) - C f) +
    C (poleCoefV5 Q x f m S₁) *
      (C (eval (poleZ x) (pderiv vStar (killVarBT top4V Q))) +
        (X (1 : Fin 2) : MvPolynomial (Fin 2) K) * C (eval (poleZ x) (pderiv vStar (pderiv top4V Q)))) *
      ((X (0 : Fin 2) : MvPolynomial (Fin 2) K) - C f)
  else
    C (poleCoefV5 Q x f m S₂) * C (eval (poleZ x) (pderiv vStar (pderiv top4V Q))) *
      ((X (0 : Fin 2) : MvPolynomial (Fin 2) K) - C f) *
      ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) - C f) -
    C (poleCoefV5 Q x f m S₁) * C (poleCoef Q x f v₂) *
      ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) - (X (0 : Fin 2) : MvPolynomial (Fin 2) K))

private theorem pairGraphNumPoly_ne_zero (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : K)
    (m : Fin 5) (S₁ S₂ : Vertex 5) (vStar v₂ : Vertex 4) (isSub1 : Bool)
    (h1 : isSub1 = true → poleCoef Q x f vStar ≠ 0)
    (h2 : isSub1 = false → poleCoef Q x f v₂ ≠ 0) :
    pairGraphNumPoly Q x f m S₁ S₂ vStar v₂ isSub1 ≠ 0 := by
  unfold pairGraphNumPoly
  by_cases hm0 : poleCoefV5 Q x f m S₁ = 0
  · rw [ite_eq_left hm0]; exact one_ne_zero
  · rw [ite_eq_right hm0]
    cases his : isSub1
    · simp only [Bool.false_eq_true, ite_false]
      intro h0
      have hev := congrArg (MvPolynomial.eval ![f, f + 1]) h0
      simp only [map_zero, map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, sub_self, mul_zero, zero_mul, zero_sub,
        add_sub_cancel_left, mul_one, neg_eq_zero] at hev
      exact mul_ne_zero hm0 (h2 his) hev
    · simp only [ite_true]
      intro h0
      have hev := congrArg (MvPolynomial.eval ![f + 1, f]) h0
      simp only [map_zero, map_add, map_mul, map_sub, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, sub_self, mul_zero, zero_add, add_sub_cancel_left,
        mul_one] at hev
      have hcoeff : eval (poleZ x) (pderiv vStar (killVarBT top4V Q)) +
          f * eval (poleZ x) (pderiv vStar (pderiv top4V Q)) = poleCoef Q x f vStar := rfl
      rw [hcoeff] at hev
      exact mul_ne_zero hm0 (h1 his) hev

/-- At a fixed good generic pole point `x` in Case 2 (non-empty `Bit(n)`, non-star-collapsed),
constructs `η` and the `K_{2,3}` pair-graph solvability for any `ζ` avoiding the explicit
finite set of bad relations. -/
private theorem case2_point_transfer [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (n : Fin 4) (x : Fin 4 → K)
    (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0)
    (f : K)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hδn : eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) = 0)
    (hδne : ∀ k : Fin 4, k ≠ n → eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)))
    -- Pivot data (Subcase i or Subcase ii)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2) (hg₂ : poleCoef Q x f v₂ ≠ 0)
    (vStar : Vertex 4) (hvStar_wt : Cube.weight vStar = 2 ∨ Cube.weight vStar = 3)
    (hvStar_n : vStar n = true)
    (isSub1 : Bool)
    (hsub1 : isSub1 = true → Cube.weight vStar = 2 ∧ poleCoef Q x f vStar ≠ 0)
    (hsub2 : isSub1 = false → v₂ n = false ∧ poleCoef Q x f vStar = 0 ∧
      eval (poleZ x) (pderiv vStar (pderiv top4V Q)) ≠ 0)
    -- K_{2,3} active witnesses for each `k ≠ n`
    (vk : ∀ k : Fin 4, k ≠ n → Vertex 4)
    (hvk_false : ∀ k (hkn : k ≠ n), vk k hkn k = false)
    (hvk_prop : ∀ k (hkn : k ≠ n),
      (Cube.weight (vk k hkn) = 2 ∧ poleCoef Q x f (vk k hkn) ≠ 0) ∨
      ((Cube.weight (vk k hkn) = 2 ∨ Cube.weight (vk k hkn) = 3) ∧
        vk k hkn n = true ∧ eval (poleZ x) (pderiv (vk k hkn) (pderiv top4V Q)) ≠ 0))
    -- Target `(c, k, ζ)`
    (c : K) (ord : ℕ) (hord : 1 ≤ ord)
    (hOrd : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) →
        ∀ m < ord, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0)
    (ζ : Fin 5 → K)
    (hζf : ∀ m : Fin 5, ζ m ≠ f)
    (hζab : ζ n.castSucc ≠ ζ n.succ)
    (hreg : ∀ j : Fin 5, eval (upLim Q x ζ j) (pderiv top4V Q) ≠ 0)
    -- Nonvanishing of the active `poleCoef` values at `ζ a, ζ b` and of `pairGraphNumPoly`
    (hStar_a : poleCoef Q x (ζ n.castSucc) vStar ≠ 0)
    (hStar_b : poleCoef Q x (ζ n.succ) vStar ≠ 0)
    (hvk_ab : ∀ k (hkn : k ≠ n),
      poleCoef Q x (ζ n.castSucc) (vk k hkn) ≠ 0 ∧ poleCoef Q x (ζ n.succ) (vk k hkn) ≠ 0)
    (hNum : ∀ m : Fin 5,
      eval ![ζ n.castSucc, ζ n.succ]
        (pairGraphNumPoly Q x f m
          (Fin.insertNth n.castSucc false vStar)
          (if isSub1 then Fin.insertNth n.succ false vStar else Fin.insertNth n.castSucc false v₂)
          vStar v₂ isSub1) ≠ 0) :
    homogPartBT ord (shiftPolyBT (upLim Q x ζ n.castSucc) (topAt c Q)) = 0 := by
  classical
  let a := n.castSucc
  let b := n.succ
  set S₁ : Vertex 5 := Fin.insertNth a false vStar
  set S₂ : Vertex 5 := if isSub1 then Fin.insertNth b false vStar else Fin.insertNth a false v₂
  have hza : ζ a - f ≠ 0 := sub_ne_zero.mpr (hζf a)
  have hzb : ζ b - f ≠ 0 := sub_ne_zero.mpr (hζf b)
  have hwtS1 : 2 ≤ Cube.weight S₁ ∧ Cube.weight S₁ < 4 := by
    dsimp only [S₁]; rw [insertNth_false_wt]; omega
  have hS1_ab := insertNth_poleLine_true_a n vStar hvStar_n
  have hS1_a : poleCoefV5 Q x (ζ a) a S₁ = poleCoef Q x (ζ a) vStar := by
    unfold poleCoefV5; rw [ite_eq_left ⟨hS1_ab.1, hwtS1.2⟩]; dsimp only [S₁, a]; rw [hS1_ab.2.2]
  have hS1_b : poleCoefV5 Q x (ζ b) b S₁ = 0 := by
    dsimp only [poleCoefV5, S₁, a, b]; simp [hS1_ab.2.1]
  have hL1 : poleCoefV5 Q x (ζ b) b S₁ / (ζ b - f) - poleCoefV5 Q x (ζ a) a S₁ / (ζ a - f) ≠ 0 := by
    rw [hS1_b, hS1_a, zero_div, zero_sub, neg_ne_zero]
    exact div_ne_zero hStar_a hza
  -- Build `η` via `exists_eta_poleLine_pairGraph`
  obtain ⟨η, hN, hlimη⟩ := exists_eta_poleLine_pairGraph n Q x f ζ hζf hα hδn hδne hEb hE1 S₁ hL1 (by
    intro m
    by_cases hm0 : poleCoefV5 Q x f m S₁ = 0
    · refine ⟨Fin.insertNth m false v₂, ?_, ?_, ?_⟩
      · rw [insertNth_false_wt, hv₂]
      · rw [insertNth_false_wt, hv₂]; omega
      · rw [hm0, mul_zero, sub_zero]
        unfold poleCoefV5
        have hm' : (Fin.insertNth m false v₂ : Vertex 5) m = false := insertNth_apply_same_v5 m v₂
        have hlt : Cube.weight (Fin.insertNth m false v₂ : Vertex 5) < 4 := by
          rw [insertNth_false_wt, hv₂]; omega
        rw [ite_eq_left ⟨hm', hlt⟩, removeNth_insertNth_v5]; exact hg₂
    · have hNm := hNum m
      unfold pairGraphNumPoly at hNm
      rw [ite_eq_right hm0] at hNm
      cases his : isSub1
      · -- Subcase (ii): `S₂ = Fin.insertNth a false v₂`
        have ⟨hv2n, hGvS, hDvS⟩ := hsub2 his
        have hS2_def : S₂ = Fin.insertNth a false v₂ := by simp [S₂, his]
        refine ⟨S₂, by rw [hS2_def, insertNth_false_wt, hv₂], by rw [hS2_def, insertNth_false_wt, hv₂]; omega, ?_⟩
        have hS2_eq : (Fin.insertNth a false v₂ : Vertex 5) = Fin.insertNth b false v₂ :=
          insertNth_poleLine_false n v₂ hv2n
        have hS2_a : poleCoefV5 Q x (ζ a) a S₂ = poleCoef Q x (ζ a) v₂ := by
          rw [hS2_def]; unfold poleCoefV5
          have h1 : (Fin.insertNth a false v₂ : Vertex 5) a = false := insertNth_apply_same_v5 a v₂
          have h2 : Cube.weight (Fin.insertNth a false v₂ : Vertex 5) < 4 := by
            rw [insertNth_false_wt, hv₂]; omega
          rw [ite_eq_left ⟨h1, h2⟩, removeNth_insertNth_v5]
        have hS2_b : poleCoefV5 Q x (ζ b) b S₂ = poleCoef Q x (ζ b) v₂ := by
          rw [hS2_def, hS2_eq]; unfold poleCoefV5
          have h1 : (Fin.insertNth b false v₂ : Vertex 5) b = false := insertNth_apply_same_v5 b v₂
          have h2 : Cube.weight (Fin.insertNth b false v₂ : Vertex 5) < 4 := by
            rw [insertNth_false_wt, hv₂]; omega
          rw [ite_eq_left ⟨h1, h2⟩, removeNth_insertNth_v5]
        have hS2_L : poleCoefV5 Q x (ζ b) b S₂ / (ζ b - f) - poleCoefV5 Q x (ζ a) a S₂ / (ζ a - f) =
            poleCoef Q x f v₂ * (ζ a - ζ b) / ((ζ a - f) * (ζ b - f)) := by
          rw [hS2_a, hS2_b]
          have hlin (z : K) : poleCoef Q x z v₂ =
              poleCoef Q x f v₂ + (z - f) * eval (poleZ x) (pderiv v₂ (pderiv top4V Q)) := by
            unfold poleCoef; ring
          rw [hlin (ζ a), hlin (ζ b)]
          field_simp [hza, hzb]; ring
        have hStar_lin : poleCoef Q x (ζ a) vStar =
            (ζ a - f) * eval (poleZ x) (pderiv vStar (pderiv top4V Q)) := by
          unfold poleCoef at hGvS ⊢; linear_combination hGvS
        have hS1_L : poleCoefV5 Q x (ζ b) b S₁ / (ζ b - f) - poleCoefV5 Q x (ζ a) a S₁ / (ζ a - f) =
            -eval (poleZ x) (pderiv vStar (pderiv top4V Q)) := by
          rw [hS1_b, hS1_a, hStar_lin, zero_div, zero_sub, mul_div_cancel_left₀ _ hza]
        rw [hS2_L, hS1_L]
        simp only [his, Bool.false_eq_true, ite_false, map_sub, map_mul, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hNm
        intro h0
        apply hNm
        have hclear := congrArg ((eval (poleZ x) (pderiv vStar (pderiv top4V Q)) * (ζ a - f) * (ζ b - f)) * ·) h0
        rw [mul_zero] at hclear
        field_simp [hDvS, hza, hzb] at hclear
        linear_combination hclear
      · -- Subcase (i): `S₂ = Fin.insertNth b false vStar`
        have hS2_def : S₂ = Fin.insertNth b false vStar := by simp [S₂, his]
        have hS2_ab := insertNth_poleLine_true_b n vStar hvStar_n
        have hwtS2 : 2 ≤ Cube.weight S₂ ∧ Cube.weight S₂ < 4 := by
          rw [hS2_def, insertNth_false_wt]; omega
        refine ⟨S₂, hwtS2.1, hwtS2.2, ?_⟩
        have hS2_a : poleCoefV5 Q x (ζ a) a S₂ = 0 := by
          rw [hS2_def]; unfold poleCoefV5; simp [a, b, hS2_ab.1]
        have hS2_b : poleCoefV5 Q x (ζ b) b S₂ = poleCoef Q x (ζ b) vStar := by
          unfold poleCoefV5
          rw [ite_eq_left ⟨by rw [hS2_def]; exact hS2_ab.2.1, hwtS2.2⟩, hS2_def, hS2_ab.2.2]
        rw [hS2_a, hS2_b, hS1_a, hS1_b, zero_div, sub_zero, zero_div, zero_sub]
        simp only [his, ite_true, map_add, map_mul, map_sub, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hNm
        intro h0
        apply hNm
        have hzb' : ζ n.succ - f ≠ 0 := hzb
        have hfrac : (poleCoef Q x (ζ n.succ) vStar / (ζ n.succ - f)) /
            (-(poleCoef Q x (ζ n.castSucc) vStar / (ζ n.castSucc - f))) =
            -(poleCoef Q x (ζ n.succ) vStar * (ζ n.castSucc - f)) /
              (poleCoef Q x (ζ n.castSucc) vStar * (ζ n.succ - f)) := by
          field_simp [hStar_a, hza, hzb']
        rw [hfrac] at h0
        have hprod_ne : poleCoef Q x (ζ n.castSucc) vStar * (ζ n.succ - f) ≠ 0 :=
          mul_ne_zero hStar_a hzb'
        have hclear := congrArg (· * (poleCoef Q x (ζ n.castSucc) vStar * (ζ n.succ - f))) h0
        rw [sub_mul, zero_mul, mul_right_comm, div_mul_cancel₀ _ hprod_ne] at hclear
        unfold poleCoef at hclear
        linear_combination hclear)
  have hlim : poleLim Q x η = ζ := funext hlimη
  -- Build symmetric `K_{2,3}` adjacency `Adj` and discharge `hsolve` via `exists_pairDir_poleLine_n`
  let Adj : Fin 5 → Fin 5 → Prop := fun j l ↦
    ∃ k : Fin 4, ∃ hkn : k ≠ n,
      (j = a ∧ l = faceOf n k) ∨ (j = faceOf n k ∧ l = a) ∨
      (j = b ∧ l = faceOf n k) ∨ (j = faceOf n k ∧ l = b)
  have hsym : ∀ j l, Adj j l → Adj l j := by
    rintro j l ⟨k, hkn, h1 | h2 | h3 | h4⟩
    · exact ⟨k, hkn, Or.inr (Or.inl ⟨h1.2, h1.1⟩)⟩
    · exact ⟨k, hkn, Or.inl ⟨h2.2, h2.1⟩⟩
    · exact ⟨k, hkn, Or.inr (Or.inr (Or.inr ⟨h3.2, h3.1⟩))⟩
    · exact ⟨k, hkn, Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩))⟩
  have hconn : ∀ j l : Fin 5, Relation.ReflTransGen Adj j l :=
    poleLine_k23_conn n Adj hsym fun k hkn ↦ ⟨⟨k, hkn, Or.inl ⟨rfl, rfl⟩⟩, ⟨k, hkn, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
  have hsolve : ∀ j l : Fin 5, Adj j l → ∀ Δ : Vertex 5 → K, ∃ ρ : Vertex 5 → K,
      (∀ V : Vertex 5, 2 ≤ Cube.weight V → (V j = true ∨ V l = true) → ρ V = 0) ∧
      ∀ m, poleM Q x ρ m + poleLim Q x η m * poleN Q x ρ m =
        poleM Q x Δ m + poleLim Q x η m * poleN Q x Δ m := by
    rintro j l ⟨k, hkn, hcase⟩ Δ
    rw [hlim]
    set v := vk k hkn
    have hvkf := hvk_false k hkn
    have hfk := insertNth_poleLine_faceOf_false n k v hkn hvkf
    have hpair_edge (isA : Bool) (hjl : (isA = true ∧ ((j = a ∧ l = faceOf n k) ∨ (j = faceOf n k ∧ l = a))) ∨
        (isA = false ∧ ((j = b ∧ l = faceOf n k) ∨ (j = faceOf n k ∧ l = b)))) :
        ∃ S : Vertex 5, S j = false ∧ S l = false ∧
          poleCoefV5 Q x (ζ b) b S / (ζ b - f) - poleCoefV5 Q x (ζ a) a S / (ζ a - f) ≠ 0 := by
      have htrue_case (hvn : v n = true) (hwt : Cube.weight v < 4) :
          ∃ S : Vertex 5, S j = false ∧ S l = false ∧
            poleCoefV5 Q x (ζ b) b S / (ζ b - f) - poleCoefV5 Q x (ζ a) a S / (ζ a - f) ≠ 0 := by
        have hta := insertNth_poleLine_true_a n v hvn
        have htb := insertNth_poleLine_true_b n v hvn
        have hwta : Cube.weight (Fin.insertNth a false v : Vertex 5) < 4 := by
          rw [insertNth_false_wt]; exact hwt
        have hwtb : Cube.weight (Fin.insertNth b false v : Vertex 5) < 4 := by
          rw [insertNth_false_wt]; exact hwt
        have hLa : poleCoefV5 Q x (ζ b) b (Fin.insertNth a false v) / (ζ b - f) -
            poleCoefV5 Q x (ζ a) a (Fin.insertNth a false v) / (ζ a - f) ≠ 0 := by
          dsimp only [poleCoefV5, a, b]
          rw [ite_eq_right (fun hc ↦ by rw [hta.2.1] at hc; exact absurd hc.1 (by decide)),
            ite_eq_left ⟨hta.1, hwta⟩, hta.2.2, zero_div, zero_sub, neg_ne_zero]
          exact div_ne_zero (hvk_ab k hkn).1 hza
        have hLb : poleCoefV5 Q x (ζ b) b (Fin.insertNth b false v) / (ζ b - f) -
            poleCoefV5 Q x (ζ a) a (Fin.insertNth b false v) / (ζ a - f) ≠ 0 := by
          dsimp only [poleCoefV5, a, b]
          rw [ite_eq_left ⟨htb.2.1, hwtb⟩,
            ite_eq_right (fun hc ↦ by rw [htb.1] at hc; exact absurd hc.1 (by decide)),
            htb.2.2, zero_div, sub_zero]
          exact div_ne_zero (hvk_ab k hkn).2 hzb
        rcases hjl with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨Fin.insertNth a false v, hta.1, hfk.1, hLa⟩
        · exact ⟨Fin.insertNth a false v, hfk.1, hta.1, hLa⟩
        · exact ⟨Fin.insertNth b false v, htb.2.1, hfk.2, hLb⟩
        · exact ⟨Fin.insertNth b false v, hfk.2, htb.2.1, hLb⟩
      rcases hvk_prop k hkn with ⟨hw2, hgv⟩ | ⟨hw23, hvn, _⟩
      · by_cases hvn : v n = true
        · exact htrue_case hvn (by dsimp only [v]; omega)
        · have hvnf : v n = false := by cases h : v n <;> simp_all
          set S : Vertex 5 := Fin.insertNth a false v
          have hSb_eq : S = Fin.insertNth b false v := insertNth_poleLine_false n v hvnf
          have hSa : S a = false := insertNth_apply_same_v5 a v
          have hSb : S b = false := by rw [hSb_eq]; exact insertNth_apply_same_v5 b v
          have hwt : Cube.weight S < 4 := by dsimp only [S]; rw [insertNth_false_wt, hw2]; omega
          have hLne : poleCoefV5 Q x (ζ b) b S / (ζ b - f) - poleCoefV5 Q x (ζ a) a S / (ζ a - f) ≠ 0 := by
            have haS : poleCoefV5 Q x (ζ a) a S = poleCoef Q x (ζ a) v := by
              unfold poleCoefV5; rw [ite_eq_left ⟨hSa, hwt⟩]; dsimp only [S]; rw [removeNth_insertNth_v5]
            have hbS : poleCoefV5 Q x (ζ b) b S = poleCoef Q x (ζ b) v := by
              unfold poleCoefV5; rw [ite_eq_left ⟨hSb, hwt⟩, hSb_eq, removeNth_insertNth_v5]
            rw [haS, hbS]
            have hlin (z : K) : poleCoef Q x z v =
                poleCoef Q x f v + (z - f) * eval (poleZ x) (pderiv v (pderiv top4V Q)) := by
              unfold poleCoef; ring
            rw [hlin (ζ a), hlin (ζ b)]
            have hsimp : (poleCoef Q x f v + (ζ b - f) * eval (poleZ x) (pderiv v (pderiv top4V Q))) / (ζ b - f) -
                (poleCoef Q x f v + (ζ a - f) * eval (poleZ x) (pderiv v (pderiv top4V Q))) / (ζ a - f) =
                poleCoef Q x f v * (ζ a - ζ b) / ((ζ a - f) * (ζ b - f)) := by
              field_simp [hza, hzb]; ring
            rw [hsimp]
            exact div_ne_zero (mul_ne_zero hgv (sub_ne_zero.mpr hζab)) (mul_ne_zero hza hzb)
          rcases hjl with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨S, hSa, hfk.1, hLne⟩
          · exact ⟨S, hfk.1, hSa, hLne⟩
          · exact ⟨S, hSb, hfk.1, hLne⟩
          · exact ⟨S, hfk.1, hSb, hLne⟩
      · exact htrue_case hvn (by dsimp only [v]; omega)
    have hexS : ∃ S : Vertex 5, S j = false ∧ S l = false ∧
        poleCoefV5 Q x (ζ b) b S / (ζ b - f) - poleCoefV5 Q x (ζ a) a S / (ζ a - f) ≠ 0 := by
      rcases hcase with h1 | h2 | h3 | h4
      · exact hpair_edge true (Or.inl ⟨rfl, Or.inl h1⟩)
      · exact hpair_edge true (Or.inl ⟨rfl, Or.inr h2⟩)
      · exact hpair_edge false (Or.inr ⟨rfl, Or.inl h3⟩)
      · exact hpair_edge false (Or.inr ⟨rfl, Or.inr h4⟩)
    obtain ⟨S, hSj, hSl, hw⟩ := hexS
    exact exists_pairDir_poleLine_n n Q x f ζ hζf hα hδn hδne hEb hE1 j l S hSj hSl hw Δ
  have hreg' : ∀ j : Fin 5, tSlope Q x η j ≠ 0 := fun j ↦ by unfold tSlope; rw [hlim]; exact hreg j
  have hres := homogPart_upLim_eq_zero_of_pairs hMA hcross x hA0 hB0 c ord hord hOrd η hN hreg'
    Adj hsolve hconn a
  rwa [hlim] at hres

/-- Helper: extract the pole-chart `G_tot ≠ 0` and `(t₁, t₂)` once from `allDegAlpha Q ≠ 0` and
one generic pole witness `M ≠ 0`. -/
private theorem exists_poleChart_with_t1_t2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) (M : MvPolynomial (Fin 4) K)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hM : eval ![x₀, x₁, x₂, x₃] M ≠ 0) :
    ∃ (G : MvPolynomial (Fin 4) K) (t₁ t₂ : K), G ≠ 0 ∧
      ∀ p : Fin 4 → K, eval p G ≠ 0 →
        GenericPoleTriple Q (genericPoleX0 Q p) (p 0) (p 1) ∧
        eval ![genericPoleX0 Q p, p 0, p 1, p 2] M ≠ 0 ∧
        eval ![p 0, p 1, p 2] (allDegAlpha Q) ≠ 0 ∧
        eval ![p 1, p 2, t₁] (allDegAlpha Q) ≠ 0 ∧
        eval ![p 0, p 1, p 2, t₂] (allDegA Q) ≠ 0 := by
  obtain ⟨G₁, hG₁, hG₁_prop⟩ := exists_genericPole_chart M hgen hM
  obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr hα
  -- `G_α(p) = α(p 1, p 2, b 2)`
  set Gα : MvPolynomial (Fin 4) K := aeval ![X 1, X 2, C (b 2)] (allDegAlpha Q)
  have hGα_ne : Gα ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![0, b 0, b 1, 0]) h0
    rw [map_zero, eval_aeval_eq] at hev
    have harg : (fun i : Fin 3 ↦ eval ![0, b 0, b 1, 0] (![X 1, X 2, C (b 2)] i)) = b := by
      funext i; fin_cases i <;> simp
    rw [harg] at hev; exact hb hev
  -- `H₂(p) = α(p 0, p 1, p 2)`
  set H₂ : MvPolynomial (Fin 4) K := aeval ![X 0, X 1, X 2] (allDegAlpha Q)
  have hH₂_ne : H₂ ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![b 0, b 1, b 2, 0]) h0
    rw [map_zero, eval_aeval_eq] at hev
    have harg : (fun i : Fin 3 ↦ eval ![b 0, b 1, b 2, 0] (![X 0, X 1, X 2] i)) = b := by
      funext i; fin_cases i <;> simp
    rw [harg] at hev; exact hb hev
  -- `G_A(p) = allDegA Q (p 0, p 1, p 2, b 2)` (nonzero since `α(b 0, b 1, b 2) ≠ 0`!)
  set GA : MvPolynomial (Fin 4) K := aeval ![X 0, X 1, X 2, C (b 2)] (allDegA Q)
  have hGA_ne : GA ≠ 0 := by
    intro h0
    have hev0 := congrArg (MvPolynomial.eval ![0, b 0, b 1, 0]) h0
    have hev1 := congrArg (MvPolynomial.eval ![1, b 0, b 1, 0]) h0
    rw [map_zero, eval_aeval_eq] at hev0 hev1
    have harg (c : K) : (fun i : Fin 4 ↦ eval ![c, b 0, b 1, 0] (![X 0, X 1, X 2, C (b 2)] i)) =
        ![c, b 0, b 1, b 2] := by funext i; fin_cases i <;> simp
    rw [harg 0] at hev0; rw [harg 1] at hev1
    have hA_eq (c : K) : eval ![c, b 0, b 1, b 2] (allDegA Q) =
        eval b (allDegAlpha Q) * c + eval b (allDegGamma Q) := by
      have hs : ((![c, b 0, b 1, b 2] : Fin 4 → K) ∘ Fin.succ) = b := by
        funext i; fin_cases i <;> rfl
      simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
    rw [hA_eq 0] at hev0; rw [hA_eq 1] at hev1
    exact hb (by linear_combination hev1 - hev0)
  refine ⟨G₁ * H₂ * Gα * GA, b 2, b 2,
    mul_ne_zero (mul_ne_zero (mul_ne_zero hG₁ hH₂_ne) hGα_ne) hGA_ne, fun p hp ↦ ?_⟩
  rw [map_mul, map_mul, map_mul] at hp
  have hGA_p := (mul_ne_zero_iff.mp hp).2
  have hGα_p := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).2
  have hH₂_p := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).1).2
  have hG₁_p := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).1).1
  obtain ⟨hαp, hMp⟩ := hG₁_prop p hG₁_p
  refine ⟨⟨p 3, hαp, ?_⟩, hMp, ?_, ?_, ?_⟩
  · unfold genericPoleX0; field_simp [hαp]; ring
  · dsimp only [H₂] at hH₂_p; rw [eval_aeval_eq] at hH₂_p
    have harg : (fun i : Fin 3 ↦ eval p (![X 0, X 1, X 2] i)) = ![p 0, p 1, p 2] := by
      funext i; fin_cases i <;> simp
    rwa [harg] at hH₂_p
  · dsimp only [Gα] at hGα_p; rw [eval_aeval_eq] at hGα_p
    have harg : (fun i : Fin 3 ↦ eval p (![X 1, X 2, C (b 2)] i)) = ![p 1, p 2, b 2] := by
      funext i; fin_cases i <;> simp
    rwa [harg] at hGα_p
  · dsimp only [GA] at hGA_p; rw [eval_aeval_eq] at hGA_p
    have harg : (fun i : Fin 4 ↦ eval p (![X 0, X 1, X 2, C (b 2)] i)) = ![p 0, p 1, p 2, b 2] := by
      funext i; fin_cases i <;> simp
    rwa [harg] at hGA_p

/-- Helper: `DA bot ≠ 0`, `E = -f D` on bot/weight-1, and `poleGradE = 0` on weight-3 at a
generic pole point `x`. -/
private theorem polePoint_facts [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0) (hT : ∀ p q r : K, TopPropAt Q p q r)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hα3 : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0) :
    let x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
    let DAb := layeredGradA Q x₀ x₁ x₂ x₃ bot4V
    let DBb := layeredGradB Q x₀ x₁ x₂ x₃ bot4V
    let f := -DBb / DAb
    eval (poleZ x) (pderiv top4V Q) = 0 ∧
    eval (poleZ x) (killVarBT top4V Q) = 0 ∧
    eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0 ∧
    eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ∧
    (∀ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q))) ∧
    (∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q))) := by
  have hMA := hC.multiAffine
  obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  obtain ⟨hDAe, hDBe⟩ := layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen x₃
  have hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0 := hDAe ▸ hα3
  have hbt : (bot4V : Vertex 4) ≠ top4V := by decide
  have hst (k : Fin 4) : singV k ≠ top4V := by revert k; decide
  have hlt (r : Fin 4) : lagW3 r ≠ top4V := by revert r; decide
  refine ⟨by rw [eval_poleZ_pderiv_top hMA]; exact hA0',
    by rw [eval_poleZ_killVar hMA]; exact hB0',
    by rw [eval_poleZ_layeredGradA]; exact hDA, ?_, ?_, ?_⟩
  · rw [eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ hbt]
    field_simp [hDA]
  · intro k
    rw [eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (hst k)]
    have hw1 := weight1_fact_of_rev hC hΔ hW0 hW0R hgen x₃ hDA k
    field_simp [hDA]; linear_combination hw1
  · intro r
    rw [eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (hlt r)]
    have hdiag := eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃
    have hE := poleGradE_eq_zero_of_topPropAt hMA
      (by rw [hdiag.1]; exact hA0')
      (by rw [hdiag.2]; exact hB0')
      (hT (x₀ + 1) x₁ x₂) (hT (x₀ + 2) x₁ x₂) r
    rw [poleGradE_eq_allDeg hMA (by rw [hdiag.1]; exact hA0') (by rw [hdiag.2]; exact hB0') r,
      ← layeredGradB_lagW3 hMA, ← layeredGradA_lagW3 hMA, ← hDAe, ← hDBe] at hE
    field_simp [hDA]; linear_combination hE

/-- Helper: finalize `False` from `wronskian1 Q = 0` + `topAt c Q = 0` (exact end of `World2S2TCorMain`). -/
private theorem false_of_topAt_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (c : K) (hFc : topAt c Q = 0) : False := by
  have hdec := eq_killVarBT_add_X_mul_pderiv (hC.multiAffine top4V)
  have hkill : killVarBT top4V Q = -(C c * pderiv top4V Q) := by
    unfold topAt at hFc; linear_combination hFc
  have hQ : Q = (X top4V - C c) * pderiv top4V Q := by
    calc Q = killVarBT top4V Q + X top4V * pderiv top4V Q := hdec
      _ = (X top4V - C c) * pderiv top4V Q := by rw [hkill]; ring
  rcases hC.irreducible.isUnit_or_isUnit hQ with hu | hu
  · obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h := congrArg (MvPolynomial.eval (fun _ ↦ c)) hw
    simp at h
  · obtain ⟨r, -, hr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hu
    have hdeg0 : Q.degreeOf bot4V = 0 := by
      rw [hQ, hr]
      have h1 := degreeOf_mul_le bot4V (X top4V - C c : MvPolynomial (Vertex 4) K) (C r)
      have h2 := degreeOf_sub_le bot4V (X top4V : MvPolynomial (Vertex 4) K) (C c)
      have h3 : (X top4V : MvPolynomial (Vertex 4) K).degreeOf bot4V = 0 :=
        MvPolynomial.degreeOf_X_of_ne (by decide)
      rw [h3, degreeOf_C] at h2; rw [degreeOf_C] at h1; omega
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport bot4V)) hdeg0

/-- Helper: `homogPartBT 1 (shiftPolyBT (poleZ ![x₁, x₂, x₃, ζ]) (topAt c Q)) = 0` gives
`eval ![x₂, x₃, ζ] (wronskian1 Q) = 0` when `A(x₁, x₂, x₃, ζ) ≠ 0` and `α(x₂, x₃, ζ) ≠ 0`. -/
private theorem wronskian1_of_homogPart1_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x₁ x₂ x₃ ζ : K}
    (hA : eval ![x₁, x₂, x₃, ζ] (allDegA Q) ≠ 0)
    (hα' : eval ![x₂, x₃, ζ] (allDegAlpha Q) ≠ 0)
    (hH1 : homogPartBT 1 (shiftPolyBT (poleZ ![x₁, x₂, x₃, ζ])
      (topAt (-eval ![x₂, x₃, ζ] (allDegBeta Q) / eval ![x₂, x₃, ζ] (allDegAlpha Q)) Q)) = 0) :
    eval ![x₂, x₃, ζ] (wronskian1 Q) = 0 := by
  have hsum := sum_layer_pderiv_splitProfX_eq_wronskian hMA hΔ 1 (x := ![x₁, x₂, x₃, ζ]) hα'
  have hzero : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 1),
      eval (splitProfX Q ![x₁, x₂, x₃, ζ]) (pderiv v Q)) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hw : Cube.weight v = 2 := by
      have h := (Finset.mem_filter.mp hv).2; revert v h; decide
    have hvt : v ≠ top4V := fun h ↦ by rw [h] at hw; exact absurd hw (by decide)
    rw [splitProfX_eq_update_poleZ, ← eval_pderiv_topAt_poleZ hMA _ _ v hvt]
    exact eval_pderiv_eq_zero_of_homogPartBT_one hH1 v
  rw [hzero, mul_zero] at hsum
  exact (mul_eq_zero.mp hsum.symm).resolve_left hA

/-- Helper: `poleCoef Q x f v ≠ 0` from `DA bot * DB v - DB bot * DA v ≠ 0`. -/
private theorem poleCoef_ne_zero_of_g_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x₀ x₁ x₂ x₃ : K} {v : Vertex 4} (hvt : v ≠ top4V)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hg : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v ≠ 0) :
    poleCoef Q ![x₀, x₁, x₂, x₃]
      (-layeredGradB Q x₀ x₁ x₂ x₃ bot4V / layeredGradA Q x₀ x₁ x₂ x₃ bot4V) v ≠ 0 := by
  unfold poleCoef
  rw [eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ hvt]
  intro h0
  apply hg
  have key : layeredGradA Q x₀ x₁ x₂ x₃ bot4V *
      (layeredGradB Q x₀ x₁ x₂ x₃ v +
        (-layeredGradB Q x₀ x₁ x₂ x₃ bot4V / layeredGradA Q x₀ x₁ x₂ x₃ bot4V) *
          layeredGradA Q x₀ x₁ x₂ x₃ v) =
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v := by
    field_simp [hDA]; ring
  rw [← key, h0, mul_zero]

/-- Helper: `topProfile x₁ x₂ x₃ y 0` as a polynomial in `p : Fin 4 → K` for fixed `y : Fin 4 → K`. -/
private def topProfileSub4 (y : Fin 4 → K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  if Cube.weight v = 0 then X 0
  else if Cube.weight v = 1 then X 1
  else if Cube.weight v = 2 then X 2
  else if Cube.weight v = 3 then C (y (GlobalO1LevelIdeal.lagW3Idx v))
  else 0

private theorem eval_topProfileSub4 (p : Fin 4 → K) (y : Fin 4 → K) (v : Vertex 4) :
    eval p (topProfileSub4 y v) = topProfile (p 0) (p 1) (p 2) y 0 v := by
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  unfold topProfileSub4 topProfile
  rcases hcases with h | h | h | h | h <;> simp [h]

private theorem eq_topProfile_update_top (P : Vertex 4 → K) (q r : K)
    (h1 : ∀ v, Cube.weight v = 1 → P v = q) (h2 : ∀ v, Cube.weight v = 2 → P v = r) :
    update P top4V 0 = topProfile (P bot4V) q r (fun i ↦ P (lagW3 i)) 0 := by
  funext v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  unfold topProfile
  rcases hcases with h | h | h | h | h
  · have hb : v = bot4V := (by decide : ∀ v : Vertex 4, Cube.weight v = 0 → v = bot4V) v h
    subst hb; simp [(by decide : (bot4V : Vertex 4) ≠ top4V), (by decide : Cube.weight (bot4V : Vertex 4) = 0)]
  · have hvt : v ≠ top4V := fun ht ↦ by rw [ht] at h; exact absurd h (by decide)
    simp [hvt, h, h1 v h]
  · have hvt : v ≠ top4V := fun ht ↦ by rw [ht] at h; exact absurd h (by decide)
    simp [hvt, h, h2 v h]
  · have hex : ∃ i : Fin 4, v = lagW3 i :=
      (by decide : ∀ v : Vertex 4, Cube.weight v = 3 → ∃ i : Fin 4, v = lagW3 i) v h
    obtain ⟨i, rfl⟩ := hex
    have hvt : lagW3 i ≠ top4V := by revert i; decide
    have hwt : Cube.weight (lagW3 i) = 3 := by revert i; decide
    have hidx : GlobalO1LevelIdeal.lagW3Idx (lagW3 i) = i := by revert i; decide
    simp [hvt, hwt, hidx]
  · have ht : v = top4V := (by decide : ∀ v : Vertex 4, Cube.weight v = 4 → v = top4V) v h
    subst ht; simp [(by decide : Cube.weight (top4V : Vertex 4) = 4)]

private theorem topAt_eq_zero_of_topPropAt_const [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r) {c : K}
    (hc : ∀ u : Fin 3 → K, eval u (allDegBeta Q) = -c * eval u (allDegAlpha Q))
    (P : Vertex 4 → K) (q r : K) (h1 : ∀ v, Cube.weight v = 1 → P v = q)
    (h2 : ∀ v, Cube.weight v = 2 → P v = r) :
    eval P (topAt c Q) = 0 := by
  let sub3 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
    if Cube.weight v = 0 then C (P bot4V)
    else if Cube.weight v = 1 then X 0
    else if Cube.weight v = 2 then X 1
    else if Cube.weight v = 3 then C (P (lagW3 (GlobalO1LevelIdeal.lagW3Idx v)))
    else 0
  have hsub3_ev (u : Fin 3 → K) (v : Vertex 4) :
      eval u (sub3 v) = topProfile (P bot4V) (u 0) (u 1) (fun i ↦ P (lagW3 i)) 0 v := by
    have hle := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    dsimp only [sub3]; unfold topProfile
    rcases hcases with h | h | h | h | h <;> simp [h]
  have hpoly : aeval sub3 (topAt c Q) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun u hu ↦ ?_
    rw [eval_aeval_eq]
    have harg : (fun v ↦ eval u (sub3 v)) =
        topProfile (P bot4V) (u 0) (u 1) (fun i ↦ P (lagW3 i)) 0 := funext (hsub3_ev u)
    rw [harg]
    have hu_eq : ![u 0, u 1, u 2] = u := by funext i; fin_cases i <;> rfl
    have hcv : -eval ![u 0, u 1, u 2] (allDegBeta Q) / eval ![u 0, u 1, u 2] (allDegAlpha Q) = c := by
      rw [hu_eq, hc u]; field_simp [hu]
    rw [← hcv]
    refine topAt_eq_zero_of_topPropAt hMA hΔ (fun b ↦ hT b (u 0) (u 1)) (by rwa [hu_eq]) _ ?_ ?_
    · intro v hv; unfold topProfile; simp [hv]
    · intro v hv; unfold topProfile; simp [hv]
  have hev := congrArg (MvPolynomial.eval ![q, r, 0]) hpoly
  rw [map_zero, eval_aeval_eq] at hev
  have harg : (fun v ↦ eval ![q, r, 0] (sub3 v)) = update P top4V 0 := by
    rw [eq_topProfile_update_top P q r h1 h2]
    funext v; rw [hsub3_ev]; simp
  rw [harg] at hev
  have h0 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) (shiftPolyBT_topAt_update_top hMA c P 0)
  rw [eval_shiftPolyBT, eval_shiftPolyBT] at h0
  simp only [Pi.zero_apply, zero_add] at h0
  exact h0.symm.trans hev

/-- `Bit(n) = 0` at every generic pole point. -/
def PoleLineBitZero (Q : MvPolynomial (Vertex 4) K) (n : Fin 4) : Prop :=
  (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
    ∀ v : Vertex 4, Cube.weight v = 2 → v n = true →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v = 0) ∧
  (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
    ∀ v : Vertex 4, (Cube.weight v = 2 ∨ Cube.weight v = 3) → v n = true →
      layeredGradA Q x₀ x₁ x₂ x₃ v = 0)

set_option maxHeartbeats 1600000 in
/-- **Case 1 exclusion (`PoleLineBitZero Q n`):** Every single-pole-line `Q` with `Bit(n) = 0`
(uniformly for all `n : Fin 4`) gives `False`. -/
theorem false_of_singlePoleLine_branch1 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    (n : Fin 4)
    (hδn_all : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0)
    (hBit0 : PoleLineBitZero Q n)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (hg : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hδne : ∀ k : Fin 4, k ≠ n → layeredGradA Q x₀ x₁ x₂ x₃ (singV k) ≠ 0) :
    False := by
  classical
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  set a := n.castSucc
  set Mg : MvPolynomial (Fin 4) K := layeredGradAPoly Q bot4V * layeredGradBPoly Q v₂ -
    layeredGradBPoly Q bot4V * layeredGradAPoly Q v₂
  set Mtot : MvPolynomial (Fin 4) K := Mg * ∏ k ∈ Finset.univ.erase n, layeredGradAPoly Q (singV k)
  have hMtot : eval ![x₀, x₁, x₂, x₃] Mtot ≠ 0 := by
    dsimp only [Mtot, Mg]; rw [map_mul, map_sub, map_mul, map_mul, map_prod]
    simp only [eval_layeredGradAPoly, eval_layeredGradBPoly]
    exact mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr fun k hk ↦ hδne k (Finset.mem_erase.mp hk).1)
  obtain ⟨G, t₁, t₂, hG_ne, hG_prop⟩ := exists_poleChart_with_t1_t2 hα Mtot hgen hMtot
  -- Extract Branch-1 data at any good `p`
  have hgood_p (p : Fin 4 → K) (hp : eval p G ≠ 0) :
      let x : Fin 4 → K := ![genericPoleX0 Q p, p 0, p 1, p 2]
      let f := -layeredGradB Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V /
        layeredGradA Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V
      eval (poleZ x) (pderiv top4V Q) = 0 ∧
      eval (poleZ x) (killVarBT top4V Q) = 0 ∧
      eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0 ∧
      eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) = 0 ∧
      (∀ k : Fin 4, k ≠ n → eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) ≠ 0) ∧
      eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
        -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ∧
      (∀ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
        -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q))) ∧
      (∀ v : Vertex 4, (Cube.weight v = 2 ∨ Cube.weight v = 3) → v n = true →
        eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0) ∧
      (∀ v : Vertex 4, (Cube.weight v = 2 ∨ Cube.weight v = 3) → v n = true →
        eval (poleZ x) (pderiv v (killVarBT top4V Q)) = 0) ∧
      poleCoef Q x f v₂ ≠ 0 ∧
      eval ![p 1, p 2, t₁] (allDegAlpha Q) ≠ 0 ∧
      eval ![p 0, p 1, p 2, t₂] (allDegA Q) ≠ 0 := by
    obtain ⟨hgp, hMp, hα3, hαt1, hAt2⟩ := hG_prop p hp
    dsimp only [Mtot, Mg] at hMp; rw [map_mul, map_sub, map_mul, map_mul, map_prod] at hMp
    simp only [eval_layeredGradAPoly, eval_layeredGradBPoly] at hMp
    have hgp_g := (mul_ne_zero_iff.mp hMp).1
    have hgp_δ (k : Fin 4) (hkn : k ≠ n) := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hMp).2 k
      (Finset.mem_erase.mpr ⟨hkn, Finset.mem_univ k⟩)
    obtain ⟨hA0, hB0, hDAb, hEb, hE1, hE3⟩ := polePoint_facts hC hΔ hW0 hW0R hT hgp hα3
    have hDAb' : layeredGradA Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V ≠ 0 := by
      rwa [eval_poleZ_layeredGradA] at hDAb
    refine ⟨hA0, hB0, hDAb, by rw [eval_poleZ_layeredGradA]; exact hδn_all _ _ _ (p 2) hgp,
      fun k hkn ↦ by rw [eval_poleZ_layeredGradA]; exact hgp_δ k hkn,
      hEb, hE1, ?_, ?_,
      poleCoef_ne_zero_of_g_ne_zero hMA (fun h ↦ by rw [h] at hv₂; exact absurd hv₂ (by decide)) hDAb' hgp_g,
      hαt1, hAt2⟩
    · intro v hw hvn; rw [eval_poleZ_layeredGradA]; exact hBit0.2 _ _ _ (p 2) hgp v hw hvn
    · intro v hw hvn
      have hvt : v ≠ top4V := fun ht ↦ by rw [ht] at hw; rcases hw with h2 | h3 <;> exact absurd (by assumption) (by decide)
      have hDv0 : layeredGradA Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) v = 0 :=
        hBit0.2 _ _ _ (p 2) hgp v hw hvn
      rcases hw with h2 | h3
      · rw [eval_poleZ_layeredGradB hMA _ _ _ _ _ hvt]
        have hg0 := hBit0.1 _ _ _ (p 2) hgp v h2 hvn
        rw [hDv0, mul_zero, sub_zero] at hg0
        exact (mul_eq_zero.mp hg0).resolve_left hDAb'
      · have hex : ∃ r : Fin 4, v = lagW3 r :=
          (by decide : ∀ v : Vertex 4, Cube.weight v = 3 → ∃ r : Fin 4, v = lagW3 r) v h3
        obtain ⟨r, rfl⟩ := hex
        rw [hE3 r, eval_poleZ_layeredGradA, hDv0, mul_zero]
  -- Step 1: `wronskian1 Q = 0`
  have hW1 : wronskian1 Q = 0 := by
    have hW1_pt (p : Fin 4 → K) (hp : eval p G ≠ 0) (ζs : K) :
        eval ![p 1, p 2, ζs] (wronskian1 Q) = 0 := by
      obtain ⟨hA0, hB0, hDAb, hδn, hδne', hEb, hE1, hBitD, hBitE, hg_p, hαt1, hAt2⟩ := hgood_p p hp
      set x : Fin 4 → K := ![genericPoleX0 Q p, p 0, p 1, p 2]
      set f := -layeredGradB Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V /
        layeredGradA Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V
      set q1 : MvPolynomial (Fin 1) K := aeval ![C (p 1), C (p 2), (X 0 : MvPolynomial (Fin 1) K)] (allDegAlpha Q)
      set q2 : MvPolynomial (Fin 1) K := aeval ![C (p 0), C (p 1), C (p 2), (X 0 : MvPolynomial (Fin 1) K)] (allDegA Q)
      set q3 : MvPolynomial (Fin 1) K := (X 0 : MvPolynomial (Fin 1) K) - C f
      have hq1 : q1 ≠ 0 := fun h0 ↦ hαt1 (by
        have := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ t₁)) h0
        rw [map_zero, eval_aeval_eq] at this
        have harg : (fun i : Fin 3 ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ t₁)
            (![C (p 1), C (p 2), (X 0 : MvPolynomial (Fin 1) K)] i)) = ![p 1, p 2, t₁] := by
          funext i; fin_cases i <;> simp
        rwa [harg] at this)
      have hq2 : q2 ≠ 0 := fun h0 ↦ hAt2 (by
        have := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ t₂)) h0
        rw [map_zero, eval_aeval_eq] at this
        have harg : (fun i : Fin 4 ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ t₂)
            (![C (p 0), C (p 1), C (p 2), (X 0 : MvPolynomial (Fin 1) K)] i)) = ![p 0, p 1, p 2, t₂] := by
          funext i; fin_cases i <;> simp
        rwa [harg] at this)
      have hq3 : q3 ≠ 0 := fun h0 ↦ by
        have := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ f + 1)) h0
        simp [q3] at this
      set Wp : MvPolynomial (Fin 1) K := aeval ![C (p 1), C (p 2), (X 0 : MvPolynomial (Fin 1) K)] (wronskian1 Q)
      have hWp0 : Wp = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero (mul_ne_zero hq1 hq2) hq3)
          fun z hz ↦ ?_
        rw [map_mul, map_mul] at hz
        have hz3 : z 0 ≠ f := sub_ne_zero.mp (by simpa [q3] using (mul_ne_zero_iff.mp hz).2)
        have hz1 : eval ![p 1, p 2, z 0] (allDegAlpha Q) ≠ 0 := by
          have h := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hz).1).1
          dsimp only [q1] at h; rw [eval_aeval_eq] at h
          have harg : (fun i : Fin 3 ↦ eval z (![C (p 1), C (p 2), X 0] i)) = ![p 1, p 2, z 0] := by
            funext i; fin_cases i <;> simp
          rwa [harg] at h
        have hz2 : eval ![p 0, p 1, p 2, z 0] (allDegA Q) ≠ 0 := by
          have h := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hz).1).2
          dsimp only [q2] at h; rw [eval_aeval_eq] at h
          have harg : (fun i : Fin 4 ↦ eval z (![C (p 0), C (p 1), C (p 2), X 0] i)) = ![p 0, p 1, p 2, z 0] := by
            funext i; fin_cases i <;> simp
          rwa [harg] at h
        obtain ⟨η, hN, hlimη⟩ := exists_eta_poleLine_branch1 n Q x f (fun _ ↦ z 0)
          (fun _ ↦ hz3) rfl hDAb hδn hδne' hEb hE1 hBitD hBitE v₂ hv₂ hg_p
        have hlim : poleLim Q x η = fun _ ↦ z 0 := funext hlimη
        set c := -eval ![p 1, p 2, z 0] (allDegBeta Q) / eval ![p 1, p 2, z 0] (allDegAlpha Q)
        have hOrd : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
            (∀ v, Cube.weight v = 2 → P v = x 3) → ∀ m < 1, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0 := by
          intro P h1 h2 m hm
          have hm0 : m = 0 := by omega
          subst hm0
          exact homogPart_zero_shift_eq_zero _ P
            (topAt_eq_zero_of_topPropAt hMA hΔ (fun b ↦ hT b (p 1) (p 2)) hz1 P h1 h2)
        have hreg : ∀ j : Fin 5, tSlope Q x η j ≠ 0 := fun j ↦ by
          unfold tSlope; rw [hlim, upLim_const, eval_poleZ_pderiv_top hMA]; exact hz2
        have hH1 := homogPart_upLim_eq_zero_of_pairs hMA hcross x hA0 hB0 c 1 le_rfl hOrd η hN hreg
          (fun _ _ ↦ True) (fun j l _ Δ ↦ by
            rw [hlim]
            have hNM := poleNM_eq_ab_of_bitZero n Q x hδn (by rw [hE1 n, hδn, mul_zero]) hBitD hBitE Δ
            obtain ⟨ρ, hρ2, hρeq⟩ := exists_branch1Dir_poleLine_n n Q x f (fun _ ↦ z 0)
              (fun _ ↦ hz3) rfl hDAb hδn hδne' hEb hE1 Δ hNM.1 hNM.2
            exact ⟨ρ, fun S hS _ ↦ hρ2 S hS, hρeq⟩)
          (fun j l ↦ Relation.ReflTransGen.single trivial) a
        rw [hlim, upLim_const] at hH1
        dsimp only [Wp]; rw [eval_aeval_eq]
        have harg : (fun i : Fin 3 ↦ eval z (![C (p 1), C (p 2), X 0] i)) = ![p 1, p 2, z 0] := by
          funext i; fin_cases i <;> simp
        rw [harg]
        exact wronskian1_of_homogPart1_zero hMA hΔ hz2 hz1 hH1
      have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ ζs)) hWp0
      rw [map_zero, eval_aeval_eq] at hev
      have harg : (fun i : Fin 3 ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ ζs)
          (![C (p 1), C (p 2), (X 0 : MvPolynomial (Fin 1) K)] i)) = ![p 1, p 2, ζs] := by
        funext i; fin_cases i <;> simp
      rwa [harg] at hev
    refine MvPolynomial.funext fun u ↦ ?_
    rw [map_zero]
    set W4 : MvPolynomial (Fin 4) K := aeval ![X 1, X 2, C (u 2)] (wronskian1 Q)
    have hW4 : W4 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun p hp ↦ by
      dsimp only [W4]; rw [eval_aeval_eq]
      have harg : (fun i : Fin 3 ↦ eval p (![X 1, X 2, C (u 2)] i)) = ![p 1, p 2, u 2] := by
        funext i; fin_cases i <;> simp
      rw [harg]; exact hW1_pt p hp (u 2)
    have hev := congrArg (MvPolynomial.eval ![0, u 0, u 1, 0]) hW4
    rw [map_zero, eval_aeval_eq] at hev
    have harg : (fun i : Fin 3 ↦ eval ![0, u 0, u 1, 0] (![X 1, X 2, C (u 2)] i)) = u := by
      funext i; fin_cases i <;> simp
    rwa [harg] at hev
  -- Step 2: `topAt c Q = 0` by induction on `k`
  have hW2 := wronskian2_eq_zero_of_topPropAt hMA hT
  obtain ⟨c, hβ⟩ := const_phi_of_all_wronskians_zero hα hW0 hW1 hW2
  have hc : ∀ u : Fin 3 → K, eval u (allDegBeta Q) = -c * eval u (allDegAlpha Q) := fun u ↦ by
    rw [hβ]; simp
  have hOrd : ∀ k : ℕ, ∀ (P : Vertex 4 → K) (q r : K), (∀ v, Cube.weight v = 1 → P v = q) →
      (∀ v, Cube.weight v = 2 → P v = r) →
        ∀ m < k, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ m hm; omega
    | succ k ih =>
      intro P q r h1 h2 m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact ih P q r h1 h2 m hlt
      · subst heq
        by_cases hm0 : m = 0
        · subst hm0
          exact homogPart_zero_shift_eq_zero _ P
            (topAt_eq_zero_of_topPropAt_const hMA hα hΔ hT hc P q r h1 h2)
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          -- Stage 1: for each good `p`, kill `homogPartBT m` for all `y : Fin 4 → K`
          have hstage1 (p : Fin 4 → K) (hp : eval p G ≠ 0) (y : Fin 4 → K) :
              homogPartBT m (shiftPolyBT (topProfile (p 0) (p 1) (p 2) y 0) (topAt c Q)) = 0 := by
            obtain ⟨hA0, hB0, hDAb, hδn, hδne', hEb, hE1, hBitD, hBitE, hg_p, _, hAt2⟩ := hgood_p p hp
            set x : Fin 4 → K := ![genericPoleX0 Q p, p 0, p 1, p 2]
            set f := -layeredGradB Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V /
              layeredGradA Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V
            let subY : Fin 5 → Vertex 4 → MvPolynomial (Fin 4) K := fun j v ↦
              aeval (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 4) K) X (X n)) (upLimPoly5 x a j v)
            have hsubY_ev (j : Fin 5) (y' : Fin 4 → K) (v : Vertex 4) :
                eval y' (subY j v) = upLim Q x (Fin.insertNth a (y' n) y') j v := by
              dsimp only [subY]; rw [eval_aeval_eq]
              have harg : (fun i : Fin 5 ↦ MvPolynomial.eval y'
                  (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 4) K) X (X n) i)) =
                  Fin.snoc y' (y' n) := by
                funext i; refine Fin.lastCases ?_ (fun r' ↦ ?_) i
                · simp only [Fin.snoc_last, eval_X]
                · simp only [Fin.snoc_castSucc, eval_X]
              rw [harg, eval_upLimPoly5]
            set Pj : Fin 5 → MvPolynomial (Fin 4) K := fun j ↦ aeval (subY j) (pderiv top4V Q)
            have hPj_ne (j : Fin 5) : Pj j ≠ 0 := by
              intro h0
              have hev := congrArg (MvPolynomial.eval (fun _ ↦ t₂)) h0
              rw [map_zero, eval_aeval_eq] at hev
              have hprof : (fun v ↦ eval (fun _ ↦ t₂) (subY j v)) = poleZ ![p 0, p 1, p 2, t₂] := by
                funext v; rw [hsubY_ev]
                have hconst : Fin.insertNth a t₂ (fun _ : Fin 4 ↦ t₂) = fun _ : Fin 5 ↦ t₂ := by
                  funext i; by_cases hi : i = a
                  · subst hi; simp
                  · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hi; simp
                rw [hconst, upLim_const]; rfl
              rw [hprof, eval_poleZ_pderiv_top hMA] at hev
              exact hAt2 hev
            set U₁ : MvPolynomial (Fin 4) K :=
              (∏ r' : Fin 4, (X r' - C f)) * ∏ j : Fin 5, Pj j
            have hU1_ne : U₁ ≠ 0 :=
              mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r' _ h0 ↦ by
                have := congrArg (MvPolynomial.eval (fun _ ↦ f + 1)) h0; simp at this)
                (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j)
            have hdens := homogPart_shift_eq_zero_of_dense (topAt c Q) m (subY a) U₁ hU1_ne
              (fun y' hy' ↦ by
                rw [map_mul, map_prod, map_prod] at hy'
                have hy_f (r' : Fin 4) : y' r' ≠ f :=
                  sub_ne_zero.mp (by simpa using Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hy').1 r' (Finset.mem_univ r'))
                have hζf (j : Fin 5) : (Fin.insertNth a (y' n) y' : Fin 5 → K) j ≠ f := by
                  by_cases hj : j = a
                  · subst hj; simpa using hy_f n
                  · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hj; simpa using hy_f r'
                have hζab : (Fin.insertNth a (y' n) y' : Fin 5 → K) a =
                    (Fin.insertNth a (y' n) y' : Fin 5 → K) n.succ := by
                  rw [Fin.insertNth_apply_same, ← succAbove_castSucc_self n, Fin.insertNth_apply_succAbove]
                obtain ⟨η, hN, hlimη⟩ := exists_eta_poleLine_branch1 n Q x f (Fin.insertNth a (y' n) y')
                  hζf hζab hDAb hδn hδne' hEb hE1 hBitD hBitE v₂ hv₂ hg_p
                have hlim : poleLim Q x η = Fin.insertNth a (y' n) y' := funext hlimη
                have hreg (j : Fin 5) : tSlope Q x η j ≠ 0 := by
                  unfold tSlope; rw [hlim]
                  have hj := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hy').2 j (Finset.mem_univ j)
                  dsimp only [Pj] at hj; rw [eval_aeval_eq] at hj
                  rwa [show (fun v ↦ eval y' (subY j v)) = upLim Q x (Fin.insertNth a (y' n) y') j from
                    funext (hsubY_ev j y')] at hj
                have hres := homogPart_upLim_eq_zero_of_pairs hMA hcross x hA0 hB0 c m hm1
                  (fun P' h1' h2' ↦ ih P' (x 2) (x 3) h1' h2') η hN hreg
                  (fun _ _ ↦ True) (fun j l _ Δ ↦ by
                    rw [hlim]
                    have hNM := poleNM_eq_ab_of_bitZero n Q x hδn (by rw [hE1 n, hδn, mul_zero]) hBitD hBitE Δ
                    obtain ⟨ρ, hρ2, hρeq⟩ := exists_branch1Dir_poleLine_n n Q x f
                      (Fin.insertNth a (y' n) y') hζf hζab hDAb hδn hδne' hEb hE1 Δ hNM.1 hNM.2
                    exact ⟨ρ, fun S hS _ ↦ hρ2 S hS, hρeq⟩)
                  (fun j l ↦ Relation.ReflTransGen.single trivial) a
                rw [hlim] at hres
                rwa [show (fun v ↦ eval y' (subY a v)) = upLim Q x (Fin.insertNth a (y' n) y') a from
                  funext (hsubY_ev a y')]) y
            have heq_prof : (fun v ↦ eval y (subY a v)) = topProfile (p 0) (p 1) (p 2) y 0 := by
              funext v; rw [hsubY_ev, upLim_insertNth_self]; rfl
            rwa [heq_prof] at hdens
          -- Stage 2: cancel `G ≠ 0` on `p : Fin 4 → K`
          set yP : Fin 4 → K := fun i ↦ P (lagW3 i)
          have hstage2 := homogPart_shift_eq_zero_of_dense (topAt c Q) m (topProfileSub4 yP) G hG_ne
            (fun p hp ↦ by
              rw [show (fun v ↦ eval p (topProfileSub4 yP v)) = topProfile (p 0) (p 1) (p 2) yP 0 from
                funext (eval_topProfileSub4 p yP)]
              exact hstage1 p hp yP) ![P bot4V, q, r, 0]
          rw [show (fun v ↦ eval ![P bot4V, q, r, 0] (topProfileSub4 yP v)) =
            topProfile (P bot4V) q r yP 0 from funext (eval_topProfileSub4 ![P bot4V, q, r, 0] yP),
            ← eq_topProfile_update_top P q r h1 h2, shiftPolyBT_topAt_update_top hMA c P 0] at hstage2
          exact hstage2
  have hFc : topAt c Q = 0 := by
    by_contra hne0
    obtain ⟨d, hd⟩ := exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero 0 hne0)
    exact hd (hOrd (d + 1) 0 0 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) d (by omega))
  exact false_of_topAt_eq_zero hC c hFc

/-- Helper: linear polynomial `C e + X idx * C d` is nonzero whenever `e + f * d ≠ 0 ∨ d ≠ 0`. -/
private theorem linV_ne_zero {σ : Type*} (e d f : K) (idx : σ) (h : e + f * d ≠ 0 ∨ d ≠ 0) :
    (C e + X idx * C d : MvPolynomial σ K) ≠ 0 := by
  intro h0
  rcases h with hg | hd
  · have := congrArg (MvPolynomial.eval (fun _ : σ ↦ f)) h0
    simp only [map_zero, map_add, map_mul, eval_C, eval_X] at this
    exact hg this
  · have h1 := congrArg (MvPolynomial.eval (fun _ : σ ↦ (1 : K))) h0
    have h2 := congrArg (MvPolynomial.eval (fun _ : σ ↦ (0 : K))) h0
    simp only [map_zero, map_add, map_mul, eval_C, eval_X, one_mul, zero_mul, add_zero] at h1 h2
    exact hd (by linear_combination h1 - h2)

set_option maxHeartbeats 3200000 in
/-- **Case 2 exclusion (`¬ PoleLineBitZero Q n`, not star-collapsed):** Every non-star-collapsed
single-pole-line `Q` with `Bit(n) ≠ 0` (uniformly for all `n : Fin 4`) gives `False`. -/
theorem false_of_singlePoleLine_pairGraph [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    (n : Fin 4)
    (hδn_all : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0)
    -- Simultaneous witness point on `GenericPoleTriple`
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hδne : ∀ k : Fin 4, k ≠ n → layeredGradA Q x₀ x₁ x₂ x₃ (singV k) ≠ 0)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (hg₂ : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (vStar : Vertex 4) (hvStar_wt : Cube.weight vStar = 2 ∨ Cube.weight vStar = 3)
    (hvStar_n : vStar n = true)
    (isSub1 : Bool)
    (hsub1 : isSub1 = true → Cube.weight vStar = 2 ∧
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ vStar -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ vStar ≠ 0)
    (hsub2 : isSub1 = false → v₂ n = false ∧
      (∀ y₀ y₁ y₂ y₃ : K, GenericPoleTriple Q y₀ y₁ y₂ →
        layeredGradA Q y₀ y₁ y₂ y₃ bot4V * layeredGradB Q y₀ y₁ y₂ y₃ vStar -
          layeredGradB Q y₀ y₁ y₂ y₃ bot4V * layeredGradA Q y₀ y₁ y₂ y₃ vStar = 0) ∧
      layeredGradA Q x₀ x₁ x₂ x₃ vStar ≠ 0)
    (vk : ∀ k : Fin 4, k ≠ n → Vertex 4)
    (hvk_false : ∀ k (hkn : k ≠ n), vk k hkn k = false)
    (hvk_wit : ∀ k (hkn : k ≠ n),
      (Cube.weight (vk k hkn) = 2 ∧
        layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ (vk k hkn) -
          layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ (vk k hkn) ≠ 0) ∨
      ((Cube.weight (vk k hkn) = 2 ∨ Cube.weight (vk k hkn) = 3) ∧
        vk k hkn n = true ∧ layeredGradA Q x₀ x₁ x₂ x₃ (vk k hkn) ≠ 0)) :
    False := by
  classical
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  set a := n.castSucc
  set b := n.succ
  let MgOf (v : Vertex 4) : MvPolynomial (Fin 4) K :=
    layeredGradAPoly Q bot4V * layeredGradBPoly Q v -
      layeredGradBPoly Q bot4V * layeredGradAPoly Q v
  let Mstar : MvPolynomial (Fin 4) K :=
    if isSub1 then MgOf vStar else layeredGradAPoly Q vStar
  let Mvk (k : Fin 4) : MvPolynomial (Fin 4) K :=
    if hkn : k ≠ n then
      if Cube.weight (vk k hkn) = 2 ∧
          layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ (vk k hkn) -
            layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ (vk k hkn) ≠ 0 then
        MgOf (vk k hkn)
      else layeredGradAPoly Q (vk k hkn)
    else 1
  set Mtot : MvPolynomial (Fin 4) K :=
    MgOf v₂ * Mstar * (∏ k ∈ Finset.univ.erase n, layeredGradAPoly Q (singV k)) *
      ∏ k : Fin 4, Mvk k
  have hMtot : eval ![x₀, x₁, x₂, x₃] Mtot ≠ 0 := by
    dsimp only [Mtot]
    rw [map_mul, map_mul, map_mul, map_prod, map_prod]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · dsimp only [MgOf]; rw [map_sub, map_mul, map_mul]
      simp only [eval_layeredGradAPoly, eval_layeredGradBPoly]; exact hg₂
    · dsimp only [Mstar]; cases his : isSub1
      · simp only [Bool.false_eq_true, ite_false, eval_layeredGradAPoly]; exact (hsub2 his).2.2
      · simp only [ite_true, MgOf, map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly]
        exact (hsub1 his).2
    · refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      rw [eval_layeredGradAPoly]; exact hδne k (Finset.mem_erase.mp hk).1
    · refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      dsimp only [Mvk]
      by_cases hkn : k ≠ n
      · rw [dite_eq_left hkn]
        split_ifs with hg_k
        · dsimp only [MgOf]; rw [map_sub, map_mul, map_mul]
          simp only [eval_layeredGradAPoly, eval_layeredGradBPoly]; exact hg_k.2
        · rw [eval_layeredGradAPoly]
          rcases hvk_wit k hkn with h1 | h2
          · exact absurd h1 hg_k
          · exact h2.2.2
      · rw [dite_eq_right hkn, map_one]; exact one_ne_zero
  obtain ⟨G, t₁, t₂, hG_ne, hG_prop⟩ := exists_poleChart_with_t1_t2 hα Mtot hgen hMtot
  -- Extract Case 2 local data at any good `p`
  have hgood_p (p : Fin 4 → K) (hp : eval p G ≠ 0) :
      let x : Fin 4 → K := ![genericPoleX0 Q p, p 0, p 1, p 2]
      let f := -layeredGradB Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V /
        layeredGradA Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V
      eval (poleZ x) (pderiv top4V Q) = 0 ∧
      eval (poleZ x) (killVarBT top4V Q) = 0 ∧
      eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0 ∧
      eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) = 0 ∧
      (∀ k : Fin 4, k ≠ n → eval (poleZ x) (pderiv (singV k) (pderiv top4V Q)) ≠ 0) ∧
      eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
        -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ∧
      (∀ k : Fin 4, eval (poleZ x) (pderiv (singV k) (killVarBT top4V Q)) =
        -f * eval (poleZ x) (pderiv (singV k) (pderiv top4V Q))) ∧
      poleCoef Q x f v₂ ≠ 0 ∧
      (isSub1 = true → Cube.weight vStar = 2 ∧ poleCoef Q x f vStar ≠ 0) ∧
      (isSub1 = false → v₂ n = false ∧ poleCoef Q x f vStar = 0 ∧
        eval (poleZ x) (pderiv vStar (pderiv top4V Q)) ≠ 0) ∧
      (∀ k (hkn : k ≠ n),
        (Cube.weight (vk k hkn) = 2 ∧ poleCoef Q x f (vk k hkn) ≠ 0) ∨
        ((Cube.weight (vk k hkn) = 2 ∨ Cube.weight (vk k hkn) = 3) ∧
          vk k hkn n = true ∧ eval (poleZ x) (pderiv (vk k hkn) (pderiv top4V Q)) ≠ 0)) ∧
      eval ![p 1, p 2, t₁] (allDegAlpha Q) ≠ 0 ∧
      eval ![p 0, p 1, p 2, t₂] (allDegA Q) ≠ 0 := by
    obtain ⟨hgp, hMp, hα3, hαt1, hAt2⟩ := hG_prop p hp
    dsimp only [Mtot] at hMp; rw [map_mul, map_mul, map_mul, map_prod, map_prod] at hMp
    have hMvk_p := (mul_ne_zero_iff.mp hMp).2
    have hMδ_p := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hMp).1).2
    have hMst_p := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hMp).1).1).2
    have hMg2_p := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hMp).1).1).1
    dsimp only [MgOf] at hMg2_p; rw [map_sub, map_mul, map_mul] at hMg2_p
    simp only [eval_layeredGradAPoly, eval_layeredGradBPoly] at hMg2_p
    obtain ⟨hA0, hB0, hDAb, hEb, hE1, _⟩ := polePoint_facts hC hΔ hW0 hW0R hT hgp hα3
    have hDAb' : layeredGradA Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V ≠ 0 := by
      rwa [eval_poleZ_layeredGradA] at hDAb
    have hvStar_ne_top : vStar ≠ top4V := fun ht ↦ by
      rw [ht] at hvStar_wt; rcases hvStar_wt with h2 | h3 <;> exact absurd (by assumption) (by decide)
    refine ⟨hA0, hB0, hDAb, by rw [eval_poleZ_layeredGradA]; exact hδn_all _ _ _ (p 2) hgp,
      fun k hkn ↦ by
        have h := Finset.prod_ne_zero_iff.mp hMδ_p k (Finset.mem_erase.mpr ⟨hkn, Finset.mem_univ k⟩)
        rw [eval_layeredGradAPoly] at h; rwa [eval_poleZ_layeredGradA],
      hEb, hE1,
      poleCoef_ne_zero_of_g_ne_zero hMA (fun h ↦ by rw [h] at hv₂; exact absurd hv₂ (by decide)) hDAb' hMg2_p,
      ?_, ?_, ?_, hαt1, hAt2⟩
    · intro his
      dsimp only [Mstar] at hMst_p; rw [ite_eq_left his] at hMst_p
      dsimp only [MgOf] at hMst_p; rw [map_sub, map_mul, map_mul] at hMst_p
      simp only [eval_layeredGradAPoly, eval_layeredGradBPoly] at hMst_p
      exact ⟨(hsub1 his).1, poleCoef_ne_zero_of_g_ne_zero hMA hvStar_ne_top hDAb' hMst_p⟩
    · intro his
      dsimp only [Mstar] at hMst_p; rw [ite_eq_right (by simp [his])] at hMst_p
      rw [eval_layeredGradAPoly] at hMst_p
      refine ⟨(hsub2 his).1, ?_, by rwa [eval_poleZ_layeredGradA]⟩
      unfold poleCoef; rw [eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ hvStar_ne_top]
      have h0 := (hsub2 his).2.1 _ _ _ (p 2) hgp
      field_simp [hDAb']; linear_combination h0
    · intro k hkn
      have hk := Finset.prod_ne_zero_iff.mp hMvk_p k (Finset.mem_univ k)
      dsimp only [Mvk] at hk; rw [dite_eq_left hkn] at hk
      split_ifs at hk with hg_k
      · dsimp only [MgOf] at hk; rw [map_sub, map_mul, map_mul] at hk
        simp only [eval_layeredGradAPoly, eval_layeredGradBPoly] at hk
        have hvt : vk k hkn ≠ top4V := fun ht ↦ by rw [ht] at hg_k; exact absurd hg_k.1 (by decide)
        exact Or.inl ⟨hg_k.1, poleCoef_ne_zero_of_g_ne_zero hMA hvt hDAb' hk⟩
      · rw [eval_layeredGradAPoly] at hk
        rcases hvk_wit k hkn with h1 | h2
        · exact absurd h1 hg_k
        · exact Or.inr ⟨h2.1, h2.2.1, by rwa [eval_poleZ_layeredGradA]⟩
  -- Step 1: `wronskian1 Q = 0`
  have hW1 : wronskian1 Q = 0 := by
    have hW1_pt (p : Fin 4 → K) (hp : eval p G ≠ 0) (ζs : K) :
        eval ![p 1, p 2, ζs] (wronskian1 Q) = 0 := by
      obtain ⟨hA0, hB0, hDAb, hδn, hδne', hEb, hE1, hg₂_p, hs1_p, hs2_p, hvk_p, hαt1, hAt2⟩ := hgood_p p hp
      set x : Fin 4 → K := ![genericPoleX0 Q p, p 0, p 1, p 2]
      set f := -layeredGradB Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V /
        layeredGradA Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V
      set S₁ : Vertex 5 := Fin.insertNth a false vStar
      set S₂ : Vertex 5 := if isSub1 then Fin.insertNth b false vStar else Fin.insertNth a false v₂
      -- 2-variable polynomial in `(ζ_a, ζ_*) = (X 0, X 1)`
      let sub2 (j : Fin 5) (v : Vertex 4) : MvPolynomial (Fin 2) K :=
        aeval (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 2) K) (fun _ : Fin 4 ↦ X 1) (X 0)) (upLimPoly5 x a j v)
      have hsub2_ev (j : Fin 5) (z : Fin 2 → K) (v : Vertex 4) :
          eval z (sub2 j v) = upLim Q x (update (fun _ ↦ z 1) a (z 0)) j v := by
        dsimp only [sub2]; rw [eval_aeval_eq]
        have harg : (fun i : Fin 5 ↦ MvPolynomial.eval z
            (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 2) K) (fun _ : Fin 4 ↦ X 1) (X 0) i)) =
            Fin.snoc (fun _ : Fin 4 ↦ z 1) (z 0) := by
          funext i; refine Fin.lastCases ?_ (fun r' ↦ ?_) i
          · simp only [Fin.snoc_last, eval_X]
          · simp only [Fin.snoc_castSucc, eval_X]
        have hupd : Fin.insertNth a (z 0) (fun _ : Fin 4 ↦ z 1) = update (fun _ ↦ z 1) a (z 0) := by
          funext m; by_cases hm : m = a
          · subst hm; simp
          · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hm; simp [Fin.succAbove_ne]
        rw [harg, eval_upLimPoly5, hupd]
      set Pj : Fin 5 → MvPolynomial (Fin 2) K := fun j ↦ aeval (sub2 j) (pderiv top4V Q)
      have hPj_ne (j : Fin 5) : Pj j ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval ![t₂, t₂]) h0
        rw [map_zero, eval_aeval_eq] at hev
        have hprof : (fun v ↦ eval ![t₂, t₂] (sub2 j v)) = poleZ ![p 0, p 1, p 2, t₂] := by
          funext v; rw [hsub2_ev]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hconst : update (fun _ : Fin 5 ↦ t₂) a t₂ = fun _ ↦ t₂ := by
            funext i; by_cases hi : i = a <;> simp [hi]
          rw [hconst, upLim_const]; rfl
        rw [hprof, eval_poleZ_pderiv_top hMA] at hev; exact hAt2 hev
      set qα : MvPolynomial (Fin 2) K := aeval ![C (p 1), C (p 2), X 1] (allDegAlpha Q)
      have hqα : qα ≠ 0 := fun h0 ↦ hαt1 (by
        have := congrArg (MvPolynomial.eval ![0, t₁]) h0
        rw [map_zero, eval_aeval_eq] at this
        have harg : (fun i : Fin 3 ↦ eval ![0, t₁] (![C (p 1), C (p 2), X 1] i)) = ![p 1, p 2, t₁] := by
          funext i; fin_cases i <;> simp
        rwa [harg] at this)
      let linV (v : Vertex 4) (idx : Fin 2) : MvPolynomial (Fin 2) K :=
        C (MvPolynomial.eval (poleZ x) (pderiv v (killVarBT top4V Q))) +
          X idx * C (MvPolynomial.eval (poleZ x) (pderiv v (pderiv top4V Q)))
      have hStar_or : poleCoef Q x f vStar ≠ 0 ∨ eval (poleZ x) (pderiv vStar (pderiv top4V Q)) ≠ 0 := by
        cases his : isSub1
        · exact Or.inr (hs2_p his).2.2
        · exact Or.inl (hs1_p his).2
      have hvk_or (k : Fin 4) (hkn : k ≠ n) :
          poleCoef Q x f (vk k hkn) ≠ 0 ∨ eval (poleZ x) (pderiv (vk k hkn) (pderiv top4V Q)) ≠ 0 := by
        rcases hvk_p k hkn with h1 | h2
        · exact Or.inl h1.2
        · exact Or.inr h2.2.2
      set U : MvPolynomial (Fin 2) K :=
        qα * (X 0 - C f) * (X 1 - C f) * (X 0 - X 1) *
        (∏ j : Fin 5, Pj j) *
        linV vStar 0 * linV vStar 1 *
        (∏ k : Fin 4, if hkn : k ≠ n then linV (vk k hkn) 0 * linV (vk k hkn) 1 else 1) *
        (∏ m : Fin 5, pairGraphNumPoly Q x f m S₁ S₂ vStar v₂ isSub1)
      have hU_ne : U ≠ 0 := by
        have hf1 : ((X 0 : MvPolynomial (Fin 2) K) - C f) ≠ 0 := by
          intro h0; have := congrArg (MvPolynomial.eval ![f + 1, 0]) h0
          simp only [map_zero, map_sub, eval_X, eval_C, Matrix.cons_val_zero,
            add_sub_cancel_left, one_ne_zero] at this
        have hf2 : ((X 1 : MvPolynomial (Fin 2) K) - C f) ≠ 0 := by
          intro h0; have := congrArg (MvPolynomial.eval ![0, f + 1]) h0
          simp only [map_zero, map_sub, eval_X, eval_C, Matrix.cons_val_one, Matrix.cons_val_zero,
            add_sub_cancel_left, one_ne_zero] at this
        have hf3 : ((X 0 : MvPolynomial (Fin 2) K) - X 1) ≠ 0 := by
          intro h0; have := congrArg (MvPolynomial.eval ![1, 0]) h0
          simp only [map_zero, map_sub, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            sub_zero, one_ne_zero] at this
        have hf4 : (∏ j : Fin 5, Pj j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j
        have hf5 : linV vStar 0 ≠ 0 := linV_ne_zero _ _ f 0 hStar_or
        have hf6 : linV vStar 1 ≠ 0 := linV_ne_zero _ _ f 1 hStar_or
        have hf7 : (∏ k : Fin 4, if hkn : k ≠ n then linV (vk k hkn) 0 * linV (vk k hkn) 1 else 1) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
          by_cases hkn : k ≠ n
          · rw [dite_eq_left hkn]
            exact mul_ne_zero (linV_ne_zero _ _ f 0 (hvk_or k hkn))
              (linV_ne_zero _ _ f 1 (hvk_or k hkn))
          · rw [dite_eq_right hkn]; exact one_ne_zero
        have hf8 : (∏ m : Fin 5, pairGraphNumPoly Q x f m S₁ S₂ vStar v₂ isSub1) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun m _ ↦
            pairGraphNumPoly_ne_zero Q x f m S₁ S₂ vStar v₂ isSub1 (fun his ↦ (hs1_p his).2) (fun _ ↦ hg₂_p)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hqα hf1) hf2) hf3) hf4) hf5) hf6) hf7) hf8
      set Wp : MvPolynomial (Fin 2) K := aeval ![C (p 1), C (p 2), X 1] (wronskian1 Q)
      have hWp0 : Wp = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hU_ne fun z hz ↦ by
        dsimp only [U] at hz
        simp only [map_mul, map_prod] at hz
        have hNum_z := (mul_ne_zero_iff.mp hz).2
        have h1 := (mul_ne_zero_iff.mp hz).1
        have hvk_z := (mul_ne_zero_iff.mp h1).2
        have h2 := (mul_ne_zero_iff.mp h1).1
        have hSt1_z := (mul_ne_zero_iff.mp h2).2
        have h3 := (mul_ne_zero_iff.mp h2).1
        have hSt0_z := (mul_ne_zero_iff.mp h3).2
        have h4 := (mul_ne_zero_iff.mp h3).1
        have hPj_z := (mul_ne_zero_iff.mp h4).2
        have h5 := (mul_ne_zero_iff.mp h4).1
        have h01_z : z 0 ≠ z 1 := sub_ne_zero.mp (by simpa using (mul_ne_zero_iff.mp h5).2)
        have h6 := (mul_ne_zero_iff.mp h5).1
        have h1f_z : z 1 ≠ f := sub_ne_zero.mp (by simpa using (mul_ne_zero_iff.mp h6).2)
        have h7 := (mul_ne_zero_iff.mp h6).1
        have h0f_z : z 0 ≠ f := sub_ne_zero.mp (by simpa using (mul_ne_zero_iff.mp h7).2)
        have hqα_z := (mul_ne_zero_iff.mp h7).1
        have hαz : eval ![p 1, p 2, z 1] (allDegAlpha Q) ≠ 0 := by
          dsimp only [qα] at hqα_z; rw [eval_aeval_eq] at hqα_z
          have harg : (fun i : Fin 3 ↦ eval z (![C (p 1), C (p 2), X 1] i)) = ![p 1, p 2, z 1] := by
            funext i; fin_cases i <;> simp
          rwa [harg] at hqα_z
        set ζ : Fin 5 → K := update (fun _ ↦ z 1) a (z 0)
        have hζa : ζ a = z 0 := by simp [ζ]
        have hζb : ζ b = z 1 := by
          have hab : b ≠ a := (by decide : ∀ n : Fin 4, n.succ ≠ n.castSucc) n
          simp [ζ, hab]
        have hζf (m : Fin 5) : ζ m ≠ f := by
          by_cases hm : m = a
          · subst hm; rwa [hζa]
          · simp [ζ, hm, h1f_z]
        have hreg (j : Fin 5) : eval (upLim Q x ζ j) (pderiv top4V Q) ≠ 0 := by
          have hj := Finset.prod_ne_zero_iff.mp hPj_z j (Finset.mem_univ j)
          dsimp only [Pj] at hj; rw [eval_aeval_eq] at hj
          rwa [show (fun v ↦ eval z (sub2 j v)) = upLim Q x ζ j from funext (hsub2_ev j z)] at hj
        set c := -eval ![p 1, p 2, z 1] (allDegBeta Q) / eval ![p 1, p 2, z 1] (allDegAlpha Q)
        have hOrd : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
            (∀ v, Cube.weight v = 2 → P v = x 3) → ∀ m < 1, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0 := by
          intro P h1' h2' m hm
          have hm0 : m = 0 := by omega
          subst hm0
          exact homogPart_zero_shift_eq_zero _ P
            (topAt_eq_zero_of_topPropAt hMA hΔ (fun b' ↦ hT b' (p 1) (p 2)) hαz P h1' h2')
        have hH1 := case2_point_transfer hMA hcross n x hA0 hB0 f hDAb hδn hδne' hEb hE1
          v₂ hv₂ hg₂_p vStar hvStar_wt hvStar_n isSub1 hs1_p hs2_p vk hvk_false hvk_p
          c 1 le_rfl hOrd ζ hζf (by rw [hζa, hζb]; exact h01_z) hreg
          (by rw [hζa]; simpa [linV, poleCoef] using hSt0_z)
          (by rw [hζb]; simpa [linV, poleCoef] using hSt1_z)
          (fun k hkn ↦ by
            have hk := Finset.prod_ne_zero_iff.mp hvk_z k (Finset.mem_univ k)
            rw [dite_eq_left hkn, map_mul] at hk
            exact ⟨by rw [hζa]; simpa [linV, poleCoef] using (mul_ne_zero_iff.mp hk).1,
              by rw [hζb]; simpa [linV, poleCoef] using (mul_ne_zero_iff.mp hk).2⟩)
          (fun m ↦ by
            have hm := Finset.prod_ne_zero_iff.mp hNum_z m (Finset.mem_univ m)
            have harg : ![ζ a, ζ b] = z := by funext i; fin_cases i <;> simp [hζa, hζb]
            rwa [harg])
        rw [upLim_update_const_self] at hH1
        have hAz : eval ![p 0, p 1, p 2, z 1] (allDegA Q) ≠ 0 := by
          have := hreg a; rw [upLim_update_const_self, eval_poleZ_pderiv_top hMA] at this; exact this
        dsimp only [Wp]; rw [eval_aeval_eq]
        have harg : (fun i : Fin 3 ↦ eval z (![C (p 1), C (p 2), X 1] i)) = ![p 1, p 2, z 1] := by
          funext i; fin_cases i <;> simp
        rw [harg]
        exact wronskian1_of_homogPart1_zero hMA hΔ hAz hαz hH1
      have hev := congrArg (MvPolynomial.eval ![0, ζs]) hWp0
      rw [map_zero, eval_aeval_eq] at hev
      have harg : (fun i : Fin 3 ↦ eval ![0, ζs] (![C (p 1), C (p 2), X 1] i)) = ![p 1, p 2, ζs] := by
        funext i; fin_cases i <;> simp
      rwa [harg] at hev
    refine MvPolynomial.funext fun u ↦ ?_
    rw [map_zero]
    set W4 : MvPolynomial (Fin 4) K := aeval ![X 1, X 2, C (u 2)] (wronskian1 Q)
    have hW4 : W4 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun p hp ↦ by
      dsimp only [W4]; rw [eval_aeval_eq]
      have harg : (fun i : Fin 3 ↦ eval p (![X 1, X 2, C (u 2)] i)) = ![p 1, p 2, u 2] := by
        funext i; fin_cases i <;> simp
      rw [harg]; exact hW1_pt p hp (u 2)
    have hev := congrArg (MvPolynomial.eval ![0, u 0, u 1, 0]) hW4
    rw [map_zero, eval_aeval_eq] at hev
    have harg : (fun i : Fin 3 ↦ eval ![0, u 0, u 1, 0] (![X 1, X 2, C (u 2)] i)) = u := by
      funext i; fin_cases i <;> simp
    rwa [harg] at hev
  -- Step 2: `topAt c Q = 0` by induction on `k`
  have hW2 := wronskian2_eq_zero_of_topPropAt hMA hT
  obtain ⟨c, hβ⟩ := const_phi_of_all_wronskians_zero hα hW0 hW1 hW2
  have hc : ∀ u : Fin 3 → K, eval u (allDegBeta Q) = -c * eval u (allDegAlpha Q) := fun u ↦ by
    rw [hβ]; simp
  have hOrd : ∀ k : ℕ, ∀ (P : Vertex 4 → K) (q r : K), (∀ v, Cube.weight v = 1 → P v = q) →
      (∀ v, Cube.weight v = 2 → P v = r) →
        ∀ m < k, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ m hm; omega
    | succ k ih =>
      intro P q r h1 h2 m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact ih P q r h1 h2 m hlt
      · subst heq
        by_cases hm0 : m = 0
        · subst hm0
          exact homogPart_zero_shift_eq_zero _ P
            (topAt_eq_zero_of_topPropAt_const hMA hα hΔ hT hc P q r h1 h2)
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hstage1 (p : Fin 4 → K) (hp : eval p G ≠ 0) (y : Fin 4 → K) :
              homogPartBT m (shiftPolyBT (topProfile (p 0) (p 1) (p 2) y 0) (topAt c Q)) = 0 := by
            obtain ⟨hA0, hB0, hDAb, hδn, hδne', hEb, hE1, hg₂_p, hs1_p, hs2_p, hvk_p, _, hAt2⟩ := hgood_p p hp
            set x : Fin 4 → K := ![genericPoleX0 Q p, p 0, p 1, p 2]
            set f := -layeredGradB Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V /
              layeredGradA Q (genericPoleX0 Q p) (p 0) (p 1) (p 2) bot4V
            set S₁ : Vertex 5 := Fin.insertNth a false vStar
            set S₂ : Vertex 5 := if isSub1 then Fin.insertNth b false vStar else Fin.insertNth a false v₂
            -- 5-variable polynomial in `(y 0, y 1, y 2, y 3, ζ_a)` = `Fin.snoc y ζ_a`
            set Pj : Fin 5 → MvPolynomial (Fin 5) K := fun j ↦ aeval (upLimPoly5 x a j) (pderiv top4V Q)
            have hPj_ne (j : Fin 5) : Pj j ≠ 0 := by
              intro h0
              have hev := congrArg (MvPolynomial.eval (Fin.snoc (fun _ : Fin 4 ↦ t₂) t₂)) h0
              rw [map_zero, eval_aeval_eq] at hev
              have hprof : (fun v ↦ eval (Fin.snoc (fun _ : Fin 4 ↦ t₂) t₂) (upLimPoly5 x a j v)) =
                  poleZ ![p 0, p 1, p 2, t₂] := by
                funext v; rw [eval_upLimPoly5 Q]
                have hconst : Fin.insertNth a t₂ (fun _ : Fin 4 ↦ t₂) = fun _ : Fin 5 ↦ t₂ := by
                  funext i; by_cases hi : i = a
                  · subst hi; simp
                  · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hi; simp
                rw [hconst, upLim_const]; rfl
              rw [hprof, eval_poleZ_pderiv_top hMA] at hev; exact hAt2 hev
            let linV (v : Vertex 4) (idx : Fin 5) : MvPolynomial (Fin 5) K :=
              C (MvPolynomial.eval (poleZ x) (pderiv v (killVarBT top4V Q))) +
                X idx * C (MvPolynomial.eval (poleZ x) (pderiv v (pderiv top4V Q)))
            have hStar_or : poleCoef Q x f vStar ≠ 0 ∨ eval (poleZ x) (pderiv vStar (pderiv top4V Q)) ≠ 0 := by
              cases his : isSub1
              · exact Or.inr (hs2_p his).2.2
              · exact Or.inl (hs1_p his).2
            have hvk_or (k' : Fin 4) (hkn : k' ≠ n) :
                poleCoef Q x f (vk k' hkn) ≠ 0 ∨ eval (poleZ x) (pderiv (vk k' hkn) (pderiv top4V Q)) ≠ 0 := by
              rcases hvk_p k' hkn with h1' | h2'
              · exact Or.inl h1'.2
              · exact Or.inr h2'.2.2
            let num5 (m' : Fin 5) : MvPolynomial (Fin 5) K :=
              aeval ![X (Fin.last 4), X n.castSucc] (pairGraphNumPoly Q x f m' S₁ S₂ vStar v₂ isSub1)
            have hnum5_ne (m' : Fin 5) : num5 m' ≠ 0 := by
              have hne2 := pairGraphNumPoly_ne_zero Q x f m' S₁ S₂ vStar v₂ isSub1
                (fun his ↦ (hs1_p his).2) (fun _ ↦ hg₂_p)
              obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne2
              intro h0
              have hev := congrArg (MvPolynomial.eval (Fin.snoc (fun _ : Fin 4 ↦ z 1) (z 0))) h0
              rw [map_zero, eval_aeval_eq] at hev
              have harg : (fun i : Fin 2 ↦ MvPolynomial.eval (Fin.snoc (fun _ : Fin 4 ↦ z 1) (z 0))
                  (![X (Fin.last 4), X n.castSucc] i)) = z := by
                funext i
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                · rw [Matrix.cons_val_zero, eval_X]
                  exact Fin.snoc_last (α := fun _ ↦ K) (z 0) (fun _ : Fin 4 ↦ z 1)
                · rw [Fin.eq_zero j]
                  change MvPolynomial.eval (Fin.snoc (fun _ : Fin 4 ↦ z 1) (z 0))
                    (![X (Fin.last 4), X n.castSucc] 1) = z 1
                  rw [Matrix.cons_val_one, Matrix.cons_val_zero, eval_X]
                  exact Fin.snoc_castSucc (α := fun _ ↦ K) (z 0) (fun _ : Fin 4 ↦ z 1) n
              rw [harg] at hev; exact hz hev
            set U₂ : MvPolynomial (Fin 5) K :=
              (∏ r' : Fin 4, (X r'.castSucc - C f)) * (X (Fin.last 4) - C f) * (X (Fin.last 4) - X n.castSucc) *
              (∏ j : Fin 5, Pj j) *
              linV vStar (Fin.last 4) * linV vStar n.castSucc *
              (∏ k' : Fin 4, if hkn : k' ≠ n then linV (vk k' hkn) (Fin.last 4) * linV (vk k' hkn) n.castSucc else 1) *
              (∏ m' : Fin 5, num5 m')
            have hU2_ne : U₂ ≠ 0 := by
              have hf1 : (∏ r' : Fin 4, ((X r'.castSucc : MvPolynomial (Fin 5) K) - C f)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun r' _ h0 ↦ by
                  have := congrArg (MvPolynomial.eval (fun _ ↦ f + 1)) h0
                  simp only [map_zero, map_sub, eval_X, eval_C, add_sub_cancel_left, one_ne_zero] at this
              have hf2 : ((X (Fin.last 4) : MvPolynomial (Fin 5) K) - C f) ≠ 0 := by
                intro h0; have := congrArg (MvPolynomial.eval (fun _ ↦ f + 1)) h0
                simp only [map_zero, map_sub, eval_X, eval_C, add_sub_cancel_left, one_ne_zero] at this
              have hf3 : ((X (Fin.last 4) : MvPolynomial (Fin 5) K) - X n.castSucc) ≠ 0 := by
                intro h0
                have := congrArg (MvPolynomial.eval (Fin.snoc (fun _ : Fin 4 ↦ (0 : K)) 1)) h0
                simp only [map_zero, map_sub, eval_X, Fin.snoc_last, Fin.snoc_castSucc, sub_zero,
                  one_ne_zero] at this
              have hf4 : (∏ j : Fin 5, Pj j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j
              have hf5 : linV vStar (Fin.last 4) ≠ 0 := linV_ne_zero _ _ f (Fin.last 4) hStar_or
              have hf6 : linV vStar n.castSucc ≠ 0 := linV_ne_zero _ _ f n.castSucc hStar_or
              have hf7 : (∏ k' : Fin 4, if hkn : k' ≠ n then linV (vk k' hkn) (Fin.last 4) * linV (vk k' hkn) n.castSucc else 1) ≠ 0 := by
                refine Finset.prod_ne_zero_iff.mpr fun k' _ ↦ ?_
                by_cases hkn : k' ≠ n
                · rw [dite_eq_left hkn]
                  exact mul_ne_zero (linV_ne_zero _ _ f (Fin.last 4) (hvk_or k' hkn))
                    (linV_ne_zero _ _ f n.castSucc (hvk_or k' hkn))
                · rw [dite_eq_right hkn]; exact one_ne_zero
              have hf8 : (∏ m' : Fin 5, num5 m') ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m' _ ↦ hnum5_ne m'
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hf4) hf5) hf6) hf7) hf8
            have hdens := homogPart_shift_eq_zero_of_dense (topAt c Q) m (upLimPoly5 x a a) U₂ hU2_ne
              (fun z hz ↦ by
                set y' : Fin 4 → K := fun r' ↦ z r'.castSucc
                set ζ_a : K := z (Fin.last 4)
                have hz_snoc : z = Fin.snoc y' ζ_a := by
                  funext i; refine Fin.lastCases ?_ (fun r' ↦ ?_) i
                  · exact (Fin.snoc_last (α := fun _ ↦ K) ζ_a y').symm
                  · exact (Fin.snoc_castSucc (α := fun _ ↦ K) ζ_a y' r').symm
                dsimp only [U₂] at hz; simp only [map_mul, map_prod] at hz
                have hNum_z := (mul_ne_zero_iff.mp hz).2
                have h1 := (mul_ne_zero_iff.mp hz).1
                have hvk_z := (mul_ne_zero_iff.mp h1).2
                have h2 := (mul_ne_zero_iff.mp h1).1
                have hStb_z := (mul_ne_zero_iff.mp h2).2
                have h3 := (mul_ne_zero_iff.mp h2).1
                have hSta_z := (mul_ne_zero_iff.mp h3).2
                have h4 := (mul_ne_zero_iff.mp h3).1
                have hPj_z := (mul_ne_zero_iff.mp h4).2
                have h5 := (mul_ne_zero_iff.mp h4).1
                have hab_z : ζ_a ≠ y' n := sub_ne_zero.mp (by simpa [ζ_a, y'] using (mul_ne_zero_iff.mp h5).2)
                have h6 := (mul_ne_zero_iff.mp h5).1
                have haf_z : ζ_a ≠ f := sub_ne_zero.mp (by simpa [ζ_a] using (mul_ne_zero_iff.mp h6).2)
                have hyf_z (r' : Fin 4) : y' r' ≠ f :=
                  sub_ne_zero.mp (by simpa [y'] using Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h6).1 r' (Finset.mem_univ r'))
                set ζ : Fin 5 → K := Fin.insertNth a ζ_a y'
                have hζa : ζ a = ζ_a := by simp [ζ]
                have hζb : ζ b = y' n := by
                  dsimp only [ζ, b]; rw [← succAbove_castSucc_self n, Fin.insertNth_apply_succAbove]
                have hζf (j : Fin 5) : ζ j ≠ f := by
                  by_cases hj : j = a
                  · subst hj; rwa [hζa]
                  · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hj
                    dsimp only [ζ]; rw [Fin.insertNth_apply_succAbove]; exact hyf_z r'
                have hreg (j : Fin 5) : eval (upLim Q x ζ j) (pderiv top4V Q) ≠ 0 := by
                  have hj := Finset.prod_ne_zero_iff.mp hPj_z j (Finset.mem_univ j)
                  dsimp only [Pj] at hj; rw [eval_aeval_eq, hz_snoc] at hj
                  rwa [show (fun v ↦ eval (Fin.snoc y' ζ_a) (upLimPoly5 x a j v)) = upLim Q x ζ j from
                    funext (eval_upLimPoly5 Q x a j y' ζ_a)] at hj
                have hres := case2_point_transfer hMA hcross n x hA0 hB0 f hDAb hδn hδne' hEb hE1
                  v₂ hv₂ hg₂_p vStar hvStar_wt hvStar_n isSub1 hs1_p hs2_p vk hvk_false hvk_p
                  c m hm1 (fun P' h1' h2' ↦ ih P' (x 2) (x 3) h1' h2') ζ hζf
                  (by rw [hζa, hζb]; exact hab_z) hreg
                  (by rw [hζa]; simpa [linV, poleCoef, ζ_a] using hSta_z)
                  (by rw [hζb]; simpa [linV, poleCoef, y'] using hStb_z)
                  (fun k' hkn ↦ by
                    have hk := Finset.prod_ne_zero_iff.mp hvk_z k' (Finset.mem_univ k')
                    rw [dite_eq_left hkn, map_mul] at hk
                    exact ⟨by rw [hζa]; simpa [linV, poleCoef, ζ_a] using (mul_ne_zero_iff.mp hk).1,
                      by rw [hζb]; simpa [linV, poleCoef, y'] using (mul_ne_zero_iff.mp hk).2⟩)
                  (fun m' ↦ by
                    have hm' := Finset.prod_ne_zero_iff.mp hNum_z m' (Finset.mem_univ m')
                    dsimp only [num5] at hm'; rw [eval_aeval_eq] at hm'
                    have harg : (fun i : Fin 2 ↦ MvPolynomial.eval z (![X (Fin.last 4), X n.castSucc] i)) =
                        ![ζ a, ζ b] := by
                      funext i; fin_cases i <;> simp [hζa, hζb, ζ_a, y']
                    rwa [harg] at hm')
                rw [hz_snoc]
                rwa [show (fun v ↦ eval (Fin.snoc y' ζ_a) (upLimPoly5 x a a v)) = upLim Q x ζ a from
                  funext (eval_upLimPoly5 Q x a a y' ζ_a)]) (Fin.snoc y 0)
            have heq_prof : (fun v ↦ eval (Fin.snoc y 0) (upLimPoly5 x a a v)) =
                topProfile (p 0) (p 1) (p 2) y 0 := by
              funext v; rw [eval_upLimPoly5, upLim_insertNth_self Q x a 0 y]; rfl
            rwa [heq_prof] at hdens
          -- Stage 2: cancel `G ≠ 0` on `p : Fin 4 → K`
          set yP : Fin 4 → K := fun i ↦ P (lagW3 i)
          have hstage2 := homogPart_shift_eq_zero_of_dense (topAt c Q) m (topProfileSub4 yP) G hG_ne
            (fun p hp ↦ by
              rw [show (fun v ↦ eval p (topProfileSub4 yP v)) = topProfile (p 0) (p 1) (p 2) yP 0 from
                funext (eval_topProfileSub4 p yP)]
              exact hstage1 p hp yP) ![P bot4V, q, r, 0]
          rw [show (fun v ↦ eval ![P bot4V, q, r, 0] (topProfileSub4 yP v)) =
            topProfile (P bot4V) q r yP 0 from funext (eval_topProfileSub4 ![P bot4V, q, r, 0] yP),
            ← eq_topProfile_update_top P q r h1 h2, shiftPolyBT_topAt_update_top hMA c P 0] at hstage2
          exact hstage2
  have hFc : topAt c Q = 0 := by
    by_contra hne0
    obtain ⟨d, hd⟩ := exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero 0 hne0)
    exact hd (hOrd (d + 1) 0 0 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) d (by omega))
  exact false_of_topAt_eq_zero hC c hFc

/-! ### 5. Strictly narrower residual `HypWorldIIS2FifthTopPoleLineStar` and assembly -/

/-- Star-collapsed single pole line in direction `n` onto `k ≠ n`: 7 global vanishing polynomial
identities on `GenericPoleTriple`, while `¬ PoleLineBitZero Q n`. -/
def PoleLineStarCollapsed (Q : MvPolynomial (Vertex 4) K) (n k : Fin 4) : Prop :=
  k ≠ n ∧
  ¬ PoleLineBitZero Q n ∧
  (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
    layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0) ∧
  (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
    ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 → v₂ k = false →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) ∧
  (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
    ∀ v : Vertex 4, (Cube.weight v = 2 ∨ Cube.weight v = 3) → v n = true → v k = false →
      layeredGradA Q x₀ x₁ x₂ x₃ v = 0)

/-- **Strictly narrower S2 residual (T) on pole lines:** either two distinct weight-1 directions
are simultaneously pole lines (`n₁ ≠ n₂`), or a single pole line is star-collapsed
(`PoleLineStarCollapsed`), together with `S2ZClosureBlocked Q`. -/
def HypWorldIIS2FifthTopPoleLineStar (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ p q r : K, TopPropAt Q p q r) → wronskian2 Q = 0 →
    ¬ (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) →
    ((∃ n₁ n₂ : Fin 4, n₁ ≠ n₂ ∧
        (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
          layeredGradA Q x₀ x₁ x₂ x₃ (singV n₁) = 0) ∧
        (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
          layeredGradA Q x₀ x₁ x₂ x₃ (singV n₂) = 0)) ∨
      (∃ n k : Fin 4, PoleLineStarCollapsed Q n k)) →
    S2ZClosureBlocked Q →
    False

private theorem genericPole_prod_not_all_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    {M₁ M₂ : MvPolynomial (Fin 4) K}
    (h1 : ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] M₁ = 0)
    (h2 : ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] M₂ = 0) :
    ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] (M₁ * M₂) = 0 := by
  intro hall
  rcases genericPole_eval_eq_zero_or_of_mul (P := Q) M₁ M₂
    (fun z₀ z₁ z₂ z₃ hz ↦ by rw [← map_mul]; exact hall z₀ z₁ z₂ z₃ hz) with h | h
  · exact h1 h
  · exact h2 h

private theorem genericPole_finset_prod_not_all_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (M : ι → MvPolynomial (Fin 4) K)
    (h : ∀ i ∈ s, ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] (M i) = 0)
    (hne : ∃ z₀ z₁ z₂ : K, GenericPoleTriple Q z₀ z₁ z₂) :
    ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
      eval ![z₀, z₁, z₂, z₃] (∏ i ∈ s, M i) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨z₀, z₁, z₂, hz⟩ := hne
    intro hall; have := hall z₀ z₁ z₂ 0 hz; simp at this
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact genericPole_prod_not_all_zero (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

set_option maxHeartbeats 1200000 in
/-- **Strictly narrower reduction of `HypWorldIIS2FifthTopPoleLineNarrow` to `HypWorldIIS2FifthTopPoleLineStar`.** -/
theorem hypWorldIIS2FifthTopPoleLineNarrow_of_star [IsAlgClosed K] [CharZero K]
    (hStar : HypWorldIIS2FifthTopPoleLineStar K) :
    HypWorldIIS2FifthTopPoleLineNarrow K := by
  classical
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hT hW2 hnotG hline hS2Z
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  obtain ⟨n, hδn_all⟩ := hline
  by_cases hmulti : ∃ m : Fin 4, m ≠ n ∧
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → layeredGradA Q x₀ x₁ x₂ x₃ (singV m) = 0
  · obtain ⟨m, hmn, hδm⟩ := hmulti
    exact hStar Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hT hW2 hnotG (Or.inl ⟨n, m, hmn.symm, hδn_all, hδm⟩) hS2Z
  push Not at hmulti
  let MgOf (v : Vertex 4) : MvPolynomial (Fin 4) K :=
    layeredGradAPoly Q bot4V * layeredGradBPoly Q v -
      layeredGradBPoly Q bot4V * layeredGradAPoly Q v
  have hnotG' := hnotG
  push Not at hnotG'
  obtain ⟨y₀, y₁, y₂, y₃, hgen0, v₂, hv₂, hgv₂⟩ := hnotG'
  have hne_gen : ∃ z₀ z₁ z₂ : K, GenericPoleTriple Q z₀ z₁ z₂ := ⟨y₀, y₁, y₂, hgen0⟩
  have hMδ_nz : ∀ k ∈ Finset.univ.erase n,
      ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
        eval ![z₀, z₁, z₂, z₃] (layeredGradAPoly Q (singV k)) = 0 := by
    intro k hk hall
    obtain ⟨z₀, z₁, z₂, z₃, hz, hne⟩ := hmulti k (Finset.mem_erase.mp hk).1
    have h0 := hall z₀ z₁ z₂ z₃ hz
    rw [eval_layeredGradAPoly] at h0; exact hne h0
  have hMg_nz : ∀ v : Vertex 4,
      (∃ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ ∧
        layeredGradA Q z₀ z₁ z₂ z₃ bot4V * layeredGradB Q z₀ z₁ z₂ z₃ v -
          layeredGradB Q z₀ z₁ z₂ z₃ bot4V * layeredGradA Q z₀ z₁ z₂ z₃ v ≠ 0) →
      ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] (MgOf v) = 0 := by
    rintro v ⟨z₀, z₁, z₂, z₃, hz, hne⟩ hall
    have h0 := hall z₀ z₁ z₂ z₃ hz
    dsimp only [MgOf] at h0; rw [map_sub, map_mul, map_mul] at h0
    simp only [eval_layeredGradAPoly, eval_layeredGradBPoly] at h0; exact hne h0
  have hMD_nz : ∀ v : Vertex 4,
      (∃ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ ∧ layeredGradA Q z₀ z₁ z₂ z₃ v ≠ 0) →
      ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
        eval ![z₀, z₁, z₂, z₃] (layeredGradAPoly Q v) = 0 := by
    rintro v ⟨z₀, z₁, z₂, z₃, hz, hne⟩ hall
    have h0 := hall z₀ z₁ z₂ z₃ hz; rw [eval_layeredGradAPoly] at h0; exact hne h0
  -- Case 1: `Bit(n) = 0`
  by_cases hBit0 : PoleLineBitZero Q n
  · have hprod := genericPole_prod_not_all_zero
      (hMg_nz v₂ ⟨y₀, y₁, y₂, y₃, hgen0, hgv₂⟩)
      (genericPole_finset_prod_not_all_zero (Finset.univ.erase n)
        (fun k ↦ layeredGradAPoly Q (singV k)) hMδ_nz hne_gen)
    push Not at hprod
    obtain ⟨z₀, z₁, z₂, z₃, hz, hzne⟩ := hprod
    rw [map_mul, map_prod] at hzne
    have hg_z := (mul_ne_zero_iff.mp hzne).1
    dsimp only [MgOf] at hg_z; rw [map_sub, map_mul, map_mul] at hg_z
    simp only [eval_layeredGradAPoly, eval_layeredGradBPoly] at hg_z
    have hδ_z (k : Fin 4) (hkn : k ≠ n) : layeredGradA Q z₀ z₁ z₂ z₃ (singV k) ≠ 0 := by
      have h := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hzne).2 k
        (Finset.mem_erase.mpr ⟨hkn, Finset.mem_univ k⟩)
      rwa [eval_layeredGradAPoly] at h
    exact false_of_singlePoleLine_branch1 hC hα hΔ hW0 hW0R hT n hδn_all hBit0 hz v₂ hv₂ hg_z hδ_z
  -- Case 2: `Bit(n) ≠ 0`; check star-collapsed
  by_cases hcoll : ∃ k : Fin 4, PoleLineStarCollapsed Q n k
  · obtain ⟨k, hk⟩ := hcoll
    exact hStar Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hT hW2 hnotG (Or.inr ⟨n, k, hk⟩) hS2Z
  -- For each `k ≠ n`, extract an active witness `vk k hkn` with `vk k hkn k = false`
  have hvk_ex : ∀ k : Fin 4, k ≠ n →
      ∃ v : Vertex 4, v k = false ∧
        ((Cube.weight v = 2 ∧ ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
            eval ![z₀, z₁, z₂, z₃] (MgOf v) = 0) ∨
         ((Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ v n = true ∧
          ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
            eval ![z₀, z₁, z₂, z₃] (layeredGradAPoly Q v) = 0)) := by
    intro k hkn
    by_contra hnone
    apply hcoll
    refine ⟨k, hkn, hBit0, hδn_all, fun z₀ z₁ z₂ z₃ hz v hv2 hvkf ↦ ?_,
      fun z₀ z₁ z₂ z₃ hz v hv23 hvn hvkf ↦ ?_⟩
    · by_contra hne
      exact hnone ⟨v, hvkf, Or.inl ⟨hv2, hMg_nz v ⟨z₀, z₁, z₂, z₃, hz, hne⟩⟩⟩
    · by_contra hne
      exact hnone ⟨v, hvkf, Or.inr ⟨hv23, hvn, hMD_nz v ⟨z₀, z₁, z₂, z₃, hz, hne⟩⟩⟩
  let vk : ∀ k : Fin 4, k ≠ n → Vertex 4 := fun k hkn ↦ Classical.choose (hvk_ex k hkn)
  have hvk_spec (k : Fin 4) (hkn : k ≠ n) := Classical.choose_spec (hvk_ex k hkn)
  let Mvk (k : Fin 4) : MvPolynomial (Fin 4) K :=
    if hkn : k ≠ n then
      if Cube.weight (vk k hkn) = 2 ∧ ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
          eval ![z₀, z₁, z₂, z₃] (MgOf (vk k hkn)) = 0 then
        MgOf (vk k hkn)
      else layeredGradAPoly Q (vk k hkn)
    else 1
  have hMvk_nz : ∀ k ∈ Finset.univ.erase n,
      ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] (Mvk k) = 0 := by
    intro k hk
    have hkn := (Finset.mem_erase.mp hk).1
    dsimp only [Mvk]; rw [dite_eq_left hkn]
    split_ifs with h1
    · exact h1.2
    · rcases (hvk_spec k hkn).2 with h2 | h2
      · exact absurd h2 h1
      · exact h2.2.2
  -- Split Subcase (i) (`∃ vStar ∈ Bit(n)`, `wt = 2`, `g_{vStar} ≢ 0`) vs Subcase (ii)
  by_cases hSub1 : ∃ vStar : Vertex 4, Cube.weight vStar = 2 ∧ vStar n = true ∧
      ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] (MgOf vStar) = 0
  · obtain ⟨vStar, hvStar2, hvStar_n, hMstar_nz⟩ := hSub1
    have hprod := genericPole_prod_not_all_zero
      (genericPole_prod_not_all_zero (hMg_nz v₂ ⟨y₀, y₁, y₂, y₃, hgen0, hgv₂⟩) hMstar_nz)
      (genericPole_prod_not_all_zero
        (genericPole_finset_prod_not_all_zero (Finset.univ.erase n)
          (fun k ↦ layeredGradAPoly Q (singV k)) hMδ_nz hne_gen)
        (genericPole_finset_prod_not_all_zero (Finset.univ.erase n) Mvk hMvk_nz hne_gen))
    push Not at hprod
    obtain ⟨z₀, z₁, z₂, z₃, hz, hzne⟩ := hprod
    simp only [map_mul, map_prod] at hzne
    have h1 := (mul_ne_zero_iff.mp hzne).1
    have h2 := (mul_ne_zero_iff.mp hzne).2
    have hg2_z := (mul_ne_zero_iff.mp h1).1
    have hgst_z := (mul_ne_zero_iff.mp h1).2
    have hδ_z := (mul_ne_zero_iff.mp h2).1
    have hvk_z := (mul_ne_zero_iff.mp h2).2
    dsimp only [MgOf] at hg2_z hgst_z
    simp only [map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly] at hg2_z hgst_z
    refine false_of_singlePoleLine_pairGraph hC hα hΔ hW0 hW0R hT n hδn_all hz
      (fun k hkn ↦ by
        have h := Finset.prod_ne_zero_iff.mp hδ_z k (Finset.mem_erase.mpr ⟨hkn, Finset.mem_univ k⟩)
        rwa [eval_layeredGradAPoly] at h)
      v₂ hv₂ hg2_z vStar (Or.inl hvStar2) hvStar_n true
      (fun _ ↦ ⟨hvStar2, hgst_z⟩) (fun h ↦ absurd h (by decide))
      vk (fun k hkn ↦ (hvk_spec k hkn).1) (fun k hkn ↦ ?_)
    have hk := Finset.prod_ne_zero_iff.mp hvk_z k (Finset.mem_erase.mpr ⟨hkn, Finset.mem_univ k⟩)
    dsimp only [Mvk] at hk; rw [dite_eq_left hkn] at hk
    split_ifs at hk with hcond
    · dsimp only [MgOf] at hk; simp only [map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly] at hk
      exact Or.inl ⟨hcond.1, hk⟩
    · rw [eval_layeredGradAPoly] at hk
      rcases (hvk_spec k hkn).2 with h' | h'
      · exact absurd h' hcond
      · exact Or.inr ⟨h'.1, h'.2.1, hk⟩
  · -- Subcase (ii): all `v ∈ Bit(n)` (`wt 2`) have `g_v ≡ 0`, so `v₂ n = false` and some `vStar ∈ Bit(n)` has `D_{vStar} ≢ 0`
    have hBitG0 : ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
        ∀ v : Vertex 4, Cube.weight v = 2 → v n = true →
          layeredGradA Q z₀ z₁ z₂ z₃ bot4V * layeredGradB Q z₀ z₁ z₂ z₃ v -
            layeredGradB Q z₀ z₁ z₂ z₃ bot4V * layeredGradA Q z₀ z₁ z₂ z₃ v = 0 := by
      intro z₀ z₁ z₂ z₃ hz v hv2 hvn
      by_contra hne
      exact hSub1 ⟨v, hv2, hvn, hMg_nz v ⟨z₀, z₁, z₂, z₃, hz, hne⟩⟩
    have hv2_nf : v₂ n = false := by
      by_contra hne
      have hvn : v₂ n = true := by cases h : v₂ n <;> simp_all
      exact hgv₂ (hBitG0 y₀ y₁ y₂ y₃ hgen0 v₂ hv₂ hvn)
    have hexD : ∃ vStar : Vertex 4, (Cube.weight vStar = 2 ∨ Cube.weight vStar = 3) ∧
        vStar n = true ∧
        ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
          eval ![z₀, z₁, z₂, z₃] (layeredGradAPoly Q vStar) = 0 := by
      by_contra hnone
      apply hBit0
      refine ⟨hBitG0, fun z₀ z₁ z₂ z₃ hz v hw hvn ↦ ?_⟩
      by_contra hne
      exact hnone ⟨v, hw, hvn, hMD_nz v ⟨z₀, z₁, z₂, z₃, hz, hne⟩⟩
    obtain ⟨vStar, hvStar_wt, hvStar_n, hMstar_nz⟩ := hexD
    have hStar_g0 : ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
        layeredGradA Q z₀ z₁ z₂ z₃ bot4V * layeredGradB Q z₀ z₁ z₂ z₃ vStar -
          layeredGradB Q z₀ z₁ z₂ z₃ bot4V * layeredGradA Q z₀ z₁ z₂ z₃ vStar = 0 := by
      intro z₀ z₁ z₂ z₃ hz
      rcases hvStar_wt with h2 | h3
      · exact hBitG0 z₀ z₁ z₂ z₃ hz vStar h2 hvStar_n
      · have hex : ∃ r : Fin 4, vStar = lagW3 r :=
          (by decide : ∀ v : Vertex 4, Cube.weight v = 3 → ∃ r : Fin 4, v = lagW3 r) vStar h3
        obtain ⟨r, rfl⟩ := hex
        obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hz z₃
        obtain ⟨hDAe, hDBe⟩ := layeredGrad_bot_eq_of_genericPoleTriple hC.multiAffine hΔ hW0R hz z₃
        have hdiag := eval_diag_topA_topB_eq_allDeg hC.multiAffine z₀ z₁ z₂ z₃
        have hE := poleGradE_eq_zero_of_topPropAt hC.multiAffine
          (by rw [hdiag.1]; exact hA0')
          (by rw [hdiag.2]; exact hB0')
          (hT (z₀ + 1) z₁ z₂) (hT (z₀ + 2) z₁ z₂) r
        rw [poleGradE_eq_allDeg hC.multiAffine (by rw [hdiag.1]; exact hA0') (by rw [hdiag.2]; exact hB0') r,
          ← layeredGradB_lagW3 hC.multiAffine, ← layeredGradA_lagW3 hC.multiAffine,
          ← hDAe, ← hDBe] at hE
        exact hE
    have hprod := genericPole_prod_not_all_zero
      (genericPole_prod_not_all_zero (hMg_nz v₂ ⟨y₀, y₁, y₂, y₃, hgen0, hgv₂⟩) hMstar_nz)
      (genericPole_prod_not_all_zero
        (genericPole_finset_prod_not_all_zero (Finset.univ.erase n)
          (fun k ↦ layeredGradAPoly Q (singV k)) hMδ_nz hne_gen)
        (genericPole_finset_prod_not_all_zero (Finset.univ.erase n) Mvk hMvk_nz hne_gen))
    push Not at hprod
    obtain ⟨z₀, z₁, z₂, z₃, hz, hzne⟩ := hprod
    simp only [map_mul, map_prod] at hzne
    have h1 := (mul_ne_zero_iff.mp hzne).1
    have h2 := (mul_ne_zero_iff.mp hzne).2
    have hg2_z := (mul_ne_zero_iff.mp h1).1
    have hDst_z := (mul_ne_zero_iff.mp h1).2
    have hδ_z := (mul_ne_zero_iff.mp h2).1
    have hvk_z := (mul_ne_zero_iff.mp h2).2
    dsimp only [MgOf] at hg2_z
    simp only [map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly] at hg2_z
    rw [eval_layeredGradAPoly] at hDst_z
    refine false_of_singlePoleLine_pairGraph hC hα hΔ hW0 hW0R hT n hδn_all hz
      (fun k hkn ↦ by
        have h := Finset.prod_ne_zero_iff.mp hδ_z k (Finset.mem_erase.mpr ⟨hkn, Finset.mem_univ k⟩)
        rwa [eval_layeredGradAPoly] at h)
      v₂ hv₂ hg2_z vStar hvStar_wt hvStar_n false
      (fun h ↦ absurd h (by decide)) (fun _ ↦ ⟨hv2_nf, hStar_g0, hDst_z⟩)
      vk (fun k hkn ↦ (hvk_spec k hkn).1) (fun k hkn ↦ ?_)
    have hk := Finset.prod_ne_zero_iff.mp hvk_z k (Finset.mem_erase.mpr ⟨hkn, Finset.mem_univ k⟩)
    dsimp only [Mvk] at hk; rw [dite_eq_left hkn] at hk
    split_ifs at hk with hcond
    · dsimp only [MgOf] at hk; simp only [map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly] at hk
      exact Or.inl ⟨hcond.1, hk⟩
    · rw [eval_layeredGradAPoly] at hk
      rcases (hvk_spec k hkn).2 with h' | h'
      · exact absurd h' hcond
      · exact Or.inr ⟨h'.1, h'.2.1, hk⟩

/-- **World II S2 reduced to `HypWorldIIS2FifthSingNarrow`, `HypWorldIIS2FifthTopPoleLineStar`,
and `HypWorldIIS2FifthFlatPropBotNarrow`.** -/
theorem hypWorldIIS2_of_all_narrow_star [IsAlgClosed K] [CharZero K]
    (hG : HypWorldIIS2FifthSingNarrow K)
    (hPL : HypWorldIIS2FifthTopPoleLineStar K)
    (hR : HypWorldIIS2FifthFlatPropBotNarrow K) : HypWorldIIS2 K :=
  hypWorldIIS2_of_all_narrow hG (hypWorldIIS2FifthTopPoleLineNarrow_of_star hPL) hR

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
