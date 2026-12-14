module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VOffRank

/-!
# World II, S2, case (T): pair-coordinate rank condition on a pole line (lane S2V)

Extends `World2S2VOffRank.lean` by adding ONE extra pair/triple coordinate `S : Vertex 5`
(`2 ≤ Cube.weight S < 4`, invisible to two upper faces `j, l`, i.e., `S j = false ∧ S l = false`)
to the bottom and weight-1 block `[bot, {1}, {2}, {3}, {4}]` (with `{0}` set to `0`).

Unlike the bottom + weight-1 block alone (whose determinant vanishes identically on the pole family),
the `5 × 5` system using `[bot, {1}, {2}, {3}, S]` (with `{0} = {4} = 0`) has closed-form
determinant `poleLinePairDet α β δ γ w = β * P₀ - α * P₁`, which is generically nonzero on the
pole family whenever `u_low ∦ D_low` and ANY single weight-2 entry `g_v` (`v ∈ {02,03,12,13,23}`)
is nonzero.

* `exists_solve_faces_poleLine_with_extra`: closed-form solution of the `5 × 5` linear system for
  any extra column `w : Fin 5 → K` with `poleLinePairDet α β δ γ w ≠ 0`.
* `lowPlusDir`, `offCons_lowPlusDir`: the constraint form evaluated on `lowDir r₀ r + p • δ_S`.
* `exists_pairDir_offPoleLine`: discharges `hsolve` of `World2S2VOffTransfer.homogPart_upLimB_eq_zero`
  for any pair `(j, l)` possessing an invisible vertex `S` with nonzero `poleLineOffDet Q b ζ S`.
* `homogPart_upLimB_eq_zero_of_poleLineDet`: direct specialization of `homogPart_upLimB_eq_zero`
  using `poleLineAdj Q b ζ` (connectedness of the 5-vertex graph of nonzero `5 × 5` determinants).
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
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. Exact `5 × 5` closed-form rank lemma with one extra coordinate -/

/-- Effective row-1 coefficient of the extra coordinate `w` after eliminating rows `2, 3, 4`. -/
def poleLineP1 (γ : Fin 4 → K) (w : Fin 5 → K) : K :=
  w 1 - γ 1 * ((w 4 - w 3) / γ 3 + (w 3 - w 2) / γ 2) - γ 2 * ((w 4 - w 3) / γ 3)

/-- Effective row-0 coefficient of the extra coordinate `w` after eliminating rows `2, 3, 4`. -/
def poleLineP0 (δ γ : Fin 4 → K) (w : Fin 5 → K) : K :=
  w 0 - δ 1 * ((w 4 - w 3) / γ 3 + (w 3 - w 2) / γ 2) - δ 2 * ((w 4 - w 3) / γ 3)

/-- The exact `2 × 2` reduced determinant `β * P₀ - α * P₁` (proportional to the `5 × 5` minor on
columns `[bot, {1}, {2}, {3}, S]` with `{0} = {4} = 0`). -/
def poleLinePairDet (α β : K) (δ γ : Fin 4 → K) (w : Fin 5 → K) : K :=
  β * poleLineP0 δ γ w - α * poleLineP1 γ w

/-- **Exact `5 × 5` solvability with one extra column `w`.**
Row `0` has `(α; δ; w 0)` with `δ 0 = 0`, rows `1..4` have `(β; γ; w m)`. Whenever
`γ 1 ≠ 0`, `γ 2 ≠ 0`, `γ 3 ≠ 0` and `poleLinePairDet α β δ γ w ≠ 0`, every right-hand side
`T : Fin 5 → K` is attained with `r 0 = 0` (and `r 4 = 0`). -/
theorem exists_solve_faces_poleLine_with_extra (α β : K) (δ γ : Fin 4 → K) (w : Fin 5 → K)
    (hδ0 : δ 0 = 0) (hγ1 : γ 1 ≠ 0) (hγ2 : γ 2 ≠ 0) (hγ3 : γ 3 ≠ 0)
    (hdet : poleLinePairDet α β δ γ w ≠ 0) (T : Fin 5 → K) :
    ∃ (r₀ p : K) (r : Fin 5 → K), r 0 = 0 ∧
      α * r₀ + (∑ n : Fin 4, δ n * r ((0 : Fin 5).succAbove n)) + w 0 * p = T 0 ∧
      ∀ m : Fin 5, m ≠ 0 →
        β * r₀ + (∑ n : Fin 4, γ n * r (m.succAbove n)) + w m * p = T m := by
  set a1 := (T 2 - T 1) / γ 1 with ha1
  set a2 := (T 3 - T 2) / γ 2 with ha2
  set a3 := (T 4 - T 3) / γ 3 with ha3
  set b1 := (w 2 - w 1) / γ 1 with hb1
  set b2 := (w 3 - w 2) / γ 2 with hb2
  set b3 := (w 4 - w 3) / γ 3 with hb3
  set U1 := T 1 - γ 1 * (a3 + a2) - γ 2 * a3 with hU1
  set U0 := T 0 - δ 1 * (a3 + a2) - δ 2 * a3 with hU0
  set P1 := poleLineP1 γ w with hP1
  set P0 := poleLineP0 δ γ w with hP0
  set dt := poleLinePairDet α β δ γ w with hdt
  set r₀ := (U1 * P0 - U0 * P1) / dt with hr₀
  set p := (β * U0 - α * U1) / dt with hp
  have hP1_eq : P1 = w 1 - γ 1 * (b3 + b2) - γ 2 * b3 := rfl
  have hP0_eq : P0 = w 0 - δ 1 * (b3 + b2) - δ 2 * b3 := rfl
  have hdt_eq : dt = β * P0 - α * P1 := rfl
  have e1 : β * r₀ + P1 * p = T 1 - γ 1 * (a3 + a2) - γ 2 * a3 := by
    rw [hr₀, hp]; field_simp [hdet]; rw [hdt_eq, hU1]; ring
  have e0 : α * r₀ + P0 * p = T 0 - δ 1 * (a3 + a2) - δ 2 * a3 := by
    rw [hr₀, hp]; field_simp [hdet]; rw [hdt_eq, hU0]; ring
  have g1 : γ 1 * (a1 - b1 * p) + (w 2 - w 1) * p = T 2 - T 1 := by
    rw [ha1, hb1]; field_simp [hγ1]; ring
  have g2 : γ 2 * (a2 - b2 * p) + (w 3 - w 2) * p = T 3 - T 2 := by
    rw [ha2, hb2]; field_simp [hγ2]; ring
  have g3 : γ 3 * (a3 - b3 * p) + (w 4 - w 3) * p = T 4 - T 3 := by
    rw [ha3, hb3]; field_simp [hγ3]; ring
  set c1 := a1 - b1 * p
  set c2 := a2 - b2 * p
  set c3 := a3 - b3 * p
  refine ⟨r₀, p, ![0, c3 + c2 + c1, c3 + c2, c3, 0], rfl, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, hδ0]
    simp [Fin.succAbove, c2, c3]
    linear_combination e0 - p * hP0_eq
  · intro m hm
    fin_cases m
    · exact absurd rfl hm
    · simp only [Fin.sum_univ_four]
      simp [Fin.succAbove, c2, c3]
      linear_combination e1 - p * hP1_eq
    · simp only [Fin.sum_univ_four]
      simp [Fin.succAbove, c1, c2, c3]
      linear_combination e1 - p * hP1_eq + g1
    · simp only [Fin.sum_univ_four]
      simp [Fin.succAbove, c1, c2, c3]
      linear_combination e1 - p * hP1_eq + g1 + g2
    · simp only [Fin.sum_univ_four]
      simp [Fin.succAbove, c1, c2, c3]
      linear_combination e1 - p * hP1_eq + g1 + g2 + g3

/-! ### 2. Lifting `lowDir + p • δ_S` to `offM + ζ • offN` -/

/-- Direction supported on the bottom, weight-1 vertices, and one extra 5-cube vertex `S`. -/
def lowPlusDir (r₀ : K) (r : Fin 5 → K) (S : Vertex 5) (p : K) : Vertex 5 → K :=
  fun V ↦ lowDir r₀ r V + if V = S then p else 0

theorem lowPlusDir_zero_of_seen (r₀ : K) (r : Fin 5 → K) (S : Vertex 5) (p : K)
    (j l : Fin 5) (hSj : S j = false) (hSl : S l = false) (V : Vertex 5)
    (hV : 2 ≤ Cube.weight V) (hseen : V j = true ∨ V l = true) :
    lowPlusDir r₀ r S p V = 0 := by
  unfold lowPlusDir
  have hne : V ≠ S := by
    intro hEq
    subst hEq
    rcases hseen with hj | hl
    · rw [hSj] at hj; exact absurd hj (by decide)
    · rw [hSl] at hl; exact absurd hl (by decide)
  rw [lowDir_of_two_le r₀ r V hV, ite_eq_right hne, add_zero]

/-- Coefficient of the constraint form of face `m` on the 5-cube vertex `S` (`weight S < 4`). -/
def offCoefV5 (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (ζ : K) (m : Fin 5)
    (S : Vertex 5) : K :=
  if S m = false ∧ Cube.weight S < 4 then offCoef Q b ζ m (Fin.removeNth m S) else 0

private theorem insertNth_false_eq_iff : ∀ (m : Fin 5) (v : Vertex 4) (S : Vertex 5),
    v ≠ top4V →
    ((Fin.insertNth m false v : Vertex 5) = S ↔
      S m = false ∧ Cube.weight S < 4 ∧ v = Fin.removeNth m S) := by decide

theorem offCons_lowPlusDir (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (ζ : K)
    (r₀ : K) (r : Fin 5 → K) (S : Vertex 5) (p : K) (m : Fin 5) :
    offM Q b (lowPlusDir r₀ r S p) m + ζ * offN Q b (lowPlusDir r₀ r S p) m =
      offCoef Q b ζ m bot4V * r₀ +
        (∑ n : Fin 4, offCoef Q b ζ m (singV n) * r (m.succAbove n)) +
        offCoefV5 Q b ζ m S * p := by
  classical
  have hlin : lowPlusDir r₀ r S p = fun V ↦ lowDir r₀ r V + 1 * (if V = S then p else 0) := by
    funext V; simp [lowPlusDir]
  rw [hlin, offM_lin, offN_lin]
  simp only [one_mul]
  have hdelta : offM Q b (fun V ↦ if V = S then p else 0) m +
      ζ * offN Q b (fun V ↦ if V = S then p else 0) m = offCoefV5 Q b ζ m S * p := by
    unfold offM offN
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ v : Vertex 4,
        eval (lower4 b m) (pderiv v (killVarBT top4V Q)) * lowEta (fun V ↦ if V = S then p else 0) m v +
          ζ * (eval (lower4 b m) (pderiv v (pderiv top4V Q)) *
            lowEta (fun V ↦ if V = S then p else 0) m v) =
        if v ≠ top4V ∧ (Fin.insertNth m false v : Vertex 5) = S then offCoef Q b ζ m v * p else 0 := by
      intro v
      unfold lowEta offCoef
      by_cases hv : v = top4V
      · subst hv; simp
      · rw [ite_eq_right hv]
        by_cases hins : (Fin.insertNth m false v : Vertex 5) = S
        · simp only [hv, ne_eq, not_false_eq_true, hins, and_self, ite_true]; ring
        · simp only [hv, ne_eq, not_false_eq_true, hins, and_false, ite_false]; ring
    simp only [hterm]
    unfold offCoefV5
    by_cases hS : S m = false ∧ Cube.weight S < 4
    · rw [ite_eq_left hS]
      set v₀ : Vertex 4 := Fin.removeNth m S
      have hv₀_ne : v₀ ≠ top4V := by
        intro htop
        have hw : Cube.weight (Fin.insertNth m false v₀ : Vertex 5) = 4 := by
          rw [htop]
          exact (by decide : ∀ k : Fin 5, Cube.weight (Fin.insertNth k false top4V : Vertex 5) = 4) m
        have hins : (Fin.insertNth m false v₀ : Vertex 5) = S := by
          have h1 : ∀ (m : Fin 5) (S : Vertex 5), S m = false →
              (Fin.insertNth m false (Fin.removeNth m S) : Vertex 5) = S := by decide
          exact h1 m S hS.1
        rw [hins] at hw; omega
      have hins₀ : (Fin.insertNth m false v₀ : Vertex 5) = S :=
        (insertNth_false_eq_iff m v₀ S hv₀_ne).mpr ⟨hS.1, hS.2, rfl⟩
      rw [Finset.sum_eq_single v₀]
      · simp [hv₀_ne, hins₀]
      · intro v _ hne
        refine ite_eq_right fun ⟨hvne, hins⟩ ↦ ?_
        exact hne ((insertNth_false_eq_iff m v S hvne).mp hins).2.2
      · intro h; exact absurd (Finset.mem_univ v₀) h
    · rw [ite_eq_right hS, zero_mul]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [ite_eq_right]
      intro h
      have h1 := (insertNth_false_eq_iff m v S h.1).mp h.2
      exact hS ⟨h1.1, h1.2.1⟩
  have hlow := offCons_lowDir Q b ζ r₀ r m
  linear_combination hlow + hdelta

/-! ### 3. Discharging `hsolve` and `homogPart_upLimB_eq_zero` on a pole line -/

/-- The `5 × 5` pole-line determinant for an extra vertex `S` at base data `b` and limits `ζ`. -/
def poleLineOffDet (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (ζ : Fin 5 → K)
    (S : Vertex 5) : K :=
  poleLinePairDet
    (offCoef Q b (ζ 0) 0 bot4V)
    (offCoef Q b (ζ 1) 1 bot4V)
    (fun n ↦ offCoef Q b (ζ 0) 0 (singV n))
    (fun n ↦ offCoef Q b (ζ 1) 1 (singV n))
    (fun m ↦ offCoefV5 Q b (ζ m) m S)

/-- Two upper faces `j, l` are adjacent if some weight-`2` or weight-`3` vertex `S` invisible to
both `j` and `l` has nonzero `5 × 5` pole-line determinant. -/
def poleLineAdj (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (ζ : Fin 5 → K)
    (j l : Fin 5) : Prop :=
  ∃ S : Vertex 5, 2 ≤ Cube.weight S ∧ Cube.weight S < 4 ∧
    S j = false ∧ S l = false ∧ poleLineOffDet Q b ζ S ≠ 0

/-- **Pair-coordinate solvability for `hsolve` on a pole line.** -/
theorem exists_pairDir_offPoleLine (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (ζ : Fin 5 → K)
    (hsame : ∀ m : Fin 5, m ≠ 0 → ∀ v : Vertex 4,
      offCoef Q b (ζ m) m v = offCoef Q b (ζ 1) 1 v)
    (hδ0 : offCoef Q b (ζ 0) 0 (singV 0) = 0)
    (hγ1 : offCoef Q b (ζ 1) 1 (singV 1) ≠ 0)
    (hγ2 : offCoef Q b (ζ 1) 1 (singV 2) ≠ 0)
    (hγ3 : offCoef Q b (ζ 1) 1 (singV 3) ≠ 0)
    {j l : Fin 5} (hadj : poleLineAdj Q b ζ j l) (T : Fin 5 → K) :
    ∃ ρ : Vertex 5 → K,
      (∀ V : Vertex 5, 2 ≤ Cube.weight V → (V j = true ∨ V l = true) → ρ V = 0) ∧
      ∀ m : Fin 5, offM Q b ρ m + ζ m * offN Q b ρ m = T m := by
  obtain ⟨S, -, -, hSj, hSl, hdet⟩ := hadj
  obtain ⟨r₀, p, r, -, h0, hm⟩ := exists_solve_faces_poleLine_with_extra
    (offCoef Q b (ζ 0) 0 bot4V) (offCoef Q b (ζ 1) 1 bot4V)
    (fun n ↦ offCoef Q b (ζ 0) 0 (singV n)) (fun n ↦ offCoef Q b (ζ 1) 1 (singV n))
    (fun m ↦ offCoefV5 Q b (ζ m) m S) hδ0 hγ1 hγ2 hγ3 hdet T
  refine ⟨lowPlusDir r₀ r S p, fun V hV hseen ↦ lowPlusDir_zero_of_seen r₀ r S p j l hSj hSl V hV hseen,
    fun m ↦ ?_⟩
  rw [offCons_lowPlusDir]
  by_cases hm0 : m = 0
  · subst hm0; exact h0
  · rw [hsame m hm0 bot4V]
    simp only [hsame m hm0 (singV _)]
    exact hm m hm0

/-- **Direct transfer theorem on a pole line via pair/triple coordinates.**
Specializes `World2S2VOffTransfer.homogPart_upLimB_eq_zero` to any base data `b` where lower faces
`1..4` share one constraint vector, face `0` has `δ₀ = 0`, `γ₁ γ₂ γ₃ ≠ 0`, and the graph
`poleLineAdj Q b (offLim Q b η)` is connected. -/
theorem homogPart_upLimB_eq_zero_of_poleLineDet [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (b : InitialData 4 K) (q r : K)
    (hb2 : ∀ S : InitialVertex 4, Cube.weight S.1 = 2 → b S = q)
    (hb3 : ∀ S : InitialVertex 4, Cube.weight S.1 = 3 → b S = r)
    (hB0 : ∀ m, offInd Q b m → eval (lower4 b m) (killVarBT top4V Q) = 0)
    (c : K) (k : ℕ) (hk : 1 ≤ k)
    (hOrd : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = q) →
      (∀ v, Cube.weight v = 2 → P v = r) →
        ∀ m < k, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0)
    (η : Vertex 5 → K) (hN : ∀ m : Fin 5, offInd Q b m → offN Q b η m ≠ 0)
    (hreg : ∀ k' : Fin 5, eval (upLimB b (offLim Q b η) k') (pderiv top4V Q) ≠ 0)
    (hsame : ∀ m : Fin 5, m ≠ 0 → ∀ v : Vertex 4,
      offCoef Q b (offLim Q b η m) m v = offCoef Q b (offLim Q b η 1) 1 v)
    (hδ0 : offCoef Q b (offLim Q b η 0) 0 (singV 0) = 0)
    (hγ1 : offCoef Q b (offLim Q b η 1) 1 (singV 1) ≠ 0)
    (hγ2 : offCoef Q b (offLim Q b η 1) 1 (singV 2) ≠ 0)
    (hγ3 : offCoef Q b (offLim Q b η 1) 1 (singV 3) ≠ 0)
    (hconn : ∀ j l : Fin 5, Relation.ReflTransGen (poleLineAdj Q b (offLim Q b η)) j l)
    (i : Fin 5) :
    homogPartBT k (shiftPolyBT (upLimB b (offLim Q b η) i) (topAt c Q)) = 0 := by
  refine homogPart_upLimB_eq_zero hMA hcross b q r hb2 hb3 hB0 c k hk hOrd η hN hreg
    (poleLineAdj Q b (offLim Q b η)) ?_ hconn i
  intro j l hadj Δ
  obtain ⟨ρ, hρ0, hρeq⟩ := exists_pairDir_offPoleLine Q b (offLim Q b η) hsame hδ0 hγ1 hγ2 hγ3 hadj
    (fun m ↦ offM Q b Δ m + offLim Q b η m * offN Q b Δ m)
  exact ⟨ρ, hρ0, fun m _ ↦ hρeq m⟩

/-! ### 4. The `s = 0` Branch-1 Miracle (low-block rank 4 when faces `0` and `1` coincide) -/

/-- **Low-block solvability when faces `0` and `1` have identical constraint forms.**
If row `0` and row `1` have the same constraint vector (for example at `s = 0` when `δ₀ = 0` and
all bit-0 entries vanish, forcing `ζ₀ = ζ₁` while `ζ₁, ζ₂, ζ₃, ζ₄` remain free), and rows `1..4`
have coefficients `(β_m; γ_m)` with `γ_{m, 0} = 0` and `β₁ ≠ 0`, `γ_{2, 1} ≠ 0`, `γ_{3, 2} ≠ 0`,
`γ_{4, 3} ≠ 0` — or even more simply, when all four rows `1..4` share `(β; γ)` (`γ 0 = 0`,
`β ≠ 0`, `γ 1 ≠ 0`, `γ 2 ≠ 0`, `γ 3 ≠ 0`): every `T : Fin 5 → K` with `T 0 = T 1` is attained in
the bottom + weight-1 block alone (with `r 0 = r 4 = 0`), so `hsolve` holds for ALL pairs `(j, l)`! -/
theorem exists_solve_faces_branch1_miracle (β : K) (γ : Fin 4 → K)
    (hβ : β ≠ 0) (hγ1 : γ 1 ≠ 0) (hγ2 : γ 2 ≠ 0) (hγ3 : γ 3 ≠ 0)
    (T : Fin 5 → K) :
    ∃ (r₀ : K) (r : Fin 5 → K), r 0 = 0 ∧
      ∀ m : Fin 5, m ≠ 0 → β * r₀ + ∑ n : Fin 4, γ n * r (m.succAbove n) = T m := by
  set a1 := (T 2 - T 1) / γ 1 with ha1
  set a2 := (T 3 - T 2) / γ 2 with ha2
  set a3 := (T 4 - T 3) / γ 3 with ha3
  set r₀ := (T 1 - γ 1 * (a3 + a2) - γ 2 * a3) / β with hr₀
  have e1 : β * r₀ = T 1 - γ 1 * (a3 + a2) - γ 2 * a3 := by
    rw [hr₀]; exact mul_div_cancel₀ _ hβ
  have g1 : γ 1 * a1 = T 2 - T 1 := by rw [ha1]; exact mul_div_cancel₀ _ hγ1
  have g2 : γ 2 * a2 = T 3 - T 2 := by rw [ha2]; exact mul_div_cancel₀ _ hγ2
  have g3 : γ 3 * a3 = T 4 - T 3 := by rw [ha3]; exact mul_div_cancel₀ _ hγ3
  refine ⟨r₀, ![0, a3 + a2 + a1, a3 + a2, a3, 0], rfl, fun m hm ↦ ?_⟩
  fin_cases m
  · exact absurd rfl hm
  · simp only [Fin.sum_univ_four]; simp [Fin.succAbove]; linear_combination e1
  · simp only [Fin.sum_univ_four]; simp [Fin.succAbove]; linear_combination e1 + g1
  · simp only [Fin.sum_univ_four]; simp [Fin.succAbove]; linear_combination e1 + g1 + g2
  · simp only [Fin.sum_univ_four]; simp [Fin.succAbove]; linear_combination e1 + g1 + g2 + g3

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
