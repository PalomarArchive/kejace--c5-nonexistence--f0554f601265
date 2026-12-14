module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaPoleStep
public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve

/-!
# Pure-Kernel Leaf `(α)` Wronskian Collapse & Weight-3 Constant Structure (`d ≤ 16`)

This module builds directly on `LeafAlphaPoleStep` (`omega6_dvd_M0_of_leafAlpha`,
`not_omega6W2_dvd_topBSub`, `not_omega6W2_dvd_topASub`) and `LeafAlphaClosure` to establish:

1. **`rank1PairSub` & `leafAlpha_W1_const_wronskian_w3_on_rank1`:**
   For every distinct pair `j₀ ≠ i` in `Fin 5`, the exact rank-1 slice `rank1PairSub j₀ i` sets
   `Ω₆(lowerW2 · j₀) = 0`, keeps `Ω₆(lowerW2 · k) ≠ 0` for all `k ≠ j₀`, and leaves ALL 11
   non-weight-3 vertices of BOTH `upper i` and `upper j₀` completely unchanged!
   Combined with `omega6_dvd_M0_of_leafAlpha` and `leafAlpha_W1_const_cross`, this yields
   `eval (leafAlphaUpperProf P x₀ x₁ a i) (wronskianSub P (w3Sub (dIdx i j₀))) * eval (leafAlphaUpperProf P x₀ x₁ a j₀) (topASub P) = 0`
   (and similarly for `topBSub P`).
2. **`wronskianAlphaBeta_eq_zero_of_leafAlpha`:**
   Unconditionally proves `∀ m : Fin 4, wronskianAlphaBeta P m = 0` for EVERY `AllDegCandidate P`
   over ANY infinite field `K` in Leaf `(α)` (`VanishFourS1Blocks P` with `w1DiagAlpha P ≠ 0`)!
3. **`leafAlpha_w3Const_cross_and_wronskians`:**
   At every `(x₀, x₁)` with `∃ y₀, α(x₀, x₁, y₀) ≠ 0` and unique ratio `c : K` (`β = -c · α`),
   establishes full `{W₀ = x₁, W₃ = c⁴}` cross-proportionality AND vanishing of all four weight-3
   Wronskians `wronskianSub P (w3Sub m)` (times `topASub P` / `topBSub P`).
4. **`commonTranslate_leafAlpha`:**
   Exact transport of Leaf `(α)` (`AllDegCandidate`, `VanishFourS1Blocks`, `w1DiagAlpha`, `w1DiagBeta`)
   under `commonTranslate c P`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

section Rank1PairAndWronskianAlphaBeta

variable {K : Type*} [Field K]

/-- Weight-2 vertex of `InitialVertex 4` with exactly bits `a` and `b` equal to `true` (for `a ≠ b`). -/
def edgeW2 (a b : Fin 5) (hab : a ≠ b) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k = a ∨ k = b), by
    revert a b hab; decide⟩

/-- The two `true` coordinates `(a, b)` (`a < b`) of a weight-2 vertex `w : InitialVertex 4`. -/
def _p_GlobalO1LevelInf_LeafAlphaClose_w2Pair (w : Vertex 5) : Fin 5 × Fin 5 :=
  let a : Fin 5 :=
    if w 0 then 0 else if w 1 then 1 else if w 2 then 2 else if w 3 then 3 else 4
  let b : Fin 5 :=
    if w 4 then 4 else if w 3 then 3 else if w 2 then 2 else if w 1 then 1 else 0
  (a, b)

/-- Rank-1 substitution for ANY distinct pair `(j₀, i)` in `Fin 5`:
leaves EVERY vertex of `InitialVertex 4` unchanged EXCEPT the 3 weight-2 vertices `w` with
`w.1 j₀ = false ∧ w.1 i = false` (edges `{a, b}` disjoint from `{j₀, i}`), which are replaced by
`X (edge {i, a}) * X (edge {i, b})`.
Notice ALL 11 non-weight-3 vertices of BOTH `upper i` and `upper j₀` are 100% UNCHANGED! -/
noncomputable def rank1PairSub (j₀ i : Fin 5) (w : InitialVertex 4) :
    MvPolynomial (InitialVertex 4) K :=
  if _ : Cube.weight w.1 = 2 ∧ w.1 j₀ = false ∧ w.1 i = false then
    let p := _p_GlobalO1LevelInf_LeafAlphaClose_w2Pair w.1
    if hia : i ≠ p.1 then
      if hib : i ≠ p.2 then X (edgeW2 i p.1 hia) * X (edgeW2 i p.2 hib) else X w
    else X w
  else X w

/-- Complementary rank-1 vanishing of `omega6Poly`: `![s2 s3, s1 s3, s1 s2, s0 s3, s0 s2, s0 s1]`. -/
theorem eval_omega6Poly_rank1_compl (s : Fin 4 → K) :
    eval ![s 2 * s 3, s 1 * s 3, s 1 * s 2, s 0 * s 3, s 0 * s 2, s 0 * s 1] (omega6Poly (K := K)) = 0 := by
  rw [eval_omega6Poly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private def lagW2First : Fin 6 → Fin 4
  | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => 0

private def lagW2Second : Fin 6 → Fin 4
  | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1

/-- On `rank1PairSub j₀ i`, `omega6Poly` vanishes identically on `lower j₀`! -/
theorem eval_rank1PairSub_omega6_zero {j₀ i : Fin 5} (hji : j₀ ≠ i) (a : InitialData 4 K) :
    eval (fun s : Fin 6 ↦ eval a (rank1PairSub j₀ i (lowerInitSub j₀ (lagW2Sub s)))) omega6Poly = 0 := by
  let s : Fin 4 → K := fun r ↦
    if h : i = j₀.succAbove r then 1 else a (edgeW2 i (j₀.succAbove r) h)
  have hfn : (fun k : Fin 6 ↦ eval a (rank1PairSub j₀ i (lowerInitSub j₀ (lagW2Sub k)))) =
      ![s 2 * s 3, s 1 * s 3, s 1 * s 2, s 0 * s 3, s 0 * s 2, s 0 * s 1] := by
    have hcase : ∀ j' i' : Fin 5, j' ≠ i' → ∀ k' : Fin 6,
        let w := lowerInitSub j' (lagW2Sub k')
        let q1 := lagW2First k'
        let q2 := lagW2Second k'
        (w.1 i' = false ∧
          Cube.weight w.1 = 2 ∧ w.1 j' = false ∧
          (_p_GlobalO1LevelInf_LeafAlphaClose_w2Pair w.1).1 = j'.succAbove q1 ∧ (_p_GlobalO1LevelInf_LeafAlphaClose_w2Pair w.1).2 = j'.succAbove q2 ∧
          i' ≠ j'.succAbove q1 ∧ i' ≠ j'.succAbove q2) ∨
        (w.1 i' = true ∧ i' = j'.succAbove q1 ∧ i' ≠ j'.succAbove q2 ∧
          w.1 = (fun r : Fin 5 ↦ decide (r = i' ∨ r = j'.succAbove q2))) ∨
        (w.1 i' = true ∧ i' = j'.succAbove q2 ∧ i' ≠ j'.succAbove q1 ∧
          w.1 = (fun r : Fin 5 ↦ decide (r = i' ∨ r = j'.succAbove q1))) := by
      decide
    funext k
    rcases hcase j₀ i hji k with
      ⟨hwi, hw2, hwj, hp1, hp2, hne1, hne2⟩ | ⟨hwi, heq1, hne2, hval⟩ | ⟨hwi, heq2, hne1, hval⟩
    · have hcond : Cube.weight (lowerInitSub j₀ (lagW2Sub k)).1 = 2 ∧
          (lowerInitSub j₀ (lagW2Sub k)).1 j₀ = false ∧
          (lowerInitSub j₀ (lagW2Sub k)).1 i = false := ⟨hw2, hwj, hwi⟩
      dsimp only [rank1PairSub]
      rw [dite_eq_left hcond]
      have hia : i ≠ (_p_GlobalO1LevelInf_LeafAlphaClose_w2Pair (lowerInitSub j₀ (lagW2Sub k)).1).1 := hp1 ▸ hne1
      have hib : i ≠ (_p_GlobalO1LevelInf_LeafAlphaClose_w2Pair (lowerInitSub j₀ (lagW2Sub k)).1).2 := hp2 ▸ hne2
      rw [dite_eq_left hia, dite_eq_left hib, map_mul, eval_X, eval_X]
      have he1 : edgeW2 i (_p_GlobalO1LevelInf_LeafAlphaClose_w2Pair (lowerInitSub j₀ (lagW2Sub k)).1).1 hia =
          edgeW2 i (j₀.succAbove (lagW2First k)) hne1 := by
        apply Subtype.ext; ext r; simp [edgeW2, hp1]
      have he2 : edgeW2 i (_p_GlobalO1LevelInf_LeafAlphaClose_w2Pair (lowerInitSub j₀ (lagW2Sub k)).1).2 hib =
          edgeW2 i (j₀.succAbove (lagW2Second k)) hne2 := by
        apply Subtype.ext; ext r; simp [edgeW2, hp2]
      rw [he1, he2]
      fin_cases k <;> (dsimp only [lagW2First, lagW2Second] at hne1 hne2 ⊢; simp [s, hne1, hne2])
    · have hcond : ¬ (Cube.weight (lowerInitSub j₀ (lagW2Sub k)).1 = 2 ∧
          (lowerInitSub j₀ (lagW2Sub k)).1 j₀ = false ∧
          (lowerInitSub j₀ (lagW2Sub k)).1 i = false) := by simp [hwi]
      dsimp only [rank1PairSub]
      rw [dite_eq_right hcond, eval_X]
      have hw_eq : lowerInitSub j₀ (lagW2Sub k) = edgeW2 i (j₀.succAbove (lagW2Second k)) hne2 :=
        Subtype.ext hval
      rw [hw_eq]
      fin_cases k <;> (dsimp only [lagW2First, lagW2Second] at heq1 hne2 ⊢; simp [s, heq1, hne2])
    · have hcond : ¬ (Cube.weight (lowerInitSub j₀ (lagW2Sub k)).1 = 2 ∧
          (lowerInitSub j₀ (lagW2Sub k)).1 j₀ = false ∧
          (lowerInitSub j₀ (lagW2Sub k)).1 i = false) := by simp [hwi]
      dsimp only [rank1PairSub]
      rw [dite_eq_right hcond, eval_X]
      have hw_eq : lowerInitSub j₀ (lagW2Sub k) = edgeW2 i (j₀.succAbove (lagW2First k)) hne1 :=
        Subtype.ext hval
      rw [hw_eq]
      fin_cases k <;> (dsimp only [lagW2First, lagW2Second] at heq2 hne1 ⊢; simp [s, heq2, hne1])
  rw [hfn]
  exact eval_omega6Poly_rank1_compl s

/-- `rank1PairSub j₀ i` is the identity on every vertex `w` with `w.1 j₀ = true ∨ w.1 i = true`
(in particular on ALL non-weight-3 vertices of `upper j₀` and `upper i`, and all weight ≠ 2 vertices!). -/
theorem rank1PairSub_eq_X_of_ne {j₀ i : Fin 5} {w : InitialVertex 4}
    (hw : Cube.weight w.1 ≠ 2 ∨ w.1 j₀ = true ∨ w.1 i = true) :
    rank1PairSub (K := K) j₀ i w = X w := by
  dsimp only [rank1PairSub]
  have hcond : ¬ (Cube.weight w.1 = 2 ∧ w.1 j₀ = false ∧ w.1 i = false) := by
    rintro ⟨h1, h2, h3⟩
    rcases hw with h | h | h
    · exact h h1
    · exact Bool.false_ne_true (h2.symm.trans h)
    · exact Bool.false_ne_true (h3.symm.trans h)
  exact dite_eq_right hcond

/-- `rank1PairSub j₀ i` keeps `rename (lowerInitSub k) omega6W2` nonzero for ALL `k ≠ j₀`
(proved in every field `K`, arbitrary characteristic, via explicit `{0, 1}` witnesses giving `±1`)! -/
theorem aeval_rank1PairSub_omega6_ne_zero {j₀ i k : Fin 5} (hji : j₀ ≠ i) (hkj : k ≠ j₀) :
    aeval (rank1PairSub (K := K) j₀ i) (rename (lowerInitSub k) (omega6W2 (K := K))) ≠ 0 := by
  have hex : ∃ S : Finset (Fin 5 × Fin 5),
      let aZ : InitialVertex 4 → ℤ := fun w ↦
        if Cube.weight w.1 = 2 ∧ (_p_GlobalO1LevelInf_LeafAlphaClose_w2Pair w.1) ∈ S then 1 else 0
      let evZ (w : InitialVertex 4) : ℤ :=
        if Cube.weight w.1 = 2 ∧ w.1 j₀ = false ∧ w.1 i = false then
          let p := _p_GlobalO1LevelInf_LeafAlphaClose_w2Pair w.1
          if hia : i ≠ p.1 then
            if hib : i ≠ p.2 then aZ (edgeW2 i p.1 hia) * aZ (edgeW2 i p.2 hib) else aZ w
          else aZ w
        else aZ w
      let w6 : Fin 6 → ℤ := fun r ↦ evZ (lowerInitSub k (lagW2Sub r))
      (w6 0 * w6 1 * w6 4 - w6 0 * w6 1 * w6 5 + w6 0 * w6 2 * w6 5 - w6 0 * w6 2 * w6 3 +
       w6 0 * w6 3 * w6 5 - w6 0 * w6 4 * w6 5 + w6 1 * w6 2 * w6 3 - w6 1 * w6 2 * w6 4 -
       w6 1 * w6 3 * w6 4 + w6 1 * w6 4 * w6 5 + w6 2 * w6 3 * w6 4 - w6 2 * w6 3 * w6 5 = 1 ∨
       w6 0 * w6 1 * w6 4 - w6 0 * w6 1 * w6 5 + w6 0 * w6 2 * w6 5 - w6 0 * w6 2 * w6 3 +
       w6 0 * w6 3 * w6 5 - w6 0 * w6 4 * w6 5 + w6 1 * w6 2 * w6 3 - w6 1 * w6 2 * w6 4 -
       w6 1 * w6 3 * w6 4 + w6 1 * w6 4 * w6 5 + w6 2 * w6 3 * w6 4 - w6 2 * w6 3 * w6 5 = -1) := by
    by_cases hki : k = i
    · subst k
      have h3 : ∃ a b c : Fin 5, a ≠ j₀ ∧ a ≠ i ∧ b ≠ j₀ ∧ b ≠ i ∧ c ≠ j₀ ∧ c ≠ i ∧
          a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        revert j₀ i hji; decide
      obtain ⟨a, b, c, haj, hai, hbj, hbi, hcj, hci, hab, hac, hbc⟩ := h3
      let mk (u v : Fin 5) : Fin 5 × Fin 5 := if u < v then (u, v) else (v, u)
      refine ⟨{mk j₀ a, mk j₀ c, mk i a, mk i b}, ?_⟩
      revert j₀ i hji a b c haj hai hbj hbi hcj hci hab hac hbc; decide
    · have h2 : ∃ a b : Fin 5, a ≠ j₀ ∧ a ≠ i ∧ a ≠ k ∧ b ≠ j₀ ∧ b ≠ i ∧ b ≠ k ∧ a ≠ b := by
        revert j₀ i k hji hkj hki; decide
      obtain ⟨a, b, haj, hai, hak, hbj, hbi, hbk, hab⟩ := h2
      let mk (u v : Fin 5) : Fin 5 × Fin 5 := if u < v then (u, v) else (v, u)
      refine ⟨{mk j₀ i, mk j₀ a, mk i b}, ?_⟩
      revert j₀ i k hji hkj hki a b haj hai hak hbj hbi hbk hab; decide
  obtain ⟨S, hS⟩ := hex
  let aZ : InitialVertex 4 → ℤ := fun w ↦ if Cube.weight w.1 = 2 ∧ _p_GlobalO1LevelInf_LeafAlphaClose_w2Pair w.1 ∈ S then 1 else 0
  let evZ : InitialVertex 4 → ℤ := fun w ↦
    if Cube.weight w.1 = 2 ∧ w.1 j₀ = false ∧ w.1 i = false then
      let p := _p_GlobalO1LevelInf_LeafAlphaClose_w2Pair w.1
      if hia : i ≠ p.1 then
        if hib : i ≠ p.2 then aZ (edgeW2 i p.1 hia) * aZ (edgeW2 i p.2 hib) else aZ w
      else aZ w
    else aZ w
  let w6 : Fin 6 → ℤ := fun r ↦ evZ (lowerInitSub k (lagW2Sub r))
  let aK : InitialData 4 K := fun w ↦ (aZ w : K)
  intro h0
  have hev := congrArg (MvPolynomial.eval aK) h0
  rw [map_zero, eval_aeval_eq, omega6W2, eval_rename, eval_rename, eval_omega6Poly] at hev
  have hmatch (w : InitialVertex 4) : eval aK (rank1PairSub (K := K) j₀ i w) = (evZ w : K) := by
    dsimp only [rank1PairSub, evZ]
    split_ifs <;> simp [aK]
  simp_rw [Function.comp_apply, hmatch] at hev
  have hcast :
      ((w6 0 * w6 1 * w6 4 - w6 0 * w6 1 * w6 5 + w6 0 * w6 2 * w6 5 - w6 0 * w6 2 * w6 3 +
        w6 0 * w6 3 * w6 5 - w6 0 * w6 4 * w6 5 + w6 1 * w6 2 * w6 3 - w6 1 * w6 2 * w6 4 -
        w6 1 * w6 3 * w6 4 + w6 1 * w6 4 * w6 5 + w6 2 * w6 3 * w6 4 - w6 2 * w6 3 * w6 5 : ℤ) : K) = 0 := by
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, w6] using hev
  rcases hS with h1 | hm1
  · rw [h1, Int.cast_one] at hcast; exact one_ne_zero hcast
  · rw [hm1, Int.cast_neg, Int.cast_one] at hcast; exact neg_ne_zero.mpr one_ne_zero hcast

/-- **Pointwise Weight-3 Wronskian Collapse on `V(Ω₆(w_{-j₀}))` (`leafAlpha_W1_const_wronskian_w3_on_rank1`):**
At ANY `x₀, x₁ : K` and ANY `a : InitialData 4 K` where `Ω₆(lowerW2 a j₀) = 0`, `Ω₆(lowerW2 a k) ≠ 0`
for all `k ≠ j₀`, and `∀ k : Fin 5, α(x₀, x₁, lowerW3 a k) ≠ 0`:
`eval (leafAlphaUpperProf P x₀ x₁ a i) (wronskianSub P (w3Sub (dIdx i j₀)))` annihilates BOTH
`eval (leafAlphaUpperProf P x₀ x₁ a j₀) (topASub P)` AND `eval (leafAlphaUpperProf P x₀ x₁ a j₀) (topBSub P)`! -/
theorem leafAlpha_W1_const_wronskian_w3_on_rank1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    (hα_ne : w1DiagAlpha P ≠ 0)
    {j₀ i : Fin 5} (hji : j₀ ≠ i)
    (x₀ x₁ : K) (a : InitialData 4 K)
    (hom0 : eval (lowerW2 a j₀) omega6Poly = 0)
    (hom_ne : ∀ k : Fin 5, k ≠ j₀ → eval (lowerW2 a k) omega6Poly ≠ 0)
    (hα : ∀ k : Fin 5, eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagAlpha P) ≠ 0) :
    eval (leafAlphaUpperProf P x₀ x₁ a i) (wronskianSub P (w3Sub (dIdx i j₀))) *
      eval (leafAlphaUpperProf P x₀ x₁ a j₀) (topASub P) = 0 ∧
    eval (leafAlphaUpperProf P x₀ x₁ a i) (wronskianSub P (w3Sub (dIdx i j₀))) *
      eval (leafAlphaUpperProf P x₀ x₁ a j₀) (topBSub P) = 0 := by
  obtain ⟨q, hq⟩ := omega6_dvd_M0_of_leafAlpha h hS0 hS1 hS2 hS3 hα_ne hji
  let a' : InitialData 4 K := w1ConstOf x₀ x₁ a
  have hdiag_a' : (fun w ↦ eval a' (w1DiagLowerSub (K := K) j₀ w)) = a' := by
    funext w
    dsimp only [w1DiagLowerSub]
    split_ifs with hc
    · rw [eval_X]
      have hw1 : Cube.weight (lowerInitSub j₀ lagW1_0).1 = 1 := by
        have : ∀ j' : Fin 5, Cube.weight (lowerInitSub j' lagW1_0).1 = 1 := by decide
        exact this j₀
      simp [a', w1ConstOf, hc.1, hw1]
    · exact eval_X w
  have hM0_ev : eval a' (leafAlphaBezoutMPair P j₀ i) = 0 := by
    have h1 := congrArg (MvPolynomial.eval a') hq
    rw [eval_aeval_eq, hdiag_a', map_mul, omega6W2, eval_rename, eval_rename] at h1
    have hom_a' : eval ((a' ∘ lowerInitSub j₀) ∘ lagW2Sub) omega6Poly = 0 := by
      have heq : ((a' ∘ lowerInitSub j₀) ∘ lagW2Sub) = lowerW2 a j₀ := by
        funext s
        have hw2 : Cube.weight (lowerInitSub j₀ (lagW2Sub s)).1 = 2 := by
          have : ∀ j' : Fin 5, ∀ s' : Fin 6, Cube.weight (lowerInitSub j' (lagW2Sub s')).1 = 2 := by decide
          exact this j₀ s
        simp [a', w1ConstOf, lowerW2, hw2]
      rw [heq]; exact hom0
    rw [hom_a', zero_mul] at h1
    exact h1
  have hlowA_ne (k : Fin 5) (hk : k ≠ j₀) : eval a' (lowerA4 (polyFn P) k) ≠ 0 := by
    rw [(eval_lowerAB_w1ConstOf h.multiAffine hS0 hS1 hS2 hS3 x₀ x₁ a k).1]
    exact mul_ne_zero (hα k) (hom_ne k hk)
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  let w3ij := w3Sub (dIdx i j₀)
  have hpdA_MA : ∀ v : NonTop4, (pderiv w3ij (topASub P)).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le' w3ij v _).trans (hA1 v)
  have hpdB_MA : ∀ v : NonTop4, (pderiv w3ij (topBSub P)).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le' w3ij v _).trans (hB1 v)
  have hprof_eq_j0 :
      (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth j₀ true v.1) < 4 then a' ⟨_, hw⟩
        else -eval a' (lowerB4 (polyFn P) (missCoord (Fin.insertNth j₀ true v.1))) /
              eval a' (lowerA4 (polyFn P) (missCoord (Fin.insertNth j₀ true v.1)))) =
      leafAlphaUpperProf P x₀ x₁ a j₀ := by
    funext v
    dsimp only [leafAlphaUpperProf]
    by_cases hw : Cube.weight (Fin.insertNth j₀ true v.1) < 4
    · simp [hw, a']
    · simp only [hw, ↓reduceDIte]
      set k := missCoord (Fin.insertNth j₀ true v.1)
      have hkj : k ≠ j₀ := by
        have : ∀ j' : Fin 5, ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth j' true u.1) < 4 →
            missCoord (Fin.insertNth j' true u.1) ≠ j' := by decide
        exact this j₀ v hw
      rw [(eval_lowerAB_w1ConstOf h.multiAffine hS0 hS1 hS2 hS3 x₀ x₁ a k).1,
          (eval_lowerAB_w1ConstOf h.multiAffine hS0 hS1 hS2 hS3 x₀ x₁ a k).2,
          ← neg_mul, mul_div_mul_right _ _ (hom_ne k hkj)]
  have hprof_eq_i_vars {Q : MvPolynomial NonTop4 K} (hnot : w3ij ∉ Q.vars) :
      eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a' ⟨_, hw⟩
        else -eval a' (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
              eval a' (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) Q =
      eval (leafAlphaUpperProf P x₀ x₁ a i) Q := by
    refine eval_congr_vars fun v hv ↦ ?_
    dsimp only [leafAlphaUpperProf]
    by_cases hw : Cube.weight (Fin.insertNth i true v.1) < 4
    · simp [hw, a']
    · simp only [hw, ↓reduceDIte]
      set k := missCoord (Fin.insertNth i true v.1)
      have hkj : k ≠ j₀ := by
        intro heq
        have hv_eq : v = w3ij := by
          have : ∀ i' j' : Fin 5, i' ≠ j' → ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth i' true u.1) < 4 →
              missCoord (Fin.insertNth i' true u.1) = j' → u = w3Sub (dIdx i' j') := by decide
          exact this i j₀ hji.symm v hw heq
        exact hnot (hv_eq ▸ hv)
      rw [(eval_lowerAB_w1ConstOf h.multiAffine hS0 hS1 hS2 hS3 x₀ x₁ a k).1,
          (eval_lowerAB_w1ConstOf h.multiAffine hS0 hS1 hS2 hS3 x₀ x₁ a k).2,
          ← neg_mul, mul_div_mul_right _ _ (hom_ne k hkj)]
  have hsucc_ne (k : Fin 4) (hk : k ≠ dIdx i j₀) : i.succAbove k ≠ j₀ := by
    intro heq
    have : ∀ i' j' : Fin 5, i' ≠ j' → ∀ k' : Fin 4, i'.succAbove k' = j' → k' = dIdx i' j' := by decide
    exact hk (this i j₀ hji.symm k heq)
  rw [leafAlphaBezoutMPair, map_sub, map_mul, map_mul,
    eval_clearedUpperPair hji.symm hpdA_MA (notMem_vars_pderiv_of_degreeOf_le_one (hA1 w3ij)) a'
      (fun k hk ↦ hlowA_ne _ (hsucc_ne k hk)),
    eval_clearedUpperPair hji.symm hpdB_MA (notMem_vars_pderiv_of_degreeOf_le_one (hB1 w3ij)) a'
      (fun k hk ↦ hlowA_ne _ (hsucc_ne k hk)),
    eval_upperA4_of_lowerA4_ne_zero h.multiAffine a' j₀ hlowA_ne,
    eval_upperB4_of_lowerA4_ne_zero h.multiAffine a' j₀ hlowA_ne,
    hprof_eq_j0,
    hprof_eq_i_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA1 w3ij)),
    hprof_eq_i_vars (notMem_vars_pderiv_of_degreeOf_le_one (hB1 w3ij))] at hM0_ev
  have hp1 : (∏ k ∈ Finset.univ.erase (dIdx i j₀), eval a' (lowerA4 (polyFn P) (i.succAbove k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlowA_ne _ (hsucc_ne k (Finset.ne_of_mem_erase hk))
  have hp2 : (∏ k ∈ Finset.univ.erase j₀, eval a' (lowerA4 (polyFn P) k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlowA_ne k (Finset.ne_of_mem_erase hk)
  have hfac : (∏ k ∈ Finset.univ.erase (dIdx i j₀), eval a' (lowerA4 (polyFn P) (i.succAbove k))) *
      (∏ k ∈ Finset.univ.erase j₀, eval a' (lowerA4 (polyFn P) k)) *
      (eval (leafAlphaUpperProf P x₀ x₁ a i) (pderiv w3ij (topASub P)) *
        eval (leafAlphaUpperProf P x₀ x₁ a j₀) (topBSub P) -
       eval (leafAlphaUpperProf P x₀ x₁ a i) (pderiv w3ij (topBSub P)) *
        eval (leafAlphaUpperProf P x₀ x₁ a j₀) (topASub P)) = 0 := by
    linear_combination hM0_ev
  have hpd_eq := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1 hp2))
  have hcr := leafAlpha_W1_const_cross h hS0 hS1 hS2 hS3 i j₀ x₀ x₁ a hα
  rw [wronskianSub, map_sub, map_mul, map_mul]
  constructor
  · linear_combination eval (leafAlphaUpperProf P x₀ x₁ a i) (pderiv w3ij (topASub P)) * (-hcr) +
      eval (leafAlphaUpperProf P x₀ x₁ a i) (topASub P) * hpd_eq
  · linear_combination eval (leafAlphaUpperProf P x₀ x₁ a i) (pderiv w3ij (topBSub P)) * (-hcr) +
      eval (leafAlphaUpperProf P x₀ x₁ a i) (topBSub P) * hpd_eq

/-- Evaluation of `wronskianSub P (w3Sub m)` on `w1DiagProfile x₁ x₂ w y` factors as
`(eval w omega6Poly)^2 * eval (Sum.elim ![x₁, x₂] y) (wronskianAlphaBeta P m)`. -/
theorem eval_w1DiagProfile_wronskianSub [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    (m : Fin 4) (x₁ x₂ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
    eval (w1DiagProfile x₁ x₂ w y) (wronskianSub P (w3Sub m)) =
      (eval w omega6Poly) ^ 2 * eval (Sum.elim ![x₁, x₂] y) (wronskianAlphaBeta P m) := by
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  have hA_fac (y' : Fin 4 → K) :
      eval (w1DiagProfile x₁ x₂ w y') (topASub P) =
        eval (Sum.elim ![x₁, x₂] y') (w1DiagAlpha P) * eval w omega6Poly := by
    rw [eval_w1DiagAlpha]
    exact w1Diag_eq_mul_omega6 hA1 x₁ x₂ y'
      (fun t w3 w4 w5 ↦ (hS0 x₁ x₂ t w3 w4 w5 _).1)
      (fun t w1 w2 w5 ↦ (hS1 x₁ x₂ t w1 w2 w5 _).1)
      (fun t w0 w2 w4 ↦ (hS2 x₁ x₂ t w0 w2 w4 _).1)
      (fun t w0 w1 w3 ↦ (hS3 x₁ x₂ t w0 w1 w3 _).1) w
  have hB_fac (y' : Fin 4 → K) :
      eval (w1DiagProfile x₁ x₂ w y') (topBSub P) =
        eval (Sum.elim ![x₁, x₂] y') (w1DiagBeta P) * eval w omega6Poly := by
    rw [eval_w1DiagBeta]
    exact w1Diag_eq_mul_omega6 hB1 x₁ x₂ y'
      (fun t w3 w4 w5 ↦ (hS0 x₁ x₂ t w3 w4 w5 _).2)
      (fun t w1 w2 w5 ↦ (hS1 x₁ x₂ t w1 w2 w5 _).2)
      (fun t w0 w2 w4 ↦ (hS2 x₁ x₂ t w0 w2 w4 _).2)
      (fun t w0 w1 w3 ↦ (hS3 x₁ x₂ t w0 w1 w3 _).2) w
  have hupd_prof (t : K) :
      update (w1DiagProfile x₁ x₂ w y) (w3Sub m) t = w1DiagProfile x₁ x₂ w (update y m t) := by
    funext v
    by_cases hv : v = w3Sub m
    · subst hv
      rw [update_self]
      have hw3 : Cube.weight (w3Sub m).1 = 3 := by
        have : ∀ m' : Fin 4, Cube.weight (w3Sub m').1 = 3 := by decide
        exact this m
      have hidx : lagW3Idx (w3Sub m).1 = m := by
        have : ∀ m' : Fin 4, lagW3Idx (w3Sub m').1 = m' := by decide
        exact this m
      simp [w1DiagProfile, hw3, hidx]
    · rw [update_of_ne hv]
      dsimp only [w1DiagProfile]
      split_ifs with h0 h1 h2
      · rfl
      · rfl
      · rfl
      · have h3 : Cube.weight v.1 = 3 := by
          have := Cube.CountingCompletion.weight_le v.1
          have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          omega
        have hne_idx : lagW3Idx v.1 ≠ m := fun heq ↦ hv (Subtype.ext (by
          have : ∀ u : Vertex 4, Cube.weight u = 3 → lagW3 (lagW3Idx u) = u := by decide
          rw [← this v.1 h3, heq]; rfl))
        exact (update_of_ne hne_idx t y).symm
  have hupd_sum (t : K) :
      update (Sum.elim ![x₁, x₂] y) (Sum.inr m) t = Sum.elim ![x₁, x₂] (update y m t) := by
    funext s; cases s with
    | inl k => simp
    | inr r => by_cases hr : r = m <;> simp [hr]
  have hpd_fac (F : MvPolynomial NonTop4 K) (G : MvPolynomial (Fin 2 ⊕ Fin 4) K)
      (hF1 : F.degreeOf (w3Sub m) ≤ 1) (hG1 : G.degreeOf (Sum.inr m) ≤ 1)
      (hfac : ∀ y' : Fin 4 → K, eval (w1DiagProfile x₁ x₂ w y') F = eval (Sum.elim ![x₁, x₂] y') G * eval w omega6Poly) :
      eval (w1DiagProfile x₁ x₂ w y) (pderiv (w3Sub m) F) =
        eval (Sum.elim ![x₁, x₂] y) (pderiv (Sum.inr m) G) * eval w omega6Poly := by
    have hF_1 := eval_update_of_degreeOf_le_one hF1 (w1DiagProfile x₁ x₂ w y) 1
    have hG_1 := eval_update_of_degreeOf_le_one hG1 (Sum.elim ![x₁, x₂] y) 1
    rw [hupd_prof 1, hupd_prof 0, hfac, hfac, one_mul] at hF_1
    rw [hupd_sum 1, hupd_sum 0, one_mul] at hG_1
    linear_combination -hF_1 + eval w omega6Poly * hG_1
  have hpdA := hpd_fac (topASub P) (w1DiagAlpha P) (hA1 (w3Sub m)) (degreeOf_w1DiagAlpha_le_one hMA m) hA_fac
  have hpdB := hpd_fac (topBSub P) (w1DiagBeta P) (hB1 (w3Sub m)) (degreeOf_w1DiagBeta_le_one hMA m) hB_fac
  rw [wronskianSub, wronskianAlphaBeta, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul,
    hA_fac y, hB_fac y, hpdA, hpdB]
  ring

private theorem degreeOf_wronskianSub_le_two {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (w0 v : NonTop4) : (wronskianSub P w0).degreeOf v ≤ 2 := by
  have hA1 : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun t ↦ (degreeOf_pderiv_le' top4V t P).trans (hMA t)) u
  have hB1 : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le hMA u
  rw [wronskianSub]
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := (degreeOf_pderiv_le' w0 v (topASub P)).trans (hA1 v)
    have h2 := hB1 v
    omega
  · refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := hA1 v
    have h2 := (degreeOf_pderiv_le' w0 v (topBSub P)).trans (hB1 v)
    omega

private theorem notMem_vars_wronskianSub_close [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (w0 : NonTop4) : w0 ∉ (wronskianSub P w0).vars := by
  have hA1 : (topASub P).degreeOf w0 ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) w0
  have hB1 : (topBSub P).degreeOf w0 ≤ 1 := degreeOf_restrictNonTop_le hMA w0
  have hW_eq : wronskianSub P w0 =
      pderiv w0 (topASub P) * evalZeroVar w0 (topBSub P) -
      evalZeroVar w0 (topASub P) * pderiv w0 (topBSub P) := by
    rw [wronskianSub]
    have hA_eq := eq_X_mul_pderiv_add_evalZeroVar hA1
    have hB_eq := eq_X_mul_pderiv_add_evalZeroVar hB1
    conv_lhs => arg 1; arg 2; rw [hB_eq]
    conv_lhs => arg 2; arg 1; rw [hA_eq]
    ring
  rw [hW_eq]
  intro hmem
  rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
    · exact notMem_vars_pderiv_of_degreeOf_le_one hA1 ha
    · exact notMem_vars_evalZeroVar w0 _ hb
  · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
    · exact notMem_vars_evalZeroVar w0 _ ha
    · exact notMem_vars_pderiv_of_degreeOf_le_one hB1 hb

/-- Helper: lift `w1DiagAlpha P` or `w1DiagBeta P` to `Fin 2 ⊕ InitialVertex 4` for lower face `k`. -/
private def alphaLift (k : Fin 5) : (Fin 2 ⊕ Fin 4) → (Fin 2 ⊕ InitialVertex 4) := fun s ↦
  match s with
  | Sum.inl r => Sum.inl r
  | Sum.inr m => Sum.inr (lowerInitSub k (w3Sub m))

private theorem alphaLift_injective (k : Fin 5) : Function.Injective (alphaLift k) := by
  intro a b hab
  cases a with
  | inl ra => cases b with
    | inl rb => exact congrArg Sum.inl (Sum.inl.inj hab)
    | inr _ => exact absurd hab Sum.inl_ne_inr
  | inr ma => cases b with
    | inl _ => exact absurd hab Sum.inr_ne_inl
    | inr mb =>
      have h1 := lowerInitSub_injective k (Sum.inr.inj hab)
      have h2 : Function.Injective w3Sub := fun x y hxy ↦ by revert x y hxy; decide
      exact congrArg Sum.inr (h2 h1)

/-- Cleared upper-face polynomial in `MvPolynomial (Fin 2 ⊕ InitialVertex 4) K` using `(w1DiagAlpha P, w1DiagBeta P)`
on `W₁ = x₁⁵`, clearing each unskipped `w3Sub r` to degree `deg` (`deg = 1` for `topASub/topBSub`, `deg = 2` for `wronskianSub`). -/
private noncomputable def clearedAlphaUpper (P : MvPolynomial (Vertex 4) K) (l : Fin 5)
    (skip : Option (Fin 4)) (deg : ℕ) (Q : MvPolynomial NonTop4 K) :
    MvPolynomial (Fin 2 ⊕ InitialVertex 4) K :=
  ∑ d ∈ Q.support, C (Q.coeff d) *
    (∏ r ∈ (Finset.univ.filter fun r : Fin 4 ↦ skip ≠ some r),
      (-rename (alphaLift (l.succAbove r)) (w1DiagBeta P)) ^ (d (w3Sub r)) *
      (rename (alphaLift (l.succAbove r)) (w1DiagAlpha P)) ^ (deg - d (w3Sub r))) *
    ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3),
      if hw : Cube.weight (Fin.insertNth l true v.1) < 4 then
        (if Cube.weight (Fin.insertNth l true v.1) = 1 then (X (Sum.inl 1) : MvPolynomial (Fin 2 ⊕ InitialVertex 4) K)
         else X (Sum.inr ⟨Fin.insertNth l true v.1, hw⟩)) ^ (d v)
      else 1

private theorem eval_clearedAlphaUpper {P : MvPolynomial (Vertex 4) K} (l : Fin 5)
    (skip : Option (Fin 4)) (deg : ℕ) {Q : MvPolynomial NonTop4 K}
    (hQdeg : ∀ r : Fin 4, Q.degreeOf (w3Sub r) ≤ deg)
    (hskip : ∀ r : Fin 4, skip = some r → w3Sub r ∉ Q.vars)
    (x₀ x₁ : K) (a : InitialData 4 K)
    (hα : ∀ r : Fin 4, skip ≠ some r → eval (Sum.elim ![x₀, x₁] (lowerW3 a (l.succAbove r))) (w1DiagAlpha P) ≠ 0) :
    eval (Sum.elim ![x₀, x₁] a) (clearedAlphaUpper P l skip deg Q) =
      (∏ r ∈ (Finset.univ.filter fun r : Fin 4 ↦ skip ≠ some r),
        (eval (Sum.elim ![x₀, x₁] (lowerW3 a (l.succAbove r))) (w1DiagAlpha P)) ^ deg) *
      eval (leafAlphaUpperProf P x₀ x₁ a l) Q := by
  let prof := leafAlphaUpperProf P x₀ x₁ a l
  dsimp only [clearedAlphaUpper]
  rw [map_sum]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hlift_ev (k : Fin 5) (G : MvPolynomial (Fin 2 ⊕ Fin 4) K) :
      eval (Sum.elim ![x₀, x₁] a) (rename (alphaLift k) G) =
        eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) G := by
    rw [eval_rename]
    refine congrArg (fun g ↦ MvPolynomial.eval g G) (funext fun s ↦ ?_)
    cases s with
    | inl r => fin_cases r <;> rfl
    | inr m => rfl
  have hprof_r (r : Fin 4) :
      prof (w3Sub r) =
        -eval (Sum.elim ![x₀, x₁] (lowerW3 a (l.succAbove r))) (w1DiagBeta P) /
          eval (Sum.elim ![x₀, x₁] (lowerW3 a (l.succAbove r))) (w1DiagAlpha P) := by
    dsimp only [prof, leafAlphaUpperProf, w3Sub]
    have hnot_lt : ¬ Cube.weight (Fin.insertNth l true (lagW3 r)) < 4 := by
      have : ∀ l' : Fin 5, ∀ r' : Fin 4, ¬ Cube.weight (Fin.insertNth l' true (lagW3 r')) < 4 := by decide
      exact this l r
    have hmc : missCoord (Fin.insertNth l true (lagW3 r)) = l.succAbove r := by
      have : ∀ l' : Fin 5, ∀ r' : Fin 4, missCoord (Fin.insertNth l' true (lagW3 r')) = l'.succAbove r' := by decide
      exact this l r
    simp only [hnot_lt, ↓reduceDIte, hmc]
  have hprod_w3 :
      eval (Sum.elim ![x₀, x₁] a)
        (∏ r ∈ (Finset.univ.filter fun r : Fin 4 ↦ skip ≠ some r),
          (-rename (alphaLift (l.succAbove r)) (w1DiagBeta P)) ^ (d (w3Sub r)) *
          (rename (alphaLift (l.succAbove r)) (w1DiagAlpha P)) ^ (deg - d (w3Sub r))) =
      (∏ r ∈ (Finset.univ.filter fun r : Fin 4 ↦ skip ≠ some r),
        (eval (Sum.elim ![x₀, x₁] (lowerW3 a (l.succAbove r))) (w1DiagAlpha P)) ^ deg) *
      (∏ r ∈ (Finset.univ.filter fun r : Fin 4 ↦ skip ≠ some r), (prof (w3Sub r)) ^ (d (w3Sub r))) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hne : skip ≠ some r := (Finset.mem_filter.mp hr).2
    have hle : d (w3Sub r) ≤ deg := (monomial_le_degreeOf (w3Sub r) hd).trans (hQdeg r)
    rw [map_mul, map_pow, map_pow, map_neg, hlift_ev, hlift_ev, hprof_r r]
    set αr := eval (Sum.elim ![x₀, x₁] (lowerW3 a (l.succAbove r))) (w1DiagAlpha P)
    set βr := eval (Sum.elim ![x₀, x₁] (lowerW3 a (l.succAbove r))) (w1DiagBeta P)
    have hαr : αr ≠ 0 := hα r hne
    rw [div_pow]
    have hadd : deg - d (w3Sub r) + d (w3Sub r) = deg := Nat.sub_add_cancel hle
    field_simp [hαr]
    rw [mul_assoc, ← pow_add, hadd]
  have hprod_eval : eval prof (monomial d (Q.coeff d)) =
      Q.coeff d *
      (∏ r ∈ (Finset.univ.filter fun r : Fin 4 ↦ skip ≠ some r), (prof (w3Sub r)) ^ (d (w3Sub r))) *
      ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3), (prof v) ^ (d v) := by
    rw [eval_monomial, Finsupp.prod]
    rw [Finset.prod_subset (Finset.subset_univ d.support) (fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero])]
    have hpart : (Finset.univ : Finset NonTop4) =
        (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3) ∪ Finset.image w3Sub Finset.univ := by
      ext v; revert v; decide
    have hdisj : Disjoint (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3)
        (Finset.image w3Sub Finset.univ) := by decide
    have hinj : Function.Injective w3Sub := fun x y hxy ↦ by revert x y hxy; decide
    have hw3_eq : (∏ v ∈ Finset.image w3Sub Finset.univ, (prof v) ^ (d v)) =
        ∏ r ∈ (Finset.univ.filter fun r : Fin 4 ↦ skip ≠ some r), (prof (w3Sub r)) ^ (d (w3Sub r)) := by
      rw [Finset.prod_image (fun x _ y _ hxy ↦ hinj hxy)]
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
      have hsk : skip = some r := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr; exact hr
      have hd0 : d (w3Sub r) = 0 := by
        by_contra hne
        exact hskip r hsk ((mem_vars_iff_mem_support _).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩)
      rw [hd0, pow_zero]
    conv_lhs => rw [hpart, Finset.prod_union hdisj, hw3_eq]
    ring
  have hprod_lt3 :
      eval (Sum.elim ![x₀, x₁] a)
        (∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3),
          if hw : Cube.weight (Fin.insertNth l true v.1) < 4 then
            (if Cube.weight (Fin.insertNth l true v.1) = 1 then (X (Sum.inl 1) : MvPolynomial (Fin 2 ⊕ InitialVertex 4) K)
             else X (Sum.inr ⟨Fin.insertNth l true v.1, hw⟩)) ^ (d v)
          else 1) =
      ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3), (prof v) ^ (d v) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hw : Cube.weight (Fin.insertNth l true v.1) < 4 := by
      have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 < 3 → Cube.weight (Fin.insertNth l' true u.1) < 4 := by decide
      exact this l v hv
    have hne0 : Cube.weight (Fin.insertNth l true v.1) ≠ 0 := by
      have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight (Fin.insertNth l' true u.1) ≠ 0 := by decide
      exact this l v
    simp only [hw, ↓reduceDIte, map_pow, prof, leafAlphaUpperProf, w1ConstOf, hne0, ↓reduceIte]
    split_ifs <;> simp
  rw [map_mul, map_mul, eval_C, hprod_w3, hprod_lt3, hprod_eval]
  ring

/-- Explicit Möbius inversion helper for `w1DiagAlpha P, w1DiagBeta P`. -/
private theorem exists_mobius_hit_alphaBeta [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (m : Fin 4) (x₀ x₁ : K) (y : Fin 4 → K) (z : K)
    (hW : eval (Sum.elim ![x₀, x₁] y) (wronskianAlphaBeta P m) ≠ 0)
    (hden : z * eval (Sum.elim ![x₀, x₁] y) (pderiv (Sum.inr m) (w1DiagAlpha P)) +
            eval (Sum.elim ![x₀, x₁] y) (pderiv (Sum.inr m) (w1DiagBeta P)) ≠ 0) :
    ∃ t : K,
      eval (Sum.elim ![x₀, x₁] (update y m t)) (w1DiagAlpha P) ≠ 0 ∧
      -eval (Sum.elim ![x₀, x₁] (update y m t)) (w1DiagBeta P) /
        eval (Sum.elim ![x₀, x₁] (update y m t)) (w1DiagAlpha P) = z := by
  let pt := Sum.elim ![x₀, x₁] y
  have hα1 := degreeOf_w1DiagAlpha_le_one hMA m
  have hβ1 := degreeOf_w1DiagBeta_le_one hMA m
  let a1 := eval pt (pderiv (Sum.inr m) (w1DiagAlpha P))
  let a0 := eval (update pt (Sum.inr m) 0) (w1DiagAlpha P)
  let b1 := eval pt (pderiv (Sum.inr m) (w1DiagBeta P))
  let b0 := eval (update pt (Sum.inr m) 0) (w1DiagBeta P)
  have hden' : z * a1 + b1 ≠ 0 := hden
  have hlinA (t : K) : eval (Sum.elim ![x₀, x₁] (update y m t)) (w1DiagAlpha P) = t * a1 + a0 := by
    have h1 := eval_update_of_degreeOf_le_one hα1 pt t
    have hupd : update pt (Sum.inr m) t = Sum.elim ![x₀, x₁] (update y m t) := by
      funext s; cases s with | inl k => simp [pt] | inr r => by_cases hr : r = m <;> simp [pt, hr]
    rwa [hupd] at h1
  have hlinB (t : K) : eval (Sum.elim ![x₀, x₁] (update y m t)) (w1DiagBeta P) = t * b1 + b0 := by
    have h1 := eval_update_of_degreeOf_le_one hβ1 pt t
    have hupd : update pt (Sum.inr m) t = Sum.elim ![x₀, x₁] (update y m t) := by
      funext s; cases s with | inl k => simp [pt] | inr r => by_cases hr : r = m <;> simp [pt, hr]
    rwa [hupd] at h1
  have hWeq : a1 * b0 - a0 * b1 = eval pt (wronskianAlphaBeta P m) := by
    have hAy := hlinA (y m); rw [update_eq_self] at hAy
    have hBy := hlinB (y m); rw [update_eq_self] at hBy
    rw [wronskianAlphaBeta, map_sub, map_mul, map_mul]
    change a1 * b0 - a0 * b1 = a1 * eval pt (w1DiagBeta P) - eval pt (w1DiagAlpha P) * b1
    rw [hAy, hBy]; ring
  let t : K := -(z * a0 + b0) / (z * a1 + b1)
  have hAt : t * a1 + a0 = -(a1 * b0 - a0 * b1) / (z * a1 + b1) := by
    dsimp only [t]; field_simp [hden']; ring
  have hAt_ne : t * a1 + a0 ≠ 0 := by
    rw [hAt, hWeq]; exact div_ne_zero (neg_ne_zero.mpr hW) hden'
  refine ⟨t, by rwa [hlinA t], ?_⟩
  rw [hlinA t, hlinB t, div_eq_iff hAt_ne]
  dsimp only [t]; field_simp [hden']; ring

private def choiceJ0 : Fin 4 → Fin 5 | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4
private def choiceI  : Fin 4 → Fin 5 | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3
private def choiceKSkip : Fin 4 → Fin 4 | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 3

private theorem choiceJ0_ne_choiceI (m : Fin 4) : choiceJ0 m ≠ choiceI m := by revert m; decide
private theorem dIdx_choiceI_choiceJ0 (m : Fin 4) : dIdx (choiceI m) (choiceJ0 m) = m := by revert m; decide

private theorem choice_priv_props (m : Fin 4) :
    (∀ r : Fin 4, r ≠ choiceKSkip m → (lowerInitSub ((choiceJ0 m).succAbove r) (w3Sub m)).1 (choiceJ0 m) = false) ∧
    (∀ r r' : Fin 4, r ≠ choiceKSkip m → r' ≠ r → ∀ t : Fin 4,
      (lowerInitSub ((choiceJ0 m).succAbove r') (w3Sub t)).1 ≠ (lowerInitSub ((choiceJ0 m).succAbove r) (w3Sub m)).1) ∧
    (∀ r r' : Fin 4, r ≠ m → r' ≠ m → r' ≠ r → ∀ t : Fin 4,
      (lowerInitSub ((choiceI m).succAbove r') (w3Sub t)).1 ≠ (lowerInitSub ((choiceI m).succAbove r) (w3Sub m)).1) := by
  fin_cases m <;> decide

/-- Step 1–2 helper for `wronskianAlphaBeta_eq_zero_of_leafAlpha`:
assuming `wronskianAlphaBeta P m ≠ 0`, `clearedAlphaUpper P (choiceI m) (some m) 2 (wronskianSub P (w3Sub m)) = 0`! -/
private theorem clearedAlphaUpper_wronskian_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    (hα_ne : w1DiagAlpha P ≠ 0) (m : Fin 4) (hWm_ne : wronskianAlphaBeta P m ≠ 0) :
    clearedAlphaUpper P (choiceI m) (some m) 2 (wronskianSub P (w3Sub m)) = 0 := by
  let j₀ := choiceJ0 m
  let i  := choiceI m
  let kSkip := choiceKSkip m
  have hji : j₀ ≠ i := choiceJ0_ne_choiceI m
  have hdIdx : dIdx i j₀ = m := dIdx_choiceI_choiceJ0 m
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  have hW_deg : ∀ r : Fin 4, (wronskianSub P (w3Sub m)).degreeOf (w3Sub r) ≤ 2 := fun r ↦
    degreeOf_wronskianSub_le_two h.multiAffine (w3Sub m) (w3Sub r)
  have hW_notm : w3Sub m ∉ (wronskianSub P (w3Sub m)).vars :=
    notMem_vars_wronskianSub_close h.multiAffine (w3Sub m)
  let CW_i := clearedAlphaUpper P i (some m) 2 (wronskianSub P (w3Sub m))
  let CA_j0 := clearedAlphaUpper P j₀ none 1 (topASub P)
  let CB_j0 := clearedAlphaUpper P j₀ none 1 (topBSub P)
  have hCW_prod : CW_i * CA_j0 = 0 ∧ CW_i * CB_j0 = 0 := by
    let rkLift : (Fin 2 ⊕ InitialVertex 4) → MvPolynomial (Fin 2 ⊕ InitialVertex 4) K := fun s ↦
      match s with
      | Sum.inl r => X (Sum.inl r)
      | Sum.inr w => rename Sum.inr (rank1PairSub j₀ i w)
    have hrk_alpha (k : Fin 5) (G : MvPolynomial (Fin 2 ⊕ Fin 4) K) :
        aeval rkLift (rename (alphaLift k) G) = rename (alphaLift k) G := by
      rw [aeval_rename]
      have hfn : rkLift ∘ alphaLift k = fun s ↦ X (alphaLift k s) := by
        funext s; cases s with
        | inl u => rfl
        | inr t =>
          have hw3 : Cube.weight (lowerInitSub k (w3Sub t)).1 ≠ 2 := by
            have : ∀ k' : Fin 5, ∀ t' : Fin 4, Cube.weight (lowerInitSub k' (w3Sub t')).1 ≠ 2 := by decide
            exact this k t
          simp only [Function.comp_apply, alphaLift, rkLift, rank1PairSub_eq_X_of_ne (Or.inl hw3), rename_X]
      rw [hfn]
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun s ↦ by simp [aeval_X, rename_X]) G
    have hrk_fix (Q : MvPolynomial NonTop4 K) (l : Fin 5) (hl : l = i ∨ l = j₀) (sk : Option (Fin 4)) (deg : ℕ) :
        aeval rkLift (clearedAlphaUpper P l sk deg Q) = clearedAlphaUpper P l sk deg Q := by
      dsimp only [clearedAlphaUpper]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_mul, map_mul, aeval_C, algebraMap_eq, map_prod, map_prod]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [map_mul, map_pow, map_pow, map_neg, hrk_alpha, hrk_alpha]
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        split_ifs with hw h1
        · simp [rkLift]
        · rw [map_pow]; congr 1
          rw [aeval_X]
          dsimp only [rkLift]
          have hbit : (⟨Fin.insertNth l true v.1, hw⟩ : InitialVertex 4).1 j₀ = true ∨
              (⟨Fin.insertNth l true v.1, hw⟩ : InitialVertex 4).1 i = true := by
            rcases hl with rfl | rfl
            · exact Or.inr (Fin.insertNth_apply_same (α := fun _ ↦ Bool) i true v.1)
            · exact Or.inl (Fin.insertNth_apply_same (α := fun _ ↦ Bool) j₀ true v.1)
          rw [rank1PairSub_eq_X_of_ne (Or.inr hbit), rename_X]
        · simp
    let G : MvPolynomial (Fin 2 ⊕ InitialVertex 4) K :=
      (∏ k : Fin 5, rename (alphaLift k) (w1DiagAlpha P)) *
      ∏ k ∈ Finset.univ.erase j₀, rename Sum.inr (aeval (rank1PairSub j₀ i) (rename (lowerInitSub k) (omega6W2 (K := K))))
    have hG_ne : G ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_) (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
      · intro h0; exact hα_ne (rename_injective _ (alphaLift_injective k) (by rw [h0, map_zero]))
      · intro h0
        exact aeval_rank1PairSub_omega6_ne_zero hji (Finset.ne_of_mem_erase hk)
          (rename_injective Sum.inr Sum.inr_injective (by rw [h0, map_zero]))
    have hvan (F : MvPolynomial NonTop4 K) (hF1 : ∀ r : Fin 4, F.degreeOf (w3Sub r) ≤ 1)
        (hF_ab : F = topASub P ∨ F = topBSub P) :
        CW_i * clearedAlphaUpper P j₀ none 1 F = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun z hz ↦ ?_
      let x₀ := z (Sum.inl 0); let x₁ := z (Sum.inl 1)
      let a0 : InitialData 4 K := fun w ↦ z (Sum.inr w)
      let a_rk : InitialData 4 K := fun w ↦ eval a0 (rank1PairSub j₀ i w)
      have hz' := mul_ne_zero_iff.mp (by rwa [map_mul] at hz)
      have hα_z : ∀ k : Fin 5, eval (Sum.elim ![x₀, x₁] (lowerW3 a_rk k)) (w1DiagAlpha P) ≠ 0 := by
        intro k
        have hk := (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hz'.1)) k (Finset.mem_univ k)
        rw [eval_rename] at hk
        have hfn : z ∘ alphaLift k = Sum.elim ![x₀, x₁] (lowerW3 a_rk k) := by
          funext s; cases s with
          | inl r => fin_cases r <;> rfl
          | inr t =>
            have hw3 : Cube.weight (lowerInitSub k (w3Sub t)).1 ≠ 2 := by
              have : ∀ k' : Fin 5, ∀ t' : Fin 4, Cube.weight (lowerInitSub k' (w3Sub t')).1 ≠ 2 := by decide
              exact this k t
            change z (Sum.inr (lowerInitSub k (w3Sub t))) = eval a0 (rank1PairSub j₀ i (lowerInitSub k (w3Sub t)))
            rw [rank1PairSub_eq_X_of_ne (Or.inl hw3), eval_X]
        rwa [← hfn]
      have hom_rk0 : eval (lowerW2 a_rk j₀) omega6Poly = 0 := eval_rank1PairSub_omega6_zero hji a0
      have hom_rk_ne : ∀ k : Fin 5, k ≠ j₀ → eval (lowerW2 a_rk k) omega6Poly ≠ 0 := by
        intro k hk
        have h1 := (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hz'.2)) k
          (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
        rw [eval_rename, eval_aeval_eq, omega6W2, eval_rename, eval_rename] at h1
        exact h1
      have hwr := leafAlpha_W1_const_wronskian_w3_on_rank1 h hS0 hS1 hS2 hS3 hα_ne hji x₀ x₁ a_rk
        hom_rk0 hom_rk_ne hα_z
      rw [hdIdx] at hwr
      have hev_eq (U : MvPolynomial (Fin 2 ⊕ InitialVertex 4) K) (hfix : aeval rkLift U = U) :
          eval z U = eval (Sum.elim ![x₀, x₁] a_rk) U := by
        conv_lhs => rw [← hfix]
        rw [eval_aeval_eq]
        refine congrArg (fun g ↦ MvPolynomial.eval g U) (funext fun s ↦ ?_)
        cases s with
        | inl r => fin_cases r <;> simp [rkLift, x₀, x₁]
        | inr w => simp [rkLift, eval_rename, a_rk, a0]; rfl
      rw [map_mul, hev_eq CW_i (hrk_fix _ i (Or.inl rfl) (some m) 2),
          hev_eq (clearedAlphaUpper P j₀ none 1 F) (hrk_fix _ j₀ (Or.inr rfl) none 1),
          eval_clearedAlphaUpper i (some m) 2 hW_deg (fun r hr ↦ by injection hr with hrm; subst hrm; exact hW_notm)
            x₀ x₁ a_rk (fun r _ ↦ hα_z _),
          eval_clearedAlphaUpper j₀ none 1 hF1 (fun r hr ↦ by cases hr) x₀ x₁ a_rk (fun r _ ↦ hα_z _)]
      have hprod0 : eval (leafAlphaUpperProf P x₀ x₁ a_rk i) (wronskianSub P (w3Sub m)) *
          eval (leafAlphaUpperProf P x₀ x₁ a_rk j₀) F = 0 := by
        rcases hF_ab with rfl | rfl
        · exact hwr.1
        · exact hwr.2
      rw [mul_mul_mul_comm, hprod0, mul_zero]
    exact ⟨hvan (topASub P) (fun r ↦ hA1 (w3Sub r)) (Or.inl rfl),
      hvan (topBSub P) (fun r ↦ hB1 (w3Sub r)) (Or.inr rfl)⟩
  suffices hne : CA_j0 ≠ 0 ∨ CB_j0 ≠ 0 by
    rcases hne with hA | hB
    · exact (mul_eq_zero.mp hCW_prod.1).resolve_right hA
    · exact (mul_eq_zero.mp hCW_prod.2).resolve_right hB
  by_contra hboth
  push Not at hboth
  obtain ⟨hCA0, hCB0⟩ := hboth
  let Rz := MvPolynomial ((Fin 2 ⊕ InitialVertex 4) ⊕ Fin 4) K
  let upJ0Map : NonTop4 → ((Fin 2 ⊕ InitialVertex 4) ⊕ Fin 4) := fun v ↦
    if hw : Cube.weight (Fin.insertNth j₀ true v.1) < 4 then
      if Cube.weight (Fin.insertNth j₀ true v.1) = 1 then Sum.inl (Sum.inl 1)
      else Sum.inl (Sum.inr ⟨Fin.insertNth j₀ true v.1, hw⟩)
    else Sum.inr (lagW3Idx v.1)
  have hupJ0_inj : Function.Injective upJ0Map := by
    intro u v huv; dsimp only [upJ0Map] at huv
    have hdec : ∀ j' : Fin 5, ∀ u' v' : NonTop4,
        (if hw : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) j' true u'.1) < 4 then
          if Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) j' true u'.1) = 1 then
            (Sum.inl (Sum.inl (1 : Fin 2)) : (Fin 2 ⊕ InitialVertex 4) ⊕ Fin 4)
          else Sum.inl (Sum.inr ⟨Fin.insertNth (α := fun _ ↦ Bool) j' true u'.1, hw⟩)
         else Sum.inr (lagW3Idx u'.1)) =
        (if hw : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) j' true v'.1) < 4 then
          if Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) j' true v'.1) = 1 then
            (Sum.inl (Sum.inl (1 : Fin 2)) : (Fin 2 ⊕ InitialVertex 4) ⊕ Fin 4)
          else Sum.inl (Sum.inr ⟨Fin.insertNth (α := fun _ ↦ Bool) j' true v'.1, hw⟩)
         else Sum.inr (lagW3Idx v'.1)) → u' = v' := by decide
    exact hdec j₀ u v huv
  have hpd_not_both : pderiv (Sum.inr m) (w1DiagAlpha P) ≠ 0 ∨ pderiv (Sum.inr m) (w1DiagBeta P) ≠ 0 := by
    by_contra h0; push Not at h0
    exact hWm_ne (by simp [wronskianAlphaBeta, h0.1, h0.2])
  let denPoly (r : Fin 4) : Rz :=
    X (Sum.inr r) * rename (Sum.inl ∘ alphaLift (j₀.succAbove r)) (pderiv (Sum.inr m) (w1DiagAlpha P)) +
    rename (Sum.inl ∘ alphaLift (j₀.succAbove r)) (pderiv (Sum.inr m) (w1DiagBeta P))
  have hden_ne (r : Fin 4) : denPoly r ≠ 0 := by
    intro h0
    have hev_t (t : K) (g : (Fin 2 ⊕ InitialVertex 4) → K) :
        t * eval (g ∘ alphaLift (j₀.succAbove r)) (pderiv (Sum.inr m) (w1DiagAlpha P)) +
        eval (g ∘ alphaLift (j₀.succAbove r)) (pderiv (Sum.inr m) (w1DiagBeta P)) = 0 := by
      have h1 := congrArg (MvPolynomial.eval (Sum.elim g (fun _ : Fin 4 ↦ t))) h0
      dsimp only [denPoly] at h1
      rw [map_zero, map_add, map_mul, eval_X, eval_rename, eval_rename] at h1
      exact h1
    have hB0 : rename (alphaLift (j₀.succAbove r)) (pderiv (Sum.inr m) (w1DiagBeta P)) = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 2 ⊕ InitialVertex 4) K) ≠ 0)
        fun g _ ↦ by rw [eval_rename]; simpa using hev_t 0 g
    have hA0 : rename (alphaLift (j₀.succAbove r)) (pderiv (Sum.inr m) (w1DiagAlpha P)) = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 2 ⊕ InitialVertex 4) K) ≠ 0)
        fun g _ ↦ by
          have hb := congrArg (MvPolynomial.eval g) hB0
          rw [map_zero, eval_rename] at hb
          rw [eval_rename]
          have h1 := hev_t 1 g; rw [hb, one_mul, add_zero] at h1; exact h1
    rcases hpd_not_both with h1 | h2
    · exact h1 (rename_injective _ (alphaLift_injective _) (by rw [hA0, map_zero]))
    · exact h2 (rename_injective _ (alphaLift_injective _) (by rw [hB0, map_zero]))
  let bigG : Rz :=
    rename upJ0Map (wronskianSub P (w3Sub kSkip)) *
    rename (Sum.inl ∘ alphaLift (j₀.succAbove kSkip)) (w1DiagAlpha P) *
    ∏ r ∈ Finset.univ.erase kSkip,
      (rename (Sum.inl ∘ alphaLift (j₀.succAbove r)) (wronskianAlphaBeta P m) * denPoly r)
  have hbigG_ne : bigG ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Finset.prod_ne_zero_iff.mpr fun r _ ↦ mul_ne_zero ?_ (hden_ne r))
    · intro h0
      exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine (w3Sub kSkip)
        (rename_injective _ hupJ0_inj (by rw [h0, map_zero]))
    · intro h0
      exact hα_ne (rename_injective _ (Sum.inl_injective.comp (alphaLift_injective _)) (by rw [h0, map_zero]))
    · intro h0
      exact hWm_ne (rename_injective _ (Sum.inl_injective.comp (alphaLift_injective _)) (by rw [h0, map_zero]))
  obtain ⟨pt, hpt⟩ : ∃ pt : ((Fin 2 ⊕ InitialVertex 4) ⊕ Fin 4) → K, eval pt bigG ≠ 0 := by
    by_contra hall; push Not at hall
    exact hbigG_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : Rz) ≠ 0) fun f _ ↦ hall f)
  let x₀ := pt (Sum.inl (Sum.inl 0)); let x₁ := pt (Sum.inl (Sum.inl 1))
  let aBase : InitialData 4 K := fun w ↦ pt (Sum.inl (Sum.inr w))
  let zTgt : Fin 4 → K := fun r ↦ pt (Sum.inr r)
  have hpt' := mul_ne_zero_iff.mp (by rwa [map_mul] at hpt)
  have hpt1 := mul_ne_zero_iff.mp (by have h' := hpt'.1; rwa [map_mul] at h')
  have hWskip_ne : eval (pt ∘ upJ0Map) (wronskianSub P (w3Sub kSkip)) ≠ 0 := by
    have h1 := hpt1.1; rwa [eval_rename] at h1
  have hαSkip_ne : eval (Sum.elim ![x₀, x₁] (lowerW3 aBase (j₀.succAbove kSkip))) (w1DiagAlpha P) ≠ 0 := by
    have h1 := hpt1.2; rw [eval_rename] at h1
    have hfn : pt ∘ (Sum.inl ∘ alphaLift (j₀.succAbove kSkip)) = Sum.elim ![x₀, x₁] (lowerW3 aBase (j₀.succAbove kSkip)) := by
      funext s; cases s with | inl k => fin_cases k <;> rfl | inr t => rfl
    rwa [← hfn]
  have hpriv_hits (r : Fin 4) (hr : r ≠ kSkip) :
      ∃ t : K,
        eval (Sum.elim ![x₀, x₁] (update (lowerW3 aBase (j₀.succAbove r)) m t)) (w1DiagAlpha P) ≠ 0 ∧
        -eval (Sum.elim ![x₀, x₁] (update (lowerW3 aBase (j₀.succAbove r)) m t)) (w1DiagBeta P) /
          eval (Sum.elim ![x₀, x₁] (update (lowerW3 aBase (j₀.succAbove r)) m t)) (w1DiagAlpha P) = zTgt r := by
    have h1 := (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hpt'.2)) r
      (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
    have h1' := mul_ne_zero_iff.mp (by rwa [map_mul] at h1)
    have hfn : pt ∘ (Sum.inl ∘ alphaLift (j₀.succAbove r)) = Sum.elim ![x₀, x₁] (lowerW3 aBase (j₀.succAbove r)) := by
      funext s; cases s with | inl k => fin_cases k <;> rfl | inr t => rfl
    have hWr : eval (Sum.elim ![x₀, x₁] (lowerW3 aBase (j₀.succAbove r))) (wronskianAlphaBeta P m) ≠ 0 := by
      have h2 := h1'.1; rw [eval_rename, hfn] at h2; exact h2
    have hDr : zTgt r * eval (Sum.elim ![x₀, x₁] (lowerW3 aBase (j₀.succAbove r))) (pderiv (Sum.inr m) (w1DiagAlpha P)) +
        eval (Sum.elim ![x₀, x₁] (lowerW3 aBase (j₀.succAbove r))) (pderiv (Sum.inr m) (w1DiagBeta P)) ≠ 0 := by
      have h2 := h1'.2; dsimp only [denPoly] at h2
      rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hfn] at h2; exact h2
    exact exists_mobius_hit_alphaBeta h.multiAffine m x₀ x₁ _ (zTgt r) hWr hDr
  let ePriv (r : Fin 4) : InitialVertex 4 := lowerInitSub (j₀.succAbove r) (w3Sub m)
  have hpriv_props := choice_priv_props m
  let aNew : InitialData 4 K := fun w ↦
    if hex : ∃ r : Fin 4, r ≠ kSkip ∧ ePriv r = w then (hpriv_hits hex.choose hex.choose_spec.1).choose
    else aBase w
  have hlow3_new_r (r : Fin 4) (hr : r ≠ kSkip) :
      lowerW3 aNew (j₀.succAbove r) =
        update (lowerW3 aBase (j₀.succAbove r)) m (hpriv_hits r hr).choose := by
    funext t
    by_cases htm : t = m
    · subst t; rw [update_self]; dsimp only [lowerW3, aNew]
      have hex : ∃ r' : Fin 4, r' ≠ kSkip ∧ ePriv r' = lowerInitSub (j₀.succAbove r) ⟨lagW3 m, lagW3_ne_top4V m⟩ := ⟨r, hr, rfl⟩
      rw [dite_eq_left hex]
      have heq : hex.choose = r := by
        by_contra hne
        exact hpriv_props.2.1 hex.choose r hex.choose_spec.1 (Ne.symm hne) m (congrArg Subtype.val hex.choose_spec.2.symm)
      have hch : ∀ (r₁ r₂ : Fin 4) (h₁ : r₁ ≠ kSkip) (h₂ : r₂ ≠ kSkip), r₁ = r₂ →
          (hpriv_hits r₁ h₁).choose = (hpriv_hits r₂ h₂).choose := by rintro r₁ _ h₁ h₂ rfl; rfl
      exact hch _ _ hex.choose_spec.1 hr heq
    · rw [update_of_ne htm]; dsimp only [lowerW3, aNew]
      have hnex : ¬ ∃ r' : Fin 4, r' ≠ kSkip ∧ ePriv r' = lowerInitSub (j₀.succAbove r) (w3Sub t) := by
        rintro ⟨r', hr', heq⟩
        by_cases hrr' : r' = r
        · subst hrr'
          have h1 := lowerInitSub_injective (j₀.succAbove r') heq
          have h2 : Function.Injective w3Sub := fun x y hxy ↦ by revert x y hxy; decide
          exact htm (h2 h1).symm
        · exact hpriv_props.2.1 r' r hr' (Ne.symm hrr') t (congrArg Subtype.val heq.symm)
      exact dite_eq_right hnex
  have hlow3_new_skip : lowerW3 aNew (j₀.succAbove kSkip) = lowerW3 aBase (j₀.succAbove kSkip) := by
    funext t; dsimp only [lowerW3, aNew]
    have hnex : ¬ ∃ r' : Fin 4, r' ≠ kSkip ∧ ePriv r' = lowerInitSub (j₀.succAbove kSkip) (w3Sub t) := by
      rintro ⟨r', hr', heq⟩
      exact hpriv_props.2.1 r' kSkip hr' (Ne.symm hr') t (congrArg Subtype.val heq.symm)
    exact dite_eq_right hnex
  have hα_new (r : Fin 4) : eval (Sum.elim ![x₀, x₁] (lowerW3 aNew (j₀.succAbove r))) (w1DiagAlpha P) ≠ 0 := by
    by_cases hr : r = kSkip
    · subst hr; rw [hlow3_new_skip]; exact hαSkip_ne
    · rw [hlow3_new_r r hr]; exact (hpriv_hits r hr).choose_spec.1
  have hA_j0 : eval (leafAlphaUpperProf P x₀ x₁ aNew j₀) (topASub P) = 0 := by
    have hev := congrArg (MvPolynomial.eval (Sum.elim ![x₀, x₁] aNew)) hCA0
    rw [map_zero, eval_clearedAlphaUpper j₀ none 1 (fun r ↦ hA1 (w3Sub r)) (fun _ hr ↦ by cases hr) x₀ x₁ aNew (fun r _ ↦ hα_new r)] at hev
    exact (mul_eq_zero.mp hev).resolve_left (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero 1 (hα_new r))
  have hB_j0 : eval (leafAlphaUpperProf P x₀ x₁ aNew j₀) (topBSub P) = 0 := by
    have hev := congrArg (MvPolynomial.eval (Sum.elim ![x₀, x₁] aNew)) hCB0
    rw [map_zero, eval_clearedAlphaUpper j₀ none 1 (fun r ↦ hB1 (w3Sub r)) (fun _ hr ↦ by cases hr) x₀ x₁ aNew (fun r _ ↦ hα_new r)] at hev
    exact (mul_eq_zero.mp hev).resolve_left (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero 1 (hα_new r))
  have hW_j0 : eval (leafAlphaUpperProf P x₀ x₁ aNew j₀) (wronskianSub P (w3Sub kSkip)) = 0 := by
    rw [wronskianSub, map_sub, map_mul, map_mul, hA_j0, hB_j0]; ring
  have hcongr : eval (leafAlphaUpperProf P x₀ x₁ aNew j₀) (wronskianSub P (w3Sub kSkip)) =
      eval (pt ∘ upJ0Map) (wronskianSub P (w3Sub kSkip)) := by
    refine eval_congr_vars fun v hv ↦ ?_
    dsimp only [Function.comp_apply, upJ0Map, leafAlphaUpperProf]
    by_cases hw : Cube.weight (Fin.insertNth j₀ true v.1) < 4
    · simp only [hw, ↓reduceDIte, w1ConstOf]
      have hne0 : Cube.weight (Fin.insertNth j₀ true v.1) ≠ 0 := by
        have : ∀ j' : Fin 5, ∀ u : NonTop4, Cube.weight (Fin.insertNth j' true u.1) ≠ 0 := by decide
        exact this j₀ v
      simp only [hne0, ↓reduceIte]
      by_cases h1 : Cube.weight (Fin.insertNth j₀ true v.1) = 1
      · simp [h1, x₁]
      · simp only [h1, ↓reduceIte, aNew]
        have hnex : ¬ ∃ r : Fin 4, r ≠ kSkip ∧ ePriv r = ⟨Fin.insertNth j₀ true v.1, hw⟩ := by
          rintro ⟨r, hr, heq⟩
          have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 j₀) heq
          simp only [Fin.insertNth_apply_same] at hbit
          exact Bool.false_ne_true ((hpriv_props.1 r hr).symm.trans hbit)
        exact dite_eq_right hnex
    · simp only [hw, ↓reduceDIte]
      have hv_w3 : Cube.weight v.1 = 3 := by
        have : ∀ j' : Fin 5, ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth j' true u.1) < 4 →
            Cube.weight u.1 = 3 := by decide
        exact this j₀ v hw
      have hmc : missCoord (Fin.insertNth j₀ true v.1) = j₀.succAbove (lagW3Idx v.1) := by
        have : ∀ j' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 3 →
            missCoord (Fin.insertNth j' true u.1) = j'.succAbove (lagW3Idx u.1) := by decide
        exact this j₀ v hv_w3
      have hr_ne : lagW3Idx v.1 ≠ kSkip := by
        intro heq
        have hv_eq : v = w3Sub kSkip := Subtype.ext (by
          have : ∀ u : Vertex 4, Cube.weight u = 3 → lagW3 (lagW3Idx u) = u := by decide
          rw [← this v.1 hv_w3, heq]; rfl)
        rw [hv_eq] at hv
        exact notMem_vars_wronskianSub_close h.multiAffine (w3Sub kSkip) hv
      rw [hmc, hlow3_new_r (lagW3Idx v.1) hr_ne]
      exact (hpriv_hits (lagW3Idx v.1) hr_ne).choose_spec.2
  exact hWskip_ne (hcongr.symm.trans hW_j0)

/-- **Unconditional Weight-3 Wronskian Collapse for Leaf `(α)` (`wronskianAlphaBeta_eq_zero_of_leafAlpha`):**
For EVERY `AllDegCandidate P` over ANY infinite field `K` (arbitrary characteristic, arbitrary degree
`d ≤ 16`) in Leaf `(α)` (`VanishFourS1Blocks P` with `w1DiagAlpha P ≠ 0`), ALL FOUR weight-3 Wronskians
`wronskianAlphaBeta P m` (`m : Fin 4`) vanish identically! -/
theorem wronskianAlphaBeta_eq_zero_of_leafAlpha [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    (hα_ne : w1DiagAlpha P ≠ 0) :
    ∀ m : Fin 4, wronskianAlphaBeta P m = 0 := by
  intro m
  by_contra hWm_ne
  let i := choiceI m
  have hCW_zero := clearedAlphaUpper_wronskian_eq_zero h hS0 hS1 hS2 hS3 hα_ne m hWm_ne
  have hW_deg : ∀ r : Fin 4, (wronskianSub P (w3Sub m)).degreeOf (w3Sub r) ≤ 2 := fun r ↦
    degreeOf_wronskianSub_le_two h.multiAffine (w3Sub m) (w3Sub r)
  have hW_notm : w3Sub m ∉ (wronskianSub P (w3Sub m)).vars :=
    notMem_vars_wronskianSub_close h.multiAffine (w3Sub m)
  have hdiag_van (x₀ x₁ x₂ : K) (a : InitialData 4 K)
      (hα_i : ∀ r : Fin 4, r ≠ m → eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagAlpha P) ≠ 0) :
      (eval (fun s : Fin 6 ↦ a ⟨Fin.insertNth i true (lagW2 s), by
          have : ∀ i' : Fin 5, ∀ s' : Fin 6, Cube.weight (Fin.insertNth i' true (lagW2 s')) < 4 := by decide
          exact this i s⟩) omega6Poly) ^ 2 *
      eval (Sum.elim ![x₁, x₂] (fun r : Fin 4 ↦
        -eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagBeta P) /
          eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagAlpha P)))
        (wronskianAlphaBeta P m) = 0 := by
    let a2 : InitialData 4 K := fun w ↦ if Cube.weight w.1 = 2 then x₂ else a w
    have hlow3_a2 (k : Fin 5) : lowerW3 a2 k = lowerW3 a k := by
      funext t
      have hw3 : Cube.weight (lowerInitSub k (w3Sub t)).1 ≠ 2 := by
        have : ∀ k' : Fin 5, ∀ t' : Fin 4, Cube.weight (lowerInitSub k' (w3Sub t')).1 ≠ 2 := by decide
        exact this k t
      change (if Cube.weight (lowerInitSub k (w3Sub t)).1 = 2 then x₂ else a (lowerInitSub k (w3Sub t))) =
        a (lowerInitSub k (w3Sub t))
      exact ite_eq_right hw3
    have hev := congrArg (MvPolynomial.eval (Sum.elim ![x₀, x₁] a2)) hCW_zero
    rw [map_zero, eval_clearedAlphaUpper i (some m) 2 hW_deg
      (fun r hr ↦ by injection hr with hrm; subst hrm; exact hW_notm) x₀ x₁ a2
      (fun r hr ↦ by rw [hlow3_a2]; exact hα_i r (fun h ↦ hr (congrArg some h.symm)))] at hev
    have hprod_ne : (∏ r ∈ Finset.univ.filter fun r : Fin 4 ↦ some m ≠ some r,
        (eval (Sum.elim ![x₀, x₁] (lowerW3 a2 (i.succAbove r))) (w1DiagAlpha P)) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ by
        rw [hlow3_a2]
        exact pow_ne_zero 2 (hα_i r (fun h ↦ (Finset.mem_filter.mp hr).2 (congrArg some h.symm)))
    have hW_a2 := (mul_eq_zero.mp hev).resolve_left hprod_ne
    have hprof_diag : leafAlphaUpperProf P x₀ x₁ a2 i =
        w1DiagProfile x₁ x₂
          (fun s : Fin 6 ↦ a ⟨Fin.insertNth i true (lagW2 s), by
            have : ∀ i' : Fin 5, ∀ s' : Fin 6, Cube.weight (Fin.insertNth i' true (lagW2 s')) < 4 := by decide
            exact this i s⟩)
          (fun r : Fin 4 ↦
            -eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagBeta P) /
              eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagAlpha P)) := by
      funext v
      dsimp only [leafAlphaUpperProf, w1DiagProfile]
      by_cases hw0 : Cube.weight v.1 = 0
      · have h1 : Cube.weight (Fin.insertNth i true v.1) = 1 := by
          have : ∀ i' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 0 → Cube.weight (Fin.insertNth i' true u.1) = 1 := by decide
          exact this i v hw0
        have hlt : Cube.weight (Fin.insertNth i true v.1) < 4 := by omega
        simp [hw0, hlt, w1ConstOf, h1]
      · by_cases hw1 : Cube.weight v.1 = 1
        · have h2 : Cube.weight (Fin.insertNth i true v.1) = 2 := by
            have : ∀ i' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 1 → Cube.weight (Fin.insertNth i' true u.1) = 2 := by decide
            exact this i v hw1
          have hlt : Cube.weight (Fin.insertNth i true v.1) < 4 := by omega
          simp [hw0, hw1, hlt, w1ConstOf, a2, h2]
        · by_cases hw2 : Cube.weight v.1 = 2
          · have h3 : Cube.weight (Fin.insertNth i true v.1) = 3 := by
              have : ∀ i' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth i' true u.1) = 3 := by decide
              exact this i v hw2
            have hlt : Cube.weight (Fin.insertNth i true v.1) < 4 := by omega
            have hne0' : Cube.weight (Fin.insertNth i true v.1) ≠ 0 := by omega
            have hne1' : Cube.weight (Fin.insertNth i true v.1) ≠ 1 := by omega
            have hne2' : Cube.weight (Fin.insertNth i true v.1) ≠ 2 := by omega
            simp only [hw0, hw1, hw2, hlt, ↓reduceIte, ↓reduceDIte, w1ConstOf, a2, hne0', hne1', hne2']
            congr 1; apply Subtype.ext; dsimp only
            have : ∀ u : Vertex 4, Cube.weight u = 2 → lagW2 (lagW2Idx u) = u := by decide
            rw [this v.1 hw2]
          · have hw3 : Cube.weight v.1 = 3 := by
              have := Cube.CountingCompletion.weight_le v.1
              have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
              omega
            have hnot : ¬ Cube.weight (Fin.insertNth i true v.1) < 4 := by
              have : ∀ i' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 3 → ¬ Cube.weight (Fin.insertNth i' true u.1) < 4 := by decide
              exact this i v hw3
            have hmc : missCoord (Fin.insertNth i true v.1) = i.succAbove (lagW3Idx v.1) := by
              have : ∀ i' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 3 →
                  missCoord (Fin.insertNth i' true u.1) = i'.succAbove (lagW3Idx u.1) := by decide
              exact this i v hw3
            simp only [hw0, hw1, hw2, hnot, ↓reduceIte, ↓reduceDIte, hmc, hlow3_a2]
    rw [hprof_diag, eval_w1DiagProfile_wronskianSub h.multiAffine hS0 hS1 hS2 hS3] at hW_a2
    exact hW_a2
  let w2UpI (s : Fin 6) : InitialVertex 4 := ⟨Fin.insertNth i true (lagW2 s), by
    have : ∀ i' : Fin 5, ∀ s' : Fin 6, Cube.weight (Fin.insertNth i' true (lagW2 s')) < 4 := by decide
    exact this i s⟩
  have hw2UpI_inj : Function.Injective w2UpI := by
    intro a b hab
    have : ∀ i' : Fin 5, ∀ a' b' : Fin 6,
        Fin.insertNth (α := fun _ ↦ Bool) i' true (lagW2 a') =
        Fin.insertNth (α := fun _ ↦ Bool) i' true (lagW2 b') → a' = b' := by decide
    exact this i a b (congrArg Subtype.val hab)
  let lift3 (k : Fin 5) : (Fin 2 ⊕ Fin 4) → (Fin 3 ⊕ InitialVertex 4) := fun s ↦
    match s with
    | Sum.inl r => if r = 0 then Sum.inl 0 else Sum.inl 1
    | Sum.inr t => Sum.inr (lowerInitSub k (w3Sub t))
  have hlift3_inj (k : Fin 5) : Function.Injective (lift3 k) := by
    intro a b hab
    cases a with
    | inl ra => cases b with
      | inl rb => fin_cases ra <;> fin_cases rb <;> simp_all [lift3]
      | inr _ => dsimp only [lift3] at hab; split_ifs at hab <;> exact absurd hab Sum.inl_ne_inr
    | inr ma => cases b with
      | inl _ => dsimp only [lift3] at hab; split_ifs at hab <;> exact absurd hab Sum.inr_ne_inl
      | inr mb =>
        have h1 := lowerInitSub_injective k (Sum.inr.inj hab)
        have h2 : Function.Injective w3Sub := fun x y hxy ↦ by revert x y hxy; decide
        exact congrArg Sum.inr (h2 h1)
  have hWm_deg (r : Fin 4) : (wronskianAlphaBeta P m).degreeOf (Sum.inr r) ≤ 2 := by
    dsimp only [wronskianAlphaBeta]
    refine (degreeOf_sub_le (Sum.inr r) _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le (Sum.inr r) _ _).trans ?_
      have h1 := (degreeOf_pderiv_le' (Sum.inr m) (Sum.inr r) _).trans (degreeOf_w1DiagAlpha_le_one h.multiAffine r)
      have h2 := degreeOf_w1DiagBeta_le_one h.multiAffine r
      omega
    · refine (degreeOf_mul_le (Sum.inr r) _ _).trans ?_
      have h1 := degreeOf_w1DiagAlpha_le_one h.multiAffine r
      have h2 := (degreeOf_pderiv_le' (Sum.inr m) (Sum.inr r) _).trans (degreeOf_w1DiagBeta_le_one h.multiAffine r)
      omega
  have hWm_notm : Sum.inr m ∉ (wronskianAlphaBeta P m).vars := by
    have hα1 := degreeOf_w1DiagAlpha_le_one h.multiAffine m
    have hβ1 := degreeOf_w1DiagBeta_le_one h.multiAffine m
    have heq : wronskianAlphaBeta P m =
        pderiv (Sum.inr m) (w1DiagAlpha P) * evalZeroVar (Sum.inr m) (w1DiagBeta P) -
        evalZeroVar (Sum.inr m) (w1DiagAlpha P) * pderiv (Sum.inr m) (w1DiagBeta P) := by
      dsimp only [wronskianAlphaBeta]
      have hA_eq := eq_X_mul_pderiv_add_evalZeroVar hα1
      have hB_eq := eq_X_mul_pderiv_add_evalZeroVar hβ1
      conv_lhs => arg 1; arg 2; rw [hB_eq]
      conv_lhs => arg 2; arg 1; rw [hA_eq]
      ring
    rw [heq]
    intro hm
    rcases Finset.mem_union.mp (vars_sub_subset _ hm) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
      · exact notMem_vars_pderiv_of_degreeOf_le_one hα1 ha
      · exact notMem_vars_evalZeroVar (Sum.inr m) _ hb
    · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
      · exact notMem_vars_evalZeroVar (Sum.inr m) _ ha
      · exact notMem_vars_pderiv_of_degreeOf_le_one hβ1 hb
  let clearedWm : MvPolynomial (Fin 3 ⊕ InitialVertex 4) K :=
    ∑ d ∈ (wronskianAlphaBeta P m).support, C ((wronskianAlphaBeta P m).coeff d) *
      (X (Sum.inl 1) : MvPolynomial (Fin 3 ⊕ InitialVertex 4) K) ^ (d (Sum.inl 0)) *
      (X (Sum.inl 2) : MvPolynomial (Fin 3 ⊕ InitialVertex 4) K) ^ (d (Sum.inl 1)) *
      ∏ r ∈ Finset.univ.erase m,
        (-rename (lift3 (i.succAbove r)) (w1DiagBeta P)) ^ (d (Sum.inr r)) *
        (rename (lift3 (i.succAbove r)) (w1DiagAlpha P)) ^ (2 - d (Sum.inr r))
  have hclWm_eval (x₀ x₁ x₂ : K) (a : InitialData 4 K)
      (hα_i : ∀ r : Fin 4, r ≠ m → eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagAlpha P) ≠ 0) :
      eval (Sum.elim ![x₀, x₁, x₂] a) clearedWm =
        (∏ r ∈ Finset.univ.erase m, (eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagAlpha P)) ^ 2) *
        eval (Sum.elim ![x₁, x₂] (fun r : Fin 4 ↦
          -eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagBeta P) /
            eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagAlpha P)))
          (wronskianAlphaBeta P m) := by
    dsimp only [clearedWm]
    rw [map_sum]
    conv_rhs => rw [(wronskianAlphaBeta P m).as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdm0 : d (Sum.inr m) = 0 := by
      by_contra hne
      exact hWm_notm ((mem_vars_iff_mem_support _).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩)
    have hlift_ev (k : Fin 5) (G : MvPolynomial (Fin 2 ⊕ Fin 4) K) :
        eval (Sum.elim ![x₀, x₁, x₂] a) (rename (lift3 k) G) =
          eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) G := by
      rw [eval_rename]
      refine congrArg (fun g ↦ MvPolynomial.eval g G) (funext fun s ↦ ?_)
      cases s with
      | inl r => fin_cases r <;> rfl
      | inr t => rfl
    rw [map_mul, map_mul, map_mul, eval_C, map_pow, map_pow, eval_X, eval_X, map_prod]
    simp only [Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hprod_r :
        (∏ r ∈ Finset.univ.erase m,
          eval (Sum.elim ![x₀, x₁, x₂] a)
            ((-rename (lift3 (i.succAbove r)) (w1DiagBeta P)) ^ (d (Sum.inr r)) *
             (rename (lift3 (i.succAbove r)) (w1DiagAlpha P)) ^ (2 - d (Sum.inr r)))) =
        (∏ r ∈ Finset.univ.erase m, (eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagAlpha P)) ^ 2) *
        (∏ r ∈ Finset.univ.erase m,
          (-eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagBeta P) /
            eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagAlpha P)) ^ (d (Sum.inr r))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrm : r ≠ m := Finset.ne_of_mem_erase hr
      have hle : d (Sum.inr r) ≤ 2 := (monomial_le_degreeOf (Sum.inr r) hd).trans (hWm_deg r)
      rw [map_mul, map_pow, map_pow, map_neg, hlift_ev, hlift_ev]
      set αr := eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagAlpha P)
      set βr := eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagBeta P)
      have hαr : αr ≠ 0 := hα_i r hrm
      rw [div_pow]
      have h2 : 2 - d (Sum.inr r) + d (Sum.inr r) = 2 := Nat.sub_add_cancel hle
      field_simp [hαr]
      rw [mul_assoc, ← pow_add, h2]
    rw [hprod_r, eval_monomial, Finsupp.prod]
    rw [Finset.prod_subset (Finset.subset_univ d.support) (fun s _ hs ↦ by
      rw [Finsupp.notMem_support_iff.mp hs, pow_zero]),
      Fintype.prod_sum_type, Fin.prod_univ_two,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), hdm0, pow_zero, one_mul]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  have hclWm_zero : clearedWm = 0 := by
    let G3 : MvPolynomial (Fin 3 ⊕ InitialVertex 4) K :=
      rename (Sum.inr ∘ w2UpI) omega6Poly *
      ∏ r ∈ Finset.univ.erase m, rename (lift3 (i.succAbove r)) (w1DiagAlpha P)
    have hG3_ne : G3 ≠ 0 := by
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
      · intro h0
        exact omega6Poly_ne_zero (rename_injective _ (Sum.inr_injective.comp hw2UpI_inj) (by rw [h0, map_zero]))
      · intro h0
        exact hα_ne (rename_injective _ (hlift3_inj _) (by rw [h0, map_zero]))
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG3_ne fun z hz ↦ ?_
    let x₀ := z (Sum.inl 0); let x₁ := z (Sum.inl 1); let x₂ := z (Sum.inl 2)
    let a : InitialData 4 K := fun w ↦ z (Sum.inr w)
    have hz_eq : z = Sum.elim ![x₀, x₁, x₂] a := by
      funext s; cases s with | inl k => fin_cases k <;> rfl | inr w => rfl
    have hz' := mul_ne_zero_iff.mp (by rwa [map_mul] at hz)
    have hom_ne : eval (fun s : Fin 6 ↦ a (w2UpI s)) omega6Poly ≠ 0 := by
      have h1 := hz'.1; rwa [eval_rename] at h1
    have hα_z (r : Fin 4) (hr : r ≠ m) :
        eval (Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r))) (w1DiagAlpha P) ≠ 0 := by
      have h1 := (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hz'.2)) r
        (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
      rw [eval_rename] at h1
      have hfn : z ∘ lift3 (i.succAbove r) = Sum.elim ![x₀, x₁] (lowerW3 a (i.succAbove r)) := by
        funext s; cases s with | inl k => fin_cases k <;> rfl | inr t => rfl
      rwa [← hfn]
    have hv := hdiag_van x₀ x₁ x₂ a hα_z
    have hWm_ev := (mul_eq_zero.mp hv).resolve_left (pow_ne_zero 2 hom_ne)
    rw [hz_eq, hclWm_eval x₀ x₁ x₂ a hα_z, hWm_ev, mul_zero]
  let R2 := MvPolynomial ((Fin 3 ⊕ InitialVertex 4) ⊕ Fin 4) K
  let fPriv (r : Fin 4) : InitialVertex 4 := lowerInitSub (i.succAbove r) (w3Sub m)
  have hfPriv_disj := (choice_priv_props m).2.2
  have hpd_not_both : pderiv (Sum.inr m) (w1DiagAlpha P) ≠ 0 ∨ pderiv (Sum.inr m) (w1DiagBeta P) ≠ 0 := by
    by_contra h0; push Not at h0
    exact hWm_ne (by simp [wronskianAlphaBeta, h0.1, h0.2])
  let denPoly2 (r : Fin 4) : R2 :=
    X (Sum.inr r) * rename (Sum.inl ∘ lift3 (i.succAbove r)) (pderiv (Sum.inr m) (w1DiagAlpha P)) +
    rename (Sum.inl ∘ lift3 (i.succAbove r)) (pderiv (Sum.inr m) (w1DiagBeta P))
  have hden2_ne (r : Fin 4) : denPoly2 r ≠ 0 := by
    intro h0
    have hev_t (t : K) (g : (Fin 3 ⊕ InitialVertex 4) → K) :
        t * eval (g ∘ lift3 (i.succAbove r)) (pderiv (Sum.inr m) (w1DiagAlpha P)) +
        eval (g ∘ lift3 (i.succAbove r)) (pderiv (Sum.inr m) (w1DiagBeta P)) = 0 := by
      have h1 := congrArg (MvPolynomial.eval (Sum.elim g (fun _ : Fin 4 ↦ t))) h0
      dsimp only [denPoly2] at h1
      rw [map_zero, map_add, map_mul, eval_X, eval_rename, eval_rename] at h1
      exact h1
    have hB0 : rename (lift3 (i.succAbove r)) (pderiv (Sum.inr m) (w1DiagBeta P)) = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 3 ⊕ InitialVertex 4) K) ≠ 0)
        fun g _ ↦ by rw [eval_rename]; simpa using hev_t 0 g
    have hA0 : rename (lift3 (i.succAbove r)) (pderiv (Sum.inr m) (w1DiagAlpha P)) = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 3 ⊕ InitialVertex 4) K) ≠ 0)
        fun g _ ↦ by
          have hb := congrArg (MvPolynomial.eval g) hB0
          rw [map_zero, eval_rename] at hb
          rw [eval_rename]
          have h1 := hev_t 1 g; rw [hb, one_mul, add_zero] at h1; exact h1
    rcases hpd_not_both with h1 | h2
    · exact h1 (rename_injective _ (hlift3_inj _) (by rw [hA0, map_zero]))
    · exact h2 (rename_injective _ (hlift3_inj _) (by rw [hB0, map_zero]))
  let tgtMap : (Fin 2 ⊕ Fin 4) → ((Fin 3 ⊕ InitialVertex 4) ⊕ Fin 4) := fun s ↦
    match s with
    | Sum.inl k => if k = 0 then Sum.inl (Sum.inl 1) else Sum.inl (Sum.inl 2)
    | Sum.inr r => Sum.inr r
  have htgt_inj : Function.Injective tgtMap := by
    intro a b hab
    cases a with
    | inl ka => cases b with
      | inl kb => fin_cases ka <;> fin_cases kb <;> simp_all [tgtMap]
      | inr _ => dsimp only [tgtMap] at hab; split_ifs at hab <;> exact absurd hab Sum.inl_ne_inr
    | inr ma => cases b with
      | inl _ => dsimp only [tgtMap] at hab; split_ifs at hab <;> exact absurd hab Sum.inr_ne_inl
      | inr mb => exact congrArg Sum.inr (Sum.inr.inj hab)
  let bigG2 : R2 :=
    rename tgtMap (wronskianAlphaBeta P m) *
    ∏ r ∈ Finset.univ.erase m,
      (rename (Sum.inl ∘ lift3 (i.succAbove r)) (wronskianAlphaBeta P m) * denPoly2 r)
  have hbigG2_ne : bigG2 ≠ 0 := by
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun r _ ↦ mul_ne_zero ?_ (hden2_ne r))
    · intro h0; exact hWm_ne (rename_injective _ htgt_inj (by rw [h0, map_zero]))
    · intro h0; exact hWm_ne (rename_injective _ (Sum.inl_injective.comp (hlift3_inj _)) (by rw [h0, map_zero]))
  obtain ⟨pt, hpt⟩ : ∃ pt : ((Fin 3 ⊕ InitialVertex 4) ⊕ Fin 4) → K, eval pt bigG2 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hbigG2_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : R2) ≠ 0) fun f _ ↦ hall f)
  let x₀ := pt (Sum.inl (Sum.inl 0)); let x₁ := pt (Sum.inl (Sum.inl 1)); let x₂ := pt (Sum.inl (Sum.inl 2))
  let aBase : InitialData 4 K := fun w ↦ pt (Sum.inl (Sum.inr w))
  let zTgt : Fin 4 → K := fun r ↦ pt (Sum.inr r)
  have hpt' := mul_ne_zero_iff.mp (by rwa [map_mul] at hpt)
  have hWm_tgt : eval (Sum.elim ![x₁, x₂] zTgt) (wronskianAlphaBeta P m) ≠ 0 := by
    have h1 := hpt'.1; rw [eval_rename] at h1
    have hfn : pt ∘ tgtMap = Sum.elim ![x₁, x₂] zTgt := by
      funext s; cases s with | inl k => fin_cases k <;> rfl | inr r => rfl
    rwa [← hfn]
  have hf_hits (r : Fin 4) (hr : r ≠ m) :
      ∃ t : K,
        eval (Sum.elim ![x₀, x₁] (update (lowerW3 aBase (i.succAbove r)) m t)) (w1DiagAlpha P) ≠ 0 ∧
        -eval (Sum.elim ![x₀, x₁] (update (lowerW3 aBase (i.succAbove r)) m t)) (w1DiagBeta P) /
          eval (Sum.elim ![x₀, x₁] (update (lowerW3 aBase (i.succAbove r)) m t)) (w1DiagAlpha P) = zTgt r := by
    have h1 := (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hpt'.2)) r
      (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
    have h1' := mul_ne_zero_iff.mp (by rwa [map_mul] at h1)
    have hfn : pt ∘ (Sum.inl ∘ lift3 (i.succAbove r)) = Sum.elim ![x₀, x₁] (lowerW3 aBase (i.succAbove r)) := by
      funext s; cases s with | inl k => fin_cases k <;> rfl | inr t => rfl
    have hWr : eval (Sum.elim ![x₀, x₁] (lowerW3 aBase (i.succAbove r))) (wronskianAlphaBeta P m) ≠ 0 := by
      have h2 := h1'.1; rw [eval_rename, hfn] at h2; exact h2
    have hDr : zTgt r * eval (Sum.elim ![x₀, x₁] (lowerW3 aBase (i.succAbove r))) (pderiv (Sum.inr m) (w1DiagAlpha P)) +
        eval (Sum.elim ![x₀, x₁] (lowerW3 aBase (i.succAbove r))) (pderiv (Sum.inr m) (w1DiagBeta P)) ≠ 0 := by
      have h2 := h1'.2; dsimp only [denPoly2] at h2
      rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hfn] at h2; exact h2
    exact exists_mobius_hit_alphaBeta h.multiAffine m x₀ x₁ _ (zTgt r) hWr hDr
  let aNew : InitialData 4 K := fun w ↦
    if hex : ∃ r : Fin 4, r ≠ m ∧ fPriv r = w then (hf_hits hex.choose hex.choose_spec.1).choose
    else aBase w
  have hlow3_new (r : Fin 4) (hr : r ≠ m) :
      lowerW3 aNew (i.succAbove r) =
        update (lowerW3 aBase (i.succAbove r)) m (hf_hits r hr).choose := by
    funext t
    by_cases htm : t = m
    · subst t; rw [update_self]; dsimp only [lowerW3, aNew]
      have hex : ∃ r' : Fin 4, r' ≠ m ∧ fPriv r' = lowerInitSub (i.succAbove r) ⟨lagW3 m, lagW3_ne_top4V m⟩ := ⟨r, hr, rfl⟩
      rw [dite_eq_left hex]
      have heq : hex.choose = r := by
        by_contra hne
        exact hfPriv_disj hex.choose r hex.choose_spec.1 hr (Ne.symm hne) m (congrArg Subtype.val hex.choose_spec.2.symm)
      have hch : ∀ (r₁ r₂ : Fin 4) (h₁ : r₁ ≠ m) (h₂ : r₂ ≠ m), r₁ = r₂ →
          (hf_hits r₁ h₁).choose = (hf_hits r₂ h₂).choose := by rintro r₁ _ h₁ h₂ rfl; rfl
      exact hch _ _ hex.choose_spec.1 hr heq
    · rw [update_of_ne htm]; dsimp only [lowerW3, aNew]
      have hnex : ¬ ∃ r' : Fin 4, r' ≠ m ∧ fPriv r' = lowerInitSub (i.succAbove r) (w3Sub t) := by
        rintro ⟨r', hr', heq⟩
        by_cases hrr' : r' = r
        · subst hrr'
          have h1 := lowerInitSub_injective (i.succAbove r') heq
          have h2 : Function.Injective w3Sub := fun x y hxy ↦ by revert x y hxy; decide
          exact htm (h2 h1).symm
        · exact hfPriv_disj r' r hr' hr (Ne.symm hrr') t (congrArg Subtype.val heq.symm)
      exact dite_eq_right hnex
  have hα_new (r : Fin 4) (hr : r ≠ m) :
      eval (Sum.elim ![x₀, x₁] (lowerW3 aNew (i.succAbove r))) (w1DiagAlpha P) ≠ 0 := by
    rw [hlow3_new r hr]; exact (hf_hits r hr).choose_spec.1
  have hev0 := congrArg (MvPolynomial.eval (Sum.elim ![x₀, x₁, x₂] aNew)) hclWm_zero
  rw [map_zero, hclWm_eval x₀ x₁ x₂ aNew hα_new] at hev0
  have hWm_zero_ev := (mul_eq_zero.mp hev0).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero 2 (hα_new r (Finset.ne_of_mem_erase hr)))
  have hcongr : eval (Sum.elim ![x₁, x₂] (fun r : Fin 4 ↦
      -eval (Sum.elim ![x₀, x₁] (lowerW3 aNew (i.succAbove r))) (w1DiagBeta P) /
        eval (Sum.elim ![x₀, x₁] (lowerW3 aNew (i.succAbove r))) (w1DiagAlpha P)))
      (wronskianAlphaBeta P m) =
      eval (Sum.elim ![x₁, x₂] zTgt) (wronskianAlphaBeta P m) := by
    refine eval_congr_vars fun s hs ↦ ?_
    cases s with
    | inl k => rfl
    | inr r =>
      have hrm : r ≠ m := by
        intro heq
        rw [heq] at hs
        exact hWm_notm hs
      simp only [Sum.elim_inr, hlow3_new r hrm]
      exact (hf_hits r hrm).choose_spec.2
  exact hWm_tgt (hcongr.symm.trans hWm_zero_ev)

end Rank1PairAndWronskianAlphaBeta

section W3ConstStructureAndTranslate

variable {K : Type*} [Field K]

/-- Weight-3 constant 4D profile: `W₀ = x₀`, `W₁ = u`, `W₂ = w`, `W₃ = (c, c, c, c)`. -/
def w3ConstProf (x₀ : K) (u : Fin 4 → K) (w : Fin 6 → K) (c : K) (v : NonTop4) : K :=
  if Cube.weight v.1 = 0 then x₀
  else if Cube.weight v.1 = 1 then u (lagW1Idx v.1)
  else if Cube.weight v.1 = 2 then w (lagW2Idx v.1)
  else c

/-- **`{W₀ = x₁, W₃ = c⁴}` Cross-Proportionality & Weight-3 Wronskian Collapse (`leafAlpha_w3Const_cross_and_wronskians`):**
At every `(x₀, x₁)` with `∃ y₀, eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) ≠ 0`, letting `c : K`
be the scalar with `∀ y, β(x₀, x₁, y) = -c * α(x₀, x₁, y)`:
1. For ALL `u, w, u', w'` (completely unrestricted!),
   `eval (w3ConstProf x₁ u w c) (topASub P) * eval (w3ConstProf x₁ u' w' c) (topBSub P) = eval (w3ConstProf x₁ u w c) (topBSub P) * eval (w3ConstProf x₁ u' w' c) (topASub P)`.
2. For ALL `m : Fin 4` and ALL `u, w, u', w'`,
   `eval (w3ConstProf x₁ u w c) (wronskianSub P (w3Sub m)) * eval (w3ConstProf x₁ u' w' c) (topASub P) = 0`
   (and similarly for `topBSub P`)! -/
theorem leafAlpha_w3Const_cross_and_wronskians [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    (hα_ne : w1DiagAlpha P ≠ 0)
    (x₀ x₁ c : K)
    (hα_pt : ∃ y₀ : Fin 4 → K, eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) ≠ 0)
    (hprop : ∀ y : Fin 4 → K,
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) = -c * eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P)) :
    (∀ (u u' : Fin 4 → K) (w w' : Fin 6 → K),
      eval (w3ConstProf x₁ u w c) (topASub P) * eval (w3ConstProf x₁ u' w' c) (topBSub P) =
      eval (w3ConstProf x₁ u w c) (topBSub P) * eval (w3ConstProf x₁ u' w' c) (topASub P)) ∧
    (∀ (m : Fin 4) (u u' : Fin 4 → K) (w w' : Fin 6 → K),
      eval (w3ConstProf x₁ u w c) (wronskianSub P (w3Sub m)) * eval (w3ConstProf x₁ u' w' c) (topASub P) = 0 ∧
      eval (w3ConstProf x₁ u w c) (wronskianSub P (w3Sub m)) * eval (w3ConstProf x₁ u' w' c) (topBSub P) = 0) := by
  let specAlpha (k : Fin 5) : MvPolynomial (InitialVertex 4) K :=
    aeval (fun s : Fin 2 ⊕ Fin 4 ↦
      match s with
      | Sum.inl r => C (![x₀, x₁] r)
      | Sum.inr t => X (lowerInitSub k (w3Sub t))) (w1DiagAlpha P)
  have hspec_eval (k : Fin 5) (a : InitialData 4 K) :
      eval a (specAlpha k) = eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagAlpha P) := by
    dsimp only [specAlpha]; rw [eval_aeval_eq]
    refine congrArg (fun g ↦ MvPolynomial.eval g (w1DiagAlpha P)) (funext fun s ↦ ?_)
    cases s with | inl r => fin_cases r <;> simp | inr t => simp [lowerW3, w3Sub]
  have hspec_ne (k : Fin 5) : specAlpha k ≠ 0 := by
    obtain ⟨y₀, hy₀⟩ := hα_pt
    intro h0
    let a0 : InitialData 4 K := fun w ↦
      if hex : ∃ t : Fin 4, lowerInitSub k (w3Sub t) = w then y₀ hex.choose else 0
    have hev := congrArg (MvPolynomial.eval a0) h0
    rw [map_zero, hspec_eval] at hev
    have hlow : lowerW3 a0 k = y₀ := by
      funext t
      change (if hex : ∃ t' : Fin 4, lowerInitSub k (w3Sub t') = lowerInitSub k (w3Sub t)
        then y₀ hex.choose else 0) = y₀ t
      have hex : ∃ t' : Fin 4, lowerInitSub k (w3Sub t') = lowerInitSub k (w3Sub t) := ⟨t, rfl⟩
      rw [dite_eq_left hex]
      have h1 := lowerInitSub_injective k hex.choose_spec
      have h2 : Function.Injective w3Sub := fun x y hxy ↦ by revert x y hxy; decide
      rw [h2 h1]
    rw [hlow] at hev; exact hy₀ hev
  have hprof_w3 (l : Fin 5) (a : InitialData 4 K)
      (hα_a : ∀ k : Fin 5, eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagAlpha P) ≠ 0) :
      leafAlphaUpperProf P x₀ x₁ a l =
        w3ConstProf x₁
          (fun r : Fin 4 ↦ a ⟨Fin.insertNth l true (lagW1 r), by
            have : ∀ l' : Fin 5, ∀ r' : Fin 4, Cube.weight (Fin.insertNth l' true (lagW1 r')) < 4 := by decide
            exact this l r⟩)
          (fun s : Fin 6 ↦ a ⟨Fin.insertNth l true (lagW2 s), by
            have : ∀ l' : Fin 5, ∀ s' : Fin 6, Cube.weight (Fin.insertNth l' true (lagW2 s')) < 4 := by decide
            exact this l s⟩) c := by
    funext v
    dsimp only [leafAlphaUpperProf, w3ConstProf]
    by_cases hw0 : Cube.weight v.1 = 0
    · have h1 : Cube.weight (Fin.insertNth l true v.1) = 1 := by
        have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 0 → Cube.weight (Fin.insertNth l' true u.1) = 1 := by decide
        exact this l v hw0
      have hlt : Cube.weight (Fin.insertNth l true v.1) < 4 := by omega
      simp [hw0, hlt, w1ConstOf, h1]
    · by_cases hw1 : Cube.weight v.1 = 1
      · have h2 : Cube.weight (Fin.insertNth l true v.1) = 2 := by
          have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 1 → Cube.weight (Fin.insertNth l' true u.1) = 2 := by decide
          exact this l v hw1
        have hlt : Cube.weight (Fin.insertNth l true v.1) < 4 := by omega
        have hne0' : Cube.weight (Fin.insertNth l true v.1) ≠ 0 := by omega
        have hne1' : Cube.weight (Fin.insertNth l true v.1) ≠ 1 := by omega
        simp only [hw0, hw1, hlt, ↓reduceIte, ↓reduceDIte, w1ConstOf, hne0', hne1']
        congr 1; apply Subtype.ext; dsimp only; rw [lagW1_lagW1Idx hw1]
      · by_cases hw2 : Cube.weight v.1 = 2
        · have h3 : Cube.weight (Fin.insertNth l true v.1) = 3 := by
            have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth l' true u.1) = 3 := by decide
            exact this l v hw2
          have hlt : Cube.weight (Fin.insertNth l true v.1) < 4 := by omega
          have hne0' : Cube.weight (Fin.insertNth l true v.1) ≠ 0 := by omega
          have hne1' : Cube.weight (Fin.insertNth l true v.1) ≠ 1 := by omega
          simp only [hw0, hw1, hw2, hlt, ↓reduceIte, ↓reduceDIte, w1ConstOf, hne0', hne1']
          congr 1; apply Subtype.ext; dsimp only
          have : ∀ u : Vertex 4, Cube.weight u = 2 → lagW2 (lagW2Idx u) = u := by decide
          rw [this v.1 hw2]
        · have hw3 : Cube.weight v.1 = 3 := by
            have := Cube.CountingCompletion.weight_le v.1
            have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hnot : ¬ Cube.weight (Fin.insertNth l true v.1) < 4 := by
            have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 3 → ¬ Cube.weight (Fin.insertNth l' true u.1) < 4 := by decide
            exact this l v hw3
          simp only [hw0, hw1, hw2, hnot, ↓reduceIte, ↓reduceDIte]
          set k := missCoord (Fin.insertNth l true v.1)
          rw [hprop (lowerW3 a k), neg_mul, neg_neg, mul_div_cancel_right₀ _ (hα_a k)]
  let w3ConstSub (l : Fin 5) : NonTop4 → MvPolynomial (InitialVertex 4) K := fun v ↦
    if Cube.weight v.1 = 0 then C x₁
    else if hw : Cube.weight (Fin.insertNth l true v.1) < 4 then X ⟨Fin.insertNth l true v.1, hw⟩
    else C c
  have hw3ConstSub_eval (l : Fin 5) (a : InitialData 4 K)
      (hα_a : ∀ k : Fin 5, eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagAlpha P) ≠ 0)
      (Q : MvPolynomial NonTop4 K) :
      eval a (aeval (w3ConstSub l) Q) = eval (leafAlphaUpperProf P x₀ x₁ a l) Q := by
    rw [eval_aeval_eq, hprof_w3 l a hα_a]
    refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)
    dsimp only [w3ConstSub, w3ConstProf]
    by_cases hw0 : Cube.weight v.1 = 0
    · simp [hw0]
    · by_cases hw1 : Cube.weight v.1 = 1
      · have hlt : Cube.weight (Fin.insertNth l true v.1) < 4 := by
          have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 1 → Cube.weight (Fin.insertNth l' true u.1) < 4 := by decide
          exact this l v hw1
        simp only [hw1, hlt, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, eval_X]
        congr 1; apply Subtype.ext; dsimp only; rw [lagW1_lagW1Idx hw1]
      · by_cases hw2 : Cube.weight v.1 = 2
        · have hlt : Cube.weight (Fin.insertNth l true v.1) < 4 := by
            have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth l' true u.1) < 4 := by decide
            exact this l v hw2
          simp only [hw2, hlt, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, eval_X]
          congr 1; apply Subtype.ext; dsimp only
          have : ∀ u : Vertex 4, Cube.weight u = 2 → lagW2 (lagW2Idx u) = u := by decide
          rw [this v.1 hw2]
        · have hw3 : Cube.weight v.1 = 3 := by
            have := Cube.CountingCompletion.weight_le v.1
            have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hnot : ¬ Cube.weight (Fin.insertNth l true v.1) < 4 := by
            have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 3 → ¬ Cube.weight (Fin.insertNth l' true u.1) < 4 := by decide
            exact this l v hw3
          simp [hw0, hw1, hw2, hnot]
  let sub10 : NonTop4 → MvPolynomial (Fin 4 ⊕ Fin 6) K := fun v ↦
    if Cube.weight v.1 = 0 then C x₁
    else if Cube.weight v.1 = 1 then X (Sum.inl (lagW1Idx v.1))
    else if Cube.weight v.1 = 2 then X (Sum.inr (lagW2Idx v.1))
    else C c
  have hsub10_eval (Q : MvPolynomial NonTop4 K) (u : Fin 4 → K) (w : Fin 6 → K) :
      eval (Sum.elim u w) (aeval sub10 Q) = eval (w3ConstProf x₁ u w c) Q := by
    rw [eval_aeval_eq]
    refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)
    dsimp only [sub10, w3ConstProf]
    split_ifs <;> simp
  have hcross_pair (i j : Fin 5) :
      aeval (w3ConstSub i) (topASub P) * aeval (w3ConstSub j) (topBSub P) -
      aeval (w3ConstSub i) (topBSub P) * aeval (w3ConstSub j) (topASub P) = 0 := by
    let G : MvPolynomial (InitialVertex 4) K := ∏ k : Fin 5, specAlpha k
    have hG_ne : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hspec_ne k
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
    have hα_a (k : Fin 5) : eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagAlpha P) ≠ 0 := by
      rw [← hspec_eval]
      dsimp only [G] at ha
      exact (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha)) k (Finset.mem_univ k)
    rw [map_sub, map_mul, map_mul,
      hw3ConstSub_eval i a hα_a, hw3ConstSub_eval j a hα_a,
      hw3ConstSub_eval i a hα_a, hw3ConstSub_eval j a hα_a]
    exact sub_eq_zero.mpr (leafAlpha_W1_const_cross h hS0 hS1 hS2 hS3 i j x₀ x₁ a hα_a)
  by_cases hdead : aeval sub10 (topASub P) = 0 ∧ aeval sub10 (topBSub P) = 0
  · refine ⟨fun u u' w w' ↦ ?_, fun m u u' w w' ↦ ?_⟩
    · have hA1 : eval (w3ConstProf x₁ u w c) (topASub P) = 0 := by
        rw [← hsub10_eval, hdead.1, map_zero]
      have hB1 : eval (w3ConstProf x₁ u w c) (topBSub P) = 0 := by
        rw [← hsub10_eval, hdead.2, map_zero]
      rw [hA1, hB1, zero_mul, zero_mul]
    · have hA2 : eval (w3ConstProf x₁ u' w' c) (topASub P) = 0 := by
        rw [← hsub10_eval, hdead.1, map_zero]
      have hB2 : eval (w3ConstProf x₁ u' w' c) (topBSub P) = 0 := by
        rw [← hsub10_eval, hdead.2, map_zero]
      rw [hA2, hB2, mul_zero]; exact ⟨rfl, rfl⟩
  · let up10 (l : Fin 5) : (Fin 4 ⊕ Fin 6) → InitialVertex 4 := fun s ↦
      match s with
      | Sum.inl r => ⟨Fin.insertNth l true (lagW1 r), by
          have : ∀ l' : Fin 5, ∀ r' : Fin 4, Cube.weight (Fin.insertNth l' true (lagW1 r')) < 4 := by decide
          exact this l r⟩
      | Sum.inr s' => ⟨Fin.insertNth l true (lagW2 s'), by
          have : ∀ l' : Fin 5, ∀ s'' : Fin 6, Cube.weight (Fin.insertNth l' true (lagW2 s'')) < 4 := by decide
          exact this l s'⟩
    have hup10_inj (l : Fin 5) : Function.Injective (up10 l) := by
      let up10Val (l' : Fin 5) : Fin 4 ⊕ Fin 6 → Vertex 5
        | Sum.inl r => Fin.insertNth l' true (lagW1 r)
        | Sum.inr s' => Fin.insertNth l' true (lagW2 s')
      have hval_inj : ∀ l' : Fin 5, ∀ a' b' : Fin 4 ⊕ Fin 6, up10Val l' a' = up10Val l' b' → a' = b' := by decide
      intro a b hab
      refine hval_inj l a b ?_
      have h1 : (up10 l a).1 = (up10 l b).1 := congrArg Subtype.val hab
      cases a <;> cases b <;> exact h1
    have hren10 (l : Fin 5) (Q : MvPolynomial NonTop4 K) :
        aeval (w3ConstSub l) Q = rename (up10 l) (aeval sub10 Q) := by
      change aeval (w3ConstSub l) Q = ((rename (up10 l)).comp (aeval sub10)) Q
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun v ↦ ?_) Q
      simp only [AlgHom.comp_apply, aeval_X]
      dsimp only [w3ConstSub, sub10, up10]
      by_cases hw0 : Cube.weight v.1 = 0
      · simp [hw0]
      · by_cases hw1 : Cube.weight v.1 = 1
        · have hlt : Cube.weight (Fin.insertNth l true v.1) < 4 := by
            have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 1 → Cube.weight (Fin.insertNth l' true u.1) < 4 := by decide
            exact this l v hw1
          simp only [hw1, hlt, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, rename_X]
          congr 1; apply Subtype.ext; dsimp only; rw [lagW1_lagW1Idx hw1]
        · by_cases hw2 : Cube.weight v.1 = 2
          · have hlt : Cube.weight (Fin.insertNth l true v.1) < 4 := by
              have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth l' true u.1) < 4 := by decide
              exact this l v hw2
            simp only [hw2, hlt, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, rename_X]
            congr 1; apply Subtype.ext; dsimp only
            have : ∀ u : Vertex 4, Cube.weight u = 2 → lagW2 (lagW2Idx u) = u := by decide
            rw [this v.1 hw2]
          · have hw3 : Cube.weight v.1 = 3 := by
              have := Cube.CountingCompletion.weight_le v.1
              have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
              omega
            have hnot : ¬ Cube.weight (Fin.insertNth l true v.1) < 4 := by
              have : ∀ l' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 = 3 → ¬ Cube.weight (Fin.insertNth l' true u.1) < 4 := by decide
              exact this l v hw3
            simp [hw0, hw1, hw2, hnot]
    have hnondead (l : Fin 5) : aeval (w3ConstSub l) (topASub P) ≠ 0 ∨ aeval (w3ConstSub l) (topBSub P) ≠ 0 := by
      rw [hren10 l, hren10 l]
      by_contra h0; push Not at h0
      exact hdead ⟨rename_injective _ (hup10_inj l) (by rw [h0.1, map_zero]),
        rename_injective _ (hup10_inj l) (by rw [h0.2, map_zero])⟩
    let A10 := aeval sub10 (topASub P)
    let B10 := aeval sub10 (topBSub P)
    have hW10_zero (s : Fin 4 ⊕ Fin 6) : pderiv s A10 * B10 = A10 * pderiv s B10 := by
      have hex_j : ∃ j : Fin 5, (up10 0 s).1 j = false := by
        cases s with
        | inl r =>
          have : ∀ r' : Fin 4, ∃ j : Fin 5, Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true (lagW1 r') j = false := by decide
          exact this r
        | inr s' =>
          have : ∀ s'' : Fin 6, ∃ j : Fin 5, Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true (lagW2 s'') j = false := by decide
          exact this s'
      obtain ⟨j, hj⟩ := hex_j
      have hcr := hcross_pair 0 j
      rw [hren10 0, hren10 0, hren10 j, hren10 j] at hcr
      have hnot_j (Q : MvPolynomial (Fin 4 ⊕ Fin 6) K) : up10 0 s ∉ (rename (up10 j) Q).vars := by
        intro hm
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (vars_rename (up10 j) Q hm)
        have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 j) ht
        have htrue : (up10 j t).1 j = true := by
          cases t with
          | inl r => exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) j true (lagW1 r)
          | inr s' => exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) j true (lagW2 s')
        exact Bool.false_ne_true (hj.symm.trans (hbit.symm.trans htrue))
      have hpd_cr := congrArg (pderiv (up10 0 s)) hcr
      rw [map_zero, map_sub, Derivation.leibniz, Derivation.leibniz,
        pderiv_eq_zero_of_notMem_vars (hnot_j B10), pderiv_eq_zero_of_notMem_vars (hnot_j A10),
        smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul, smul_eq_mul] at hpd_cr
      have hpd_ren (Q : MvPolynomial (Fin 4 ⊕ Fin 6) K) :
          pderiv (up10 0 s) (rename (up10 0) Q) = rename (up10 0) (pderiv s Q) := by
        induction Q using MvPolynomial.induction_on with
        | C c' => simp
        | add f g hf hg => simp [map_add, hf, hg]
        | mul_X f t ih =>
          simp only [map_mul, rename_X, Derivation.leibniz, ih, smul_eq_mul, pderiv_X]
          by_cases hts : t = s
          · subst hts; simp
          · have hne : up10 0 t ≠ up10 0 s := fun h' ↦ hts (hup10_inj 0 h')
            simp [hts, hne]
      rw [hpd_ren, hpd_ren] at hpd_cr
      have hkillA : rename (up10 0) (pderiv s A10 * B10 - A10 * pderiv s B10) * rename (up10 j) A10 = 0 := by
        rw [map_sub, map_mul, map_mul]
        linear_combination rename (up10 0) (pderiv s A10) * (-hcr) + rename (up10 0) A10 * hpd_cr
      have hkillB : rename (up10 0) (pderiv s A10 * B10 - A10 * pderiv s B10) * rename (up10 j) B10 = 0 := by
        rw [map_sub, map_mul, map_mul]
        linear_combination rename (up10 0) (pderiv s B10) * (-hcr) + rename (up10 0) B10 * hpd_cr
      have hren0 : rename (up10 0) (pderiv s A10 * B10 - A10 * pderiv s B10) = 0 := by
        rcases hnondead j with hA | hB
        · rw [hren10 j] at hA; exact (mul_eq_zero.mp hkillA).resolve_right hA
        · rw [hren10 j] at hB; exact (mul_eq_zero.mp hkillB).resolve_right hB
      exact sub_eq_zero.mp (rename_injective _ (hup10_inj 0) (by rw [hren0, map_zero]))
    have hdeg10 (Q : MvPolynomial NonTop4 K) (hQ1 : ∀ v : NonTop4, Q.degreeOf v ≤ 1) (s : Fin 4 ⊕ Fin 6) :
        (aeval sub10 Q).degreeOf s ≤ 1 := by
      let vs : NonTop4 := match s with | Sum.inl r => lagW1Sub r | Sum.inr s' => lagW2Sub s'
      have hnot (R0 : MvPolynomial NonTop4 K) (hr : vs ∉ R0.vars) : (aeval sub10 R0).degreeOf s = 0 := by
        conv_lhs => rw [R0.as_sum, map_sum]
        have hsum0 (S : Finset (NonTop4 →₀ ℕ)) (hS : ∀ d ∈ S, (aeval sub10 (monomial d (R0.coeff d))).degreeOf s = 0) :
            (∑ d ∈ S, aeval sub10 (monomial d (R0.coeff d))).degreeOf s = 0 := by
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.sum_insert ha]
            refine Nat.eq_zero_of_le_zero ((degreeOf_add_le s _ _).trans ?_)
            rw [hS a (Finset.mem_insert_self a S), ih fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)]; simp
        refine hsum0 R0.support fun d hd ↦ ?_
        rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
        simp_rw [map_pow, aeval_X]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le s (C (R0.coeff d)) _).trans ?_)
        rw [degreeOf_C, zero_add]
        have hprod0 (S : Finset NonTop4) (hS : ∀ v ∈ S, v ≠ vs) :
            (∏ v ∈ S, (sub10 v) ^ d v).degreeOf s = 0 := by
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha]
            refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le s _ _).trans ?_)
            have ha0 : (sub10 a).degreeOf s = 0 := by
              have hne := hS a (Finset.mem_insert_self a S)
              dsimp only [sub10]
              split_ifs with h0 h1 h2
              · simp
              · refine MvPolynomial.degreeOf_X_of_ne ?_
                intro heq; apply hne
                cases s with
                | inl r =>
                  have hr : lagW1Idx a.1 = r := Sum.inl.inj heq.symm
                  exact Subtype.ext (by change a.1 = lagW1 r; rw [← hr, lagW1_lagW1Idx h1])
                | inr _ => exact absurd heq Sum.inr_ne_inl
              · refine MvPolynomial.degreeOf_X_of_ne ?_
                intro heq; apply hne
                cases s with
                | inl _ => exact absurd heq Sum.inl_ne_inr
                | inr s' =>
                  have hs' : lagW2Idx a.1 = s' := Sum.inr.inj heq.symm
                  exact Subtype.ext (by
                    change a.1 = lagW2 s'
                    have : ∀ u : Vertex 4, Cube.weight u = 2 → lagW2 (lagW2Idx u) = u := by decide
                    rw [← hs', this a.1 h2])
              · simp
            have hpow0 (n : ℕ) : ((sub10 a) ^ n).degreeOf s = 0 := by
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [pow_succ]
                refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le s _ _).trans ?_); rw [ihn, ha0]
            rw [hpow0 (d a), ih fun v hv ↦ hS v (Finset.mem_insert_of_mem hv)]
        exact (hprod0 d.support fun v hv heq ↦ hr ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hv⟩)).le
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQ1 vs)]
      rw [map_add, map_mul, aeval_X]
      have hX : sub10 vs = X s := by
        cases s with
        | inl r =>
          have h1 : Cube.weight (lagW1 r) = 1 := (by decide : ∀ r' : Fin 4, Cube.weight (lagW1 r') = 1) r
          simp only [sub10, vs, lagW1Sub, h1, Nat.reduceEqDiff, ↓reduceIte, lagW1Idx_lagW1]
        | inr s' =>
          have h2 : Cube.weight (lagW2 s') = 2 := (by decide : ∀ s'' : Fin 6, Cube.weight (lagW2 s'') = 2) s'
          have hi : lagW2Idx (lagW2 s') = s' := (by decide : ∀ s'' : Fin 6, lagW2Idx (lagW2 s'') = s'') s'
          simp only [sub10, vs, lagW2Sub, h2, Nat.reduceEqDiff, ↓reduceIte, hi]
      rw [hX]
      have hd1 := hnot (pderiv vs Q) (notMem_vars_pderiv_of_degreeOf_le_one (hQ1 vs))
      have hd0 := hnot (evalZeroVar vs Q) (notMem_vars_evalZeroVar vs Q)
      refine (degreeOf_add_le s _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le s (X s : MvPolynomial (Fin 4 ⊕ Fin 6) K) _).trans ?_
        rw [degreeOf_X_self, hd1]
      · rw [hd0]; exact Nat.zero_le 1
    have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
      degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
    have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
      degreeOf_restrictNonTop_le h.multiAffine v
    have hA10_MA : ∀ s : Fin 4 ⊕ Fin 6, A10.degreeOf s ≤ 1 := hdeg10 (topASub P) hA1
    have hB10_MA : ∀ s : Fin 4 ⊕ Fin 6, B10.degreeOf s ≤ 1 := hdeg10 (topBSub P) hB1
    have hstep10 (s : Fin 4 ⊕ Fin 6) (f : (Fin 4 ⊕ Fin 6) → K) (t : K) :
        eval (update f s t) A10 * eval f B10 = eval (update f s t) B10 * eval f A10 := by
      have h1 := eval_update_of_degreeOf_le_one (hA10_MA s) f t
      have h2 := eval_update_of_degreeOf_le_one (hB10_MA s) f t
      have h1f := eval_update_of_degreeOf_le_one (hA10_MA s) f (f s)
      have h2f := eval_update_of_degreeOf_le_one (hB10_MA s) f (f s)
      rw [update_eq_self] at h1f h2f
      have hWs := congrArg (MvPolynomial.eval f) (hW10_zero s)
      simp only [map_mul] at hWs
      linear_combination (eval f B10) * h1 - (eval f A10) * h2 - (eval f B10) * h1f + (eval f A10) * h2f +
        (t - f s) * hWs
    have hprop10 : ∀ f g : (Fin 4 ⊕ Fin 6) → K, eval f A10 * eval g B10 = eval f B10 * eval g A10 := by
      by_cases hA10_0 : A10 = 0
      · intro f g; simp [hA10_0]
      let e10 : Fin 10 → (Fin 4 ⊕ Fin 6) := fun k ↦
        if hk : k.1 < 4 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - 4, by omega⟩
      let idx10 : (Fin 4 ⊕ Fin 6) → ℕ := fun s ↦ match s with | Sum.inl r => r.1 | Sum.inr s' => 4 + s'.1
      let φk (n : ℕ) : (Fin 4 ⊕ Fin 6) → ((Fin 4 ⊕ Fin 6) ⊕ (Fin 4 ⊕ Fin 6)) := fun s ↦
        if idx10 s < n then Sum.inr s else Sum.inl s
      have hφk_inj (n : ℕ) : Function.Injective (φk n) := by
        intro a b hab; dsimp only [φk] at hab
        by_cases ha : idx10 a < n <;> by_cases hb : idx10 b < n
        · simp only [ha, hb, ↓reduceIte] at hab; exact Sum.inr.inj hab
        · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab Sum.inr_ne_inl
        · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab Sum.inl_ne_inr
        · simp only [ha, hb, ↓reduceIte] at hab; exact Sum.inl.inj hab
      let G10 : MvPolynomial ((Fin 4 ⊕ Fin 6) ⊕ (Fin 4 ⊕ Fin 6)) K :=
        ∏ k ∈ Finset.range 10, rename (φk k) A10
      have hG10_ne : G10 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦
        hA10_0 (rename_injective _ (hφk_inj k) (by rw [h0, map_zero]))
      have hF10 : rename Sum.inl A10 * rename Sum.inr B10 - rename Sum.inl B10 * rename Sum.inr A10 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG10_ne fun z hz ↦ ?_
        have hz_k (k : ℕ) (hk : k < 10) : eval (z ∘ φk k) A10 ≠ 0 := by
          dsimp only [G10] at hz
          have h1 := (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hz)) k (Finset.mem_range.mpr hk)
          rwa [eval_rename] at h1
        have hind : ∀ n ≤ 10, eval (z ∘ φk n) A10 * eval (z ∘ φk 0) B10 = eval (z ∘ φk n) B10 * eval (z ∘ φk 0) A10 := by
          intro n hn
          induction n with
          | zero => ring
          | succ n ih =>
            have hprev := ih (by omega)
            have hidx_e10 : idx10 (e10 ⟨n, by omega⟩) = n := by
              dsimp only [e10, idx10]
              by_cases hn4 : n < 4
              · simp [hn4]
              · simp only [hn4, ↓reduceDIte]; omega
            have hidx_inj : Function.Injective idx10 := by
              intro a b hab
              cases a with
              | inl ra => cases b with
                | inl rb => exact congrArg Sum.inl (Fin.ext hab)
                | inr sb => dsimp only [idx10] at hab; omega
              | inr sa => cases b with
                | inl rb => dsimp only [idx10] at hab; omega
                | inr sb => dsimp only [idx10] at hab; exact congrArg Sum.inr (Fin.ext (by omega))
            have hupd : z ∘ φk (n + 1) = update (z ∘ φk n) (e10 ⟨n, by omega⟩) (z (Sum.inr (e10 ⟨n, by omega⟩))) := by
              funext s
              by_cases hs : s = e10 ⟨n, by omega⟩
              · subst hs; rw [update_self]; dsimp only [Function.comp_apply, φk]
                rw [hidx_e10, ite_eq_left (by omega : n < n + 1)]
              · rw [update_of_ne hs]; dsimp only [Function.comp_apply, φk]
                have hne_idx : idx10 s ≠ n := fun h ↦ hs (hidx_inj (h.trans hidx_e10.symm))
                have hiff : (idx10 s < n + 1) ↔ (idx10 s < n) := by omega
                by_cases hlt : idx10 s < n
                · rw [ite_eq_left (hiff.mpr hlt), ite_eq_left hlt]
                · rw [ite_eq_right (fun h ↦ hlt (hiff.mp h)), ite_eq_right hlt]
            have hst := hstep10 (e10 ⟨n, by omega⟩) (z ∘ φk n) (z (Sum.inr (e10 ⟨n, by omega⟩)))
            rw [← hupd] at hst
            have hfac : eval (z ∘ φk n) A10 *
                (eval (z ∘ φk (n + 1)) A10 * eval (z ∘ φk 0) B10 -
                 eval (z ∘ φk (n + 1)) B10 * eval (z ∘ φk 0) A10) = 0 := by
              linear_combination eval (z ∘ φk (n + 1)) A10 * hprev + eval (z ∘ φk 0) A10 * hst
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (hz_k n (by omega)))
        have h10 := hind 10 le_rfl
        have hφ0 : z ∘ φk 0 = z ∘ Sum.inl := by funext s; cases s <;> simp [φk, idx10]
        have hφ10 : z ∘ φk 10 = z ∘ Sum.inr := by
          funext s; cases s with
          | inl r => simp [φk, idx10, show r.1 < 10 by omega]
          | inr s' => simp [φk, idx10, show 4 + s'.1 < 10 by omega]
        rw [hφ0, hφ10] at h10
        rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename]
        linear_combination -h10
      intro f g
      have hev := congrArg (MvPolynomial.eval (Sum.elim f g)) hF10
      rw [map_zero, map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hev
      have hl : Sum.elim f g ∘ Sum.inl = f := funext fun _ ↦ rfl
      have hr : Sum.elim f g ∘ Sum.inr = g := funext fun _ ↦ rfl
      rw [hl, hr] at hev
      exact sub_eq_zero.mp hev
    have hW3_10 (m : Fin 4) : aeval sub10 (wronskianSub P (w3Sub m)) = 0 := by
      let j₀ := choiceJ0 m
      let i  := choiceI m
      have hji : j₀ ≠ i := choiceJ0_ne_choiceI m
      have hdIdx : dIdx i j₀ = m := dIdx_choiceI_choiceJ0 m
      have hrk_fix (l : Fin 5) (hl : l = i ∨ l = j₀) (Q : MvPolynomial NonTop4 K) :
          aeval (rank1PairSub j₀ i) (aeval (w3ConstSub l) Q) = aeval (w3ConstSub l) Q := by
        rw [← AlgHom.comp_apply]
        refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun v ↦ ?_) Q
        simp only [AlgHom.comp_apply, aeval_X]
        dsimp only [w3ConstSub]
        split_ifs with h0 hw
        · exact aeval_C _ x₁
        · rw [aeval_X]
          have hbit : (⟨Fin.insertNth l true v.1, hw⟩ : InitialVertex 4).1 j₀ = true ∨
              (⟨Fin.insertNth l true v.1, hw⟩ : InitialVertex 4).1 i = true := by
            rcases hl with rfl | rfl
            · exact Or.inr (Fin.insertNth_apply_same (α := fun _ ↦ Bool) i true v.1)
            · exact Or.inl (Fin.insertNth_apply_same (α := fun _ ↦ Bool) j₀ true v.1)
          exact rank1PairSub_eq_X_of_ne (Or.inr hbit)
        · exact aeval_C _ c
      have hrk_spec (k : Fin 5) : aeval (rank1PairSub j₀ i) (specAlpha k) = specAlpha k := by
        dsimp only [specAlpha]; rw [← AlgHom.comp_apply]
        refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun s ↦ ?_) (w1DiagAlpha P)
        cases s with
        | inl r => simp
        | inr t =>
          simp only [AlgHom.comp_apply, aeval_X]
          have hw3 : Cube.weight (lowerInitSub k (w3Sub t)).1 ≠ 2 := by
            have : ∀ k' : Fin 5, ∀ t' : Fin 4, Cube.weight (lowerInitSub k' (w3Sub t')).1 ≠ 2 := by decide
            exact this k t
          exact rank1PairSub_eq_X_of_ne (Or.inl hw3)
      let G : MvPolynomial (InitialVertex 4) K :=
        (∏ k : Fin 5, specAlpha k) *
        ∏ k ∈ Finset.univ.erase j₀, aeval (rank1PairSub j₀ i) (rename (lowerInitSub k) (omega6W2 (K := K)))
      have hG_ne : G ≠ 0 := mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hspec_ne k)
        (Finset.prod_ne_zero_iff.mpr fun k hk ↦ aeval_rank1PairSub_omega6_ne_zero hji (Finset.ne_of_mem_erase hk))
      have hkill (F : MvPolynomial NonTop4 K) (hFab : F = topASub P ∨ F = topBSub P) :
          aeval (w3ConstSub i) (wronskianSub P (w3Sub m)) * aeval (w3ConstSub j₀) F = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
        let a_rk : InitialData 4 K := fun w ↦ eval a (rank1PairSub j₀ i w)
        have ha' := mul_ne_zero_iff.mp (by rwa [map_mul] at ha)
        have hα_rk (k : Fin 5) : eval (Sum.elim ![x₀, x₁] (lowerW3 a_rk k)) (w1DiagAlpha P) ≠ 0 := by
          rw [← hspec_eval]
          change eval (fun w ↦ eval a (rank1PairSub j₀ i w)) (specAlpha k) ≠ 0
          rw [← eval_aeval_eq, hrk_spec k]
          exact (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha'.1)) k (Finset.mem_univ k)
        have hom0 : eval (lowerW2 a_rk j₀) omega6Poly = 0 := eval_rank1PairSub_omega6_zero hji a
        have hom_ne (k : Fin 5) (hk : k ≠ j₀) : eval (lowerW2 a_rk k) omega6Poly ≠ 0 := by
          have h1 := (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha'.2)) k
            (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
          rw [eval_aeval_eq, omega6W2, eval_rename, eval_rename] at h1
          exact h1
        have hwr := leafAlpha_W1_const_wronskian_w3_on_rank1 h hS0 hS1 hS2 hS3 hα_ne hji x₀ x₁ a_rk
          hom0 hom_ne hα_rk
        rw [hdIdx] at hwr
        rw [map_mul]
        have he1 : eval a (aeval (w3ConstSub i) (wronskianSub P (w3Sub m))) =
            eval (leafAlphaUpperProf P x₀ x₁ a_rk i) (wronskianSub P (w3Sub m)) := by
          rw [← hrk_fix i (Or.inl rfl), eval_aeval_eq, hw3ConstSub_eval i a_rk hα_rk]
        have he2 : eval a (aeval (w3ConstSub j₀) F) = eval (leafAlphaUpperProf P x₀ x₁ a_rk j₀) F := by
          rw [← hrk_fix j₀ (Or.inr rfl), eval_aeval_eq, hw3ConstSub_eval j₀ a_rk hα_rk]
        rw [he1, he2]
        rcases hFab with rfl | rfl
        · exact hwr.1
        · exact hwr.2
      have hren_zero : aeval (w3ConstSub i) (wronskianSub P (w3Sub m)) = 0 := by
        rcases hnondead j₀ with hA | hB
        · exact (mul_eq_zero.mp (hkill (topASub P) (Or.inl rfl))).resolve_right hA
        · exact (mul_eq_zero.mp (hkill (topBSub P) (Or.inr rfl))).resolve_right hB
      rw [hren10 i] at hren_zero
      exact rename_injective _ (hup10_inj i) (by rw [hren_zero, map_zero])
    refine ⟨fun u u' w w' ↦ ?_, fun m u u' w w' ↦ ?_⟩
    · have hp := hprop10 (Sum.elim u w) (Sum.elim u' w')
      rwa [hsub10_eval, hsub10_eval, hsub10_eval, hsub10_eval] at hp
    · have hw0 : eval (w3ConstProf x₁ u w c) (wronskianSub P (w3Sub m)) = 0 := by
        rw [← hsub10_eval, hW3_10 m, map_zero]
      rw [hw0, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩

/-- Exact transport of `topASub` and `topBSub` under `commonTranslate c P`. -/
theorem eval_topABSub_commonTranslate [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (f : NonTop4 → K) :
    eval f (topASub (commonTranslate c P)) = eval (fun v ↦ f v + c) (topASub P) ∧
    eval f (topBSub (commonTranslate c P)) =
      eval (fun v ↦ f v + c) (topBSub P) + c * eval (fun v ↦ f v + c) (topASub P) := by
  have hQMA : IsMultiAffine (commonTranslate c P) := fun v ↦ by
    rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)]
    exact hMA v
  have heval_ext (R : MvPolynomial (Vertex 4) K) (hR : IsMultiAffine R) (g : NonTop4 → K) (t : K) :
      eval (extTop4 g t) R = t * eval g (topASub R) + eval g (topBSub R) := by
    conv_lhs => rw [topASub_eq_rename_inv hR]
    rw [map_add, map_mul, eval_X, eval_rename, eval_rename]
    have h1 : extTop4 g t top4V = t := by simp [extTop4]
    have h2 : extTop4 g t ∘ Subtype.val = g := funext fun v ↦ by simp [extTop4, v.2]
    rw [h1, h2]
  have hlin (t : K) :
      eval (extTop4 f t) (commonTranslate c P) =
        t * eval (fun v ↦ f v + c) (topASub P) +
        (eval (fun v ↦ f v + c) (topBSub P) + c * eval (fun v ↦ f v + c) (topASub P)) := by
    rw [commonTranslate, AffineCubeConjugacy.eval_substitute]
    have hfn : (fun v : Vertex 4 ↦ 1 * extTop4 f t v + c) = extTop4 (fun v ↦ f v + c) (t + c) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [extTop4]
      · simp [extTop4, hv]
    rw [hfn, heval_ext P hMA]
    ring
  have h0 := hlin 0
  have h1 := hlin 1
  rw [heval_ext _ hQMA] at h0 h1
  constructor
  · linear_combination h1 - h0
  · linear_combination h0

/-- Exact transport of Leaf `(α)` (`AllDegCandidate`, `VanishFourS1Blocks`, `w1DiagAlpha`, `w1DiagBeta`)
under `commonTranslate c P`! -/
theorem commonTranslate_leafAlpha [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0) :
    let Q := commonTranslate c P
    AllDegCandidate Q ∧
    (∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub Q) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub Q) = 0) ∧
    (∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub Q) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub Q) = 0) ∧
    (∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub Q) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub Q) = 0) ∧
    (∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub Q) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub Q) = 0) ∧
    (∀ x₀ x₁ y,
      eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha Q) =
        eval (Sum.elim ![x₀ + c, x₁ + c] (fun m ↦ y m + c)) (w1DiagAlpha P) ∧
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta Q) =
        eval (Sum.elim ![x₀ + c, x₁ + c] (fun m ↦ y m + c)) (w1DiagBeta P) +
        c * eval (Sum.elim ![x₀ + c, x₁ + c] (fun m ↦ y m + c)) (w1DiagAlpha P)) := by
  intro Q
  have hshift (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
      (fun v : NonTop4 ↦ w1DiagProfile x₀ x₁ w y v + c) =
        w1DiagProfile (x₀ + c) (x₁ + c) (fun k ↦ w k + c) (fun m ↦ y m + c) := by
    funext v; dsimp only [w1DiagProfile]; split_ifs <;> rfl
  have hS0' : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub Q) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub Q) = 0 := by
    intro x₀ x₁ t w3 w4 w5 y
    rw [(eval_topABSub_commonTranslate c h.multiAffine _).1,
        (eval_topABSub_commonTranslate c h.multiAffine _).2, hshift]
    have hw : (fun k : Fin 6 ↦ (![t, t, t, w3, w4, w5] : Fin 6 → K) k + c) =
        ![t + c, t + c, t + c, w3 + c, w4 + c, w5 + c] := by funext k; fin_cases k <;> rfl
    rw [hw, (hS0 _ _ _ _ _ _ _).1, (hS0 _ _ _ _ _ _ _).2]; simp
  have hS1' : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub Q) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub Q) = 0 := by
    intro x₀ x₁ t w1 w2 w5 y
    rw [(eval_topABSub_commonTranslate c h.multiAffine _).1,
        (eval_topABSub_commonTranslate c h.multiAffine _).2, hshift]
    have hw : (fun k : Fin 6 ↦ (![t, w1, w2, t, t, w5] : Fin 6 → K) k + c) =
        ![t + c, w1 + c, w2 + c, t + c, t + c, w5 + c] := by funext k; fin_cases k <;> rfl
    rw [hw, (hS1 _ _ _ _ _ _ _).1, (hS1 _ _ _ _ _ _ _).2]; simp
  have hS2' : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub Q) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub Q) = 0 := by
    intro x₀ x₁ t w0 w2 w4 y
    rw [(eval_topABSub_commonTranslate c h.multiAffine _).1,
        (eval_topABSub_commonTranslate c h.multiAffine _).2, hshift]
    have hw : (fun k : Fin 6 ↦ (![w0, t, w2, t, w4, t] : Fin 6 → K) k + c) =
        ![w0 + c, t + c, w2 + c, t + c, w4 + c, t + c] := by funext k; fin_cases k <;> rfl
    rw [hw, (hS2 _ _ _ _ _ _ _).1, (hS2 _ _ _ _ _ _ _).2]; simp
  have hS3' : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub Q) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub Q) = 0 := by
    intro x₀ x₁ t w0 w1 w3 y
    rw [(eval_topABSub_commonTranslate c h.multiAffine _).1,
        (eval_topABSub_commonTranslate c h.multiAffine _).2, hshift]
    have hw : (fun k : Fin 6 ↦ (![w0, w1, t, w3, t, t] : Fin 6 → K) k + c) =
        ![w0 + c, w1 + c, t + c, w3 + c, t + c, t + c] := by funext k; fin_cases k <;> rfl
    rw [hw, (hS3 _ _ _ _ _ _ _).1, (hS3 _ _ _ _ _ _ _).2]; simp
  refine ⟨allDegCandidate_commonTranslate c h, hS0', hS1', hS2', hS3', fun x₀ x₁ y ↦ ?_⟩
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  have hom_tr : eval (fun k : Fin 6 ↦ (![1, 1, 0, 0, 1, 0] : Fin 6 → K) k + c) omega6Poly = 1 := by
    rw [eval_omega6Poly_translate, eval_omega6Poly]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [eval_w1DiagAlpha, eval_w1DiagBeta, eval_w1DiagAlpha, eval_w1DiagBeta]
  rw [(eval_topABSub_commonTranslate c h.multiAffine _).1,
      (eval_topABSub_commonTranslate c h.multiAffine _).2, hshift]
  have hPA := w1Diag_eq_mul_omega6 hA1 (x₀ + c) (x₁ + c) (fun m ↦ y m + c)
    (fun t w3 w4 w5 ↦ (hS0 _ _ t w3 w4 w5 _).1)
    (fun t w1 w2 w5 ↦ (hS1 _ _ t w1 w2 w5 _).1)
    (fun t w0 w2 w4 ↦ (hS2 _ _ t w0 w2 w4 _).1)
    (fun t w0 w1 w3 ↦ (hS3 _ _ t w0 w1 w3 _).1) (fun k ↦ (![1, 1, 0, 0, 1, 0] : Fin 6 → K) k + c)
  have hPB := w1Diag_eq_mul_omega6 hB1 (x₀ + c) (x₁ + c) (fun m ↦ y m + c)
    (fun t w3 w4 w5 ↦ (hS0 _ _ t w3 w4 w5 _).2)
    (fun t w1 w2 w5 ↦ (hS1 _ _ t w1 w2 w5 _).2)
    (fun t w0 w2 w4 ↦ (hS2 _ _ t w0 w2 w4 _).2)
    (fun t w0 w1 w3 ↦ (hS3 _ _ t w0 w1 w3 _).2) (fun k ↦ (![1, 1, 0, 0, 1, 0] : Fin 6 → K) k + c)
  rw [hom_tr, mul_one] at hPA hPB
  exact ⟨hPA, by rw [hPA, hPB]⟩

end W3ConstStructureAndTranslate

end IntegrableSystems.BHCC.GlobalO1LevelInf
