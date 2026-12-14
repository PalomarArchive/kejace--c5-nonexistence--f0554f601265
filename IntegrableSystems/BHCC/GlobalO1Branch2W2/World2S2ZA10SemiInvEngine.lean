/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseW3Alt
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3N1Alg
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoDualDr

/-!
# World II, Subcase S2: Unified `A10Mat` Multiaffine Semi-Invariant Engine (`World2S2ZA10SemiInvEngine`)

Implements Blueprint (b) Engine 2 of `docs/conjectures/o1-s2z-survivor-table.md`: a single,
pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`),
fully parameterized multiaffine semi-invariant classification and `Dr`-annihilation engine for
`A10Mat g i` over **arbitrary `g : Fin 4 → K`** (`g ≠ 0`), replacing all duplicated per-support
semi-invariant modules (`World2S2FlatBotRevS2PartialW3N0SemiInv.lean`, future `|g| ≤ 2` modules,
etc.) without introducing any new equivalent wrapper `Prop`s.

## Architecture
1. **`revDir10` Symmetry & Canonical Polynomials (`Section 1`):**
   - Exact involutions `revW23`, `revEdge : Fin 10 → Fin 10` and `revG g q = g (Fin.rev q)`
     satisfying `A10Mat (revG g) (Fin.rev i) (x ∘ revEdge) = A10Mat g i x ∘ revW23`.
   - `E2PolyN0 g1 ε` (on `{1, 2, 3}` at `g = (0, g1, ε*g1, g1)`, `ε ∈ {1, -1}`),
     `E2PolyN3 g0 ε` (its exact `revDir` dual on `{0, 1, 2}` at `g = (g0, ε*g0, g0, 0)`), and
     universal `[all5]` invariance of `P1Poly g` for arbitrary `g : Fin 4 → K`.
2. **Universal Star-Derivative & Surviving-Edge Engine (`Section 2`):**
   - Works for **EVERY `g : Fin 4 → K`** with ZERO nonvanishing hypotheses!
   - Proves that for any multiaffine `P` and `Q` with `∀ i, aeval (A10Poly g i) P = C (c i) * Q`
     (`c i ≠ 0`): (a) `Q` is multiaffine; (b) `Q.degreeOf e = 0` for every edge `e = {u, v}` (`u < v`)
     with `g u = 0 ∨ g (v - 1) = 0`; (c) adjacent-edge second derivatives of `Q` factor through
     `W₃ × W₃` second derivatives of `P`.
   - General invertibility `A10Mat_A10MatInv_of_face` for any face `i : Fin 5`.
3. **Complete `{1, 2, 3}` Classification (`Section 3`, replacing 3,250-line `PartialW3N0SemiInv`):**
   - Unconditional `W₃ × W₃` Hessian vanishing (`pderiv 7 (pderiv 8 P) = pderiv 7 (pderiv 9 P) =
     pderiv 8 (pderiv 9 P) = 0`) + `K₄` matching pigeonhole (`Q` in degree 2 is a 3-scalar
     combination of `x4*x9, x5*x8, x6*x7`), classifying BOTH `faces_1234` (`semiInv_A1234_classify_n0`)
     AND `[all5]` (`semiInv_all5_classify_123`).
4. **Complete `|g| ≤ 2` `[all5]` Classification (`Section 4`):**
   - Covers `{0}`, `{1}` (including `common_ker_deg1_g1`), `{0, 1}`, `{0, 2}`, `{0, 3}`, `{1, 2}`
     unconditionally for ALL nonzero `g` (ZERO `g_a = ±g_b` exceptions!).
5. **Headline Universal `[all5]` Rigidity Theorem (`Section 5`, `multiaffine_A10_all5_classify`):**
   - Classifies EVERY non-vanishing `[all5]` multiaffine semi-invariant across **ALL 15 nonzero
     `g`-supports** into `C α` (`d = 0`), `C α * P1Poly g` (`d = 1`), or the **6 explicit
     1-parameter `d = 2` rays** (`P2Poly`, `P2AltPoly`, `E2PolyN0 (±1)`, `E2PolyN3 (±1)`).
6. **Direct Bridges into `DoublePoleVanishPartialW3` & `Sing` (`Section 6`):**
   - `semiInv_of_hpair_A10`: coprime `hpair_10` + invertible face `i₀` + `∀ i, aeval (A10Poly g i) r ≠ 0`
     → `[all5]` semi-invariance with shared nonzero character `c : Fin 5 → K`.
   - `dr_coord_vanish_of_P1_A10`: universal `(P1Poly g, C)` `hDr_pr` → `∀ q, g q ≠ 0 → ∀ v, v q = true → Dr.degreeOf v = 0`.
   - `dr_coord_vanish_of_E2PolyN0` & `dr_coord_vanish_of_E2PolyN0_P1` (plus `E2PolyN3` duals):
     unconditional 2-coordinate `Dr` vanishing on the `{1, 2, 3}` / `{0, 1, 2}` `d = 2` rays!
   - `dr_coord_vanish_of_A10_all5_hpair`: one-call bridge combining all of the above (plus
     `false_of_dr_P2_uncond` / `P2Alt`!) ready for `false_of_doublePoleVanish_dual_Dr_support`
     and ultra-sparse `Sing`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube N11Defect
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Section 1: `revDir10` Symmetry & Canonical Semi-Invariant Polynomials -/

/-- Exact reversal involution on `Fin 10` (`W₂ ∪ W₃` indices `w23V`):
swaps `(0,5), (1,4), (6,9), (7,8)` and fixes `2, 3`. -/
def revW23 : Fin 10 → Fin 10
  | 0 => 5
  | 1 => 4
  | 2 => 2
  | 3 => 3
  | 4 => 1
  | 5 => 0
  | 6 => 9
  | 7 => 8
  | 8 => 7
  | 9 => 6

/-- Exact reversal involution on `Fin 10` (`V5_w3` edge indices `edgeV`):
maps edge `{u, v}` to `{4 - v, 4 - u}`. -/
def revEdge : Fin 10 → Fin 10
  | 0 => 9
  | 1 => 8
  | 2 => 6
  | 3 => 3
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | 7 => 4
  | 8 => 1
  | 9 => 0

/-- Reversed `W₃`-gradient vector `revG g q = g (Fin.rev q)`. -/
def revG (g : Fin 4 → K) : Fin 4 → K := fun q ↦ g (Fin.rev q)

theorem revW23_involutive : Function.Involutive revW23 := fun k ↦ by revert k; decide
theorem revEdge_involutive : Function.Involutive revEdge := fun k ↦ by revert k; decide
theorem revW23_injective : Function.Injective revW23 := revW23_involutive.injective
theorem revEdge_injective : Function.Injective revEdge := revEdge_involutive.injective

omit [Field K] in
theorem revG_involutive (g : Fin 4 → K) : revG (revG g) = g := by
  funext q; simp [revG]

/-- Exact `revDir` equivariance of `A10Mat` across all 5 faces and arbitrary `g : Fin 4 → K`. -/
theorem A10Mat_revDir (g : Fin 4 → K) (i : Fin 5) (x : Fin 10 → K) :
    A10Mat (revG g) (Fin.rev i) (x ∘ revEdge) = A10Mat g i x ∘ revW23 := by
  funext k
  fin_cases i <;> fin_cases k <;> simp [A10Mat, revG, revW23, revEdge] <;> ring

/-- Polynomial form of `A10Mat_revDir`: `aeval (A10Poly (revG g) (Fin.rev i)) (rename revW23 P) =
rename revEdge (aeval (A10Poly g i) P)`. -/
theorem aeval_A10Poly_rename_revW23 [Infinite K] (g : Fin 4 → K) (i : Fin 5)
    (P : MvPolynomial (Fin 10) K) :
    aeval (A10Poly (revG g) (Fin.rev i)) (MvPolynomial.rename revW23 P) =
      MvPolynomial.rename revEdge (aeval (A10Poly g i) P) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_aeval_A10Poly, eval_rename, eval_rename, eval_aeval_A10Poly]
  have h1 : A10Mat (revG g) (Fin.rev i) x ∘ revW23 = A10Mat g i (x ∘ revEdge) := by
    have h := A10Mat_revDir g i (x ∘ revEdge)
    have hcomp : (x ∘ revEdge) ∘ revEdge = x := by
      funext k; simp [revEdge_involutive k]
    rw [hcomp] at h
    funext k
    have hk := congrFun h (revW23 k)
    simpa [Function.comp_apply, revW23_involutive k] using hk
  rw [h1]

/-- Universal `[all5]` invariance of `P1Poly g` for **arbitrary `g : Fin 4 → K`**. -/
theorem aeval_A10Poly_P1Poly [Infinite K] (g : Fin 4 → K) (i : Fin 5) :
    aeval (A10Poly g i) (P1Poly g) = aeval (A10Poly g 0) (P1Poly g) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_aeval_A10Poly, eval_aeval_A10Poly]
  have hev (w : Fin 10 → K) : eval w (P1Poly g) = ∑ k : Fin 10, uCov10 g k * w k := by
    simp [P1Poly]
  rw [hev, hev, uCov10_dot_A10Mat, uCov10_dot_A10Mat]

theorem rename_revW23_P1Poly (g : Fin 4 → K) :
    MvPolynomial.rename revW23 (P1Poly g) = P1Poly (revG g) := by
  unfold P1Poly
  rw [map_sum]
  refine (Finset.sum_equiv revW23_involutive.toPerm (fun _ ↦ by simp) fun k _ ↦ ?_)
  simp only [Function.Involutive.coe_toPerm, map_mul, rename_C, rename_X]
  congr 1
  fin_cases k <;> simp [uCov10, revW23, revG] <;> ring

/-- Quadratic `{A_1, A_2, A_3, A_4}`-invariant on `Fin 10` for `{1, 2, 3}` at
`g = (0, g1, ε * g1, g1)` with `ε ∈ {1, -1}` (`ε = 1`: equal, `ε = -1`: alternating). -/
def E2PolyN0 (g1 ε : K) : MvPolynomial (Fin 10) K :=
  X 3 * X 9 + C ε * X 4 * X 8 + X 5 * X 7 -
    C ((1 + ε) * g1) * (X 3 * X 4 + X 3 * X 5 + X 4 * X 5)

/-- Exact `revDir` dual of `E2PolyN0`: quadratic `[all5]`-invariant on `{0, 1, 2}` at
`g = (g0, ε * g0, g0, 0)` with `ε ∈ {1, -1}`. -/
def E2PolyN3 (g0 ε : K) : MvPolynomial (Fin 10) K :=
  MvPolynomial.rename revW23 (E2PolyN0 g0 ε)

theorem rename_revW23_E2PolyN0 (g1 ε : K) :
    MvPolynomial.rename revW23 (E2PolyN0 g1 ε) = E2PolyN3 g1 ε := rfl

theorem rename_revW23_E2PolyN3 (g0 ε : K) :
    MvPolynomial.rename revW23 (E2PolyN3 g0 ε) = E2PolyN0 g0 ε := by
  unfold E2PolyN3
  rw [rename_rename]
  have hid : revW23 ∘ revW23 = id := funext revW23_involutive
  simp [hid]

theorem rename_revW23_P2Poly (g₀ : K) :
    MvPolynomial.rename revW23 (P2Poly g₀) = P2Poly g₀ := by
  unfold P2Poly
  simp only [map_sub, map_add, map_mul, rename_C, rename_X, revW23]
  ring

theorem rename_revW23_P2AltPoly (g₀ : K) :
    MvPolynomial.rename revW23 (P2AltPoly g₀) = P2AltPoly (-g₀) := by
  unfold P2AltPoly
  simp only [map_add, map_sub, map_mul, map_neg, rename_C, rename_X, revW23]
  have hsq : (-g₀) ^ 2 = g₀ ^ 2 := by ring
  rw [hsq]
  ring

theorem eval_E2PolyN0 (g1 ε : K) (w : Fin 10 → K) :
    eval w (E2PolyN0 g1 ε) =
      w 3 * w 9 + ε * w 4 * w 8 + w 5 * w 7 -
        (1 + ε) * g1 * (w 3 * w 4 + w 3 * w 5 + w 4 * w 5) := by
  simp only [E2PolyN0, map_sub, map_add, map_mul, eval_C, eval_X]

theorem eval_E2PolyN0_A10Mat {g : Fin 4 → K} {g1 ε : K}
    (hg0 : g 0 = 0) (hg1 : g 1 = g1) (hg2 : g 2 = ε * g1) (hg3 : g 3 = g1)
    (hε : ε = 1 ∨ ε = -1) (i : Fin 5) (x : Fin 10 → K) :
    eval (A10Mat g i x) (E2PolyN0 g1 ε) = g1 * (x 4 * x 9 + ε * x 5 * x 8 + x 6 * x 7) := by
  rw [eval_E2PolyN0]
  rcases hε with rfl | rfl <;>
    fin_cases i <;> simp [A10Mat, hg0, hg1, hg2, hg3] <;> ring

theorem eval_P1Poly_eq (g : Fin 4 → K) (w : Fin 10 → K) :
    eval w (P1Poly g) =
      -(g 0 * g 1) * w 0 - (g 0 * g 2) * w 1 - (g 0 * g 3) * w 2 -
      (g 1 * g 2) * w 3 - (g 1 * g 3) * w 4 - (g 2 * g 3) * w 5 +
      g 0 * w 6 + g 1 * w 7 + g 2 * w 8 + g 3 * w 9 := by
  simp [P1Poly, Fin.sum_univ_succ, uCov10]; ring

/-! ### Section 2: General Face Invertibility, Star Derivatives & Surviving Edges -/

/-- Exact invertibility condition for `A10Mat g i` on face `i : Fin 5`. -/
def A10FaceInv (g : Fin 4 → K) : Fin 5 → Prop
  | 0 => g 0 ≠ 0
  | 1 => g 0 ≠ 0 ∧ g 1 ≠ 0
  | 2 => g 1 ≠ 0 ∧ g 2 ≠ 0
  | 3 => g 2 ≠ 0 ∧ g 3 ≠ 0
  | 4 => g 3 ≠ 0

theorem A10Mat_A10MatInv_of_face {g : Fin 4 → K} {i : Fin 5} (hi : A10FaceInv g i)
    (w : Fin 10 → K) : A10Mat g i (A10MatInv g i w) = w := by
  fin_cases i
  · have h0 : g 0 ≠ 0 := hi
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv] <;> (try field_simp [h0]) <;> ring
  · obtain ⟨h0, h1⟩ := hi
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv] <;> (try field_simp [h0, h1]) <;> ring
  · obtain ⟨h1, h2⟩ := hi
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv] <;> (try field_simp [h1, h2]) <;> ring
  · obtain ⟨h2, h3⟩ := hi
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv] <;> (try field_simp [h2, h3]) <;> ring
  · have h3 : g 3 ≠ 0 := hi
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv] <;> (try field_simp [h3]) <;> ring

theorem A10MatInv_A10Mat_of_face {g : Fin 4 → K} {i : Fin 5} (hi : A10FaceInv g i)
    (x : Fin 10 → K) : A10MatInv g i (A10Mat g i x) = x := by
  fin_cases i
  · have h0 : g 0 ≠ 0 := hi
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv] <;> (try field_simp [h0]) <;> ring
  · obtain ⟨h0, h1⟩ := hi
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv] <;> (try field_simp [h0, h1]) <;> ring
  · obtain ⟨h1, h2⟩ := hi
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv] <;> (try field_simp [h1, h2]) <;> ring
  · obtain ⟨h2, h3⟩ := hi
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv] <;> (try field_simp [h2, h3]) <;> ring
  · have h3 : g 3 ≠ 0 := hi
    funext k; fin_cases k <;> simp [A10Mat, A10MatInv] <;> (try field_simp [h3]) <;> ring

theorem aeval_A10InvPoly_A10Poly_of_face [Infinite K] {g : Fin 4 → K} {i : Fin 5}
    (hi : A10FaceInv g i) (P : MvPolynomial (Fin 10) K) :
    aeval (A10InvPoly g i) (aeval (A10Poly g i) P) = P := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_aeval_A10InvPoly, eval_aeval_A10Poly, A10Mat_A10MatInv_of_face hi]

theorem aeval_A10Poly_A10InvPoly_of_face [Infinite K] {g : Fin 4 → K} {i : Fin 5}
    (hi : A10FaceInv g i) (Q : MvPolynomial (Fin 10) K) :
    aeval (A10Poly g i) (aeval (A10InvPoly g i) Q) = Q := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_aeval_A10Poly, eval_aeval_A10InvPoly, A10MatInv_A10Mat_of_face hi]

theorem aeval_T10Poly_eq_of_face [Infinite K] (g : Fin 4 → K) (i j : Fin 5)
    (P : MvPolynomial (Fin 10) K) :
    aeval (T10Poly g i j) P = aeval (A10InvPoly g j) (aeval (A10Poly g i) P) := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_aeval_T10Poly, eval_aeval_A10InvPoly, eval_aeval_A10Poly]; rfl

/-- The lower endpoint `u < v` of edge `a : Fin 10` in `K₅`. -/
def edgeU : Fin 10 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
  | 4 => 1 | 5 => 1 | 6 => 1
  | 7 => 2 | 8 => 2
  | 9 => 3

/-- `v - 1` for the upper endpoint `v` (`u < v`) of edge `a : Fin 10` in `K₅`. -/
def edgeVPred : Fin 10 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 4 => 1 | 5 => 2 | 6 => 3
  | 7 => 2 | 8 => 3
  | 9 => 3

/-- **Universal Lower-Endpoint Star Derivative:** on face `(edgeU a).castSucc`, edge variable
`X a` enters `A10Poly g` ONLY through coordinate `w_{6 + edgeVPred a}` with coefficient `g (edgeU a)`!
Holds for **ARBITRARY `g : Fin 4 → K`** (zero nonvanishing hypotheses!). -/
theorem pderiv_aeval_A10Poly_edgeU (g : Fin 4 → K) (a : Fin 10) (F : MvPolynomial (Fin 10) K) :
    pderiv a (aeval (A10Poly g (edgeU a).castSucc) F) =
      C (g (edgeU a)) * aeval (A10Poly g (edgeU a).castSucc)
        (pderiv ⟨(edgeVPred a).1 + 6, by omega⟩ F) := by
  rw [A10Poly, pderiv_aeval_linPoly10, Finset.sum_eq_single ⟨(edgeVPred a).1 + 6, by omega⟩]
  · congr 2; fin_cases a <;> simp [edgeU, edgeVPred, A10Mat, e10]
  · intro b _ hb
    have h0 : A10Mat g (edgeU a).castSucc (e10 a) b = 0 := by
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl hb
        | simp [edgeU, A10Mat, e10]
    rw [h0, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Universal Upper-Endpoint Star Derivative:** on face `(edgeVPred a).succ`, edge variable
`X a` enters `A10Poly g` ONLY through coordinate `w_{6 + edgeU a}` with coefficient `g (edgeVPred a)`!
Holds for **ARBITRARY `g : Fin 4 → K`** (zero nonvanishing hypotheses!). -/
theorem pderiv_aeval_A10Poly_edgeV (g : Fin 4 → K) (a : Fin 10) (F : MvPolynomial (Fin 10) K) :
    pderiv a (aeval (A10Poly g (edgeVPred a).succ) F) =
      C (g (edgeVPred a)) * aeval (A10Poly g (edgeVPred a).succ)
        (pderiv ⟨(edgeU a).1 + 6, by omega⟩ F) := by
  rw [A10Poly, pderiv_aeval_linPoly10, Finset.sum_eq_single ⟨(edgeU a).1 + 6, by omega⟩]
  · congr 2; fin_cases a <;> simp [edgeU, edgeVPred, A10Mat, e10]
  · intro b _ hb
    have h0 : A10Mat g (edgeVPred a).succ (e10 a) b = 0 := by
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl hb
        | simp [edgeVPred, A10Mat, e10]
    rw [h0, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem e10_apply_ae (k j : Fin 10) : e10 (K := K) k j = if j = k then 1 else 0 := by
  fin_cases k <;> fin_cases j <;> simp [e10]

private theorem degreeOf_le_one_of_pderiv_pderiv_zero [CharZero K] {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {a : σ} (h0 : pderiv a (pderiv a F) = 0) :
    F.degreeOf a ≤ 1 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  by_contra hgt
  have hge2 : 2 ≤ s a := by omega
  let t : σ →₀ ℕ := s - Finsupp.single a 2
  have ht_add : t + Finsupp.single a 1 + Finsupp.single a 1 = s := by
    ext v
    by_cases hv : v = a
    · subst hv; simp [t]; omega
    · simp [t, hv]
  have hcf := congrArg (fun p : MvPolynomial σ K ↦ p.coeff t) h0
  rw [coeff_pderiv, coeff_pderiv, ht_add] at hcf
  change F.coeff s * (((t + Finsupp.single a 1 : σ →₀ ℕ) a : K) + 1) * ((t a : K) + 1) = 0 at hcf
  have ht_val : (t + Finsupp.single a 1 : σ →₀ ℕ) a + 1 = s a := by simp [t]; omega
  have ht_val2 : t a + 1 = s a - 1 := by simp [t]; omega
  have hc1 : (((t + Finsupp.single a 1 : σ →₀ ℕ) a : K) + 1) = (s a : K) := by
    rw [← ht_val, Nat.cast_add, Nat.cast_one]
  have hc2 : ((t a : K) + 1) = ((s a - 1 : ℕ) : K) := by
    rw [← ht_val2, Nat.cast_add, Nat.cast_one]
  rw [hc1, hc2] at hcf
  have h1 : (s a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((s a - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcs : F.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  exact mul_ne_zero (mul_ne_zero hcs h1) h2 hcf

private theorem degreeOf_eq_zero_of_pderiv_eq_zero [CharZero K] {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {a : σ} (h0 : pderiv a F = 0) :
    F.degreeOf a = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  by_contra hgt
  have hge1 : 1 ≤ s a := by omega
  let t : σ →₀ ℕ := s - Finsupp.single a 1
  have ht_add : t + Finsupp.single a 1 = s := by
    ext v
    by_cases hv : v = a
    · subst hv; simp [t]; omega
    · simp [t, hv]
  have hcf := congrArg (fun p : MvPolynomial σ K ↦ p.coeff t) h0
  rw [coeff_pderiv, ht_add] at hcf
  change F.coeff s * ((t a : K) + 1) = 0 at hcf
  have ht_val : t a + 1 = s a := by simp [t]; omega
  rw [← Nat.cast_one, ← Nat.cast_add, ht_val] at hcf
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hs) (Nat.cast_ne_zero.mpr (by omega)) hcf

/-- **Universal Multiaffinity of `Q`:** for ANY `g : Fin 4 → K`, if `P` is multiaffine and
`∀ i, aeval (A10Poly g i) P = C (c i) * Q` (`c i ≠ 0`), then `Q` is **unconditionally multiaffine**! -/
theorem Q_isMultiAffine_of_all5 [CharZero K] {g : Fin 4 → K}
    {P Q : MvPolynomial (Fin 10) K} (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q) :
    ∀ a : Fin 10, Q.degreeOf a ≤ 1 := by
  intro a
  refine degreeOf_le_one_of_pderiv_pderiv_zero ?_
  have hQi : Q = C (c (edgeU a).castSucc)⁻¹ * aeval (A10Poly g (edgeU a).castSucc) P := by
    rw [hsemi (edgeU a).castSucc, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (hc _), map_one, one_mul]
  rw [hQi, pderiv_C_mul, pderiv_aeval_A10Poly_edgeU, ← mul_assoc, ← map_mul,
    pderiv_C_mul, pderiv_aeval_A10Poly_edgeU,
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA _), map_zero, mul_zero, mul_zero]

/-- **Universal Surviving-Edge Theorem:** for ANY `g : Fin 4 → K`, if `∀ i, aeval (A10Poly g i) P
= C (c i) * Q` (`c i ≠ 0`), then every edge `a : Fin 10` with `g (edgeU a) = 0 ∨ g (edgeVPred a) = 0`
has **`Q.degreeOf a = 0`**! -/
theorem Q_degreeOf_zero_of_g_zero [CharZero K] {g : Fin 4 → K}
    {P Q : MvPolynomial (Fin 10) K} {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q)
    {a : Fin 10} (h0 : g (edgeU a) = 0 ∨ g (edgeVPred a) = 0) :
    Q.degreeOf a = 0 := by
  refine degreeOf_eq_zero_of_pderiv_eq_zero ?_
  rcases h0 with hu | hv
  · have hQi : Q = C (c (edgeU a).castSucc)⁻¹ * aeval (A10Poly g (edgeU a).castSucc) P := by
      rw [hsemi (edgeU a).castSucc, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (hc _), map_one, one_mul]
    rw [hQi, pderiv_C_mul, pderiv_aeval_A10Poly_edgeU, hu, map_zero, zero_mul, mul_zero]
  · have hQi : Q = C (c (edgeVPred a).succ)⁻¹ * aeval (A10Poly g (edgeVPred a).succ) P := by
      rw [hsemi (edgeVPred a).succ, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (hc _), map_one, one_mul]
    rw [hQi, pderiv_C_mul, pderiv_aeval_A10Poly_edgeV, hv, map_zero, zero_mul, mul_zero]

/-! ### Common Polynomial Helpers (Homogeneity, Monomial Extraction, Cancellation) -/

private theorem isHomog_sum_eq_ae {σ : Type*} {F : MvPolynomial σ K} {d : ℕ}
    (h : F.IsHomogeneous d) {s : σ →₀ ℕ} (hs : F.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h hs

private theorem isHomogeneous_aeval_A10Poly_ae {g : Fin 4 → K} (i : Fin 5)
    {P : MvPolynomial (Fin 10) K} {d : ℕ} (hP : P.IsHomogeneous d) :
    (aeval (A10Poly g i) P).IsHomogeneous d := by
  have hlin (k : Fin 10) : (A10Poly g i k).IsHomogeneous 1 := by
    unfold A10Poly linPoly10
    refine IsHomogeneous.sum Finset.univ _ _ fun j _ ↦ ?_
    simpa using (isHomogeneous_C (σ := Fin 10) (A10Mat g i (e10 j) k)).mul (isHomogeneous_X K j)
  conv_lhs => rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum P.support _ _ fun s hs ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  have hsum : s.sum (fun _ e ↦ e) = d := isHomog_sum_eq_ae hP (mem_support_iff.mp hs)
  have hprod : (s.prod fun k e ↦ A10Poly g i k ^ e).IsHomogeneous d := by
    rw [← hsum, Finsupp.prod, Finsupp.sum]
    have hgen : ∀ t : Finset (Fin 10),
        (∏ k ∈ t, A10Poly g i k ^ s k).IsHomogeneous (∑ k ∈ t, s k) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using isHomogeneous_one (Fin 10) K
      | cons a t ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        exact (by simpa using (hlin a).pow (s a) : (A10Poly g i a ^ s a).IsHomogeneous (s a)).mul ih
    exact hgen s.support
  simpa using (isHomogeneous_C (σ := Fin 10) (P.coeff s)).mul hprod

private theorem isHomogeneous_Q_of_all5 {g : Fin 4 → K} {P Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hPhom : P.IsHomogeneous d) {c : Fin 5 → K} (hc0 : c 0 ≠ 0)
    (hsemi0 : aeval (A10Poly g 0) P = C (c 0) * Q) :
    Q.IsHomogeneous d := by
  have hQ : Q = C (c 0)⁻¹ * aeval (A10Poly g 0) P := by
    rw [hsemi0, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  rw [hQ]
  simpa using (isHomogeneous_C (σ := Fin 10) (c 0)⁻¹).mul (isHomogeneous_aeval_A10Poly_ae 0 hPhom)

private theorem isHomogeneous_zero_eq_C_ae {σ : Type*} {F : MvPolynomial σ K}
    (hF : F.IsHomogeneous 0) : F = C (F.coeff 0) := by
  classical
  ext s
  rw [coeff_C]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs)]
    by_contra hne
    have h0 := isHomog_sum_eq_ae hF hne
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hs
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    have hle : s k ≤ ∑ j ∈ s.support, s j :=
      Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk
    rw [Finsupp.sum] at h0; omega

private theorem degreeOf_le_card_of_multiaffine_supp {Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hQne : Q ≠ 0) (hQhom : Q.IsHomogeneous d) (hQMA : ∀ a : Fin 10, Q.degreeOf a ≤ 1)
    (S : Finset (Fin 10)) (hS : ∀ a : Fin 10, a ∉ S → Q.degreeOf a = 0) :
    d ≤ S.card := by
  obtain ⟨s, hs⟩ : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQne
  have hsum := isHomog_sum_eq_ae hQhom (MvPolynomial.mem_support_iff.mp hs)
  have hsub : s.support ⊆ S := fun a ha ↦ by
    by_contra hnot
    have hle := monomial_le_degreeOf a hs
    rw [hS a hnot] at hle
    exact (Finsupp.mem_support_iff.mp ha) (by omega)
  have hle1 : ∀ a ∈ s.support, s a ≤ 1 := fun a _ ↦
    (monomial_le_degreeOf a hs).trans (hQMA a)
  calc d = ∑ a ∈ s.support, s a := hsum.symm
    _ ≤ ∑ _a ∈ s.support, 1 := Finset.sum_le_sum hle1
    _ = s.support.card := by simp
    _ ≤ S.card := Finset.card_le_card hsub

/-- Expand a multiaffine homogeneous polynomial `Q` supported on a 1-element set `{e1}`
in degrees `d = 0, 1`. -/
private theorem eq_deg1_of_supp1 {Q : MvPolynomial (Fin 10) K}
    (hQhom : Q.IsHomogeneous 1) (hQMA : ∀ a : Fin 10, Q.degreeOf a ≤ 1)
    (e1 : Fin 10) (hS : ∀ a : Fin 10, a ≠ e1 → Q.degreeOf a = 0) :
    ∃ α : K, Q = C α * X e1 := by
  refine ⟨Q.coeff (Finsupp.single e1 1), ?_⟩
  ext s
  rw [coeff_C_mul, coeff_X]
  by_cases hs : s = Finsupp.single e1 1
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs), mul_zero]
    by_contra hne
    have hsum := isHomog_sum_eq_ae hQhom hne
    have hsub : s.support ⊆ {e1} := fun a ha ↦ by
      rw [Finset.mem_singleton]
      by_contra hne'
      have hle := monomial_le_degreeOf a (MvPolynomial.mem_support_iff.mpr hne)
      rw [hS a hne'] at hle
      exact (Finsupp.mem_support_iff.mp ha) (by omega)
    have he1 : s e1 = 1 := by
      have h1 : s e1 ≤ 1 := (monomial_le_degreeOf e1 (MvPolynomial.mem_support_iff.mpr hne)).trans (hQMA e1)
      have h2 : ∑ a ∈ s.support, s a = s e1 := by
        rw [Finset.sum_subset hsub (fun a _ ha ↦ Finsupp.notMem_support_iff.mp ha), Finset.sum_singleton]
      rw [Finsupp.sum, h2] at hsum; omega
    apply hs; ext a
    by_cases ha : a = e1
    · subst ha; simp [he1]
    · simp only [Finsupp.single_eq_of_ne ha]
      have hle := monomial_le_degreeOf a (MvPolynomial.mem_support_iff.mpr hne)
      rw [hS a ha] at hle; omega

/-- Expand a multiaffine homogeneous polynomial `Q` supported on a 3-element set `{e1, e2, e3}`
in degree `d = 1`, `d = 2`, or `d = 3`. -/
private theorem eq_deg1_of_supp3 {Q : MvPolynomial (Fin 10) K}
    (hQhom : Q.IsHomogeneous 1)
    {e1 e2 e3 : Fin 10} (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hS : ∀ a : Fin 10, a ≠ e1 → a ≠ e2 → a ≠ e3 → Q.degreeOf a = 0) :
    ∃ a b c : K, Q = C a * X e1 + C b * X e2 + C c * X e3 := by
  refine ⟨Q.coeff (Finsupp.single e1 1), Q.coeff (Finsupp.single e2 1),
    Q.coeff (Finsupp.single e3 1), ?_⟩
  ext s
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp only [coeff_C_mul, coeff_X]
  by_cases hs1 : s = Finsupp.single e1 1
  · subst hs1
    simp [Finsupp.single_eq_single_iff, h12.symm, h13.symm]
  · by_cases hs2 : s = Finsupp.single e2 1
    · subst hs2
      simp [Finsupp.single_eq_single_iff, h12, h23.symm]
    · by_cases hs3 : s = Finsupp.single e3 1
      · subst hs3
        simp [Finsupp.single_eq_single_iff, h13, h23]
      · simp only [ite_eq_right (Ne.symm hs1), ite_eq_right (Ne.symm hs2),
          ite_eq_right (Ne.symm hs3), mul_zero, add_zero]
        by_contra hne
        have hsum := isHomog_sum_eq_ae hQhom hne
        have hout (a : Fin 10) (h1 : a ≠ e1) (h2 : a ≠ e2) (h3 : a ≠ e3) : s a = 0 := by
          have := monomial_le_degreeOf a (MvPolynomial.mem_support_iff.mpr hne)
          rw [hS a h1 h2 h3] at this; omega
        have hsub : s.support ⊆ ({e1, e2, e3} : Finset (Fin 10)) := fun a ha ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot; push Not at hnot
          exact (Finsupp.mem_support_iff.mp ha) (hout a hnot.1 hnot.2.1 hnot.2.2)
        have htot : s e1 + s e2 + s e3 = 1 := by
          rw [Finsupp.sum] at hsum
          rw [Finset.sum_subset hsub (fun a _ ha ↦ Finsupp.notMem_support_iff.mp ha)] at hsum
          simp only [Finset.sum_insert (show e1 ∉ ({e2, e3} : Finset (Fin 10)) by simp [h12, h13]),
            Finset.sum_insert (show e2 ∉ ({e3} : Finset (Fin 10)) by simp [h23]),
            Finset.sum_singleton] at hsum
          omega
        rcases (show (s e1 = 1 ∧ s e2 = 0 ∧ s e3 = 0) ∨ (s e1 = 0 ∧ s e2 = 1 ∧ s e3 = 0) ∨
            (s e1 = 0 ∧ s e2 = 0 ∧ s e3 = 1) by omega) with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
        · apply hs1; ext a; by_cases ha1 : a = e1
          · subst ha1; simp [r1]
          · by_cases ha2 : a = e2
            · subst ha2; simp [h12.symm, r2]
            · by_cases ha3 : a = e3
              · subst ha3; simp [h13.symm, r3]
              · simp [ha1, hout a ha1 ha2 ha3]
        · apply hs2; ext a; by_cases ha1 : a = e1
          · subst ha1; simp [h12, r1]
          · by_cases ha2 : a = e2
            · subst ha2; simp [r2]
            · by_cases ha3 : a = e3
              · subst ha3; simp [h23.symm, r3]
              · simp [ha2, hout a ha1 ha2 ha3]
        · apply hs3; ext a; by_cases ha1 : a = e1
          · subst ha1; simp [h13, r1]
          · by_cases ha2 : a = e2
            · subst ha2; simp [h23, r2]
            · by_cases ha3 : a = e3
              · subst ha3; simp [r3]
              · simp [ha3, hout a ha1 ha2 ha3]

private theorem eq_deg2_of_supp3 {Q : MvPolynomial (Fin 10) K}
    (hQhom : Q.IsHomogeneous 2) (hQMA : ∀ a : Fin 10, Q.degreeOf a ≤ 1)
    {e1 e2 e3 : Fin 10} (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hS : ∀ a : Fin 10, a ≠ e1 → a ≠ e2 → a ≠ e3 → Q.degreeOf a = 0) :
    ∃ a b c : K, Q = C a * X e1 * X e2 + C b * X e1 * X e3 + C c * X e2 * X e3 := by
  let m12 : Fin 10 →₀ ℕ := Finsupp.single e1 1 + Finsupp.single e2 1
  let m13 : Fin 10 →₀ ℕ := Finsupp.single e1 1 + Finsupp.single e3 1
  let m23 : Fin 10 →₀ ℕ := Finsupp.single e2 1 + Finsupp.single e3 1
  have hm_eq (u v : Fin 10) (α : K) : C α * X u * X v = monomial (Finsupp.single u 1 + Finsupp.single v 1) α := by
    simp only [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, zero_add]
  refine ⟨Q.coeff m12, Q.coeff m13, Q.coeff m23, ?_⟩
  rw [hm_eq e1 e2, hm_eq e1 e3, hm_eq e2 e3]
  change Q = monomial m12 (Q.coeff m12) + monomial m13 (Q.coeff m13) + monomial m23 (Q.coeff m23)
  ext s
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp only [coeff_monomial]
  have n12_13 : m12 ≠ m13 := fun h ↦ by
    have := congrArg (fun f : Fin 10 →₀ ℕ ↦ f e2) h; simp [m12, m13, h12.symm, h23] at this
  have n12_23 : m12 ≠ m23 := fun h ↦ by
    have := congrArg (fun f : Fin 10 →₀ ℕ ↦ f e1) h; simp [m12, m23, h12, h13] at this
  have n13_23 : m13 ≠ m23 := fun h ↦ by
    have := congrArg (fun f : Fin 10 →₀ ℕ ↦ f e1) h; simp [m13, m23, h12, h13] at this
  by_cases hs1 : s = m12
  · subst hs1; simp [n12_13.symm, n12_23.symm]
  · by_cases hs2 : s = m13
    · subst hs2; simp [n12_13, n13_23.symm]
    · by_cases hs3 : s = m23
      · subst hs3; simp [n12_23, n13_23]
      · simp only [ite_eq_right (Ne.symm hs1), ite_eq_right (Ne.symm hs2),
          ite_eq_right (Ne.symm hs3), add_zero]
        by_contra hne
        have hsum := isHomog_sum_eq_ae hQhom hne
        have hle1 (a : Fin 10) : s a ≤ 1 :=
          (monomial_le_degreeOf a (MvPolynomial.mem_support_iff.mpr hne)).trans (hQMA a)
        have hout (a : Fin 10) (h1 : a ≠ e1) (h2 : a ≠ e2) (h3 : a ≠ e3) : s a = 0 := by
          have := monomial_le_degreeOf a (MvPolynomial.mem_support_iff.mpr hne)
          rw [hS a h1 h2 h3] at this; omega
        have hsub : s.support ⊆ ({e1, e2, e3} : Finset (Fin 10)) := fun a ha ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot; push Not at hnot
          exact (Finsupp.mem_support_iff.mp ha) (hout a hnot.1 hnot.2.1 hnot.2.2)
        have htot : s e1 + s e2 + s e3 = 2 := by
          rw [Finsupp.sum] at hsum
          rw [Finset.sum_subset hsub (fun a _ ha ↦ Finsupp.notMem_support_iff.mp ha)] at hsum
          simp only [Finset.sum_insert (show e1 ∉ ({e2, e3} : Finset (Fin 10)) by simp [h12, h13]),
            Finset.sum_insert (show e2 ∉ ({e3} : Finset (Fin 10)) by simp [h23]),
            Finset.sum_singleton] at hsum
          omega
        have := hle1 e1; have := hle1 e2; have := hle1 e3
        rcases (show (s e1 = 1 ∧ s e2 = 1 ∧ s e3 = 0) ∨ (s e1 = 1 ∧ s e2 = 0 ∧ s e3 = 1) ∨
            (s e1 = 0 ∧ s e2 = 1 ∧ s e3 = 1) by omega) with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
        · apply hs1; ext a; by_cases ha1 : a = e1
          · subst ha1; simp [m12, h12, r1]
          · by_cases ha2 : a = e2
            · subst ha2; simp [m12, h12.symm, r2]
            · by_cases ha3 : a = e3
              · subst ha3; simp [m12, h13.symm, h23.symm, r3]
              · simp [m12, ha1, ha2, hout a ha1 ha2 ha3]
        · apply hs2; ext a; by_cases ha1 : a = e1
          · subst ha1; simp [m13, h13, r1]
          · by_cases ha2 : a = e2
            · subst ha2; simp [m13, h12.symm, h23, r2]
            · by_cases ha3 : a = e3
              · subst ha3; simp [m13, h13.symm, r3]
              · simp [m13, ha1, ha3, hout a ha1 ha2 ha3]
        · apply hs3; ext a; by_cases ha1 : a = e1
          · subst ha1; simp [m23, h12, h13, r1]
          · by_cases ha2 : a = e2
            · subst ha2; simp [m23, h23, r2]
            · by_cases ha3 : a = e3
              · subst ha3; simp [m23, h23.symm, r3]
              · simp [m23, ha2, ha3, hout a ha1 ha2 ha3]

private theorem eq_deg3_of_supp3 {Q : MvPolynomial (Fin 10) K}
    (hQhom : Q.IsHomogeneous 3) (hQMA : ∀ a : Fin 10, Q.degreeOf a ≤ 1)
    {e1 e2 e3 : Fin 10} (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hS : ∀ a : Fin 10, a ≠ e1 → a ≠ e2 → a ≠ e3 → Q.degreeOf a = 0) :
    ∃ α : K, Q = C α * X e1 * X e2 * X e3 := by
  let m123 : Fin 10 →₀ ℕ := Finsupp.single e1 1 + Finsupp.single e2 1 + Finsupp.single e3 1
  have hm_eq (α : K) : C α * X e1 * X e2 * X e3 = monomial m123 α := by
    simp only [m123, MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, zero_add]
  refine ⟨Q.coeff m123, ?_⟩
  rw [hm_eq]; ext s; rw [coeff_monomial]
  by_cases hs : s = m123
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs)]
    by_contra hne
    have hsum := isHomog_sum_eq_ae hQhom hne
    have hle1 (a : Fin 10) : s a ≤ 1 :=
      (monomial_le_degreeOf a (MvPolynomial.mem_support_iff.mpr hne)).trans (hQMA a)
    have hout (a : Fin 10) (h1 : a ≠ e1) (h2 : a ≠ e2) (h3 : a ≠ e3) : s a = 0 := by
      have := monomial_le_degreeOf a (MvPolynomial.mem_support_iff.mpr hne)
      rw [hS a h1 h2 h3] at this; omega
    have hsub : s.support ⊆ ({e1, e2, e3} : Finset (Fin 10)) := fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      exact (Finsupp.mem_support_iff.mp ha) (hout a hnot.1 hnot.2.1 hnot.2.2)
    have htot : s e1 + s e2 + s e3 = 3 := by
      rw [Finsupp.sum] at hsum
      rw [Finset.sum_subset hsub (fun a _ ha ↦ Finsupp.notMem_support_iff.mp ha)] at hsum
      simp only [Finset.sum_insert (show e1 ∉ ({e2, e3} : Finset (Fin 10)) by simp [h12, h13]),
        Finset.sum_insert (show e2 ∉ ({e3} : Finset (Fin 10)) by simp [h23]),
        Finset.sum_singleton] at hsum
      omega
    have := hle1 e1; have := hle1 e2; have := hle1 e3
    apply hs; ext a
    by_cases ha1 : a = e1
    · subst ha1; simp [m123, h12, h13]; omega
    · by_cases ha2 : a = e2
      · subst ha2; simp [m123, h12.symm, h23]; omega
      · by_cases ha3 : a = e3
        · subst ha3; simp [m123, h13.symm, h23.symm]; omega
        · simp [m123, ha1, ha2, ha3, hout a ha1 ha2 ha3]

/-! ### Section 3: Complete `{1, 2, 3}` Classification (`faces_1234` & `[all5]`, via `K₄` Matching Pigeonhole) -/

/-- When `i` AND `j` are both invertible (`A10FaceInv`), pull back the `T10` Hessian directly to `P`! -/
private theorem hessian_T10_pullback [CharZero K] {g : Fin 4 → K}
    {i j : Fin 5} (hi : A10FaceInv g i) (hj : A10FaceInv g j)
    {P : MvPolynomial (Fin 10) K}
    (hTMA : ∀ k : Fin 10, (aeval (T10Poly g i j) P).degreeOf k ≤ 1)
    (k : Fin 10) :
    ∑ a : Fin 10, ∑ b : Fin 10,
      C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv a (pderiv b P) = 0 := by
  have h2 : pderiv k (pderiv k (aeval (T10Poly g i j) P)) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hTMA k)
  rw [T10Poly, pderiv_aeval_linPoly10, map_sum] at h2
  have hterm (a : Fin 10) :
      pderiv k (C (T10 g i j (e10 k) a) * aeval (linPoly10 (T10 g i j)) (pderiv a P)) =
      ∑ b : Fin 10, C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) *
        aeval (T10Poly g i j) (pderiv b (pderiv a P)) := by
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_aeval_linPoly10, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [T10Poly, map_mul]; ring
  simp_rw [hterm] at h2
  have hTinv (F : MvPolynomial (Fin 10) K) :
      aeval (T10Poly g j i) (aeval (T10Poly g i j) F) = F := by
    refine MvPolynomial.funext fun w ↦ ?_
    rw [eval_aeval_T10Poly, eval_aeval_T10Poly]
    unfold T10
    rw [A10MatInv_A10Mat_of_face hj, A10Mat_A10MatInv_of_face hi]
  have hpull := congrArg (aeval (T10Poly g j i)) h2
  rw [map_zero, map_sum] at hpull
  have hpull_eq :
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv b (pderiv a P) = 0 := by
    refine Eq.trans ?_ hpull
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul (aeval (T10Poly g j i)), aeval_C, MvPolynomial.algebraMap_eq, hTinv]
  have hpull_comm :
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv a (pderiv b P) =
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv b (pderiv a P) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [pderiv_comm_s1b a b]
  exact hpull_comm.trans hpull_eq

/-- For `{1, 2, 3}` (`g 0 = 0, g 1, g 2, g 3 ≠ 0`), `A10Mat g 1` is surjective onto the 6 variables
`{3, 4, 5, 7, 8, 9}`! So any `F` supported on `{3, 4, 5, 7, 8, 9}` with `aeval (A10Poly g 1) F = 0`
is `0`! -/
private theorem eq_zero_of_aeval_A10Poly_1_eq_zero_6var [Infinite K] {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) {F : MvPolynomial (Fin 10) K}
    (hsupp : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → F.degreeOf k = 0)
    (h0 : aeval (A10Poly g 1) F = 0) :
    F = 0 := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_zero]
  let x : Fin 10 → K := ![0, 0, 0, 0,
    (w 7 - g 2 * w 3 - g 3 * w 4) / g 1,
    (w 8 - g 2 * w 3 - g 3 * w 5) / g 1,
    (w 9 - g 2 * w 4 - g 3 * w 5) / g 1,
    w 3, w 4, w 5]
  have hev := congrArg (MvPolynomial.eval x) h0
  rw [eval_aeval_A10Poly, map_zero] at hev
  rw [← hev]
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6
  · have hle := monomial_le_degreeOf k hs
    rw [hsupp k hk] at hle
    have : s k = 0 := by omega
    rw [this, pow_zero, pow_zero]
  · have hk' : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
      fin_cases k <;> simp at hk ⊢
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · congr 1; all_goals (dsimp [A10Mat, x]; (try rw [hg0]); (try field_simp [h1]); all_goals ring)

/-- On `{1, 2, 3}`, `T_{1, j}` (`j ∈ {2, 3, 4}`) preserves the 6-variable ring `K[w3,w4,w5,w7,w8,w9]`
and is injective on it (since `A10Mat g 1` is surjective onto `{3,4,5,7,8,9}` and `A10Mat g j` is
invertible!). Thus `pderiv k (pderiv k (aeval (T10Poly g 1 j) P)) = 0` pulls back directly to `P`! -/
private theorem hessian_T10_n0_face1 [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) {j : Fin 5} (hj : A10FaceInv g j)
    {P : MvPolynomial (Fin 10) K}
    (hsupp : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → P.degreeOf k = 0)
    (hTMA : ∀ k : Fin 10, (aeval (T10Poly g 1 j) P).degreeOf k ≤ 1)
    (k : Fin 10) :
    ∑ a : Fin 10, ∑ b : Fin 10,
      C (T10 g 1 j (e10 k) a * T10 g 1 j (e10 k) b) * pderiv a (pderiv b P) = 0 := by
  have h2 : pderiv k (pderiv k (aeval (T10Poly g 1 j) P)) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hTMA k)
  rw [T10Poly, pderiv_aeval_linPoly10, map_sum] at h2
  have hterm (a : Fin 10) :
      pderiv k (C (T10 g 1 j (e10 k) a) * aeval (linPoly10 (T10 g 1 j)) (pderiv a P)) =
      ∑ b : Fin 10, C (T10 g 1 j (e10 k) a * T10 g 1 j (e10 k) b) *
        aeval (T10Poly g 1 j) (pderiv b (pderiv a P)) := by
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_aeval_linPoly10, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [T10Poly, map_mul]; ring
  simp_rw [hterm] at h2
  set F : MvPolynomial (Fin 10) K :=
    ∑ a : Fin 10, ∑ b : Fin 10,
      C (T10 g 1 j (e10 k) a * T10 g 1 j (e10 k) b) * pderiv a (pderiv b P)
  have hF_supp : ∀ m : Fin 10, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 6 → F.degreeOf m = 0 := by
    intro m hm
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sum_le m _ _).trans (Finset.sup_le fun a _ ↦
      (degreeOf_sum_le m _ _).trans (Finset.sup_le fun b _ ↦
        (degreeOf_mul_le m _ _).trans ?_))
    rw [degreeOf_C, zero_add]
    exact ((pderiv_degreeOf_le_bt a m _).trans (pderiv_degreeOf_le_bt b m P)).trans_eq (hsupp m hm)
  have hF_A1 : aeval (A10Poly g 1) F = 0 := by
    have hT : aeval (T10Poly g 1 j) F = 0 := by
      dsimp only [F]; rw [map_sum]
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, pderiv_comm_s1b a b]
    rw [aeval_T10Poly_eq_of_face] at hT
    have := congrArg (aeval (A10Poly g j)) hT
    rwa [aeval_A10Poly_A10InvPoly_of_face hj, map_zero] at this
  exact eq_zero_of_aeval_A10Poly_1_eq_zero_6var hg0 h1 hF_supp hF_A1

set_option maxHeartbeats 600000 in
/-- **Unconditional `W₃ × W₃` Hessian Vanishing on `{1, 2, 3}` (`g 0 = 0, g 1, g 2, g 3 ≠ 0`):**
for ANY multiaffine `P ∈ K[w3, w4, w5, w7, w8, w9]` with `{1, 2, 3, 4}` semi-invariance,
`pderiv 7 (pderiv 8 P) = pderiv 7 (pderiv 9 P) = pderiv 8 (pderiv 9 P) = 0` with ZERO `g`
restrictions! -/
private theorem pderiv_w3_w3_eq_zero_n0 [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K}
    (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    (hsupp : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → P.degreeOf k = 0)
    (hTMA : ∀ i : Fin 5, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 →
      ∀ j : Fin 5, j = 2 ∨ j = 3 ∨ j = 4 →
      ∀ k : Fin 10, (aeval (T10Poly g i j) P).degreeOf k ≤ 1) :
    pderiv 7 (pderiv 8 P) = 0 ∧ pderiv 7 (pderiv 9 P) = 0 ∧ pderiv 8 (pderiv 9 P) = 0 := by
  have hdiag (a : Fin 10) : pderiv a (pderiv a P) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA a)
  have hkill (a : Fin 10) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 6) : pderiv a P = 0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (hsupp a ha)
  have hkill2 (a b : Fin 10) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 6) : pderiv a (pderiv b P) = 0 := by
    rw [pderiv_comm_s1b a b, hkill a ha, map_zero]
  have hkill2' (a b : Fin 10) (hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 6) : pderiv a (pderiv b P) = 0 := by
    rw [hkill b hb, map_zero]
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hcancel {c : K} (hc : c ≠ 0) {F : MvPolynomial (Fin 10) K} (h : C c * F = 0) : F = 0 := by
    have := congrArg (fun p ↦ C c⁻¹ * p) h
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, mul_zero] at this
    exact this
  have hinv2 : A10FaceInv g 2 := ⟨h1, h2⟩
  have hinv3 : A10FaceInv g 3 := ⟨h2, h3⟩
  have hinv4 : A10FaceInv g 4 := h3
  have heq_of (i j : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4)
      (k : Fin 10) :
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv a (pderiv b P) = 0 := by
    have hj_inv : A10FaceInv g j := by rcases hj with rfl | rfl | rfl <;> assumption
    rcases hi with rfl | rfl | rfl | rfl
    · exact hessian_T10_n0_face1 hg0 h1 hj_inv hsupp (hTMA 1 (Or.inl rfl) j hj) k
    · exact hessian_T10_pullback hinv2 hj_inv (hTMA 2 (Or.inr (Or.inl rfl)) j hj) k
    · exact hessian_T10_pullback hinv3 hj_inv (hTMA 3 (Or.inr (Or.inr (Or.inl rfl))) j hj) k
    · exact hessian_T10_pullback hinv4 hj_inv (hTMA 4 (Or.inr (Or.inr (Or.inr rfl))) j hj) k
  have h3term (i j : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4)
      (k a b d : Fin 10) (cab cad cbd : K)
      (hsuppT : ∀ r : Fin 10, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 6 →
        T10 g i j (e10 k) r ≠ 0 → r = a ∨ r = b ∨ r = d)
      (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
      (h1' : T10 g i j (e10 k) a * T10 g i j (e10 k) b = cab)
      (h2' : T10 g i j (e10 k) a * T10 g i j (e10 k) d = cad)
      (h3' : T10 g i j (e10 k) b * T10 g i j (e10 k) d = cbd) :
      C cab * pderiv a (pderiv b P) + C cad * pderiv a (pderiv d P) +
        C cbd * pderiv b (pderiv d P) = 0 := by
    have hsum := heq_of i j hi hj k
    have hsub : ∀ r : Fin 10, r ∉ ({a, b, d} : Finset (Fin 10)) →
        ∀ s : Fin 10, C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) = 0 := by
      intro r hr s
      by_cases hk : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 6
      · rw [hkill2 r s hk, mul_zero]
      · push Not at hk
        have h0 : T10 g i j (e10 k) r = 0 := by
          by_contra hne
          rcases hsuppT r hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 hne with rfl | rfl | rfl <;> exact hr (by simp)
        rw [h0, zero_mul, map_zero, zero_mul]
    have hsub2 : ∀ r s : Fin 10, s ∉ ({a, b, d} : Finset (Fin 10)) →
        C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) = 0 := by
      intro r s hs
      by_cases hk : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 6
      · rw [hkill2' r s hk, mul_zero]
      · push Not at hk
        have h0 : T10 g i j (e10 k) s = 0 := by
          by_contra hne
          rcases hsuppT s hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 hne with rfl | rfl | rfl <;> exact hs (by simp)
        rw [h0, mul_zero, map_zero, zero_mul]
    have houter : ∑ r : Fin 10, ∑ s : Fin 10,
        C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) =
        ∑ r ∈ ({a, b, d} : Finset (Fin 10)), ∑ s ∈ ({a, b, d} : Finset (Fin 10)),
          C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b, d} : Finset (Fin 10)))
        (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ hsub r hr s)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (Finset.sum_subset (Finset.subset_univ _) (fun s _ hs ↦ hsub2 r s hs)).symm
    rw [houter] at hsum
    have habd : a ∉ ({b, d} : Finset (Fin 10)) := by simp [hab, had]
    have hbd' : b ∉ ({d} : Finset (Fin 10)) := by simp [hbd]
    simp only [Finset.sum_insert habd, Finset.sum_insert hbd',
      Finset.sum_singleton, hdiag, mul_zero, zero_add, add_zero] at hsum
    rw [pderiv_comm_s1b b a P, pderiv_comm_s1b d a P, pderiv_comm_s1b d b P,
      mul_comm (T10 g i j (e10 k) b) (T10 g i j (e10 k) a),
      mul_comm (T10 g i j (e10 k) d) (T10 g i j (e10 k) a),
      mul_comm (T10 g i j (e10 k) d) (T10 g i j (e10 k) b), h1', h2', h3'] at hsum
    refine hcancel htwo ?_
    rw [← hsum, map_ofNat]; ring
  have h1term (i j : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4)
      (k a b : Fin 10) (cab : K) (hcab : cab ≠ 0)
      (hsuppT : ∀ r : Fin 10, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 6 →
        T10 g i j (e10 k) r ≠ 0 → r = a ∨ r = b)
      (hab : a ≠ b)
      (h1' : T10 g i j (e10 k) a * T10 g i j (e10 k) b = cab) :
      pderiv a (pderiv b P) = 0 := by
    have hsum := heq_of i j hi hj k
    have hsub : ∀ r : Fin 10, r ∉ ({a, b} : Finset (Fin 10)) →
        ∀ s : Fin 10, C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) = 0 := by
      intro r hr s
      by_cases hk : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 6
      · rw [hkill2 r s hk, mul_zero]
      · push Not at hk
        have h0 : T10 g i j (e10 k) r = 0 := by
          by_contra hne
          rcases hsuppT r hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 hne with rfl | rfl <;> exact hr (by simp)
        rw [h0, zero_mul, map_zero, zero_mul]
    have hsub2 : ∀ r s : Fin 10, s ∉ ({a, b} : Finset (Fin 10)) →
        C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) = 0 := by
      intro r s hs
      by_cases hk : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 6
      · rw [hkill2' r s hk, mul_zero]
      · push Not at hk
        have h0 : T10 g i j (e10 k) s = 0 := by
          by_contra hne
          rcases hsuppT s hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 hne with rfl | rfl <;> exact hs (by simp)
        rw [h0, mul_zero, map_zero, zero_mul]
    have houter : ∑ r : Fin 10, ∑ s : Fin 10,
        C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) =
        ∑ r ∈ ({a, b} : Finset (Fin 10)), ∑ s ∈ ({a, b} : Finset (Fin 10)),
          C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 10)))
        (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ hsub r hr s)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (Finset.sum_subset (Finset.subset_univ _) (fun s _ hs ↦ hsub2 r s hs)).symm
    rw [houter, Finset.sum_pair hab] at hsum
    simp only [Finset.sum_pair hab, hdiag, mul_zero, zero_add, add_zero] at hsum
    rw [pderiv_comm_s1b b a P, mul_comm (T10 g i j (e10 k) b) (T10 g i j (e10 k) a), h1'] at hsum
    refine hcancel (mul_ne_zero htwo hcab) ?_
    rw [map_mul, map_ofNat]; linear_combination hsum
  -- 1. `pderiv 7 (pderiv 8 P) = 0`
  have h78 : pderiv 7 (pderiv 8 P) = 0 := by
    have e1 := h3term 1 2 (Or.inl rfl) (Or.inl rfl) 8 3 7 8 (1 / g 2) (1 / g 2) 1
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
    have e2 := h3term 3 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) 7 3 7 8 (1 / g 1) (1 / g 1) 1
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
    by_cases h12 : g 1 = g 2
    · have h37 : pderiv 3 (pderiv 7 P) = 0 :=
        h1term 1 2 (Or.inl rfl) (Or.inl rfl) 3 3 7 (g 1 * (g 1 + g 2) / g 2)
          (by rw [h12]; exact div_ne_zero (mul_ne_zero h2 (by rw [← two_mul]; exact mul_ne_zero htwo h2)) h2)
          (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
          (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      have h38 : pderiv 3 (pderiv 8 P) = 0 :=
        h1term 3 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) 3 3 8 (g 2 * (g 1 + g 2) / g 1)
          (by rw [h12]; exact div_ne_zero (mul_ne_zero h2 (by rw [← two_mul]; exact mul_ne_zero htwo h2)) h2)
          (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
          (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      simp only [h37, h38, mul_zero, zero_add, map_one, one_mul] at e1
      exact e1
    · refine hcancel (sub_ne_zero.mpr (Ne.symm h12)) ?_
      have s1 := congrArg (fun p ↦ C (g 2) * p) e1
      have s2 := congrArg (fun p ↦ C (g 1) * p) e2
      simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero, mul_one] at s1 s2
      rw [show g 2 * (1 / g 2) = 1 by field_simp [h2], map_one, one_mul] at s1
      rw [show g 1 * (1 / g 1) = 1 by field_simp [h1], map_one, one_mul] at s2
      rw [map_sub]; linear_combination s1 - s2
  -- 2. `pderiv 8 (pderiv 9 P) = 0`
  have h89 : pderiv 8 (pderiv 9 P) = 0 := by
    have e1 := h3term 1 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) 9 5 8 9 (1 / g 3) (1 / g 3) 1
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
    have e2 := h3term 4 3 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) 8 5 8 9 (1 / g 2) (1 / g 2) 1
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
    by_cases h23 : g 2 = g 3
    · have h58 : pderiv 5 (pderiv 8 P) = 0 :=
        h1term 2 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) 5 5 8 (g 2 * (g 2 + g 3) / g 3)
          (by rw [h23]; exact div_ne_zero (mul_ne_zero h3 (by rw [← two_mul]; exact mul_ne_zero htwo h3)) h3)
          (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
          (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      have h59 : pderiv 5 (pderiv 9 P) = 0 :=
        h1term 2 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) 5 5 9 (g 2 ^ 2 * (g 2 + g 3) / g 3 ^ 2)
          (by rw [h23]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h3)) (pow_ne_zero 2 h3))
          (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
          (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      simp only [h58, h59, mul_zero, zero_add, map_one, one_mul] at e1
      exact e1
    · refine hcancel (sub_ne_zero.mpr (Ne.symm h23)) ?_
      have s1 := congrArg (fun p ↦ C (g 3) * p) e1
      have s2 := congrArg (fun p ↦ C (g 2) * p) e2
      simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero, mul_one] at s1 s2
      rw [show g 3 * (1 / g 3) = 1 by field_simp [h3], map_one, one_mul] at s1
      rw [show g 2 * (1 / g 2) = 1 by field_simp [h2], map_one, one_mul] at s2
      rw [map_sub]; linear_combination s1 - s2
  -- 3. `pderiv 7 (pderiv 9 P) = 0`
  have h79 : pderiv 7 (pderiv 9 P) = 0 := by
    have e1 := h3term 1 2 (Or.inl rfl) (Or.inl rfl) 9 4 7 9 (g 3 / g 2 ^ 2) (1 / g 2) (g 3 / g 2)
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
    have e2 := h3term 2 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) 7 4 7 9 (1 / g 3) (g 1 / g 3 ^ 2) (g 1 / g 3)
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h3]; ring)
    have e3 := h3term 4 3 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) 7 4 7 9 (1 / g 2) (g 1 / g 2 ^ 2) (g 1 / g 2)
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
    by_cases h12 : g 1 = g 2
    · have h47 : pderiv 4 (pderiv 7 P) = 0 :=
        h1term 1 2 (Or.inl rfl) (Or.inl rfl) 4 4 7 (g 1 * g 3 * (g 1 + g 2) / g 2 ^ 2)
          (by rw [h12]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h2)) (pow_ne_zero 2 h2))
          (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
          (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      have h49 : pderiv 4 (pderiv 9 P) = 0 := by
        -- From `e2` (`g 3 * h47 + g 1 * h49 + g 1 * g 3 * h79 = 0`) and `e1` (`g 3 * h47 + g 2 * h49 + g 2 * g 3 * h79 = 0`),
        -- wait: at `g 1 = g 2`, `h47 = 0` turns `e1` into `h49 + g 3 * h79 = 0`; use `T_4,3(e_4)` if `g2+g3≠0`!
        by_cases h23 : g 2 + g 3 = 0
        · have h23_ne : g 2 ≠ g 3 := fun heq ↦ mul_ne_zero htwo h3 (by linear_combination h23 - heq)
          -- Use `e2` and `e3` (with `h47 = 0`!): `g1 * h49 + g1 * g3 * h79 = 0` and `g1 * h49 + g1 * g2 * h79 = 0`!
          have f2 : C (g 1) * pderiv 4 (pderiv 9 P) + C (g 1 * g 3) * pderiv 7 (pderiv 9 P) = 0 := by
            have s := congrArg (fun p ↦ C (g 3 ^ 2) * p) e2
            simp only [h47, mul_zero, zero_add, mul_add, ← mul_assoc, ← map_mul] at s
            rw [show g 3 ^ 2 * (g 1 / g 3 ^ 2) = g 1 by field_simp [h3],
              show g 3 ^ 2 * (g 1 / g 3) = g 1 * g 3 by field_simp [h3]] at s
            exact s
          have f3 : C (g 1) * pderiv 4 (pderiv 9 P) + C (g 1 * g 2) * pderiv 7 (pderiv 9 P) = 0 := by
            have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e3
            simp only [h47, mul_zero, zero_add, mul_add, ← mul_assoc, ← map_mul] at s
            rw [show g 2 ^ 2 * (g 1 / g 2 ^ 2) = g 1 by field_simp [h2],
              show g 2 ^ 2 * (g 1 / g 2) = g 1 * g 2 by field_simp [h2]] at s
            exact s
          have h79' : pderiv 7 (pderiv 9 P) = 0 := by
            refine hcancel (mul_ne_zero h1 (sub_ne_zero.mpr (Ne.symm h23_ne))) ?_
            rw [map_mul, map_sub]; rw [map_mul] at f2 f3; linear_combination f2 - f3
          rw [h79', mul_zero, add_zero] at f2
          exact hcancel h1 f2
        · exact h1term 4 3 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) 4 4 9
            (g 1 * g 3 * (g 2 + g 3) / g 2 ^ 2)
            (div_ne_zero (mul_ne_zero (mul_ne_zero h1 h3) h23) (pow_ne_zero 2 h2))
            (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
            (by decide)
            (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      simp only [h47, h49, mul_zero, zero_add] at e1
      exact hcancel (div_ne_zero h3 h2) e1
    · by_cases h23 : g 2 = g 3
      · have h49 : pderiv 4 (pderiv 9 P) = 0 :=
          h1term 4 3 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) 4 4 9
            (g 1 * g 3 * (g 2 + g 3) / g 2 ^ 2)
            (by rw [h23]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h3)) (pow_ne_zero 2 h3))
            (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
            (by decide)
            (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
        -- With `h49 = 0`, `e1` gives `g3 * h47 + g2 * g3 * h79 = 0` and `e3` gives `g2 * h47 + g1 * g2 * h79 = 0`!
        have f1 : C (g 3) * pderiv 4 (pderiv 7 P) + C (g 2 * g 3) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e1
          simp only [h49, mul_zero, add_zero, mul_add, ← mul_assoc, ← map_mul] at s
          rw [show g 2 ^ 2 * (g 3 / g 2 ^ 2) = g 3 by field_simp [h2],
            show g 2 ^ 2 * (g 3 / g 2) = g 2 * g 3 by field_simp [h2]] at s
          exact s
        have f3 : C (g 2) * pderiv 4 (pderiv 7 P) + C (g 1 * g 2) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e3
          simp only [h49, mul_zero, add_zero, mul_add, ← mul_assoc, ← map_mul] at s
          rw [show g 2 ^ 2 * (1 / g 2) = g 2 by field_simp [h2],
            show g 2 ^ 2 * (g 1 / g 2) = g 1 * g 2 by field_simp [h2]] at s
          exact s
        rw [h23] at f1 f3
        refine hcancel (mul_ne_zero h3 (sub_ne_zero.mpr (Ne.symm (h23 ▸ h12)))) ?_
        rw [map_mul, map_sub]; rw [map_mul] at f1 f3; linear_combination f1 - f3
      · have f1 : C (g 3) * pderiv 4 (pderiv 7 P) + C (g 2) * pderiv 4 (pderiv 9 P) +
            C (g 2 * g 3) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e1
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 2 ^ 2 * (g 3 / g 2 ^ 2) = g 3 by field_simp [h2],
            show g 2 ^ 2 * (1 / g 2) = g 2 by field_simp [h2],
            show g 2 ^ 2 * (g 3 / g 2) = g 2 * g 3 by field_simp [h2]] at s
          exact s
        have f2 : C (g 3) * pderiv 4 (pderiv 7 P) + C (g 1) * pderiv 4 (pderiv 9 P) +
            C (g 1 * g 3) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 3 ^ 2) * p) e2
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 3 ^ 2 * (1 / g 3) = g 3 by field_simp [h3],
            show g 3 ^ 2 * (g 1 / g 3 ^ 2) = g 1 by field_simp [h3],
            show g 3 ^ 2 * (g 1 / g 3) = g 1 * g 3 by field_simp [h3]] at s
          exact s
        have f3 : C (g 2) * pderiv 4 (pderiv 7 P) + C (g 1) * pderiv 4 (pderiv 9 P) +
            C (g 1 * g 2) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e3
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 2 ^ 2 * (1 / g 2) = g 2 by field_simp [h2],
            show g 2 ^ 2 * (g 1 / g 2 ^ 2) = g 1 by field_simp [h2],
            show g 2 ^ 2 * (g 1 / g 2) = g 1 * g 2 by field_simp [h2]] at s
          exact s
        have h49_eq : pderiv 4 (pderiv 9 P) = -C (g 3) * pderiv 7 (pderiv 9 P) := by
          have hd : C (g 2 - g 1) * (pderiv 4 (pderiv 9 P) + C (g 3) * pderiv 7 (pderiv 9 P)) = 0 := by
            rw [map_sub]; rw [map_mul] at f1 f2; linear_combination f1 - f2
          linear_combination hcancel (sub_ne_zero.mpr (Ne.symm h12)) hd
        have h47_eq : pderiv 4 (pderiv 7 P) = -C (g 1) * pderiv 7 (pderiv 9 P) := by
          have hd : C (g 3 - g 2) * (pderiv 4 (pderiv 7 P) + C (g 1) * pderiv 7 (pderiv 9 P)) = 0 := by
            rw [map_sub]; rw [map_mul] at f2 f3; linear_combination f2 - f3
          linear_combination hcancel (sub_ne_zero.mpr (Ne.symm h23)) hd
        rw [h47_eq, h49_eq] at f1
        refine hcancel (neg_ne_zero.mpr (mul_ne_zero h1 h3)) ?_
        rw [map_neg, map_mul]; rw [map_mul] at f1; linear_combination f1
  exact ⟨h78, h79, h89⟩

/-- `K₄` matching pigeonhole on `{4, 5, 6, 7, 8, 9}` (edges of `K₄` on vertices `{1, 2, 3, 4}`):
every independent edge set has size `≤ 2`, and the only size-2 matchings are `{4, 9}`, `{5, 8}`, `{6, 7}`. -/
private theorem k4_matching_classify
    (S : Finset (Fin 10))
    (hsub : ∀ a ∈ S, a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin 5, ¬ (edgeV a i = false ∧ edgeV b i = false)) :
    S.card ≤ 2 ∧ (S.card = 2 → S = {4, 9} ∨ S = {5, 8} ∨ S = {6, 7}) := by
  have hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (a = 4 ∧ b = 9) ∨ (a = 9 ∧ b = 4) ∨ (a = 5 ∧ b = 8) ∨
      (a = 8 ∧ b = 5) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) := by
    intro a ha b hb hab
    have hd := hdisj a ha b hb hab
    rcases hsub a ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hsub b hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | decide
      | exact absurd (by decide) (hd 0)
      | exact absurd (by decide) (hd 1)
      | exact absurd (by decide) (hd 2)
      | exact absurd (by decide) (hd 3)
      | exact absurd (by decide) (hd 4)
  have htwo (hgt : 1 < S.card) : S = {4, 9} ∨ S = {5, 8} ∨ S = {6, 7} := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have hS_eq : S = {a, b} := by
      ext c
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hc
        by_cases hca : c = a
        · exact Or.inl hca
        · right
          have h1 := hpair a ha b hb hab
          have h2 := hpair a ha c hc (Ne.symm hca)
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
            first | rfl | exact absurd h (by decide)
      · rintro (rfl | rfl) <;> assumption
    rw [hS_eq]
    rcases hpair a ha b hb hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl (Finset.pair_comm 9 4)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm 8 5))
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr (Finset.pair_comm 7 6))
  refine ⟨?_, fun hc2 ↦ htwo (by omega)⟩
  by_cases hgt : 1 < S.card
  · rcases htwo hgt with rfl | rfl | rfl <;> decide
  · omega

/-- **Complete 6-Variable `{1, 2, 3, 4}`-Semi-Invariant Classification for `{1, 2, 3}`
(`g 0 = 0, g 1, g 2, g 3 ≠ 0`):** replaces the entire 2,900-line 6-var engine of
`PartialW3N0SemiInv.lean` in ~110 lines via `K₄` matching pigeonhole! -/
theorem semiInv_6var_A1234_n0 [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {d : ℕ}
    (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    (hsupp : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → P.degreeOf k = 0)
    {c1 c3 c4 : K} (hc1 : c1 ≠ 0) (hc3 : c3 ≠ 0) (hc4 : c4 ≠ 0)
    (h12 : aeval (A10Poly g 1) P = C c1 * aeval (A10Poly g 2) P)
    (h32 : aeval (A10Poly g 3) P = C c3 * aeval (A10Poly g 2) P)
    (h42 : aeval (A10Poly g 4) P = C c4 * aeval (A10Poly g 2) P) :
    c1 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧
    ((d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨
     (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) ∨
     (d = 2 ∧ ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1 ∧
       ∃ α : K, α ≠ 0 ∧ P = C α * E2PolyN0 (g 1) ε)) := by
  have hinv2 : A10FaceInv g 2 := ⟨h1, h2⟩
  have hinv3 : A10FaceInv g 3 := ⟨h2, h3⟩
  have hinv4 : A10FaceInv g 4 := h3
  set Q := aeval (A10Poly g 2) P with hQ_def
  have hP_from_Q : P = aeval (A10InvPoly g 2) Q := by
    rw [hQ_def, aeval_A10InvPoly_A10Poly_of_face hinv2]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP_ne (by rw [hP_from_Q, h0, map_zero])
  have hQ_hom : Q.IsHomogeneous d := isHomogeneous_aeval_A10Poly_ae 2 hPhom
  -- Every `T_{i, j} P` (`i ∈ {1,2,3,4}`, `j ∈ {2,3,4}`) is a nonzero scalar multiple of `P`, hence multiaffine!
  have hTMA : ∀ i : Fin 5, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 →
      ∀ j : Fin 5, j = 2 ∨ j = 3 ∨ j = 4 →
      ∀ k : Fin 10, (aeval (T10Poly g i j) P).degreeOf k ≤ 1 := by
    intro i hi j hj k
    have hQi : ∃ ci : K, aeval (A10Poly g i) P = C ci * Q := by
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨c1, h12⟩
      · exact ⟨1, by rw [map_one, one_mul]⟩
      · exact ⟨c3, h32⟩
      · exact ⟨c4, h42⟩
    have hQj : ∃ cj : K, cj ≠ 0 ∧ aeval (A10Poly g j) P = C cj * Q := by
      rcases hj with rfl | rfl | rfl
      · exact ⟨1, one_ne_zero, by rw [map_one, one_mul]⟩
      · exact ⟨c3, hc3, h32⟩
      · exact ⟨c4, hc4, h42⟩
    obtain ⟨ci, hci⟩ := hQi
    obtain ⟨cj, hcj_ne, hcj⟩ := hQj
    have hj_inv : A10FaceInv g j := by rcases hj with rfl | rfl | rfl <;> assumption
    have hT_eq : aeval (T10Poly g i j) P = C (ci * cj⁻¹) * P := by
      rw [aeval_T10Poly_eq_of_face, hci]
      have hQ_eq : Q = C cj⁻¹ * aeval (A10Poly g j) P := by
        rw [hcj, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcj_ne, map_one, one_mul]
      rw [hQ_eq, ← mul_assoc, ← map_mul, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
        aeval_A10InvPoly_A10Poly_of_face hj_inv]
    rw [hT_eq]
    exact (degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA k)
  -- `W₃ × W₃` Hessian on `{7, 8, 9}` vanishes unconditionally!
  obtain ⟨h78, h79, h89⟩ := pderiv_w3_w3_eq_zero_n0 hg0 h1 h2 h3 hMA hsupp hTMA
  -- `Q` depends ONLY on `{4, 5, 6, 7, 8, 9}` (since `P` is independent of `0, 1, 2, 6` and `A10Poly g 2`
  -- maps `{3, 4, 5, 7, 8, 9}` into `K[x4..x9]` when `g 0 = 0`!)
  have hQ_supp (a : Fin 10) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) : Q.degreeOf a = 0 := by
    refine degreeOf_eq_zero_of_pderiv_eq_zero ?_
    rw [hQ_def, A10Poly, pderiv_aeval_linPoly10]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 6
    · rw [pderiv_eq_zero_of_degreeOf_eq_zero (hsupp b hb), map_zero, mul_zero]
    · have hb' : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by fin_cases b <;> simp at hb ⊢
      have h0 : A10Mat g 2 (e10 a) b = 0 := by
        rcases ha with rfl | rfl | rfl | rfl <;>
          rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [A10Mat, e10, hg0]
      rw [h0, map_zero, zero_mul]
  -- `Q` is multiaffine AND `pderiv a (pderiv b Q) = 0` for EVERY adjacent edge pair in `K₄`!
  have hQ_on (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
      ∃ ci : K, ci ≠ 0 ∧ Q = C ci⁻¹ * aeval (A10Poly g i) P := by
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨c1, hc1, by rw [h12, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul]⟩
    · exact ⟨1, one_ne_zero, by simp [hQ_def]⟩
    · exact ⟨c3, hc3, by rw [h32, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc3, map_one, one_mul]⟩
    · exact ⟨c4, hc4, by rw [h42, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc4, map_one, one_mul]⟩
  have hstar_k4 (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (a : Fin 10)
      (ha : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) (hai : edgeV a i = false) :
      ∃ (r : Fin 10) (coef : K), (r = 7 ∨ r = 8 ∨ r = 9) ∧
        ∀ F : MvPolynomial (Fin 10) K,
          pderiv a (aeval (A10Poly g i) F) = C coef * aeval (A10Poly g i) (pderiv r F) := by
    rcases hi with rfl | rfl | rfl | rfl <;>
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [edgeV] at hai
    · exact ⟨7, g 1, Or.inl rfl, fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 4 F⟩
    · exact ⟨8, g 1, Or.inr (Or.inl rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 5 F⟩
    · exact ⟨9, g 1, Or.inr (Or.inr rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 6 F⟩
    · exact ⟨7, g 1, Or.inl rfl, fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 4 F⟩
    · exact ⟨8, g 2, Or.inr (Or.inl rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 7 F⟩
    · exact ⟨9, g 2, Or.inr (Or.inr rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 8 F⟩
    · exact ⟨7, g 2, Or.inl rfl, fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 5 F⟩
    · exact ⟨8, g 2, Or.inr (Or.inl rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 7 F⟩
    · exact ⟨9, g 3, Or.inr (Or.inr rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 9 F⟩
    · exact ⟨7, g 3, Or.inl rfl, fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 6 F⟩
    · exact ⟨8, g 3, Or.inr (Or.inl rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 8 F⟩
    · exact ⟨9, g 3, Or.inr (Or.inr rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 9 F⟩
  have hQ_MA (a : Fin 10) : Q.degreeOf a ≤ 1 := by
    by_cases ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3
    · rw [hQ_supp a ha]; omega
    · have ha' : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by fin_cases a <;> simp at ha ⊢
      have hex : ∃ i : Fin 5, (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) ∧ edgeV a i = false := by
        rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, Or.inl rfl, rfl⟩
        · exact ⟨1, Or.inl rfl, rfl⟩
        · exact ⟨1, Or.inl rfl, rfl⟩
        · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      obtain ⟨i, hi, hai⟩ := hex
      obtain ⟨ci, _, hQi⟩ := hQ_on i hi
      obtain ⟨r, coef, _, hst⟩ := hstar_k4 i hi a ha' hai
      refine degreeOf_le_one_of_pderiv_pderiv_zero ?_
      rw [hQi, pderiv_C_mul, hst P, ← mul_assoc, ← map_mul, pderiv_C_mul, hst (pderiv r P),
        pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA r), map_zero, mul_zero, mul_zero]
  have hQ_adj {a b : Fin 10} (hab : a ≠ b) {i : Fin 5}
      (hai : edgeV a i = false) (hbi : edgeV b i = false) :
      pderiv a (pderiv b Q) = 0 := by
    by_cases ha0 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3
    · rw [pderiv_comm_s1b a b, pderiv_eq_zero_of_degreeOf_eq_zero (hQ_supp a ha0), map_zero]
    · by_cases hb0 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3
      · rw [pderiv_eq_zero_of_degreeOf_eq_zero (hQ_supp b hb0), map_zero]
      · have ha' : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by fin_cases a <;> simp at ha0 ⊢
        have hb' : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by fin_cases b <;> simp at hb0 ⊢
        have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
          fin_cases i
          · exfalso; rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [edgeV] at hai
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        obtain ⟨ci, _, hQi⟩ := hQ_on i hi
        obtain ⟨ra, ca, hra, hsta⟩ := hstar_k4 i hi a ha' hai
        obtain ⟨rb, cb, hrb, hstb⟩ := hstar_k4 i hi b hb' hbi
        have hpd0 : pderiv ra (pderiv rb P) = 0 := by
          rcases hra with rfl | rfl | rfl <;> rcases hrb with rfl | rfl | rfl
          · exact pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA 7)
          · exact h78
          · exact h79
          · rw [pderiv_comm_s1b]; exact h78
          · exact pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA 8)
          · exact h89
          · rw [pderiv_comm_s1b]; exact h79
          · rw [pderiv_comm_s1b]; exact h89
          · exact pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA 9)
        rw [hQi, pderiv_C_mul, hstb P, ← mul_assoc, ← map_mul, pderiv_C_mul, hsta (pderiv rb P),
          hpd0, map_zero, mul_zero, mul_zero]
  -- Every monomial `s ∈ Q.support` is a matching in `K₄` → `d ≤ 2`!
  have hsupp_match (s : Fin 10 →₀ ℕ) (hs : s ∈ Q.support) :
      s.support.card = d ∧ s.support.card ≤ 2 ∧
      (s.support.card = 2 → s.support = {4, 9} ∨ s.support = {5, 8} ∨ s.support = {6, 7}) := by
    have hsum := isHomog_sum_eq_ae hQ_hom (MvPolynomial.mem_support_iff.mp hs)
    have hval1 : ∀ a ∈ s.support, s a = 1 := fun a ha ↦ by
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
      have hle := (monomial_le_degreeOf a hs).trans (hQ_MA a)
      omega
    have hcard : s.support.card = d := by
      rw [Finsupp.sum] at hsum
      have : ∑ a ∈ s.support, s a = ∑ _a ∈ s.support, 1 := Finset.sum_congr rfl hval1
      rw [this] at hsum; simpa using hsum
    have hsub : ∀ a ∈ s.support, a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := fun a ha ↦ by
      by_contra hnot
      have ha0 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp at hnot ⊢
      have hle := monomial_le_degreeOf a hs; rw [hQ_supp a ha0] at hle
      exact (Finsupp.mem_support_iff.mp ha) (by omega)
    have hdisj : ∀ a ∈ s.support, ∀ b ∈ s.support, a ≠ b →
        ∀ i : Fin 5, ¬ (edgeV a i = false ∧ edgeV b i = false) := by
      intro a ha b hb hab i ⟨hai, hbi⟩
      have h0 := hQ_adj hab hai hbi
      let t : Fin 10 →₀ ℕ := s - Finsupp.single a 1 - Finsupp.single b 1
      have ht_add : t + Finsupp.single a 1 + Finsupp.single b 1 = s := by
        ext k; by_cases hka : k = a
        · rw [hka]; simp [t, hab, hval1 a ha]
        · by_cases hkb : k = b
          · rw [hkb]; simp [t, Ne.symm hab, hval1 b hb]
          · simp [t, hka, hkb]
      have hcf := congrArg (fun p : MvPolynomial (Fin 10) K ↦ p.coeff t) h0
      rw [coeff_pderiv, coeff_pderiv, ht_add] at hcf
      change Q.coeff s * (((t + Finsupp.single a 1 : Fin 10 →₀ ℕ) b : K) + 1) * ((t a : K) + 1) = 0 at hcf
      have hta : t a = 0 := by simp [t, hval1 a ha]
      have htb : (t + Finsupp.single a 1 : Fin 10 →₀ ℕ) b = 0 := by simp [t, Ne.symm hab, hval1 b hb]
      rw [hta, htb] at hcf
      simp at hcf
      exact MvPolynomial.mem_support_iff.mp hs hcf
    obtain ⟨hle2, h2⟩ := k4_matching_classify s.support hsub hdisj
    exact ⟨hcard, hle2, h2⟩
  have hd_le2 : d ≤ 2 := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
    obtain ⟨hc, hle, _⟩ := hsupp_match s hs; omega
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
  · -- `d = 0`: `P = C α`, `c1 = c3 = c4 = 1`!
    have hPC : P = C (P.coeff 0) := isHomogeneous_zero_eq_C_ae hPhom
    have hα : P.coeff 0 ≠ 0 := fun h0 ↦ hP_ne (by rw [hPC, h0, map_zero])
    have hc_eq {i : Fin 5} {ci : K} (h : aeval (A10Poly g i) P = C ci * aeval (A10Poly g 2) P) : ci = 1 := by
      rw [hPC, aeval_C, aeval_C, MvPolynomial.algebraMap_eq, ← map_mul] at h
      have := congrArg (fun p : MvPolynomial (Fin 10) K ↦ p.coeff 0) h
      simp only [MvPolynomial.coeff_C, ite_true] at this
      exact mul_right_cancel₀ hα (by linear_combination -this)
    exact ⟨hc_eq h12, hc_eq h32, hc_eq h42, Or.inl ⟨rfl, P.coeff 0, hα, hPC⟩⟩
  · -- `d = 1`: `Q = ∑_{k=4}^9 q_k X k`!
    have hQ_lin : ∃ q : Fin 10 → K, Q = ∑ k : Fin 10, C (q k) * X k ∧
        q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0 ∧ q 3 = 0 := by
      refine ⟨fun k ↦ Q.coeff (Finsupp.single k 1), ?_, ?_, ?_, ?_, ?_⟩
      · ext s; rw [coeff_sum]
        by_cases h1s : ∃ k : Fin 10, s = Finsupp.single k 1
        · obtain ⟨k, rfl⟩ := h1s
          rw [Finset.sum_eq_single k]
          · simp [coeff_C_mul, coeff_X]
          · intro j _ hjk
            have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := fun h ↦ hjk (by
              have := congrArg (fun f : Fin 10 →₀ ℕ ↦ f k) h; simp [Ne.symm hjk] at this)
            simp [coeff_C_mul, coeff_X, hne.symm]
          · intro h; exact absurd (Finset.mem_univ k) h
        · have h0r : ∑ k : Fin 10, (C (Q.coeff (Finsupp.single k 1)) * X k).coeff s = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              have hne : Finsupp.single k 1 ≠ s := fun h ↦ h1s ⟨k, h.symm⟩
              simp [coeff_C_mul, coeff_X, hne]
          rw [h0r]; by_contra hne
          obtain ⟨hcard, _, _⟩ := hsupp_match s (MvPolynomial.mem_support_iff.mpr hne)
          obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
          apply h1s; refine ⟨k, ?_⟩; ext j
          by_cases hjk : j = k
          · subst hjk
            have hsum := isHomog_sum_eq_ae hQ_hom hne
            rw [Finsupp.sum, hk, Finset.sum_singleton] at hsum; simp [hsum]
          · have hnot : j ∉ s.support := by rw [hk]; simp [hjk]
            simp [hjk, Finsupp.notMem_support_iff.mp hnot]
      · by_contra hne
        have hle := monomial_le_degreeOf 0 (MvPolynomial.mem_support_iff.mpr hne)
        rw [hQ_supp 0 (by decide)] at hle; simp at hle
      · by_contra hne
        have hle := monomial_le_degreeOf 1 (MvPolynomial.mem_support_iff.mpr hne)
        rw [hQ_supp 1 (by decide)] at hle; simp at hle
      · by_contra hne
        have hle := monomial_le_degreeOf 2 (MvPolynomial.mem_support_iff.mpr hne)
        rw [hQ_supp 2 (by decide)] at hle; simp at hle
      · by_contra hne
        have hle := monomial_le_degreeOf 3 (MvPolynomial.mem_support_iff.mpr hne)
        rw [hQ_supp 3 (by decide)] at hle; simp at hle
    obtain ⟨q, hQ_eq, hq0, hq1, hq2, hq3⟩ := hQ_lin
    have hP_eval (w : Fin 10 → K) : eval w P =
        q 4 * ((w 7 - g 2 * w 3 - g 3 * w 4) / g 1) + q 5 * w 3 + q 6 * w 4 +
        q 7 * ((w 8 - g 1 * w 3 - g 3 * w 5) / g 2) +
        q 8 * ((w 9 - g 1 * w 4 - g 3 * w 5) / g 2) + q 9 * w 5 := by
      rw [hP_from_Q, eval_aeval_A10InvPoly, hQ_eq]
      simp [Fin.sum_univ_succ, A10MatInv, hq0, hq1, hq2, hq3, hg0]; ring
    have hQ_eval (x : Fin 10 → K) : eval x Q =
        q 4 * x 4 + q 5 * x 5 + q 6 * x 6 + q 7 * x 7 + q 8 * x 8 + q 9 * x 9 := by
      rw [hQ_eq]; simp [Fin.sum_univ_succ, hq0, hq1, hq2, hq3]; ring
    -- Compare at `e10 k` for `k = 4, 5, 6, 7, 8, 9` on faces 1, 3, 4!
    have hf1 (k : Fin 10) : eval (A10Mat g 1 (e10 k)) P = c1 * eval (e10 k) Q := by
      have := congrArg (MvPolynomial.eval (e10 k)) h12
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have hf3 (k : Fin 10) : eval (A10Mat g 3 (e10 k)) P = c3 * eval (e10 k) Q := by
      have := congrArg (MvPolynomial.eval (e10 k)) h32
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have hf4 (k : Fin 10) : eval (A10Mat g 4 (e10 k)) P = c4 * eval (e10 k) Q := by
      have := congrArg (MvPolynomial.eval (e10 k)) h42
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have e1_4 := hf1 4; have e1_5 := hf1 5; have e1_6 := hf1 6; have e1_9 := hf1 9
    have e3_4 := hf3 4; have e3_5 := hf3 5; have e3_6 := hf3 6; have e3_7 := hf3 7; have e3_8 := hf3 8; have e3_9 := hf3 9
    have e4_4 := hf4 4; have e4_6 := hf4 6; have e4_7 := hf4 7; have e4_8 := hf4 8; have e4_9 := hf4 9
    simp [hP_eval, hQ_eval, A10Mat, e10, hg0] at e1_4 e1_5 e1_6 e1_9 e3_4 e3_5 e3_6 e3_7 e3_8 e3_9 e4_4 e4_6 e4_7 e4_8 e4_9
    have hq4_c1 : q 4 = c1 * q 4 := by field_simp [h1, h2] at e1_4; linear_combination e1_4
    have hq5_c1 : g 1 / g 2 * q 7 = c1 * q 5 := by field_simp [h1, h2] at e1_5 ⊢; linear_combination e1_5
    have hq6_c1 : g 1 / g 2 * q 8 = c1 * q 6 := by field_simp [h1, h2] at e1_6 ⊢; linear_combination e1_6
    have hq6_c3 : q 6 = c3 * q 6 := by field_simp [h1, h2] at e3_6; linear_combination e3_6
    have hq4_c4 : g 3 / g 1 * q 4 = c4 * q 6 := by field_simp [h1, h2] at e4_6 ⊢; linear_combination e4_6
    have hq7_c3 : q 7 = c3 * q 7 := by field_simp [h1, h2] at e3_7; linear_combination e3_7
    have hq9_c3 : g 3 / g 2 * q 8 = c3 * q 9 := by field_simp [h1, h2] at e3_9 ⊢; linear_combination e3_9
    have hq5_c3 : g 2 / g 1 * q 4 = c3 * q 5 := by field_simp [h1, h2] at e3_5 ⊢; linear_combination e3_5
    have hq8_c4 : g 3 / g 2 * q 7 = c4 * q 8 := by field_simp [h1, h2] at e4_8 ⊢; linear_combination e4_8
    have hq9_c4 : g 3 / g 2 * q 8 = c4 * q 9 := by field_simp [h1, h2] at e4_9 ⊢; linear_combination e4_9
    -- If `q 4 = 0`: `q 5 = 0` (`e3_5`), `q 6 = 0` (`e4_6`), `q 7 = 0` (`e1_5`), `q 8 = 0` (`e1_6`), `q 9 = 0` (`e3_9`) → `Q = 0`!
    have hq4_ne : q 4 ≠ 0 := by
      intro h0
      have h50 : q 5 = 0 := by rw [h0, mul_zero] at hq5_c3; exact (mul_eq_zero.mp hq5_c3.symm).resolve_left hc3
      have h60 : q 6 = 0 := by rw [h0, mul_zero] at hq4_c4; exact (mul_eq_zero.mp hq4_c4.symm).resolve_left hc4
      have h70 : q 7 = 0 := by rw [h50, mul_zero] at hq5_c1; exact (mul_eq_zero.mp hq5_c1).resolve_left (div_ne_zero h1 h2)
      have h80 : q 8 = 0 := by rw [h60, mul_zero] at hq6_c1; exact (mul_eq_zero.mp hq6_c1).resolve_left (div_ne_zero h1 h2)
      have h90 : q 9 = 0 := by rw [h80, mul_zero] at hq9_c3; exact (mul_eq_zero.mp hq9_c3.symm).resolve_left hc3
      exact hQ_ne (MvPolynomial.funext fun x ↦ by rw [hQ_eval, h0, h50, h60, h70, h80, h90]; simp)
    have hc1_eq : c1 = 1 := mul_right_cancel₀ hq4_ne (by linear_combination -hq4_c1)
    have hq6_ne : q 6 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq4_c4
      exact mul_ne_zero (div_ne_zero h3 h1) hq4_ne hq4_c4
    have hc3_eq : c3 = 1 := mul_right_cancel₀ hq6_ne (by linear_combination -hq6_c3)
    have hq9_ne : q 9 ≠ 0 := by
      have h8ne : q 8 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq6_c1; exact mul_ne_zero hc1 hq6_ne hq6_c1.symm
      intro h0; rw [h0, mul_zero] at hq9_c3
      exact mul_ne_zero (div_ne_zero h3 h2) h8ne hq9_c3
    have hc4_eq : c4 = 1 := mul_right_cancel₀ hq9_ne (by
      rw [hc3_eq, one_mul] at hq9_c3; linear_combination hq9_c3 - hq9_c4)
    subst hc1_eq hc3_eq hc4_eq
    have hq5_eq : q 5 = g 2 / g 1 * q 4 := by linear_combination -hq5_c3
    have hq6_eq : q 6 = g 3 / g 1 * q 4 := by linear_combination -hq4_c4
    have hq7_eq : q 7 = (g 2 / g 1) ^ 2 * q 4 := by
      rw [hq5_eq, one_mul] at hq5_c1; field_simp [h1, h2] at hq5_c1 ⊢; linear_combination hq5_c1
    have hq8_eq : q 8 = g 2 * g 3 / g 1 ^ 2 * q 4 := by
      rw [hq6_eq, one_mul] at hq6_c1; field_simp [h1, h2] at hq6_c1 ⊢; linear_combination hq6_c1
    have hq9_eq : q 9 = (g 3 / g 1) ^ 2 * q 4 := by
      rw [hq8_eq, one_mul] at hq9_c3; field_simp [h1, h2] at hq9_c3 ⊢; linear_combination -hq9_c3
    refine ⟨rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, q 4 / g 1 ^ 2, div_ne_zero hq4_ne (pow_ne_zero 2 h1), ?_⟩)⟩
    refine MvPolynomial.funext fun w ↦ ?_
    rw [hP_eval, map_mul, eval_C, eval_P1Poly_eq, hq5_eq, hq6_eq, hq7_eq, hq8_eq, hq9_eq, hg0]
    field_simp [h1, h2]; ring
  · -- `d = 2`: `Q` is supported ONLY on the 3 `K₄` matchings `X 4 * X 9, X 5 * X 8, X 6 * X 7`!
    let m49 : Fin 10 →₀ ℕ := Finsupp.single 4 1 + Finsupp.single 9 1
    let m58 : Fin 10 →₀ ℕ := Finsupp.single 5 1 + Finsupp.single 8 1
    let m67 : Fin 10 →₀ ℕ := Finsupp.single 6 1 + Finsupp.single 7 1
    set a := Q.coeff m49
    set b := Q.coeff m58
    set c := Q.coeff m67
    have hQ_eq : Q = C a * X 4 * X 9 + C b * X 5 * X 8 + C c * X 6 * X 7 := by
      have hm_eq (u v : Fin 10) (α : K) : C α * X u * X v = monomial (Finsupp.single u 1 + Finsupp.single v 1) α := by
        simp only [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, zero_add]
      rw [hm_eq 4 9, hm_eq 5 8, hm_eq 6 7]
      change Q = monomial m49 a + monomial m58 b + monomial m67 c
      ext s
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      simp only [coeff_monomial]
      have n1 : m49 ≠ m58 := by intro h; have := congrArg (fun f : Fin 10 →₀ ℕ ↦ f 4) h; simp [m49, m58] at this
      have n2 : m49 ≠ m67 := by intro h; have := congrArg (fun f : Fin 10 →₀ ℕ ↦ f 4) h; simp [m49, m67] at this
      have n3 : m58 ≠ m67 := by intro h; have := congrArg (fun f : Fin 10 →₀ ℕ ↦ f 5) h; simp [m58, m67] at this
      by_cases hs1 : s = m49
      · subst hs1; simp [n1.symm, n2.symm, a]
      · by_cases hs2 : s = m58
        · subst hs2; simp [n1, n3.symm, b]
        · by_cases hs3 : s = m67
          · subst hs3; simp [n2, n3, c]
          · simp only [ite_eq_right (Ne.symm hs1), ite_eq_right (Ne.symm hs2),
              ite_eq_right (Ne.symm hs3), add_zero]
            by_contra hne
            obtain ⟨hcard, _, h2m⟩ := hsupp_match s (MvPolynomial.mem_support_iff.mpr hne)
            have hval1 : ∀ k ∈ s.support, s k = 1 := fun k hk ↦ by
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
              have hle := (monomial_le_degreeOf k (MvPolynomial.mem_support_iff.mpr hne)).trans (hQ_MA k)
              omega
            rcases h2m hcard with heq | heq | heq
            · apply hs1; ext k; by_cases hk : k ∈ s.support
              · rw [hval1 k hk]; rw [heq] at hk; simp at hk; rcases hk with rfl | rfl <;> simp [m49]
              · rw [Finsupp.notMem_support_iff.mp hk]; rw [heq] at hk; simp at hk; simp [m49, hk.1, hk.2]
            · apply hs2; ext k; by_cases hk : k ∈ s.support
              · rw [hval1 k hk]; rw [heq] at hk; simp at hk; rcases hk with rfl | rfl <;> simp [m58]
              · rw [Finsupp.notMem_support_iff.mp hk]; rw [heq] at hk; simp at hk; simp [m58, hk.1, hk.2]
            · apply hs3; ext k; by_cases hk : k ∈ s.support
              · rw [hval1 k hk]; rw [heq] at hk; simp at hk; rcases hk with rfl | rfl <;> simp [m67]
              · rw [Finsupp.notMem_support_iff.mp hk]; rw [heq] at hk; simp at hk; simp [m67, hk.1, hk.2]
    have hP_eval (w : Fin 10 → K) : eval w P =
        a * ((w 7 - g 2 * w 3 - g 3 * w 4) / g 1) * w 5 +
        b * w 3 * ((w 9 - g 1 * w 4 - g 3 * w 5) / g 2) +
        c * w 4 * ((w 8 - g 1 * w 3 - g 3 * w 5) / g 2) := by
      rw [hP_from_Q, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, hg0]
    have hQ_eval (x : Fin 10 → K) : eval x Q = a * x 4 * x 9 + b * x 5 * x 8 + c * x 6 * x 7 := by
      rw [hQ_eq]; simp
    have hf1 (x : Fin 10 → K) : eval (A10Mat g 1 x) P = c1 * eval x Q := by
      have := congrArg (MvPolynomial.eval x) h12; simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have hf3 (x : Fin 10 → K) : eval (A10Mat g 3 x) P = c3 * eval x Q := by
      have := congrArg (MvPolynomial.eval x) h32; simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have hf4 (x : Fin 10 → K) : eval (A10Mat g 4 x) P = c4 * eval x Q := by
      have := congrArg (MvPolynomial.eval x) h42; simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    -- Extract the exact coefficients of `x4*x9`, `x5*x8`, `x6*x7` on faces 1, 3, 4 by plugging
    -- two-1 vectors `e10 u + e10 v`!
    have e1_49 := hf1 (e10 4 + e10 9)
    have e1_58 := hf1 (e10 5 + e10 8)
    have e1_67 := hf1 (e10 6 + e10 7)
    have e3_49 := hf3 (e10 4 + e10 9)
    have e3_58 := hf3 (e10 5 + e10 8)
    have e3_67 := hf3 (e10 6 + e10 7)
    have e4_49 := hf4 (e10 4 + e10 9)
    have e4_67 := hf4 (e10 6 + e10 7)
    simp [hP_eval, hQ_eval, A10Mat, e10, Pi.add_apply, hg0] at e1_49 e1_58 e1_67 e3_49 e3_58 e3_67 e4_49 e4_67
    have h1_49 : a = c1 * a := by field_simp [h1, h2] at e1_49; linear_combination e1_49
    have h1_58 : c * g 1 = c1 * b * g 2 := by field_simp [h1, h2] at e1_58; linear_combination e1_58
    have h1_67 : b * g 1 = c1 * c * g 2 := by field_simp [h1, h2] at e1_67; linear_combination e1_67
    have h3_49 : b * g 3 = c3 * a * g 2 := by field_simp [h1, h2] at e3_49; linear_combination e3_49
    have h3_58 : a * g 2 = c3 * b * g 1 := by field_simp [h1, h2] at e3_58; linear_combination e3_58
    have h3_67 : c = c3 * c := by field_simp [h1, h2] at e3_67; linear_combination e3_67
    have h4_49 : b * g 3 = c4 * a * g 2 := by field_simp [h1, h2] at e4_49; linear_combination e4_49
    have h4_67 : a * g 3 = c4 * c * g 1 := by field_simp [h1, h2] at e4_67; linear_combination e4_67
    have ha_ne : a ≠ 0 := by
      intro h0
      have hb0 : b = 0 := by rw [h0, mul_zero, zero_mul] at h3_49; exact (mul_eq_zero.mp h3_49).resolve_right h3
      have hc0 : c = 0 := by rw [hb0, mul_zero, zero_mul] at h1_58; exact (mul_eq_zero.mp h1_58).resolve_right h1
      exact hQ_ne (by rw [hQ_eq, h0, hb0, hc0]; simp)
    have hb_ne : b ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_mul] at h3_58; exact mul_ne_zero ha_ne h2 h3_58
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_mul] at h4_67; exact mul_ne_zero ha_ne h3 h4_67
    have hc1_eq : c1 = 1 := mul_right_cancel₀ ha_ne (by linear_combination -h1_49)
    have hc3_eq : c3 = 1 := mul_right_cancel₀ hc_ne (by linear_combination -h3_67)
    have hc4_eq : c4 = 1 := mul_right_cancel₀ (mul_ne_zero ha_ne h2) (by
      rw [hc3_eq, one_mul] at h3_49; linear_combination h3_49 - h4_49)
    subst hc1_eq hc3_eq hc4_eq
    have hg12_sq : (g 2 - g 1) * (g 2 + g 1) = 0 := by
      -- Direct multiplication of `c * g 1 = b * g 2` and `b * g 1 = c * g 2`:
      have hm : b * c * ((g 2 - g 1) * (g 2 + g 1)) = 0 := by
        linear_combination -(b * g 2) * h1_67 - (b * g 1) * h1_58
      exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hb_ne hc_ne)
    rcases mul_eq_zero.mp hg12_sq with hsub | hadd
    · -- Equal case: `g 2 = g 1`, `g 3 = g 1`, `a = b = c`!
      have hg2 : g 2 = g 1 := sub_eq_zero.mp hsub
      have hb_eq : b = a := mul_right_cancel₀ h1 (by rw [hg2] at h3_58; linear_combination -h3_58)
      have hc_eq : c = a := mul_right_cancel₀ h1 (by rw [hg2, hb_eq] at h1_58; linear_combination h1_58)
      have hg3 : g 3 = g 1 := mul_right_cancel₀ ha_ne (by rw [hg2, hb_eq] at h3_49; linear_combination h3_49)
      refine ⟨rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, 1, Or.inl rfl, by rw [one_mul, hg2], hg3,
        a / g 1, div_ne_zero ha_ne h1, ?_⟩)⟩
      refine MvPolynomial.funext fun w ↦ ?_
      rw [hP_eval, map_mul, eval_C, eval_E2PolyN0, hg2, hg3, hb_eq, hc_eq]
      field_simp [h1]; ring
    · -- Alternating case: `g 2 = -g 1`, `g 3 = g 1`, `b = -a`, `c = a`!
      have hg2 : g 2 = -g 1 := eq_neg_of_add_eq_zero_left hadd
      have hb_eq : b = -a := mul_right_cancel₀ h1 (by rw [hg2] at h3_58; linear_combination -h3_58)
      have hc_eq : c = a := mul_right_cancel₀ h1 (by rw [hg2, hb_eq] at h1_58; linear_combination h1_58)
      have hg3 : g 3 = g 1 := mul_right_cancel₀ (neg_ne_zero.mpr ha_ne) (by
        rw [hg2, hb_eq] at h3_49; linear_combination h3_49)
      refine ⟨rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, -1, Or.inr rfl, by rw [neg_one_mul, hg2], hg3,
        a / g 1, div_ne_zero ha_ne h1, ?_⟩)⟩
      refine MvPolynomial.funext fun w ↦ ?_
      rw [hP_eval, map_mul, eval_C, eval_E2PolyN0, hg2, hg3, hb_eq, hc_eq]
      field_simp [h1]; ring

/-- **Complete 10-Variable `[all5]` Classification for `{1, 2, 3}` (`g 0 = 0, g 1, g 2, g 3 ≠ 0`):**
from `[all5]`, `Q` is supported on `{4..9}`, so `P = aeval (A10InvPoly g 2) Q` is AUTOMATICALLY
supported on `{3, 4, 5, 7, 8, 9}` — reducing directly to `semiInv_6var_A1234_n0` in 15 lines! -/
theorem semiInv_all5_classify_123 [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hQ_ne : Q ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q) :
    (∀ i : Fin 5, c i = c 0) ∧
    ((d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨
     (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) ∨
     (d = 2 ∧ ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1 ∧
       ∃ α : K, α ≠ 0 ∧ P = C α * E2PolyN0 (g 1) ε)) := by
  have hinv2 : A10FaceInv g 2 := ⟨h1, h2⟩
  have hP_ne : P ≠ 0 := fun h0 ↦ hQ_ne (by
    have h := hsemi 0; rw [h0, map_zero] at h
    have := congrArg (fun p ↦ C (c 0)⁻¹ * p) h
    rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc 0), map_one, one_mul] at this
    exact this.symm)
  have hP_from_Q : P = C (c 2) * aeval (A10InvPoly g 2) Q := by
    have h2' := congrArg (aeval (A10InvPoly g 2)) (hsemi 2)
    rwa [aeval_A10InvPoly_A10Poly_of_face hinv2, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h2'
  have hQ_supp (a : Fin 10) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) : Q.degreeOf a = 0 := by
    refine Q_degreeOf_zero_of_g_zero hc hsemi (Or.inl ?_)
    rcases ha with rfl | rfl | rfl | rfl <;> exact hg0
  have hP_supp (k : Fin 10) (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6) : P.degreeOf k = 0 := by
    refine degreeOf_eq_zero_of_pderiv_eq_zero ?_
    rw [hP_from_Q, pderiv_C_mul, A10InvPoly, pderiv_aeval_linPoly10]
    have hsum0 : ∑ a : Fin 10, C (A10MatInv g 2 (e10 k) a) * aeval (linPoly10 (A10MatInv g 2)) (pderiv a Q) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3
      · rw [pderiv_eq_zero_of_degreeOf_eq_zero (hQ_supp a ha), map_zero, mul_zero]
      · have ha' : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by fin_cases a <;> simp at ha ⊢
        have h0 : A10MatInv g 2 (e10 k) a = 0 := by
          rcases hk with rfl | rfl | rfl | rfl <;>
            rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [A10MatInv, e10, hg0]
        rw [h0, map_zero, zero_mul]
    rw [hsum0, mul_zero]
  have hrel (i : Fin 5) : aeval (A10Poly g i) P = C (c i / c 2) * aeval (A10Poly g 2) P := by
    rw [hsemi i, hsemi 2, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (hc 2)]
  obtain ⟨hc1', hc3', hc4', hcls⟩ := semiInv_6var_A1234_n0 hg0 h1 h2 h3 hP_ne hPhom hMA hP_supp
    (div_ne_zero (hc 1) (hc 2)) (div_ne_zero (hc 3) (hc 2)) (div_ne_zero (hc 4) (hc 2))
    (hrel 1) (hrel 3) (hrel 4)
  have hc1_eq : c 1 = c 2 := (div_eq_one_iff_eq (hc 2)).mp hc1'
  have hc3_eq : c 3 = c 2 := (div_eq_one_iff_eq (hc 2)).mp hc3'
  have hc4_eq : c 4 = c 2 := (div_eq_one_iff_eq (hc 2)).mp hc4'
  -- Also `c 0 = c 2` directly from `hcls` (since `C α`, `P1Poly g`, `E2PolyN0` are ALL `[all5]`-invariant!)
  have hc0_eq : c 0 = c 2 := by
    have h02 : aeval (A10Poly g 0) P = aeval (A10Poly g 2) P := by
      rcases hcls with ⟨_, α, _, rfl⟩ | ⟨_, α, _, rfl⟩ | ⟨_, ε, hε, hg2, hg3, α, _, rfl⟩
      · simp
      · rw [map_mul, map_mul, aeval_C, aeval_C, aeval_A10Poly_P1Poly g 2]
      · refine MvPolynomial.funext fun x ↦ ?_
        simp only [map_mul, eval_aeval_A10Poly, eval_C]
        rw [eval_E2PolyN0_A10Mat hg0 rfl hg2 hg3 hε 0 x, eval_E2PolyN0_A10Mat hg0 rfl hg2 hg3 hε 2 x]
    rw [hsemi 0, hsemi 2] at h02
    have hdiff : C (c 0 - c 2) * Q = 0 := by rw [map_sub]; linear_combination h02
    exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
  refine ⟨fun i ↦ ?_, hcls⟩
  fin_cases i
  · rfl
  · exact hc1_eq.trans hc0_eq.symm
  · exact hc0_eq.symm
  · exact hc3_eq.trans hc0_eq.symm
  · exact hc4_eq.trans hc0_eq.symm

/-! ### Section 4: Complete Exact `[all5]` Classification on All Six `|g| ≤ 2` Orbits -/

/-- **`{0}` Orbit (`g = (g₀, 0, 0, 0), g₀ ≠ 0`):** `Q` depends only on `X 0`, so `d ≤ 1` and
`P ∈ {C α, C α * P1Poly g}`! -/
theorem semiInv_all5_classify_0 [CharZero K] {g : Fin 4 → K}
    (h0 : g 0 ≠ 0) (h1 : g 1 = 0) (h2 : g 2 = 0) (h3 : g 3 = 0)
    {P Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hQ_ne : Q ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q) :
    (∀ i : Fin 5, c i = c 0) ∧
    ((d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g)) := by
  have hQ_MA := Q_isMultiAffine_of_all5 hMA hc hsemi
  have hQ_hom := isHomogeneous_Q_of_all5 hPhom (hc 0) (hsemi 0)
  have hQ_supp (a : Fin 10) (ha : a ≠ 0) : Q.degreeOf a = 0 := by
    refine Q_degreeOf_zero_of_g_zero hc hsemi ?_
    fin_cases a
    · exact absurd rfl ha
    · exact Or.inr h1
    · exact Or.inr h2
    · exact Or.inr h3
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inl h2
    · exact Or.inl h3
  have hd_le1 : d ≤ 1 := by
    have := degreeOf_le_card_of_multiaffine_supp hQ_ne hQ_hom hQ_MA {0} (fun a ha ↦ hQ_supp a (by simpa using ha))
    simpa using this
  have hP_from_Q : P = C (c 0) * aeval (A10InvPoly g 0) Q := by
    have h0' := congrArg (aeval (A10InvPoly g 0)) (hsemi 0)
    rwa [aeval_A10InvPoly_A10Poly_of_face (i := 0) h0, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h0'
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · have hPC := isHomogeneous_zero_eq_C_ae hPhom
    have hα : P.coeff 0 ≠ 0 := fun h0' ↦ hQ_ne (by
      have h := hsemi 0; rw [hPC, h0', map_zero, map_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mt C_eq_zero.mp (hc 0)))
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0
      rw [hPC, aeval_C] at hi h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inl ⟨rfl, P.coeff 0, hα, hPC⟩⟩
  · obtain ⟨α, hQ_eq⟩ := eq_deg1_of_supp1 hQ_hom hQ_MA 0 hQ_supp
    have hα : α ≠ 0 := fun h0' ↦ hQ_ne (by rw [hQ_eq, h0', map_zero, zero_mul])
    have hP_eq : P = C (c 0 * α / g 0 ^ 2) * P1Poly g := by
      refine MvPolynomial.funext fun w ↦ ?_
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq, map_mul, eval_C, eval_X,
        map_mul, eval_C, eval_P1Poly_eq]
      simp [A10MatInv, h1, h2, h3]; field_simp [h0]
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_A10Poly_P1Poly g i] at hi
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inr ⟨rfl, c 0 * α / g 0 ^ 2, div_ne_zero (mul_ne_zero (hc 0) hα) (pow_ne_zero 2 h0), hP_eq⟩⟩

/-- On `{1}` (`g = (0, g₁, 0, 0), g₁ ≠ 0`), even though NO face has rank 10, any degree-1
polynomial vanishing on `im(A_1)` and `im(A_2)` is `0`! -/
private theorem common_ker_deg1_g1 [Infinite K] {g : Fin 4 → K}
    (h0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 = 0) (h3 : g 3 = 0)
    {F : MvPolynomial (Fin 10) K} (hFhom : F.IsHomogeneous 1)
    (hF1 : aeval (A10Poly g 1) F = 0) (hF2 : aeval (A10Poly g 2) F = 0) :
    F = 0 := by
  -- Write `F = ∑ k, C (f k) * X k`
  let f : Fin 10 → K := fun k ↦ F.coeff (Finsupp.single k 1)
  have hF_eq : F = ∑ k : Fin 10, C (f k) * X k := by
    ext s; rw [coeff_sum]
    by_cases h1s : ∃ k : Fin 10, s = Finsupp.single k 1
    · obtain ⟨k, rfl⟩ := h1s
      rw [Finset.sum_eq_single k]
      · simp [f, coeff_C_mul, coeff_X]
      · intro j _ hjk
        have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := fun h ↦ hjk (by
          have := congrArg (fun u : Fin 10 →₀ ℕ ↦ u k) h; simp [Ne.symm hjk] at this)
        simp [coeff_C_mul, coeff_X, hne.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    · have h0r : ∑ k : Fin 10, (C (f k) * X k).coeff s = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hne : Finsupp.single k 1 ≠ s := fun h ↦ h1s ⟨k, h.symm⟩
          simp [coeff_C_mul, coeff_X, hne]
      rw [h0r]; by_contra hne
      have hsum := isHomog_sum_eq_ae hFhom hne
      have hcard : s.support.card = 1 := by
        have hne_s : s ≠ 0 := fun hs0 ↦ by rw [hs0, Finsupp.sum_zero_index] at hsum; omega
        obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hne_s
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
        have hle : s k ≤ ∑ j ∈ s.support, s j :=
          Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk
        rw [Finsupp.sum] at hsum
        have hsub : s.support ⊆ {k} := fun j hj ↦ by
          rw [Finset.mem_singleton]; by_contra hjk
          have hjp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          have h2 : s k + s j ≤ ∑ u ∈ s.support, s u :=
            Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hk hj (Ne.symm hjk)
          omega
        exact Finset.card_eq_one.mpr ⟨k, Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hk)⟩
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
      apply h1s; refine ⟨k, ?_⟩; ext j
      by_cases hjk : j = k
      · subst hjk; rw [Finsupp.sum, hk, Finset.sum_singleton] at hsum; simp [hsum]
      · have hnot : j ∉ s.support := by rw [hk]; simp [hjk]
        simp [hjk, Finsupp.notMem_support_iff.mp hnot]
  have hev (w : Fin 10 → K) : eval w F = ∑ k : Fin 10, f k * w k := by
    rw [hF_eq]; simp
  have h1_e (k : Fin 10) : ∑ r : Fin 10, f r * A10Mat g 1 (e10 k) r = 0 := by
    have := congrArg (MvPolynomial.eval (e10 k)) hF1
    rwa [eval_aeval_A10Poly, map_zero, hev] at this
  have h2_e (k : Fin 10) : ∑ r : Fin 10, f r * A10Mat g 2 (e10 k) r = 0 := by
    have := congrArg (MvPolynomial.eval (e10 k)) hF2
    rwa [eval_aeval_A10Poly, map_zero, hev] at this
  have a0 := h2_e 0; have a1 := h1_e 1; have a2 := h1_e 2; have a3 := h1_e 3
  have a4 := h1_e 4; have a5 := h1_e 5; have a6 := h1_e 6
  have a7 := h1_e 7; have a8 := h1_e 8; have a9 := h1_e 9
  simp [Fin.sum_univ_succ, A10Mat, e10, h0, h1, h2, h3] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have hf0 : f 0 = 0 := a0
  have hf6 : f 6 = 0 := by rw [hf0, zero_add] at a1; simp [h1] at a1; exact a1
  rw [hF_eq]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  fin_cases k <;> simp [hf0, a2, a3, a4, a5, a6, a7, a8, a9, hf6]

/-- **`{1}` Orbit (`g = (0, g₁, 0, 0), g₁ ≠ 0`):** even though NO face is invertible, `Q ≠ 0`
still forces `Q ∈ K[X 4]`, hence `d ≤ 1` and `P ∈ {C α, C α * P1Poly g}`! -/
theorem semiInv_all5_classify_1 [CharZero K] {g : Fin 4 → K}
    (h0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 = 0) (h3 : g 3 = 0)
    {P Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hQ_ne : Q ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q) :
    (∀ i : Fin 5, c i = c 0) ∧
    ((d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g)) := by
  have hQ_MA := Q_isMultiAffine_of_all5 hMA hc hsemi
  have hQ_hom := isHomogeneous_Q_of_all5 hPhom (hc 0) (hsemi 0)
  have hQ_supp (a : Fin 10) (ha : a ≠ 4) : Q.degreeOf a = 0 := by
    refine Q_degreeOf_zero_of_g_zero hc hsemi ?_
    fin_cases a
    · exact Or.inl h0
    · exact Or.inl h0
    · exact Or.inl h0
    · exact Or.inl h0
    · exact absurd rfl ha
    · exact Or.inr h2
    · exact Or.inr h3
    · exact Or.inl h2
    · exact Or.inl h2
    · exact Or.inl h3
  have hd_le1 : d ≤ 1 := by
    have := degreeOf_le_card_of_multiaffine_supp hQ_ne hQ_hom hQ_MA {4} (fun a ha ↦ hQ_supp a (by simpa using ha))
    simpa using this
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · have hPC := isHomogeneous_zero_eq_C_ae hPhom
    have hα : P.coeff 0 ≠ 0 := fun h0' ↦ hQ_ne (by
      have h := hsemi 0; rw [hPC, h0', map_zero, map_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mt C_eq_zero.mp (hc 0)))
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0
      rw [hPC, aeval_C] at hi h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inl ⟨rfl, P.coeff 0, hα, hPC⟩⟩
  · obtain ⟨α, hQ_eq⟩ := eq_deg1_of_supp1 hQ_hom hQ_MA 4 hQ_supp
    have hα : α ≠ 0 := fun h0' ↦ hQ_ne (by rw [hQ_eq, h0', map_zero, zero_mul])
    -- Check `aeval (A10Poly g i) (P1Poly g) = C (g 1 ^ 2) * X 4` on ALL 5 faces!
    have hP1_eval (i : Fin 5) : aeval (A10Poly g i) (P1Poly g) = C (g 1 ^ 2) * X 4 := by
      refine MvPolynomial.funext fun x ↦ ?_
      rw [eval_aeval_A10Poly, eval_P1Poly_eq, map_mul, eval_C, eval_X]
      fin_cases i <;> simp [A10Mat, h0, h2, h3] <;> ring
    have hc12 : c 1 = c 2 := by
      have h1e := congrArg (MvPolynomial.eval (e10 4)) (hsemi 1)
      have hA12 : A10Mat g 1 (e10 4) = A10Mat g 2 (e10 4) := by
        funext k; fin_cases k <;> simp [A10Mat, e10, h0, h2, h3]
      rw [eval_aeval_A10Poly, hA12, ← eval_aeval_A10Poly, hsemi 2] at h1e
      rw [map_mul, eval_C, hQ_eq, map_mul, eval_C, eval_X] at h1e
      simp [e10, hα] at h1e
      exact h1e.symm
    set β : K := c 1 * α / g 1 ^ 2
    have hβ_ne : β ≠ 0 := div_ne_zero (mul_ne_zero (hc 1) hα) (pow_ne_zero 2 h1)
    have hP1_hom : (P1Poly g).IsHomogeneous 1 := by
      unfold P1Poly; refine IsHomogeneous.sum Finset.univ _ _ fun k _ ↦ ?_
      simpa using (isHomogeneous_C (σ := Fin 10) (uCov10 g k)).mul (isHomogeneous_X K k)
    have hdiff0 : P - C β * P1Poly g = 0 := by
      refine common_ker_deg1_g1 h0 h1 h2 h3
        (hPhom.sub (by simpa using (isHomogeneous_C (σ := Fin 10) β).mul hP1_hom)) ?_ ?_
      · rw [map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq, hsemi 1, hP1_eval 1, hQ_eq,
          ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
        have : β * g 1 ^ 2 = c 1 * α := div_mul_cancel₀ _ (pow_ne_zero 2 h1)
        rw [this, sub_self]
      · rw [map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq, hsemi 2, hP1_eval 2, hQ_eq,
          ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, ← hc12]
        have : β * g 1 ^ 2 = c 1 * α := div_mul_cancel₀ _ (pow_ne_zero 2 h1)
        rw [this, sub_self]
    have hP_eq : P = C β * P1Poly g := sub_eq_zero.mp hdiff0
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_A10Poly_P1Poly g i] at hi
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inr ⟨rfl, β, hβ_ne, hP_eq⟩⟩

/-- **`{0, 1}` Orbit (`g = (g₀, g₁, 0, 0), g₀, g₁ ≠ 0`):** `Q ∈ K[X 0, X 1, X 4]`, unconditionally
`d ≤ 1` and `P ∈ {C α, C α * P1Poly g}` (ZERO `g₀ = ±g₁` exceptions!). -/
theorem semiInv_all5_classify_01 [CharZero K] {g : Fin 4 → K}
    (h0 : g 0 ≠ 0) (h1 : g 1 ≠ 0) (h2 : g 2 = 0) (h3 : g 3 = 0)
    {P Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hQ_ne : Q ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q) :
    (∀ i : Fin 5, c i = c 0) ∧
    ((d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g)) := by
  have hQ_MA := Q_isMultiAffine_of_all5 hMA hc hsemi
  have hQ_hom := isHomogeneous_Q_of_all5 hPhom (hc 0) (hsemi 0)
  have hQ_supp (a : Fin 10) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha4 : a ≠ 4) : Q.degreeOf a = 0 := by
    refine Q_degreeOf_zero_of_g_zero hc hsemi ?_
    fin_cases a
    · exact absurd rfl ha0
    · exact absurd rfl ha1
    · exact Or.inr h2
    · exact Or.inr h3
    · exact absurd rfl ha4
    · exact Or.inr h2
    · exact Or.inr h3
    · exact Or.inl h2
    · exact Or.inl h2
    · exact Or.inl h3
  have hd_le3 : d ≤ 3 := by
    have := degreeOf_le_card_of_multiaffine_supp hQ_ne hQ_hom hQ_MA {0, 1, 4} (fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact hQ_supp a ha.1 ha.2.1 ha.2.2)
    have hcard : ({0, 1, 4} : Finset (Fin 10)).card = 3 := by decide
    omega
  have hP_from_Q : P = C (c 0) * aeval (A10InvPoly g 0) Q := by
    have h0' := congrArg (aeval (A10InvPoly g 0)) (hsemi 0)
    rwa [aeval_A10InvPoly_A10Poly_of_face (i := 0) h0, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h0'
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
  · have hPC := isHomogeneous_zero_eq_C_ae hPhom
    have hα : P.coeff 0 ≠ 0 := fun h0' ↦ hQ_ne (by
      have h := hsemi 0; rw [hPC, h0', map_zero, map_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mt C_eq_zero.mp (hc 0)))
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0; rw [hPC, aeval_C] at hi h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inl ⟨rfl, P.coeff 0, hα, hPC⟩⟩
  · obtain ⟨a, b, e, hQ_eq⟩ := eq_deg1_of_supp3 hQ_hom (by decide) (by decide) (by decide) hQ_supp
    have hP_eval (w : Fin 10 → K) : eval w P =
        c 0 * (a * ((w 6 - g 1 * w 0) / g 0) + b * ((w 7 - g 1 * w 0) / g 0) + e * w 0) := by
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, h2, h3]
    have hQ_eval (x : Fin 10 → K) : eval x Q = a * x 0 + b * x 1 + e * x 4 := by
      rw [hQ_eq]; simp
    have hf (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) P = c i * eval x Q := by
      have := congrArg (MvPolynomial.eval x) (hsemi i)
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have f1_0 := hf 1 (e10 0); have f1_1 := hf 1 (e10 1); have f1_4 := hf 1 (e10 4)
    have f2_0 := hf 2 (e10 0); have f2_1 := hf 2 (e10 1); have f2_4 := hf 2 (e10 4)
    simp [hP_eval, hQ_eval, A10Mat, e10, h2, h3] at f1_0 f1_1 f1_4 f2_0 f2_1 f2_4
    have h1_0 : a = (c 1 / c 0) * a := by field_simp [hc 0, h0] at f1_0 ⊢; linear_combination f1_0
    have h1_4 : b * g 1 = (c 1 / c 0) * e * g 0 := by field_simp [hc 0, h0] at f1_4 ⊢; linear_combination f1_4
    have h1_1 : b * g 0 - b * g 1 + e * g 0 = (c 1 / c 0) * b * g 0 := by field_simp [hc 0, h0] at f1_1 ⊢; linear_combination f1_1
    have h2_1 : a * g 1 = (c 2 / c 0) * b * g 0 := by field_simp [hc 0, h0] at f2_1 ⊢; linear_combination f2_1
    have h2_4 : b * g 1 = (c 2 / c 0) * e * g 0 := by field_simp [hc 0, h0] at f2_4 ⊢; linear_combination f2_4
    have ha_ne : a ≠ 0 := by
      intro h0'
      have hb0 : b = 0 := by rw [h0', zero_mul] at h2_1; exact (mul_eq_zero.mp ((mul_eq_zero.mp h2_1.symm).resolve_right h0)).resolve_left (div_ne_zero (hc 2) (hc 0))
      have he0 : e = 0 := by rw [hb0, zero_mul] at h1_4; exact (mul_eq_zero.mp ((mul_eq_zero.mp h1_4.symm).resolve_right h0)).resolve_left (div_ne_zero (hc 1) (hc 0))
      exact hQ_ne (by rw [hQ_eq, h0', hb0, he0]; simp)
    have hc10 : c 1 = c 0 := by
      have : c 1 / c 0 = 1 := mul_right_cancel₀ ha_ne (by linear_combination -h1_0)
      exact (div_eq_one_iff_eq (hc 0)).mp this
    have he_ne : e ≠ 0 := by
      have hb_ne : b ≠ 0 := by
        intro h0'; rw [h0', mul_zero, zero_mul] at h2_1; exact mul_ne_zero ha_ne h1 h2_1
      intro h0'; rw [h0', mul_zero, zero_mul] at h1_4; exact mul_ne_zero hb_ne h1 h1_4
    have hc20 : c 2 = c 0 := by
      rw [hc10, div_self (hc 0), one_mul] at h1_4
      have : c 2 / c 0 = 1 := mul_right_cancel₀ (mul_ne_zero he_ne h0) (by linear_combination h1_4 - h2_4)
      exact (div_eq_one_iff_eq (hc 0)).mp this
    rw [hc10, div_self (hc 0), one_mul] at h1_4 h1_1
    rw [hc20, div_self (hc 0), one_mul] at h2_1
    have hb_eq : b = a * g 1 / g 0 := by field_simp [h0]; linear_combination -h2_1
    have he_eq : e = a * (g 1 / g 0) ^ 2 := by rw [hb_eq] at h1_4; field_simp [h0] at h1_4 ⊢; linear_combination -h1_4
    have hP_eq : P = C (c 0 * a / g 0 ^ 2) * P1Poly g := by
      refine MvPolynomial.funext fun w ↦ ?_
      rw [hP_eval, map_mul, eval_C, eval_P1Poly_eq, hb_eq, he_eq, h2, h3]
      field_simp [hc 0, h0]; ring
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_A10Poly_P1Poly g i] at hi
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inr ⟨rfl, c 0 * a / g 0 ^ 2, div_ne_zero (mul_ne_zero (hc 0) ha_ne) (pow_ne_zero 2 h0), hP_eq⟩⟩
  · -- `d = 2`: `Q = a*x0*x1 + b*x0*x4 + e*x1*x4` → impossible!
    exfalso
    obtain ⟨a, b, e, hQ_eq⟩ := eq_deg2_of_supp3 hQ_hom hQ_MA (by decide) (by decide) (by decide) hQ_supp
    have hP_eval (w : Fin 10 → K) : eval w P =
        c 0 * (a * ((w 6 - g 1 * w 0) / g 0) * ((w 7 - g 1 * w 0) / g 0) +
          b * ((w 6 - g 1 * w 0) / g 0) * w 0 + e * ((w 7 - g 1 * w 0) / g 0) * w 0) := by
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, h2, h3]
    have hQ_eval (x : Fin 10 → K) : eval x Q = a * x 0 * x 1 + b * x 0 * x 4 + e * x 1 * x 4 := by
      rw [hQ_eq]; simp
    -- `w 0 ^ 2` coefficient of `P` vanishes by multiaffinity (`eval (e10 0) P = 0` since `P` is homogeneous deg 2 & MA!):
    have hw0_sq : a * g 1 - b * g 0 - e * g 0 = 0 := by
      have hP0 : eval (e10 0) P = 0 := by
        rw [eval_eq']
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hsum := isHomog_sum_eq_ae hPhom (MvPolynomial.mem_support_iff.mp hs)
        have hle1 : s 0 ≤ 1 := (monomial_le_degreeOf 0 hs).trans (hMA 0)
        have hex : ∃ k : Fin 10, k ≠ 0 ∧ 0 < s k := by
          by_contra hnot; push Not at hnot
          have hsub : s.support ⊆ {0} := fun k hk ↦ by
            rw [Finset.mem_singleton]; by_contra hne
            have := hnot k hne; exact (Finsupp.mem_support_iff.mp hk) (by omega)
          rw [Finsupp.sum, Finset.sum_subset hsub (fun k _ hk ↦ Finsupp.notMem_support_iff.mp hk),
            Finset.sum_singleton] at hsum; omega
        obtain ⟨k, hkne, hkpos⟩ := hex
        have hprod0 : (∏ u : Fin 10, e10 (K := K) 0 u ^ s u) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e10_apply_ae, ite_eq_right hkne, zero_pow (by omega : s k ≠ 0)])
        rw [hprod0, mul_zero]
      rw [hP_eval] at hP0; simp [e10, hc 0] at hP0
      have h0' : (a * g 1 - b * g 0 - e * g 0) * g 1 = 0 := by
        field_simp [h0] at hP0; linear_combination hP0
      exact (mul_eq_zero.mp h0').resolve_right h1
    have hf (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) P = c i * eval x Q := by
      have := congrArg (MvPolynomial.eval x) (hsemi i)
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    -- Extract `x1^2` on face 1, plus `x0*x1`, `x0*x4`, `x1*x4` on faces 1 and 2!
    have f1_1 := hf 1 (e10 1)
    have f1_04 := hf 1 (e10 0 + e10 4)
    have f1_14 := hf 1 (e10 1 + e10 4)
    have f1_01 := hf 1 (e10 0 + e10 1)
    have f2_14 := hf 2 (e10 1 + e10 4)
    have f2_01 := hf 2 (e10 0 + e10 1)
    simp [hP_eval, hQ_eval, A10Mat, e10, Pi.add_apply, h2, h3, hc 0, h0] at f1_1 f1_04 f1_14 f1_01 f2_14 f2_01
    have he_sq : e * (g 0 - g 1) = 0 := by
      rcases f1_1 with h | h
      · rw [h, zero_mul]
      · rw [h, mul_zero]
    have h1_04 : a * g 1 = (c 1 / c 0) * b * g 0 := by
      field_simp [hc 0, h0] at f1_04 ⊢; linear_combination f1_04
    have h2_14 : a * g 1 ^ 2 = (c 2 / c 0) * e * g 0 ^ 2 := by
      field_simp [hc 0, h0] at f2_14 ⊢; linear_combination f2_14
    by_cases hg01 : g 0 = g 1
    · -- `g 0 = g 1`: `b + e = a`, `a = (c1/c0) b`, `a = (c2/c0) e`, plus `e = (c1/c0) e` from `f1_14`!
      have h1_14 : e = (c 1 / c 0) * e := by
        rcases f1_14 with h | h
        · rw [h, div_self (hc 1), one_mul]
        · rw [h, mul_zero]
      have hbe : b + e = a := mul_right_cancel₀ h1 (by rw [hg01] at hw0_sq; linear_combination -hw0_sq)
      have ha_ne : a ≠ 0 := by
        intro h0'
        have hb0 : b = 0 := by rw [h0', zero_mul] at h1_04; exact (mul_eq_zero.mp ((mul_eq_zero.mp h1_04.symm).resolve_right h0)).resolve_left (div_ne_zero (hc 1) (hc 0))
        have he0 : e = 0 := by linear_combination hbe - hb0 + h0'
        exact hQ_ne (by rw [hQ_eq, h0', hb0, he0]; simp)
      have he_ne : e ≠ 0 := by
        intro h0'; rw [h0', mul_zero, zero_mul] at h2_14
        exact mul_ne_zero ha_ne (pow_ne_zero 2 h1) h2_14
      have hc1_1 : c 1 / c 0 = 1 := mul_right_cancel₀ he_ne (by linear_combination -h1_14)
      rw [hc1_1, one_mul, hg01] at h1_04
      have hab : a = b := mul_right_cancel₀ h1 h1_04
      exact he_ne (by linear_combination hbe + hab)
    · have he0 : e = 0 := (mul_eq_zero.mp he_sq).resolve_right (sub_ne_zero.mpr hg01)
      have ha0 : a = 0 := by rw [he0, mul_zero, zero_mul] at h2_14; exact (mul_eq_zero.mp h2_14).resolve_right (pow_ne_zero 2 h1)
      have hb0 : b = 0 := by rw [ha0, he0] at hw0_sq; exact (mul_eq_zero.mp (by linear_combination -hw0_sq : b * g 0 = 0)).resolve_right h0
      exact hQ_ne (by rw [hQ_eq, ha0, hb0, he0]; simp)
  · -- `d = 3`: `Q = α * X 0 * X 1 * X 4` → `eval (e10 0) P = c 0 * α * (g 1 / g 0)^2 ≠ 0`, impossible for MA deg 3!
    exfalso
    obtain ⟨α, hQ_eq⟩ := eq_deg3_of_supp3 hQ_hom hQ_MA (by decide) (by decide) (by decide) hQ_supp
    have hα : α ≠ 0 := fun h0' ↦ hQ_ne (by rw [hQ_eq, h0', map_zero, zero_mul, zero_mul, zero_mul])
    have hP0 : eval (e10 0) P = 0 := by
      rw [eval_eq']
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsum := isHomog_sum_eq_ae hPhom (MvPolynomial.mem_support_iff.mp hs)
      have hle1 : s 0 ≤ 1 := (monomial_le_degreeOf 0 hs).trans (hMA 0)
      have hex : ∃ k : Fin 10, k ≠ 0 ∧ 0 < s k := by
        by_contra hnot; push Not at hnot
        have hsub : s.support ⊆ {0} := fun k hk ↦ by
          rw [Finset.mem_singleton]; by_contra hne
          have := hnot k hne; exact (Finsupp.mem_support_iff.mp hk) (by omega)
        rw [Finsupp.sum, Finset.sum_subset hsub (fun k _ hk ↦ Finsupp.notMem_support_iff.mp hk),
          Finset.sum_singleton] at hsum; omega
      obtain ⟨k, hkne, hkpos⟩ := hex
      have hprod0 : (∏ u : Fin 10, e10 (K := K) 0 u ^ s u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e10_apply_ae, ite_eq_right hkne, zero_pow (by omega : s k ≠ 0)])
      rw [hprod0, mul_zero]
    rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq] at hP0
    simp [A10MatInv, e10, h2, h3, hc 0, hα, h0, h1] at hP0


/-- Helper: a homogeneous multiaffine polynomial of degree `d ≥ 2` vanishes at every standard basis
vector `e10 k`. -/
private theorem eval_e10_eq_zero_of_hom_MA {P : MvPolynomial (Fin 10) K} {d : ℕ} (hd : 2 ≤ d)
    (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1) (k : Fin 10) :
    eval (e10 k) P = 0 := by
  rw [eval_eq']
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hsum := isHomog_sum_eq_ae hPhom (MvPolynomial.mem_support_iff.mp hs)
  have hle1 : s k ≤ 1 := (monomial_le_degreeOf k hs).trans (hMA k)
  have hex : ∃ j : Fin 10, j ≠ k ∧ 0 < s j := by
    by_contra hnot; push Not at hnot
    have hsub : s.support ⊆ {k} := fun j hj ↦ by
      rw [Finset.mem_singleton]; by_contra hne
      have := hnot j hne; exact (Finsupp.mem_support_iff.mp hj) (by omega)
    rw [Finsupp.sum, Finset.sum_subset hsub (fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj),
      Finset.sum_singleton] at hsum; omega
  obtain ⟨j, hjk, hjpos⟩ := hex
  have hprod0 : (∏ u : Fin 10, e10 (K := K) k u ^ s u) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [e10_apply_ae, ite_eq_right hjk, zero_pow (by omega : s j ≠ 0)])
  rw [hprod0, mul_zero]

/-- **`{0, 2}` Orbit (`g = (g₀, 0, g₂, 0), g₀, g₂ ≠ 0`):** `Q ∈ K[X 0, X 2, X 7]`, unconditionally
`d ≤ 1` and `P ∈ {C α, C α * P1Poly g}` (ZERO `g₀ = ±g₂` exceptions!). -/
theorem semiInv_all5_classify_02 [CharZero K] {g : Fin 4 → K}
    (h0 : g 0 ≠ 0) (h1 : g 1 = 0) (h2 : g 2 ≠ 0) (h3 : g 3 = 0)
    {P Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hQ_ne : Q ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q) :
    (∀ i : Fin 5, c i = c 0) ∧
    ((d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g)) := by
  have hQ_MA := Q_isMultiAffine_of_all5 hMA hc hsemi
  have hQ_hom := isHomogeneous_Q_of_all5 hPhom (hc 0) (hsemi 0)
  have hQ_supp (a : Fin 10) (ha0 : a ≠ 0) (ha2 : a ≠ 2) (ha7 : a ≠ 7) : Q.degreeOf a = 0 := by
    refine Q_degreeOf_zero_of_g_zero hc hsemi ?_
    fin_cases a
    · exact absurd rfl ha0
    · exact Or.inr h1
    · exact absurd rfl ha2
    · exact Or.inr h3
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h1
    · exact absurd rfl ha7
    · exact Or.inr h3
    · exact Or.inl h3
  have hd_le3 : d ≤ 3 := by
    have := degreeOf_le_card_of_multiaffine_supp hQ_ne hQ_hom hQ_MA {0, 2, 7} (fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact hQ_supp a ha.1 ha.2.1 ha.2.2)
    have hcard : ({0, 2, 7} : Finset (Fin 10)).card = 3 := by decide
    omega
  have hP_from_Q : P = C (c 0) * aeval (A10InvPoly g 0) Q := by
    have h0' := congrArg (aeval (A10InvPoly g 0)) (hsemi 0)
    rwa [aeval_A10InvPoly_A10Poly_of_face (i := 0) h0, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h0'
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
  · have hPC := isHomogeneous_zero_eq_C_ae hPhom
    have hα : P.coeff 0 ≠ 0 := fun h0' ↦ hQ_ne (by
      have h := hsemi 0; rw [hPC, h0', map_zero, map_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mt C_eq_zero.mp (hc 0)))
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0; rw [hPC, aeval_C] at hi h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inl ⟨rfl, P.coeff 0, hα, hPC⟩⟩
  · obtain ⟨a, b, e, hQ_eq⟩ := eq_deg1_of_supp3 hQ_hom (by decide) (by decide) (by decide) hQ_supp
    have hP_eval (w : Fin 10 → K) : eval w P =
        c 0 * (a * ((w 6 - g 2 * w 1) / g 0) + b * ((w 8 - g 2 * w 3) / g 0) + e * w 3) := by
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, h1, h3]
    have hQ_eval (x : Fin 10 → K) : eval x Q = a * x 0 + b * x 2 + e * x 7 := by
      rw [hQ_eq]; simp
    have hf (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) P = c i * eval x Q := by
      have := congrArg (MvPolynomial.eval x) (hsemi i)
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have f3_1 := hf 3 (e10 1); have f3_4 := hf 3 (e10 4)
    simp [hP_eval, hQ_eval, A10Mat, e10, h1, h3, hc 0] at f3_1 f3_4
    have hb_eq : b = a * g 2 / g 0 := by
      field_simp [h0] at f3_1 ⊢; linear_combination f3_1
    have he_eq : e = b * g 2 / g 0 := by
      field_simp [h0] at f3_4 ⊢; linear_combination f3_4
    have ha_ne : a ≠ 0 := by
      intro h0'
      have hb0 : b = 0 := by rw [hb_eq, h0', zero_mul, zero_div]
      have he0 : e = 0 := by rw [he_eq, hb0, zero_mul, zero_div]
      exact hQ_ne (by rw [hQ_eq, h0', hb0, he0]; simp)
    have hP_eq : P = C (c 0 * a / g 0 ^ 2) * P1Poly g := by
      refine MvPolynomial.funext fun w ↦ ?_
      rw [hP_eval, map_mul, eval_C, eval_P1Poly_eq, he_eq, hb_eq, h1, h3]
      field_simp [hc 0, h0]; ring
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_A10Poly_P1Poly g i] at hi
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inr ⟨rfl, c 0 * a / g 0 ^ 2, div_ne_zero (mul_ne_zero (hc 0) ha_ne) (pow_ne_zero 2 h0), hP_eq⟩⟩
  · -- `d = 2`: `Q = a*x0*x2 + b*x0*x7 + e*x2*x7` → `e = 0` from `e10 3` of `P`, `a = 0` from `face 3 (e10 1)`, `b = 0` from `face 2 (e10 0 + e10 5)`!
    exfalso
    obtain ⟨a, b, e, hQ_eq⟩ := eq_deg2_of_supp3 hQ_hom hQ_MA (by decide) (by decide) (by decide) hQ_supp
    have hP_eval (w : Fin 10 → K) : eval w P =
        c 0 * (a * ((w 6 - g 2 * w 1) / g 0) * ((w 8 - g 2 * w 3) / g 0) +
          b * ((w 6 - g 2 * w 1) / g 0) * w 3 + e * ((w 8 - g 2 * w 3) / g 0) * w 3) := by
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, h1, h3]
    have hQ_eval (x : Fin 10 → K) : eval x Q = a * x 0 * x 2 + b * x 0 * x 7 + e * x 2 * x 7 := by
      rw [hQ_eq]; simp
    have hf (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) P = c i * eval x Q := by
      have := congrArg (MvPolynomial.eval x) (hsemi i)
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have he0 : e = 0 := by
      have hP3 := eval_e10_eq_zero_of_hom_MA (le_refl 2) hPhom hMA 3
      rw [hP_eval] at hP3; simp [e10, hc 0, h0, h2] at hP3; exact hP3
    have ha0 : a = 0 := by
      have f3_1 := hf 3 (e10 1)
      simp [hP_eval, hQ_eval, A10Mat, e10, h1, h3, he0, hc 0, h0, h2] at f3_1; exact f3_1
    have hb0 : b = 0 := by
      have f2_05 := hf 2 (e10 0 + e10 5)
      simp [hP_eval, hQ_eval, A10Mat, e10, Pi.add_apply, h1, h3, he0, ha0, hc 0, h0] at f2_05; exact f2_05
    exact hQ_ne (by rw [hQ_eq, ha0, hb0, he0]; simp)
  · -- `d = 3`: `Q = α*x0*x2*x7`, `eval (e10 1 + e10 3) P` has `w3^2` term → `pderiv 3 (pderiv 3 P) = 0` kills `α`!
    exfalso
    obtain ⟨α, hQ_eq⟩ := eq_deg3_of_supp3 hQ_hom hQ_MA (by decide) (by decide) (by decide) hQ_supp
    have hα : α ≠ 0 := fun h0' ↦ hQ_ne (by rw [hQ_eq, h0', map_zero, zero_mul, zero_mul, zero_mul])
    have hP_eval (w : Fin 10 → K) : eval w P =
        c 0 * (α * ((w 6 - g 2 * w 1) / g 0) * ((w 8 - g 2 * w 3) / g 0) * w 3) := by
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, h1, h3]
    -- Evaluate `P` along `t ↦ e10 6 + t • e10 3` (linear in `t` since `P.degreeOf 3 ≤ 1`!):
    -- `eval (e10 6 + 2 • e10 3) P - 2 * eval (e10 6 + e10 3) P + eval (e10 6) P = 0`!
    have hlin (w : Fin 10 → K) :
        eval (update w 3 2) P - 2 * eval (update w 3 1) P + eval (update w 3 0) P = 0 := by
      have h2 := eval_update_of_degreeOf_le_one (hMA 3) w 2
      have h1' := eval_update_of_degreeOf_le_one (hMA 3) w 1
      have h0' := eval_update_of_degreeOf_le_one (hMA 3) w 0
      linear_combination h2 - 2 * h1' + h0'
    have hspec := hlin (e10 6)
    simp [hP_eval, update, e10_apply_ae] at hspec
    have h0' : (2 : K) * c 0 * α * g 2 = 0 := by
      field_simp [h0] at hspec; first | linear_combination hspec | linear_combination -hspec
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hc 0)) hα) h2 h0'

/-- **`{0, 3}` Orbit (`g = (g₀, 0, 0, g₃), g₀, g₃ ≠ 0`):** `Q ∈ K[X 0, X 3, X 9]`, unconditionally
`d ≤ 1` and `P ∈ {C α, C α * P1Poly g}` (ZERO `g₀ = ±g₃` exceptions!). -/
theorem semiInv_all5_classify_03 [CharZero K] {g : Fin 4 → K}
    (h0 : g 0 ≠ 0) (h1 : g 1 = 0) (h2 : g 2 = 0) (h3 : g 3 ≠ 0)
    {P Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hQ_ne : Q ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q) :
    (∀ i : Fin 5, c i = c 0) ∧
    ((d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g)) := by
  have hQ_MA := Q_isMultiAffine_of_all5 hMA hc hsemi
  have hQ_hom := isHomogeneous_Q_of_all5 hPhom (hc 0) (hsemi 0)
  have hQ_supp (a : Fin 10) (ha0 : a ≠ 0) (ha3 : a ≠ 3) (ha9 : a ≠ 9) : Q.degreeOf a = 0 := by
    refine Q_degreeOf_zero_of_g_zero hc hsemi ?_
    fin_cases a
    · exact absurd rfl ha0
    · exact Or.inr h1
    · exact Or.inr h2
    · exact absurd rfl ha3
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inl h2
    · exact absurd rfl ha9
  have hd_le3 : d ≤ 3 := by
    have := degreeOf_le_card_of_multiaffine_supp hQ_ne hQ_hom hQ_MA {0, 3, 9} (fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact hQ_supp a ha.1 ha.2.1 ha.2.2)
    have hcard : ({0, 3, 9} : Finset (Fin 10)).card = 3 := by decide
    omega
  have hP_from_Q : P = C (c 0) * aeval (A10InvPoly g 0) Q := by
    have h0' := congrArg (aeval (A10InvPoly g 0)) (hsemi 0)
    rwa [aeval_A10InvPoly_A10Poly_of_face (i := 0) h0, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h0'
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
  · have hPC := isHomogeneous_zero_eq_C_ae hPhom
    have hα : P.coeff 0 ≠ 0 := fun h0' ↦ hQ_ne (by
      have h := hsemi 0; rw [hPC, h0', map_zero, map_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mt C_eq_zero.mp (hc 0)))
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0; rw [hPC, aeval_C] at hi h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inl ⟨rfl, P.coeff 0, hα, hPC⟩⟩
  · obtain ⟨a, b, e, hQ_eq⟩ := eq_deg1_of_supp3 hQ_hom (by decide) (by decide) (by decide) hQ_supp
    have hP_eval (w : Fin 10 → K) : eval w P =
        c 0 * (a * ((w 6 - g 3 * w 2) / g 0) + b * ((w 9 - g 3 * w 5) / g 0) + e * w 5) := by
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, h1, h2]
    have hQ_eval (x : Fin 10 → K) : eval x Q = a * x 0 + b * x 3 + e * x 9 := by
      rw [hQ_eq]; simp
    have hf (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) P = c i * eval x Q := by
      have := congrArg (MvPolynomial.eval x) (hsemi i)
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have f4_2 := hf 4 (e10 2); have f4_7 := hf 4 (e10 7)
    simp [hP_eval, hQ_eval, A10Mat, e10, h1, h2, hc 0] at f4_2 f4_7
    have hb_eq : b = a * g 3 / g 0 := by field_simp [h0] at f4_2 ⊢; linear_combination f4_2
    have he_eq : e = b * g 3 / g 0 := by field_simp [h0] at f4_7 ⊢; linear_combination f4_7
    have ha_ne : a ≠ 0 := by
      intro h0'
      have hb0 : b = 0 := by rw [hb_eq, h0', zero_mul, zero_div]
      have he0 : e = 0 := by rw [he_eq, hb0, zero_mul, zero_div]
      exact hQ_ne (by rw [hQ_eq, h0', hb0, he0]; simp)
    have hP_eq : P = C (c 0 * a / g 0 ^ 2) * P1Poly g := by
      refine MvPolynomial.funext fun w ↦ ?_
      rw [hP_eval, map_mul, eval_C, eval_P1Poly_eq, he_eq, hb_eq, h1, h2]
      field_simp [hc 0, h0]; ring
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_A10Poly_P1Poly g i] at hi
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inr ⟨rfl, c 0 * a / g 0 ^ 2, div_ne_zero (mul_ne_zero (hc 0) ha_ne) (pow_ne_zero 2 h0), hP_eq⟩⟩
  · -- `d = 2`: `Q = a*x0*x3 + b*x0*x9 + e*x3*x9` → impossible!
    exfalso
    obtain ⟨a, b, e, hQ_eq⟩ := eq_deg2_of_supp3 hQ_hom hQ_MA (by decide) (by decide) (by decide) hQ_supp
    have hP_eval (w : Fin 10 → K) : eval w P =
        c 0 * (a * ((w 6 - g 3 * w 2) / g 0) * ((w 9 - g 3 * w 5) / g 0) +
          b * ((w 6 - g 3 * w 2) / g 0) * w 5 + e * ((w 9 - g 3 * w 5) / g 0) * w 5) := by
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, h1, h2]
    have hQ_eval (x : Fin 10 → K) : eval x Q = a * x 0 * x 3 + b * x 0 * x 9 + e * x 3 * x 9 := by
      rw [hQ_eq]; simp
    have hf (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) P = c i * eval x Q := by
      have := congrArg (MvPolynomial.eval x) (hsemi i)
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have he0 : e = 0 := by
      have hP5 := eval_e10_eq_zero_of_hom_MA (le_refl 2) hPhom hMA 5
      rw [hP_eval] at hP5; simp [e10, hc 0, h0, h3] at hP5; exact hP5
    have ha0 : a = 0 := by
      have f4_2 := hf 4 (e10 2)
      simp [hP_eval, hQ_eval, A10Mat, e10, h1, h2, he0, hc 0, h0, h3] at f4_2; exact f4_2
    have hb0 : b = 0 := by
      have f3_08 := hf 3 (e10 0 + e10 8)
      simp [hP_eval, hQ_eval, A10Mat, e10, Pi.add_apply, h1, h2, he0, ha0, hc 0, h0] at f3_08; exact f3_08
    exact hQ_ne (by rw [hQ_eq, ha0, hb0, he0]; simp)
  · -- `d = 3`: `Q = α*x0*x3*x9` → linear-in-`w 5` check kills `α`!
    exfalso
    obtain ⟨α, hQ_eq⟩ := eq_deg3_of_supp3 hQ_hom hQ_MA (by decide) (by decide) (by decide) hQ_supp
    have hα : α ≠ 0 := fun h0' ↦ hQ_ne (by rw [hQ_eq, h0', map_zero, zero_mul, zero_mul, zero_mul])
    have hP_eval (w : Fin 10 → K) : eval w P =
        c 0 * (α * ((w 6 - g 3 * w 2) / g 0) * ((w 9 - g 3 * w 5) / g 0) * w 5) := by
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, h1, h2]
    have hlin (w : Fin 10 → K) :
        eval (update w 5 2) P - 2 * eval (update w 5 1) P + eval (update w 5 0) P = 0 := by
      have h2' := eval_update_of_degreeOf_le_one (hMA 5) w 2
      have h1' := eval_update_of_degreeOf_le_one (hMA 5) w 1
      have h0' := eval_update_of_degreeOf_le_one (hMA 5) w 0
      linear_combination h2' - 2 * h1' + h0'
    have hspec := hlin (e10 6)
    simp [hP_eval, update, e10_apply_ae] at hspec
    have h0' : (2 : K) * c 0 * α * g 3 = 0 := by
      field_simp [h0] at hspec; first | linear_combination hspec | linear_combination -hspec
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hc 0)) hα) h3 h0'

/-- **`{1, 2}` Orbit (`g = (0, g₁, g₂, 0), g₁, g₂ ≠ 0`):** `Q ∈ K[X 4, X 5, X 7]`, face 2 is
invertible, unconditionally `d ≤ 1` and `P ∈ {C α, C α * P1Poly g}` (ZERO `g₁ = ±g₂` exceptions!). -/
theorem semiInv_all5_classify_12 [CharZero K] {g : Fin 4 → K}
    (h0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 = 0)
    {P Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hQ_ne : Q ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q) :
    (∀ i : Fin 5, c i = c 0) ∧
    ((d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g)) := by
  have hinv2 : A10FaceInv g 2 := ⟨h1, h2⟩
  have hQ_MA := Q_isMultiAffine_of_all5 hMA hc hsemi
  have hQ_hom := isHomogeneous_Q_of_all5 hPhom (hc 0) (hsemi 0)
  have hQ_supp (a : Fin 10) (ha4 : a ≠ 4) (ha5 : a ≠ 5) (ha7 : a ≠ 7) : Q.degreeOf a = 0 := by
    refine Q_degreeOf_zero_of_g_zero hc hsemi ?_
    fin_cases a
    · exact Or.inl h0
    · exact Or.inl h0
    · exact Or.inl h0
    · exact Or.inl h0
    · exact absurd rfl ha4
    · exact absurd rfl ha5
    · exact Or.inr h3
    · exact absurd rfl ha7
    · exact Or.inr h3
    · exact Or.inl h3
  have hd_le3 : d ≤ 3 := by
    have := degreeOf_le_card_of_multiaffine_supp hQ_ne hQ_hom hQ_MA {4, 5, 7} (fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact hQ_supp a ha.1 ha.2.1 ha.2.2)
    have hcard : ({4, 5, 7} : Finset (Fin 10)).card = 3 := by decide
    omega
  have hP_from_Q : P = C (c 2) * aeval (A10InvPoly g 2) Q := by
    have h2' := congrArg (aeval (A10InvPoly g 2)) (hsemi 2)
    rwa [aeval_A10InvPoly_A10Poly_of_face hinv2, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h2'
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
  · have hPC := isHomogeneous_zero_eq_C_ae hPhom
    have hα : P.coeff 0 ≠ 0 := fun h0' ↦ hQ_ne (by
      have h := hsemi 0; rw [hPC, h0', map_zero, map_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mt C_eq_zero.mp (hc 0)))
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0; rw [hPC, aeval_C] at hi h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inl ⟨rfl, P.coeff 0, hα, hPC⟩⟩
  · obtain ⟨a, b, e, hQ_eq⟩ := eq_deg1_of_supp3 hQ_hom (by decide) (by decide) (by decide) hQ_supp
    have hP_eval (w : Fin 10 → K) : eval w P =
        c 2 * (a * ((w 7 - g 2 * w 3) / g 1) + b * w 3 + e * ((w 8 - g 1 * w 3) / g 2)) := by
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, h0, h3]
    have hQ_eval (x : Fin 10 → K) : eval x Q = a * x 4 + b * x 5 + e * x 7 := by
      rw [hQ_eq]; simp
    have hf (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) P = c i * eval x Q := by
      have := congrArg (MvPolynomial.eval x) (hsemi i)
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have f0_4 := hf 0 (e10 4); have f0_5 := hf 0 (e10 5); have f0_7 := hf 0 (e10 7)
    have f3_5 := hf 3 (e10 5); have f3_7 := hf 3 (e10 7)
    simp [hP_eval, hQ_eval, A10Mat, e10, h0, h3] at f0_4 f0_5 f0_7 f3_5 f3_7
    have h0_4 : a = (c 0 / c 2) * a := by field_simp [hc 2, h1, h2] at f0_4 ⊢; linear_combination f0_4
    have h0_5 : e * g 1 = (c 0 / c 2) * b * g 2 := by field_simp [hc 2, h1, h2] at f0_5 ⊢; linear_combination f0_5
    have h3_5 : a * g 2 = (c 3 / c 2) * b * g 1 := by field_simp [hc 2, h1, h2] at f3_5 ⊢; linear_combination f3_5
    have h3_7 : e = (c 3 / c 2) * e := by field_simp [hc 2, h1, h2] at f3_7 ⊢; linear_combination f3_7
    have ha_ne : a ≠ 0 := by
      intro h0'
      have hb0 : b = 0 := by rw [h0', zero_mul] at h3_5; exact (mul_eq_zero.mp ((mul_eq_zero.mp h3_5.symm).resolve_right h1)).resolve_left (div_ne_zero (hc 3) (hc 2))
      have he0 : e = 0 := by rw [hb0, mul_zero, zero_mul] at h0_5; exact (mul_eq_zero.mp h0_5).resolve_right h1
      exact hQ_ne (by rw [hQ_eq, h0', hb0, he0]; simp)
    have hc02 : c 0 = c 2 := by
      have : c 0 / c 2 = 1 := mul_right_cancel₀ ha_ne (by linear_combination -h0_4)
      exact (div_eq_one_iff_eq (hc 2)).mp this
    have he_ne : e ≠ 0 := by
      have hb_ne : b ≠ 0 := by
        intro h0'; rw [h0', mul_zero, zero_mul] at h3_5; exact mul_ne_zero ha_ne h2 h3_5
      intro h0'; rw [h0', zero_mul] at h0_5
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (hc 0) (hc 2)) hb_ne) h2 h0_5.symm
    have hc32 : c 3 = c 2 := by
      have : c 3 / c 2 = 1 := mul_right_cancel₀ he_ne (by linear_combination -h3_7)
      exact (div_eq_one_iff_eq (hc 2)).mp this
    rw [hc02, div_self (hc 2), one_mul] at h0_5
    rw [hc32, div_self (hc 2), one_mul] at h3_5
    have hb_eq : b = a * g 2 / g 1 := by field_simp [h1]; linear_combination -h3_5
    have he_eq : e = a * (g 2 / g 1) ^ 2 := by rw [hb_eq] at h0_5; field_simp [h1] at h0_5 ⊢; linear_combination h0_5
    have hP_eq : P = C (c 2 * a / g 1 ^ 2) * P1Poly g := by
      refine MvPolynomial.funext fun w ↦ ?_
      rw [hP_eval, map_mul, eval_C, eval_P1Poly_eq, hb_eq, he_eq, h0, h3]
      field_simp [hc 2, h1, h2]; ring
    have hci (i : Fin 5) : c i = c 0 := by
      have hi := hsemi i; have h0' := hsemi 0
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_A10Poly_P1Poly g i] at hi
      rw [hP_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h0'
      have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0' - hi
      exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
    exact ⟨hci, Or.inr ⟨rfl, c 2 * a / g 1 ^ 2, div_ne_zero (mul_ne_zero (hc 2) ha_ne) (pow_ne_zero 2 h1), hP_eq⟩⟩
  · -- `d = 2`: `Q = a*x4*x5 + b*x4*x7 + e*x5*x7` → impossible!
    exfalso
    obtain ⟨a, b, e, hQ_eq⟩ := eq_deg2_of_supp3 hQ_hom hQ_MA (by decide) (by decide) (by decide) hQ_supp
    have hP_eval (w : Fin 10 → K) : eval w P =
        c 2 * (a * ((w 7 - g 2 * w 3) / g 1) * w 3 +
          b * ((w 7 - g 2 * w 3) / g 1) * ((w 8 - g 1 * w 3) / g 2) +
          e * w 3 * ((w 8 - g 1 * w 3) / g 2)) := by
      rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq]
      simp [A10MatInv, h0, h3]
    have hQ_eval (x : Fin 10 → K) : eval x Q = a * x 4 * x 5 + b * x 4 * x 7 + e * x 5 * x 7 := by
      rw [hQ_eq]; simp
    have hw3_sq : a * g 2 ^ 2 - b * g 1 * g 2 + e * g 1 ^ 2 = 0 := by
      have hP3 := eval_e10_eq_zero_of_hom_MA (le_refl 2) hPhom hMA 3
      rw [hP_eval] at hP3; simp [e10, hc 2] at hP3
      field_simp [h1, h2] at hP3; linear_combination -hP3
    have hf (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) P = c i * eval x Q := by
      have := congrArg (MvPolynomial.eval x) (hsemi i)
      simpa only [eval_aeval_A10Poly, map_mul, eval_C] using this
    have f0_7 := hf 0 (e10 7); have f3_4 := hf 3 (e10 4)
    have f0_45 := hf 0 (e10 4 + e10 5); have f0_57 := hf 0 (e10 5 + e10 7)
    have f3_57 := hf 3 (e10 5 + e10 7)
    simp [hP_eval, hQ_eval, A10Mat, e10, Pi.add_apply, h0, h3, hc 2, h1, h2] at f0_7 f3_4 f0_45 f0_57 f3_57
    have he_sq : e * (g 2 - g 1) = 0 := by
      rcases f0_7 with h | h
      · rw [h, zero_mul]
      · rw [h, mul_zero]
    have ha_sq : a * (g 1 - g 2) = 0 := by
      rcases f3_4 with h | h
      · rw [h, zero_mul]
      · rw [h, mul_zero]
    by_cases hg12 : g 1 = g 2
    · have h0_45 : b = (c 0 / c 2) * a := by
        rw [hg12] at f0_45; field_simp [hc 2, h2] at f0_45 ⊢; linear_combination f0_45
      have h0_57 : e = (c 0 / c 2) * e := by
        rcases f0_57 with h | h
        · rw [h, div_self (hc 0), one_mul]
        · rw [h, mul_zero]
      have h3_57 : b = (c 3 / c 2) * e := by
        rw [hg12] at f3_57; field_simp [hc 2, h2] at f3_57 ⊢; linear_combination f3_57
      have hbe : b = a + e := by
        have h' : (a - b + e) * g 2 ^ 2 = 0 := by rw [hg12] at hw3_sq; linear_combination hw3_sq
        have h0' := (mul_eq_zero.mp h').resolve_right (pow_ne_zero 2 h2)
        linear_combination -h0'
      have he_ne : e ≠ 0 := by
        intro h0'
        have hb0 : b = 0 := by rw [h0', mul_zero] at h3_57; exact h3_57
        have ha0 : a = 0 := by linear_combination -hbe + hb0 - h0'
        exact hQ_ne (by rw [hQ_eq, ha0, hb0, h0']; simp)
      have hc0_1 : c 0 / c 2 = 1 := mul_right_cancel₀ he_ne (by linear_combination -h0_57)
      rw [hc0_1, one_mul] at h0_45
      exact he_ne (by linear_combination h0_45 - hbe)
    · have ha0 : a = 0 := (mul_eq_zero.mp ha_sq).resolve_right (sub_ne_zero.mpr hg12)
      have he0 : e = 0 := (mul_eq_zero.mp he_sq).resolve_right (sub_ne_zero.mpr (Ne.symm hg12))
      have hb0 : b = 0 := by
        rw [ha0, he0] at hw3_sq
        exact (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hw3_sq : b * g 1 * g 2 = 0)).resolve_right h2)).resolve_right h1
      exact hQ_ne (by rw [hQ_eq, ha0, hb0, he0]; simp)
  · -- `d = 3`: `Q = α*x4*x5*x7`, `eval (e10 3) P = c 2 * α ≠ 0`!
    exfalso
    obtain ⟨α, hQ_eq⟩ := eq_deg3_of_supp3 hQ_hom hQ_MA (by decide) (by decide) (by decide) hQ_supp
    have hα : α ≠ 0 := fun h0' ↦ hQ_ne (by rw [hQ_eq, h0', map_zero, zero_mul, zero_mul, zero_mul])
    have hP3 := eval_e10_eq_zero_of_hom_MA (by omega : 2 ≤ 3) hPhom hMA 3
    rw [hP_from_Q, map_mul, eval_C, eval_aeval_A10InvPoly, hQ_eq] at hP3
    simp [A10MatInv, e10, h0, h3, hc 2, hα, h1, h2] at hP3

/-! ### Section 5: Universal `[all5]` Multiaffine Semi-Invariant Rigidity (ALL 15 Nonzero `g`-Supports!) -/

/-- Helper to transfer an `[all5]` semi-invariant classification across `revDir10` (`g ↔ revG g`). -/
private theorem all5_semiInv_revDir [Infinite K] {g : Fin 4 → K}
    {P Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hQ_ne : Q ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q) :
    let P' := MvPolynomial.rename revW23 P
    let Q' := MvPolynomial.rename revEdge Q
    let c' : Fin 5 → K := fun i ↦ c (Fin.rev i)
    Q' ≠ 0 ∧ P'.IsHomogeneous d ∧ (∀ k : Fin 10, P'.degreeOf k ≤ 1) ∧
    (∀ i : Fin 5, c' i ≠ 0) ∧
    (∀ i : Fin 5, aeval (A10Poly (revG g) i) P' = C (c' i) * Q') := by
  refine ⟨?_, ?_, ?_, fun i ↦ hc (Fin.rev i), fun i ↦ ?_⟩
  · intro h0; exact hQ_ne (MvPolynomial.rename_injective revEdge revEdge_injective (h0.trans (map_zero _).symm))
  · intro s hs
    have ht : (s.comapDomain revW23 revW23_injective.injOn).mapDomain revW23 = s :=
      Finsupp.mapDomain_comapDomain revW23 revW23_injective s (fun v _ ↦ ⟨revW23 v, revW23_involutive v⟩)
    rw [← ht, coeff_rename_mapDomain revW23 revW23_injective] at hs
    have hdeg := hPhom hs
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg ⊢
    have hsum := Equiv.sum_comp (Equiv.ofBijective revW23 revW23_involutive.bijective) (fun v ↦ s v)
    simpa [Finsupp.comapDomain_apply] using hsum.symm.trans hdeg
  · intro k
    have h1 : (MvPolynomial.rename revW23 P).degreeOf k = P.degreeOf (revW23 k) := by
      have := MvPolynomial.degreeOf_rename_of_injective (p := P) revW23_injective (revW23 k)
      rwa [revW23_involutive k] at this
    rw [h1]; exact hMA (revW23 k)
  · have h := aeval_A10Poly_rename_revW23 g (Fin.rev i) P
    rw [Fin.rev_rev] at h
    rw [h, hsemi (Fin.rev i), map_mul, rename_C]

/-- **HEADLINE UNIVERSAL `[all5]` RIGIDITY THEOREM (ALL 15 Nonzero `g`-Supports, ZERO Genericity
Certificates Needed!):**
For ANY `g : Fin 4 → K` with `g ≠ 0` (`∃ q, g q ≠ 0`), ANY homogeneous degree-`d` multiaffine
`P : MvPolynomial (Fin 10) K` and NONZERO `Q : MvPolynomial (Fin 10) K` satisfying
`∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q` (`∀ i, c i ≠ 0`):
1. `∀ i : Fin 5, c i = c 0` (the character is ALWAYS trivial!), AND
2. `P` is ONE of:
   - `d = 0`: `C α` (`α ≠ 0`),
   - `d = 1`: `C α * P1Poly g` (`α ≠ 0`),
   - `d = 2` on one of the **6 explicit 1-parameter rays** (4 `revDir` orbits):
     * `g = (g₀, g₀, g₀, g₀)` → `C α * P2Poly g₀`,
     * `g = (g₀, -g₀, g₀, -g₀)` → `C α * P2AltPoly g₀`,
     * `g = (0, g₁, ε * g₁, g₁)` (`ε ∈ {1, -1}`) → `C α * E2PolyN0 g₁ ε`,
     * `g = (g₀, ε * g₀, g₀, 0)` (`ε ∈ {1, -1}`) → `C α * E2PolyN3 g₀ ε`!
In particular, **`d ≥ 3` is IMPOSSIBLE for every nonzero `g : Fin 4 → K`**! -/
theorem multiaffine_A10_all5_classify [CharZero K] {g : Fin 4 → K} (hg_ne : ∃ q : Fin 4, g q ≠ 0)
    {P Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (hQ_ne : Q ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hc : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * Q) :
    (∀ i : Fin 5, c i = c 0) ∧
    ((d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨
     (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) ∨
     (d = 2 ∧ g 0 ≠ 0 ∧ g 1 = g 0 ∧ g 2 = g 0 ∧ g 3 = g 0 ∧
       ∃ α : K, α ≠ 0 ∧ P = C α * P2Poly (g 0)) ∨
     (d = 2 ∧ g 0 ≠ 0 ∧ g 1 = -g 0 ∧ g 2 = g 0 ∧ g 3 = -g 0 ∧
       ∃ α : K, α ≠ 0 ∧ P = C α * P2AltPoly (g 0)) ∨
     (d = 2 ∧ g 0 = 0 ∧ g 1 ≠ 0 ∧ ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1 ∧
       ∃ α : K, α ≠ 0 ∧ P = C α * E2PolyN0 (g 1) ε) ∨
     (d = 2 ∧ g 3 = 0 ∧ g 0 ≠ 0 ∧ ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ g 1 = ε * g 0 ∧ g 2 = g 0 ∧
       ∃ α : K, α ≠ 0 ∧ P = C α * E2PolyN3 (g 0) ε)) := by
  -- Helper: once `P` is classified into one of the 6 forms, `c i = c 0` follows automatically!
  have htriv_c {F : MvPolynomial (Fin 10) K} (hinv : ∀ i : Fin 5, aeval (A10Poly g i) F = aeval (A10Poly g 0) F)
      (hPF : P = F) : ∀ i : Fin 5, c i = c 0 := fun i ↦ by
    have hi := hsemi i; have h0 := hsemi 0
    rw [hPF, hinv i] at hi; rw [hPF] at h0
    have hdiff : C (c i - c 0) * Q = 0 := by rw [map_sub]; linear_combination h0 - hi
    exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ_ne))
  have hP_ne : P ≠ 0 := fun h0 ↦ hQ_ne (by
    have h := hsemi 0; rw [h0, map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (mt C_eq_zero.mp (hc 0)))
  have hsemi0 (i : Fin 5) : aeval (A10Poly g i) P = C (c i / c 0) * aeval (A10Poly g 0) P := by
    rw [hsemi i, hsemi 0, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (hc 0)]
  -- Exhaustive 16-case split on `(g 0 = 0, g 1 = 0, g 2 = 0, g 3 = 0)`!
  by_cases hg0 : g 0 = 0 <;> by_cases hg1 : g 1 = 0 <;> by_cases hg2 : g 2 = 0 <;> by_cases hg3 : g 3 = 0
  · -- `0000`: contradicts `hg_ne`!
    exfalso; obtain ⟨q, hq⟩ := hg_ne; fin_cases q <;> exact hq ‹_›
  · -- `{3}`: `revDir` of `{0}`!
    obtain ⟨hQ', hP', hMA', hc', hsemi'⟩ := all5_semiInv_revDir hQ_ne hPhom hMA hc hsemi
    obtain ⟨hcc', hcls'⟩ := semiInv_all5_classify_0 (g := revG g) hg3 hg2 hg1 hg0 hQ' hP' hMA' hc' hsemi'
    have hci : ∀ i : Fin 5, c i = c 0 := fun i ↦ by
      have h1 := hcc' (Fin.rev i); have h2 := hcc' 4
      simp only [Fin.rev_rev] at h1
      have h4 : Fin.rev (4 : Fin 5) = 0 := by decide
      rw [h4] at h2; exact h1.trans h2.symm
    refine ⟨hci, ?_⟩
    rcases hcls' with ⟨hd0, α, hα, hPeq⟩ | ⟨hd1, α, hα, hPeq⟩
    · refine Or.inl ⟨hd0, α, hα, ?_⟩
      have h := congrArg (MvPolynomial.rename revW23) hPeq
      rw [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id, rename_C] at h
      exact h
    · refine Or.inr (Or.inl ⟨hd1, α, hα, ?_⟩)
      have h := congrArg (MvPolynomial.rename revW23) hPeq
      rw [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id,
        map_mul, rename_C, rename_revW23_P1Poly, revG_involutive] at h
      exact h
  · -- `{2}`: `revDir` of `{1}`!
    obtain ⟨hQ', hP', hMA', hc', hsemi'⟩ := all5_semiInv_revDir hQ_ne hPhom hMA hc hsemi
    obtain ⟨hcc', hcls'⟩ := semiInv_all5_classify_1 (g := revG g) hg3 hg2 hg1 hg0 hQ' hP' hMA' hc' hsemi'
    have hci : ∀ i : Fin 5, c i = c 0 := fun i ↦ by
      have h1 := hcc' (Fin.rev i); have h2 := hcc' 4
      simp only [Fin.rev_rev] at h1
      have h4 : Fin.rev (4 : Fin 5) = 0 := by decide
      rw [h4] at h2; exact h1.trans h2.symm
    refine ⟨hci, ?_⟩
    rcases hcls' with ⟨hd0, α, hα, hPeq⟩ | ⟨hd1, α, hα, hPeq⟩
    · refine Or.inl ⟨hd0, α, hα, ?_⟩
      have h := congrArg (MvPolynomial.rename revW23) hPeq
      rw [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id, rename_C] at h
      exact h
    · refine Or.inr (Or.inl ⟨hd1, α, hα, ?_⟩)
      have h := congrArg (MvPolynomial.rename revW23) hPeq
      rw [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id,
        map_mul, rename_C, rename_revW23_P1Poly, revG_involutive] at h
      exact h
  · -- `{2, 3}`: `revDir` of `{0, 1}`!
    obtain ⟨hQ', hP', hMA', hc', hsemi'⟩ := all5_semiInv_revDir hQ_ne hPhom hMA hc hsemi
    obtain ⟨hcc', hcls'⟩ := semiInv_all5_classify_01 (g := revG g) hg3 hg2 hg1 hg0 hQ' hP' hMA' hc' hsemi'
    have hci : ∀ i : Fin 5, c i = c 0 := fun i ↦ by
      have h1 := hcc' (Fin.rev i); have h2 := hcc' 4
      simp only [Fin.rev_rev] at h1
      have h4 : Fin.rev (4 : Fin 5) = 0 := by decide
      rw [h4] at h2; exact h1.trans h2.symm
    refine ⟨hci, ?_⟩
    rcases hcls' with ⟨hd0, α, hα, hPeq⟩ | ⟨hd1, α, hα, hPeq⟩
    · refine Or.inl ⟨hd0, α, hα, ?_⟩
      have h := congrArg (MvPolynomial.rename revW23) hPeq
      rw [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id, rename_C] at h
      exact h
    · refine Or.inr (Or.inl ⟨hd1, α, hα, ?_⟩)
      have h := congrArg (MvPolynomial.rename revW23) hPeq
      rw [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id,
        map_mul, rename_C, rename_revW23_P1Poly, revG_involutive] at h
      exact h
  · -- `{1}`: direct!
    obtain ⟨hci, hcls⟩ := semiInv_all5_classify_1 hg0 hg1 hg2 hg3 hQ_ne hPhom hMA hc hsemi
    exact ⟨hci, hcls.imp_right Or.inl⟩
  · -- `{1, 3}`: `revDir` of `{0, 2}`!
    obtain ⟨hQ', hP', hMA', hc', hsemi'⟩ := all5_semiInv_revDir hQ_ne hPhom hMA hc hsemi
    obtain ⟨hcc', hcls'⟩ := semiInv_all5_classify_02 (g := revG g) hg3 hg2 hg1 hg0 hQ' hP' hMA' hc' hsemi'
    have hci : ∀ i : Fin 5, c i = c 0 := fun i ↦ by
      have h1 := hcc' (Fin.rev i); have h2 := hcc' 4
      simp only [Fin.rev_rev] at h1
      have h4 : Fin.rev (4 : Fin 5) = 0 := by decide
      rw [h4] at h2; exact h1.trans h2.symm
    refine ⟨hci, ?_⟩
    rcases hcls' with ⟨hd0, α, hα, hPeq⟩ | ⟨hd1, α, hα, hPeq⟩
    · refine Or.inl ⟨hd0, α, hα, ?_⟩
      have h := congrArg (MvPolynomial.rename revW23) hPeq
      rw [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id, rename_C] at h
      exact h
    · refine Or.inr (Or.inl ⟨hd1, α, hα, ?_⟩)
      have h := congrArg (MvPolynomial.rename revW23) hPeq
      rw [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id,
        map_mul, rename_C, rename_revW23_P1Poly, revG_involutive] at h
      exact h
  · -- `{1, 2}`: direct!
    obtain ⟨hci, hcls⟩ := semiInv_all5_classify_12 hg0 hg1 hg2 hg3 hQ_ne hPhom hMA hc hsemi
    exact ⟨hci, hcls.imp_right Or.inl⟩
  · -- `{1, 2, 3}`: direct!
    obtain ⟨hci, hcls⟩ := semiInv_all5_classify_123 hg0 hg1 hg2 hg3 hQ_ne hPhom hMA hc hsemi
    refine ⟨hci, ?_⟩
    rcases hcls with h0' | h1' | ⟨hd2, ε, hε, hg2', hg3', α, hα, hPeq⟩
    · exact Or.inl h0'
    · exact Or.inr (Or.inl h1')
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd2, hg0, hg1, ε, hε, hg2', hg3', α, hα, hPeq⟩))))
  · -- `{0}`: direct!
    obtain ⟨hci, hcls⟩ := semiInv_all5_classify_0 hg0 hg1 hg2 hg3 hQ_ne hPhom hMA hc hsemi
    exact ⟨hci, hcls.imp_right Or.inl⟩
  · -- `{0, 3}`: direct!
    obtain ⟨hci, hcls⟩ := semiInv_all5_classify_03 hg0 hg1 hg2 hg3 hQ_ne hPhom hMA hc hsemi
    exact ⟨hci, hcls.imp_right Or.inl⟩
  · -- `{0, 2}`: direct!
    obtain ⟨hci, hcls⟩ := semiInv_all5_classify_02 hg0 hg1 hg2 hg3 hQ_ne hPhom hMA hc hsemi
    exact ⟨hci, hcls.imp_right Or.inl⟩
  · -- `{0, 2, 3}`: direct dispatch to committed `multiaffine_gamma_semiInv_classify_n1`!
    rcases multiaffine_gamma_semiInv_classify_n1 hg1 hg0 hg2 hg3 hP_ne hPhom hMA
      (div_ne_zero (hc 0) (hc 0)) (div_ne_zero (hc 3) (hc 0)) (div_ne_zero (hc 4) (hc 0)) hsemi0 with
      ⟨hd0, α, hα, hPeq⟩ | ⟨hd1, α, hα, hPeq⟩
    · exact ⟨htriv_c (fun _ ↦ by simp) hPeq, Or.inl ⟨hd0, α, hα, hPeq⟩⟩
    · exact ⟨htriv_c (fun i ↦ by rw [map_mul, map_mul, aeval_C, aeval_C, aeval_A10Poly_P1Poly g i]) hPeq, Or.inr (Or.inl ⟨hd1, α, hα, hPeq⟩)⟩
  · -- `{0, 1}`: direct!
    obtain ⟨hci, hcls⟩ := semiInv_all5_classify_01 hg0 hg1 hg2 hg3 hQ_ne hPhom hMA hc hsemi
    exact ⟨hci, hcls.imp_right Or.inl⟩
  · -- `{0, 1, 3}`: `revDir` of `{0, 2, 3}`!
    obtain ⟨hQ', hP', hMA', hc', hsemi'⟩ := all5_semiInv_revDir hQ_ne hPhom hMA hc hsemi
    have hP'_ne : MvPolynomial.rename revW23 P ≠ 0 := fun h0 ↦
      hP_ne (MvPolynomial.rename_injective revW23 revW23_injective (h0.trans (map_zero _).symm))
    have hsemi0' (i : Fin 5) : aeval (A10Poly (revG g) i) (MvPolynomial.rename revW23 P) =
        C (c (Fin.rev i) / c (Fin.rev 0)) * aeval (A10Poly (revG g) 0) (MvPolynomial.rename revW23 P) := by
      rw [hsemi' i, hsemi' 0, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (hc' 0)]
    rcases multiaffine_gamma_semiInv_classify_n1 (g := revG g) hg2 hg3 hg1 hg0 hP'_ne hP' hMA'
      (div_ne_zero (hc' 0) (hc' 0)) (div_ne_zero (hc' 3) (hc' 0)) (div_ne_zero (hc' 4) (hc' 0)) hsemi0' with
      ⟨hd0, α, hα, hPeq⟩ | ⟨hd1, α, hα, hPeq⟩
    · have hPeq' : P = C α := by
        have h := congrArg (MvPolynomial.rename revW23) hPeq
        rwa [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id, rename_C] at h
      exact ⟨htriv_c (fun _ ↦ by simp) hPeq', Or.inl ⟨hd0, α, hα, hPeq'⟩⟩
    · have hPeq' : P = C α * P1Poly g := by
        have h := congrArg (MvPolynomial.rename revW23) hPeq
        rwa [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id,
          map_mul, rename_C, rename_revW23_P1Poly, revG_involutive] at h
      exact ⟨htriv_c (fun i ↦ by rw [map_mul, map_mul, aeval_C, aeval_C, aeval_A10Poly_P1Poly g i]) hPeq', Or.inr (Or.inl ⟨hd1, α, hα, hPeq'⟩)⟩
  · -- `{0, 1, 2}`: `revDir` of `{1, 2, 3}`!
    obtain ⟨hQ', hP', hMA', hc', hsemi'⟩ := all5_semiInv_revDir hQ_ne hPhom hMA hc hsemi
    obtain ⟨hcc', hcls'⟩ := semiInv_all5_classify_123 (g := revG g) hg3 hg2 hg1 hg0 hQ' hP' hMA' hc' hsemi'
    have hci : ∀ i : Fin 5, c i = c 0 := fun i ↦ by
      have h1 := hcc' (Fin.rev i); have h2 := hcc' 4
      simp only [Fin.rev_rev] at h1
      have h4 : Fin.rev (4 : Fin 5) = 0 := by decide
      rw [h4] at h2; exact h1.trans h2.symm
    refine ⟨hci, ?_⟩
    rcases hcls' with ⟨hd0, α, hα, hPeq⟩ | ⟨hd1, α, hα, hPeq⟩ | ⟨hd2, ε, hε, hg2', hg3', α, hα, hPeq⟩
    · refine Or.inl ⟨hd0, α, hα, ?_⟩
      have h := congrArg (MvPolynomial.rename revW23) hPeq
      rwa [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id, rename_C] at h
    · refine Or.inr (Or.inl ⟨hd1, α, hα, ?_⟩)
      have h := congrArg (MvPolynomial.rename revW23) hPeq
      rwa [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id,
        map_mul, rename_C, rename_revW23_P1Poly, revG_involutive] at h
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd2, hg3, hg0, ε, hε, ?_, ?_, α, hα, ?_⟩))))
      · have h20 : g 2 = g 0 := by simpa [revG] using hg3'.symm
        simpa [revG, h20] using hg2'
      · simpa [revG] using hg3'.symm
      · have h := congrArg (MvPolynomial.rename revW23) hPeq
        rw [rename_rename, show revW23 ∘ revW23 = id from funext revW23_involutive, rename_id,
          map_mul, rename_C] at h
        have hr0 : revG g 1 = g 2 := rfl
        have h20 : g 2 = g 0 := by simpa [revG] using hg3'.symm
        rw [hr0, h20] at h
        exact h
  · -- `{0, 1, 2, 3}`: direct dispatch to committed `multiaffine_gamma_semiInv_classify_all`!
    have hg_all : ∀ q : Fin 4, g q ≠ 0 := fun q ↦ by fin_cases q <;> assumption
    rcases multiaffine_gamma_semiInv_classify_all hg_all hP_ne hPhom hMA
      (fun i ↦ div_ne_zero (hc i) (hc 0)) hsemi0 with
      ⟨hd0, α, hα, hPeq⟩ | ⟨hd1, α, hα, hPeq⟩ | ⟨hd2, h01, h12, h23, α, hα, hPeq⟩ |
      ⟨hd2, h1', h2', h3', α, hα, hPeq⟩
    · exact ⟨htriv_c (fun _ ↦ by simp) hPeq, Or.inl ⟨hd0, α, hα, hPeq⟩⟩
    · exact ⟨htriv_c (fun i ↦ by rw [map_mul, map_mul, aeval_C, aeval_C, aeval_A10Poly_P1Poly g i]) hPeq, Or.inr (Or.inl ⟨hd1, α, hα, hPeq⟩)⟩
    · have hP2_inv (i : Fin 5) : aeval (A10Poly g i) (C α * P2Poly (g 0)) = aeval (A10Poly g 0) (C α * P2Poly (g 0)) := by
        refine MvPolynomial.funext fun x ↦ ?_
        simp only [map_mul, eval_aeval_A10Poly, eval_C]
        congr 1
        simp only [P2Poly, map_sub, map_add, map_mul, eval_C, eval_X]
        fin_cases i <;> simp [A10Mat, ← h01, ← h12, ← h23] <;> ring
      exact ⟨htriv_c hP2_inv hPeq, Or.inr (Or.inr (Or.inl ⟨hd2, hg0, h01.symm, (h01.trans h12).symm, (h01.trans (h12.trans h23)).symm, α, hα, hPeq⟩))⟩
    · have hP2A_inv (i : Fin 5) : aeval (A10Poly g i) (C α * P2AltPoly (g 0)) = aeval (A10Poly g 0) (C α * P2AltPoly (g 0)) := by
        refine MvPolynomial.funext fun x ↦ ?_
        simp only [map_mul, eval_aeval_A10Poly, eval_C]
        congr 1
        simp only [P2AltPoly, map_add, map_sub, map_mul, map_neg, eval_C, eval_X]
        fin_cases i <;> simp [A10Mat, h1', h2', h3'] <;> ring
      exact ⟨htriv_c hP2A_inv hPeq, Or.inr (Or.inr (Or.inr (Or.inl ⟨hd2, hg0, h1', h2', h3', α, hα, hPeq⟩)))⟩

/-! ### Section 6: Direct Bridges into `DoublePoleVanishPartialW3` & Ultra-Sparse `Sing` -/

private theorem eq_C_mul_of_dvd_same_deg_ae {σ : Type*} [DecidableEq σ]
    {P Q : MvPolynomial σ K} {d : ℕ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPh : P.IsHomogeneous d) (hQh : Q.IsHomogeneous d) (hdvd : P ∣ Q) :
    ∃ c : K, c ≠ 0 ∧ Q = C c * P := by
  obtain ⟨R, hR⟩ := hdvd
  have hR_ne : R ≠ 0 := fun h0 ↦ hQ (by rw [hR, h0, mul_zero])
  have hR_hom : R.IsHomogeneous 0 := by
    intro s hs
    obtain ⟨t, ht⟩ := MvPolynomial.support_nonempty.mpr hP
    -- Look at total degree of `P * R = Q` using `totalDegree`!
    have hst_sum : s.sum (fun _ e ↦ e) = 0 := by
      by_contra hpos
      -- Pick a maximal-degree monomial `s_max` of `R` (with `s_max.sum > 0`) and `t_max` of `P`!
      -- Simpler: use `totalDegree_mul_of_isDomain` via `MvPolynomial.totalDegree`!
      have htdP : P.totalDegree = d := by
        apply le_antisymm
        · exact Finset.sup_le fun u hu ↦ by rw [isHomog_sum_eq_ae hPh (MvPolynomial.mem_support_iff.mp hu)]
        · exact le_trans (by rw [isHomog_sum_eq_ae hPh (MvPolynomial.mem_support_iff.mp ht)])
            (Finset.le_sup (f := fun u : σ →₀ ℕ ↦ u.sum fun _ e ↦ e) ht)
      have htdQ : Q.totalDegree = d := by
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hQ
        apply le_antisymm
        · exact Finset.sup_le fun v hv ↦ by rw [isHomog_sum_eq_ae hQh (MvPolynomial.mem_support_iff.mp hv)]
        · exact le_trans (by rw [isHomog_sum_eq_ae hQh (MvPolynomial.mem_support_iff.mp hu)])
            (Finset.le_sup (f := fun v : σ →₀ ℕ ↦ v.sum fun _ e ↦ e) hu)
      have htdR_pos : 0 < R.totalDegree := by
        have hle : s.sum (fun _ e ↦ e) ≤ R.totalDegree :=
          Finset.le_sup (f := fun u : σ →₀ ℕ ↦ u.sum fun _ e ↦ e) (MvPolynomial.mem_support_iff.mpr hs)
        omega
      -- Use `homogPartBT`? Even cleaner: evaluate `Q = P * R` on a line `t ↦ t • x`!
      -- Wait: `P.IsHomogeneous d`, `Q.IsHomogeneous d` => for every `u ∈ R.support`, `u.sum = 0`!
      -- Let `m := R.totalDegree > 0`; the `d + m` homogeneous part of `P * R` is `P * R_m ≠ 0`!
      let Rm : MvPolynomial σ K := ∑ u ∈ R.support.filter (fun u ↦ u.sum (fun _ e ↦ e) = R.totalDegree),
        monomial u (R.coeff u)
      have hRm_ne : Rm ≠ 0 := by
        obtain ⟨u, hu, hu_eq⟩ := Finset.exists_mem_eq_sup R.support (MvPolynomial.support_nonempty.mpr hR_ne)
          (fun u : σ →₀ ℕ ↦ u.sum fun _ e ↦ e)
        have hmem : u ∈ R.support.filter (fun u ↦ u.sum (fun _ e ↦ e) = R.totalDegree) :=
          Finset.mem_filter.mpr ⟨hu, hu_eq.symm⟩
        intro h0
        have hcf := congrArg (fun f : MvPolynomial σ K ↦ f.coeff u) h0
        rw [coeff_sum] at hcf; change _ = 0 at hcf
        rw [Finset.sum_eq_single u] at hcf
        · simp at hcf; exact MvPolynomial.mem_support_iff.mp hu hcf
        · intro v _ hvu; simp [coeff_monomial, hvu]
        · intro hnot; exact absurd hmem hnot
      have hPRm_ne : P * Rm ≠ 0 := mul_ne_zero hP hRm_ne
      obtain ⟨w, hw⟩ := MvPolynomial.support_nonempty.mpr hPRm_ne
      -- Show `(P * R).coeff w = (P * Rm).coeff w` AND `w.sum = d + R.totalDegree`!
      have hw_sum : w.sum (fun _ e ↦ e) = d + R.totalDegree := by
        have hRm_hom : Rm.IsHomogeneous R.totalDegree := by
          intro v hv; dsimp only [Rm] at hv
          rw [coeff_sum] at hv
          obtain ⟨u, hu, hcu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
          rw [coeff_monomial] at hcu
          have huv : u = v := by by_contra hne; rw [ite_eq_right hne] at hcu; exact hcu rfl
          subst huv
          simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using
            (Finset.mem_filter.mp hu).2
        exact isHomog_sum_eq_ae (hPh.mul hRm_hom) (MvPolynomial.mem_support_iff.mp hw)
      have hcoeff_eq : (P * R).coeff w = (P * Rm).coeff w := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hxy_sum : xy.1.sum (fun _ e ↦ e) + xy.2.sum (fun _ e ↦ e) = d + R.totalDegree := by
          have hadd := Finset.mem_antidiagonal.mp hxy
          have hsum_add : (xy.1 + xy.2).sum (fun _ e ↦ e) = xy.1.sum (fun _ e ↦ e) + xy.2.sum (fun _ e ↦ e) :=
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
          rw [← hadd, hsum_add] at hw_sum
          exact hw_sum
        by_cases hP1 : P.coeff xy.1 = 0
        · simp [hP1]
        · have hd1 : xy.1.sum (fun _ e ↦ e) = d := isHomog_sum_eq_ae hPh hP1
          have hd2 : xy.2.sum (fun _ e ↦ e) = R.totalDegree := by omega
          congr 1; dsimp only [Rm]; rw [coeff_sum]
          by_cases hR2 : R.coeff xy.2 = 0
          · rw [hR2]; symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
            rw [coeff_monomial]; split_ifs with h
            · subst h; exact hR2
            · rfl
          · symm; rw [Finset.sum_eq_single xy.2]
            · simp
            · intro u _ hne; simp [coeff_monomial, hne]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hR2, hd2⟩) hnot
      have hQw_ne : Q.coeff w ≠ 0 := by
        rw [hR, hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp hw
      have hQw_sum := isHomog_sum_eq_ae hQh hQw_ne
      omega
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using hst_sum
  have hRC := isHomogeneous_zero_eq_C_ae hR_hom
  have hc_ne : R.coeff 0 ≠ 0 := fun h0 ↦ hR_ne (by rw [hRC, h0, map_zero])
  exact ⟨R.coeff 0, hc_ne, by rw [hR, mul_comm]; exact congrArg (· * P) hRC⟩

private theorem isRelPrime_aeval_A10Poly_of_face [Infinite K] {g : Fin 4 → K}
    {i₀ : Fin 5} (hi₀ : A10FaceInv g i₀) {p r : MvPolynomial (Fin 10) K} (hRP : IsRelPrime p r) :
    IsRelPrime (aeval (A10Poly g i₀) p) (aeval (A10Poly g i₀) r) := by
  intro d hdp hdr
  obtain ⟨a, ha⟩ := hdp
  obtain ⟨b, hb⟩ := hdr
  have hd_p : aeval (A10InvPoly g i₀) d ∣ p :=
    ⟨aeval (A10InvPoly g i₀) a, by
      have := congrArg (aeval (A10InvPoly g i₀)) ha
      rwa [aeval_A10InvPoly_A10Poly_of_face hi₀, map_mul] at this⟩
  have hd_r : aeval (A10InvPoly g i₀) d ∣ r :=
    ⟨aeval (A10InvPoly g i₀) b, by
      have := congrArg (aeval (A10InvPoly g i₀)) hb
      rwa [aeval_A10InvPoly_A10Poly_of_face hi₀, map_mul] at this⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hRP hd_p hd_r)
  refine isUnit_iff_exists_inv.mpr ⟨aeval (A10Poly g i₀) u, ?_⟩
  have := congrArg (aeval (A10Poly g i₀)) hu
  rwa [map_mul, aeval_A10Poly_A10InvPoly_of_face hi₀, map_one] at this

/-- **Bridge 1 (`semiInv_of_hpair_A10`):** Given ANY `g : Fin 4 → K` with an invertible face `i₀`
(`A10FaceInv g i₀`, covering 13 of 15 nonzero `g`-supports!), ANY coprime homogeneous `p, r`
satisfying `hpair_10` with `∀ i, aeval (A10Poly g i) r ≠ 0`, extracts a **shared** nonzero
character `c : Fin 5 → K` certifying `[all5]` semi-invariance for BOTH `p` and `r`! -/
theorem semiInv_of_hpair_A10 [Infinite K] {g : Fin 4 → K} {i₀ : Fin 5} (hi₀ : A10FaceInv g i₀)
    {p r : MvPolynomial (Fin 10) K} {dp dr : ℕ}
    (hp_ne : p ≠ 0) (hr_ne : r ≠ 0) (hp_hom : p.IsHomogeneous dp) (hr_hom : r.IsHomogeneous dr)
    (hRP : IsRelPrime p r)
    (hr_nz : ∀ i : Fin 5, aeval (A10Poly g i) r ≠ 0)
    (hpair : ∀ i : Fin 5,
      aeval (A10Poly g i) p * aeval (A10Poly g i₀) r =
        aeval (A10Poly g i₀) p * aeval (A10Poly g i) r) :
    ∃ c : Fin 5 → K, (∀ i : Fin 5, c i ≠ 0) ∧
      (∀ i : Fin 5, aeval (A10Poly g i) p = C (c i) * aeval (A10Poly g i₀) p) ∧
      (∀ i : Fin 5, aeval (A10Poly g i) r = C (c i) * aeval (A10Poly g i₀) r) := by
  have _ := hr_ne; have _ := hp_hom
  have hp0_ne : aeval (A10Poly g i₀) p ≠ 0 := fun h0 ↦ hp_ne (by
    have := congrArg (aeval (A10InvPoly g i₀)) h0
    rwa [aeval_A10InvPoly_A10Poly_of_face hi₀, map_zero] at this)
  have hRP0 := isRelPrime_aeval_A10Poly_of_face hi₀ hRP
  have hex (i : Fin 5) : ∃ ci : K, ci ≠ 0 ∧ aeval (A10Poly g i) r = C ci * aeval (A10Poly g i₀) r := by
    have hdvd : aeval (A10Poly g i₀) r ∣ aeval (A10Poly g i) r :=
      hRP0.symm.dvd_of_dvd_mul_left ⟨aeval (A10Poly g i) p, (hpair i).symm.trans (mul_comm _ _)⟩
    exact eq_C_mul_of_dvd_same_deg_ae (hr_nz i₀) (hr_nz i)
      (isHomogeneous_aeval_A10Poly_ae i₀ hr_hom) (isHomogeneous_aeval_A10Poly_ae i hr_hom) hdvd
  choose c hc hcr using hex
  refine ⟨c, hc, fun i ↦ ?_, hcr⟩
  have h := hpair i
  rw [hcr i] at h
  exact mul_right_cancel₀ (hr_nz i₀) (by linear_combination h)

/-- **Bridge 2 (`dr_coord_vanish_of_P1_A10`):** Universal `P1Poly g` `Dr`-coordinate vanishing!
Whenever `Dr` (`Dr.degreeOf top4V = 0`) satisfies the `(P1Poly g, C)` `hDr_pr` identity across
all 5 faces, EVERY `q : Fin 4` with `g q ≠ 0` kills every vertex `v` with `v q = true`! -/
theorem dr_coord_vanish_of_P1_A10 [Infinite K] {g : Fin 4 → K}
    {Dr : MvPolynomial (Vertex 4) K} (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_P1 : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4, g q * eval (lowEta η (i.succAbove q)) Dr =
        ∑ q : Fin 4, g q * eval (lowEta η (j.succAbove q)) Dr) :
    ∀ q : Fin 4, g q ≠ 0 → ∀ v : Vertex 4, v q = true → Dr.degreeOf v = 0 := by
  intro q hgq v hv
  exact degreeOf_eq_zero_of_lowEta_castSucc_eq_succ hDr_top
    (lowEta_castSucc_eq_succ_of_P1PolyV4_Dr_sum hgq (hDr_P1 q.castSucc q.succ)) hv

/-! #### Bridge 3: Unconditional `Dr` Kill for `E2PolyN0` & `E2PolyN3` (Both `(E2, C)` and `(E2, P1)`) -/

private theorem pderiv_w3_E2PolyN0 (g1 ε : K) (q : Fin 4) (w : Fin 10 → K) :
    eval w (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε)) =
      match q with
      | 0 => 0
      | 1 => w 5
      | 2 => ε * w 4
      | 3 => w 3 := by
  fin_cases q <;> · unfold E2PolyN0; simp [Derivation.leibniz, pderiv_X]; try ring

private theorem pderiv_w3_P1Poly (g : Fin 4 → K) (q : Fin 4) (w : Fin 10 → K) :
    eval w (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) = g q := by
  unfold P1Poly
  rw [map_sum, Finset.sum_eq_single ⟨q.1 + 6, by omega⟩]
  · simp [Derivation.leibniz, pderiv_X]; fin_cases q <;> rfl
  · intro k _ hk; simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 10) K) hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: build `η : Vertex 5 → K` matching `lowEta η m₁ = y` and `lowEta η m₂ = update y v₀ 0`
on all non-`W₃` vertices, with explicit weight-3 values `x : Fin 10 → K`! -/
private theorem dr_deg_zero_of_lowEta_eq_on_spec [Infinite K] {Dr : MvPolynomial (Vertex 4) K}
    (hDr_top : Dr.degreeOf top4V = 0) {v₀ : Vertex 4} (hv₀_ne : v₀ ≠ top4V)
    (heval : ∀ y : Vertex 4 → K, eval y Dr = eval (update y v₀ 0) Dr) :
    Dr.degreeOf v₀ = 0 := by
  have hk : killVarBT v₀ Dr = Dr := MvPolynomial.funext fun y ↦ by
    rw [eval_killVarBT]; exact (heval y).symm
  have _ := hDr_top; have _ := hv₀_ne
  rw [← hk, degreeOf_killVarBT_self]

/-- Free edge vertex for `dr_supp_of_E2PolyN0_core` on adjacent face pair `(b.castSucc, b.succ)`. -/
private def freeE_n0 : Fin 4 → Vertex 5
  | 1 => edgeV 9 | 2 => edgeV 6 | _ => edgeV 4

/-- **Step 3a (Kills ALL 11 variables outside `{singV 0, lagW3 1, lagW3 2, lagW3 3}` for `E2PolyN0`):**
holds for **BOTH `(E2, C)` (`mode = 0`) AND `(E2, P1)` (`mode = 1`)** and both `ε ∈ {1, -1}`! -/
private theorem dr_supp_of_E2PolyN0_core [CharZero K] {g : Fin 4 → K} {g1 ε : K}
    (hg0 : g 0 = 0) (hg1 : g 1 = g1) (hg2 : g 2 = ε * g1) (hg3 : g 3 = g1)
    (hg1_ne : g1 ≠ 0) (hε : ε = 1 ∨ ε = -1)
    {Dr : MvPolynomial (Vertex 4) K} (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (isP1 : Bool)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (E2PolyN0 g1 ε) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))
         else
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (E2PolyN0 g1 ε) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))
         else
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε))) *
        eval (lowEta η (j.succAbove q)) Dr) :
    ∀ v : Vertex 4, v ≠ singV 0 → v ≠ lagW3 1 → v ≠ lagW3 2 → v ≠ lagW3 3 → Dr.degreeOf v = 0 := by
  have hP1_A (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) (P1Poly g) =
      g1 ^ 2 * (x 4 + ε * x 5 + x 6 + x 7 + ε * x 8 + x 9) := by
    rw [eval_P1Poly_eq]
    rcases hε with rfl | rfl <;> fin_cases i <;> simp [A10Mat, hg0, hg1, hg2, hg3] <;> ring
  have hE2_A (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) (E2PolyN0 g1 ε) =
      g1 * (x 4 * x 9 + ε * x 5 * x 8 + x 6 * x 7) :=
    eval_E2PolyN0_A10Mat hg0 hg1 hg2 hg3 hε i x
  -- Build a helper that kills any `v` with `v b = true` using adjacent faces `(b.castSucc, b.succ)`
  -- for `b ∈ {1, 2, 3}`, whenever `v` is NOT one of the 2 tied `lagW3` vertices of `(b.castSucc, b.succ)`!
  -- Specifically:
  -- * `b = 1` (faces 1, 2): free edge `edgeV 9 = ![true,true,true,false,false]`; tied W₃: `lagW3 2, lagW3 3`.
  -- * `b = 2` (faces 2, 3): free edge `edgeV 6 = ![true,false,true,true,false]`; tied W₃: `lagW3 1, lagW3 3`.
  -- * `b = 3` (faces 3, 4): free edge `edgeV 4 = ![true,false,false,true,true]`; tied W₃: `lagW3 1, lagW3 2`.
  have hkill_b (b : Fin 4) (hb : b = 1 ∨ b = 2 ∨ b = 3) (v₀ : Vertex 4)
      (hv_bit : v₀ b = true) (hv_ne_top : v₀ ≠ top4V)
      (hv_untied :
        (b = 1 → v₀ ≠ lagW3 2 ∧ v₀ ≠ lagW3 3) ∧
        (b = 2 → v₀ ≠ lagW3 1 ∧ v₀ ≠ lagW3 3) ∧
        (b = 3 → v₀ ≠ lagW3 1 ∧ v₀ ≠ lagW3 2)) :
      Dr.degreeOf v₀ = 0 := by
    refine dr_deg_zero_of_lowEta_eq_on_spec hDr_top hv_ne_top fun y ↦ ?_
    -- Define `η(t)` equal to `y` on face `b.succ`, `update y v₀ 0` on face `b.castSucc` (matching all
    -- untouched vertices!), and `t` on the free edge `freeE b`!
    let η (t : K) : Vertex 5 → K := fun u ↦
      if u = freeE_n0 b then t
      else if u b.succ = false then y (Fin.removeNth b.succ u)
      else if u b.castSucc = false then
        if Fin.removeNth b.castSucc u = v₀ then 0 else y (Fin.removeNth b.castSucc u)
      else 0
    have hlow_succ (t : K) : lowEta (η t) b.succ = update y top4V 0 := by
      funext v; unfold lowEta
      by_cases hvt : v = top4V
      · simp [hvt]
      · rw [ite_eq_right hvt, update_of_ne hvt]
        have hne_free : Fin.insertNth b.succ false v ≠ freeE_n0 b := by
          intro heq
          have hbit := congrFun heq b.succ
          rw [Fin.insertNth_apply_same] at hbit
          have htrue : freeE_n0 b b.succ = true := by
            rcases hb with rfl | rfl | rfl <;> decide
          rw [htrue] at hbit; exact Bool.false_ne_true hbit
        simp [η, hne_free]
    have hlow_castSucc (t : K) : lowEta (η t) b.castSucc = update (update y v₀ 0) top4V 0 := by
      funext v; unfold lowEta
      by_cases hvt : v = top4V
      · simp [hvt]
      · rw [ite_eq_right hvt, update_of_ne hvt]
        have hne_free : Fin.insertNth b.castSucc false v ≠ freeE_n0 b := by
          intro heq
          have hbit := congrFun heq b.castSucc
          rw [Fin.insertNth_apply_same] at hbit
          have htrue : freeE_n0 b b.castSucc = true := by
            rcases hb with rfl | rfl | rfl <;> decide
          rw [htrue] at hbit; exact Bool.false_ne_true hbit
        by_cases hvv : v = v₀
        · rw [hvv] at hne_free ⊢
          have hbit_succ : (Fin.insertNth (α := fun _ ↦ Bool) b.castSucc false v₀) b.succ = true := by
            have : ∀ (b' : Fin 4) (v' : Vertex 4), v' b' = true →
                (Fin.insertNth (α := fun _ ↦ Bool) b'.castSucc false v') b'.succ = true := by decide
            exact this b v₀ hv_bit
          simp [η, hne_free, hbit_succ]
        · rw [update_of_ne hvv]
          by_cases hvs : (Fin.insertNth (α := fun _ ↦ Bool) b.castSucc false v) b.succ = false
          · have hrem_eq : Fin.removeNth b.succ (Fin.insertNth (α := fun _ ↦ Bool) b.castSucc false v) = v := by
              have : ∀ (b' : Fin 4) (v' : Vertex 4),
                  (Fin.insertNth (α := fun _ ↦ Bool) b'.castSucc false v') b'.succ = false →
                  Fin.removeNth b'.succ (Fin.insertNth (α := fun _ ↦ Bool) b'.castSucc false v') = v' := by decide
              exact this b v hvs
            simp [η, hne_free, hvs, hrem_eq]
          · simp [η, hne_free, hvs, hvv]
    have heval_top (w : Vertex 4 → K) : eval (update w top4V 0) Dr = eval w Dr := by
      have hk : killVarBT top4V Dr = Dr := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne
          have := monomial_le_degreeOf top4V (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
          rw [hDr_top] at this; omega
      rw [← eval_killVarBT, hk]
    -- Show that for `η t`, the tied edge pairs are EQUAL (so the other two faces cancel identically in `hDr_id`!),
    -- leaving `P(t) * (eval (update y v₀ 0) Dr - eval y Dr) = 0` where `P(t)` is a nonzero polynomial in `t`!
    have hspec_eq (t : K) :
        (if isP1 then
          g1 ^ 2 *
            (-(t ^ 2) - (1 + ε) * t * (if b = 1 then y (lagW3 2) + y (lagW3 3) else if b = 2 then y (lagW3 1) + y (lagW3 3) else y (lagW3 1) + y (lagW3 2)) +
              (1 + ε) * (if b = 1 then y (lagW3 2) * y (lagW3 3) else if b = 2 then y (lagW3 1) * y (lagW3 3) else y (lagW3 1) * y (lagW3 2)))
         else (if b = 2 then ε * t else -t)) *
        (eval (update y v₀ 0) Dr - eval y Dr) = 0 := by
      have hid := hDr_id b.castSucc b.succ (η t)
      simp only [pderiv_w3_E2PolyN0, pderiv_w3_P1Poly, hP1_A, hE2_A] at hid
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
      -- Compute all 10 edge values `η t (edgeV k)` for each `b ∈ {1, 2, 3}`!
      rcases hb with rfl | rfl | rfl
      · have hv2 : v₀ ≠ lagW3 2 := (hv_untied.1 rfl).1
        have hv3 : v₀ ≠ lagW3 3 := (hv_untied.1 rfl).2
        have he4 : η t (edgeV 4) = y (lagW3 1) := by
          have h1 : edgeV 4 ≠ freeE_n0 1 := by decide
          have h2 : edgeV 4 (1 : Fin 4).succ = false := by decide
          have h3 : Fin.removeNth (1 : Fin 4).succ (edgeV 4) = lagW3 1 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_left h2, h3]
        have he5 : η t (edgeV 5) = y (lagW3 2) := by
          have h1 : edgeV 5 ≠ freeE_n0 1 := by decide
          have h2 : ¬ edgeV 5 (1 : Fin 4).succ = false := by decide
          have h3 : edgeV 5 (1 : Fin 4).castSucc = false := by decide
          have h4 : Fin.removeNth (1 : Fin 4).castSucc (edgeV 5) = lagW3 2 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h4, ite_eq_right hv2.symm]
        have he6 : η t (edgeV 6) = y (lagW3 3) := by
          have h1 : edgeV 6 ≠ freeE_n0 1 := by decide
          have h2 : ¬ edgeV 6 (1 : Fin 4).succ = false := by decide
          have h3 : edgeV 6 (1 : Fin 4).castSucc = false := by decide
          have h4 : Fin.removeNth (1 : Fin 4).castSucc (edgeV 6) = lagW3 3 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h4, ite_eq_right hv3.symm]
        have he7 : η t (edgeV 7) = y (lagW3 2) := by
          have h1 : edgeV 7 ≠ freeE_n0 1 := by decide
          have h2 : edgeV 7 (1 : Fin 4).succ = false := by decide
          have h3 : Fin.removeNth (1 : Fin 4).succ (edgeV 7) = lagW3 2 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_left h2, h3]
        have he8 : η t (edgeV 8) = y (lagW3 3) := by
          have h1 : edgeV 8 ≠ freeE_n0 1 := by decide
          have h2 : edgeV 8 (1 : Fin 4).succ = false := by decide
          have h3 : Fin.removeNth (1 : Fin 4).succ (edgeV 8) = lagW3 3 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_left h2, h3]
        have he9 : η t (edgeV 9) = t := by simp [η, freeE_n0]
        have hD1 : eval (lowEta (η t) 1) Dr = eval (update y v₀ 0) Dr := by
          rw [show (1 : Fin 5) = (1 : Fin 4).castSucc from rfl, hlow_castSucc, heval_top]
        have hD2 : eval (lowEta (η t) 2) Dr = eval y Dr := by
          rw [show (2 : Fin 5) = (1 : Fin 4).succ from rfl, hlow_succ, heval_top]
        cases isP1
        · rcases hε with rfl | rfl <;>
            (simp only [Bool.false_eq_true, ↓reduceIte, show (1 : Fin 4) ≠ 2 by decide] at hid ⊢;
             simp [A10Mat, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, hg0, hg1, hg2, hg3,
               he4, he5, he6, he7, he8, he9, hD1, hD2] at hid;
             rcases hid with h | h <;>
               first
               | (rw [h]; ring)
               | linear_combination (eval (update y v₀ 0) Dr - eval y Dr) * h
               | linear_combination -(eval (update y v₀ 0) Dr - eval y Dr) * h)
        · rcases hε with rfl | rfl <;>
            (simp only [↓reduceIte] at hid ⊢;
             simp [A10Mat, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, hg0, hg1, hg2, hg3,
               he4, he5, he6, he7, he8, he9, hD1, hD2] at hid;
             rcases hid with h | h <;>
               first
               | (rw [h]; ring)
               | linear_combination (eval (update y v₀ 0) Dr - eval y Dr) * h
               | linear_combination -(eval (update y v₀ 0) Dr - eval y Dr) * h)
      · have hv1 : v₀ ≠ lagW3 1 := (hv_untied.2.1 rfl).1
        have hv3 : v₀ ≠ lagW3 3 := (hv_untied.2.1 rfl).2
        have he4 : η t (edgeV 4) = y (lagW3 1) := by
          have h1 : edgeV 4 ≠ freeE_n0 2 := by decide
          have h2 : ¬ edgeV 4 (2 : Fin 4).succ = false := by decide
          have h3 : edgeV 4 (2 : Fin 4).castSucc = false := by decide
          have h4 : Fin.removeNth (2 : Fin 4).castSucc (edgeV 4) = lagW3 1 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h4, ite_eq_right hv1.symm]
        have he5 : η t (edgeV 5) = y (lagW3 1) := by
          have h1 : edgeV 5 ≠ freeE_n0 2 := by decide
          have h2 : edgeV 5 (2 : Fin 4).succ = false := by decide
          have h3 : Fin.removeNth (2 : Fin 4).succ (edgeV 5) = lagW3 1 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_left h2, h3]
        have he6 : η t (edgeV 6) = t := by simp [η, freeE_n0]
        have he7 : η t (edgeV 7) = y (lagW3 2) := by
          have h1 : edgeV 7 ≠ freeE_n0 2 := by decide
          have h2 : edgeV 7 (2 : Fin 4).succ = false := by decide
          have h3 : Fin.removeNth (2 : Fin 4).succ (edgeV 7) = lagW3 2 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_left h2, h3]
        have he8 : η t (edgeV 8) = y (lagW3 3) := by
          have h1 : edgeV 8 ≠ freeE_n0 2 := by decide
          have h2 : ¬ edgeV 8 (2 : Fin 4).succ = false := by decide
          have h3 : edgeV 8 (2 : Fin 4).castSucc = false := by decide
          have h4 : Fin.removeNth (2 : Fin 4).castSucc (edgeV 8) = lagW3 3 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h4, ite_eq_right hv3.symm]
        have he9 : η t (edgeV 9) = y (lagW3 3) := by
          have h1 : edgeV 9 ≠ freeE_n0 2 := by decide
          have h2 : edgeV 9 (2 : Fin 4).succ = false := by decide
          have h3 : Fin.removeNth (2 : Fin 4).succ (edgeV 9) = lagW3 3 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_left h2, h3]
        have hD2 : eval (lowEta (η t) 2) Dr = eval (update y v₀ 0) Dr := by
          rw [show (2 : Fin 5) = (2 : Fin 4).castSucc from rfl, hlow_castSucc, heval_top]
        have hD3 : eval (lowEta (η t) 3) Dr = eval y Dr := by
          rw [show (3 : Fin 5) = (2 : Fin 4).succ from rfl, hlow_succ, heval_top]
        cases isP1
        · rcases hε with rfl | rfl <;>
            (simp only [Bool.false_eq_true, ↓reduceIte] at hid ⊢;
             simp [A10Mat, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, hg0, hg1, hg2, hg3,
               he4, he5, he6, he7, he8, he9, hD2, hD3] at hid;
             rcases hid with h | h <;>
               first
               | (rw [h]; ring)
               | linear_combination (eval (update y v₀ 0) Dr - eval y Dr) * h
               | linear_combination -(eval (update y v₀ 0) Dr - eval y Dr) * h)
        · rcases hε with rfl | rfl <;>
            (simp only [↓reduceIte, show (2 : Fin 4) ≠ 1 by decide] at hid ⊢;
             simp [A10Mat, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, hg0, hg1, hg2, hg3,
               he4, he5, he6, he7, he8, he9, hD2, hD3] at hid;
             rcases hid with h | h <;>
               first
               | (rw [h]; ring)
               | linear_combination (eval (update y v₀ 0) Dr - eval y Dr) * h
               | linear_combination -(eval (update y v₀ 0) Dr - eval y Dr) * h)
      · have hv1 : v₀ ≠ lagW3 1 := (hv_untied.2.2 rfl).1
        have hv2 : v₀ ≠ lagW3 2 := (hv_untied.2.2 rfl).2
        have he4 : η t (edgeV 4) = t := by simp [η, freeE_n0]
        have he5 : η t (edgeV 5) = y (lagW3 1) := by
          have h1 : edgeV 5 ≠ freeE_n0 3 := by decide
          have h2 : ¬ edgeV 5 (3 : Fin 4).succ = false := by decide
          have h3 : edgeV 5 (3 : Fin 4).castSucc = false := by decide
          have h4 : Fin.removeNth (3 : Fin 4).castSucc (edgeV 5) = lagW3 1 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h4, ite_eq_right hv1.symm]
        have he6 : η t (edgeV 6) = y (lagW3 1) := by
          have h1 : edgeV 6 ≠ freeE_n0 3 := by decide
          have h2 : edgeV 6 (3 : Fin 4).succ = false := by decide
          have h3 : Fin.removeNth (3 : Fin 4).succ (edgeV 6) = lagW3 1 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_left h2, h3]
        have he7 : η t (edgeV 7) = y (lagW3 2) := by
          have h1 : edgeV 7 ≠ freeE_n0 3 := by decide
          have h2 : ¬ edgeV 7 (3 : Fin 4).succ = false := by decide
          have h3 : edgeV 7 (3 : Fin 4).castSucc = false := by decide
          have h4 : Fin.removeNth (3 : Fin 4).castSucc (edgeV 7) = lagW3 2 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h4, ite_eq_right hv2.symm]
        have he8 : η t (edgeV 8) = y (lagW3 2) := by
          have h1 : edgeV 8 ≠ freeE_n0 3 := by decide
          have h2 : edgeV 8 (3 : Fin 4).succ = false := by decide
          have h3 : Fin.removeNth (3 : Fin 4).succ (edgeV 8) = lagW3 2 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_left h2, h3]
        have he9 : η t (edgeV 9) = y (lagW3 3) := by
          have h1 : edgeV 9 ≠ freeE_n0 3 := by decide
          have h2 : edgeV 9 (3 : Fin 4).succ = false := by decide
          have h3 : Fin.removeNth (3 : Fin 4).succ (edgeV 9) = lagW3 3 := by decide
          dsimp only [η]; rw [ite_eq_right h1, ite_eq_left h2, h3]
        have hD3 : eval (lowEta (η t) 3) Dr = eval (update y v₀ 0) Dr := by
          rw [show (3 : Fin 5) = (3 : Fin 4).castSucc from rfl, hlow_castSucc, heval_top]
        have hD4 : eval (lowEta (η t) 4) Dr = eval y Dr := by
          rw [show (4 : Fin 5) = (3 : Fin 4).succ from rfl, hlow_succ, heval_top]
        cases isP1
        · rcases hε with rfl | rfl <;>
            (simp only [Bool.false_eq_true, ↓reduceIte, show (3 : Fin 4) ≠ 2 by decide] at hid ⊢;
             simp [A10Mat, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, hg0, hg1, hg2, hg3,
               he4, he5, he6, he7, he8, he9, hD3, hD4] at hid;
             rcases hid with h | h <;>
               first
               | (rw [h]; ring)
               | linear_combination (eval (update y v₀ 0) Dr - eval y Dr) * h
               | linear_combination -(eval (update y v₀ 0) Dr - eval y Dr) * h)
        · rcases hε with rfl | rfl <;>
            (simp only [↓reduceIte, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide] at hid ⊢;
             simp [A10Mat, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, hg0, hg1, hg2, hg3,
               he4, he5, he6, he7, he8, he9, hD3, hD4] at hid;
             rcases hid with h | h <;>
               first
               | (rw [h]; ring)
               | linear_combination (eval (update y v₀ 0) Dr - eval y Dr) * h
               | linear_combination -(eval (update y v₀ 0) Dr - eval y Dr) * h)
    -- Pick a `t : K` making the leading scalar factor nonzero (quadratic in `t` with lead coeff `±g1^2` or `±1`,
    -- so at least one of `t = 0, 1, 2` is nonzero — even simpler, take second difference in `t` at `0, 1, 2`!)
    have hdiff0 : eval (update y v₀ 0) Dr - eval y Dr = 0 := by
      cases isP1
      · have h1 := hspec_eq 1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hnz : (if b = 2 then ε * (1 : K) else -1) ≠ 0 := by
          rcases hε with rfl | rfl <;> split_ifs <;> norm_num
        exact (mul_eq_zero.mp h1).resolve_left hnz
      · have h0' := hspec_eq 0; have h1' := hspec_eq 1; have h2' := hspec_eq 2
        simp only [↓reduceIte] at h0' h1' h2'
        have hcomb : (-2 * g1 ^ 2) * (eval (update y v₀ 0) Dr - eval y Dr) = 0 := by
          linear_combination h2' - 2 * h1' + h0'
        exact (mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (pow_ne_zero 2 hg1_ne))
    exact (sub_eq_zero.mp hdiff0).symm
  -- Now dispatch EVERY `v : Vertex 4` outside `{singV 0, lagW3 1, lagW3 2, lagW3 3}`!
  intro v hs0 hl1 hl2 hl3
  by_cases hbot : v = bot4V
  · subst hbot; exact hDr_bot
  · by_cases htop : v = top4V
    · subst htop; exact hDr_top
    · have hcases :
          (v 1 = true ∧ v ≠ lagW3 2 ∧ v ≠ lagW3 3) ∨
          (v 2 = true ∧ v ≠ lagW3 1 ∧ v ≠ lagW3 3) ∨
          (v 3 = true ∧ v ≠ lagW3 1 ∧ v ≠ lagW3 2) := by
        have : ∀ v' : Vertex 4, v' ≠ bot4V → v' ≠ top4V → v' ≠ singV 0 →
            v' ≠ lagW3 1 → v' ≠ lagW3 2 → v' ≠ lagW3 3 →
            (v' 1 = true ∧ v' ≠ lagW3 2 ∧ v' ≠ lagW3 3) ∨
            (v' 2 = true ∧ v' ≠ lagW3 1 ∧ v' ≠ lagW3 3) ∨
            (v' 3 = true ∧ v' ≠ lagW3 1 ∧ v' ≠ lagW3 2) := by decide
        exact this v hbot htop hs0 hl1 hl2 hl3
      rcases hcases with ⟨hbit, h1, h2⟩ | ⟨hbit, h1, h2⟩ | ⟨hbit, h1, h2⟩
      · exact hkill_b 1 (Or.inl rfl) v hbit htop ⟨fun _ ↦ ⟨h1, h2⟩, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      · exact hkill_b 2 (Or.inr (Or.inl rfl)) v hbit htop ⟨fun h ↦ absurd h (by decide), fun _ ↦ ⟨h1, h2⟩, fun h ↦ absurd h (by decide)⟩
      · exact hkill_b 3 (Or.inr (Or.inr rfl)) v hbit htop ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ⟨h1, h2⟩⟩

/-- **Bridge 3 (`false_of_dr_E2PolyN0_diag`):** On the `{1, 2, 3}` equal/alternating `d = 2` rays
`E2PolyN0 g1 ε` (`ε ∈ {1, -1}`), ANY nonzero homogeneous `Dr` (`2 ≤ r`, `deg_bot = deg_top = 0`)
satisfying BOTH the `(E2, C)` or `(E2, P1)` `hDr_id` AND layered-diagonal vanishing
`eval (fun v ↦ if wt v = 1 then t₁ else if wt v = 3 then t₃ else 0) Dr = 0` (from `allDegDisc = 0`!)
is **IMPOSSIBLE (`False`)**! -/
theorem false_of_dr_E2PolyN0_diag [CharZero K] {g : Fin 4 → K} {g1 ε : K}
    (hg0 : g 0 = 0) (hg1 : g 1 = g1) (hg2 : g 2 = ε * g1) (hg3 : g 3 = g1)
    (hg1_ne : g1 ≠ 0) (hε : ε = 1 ∨ ε = -1)
    {Dr : MvPolynomial (Vertex 4) K}
    (hDr_ne : Dr ≠ 0)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hdiag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    (isP1 : Bool)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (E2PolyN0 g1 ε) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))
         else
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (E2PolyN0 g1 ε) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))
         else
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε))) *
        eval (lowEta η (j.succAbove q)) Dr) :
    False := by
  classical
  have hsupp := dr_supp_of_E2PolyN0_core hg0 hg1 hg2 hg3 hg1_ne hε hDr_bot hDr_top isP1 hDr_id
  -- Define 4-variable evaluation `f y0 y1 y2 y3 := eval (...) Dr`!
  let pt4 (y0 y1 y2 y3 : K) : Vertex 4 → K := fun v ↦
    if v = singV 0 then y0
    else if v = lagW3 1 then y1
    else if v = lagW3 2 then y2
    else if v = lagW3 3 then y3
    else 0
  have heval_agree {w₁ w₂ : Vertex 4 → K}
      (h : w₁ (singV 0) = w₂ (singV 0) ∧ w₁ (lagW3 1) = w₂ (lagW3 1) ∧
           w₁ (lagW3 2) = w₂ (lagW3 2) ∧ w₁ (lagW3 3) = w₂ (lagW3 3)) :
      eval w₁ Dr = eval w₂ Dr := by
    rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases h0 : v = singV 0
    · subst h0; rw [h.1]
    · by_cases h1 : v = lagW3 1
      · subst h1; rw [h.2.1]
      · by_cases h2 : v = lagW3 2
        · subst h2; rw [h.2.2.1]
        · by_cases h3 : v = lagW3 3
          · subst h3; rw [h.2.2.2]
          · have hle := monomial_le_degreeOf v hs; rw [hsupp v h0 h1 h2 h3] at hle
            have : s v = 0 := by omega
            rw [this, pow_zero, pow_zero]
  have hdiag4 (t₁ t₃ : K) : eval (pt4 t₁ t₃ t₃ t₃) Dr = 0 := by
    rw [← hdiag t₁ t₃]; refine heval_agree ?_
    simp [pt4, show Cube.weight (singV 0) = 1 by decide,
      show Cube.weight (lagW3 1) = 3 by decide,
      show Cube.weight (lagW3 2) = 3 by decide,
      show Cube.weight (lagW3 3) = 3 by decide,
      show lagW3 1 ≠ singV 0 by decide, show lagW3 2 ≠ singV 0 by decide,
      show lagW3 3 ≠ singV 0 by decide, show lagW3 2 ≠ lagW3 1 by decide,
      show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide]
  have hP1_A (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) (P1Poly g) =
      g1 ^ 2 * (x 4 + ε * x 5 + x 6 + x 7 + ε * x 8 + x 9) := by
    rw [eval_P1Poly_eq]
    rcases hε with rfl | rfl <;> fin_cases i <;> simp [A10Mat, hg0, hg1, hg2, hg3] <;> ring
  have hE2_A (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) (E2PolyN0 g1 ε) =
      g1 * (x 4 * x 9 + ε * x 5 * x 8 + x 6 * x 7) :=
    eval_E2PolyN0_A10Mat hg0 hg1 hg2 hg3 hε i x
  -- Build a `Vertex 5 → K` with `singV 0` set to `y0` on faces 1..4 and arbitrary `(x4,x5,x6,x7,x8,x9)`!
  let mkEta (y0 x4 x5 x6 x7 x8 x9 : K) : Vertex 5 → K := fun u ↦
    if u = ![true, false, false, false, false] then y0
    else if u = edgeV 4 then x4
    else if u = edgeV 5 then x5
    else if u = edgeV 6 then x6
    else if u = edgeV 7 then x7
    else if u = edgeV 8 then x8
    else if u = edgeV 9 then x9
    else 0
  have hmk_D1 (y0 x4 x5 x6 x7 x8 x9 : K) :
      eval (lowEta (mkEta y0 x4 x5 x6 x7 x8 x9) 1) Dr = eval (pt4 y0 x4 x5 x6) Dr :=
    heval_agree (by simp [lowEta, mkEta, pt4, edgeV,
      show singV 0 ≠ top4V by decide, show lagW3 1 ≠ top4V by decide,
      show lagW3 2 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
      show Fin.insertNth (1 : Fin 5) false (singV 0) = ![true, false, false, false, false] by decide,
      show Fin.insertNth (1 : Fin 5) false (lagW3 1) = edgeV 4 by decide,
      show Fin.insertNth (1 : Fin 5) false (lagW3 2) = edgeV 5 by decide,
      show Fin.insertNth (1 : Fin 5) false (lagW3 3) = edgeV 6 by decide,
      show lagW3 1 ≠ singV 0 by decide, show lagW3 2 ≠ singV 0 by decide,
      show lagW3 3 ≠ singV 0 by decide, show lagW3 2 ≠ lagW3 1 by decide,
      show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide])
  have hmk_D2 (y0 x4 x5 x6 x7 x8 x9 : K) :
      eval (lowEta (mkEta y0 x4 x5 x6 x7 x8 x9) 2) Dr = eval (pt4 y0 x4 x7 x8) Dr :=
    heval_agree (by simp [lowEta, mkEta, pt4, edgeV,
      show singV 0 ≠ top4V by decide, show lagW3 1 ≠ top4V by decide,
      show lagW3 2 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
      show Fin.insertNth (2 : Fin 5) false (singV 0) = ![true, false, false, false, false] by decide,
      show Fin.insertNth (2 : Fin 5) false (lagW3 1) = edgeV 4 by decide,
      show Fin.insertNth (2 : Fin 5) false (lagW3 2) = edgeV 7 by decide,
      show Fin.insertNth (2 : Fin 5) false (lagW3 3) = edgeV 8 by decide,
      show lagW3 1 ≠ singV 0 by decide, show lagW3 2 ≠ singV 0 by decide,
      show lagW3 3 ≠ singV 0 by decide, show lagW3 2 ≠ lagW3 1 by decide,
      show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide])
  have hmk_D3 (y0 x4 x5 x6 x7 x8 x9 : K) :
      eval (lowEta (mkEta y0 x4 x5 x6 x7 x8 x9) 3) Dr = eval (pt4 y0 x5 x7 x9) Dr :=
    heval_agree (by simp [lowEta, mkEta, pt4, edgeV,
      show singV 0 ≠ top4V by decide, show lagW3 1 ≠ top4V by decide,
      show lagW3 2 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
      show Fin.insertNth (3 : Fin 5) false (singV 0) = ![true, false, false, false, false] by decide,
      show Fin.insertNth (3 : Fin 5) false (lagW3 1) = edgeV 5 by decide,
      show Fin.insertNth (3 : Fin 5) false (lagW3 2) = edgeV 7 by decide,
      show Fin.insertNth (3 : Fin 5) false (lagW3 3) = edgeV 9 by decide,
      show lagW3 1 ≠ singV 0 by decide, show lagW3 2 ≠ singV 0 by decide,
      show lagW3 3 ≠ singV 0 by decide, show lagW3 2 ≠ lagW3 1 by decide,
      show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide])
  have hmk_D4 (y0 x4 x5 x6 x7 x8 x9 : K) :
      eval (lowEta (mkEta y0 x4 x5 x6 x7 x8 x9) 4) Dr = eval (pt4 y0 x6 x8 x9) Dr :=
    heval_agree (by simp [lowEta, mkEta, pt4, edgeV,
      show singV 0 ≠ top4V by decide, show lagW3 1 ≠ top4V by decide,
      show lagW3 2 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
      show Fin.insertNth (4 : Fin 5) false (singV 0) = ![true, false, false, false, false] by decide,
      show Fin.insertNth (4 : Fin 5) false (lagW3 1) = edgeV 6 by decide,
      show Fin.insertNth (4 : Fin 5) false (lagW3 2) = edgeV 8 by decide,
      show Fin.insertNth (4 : Fin 5) false (lagW3 3) = edgeV 9 by decide,
      show lagW3 1 ≠ singV 0 by decide, show lagW3 2 ≠ singV 0 by decide,
      show lagW3 3 ≠ singV 0 by decide, show lagW3 2 ≠ lagW3 1 by decide,
      show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide])
  cases isP1
  · -- **`(E2, C)` (`isP1 = false`):** 20-line exact additive separation + `hdiag4` kill!
    have h12 (y0 y1 y2 y3 t : K) :
        (eval (pt4 y0 y1 0 0) Dr - eval (pt4 y0 y1 y2 y3) Dr) * t -
          ε * y3 * eval (pt4 y0 y2 0 t) Dr - y2 * eval (pt4 y0 y3 0 t) Dr = 0 := by
      have hid := hDr_id 1 2 (mkEta y0 y1 y2 y3 0 0 t)
      simp only [Bool.false_eq_true, ↓reduceIte, pderiv_w3_E2PolyN0] at hid
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
      simp only [show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
        show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
        show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
        show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
        hmk_D1, hmk_D2, hmk_D3, hmk_D4] at hid
      simp [A10Mat, mkEta, edgeV] at hid
      rcases hε with rfl | rfl <;> first | linear_combination hid | linear_combination -hid
    have h34 (y0 y1 y2 y3 t : K) :
        (eval (pt4 y0 y1 y2 y3) Dr - eval (pt4 y0 0 0 y3) Dr) * t +
          y2 * eval (pt4 y0 t 0 y1) Dr + ε * y1 * eval (pt4 y0 t 0 y2) Dr = 0 := by
      have hid := hDr_id 3 4 (mkEta y0 t 0 y1 0 y2 y3)
      simp only [Bool.false_eq_true, ↓reduceIte, pderiv_w3_E2PolyN0] at hid
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
      simp only [show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
        show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
        show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
        hmk_D1, hmk_D2, hmk_D3, hmk_D4] at hid
      simp [A10Mat, mkEta, edgeV] at hid
      rcases hε with rfl | rfl <;> first | linear_combination hid | linear_combination -hid
    -- 1. Additive separation `f(y0, y1, y2, y3) = f(y0, y1, 0, 0) + f(y0, 0, y2, 0) + f(y0, 0, 0, y3)`:
    have hsep1 (y0 y1 y2 y3 : K) :
        eval (pt4 y0 y1 y2 y3) Dr = eval (pt4 y0 y1 0 0) Dr + eval (pt4 y0 0 y2 y3) Dr := by
      have a1 := h12 y0 y1 y2 y3 1
      have a0 := h12 y0 0 y2 y3 1
      have h00 := hdiag4 y0 0
      linear_combination -(a1 - a0) - h00
    have hsep2 (y0 y2 y3 : K) :
        eval (pt4 y0 0 y2 y3) Dr = eval (pt4 y0 0 y2 0) Dr + eval (pt4 y0 0 0 y3) Dr := by
      have b1 := h34 y0 0 y2 y3 1
      have b0 := h34 y0 0 y2 0 1
      have h00 := hdiag4 y0 0
      linear_combination (b1 - b0) - h00
    have hsep (y0 y1 y2 y3 : K) :
        eval (pt4 y0 y1 y2 y3) Dr =
          eval (pt4 y0 y1 0 0) Dr + eval (pt4 y0 0 y2 0) Dr + eval (pt4 y0 0 0 y3) Dr := by
      rw [hsep1, hsep2, add_assoc]
    -- 2. From `h34 y0 0 1 0 1` and `hdiag4 y0 1`, `f3(y0, 1) = 0`, hence `f2 = f3 = f1 = 0`!
    have hf_zero (y0 y1 y2 y3 : K) : eval (pt4 y0 y1 y2 y3) Dr = 0 := by
      have hd1 := hdiag4 y0 1
      rw [hsep y0 1 1 1] at hd1
      have h34_spec := h34 y0 0 1 0 1
      rw [hdiag4 y0 0] at h34_spec
      have hf3_1 : eval (pt4 y0 0 0 1) Dr = 0 := by linear_combination hd1 - h34_spec
      have hf2_all : eval (pt4 y0 0 y2 0) Dr = 0 := by
        have h := h12 y0 0 y2 0 1
        rw [hdiag4 y0 0, hf3_1] at h; linear_combination -h
      have hf2_1 : eval (pt4 y0 0 1 0) Dr = 0 := by
        have h := h12 y0 0 1 0 1
        rw [hdiag4 y0 0, hf3_1] at h; linear_combination -h
      have hf3_all : eval (pt4 y0 0 0 y3) Dr = 0 := by
        have h := h12 y0 0 1 0 y3
        rw [hdiag4 y0 0, hf2_1] at h; linear_combination -h
      have hf1_1 : eval (pt4 y0 1 0 0) Dr = 0 := by linear_combination h34_spec - hf2_1
      have hf1_all : eval (pt4 y0 y1 0 0) Dr = 0 := by
        have h := h12 y0 0 1 y1 0
        rw [hf1_1] at h; linear_combination -h
      rw [hsep, hf1_all, hf2_all, hf3_all]; ring
    apply hDr_ne; refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]
    rw [heval_agree (w₂ := pt4 (w (singV 0)) (w (lagW3 1)) (w (lagW3 2)) (w (lagW3 3))) (by
      simp [pt4, show lagW3 1 ≠ singV 0 by decide, show lagW3 2 ≠ singV 0 by decide,
        show lagW3 3 ≠ singV 0 by decide, show lagW3 2 ≠ lagW3 1 by decide,
        show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide])]
    exact hf_zero _ _ _ _
  · -- **`(E2, P1)` (`isP1 = true`):** 5-line specialization `t = -(y1 + ε*y2 + y3)` kills `lagW3 2, 3`,
    -- and symmetrically `(3, 4)` kills `lagW3 1, 2` → `Dr = C α * X (singV 0)^r`, killed by `hdiag4 1 0`!
    have hkill_23 : ∀ y0 y1 y2 y3 : K, eval (pt4 y0 y1 y2 y3) Dr = eval (pt4 y0 y1 0 0) Dr := by
      -- For fixed `y0, y2, y3`, the polynomial in `y1` vanishes on `y1 ≠ 0 ∧ y1 + ε*y2 + y3 ≠ 0`!
      intro y0 y1 y2 y3
      have hopen (z : K) (hz1 : z ≠ 0) (hz2 : z + ε * y2 + y3 ≠ 0) :
          eval (pt4 y0 z y2 y3) Dr = eval (pt4 y0 z 0 0) Dr := by
        let t : K := -(z + ε * y2 + y3)
        have hid := hDr_id 1 2 (mkEta y0 z y2 y3 0 0 t)
        simp only [↓reduceIte, pderiv_w3_E2PolyN0, pderiv_w3_P1Poly, hP1_A, hE2_A] at hid
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
        simp only [show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
          show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
          show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
          show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
          hmk_D1, hmk_D2, hmk_D3, hmk_D4] at hid
        simp [A10Mat, hg0, hg1, hg2, hg3, mkEta, edgeV] at hid
        have hfac : g1 ^ 2 * t * z * (eval (pt4 y0 z y2 y3) Dr - eval (pt4 y0 z 0 0) Dr) = 0 := by
          dsimp only [t] at hid ⊢
          rcases hε with rfl | rfl <;> first | linear_combination hid | linear_combination -hid
        have ht_ne : t ≠ 0 := neg_ne_zero.mpr hz2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hg1_ne) ht_ne) hz1))
      -- Extend from `z ≠ 0 ∧ z ≠ -(ε*y2 + y3)` to ALL `y1` via univariate polynomial vanishing on cofinite set!
      let q : Polynomial K :=
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 1 then Polynomial.X else Polynomial.C (pt4 y0 0 y2 y3 v)) Dr -
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 1 then Polynomial.X else Polynomial.C (pt4 y0 0 0 0 v)) Dr
      have hq_eval (z : K) : q.eval z = eval (pt4 y0 z y2 y3) Dr - eval (pt4 y0 z 0 0) Dr := by
        have hgen (a b : K) :
            (MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 1 then Polynomial.X else Polynomial.C (pt4 y0 0 a b v)) Dr).eval z =
              eval (pt4 y0 z a b) Dr := by
          have h1 (F : MvPolynomial (Vertex 4) K) :
              (MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 1 then Polynomial.X else Polynomial.C (pt4 y0 0 a b v)) F).eval z =
                eval (fun v ↦ if v = lagW3 1 then z else pt4 y0 0 a b v) F := by
            induction F using MvPolynomial.induction_on with
            | C r => simp
            | add p1 p2 hp1 hp2 => simp only [eval₂_add, Polynomial.eval_add, map_add, hp1, hp2]
            | mul_X p1 v ih =>
              simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
              split_ifs <;> simp
          rw [h1]; refine congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun v ↦ ?_)
          by_cases hv : v = lagW3 1
          · subst hv; simp [pt4, show lagW3 1 ≠ singV 0 by decide]
          · simp [hv, pt4]
        dsimp only [q]; rw [Polynomial.eval_sub, hgen y2 y3, hgen 0 0]
      have hq0 : q = 0 := by
        by_contra hne
        have hinf : Set.Infinite {z : K | q.eval z = 0} := by
          have hsub : (Set.univ \ ({0, -(ε * y2 + y3)} : Set K)) ⊆ {z : K | q.eval z = 0} := by
            intro z hz
            simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
            change q.eval z = 0
            rw [hq_eval, hopen z hz.1 (fun h ↦ hz.2 (by linear_combination h)), sub_self]
          exact (Set.infinite_univ.sdiff (Set.toFinite _)).mono hsub
        exact hinf ((Polynomial.roots q).toFinset.finite_toSet.subset fun z hz ↦ by
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
            Polynomial.IsRoot.def]
          exact hz)
      have := congrArg (Polynomial.eval y1) hq0
      rw [hq_eval, Polynomial.eval_zero] at this
      exact sub_eq_zero.mp this
    have hkill_12 : ∀ y0 y1 y2 y3 : K, eval (pt4 y0 y1 y2 y3) Dr = eval (pt4 y0 0 0 y3) Dr := by
      intro y0 y1 y2 y3
      have hopen (z : K) (hz1 : z ≠ 0) (hz2 : z + y1 + ε * y2 ≠ 0) :
          eval (pt4 y0 y1 y2 z) Dr = eval (pt4 y0 0 0 z) Dr := by
        let t : K := -(z + y1 + ε * y2)
        have hid := hDr_id 3 4 (mkEta y0 t 0 y1 0 y2 z)
        simp only [↓reduceIte, pderiv_w3_E2PolyN0, pderiv_w3_P1Poly, hP1_A, hE2_A] at hid
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
        simp only [show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
          show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
          show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
          show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
          hmk_D1, hmk_D2, hmk_D3, hmk_D4] at hid
        simp [A10Mat, hg0, hg1, hg2, hg3, mkEta, edgeV] at hid
        have hfac : g1 ^ 2 * t * z * (eval (pt4 y0 y1 y2 z) Dr - eval (pt4 y0 0 0 z) Dr) = 0 := by
          dsimp only [t] at hid ⊢
          rcases hε with rfl | rfl <;> first | linear_combination hid | linear_combination -hid
        have ht_ne : t ≠ 0 := neg_ne_zero.mpr hz2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hg1_ne) ht_ne) hz1))
      let q : Polynomial K :=
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 3 then Polynomial.X else Polynomial.C (pt4 y0 y1 y2 0 v)) Dr -
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 3 then Polynomial.X else Polynomial.C (pt4 y0 0 0 0 v)) Dr
      have hq_eval (z : K) : q.eval z = eval (pt4 y0 y1 y2 z) Dr - eval (pt4 y0 0 0 z) Dr := by
        have hgen (a b : K) :
            (MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 3 then Polynomial.X else Polynomial.C (pt4 y0 a b 0 v)) Dr).eval z =
              eval (pt4 y0 a b z) Dr := by
          have h1 (F : MvPolynomial (Vertex 4) K) :
              (MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 3 then Polynomial.X else Polynomial.C (pt4 y0 a b 0 v)) F).eval z =
                eval (fun v ↦ if v = lagW3 3 then z else pt4 y0 a b 0 v) F := by
            induction F using MvPolynomial.induction_on with
            | C r => simp
            | add p1 p2 hp1 hp2 => simp only [eval₂_add, Polynomial.eval_add, map_add, hp1, hp2]
            | mul_X p1 v ih =>
              simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
              split_ifs <;> simp
          rw [h1]; refine congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun v ↦ ?_)
          by_cases hv : v = lagW3 3
          · subst hv; simp [pt4, show lagW3 3 ≠ singV 0 by decide, show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide]
          · simp [hv, pt4]
        dsimp only [q]; rw [Polynomial.eval_sub, hgen y1 y2, hgen 0 0]
      have hq0 : q = 0 := by
        by_contra hne
        have hinf : Set.Infinite {z : K | q.eval z = 0} := by
          have hsub : (Set.univ \ ({0, -(y1 + ε * y2)} : Set K)) ⊆ {z : K | q.eval z = 0} := by
            intro z hz
            simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
            change q.eval z = 0
            rw [hq_eval, hopen z hz.1 (fun h ↦ hz.2 (by linear_combination h)), sub_self]
          exact (Set.infinite_univ.sdiff (Set.toFinite _)).mono hsub
        exact hinf ((Polynomial.roots q).toFinset.finite_toSet.subset fun z hz ↦ by
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
            Polynomial.IsRoot.def]
          exact hz)
      have := congrArg (Polynomial.eval y3) hq0
      rw [hq_eval, Polynomial.eval_zero] at this
      exact sub_eq_zero.mp this
    -- Now `eval (pt4 y0 y1 y2 y3) Dr = eval (pt4 y0 0 0 0) Dr = eval (pt4 y0 0 0 0) Dr = 0` by `hdiag4 y0 0`!
    apply hDr_ne; refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]
    calc eval w Dr = eval (pt4 (w (singV 0)) (w (lagW3 1)) (w (lagW3 2)) (w (lagW3 3))) Dr :=
          heval_agree (by simp [pt4, show lagW3 1 ≠ singV 0 by decide, show lagW3 2 ≠ singV 0 by decide,
            show lagW3 3 ≠ singV 0 by decide, show lagW3 2 ≠ lagW3 1 by decide,
            show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide])
      _ = eval (pt4 (w (singV 0)) (w (lagW3 1)) 0 0) Dr := hkill_23 _ _ _ _
      _ = eval (pt4 (w (singV 0)) 0 0 0) Dr := hkill_12 _ _ _ _
      _ = 0 := hdiag4 (w (singV 0)) 0

/-- Exact `revDir` transfer of `false_of_dr_E2PolyN0_diag` to `E2PolyN3 g0 ε` on `{0, 1, 2}`
(`g = (g0, ε * g0, g0, 0)`, `ε ∈ {1, -1}`)! -/
theorem false_of_dr_E2PolyN3_diag [CharZero K] {g : Fin 4 → K} {g0 ε : K}
    (hg3 : g 3 = 0) (hg0 : g 0 = g0) (hg1 : g 1 = ε * g0) (hg2 : g 2 = g0)
    (hg0_ne : g0 ≠ 0) (hε : ε = 1 ∨ ε = -1)
    {Dr : MvPolynomial (Vertex 4) K}
    (hDr_ne : Dr ≠ 0)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hdiag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    (isP1 : Bool)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 g0 ε)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (E2PolyN3 g0 ε) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))
         else
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 g0 ε))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 g0 ε)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (E2PolyN3 g0 ε) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))
         else
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 g0 ε))) *
        eval (lowEta η (j.succAbove q)) Dr) :
    False := by
  -- Reverse coordinates of `Vertex 4` (`rev4 v i := v (Fin.rev i)`) and `Vertex 5` (`rev5 u i := u (Fin.rev i)`):
  let rev4 : Vertex 4 → Vertex 4 := fun v i ↦ v (Fin.rev i)
  let rev5 : Vertex 5 → Vertex 5 := fun u i ↦ u (Fin.rev i)
  have hrev4_inv : Function.Involutive rev4 := fun v ↦ funext fun i ↦ by simp [rev4]
  have hrev4_inj : Function.Injective rev4 := hrev4_inv.injective
  have hrev4_bot : rev4 bot4V = bot4V := by decide
  have hrev4_top : rev4 top4V = top4V := by decide
  have hrev4_wt : ∀ v : Vertex 4, Cube.weight (rev4 v) = Cube.weight v := by decide
  let Dr' : MvPolynomial (Vertex 4) K := MvPolynomial.rename rev4 Dr
  have hDr'_ne : Dr' ≠ 0 := fun h0 ↦
    hDr_ne (MvPolynomial.rename_injective rev4 hrev4_inj (h0.trans (map_zero _).symm))
  have hDr'_bot : Dr'.degreeOf bot4V = 0 := by
    have := MvPolynomial.degreeOf_rename_of_injective (p := Dr) hrev4_inj bot4V
    rwa [hrev4_bot, hDr_bot] at this
  have hDr'_top : Dr'.degreeOf top4V = 0 := by
    have := MvPolynomial.degreeOf_rename_of_injective (p := Dr) hrev4_inj top4V
    rwa [hrev4_top, hDr_top] at this
  have hdiag' (t₁ t₃ : K) :
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr' = 0 := by
    dsimp only [Dr']; rw [eval_rename]
    have hcomp : (fun v : Vertex 4 ↦ if Cube.weight (rev4 v) = 1 then t₁ else if Cube.weight (rev4 v) = 3 then t₃ else 0) =
        (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) :=
      funext fun v ↦ by rw [hrev4_wt v]
    exact hcomp ▸ hdiag t₁ t₃
  refine false_of_dr_E2PolyN0_diag (g := revG g) hg3 hg2 hg1 hg0 hg0_ne hε hDr'_ne hDr'_bot hDr'_top hdiag' isP1 ?_
  intro i j η
  have hid := hDr_id (Fin.rev i) (Fin.rev j) (fun u ↦ η (rev5 u))
  have hrev_edge : ∀ k : Fin 10, rev5 (edgeV k) = edgeV (revEdge k) := by decide
  have hrev_succAbove : ∀ (m : Fin 5) (q : Fin 4), (Fin.rev m).succAbove (Fin.rev q) = Fin.rev (m.succAbove q) := by decide
  have hrev_lowEta (m : Fin 5) :
      eval (lowEta (fun u ↦ η (rev5 u)) (Fin.rev m)) Dr = eval (lowEta η m) Dr' := by
    dsimp only [Dr']; rw [eval_rename]
    refine congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun v ↦ ?_)
    have h1 : ∀ (m' : Fin 5) (v' : Vertex 4), rev5 (Fin.insertNth (Fin.rev m') false v') =
        Fin.insertNth m' false (rev4 v') := by decide
    dsimp only [lowEta, Function.comp_apply]
    by_cases hv : v = top4V
    · subst hv; simp [hrev4_top]
    · have hv' : rev4 v ≠ top4V := fun h ↦ hv (hrev4_inj (h.trans hrev4_top.symm))
      rw [ite_eq_right hv, ite_eq_right hv', h1 m v]
  have hA_eq (m : Fin 5) :
      A10Mat g (Fin.rev m) (fun k ↦ η (rev5 (edgeV k))) =
        A10Mat (revG g) m (fun k ↦ η (edgeV k)) ∘ revW23 := by
    have h := A10Mat_revDir (revG g) m (fun k ↦ η (edgeV k))
    rw [revG_involutive] at h
    have harg : (fun k ↦ η (rev5 (edgeV k))) = (fun k ↦ η (edgeV k)) ∘ revEdge :=
      funext fun k ↦ by simp [hrev_edge k]
    rw [harg]; exact h
  have hE2_eval (w : Fin 10 → K) : eval (w ∘ revW23) (E2PolyN3 g0 ε) = eval w (E2PolyN0 g0 ε) := by
    rw [E2PolyN3, eval_rename]
    have hc : (w ∘ revW23) ∘ revW23 = w := funext fun k ↦ by simp [revW23_involutive k]
    rw [hc]
  have hP1_eval (w : Fin 10 → K) : eval (w ∘ revW23) (P1Poly g) = eval w (P1Poly (revG g)) := by
    rw [← rename_revW23_P1Poly g, eval_rename]
  have hpderiv_E2N3 (w : Fin 10 → K) (q : Fin 4) :
      eval (w ∘ revW23) (pderiv ⟨(Fin.rev q).1 + 6, by omega⟩ (E2PolyN3 g0 ε)) =
        eval w (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g0 ε)) := by
    rw [pderiv_w3_E2PolyN0]
    fin_cases q <;>
      · unfold E2PolyN3 E2PolyN0
        simp [map_sub, map_add, map_mul, rename_X, revW23, Derivation.leibniz, pderiv_X]
        try ring
  have hsum_side (m : Fin 5) :
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat (revG g) j (fun k ↦ η (edgeV k))) (P1Poly (revG g)) *
            eval (A10Mat (revG g) m (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g0 ε)) -
          eval (A10Mat (revG g) j (fun k ↦ η (edgeV k))) (E2PolyN0 g0 ε) *
            eval (A10Mat (revG g) m (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly (revG g)))
         else
          eval (A10Mat (revG g) m (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g0 ε))) *
        eval (lowEta η (m.succAbove q)) Dr' =
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat g (Fin.rev j) (fun k ↦ η (rev5 (edgeV k)))) (P1Poly g) *
            eval (A10Mat g (Fin.rev m) (fun k ↦ η (rev5 (edgeV k)))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 g0 ε)) -
          eval (A10Mat g (Fin.rev j) (fun k ↦ η (rev5 (edgeV k)))) (E2PolyN3 g0 ε) *
            eval (A10Mat g (Fin.rev m) (fun k ↦ η (rev5 (edgeV k)))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))
         else
          eval (A10Mat g (Fin.rev m) (fun k ↦ η (rev5 (edgeV k)))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 g0 ε))) *
        eval (lowEta (fun u ↦ η (rev5 u)) ((Fin.rev m).succAbove q)) Dr := by
    refine Finset.sum_equiv Fin.revPerm (fun _ ↦ by simp) fun q _ ↦ ?_
    simp only [Fin.revPerm_apply, hA_eq, hE2_eval, hP1_eval, hpderiv_E2N3, pderiv_w3_P1Poly,
      revG, hrev_succAbove, hrev_lowEta]
  have hsum_side' (m : Fin 5) :
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat (revG g) i (fun k ↦ η (edgeV k))) (P1Poly (revG g)) *
            eval (A10Mat (revG g) m (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g0 ε)) -
          eval (A10Mat (revG g) i (fun k ↦ η (edgeV k))) (E2PolyN0 g0 ε) *
            eval (A10Mat (revG g) m (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly (revG g)))
         else
          eval (A10Mat (revG g) m (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g0 ε))) *
        eval (lowEta η (m.succAbove q)) Dr' =
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat g (Fin.rev i) (fun k ↦ η (rev5 (edgeV k)))) (P1Poly g) *
            eval (A10Mat g (Fin.rev m) (fun k ↦ η (rev5 (edgeV k)))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 g0 ε)) -
          eval (A10Mat g (Fin.rev i) (fun k ↦ η (rev5 (edgeV k)))) (E2PolyN3 g0 ε) *
            eval (A10Mat g (Fin.rev m) (fun k ↦ η (rev5 (edgeV k)))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))
         else
          eval (A10Mat g (Fin.rev m) (fun k ↦ η (rev5 (edgeV k)))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 g0 ε))) *
        eval (lowEta (fun u ↦ η (rev5 u)) ((Fin.rev m).succAbove q)) Dr := by
    refine Finset.sum_equiv Fin.revPerm (fun _ ↦ by simp) fun q _ ↦ ?_
    simp only [Fin.revPerm_apply, hA_eq, hE2_eval, hP1_eval, hpderiv_E2N3, pderiv_w3_P1Poly,
      revG, hrev_succAbove, hrev_lowEta]
  rw [hsum_side i, hsum_side' j]; exact hid

private lemma eval_raw_eq_lowEta_ae {Dr : MvPolynomial (Vertex 4) K}
    (hDr_top : Dr.degreeOf top4V = 0) (m : Fin 5) (η : Vertex 5 → K) :
    eval (fun v ↦ η (Fin.insertNth m false v)) Dr = eval (lowEta η m) Dr := by
  rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hvt : v = top4V
  · subst hvt
    have hle := monomial_le_degreeOf top4V hs
    rw [hDr_top] at hle
    have hs0 : s top4V = 0 := by omega
    rw [hs0, pow_zero, pow_zero]
  · simp [lowEta, hvt]

private lemma eval_P1Poly_A10Mat_inv [Infinite K] (g : Fin 4 → K) (i j : Fin 5) (x : Fin 10 → K) :
    eval (A10Mat g j x) (P1Poly g) = eval (A10Mat g i x) (P1Poly g) := by
  have hj := congrArg (MvPolynomial.eval x) (aeval_A10Poly_P1Poly g j)
  have hi := congrArg (MvPolynomial.eval x) (aeval_A10Poly_P1Poly g i)
  simp only [eval_aeval_A10Poly] at hj hi
  exact hj.trans hi.symm

private lemma eval_P2Poly_A10Mat_inv (g : Fin 4 → K) (hg_eq : ∀ q : Fin 4, g q = g 0)
    (i j : Fin 5) (x : Fin 10 → K) :
    eval (A10Mat g j x) (P2Poly (g 0)) = eval (A10Mat g i x) (P2Poly (g 0)) := by
  have h0 (m : Fin 5) : eval (A10Mat g m x) (P2Poly (g 0)) = eval (A10Mat g 0 x) (P2Poly (g 0)) := by
    simp only [P2Poly, map_sub, map_add, map_mul, eval_C, eval_X]
    fin_cases m <;> simp [A10Mat, hg_eq 1, hg_eq 2, hg_eq 3] <;> ring
  exact (h0 j).trans (h0 i).symm

private lemma eval_P2AltPoly_A10Mat_inv (g : Fin 4 → K)
    (hg1 : g 1 = -g 0) (hg2 : g 2 = g 0) (hg3 : g 3 = -g 0)
    (i j : Fin 5) (x : Fin 10 → K) :
    eval (A10Mat g j x) (P2AltPoly (g 0)) = eval (A10Mat g i x) (P2AltPoly (g 0)) := by
  have h0 (m : Fin 5) : eval (A10Mat g m x) (P2AltPoly (g 0)) = eval (A10Mat g 0 x) (P2AltPoly (g 0)) := by
    simp only [P2AltPoly, map_add, map_sub, map_mul, map_neg, eval_C, eval_X]
    fin_cases m <;> simp [A10Mat, hg1, hg2, hg3] <;> ring
  exact (h0 j).trans (h0 i).symm

private lemma dr_pr_swap_ae {g : Fin 4 → K} {p r : MvPolynomial (Fin 10) K}
    {Dr : MvPolynomial (Vertex 4) K}
    (hDr_pr : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) r *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ p) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) p *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ r)) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) r *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ p) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) p *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ r)) *
        eval (lowEta η (j.succAbove q)) Dr) :
    ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) p *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ r) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) r *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ p)) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) p *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ r) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) r *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ p)) *
        eval (lowEta η (j.succAbove q)) Dr := by
  intro i j η
  have h := congrArg Neg.neg (hDr_pr i j η)
  simp only [← Finset.sum_neg_distrib] at h
  refine Eq.trans ?_ (h.trans ?_) <;> refine Finset.sum_congr rfl fun q _ ↦ by ring

private lemma false_of_relPrime_mul_ae {p r F : MvPolynomial (Fin 10) K} {α β : K}
    (hRP : IsRelPrime p r) (hp : p = C α * F) (hr : r = C β * F)
    (hF0 : eval (0 : Fin 10 → K) F = 0) : False := by
  have hu := hRP (show F ∣ p from ⟨C α, by rw [hp, mul_comm]⟩)
    (show F ∣ r from ⟨C β, by rw [hr, mul_comm]⟩)
  obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
  have hev0 := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hu'
  rw [map_mul, map_one, hF0, zero_mul] at hev0
  exact zero_ne_one hev0

private lemma dr_coord_vanish_of_dr_pr_P1_C [Infinite K] {g : Fin 4 → K}
    {Dr : MvPolynomial (Vertex 4) K} {α β : K}
    (hDr_top : Dr.degreeOf top4V = 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (C β) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * P1Poly g)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (C α * P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (C β) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * P1Poly g)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (C α * P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β))) *
        eval (lowEta η (j.succAbove q)) Dr) :
    ∀ q : Fin 4, g q ≠ 0 → ∀ v : Vertex 4, v q = true → Dr.degreeOf v = 0 := by
  refine dr_coord_vanish_of_P1_A10 hDr_top fun i j η ↦ ?_
  have hij := h i j η
  simp only [pderiv_C, pderiv_C_mul, map_mul, eval_C, map_zero, mul_zero, sub_zero, pderiv_w3_P1Poly] at hij
  have hfac : β * α * (∑ q : Fin 4, g q * eval (lowEta η (i.succAbove q)) Dr) =
      β * α * (∑ q : Fin 4, g q * eval (lowEta η (j.succAbove q)) Dr) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Eq.trans ?_ (hij.trans ?_) <;> refine Finset.sum_congr rfl fun q _ ↦ by ring
  exact mul_left_cancel₀ (mul_ne_zero hβ hα) hfac

private lemma false_of_dr_pr_P2_C [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = g 0) (hg2 : g 2 = g 0) (hg3 : g 3 = g 0)
    {Dr : MvPolynomial (Vertex 4) K} {r_ord : ℕ} (hr2 : 2 ≤ r_ord)
    (hDr_ne : Dr ≠ 0) (hDr_hom : Dr.IsHomogeneous r_ord)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (C β) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * P2Poly (g 0))) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (C α * P2Poly (g 0)) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (C β) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * P2Poly (g 0))) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (C α * P2Poly (g 0)) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β))) *
        eval (lowEta η (j.succAbove q)) Dr) : False := by
  have hg_eq : ∀ q : Fin 4, g q = g 0 := fun q ↦ by
    fin_cases q <;> first | rfl | exact hg1 | exact hg2 | exact hg3
  refine false_of_dr_P2_uncond hg0 hg_eq hr2 hDr_ne hDr_hom hDr_bot hDr_top fun i j η ↦ ?_
  have hij := h i j η
  simp only [pderiv_C, pderiv_C_mul, map_mul, eval_C, map_zero, mul_zero, sub_zero,
    eval_raw_eq_lowEta_ae hDr_top] at hij ⊢
  have hfac : β * α * ∑ q : Fin 4,
        eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) *
          eval (lowEta η (i.succAbove q)) Dr =
      β * α * ∑ q : Fin 4,
        eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) *
          eval (lowEta η (j.succAbove q)) Dr := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Eq.trans ?_ (hij.trans ?_) <;> refine Finset.sum_congr rfl fun q _ ↦ by ring
  exact mul_left_cancel₀ (mul_ne_zero hβ hα) hfac

private lemma false_of_dr_pr_P2_P1 [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = g 0) (hg2 : g 2 = g 0) (hg3 : g 3 = g 0)
    {Dr : MvPolynomial (Vertex 4) K} {r_ord : ℕ} (hr2 : 2 ≤ r_ord)
    (hDr_ne : Dr ≠ 0) (hDr_hom : Dr.IsHomogeneous r_ord)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (C β * P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * P2Poly (g 0))) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (C α * P2Poly (g 0)) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β * P1Poly g))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (C β * P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * P2Poly (g 0))) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (C α * P2Poly (g 0)) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β * P1Poly g))) *
        eval (lowEta η (j.succAbove q)) Dr) : False := by
  have hg_eq : ∀ q : Fin 4, g q = g 0 := fun q ↦ by
    fin_cases q <;> first | rfl | exact hg1 | exact hg2 | exact hg3
  refine false_of_dr_P2_P1_uncond hg0 hg_eq hr2 hDr_ne hDr_hom hDr_bot hDr_top fun i j η ↦ ?_
  have hij := h i j η
  simp only [pderiv_C_mul, map_sub, map_mul, eval_C, eval_raw_eq_lowEta_ae hDr_top] at hij ⊢
  have hfac : β * α * ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (P2Poly (g 0)) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
        eval (lowEta η (i.succAbove q)) Dr =
      β * α * ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (P2Poly (g 0)) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
        eval (lowEta η (j.succAbove q)) Dr := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Eq.trans ?_ (hij.trans ?_) <;>
      refine Finset.sum_congr rfl fun q _ ↦ by
        rw [eval_P1Poly_A10Mat_inv g i j, eval_P2Poly_A10Mat_inv g hg_eq i j]; ring
  exact mul_left_cancel₀ (mul_ne_zero hβ hα) hfac

private lemma false_of_dr_pr_P2Alt_C [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = -g 0) (hg2 : g 2 = g 0) (hg3 : g 3 = -g 0)
    {Dr : MvPolynomial (Vertex 4) K} {r_ord : ℕ} (hr2 : 2 ≤ r_ord)
    (hDr_ne : Dr ≠ 0) (hDr_hom : Dr.IsHomogeneous r_ord)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (C β) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * P2AltPoly (g 0))) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (C α * P2AltPoly (g 0)) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (C β) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * P2AltPoly (g 0))) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (C α * P2AltPoly (g 0)) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β))) *
        eval (lowEta η (j.succAbove q)) Dr) : False := by
  refine false_of_dr_P2Alt_uncond hg0 rfl hg1 hg2 hg3 hr2 hDr_ne hDr_hom hDr_bot hDr_top fun i j η ↦ ?_
  have hij := h i j η
  simp only [pderiv_C, pderiv_C_mul, map_mul, eval_C, map_zero, mul_zero, sub_zero,
    eval_raw_eq_lowEta_ae hDr_top] at hij ⊢
  have hfac : β * α * ∑ q : Fin 4,
        eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0))) *
          eval (lowEta η (i.succAbove q)) Dr =
      β * α * ∑ q : Fin 4,
        eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0))) *
          eval (lowEta η (j.succAbove q)) Dr := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Eq.trans ?_ (hij.trans ?_) <;> refine Finset.sum_congr rfl fun q _ ↦ by ring
  exact mul_left_cancel₀ (mul_ne_zero hβ hα) hfac

private lemma false_of_dr_pr_P2Alt_P1 [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = -g 0) (hg2 : g 2 = g 0) (hg3 : g 3 = -g 0)
    {Dr : MvPolynomial (Vertex 4) K} {r_ord : ℕ} (hr2 : 2 ≤ r_ord)
    (hDr_ne : Dr ≠ 0) (hDr_hom : Dr.IsHomogeneous r_ord)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (C β * P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * P2AltPoly (g 0))) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (C α * P2AltPoly (g 0)) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β * P1Poly g))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (C β * P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * P2AltPoly (g 0))) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (C α * P2AltPoly (g 0)) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β * P1Poly g))) *
        eval (lowEta η (j.succAbove q)) Dr) : False := by
  refine false_of_dr_P2Alt_P1_uncond hg0 rfl hg1 hg2 hg3 hr2 hDr_ne hDr_hom hDr_bot hDr_top fun i j η ↦ ?_
  have hij := h i j η
  simp only [pderiv_C_mul, map_sub, map_mul, eval_C, eval_raw_eq_lowEta_ae hDr_top] at hij ⊢
  have hfac : β * α * ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0))) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (P2AltPoly (g 0)) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
        eval (lowEta η (i.succAbove q)) Dr =
      β * α * ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly (g 0))) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (P2AltPoly (g 0)) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
        eval (lowEta η (j.succAbove q)) Dr := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Eq.trans ?_ (hij.trans ?_) <;>
      refine Finset.sum_congr rfl fun q _ ↦ by
        rw [eval_P1Poly_A10Mat_inv g i j, eval_P2AltPoly_A10Mat_inv g hg1 hg2 hg3 i j]; ring
  exact mul_left_cancel₀ (mul_ne_zero hβ hα) hfac

private lemma false_of_dr_pr_E2N0_C [CharZero K] {g : Fin 4 → K} {ε : K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hε : ε = 1 ∨ ε = -1) (hg2 : g 2 = ε * g 1) (hg3 : g 3 = g 1)
    {Dr : MvPolynomial (Vertex 4) K}
    (hDr_ne : Dr ≠ 0) (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hdiag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (C β) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * E2PolyN0 (g 1) ε)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (C α * E2PolyN0 (g 1) ε) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (C β) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * E2PolyN0 (g 1) ε)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (C α * E2PolyN0 (g 1) ε) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β))) *
        eval (lowEta η (j.succAbove q)) Dr) : False := by
  refine false_of_dr_E2PolyN0_diag hg0 rfl hg2 hg3 hg1 hε hDr_ne hDr_bot hDr_top hdiag false fun i j η ↦ ?_
  have hij := h i j η
  simp only [Bool.false_eq_true, ↓reduceIte, pderiv_C, pderiv_C_mul, map_mul, eval_C, map_zero, mul_zero, sub_zero] at hij ⊢
  have hfac : β * α * ∑ q : Fin 4,
        eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) *
          eval (lowEta η (i.succAbove q)) Dr =
      β * α * ∑ q : Fin 4,
        eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) *
          eval (lowEta η (j.succAbove q)) Dr := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Eq.trans ?_ (hij.trans ?_) <;> refine Finset.sum_congr rfl fun q _ ↦ by ring
  exact mul_left_cancel₀ (mul_ne_zero hβ hα) hfac

private lemma false_of_dr_pr_E2N0_P1 [CharZero K] {g : Fin 4 → K} {ε : K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hε : ε = 1 ∨ ε = -1) (hg2 : g 2 = ε * g 1) (hg3 : g 3 = g 1)
    {Dr : MvPolynomial (Vertex 4) K}
    (hDr_ne : Dr ≠ 0) (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hdiag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (C β * P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * E2PolyN0 (g 1) ε)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (C α * E2PolyN0 (g 1) ε) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β * P1Poly g))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (C β * P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * E2PolyN0 (g 1) ε)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (C α * E2PolyN0 (g 1) ε) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β * P1Poly g))) *
        eval (lowEta η (j.succAbove q)) Dr) : False := by
  refine false_of_dr_E2PolyN0_diag hg0 rfl hg2 hg3 hg1 hε hDr_ne hDr_bot hDr_top hdiag true fun i j η ↦ ?_
  have hij := h i j η
  simp only [↓reduceIte, pderiv_C_mul, map_mul, eval_C] at hij ⊢
  have hfac : β * α * ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (E2PolyN0 (g 1) ε) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
        eval (lowEta η (i.succAbove q)) Dr =
      β * α * ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (E2PolyN0 (g 1) ε) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
        eval (lowEta η (j.succAbove q)) Dr := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Eq.trans ?_ (hij.trans ?_) <;> refine Finset.sum_congr rfl fun q _ ↦ by ring
  exact mul_left_cancel₀ (mul_ne_zero hβ hα) hfac

private lemma false_of_dr_pr_E2N3_C [CharZero K] {g : Fin 4 → K} {ε : K}
    (hg3 : g 3 = 0) (hg0 : g 0 ≠ 0) (hε : ε = 1 ∨ ε = -1) (hg1 : g 1 = ε * g 0) (hg2 : g 2 = g 0)
    {Dr : MvPolynomial (Vertex 4) K}
    (hDr_ne : Dr ≠ 0) (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hdiag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (C β) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * E2PolyN3 (g 0) ε)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (C α * E2PolyN3 (g 0) ε) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (C β) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * E2PolyN3 (g 0) ε)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (C α * E2PolyN3 (g 0) ε) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β))) *
        eval (lowEta η (j.succAbove q)) Dr) : False := by
  refine false_of_dr_E2PolyN3_diag hg3 rfl hg1 hg2 hg0 hε hDr_ne hDr_bot hDr_top hdiag false fun i j η ↦ ?_
  have hij := h i j η
  simp only [Bool.false_eq_true, ↓reduceIte, pderiv_C, pderiv_C_mul, map_mul, eval_C, map_zero, mul_zero, sub_zero] at hij ⊢
  have hfac : β * α * ∑ q : Fin 4,
        eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 (g 0) ε)) *
          eval (lowEta η (i.succAbove q)) Dr =
      β * α * ∑ q : Fin 4,
        eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 (g 0) ε)) *
          eval (lowEta η (j.succAbove q)) Dr := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Eq.trans ?_ (hij.trans ?_) <;> refine Finset.sum_congr rfl fun q _ ↦ by ring
  exact mul_left_cancel₀ (mul_ne_zero hβ hα) hfac

private lemma false_of_dr_pr_E2N3_P1 [CharZero K] {g : Fin 4 → K} {ε : K}
    (hg3 : g 3 = 0) (hg0 : g 0 ≠ 0) (hε : ε = 1 ∨ ε = -1) (hg1 : g 1 = ε * g 0) (hg2 : g 2 = g 0)
    {Dr : MvPolynomial (Vertex 4) K}
    (hDr_ne : Dr ≠ 0) (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hdiag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (C β * P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * E2PolyN3 (g 0) ε)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (C α * E2PolyN3 (g 0) ε) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β * P1Poly g))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (C β * P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C α * E2PolyN3 (g 0) ε)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (C α * E2PolyN3 (g 0) ε) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (C β * P1Poly g))) *
        eval (lowEta η (j.succAbove q)) Dr) : False := by
  refine false_of_dr_E2PolyN3_diag hg3 rfl hg1 hg2 hg0 hε hDr_ne hDr_bot hDr_top hdiag true fun i j η ↦ ?_
  have hij := h i j η
  simp only [↓reduceIte, pderiv_C_mul, map_mul, eval_C] at hij ⊢
  have hfac : β * α * ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 (g 0) ε)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (E2PolyN3 (g 0) ε) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
        eval (lowEta η (i.succAbove q)) Dr =
      β * α * ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN3 (g 0) ε)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (E2PolyN3 (g 0) ε) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
        eval (lowEta η (j.succAbove q)) Dr := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Eq.trans ?_ (hij.trans ?_) <;> refine Finset.sum_congr rfl fun q _ ↦ by ring
  exact mul_left_cancel₀ (mul_ne_zero hβ hα) hfac

/-- **ONE-CALL GRAND BRIDGE (`dr_coord_vanish_of_A10_all5_hpair`):**
For **ANY `g : Fin 4 → K`** with an invertible face `i₀ : Fin 5` (`A10FaceInv g i₀`, covering
**13 of 15** nonzero `g`-supports — every support except `{1}` and `{2}`!), ANY coprime
homogeneous multiaffine `p, r : MvPolynomial (Fin 10) K` (not both degree 0!), `∀ i, aeval (A10Poly g i) r ≠ 0`,
`hpair_10`, and ANY nonzero homogeneous `Dr` (`2 ≤ r_ord`, `deg_bot = deg_top = 0`) satisfying
`hDr_pr` AND layered-diagonal vanishing `hdiag` (from `allDegDisc = 0`):
- **ALL 6 one-parameter `d = 2` rays** (`P2Poly`, `P2AltPoly`, `E2PolyN0 (±1)`, `E2PolyN3 (±1)`)
  are **UNCONDITIONALLY KILLED (`False`)**!
- Every remaining case is `(P1Poly g, C)` or `(C, P1Poly g)`, forcing **FULL `supp(g)` coordinate
  vanishing on `Dr`:** `∀ q : Fin 4, g q ≠ 0 → ∀ v : Vertex 4, v q = true → Dr.degreeOf v = 0`!
  (Plugs DIRECTLY into `false_of_doublePoleVanish_dual_Dr_support` for every `|supp(g)| ≥ 2`
  in `DoublePoleVanishPartialW3`, AND into ultra-sparse `Sing`!) -/
theorem dr_coord_vanish_of_A10_all5_hpair [CharZero K] {g : Fin 4 → K}
    {i₀ : Fin 5} (hi₀ : A10FaceInv g i₀)
    {p r : MvPolynomial (Fin 10) K} {dp dr : ℕ}
    (hp_ne : p ≠ 0) (hr_ne : r ≠ 0)
    (hp_hom : p.IsHomogeneous dp) (hr_hom : r.IsHomogeneous dr)
    (hp_MA : ∀ k : Fin 10, p.degreeOf k ≤ 1) (hr_MA : ∀ k : Fin 10, r.degreeOf k ≤ 1)
    (hRP : IsRelPrime p r)
    (hnot00 : ¬ (dp = 0 ∧ dr = 0))
    (hr_nz : ∀ i : Fin 5, aeval (A10Poly g i) r ≠ 0)
    (hpair : ∀ i : Fin 5,
      aeval (A10Poly g i) p * aeval (A10Poly g i₀) r =
        aeval (A10Poly g i₀) p * aeval (A10Poly g i) r)
    {Dr : MvPolynomial (Vertex 4) K} {r_ord : ℕ} (hr2 : 2 ≤ r_ord)
    (hDr_ne : Dr ≠ 0) (hDr_hom : Dr.IsHomogeneous r_ord)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hdiag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    (hDr_pr : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) r *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ p) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) p *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ r)) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) r *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ p) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) p *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ r)) *
        eval (lowEta η (j.succAbove q)) Dr) :
    ∀ q : Fin 4, g q ≠ 0 → ∀ v : Vertex 4, v q = true → Dr.degreeOf v = 0 := by
  have hg_ne : ∃ q : Fin 4, g q ≠ 0 := by
    fin_cases i₀
    · exact ⟨0, hi₀⟩
    · exact ⟨0, hi₀.1⟩
    · exact ⟨1, hi₀.1⟩
    · exact ⟨2, hi₀.1⟩
    · exact ⟨3, hi₀⟩
  obtain ⟨c, hc, hcp, hcr⟩ := semiInv_of_hpair_A10 hi₀ hp_ne hr_ne hp_hom hr_hom hRP hr_nz hpair
  have hp0_ne : aeval (A10Poly g i₀) p ≠ 0 := fun h0 ↦ hp_ne (by
    have := congrArg (aeval (A10InvPoly g i₀)) h0
    rwa [aeval_A10InvPoly_A10Poly_of_face hi₀, map_zero] at this)
  obtain ⟨_, hcls_p⟩ := multiaffine_A10_all5_classify hg_ne hp0_ne hp_hom hp_MA hc hcp
  obtain ⟨_, hcls_r⟩ := multiaffine_A10_all5_classify hg_ne (hr_nz i₀) hr_hom hr_MA hc hcr
  have hDr_swap := dr_pr_swap_ae hDr_pr
  rcases hcls_p with ⟨hdp0, α, hα, rfl⟩ | ⟨_, α, hα, rfl⟩ |
    ⟨_, hg0, hg1, hg2, hg3, α, hα, rfl⟩ | ⟨_, hg0, hg1, hg2, hg3, α, hα, rfl⟩ |
    ⟨_, hg0, hg1, ε, hε, hg2, hg3, α, hα, rfl⟩ | ⟨_, hg3, hg0, ε, hε, hg1, hg2, α, hα, rfl⟩
  · -- `p = C α`:
    rcases hcls_r with ⟨hdr0, _, _, _⟩ | ⟨_, β, hβ, rfl⟩ |
      ⟨_, hg0, hg1, hg2, hg3, β, hβ, rfl⟩ | ⟨_, hg0, hg1, hg2, hg3, β, hβ, rfl⟩ |
      ⟨_, hg0, hg1, ε, hε, hg2, hg3, β, hβ, rfl⟩ | ⟨_, hg3, hg0, ε, hε, hg1, hg2, β, hβ, rfl⟩
    · exact absurd ⟨hdp0, hdr0⟩ hnot00
    · exact dr_coord_vanish_of_dr_pr_P1_C hDr_top hβ hα hDr_swap
    · exact (false_of_dr_pr_P2_C hg0 hg1 hg2 hg3 hr2 hDr_ne hDr_hom hDr_bot hDr_top hβ hα hDr_swap).elim
    · exact (false_of_dr_pr_P2Alt_C hg0 hg1 hg2 hg3 hr2 hDr_ne hDr_hom hDr_bot hDr_top hβ hα hDr_swap).elim
    · exact (false_of_dr_pr_E2N0_C hg0 hg1 hε hg2 hg3 hDr_ne hDr_bot hDr_top hdiag hβ hα hDr_swap).elim
    · exact (false_of_dr_pr_E2N3_C hg3 hg0 hε hg1 hg2 hDr_ne hDr_bot hDr_top hdiag hβ hα hDr_swap).elim
  · -- `p = C α * P1Poly g`:
    rcases hcls_r with ⟨_, β, hβ, rfl⟩ | ⟨_, β, _, rfl⟩ |
      ⟨_, hg0, hg1, hg2, hg3, β, hβ, rfl⟩ | ⟨_, hg0, hg1, hg2, hg3, β, hβ, rfl⟩ |
      ⟨_, hg0, hg1, ε, hε, hg2, hg3, β, hβ, rfl⟩ | ⟨_, hg3, hg0, ε, hε, hg1, hg2, β, hβ, rfl⟩
    · exact dr_coord_vanish_of_dr_pr_P1_C hDr_top hα hβ hDr_pr
    · exact (false_of_relPrime_mul_ae hRP rfl rfl (by rw [eval_P1Poly_eq]; simp)).elim
    · exact (false_of_dr_pr_P2_P1 hg0 hg1 hg2 hg3 hr2 hDr_ne hDr_hom hDr_bot hDr_top hβ hα hDr_swap).elim
    · exact (false_of_dr_pr_P2Alt_P1 hg0 hg1 hg2 hg3 hr2 hDr_ne hDr_hom hDr_bot hDr_top hβ hα hDr_swap).elim
    · exact (false_of_dr_pr_E2N0_P1 hg0 hg1 hε hg2 hg3 hDr_ne hDr_bot hDr_top hdiag hβ hα hDr_swap).elim
    · exact (false_of_dr_pr_E2N3_P1 hg3 hg0 hε hg1 hg2 hDr_ne hDr_bot hDr_top hdiag hβ hα hDr_swap).elim
  · -- `p = C α * P2Poly (g 0)`:
    exfalso
    rcases hcls_r with ⟨_, β, hβ, rfl⟩ | ⟨_, β, hβ, rfl⟩ |
      ⟨_, _, _, _, _, β, _, rfl⟩ | ⟨_, _, hg1', _, _, _, _, _⟩ |
      ⟨_, hg0', _, _, _, _, _, _, _, _⟩ | ⟨_, hg3', _, _, _, _, _, _, _, _⟩
    · exact false_of_dr_pr_P2_C hg0 hg1 hg2 hg3 hr2 hDr_ne hDr_hom hDr_bot hDr_top hα hβ hDr_pr
    · exact false_of_dr_pr_P2_P1 hg0 hg1 hg2 hg3 hr2 hDr_ne hDr_hom hDr_bot hDr_top hα hβ hDr_pr
    · exact false_of_relPrime_mul_ae hRP rfl rfl (by unfold P2Poly; simp)
    · exact mul_ne_zero two_ne_zero hg0 (by linear_combination hg1' - hg1)
    · exact hg0 hg0'
    · exact hg0 (by linear_combination hg3' - hg3)
  · -- `p = C α * P2AltPoly (g 0)`:
    exfalso
    rcases hcls_r with ⟨_, β, hβ, rfl⟩ | ⟨_, β, hβ, rfl⟩ |
      ⟨_, _, hg1', _, _, _, _, _⟩ | ⟨_, _, _, _, _, β, _, rfl⟩ |
      ⟨_, hg0', _, _, _, _, _, _, _, _⟩ | ⟨_, hg3', _, _, _, _, _, _, _, _⟩
    · exact false_of_dr_pr_P2Alt_C hg0 hg1 hg2 hg3 hr2 hDr_ne hDr_hom hDr_bot hDr_top hα hβ hDr_pr
    · exact false_of_dr_pr_P2Alt_P1 hg0 hg1 hg2 hg3 hr2 hDr_ne hDr_hom hDr_bot hDr_top hα hβ hDr_pr
    · exact mul_ne_zero two_ne_zero hg0 (by linear_combination hg1 - hg1')
    · exact false_of_relPrime_mul_ae hRP rfl rfl (by unfold P2AltPoly; simp)
    · exact hg0 hg0'
    · exact hg0 (by linear_combination hg3 - hg3')
  · -- `p = C α * E2PolyN0 (g 1) ε`:
    exfalso
    rcases hcls_r with ⟨_, β, hβ, rfl⟩ | ⟨_, β, hβ, rfl⟩ |
      ⟨_, hg0', _, _, _, _, _, _⟩ | ⟨_, hg0', _, _, _, _, _, _⟩ |
      ⟨_, _, _, ε', _, hg2', _, β, _, rfl⟩ | ⟨_, hg3', _, _, _, _, _, _, _, _⟩
    · exact false_of_dr_pr_E2N0_C hg0 hg1 hε hg2 hg3 hDr_ne hDr_bot hDr_top hdiag hα hβ hDr_pr
    · exact false_of_dr_pr_E2N0_P1 hg0 hg1 hε hg2 hg3 hDr_ne hDr_bot hDr_top hdiag hα hβ hDr_pr
    · exact hg0' hg0
    · exact hg0' hg0
    · have hε_eq : ε' = ε := mul_right_cancel₀ hg1 (by linear_combination hg2 - hg2')
      subst hε_eq
      exact false_of_relPrime_mul_ae hRP rfl rfl (by rw [eval_E2PolyN0]; simp)
    · exact hg1 (by linear_combination hg3' - hg3)
  · -- `p = C α * E2PolyN3 (g 0) ε`:
    exfalso
    rcases hcls_r with ⟨_, β, hβ, rfl⟩ | ⟨_, β, hβ, rfl⟩ |
      ⟨_, _, _, _, hg3', _, _, _⟩ | ⟨_, _, _, _, hg3', _, _, _⟩ |
      ⟨_, hg0', _, _, _, _, _, _, _, _⟩ | ⟨_, _, _, ε', _, hg1', _, β, _, rfl⟩
    · exact false_of_dr_pr_E2N3_C hg3 hg0 hε hg1 hg2 hDr_ne hDr_bot hDr_top hdiag hα hβ hDr_pr
    · exact false_of_dr_pr_E2N3_P1 hg3 hg0 hε hg1 hg2 hDr_ne hDr_bot hDr_top hdiag hα hβ hDr_pr
    · exact hg0 (by linear_combination hg3 - hg3')
    · exact hg0 (by linear_combination hg3' - hg3)
    · exact hg0 hg0'
    · have hε_eq : ε' = ε := mul_right_cancel₀ hg0 (by linear_combination hg1 - hg1')
      subst hε_eq
      exact false_of_relPrime_mul_ae hRP rfl rfl (by rw [E2PolyN3, eval_rename, eval_E2PolyN0]; simp)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
