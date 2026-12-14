module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcCloseM3
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcBridge

/-!
# World II, Subcase S2, `G ≡ 0`: Unconditional Closure of `topB Q ≠ 0` (`World2S2JcCloseKillW3Ne0`)

Unconditionally eliminates the **entire** `topB Q ≠ 0` half of normalized World II Subcase S2 +
`G ≡ 0` (`S2GZeroNorm Q`, covering BOTH `killW3 B ≠ 0` AND `killW3 B = 0` with `w3Deg(B) ∈ {0, 1, 2}`!)
over any field `K` of characteristic `0` (`[Field K] [CharZero K]`):

1. **General Center-Face Star Parametrization (`starEtaC`, `starLPolyC`, `starCPolyC`):**
   Extends `World2S2JcCloseM3`'s center-face `ic = 2` star parametrization to `ic ∈ {0, 2, 4}`,
   where `faceW2 (starEtaC ic e t) ic = e` and the four off-center lower faces decouple linearly
   in `(t 0, t 1, t 2, t 3)` while the center lower face equals `-topBForm c₁ c₂ t / s`.
2. **Book Proof of `nullPlane_span_two` (`[CharZero K]`):**
   For any `(c₁, c₂) ≠ (0, 0)` and any multiaffine `h, g : MvPolynomial (Fin 4) K`, if `h` is
   nonzero at a point `t₀` on the common null locus of `topBForm c₁ c₂` and
   `∂_q h * g = h * ∂_q g` holds on every null hyperplane `nullPlane c₁ c₂ q` (`q : Fin 4`),
   then `g ∈ span { h, topBFormPoly c₁ c₂ }`!
3. **Universal Weighted-Part Cross-Kill (`wPart_cross_kill_all`, `k_B ∈ {2, 3, 4}`):**
   Combines `nullPlane_span_two` with:
   - `k_B = 4` (`ic = 2`): universal `W_B(U_j)|_{nullPlane q} ≠ 0`, `h(u,u,u,u) ≠ 0`, and
     `β = 0` via `∂_q h * topBForm = 0` (nondegenerate) or `(j = 0)` variable-elimination (`e_4`/`e_5`)
     in the three degenerate cases `c₁ = 0`, `c₂ = 0`, `c₁ + c₂ = 0`;
   - `k_B = 3` with `w3Deg = 1` (`ic ∈ {0, 4}`): `B_vanish_Wlow` (`L_0 + L_1 + L_2 + L_3 = 0` and
     `∑_k c_{k,q} = 0`) ensures at least one of `ic ∈ {0, 4}` has `W_B(U_j)|_{nullPlane q} ≠ 0`
     for all `q : Fin 4` and `h(u,u,u,u) ≠ 0`, with `β = 0` in 3 lines;
   - `k_B ∈ {2, 3}` pure `e`: `ic ∈ {0, 2, 4}` + the 1-coordinate domino lemma kills all `∂_{y_q} W_R = 0`,
     then the pure-`e` proportionality lemma forces `W_R = C c * W_B` (`0` for `k_R ≠ k_B`).
4. **Main Closure Theorem (`false_of_topB_ne_zero`):**
   At generic `(x₁, x₂, u)`, `k_B := min { k | wPart k PB ≠ 0 } ∈ {2, 3, 4}`. Inductively killing
   `wPart k PA` for `k < k_B`, subtracting `C c₀ * B` at `k = k_B`, and killing `wPart k PR` for
   all `k : ℕ` forces `restrictW23 (shiftPolyBT U R) = 0`, contradicting `allDegAlpha Q ≠ 0`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep hiding lagW3Idx
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

/-! ### 0. Computable General-Center Star Combinatorics (for instant kernel `decide`) -/

/-- The 6 non-star weight-3 vertices for center face `ic : Fin 5` (`ic ∈ S`). -/
def nsVertC (ic : Fin 5) (k : Fin 6) : Vertex 5 :=
  Fin.insertNth ic true (w2Vert4 k)

/-- The 4 star weight-3 vertices for center face `ic : Fin 5` (`ic ∉ S`). -/
def stVertC (ic : Fin 5) (q : Fin 4) : Vertex 5 :=
  Fin.insertNth ic false (lagW3 q)

/-- Computable classifier of weight-3 5-cube vertices into `(non-star Fin 6) ⊕ (star Fin 4)` for center `ic`. -/
def starIdxC (ic : Fin 5) (w : Vertex 5) : Option (Sum (Fin 6) (Fin 4)) :=
  if w = nsVertC ic 0 then some (Sum.inl 0)
  else if w = nsVertC ic 1 then some (Sum.inl 1)
  else if w = nsVertC ic 2 then some (Sum.inl 2)
  else if w = nsVertC ic 3 then some (Sum.inl 3)
  else if w = nsVertC ic 4 then some (Sum.inl 4)
  else if w = nsVertC ic 5 then some (Sum.inl 5)
  else if w = stVertC ic 0 then some (Sum.inr 0)
  else if w = stVertC ic 1 then some (Sum.inr 1)
  else if w = stVertC ic 2 then some (Sum.inr 2)
  else if w = stVertC ic 3 then some (Sum.inr 3)
  else none

private theorem starIdxC_nsVertC (ic : Fin 5) (k : Fin 6) :
    starIdxC ic (nsVertC ic k) = some (Sum.inl k) := by revert ic k; decide

private theorem starIdxC_stVertC (ic : Fin 5) (q : Fin 4) :
    starIdxC ic (stVertC ic q) = some (Sum.inr q) := by revert ic q; decide

private theorem starIdxC_none_of_wt_ne3 (ic : Fin 5) (w : Vertex 5) (hw : Cube.weight w ≠ 3) :
    starIdxC ic w = none := by revert ic w hw; decide

private theorem stVertC_eq_miss2Vert (ic : Fin 5) (q : Fin 4) :
    stVertC ic q = miss2Vert ic (ic.succAbove q) := by revert ic q; decide

private theorem wt_top4V_kw : Cube.weight (top4V : Vertex 4) = 4 := by decide
private theorem wt_lagW3_kw (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by revert q; decide
private theorem lagW3_lagW3Idx_kw (v : Vertex 4) (h : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by revert v h; decide
private theorem lagW3Idx_lagW3_kw (q : Fin 4) : lagW3Idx (lagW3 q) = q := by revert q; decide
private theorem wt_w2Vert4_kw (k : Fin 6) : Cube.weight (w2Vert4 k) = 2 := by revert k; decide
private theorem w2Idx4_w2Vert4_kw (k : Fin 6) : w2Idx4 (w2Vert4 k) = k := by revert k; decide
private theorem w2Vert4_w2Idx4_kw (v : Vertex 4) (h : Cube.weight v = 2) :
    w2Vert4 (w2Idx4 v) = v := by revert v h; decide
private theorem wt_ins_false_kw (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by revert m v; decide
private theorem wt_ins_true_kw (i : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by revert i v; decide
private theorem ins_false_lagW3_eq_miss2Vert_kw (m : Fin 5) (q : Fin 4) :
    (Fin.insertNth m false (lagW3 q) : Vertex 5) = miss2Vert m (m.succAbove q) := by
  revert m q; decide
private theorem miss2Vert_comm_kw (a b : Fin 5) : miss2Vert a b = miss2Vert b a := by
  revert a b; decide
private theorem miss2Vert_wt_kw (a b : Fin 5) (hab : a ≠ b) :
    Cube.weight (miss2Vert a b) = 3 := by revert a b hab; decide
private theorem eq_top4V_of_wt4_kw (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide
private theorem eq_bot4V_of_wt0_kw (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

-- Exact table of `starIdxC ic (miss2Vert (ic.succAbove q) ((ic.succAbove q).succAbove r))` for `ic ∈ {0, 2, 4}`:
private theorem starIdxC_ic0_m1 :
    (starIdxC 0 (miss2Vert 1 0), starIdxC 0 (miss2Vert 1 2),
     starIdxC 0 (miss2Vert 1 3), starIdxC 0 (miss2Vert 1 4)) =
    (some (Sum.inr 0), some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3)) := by decide
private theorem starIdxC_ic0_m2 :
    (starIdxC 0 (miss2Vert 2 0), starIdxC 0 (miss2Vert 2 1),
     starIdxC 0 (miss2Vert 2 3), starIdxC 0 (miss2Vert 2 4)) =
    (some (Sum.inr 1), some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1)) := by decide
private theorem starIdxC_ic0_m3 :
    (starIdxC 0 (miss2Vert 3 0), starIdxC 0 (miss2Vert 3 1),
     starIdxC 0 (miss2Vert 3 2), starIdxC 0 (miss2Vert 3 4)) =
    (some (Sum.inr 2), some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0)) := by decide
private theorem starIdxC_ic0_m4 :
    (starIdxC 0 (miss2Vert 4 0), starIdxC 0 (miss2Vert 4 1),
     starIdxC 0 (miss2Vert 4 2), starIdxC 0 (miss2Vert 4 3)) =
    (some (Sum.inr 3), some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0)) := by decide

private theorem starIdxC_ic2_m0 :
    (starIdxC 2 (miss2Vert 0 1), starIdxC 2 (miss2Vert 0 2),
     starIdxC 2 (miss2Vert 0 3), starIdxC 2 (miss2Vert 0 4)) =
    (some (Sum.inl 5), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 3)) := by decide
private theorem starIdxC_ic2_m1 :
    (starIdxC 2 (miss2Vert 1 0), starIdxC 2 (miss2Vert 1 2),
     starIdxC 2 (miss2Vert 1 3), starIdxC 2 (miss2Vert 1 4)) =
    (some (Sum.inl 5), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inl 1)) := by decide
private theorem starIdxC_ic2_m3 :
    (starIdxC 2 (miss2Vert 3 0), starIdxC 2 (miss2Vert 3 1),
     starIdxC 2 (miss2Vert 3 2), starIdxC 2 (miss2Vert 3 4)) =
    (some (Sum.inl 4), some (Sum.inl 2), some (Sum.inr 2), some (Sum.inl 0)) := by decide
private theorem starIdxC_ic2_m4 :
    (starIdxC 2 (miss2Vert 4 0), starIdxC 2 (miss2Vert 4 1),
     starIdxC 2 (miss2Vert 4 2), starIdxC 2 (miss2Vert 4 3)) =
    (some (Sum.inl 3), some (Sum.inl 1), some (Sum.inr 3), some (Sum.inl 0)) := by decide

private theorem starIdxC_ic4_m0 :
    (starIdxC 4 (miss2Vert 0 1), starIdxC 4 (miss2Vert 0 2),
     starIdxC 4 (miss2Vert 0 3), starIdxC 4 (miss2Vert 0 4)) =
    (some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3), some (Sum.inr 0)) := by decide
private theorem starIdxC_ic4_m1 :
    (starIdxC 4 (miss2Vert 1 0), starIdxC 4 (miss2Vert 1 2),
     starIdxC 4 (miss2Vert 1 3), starIdxC 4 (miss2Vert 1 4)) =
    (some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1), some (Sum.inr 1)) := by decide
private theorem starIdxC_ic4_m2 :
    (starIdxC 4 (miss2Vert 2 0), starIdxC 4 (miss2Vert 2 1),
     starIdxC 4 (miss2Vert 2 3), starIdxC 4 (miss2Vert 2 4)) =
    (some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0), some (Sum.inr 2)) := by decide
private theorem starIdxC_ic4_m3 :
    (starIdxC 4 (miss2Vert 3 0), starIdxC 4 (miss2Vert 3 1),
     starIdxC 4 (miss2Vert 3 2), starIdxC 4 (miss2Vert 3 4)) =
    (some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0), some (Sum.inr 3)) := by decide

-- Exact table of `faceW2 (starEtaC ic e t) j` for `ic ∈ {0, 2, 4}` and `j ≠ ic`:
private theorem starIdxC_faceW2_ic0 :
    (fun k : Fin 6 ↦ starIdxC 0 (Fin.insertNth 1 true (w2Vert4 k))) =
      ![some (Sum.inl 0), some (Sum.inl 1), some (Sum.inl 2), some (Sum.inr 3), some (Sum.inr 2), some (Sum.inr 1)] ∧
    (fun k : Fin 6 ↦ starIdxC 0 (Fin.insertNth 2 true (w2Vert4 k))) =
      ![some (Sum.inl 0), some (Sum.inl 3), some (Sum.inl 4), some (Sum.inr 3), some (Sum.inr 2), some (Sum.inr 0)] ∧
    (fun k : Fin 6 ↦ starIdxC 0 (Fin.insertNth 3 true (w2Vert4 k))) =
      ![some (Sum.inl 1), some (Sum.inl 3), some (Sum.inl 5), some (Sum.inr 3), some (Sum.inr 1), some (Sum.inr 0)] ∧
    (fun k : Fin 6 ↦ starIdxC 0 (Fin.insertNth 4 true (w2Vert4 k))) =
      ![some (Sum.inl 2), some (Sum.inl 4), some (Sum.inl 5), some (Sum.inr 2), some (Sum.inr 1), some (Sum.inr 0)] := by
  decide

private theorem starIdxC_faceW2_ic2 :
    (fun k : Fin 6 ↦ starIdxC 2 (Fin.insertNth 0 true (w2Vert4 k))) =
      ![some (Sum.inl 0), some (Sum.inr 3), some (Sum.inr 2), some (Sum.inl 1), some (Sum.inl 2), some (Sum.inr 1)] ∧
    (fun k : Fin 6 ↦ starIdxC 2 (Fin.insertNth 1 true (w2Vert4 k))) =
      ![some (Sum.inl 0), some (Sum.inr 3), some (Sum.inr 2), some (Sum.inl 3), some (Sum.inl 4), some (Sum.inr 0)] ∧
    (fun k : Fin 6 ↦ starIdxC 2 (Fin.insertNth 3 true (w2Vert4 k))) =
      ![some (Sum.inr 3), some (Sum.inl 1), some (Sum.inr 1), some (Sum.inl 3), some (Sum.inr 0), some (Sum.inl 5)] ∧
    (fun k : Fin 6 ↦ starIdxC 2 (Fin.insertNth 4 true (w2Vert4 k))) =
      ![some (Sum.inr 2), some (Sum.inl 2), some (Sum.inr 1), some (Sum.inl 4), some (Sum.inr 0), some (Sum.inl 5)] := by
  decide

private theorem starIdxC_faceW2_ic4 :
    (fun k : Fin 6 ↦ starIdxC 4 (Fin.insertNth 0 true (w2Vert4 k))) =
      ![some (Sum.inr 3), some (Sum.inr 2), some (Sum.inl 0), some (Sum.inr 1), some (Sum.inl 1), some (Sum.inl 2)] ∧
    (fun k : Fin 6 ↦ starIdxC 4 (Fin.insertNth 1 true (w2Vert4 k))) =
      ![some (Sum.inr 3), some (Sum.inr 2), some (Sum.inl 0), some (Sum.inr 0), some (Sum.inl 3), some (Sum.inl 4)] ∧
    (fun k : Fin 6 ↦ starIdxC 4 (Fin.insertNth 2 true (w2Vert4 k))) =
      ![some (Sum.inr 3), some (Sum.inr 1), some (Sum.inl 1), some (Sum.inr 0), some (Sum.inl 3), some (Sum.inl 5)] ∧
    (fun k : Fin 6 ↦ starIdxC 4 (Fin.insertNth 3 true (w2Vert4 k))) =
      ![some (Sum.inr 2), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 5)] := by
  decide

noncomputable section

open scoped Classical

variable {K : Type*} [Field K]

/-! ### 1. General-Center Star Parametrization & Exact `L_q, C_q` Formulas -/

/-- General-center star weight-3 perturbation `η` supported on weight-3 vertices of the 5-cube. -/
def starEtaC (ic : Fin 5) (e : Fin 6 → K) (t : Fin 4 → K) : Vertex 5 → K := fun w ↦
  match starIdxC ic w with
  | some (Sum.inl k) => e k
  | some (Sum.inr q) => t q
  | none => 0

private theorem starEtaC_w3 (ic : Fin 5) (e : Fin 6 → K) (t : Fin 4 → K)
    (w : Vertex 5) (hw : Cube.weight w ≠ 3) : starEtaC ic e t w = 0 := by
  unfold starEtaC; rw [starIdxC_none_of_wt_ne3 ic w hw]

private theorem faceW2_starEtaC_self (ic : Fin 5) (e : Fin 6 → K) (t : Fin 4 → K) :
    faceW2 (starEtaC ic e t) ic = e := by
  funext k; unfold faceW2 starEtaC
  change (match starIdxC ic (nsVertC ic k) with | some (Sum.inl r) => e r | some (Sum.inr q) => t q | none => 0) = e k
  rw [starIdxC_nsVertC]

/-- The 4 linear forms `L_q(e)` for center face `ic ∈ {0, 2, 4}` (so `-topBForm c₁ c₂ (lowW3 m) = L_q(e) * t_q + C_q(e)`). -/
def starLPolyC (ic : Fin 5) (c₁ c₂ : K) (q : Fin 4) : MvPolynomial (Fin 6) K :=
  if ic = 0 then
    match q with
    | 0 => C (c₁ + c₂) * X 3 - C c₁ * X 5 - C c₂ * X 4
    | 1 => C (c₁ + c₂) * X 1 - C c₁ * X 5 - C c₂ * X 2
    | 2 => C (c₁ + c₂) * X 0 - C c₁ * X 4 - C c₂ * X 2
    | 3 => C (c₁ + c₂) * X 0 - C c₁ * X 3 - C c₂ * X 1
  else if ic = 2 then
    match q with
    | 0 => C (c₁ + c₂) * X 4 - C c₁ * X 5 - C c₂ * X 3
    | 1 => C (c₁ + c₂) * X 2 - C c₁ * X 5 - C c₂ * X 1
    | 2 => C (c₁ + c₂) * X 2 - C c₁ * X 0 - C c₂ * X 4
    | 3 => C (c₁ + c₂) * X 1 - C c₁ * X 0 - C c₂ * X 3
  else
    match q with
    | 0 => C (c₁ + c₂) * X 5 - C c₁ * X 3 - C c₂ * X 4
    | 1 => C (c₁ + c₂) * X 5 - C c₁ * X 1 - C c₂ * X 2
    | 2 => C (c₁ + c₂) * X 4 - C c₁ * X 0 - C c₂ * X 2
    | 3 => C (c₁ + c₂) * X 3 - C c₁ * X 0 - C c₂ * X 1

/-- The 4 quadratic forms `C_q(e)` for center face `ic ∈ {0, 2, 4}`. -/
def starCPolyC (ic : Fin 5) (c₁ c₂ : K) (q : Fin 4) : MvPolynomial (Fin 6) K :=
  if ic = 0 then
    match q with
    | 0 => -(C c₁ * X 4 * X 3 + C c₂ * X 5 * X 3 - C (c₁ + c₂) * X 5 * X 4)
    | 1 => -(C c₁ * X 2 * X 1 + C c₂ * X 5 * X 1 - C (c₁ + c₂) * X 5 * X 2)
    | 2 => -(C c₁ * X 2 * X 0 + C c₂ * X 4 * X 0 - C (c₁ + c₂) * X 4 * X 2)
    | 3 => -(C c₁ * X 1 * X 0 + C c₂ * X 3 * X 0 - C (c₁ + c₂) * X 3 * X 1)
  else if ic = 2 then
    match q with
    | 0 => -(C c₁ * X 4 * X 3 + C c₂ * X 5 * X 4 - C (c₁ + c₂) * X 5 * X 3)
    | 1 => -(C c₁ * X 2 * X 1 + C c₂ * X 5 * X 2 - C (c₁ + c₂) * X 5 * X 1)
    | 2 => -(C c₁ * X 4 * X 2 + C c₂ * X 2 * X 0 - C (c₁ + c₂) * X 4 * X 0)
    | 3 => -(C c₁ * X 3 * X 1 + C c₂ * X 1 * X 0 - C (c₁ + c₂) * X 3 * X 0)
  else
    match q with
    | 0 => -(C c₁ * X 5 * X 4 + C c₂ * X 5 * X 3 - C (c₁ + c₂) * X 4 * X 3)
    | 1 => -(C c₁ * X 5 * X 2 + C c₂ * X 5 * X 1 - C (c₁ + c₂) * X 2 * X 1)
    | 2 => -(C c₁ * X 4 * X 2 + C c₂ * X 4 * X 0 - C (c₁ + c₂) * X 2 * X 0)
    | 3 => -(C c₁ * X 3 * X 1 + C c₂ * X 3 * X 0 - C (c₁ + c₂) * X 1 * X 0)

/-- The lower-face `topBForm` values along `starEtaC ic e t` for `ic ∈ {0, 2, 4}`:
center face `ic` gives `-topBForm c₁ c₂ t`, and off-center face `ic.succAbove q` gives
`eval e (starLPolyC ic c₁ c₂ q) * t q + eval e (starCPolyC ic c₁ c₂ q)`! -/
private theorem star_face_Z_evalC {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    (c₁ c₂ : K) (e : Fin 6 → K) (t : Fin 4 → K) :
    (-topBForm c₁ c₂ (fun r ↦ starEtaC ic e t (miss2Vert ic (ic.succAbove r))) =
      -topBForm c₁ c₂ t) ∧
    (∀ q : Fin 4,
      -topBForm c₁ c₂ (fun r ↦ starEtaC ic e t (miss2Vert (ic.succAbove q) ((ic.succAbove q).succAbove r))) =
        eval e (starLPolyC ic c₁ c₂ q) * t q + eval e (starCPolyC ic c₁ c₂ q)) := by
  constructor
  · congr 1; congr 1; funext r
    rw [← stVertC_eq_miss2Vert]; unfold starEtaC; rw [starIdxC_stVertC]
  · intro q
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    have hfin4 (ic' : Fin 5) (q' : Fin 4) (f : Fin 4 → Option (Sum (Fin 6) (Fin 4)))
        (hf : ∀ r : Fin 4, starIdxC ic' (miss2Vert (ic'.succAbove q') ((ic'.succAbove q').succAbove r)) = f r) :
        (fun r : Fin 4 ↦ starEtaC ic' e t (miss2Vert (ic'.succAbove q') ((ic'.succAbove q').succAbove r))) =
          fun r ↦ match f r with | some (Sum.inl k) => e k | some (Sum.inr p) => t p | none => 0 := by
      funext r; unfold starEtaC; rw [hf r]
    rcases hic with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · rw [hfin4 0 0 ![some (Sum.inr 0), some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC]; ring
    · rw [hfin4 0 1 ![some (Sum.inr 1), some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC]; ring
    · rw [hfin4 0 2 ![some (Sum.inr 2), some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC]; ring
    · rw [hfin4 0 3 ![some (Sum.inr 3), some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC]; ring
    · rw [hfin4 2 0 ![some (Sum.inl 5), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 3)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
    · rw [hfin4 2 1 ![some (Sum.inl 5), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inl 1)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
    · rw [hfin4 2 2 ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inr 2), some (Sum.inl 0)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
    · rw [hfin4 2 3 ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inr 3), some (Sum.inl 0)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
    · rw [hfin4 4 0 ![some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3), some (Sum.inr 0)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide]; ring
    · rw [hfin4 4 1 ![some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1), some (Sum.inr 1)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide]; ring
    · rw [hfin4 4 2 ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0), some (Sum.inr 2)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide]; ring
    · rw [hfin4 4 3 ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0), some (Sum.inr 3)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide]; ring

private theorem starLPolyC_ne_zero {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (q : Fin 4) :
    starLPolyC ic c₁ c₂ q ≠ 0 := by
  intro h0
  have hev (v : Fin 6 → K) : eval v (starLPolyC ic c₁ c₂ q) = 0 := by rw [h0, map_zero]
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
  rcases hic with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
  · have h5 := hev ![0, 0, 0, 0, 0, 1]; have h4 := hev ![0, 0, 0, 0, 1, 0]
    simp [starLPolyC] at h5 h4; exact hc.elim (fun h ↦ h h5) (fun h ↦ h h4)
  · have h5 := hev ![0, 0, 0, 0, 0, 1]; have h2 := hev ![0, 0, 1, 0, 0, 0]
    simp [starLPolyC] at h5 h2; exact hc.elim (fun h ↦ h h5) (fun h ↦ h h2)
  · have h4 := hev ![0, 0, 0, 0, 1, 0]; have h2 := hev ![0, 0, 1, 0, 0, 0]
    simp [starLPolyC] at h4 h2; exact hc.elim (fun h ↦ h h4) (fun h ↦ h h2)
  · have h3 := hev ![0, 0, 0, 1, 0, 0]; have h1 := hev ![0, 1, 0, 0, 0, 0]
    simp [starLPolyC] at h3 h1; exact hc.elim (fun h ↦ h h3) (fun h ↦ h h1)
  · have h5 := hev ![0, 0, 0, 0, 0, 1]; have h3 := hev ![0, 0, 0, 1, 0, 0]
    simp [starLPolyC] at h5 h3; exact hc.elim (fun h ↦ h h5) (fun h ↦ h h3)
  · have h5 := hev ![0, 0, 0, 0, 0, 1]; have h1 := hev ![0, 1, 0, 0, 0, 0]
    simp [starLPolyC] at h5 h1; exact hc.elim (fun h ↦ h h5) (fun h ↦ h h1)
  · have h0' := hev ![1, 0, 0, 0, 0, 0]; have h4 := hev ![0, 0, 0, 0, 1, 0]
    simp [starLPolyC] at h0' h4; exact hc.elim (fun h ↦ h h0') (fun h ↦ h h4)
  · have h0' := hev ![1, 0, 0, 0, 0, 0]; have h3 := hev ![0, 0, 0, 1, 0, 0]
    simp [starLPolyC] at h0' h3; exact hc.elim (fun h ↦ h h0') (fun h ↦ h h3)
  · have h3 := hev ![0, 0, 0, 1, 0, 0]; have h4 := hev ![0, 0, 0, 0, 1, 0]
    simp [starLPolyC] at h3 h4; exact hc.elim (fun h ↦ h h3) (fun h ↦ h h4)
  · have h1 := hev ![0, 1, 0, 0, 0, 0]; have h2 := hev ![0, 0, 1, 0, 0, 0]
    simp [starLPolyC] at h1 h2; exact hc.elim (fun h ↦ h h1) (fun h ↦ h h2)
  · have h0' := hev ![1, 0, 0, 0, 0, 0]; have h2 := hev ![0, 0, 1, 0, 0, 0]
    simp [starLPolyC] at h0' h2; exact hc.elim (fun h ↦ h h0') (fun h ↦ h h2)
  · have h0' := hev ![1, 0, 0, 0, 0, 0]; have h1 := hev ![0, 1, 0, 0, 0, 0]
    simp [starLPolyC] at h0' h1; exact hc.elim (fun h ↦ h h0') (fun h ↦ h h1)

/-! ### 2. The 25-Line Book Proof: `nullPlane_span_two` (`[CharZero K]`) -/

/-- The `q`-th null hyperplane `∂_{t_q}(topBForm c₁ c₂ t) = 0` in `K⁴`. -/
def nullPlane (c₁ c₂ : K) (q : Fin 4) (t : Fin 4 → K) : Prop :=
  match q with
  | 0 => c₁ * t 1 + c₂ * t 2 - (c₁ + c₂) * t 3 = 0
  | 1 => c₁ * t 0 - (c₁ + c₂) * t 2 + c₂ * t 3 = 0
  | 2 => c₂ * t 0 - (c₁ + c₂) * t 1 + c₁ * t 3 = 0
  | 3 => -(c₁ + c₂) * t 0 + c₂ * t 1 + c₁ * t 2 = 0

/-- `topBForm c₁ c₂` as a polynomial in `MvPolynomial (Fin 4) K`. -/
def topBFormPoly (c₁ c₂ : K) : MvPolynomial (Fin 4) K :=
  C c₁ * (X 0 * X 1 + X 2 * X 3) + C c₂ * (X 0 * X 2 + X 1 * X 3) -
    C (c₁ + c₂) * (X 0 * X 3 + X 1 * X 2)

private theorem eval_topBFormPoly (c₁ c₂ : K) (t : Fin 4 → K) :
    eval t (topBFormPoly c₁ c₂) = topBForm c₁ c₂ t := by
  unfold topBFormPoly topBForm; simp; ring

private theorem nullPlane_update_self (c₁ c₂ : K) (q : Fin 4) (t : Fin 4 → K) (s : K)
    (ht : nullPlane c₁ c₂ q t) : nullPlane c₁ c₂ q (update t q s) := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
  rcases hq with rfl | rfl | rfl | rfl <;>
    simpa [nullPlane, update] using ht

private theorem topBForm_update_eq_of_nullPlane (c₁ c₂ : K) (q : Fin 4) (t : Fin 4 → K) (s : K)
    (ht : nullPlane c₁ c₂ q t) :
    topBForm c₁ c₂ (update t q s) = topBForm c₁ c₂ t := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
  rcases hq with rfl | rfl | rfl | rfl
  · simp only [topBForm, update_self, update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    dsimp only [nullPlane] at ht
    linear_combination (s - t 0) * ht
  · simp only [topBForm, update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      update_of_ne (by decide : (2 : Fin 4) ≠ 1), update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    dsimp only [nullPlane] at ht
    linear_combination (s - t 1) * ht
  · simp only [topBForm, update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      update_of_ne (by decide : (1 : Fin 4) ≠ 2), update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
    dsimp only [nullPlane] at ht
    linear_combination (s - t 2) * ht
  · simp only [topBForm, update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 3),
      update_of_ne (by decide : (1 : Fin 4) ≠ 3), update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
    dsimp only [nullPlane] at ht
    linear_combination (s - t 3) * ht

private theorem nullPlane_add (c₁ c₂ : K) (q : Fin 4) (t₁ t₂ : Fin 4 → K)
    (h1 : nullPlane c₁ c₂ q t₁) (h2 : nullPlane c₁ c₂ q t₂) :
    nullPlane c₁ c₂ q (fun i ↦ t₁ i + t₂ i) := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
  rcases hq with rfl | rfl | rfl | rfl <;> (dsimp only [nullPlane] at h1 h2 ⊢; linear_combination h1 + h2)

private theorem nullPlane_const (c₁ c₂ u : K) (q : Fin 4) :
    nullPlane c₁ c₂ q (fun _ ↦ u) := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
  rcases hq with rfl | rfl | rfl | rfl <;> (dsimp only [nullPlane]; ring)

private theorem topBForm_add_of_all_nullPlane (c₁ c₂ : K) (t₀ t : Fin 4 → K)
    (h0 : ∀ q : Fin 4, nullPlane c₁ c₂ q t₀) (ht0 : topBForm c₁ c₂ t₀ = 0) :
    topBForm c₁ c₂ (fun i ↦ t i + t₀ i) = topBForm c₁ c₂ t := by
  have hq0 := h0 0; have hq1 := h0 1; have hq2 := h0 2; have hq3 := h0 3
  dsimp only [nullPlane] at hq0 hq1 hq2 hq3
  unfold topBForm at ht0 ⊢
  linear_combination ht0 + t 0 * hq0 + t 1 * hq1 + t 2 * hq2 + t 3 * hq3

private theorem eval_eval₂_C_kw {σ τ : Type*} (g : σ → MvPolynomial τ K)
    (u : τ → K) (F : MvPolynomial σ K) :
    eval u (eval₂ C g F) = eval (fun i ↦ eval u (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p i ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]

private theorem eval_eval₂_poly_kw {σ : Type*} (g : σ → Polynomial K)
    (t : K) (F : MvPolynomial σ K) :
    (eval₂ Polynomial.C g F).eval t = eval (fun i ↦ (g i).eval t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i ih => simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]

private theorem degreeOf_shift_le_kw {σ : Type*} [DecidableEq σ] (base : σ → K)
    (P : MvPolynomial σ K) (v : σ) :
    (shiftPolyBT base P).degreeOf v ≤ P.degreeOf v := by
  unfold shiftPolyBT
  conv_lhs => rw [P.as_sum, eval₂_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le v _ _).trans ?_
  have hterm : ∀ u ∈ s.support, ((X u + C (base u) : MvPolynomial σ K) ^ s u).degreeOf v ≤
      if u = v then s v else 0 := fun u _ ↦ by
    refine (degreeOf_pow_le v _ _).trans ?_
    have h1 : (X u + C (base u) : MvPolynomial σ K).degreeOf v ≤ if u = v then 1 else 0 := by
      refine (degreeOf_add_le v _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
      rw [degreeOf_X]; by_cases h : u = v <;> simp [h, Ne.symm]
    calc s u * (X u + C (base u) : MvPolynomial σ K).degreeOf v
        ≤ s u * (if u = v then 1 else 0) := Nat.mul_le_mul_left _ h1
      _ = if u = v then s v else 0 := by by_cases h : u = v <;> simp [h]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hv
  · exact monomial_le_degreeOf v hs
  · exact Nat.zero_le _

private theorem pderiv_shift_kw {σ : Type*} [DecidableEq σ] (base : σ → K)
    (v : σ) (G : MvPolynomial σ K) :
    pderiv v (shiftPolyBT base G) = shiftPolyBT base (pderiv v G) := by
  unfold shiftPolyBT
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p u ih =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, map_add,
      pderiv_X, pderiv_C, add_zero, eval₂_add]
    rw [ih]; by_cases huv : u = v
    · subst huv; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne huv]

private theorem eval_shift_kw {σ : Type*} [DecidableEq σ] (base : σ → K)
    (x : σ → K) (G : MvPolynomial σ K) :
    eval x (shiftPolyBT base G) = eval (fun u ↦ x u + base u) G := by
  unfold shiftPolyBT
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p u ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

private theorem eval_update_linear_kw {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K} {v : σ}
    (hdeg : P.degreeOf v ≤ 1) (x : σ → K) (t : K) :
    eval (update x v t) P = t * eval x (pderiv v P) + eval (update x v 0) P :=
  eval_update_of_degreeOf_le_one hdeg x t

private theorem eval_eq_of_degreeOf_eq_zero_kw {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K}
    {v : σ} (hdeg : P.degreeOf v = 0) (x y : σ → K) (hxy : ∀ u : σ, u ≠ v → x u = y u) :
    eval x P = eval y P := by
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval_monomial, eval_monomial]; congr 1
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  have huv : u ≠ v := by
    intro h; subst h
    have hle := monomial_le_degreeOf u hd
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu); omega
  dsimp only; rw [hxy u huv]

/-- **The 25-Line Book Proof (`nullPlane_span_two`):**
For any `(c₁, c₂) ≠ (0, 0)` and multiaffine `h, g : MvPolynomial (Fin 4) K`, if `h` is nonzero
at some `t₀` lying in all four `nullPlane c₁ c₂ q` with `topBForm c₁ c₂ t₀ = 0`, and
`∂_q h * g = h * ∂_q g` holds on every `nullPlane c₁ c₂ q`, then
`∃ α β : K, g = C α * h + C β * topBFormPoly c₁ c₂`! -/
theorem nullPlane_span_two [CharZero K] {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    {h g : MvPolynomial (Fin 4) K}
    (hh_ma : ∀ q : Fin 4, h.degreeOf q ≤ 1)
    (hg_ma : ∀ q : Fin 4, g.degreeOf q ≤ 1)
    {t₀ : Fin 4 → K} (ht0_null : ∀ q : Fin 4, nullPlane c₁ c₂ q t₀)
    (ht0_tb : topBForm c₁ c₂ t₀ = 0)
    (hh_t0 : eval t₀ h ≠ 0)
    (hD : ∀ q : Fin 4, ∀ t : Fin 4 → K, nullPlane c₁ c₂ q t →
      eval t (pderiv q h) * eval t g = eval t h * eval t (pderiv q g)) :
    ∃ α β : K, g = C α * h + C β * topBFormPoly c₁ c₂ := by
  -- Shift `t ↦ t + t₀` so `h(0) ≠ 0`, and normalize `P := shift(g) - C (g(t₀)/h(t₀)) * shift(h)`!
  set α : K := eval t₀ g / eval t₀ h
  set hs : MvPolynomial (Fin 4) K := shiftPolyBT t₀ h
  set gs : MvPolynomial (Fin 4) K := shiftPolyBT t₀ g
  set P : MvPolynomial (Fin 4) K := gs - C α * hs
  have hhs_ma (q : Fin 4) : hs.degreeOf q ≤ 1 := (degreeOf_shift_le_kw t₀ h q).trans (hh_ma q)
  have hP_ma (q : Fin 4) : P.degreeOf q ≤ 1 := by
    refine (degreeOf_sub_le q _ _).trans (max_le ((degreeOf_shift_le_kw t₀ g q).trans (hg_ma q)) ?_)
    exact (degreeOf_mul_le q _ _).trans (by rw [degreeOf_C, zero_add]; exact hhs_ma q)
  have hhs0 : eval (0 : Fin 4 → K) hs ≠ 0 := by
    rw [eval_shift_kw]
    have h0 : (fun u : Fin 4 ↦ (0 : Fin 4 → K) u + t₀ u) = t₀ := by funext i; simp
    rwa [h0]
  have hP0 : eval (0 : Fin 4 → K) P = 0 := by
    dsimp only [P, gs, hs, α]; rw [map_sub, map_mul, eval_C, eval_shift_kw, eval_shift_kw]
    have h0 : (fun i : Fin 4 ↦ (0 : Fin 4 → K) i + t₀ i) = t₀ := by funext i; simp
    rw [h0]; field_simp [hh_t0]; ring
  have hDP (q : Fin 4) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t) :
      eval t (pderiv q hs) * eval t P = eval t hs * eval t (pderiv q P) := by
    have hsum := nullPlane_add c₁ c₂ q t t₀ ht (ht0_null q)
    have hd := hD q (fun i ↦ t i + t₀ i) hsum
    dsimp only [P, gs, hs]
    simp only [map_sub, map_mul, eval_C, Derivation.leibniz, smul_eq_mul, pderiv_C, map_zero,
      zero_mul, mul_zero, zero_add, add_zero, pderiv_shift_kw, eval_shift_kw]
    linear_combination hd
  -- Expand multiaffine `P` in its 16 coefficients `p : Finset (Fin 4) → K`:
  let mIdx (S : Finset (Fin 4)) : Fin 4 →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1
  have hP_eval (t : Fin 4 → K) :
      eval t P =
        P.coeff 0 +
        P.coeff (mIdx {0}) * t 0 + P.coeff (mIdx {1}) * t 1 +
        P.coeff (mIdx {2}) * t 2 + P.coeff (mIdx {3}) * t 3 +
        P.coeff (mIdx {0, 1}) * (t 0 * t 1) + P.coeff (mIdx {0, 2}) * (t 0 * t 2) +
        P.coeff (mIdx {0, 3}) * (t 0 * t 3) + P.coeff (mIdx {1, 2}) * (t 1 * t 2) +
        P.coeff (mIdx {1, 3}) * (t 1 * t 3) + P.coeff (mIdx {2, 3}) * (t 2 * t 3) +
        P.coeff (mIdx {0, 1, 2}) * (t 0 * t 1 * t 2) +
        P.coeff (mIdx {0, 1, 3}) * (t 0 * t 1 * t 3) +
        P.coeff (mIdx {0, 2, 3}) * (t 0 * t 2 * t 3) +
        P.coeff (mIdx {1, 2, 3}) * (t 1 * t 2 * t 3) +
        P.coeff (mIdx {0, 1, 2, 3}) * (t 0 * t 1 * t 2 * t 3) := by
    -- Express `P` as sum over subsets `S : Finset (Fin 4)` via multiaffinity!
    have hP_sum : P = ∑ S : Finset (Fin 4), monomial (mIdx S) (P.coeff (mIdx S)) := by
      ext s
      rw [coeff_sum]
      by_cases hle : ∀ i : Fin 4, s i ≤ 1
      · let S₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 ↦ s i = 1)
        have hs_eq : mIdx S₀ = s := by
          ext i; dsimp only [mIdx, S₀]
          rw [Finsupp.finsetSum_apply]
          simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
          have hi := hle i; split_ifs with h1 <;> omega
        rw [Finset.sum_eq_single S₀]
        · rw [coeff_monomial, if_pos hs_eq, hs_eq]
        · intro S _ hne
          rw [coeff_monomial, if_neg]
          intro heq; apply hne
          ext i
          have h1 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f i) (heq.trans hs_eq.symm)
          dsimp only [mIdx] at h1
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at h1
          by_cases hS : i ∈ S <;> by_cases hS0 : i ∈ S₀ <;> simp_all
        · intro h; exact absurd (Finset.mem_univ S₀) h
      · push Not at hle; obtain ⟨i, hi⟩ := hle
        have hs0 : P.coeff s = 0 := by
          by_contra hne
          have := (monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans (hP_ma i)
          omega
        rw [hs0]; symm
        refine Finset.sum_eq_zero fun S _ ↦ ?_
        rw [coeff_monomial, if_neg]
        intro heq
        have h1 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f i) heq
        dsimp only [mIdx] at h1
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at h1
        split_ifs at h1 <;> omega
    conv_lhs => rw [hP_sum]
    rw [map_sum]
    have hm_eval (S : Finset (Fin 4)) :
        eval t (monomial (mIdx S) (P.coeff (mIdx S))) =
          P.coeff (mIdx S) * ∏ i ∈ S, t i := by
      rw [eval_monomial, Finsupp.prod]
      congr 1
      have hsup : (mIdx S).support = S := by
        ext i; simp only [Finsupp.mem_support_iff, mIdx, Finsupp.finsetSum_apply,
          Finsupp.single_apply, Finset.sum_ite_eq']
        by_cases hi : i ∈ S <;> simp [hi]
      rw [hsup]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have h1 : mIdx S i = 1 := by
        simp [mIdx, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq', hi]
      rw [h1, pow_one]
    simp_rw [hm_eval]
    have hpow : (Finset.univ : Finset (Finset (Fin 4))) =
        {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
         {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by decide
    rw [hpow]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [Finset.prod_empty, mul_one, Finset.prod_singleton, Finset.prod_insert,
      Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      show mIdx ∅ = 0 by simp [mIdx]]; ring
  -- Helper for `pderiv q P` evaluation via `eval (update t q 1) P - eval (update t q 0) P`:
  have hpderiv_eval (q : Fin 4) (t : Fin 4 → K) :
      eval t (pderiv q P) = eval (update t q 1) P - eval (update t q 0) P := by
    have h1 := eval_update_linear_kw (hP_ma q) t 1
    linear_combination -h1
  -- Step 1: `P.coeff 0 = 0` and `P.coeff (mIdx {q}) = 0` for all `q : Fin 4`!
  have hc0 : P.coeff 0 = 0 := by
    have h := hP0; rw [hP_eval] at h; simpa using h
  have hc1 (q : Fin 4) : P.coeff (mIdx {q}) = 0 := by
    have hd := hDP q 0 (nullPlane_const c₁ c₂ 0 q)
    rw [hP0, mul_zero] at hd
    have hpd0 : eval (0 : Fin 4 → K) (pderiv q P) = 0 :=
      (mul_eq_zero.mp hd.symm).resolve_left hhs0
    rw [hpderiv_eval, hP_eval, hP_eval] at hpd0
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    rcases hq with rfl | rfl | rfl | rfl <;>
      simpa [update, Pi.zero_apply] using hpd0
  have hc1_0 := hc1 0; have hc1_1 := hc1 1; have hc1_2 := hc1 2; have hc1_3 := hc1 3
  -- Step 2: Degree-2 part equals `β * topBForm c₁ c₂ t`!
  -- Direct `ε¹`-extraction via univariate polynomial in `ε`:
  have hlin_kill (q : Fin 4) (v : Fin 4 → K) (hv : nullPlane c₁ c₂ q v) :
      (match q with
      | 0 => P.coeff (mIdx {0, 1}) * v 1 + P.coeff (mIdx {0, 2}) * v 2 + P.coeff (mIdx {0, 3}) * v 3
      | 1 => P.coeff (mIdx {0, 1}) * v 0 + P.coeff (mIdx {1, 2}) * v 2 + P.coeff (mIdx {1, 3}) * v 3
      | 2 => P.coeff (mIdx {0, 2}) * v 0 + P.coeff (mIdx {1, 2}) * v 1 + P.coeff (mIdx {2, 3}) * v 3
      | 3 => P.coeff (mIdx {0, 3}) * v 0 + P.coeff (mIdx {1, 3}) * v 1 + P.coeff (mIdx {2, 3}) * v 2) = 0 := by
    let v0 : Fin 4 → K := update v q 0
    have hv0_null (ε : K) : nullPlane c₁ c₂ q (fun i ↦ ε * v0 i) := by
      have h1 := nullPlane_update_self c₁ c₂ q v 0 hv
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
        (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
      rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [nullPlane, v0] at h1 ⊢; linear_combination ε * h1)
    let pDiff : Polynomial K :=
      eval₂ Polynomial.C (fun i ↦ Polynomial.C (v0 i) * Polynomial.X) (pderiv q hs * P - hs * pderiv q P)
    have hpDiff_zero : pDiff = 0 := by
      refine Polynomial.funext fun ε ↦ ?_
      rw [Polynomial.eval_zero]
      have hev : pDiff.eval ε = eval (fun i ↦ ε * v0 i) (pderiv q hs * P - hs * pderiv q P) := by
        dsimp only [pDiff]
        induction (pderiv q hs * P - hs * pderiv q P) using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
        | mul_X a i ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, map_mul, eval_X, ih]; ring
      rw [hev, map_sub, map_mul, map_mul]
      exact sub_eq_zero.mpr (hDP q _ (hv0_null ε))
    -- Evaluate `(pDiff.coeff 1) = 0`:
    -- Write `eval (ε • v0) hs = h0 + ε * ...`, `eval (ε • v0) P = ε^2 * ...`, `eval (ε • v0) (pderiv q P) = ε * L + ε^2 * ...`!
    -- Even cleaner: build `p1, p2, p3, p4 : Polynomial K` for `pderiv q hs, P, hs, pderiv q P` along `ε • v0`!
    let mkPoly (F : MvPolynomial (Fin 4) K) : Polynomial K :=
      eval₂ Polynomial.C (fun i ↦ Polynomial.C (v0 i) * Polynomial.X) F
    have hmk_eval (F : MvPolynomial (Fin 4) K) (ε : K) :
        (mkPoly F).eval ε = eval (fun i ↦ ε * v0 i) F := by
      dsimp only [mkPoly]
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
      | mul_X a i ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, map_mul, eval_X, ih]; ring
    have heq_poly : mkPoly (pderiv q hs) * mkPoly P = mkPoly hs * mkPoly (pderiv q P) := by
      refine Polynomial.funext fun ε ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_mul, hmk_eval, hmk_eval, hmk_eval, hmk_eval]
      exact hDP q _ (hv0_null ε)
    have hcoeff1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) heq_poly
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hcoeff1
    -- `mkPoly P` has `coeff 0 = 0` and `coeff 1 = 0`, `mkPoly hs` has `coeff 0 = eval 0 hs`,
    -- `mkPoly (pderiv q P)` has `coeff 0 = 0` and `coeff 1 = L`!
    have hP_c01 : (mkPoly P).coeff 0 = 0 ∧ (mkPoly P).coeff 1 = 0 := by
      have hP_eq : mkPoly P =
          Polynomial.C (P.coeff (mIdx {0, 1}) * (v0 0 * v0 1) + P.coeff (mIdx {0, 2}) * (v0 0 * v0 2) +
            P.coeff (mIdx {0, 3}) * (v0 0 * v0 3) + P.coeff (mIdx {1, 2}) * (v0 1 * v0 2) +
            P.coeff (mIdx {1, 3}) * (v0 1 * v0 3) + P.coeff (mIdx {2, 3}) * (v0 2 * v0 3)) * Polynomial.X ^ 2 +
          Polynomial.C (P.coeff (mIdx {0, 1, 2}) * (v0 0 * v0 1 * v0 2) +
            P.coeff (mIdx {0, 1, 3}) * (v0 0 * v0 1 * v0 3) +
            P.coeff (mIdx {0, 2, 3}) * (v0 0 * v0 2 * v0 3) +
            P.coeff (mIdx {1, 2, 3}) * (v0 1 * v0 2 * v0 3)) * Polynomial.X ^ 3 +
          Polynomial.C (P.coeff (mIdx {0, 1, 2, 3}) * (v0 0 * v0 1 * v0 2 * v0 3)) * Polynomial.X ^ 4 := by
        refine Polynomial.funext fun ε ↦ ?_
        rw [hmk_eval, hP_eval, hc0, hc1_0, hc1_1, hc1_2, hc1_3]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]; ring
      rw [hP_eq]
      exact ⟨by simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]; norm_num,
        by simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]; norm_num⟩
    have hhs_c0 : (mkPoly hs).coeff 0 = eval (0 : Fin 4 → K) hs := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hmk_eval]
      congr 2; funext i; simp
    have hpd_c0 : (mkPoly (pderiv q P)).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hmk_eval]
      have h0 : (fun i : Fin 4 ↦ (0 : K) * v0 i) = 0 := by funext i; simp
      rw [h0, hpderiv_eval, hP_eval, hP_eval, hc0, hc1_0, hc1_1, hc1_2, hc1_3]
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
        (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
      rcases hq with rfl | rfl | rfl | rfl <;> simp [update, Pi.zero_apply]
    simp only [hP_c01.1, hP_c01.2, hhs_c0, hpd_c0, mul_zero, add_zero, zero_add] at hcoeff1
    have hpd_c1 : (mkPoly (pderiv q P)).coeff 1 = 0 :=
      (mul_eq_zero.mp hcoeff1.symm).resolve_left hhs0
    -- Compute `(mkPoly (pderiv q P)).coeff 1` explicitly for each `q`!
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    rcases hq with rfl | rfl | rfl | rfl
    · have hpol : mkPoly (pderiv 0 P) =
          Polynomial.C (P.coeff (mIdx {0, 1}) * v 1 + P.coeff (mIdx {0, 2}) * v 2 + P.coeff (mIdx {0, 3}) * v 3) * Polynomial.X +
          Polynomial.C (P.coeff (mIdx {0, 1, 2}) * (v 1 * v 2) + P.coeff (mIdx {0, 1, 3}) * (v 1 * v 3) +
            P.coeff (mIdx {0, 2, 3}) * (v 2 * v 3)) * Polynomial.X ^ 2 +
          Polynomial.C (P.coeff (mIdx {0, 1, 2, 3}) * (v 1 * v 2 * v 3)) * Polynomial.X ^ 3 := by
        refine Polynomial.funext fun ε ↦ ?_
        rw [hmk_eval, hpderiv_eval, hP_eval, hP_eval, hc0, hc1_0, hc1_1, hc1_2, hc1_3]
        simp only [v0, update_self, update_of_ne (by decide : (1 : Fin 4) ≠ 0),
          update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0),
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]; ring
      rw [hpol] at hpd_c1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow,
        show ¬ (1 = 2) by omega, show ¬ (1 = 3) by omega, ↓reduceIte, add_zero] at hpd_c1
      exact hpd_c1
    · have hpol : mkPoly (pderiv 1 P) =
          Polynomial.C (P.coeff (mIdx {0, 1}) * v 0 + P.coeff (mIdx {1, 2}) * v 2 + P.coeff (mIdx {1, 3}) * v 3) * Polynomial.X +
          Polynomial.C (P.coeff (mIdx {0, 1, 2}) * (v 0 * v 2) + P.coeff (mIdx {0, 1, 3}) * (v 0 * v 3) +
            P.coeff (mIdx {1, 2, 3}) * (v 2 * v 3)) * Polynomial.X ^ 2 +
          Polynomial.C (P.coeff (mIdx {0, 1, 2, 3}) * (v 0 * v 2 * v 3)) * Polynomial.X ^ 3 := by
        refine Polynomial.funext fun ε ↦ ?_
        rw [hmk_eval, hpderiv_eval, hP_eval, hP_eval, hc0, hc1_0, hc1_1, hc1_2, hc1_3]
        simp only [v0, update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 1),
          update_of_ne (by decide : (2 : Fin 4) ≠ 1), update_of_ne (by decide : (3 : Fin 4) ≠ 1),
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]; ring
      rw [hpol] at hpd_c1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow,
        show ¬ (1 = 2) by omega, show ¬ (1 = 3) by omega, ↓reduceIte, add_zero] at hpd_c1
      exact hpd_c1
    · have hpol : mkPoly (pderiv 2 P) =
          Polynomial.C (P.coeff (mIdx {0, 2}) * v 0 + P.coeff (mIdx {1, 2}) * v 1 + P.coeff (mIdx {2, 3}) * v 3) * Polynomial.X +
          Polynomial.C (P.coeff (mIdx {0, 1, 2}) * (v 0 * v 1) + P.coeff (mIdx {0, 2, 3}) * (v 0 * v 3) +
            P.coeff (mIdx {1, 2, 3}) * (v 1 * v 3)) * Polynomial.X ^ 2 +
          Polynomial.C (P.coeff (mIdx {0, 1, 2, 3}) * (v 0 * v 1 * v 3)) * Polynomial.X ^ 3 := by
        refine Polynomial.funext fun ε ↦ ?_
        rw [hmk_eval, hpderiv_eval, hP_eval, hP_eval, hc0, hc1_0, hc1_1, hc1_2, hc1_3]
        simp only [v0, update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          update_of_ne (by decide : (1 : Fin 4) ≠ 2), update_of_ne (by decide : (3 : Fin 4) ≠ 2),
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]; ring
      rw [hpol] at hpd_c1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow,
        show ¬ (1 = 2) by omega, show ¬ (1 = 3) by omega, ↓reduceIte, add_zero] at hpd_c1
      exact hpd_c1
    · have hpol : mkPoly (pderiv 3 P) =
          Polynomial.C (P.coeff (mIdx {0, 3}) * v 0 + P.coeff (mIdx {1, 3}) * v 1 + P.coeff (mIdx {2, 3}) * v 2) * Polynomial.X +
          Polynomial.C (P.coeff (mIdx {0, 1, 3}) * (v 0 * v 1) + P.coeff (mIdx {0, 2, 3}) * (v 0 * v 2) +
            P.coeff (mIdx {1, 2, 3}) * (v 1 * v 2)) * Polynomial.X ^ 2 +
          Polynomial.C (P.coeff (mIdx {0, 1, 2, 3}) * (v 0 * v 1 * v 2)) * Polynomial.X ^ 3 := by
        refine Polynomial.funext fun ε ↦ ?_
        rw [hmk_eval, hpderiv_eval, hP_eval, hP_eval, hc0, hc1_0, hc1_1, hc1_2, hc1_3]
        simp only [v0, update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 3),
          update_of_ne (by decide : (1 : Fin 4) ≠ 3), update_of_ne (by decide : (2 : Fin 4) ≠ 3),
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]; ring
      rw [hpol] at hpd_c1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow,
        show ¬ (1 = 2) by omega, show ¬ (1 = 3) by omega, ↓reduceIte, add_zero] at hpd_c1
      exact hpd_c1
  -- Deduce `∃ β, (p01, p02, p03, p12, p13, p23) = (β c₁, β c₂, -β(c₁+c₂), -β(c₁+c₂), β c₂, β c₁)`!
  have hP2_form : ∃ β : K,
      P.coeff (mIdx {0, 1}) = β * c₁ ∧ P.coeff (mIdx {2, 3}) = β * c₁ ∧
      P.coeff (mIdx {0, 2}) = β * c₂ ∧ P.coeff (mIdx {1, 3}) = β * c₂ ∧
      P.coeff (mIdx {0, 3}) = -β * (c₁ + c₂) ∧ P.coeff (mIdx {1, 2}) = -β * (c₁ + c₂) := by
    -- Evaluate `hlin_kill` on explicit null vectors spanning each `nullPlane q`!
    have h0_1 := hlin_kill 0 ![0, 1, 1, 1] (by dsimp only [nullPlane]; simp)
    have h0_2 := hlin_kill 0 ![0, c₂, -c₁, 0] (by dsimp only [nullPlane]; simp; ring)
    have h0_3 := hlin_kill 0 ![0, c₁ + c₂, 0, c₁] (by dsimp only [nullPlane]; simp; ring)
    have h0_4 := hlin_kill 0 ![0, 0, c₁ + c₂, c₂] (by dsimp only [nullPlane]; simp; ring)
    have h1_1 := hlin_kill 1 ![1, 0, 1, 1] (by dsimp only [nullPlane]; simp)
    have h1_2 := hlin_kill 1 ![c₁ + c₂, 0, c₁, 0] (by dsimp only [nullPlane]; simp; ring)
    have h1_3 := hlin_kill 1 ![c₂, 0, 0, -c₁] (by dsimp only [nullPlane]; simp; ring)
    have h1_4 := hlin_kill 1 ![0, 0, c₂, c₁ + c₂] (by dsimp only [nullPlane]; simp; ring)
    have h2_1 := hlin_kill 2 ![1, 1, 0, 1] (by dsimp only [nullPlane]; simp)
    have h2_2 := hlin_kill 2 ![c₁ + c₂, c₂, 0, 0] (by dsimp only [nullPlane]; simp; ring)
    have h2_3 := hlin_kill 2 ![c₁, 0, 0, -c₂] (by dsimp only [nullPlane]; simp; ring)
    have h2_4 := hlin_kill 2 ![0, c₁, 0, c₁ + c₂] (by dsimp only [nullPlane]; simp; ring)
    have h3_1 := hlin_kill 3 ![1, 1, 1, 0] (by dsimp only [nullPlane]; simp)
    have h3_2 := hlin_kill 3 ![c₂, c₁ + c₂, 0, 0] (by dsimp only [nullPlane]; simp; ring)
    have h3_3 := hlin_kill 3 ![c₁, 0, c₁ + c₂, 0] (by dsimp only [nullPlane]; simp; ring)
    have h3_4 := hlin_kill 3 ![0, c₁, -c₂, 0] (by dsimp only [nullPlane]; simp; ring)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at h0_1 h0_2 h0_3 h0_4 h1_1 h1_2 h1_3 h1_4 h2_1 h2_2 h2_3 h2_4 h3_1 h3_2 h3_3 h3_4
    by_cases hc1 : c₁ ≠ 0
    · refine ⟨P.coeff (mIdx {0, 1}) / c₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · field_simp [hc1]
      · have he1 : P.coeff (mIdx {0, 2}) * c₁ = P.coeff (mIdx {0, 1}) * c₂ := by linear_combination -h0_2
        have he2 : P.coeff (mIdx {2, 3}) * c₂ = P.coeff (mIdx {0, 2}) * c₁ := by linear_combination -h2_3
        have he3 : P.coeff (mIdx {1, 2}) * c₁ = -P.coeff (mIdx {0, 1}) * (c₁ + c₂) := by linear_combination h1_2
        have he4 : P.coeff (mIdx {2, 3}) * (c₁ + c₂) = -P.coeff (mIdx {1, 2}) * c₁ := by linear_combination h2_4
        have hsum : (P.coeff (mIdx {2, 3}) - P.coeff (mIdx {0, 1})) * c₁ = 0 := by
          linear_combination (he4 - he3) - (he2 + he1)
        have heq := (mul_eq_zero.mp hsum).resolve_right hc1
        field_simp [hc1]; linear_combination heq
      · field_simp [hc1]; linear_combination -h0_2
      · field_simp [hc1]; linear_combination -h1_3
      · field_simp [hc1]; linear_combination h0_3
      · field_simp [hc1]; linear_combination h1_2
    · push Not at hc1
      have hc2 : c₂ ≠ 0 := hc.resolve_left (by simp [hc1])
      simp only [hc1, zero_add, add_zero, neg_zero, mul_zero, zero_mul] at h0_1 h0_2 h0_3 h0_4 h1_1 h1_2 h1_3 h1_4 h2_1 h2_2 h2_3 h2_4 h3_1 h3_2 h3_3 h3_4 ⊢
      have h01 : P.coeff (mIdx {0, 1}) = 0 := (mul_eq_zero.mp h0_2).resolve_right hc2
      have h23 : P.coeff (mIdx {2, 3}) = 0 :=
        (mul_eq_zero.mp (by linear_combination -h3_4 : P.coeff (mIdx {2, 3}) * c₂ = 0)).resolve_right hc2
      have h12 : P.coeff (mIdx {1, 2}) = -P.coeff (mIdx {0, 2}) := by
        have := (mul_eq_zero.mp (by linear_combination h2_2 : (P.coeff (mIdx {0, 2}) + P.coeff (mIdx {1, 2})) * c₂ = 0)).resolve_right hc2
        linear_combination this
      have h13 : P.coeff (mIdx {1, 3}) = -P.coeff (mIdx {1, 2}) := by
        have := (mul_eq_zero.mp (by linear_combination h1_4 : (P.coeff (mIdx {1, 2}) + P.coeff (mIdx {1, 3})) * c₂ = 0)).resolve_right hc2
        linear_combination this
      have h03 : P.coeff (mIdx {0, 3}) = -P.coeff (mIdx {0, 2}) := by
        have := (mul_eq_zero.mp (by linear_combination h0_4 : (P.coeff (mIdx {0, 2}) + P.coeff (mIdx {0, 3})) * c₂ = 0)).resolve_right hc2
        linear_combination this
      refine ⟨P.coeff (mIdx {0, 2}) / c₂, h01, h23, by rw [div_mul_cancel₀ _ hc2],
        by rw [div_mul_cancel₀ _ hc2, h13, h12, neg_neg],
        by rw [neg_mul, div_mul_cancel₀ _ hc2, h03],
        by rw [neg_mul, div_mul_cancel₀ _ hc2, h12]⟩
  obtain ⟨β, hp01, hp23, hp02, hp13, hp03, hp12⟩ := hP2_form
  -- Step 3: Set `P' := P - C β * topBFormPoly c₁ c₂`. On the 4 lines `update (fun _ ↦ u) q 0`,
  -- BOTH `topBForm = 0` AND `∂_q topBForm = 0`, so `hDP` holds identically for `P'`!
  set P' : MvPolynomial (Fin 4) K := P - C β * topBFormPoly c₁ c₂
  have hP'_eval (t : Fin 4 → K) :
      eval t P' =
        P.coeff (mIdx {0, 1, 2}) * (t 0 * t 1 * t 2) +
        P.coeff (mIdx {0, 1, 3}) * (t 0 * t 1 * t 3) +
        P.coeff (mIdx {0, 2, 3}) * (t 0 * t 2 * t 3) +
        P.coeff (mIdx {1, 2, 3}) * (t 1 * t 2 * t 3) +
        P.coeff (mIdx {0, 1, 2, 3}) * (t 0 * t 1 * t 2 * t 3) := by
    dsimp only [P']
    rw [map_sub, map_mul, eval_C, eval_topBFormPoly, hP_eval, hc0, hc1_0, hc1_1, hc1_2, hc1_3,
      hp01, hp23, hp02, hp13, hp03, hp12]
    unfold topBForm; ring
  have hP'_ma (q : Fin 4) : P'.degreeOf q ≤ 1 := by
    refine (degreeOf_sub_le q _ _).trans (max_le (hP_ma q) ?_)
    refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
    unfold topBFormPoly
    refine (degreeOf_sub_le q _ _).trans (max_le ((degreeOf_add_le q _ _).trans (max_le ?_ ?_)) ?_)
    all_goals
      refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
      refine (degreeOf_add_le q _ _).trans (max_le ?_ ?_)
      all_goals
        refine (degreeOf_mul_le q _ _).trans ?_
        have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
          (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
        rcases hq with rfl | rfl | rfl | rfl <;> simp [degreeOf_X]
  have hDP'_line (q : Fin 4) (u : K) :
      eval (update (fun _ : Fin 4 ↦ u) q 0) (pderiv q hs) * eval (update (fun _ : Fin 4 ↦ u) q 0) P' =
        eval (update (fun _ : Fin 4 ↦ u) q 0) hs * eval (update (fun _ : Fin 4 ↦ u) q 0) (pderiv q P') := by
    let t := update (fun _ : Fin 4 ↦ u) q 0
    have htn : nullPlane c₁ c₂ q t := nullPlane_update_self c₁ c₂ q (fun _ ↦ u) 0 (nullPlane_const c₁ c₂ u q)
    have hd := hDP q t htn
    have hT0 : eval t (topBFormPoly c₁ c₂) = 0 := by
      rw [eval_topBFormPoly]; exact topBForm_three_eq c₁ c₂ 0 u q
    have hpdT0 : eval t (pderiv q (topBFormPoly c₁ c₂)) = 0 := by
      have h1 := eval_update_linear_kw (v := q) (P := topBFormPoly c₁ c₂) (by
        unfold topBFormPoly
        refine (degreeOf_sub_le q _ _).trans (max_le ((degreeOf_add_le q _ _).trans (max_le ?_ ?_)) ?_)
        all_goals
          refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
          refine (degreeOf_add_le q _ _).trans (max_le ?_ ?_)
          all_goals
            refine (degreeOf_mul_le q _ _).trans ?_
            have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
              (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
            rcases hq with rfl | rfl | rfl | rfl <;> simp [degreeOf_X]) t 1
      rw [eval_topBFormPoly, eval_topBFormPoly] at h1
      have hu1 : update t q 1 = update (fun _ : Fin 4 ↦ u) q 1 := update_idem _ _ _
      have hu0 : update t q 0 = update (fun _ : Fin 4 ↦ u) q 0 := update_idem _ _ _
      rw [hu1, hu0, topBForm_three_eq, topBForm_three_eq] at h1
      linear_combination -h1
    dsimp only [t] at hT0 hpdT0 hd
    dsimp only [P']
    simp only [map_sub, map_mul, eval_C, Derivation.leibniz, smul_eq_mul, pderiv_C, map_zero,
      zero_mul, mul_zero, zero_add, add_zero, hT0, hpdT0, sub_zero]
    exact hd
  -- Extract `u²` and `u³` coefficients of `hDP'_line q u`!
  have hline_poly (q : Fin 4) :
      (match q with
      | 0 => P.coeff (mIdx {0, 1, 2}) + P.coeff (mIdx {0, 1, 3}) + P.coeff (mIdx {0, 2, 3})
      | 1 => P.coeff (mIdx {0, 1, 2}) + P.coeff (mIdx {0, 1, 3}) + P.coeff (mIdx {1, 2, 3})
      | 2 => P.coeff (mIdx {0, 1, 2}) + P.coeff (mIdx {0, 2, 3}) + P.coeff (mIdx {1, 2, 3})
      | 3 => P.coeff (mIdx {0, 1, 3}) + P.coeff (mIdx {0, 2, 3}) + P.coeff (mIdx {1, 2, 3})) = 0 := by
    let mkU (F : MvPolynomial (Fin 4) K) : Polynomial K :=
      eval₂ Polynomial.C (fun i ↦ if i = q then 0 else Polynomial.X) F
    have hmkU_eval (F : MvPolynomial (Fin 4) K) (u : K) :
        (mkU F).eval u = eval (update (fun _ : Fin 4 ↦ u) q 0) F := by
      dsimp only [mkU]
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
      | mul_X a i ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
        congr 1; by_cases hi : i = q <;> simp [hi, update]
    have heqU : mkU (pderiv q hs) * mkU P' = mkU hs * mkU (pderiv q P') := by
      refine Polynomial.funext fun u ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_mul, hmkU_eval, hmkU_eval, hmkU_eval, hmkU_eval]
      exact hDP'_line q u
    have hhs_c0 : (mkU hs).coeff 0 = eval (0 : Fin 4 → K) hs := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hmkU_eval]
      congr 2; funext i; by_cases hi : i = q <;> simp [hi, update]
    have hP'_eq : mkU P' =
        Polynomial.C (match q with
          | 0 => P.coeff (mIdx {1, 2, 3}) | 1 => P.coeff (mIdx {0, 2, 3})
          | 2 => P.coeff (mIdx {0, 1, 3}) | 3 => P.coeff (mIdx {0, 1, 2})) * Polynomial.X ^ 3 := by
      refine Polynomial.funext fun u ↦ ?_
      rw [hmkU_eval, hP'_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
        (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
      rcases hq with rfl | rfl | rfl | rfl
      · simp only [update_self, update_of_ne (by decide : (1 : Fin 4) ≠ 0),
          update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0)]; ring
      · simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 1),
          update_of_ne (by decide : (2 : Fin 4) ≠ 1), update_of_ne (by decide : (3 : Fin 4) ≠ 1)]; ring
      · simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          update_of_ne (by decide : (1 : Fin 4) ≠ 2), update_of_ne (by decide : (3 : Fin 4) ≠ 2)]; ring
      · simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 3),
          update_of_ne (by decide : (1 : Fin 4) ≠ 3), update_of_ne (by decide : (2 : Fin 4) ≠ 3)]; ring
    have hpdP'_eq : mkU (pderiv q P') =
        Polynomial.C (match q with
          | 0 => P.coeff (mIdx {0, 1, 2}) + P.coeff (mIdx {0, 1, 3}) + P.coeff (mIdx {0, 2, 3})
          | 1 => P.coeff (mIdx {0, 1, 2}) + P.coeff (mIdx {0, 1, 3}) + P.coeff (mIdx {1, 2, 3})
          | 2 => P.coeff (mIdx {0, 1, 2}) + P.coeff (mIdx {0, 2, 3}) + P.coeff (mIdx {1, 2, 3})
          | 3 => P.coeff (mIdx {0, 1, 3}) + P.coeff (mIdx {0, 2, 3}) + P.coeff (mIdx {1, 2, 3})) * Polynomial.X ^ 2 +
        Polynomial.C (P.coeff (mIdx {0, 1, 2, 3})) * Polynomial.X ^ 3 := by
      refine Polynomial.funext fun u ↦ ?_
      rw [hmkU_eval]
      have h1 := eval_update_linear_kw (hP'_ma q) (update (fun _ : Fin 4 ↦ u) q 0) 1
      have hpd_u : eval (update (fun _ : Fin 4 ↦ u) q 0) (pderiv q P') =
          eval (update (fun _ : Fin 4 ↦ u) q 1) P' - eval (update (fun _ : Fin 4 ↦ u) q 0) P' := by
        rw [update_idem, update_idem] at h1; linear_combination -h1
      rw [hpd_u, hP'_eval, hP'_eval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X]
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
        (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
      rcases hq with rfl | rfl | rfl | rfl
      · simp only [update_self, update_of_ne (by decide : (1 : Fin 4) ≠ 0),
          update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0)]; ring
      · simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 1),
          update_of_ne (by decide : (2 : Fin 4) ≠ 1), update_of_ne (by decide : (3 : Fin 4) ≠ 1)]; ring
      · simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          update_of_ne (by decide : (1 : Fin 4) ≠ 2), update_of_ne (by decide : (3 : Fin 4) ≠ 2)]; ring
      · simp only [update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 3),
          update_of_ne (by decide : (1 : Fin 4) ≠ 3), update_of_ne (by decide : (2 : Fin 4) ≠ 3)]; ring
    have hc2 := congrArg (fun f : Polynomial K ↦ f.coeff 2) heqU
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul, hP'_eq, hpdP'_eq,
      show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide] at hc2
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Nat.reduceEqDiff, and_self, or_self, not_false_eq_true, Finset.sum_singleton,
      Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, show ¬ (3 = 0) by omega,
      show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega, show ¬ (2 = 0) by omega,
      show ¬ (2 = 1) by omega, ↓reduceIte, mul_zero, zero_add, add_zero, hhs_c0] at hc2
    exact (mul_eq_zero.mp hc2.symm).resolve_left hhs0
  have hs0 := hline_poly 0; have hs1 := hline_poly 1; have hs2 := hline_poly 2; have hs3 := hline_poly 3
  have h3_eq : (3 : K) ≠ 0 := by norm_num
  have h012 : P.coeff (mIdx {0, 1, 2}) = 0 := by
    have h : 3 * P.coeff (mIdx {0, 1, 2}) = 0 := by linear_combination hs0 + hs1 + hs2 - 2 * hs3
    exact (mul_eq_zero.mp h).resolve_left h3_eq
  have h013 : P.coeff (mIdx {0, 1, 3}) = 0 := by
    have h : 3 * P.coeff (mIdx {0, 1, 3}) = 0 := by linear_combination hs0 + hs1 - 2 * hs2 + hs3
    exact (mul_eq_zero.mp h).resolve_left h3_eq
  have h023 : P.coeff (mIdx {0, 2, 3}) = 0 := by
    have h : 3 * P.coeff (mIdx {0, 2, 3}) = 0 := by linear_combination hs0 - 2 * hs1 + hs2 + hs3
    exact (mul_eq_zero.mp h).resolve_left h3_eq
  have h123 : P.coeff (mIdx {1, 2, 3}) = 0 := by
    have h : 3 * P.coeff (mIdx {1, 2, 3}) = 0 := by linear_combination -2 * hs0 + hs1 + hs2 + hs3
    exact (mul_eq_zero.mp h).resolve_left h3_eq
  -- Finally extract `u³` coeff at `q = 0` to kill `P.coeff (mIdx {0, 1, 2, 3})`!
  have h0123 : P.coeff (mIdx {0, 1, 2, 3}) = 0 := by
    let mkU (F : MvPolynomial (Fin 4) K) : Polynomial K :=
      eval₂ Polynomial.C (fun i ↦ if i = 0 then 0 else Polynomial.X) F
    have hmkU_eval (F : MvPolynomial (Fin 4) K) (u : K) :
        (mkU F).eval u = eval (update (fun _ : Fin 4 ↦ u) 0 0) F := by
      dsimp only [mkU]
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
      | mul_X a i ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
        congr 1; by_cases hi : i = 0 <;> simp [hi, update]
    have hP'_0 : mkU P' = 0 := by
      refine Polynomial.funext fun u ↦ ?_
      rw [hmkU_eval, hP'_eval, h012, h013, h023, h123]; simp [update]
    have hpd_0 : mkU (pderiv 0 P') = Polynomial.C (P.coeff (mIdx {0, 1, 2, 3})) * Polynomial.X ^ 3 := by
      refine Polynomial.funext fun u ↦ ?_
      rw [hmkU_eval]
      have h1 := eval_update_linear_kw (hP'_ma 0) (update (fun _ : Fin 4 ↦ u) 0 0) 1
      rw [update_idem, update_idem] at h1
      have hpd_u : eval (update (fun _ : Fin 4 ↦ u) 0 0) (pderiv 0 P') =
          eval (update (fun _ : Fin 4 ↦ u) 0 1) P' - eval (update (fun _ : Fin 4 ↦ u) 0 0) P' := by
        linear_combination -h1
      rw [hpd_u, hP'_eval, hP'_eval, h012, h013, h023, h123]
      simp only [update_self, update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0),
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
    have heqU : mkU (pderiv 0 hs) * mkU P' = mkU hs * mkU (pderiv 0 P') := by
      refine Polynomial.funext fun u ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_mul, hmkU_eval, hmkU_eval, hmkU_eval, hmkU_eval]
      exact hDP'_line 0 u
    rw [hP'_0, mul_zero, hpd_0] at heqU
    have hc3 := congrArg (fun f : Polynomial K ↦ f.coeff 3) heqU.symm
    rw [Polynomial.coeff_zero, Polynomial.coeff_mul,
      show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide] at hc3
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Nat.reduceEqDiff, and_self, or_self, not_false_eq_true, Finset.sum_singleton,
      Polynomial.coeff_C_mul_X_pow, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega,
      show ¬ (3 = 2) by omega, ↓reduceIte, mul_zero, zero_add, add_zero] at hc3
    have hhs_c0 : (mkU hs).coeff 0 = eval (0 : Fin 4 → K) hs := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hmkU_eval]
      congr 2; funext i; by_cases hi : i = 0 <;> simp [hi, update]
    rw [hhs_c0] at hc3
    exact (mul_eq_zero.mp hc3).resolve_left hhs0
  -- Shift back from `P' = 0` (`gs - C α * hs = C β * topBFormPoly c₁ c₂`) to `g = C α * h + C β * topBFormPoly c₁ c₂`!
  refine ⟨α, β, MvPolynomial.funext fun t ↦ ?_⟩
  have ht' : eval (fun i ↦ t i - t₀ i) P' = 0 := by
    rw [hP'_eval, h012, h013, h023, h123, h0123]; simp
  dsimp only [P', gs, hs] at ht'
  rw [map_sub, map_sub, map_mul, map_mul, eval_C, eval_C, eval_shift_kw, eval_shift_kw,
    eval_topBFormPoly] at ht'
  have hback : (fun i : Fin 4 ↦ (t i - t₀ i) + t₀ i) = t := by funext i; ring
  rw [hback] at ht'
  have htb_back : topBForm c₁ c₂ (fun i ↦ t i - t₀ i) = topBForm c₁ c₂ t := by
    have := topBForm_add_of_all_nullPlane c₁ c₂ t₀ (fun i ↦ t i - t₀ i) ht0_null ht0_tb
    rw [hback] at this; exact this.symm
  rw [htb_back] at ht'
  simp only [map_add, map_mul, eval_C, eval_topBFormPoly]
  linear_combination ht'

/-! ### 3. Step 2: Universal Pure-`e` Proportionality (`wPart_eq_C_mul_of_ratio_indep_y`) -/

/-- If `W_B, W_R` are supported on weight `{2, 3}`, homogeneous of weighted degrees `k_B, k_R`,
satisfy the 5-face cross equation along all weight-3 perturbations `η`, and have `W_R / W_B`
independent of `y` (`W_B(e, y) W_R(e, y') = W_B(e, y') W_R(e, y)`), then `∃ c, W_R = C c * W_B`
(and hence `W_R = 0` whenever `k_R ≠ k_B`)! -/
private theorem wPart_eq_C_mul_of_ratio_indep_y [Infinite K]
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {k_B k_R : ℕ} {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ne : W_B ≠ 0)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = k_B)
    (hWR_supp : ∀ d ∈ W_R.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = k_R)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    (hindep_y : ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R) :
    (k_R ≠ k_B → W_R = 0) ∧ (k_R = k_B → ∃ c : K, W_R = C c * W_B) := by
  -- Pick a point `(e₀, y₀)` with `eval (vec23 e₀ y₀) W_B ≠ 0`:
  have hex_ey : ∃ (e₀ : Fin 6 → K) (y₀ : Fin 4 → K), eval (vec23 e₀ y₀) W_B ≠ 0 := by
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hWB_ne
    refine ⟨fun k ↦ x (w2Vert4 k), fun q ↦ x (lagW3 q), ?_⟩
    convert hx using 1
    rw [W_B.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    dsimp only; congr 1; unfold vec23
    rcases (hWB_supp d hd).1 v hv with h2 | h3
    · rw [ite_eq_left h2]; dsimp only; rw [w2Vert4_w2Idx4_kw v h2]
    · rw [ite_eq_right (by omega : Cube.weight v ≠ 2), ite_eq_left h3]; dsimp only; rw [lagW3_lagW3Idx_kw v h3]
  obtain ⟨e₀, y₀, hy0_ne⟩ := hex_ey
  -- Define `b(e) := W_B(e, y₀)` (`b ≠ 0`) and `r(e) := W_R(e, y₀)` in `MvPolynomial (Fin 6) K`!
  let subY0 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
    if Cube.weight v = 2 then X (w2Idx4 v)
    else if Cube.weight v = 3 then C (y₀ (lagW3Idx v))
    else 0
  let b : MvPolynomial (Fin 6) K := eval₂ C subY0 W_B
  let r : MvPolynomial (Fin 6) K := eval₂ C subY0 W_R
  have hev_b (e : Fin 6 → K) : eval e b = eval (vec23 e y₀) W_B := by
    dsimp only [b]; rw [eval_eval₂_C_kw]
    congr 2; funext v; dsimp only [subY0, vec23]; split_ifs <;> simp
  have hev_r (e : Fin 6 → K) : eval e r = eval (vec23 e y₀) W_R := by
    dsimp only [r]; rw [eval_eval₂_C_kw]
    congr 2; funext v; dsimp only [subY0, vec23]; split_ifs <;> simp
  have hb_ne : b ≠ 0 := fun h0 ↦ hy0_ne (by rw [← hev_b, h0, map_zero])
  -- Show `eval (faceW2 η 2) b * eval (faceW2 η j) r = eval (faceW2 η j) b * eval (faceW2 η 2) r` for all `η, j`!
  -- First show `eval (vec23 (faceW2 η i) (ζ^{(i)})) W_B ≠ 0` generically in `η = starEtaC 2 e t`!
  let lift10 (j : Fin 5) (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 10) K :=
    eval₂ C (fun v ↦
      if Cube.weight v = 2 then
        match starIdxC 2 (Fin.insertNth j true v) with
        | some (Sum.inl k) => X (Fin.castAdd 4 k)
        | some (Sum.inr q) => X (Fin.natAdd 6 q)
        | none => 0
      else if Cube.weight v = 3 then
        let m := j.succAbove (lagW3Idx v)
        let ym : Fin 4 → MvPolynomial (Fin 10) K := fun q ↦
          match starIdxC 2 (miss2Vert m (m.succAbove q)) with
          | some (Sum.inl k) => X (Fin.castAdd 4 k)
          | some (Sum.inr q') => X (Fin.natAdd 6 q')
          | none => 0
        C (-s⁻¹) * (C c₁ * (ym 0 * ym 1 + ym 2 * ym 3) + C c₂ * (ym 0 * ym 2 + ym 1 * ym 3) -
          C (c₁ + c₂) * (ym 0 * ym 3 + ym 1 * ym 2))
      else 0) F
  have hev_lift10 (j : Fin 5) (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) (t : Fin 4 → K) :
      eval (Fin.append e t) (lift10 j F) =
        eval (vec23 (faceW2 (starEtaC 2 e t) j)
          (fun q ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC 2 e t (miss2Vert (j.succAbove q) ((j.succAbove q).succAbove r))) / s)) F := by
    dsimp only [lift10]; rw [eval_eval₂_C_kw]
    congr 2; funext v; unfold vec23
    by_cases h2 : Cube.weight v = 2
    · rw [ite_eq_left h2, ite_eq_left h2]
      unfold faceW2 starEtaC; rw [w2Vert4_w2Idx4_kw v h2]
      cases starIdxC 2 (Fin.insertNth j true v) with
      | none => simp
      | some x => cases x with
        | inl k => simp [Fin.append_left]
        | inr q => simp [Fin.append_right]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3, ite_eq_left h3]
        simp only [map_mul, map_sub, map_add, eval_C]
        have harg (q : Fin 4) :
            eval (Fin.append e t) (match starIdxC 2 (miss2Vert (j.succAbove (lagW3Idx v)) ((j.succAbove (lagW3Idx v)).succAbove q)) with
              | some (Sum.inl k) => X (Fin.castAdd 4 k)
              | some (Sum.inr q') => X (Fin.natAdd 6 q')
              | none => (0 : MvPolynomial (Fin 10) K)) =
            starEtaC 2 e t (miss2Vert (j.succAbove (lagW3Idx v)) ((j.succAbove (lagW3Idx v)).succAbove q)) := by
          unfold starEtaC
          cases starIdxC 2 (miss2Vert (j.succAbove (lagW3Idx v)) ((j.succAbove (lagW3Idx v)).succAbove q)) with
          | none => simp
          | some x => cases x with
            | inl k => simp [Fin.append_left]
            | inr q' => simp [Fin.append_right]
        simp_rw [harg]; unfold topBForm; field_simp [hs]; ring
      · rw [ite_eq_right h3, ite_eq_right h3, map_zero]
  have hlift_ne_024 (j : Fin 5) (hj : j = 0 ∨ j = 2 ∨ j = 4) : lift10 j W_B ≠ 0 := by
    intro h0
    -- Pick `e'` with `eval e' (b * ∏ q, starLPolyC j c₁ c₂ q) ≠ 0`!
    let prodL : MvPolynomial (Fin 6) K := ∏ q : Fin 4, starLPolyC j c₁ c₂ q
    have hprodL_ne : prodL ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q _ ↦ starLPolyC_ne_zero hj hc q
    obtain ⟨e', he'⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hb_ne hprodL_ne)
    rw [map_mul, map_prod] at he'
    have hb_e' : eval (vec23 e' y₀) W_B ≠ 0 := by rw [← hev_b]; exact left_ne_zero_of_mul he'
    have hL_e' (q : Fin 4) : eval e' (starLPolyC j c₁ c₂ q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he') q (Finset.mem_univ _)
    let t' : Fin 4 → K := fun q ↦ (s * y₀ q - eval e' (starCPolyC j c₁ c₂ q)) / eval e' (starLPolyC j c₁ c₂ q)
    let η := starEtaC j e' t'
    have hη_eq : η = starEtaC 2 (faceW2 η 2) (fun q ↦ η (stVertC 2 q)) := by
      funext w; unfold starEtaC
      cases hidx : starIdxC 2 w with
      | none =>
        have hnw3 : Cube.weight w ≠ 3 := by
          by_contra h3
          have hex : ∃ x, starIdxC 2 w = some x :=
            (show ∀ w' : Vertex 5, Cube.weight w' = 3 → ∃ x, starIdxC 2 w' = some x by decide) w h3
          obtain ⟨x, hx⟩ := hex; rw [hidx] at hx; cases hx
        exact starEtaC_w3 j e' t' w hnw3
      | some x => cases x with
        | inl k =>
          have hwk : w = nsVertC 2 k :=
            (show ∀ w' : Vertex 5, ∀ k' : Fin 6, starIdxC 2 w' = some (Sum.inl k') → w' = nsVertC 2 k' by decide) w k hidx
          rw [hwk]; rfl
        | inr q =>
          have hwq : w = stVertC 2 q :=
            (show ∀ w' : Vertex 5, ∀ q' : Fin 4, starIdxC 2 w' = some (Sum.inr q') → w' = stVertC 2 q' by decide) w q hidx
          rw [hwq]
    have hev0 := congrArg (eval (Fin.append (faceW2 η 2) (fun q ↦ η (stVertC 2 q)))) h0
    rw [map_zero, hev_lift10, ← hη_eq] at hev0
    have hf2 : faceW2 η j = e' := faceW2_starEtaC_self j e' t'
    have hz : (fun q : Fin 4 ↦ -topBForm c₁ c₂ (fun r ↦ η (miss2Vert (j.succAbove q) ((j.succAbove q).succAbove r))) / s) = y₀ := by
      funext q
      rw [(star_face_Z_evalC hj c₁ c₂ e' t').2 q]
      dsimp only [t']
      rw [mul_div_cancel₀ _ (hL_e' q)]; field_simp [hs]; ring
    rw [hf2, hz] at hev0
    exact hb_e' hev0
  -- Hence for `i, j ∈ {0, 2, 4}`, `b(faceW2 η i) * r(faceW2 η j) = b(faceW2 η j) * r(faceW2 η i)` for all `η = starEtaC ic e t`!
  have hbr_cross (ic j : Fin 5) (hic : ic = 0 ∨ ic = 2 ∨ ic = 4) (hj : j = 0 ∨ j = 2 ∨ j = 4)
      (e : Fin 6 → K) (t : Fin 4 → K) :
      eval (faceW2 (starEtaC ic e t) ic) b * eval (faceW2 (starEtaC ic e t) j) r =
        eval (faceW2 (starEtaC ic e t) j) b * eval (faceW2 (starEtaC ic e t) ic) r := by
    let P10 : MvPolynomial (Fin 10) K :=
      eval₂ C (fun k ↦ match starIdxC 2 (Fin.insertNth ic true (w2Vert4 k)) with
        | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => 0) b *
      eval₂ C (fun k ↦ match starIdxC 2 (Fin.insertNth j true (w2Vert4 k)) with
        | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => 0) r -
      eval₂ C (fun k ↦ match starIdxC 2 (Fin.insertNth j true (w2Vert4 k)) with
        | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => 0) b *
      eval₂ C (fun k ↦ match starIdxC 2 (Fin.insertNth ic true (w2Vert4 k)) with
        | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => 0) r
    have hP10_eval (e' : Fin 6 → K) (t' : Fin 4 → K) :
        eval (Fin.append e' t') P10 =
          eval (faceW2 (starEtaC 2 e' t') ic) b * eval (faceW2 (starEtaC 2 e' t') j) r -
          eval (faceW2 (starEtaC 2 e' t') j) b * eval (faceW2 (starEtaC 2 e' t') ic) r := by
      dsimp only [P10]; simp only [map_sub, map_mul, eval_eval₂_C_kw]
      have hf (m : Fin 5) : (fun k : Fin 6 ↦ eval (Fin.append e' t')
          (match starIdxC 2 (Fin.insertNth m true (w2Vert4 k)) with
            | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => (0 : MvPolynomial (Fin 10) K))) =
          faceW2 (starEtaC 2 e' t') m := by
        funext k; unfold faceW2 starEtaC
        cases starIdxC 2 (Fin.insertNth m true (w2Vert4 k)) with
        | none => simp
        | some x => cases x with
          | inl a => simp [Fin.append_left]
          | inr a => simp [Fin.append_right]
      rw [hf ic, hf j]
    have hP10_zero : P10 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (hlift_ne_024 ic hic) (hlift_ne_024 j hj)) fun u hu ↦ ?_
      let e' : Fin 6 → K := fun k ↦ u (Fin.castAdd 4 k)
      let t' : Fin 4 → K := fun q ↦ u (Fin.natAdd 6 q)
      have hu_eq : u = Fin.append e' t' := by
        funext a; refine Fin.addCases (m := 6) (n := 4) (fun k ↦ ?_) (fun q ↦ ?_) a
        · simp [e', Fin.append_left]
        · simp [t', Fin.append_right]
      rw [hu_eq] at hu ⊢
      rw [map_mul, hev_lift10, hev_lift10] at hu
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ starEtaC 2 e' t' (miss2Vert m (m.succAbove q))) / s
      have hBi : eval (vec23 (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q))) W_B ≠ 0 := left_ne_zero_of_mul hu
      have hBj : eval (vec23 (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q))) W_B ≠ 0 := right_ne_zero_of_mul hu
      have hcr :
          eval (vec23 (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q))) W_B *
            eval (vec23 (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q))) W_R =
          eval (vec23 (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q))) W_B *
            eval (vec23 (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q))) W_R :=
        hcross (starEtaC 2 e' t') (starEtaC_w3 2 e' t') ic j
      have hi1 := hindep_y (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q)) y₀
      have hj1 := hindep_y (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q)) y₀
      rw [hP10_eval, hev_b, hev_b, hev_r, hev_r]
      have hprod :
          eval (vec23 (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q))) W_B *
            eval (vec23 (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q))) W_B *
            (eval (vec23 (faceW2 (starEtaC 2 e' t') ic) y₀) W_B * eval (vec23 (faceW2 (starEtaC 2 e' t') j) y₀) W_R -
             eval (vec23 (faceW2 (starEtaC 2 e' t') j) y₀) W_B * eval (vec23 (faceW2 (starEtaC 2 e' t') ic) y₀) W_R) = 0 := by
        linear_combination
          eval (vec23 (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q))) W_B * eval (vec23 (faceW2 (starEtaC 2 e' t') ic) y₀) W_B * hj1 -
          eval (vec23 (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q))) W_B * eval (vec23 (faceW2 (starEtaC 2 e' t') j) y₀) W_B * hi1 +
          eval (vec23 (faceW2 (starEtaC 2 e' t') ic) y₀) W_B * eval (vec23 (faceW2 (starEtaC 2 e' t') j) y₀) W_B * hcr
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hBi hBj)
    let η := starEtaC ic e t
    have hη_eq : η = starEtaC 2 (faceW2 η 2) (fun q ↦ η (stVertC 2 q)) := by
      funext w; unfold starEtaC
      cases hidx : starIdxC 2 w with
      | none =>
        have hnw3 : Cube.weight w ≠ 3 := by
          by_contra h3
          have hex : ∃ x, starIdxC 2 w = some x :=
            (show ∀ w' : Vertex 5, Cube.weight w' = 3 → ∃ x, starIdxC 2 w' = some x by decide) w h3
          obtain ⟨x, hx⟩ := hex; rw [hidx] at hx; cases hx
        exact starEtaC_w3 ic e t w hnw3
      | some x => cases x with
        | inl k =>
          have hwk : w = nsVertC 2 k :=
            (show ∀ w' : Vertex 5, ∀ k' : Fin 6, starIdxC 2 w' = some (Sum.inl k') → w' = nsVertC 2 k' by decide) w k hidx
          rw [hwk]; rfl
        | inr q =>
          have hwq : w = stVertC 2 q :=
            (show ∀ w' : Vertex 5, ∀ q' : Fin 4, starIdxC 2 w' = some (Sum.inr q') → w' = stVertC 2 q' by decide) w q hidx
          rw [hwq]
    have hev := congrArg (eval (Fin.append (faceW2 η 2) (fun q ↦ η (stVertC 2 q)))) hP10_zero
    rw [map_zero, hP10_eval, ← hη_eq] at hev
    exact sub_eq_zero.mp hev
  -- Now kill dependence of `r / b` on `{3, 4, 5}` (via `ic = 2, j = 0`), `{1, 2, 5}` (via `ic = 0, j = 2`),
  -- and `{0, 1, 3}` (via `ic = 0, j = 4`) — union = ALL 6 coordinates!
  have hindep_coord (k : Fin 6) : ∀ e : Fin 6 → K, ∀ v : K,
      eval e b * eval (update e k v) r = eval (update e k v) b * eval e r := by
    -- Pick `(ic, j)` such that `e k` does NOT appear in `faceW2 (starEtaC ic e t) j`!
    have hex_ij : ∃ (ic j : Fin 5), (ic = 0 ∨ ic = 2 ∨ ic = 4) ∧ (j = 0 ∨ j = 2 ∨ j = 4) ∧
        ∀ m : Fin 6, starIdxC ic (Fin.insertNth j true (w2Vert4 m)) ≠ some (Sum.inl k) := by
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
        (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, 4, Or.inl rfl, Or.inr (Or.inr rfl), by decide⟩
      · exact ⟨0, 4, Or.inl rfl, Or.inr (Or.inr rfl), by decide⟩
      · exact ⟨0, 2, Or.inl rfl, Or.inr (Or.inl rfl), by decide⟩
      · exact ⟨2, 0, Or.inr (Or.inl rfl), Or.inl rfl, by decide⟩
      · exact ⟨2, 0, Or.inr (Or.inl rfl), Or.inl rfl, by decide⟩
      · exact ⟨2, 0, Or.inr (Or.inl rfl), Or.inl rfl, by decide⟩
    obtain ⟨ic, j, hic, hj, hmiss⟩ := hex_ij
    -- Also show `faceW2 (starEtaC ic e t) j` is surjective onto `K⁶`? We just need `∃ t, eval (faceW2 (starEtaC ic e t) j) b ≠ 0`
    -- for generic `e`, which is `eval (faceW2 (starEtaC ic e t) j) b` as a nonzero poly in `(e, t)`!
    -- Even better: work in `MvPolynomial (Fin 7) K` (`(e, v)`), or simply pick `(e, v)` on the open set where `∃ t, b(faceW2 (starEtaC ic e t) j) ≠ 0`!
    let bjPoly : MvPolynomial (Fin 10) K :=
      eval₂ C (fun m ↦ match starIdxC ic (Fin.insertNth j true (w2Vert4 m)) with
        | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => 0) b
    have hbj_eval (e' : Fin 6 → K) (t' : Fin 4 → K) :
        eval (Fin.append e' t') bjPoly = eval (faceW2 (starEtaC ic e' t') j) b := by
      dsimp only [bjPoly]; rw [eval_eval₂_C_kw]
      congr 2; funext m; unfold faceW2 starEtaC
      cases starIdxC ic (Fin.insertNth j true (w2Vert4 m)) with
      | none => simp
      | some x => cases x with
        | inl a => simp [Fin.append_left]
        | inr a => simp [Fin.append_right]
    have hbj_ne : bjPoly ≠ 0 := by
      intro h0
      obtain ⟨e', he'⟩ := CubeType.exists_eval_ne_zero_iff.mpr hb_ne
      let η := starEtaC j e' 0
      have hη_eq : η = starEtaC ic (faceW2 η ic) (fun q ↦ η (stVertC ic q)) := by
        funext w; unfold starEtaC
        cases hidx : starIdxC ic w with
        | none =>
          have hnw3 : Cube.weight w ≠ 3 := by
            by_contra h3
            have hex : ∃ x, starIdxC ic w = some x :=
              (show ∀ ic' : Fin 5, ∀ w' : Vertex 5, Cube.weight w' = 3 → ∃ x, starIdxC ic' w' = some x by decide) ic w h3
            obtain ⟨x, hx⟩ := hex; rw [hidx] at hx; cases hx
          exact starEtaC_w3 j e' 0 w hnw3
        | some x => cases x with
          | inl a =>
            have hwa : w = nsVertC ic a :=
              (show ∀ ic' : Fin 5, ∀ w' : Vertex 5, ∀ a' : Fin 6, starIdxC ic' w' = some (Sum.inl a') → w' = nsVertC ic' a' by decide) ic w a hidx
            rw [hwa]; rfl
          | inr q =>
            have hwq : w = stVertC ic q :=
              (show ∀ ic' : Fin 5, ∀ w' : Vertex 5, ∀ q' : Fin 4, starIdxC ic' w' = some (Sum.inr q') → w' = stVertC ic' q' by decide) ic w q hidx
            rw [hwq]
      have hev := congrArg (eval (Fin.append (faceW2 η ic) (fun q ↦ η (stVertC ic q)))) h0
      rw [map_zero, hbj_eval, ← hη_eq, faceW2_starEtaC_self] at hev
      exact he' hev
    -- Work in `Fin 11` = `(e : Fin 6, t : Fin 4, v : K)` so `bjPoly` lifted to `Fin 11` is nonzero!
    let P11 : MvPolynomial (Fin 11) K :=
      eval₂ C (fun a : Fin 6 ↦ X a.castSucc.castSucc.castSucc.castSucc.castSucc) b *
      eval₂ C (fun a : Fin 6 ↦ if a = k then X 10 else X a.castSucc.castSucc.castSucc.castSucc.castSucc) r -
      eval₂ C (fun a : Fin 6 ↦ if a = k then X 10 else X a.castSucc.castSucc.castSucc.castSucc.castSucc) b *
      eval₂ C (fun a : Fin 6 ↦ X a.castSucc.castSucc.castSucc.castSucc.castSucc) r
    have hP11_eval (e : Fin 6 → K) (t : Fin 4 → K) (v : K) :
        eval (Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v) P11 =
          eval e b * eval (update e k v) r - eval (update e k v) b * eval e r := by
      dsimp only [P11]; simp only [map_sub, map_mul, eval_eval₂_C_kw]
      have h1 : (fun a : Fin 6 ↦ eval (Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v)
          (X a.castSucc.castSucc.castSucc.castSucc.castSucc : MvPolynomial (Fin 11) K)) = e := by
        funext a; rw [eval_X]
        change Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v (Fin.castSucc (Fin.castAdd 4 a)) = e a
        rw [Fin.snoc_castSucc, Fin.append_left]
      have h2 : (fun a : Fin 6 ↦ eval (Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v)
          (if a = k then (X 10 : MvPolynomial (Fin 11) K) else X a.castSucc.castSucc.castSucc.castSucc.castSucc)) = update e k v := by
        funext a; by_cases ha : a = k
        · subst ha; rw [ite_eq_left rfl, update_self, eval_X]
          change Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v (Fin.last 10) = v
          rw [Fin.snoc_last]
        · rw [ite_eq_right ha, update_of_ne ha, eval_X]
          change Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v (Fin.castSucc (Fin.castAdd 4 a)) = e a
          rw [Fin.snoc_castSucc, Fin.append_left]
      rw [h1, h2]
    have hP11_zero : P11 = 0 := by
      have hbj11_ne : rename (Fin.castSucc : Fin 10 → Fin 11) bjPoly ≠ 0 :=
        fun h0 ↦ hbj_ne (MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective 10) (h0.trans (map_zero _).symm))
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hbj11_ne fun u hu ↦ ?_
      let e : Fin 6 → K := fun a ↦ u (Fin.castSucc (Fin.castAdd 4 a))
      let t : Fin 4 → K := fun q ↦ u (Fin.castSucc (Fin.natAdd 6 q))
      let v : K := u 10
      have hu_eq : u = Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v := by
        funext i; refine Fin.lastCases ?_ (fun j' ↦ ?_) i
        · simp [v, Fin.snoc_last]; rfl
        · rw [Fin.snoc_castSucc]; refine Fin.addCases (m := 6) (n := 4) (fun a ↦ ?_) (fun q ↦ ?_) j'
          · simp [e, Fin.append_left]
          · simp [t, Fin.append_right]
      rw [hu_eq] at hu ⊢
      rw [eval_rename] at hu
      have hcomp : Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v ∘ Fin.castSucc = Fin.append e t := by
        funext i; simp [Fin.snoc_castSucc]
      rw [hcomp, hbj_eval] at hu
      rw [hP11_eval]
      have h1 := hbr_cross ic j hic hj e t
      have h2 := hbr_cross ic j hic hj (update e k v) t
      rw [faceW2_starEtaC_self] at h1 h2
      have hsame_j : faceW2 (starEtaC ic (update e k v) t) j = faceW2 (starEtaC ic e t) j := by
        funext m; unfold faceW2 starEtaC
        have hm := hmiss m
        cases hidx : starIdxC ic (Fin.insertNth j true (w2Vert4 m)) with
        | none => rfl
        | some x => cases x with
          | inl a =>
            have hak : a ≠ k := fun ha ↦ hm (by rw [hidx, ha])
            exact update_of_ne hak v e
          | inr q => rfl
      rw [hsame_j] at h2
      have hprod : eval (faceW2 (starEtaC ic e t) j) b *
          (eval e b * eval (update e k v) r - eval (update e k v) b * eval e r) = 0 := by
        linear_combination eval (update e k v) b * h1 - eval e b * h2
      exact (mul_eq_zero.mp hprod).resolve_left hu
    intro e v
    have hev := congrArg (eval (Fin.snoc (α := fun _ ↦ K) (Fin.append e (0 : Fin 4 → K)) v)) hP11_zero
    rw [hP11_eval, map_zero] at hev
    exact sub_eq_zero.mp hev
  -- Telescope all 6 coordinates from `e₀` to arbitrary `e`!
  set c : K := eval e₀ r / eval e₀ b
  have hb_e0 : eval e₀ b ≠ 0 := by rw [hev_b]; exact hy0_ne
  -- Show `r = C c * b`!
  have hr_eq : r = C c * b := by
    let step (m : ℕ) (e : Fin 6 → K) : Fin 6 → K := fun i ↦ if i.val < m then e i else e₀ i
    let hstep_poly (m : ℕ) : MvPolynomial (Fin 6) K :=
      eval₂ C (fun i : Fin 6 ↦ if i.val < m then X i else C (e₀ i)) b
    have hstep_eval (m : ℕ) (e : Fin 6 → K) : eval e (hstep_poly m) = eval (step m e) b := by
      dsimp only [hstep_poly]; rw [eval_eval₂_C_kw]
      congr 2; funext i; dsimp only [step]; split_ifs <;> simp
    have hstep_ne (m : ℕ) : hstep_poly m ≠ 0 := by
      intro h0
      have hev := congrArg (eval e₀) h0
      rw [map_zero, hstep_eval] at hev
      have hsame : step m e₀ = e₀ := by funext i; dsimp only [step]; split_ifs <;> rfl
      rw [hsame] at hev; exact hb_e0 hev
    let prodStep : MvPolynomial (Fin 6) K := ∏ m ∈ Finset.range 6, hstep_poly m
    have hprodStep_ne : prodStep ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ hstep_ne m
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprodStep_ne fun e he ↦ ?_)
    rw [map_prod] at he
    have hb_step (m : ℕ) (hm : m < 6) : eval (step m e) b ≠ 0 := by
      rw [← hstep_eval]
      exact Finset.prod_ne_zero_iff.mp he m (Finset.mem_range.mpr hm)
    have hrec (m : ℕ) (hm : m ≤ 6) : eval (step m e) r = c * eval (step m e) b := by
      induction m with
      | zero =>
        have h0 : step 0 e = e₀ := by funext i; simp [step]
        rw [h0]; dsimp only [c]; field_simp [hb_e0]
      | succ m ih =>
        have hm6 : m < 6 := Nat.lt_of_succ_le hm
        have hm_ih := ih (Nat.le_of_lt hm6)
        have hupd : step (m + 1) e = update (step m e) ⟨m, hm6⟩ (e ⟨m, hm6⟩) := by
          funext i; dsimp only [step]
          by_cases hi : i = ⟨m, hm6⟩
          · subst hi; simp
          · rw [update_of_ne hi]
            have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
            by_cases hlt : i.val < m
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hlt2 : ¬ i.val < m + 1 := by omega
              simp [hlt, hlt2]
        rw [hupd]
        have hc_eq := hindep_coord ⟨m, hm6⟩ (step m e) (e ⟨m, hm6⟩)
        rw [hm_ih] at hc_eq
        have hmul : eval (step m e) b * (eval (update (step m e) ⟨m, hm6⟩ (e ⟨m, hm6⟩)) r -
            c * eval (update (step m e) ⟨m, hm6⟩ (e ⟨m, hm6⟩)) b) = 0 := by
          linear_combination hc_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hb_step m hm6))
    have h6 := hrec 6 le_rfl
    have hs6 : step 6 e = e := by funext i; simp [step, i.isLt]
    rw [hs6] at h6
    simp only [map_sub, map_mul, eval_C]; linear_combination h6
  -- Lift `r = C c * b` to `W_R = C c * W_B` via `hindep_y`!
  have hWR_eq : W_R = C c * W_B := by
    let bV : MvPolynomial (Vertex 4) K :=
      eval₂ C (fun k : Fin 6 ↦ X (w2Vert4 k)) b
    have hbV_eval (x : Vertex 4 → K) : eval x bV = eval (fun k ↦ x (w2Vert4 k)) b := by
      dsimp only [bV]; rw [eval_eval₂_C_kw]; congr 2; funext k; simp
    have hbV_ne : bV ≠ 0 := by
      intro h0
      have hev := congrArg (eval (vec23 e₀ y₀)) h0
      rw [map_zero, hbV_eval] at hev
      have harg : (fun k : Fin 6 ↦ vec23 e₀ y₀ (w2Vert4 k)) = e₀ := by
        funext k; unfold vec23; rw [ite_eq_left (wt_w2Vert4_kw k), w2Idx4_w2Vert4_kw]
      rw [harg] at hev; exact hb_e0 hev
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hbV_ne fun x hx ↦ ?_)
    rw [hbV_eval] at hx
    let ex : Fin 6 → K := fun k ↦ x (w2Vert4 k)
    let yx : Fin 4 → K := fun q ↦ x (lagW3 q)
    have hsame (F : MvPolynomial (Vertex 4) K)
        (hF : ∀ d ∈ F.support, ∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) :
        eval x F = eval (vec23 ex yx) F := by
      rw [F.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      dsimp only; congr 1; unfold vec23
      rcases hF d hd v hv with h2 | h3
      · rw [ite_eq_left h2]; dsimp only [ex]; rw [w2Vert4_w2Idx4_kw v h2]
      · rw [ite_eq_right (by omega : Cube.weight v ≠ 2), ite_eq_left h3]; dsimp only [yx]; rw [lagW3_lagW3Idx_kw v h3]
    rw [map_sub, map_mul, eval_C, hsame W_R (fun d hd ↦ (hWR_supp d hd).1),
      hsame W_B (fun d hd ↦ (hWB_supp d hd).1)]
    have hy := hindep_y ex y₀ yx
    have hr_ex : eval (vec23 ex y₀) W_R = c * eval (vec23 ex y₀) W_B := by
      rw [← hev_r, ← hev_b, hr_eq, map_mul, eval_C]
    rw [hr_ex] at hy
    have hmul : eval (vec23 ex y₀) W_B * (eval (vec23 ex yx) W_R - c * eval (vec23 ex yx) W_B) = 0 := by
      linear_combination hy
    rw [← hev_b] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hx
  constructor
  · intro hne
    by_cases hc0 : c = 0
    · rw [hWR_eq, hc0, map_zero, zero_mul]
    · exfalso
      obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hWB_ne
      have hdR : d ∈ W_R.support := by
        rw [hWR_eq, mem_support_iff, coeff_C_mul]
        exact mul_ne_zero hc0 (mem_support_iff.mp hd)
      exact hne ((hWR_supp d hdR).2.symm.trans (hWB_supp d hd).2)
  · intro _; exact ⟨c, hWR_eq⟩

/-! ### 4. Center-Face Bridge: Extracting `D_q|_{nullPlane q} = 0` & Killing `β` -/

/-- Along `starEtaC ic e t` (`ic ∈ {0, 2, 4}`), if `W_B` evaluated on `U_{ic.succAbove q}` does
not vanish identically on `nullPlane c₁ c₂ q`, then `∂_{t_q} h * g = h * ∂_{t_q} g` holds on
`nullPlane c₁ c₂ q` for `h(t) = W_B(e, ζ^{(ic)})` and `g(t) = W_R(e, ζ^{(ic)})`! -/
private theorem nullPlane_wronskian_of_cross [Infinite K]
    {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    (q : Fin 4)
    (hUj_ne : ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC ic e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r ↦ ζ ((ic.succAbove q).succAbove r))) W_B ≠ 0) :
    ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
      let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
      eval (vec23 e z) (pderiv (lagW3 q) W_B) * eval (vec23 e z) W_R =
        eval (vec23 e z) W_B * eval (vec23 e z) (pderiv (lagW3 q) W_R) := by
  set j := ic.succAbove q
  have hUj_indep (e : Fin 6 → K) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t) (u : K) :
      faceW2 (starEtaC ic e (update t q u)) j = faceW2 (starEtaC ic e t) j ∧
      (fun r : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (update t q u) (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s) =
      (fun r : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s) := by
    constructor
    · funext k; unfold faceW2 starEtaC
      have hne : starIdxC ic (Fin.insertNth j true (w2Vert4 k)) ≠ some (Sum.inr q) := by
        have h : ∀ ic' : Fin 5, ∀ q' : Fin 4, ∀ k' : Fin 6,
            starIdxC ic' (Fin.insertNth (ic'.succAbove q') true (w2Vert4 k')) ≠ some (Sum.inr q') := by decide
        exact h ic q k
      cases hidx : starIdxC ic (Fin.insertNth j true (w2Vert4 k)) with
      | none => rfl
      | some x => cases x with
        | inl a => rfl
        | inr q' =>
          have hqq : q' ≠ q := fun h ↦ hne (by rw [hidx, h])
          exact update_of_ne hqq u t
    · funext r
      by_cases hr : j.succAbove r = ic
      · rw [hr, (star_face_Z_evalC hic c₁ c₂ e (update t q u)).1,
          (star_face_Z_evalC hic c₁ c₂ e t).1, topBForm_update_eq_of_nullPlane c₁ c₂ q t u ht]
      · obtain ⟨q', hq'⟩ : ∃ q' : Fin 4, j.succAbove r = ic.succAbove q' ∧ q' ≠ q := by
          have hex : ∀ ic' : Fin 5, ∀ q₀ r₀ : Fin 4, (ic'.succAbove q₀).succAbove r₀ ≠ ic' →
              ∃ q' : Fin 4, (ic'.succAbove q₀).succAbove r₀ = ic'.succAbove q' ∧ q' ≠ q₀ := by decide
          exact hex ic q r hr
        rw [hq'.1, (star_face_Z_evalC hic c₁ c₂ e (update t q u)).2 q',
          (star_face_Z_evalC hic c₁ c₂ e t).2 q', update_of_ne hq'.2]
  have hpt (e : Fin 6 → K) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t)
      (hL_ne : eval e (starLPolyC ic c₁ c₂ q) ≠ 0)
      (hBj : eval (vec23 (faceW2 (starEtaC ic e t) j)
        (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s)) W_B ≠ 0) :
      let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
      eval (vec23 e z) (pderiv (lagW3 q) W_B) * eval (vec23 e z) W_R =
        eval (vec23 e z) W_B * eval (vec23 e z) (pderiv (lagW3 q) W_R) := by
    set uJ := vec23 (faceW2 (starEtaC ic e t) j)
      (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s)
    set z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
    have hcr_u (u : K) :
        eval (update (vec23 e z) (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * u + eval e (starCPolyC ic c₁ c₂ q)) / s)) W_B *
          eval uJ W_R =
        eval uJ W_B *
          eval (update (vec23 e z) (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * u + eval e (starCPolyC ic c₁ c₂ q)) / s)) W_R := by
      have hc0 := hcross (starEtaC ic e (update t q u)) (starEtaC_w3 ic e (update t q u)) ic j
      dsimp only at hc0
      rw [faceW2_starEtaC_self, (hUj_indep e t ht u).1, (hUj_indep e t ht u).2] at hc0
      have hvec : vec23 e (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (update t q u)
          (miss2Vert (ic.succAbove r) ((ic.succAbove r).succAbove a))) / s) =
          update (vec23 e z) (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * u + eval e (starCPolyC ic c₁ c₂ q)) / s) := by
        funext v; unfold vec23
        by_cases hv : v = lagW3 q
        · subst hv; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw q),
            lagW3Idx_lagW3_kw]; dsimp only; rw [(star_face_Z_evalC hic c₁ c₂ e (update t q u)).2 q, update_self]
        · rw [update_of_ne hv]
          by_cases h2 : Cube.weight v = 2
          · simp [h2]
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3, ite_eq_left h3]; dsimp only; rw [(star_face_Z_evalC hic c₁ c₂ e (update t q u)).2]
              have hne : lagW3Idx v ≠ q := fun h ↦ hv (by rw [← lagW3_lagW3Idx_kw v h3, h])
              rw [update_of_ne hne]
            · simp [h3]
      rw [hvec] at hc0; exact hc0
    have h0 := hcr_u 0
    have h1 := hcr_u 1
    rw [eval_update_linear_kw (hWB_ma (lagW3 q)), eval_update_linear_kw (hWR_ma (lagW3 q))] at h0 h1
    set z0 := eval e (starCPolyC ic c₁ c₂ q) / s
    set z1 := (eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s
    have hdiff_ne : z1 - z0 ≠ 0 := by
      dsimp only [z1, z0]
      rw [show (eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s -
          eval e (starCPolyC ic c₁ c₂ q) / s = eval e (starLPolyC ic c₁ c₂ q) / s by ring]
      exact div_ne_zero hL_ne hs
    have hlin : (z1 - z0) * (eval (vec23 e z) (pderiv (lagW3 q) W_B) * eval uJ W_R -
        eval uJ W_B * eval (vec23 e z) (pderiv (lagW3 q) W_R)) = 0 := by
      linear_combination h1 - h0
    have hpd_eq : eval (vec23 e z) (pderiv (lagW3 q) W_B) * eval uJ W_R =
        eval uJ W_B * eval (vec23 e z) (pderiv (lagW3 q) W_R) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hdiff_ne)
    have hcr_t := hcr_u (t q)
    have hzt : update (vec23 e z) (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * t q + eval e (starCPolyC ic c₁ c₂ q)) / s) = vec23 e z := by
      funext v; by_cases hv : v = lagW3 q
      · subst hv; rw [update_self]; unfold vec23
        rw [ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw q), lagW3Idx_lagW3_kw]
      · rw [update_of_ne hv]
    rw [hzt] at hcr_t
    have hmul : eval uJ W_B * (eval (vec23 e z) (pderiv (lagW3 q) W_B) * eval (vec23 e z) W_R -
        eval (vec23 e z) W_B * eval (vec23 e z) (pderiv (lagW3 q) W_R)) = 0 := by
      linear_combination eval (vec23 e z) W_B * hpd_eq - eval (vec23 e z) (pderiv (lagW3 q) W_B) * hcr_t
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hBj)
  -- Linearly parametrize `nullPlane c₁ c₂ q` via `Fin 3 → K`:
  have hparam : ∃ (φ : (Fin 3 → K) → (Fin 4 → K)) (φP : Fin 4 → MvPolynomial (Fin 9) K),
      (∀ (e : Fin 6 → K) (u : Fin 3 → K) (r : Fin 4), eval (Fin.append e u) (φP r) = φ u r) ∧
      (∀ u : Fin 3 → K, nullPlane c₁ c₂ q (φ u)) ∧
      (∀ t : Fin 4 → K, nullPlane c₁ c₂ q t → ∃ u : Fin 3 → K, φ u = t) := by
    -- Coefficients of `t 0, t 1, t 2, t 3` in `nullPlane c₁ c₂ q`:
    let a : Fin 4 → K := match q with
      | 0 => ![0, c₁, c₂, -(c₁ + c₂)]
      | 1 => ![c₁, 0, -(c₁ + c₂), c₂]
      | 2 => ![c₂, -(c₁ + c₂), 0, c₁]
      | 3 => ![-(c₁ + c₂), c₂, c₁, 0]
    have ha_iff (t : Fin 4 → K) : nullPlane c₁ c₂ q t ↔ ∑ r : Fin 4, a r * t r = 0 := by
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
        (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
      rcases hq with rfl | rfl | rfl | rfl <;>
        (simp only [nullPlane, a, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Matrix.cons_val_succ, zero_mul, zero_add, add_zero];
         try (constructor <;> (intro h; linear_combination h)))
    have hex_r0 : ∃ r₀ : Fin 4, a r₀ ≠ 0 := by
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
        (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
      rcases hq with rfl | rfl | rfl | rfl
      · rcases hc with h1 | h2
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      · rcases hc with h1 | h2
        · exact ⟨0, h1⟩
        · exact ⟨3, h2⟩
      · rcases hc with h1 | h2
        · exact ⟨3, h1⟩
        · exact ⟨0, h2⟩
      · rcases hc with h1 | h2
        · exact ⟨2, h1⟩
        · exact ⟨1, h2⟩
    obtain ⟨r₀, hr0⟩ := hex_r0
    let back (r : Fin 4) : Fin 3 :=
      if r = r₀.succAbove 0 then 0 else if r = r₀.succAbove 1 then 1 else 2
    have hback (k : Fin 3) : back (r₀.succAbove k) = k :=
      (show ∀ r₀' : Fin 4, ∀ k' : Fin 3,
        (if r₀'.succAbove k' = r₀'.succAbove 0 then (0 : Fin 3) else if r₀'.succAbove k' = r₀'.succAbove 1 then 1 else 2) = k' by decide) r₀ k
    have hback_inv (r : Fin 4) (hr : r ≠ r₀) : r₀.succAbove (back r) = r :=
      (show ∀ r₀' r' : Fin 4, r' ≠ r₀' →
        r₀'.succAbove (if r' = r₀'.succAbove 0 then (0 : Fin 3) else if r' = r₀'.succAbove 1 then 1 else 2) = r' by decide) r₀ r hr
    let φ' : (Fin 3 → K) → (Fin 4 → K) := fun u r ↦
      if r = r₀ then -(∑ k : Fin 3, a (r₀.succAbove k) * u k) / a r₀
      else u (back r)
    let φP' : Fin 4 → MvPolynomial (Fin 9) K := fun r ↦
      if r = r₀ then C (-(a r₀)⁻¹) * (∑ k : Fin 3, C (a (r₀.succAbove k)) * X (Fin.natAdd 6 k))
      else X (Fin.natAdd 6 (back r))
    refine ⟨φ', φP', ?_, ?_, ?_⟩
    · intro e u r; dsimp only [φ', φP']
      split_ifs with h
      · simp only [map_mul, map_sum, eval_C, eval_X, Fin.append_right]; ring
      · simp [Fin.append_right]
    · intro u; rw [ha_iff, Fin.sum_univ_succAbove _ r₀]
      have hrest : (∑ k : Fin 3, a (r₀.succAbove k) * φ' u (r₀.succAbove k)) =
          ∑ k : Fin 3, a (r₀.succAbove k) * u k :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [φ']; rw [ite_eq_right (Fin.succAbove_ne r₀ k), hback]
      rw [hrest]; dsimp only [φ']; rw [ite_eq_left rfl]; field_simp [hr0]; ring
    · intro t ht; rw [ha_iff, Fin.sum_univ_succAbove _ r₀] at ht
      refine ⟨fun k ↦ t (r₀.succAbove k), funext fun r ↦ ?_⟩
      dsimp only [φ']
      by_cases h : r = r₀
      · subst h; rw [ite_eq_left rfl]; field_simp [hr0]; linear_combination -ht
      · rw [ite_eq_right h, hback_inv r h]
  obtain ⟨φ, φP, hφ_eval, hφ_null, hφ_surj⟩ := hparam
  -- Build polynomials in `MvPolynomial (Fin 9) K` for `L_q(e)`, `W_B(U_j)`, and `D_q(U_{ic})`!
  let Lq9 : MvPolynomial (Fin 9) K := rename (Fin.castAdd 3) (starLPolyC ic c₁ c₂ q)
  have hLq9_ne : Lq9 ≠ 0 :=
    fun h0 ↦ starLPolyC_ne_zero hic hc q (MvPolynomial.rename_injective (Fin.castAdd 3)
      (Fin.castAdd_injective 6 3) (h0.trans (map_zero _).symm))
  let subStar (w : Vertex 5) : MvPolynomial (Fin 9) K :=
    match starIdxC ic w with
    | some (Sum.inl k) => X (Fin.castAdd 3 k)
    | some (Sum.inr r) => φP r
    | none => 0
  have hev_subStar (e : Fin 6 → K) (u : Fin 3 → K) (w : Vertex 5) :
      eval (Fin.append e u) (subStar w) = starEtaC ic e (φ u) w := by
    dsimp only [subStar]; unfold starEtaC
    cases starIdxC ic w with
    | none => simp
    | some x => cases x with
      | inl k => simp [Fin.append_left]
      | inr r => exact hφ_eval e u r
  let liftFace (m : Fin 5) (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 9) K :=
    eval₂ C (fun v ↦
      if Cube.weight v = 2 then subStar (Fin.insertNth m true v)
      else if Cube.weight v = 3 then
        let l := m.succAbove (lagW3Idx v)
        let yl : Fin 4 → MvPolynomial (Fin 9) K := fun a ↦ subStar (miss2Vert l (l.succAbove a))
        C (-s⁻¹) * (C c₁ * (yl 0 * yl 1 + yl 2 * yl 3) + C c₂ * (yl 0 * yl 2 + yl 1 * yl 3) -
          C (c₁ + c₂) * (yl 0 * yl 3 + yl 1 * yl 2))
      else 0) F
  have hev_liftFace (m : Fin 5) (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) (u : Fin 3 → K) :
      eval (Fin.append e u) (liftFace m F) =
        eval (vec23 (faceW2 (starEtaC ic e (φ u)) m)
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (φ u) (miss2Vert (m.succAbove r) ((m.succAbove r).succAbove a))) / s)) F := by
    dsimp only [liftFace]; rw [eval_eval₂_C_kw]
    congr 2; funext v; unfold vec23
    by_cases h2 : Cube.weight v = 2
    · rw [ite_eq_left h2, ite_eq_left h2, hev_subStar]; unfold faceW2; rw [w2Vert4_w2Idx4_kw v h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3, ite_eq_left h3]
        simp only [map_mul, map_sub, map_add, eval_C, hev_subStar]
        unfold topBForm; field_simp [hs]; ring
      · rw [ite_eq_right h3, ite_eq_right h3, map_zero]
  have hBj9_ne : liftFace j W_B ≠ 0 := by
    intro h0
    obtain ⟨e₀, t₀, ht0_null, hne⟩ := hUj_ne
    obtain ⟨u₀, hu₀⟩ := hφ_surj t₀ ht0_null
    have hev := congrArg (eval (Fin.append e₀ u₀)) h0
    rw [map_zero, hev_liftFace, hu₀] at hev
    exact hne hev
  let D9 : MvPolynomial (Fin 9) K :=
    liftFace ic (pderiv (lagW3 q) W_B) * liftFace ic W_R -
    liftFace ic W_B * liftFace ic (pderiv (lagW3 q) W_R)
  have hD9_zero : D9 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hLq9_ne hBj9_ne) fun w hw ↦ ?_
    let e : Fin 6 → K := fun k ↦ w (Fin.castAdd 3 k)
    let u : Fin 3 → K := fun k ↦ w (Fin.natAdd 6 k)
    have hw_eq : w = Fin.append e u := by
      funext i; refine Fin.addCases (m := 6) (n := 3) (fun k ↦ ?_) (fun k ↦ ?_) i
      · simp [e, Fin.append_left]
      · simp [u, Fin.append_right]
    rw [hw_eq] at hw ⊢
    rw [map_mul] at hw
    have hL : eval e (starLPolyC ic c₁ c₂ q) ≠ 0 := by
      have h1 := left_ne_zero_of_mul hw
      dsimp only [Lq9] at h1; rw [eval_rename] at h1
      have hc' : Fin.append e u ∘ Fin.castAdd 3 = e := by funext k; simp [Fin.append_left]
      rwa [hc'] at h1
    have hB := right_ne_zero_of_mul hw
    rw [hev_liftFace] at hB
    dsimp only [D9]; simp only [map_sub, map_mul, hev_liftFace, faceW2_starEtaC_self]
    have hzz : (fun r : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (φ u)
        (miss2Vert (ic.succAbove r) ((ic.succAbove r).succAbove a))) / s) =
        (fun r : Fin 4 ↦ (eval e (starLPolyC ic c₁ c₂ r) * φ u r + eval e (starCPolyC ic c₁ c₂ r)) / s) := by
      funext r; rw [(star_face_Z_evalC hic c₁ c₂ e (φ u)).2 r]
    rw [hzz]
    exact sub_eq_zero.mpr (hpt e (φ u) (hφ_null u) hL hB)
  intro e t ht
  obtain ⟨u, hu⟩ := hφ_surj t ht
  have hev := congrArg (eval (Fin.append e u)) hD9_zero
  rw [map_zero] at hev; dsimp only [D9] at hev
  simp only [map_sub, map_mul, hev_liftFace, faceW2_starEtaC_self, hu] at hev
  have hzz : (fun r : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
      (miss2Vert (ic.succAbove r) ((ic.succAbove r).succAbove a))) / s) =
      (fun r : Fin 4 ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s) := by
    funext r; rw [(star_face_Z_evalC hic c₁ c₂ e t).2 r]
  rw [hzz] at hev
  exact sub_eq_zero.mp hev

/-- Basic degree-2 vs degree-≤ 1 kill: if `P * F = Q * G` in `MvPolynomial (Fin 6) K` with
`P.degreeOf k = 2`, `Q.degreeOf k = 0`, `G.degreeOf k ≤ 1`, then `F = 0`! -/
private theorem eq_zero_of_deg2_mul_eq_deg0_mul_le1
    {P Q F G : MvPolynomial (Fin 6) K} {k : Fin 6}
    (heq : P * F = Q * G)
    (hP : P.degreeOf k = 2) (hQ : Q.degreeOf k = 0) (hG : G.degreeOf k ≤ 1) :
    F = 0 := by
  by_contra hF_ne
  -- Convert `P * F = Q * G` to univariate polynomials over `MvPolynomial (Fin 6) K` via `finSuccEquiv`?
  -- Even simpler: map `k ↦ Polynomial.X`, `i ≠ k ↦ Polynomial.C (X i)` into `Polynomial (MvPolynomial (Fin 6) K)`!
  -- Wait: `MvPolynomial (Fin 6) K` is an `IsDomain`, so `natDegree_mul` works directly!
  let toUni : MvPolynomial (Fin 6) K →+* Polynomial (MvPolynomial (Fin 6) K) :=
    eval₂Hom (Polynomial.C.comp C) (fun i ↦ if i = k then Polynomial.X else Polynomial.C (X i))
  have hdeg_toUni (H : MvPolynomial (Fin 6) K) :
      (toUni H).natDegree = H.degreeOf k ∧ (toUni H = 0 ↔ H = 0) := by
    -- Compute `(toUni H).coeff n` directly:
    have hcoeff (n : ℕ) : (toUni H).coeff n =
        ∑ s ∈ H.support.filter (fun s ↦ s k = n),
          monomial (Finsupp.update s k 0) (H.coeff s) := by
      conv_lhs => rw [H.as_sum, map_sum, Polynomial.finsetSum_coeff]
      rw [← Finset.sum_filter_add_sum_filter_not H.support (fun s ↦ s k = n)]
      have hterm (s : Fin 6 →₀ ℕ) :
          (toUni (monomial s (H.coeff s))).coeff n =
            if s k = n then monomial (Finsupp.update s k 0) (H.coeff s) else 0 := by
        dsimp only [toUni]
        rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
        have hprod : (∏ i ∈ s.support, (if i = k then Polynomial.X else Polynomial.C (X i : MvPolynomial (Fin 6) K)) ^ s i) =
            Polynomial.C (∏ i ∈ s.support.erase k, (X i : MvPolynomial (Fin 6) K) ^ s i) * Polynomial.X ^ s k := by
          by_cases hk : k ∈ s.support
          · rw [← Finset.mul_prod_erase s.support _ hk, ite_eq_left rfl, mul_comm]
            congr 1; rw [map_prod]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [ite_eq_right (Finset.ne_of_mem_erase hi), map_pow]
          · have hsk : s k = 0 := Finsupp.notMem_support_iff.mp hk
            rw [hsk, pow_zero, mul_one, Finset.erase_eq_of_notMem hk, map_prod]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
            rw [ite_eq_right hik, map_pow]
        rw [hprod, ← mul_assoc, RingHom.comp_apply, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases heq' : s k = n
        · rw [if_pos heq'.symm, if_pos heq', monomial_eq, Finsupp.prod]; congr 1
          have hsup : (Finsupp.update s k 0).support = s.support.erase k := by
            ext i; simp only [Finsupp.mem_support_iff, Finset.mem_erase]
            by_cases hi : i = k
            · subst hi; simp
            · simp [hi, Finsupp.update_apply]
          rw [hsup]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Finsupp.update_apply, ite_eq_right (Finset.ne_of_mem_erase hi)]
        · rw [if_neg (Ne.symm heq'), if_neg heq']
      simp_rw [hterm]
      rw [Finset.sum_congr rfl (fun s hs ↦ if_pos (Finset.mem_filter.mp hs).2),
        Finset.sum_eq_zero (fun s hs ↦ if_neg (Finset.mem_filter.mp hs).2), add_zero]
    have hcoeff_ne (n : ℕ) : (toUni H).coeff n ≠ 0 ↔ ∃ s ∈ H.support, s k = n := by
      rw [hcoeff]
      constructor
      · intro hne
        by_contra hall; push Not at hall
        apply hne; refine Finset.sum_eq_zero fun s hs ↦ ?_
        exact absurd (Finset.mem_filter.mp hs).2 (hall s (Finset.mem_filter.mp hs).1)
      · rintro ⟨s₀, hs₀, hsk⟩ h0
        have hc0 := congrArg (fun f : MvPolynomial (Fin 6) K ↦ f.coeff (Finsupp.update s₀ k 0)) h0
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum] at hc0
        rw [Finset.sum_eq_single s₀] at hc0
        · rw [coeff_monomial, if_pos rfl] at hc0
          exact mem_support_iff.mp hs₀ hc0
        · intro s hs hne
          rw [coeff_monomial, if_neg]
          intro heq'; apply hne
          ext i; by_cases hi : i = k
          · subst hi; rw [(Finset.mem_filter.mp hs).2, hsk]
          · have h1 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f i) heq'
            simpa [Finsupp.update_apply, hi] using h1
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hs₀, hsk⟩) h
    have hzero : toUni H = 0 ↔ H = 0 := by
      constructor
      · intro h0; by_contra hH
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hH
        have := (hcoeff_ne (s k)).mpr ⟨s, hs, rfl⟩
        rw [h0, Polynomial.coeff_zero] at this; exact this rfl
      · intro h0; rw [h0, map_zero]
    refine ⟨?_, hzero⟩
    by_cases hH : H = 0
    · subst hH; simp [degreeOf_zero]
    · have htH : toUni H ≠ 0 := fun h ↦ hH (hzero.mp h)
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
        by_contra hne
        obtain ⟨s, hs, hsk⟩ := (hcoeff_ne n).mp hne
        have := monomial_le_degreeOf k hs; omega
      · rw [degreeOf_eq_sup]
        refine Finset.sup_le fun s hs ↦ ?_
        exact Polynomial.le_natDegree_of_ne_zero ((hcoeff_ne (s k)).mpr ⟨s, hs, rfl⟩)
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, degreeOf_zero] at hP; omega
  have h1 := congrArg toUni heq
  rw [map_mul, map_mul] at h1
  have hdegL : (toUni P * toUni F).natDegree = (toUni P).natDegree + (toUni F).natDegree :=
    Polynomial.natDegree_mul (mt (hdeg_toUni P).2.mp hP_ne) (mt (hdeg_toUni F).2.mp hF_ne)
  have hdegR : (toUni Q * toUni G).natDegree ≤ (toUni Q).natDegree + (toUni G).natDegree :=
    Polynomial.natDegree_mul_le
  rw [h1] at hdegL
  rw [(hdeg_toUni P).1, hP] at hdegL
  rw [(hdeg_toUni Q).1, hQ] at hdegR
  have hG' := (hdeg_toUni G).1
  omega

/-- Compute `evalY0 (pderiv (lagW3 a) (pderiv (lagW3 b) F))` as a polynomial in `MvPolynomial (Fin 6) K`
(multiaffine when `F` is multiaffine!). -/
private def y2CoeffPoly (a b : Fin 4) (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 6) K :=
  eval₂ C (fun v ↦ if Cube.weight v = 2 then X (w2Idx4 v) else 0) (pderiv (lagW3 a) (pderiv (lagW3 b) F))

private theorem eval_y2CoeffPoly (a b : Fin 4) (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) :
    eval e (y2CoeffPoly a b F) = eval (vec23 e 0) (pderiv (lagW3 a) (pderiv (lagW3 b) F)) := by
  dsimp only [y2CoeffPoly]; rw [eval_eval₂_C_kw]
  congr 2; funext v; unfold vec23; split_ifs <;> simp

private theorem degreeOf_y2CoeffPoly_le_one (a b : Fin 4) {F : MvPolynomial (Vertex 4) K}
    (hF_ma : IsMultiAffine F) (k : Fin 6) :
    (y2CoeffPoly a b F).degreeOf k ≤ 1 := by
  set G := pderiv (lagW3 a) (pderiv (lagW3 b) F)
  have hG_ma : IsMultiAffine G := fun v ↦
    (pderiv_degreeOf_le_bt (lagW3 a) v _).trans ((pderiv_degreeOf_le_bt (lagW3 b) v _).trans (hF_ma v))
  dsimp only [y2CoeffPoly]
  change (eval₂ C (fun v ↦ if Cube.weight v = 2 then X (w2Idx4 v) else 0) G).degreeOf k ≤ 1
  conv_lhs => rw [G.as_sum, eval₂_sum]
  refine (degreeOf_sum_le k _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le k _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le k _ _).trans ?_
  have hterm : ∀ v ∈ s.support,
      ((if Cube.weight v = 2 then (X (w2Idx4 v) : MvPolynomial (Fin 6) K) else 0) ^ s v).degreeOf k ≤
      if v = w2Vert4 k then s v else 0 := fun v _ ↦ by
    refine (degreeOf_pow_le k _ _).trans ?_
    by_cases h2 : Cube.weight v = 2
    · rw [ite_eq_left h2, degreeOf_X]
      by_cases hvk : v = w2Vert4 k
      · subst hvk; rw [w2Idx4_w2Vert4_kw]; simp
      · have hne : w2Idx4 v ≠ k := fun h ↦ hvk (by rw [← h, w2Vert4_w2Idx4_kw v h2])
        simp [hvk, hne, Ne.symm hne]
    · rw [ite_eq_right h2, degreeOf_zero, mul_zero]; exact Nat.zero_le _
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hv
  · exact (monomial_le_degreeOf (w2Vert4 k) hs).trans (hG_ma (w2Vert4 k))
  · exact Nat.zero_le _

/-- Compute the mixed `t_a, t_b` second difference of `eval (vec23 e (ζ_ic e t)) F` for multiaffine `F`:
it equals `(L_a(e) * L_b(e) / s²) * eval (vec23 e (ζ_ic e t)) (∂_{y_a} ∂_{y_b} F)`! -/
private theorem mixed_diff_t_vec23 {F : MvPolynomial (Vertex 4) K} (hF_ma : IsMultiAffine F)
    (e : Fin 6 → K) (L C0 : Fin 4 → K) (s : K) (a b : Fin 4) (hab : a ≠ b) :
    let f (t : Fin 4 → K) : K := eval (vec23 e (fun r ↦ (L r * t r + C0 r) / s)) F
    f (update (update 0 a 1) b 1) - f (update 0 a 1) - f (update 0 b 1) + f 0 =
      (L a / s) * (L b / s) * eval (vec23 e (fun r ↦ C0 r / s)) (pderiv (lagW3 a) (pderiv (lagW3 b) F)) := by
  intro f
  have h1 (t : Fin 4 → K) :
      f (update t b 1) - f (update t b 0) =
        (L b / s) * eval (vec23 e (fun r ↦ (L r * t r + C0 r) / s)) (pderiv (lagW3 b) F) := by
    dsimp only [f]
    have hu (v : K) : vec23 e (fun r ↦ (L r * update t b v r + C0 r) / s) =
        update (vec23 e (fun r ↦ (L r * t r + C0 r) / s)) (lagW3 b) ((L b * v + C0 b) / s) := by
      funext w; unfold vec23
      by_cases hw : w = lagW3 b
      · subst hw; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw b),
          lagW3Idx_lagW3_kw]; dsimp only; rw [update_self]
      · rw [update_of_ne hw]
        by_cases h2 : Cube.weight w = 2
        · simp [h2]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : Cube.weight w = 3
          · rw [ite_eq_left h3, ite_eq_left h3]
            have hne : lagW3Idx w ≠ b := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3, h])
            dsimp only; rw [update_of_ne hne]
          · simp [h3]
    have hl1 := eval_update_linear_kw (hF_ma (lagW3 b)) (vec23 e (fun r ↦ (L r * t r + C0 r) / s)) ((L b * 1 + C0 b) / s)
    have hl0 := eval_update_linear_kw (hF_ma (lagW3 b)) (vec23 e (fun r ↦ (L r * t r + C0 r) / s)) ((L b * 0 + C0 b) / s)
    rw [hu 1, hu 0, hl1, hl0]
    ring
  have h2 : f (update (update (0 : Fin 4 → K) a 1) b 1) - f (update (0 : Fin 4 → K) a 1) =
      (L b / s) * eval (vec23 e (fun r ↦ (L r * update (0 : Fin 4 → K) a 1 r + C0 r) / s)) (pderiv (lagW3 b) F) := by
    have := h1 (update (0 : Fin 4 → K) a 1)
    have h0' : update (update (0 : Fin 4 → K) a 1) b 0 = update (0 : Fin 4 → K) a 1 := by
      funext r; by_cases hr : r = b
      · subst hr; simp [update_self, update_of_ne hab.symm]
      · rw [update_of_ne hr]
    rwa [h0'] at this
  have h3 : f (update (0 : Fin 4 → K) b 1) - f 0 =
      (L b / s) * eval (vec23 e (fun r ↦ C0 r / s)) (pderiv (lagW3 b) F) := by
    have := h1 0
    have h0' : update (0 : Fin 4 → K) b 0 = 0 := by
      funext r; by_cases hr : r = b <;> simp [hr, update]
    have hc' : (fun r : Fin 4 ↦ (L r * (0 : Fin 4 → K) r + C0 r) / s) = fun r ↦ C0 r / s := by
      funext r; simp
    rwa [h0', hc'] at this
  have hG_ma : (pderiv (lagW3 b) F).degreeOf (lagW3 a) ≤ 1 :=
    (pderiv_degreeOf_le_bt (lagW3 b) (lagW3 a) F).trans (hF_ma (lagW3 a))
  have hua : vec23 e (fun r ↦ (L r * update (0 : Fin 4 → K) a 1 r + C0 r) / s) =
      update (vec23 e (fun r ↦ C0 r / s)) (lagW3 a) ((L a * 1 + C0 a) / s) := by
    funext w; unfold vec23
    by_cases hw : w = lagW3 a
    · subst hw; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw a),
        lagW3Idx_lagW3_kw]; dsimp only; rw [update_self]
    · rw [update_of_ne hw]
      by_cases h2' : Cube.weight w = 2
      · simp [h2']
      · rw [ite_eq_right h2', ite_eq_right h2']
        by_cases h3' : Cube.weight w = 3
        · rw [ite_eq_left h3', ite_eq_left h3']
          have hne : lagW3Idx w ≠ a := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3', h])
          dsimp only; rw [update_of_ne hne]; simp
        · simp [h3']
  have hu0 : vec23 e (fun r ↦ C0 r / s) =
      update (vec23 e (fun r ↦ C0 r / s)) (lagW3 a) (C0 a / s) := by
    funext w; by_cases hw : w = lagW3 a
    · subst hw; rw [update_self]; unfold vec23
      rw [ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw a), lagW3Idx_lagW3_kw]
    · rw [update_of_ne hw]
  have hdiff : eval (vec23 e (fun r ↦ (L r * update (0 : Fin 4 → K) a 1 r + C0 r) / s)) (pderiv (lagW3 b) F) -
      eval (vec23 e (fun r ↦ C0 r / s)) (pderiv (lagW3 b) F) =
      (L a / s) * eval (vec23 e (fun r ↦ C0 r / s)) (pderiv (lagW3 a) (pderiv (lagW3 b) F)) := by
    have hl1 := eval_update_linear_kw hG_ma (vec23 e (fun r ↦ C0 r / s)) ((L a * 1 + C0 a) / s)
    have hl0 := eval_update_linear_kw hG_ma (vec23 e (fun r ↦ C0 r / s)) (C0 a / s)
    rw [hua]; conv_lhs => arg 2; rw [hu0]
    rw [hl1, hl0]; ring
  linear_combination h2 - h3 + (L b / s) * hdiff

/-- **General Good-Center Bridge (`span_two_on_good_center`):**
Given `ic ∈ {0, 2, 4}` satisfying (H1) (`W_B(U_{ic.succAbove q})|_{nullPlane q} ≠ 0` for all `q`)
and (H2) (`∃ e t₀`, `t₀ ∈ ⋂ nullPlane`, `topBForm t₀ = 0`, `W_B(U_{ic}) ≠ 0`), there is a nonzero
polynomial `openE : MvPolynomial (Fin 6) K` such that for every `e` with `eval e openE ≠ 0`,
`∃ α β : K, ∀ t : Fin 4 → K, W_R(e, ζ^{(ic)}(e, t)) = α * W_B(e, ζ^{(ic)}(e, t)) + β * topBForm c₁ c₂ t`! -/
private theorem span_two_on_good_center [CharZero K]
    {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    (hH1 : ∀ q : Fin 4, ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC ic e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r ↦ ζ ((ic.succAbove q).succAbove r))) W_B ≠ 0)
    (hH2 : ∃ (e : Fin 6 → K) (t₀ : Fin 4 → K), (∀ q : Fin 4, nullPlane c₁ c₂ q t₀) ∧
      topBForm c₁ c₂ t₀ = 0 ∧
      eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B ≠ 0) :
    ∃ openE : MvPolynomial (Fin 6) K, openE ≠ 0 ∧
      ∀ e : Fin 6 → K, eval e openE ≠ 0 →
        (∀ q : Fin 4, eval e (starLPolyC ic c₁ c₂ q) ≠ 0) ∧
        ∃ α β : K, ∀ t : Fin 4 → K,
          let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
          eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t := by
  obtain ⟨e₀, t₀, ht0_null, ht0_tb, hB_t0⟩ := hH2
  -- Build `diagE : MvPolynomial (Fin 6) K` evaluating `W_B(e, ζ^{(ic)}(e, t₀))`!
  let diagE : MvPolynomial (Fin 6) K :=
    eval₂ C (fun v ↦
      if Cube.weight v = 2 then X (w2Idx4 v)
      else if Cube.weight v = 3 then
        C s⁻¹ * (starLPolyC ic c₁ c₂ (lagW3Idx v) * C (t₀ (lagW3Idx v)) + starCPolyC ic c₁ c₂ (lagW3Idx v))
      else 0) W_B
  have hdiag_eval (e : Fin 6 → K) :
      eval e diagE =
        eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B := by
    dsimp only [diagE]; rw [eval_eval₂_C_kw]
    congr 2; funext v; unfold vec23
    by_cases h2 : Cube.weight v = 2
    · simp [h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3, ite_eq_left h3]
        simp only [map_mul, map_add, eval_C]; ring
      · simp [h3]
  have hdiag_ne : diagE ≠ 0 := fun h0 ↦ hB_t0 (by rw [← hdiag_eval, h0, map_zero])
  let prodL : MvPolynomial (Fin 6) K := ∏ q : Fin 4, starLPolyC ic c₁ c₂ q
  have hprodL_ne : prodL ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ ↦ starLPolyC_ne_zero hic hc q
  refine ⟨diagE * prodL, mul_ne_zero hdiag_ne hprodL_ne, fun e he ↦ ?_⟩
  rw [map_mul, map_prod] at he
  have hdiag_e : eval e diagE ≠ 0 := left_ne_zero_of_mul he
  have hL_e (q : Fin 4) : eval e (starLPolyC ic c₁ c₂ q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he) q (Finset.mem_univ _)
  refine ⟨hL_e, ?_⟩
  -- Build 4-var multiaffine polynomials `h_e, g_e : MvPolynomial (Fin 4) K`!
  let sub4 (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if Cube.weight v = 2 then C (e (w2Idx4 v))
      else if Cube.weight v = 3 then
        C (eval e (starLPolyC ic c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
          C (eval e (starCPolyC ic c₁ c₂ (lagW3Idx v)) / s)
      else 0) F
  have hsub4_eval (F : MvPolynomial (Vertex 4) K) (t : Fin 4 → K) :
      eval t (sub4 F) =
        eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s)) F := by
    dsimp only [sub4]; rw [eval_eval₂_C_kw]
    congr 2; funext v; unfold vec23
    by_cases h2 : Cube.weight v = 2
    · simp [h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3, ite_eq_left h3]
        simp only [map_add, map_mul, eval_C, eval_X]; ring
      · simp [h3]
  have hsub4_ma (F : MvPolynomial (Vertex 4) K) (hF_ma : IsMultiAffine F) (q : Fin 4) :
      (sub4 F).degreeOf q ≤ 1 := by
    dsimp only [sub4]
    conv_lhs => rw [F.as_sum, eval₂_sum]
    refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    rw [eval₂_monomial]
    refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
    refine (degreeOf_prod_le q _ _).trans ?_
    have hterm : ∀ v ∈ d.support,
        ((if Cube.weight v = 2 then C (e (w2Idx4 v))
          else if Cube.weight v = 3 then
            C (eval e (starLPolyC ic c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
              C (eval e (starCPolyC ic c₁ c₂ (lagW3Idx v)) / s)
          else (0 : MvPolynomial (Fin 4) K)) ^ d v).degreeOf q ≤
        if v = lagW3 q then d v else 0 := fun v _ ↦ by
      refine (degreeOf_pow_le q _ _).trans ?_
      by_cases h2 : Cube.weight v = 2
      · rw [ite_eq_left h2, degreeOf_C, mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3]
          have h1 : (C (eval e (starLPolyC ic c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
              C (eval e (starCPolyC ic c₁ c₂ (lagW3Idx v)) / s) : MvPolynomial (Fin 4) K).degreeOf q ≤
              if v = lagW3 q then 1 else 0 := by
            refine (degreeOf_add_le q _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
            refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]
            by_cases hvq : v = lagW3 q
            · subst hvq; rw [lagW3Idx_lagW3_kw]; simp
            · have hne : lagW3Idx v ≠ q := fun h ↦ hvq (by rw [← lagW3_lagW3Idx_kw v h3, h])
              simp [hvq, hne, Ne.symm hne]
          calc d v * _ ≤ d v * (if v = lagW3 q then 1 else 0) := Nat.mul_le_mul_left _ h1
            _ = if v = lagW3 q then d v else 0 := by split_ifs <;> simp
        · rw [ite_eq_right h3, degreeOf_zero, mul_zero]; exact Nat.zero_le _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs with hv
    · exact (monomial_le_degreeOf (lagW3 q) hd).trans (hF_ma (lagW3 q))
    · exact Nat.zero_le _
  have hsub4_pderiv (F : MvPolynomial (Vertex 4) K) (hF_ma : IsMultiAffine F) (q : Fin 4) (t : Fin 4 → K) :
      eval t (pderiv q (sub4 F)) =
        (eval e (starLPolyC ic c₁ c₂ q) / s) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (pderiv (lagW3 q) F) := by
    have h1 := eval_update_linear_kw (hsub4_ma F hF_ma q) t 1
    have hpd : eval t (pderiv q (sub4 F)) = eval (update t q 1) (sub4 F) - eval (update t q 0) (sub4 F) := by
      linear_combination -h1
    rw [hpd, hsub4_eval, hsub4_eval]
    have hu (v : K) : vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * update t q v r + eval e (starCPolyC ic c₁ c₂ r)) / s) =
        update (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
          (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * v + eval e (starCPolyC ic c₁ c₂ q)) / s) := by
      funext w; unfold vec23
      by_cases hw : w = lagW3 q
      · subst hw; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw q),
          lagW3Idx_lagW3_kw]; dsimp only; rw [update_self]
      · rw [update_of_ne hw]
        by_cases h2 : Cube.weight w = 2
        · simp [h2]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : Cube.weight w = 3
          · rw [ite_eq_left h3, ite_eq_left h3]
            have hne : lagW3Idx w ≠ q := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3, h])
            dsimp only; rw [update_of_ne hne]
          · simp [h3]
    have hl1 := eval_update_linear_kw (hF_ma (lagW3 q))
      (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
      ((eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s)
    have hl0 := eval_update_linear_kw (hF_ma (lagW3 q))
      (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
      ((eval e (starLPolyC ic c₁ c₂ q) * 0 + eval e (starCPolyC ic c₁ c₂ q)) / s)
    rw [hu 1, hu 0, hl1, hl0]; ring
  have hD (q : Fin 4) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t) :
      eval t (pderiv q (sub4 W_B)) * eval t (sub4 W_R) =
        eval t (sub4 W_B) * eval t (pderiv q (sub4 W_R)) := by
    rw [hsub4_pderiv W_B hWB_ma, hsub4_pderiv W_R hWR_ma, hsub4_eval, hsub4_eval]
    have hw := nullPlane_wronskian_of_cross hic hc hs hWB_ma hWR_ma hcross q (hH1 q) e t ht
    dsimp only at hw; linear_combination (eval e (starLPolyC ic c₁ c₂ q) / s) * hw
  have hh_t0 : eval t₀ (sub4 W_B) ≠ 0 := by rw [hsub4_eval, ← hdiag_eval]; exact hdiag_e
  obtain ⟨α, β, hspan⟩ := nullPlane_span_two hc (hsub4_ma W_B hWB_ma) (hsub4_ma W_R hWR_ma)
    ht0_null ht0_tb hh_t0 hD
  refine ⟨α, β, fun t ↦ ?_⟩
  have hev := congrArg (eval t) hspan
  rwa [hsub4_eval, map_add, map_mul, map_mul, eval_C, eval_C, hsub4_eval, eval_topBFormPoly] at hev

set_option maxHeartbeats 1600000 in
/-- Helper: extract `β = 0` from `span_two_on_good_center` whenever `W_B` has `w3Deg ≤ 1` (`k_B ∈ {2, 3}`)!
Then `W_R / W_B` is independent of `y` on all of `K⁶ × K⁴`! -/
private theorem ratio_indep_y_of_good_center_w3_le1 [CharZero K]
    {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hB_y2_zero : ∀ a b : Fin 4, a ≠ b → ∀ x : Vertex 4 → K, eval x (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) = 0)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    (hH1 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
          (miss2Vert ((ic.succAbove q).succAbove r) (((ic.succAbove q).succAbove r).succAbove a))) / s)) W_B = 0))
    (hH2 : ¬ (∀ (e : Fin 6 → K) (u : K),
      eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * u + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B = 0)) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  have hH1' : ∀ q : Fin 4, ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC ic e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r ↦ ζ ((ic.succAbove q).succAbove r))) W_B ≠ 0 := fun q ↦ by
    have h := hH1 q; push Not at h; exact h
  have hH2' : ∃ (e : Fin 6 → K) (t₀ : Fin 4 → K), (∀ q : Fin 4, nullPlane c₁ c₂ q t₀) ∧
      topBForm c₁ c₂ t₀ = 0 ∧
      eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B ≠ 0 := by
    push Not at hH2; obtain ⟨e, u, hu⟩ := hH2
    refine ⟨e, fun _ ↦ u, fun q ↦ nullPlane_const c₁ c₂ u q, by simp [topBForm]; ring, hu⟩
  obtain ⟨openE, hopenE_ne, hspan⟩ := span_two_on_good_center hic hc hs hWB_ma hWR_ma hcross hH1' hH2'
  -- Extract the exact `(a, b)` mixed `t`-difference on `openE`:
  have hmix_val (e : Fin 6 → K) (he : eval e openE ≠ 0) (α β : K)
      (hβ : ∀ t : Fin 4 → K,
        let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
        eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t)
      (a b : Fin 4) (hab : a ≠ b) :
      (eval e (starLPolyC ic c₁ c₂ a) / s) * (eval e (starLPolyC ic c₁ c₂ b) / s) *
        eval (vec23 e (fun r ↦ eval e (starCPolyC ic c₁ c₂ r) / s)) (pderiv (lagW3 a) (pderiv (lagW3 b) W_R)) =
      β * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
        topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
    have hR := mixed_diff_t_vec23 hWR_ma e (fun r ↦ eval e (starLPolyC ic c₁ c₂ r))
      (fun r ↦ eval e (starCPolyC ic c₁ c₂ r)) s a b hab
    have hB := mixed_diff_t_vec23 hWB_ma e (fun r ↦ eval e (starLPolyC ic c₁ c₂ r))
      (fun r ↦ eval e (starCPolyC ic c₁ c₂ r)) s a b hab
    rw [hB_y2_zero a b hab, mul_zero] at hB
    dsimp only at hR hB
    rw [← hR, hβ, hβ, hβ, hβ]
    linear_combination α * hB
  -- Notice `pderiv (lagW3 a) (pderiv (lagW3 b) W_R)` is independent of `y` on `openE`:
  have hR_y2_indep (a b : Fin 4) (hab : a ≠ b) (e : Fin 6 → K) (he : eval e openE ≠ 0) (y : Fin 4 → K) :
      eval (vec23 e y) (pderiv (lagW3 a) (pderiv (lagW3 b) W_R)) =
        eval e (y2CoeffPoly a b W_R) := by
    obtain ⟨hL_e, α, β, hβ⟩ := hspan e he
    have hconst (t₀ : Fin 4 → K) :
        (eval e (starLPolyC ic c₁ c₂ a) / s) * (eval e (starLPolyC ic c₁ c₂ b) / s) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (pderiv (lagW3 a) (pderiv (lagW3 b) W_R)) =
        β * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
          topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
      let C' : Fin 4 → K := fun r ↦ eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r)
      have hR := mixed_diff_t_vec23 hWR_ma e (fun r ↦ eval e (starLPolyC ic c₁ c₂ r)) C' s a b hab
      have hB := mixed_diff_t_vec23 hWB_ma e (fun r ↦ eval e (starLPolyC ic c₁ c₂ r)) C' s a b hab
      rw [hB_y2_zero a b hab, mul_zero] at hB
      dsimp only [C'] at hR hB
      have hsh (F : MvPolynomial (Vertex 4) K) (t : Fin 4 → K) :
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r +
            (eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r))) / s)) F =
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * (t r + t₀ r) + eval e (starCPolyC ic c₁ c₂ r)) / s)) F := by
        congr 2; funext v; unfold vec23; split_ifs <;> try rfl
        ring
      rw [hsh, hsh, hsh, hsh] at hR hB
      have htb_shift :
          topBForm c₁ c₂ (fun r ↦ update (update (0 : Fin 4 → K) a 1) b 1 r + t₀ r) -
          topBForm c₁ c₂ (fun r ↦ update (0 : Fin 4 → K) a 1 r + t₀ r) -
          topBForm c₁ c₂ (fun r ↦ update (0 : Fin 4 → K) b 1 r + t₀ r) +
          topBForm c₁ c₂ (fun r ↦ (0 : Fin 4 → K) r + t₀ r) =
          topBForm c₁ c₂ (update (update (0 : Fin 4 → K) a 1) b 1) - topBForm c₁ c₂ (update (0 : Fin 4 → K) a 1) -
          topBForm c₁ c₂ (update (0 : Fin 4 → K) b 1) + topBForm c₁ c₂ 0 := by
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
          (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) a
        have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 :=
          (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) b
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hab | (simp [topBForm, update]; ring)
      rw [← hR, hβ, hβ, hβ, hβ]
      linear_combination α * hB + β * htb_shift
    have hmul_ne : (eval e (starLPolyC ic c₁ c₂ a) / s) * (eval e (starLPolyC ic c₁ c₂ b) / s) ≠ 0 :=
      mul_ne_zero (div_ne_zero (hL_e a) hs) (div_ne_zero (hL_e b) hs)
    let ty : Fin 4 → K := fun r ↦ (s * y r - eval e (starCPolyC ic c₁ c₂ r)) / eval e (starLPolyC ic c₁ c₂ r)
    let tz : Fin 4 → K := fun r ↦ (-eval e (starCPolyC ic c₁ c₂ r)) / eval e (starLPolyC ic c₁ c₂ r)
    have hzy : (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * ty r + eval e (starCPolyC ic c₁ c₂ r)) / s) = y := by
      funext r; dsimp only [ty]; rw [mul_div_cancel₀ _ (hL_e r)]; field_simp [hs]; ring
    have hzz : (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * tz r + eval e (starCPolyC ic c₁ c₂ r)) / s) = 0 := by
      funext r; dsimp only [tz]; rw [mul_div_cancel₀ _ (hL_e r)]; simp
    have h1 := hconst ty; rw [hzy] at h1
    have h2 := hconst tz; rw [hzz, ← eval_y2CoeffPoly] at h2
    exact (mul_left_cancel₀ hmul_ne (h1.trans h2.symm))
  -- Now prove `L_a * L_b * y2CoeffPoly a b W_R = L_c * L_d * y2CoeffPoly c d W_R` for opposite pairs!
  have hopp_eq (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d)
      (hcoeff : topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
          topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0 =
        topBForm c₁ c₂ (update (update 0 c 1) d 1) - topBForm c₁ c₂ (update 0 c 1) -
          topBForm c₁ c₂ (update 0 d 1) + topBForm c₁ c₂ 0) :
      starLPolyC ic c₁ c₂ a * starLPolyC ic c₁ c₂ b * y2CoeffPoly a b W_R =
        starLPolyC ic c₁ c₂ c * starLPolyC ic c₁ c₂ d * y2CoeffPoly c d W_R := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopenE_ne fun e he ↦ ?_)
    obtain ⟨_, α, β, hβ⟩ := hspan e he
    have h1 := hmix_val e he α β hβ a b hab
    have h2 := hmix_val e he α β hβ c d hcd
    rw [hR_y2_indep a b hab e he] at h1
    rw [hR_y2_indep c d hcd e he] at h2
    rw [hcoeff] at h1
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    simp only [map_sub, map_mul]
    have heq' : (eval e (starLPolyC ic c₁ c₂ a) * eval e (starLPolyC ic c₁ c₂ b) * eval e (y2CoeffPoly a b W_R) -
        eval e (starLPolyC ic c₁ c₂ c) * eval e (starLPolyC ic c₁ c₂ d) * eval e (y2CoeffPoly c d W_R)) / s ^ 2 = 0 := by
      have hsub := h1.trans h2.symm
      field_simp [hs] at hsub ⊢; linear_combination hsub
    exact (div_eq_zero_iff.mp heq').resolve_right hs2
  -- Helper: compute `degreeOf k` of `starLPolyC ic c₁ c₂ a * starLPolyC ic c₁ c₂ b`!
  have hdeg_lin_mul (p q : MvPolynomial (Fin 6) K) (k : Fin 6) (α₁ α₂ : K) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
      (hp1 : p.degreeOf k ≤ 1) (hq1 : q.degreeOf k ≤ 1)
      (hp_lead : pderiv k p = C α₁) (hq_lead : pderiv k q = C α₂) :
      (p * q).degreeOf k = 2 := by
    have hle : (p * q).degreeOf k ≤ 2 := (degreeOf_mul_le k p q).trans (Nat.add_le_add hp1 hq1)
    have hge : 2 ≤ (p * q).degreeOf k := by
      have hpd2 : pderiv k (pderiv k (p * q)) = C (2 * α₁ * α₂) := by
        simp only [Derivation.leibniz, smul_eq_mul, hp_lead, hq_lead, map_add, pderiv_C, zero_mul, mul_zero,
          zero_add, add_zero]
        rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
      have h2ne : (C (2 * α₁ * α₂) : MvPolynomial (Fin 6) K) ≠ 0 := by
        intro h0
        have := congrArg (eval (0 : Fin 6 → K)) h0
        rw [eval_C, map_zero] at this
        exact mul_ne_zero (mul_ne_zero (by norm_num) hα₁) hα₂ this
      by_contra hlt; push Not at hlt
      have hlt1 : (p * q).degreeOf k ≤ 1 := by omega
      have hpd_deg : (pderiv k (p * q)).degreeOf k = 0 := degreeOf_pderiv_self_eq_zero_bt hlt1
      have hpd2_zero : pderiv k (pderiv k (p * q)) = 0 := by
        ext s; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        have h0 : (pderiv k (p * q)).coeff (s + Finsupp.single k 1) = 0 := by
          by_contra hne
          have := monomial_le_degreeOf k (mem_support_iff.mpr hne)
          rw [hpd_deg, Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
        rw [h0, zero_mul]
      exact h2ne (hpd2.symm.trans hpd2_zero)
    omega
  -- Prove `β = 0` on ALL of `openE` by our 3-line degree-2 kill!
  have hβ_zero (e : Fin 6 → K) (he : eval e openE ≠ 0) (α β : K)
      (hβ : ∀ t : Fin 4 → K,
        let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
        eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t) :
      β = 0 := by
    have hkill_pair (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) (k : Fin 6)
        (hcoeff_eq : topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
            topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0 =
          topBForm c₁ c₂ (update (update 0 c 1) d 1) - topBForm c₁ c₂ (update 0 c 1) -
            topBForm c₁ c₂ (update 0 d 1) + topBForm c₁ c₂ 0)
        (hcoeff_ne : topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
            topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0 ≠ 0)
        (hP2 : (starLPolyC ic c₁ c₂ a * starLPolyC ic c₁ c₂ b).degreeOf k = 2)
        (hQ0 : (starLPolyC ic c₁ c₂ c * starLPolyC ic c₁ c₂ d).degreeOf k = 0) :
        β = 0 := by
      have hy2_zero : y2CoeffPoly a b W_R = 0 :=
        eq_zero_of_deg2_mul_eq_deg0_mul_le1 (hopp_eq a b c d hab hcd hcoeff_eq) hP2 hQ0
          (degreeOf_y2CoeffPoly_le_one c d hWR_ma k)
      have hm := hmix_val e he α β hβ a b hab
      rw [hR_y2_indep a b hab e he, hy2_zero, map_zero, mul_zero] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_right hcoeff_ne
    -- Helper to bound `degreeOf k` of a linear combination of `X`'s:
    have hdeg_lin0 (P : MvPolynomial (Fin 6) K) (k : Fin 6) (h : P.degreeOf k ≤ 0) : P.degreeOf k = 0 :=
      Nat.eq_zero_of_le_zero h
    rcases hic with rfl | rfl | rfl
    · by_cases hc1 : c₁ ≠ 0
      · refine hkill_pair 0 1 2 3 (by decide) (by decide) 5 (by simp [topBForm, update])
          (by simp [topBForm, update]; exact hc1) ?_ ?_
        · refine hdeg_lin_mul _ _ 5 (-c₁) (-c₁) (neg_ne_zero.mpr hc1) (neg_ne_zero.mpr hc1) ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp [pderiv_X, Pi.single_apply]
          · unfold starLPolyC; simp [pderiv_X, Pi.single_apply]
        · refine hdeg_lin0 _ 5 ((degreeOf_mul_le 5 _ _).trans ?_)
          have h1 : (starLPolyC 0 c₁ c₂ 2).degreeOf 5 ≤ 0 := by
            unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          have h2 : (starLPolyC 0 c₁ c₂ 3).degreeOf 5 ≤ 0 := by
            unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          omega
      · push Not at hc1
        have hc2 : c₂ ≠ 0 := hc.resolve_left (by simp [hc1])
        refine hkill_pair 1 2 0 3 (by decide) (by decide) 2 (by simp [topBForm, update])
          (by simp [topBForm, update, hc1]; exact hc2) ?_ ?_
        · refine hdeg_lin_mul _ _ 2 (-c₂) (-c₂) (neg_ne_zero.mpr hc2) (neg_ne_zero.mpr hc2) ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 2 _ _).trans (max_le ((degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 2 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 2 _ _).trans (max_le ((degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 2 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp [pderiv_X, Pi.single_apply]
          · unfold starLPolyC; simp [pderiv_X, Pi.single_apply]
        · refine hdeg_lin0 _ 2 ((degreeOf_mul_le 2 _ _).trans ?_)
          have h1 : (starLPolyC 0 c₁ c₂ 0).degreeOf 2 ≤ 0 := by
            unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 2 _ _).trans (max_le ((degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 2 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          have h2 : (starLPolyC 0 c₁ c₂ 3).degreeOf 2 ≤ 0 := by
            unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 2 _ _).trans (max_le ((degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 2 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          omega
    · by_cases hc1 : c₁ ≠ 0
      · refine hkill_pair 0 1 2 3 (by decide) (by decide) 5 (by simp [topBForm, update])
          (by simp [topBForm, update]; exact hc1) ?_ ?_
        · refine hdeg_lin_mul _ _ 5 (-c₁) (-c₁) (neg_ne_zero.mpr hc1) (neg_ne_zero.mpr hc1) ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X, Pi.single_apply]
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X, Pi.single_apply]
        · refine hdeg_lin0 _ 5 ((degreeOf_mul_le 5 _ _).trans ?_)
          have h1 : (starLPolyC 2 c₁ c₂ 2).degreeOf 5 ≤ 0 := by
            unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          have h2 : (starLPolyC 2 c₁ c₂ 3).degreeOf 5 ≤ 0 := by
            unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          omega
      · push Not at hc1
        have hc2 : c₂ ≠ 0 := hc.resolve_left (by simp [hc1])
        refine hkill_pair 0 2 1 3 (by decide) (by decide) 4 (by simp [topBForm, update])
          (by simp [topBForm, update]; exact hc2) ?_ ?_
        · refine hdeg_lin_mul _ _ 4 (c₁ + c₂) (-c₂) (by rw [hc1, zero_add]; exact hc2) (neg_ne_zero.mpr hc2) ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X, Pi.single_apply]
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X, Pi.single_apply]
        · refine hdeg_lin0 _ 4 ((degreeOf_mul_le 4 _ _).trans ?_)
          have h1 : (starLPolyC 2 c₁ c₂ 1).degreeOf 4 ≤ 0 := by
            unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          have h2 : (starLPolyC 2 c₁ c₂ 3).degreeOf 4 ≤ 0 := by
            unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          omega
    · by_cases hc12 : c₁ + c₂ ≠ 0
      · by_cases hc1 : c₁ ≠ 0
        · refine hkill_pair 0 1 2 3 (by decide) (by decide) 5 (by simp [topBForm, update])
            (by simp [topBForm, update]; exact hc1) ?_ ?_
          · refine hdeg_lin_mul _ _ 5 (c₁ + c₂) (c₁ + c₂) hc12 hc12 ?_ ?_ ?_ ?_
            · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X, Pi.single_apply]
            · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X, Pi.single_apply]
          · refine hdeg_lin0 _ 5 ((degreeOf_mul_le 5 _ _).trans ?_)
            have h1 : (starLPolyC 4 c₁ c₂ 2).degreeOf 5 ≤ 0 := by
              unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            have h2 : (starLPolyC 4 c₁ c₂ 3).degreeOf 5 ≤ 0 := by
              unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            omega
        · push Not at hc1
          have hc2 : c₂ ≠ 0 := hc.resolve_left (by simp [hc1])
          refine hkill_pair 0 2 1 3 (by decide) (by decide) 4 (by simp [topBForm, update])
            (by simp [topBForm, update]; exact hc2) ?_ ?_
          · refine hdeg_lin_mul _ _ 4 (-c₂) (c₁ + c₂) (neg_ne_zero.mpr hc2) hc12 ?_ ?_ ?_ ?_
            · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X, Pi.single_apply]
            · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X, Pi.single_apply]
          · refine hdeg_lin0 _ 4 ((degreeOf_mul_le 4 _ _).trans ?_)
            have h1 : (starLPolyC 4 c₁ c₂ 1).degreeOf 4 ≤ 0 := by
              unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            have h2 : (starLPolyC 4 c₁ c₂ 3).degreeOf 4 ≤ 0 := by
              unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            omega
      · push Not at hc12
        have hc2 : c₂ ≠ 0 := by
          intro h2; rw [h2, add_zero] at hc12; exact hc.elim (fun h ↦ h hc12) (fun h ↦ h h2)
        have hc1_eq : c₁ = -c₂ := by linear_combination hc12
        refine hkill_pair 1 3 0 2 (by decide) (by decide) 1 (by simp [topBForm, update])
          (by simp [topBForm, update]; exact hc2) ?_ ?_
        · refine hdeg_lin_mul _ _ 1 (-c₁) (-c₂) (by rw [hc1_eq]; simpa using hc2) (neg_ne_zero.mpr hc2) ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 1 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 1 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X, Pi.single_apply]
          · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X, Pi.single_apply]
        · refine hdeg_lin0 _ 1 ((degreeOf_mul_le 1 _ _).trans ?_)
          have h1 : (starLPolyC 4 c₁ c₂ 0).degreeOf 1 ≤ 0 := by
            unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 1 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          have h2 : (starLPolyC 4 c₁ c₂ 2).degreeOf 1 ≤ 0 := by
            unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 1 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          omega
  -- Lift `eval (vec23 e y) W_B * eval (vec23 e y') W_R = eval (vec23 e y') W_B * eval (vec23 e y) W_R` from `openE` to ALL `(e, y, y')`!
  let diff14 : MvPolynomial (Fin 14) K :=
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else 0) W_B *
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else 0) W_R -
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else 0) W_B *
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else 0) W_R
  have hdiff14_eval (e : Fin 6 → K) (y y' : Fin 4 → K) :
      eval (Fin.append (Fin.append e y) y') diff14 =
        eval (vec23 e y) W_B * eval (vec23 e y') W_R - eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    dsimp only [diff14]; simp only [map_sub, map_mul, eval_eval₂_C_kw]
    have h1 (F : MvPolynomial (Vertex 4) K) :
        eval (fun v ↦ eval (Fin.append (Fin.append e y) y')
          (if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
            else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else (0 : MvPolynomial (Fin 14) K))) F =
        eval (vec23 e y) F := by
      congr 2; funext v; unfold vec23
      by_cases h2 : Cube.weight v = 2
      · rw [ite_eq_left h2, ite_eq_left h2, eval_X]
        change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 (w2Idx4 v))) = e (w2Idx4 v)
        rw [Fin.append_left, Fin.append_left]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3, ite_eq_left h3, eval_X, Fin.append_left, Fin.append_right]
        · rw [ite_eq_right h3, ite_eq_right h3, map_zero]
    have h2 (F : MvPolynomial (Vertex 4) K) :
        eval (fun v ↦ eval (Fin.append (Fin.append e y) y')
          (if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
            else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else (0 : MvPolynomial (Fin 14) K))) F =
        eval (vec23 e y') F := by
      congr 2; funext v; unfold vec23
      by_cases h2' : Cube.weight v = 2
      · rw [ite_eq_left h2', ite_eq_left h2', eval_X]
        change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 (w2Idx4 v))) = e (w2Idx4 v)
        rw [Fin.append_left, Fin.append_left]
      · rw [ite_eq_right h2', ite_eq_right h2']
        by_cases h3' : Cube.weight v = 3
        · rw [ite_eq_left h3', ite_eq_left h3', eval_X, Fin.append_right]
        · rw [ite_eq_right h3', ite_eq_right h3', map_zero]
    rw [h1 W_B, h2 W_R, h2 W_B, h1 W_R]
  have hdiff14_zero : diff14 = 0 := by
    have hopen14_ne : rename (Fin.castAdd 8) openE ≠ 0 :=
      fun h0 ↦ hopenE_ne (MvPolynomial.rename_injective (Fin.castAdd 8) (Fin.castAdd_injective 6 8) (h0.trans (map_zero _).symm))
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen14_ne fun w hw ↦ ?_
    let e : Fin 6 → K := fun k ↦ w (Fin.castAdd 8 k)
    let y : Fin 4 → K := fun r ↦ w (Fin.castAdd 4 (Fin.natAdd 6 r))
    let y' : Fin 4 → K := fun r ↦ w (Fin.natAdd 10 r)
    have hw_eq : w = Fin.append (Fin.append e y) y' := by
      funext i; refine Fin.addCases (m := 10) (n := 4) (fun a ↦ ?_) (fun r ↦ ?_) i
      · rw [Fin.append_left]; refine Fin.addCases (m := 6) (n := 4) (fun k ↦ ?_) (fun r ↦ ?_) a
        · rw [Fin.append_left]; rfl
        · simp [y, Fin.append_right]
      · simp [y', Fin.append_right]
    rw [hw_eq] at hw ⊢
    rw [eval_rename] at hw
    have hc' : Fin.append (Fin.append e y) y' ∘ Fin.castAdd 8 = e := by
      funext k; change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 k)) = e k
      rw [Fin.append_left, Fin.append_left]
    rw [hc'] at hw
    obtain ⟨hL_e, α, β, hβ⟩ := hspan e hw
    have hβ0 : β = 0 := hβ_zero e hw α β hβ
    let ty : Fin 4 → K := fun r ↦ (s * y r - eval e (starCPolyC ic c₁ c₂ r)) / eval e (starLPolyC ic c₁ c₂ r)
    let ty' : Fin 4 → K := fun r ↦ (s * y' r - eval e (starCPolyC ic c₁ c₂ r)) / eval e (starLPolyC ic c₁ c₂ r)
    have hzy : (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * ty r + eval e (starCPolyC ic c₁ c₂ r)) / s) = y := by
      funext r; dsimp only [ty]; rw [mul_div_cancel₀ _ (hL_e r)]; field_simp [hs]; ring
    have hzy' : (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * ty' r + eval e (starCPolyC ic c₁ c₂ r)) / s) = y' := by
      funext r; dsimp only [ty']; rw [mul_div_cancel₀ _ (hL_e r)]; field_simp [hs]; ring
    have h1 := hβ ty; dsimp only at h1; rw [hzy, hβ0, zero_mul, add_zero] at h1
    have h2 := hβ ty'; dsimp only at h2; rw [hzy', hβ0, zero_mul, add_zero] at h2
    rw [hdiff14_eval, h1, h2]; ring
  intro e y y'
  have hev := congrArg (eval (Fin.append (Fin.append e y) y')) hdiff14_zero
  rw [map_zero, hdiff14_eval] at hev
  exact sub_eq_zero.mp hev

/-! ### 5. Case `k_B = 4` (`W_B = topBForm d₁ d₂ y + ∑ Q_{2,q}(e) y_q + Q_4(e)`) -/

/-- Helper: `degreeOf k` of `p * q` equals `2` when both linear factors have nonzero `k`-derivative. -/
private theorem degreeOf_lin_mul_eq_two [CharZero K] {p q : MvPolynomial (Fin 6) K} {k : Fin 6}
    {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hp1 : p.degreeOf k ≤ 1) (hq1 : q.degreeOf k ≤ 1)
    (hp_lead : pderiv k p = C α₁) (hq_lead : pderiv k q = C α₂) :
    (p * q).degreeOf k = 2 := by
  have hle : (p * q).degreeOf k ≤ 2 := (degreeOf_mul_le k p q).trans (Nat.add_le_add hp1 hq1)
  have hge : 2 ≤ (p * q).degreeOf k := by
    have hpd2 : pderiv k (pderiv k (p * q)) = C (2 * α₁ * α₂) := by
      simp only [Derivation.leibniz, smul_eq_mul, hp_lead, hq_lead, map_add, pderiv_C, zero_mul, mul_zero,
        zero_add, add_zero]
      rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
    have h2ne : (C (2 * α₁ * α₂) : MvPolynomial (Fin 6) K) ≠ 0 := by
      intro h0
      have := congrArg (eval (0 : Fin 6 → K)) h0
      rw [eval_C, map_zero] at this
      exact mul_ne_zero (mul_ne_zero (by norm_num) hα₁) hα₂ this
    by_contra hlt; push Not at hlt
    have hlt1 : (p * q).degreeOf k ≤ 1 := by omega
    have hpd_deg : (pderiv k (p * q)).degreeOf k = 0 := degreeOf_pderiv_self_eq_zero_bt hlt1
    have hpd2_zero : pderiv k (pderiv k (p * q)) = 0 := by
      ext s; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have h0 : (pderiv k (p * q)).coeff (s + Finsupp.single k 1) = 0 := by
        by_contra hne
        have := monomial_le_degreeOf k (mem_support_iff.mpr hne)
        rw [hpd_deg, Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
      rw [h0, zero_mul]
    exact h2ne (hpd2.symm.trans hpd2_zero)
  omega

set_option maxHeartbeats 3200000 in
/-- For `k_B = 4` (`W_B` has pure-`y` part `topBForm d₁ d₂ y ≠ 0`), `W_R / W_B` is independent of `y`! -/
private theorem ratio_indep_y_of_k4 [CharZero K]
    {c₁ c₂ d₁ d₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hd : d₁ ≠ 0 ∨ d₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 4)
    (hWB_top : ∀ y : Fin 4 → K, eval (vec23 0 y) W_B = topBForm d₁ d₂ y)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  -- Helper: scaling `y ↦ λ • y + y₀` (with `e` fixed) in `W_B` has `λ²`-coefficient `topBForm d₁ d₂ y`!
  have hWB_quad (e : Fin 6 → K) (y y₀ : Fin 4 → K) :
      ∃ a₁ a₀ : K, ∀ lam : K,
        eval (vec23 e (fun q ↦ lam * y q + y₀ q)) W_B =
          topBForm d₁ d₂ y * lam ^ 2 + a₁ * lam + a₀ := by
    let p : Polynomial K :=
      eval₂ Polynomial.C (fun v ↦
        if Cube.weight v = 2 then Polynomial.C (e (w2Idx4 v))
        else if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X + Polynomial.C (y₀ (lagW3Idx v))
        else 0) W_B
    have hp_eval (lam : K) : p.eval lam = eval (vec23 e (fun q ↦ lam * y q + y₀ q)) W_B := by
      dsimp only [p]; rw [eval_eval₂_poly_kw]
      congr 2; funext v; unfold vec23
      by_cases h2 : Cube.weight v = 2
      · simp [h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3, ite_eq_left h3]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
        · simp [h3]
    have hp_deg : p.natDegree ≤ 2 := by
      dsimp only [p]
      conv_lhs => rw [W_B.as_sum, eval₂_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [eval₂_monomial, Finsupp.prod]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hterm : ∀ v ∈ d.support,
          ((if Cube.weight v = 2 then Polynomial.C (e (w2Idx4 v))
            else if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X + Polynomial.C (y₀ (lagW3Idx v))
            else 0) ^ d v).natDegree ≤ if Cube.weight v = 3 then d v else 0 := fun v _ ↦ by
        refine (Polynomial.natDegree_pow_le).trans ?_
        by_cases h2 : Cube.weight v = 2
        · rw [ite_eq_left h2, ite_eq_right (by omega : Cube.weight v ≠ 3), Polynomial.natDegree_C, mul_zero]
        · rw [ite_eq_right h2]
          by_cases h3 : Cube.weight v = 3
          · rw [ite_eq_left h3, ite_eq_left h3]
            have h1 : (Polynomial.C (y (lagW3Idx v)) * Polynomial.X + Polynomial.C (y₀ (lagW3Idx v))).natDegree ≤ 1 := by
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
              exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
            exact (Nat.mul_le_mul_left _ h1).trans (mul_one _).le
          · rw [ite_eq_right h3, ite_eq_right h3, Polynomial.natDegree_zero, mul_zero]
      have hle_w3 : (∑ v ∈ d.support, if Cube.weight v = 3 then d v else 0) ≤ w3Deg d := by
        rw [← Finset.sum_filter]; unfold w3Deg
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ ↦ Nat.zero_le _)
      have hw3_le2 : w3Deg d ≤ 2 := by
        have h4 := (hWB_supp d hd).2; unfold wDeg23 at h4; omega
      exact (Finset.sum_le_sum hterm).trans (hle_w3.trans hw3_le2)
    -- Compute `p.coeff 2` by noting that `eval (vec23 (t • e) (fun q ↦ y q + t • y₀ q)) W_B = t^4 * eval (vec23 e (fun q ↦ (1/t^2) * y q + (1/t) * y₀ q)) W_B`!
    -- Even faster: compare `p.coeff 2` directly from `W_B.as_sum` (`w3Deg d = 2 → w2Deg d = 0`) with `hWB_top`!
    have hcoeff2 : p.coeff 2 = topBForm d₁ d₂ y := by
      let p0 : Polynomial K :=
        eval₂ Polynomial.C (fun v ↦
          if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X else 0) W_B
      have hp0_eq : p0 = Polynomial.C (topBForm d₁ d₂ y) * Polynomial.X ^ 2 := by
        refine Polynomial.funext fun lam ↦ ?_
        have hev : p0.eval lam = eval (vec23 0 (fun q ↦ lam * y q)) W_B := by
          dsimp only [p0]; rw [eval_eval₂_poly_kw]
          congr 2; funext v; unfold vec23
          by_cases h2 : Cube.weight v = 2
          · simp [h2, show Cube.weight v ≠ 3 by omega]
          · rw [ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3, ite_eq_left h3]
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
            · simp [h3]
        rw [hev, hWB_top, topBForm_smul]
        simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
      have hp_eq_p0 : p.coeff 2 = p0.coeff 2 := by
        dsimp only [p, p0]
        rw [W_B.as_sum, eval₂_sum, eval₂_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        by_cases hw3 : w3Deg d = 2
        · have hw2 : w2Deg d = 0 := by have h4 := (hWB_supp d hd).2; unfold wDeg23 at h4; omega
          have hall3 : ∀ v ∈ d.support, Cube.weight v = 3 := fun v hv ↦ by
            rcases (hWB_supp d hd).1 v hv with h2 | h3
            · exfalso
              have hle : d v ≤ w2Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
            · exact h3
          rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod,
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
          congr 1
          -- Each `v ∈ d.support` has `weight v = 3` and `d v = 1` (by multiaffinity!), so `d.support` has card 2!
          have hdv1 (v : Vertex 4) (hv : v ∈ d.support) : d v = 1 := by
            have hle := (monomial_le_degreeOf v hd).trans (hWB_ma v)
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
          have hcard2 : d.support.card = 2 := by
            have hsum : ∑ v ∈ d.support, d v = 2 := by
              rw [← hw3]; unfold w3Deg
              refine (Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hall3 v hv⟩)
                (fun v _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)).trans rfl
            rw [Finset.sum_congr rfl (fun v hv ↦ hdv1 v hv), Finset.sum_const, smul_eq_mul, mul_one] at hsum
            exact hsum
          obtain ⟨v₁, v₂, hv12, hpair⟩ := Finset.card_eq_two.mp hcard2
          rw [hpair, Finset.prod_pair hv12, Finset.prod_pair hv12]
          have hv1m : v₁ ∈ d.support := by rw [hpair]; simp
          have hv2m : v₂ ∈ d.support := by rw [hpair]; simp
          rw [hdv1 v₁ hv1m, hdv1 v₂ hv2m, pow_one, pow_one, pow_one, pow_one,
            ite_eq_right (by rw [hall3 v₁ hv1m]; omega), ite_eq_left (hall3 v₁ hv1m),
            ite_eq_right (by rw [hall3 v₂ hv2m]; omega), ite_eq_left (hall3 v₂ hv2m),
            ite_eq_left (hall3 v₁ hv1m), ite_eq_left (hall3 v₂ hv2m)]
          have hl : (Polynomial.C (y (lagW3Idx v₁)) * Polynomial.X + Polynomial.C (y₀ (lagW3Idx v₁))) *
              (Polynomial.C (y (lagW3Idx v₂)) * Polynomial.X + Polynomial.C (y₀ (lagW3Idx v₂))) =
              Polynomial.C (y (lagW3Idx v₁) * y (lagW3Idx v₂)) * Polynomial.X ^ 2 +
              Polynomial.C (y (lagW3Idx v₁) * y₀ (lagW3Idx v₂) + y₀ (lagW3Idx v₁) * y (lagW3Idx v₂)) * Polynomial.X +
              Polynomial.C (y₀ (lagW3Idx v₁) * y₀ (lagW3Idx v₂)) := by
            simp only [map_add, map_mul]; ring
          have hr : (Polynomial.C (y (lagW3Idx v₁)) * Polynomial.X) *
              (Polynomial.C (y (lagW3Idx v₂)) * Polynomial.X) =
              Polynomial.C (y (lagW3Idx v₁) * y (lagW3Idx v₂)) * Polynomial.X ^ 2 := by
            simp only [map_mul]; ring
          rw [hl, hr]
          simp [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
        · have hw3_lt2 : w3Deg d < 2 := by
            have h4 := (hWB_supp d hd).2; unfold wDeg23 at h4; omega
          have hdeg_lt (g : Vertex 4 → Polynomial K) (hg : ∀ v ∈ d.support, (g v).natDegree ≤ if Cube.weight v = 3 then 1 else 0) :
              (eval₂ Polynomial.C g (monomial d (W_B.coeff d))).coeff 2 = 0 := by
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            rw [eval₂_monomial, Finsupp.prod]
            refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
            refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
            have hsum_le : (∑ v ∈ d.support, ((g v) ^ d v).natDegree) ≤ w3Deg d := by
              calc (∑ v ∈ d.support, ((g v) ^ d v).natDegree)
                  ≤ ∑ v ∈ d.support, d v * (if Cube.weight v = 3 then 1 else 0) :=
                    Finset.sum_le_sum fun v hv ↦ Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg v hv))
                _ = ∑ v ∈ d.support.filter (fun v ↦ Cube.weight v = 3), d v := by
                    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
                _ ≤ w3Deg d := by
                    unfold w3Deg
                    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩)
                      (fun _ _ _ ↦ Nat.zero_le _)
            omega
          rw [hdeg_lt _ (fun v _ ↦ by
            by_cases h2 : Cube.weight v = 2
            · simp [h2, show Cube.weight v ≠ 3 by omega]
            · by_cases h3 : Cube.weight v = 3
              · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left h3]
                exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
              · simp [h2, h3]),
            hdeg_lt _ (fun v _ ↦ by
              by_cases h3 : Cube.weight v = 3
              · rw [ite_eq_left h3, ite_eq_left h3]; exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
              · simp [h3])]
      rw [hp_eq_p0, hp0_eq, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    refine ⟨p.coeff 1, p.coeff 0, fun lam ↦ ?_⟩
    rw [← hp_eval]
    have hsum := Polynomial.eval_eq_sum_range' (p := p) (n := 3) (Nat.lt_succ_of_le hp_deg) (x := lam)
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hcoeff2]
    ring
  -- All mixed `y_a, y_b` second derivatives of `W_B` are CONSTANT (equal to `topBForm d₁ d₂` coeff)!
  have hWB_y2_const (a b : Fin 4) (hab : a ≠ b) (x : Vertex 4 → K) :
      eval x (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) =
        topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
        topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0 := by
    have hsame : pderiv (lagW3 a) (pderiv (lagW3 b) W_B) =
        C (topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
          topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0) := by
      -- Every monomial in `pderiv (lagW3 a) (pderiv (lagW3 b) W_B)` has `wDeg23 = 0`, hence is constant!
      have hconst : ∀ s ∈ (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)).support, s = 0 := by
        intro s hs
        have hne : W_B.coeff (s + Finsupp.single (lagW3 a) 1 + Finsupp.single (lagW3 b) 1) ≠ 0 := by
          have hc' := mem_support_iff.mp hs
          rw [coeff_pderiv, coeff_pderiv] at hc'
          intro h0; rw [h0, zero_mul, zero_mul] at hc'; exact hc' rfl
        have h4 := (hWB_supp _ (mem_support_iff.mpr hne)).2
        have hsup := (hWB_supp _ (mem_support_iff.mpr hne)).1
        have ha_ne_b : lagW3 a ≠ lagW3 b := fun h ↦ hab (by have := congrArg lagW3Idx h; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)
        ext v; by_contra hv
        have hv_pos : 0 < s v := Nat.pos_of_ne_zero hv
        let t' : Vertex 4 →₀ ℕ := s + Finsupp.single (lagW3 a) 1 + Finsupp.single (lagW3 b) 1
        have hv_mem : v ∈ t'.support :=
          Finsupp.mem_support_iff.mpr (by simp [t', Finsupp.add_apply]; omega)
        have hge2 : 2 ≤ w3Deg t' := by
          unfold w3Deg
          have hsub : ({lagW3 a, lagW3 b} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> simp [wt_lagW3_kw]
          calc 2 = 1 + 1 := rfl
            _ ≤ t' (lagW3 a) + t' (lagW3 b) := by
                  simp [t', Finsupp.add_apply, Finsupp.single_apply, ha_ne_b, ha_ne_b.symm]; omega
            _ = ∑ w ∈ ({lagW3 a, lagW3 b} : Finset (Vertex 4)), t' w := (Finset.sum_pair ha_ne_b).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
        rcases hsup v hv_mem with h2 | h3
        · have hge1 : 1 ≤ w2Deg t' := by
            calc 1 ≤ t' v := by simp [t', Finsupp.add_apply]; omega
              _ ≤ w2Deg t' := Finset.single_le_sum (f := fun w ↦ t' w)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
          change wDeg23 t' = 4 at h4; unfold wDeg23 at h4; omega
        · have hge3 : 3 ≤ w3Deg t' := by
            unfold w3Deg
            by_cases hva : v = lagW3 a
            · subst hva
              have hsub : ({lagW3 a, lagW3 b} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> simp [wt_lagW3_kw]
              calc 3 ≤ t' (lagW3 a) + t' (lagW3 b) := by
                    simp [t', Finsupp.add_apply, Finsupp.single_apply, ha_ne_b, ha_ne_b.symm]; omega
                _ = ∑ w ∈ ({lagW3 a, lagW3 b} : Finset (Vertex 4)), t' w := (Finset.sum_pair ha_ne_b).symm
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
            · by_cases hvb : v = lagW3 b
              · subst hvb
                have hsub : ({lagW3 a, lagW3 b} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl <;> simp [wt_lagW3_kw]
                calc 3 ≤ t' (lagW3 a) + t' (lagW3 b) := by
                      simp [t', Finsupp.add_apply, Finsupp.single_apply, ha_ne_b, ha_ne_b.symm]; omega
                  _ = ∑ w ∈ ({lagW3 a, lagW3 b} : Finset (Vertex 4)), t' w := (Finset.sum_pair ha_ne_b).symm
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
              · have hsub : ({v, lagW3 a, lagW3 b} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl <;> simp [h3, wt_lagW3_kw]
                have hmem : v ∉ ({lagW3 a, lagW3 b} : Finset (Vertex 4)) := by simp [hva, hvb]
                calc 3 = 1 + (1 + 1) := rfl
                  _ ≤ t' v + (t' (lagW3 a) + t' (lagW3 b)) := by
                        simp [t', Finsupp.add_apply, Finsupp.single_apply, ha_ne_b, ha_ne_b.symm]; omega
                  _ = ∑ w ∈ ({v, lagW3 a, lagW3 b} : Finset (Vertex 4)), t' w := by
                        rw [Finset.sum_insert hmem, Finset.sum_pair ha_ne_b]
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
          change wDeg23 t' = 4 at h4; unfold wDeg23 at h4; omega
      have hmd := mixed_diff_t_vec23 hWB_ma 0 (fun _ ↦ 1) 0 1 a b hab
      have hz0 : (fun _ : Fin 4 ↦ (0 : K) / 1) = 0 := by funext r; simp
      simp only [one_div_one, one_mul, add_zero, div_one, Pi.zero_apply, hz0, hWB_top] at hmd
      have h0eq : (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) =
          C (eval (vec23 0 0) (pderiv (lagW3 a) (pderiv (lagW3 b) W_B))) := by
        ext s; rw [coeff_C]
        by_cases hs0 : s = 0
        · subst hs0; rw [if_pos rfl]
          have hev : eval (vec23 0 0) (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) =
              (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)).coeff 0 := by
            have hz : vec23 (0 : Fin 6 → K) 0 = 0 := by funext v; unfold vec23; split_ifs <;> rfl
            rw [hz]
            exact (congrArg (fun f : MvPolynomial (Vertex 4) K →+* K ↦ f _) (MvPolynomial.eval_zero (R := K))).trans
              (MvPolynomial.constantCoeff_eq _)
          exact hev.symm
        · rw [if_neg (Ne.symm hs0)]; by_contra hne
          exact hs0 (hconst s (mem_support_iff.mpr hne))
      rw [h0eq]; exact congrArg C hmd.symm
    rw [hsame, eval_C]
  -- Discharge (H1) for `ic = 2`: for every `q : Fin 4`, `∃ e, eval (U_{2.succAbove q}(e, 0)) W_B ≠ 0`!
  have hH1 : ∀ q : Fin 4, ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC 2 e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
        (fun r ↦ ζ (((2 : Fin 5).succAbove q).succAbove r))) W_B ≠ 0 := by
    intro q
    -- Helper: given fixed `e_base` and direction `e_dir` supported on the 3 `e`-vars missing from `faceW2 _ j`,
    -- `t = 0` (`nullPlane q 0`), scaling `e(lam) = e_base + lam • e_dir` keeps `e^{(j)}` and `ζ_2 = 0` fixed
    -- while making the 3 other `ζ`'s linear in `lam`! If `topBForm d₁ d₂ (slopes) ≠ 0`, then `∃ lam, W_B(U_j) ≠ 0`!
    have hscale_ne (j : Fin 5) (hj : j = (2 : Fin 5).succAbove q)
        (eb ed : Fin 6 → K) (hmiss : ∀ k : Fin 6, faceW2 (starEtaC 2 (fun i ↦ eb i + ed i) 0) j k = faceW2 (starEtaC 2 eb 0) j k ∧
          ∀ lam : K, faceW2 (starEtaC 2 (fun i ↦ eb i + lam * ed i) 0) j k = faceW2 (starEtaC 2 eb 0) j k)
        (sl y0 : Fin 4 → K)
        (hζ_lin : ∀ lam : K, ∀ r : Fin 4,
          -topBForm c₁ c₂ (fun a ↦ starEtaC 2 (fun i ↦ eb i + lam * ed i) 0
            (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s = lam * sl r + y0 r)
        (htb_ne : topBForm d₁ d₂ sl ≠ 0) :
        ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t ∧
          let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC 2 e t (miss2Vert m (m.succAbove r))) / s
          eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
            (fun r ↦ ζ (((2 : Fin 5).succAbove q).succAbove r))) W_B ≠ 0 := by
      obtain ⟨a₁, a₀, hquad⟩ := hWB_quad (faceW2 (starEtaC 2 eb 0) j) sl y0
      let p : Polynomial K := Polynomial.C (topBForm d₁ d₂ sl) * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
      have hp_ne : p ≠ 0 := by
        intro h0
        have hc2 := congrArg (fun f : Polynomial K ↦ f.coeff 2) h0
        simp [p, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc2
        exact htb_ne hc2
      obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset p.roots.toFinset
      refine ⟨fun i ↦ eb i + lam * ed i, 0, nullPlane_const c₁ c₂ 0 q, ?_⟩
      dsimp only; rw [← hj]
      have hf : faceW2 (starEtaC 2 (fun i ↦ eb i + lam * ed i) 0) j = faceW2 (starEtaC 2 eb 0) j :=
        funext fun k ↦ (hmiss k).2 lam
      have hz : (fun r : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 (fun i ↦ eb i + lam * ed i) 0
          (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s) = fun r ↦ lam * sl r + y0 r :=
        funext fun r ↦ hζ_lin lam r
      rw [hf, hz, hquad lam]
      intro h0; apply hlam
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
      simp [p, h0]
    -- Helper: pick `u, v, w ∈ K` avoiding 3 linear forms (each nonzero since `hc : c₁ ≠ 0 ∨ c₂ ≠ 0`)!
    have hex_3lin (L₁ L₂ L₃ : MvPolynomial (Fin 3) K) (h1 : L₁ ≠ 0) (h2 : L₂ ≠ 0) (h3 : L₃ ≠ 0) :
        ∃ x : Fin 3 → K, eval x L₁ ≠ 0 ∧ eval x L₂ ≠ 0 ∧ eval x L₃ ≠ 0 := by
      obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)
      rw [map_mul, map_mul] at hx
      exact ⟨x, left_ne_zero_of_mul (left_ne_zero_of_mul hx), right_ne_zero_of_mul (left_ne_zero_of_mul hx), right_ne_zero_of_mul hx⟩
    -- Helper: for any 3 nonzero scalars `p₁, p₂, p₃`, pick `(a₁, a₂, a₃)` so `topBForm d₁ d₂` with 0 in one slot is nonzero!
    have hex_topB_slot (slot : Fin 4) (p₁ p₂ p₃ : K) (hp1 : p₁ ≠ 0) (hp2 : p₂ ≠ 0) (hp3 : p₃ ≠ 0) :
        ∃ a₁ a₂ a₃ : K,
          let v : Fin 4 → K :=
            match slot with
            | 0 => ![0, a₁ * p₁, a₂ * p₂, a₃ * p₃]
            | 1 => ![a₁ * p₁, 0, a₂ * p₂, a₃ * p₃]
            | 2 => ![a₁ * p₁, a₂ * p₂, 0, a₃ * p₃]
            | 3 => ![a₁ * p₁, a₂ * p₂, a₃ * p₃, 0]
          topBForm d₁ d₂ v ≠ 0 := by
      have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 :=
        (show ∀ s' : Fin 4, s' = 0 ∨ s' = 1 ∨ s' = 2 ∨ s' = 3 by decide) slot
      rcases hsl with rfl | rfl | rfl | rfl
      · by_cases hd1 : d₁ ≠ 0
        · refine ⟨0, 1, 1, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![0, 0 * p₁, 1 * p₂, 1 * p₃] = d₁ * p₂ * p₃ by simp [topBForm]; ring]
          exact mul_ne_zero (mul_ne_zero hd1 hp2) hp3
        · push Not at hd1; have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
          refine ⟨1, 0, 1, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![0, 1 * p₁, 0 * p₂, 1 * p₃] = d₂ * p₁ * p₃ by simp [topBForm, hd1]; ring]
          exact mul_ne_zero (mul_ne_zero hd2 hp1) hp3
      · by_cases hd1 : d₁ ≠ 0
        · refine ⟨0, 1, 1, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![0 * p₁, 0, 1 * p₂, 1 * p₃] = d₁ * p₂ * p₃ by simp [topBForm]; ring]
          exact mul_ne_zero (mul_ne_zero hd1 hp2) hp3
        · push Not at hd1; have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
          refine ⟨1, 1, 0, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![1 * p₁, 0, 1 * p₂, 0 * p₃] = d₂ * p₁ * p₂ by simp [topBForm, hd1]; ring]
          exact mul_ne_zero (mul_ne_zero hd2 hp1) hp2
      · by_cases hd1 : d₁ ≠ 0
        · refine ⟨1, 1, 0, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![1 * p₁, 1 * p₂, 0, 0 * p₃] = d₁ * p₁ * p₂ by simp [topBForm]; ring]
          exact mul_ne_zero (mul_ne_zero hd1 hp1) hp2
        · push Not at hd1; have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
          refine ⟨0, 1, 1, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![0 * p₁, 1 * p₂, 0, 1 * p₃] = d₂ * p₂ * p₃ by simp [topBForm, hd1]; ring]
          exact mul_ne_zero (mul_ne_zero hd2 hp2) hp3
      · by_cases hd1 : d₁ ≠ 0
        · refine ⟨1, 1, 0, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![1 * p₁, 1 * p₂, 0 * p₃, 0] = d₁ * p₁ * p₂ by simp [topBForm]; ring]
          exact mul_ne_zero (mul_ne_zero hd1 hp1) hp2
        · push Not at hd1; have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
          refine ⟨1, 0, 1, ?_⟩; dsimp only
          rw [show topBForm d₁ d₂ ![1 * p₁, 0 * p₂, 1 * p₃, 0] = d₂ * p₁ * p₃ by simp [topBForm, hd1]; ring]
          exact mul_ne_zero (mul_ne_zero hd2 hp1) hp3
    have hlin3_ne (α β : K) (i j' : Fin 3) (hij : i ≠ j') (h : α ≠ 0 ∨ β ≠ 0) :
        (C α * X i + C β * X j' : MvPolynomial (Fin 3) K) ≠ 0 := by
      intro h0
      have hi := congrArg (eval (update (0 : Fin 3 → K) i 1)) h0
      have hj' := congrArg (eval (update (0 : Fin 3 → K) j' 1)) h0
      simp [update, hij, hij.symm] at hi hj'
      exact h.elim (fun hα ↦ hα hi) (fun hβ ↦ hβ hj')
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    rcases hq_cases with rfl | rfl | rfl | rfl
    · -- `q = 0 (j = 0)`: missing `e_3, e_4, e_5`; present `e_0, e_1, e_2`!
      -- Slopes at `t = 0`: `e_5 ↦ ((c₁+c₂) e_1 - c₂ e_2)/s` (slot 0), `ζ_2 = 0` (slot 1),
      -- `e_4 ↦ ((c₁+c₂) e_0 - c₁ e_2)/s` (slot 2), `e_3 ↦ ((c₁+c₂) e_0 - c₁ e_1)/s` (slot 3)!
      have hne1 : (C (c₁ + c₂) * X 1 + C (-c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (c₁ + c₂) (-c₂) 1 2 (by decide) (by
          by_cases h2 : c₂ ≠ 0
          · exact Or.inr (neg_ne_zero.mpr h2)
          · push Not at h2; exact Or.inl (by rw [h2, add_zero]; exact hc.resolve_right (by simp [h2])))
      have hne2 : (C (c₁ + c₂) * X 0 + C (-c₁) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (c₁ + c₂) (-c₁) 0 2 (by decide) (by
          by_cases h1 : c₁ ≠ 0
          · exact Or.inr (neg_ne_zero.mpr h1)
          · push Not at h1; exact Or.inl (by rw [h1, zero_add]; exact hc.resolve_left (by simp [h1])))
      have hne3 : (C (c₁ + c₂) * X 0 + C (-c₁) * X 1 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (c₁ + c₂) (-c₁) 0 1 (by decide) (by
          by_cases h1 : c₁ ≠ 0
          · exact Or.inr (neg_ne_zero.mpr h1)
          · push Not at h1; exact Or.inl (by rw [h1, zero_add]; exact hc.resolve_left (by simp [h1])))
      obtain ⟨x, hx1, hx2, hx3⟩ := hex_3lin _ _ _ hne1 hne2 hne3
      simp only [map_add, map_mul, eval_C, eval_X] at hx1 hx2 hx3
      obtain ⟨a₁, a₂, a₃, htb⟩ := hex_topB_slot 1
        (((c₁ + c₂) * x 1 - c₂ * x 2) / s) (((c₁ + c₂) * x 0 - c₁ * x 2) / s) (((c₁ + c₂) * x 0 - c₁ * x 1) / s)
        (div_ne_zero (fun h0 ↦ hx1 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx2 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx3 (by linear_combination h0)) hs)
      refine hscale_ne 0 (by decide) ![x 0, x 1, x 2, 0, 0, 0] ![0, 0, 0, a₃, a₂, a₁] ?_
        ![a₁ * (((c₁ + c₂) * x 1 - c₂ * x 2) / s), 0, a₂ * (((c₁ + c₂) * x 0 - c₁ * x 2) / s), a₃ * (((c₁ + c₂) * x 0 - c₁ * x 1) / s)]
        ![-c₁ * x 2 * x 1 / s, 0, -c₂ * x 2 * x 0 / s, -c₂ * x 1 * x 0 / s] ?_ htb
      · intro k
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.1
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
          (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
        refine ⟨?_, fun lam ↦ ?_⟩ <;> (unfold faceW2 starEtaC; rw [htab]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · intro lam r
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
          (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
        rcases hr with rfl | rfl | rfl | rfl
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, x 1, x 2, 0, 0, 0] : Fin 6 → K) i + lam * (![0, 0, 0, a₃, a₂, a₁] : Fin 6 → K) i) 0).2 1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s = _
          rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, x 1, x 2, 0, 0, 0] : Fin 6 → K) i + lam * (![0, 0, 0, a₃, a₂, a₁] : Fin 6 → K) i) 0).1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s = _
          rw [h]; simp [topBForm]
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, x 1, x 2, 0, 0, 0] : Fin 6 → K) i + lam * (![0, 0, 0, a₃, a₂, a₁] : Fin 6 → K) i) 0).2 2
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s = _
          rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, x 1, x 2, 0, 0, 0] : Fin 6 → K) i + lam * (![0, 0, 0, a₃, a₂, a₁] : Fin 6 → K) i) 0).2 3
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s = _
          rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
    · -- `q = 1 (j = 1)`: missing `e_1, e_2, e_5`; present `e_0, e_3, e_4`!
      have hne1 : (C (c₁ + c₂) * X 1 + C (-c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (c₁ + c₂) (-c₂) 1 2 (by decide) (by
          by_cases h2 : c₂ ≠ 0
          · exact Or.inr (neg_ne_zero.mpr h2)
          · push Not at h2; exact Or.inl (by rw [h2, add_zero]; exact hc.resolve_right (by simp [h2])))
      have hne2 : (C (-c₂) * X 0 + C (-c₁) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₂) (-c₁) 0 2 (by decide) (hc.elim (fun h ↦ Or.inr (neg_ne_zero.mpr h)) (fun h ↦ Or.inl (neg_ne_zero.mpr h)))
      have hne3 : (C (-c₂) * X 0 + C (-c₁) * X 1 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₂) (-c₁) 0 1 (by decide) (hc.elim (fun h ↦ Or.inr (neg_ne_zero.mpr h)) (fun h ↦ Or.inl (neg_ne_zero.mpr h)))
      obtain ⟨x, hx1, hx2, hx3⟩ := hex_3lin _ _ _ hne1 hne2 hne3
      simp only [map_add, map_mul, eval_C, eval_X] at hx1 hx2 hx3
      obtain ⟨a₁, a₂, a₃, htb⟩ := hex_topB_slot 1
        (((c₁ + c₂) * x 1 - c₂ * x 2) / s) ((-c₂ * x 0 - c₁ * x 2) / s) ((-c₂ * x 0 - c₁ * x 1) / s)
        (div_ne_zero (fun h0 ↦ hx1 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx2 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx3 (by linear_combination h0)) hs)
      refine hscale_ne 1 (by decide) ![x 0, 0, 0, x 1, x 2, 0] ![0, a₃, a₂, 0, 0, a₁] ?_
        ![a₁ * (((c₁ + c₂) * x 1 - c₂ * x 2) / s), 0, a₂ * ((-c₂ * x 0 - c₁ * x 2) / s), a₃ * ((-c₂ * x 0 - c₁ * x 1) / s)]
        ![-c₁ * x 2 * x 1 / s, 0, (c₁ + c₂) * x 2 * x 0 / s, (c₁ + c₂) * x 1 * x 0 / s] ?_ htb
      · intro k
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.1
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
          (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
        refine ⟨?_, fun lam ↦ ?_⟩ <;> (unfold faceW2 starEtaC; rw [htab]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · intro lam r
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
          (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
        rcases hr with rfl | rfl | rfl | rfl
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, 0, 0, x 1, x 2, 0] : Fin 6 → K) i + lam * (![0, a₃, a₂, 0, 0, a₁] : Fin 6 → K) i) 0).2 0
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 0 ((0 : Fin 5).succAbove a))) / s = _
          rw [show (0 : Fin 5) = (2 : Fin 5).succAbove 0 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, 0, 0, x 1, x 2, 0] : Fin 6 → K) i + lam * (![0, a₃, a₂, 0, 0, a₁] : Fin 6 → K) i) 0).1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s = _
          rw [h]; simp [topBForm]
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, 0, 0, x 1, x 2, 0] : Fin 6 → K) i + lam * (![0, a₃, a₂, 0, 0, a₁] : Fin 6 → K) i) 0).2 2
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s = _
          rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![x 0, 0, 0, x 1, x 2, 0] : Fin 6 → K) i + lam * (![0, a₃, a₂, 0, 0, a₁] : Fin 6 → K) i) 0).2 3
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s = _
          rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
    · -- `q = 2 (j = 3)`: missing `e_0, e_2, e_4`; present `e_1, e_3, e_5`!
      have hne1 : (C (-c₁) * X 1 + C (-c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₁) (-c₂) 1 2 (by decide) (hc.elim (fun h ↦ Or.inl (neg_ne_zero.mpr h)) (fun h ↦ Or.inr (neg_ne_zero.mpr h)))
      have hne2 : (C (-c₁) * X 0 + C (-c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₁) (-c₂) 0 2 (by decide) (hc.elim (fun h ↦ Or.inl (neg_ne_zero.mpr h)) (fun h ↦ Or.inr (neg_ne_zero.mpr h)))
      have hne3 : (C (-c₂) * X 0 + C (c₁ + c₂) * X 1 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₂) (c₁ + c₂) 0 1 (by decide) (by
          by_cases h2 : c₂ ≠ 0
          · exact Or.inl (neg_ne_zero.mpr h2)
          · push Not at h2; exact Or.inr (by rw [h2, add_zero]; exact hc.resolve_right (by simp [h2])))
      obtain ⟨x, hx1, hx2, hx3⟩ := hex_3lin _ _ _ hne1 hne2 hne3
      simp only [map_add, map_mul, eval_C, eval_X] at hx1 hx2 hx3
      obtain ⟨a₁, a₂, a₃, htb⟩ := hex_topB_slot 2
        ((-c₁ * x 1 - c₂ * x 2) / s) ((-c₁ * x 0 - c₂ * x 2) / s) ((-c₂ * x 0 + (c₁ + c₂) * x 1) / s)
        (div_ne_zero (fun h0 ↦ hx1 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx2 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx3 (by linear_combination h0)) hs)
      refine hscale_ne 3 (by decide) ![0, x 0, 0, x 1, 0, x 2] ![a₃, 0, a₂, 0, a₁, 0] ?_
        ![a₁ * ((-c₁ * x 1 - c₂ * x 2) / s), a₂ * ((-c₁ * x 0 - c₂ * x 2) / s), 0, a₃ * ((-c₂ * x 0 + (c₁ + c₂) * x 1) / s)]
        ![(c₁ + c₂) * x 2 * x 1 / s, (c₁ + c₂) * x 2 * x 0 / s, 0, -c₁ * x 1 * x 0 / s] ?_ htb
      · intro k
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.2.1
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
          (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
        refine ⟨?_, fun lam ↦ ?_⟩ <;> (unfold faceW2 starEtaC; rw [htab]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · intro lam r
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
          (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
        rcases hr with rfl | rfl | rfl | rfl
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, x 0, 0, x 1, 0, x 2] : Fin 6 → K) i + lam * (![a₃, 0, a₂, 0, a₁, 0] : Fin 6 → K) i) 0).2 0
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 0 ((0 : Fin 5).succAbove a))) / s = _
          rw [show (0 : Fin 5) = (2 : Fin 5).succAbove 0 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, x 0, 0, x 1, 0, x 2] : Fin 6 → K) i + lam * (![a₃, 0, a₂, 0, a₁, 0] : Fin 6 → K) i) 0).2 1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s = _
          rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, x 0, 0, x 1, 0, x 2] : Fin 6 → K) i + lam * (![a₃, 0, a₂, 0, a₁, 0] : Fin 6 → K) i) 0).1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s = _
          rw [h]; simp [topBForm]
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, x 0, 0, x 1, 0, x 2] : Fin 6 → K) i + lam * (![a₃, 0, a₂, 0, a₁, 0] : Fin 6 → K) i) 0).2 3
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s = _
          rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
    · -- `q = 3 (j = 4)`: missing `e_0, e_1, e_3`; present `e_2, e_4, e_5`!
      have hne1 : (C (-c₁) * X 1 + C (c₁ + c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₁) (c₁ + c₂) 1 2 (by decide) (by
          by_cases h1 : c₁ ≠ 0
          · exact Or.inl (neg_ne_zero.mpr h1)
          · push Not at h1; exact Or.inr (by rw [h1, zero_add]; exact hc.resolve_left (by simp [h1])))
      have hne2 : (C (-c₁) * X 0 + C (c₁ + c₂) * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₁) (c₁ + c₂) 0 2 (by decide) (by
          by_cases h1 : c₁ ≠ 0
          · exact Or.inl (neg_ne_zero.mpr h1)
          · push Not at h1; exact Or.inr (by rw [h1, zero_add]; exact hc.resolve_left (by simp [h1])))
      have hne3 : (C (-c₂) * X 0 + C (c₁ + c₂) * X 1 : MvPolynomial (Fin 3) K) ≠ 0 :=
        hlin3_ne (-c₂) (c₁ + c₂) 0 1 (by decide) (by
          by_cases h2 : c₂ ≠ 0
          · exact Or.inl (neg_ne_zero.mpr h2)
          · push Not at h2; exact Or.inr (by rw [h2, add_zero]; exact hc.resolve_right (by simp [h2])))
      obtain ⟨x, hx1, hx2, hx3⟩ := hex_3lin _ _ _ hne1 hne2 hne3
      simp only [map_add, map_mul, eval_C, eval_X] at hx1 hx2 hx3
      obtain ⟨a₁, a₂, a₃, htb⟩ := hex_topB_slot 2
        ((-c₁ * x 1 + (c₁ + c₂) * x 2) / s) ((-c₁ * x 0 + (c₁ + c₂) * x 2) / s) ((-c₂ * x 0 + (c₁ + c₂) * x 1) / s)
        (div_ne_zero (fun h0 ↦ hx1 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx2 (by linear_combination h0)) hs) (div_ne_zero (fun h0 ↦ hx3 (by linear_combination h0)) hs)
      refine hscale_ne 4 (by decide) ![0, 0, x 0, 0, x 1, x 2] ![a₃, a₂, 0, a₁, 0, 0] ?_
        ![a₁ * ((-c₁ * x 1 + (c₁ + c₂) * x 2) / s), a₂ * ((-c₁ * x 0 + (c₁ + c₂) * x 2) / s), 0, a₃ * ((-c₂ * x 0 + (c₁ + c₂) * x 1) / s)]
        ![-c₂ * x 2 * x 1 / s, -c₂ * x 2 * x 0 / s, 0, -c₁ * x 1 * x 0 / s] ?_ htb
      · intro k
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.2.2
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
          (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
        refine ⟨?_, fun lam ↦ ?_⟩ <;> (unfold faceW2 starEtaC; rw [htab]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · intro lam r
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
          (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
        rcases hr with rfl | rfl | rfl | rfl
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, 0, x 0, 0, x 1, x 2] : Fin 6 → K) i + lam * (![a₃, a₂, 0, a₁, 0, 0] : Fin 6 → K) i) 0).2 0
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 0 ((0 : Fin 5).succAbove a))) / s = _
          rw [show (0 : Fin 5) = (2 : Fin 5).succAbove 0 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, 0, x 0, 0, x 1, x 2] : Fin 6 → K) i + lam * (![a₃, a₂, 0, a₁, 0, 0] : Fin 6 → K) i) 0).2 1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s = _
          rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, 0, x 0, 0, x 1, x 2] : Fin 6 → K) i + lam * (![a₃, a₂, 0, a₁, 0, 0] : Fin 6 → K) i) 0).1
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s = _
          rw [h]; simp [topBForm]
        · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ (fun i ↦ (![0, 0, x 0, 0, x 1, x 2] : Fin 6 → K) i + lam * (![a₃, a₂, 0, a₁, 0, 0] : Fin 6 → K) i) 0).2 2
          change -topBForm c₁ c₂ (fun a ↦ starEtaC 2 _ 0 (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s = _
          rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starCPolyC]; field_simp [hs]; ring
  -- Discharge (H2) for `ic = 2`: `∃ e u, W_B(e, ζ^{(2)}(e, fun _ ↦ u)) ≠ 0`!
  have hH2 : ∃ (e : Fin 6 → K) (t₀ : Fin 4 → K), (∀ q : Fin 4, nullPlane c₁ c₂ q t₀) ∧
      topBForm c₁ c₂ t₀ = 0 ∧
      eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t₀ r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B ≠ 0 := by
    -- Pick `e` so `topBForm d₁ d₂ (L_0(e)/s, L_1(e)/s, L_2(e)/s, L_3(e)/s) ≠ 0` (at one of `e_5, e_4, e_2, e_3` basis vectors)!
    have hex_e : ∃ e : Fin 6 → K, topBForm d₁ d₂ (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r) / s) ≠ 0 := by
      have h5 : topBForm d₁ d₂ (fun r ↦ eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) / s) = c₁ ^ 2 * d₁ / s ^ 2 := by
        simp [topBForm, starLPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
      have h4 : topBForm d₁ d₂ (fun r ↦ eval (![0, 0, 0, 0, 1, 0] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) / s) = -(c₂ * d₂ * (c₁ + c₂)) / s ^ 2 := by
        simp [topBForm, starLPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
      have h2 : topBForm d₁ d₂ (fun r ↦ eval (![0, 0, 1, 0, 0, 0] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) / s) = -((c₁ + c₂) ^ 2 * (d₁ + d₂)) / s ^ 2 := by
        simp [topBForm, starLPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
      have h3 : topBForm d₁ d₂ (fun r ↦ eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) / s) = -(c₂ ^ 2 * (d₁ + d₂)) / s ^ 2 := by
        simp [topBForm, starLPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
      have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
      by_cases hc1 : c₁ = 0
      · have hc2 : c₂ ≠ 0 := hc.resolve_left (fun h ↦ h hc1)
        by_cases hd2 : d₂ = 0
        · have hd1 : d₁ ≠ 0 := hd.resolve_right (fun h ↦ h hd2)
          refine ⟨![0, 0, 0, 1, 0, 0], ?_⟩; rw [h3, hd2, add_zero]
          exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc2) hd1)) hs2
        · refine ⟨![0, 0, 0, 0, 1, 0], ?_⟩; rw [h4, hc1, zero_add]
          exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc2 hd2) hc2)) hs2
      · by_cases hd1 : d₁ ≠ 0
        · refine ⟨![0, 0, 0, 0, 0, 1], ?_⟩; rw [h5]
          exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hc1) hd1) hs2
        · push Not at hd1; have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
          by_cases hc12 : c₁ + c₂ ≠ 0
          · refine ⟨![0, 0, 1, 0, 0, 0], ?_⟩; rw [h2, hd1, zero_add]
            exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc12) hd2)) hs2
          · push Not at hc12
            have hc2 : c₂ ≠ 0 := fun h2' ↦ hc1 (by linear_combination hc12 - h2')
            refine ⟨![0, 0, 0, 1, 0, 0], ?_⟩; rw [h3, hd1, zero_add]
            exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc2) hd2)) hs2
    obtain ⟨e, he⟩ := hex_e
    obtain ⟨a₁, a₀, hquad⟩ := hWB_quad e (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r) / s)
      (fun r ↦ eval e (starCPolyC 2 c₁ c₂ r) / s)
    let p : Polynomial K := Polynomial.C (topBForm d₁ d₂ (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r) / s)) * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
    have hp_ne : p ≠ 0 := by
      intro h0
      have hc2 := congrArg (fun f : Polynomial K ↦ f.coeff 2) h0
      simp [p, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc2
      exact he hc2
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset p.roots.toFinset
    refine ⟨e, fun _ ↦ u, fun q ↦ nullPlane_const c₁ c₂ u q, by simp [topBForm]; ring, ?_⟩
    have harg : (fun r : Fin 4 ↦ (eval e (starLPolyC 2 c₁ c₂ r) * u + eval e (starCPolyC 2 c₁ c₂ r)) / s) =
        fun r ↦ u * (eval e (starLPolyC 2 c₁ c₂ r) / s) + eval e (starCPolyC 2 c₁ c₂ r) / s := by
      funext r; ring
    rw [harg, hquad u]
    intro h0; apply hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    simp [p, h0]
  -- Apply `span_two_on_good_center` at `ic = 2`!
  obtain ⟨openE, hopenE_ne, hspan⟩ := span_two_on_good_center (Or.inr (Or.inl rfl)) hc hs hWB_ma hWR_ma hcross hH1 hH2
  -- Extract the exact `(a, b)` mixed `t`-difference relation on `openE` (now including `α * d_{ab}`!):
  have hmix_val (e : Fin 6 → K) (he : eval e openE ≠ 0) (α β : K)
      (hβ : ∀ t : Fin 4 → K,
        let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s
        eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t)
      (a b : Fin 4) (hab : a ≠ b) :
      (eval e (starLPolyC 2 c₁ c₂ a) / s) * (eval e (starLPolyC 2 c₁ c₂ b) / s) *
        (eval e (y2CoeffPoly a b W_R) - α * (topBForm d₁ d₂ (update (update 0 a 1) b 1) -
          topBForm d₁ d₂ (update 0 a 1) - topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0)) =
      β * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
        topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
    obtain ⟨hL_e, _⟩ := hspan e he
    -- First show `eval (vec23 e z) (∂_{y_a} ∂_{y_b} W_R)` is independent of `z` (equals `eval e (y2CoeffPoly a b W_R)`):
    have hconst (t₀ : Fin 4 → K) :
        (eval e (starLPolyC 2 c₁ c₂ a) / s) * (eval e (starLPolyC 2 c₁ c₂ b) / s) *
          (eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t₀ r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
            (pderiv (lagW3 a) (pderiv (lagW3 b) W_R)) -
            α * (topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
              topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0)) =
        β * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
          topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
      let C' : Fin 4 → K := fun r ↦ eval e (starLPolyC 2 c₁ c₂ r) * t₀ r + eval e (starCPolyC 2 c₁ c₂ r)
      have hR := mixed_diff_t_vec23 hWR_ma e (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r)) C' s a b hab
      have hB := mixed_diff_t_vec23 hWB_ma e (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r)) C' s a b hab
      rw [hWB_y2_const a b hab] at hB
      dsimp only [C'] at hR hB
      have hsh (F : MvPolynomial (Vertex 4) K) (t : Fin 4 → K) :
          eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r +
            (eval e (starLPolyC 2 c₁ c₂ r) * t₀ r + eval e (starCPolyC 2 c₁ c₂ r))) / s)) F =
          eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * (t r + t₀ r) + eval e (starCPolyC 2 c₁ c₂ r)) / s)) F := by
        congr 2; funext v; unfold vec23; split_ifs <;> try rfl
        ring
      rw [hsh, hsh, hsh, hsh] at hR hB
      have htb_shift :
          topBForm c₁ c₂ (fun r ↦ update (update (0 : Fin 4 → K) a 1) b 1 r + t₀ r) -
          topBForm c₁ c₂ (fun r ↦ update (0 : Fin 4 → K) a 1 r + t₀ r) -
          topBForm c₁ c₂ (fun r ↦ update (0 : Fin 4 → K) b 1 r + t₀ r) +
          topBForm c₁ c₂ (fun r ↦ (0 : Fin 4 → K) r + t₀ r) =
          topBForm c₁ c₂ (update (update (0 : Fin 4 → K) a 1) b 1) - topBForm c₁ c₂ (update (0 : Fin 4 → K) a 1) -
          topBForm c₁ c₂ (update (0 : Fin 4 → K) b 1) + topBForm c₁ c₂ (0 : Fin 4 → K) := by
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
          (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) a
        have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 :=
          (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) b
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hab | (simp [topBForm, update]; ring)
      have hsub : (eval e (starLPolyC 2 c₁ c₂ a) / s) * (eval e (starLPolyC 2 c₁ c₂ b) / s) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t₀ r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
            (pderiv (lagW3 a) (pderiv (lagW3 b) W_R)) -
          α * ((eval e (starLPolyC 2 c₁ c₂ a) / s) * (eval e (starLPolyC 2 c₁ c₂ b) / s) *
            (topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
              topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0)) =
          β * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
            topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
        rw [← hR, ← hB, hβ, hβ, hβ, hβ]; linear_combination β * htb_shift
      linear_combination hsub
    let tz : Fin 4 → K := fun r ↦ (-eval e (starCPolyC 2 c₁ c₂ r)) / eval e (starLPolyC 2 c₁ c₂ r)
    have hzz : (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * tz r + eval e (starCPolyC 2 c₁ c₂ r)) / s) = 0 := by
      funext r; dsimp only [tz]; rw [mul_div_cancel₀ _ (hL_e r)]; simp
    have h0 := hconst tz; rwa [hzz, ← eval_y2CoeffPoly] at h0
  -- Helper: prove `∃ Q_open : MvPolynomial (Fin 6) K, Q_open ≠ 0 ∧ ∀ e, eval e Q_open ≠ 0 → β = 0`!
  have hβ_zero_open : ∃ Q_open : MvPolynomial (Fin 6) K, Q_open ≠ 0 ∧
      ∀ e : Fin 6 → K, eval e Q_open ≠ 0 →
        eval e openE ≠ 0 ∧
        ∃ α : K, ∀ y : Fin 4 → K, eval (vec23 e y) W_R = α * eval (vec23 e y) W_B := by
    -- Helper: from `B0, R0` with `deg_k = 0` and `B0 * R_ab - d * R0 = 0` on `openE` → kill `β`!
    have hdeg_L01_5 (hc1 : c₁ ≠ 0) :
        (starLPolyC 2 c₁ c₂ 0 * starLPolyC 2 c₁ c₂ 1).degreeOf 5 = 2 ∧
        (starLPolyC 2 c₁ c₂ 2 * starLPolyC 2 c₁ c₂ 3).degreeOf 5 = 0 := by
      refine ⟨degreeOf_lin_mul_eq_two (neg_ne_zero.mpr hc1) (neg_ne_zero.mpr hc1) ?_ ?_ ?_ ?_,
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le 5 _ _).trans ?_)⟩
      · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
        refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
          (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
      · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
        refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
          (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
      · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X, Pi.single_apply]
      · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X, Pi.single_apply]
      · have h1 : (starLPolyC 2 c₁ c₂ 2).degreeOf 5 ≤ 0 := by
          unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
          refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
            (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
        have h2 : (starLPolyC 2 c₁ c₂ 3).degreeOf 5 ≤ 0 := by
          unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
          refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
            (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
        omega
    have hdeg_L02_4 (hc1 : c₁ = 0) (hc2 : c₂ ≠ 0) :
        (starLPolyC 2 c₁ c₂ 0 * starLPolyC 2 c₁ c₂ 2).degreeOf 4 = 2 ∧
        (starLPolyC 2 c₁ c₂ 1 * starLPolyC 2 c₁ c₂ 3).degreeOf 4 = 0 := by
      refine ⟨degreeOf_lin_mul_eq_two (α₁ := c₁ + c₂) (α₂ := -c₂) (by rw [hc1, zero_add]; exact hc2) (neg_ne_zero.mpr hc2) ?_ ?_ ?_ ?_,
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le 4 _ _).trans ?_)⟩
      · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
        refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
          (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
      · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
        refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
          (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
      · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X, Pi.single_apply]
      · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X, Pi.single_apply]
      · have h1 : (starLPolyC 2 c₁ c₂ 1).degreeOf 4 ≤ 0 := by
          unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
          refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
            (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
        have h2 : (starLPolyC 2 c₁ c₂ 3).degreeOf 4 ≤ 0 := by
          unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
          refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
            (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
        omega
    -- Helper: once `B0, R0 : MvPolynomial (Fin 6) K` satisfy `B0 ≠ 0`, `∀ e, eval e openE ≠ 0 → eval e R0 = α(e) * eval e B0`
    -- (for the `α` from `hspan`), `B0.degreeOf k = 0` (or `≤ 1` when `R0` is multiaffine and `B0 = C d`!),
    -- and `(B0 * y2CoeffPoly c d W_R - C d_val * R0).degreeOf k ≤ 1`, then `β = 0` on `openE * B0 ≠ 0`!
    have hkill_via_BR (B0 R0 openExtra : MvPolynomial (Fin 6) K) (hB0_ne : B0 ≠ 0) (hopenExtra_ne : openExtra ≠ 0)
        (a b c d' : Fin 4) (hab : a ≠ b) (hcd : c ≠ d') (k : Fin 6) (d_val c_val : K) (hc_val : c_val ≠ 0)
        (hd_ab : topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
          topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0 = d_val)
        (hd_cd : topBForm d₁ d₂ (update (update 0 c 1) d' 1) - topBForm d₁ d₂ (update 0 c 1) -
          topBForm d₁ d₂ (update 0 d' 1) + topBForm d₁ d₂ 0 = d_val)
        (hc_ab : topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
          topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0 = c_val)
        (hc_cd : topBForm c₁ c₂ (update (update 0 c 1) d' 1) - topBForm c₁ c₂ (update 0 c 1) -
          topBForm c₁ c₂ (update 0 d' 1) + topBForm c₁ c₂ 0 = c_val)
        (hP2 : (starLPolyC 2 c₁ c₂ a * starLPolyC 2 c₁ c₂ b).degreeOf k = 2)
        (hQ0 : (starLPolyC 2 c₁ c₂ c * starLPolyC 2 c₁ c₂ d').degreeOf k = 0)
        (hG1 : (B0 * y2CoeffPoly c d' W_R - C d_val * R0).degreeOf k ≤ 1)
        (hBR_rel : ∀ e : Fin 6 → K, eval e openE ≠ 0 → eval e openExtra ≠ 0 → ∀ α β : K,
          (∀ t : Fin 4 → K,
            let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s
            eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t) →
          eval e R0 = α * eval e B0) :
        ∃ Q_open : MvPolynomial (Fin 6) K, Q_open ≠ 0 ∧
          ∀ e : Fin 6 → K, eval e Q_open ≠ 0 →
            eval e openE ≠ 0 ∧
            ∃ α : K, ∀ y : Fin 4 → K, eval (vec23 e y) W_R = α * eval (vec23 e y) W_B := by
      have heq_poly : starLPolyC 2 c₁ c₂ a * starLPolyC 2 c₁ c₂ b * (B0 * y2CoeffPoly a b W_R - C d_val * R0) =
          starLPolyC 2 c₁ c₂ c * starLPolyC 2 c₁ c₂ d' * (B0 * y2CoeffPoly c d' W_R - C d_val * R0) := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hopenE_ne hopenExtra_ne) fun e he ↦ ?_)
        rw [map_mul] at he
        have hoe := left_ne_zero_of_mul he
        have hex := right_ne_zero_of_mul he
        obtain ⟨_, α, β, hβ⟩ := hspan e hoe
        have h1 := hmix_val e hoe α β hβ a b hab; rw [hd_ab, hc_ab] at h1
        have h2 := hmix_val e hoe α β hβ c d' hcd; rw [hd_cd, hc_cd] at h2
        have hrel := hBR_rel e hoe hex α β hβ
        have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
        simp only [map_sub, map_mul, eval_C, hrel]
        have hdiv : (eval e (starLPolyC 2 c₁ c₂ a) * eval e (starLPolyC 2 c₁ c₂ b) *
              (eval e B0 * eval e (y2CoeffPoly a b W_R) - d_val * (α * eval e B0)) -
            eval e (starLPolyC 2 c₁ c₂ c) * eval e (starLPolyC 2 c₁ c₂ d') *
              (eval e B0 * eval e (y2CoeffPoly c d' W_R) - d_val * (α * eval e B0))) / s ^ 2 = 0 := by
          have hsub := h1.trans h2.symm
          field_simp [hs] at hsub ⊢; linear_combination eval e B0 * hsub
        exact (div_eq_zero_iff.mp hdiv).resolve_right hs2
      have hF0 : B0 * y2CoeffPoly a b W_R - C d_val * R0 = 0 :=
        eq_zero_of_deg2_mul_eq_deg0_mul_le1 heq_poly hP2 hQ0 hG1
      refine ⟨openE * openExtra * B0, mul_ne_zero (mul_ne_zero hopenE_ne hopenExtra_ne) hB0_ne, fun e he ↦ ?_⟩
      rw [map_mul, map_mul] at he
      have hoe := left_ne_zero_of_mul (left_ne_zero_of_mul he)
      have hex := right_ne_zero_of_mul (left_ne_zero_of_mul he)
      have hB0e := right_ne_zero_of_mul he
      obtain ⟨hL_e, α, β, hβ⟩ := hspan e hoe
      have h1 := hmix_val e hoe α β hβ a b hab; rw [hd_ab, hc_ab] at h1
      have hrel := hBR_rel e hoe hex α β hβ
      have h0 := congrArg (eval e) hF0
      simp only [map_sub, map_mul, eval_C, map_zero, hrel] at h0
      have hdiff0 : eval e (y2CoeffPoly a b W_R) - α * d_val = 0 :=
        (mul_eq_zero.mp (by linear_combination h0 : eval e B0 * (eval e (y2CoeffPoly a b W_R) - α * d_val) = 0)).resolve_left hB0e
      rw [hdiff0, mul_zero] at h1
      have hβ0 : β = 0 := (mul_eq_zero.mp h1.symm).resolve_right hc_val
      refine ⟨hoe, α, fun y ↦ ?_⟩
      let ty : Fin 4 → K := fun r ↦ (s * y r - eval e (starCPolyC 2 c₁ c₂ r)) / eval e (starLPolyC 2 c₁ c₂ r)
      have hzy : (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * ty r + eval e (starCPolyC 2 c₁ c₂ r)) / s) = y := by
        funext r; dsimp only [ty]; rw [mul_div_cancel₀ _ (hL_e r)]; field_simp [hs]; ring
      have hy := hβ ty; dsimp only at hy; rwa [hzy, hβ0, zero_mul, add_zero] at hy
    -- Helper: 2nd difference on 2 slots `(a, b)` of `vec23 e_*` is nonzero when `topBForm` mixed coeff is nonzero!
    have hex_uv_23 (e_s : Fin 6 → K) (f : K → K → Fin 4 → K)
        (a b : Fin 4) (hab : a ≠ b) (sa sb : K) (hsa : sa ≠ 0) (hsb : sb ≠ 0)
        (hd_ab : topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
          topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0 ≠ 0)
        (hf_a : ∀ u v : K, f u v a = f 2 2 a + sa * (u - 2))
        (hf_b : ∀ u v : K, f u v b = f 2 2 b + sb * (v - 2))
        (hf_other : ∀ r : Fin 4, r ≠ a → r ≠ b → ∀ u v : K, f u v r = f 2 2 r) :
        ∃ u₀ v₀ : K, (u₀ = 2 ∨ u₀ = 3) ∧ (v₀ = 2 ∨ v₀ = 3) ∧ eval (vec23 e_s (f u₀ v₀)) W_B ≠ 0 := by
      have hdiff : eval (vec23 e_s (f 3 3)) W_B - eval (vec23 e_s (f 3 2)) W_B -
          eval (vec23 e_s (f 2 3)) W_B + eval (vec23 e_s (f 2 2)) W_B =
          sa * sb * (topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
            topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0) := by
        have hvec (u v : K) : vec23 e_s (f u v) =
            update (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (u - 2))) (lagW3 b) (f 2 2 b + sb * (v - 2)) := by
          funext w; unfold vec23
          by_cases hwb : w = lagW3 b
          · subst hwb; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw b), lagW3Idx_lagW3_kw, hf_b]
          · rw [update_of_ne hwb]
            by_cases hwa : w = lagW3 a
            · subst hwa; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw a), lagW3Idx_lagW3_kw, hf_a]
            · rw [update_of_ne hwa]
              by_cases h2 : Cube.weight w = 2
              · simp [h2]
              · rw [ite_eq_right h2, ite_eq_right h2]
                by_cases h3 : Cube.weight w = 3
                · rw [ite_eq_left h3, ite_eq_left h3]
                  have hne_a : lagW3Idx w ≠ a := fun h ↦ hwa (by rw [← lagW3_lagW3Idx_kw w h3, h])
                  have hne_b : lagW3Idx w ≠ b := fun h ↦ hwb (by rw [← lagW3_lagW3Idx_kw w h3, h])
                  exact hf_other (lagW3Idx w) hne_a hne_b u v
                · simp [h3]
        have hstep (u : K) : eval (vec23 e_s (f u 3)) W_B - eval (vec23 e_s (f u 2)) W_B =
            sb * eval (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (u - 2))) (pderiv (lagW3 b) W_B) := by
          have hl1 := eval_update_linear_kw (hWB_ma (lagW3 b))
            (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (u - 2))) (f 2 2 b + sb * (3 - 2))
          have hl0 := eval_update_linear_kw (hWB_ma (lagW3 b))
            (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (u - 2))) (f 2 2 b + sb * (2 - 2))
          rw [hvec u 3, hvec u 2, hl1, hl0]
          ring
        have htot : eval (vec23 e_s (f 3 3)) W_B - eval (vec23 e_s (f 3 2)) W_B -
            eval (vec23 e_s (f 2 3)) W_B + eval (vec23 e_s (f 2 2)) W_B =
            sb * (eval (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (3 - 2))) (pderiv (lagW3 b) W_B) -
              eval (update (vec23 e_s (f 2 2)) (lagW3 a) (f 2 2 a + sa * (2 - 2))) (pderiv (lagW3 b) W_B)) := by
          linear_combination hstep 3 - hstep 2
        have hma_b : (pderiv (lagW3 b) W_B).degreeOf (lagW3 a) ≤ 1 := by
          have := hWB_ma (lagW3 a)
          exact (pderiv_degreeOf_le_bt (lagW3 b) (lagW3 a) W_B).trans this
        have hla1 := eval_update_linear_kw hma_b (vec23 e_s (f 2 2)) (f 2 2 a + sa * (3 - 2))
        have hla0 := eval_update_linear_kw hma_b (vec23 e_s (f 2 2)) (f 2 2 a + sa * (2 - 2))
        rw [htot, hla1, hla0]
        rw [hWB_y2_const a b hab]; ring
      by_contra hall; push Not at hall
      have h33 := hall 3 3 (Or.inr rfl) (Or.inr rfl)
      have h32 := hall 3 2 (Or.inr rfl) (Or.inl rfl)
      have h23 := hall 2 3 (Or.inl rfl) (Or.inr rfl)
      have h22 := hall 2 2 (Or.inl rfl) (Or.inl rfl)
      rw [h33, h32, h23, h22] at hdiff
      exact mul_ne_zero (mul_ne_zero hsa hsb) hd_ab (by linear_combination -hdiff)
    -- Now split into 4 cases: `c₁ = 0`, `c₂ = 0`, `c₁ + c₂ = 0`, and nondegenerate (`c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ + c₂ ≠ 0`)!
    by_cases hc1 : c₁ = 0
    · have hc2 : c₂ ≠ 0 := hc.resolve_left (fun h ↦ h hc1)
      by_cases hd1 : d₁ ≠ 0
      · -- `α(e) = R_{01}(e) / d₁` directly!
        refine hkill_via_BR (C d₁) (y2CoeffPoly 0 1 W_R) 1 (by simp [hd1]) one_ne_zero 0 2 1 3 (by decide) (by decide) 4 d₂ c₂ hc2
          (by simp [topBForm, update]) (by simp [topBForm, update])
          (by simp [topBForm, update]) (by simp [topBForm, update])
          (hdeg_L02_4 hc1 hc2).1 (hdeg_L02_4 hc1 hc2).2 ?_ ?_
        · refine (degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)
          · exact (degreeOf_mul_le 4 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 1 3 hWR_ma 4)
          · exact (degreeOf_mul_le 4 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 0 1 hWR_ma 4)
        · intro e he _ α β hβ
          have hm := hmix_val e he α β hβ 0 1 (by decide)
          have hd_01 : topBForm d₁ d₂ (update (update 0 0 1) 1 1) - topBForm d₁ d₂ (update 0 0 1) -
              topBForm d₁ d₂ (update 0 1 1) + topBForm d₁ d₂ 0 = d₁ := by simp [topBForm, update]
          have hc_01 : topBForm c₁ c₂ (update (update 0 0 1) 1 1) - topBForm c₁ c₂ (update 0 0 1) -
              topBForm c₁ c₂ (update 0 1 1) + topBForm c₁ c₂ 0 = 0 := by simp [topBForm, update, hc1]
          rw [hd_01, hc_01, mul_zero, hc1] at hm
          have hL_ne : (eval e (starLPolyC 2 0 c₂ 0) / s) * (eval e (starLPolyC 2 0 c₂ 1) / s) ≠ 0 := by
            obtain ⟨hL_e, _⟩ := hspan e he
            rw [hc1] at hL_e; exact mul_ne_zero (div_ne_zero (hL_e 0) hs) (div_ne_zero (hL_e 1) hs)
          have h0 := (mul_eq_zero.mp hm).resolve_left hL_ne
          rw [eval_C]; linear_combination h0
      · push Not at hd1
        have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
        -- Pick `(u₀, v₀) ∈ {2, 3} × {2, 3}` with `W_B(e_*, z(e_*, ![u₀, u₀, 0, v₀])) ≠ 0` at `e_* = ![0, 0, 0, 1, 0, 0]`!
        obtain ⟨u₀, v₀, hu₀, hv₀, hB2_pt⟩ := hex_uv_23 ![0, 0, 0, 1, 0, 0]
          (fun u v r ↦ (eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) * (![u, u, 0, v] : Fin 4 → K) r +
            eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (starCPolyC 2 c₁ c₂ r)) / s)
          0 3 (by decide) (-c₂ / s) (-c₂ / s) (div_ne_zero (neg_ne_zero.mpr hc2) hs) (div_ne_zero (neg_ne_zero.mpr hc2) hs)
          (by simp [topBForm, update, hd1]; exact hd2)
          (fun u v ↦ by simp [starLPolyC, starCPolyC, hc1]; ring)
          (fun u v ↦ by simp [starLPolyC, starCPolyC, hc1]; ring)
          (fun r hr0 hr3 u v ↦ by
            have hr : r = 1 ∨ r = 2 := (show ∀ r' : Fin 4, r' ≠ 0 → r' ≠ 3 → r' = 1 ∨ r' = 2 by decide) r hr0 hr3
            rcases hr with rfl | rfl <;> simp [starLPolyC, starCPolyC, hc1])
        have hv₀_ne : v₀ ≠ 0 := by rcases hv₀ with rfl | rfl <;> norm_num
        -- Use `j = 0`, `t(e) = ![u₀, u₀, e 0, v₀]`: `U_0` has ZERO `e_4`, `B0 ≠ 0`, AND `B2_0 ≠ 0`!
        let subU0 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
          if Cube.weight v = 2 then
            match w2Idx4 v with
            | 0 => X 0 | 1 => C v₀ | 2 => X 0 | 3 => X 1 | 4 => X 2 | 5 => C u₀
          else if Cube.weight v = 3 then
            match lagW3Idx v with
            | 0 => C (-c₂ / s) * (X 1 - X 2) * (C u₀ - X 5)
            | 1 => 0
            | 2 => 0
            | 3 => C (c₂ / s) * (X 1 - X 3) * (C v₀ - X 0)
          else 0
        let subU2 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
          if Cube.weight v = 2 then X (w2Idx4 v)
          else if Cube.weight v = 3 then
            let r := lagW3Idx v
            let tr : MvPolynomial (Fin 6) K := match r with | 0 => C u₀ | 1 => C u₀ | 2 => X 0 | 3 => C v₀
            C (1 / s) * (starLPolyC 2 c₁ c₂ r * tr + starCPolyC 2 c₁ c₂ r)
          else 0
        let B0 := eval₂ C subU0 W_B
        let R0 := eval₂ C subU0 W_R
        let B2_0 := eval₂ C subU2 W_B
        have hsubU0_eval (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) :
            eval e (eval₂ C subU0 F) =
              eval (vec23 (faceW2 (starEtaC 2 e ![u₀, u₀, e 0, v₀]) 0)
                (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀]
                  (miss2Vert ((0 : Fin 5).succAbove r) (((0 : Fin 5).succAbove r).succAbove a))) / s)) F := by
          rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
          by_cases h2 : Cube.weight v = 2
          · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
            have htab := congrArg (fun f : Fin 6 → _ ↦ f (w2Idx4 v)) starIdxC_faceW2_ic2.1
            unfold faceW2 starEtaC; rw [htab]
            generalize w2Idx4 v = k
            have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
              (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
            rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          · rw [ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
              generalize lagW3Idx v = r
              have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
              rcases hr with rfl | rfl | rfl | rfl
              · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, u₀, e 0, v₀]).2 1
                change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀] (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s
                rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starLPolyC, starCPolyC, hc1]; field_simp [hs]; ring
              · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, u₀, e 0, v₀]).1
                change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀] (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s
                rw [h]; simp [topBForm, hc1]; ring
              · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, u₀, e 0, v₀]).2 2
                change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀] (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s
                rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starLPolyC, starCPolyC, hc1]; field_simp [hs]; ring
              · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, u₀, e 0, v₀]).2 3
                change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀] (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s
                rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starLPolyC, starCPolyC, hc1]; field_simp [hs]; ring
            · simp [subU0, h2, h3]
        have hsubU2_eval (e : Fin 6 → K) :
            eval e B2_0 = eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * (![u₀, u₀, e 0, v₀] : Fin 4 → K) r +
              eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B := by
          dsimp only [B2_0]; rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
          by_cases h2 : Cube.weight v = 2
          · simp [subU2, h2]
          · rw [ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3]; dsimp only [subU2]; rw [ite_eq_right h2, ite_eq_left h3]
              generalize lagW3Idx v = r
              have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
              rcases hr with rfl | rfl | rfl | rfl <;> (simp; ring)
            · simp [subU2, h2, h3]
        have hB2_ne : B2_0 ≠ 0 := by
          intro h0
          have hev := congrArg (eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K)) h0
          rw [map_zero, hsubU2_eval] at hev; exact hB2_pt hev
        have hsubU0_deg4 (F : MvPolynomial (Vertex 4) K) : (eval₂ C subU0 F).degreeOf 4 = 0 := by
          apply Nat.eq_zero_of_le_zero
          conv_lhs => rw [F.as_sum, eval₂_sum]
          refine (degreeOf_sum_le 4 _ _).trans (Finset.sup_le fun d _ ↦ ?_)
          rw [eval₂_monomial, Finsupp.prod]; refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add]
          refine (degreeOf_prod_le 4 _ _).trans ((Finset.sum_le_sum fun v _ ↦ show ((subU0 v) ^ d v).degreeOf 4 ≤ 0 from (degreeOf_pow_le 4 _ _).trans ?_).trans (by simp))
          suffices h0 : (subU0 v).degreeOf 4 = 0 by rw [h0, mul_zero]
          apply Nat.eq_zero_of_le_zero; dsimp only [subU0]
          split_ifs
          · generalize w2Idx4 v = k; fin_cases k <;> simp [degreeOf_X, degreeOf_C]
          · generalize lagW3Idx v = r
            fin_cases r
            · refine (degreeOf_mul_le 4 _ _).trans (le_of_eq (Nat.add_eq_zero.mpr
                ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 4 _ _).trans ?_),
                 Nat.eq_zero_of_le_zero ((degreeOf_sub_le 4 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
              rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 4 _ _).trans (by simp [degreeOf_X])
            · simp
            · simp
            · refine (degreeOf_mul_le 4 _ _).trans (le_of_eq (Nat.add_eq_zero.mpr
                ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 4 _ _).trans ?_),
                 Nat.eq_zero_of_le_zero ((degreeOf_sub_le 4 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
              rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 4 _ _).trans (by simp [degreeOf_X])
          · simp
        have hB0_ne : B0 ≠ 0 := by
          intro h0
          obtain ⟨a₁, a₀, hquad⟩ := hWB_quad ![0, v₀, 0, 0, 1, u₀] ![-c₂ / s, 0, 0, -c₂ * v₀ / s] ![c₂ * u₀ / s, 0, 0, 0]
          have hval (lam : K) : eval (![0, 0, 1, lam, 0, lam] : Fin 6 → K) B0 =
              topBForm d₁ d₂ ![-c₂ / s, 0, 0, -c₂ * v₀ / s] * lam ^ 2 + a₁ * lam + a₀ := by
            rw [← hquad lam]; dsimp only [B0]; rw [eval_eval₂_C_kw]
            congr 2; funext v; unfold vec23
            by_cases h2 : Cube.weight v = 2
            · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
              generalize w2Idx4 v = k; fin_cases k <;> simp
            · rw [ite_eq_right h2]
              by_cases h3 : Cube.weight v = 3
              · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
                generalize lagW3Idx v = r; fin_cases r <;> simp <;> ring
              · simp [subU0, h2, h3]
          let p : Polynomial K := Polynomial.C (topBForm d₁ d₂ ![-c₂ / s, 0, 0, -c₂ * v₀ / s]) * Polynomial.X ^ 2 +
            Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
          have hp0 : p = 0 := Polynomial.funext fun lam ↦ by
            have := congrArg (eval (![0, 0, 1, lam, 0, lam] : Fin 6 → K)) h0
            rw [map_zero, hval] at this; simpa [p] using this
          have hlead := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0
          simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
            Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
            OfNat.one_ne_ofNat, zero_add, add_zero] at hlead
          simp [-mul_eq_zero, -div_eq_zero_iff, topBForm, hd1] at hlead
          exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hd2 (pow_ne_zero 2 hc2)) hv₀_ne)) (pow_ne_zero 2 hs)
            (by field_simp [hs] at hlead ⊢; linear_combination -hlead)
        refine hkill_via_BR B0 R0 B2_0 hB0_ne hB2_ne 0 2 1 3 (by decide) (by decide) 4 d₂ c₂ hc2
          (by simp [topBForm, update]) (by simp [topBForm, update])
          (by simp [topBForm, update]) (by simp [topBForm, update])
          (hdeg_L02_4 hc1 hc2).1 (hdeg_L02_4 hc1 hc2).2 ?_ ?_
        · refine (degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)
          · exact (degreeOf_mul_le 4 _ _).trans (by rw [hsubU0_deg4 W_B, zero_add]; exact degreeOf_y2CoeffPoly_le_one 1 3 hWR_ma 4)
          · exact (degreeOf_mul_le 4 _ _).trans (by rw [degreeOf_C, hsubU0_deg4 W_R]; exact Nat.zero_le 1)
        · intro e _ hB2e α β hβ
          have hcr := hcross (starEtaC 2 e ![u₀, u₀, e 0, v₀]) (starEtaC_w3 2 e ![u₀, u₀, e 0, v₀]) 2 0
          dsimp only at hcr
          rw [faceW2_starEtaC_self] at hcr
          have hz2 : (fun q : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, u₀, e 0, v₀]
              (miss2Vert ((2 : Fin 5).succAbove q) (((2 : Fin 5).succAbove q).succAbove a))) / s) =
              (fun q : Fin 4 ↦ (eval e (starLPolyC 2 c₁ c₂ q) * (![u₀, u₀, e 0, v₀] : Fin 4 → K) q + eval e (starCPolyC 2 c₁ c₂ q)) / s) := by
            funext q; rw [(star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, u₀, e 0, v₀]).2 q]
          rw [hz2, ← hsubU0_eval W_B e, ← hsubU0_eval W_R e] at hcr
          have htb0 : topBForm c₁ c₂ ![u₀, u₀, e 0, v₀] = 0 := by simp [topBForm, hc1]; ring
          have hU2_R := hβ ![u₀, u₀, e 0, v₀]; dsimp only at hU2_R; rw [htb0, mul_zero, add_zero] at hU2_R
          rw [hU2_R, ← hsubU2_eval e] at hcr
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hcr : eval e B2_0 * (eval e R0 - α * eval e B0) = 0)).resolve_left hB2e)
    · by_cases hc2 : c₂ = 0
      · -- `c₂ = 0, c₁ ≠ 0`:
        by_cases hd2 : d₂ ≠ 0
        · refine hkill_via_BR (C d₂) (y2CoeffPoly 0 2 W_R) 1 (by simp [hd2]) one_ne_zero 0 1 2 3 (by decide) (by decide) 5 d₁ c₁ hc1
            (by simp [topBForm, update]) (by simp [topBForm, update])
            (by simp [topBForm, update]) (by simp [topBForm, update])
            (hdeg_L01_5 hc1).1 (hdeg_L01_5 hc1).2 ?_ ?_
          · refine (degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)
            · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 2 3 hWR_ma 5)
            · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 0 2 hWR_ma 5)
          · intro e he _ α β hβ
            have hm := hmix_val e he α β hβ 0 2 (by decide)
            have hd_02 : topBForm d₁ d₂ (update (update 0 0 1) 2 1) - topBForm d₁ d₂ (update 0 0 1) -
                topBForm d₁ d₂ (update 0 2 1) + topBForm d₁ d₂ 0 = d₂ := by simp [topBForm, update]
            have hc_02 : topBForm c₁ c₂ (update (update 0 0 1) 2 1) - topBForm c₁ c₂ (update 0 0 1) -
                topBForm c₁ c₂ (update 0 2 1) + topBForm c₁ c₂ 0 = 0 := by simp [topBForm, update, hc2]
            rw [hd_02, hc_02, mul_zero, hc2] at hm
            have hL_ne : (eval e (starLPolyC 2 c₁ 0 0) / s) * (eval e (starLPolyC 2 c₁ 0 2) / s) ≠ 0 := by
              obtain ⟨hL_e, _⟩ := hspan e he
              rw [hc2] at hL_e; exact mul_ne_zero (div_ne_zero (hL_e 0) hs) (div_ne_zero (hL_e 2) hs)
            have h0 := (mul_eq_zero.mp hm).resolve_left hL_ne
            rw [eval_C]; linear_combination h0
        · push Not at hd2
          have hd1 : d₁ ≠ 0 := hd.resolve_right (by simp [hd2])
          -- Pick `(u₀, v₀) ∈ {2, 3} × {2, 3}` with `W_B(e_*, z(e_*, ![u₀, 1, u₀, v₀])) ≠ 0` at `e_* = ![0, 1, 0, 0, 0, 1]`!
          obtain ⟨u₀, v₀, _, _, hB2_pt⟩ := hex_uv_23 ![0, 1, 0, 0, 0, 1]
            (fun u v r ↦ (eval (![0, 1, 0, 0, 0, 1] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) * (![u, 1, u, v] : Fin 4 → K) r +
              eval (![0, 1, 0, 0, 0, 1] : Fin 6 → K) (starCPolyC 2 c₁ c₂ r)) / s)
            0 3 (by decide) (-c₁ / s) (c₁ / s) (div_ne_zero (neg_ne_zero.mpr hc1) hs) (div_ne_zero hc1 hs)
            (by simp [topBForm, update, hd2]; exact hd1)
            (fun u v ↦ by simp [starLPolyC, starCPolyC, hc2]; ring)
            (fun u v ↦ by simp [starLPolyC, starCPolyC, hc2]; ring)
            (fun r hr0 hr3 u v ↦ by
              have hr : r = 1 ∨ r = 2 := (show ∀ r' : Fin 4, r' ≠ 0 → r' ≠ 3 → r' = 1 ∨ r' = 2 by decide) r hr0 hr3
              rcases hr with rfl | rfl <;> simp [starLPolyC, starCPolyC, hc2])
          -- Use `j = 0`, `t(e) = ![u₀, e 1, u₀, v₀]`: `U_0` has ZERO `e_5`, `B0 ≠ 0`, AND `B2_0 ≠ 0`!
          let subU0 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
            if Cube.weight v = 2 then
              match w2Idx4 v with
              | 0 => X 0 | 1 => C v₀ | 2 => C u₀ | 3 => X 1 | 4 => X 2 | 5 => X 1
            else if Cube.weight v = 3 then
              match lagW3Idx v with
              | 0 => 0
              | 1 => 0
              | 2 => C (-c₁ / s) * (X 0 - X 2) * (C u₀ - X 4)
              | 3 => C (-c₁ / s) * (X 0 - X 1) * (C v₀ - X 3)
            else 0
          let subU2 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
            if Cube.weight v = 2 then X (w2Idx4 v)
            else if Cube.weight v = 3 then
              let r := lagW3Idx v
              let tr : MvPolynomial (Fin 6) K := match r with | 0 => C u₀ | 1 => X 1 | 2 => C u₀ | 3 => C v₀
              C (1 / s) * (starLPolyC 2 c₁ c₂ r * tr + starCPolyC 2 c₁ c₂ r)
            else 0
          let B0 := eval₂ C subU0 W_B
          let R0 := eval₂ C subU0 W_R
          let B2_0 := eval₂ C subU2 W_B
          have hsubU0_eval (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) :
              eval e (eval₂ C subU0 F) =
                eval (vec23 (faceW2 (starEtaC 2 e ![u₀, e 1, u₀, v₀]) 0)
                  (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀]
                    (miss2Vert ((0 : Fin 5).succAbove r) (((0 : Fin 5).succAbove r).succAbove a))) / s)) F := by
            rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
            by_cases h2 : Cube.weight v = 2
            · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
              have htab := congrArg (fun f : Fin 6 → _ ↦ f (w2Idx4 v)) starIdxC_faceW2_ic2.1
              unfold faceW2 starEtaC; rw [htab]
              generalize w2Idx4 v = k
              have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
                (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
            · rw [ite_eq_right h2]
              by_cases h3 : Cube.weight v = 3
              · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
                generalize lagW3Idx v = r
                have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                  (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
                rcases hr with rfl | rfl | rfl | rfl
                · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 1, u₀, v₀]).2 1
                  change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀] (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s
                  rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starLPolyC, starCPolyC, hc2]; field_simp [hs]; ring
                · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 1, u₀, v₀]).1
                  change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀] (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s
                  rw [h]; simp [topBForm, hc2]; ring
                · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 1, u₀, v₀]).2 2
                  change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀] (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s
                  rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starLPolyC, starCPolyC, hc2]; field_simp [hs]; ring
                · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 1, u₀, v₀]).2 3
                  change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀] (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s
                  rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starLPolyC, starCPolyC, hc2]; field_simp [hs]; ring
              · simp [subU0, h2, h3]
          have hsubU2_eval (e : Fin 6 → K) :
              eval e B2_0 = eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * (![u₀, e 1, u₀, v₀] : Fin 4 → K) r +
                eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B := by
            dsimp only [B2_0]; rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
            by_cases h2 : Cube.weight v = 2
            · simp [subU2, h2]
            · rw [ite_eq_right h2]
              by_cases h3 : Cube.weight v = 3
              · rw [ite_eq_left h3]; dsimp only [subU2]; rw [ite_eq_right h2, ite_eq_left h3]
                generalize lagW3Idx v = r
                have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                  (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
                rcases hr with rfl | rfl | rfl | rfl <;> (simp; ring)
              · simp [subU2, h2, h3]
          have hB2_ne : B2_0 ≠ 0 := by
            intro h0
            have hev := congrArg (eval (![0, 1, 0, 0, 0, 1] : Fin 6 → K)) h0
            rw [map_zero, hsubU2_eval] at hev; exact hB2_pt hev
          have hsubU0_deg5 (F : MvPolynomial (Vertex 4) K) : (eval₂ C subU0 F).degreeOf 5 = 0 := by
            apply Nat.eq_zero_of_le_zero
            conv_lhs => rw [F.as_sum, eval₂_sum]
            refine (degreeOf_sum_le 5 _ _).trans (Finset.sup_le fun d _ ↦ ?_)
            rw [eval₂_monomial, Finsupp.prod]; refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add]
            refine (degreeOf_prod_le 5 _ _).trans ((Finset.sum_le_sum fun v _ ↦ show ((subU0 v) ^ d v).degreeOf 5 ≤ 0 from (degreeOf_pow_le 5 _ _).trans ?_).trans (by simp))
            suffices h0 : (subU0 v).degreeOf 5 = 0 by rw [h0, mul_zero]
            apply Nat.eq_zero_of_le_zero; dsimp only [subU0]
            split_ifs
            · generalize w2Idx4 v = k; fin_cases k <;> simp [degreeOf_X, degreeOf_C]
            · generalize lagW3Idx v = r
              fin_cases r
              · simp
              · simp
              · refine (degreeOf_mul_le 5 _ _).trans (le_of_eq (Nat.add_eq_zero.mpr
                  ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 5 _ _).trans ?_),
                   Nat.eq_zero_of_le_zero ((degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
                rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_X])
              · refine (degreeOf_mul_le 5 _ _).trans (le_of_eq (Nat.add_eq_zero.mpr
                  ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 5 _ _).trans ?_),
                   Nat.eq_zero_of_le_zero ((degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
                rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_X])
            · simp
          have hB0_ne : B0 ≠ 0 := by
            intro h0
            obtain ⟨a₁, a₀, hquad⟩ := hWB_quad ![0, v₀, u₀, 1, 2, 1] ![0, 0, -2 * c₁ / s, -c₁ / s] ![0, 0, 2 * c₁ * u₀ / s, c₁ * v₀ / s]
            have hval (lam : K) : eval (![0, 1, 2, lam, lam, 0] : Fin 6 → K) B0 =
                topBForm d₁ d₂ ![0, 0, -2 * c₁ / s, -c₁ / s] * lam ^ 2 + a₁ * lam + a₀ := by
              rw [← hquad lam]; dsimp only [B0]; rw [eval_eval₂_C_kw]
              congr 2; funext v; unfold vec23
              by_cases h2 : Cube.weight v = 2
              · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
                generalize w2Idx4 v = k; fin_cases k <;> simp
              · rw [ite_eq_right h2]
                by_cases h3 : Cube.weight v = 3
                · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
                  generalize lagW3Idx v = r; fin_cases r <;> simp <;> ring
                · simp [subU0, h2, h3]
            let p : Polynomial K := Polynomial.C (topBForm d₁ d₂ ![0, 0, -2 * c₁ / s, -c₁ / s]) * Polynomial.X ^ 2 +
              Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
            have hp0 : p = 0 := Polynomial.funext fun lam ↦ by
              have := congrArg (eval (![0, 1, 2, lam, lam, 0] : Fin 6 → K)) h0
              rw [map_zero, hval] at this; simpa [p] using this
            have hlead := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0
            simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
              Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
              OfNat.one_ne_ofNat, zero_add, add_zero] at hlead
            simp [-mul_eq_zero, -div_eq_zero_iff, topBForm, hd2] at hlead
            exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hd1) (pow_ne_zero 2 hc1)) (pow_ne_zero 2 hs)
              (by field_simp [hs] at hlead ⊢; linear_combination hlead)
          refine hkill_via_BR B0 R0 B2_0 hB0_ne hB2_ne 0 1 2 3 (by decide) (by decide) 5 d₁ c₁ hc1
            (by simp [topBForm, update]) (by simp [topBForm, update])
            (by simp [topBForm, update]) (by simp [topBForm, update])
            (hdeg_L01_5 hc1).1 (hdeg_L01_5 hc1).2 ?_ ?_
          · refine (degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)
            · exact (degreeOf_mul_le 5 _ _).trans (by rw [hsubU0_deg5 W_B, zero_add]; exact degreeOf_y2CoeffPoly_le_one 2 3 hWR_ma 5)
            · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, hsubU0_deg5 W_R]; exact Nat.zero_le 1)
          · intro e _ hB2e α β hβ
            have hcr := hcross (starEtaC 2 e ![u₀, e 1, u₀, v₀]) (starEtaC_w3 2 e ![u₀, e 1, u₀, v₀]) 2 0
            dsimp only at hcr
            rw [faceW2_starEtaC_self] at hcr
            have hz2 : (fun q : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 1, u₀, v₀]
                (miss2Vert ((2 : Fin 5).succAbove q) (((2 : Fin 5).succAbove q).succAbove a))) / s) =
                (fun q : Fin 4 ↦ (eval e (starLPolyC 2 c₁ c₂ q) * (![u₀, e 1, u₀, v₀] : Fin 4 → K) q + eval e (starCPolyC 2 c₁ c₂ q)) / s) := by
              funext q; rw [(star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 1, u₀, v₀]).2 q]
            rw [hz2, ← hsubU0_eval W_B e, ← hsubU0_eval W_R e] at hcr
            have htb0 : topBForm c₁ c₂ ![u₀, e 1, u₀, v₀] = 0 := by simp [topBForm, hc2]; ring
            have hU2_R := hβ ![u₀, e 1, u₀, v₀]; dsimp only at hU2_R; rw [htb0, mul_zero, add_zero] at hU2_R
            rw [hU2_R, ← hsubU2_eval e] at hcr
            exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hcr : eval e B2_0 * (eval e R0 - α * eval e B0) = 0)).resolve_left hB2e)
      · by_cases hc12 : c₁ + c₂ = 0
        · by_cases hd12 : d₁ + d₂ ≠ 0
          · refine hkill_via_BR (C (-(d₁ + d₂))) (y2CoeffPoly 0 3 W_R) 1 (by rw [ne_eq, MvPolynomial.C_eq_zero]; exact neg_ne_zero.mpr hd12) one_ne_zero
              0 1 2 3 (by decide) (by decide) 5 d₁ c₁ hc1
              (by simp [topBForm, update]) (by simp [topBForm, update])
              (by simp [topBForm, update]) (by simp [topBForm, update])
              (hdeg_L01_5 hc1).1 (hdeg_L01_5 hc1).2 ?_ ?_
            · refine (degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)
              · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 2 3 hWR_ma 5)
              · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_y2CoeffPoly_le_one 0 3 hWR_ma 5)
            · intro e he _ α β hβ
              have hm := hmix_val e he α β hβ 0 3 (by decide)
              have hc0 : topBForm c₁ c₂ (update (update 0 0 1) 3 1) - topBForm c₁ c₂ (update 0 0 1) -
                  topBForm c₁ c₂ (update 0 3 1) + topBForm c₁ c₂ 0 = 0 := by
                simp [topBForm, update]; linear_combination -hc12
              rw [hc0, mul_zero] at hm
              have hL_ne : (eval e (starLPolyC 2 c₁ c₂ 0) / s) * (eval e (starLPolyC 2 c₁ c₂ 3) / s) ≠ 0 := by
                obtain ⟨hL_e, _⟩ := hspan e he
                exact mul_ne_zero (div_ne_zero (hL_e 0) hs) (div_ne_zero (hL_e 3) hs)
              have h0 := (mul_eq_zero.mp hm).resolve_left hL_ne
              have hd0 : topBForm d₁ d₂ (update (update 0 0 1) 3 1) - topBForm d₁ d₂ (update 0 0 1) -
                  topBForm d₁ d₂ (update 0 3 1) + topBForm d₁ d₂ 0 = -(d₁ + d₂) := by
                simp [topBForm, update] <;> ring
              rw [hd0] at h0; rw [eval_C]; linear_combination h0
          · push Not at hd12
            have hc2_eq : c₂ = -c₁ := by linear_combination hc12
            have hd2_eq : d₂ = -d₁ := by linear_combination hd12
            have hd1 : d₁ ≠ 0 := by
              intro h1; rw [h1, neg_zero] at hd2_eq; exact hd.elim (fun h ↦ h h1) (fun h ↦ h hd2_eq)
            -- Pick `(u₀, v₀) ∈ {2, 3} × {2, 3}` with `W_B(e_*, z(e_*, ![u₀, 0, v₀, u₀])) ≠ 0` at `e_* = ![0, 0, 0, 0, 1, 1]`!
            obtain ⟨u₀, v₀, hu₀, hv₀, hB2_pt⟩ := hex_uv_23 ![0, 0, 0, 0, 1, 1]
              (fun u v r ↦ (eval (![0, 0, 0, 0, 1, 1] : Fin 6 → K) (starLPolyC 2 c₁ c₂ r) * (![u, 0, v, u] : Fin 4 → K) r +
                eval (![0, 0, 0, 0, 1, 1] : Fin 6 → K) (starCPolyC 2 c₁ c₂ r)) / s)
              0 2 (by decide) (-c₁ / s) (c₁ / s) (div_ne_zero (neg_ne_zero.mpr hc1) hs) (div_ne_zero hc1 hs)
              (by simp [topBForm, update, hd2_eq]; exact hd1)
              (fun u v ↦ by simp [starLPolyC, starCPolyC, hc2_eq]; ring)
              (fun u v ↦ by simp [starLPolyC, starCPolyC, hc2_eq]; ring)
              (fun r hr0 hr2 u v ↦ by
                have hr : r = 1 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 0 → r' ≠ 2 → r' = 1 ∨ r' = 3 by decide) r hr0 hr2
                rcases hr with rfl | rfl <;> simp [starLPolyC, starCPolyC, hc2_eq])
            have hu₀_ne1 : u₀ - 1 ≠ 0 := by rcases hu₀ with rfl | rfl <;> norm_num
            have hv₀_ne1 : v₀ - 1 ≠ 0 := by rcases hv₀ with rfl | rfl <;> norm_num
            -- Use `j = 0`, `t(e) = ![u₀, e 2, v₀, u₀]`: `U_0` has ZERO `e_5`, `B0 ≠ 0`, AND `B2_0 ≠ 0`!
            let subU0 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
              if Cube.weight v = 2 then
                match w2Idx4 v with
                | 0 => X 0 | 1 => C u₀ | 2 => C v₀ | 3 => X 1 | 4 => X 2 | 5 => X 2
              else if Cube.weight v = 3 then
                match lagW3Idx v with
                | 0 => 0
                | 1 => 0
                | 2 => C (-c₁ / s) * (X 0 - X 4) * (C v₀ - X 2)
                | 3 => C (-c₁ / s) * (X 0 - X 3) * (C u₀ - X 1)
              else 0
            let subU2 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
              if Cube.weight v = 2 then X (w2Idx4 v)
              else if Cube.weight v = 3 then
                let r := lagW3Idx v
                let tr : MvPolynomial (Fin 6) K := match r with | 0 => C u₀ | 1 => X 2 | 2 => C v₀ | 3 => C u₀
                C (1 / s) * (starLPolyC 2 c₁ c₂ r * tr + starCPolyC 2 c₁ c₂ r)
              else 0
            let B0 := eval₂ C subU0 W_B
            let R0 := eval₂ C subU0 W_R
            let B2_0 := eval₂ C subU2 W_B
            have hsubU0_eval (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) :
                eval e (eval₂ C subU0 F) =
                  eval (vec23 (faceW2 (starEtaC 2 e ![u₀, e 2, v₀, u₀]) 0)
                    (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀]
                      (miss2Vert ((0 : Fin 5).succAbove r) (((0 : Fin 5).succAbove r).succAbove a))) / s)) F := by
              rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
              by_cases h2 : Cube.weight v = 2
              · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
                have htab := congrArg (fun f : Fin 6 → _ ↦ f (w2Idx4 v)) starIdxC_faceW2_ic2.1
                unfold faceW2 starEtaC; rw [htab]
                generalize w2Idx4 v = k
                have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
                  (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
                rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
              · rw [ite_eq_right h2]
                by_cases h3 : Cube.weight v = 3
                · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
                  generalize lagW3Idx v = r
                  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                    (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
                  rcases hr with rfl | rfl | rfl | rfl
                  · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 2, v₀, u₀]).2 1
                    change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀] (miss2Vert 1 ((1 : Fin 5).succAbove a))) / s
                    rw [show (1 : Fin 5) = (2 : Fin 5).succAbove 1 by decide, h]; simp [starLPolyC, starCPolyC, hc2_eq]; field_simp [hs]; ring
                  · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 2, v₀, u₀]).1
                    change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀] (miss2Vert 2 ((2 : Fin 5).succAbove a))) / s
                    rw [h]; simp [topBForm, hc2_eq]; ring
                  · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 2, v₀, u₀]).2 2
                    change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀] (miss2Vert 3 ((3 : Fin 5).succAbove a))) / s
                    rw [show (3 : Fin 5) = (2 : Fin 5).succAbove 2 by decide, h]; simp [starLPolyC, starCPolyC, hc2_eq]; field_simp [hs]; ring
                  · have h := (star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 2, v₀, u₀]).2 3
                    change _ = -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀] (miss2Vert 4 ((4 : Fin 5).succAbove a))) / s
                    rw [show (4 : Fin 5) = (2 : Fin 5).succAbove 3 by decide, h]; simp [starLPolyC, starCPolyC, hc2_eq]; field_simp [hs]; ring
                · simp [subU0, h2, h3]
            have hsubU2_eval (e : Fin 6 → K) :
                eval e B2_0 = eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * (![u₀, e 2, v₀, u₀] : Fin 4 → K) r +
                  eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B := by
              dsimp only [B2_0]; rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
              by_cases h2 : Cube.weight v = 2
              · simp [subU2, h2]
              · rw [ite_eq_right h2]
                by_cases h3 : Cube.weight v = 3
                · rw [ite_eq_left h3]; dsimp only [subU2]; rw [ite_eq_right h2, ite_eq_left h3]
                  generalize lagW3Idx v = r
                  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
                    (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
                  rcases hr with rfl | rfl | rfl | rfl <;> (simp; ring)
                · simp [subU2, h2, h3]
            have hB2_ne : B2_0 ≠ 0 := by
              intro h0
              have hev := congrArg (eval (![0, 0, 0, 0, 1, 1] : Fin 6 → K)) h0
              rw [map_zero, hsubU2_eval] at hev; exact hB2_pt hev
            have hsubU0_deg5 (F : MvPolynomial (Vertex 4) K) : (eval₂ C subU0 F).degreeOf 5 = 0 := by
              apply Nat.eq_zero_of_le_zero
              conv_lhs => rw [F.as_sum, eval₂_sum]
              refine (degreeOf_sum_le 5 _ _).trans (Finset.sup_le fun d _ ↦ ?_)
              rw [eval₂_monomial, Finsupp.prod]; refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add]
              refine (degreeOf_prod_le 5 _ _).trans ((Finset.sum_le_sum fun v _ ↦ show ((subU0 v) ^ d v).degreeOf 5 ≤ 0 from (degreeOf_pow_le 5 _ _).trans ?_).trans (by simp))
              suffices h0 : (subU0 v).degreeOf 5 = 0 by rw [h0, mul_zero]
              apply Nat.eq_zero_of_le_zero; dsimp only [subU0]
              split_ifs
              · generalize w2Idx4 v = k; fin_cases k <;> simp [degreeOf_X, degreeOf_C]
              · generalize lagW3Idx v = r
                fin_cases r
                · simp
                · simp
                · refine (degreeOf_mul_le 5 _ _).trans (le_of_eq (Nat.add_eq_zero.mpr
                    ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 5 _ _).trans ?_),
                     Nat.eq_zero_of_le_zero ((degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
                  rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_X])
                · refine (degreeOf_mul_le 5 _ _).trans (le_of_eq (Nat.add_eq_zero.mpr
                    ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le 5 _ _).trans ?_),
                     Nat.eq_zero_of_le_zero ((degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_C, degreeOf_X]))⟩))
                  rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 5 _ _).trans (by simp [degreeOf_X])
              · simp
            have hB0_ne : B0 ≠ 0 := by
              intro h0
              obtain ⟨a₁, a₀, hquad⟩ := hWB_quad ![0, u₀, v₀, 1, 1, 1] ![0, 0, c₁ * (v₀ - 1) / s, c₁ * (u₀ - 1) / s] 0
              have hval (lam : K) : eval (![0, 1, 1, lam, lam, 0] : Fin 6 → K) B0 =
                  topBForm d₁ d₂ ![0, 0, c₁ * (v₀ - 1) / s, c₁ * (u₀ - 1) / s] * lam ^ 2 + a₁ * lam + a₀ := by
                rw [← hquad lam]; dsimp only [B0]; rw [eval_eval₂_C_kw]
                congr 2; funext v; unfold vec23
                by_cases h2 : Cube.weight v = 2
                · rw [ite_eq_left h2]; dsimp only [subU0]; rw [ite_eq_left h2]
                  generalize w2Idx4 v = k; fin_cases k <;> simp
                · rw [ite_eq_right h2]
                  by_cases h3 : Cube.weight v = 3
                  · rw [ite_eq_left h3]; dsimp only [subU0]; rw [ite_eq_right h2, ite_eq_left h3]
                    generalize lagW3Idx v = r; fin_cases r <;> simp <;> ring
                  · simp [subU0, h2, h3]
              let p : Polynomial K := Polynomial.C (topBForm d₁ d₂ ![0, 0, c₁ * (v₀ - 1) / s, c₁ * (u₀ - 1) / s]) * Polynomial.X ^ 2 +
                Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
              have hp0 : p = 0 := Polynomial.funext fun lam ↦ by
                have := congrArg (eval (![0, 1, 1, lam, lam, 0] : Fin 6 → K)) h0
                rw [map_zero, hval] at this; simpa [p] using this
              have hlead := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0
              simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
                Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                OfNat.one_ne_ofNat, zero_add, add_zero] at hlead
              simp [-mul_eq_zero, -div_eq_zero_iff, topBForm, hd2_eq] at hlead
              exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 (pow_ne_zero 2 hc1)) hv₀_ne1) hu₀_ne1) (pow_ne_zero 2 hs)
                (by field_simp [hs] at hlead ⊢; linear_combination hlead)
            refine hkill_via_BR B0 R0 B2_0 hB0_ne hB2_ne 0 1 2 3 (by decide) (by decide) 5 d₁ c₁ hc1
              (by simp [topBForm, update]) (by simp [topBForm, update])
              (by simp [topBForm, update]) (by simp [topBForm, update])
              (hdeg_L01_5 hc1).1 (hdeg_L01_5 hc1).2 ?_ ?_
            · refine (degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)
              · exact (degreeOf_mul_le 5 _ _).trans (by rw [hsubU0_deg5 W_B, zero_add]; exact degreeOf_y2CoeffPoly_le_one 2 3 hWR_ma 5)
              · exact (degreeOf_mul_le 5 _ _).trans (by rw [degreeOf_C, hsubU0_deg5 W_R]; exact Nat.zero_le 1)
            · intro e _ hB2e α β hβ
              have hcr := hcross (starEtaC 2 e ![u₀, e 2, v₀, u₀]) (starEtaC_w3 2 e ![u₀, e 2, v₀, u₀]) 2 0
              dsimp only at hcr
              rw [faceW2_starEtaC_self] at hcr
              have hz2 : (fun q : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e ![u₀, e 2, v₀, u₀]
                  (miss2Vert ((2 : Fin 5).succAbove q) (((2 : Fin 5).succAbove q).succAbove a))) / s) =
                  (fun q : Fin 4 ↦ (eval e (starLPolyC 2 c₁ c₂ q) * (![u₀, e 2, v₀, u₀] : Fin 4 → K) q + eval e (starCPolyC 2 c₁ c₂ q)) / s) := by
                funext q; rw [(star_face_Z_evalC (Or.inr (Or.inl rfl)) c₁ c₂ e ![u₀, e 2, v₀, u₀]).2 q]
              rw [hz2, ← hsubU0_eval W_B e, ← hsubU0_eval W_R e] at hcr
              have htb0 : topBForm c₁ c₂ ![u₀, e 2, v₀, u₀] = 0 := by simp [topBForm, hc2_eq]; ring
              have hU2_R := hβ ![u₀, e 2, v₀, u₀]; dsimp only at hU2_R; rw [htb0, mul_zero, add_zero] at hU2_R
              rw [hU2_R, ← hsubU2_eval e] at hcr
              exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hcr : eval e B2_0 * (eval e R0 - α * eval e B0) = 0)).resolve_left hB2e)
        · -- Nondegenerate case (`c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ + c₂ ≠ 0`): `β = 0` in 10 lines!
          -- Wait: if `β ≠ 0`, then on `nullPlane 0`, `∂_0 h_e * topBForm c₁ c₂ t = 0`!
          -- Since `topBForm c₁ c₂ ![0, c₂, -c₁, 0] = c₁ c₂ (c₁ + c₂) ≠ 0`, `∂_q h_e = 0` on `nullPlane q` for all `q`,
          -- so `nullPlane_span_two` (with `h := 1`) forces `h_e = C γ + C δ * topBFormPoly c₁ c₂`,
          -- hence `d₁ (L_0 L_1 - L_2 L_3) = d₂ (L_0 L_2 - L_1 L_3) = (d₁ + d₂)(L_0 L_3 - L_1 L_2) = 0`!
          let diffL : MvPolynomial (Fin 6) K :=
            if d₁ ≠ 0 then starLPolyC 2 c₁ c₂ 0 * starLPolyC 2 c₁ c₂ 1 - starLPolyC 2 c₁ c₂ 2 * starLPolyC 2 c₁ c₂ 3
            else starLPolyC 2 c₁ c₂ 0 * starLPolyC 2 c₁ c₂ 2 - starLPolyC 2 c₁ c₂ 1 * starLPolyC 2 c₁ c₂ 3
          have hdiffL_ne : diffL ≠ 0 := by
            dsimp only [diffL]; split_ifs with hd1
            · intro h0
              have hev := congrArg (eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K)) h0
              simp [starLPolyC, show (2 : Fin 5) ≠ 0 by decide] at hev
              exact hc1 hev
            · intro h0
              have hev := congrArg (eval (![0, 0, 0, 0, 1, 0] : Fin 6 → K)) h0
              simp [-mul_eq_zero, -neg_eq_zero, starLPolyC, show (2 : Fin 5) ≠ 0 by decide] at hev
              have hprod : (c₁ + c₂) * c₂ = 0 := by linear_combination -hev
              exact (mul_eq_zero.mp hprod).elim hc12 hc2
          refine ⟨openE * diffL, mul_ne_zero hopenE_ne hdiffL_ne, fun e he ↦ ?_⟩
          rw [map_mul] at he
          have hoe := left_ne_zero_of_mul he
          have hde := right_ne_zero_of_mul he
          obtain ⟨hL_e, α, β, hβ⟩ := hspan e hoe
          have hβ0 : β = 0 := by
            by_contra hβ_ne
            -- Build `h_e : MvPolynomial (Fin 4) K` and show `∀ q t, nullPlane q t → eval t (pderiv q h_e) = 0`!
            let h_e : MvPolynomial (Fin 4) K :=
              eval₂ C (fun v ↦
                if Cube.weight v = 2 then C (e (w2Idx4 v))
                else if Cube.weight v = 3 then
                  C (eval e (starLPolyC 2 c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
                    C (eval e (starCPolyC 2 c₁ c₂ (lagW3Idx v)) / s)
                else 0) W_B
            have hh_eval (t : Fin 4 → K) :
                eval t h_e = eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B := by
              dsimp only [h_e]; rw [eval_eval₂_C_kw]
              congr 2; funext v; unfold vec23
              by_cases h2 : Cube.weight v = 2
              · simp [h2]
              · rw [ite_eq_right h2, ite_eq_right h2]
                by_cases h3 : Cube.weight v = 3
                · rw [ite_eq_left h3, ite_eq_left h3]; simp; ring
                · simp [h3]
            have hh_ma (q : Fin 4) : h_e.degreeOf q ≤ 1 := by
              dsimp only [h_e]
              conv_lhs => rw [W_B.as_sum, eval₂_sum]
              refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun d hd ↦ ?_)
              rw [eval₂_monomial]; refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
              refine (degreeOf_prod_le q _ _).trans ?_
              have hterm : ∀ v ∈ d.support,
                  ((if Cube.weight v = 2 then C (e (w2Idx4 v))
                    else if Cube.weight v = 3 then
                      C (eval e (starLPolyC 2 c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
                        C (eval e (starCPolyC 2 c₁ c₂ (lagW3Idx v)) / s)
                    else (0 : MvPolynomial (Fin 4) K)) ^ d v).degreeOf q ≤
                  if v = lagW3 q then d v else 0 := fun v _ ↦ by
                refine (degreeOf_pow_le q _ _).trans ?_
                by_cases h2 : Cube.weight v = 2
                · simp [h2]
                · rw [ite_eq_right h2]
                  by_cases h3 : Cube.weight v = 3
                  · rw [ite_eq_left h3]
                    have h1 : (C (eval e (starLPolyC 2 c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
                        C (eval e (starCPolyC 2 c₁ c₂ (lagW3Idx v)) / s) : MvPolynomial (Fin 4) K).degreeOf q ≤
                        if v = lagW3 q then 1 else 0 := by
                      refine (degreeOf_add_le q _ _).trans (max_le ?_ (by simp))
                      refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]
                      by_cases hvq : v = lagW3 q
                      · subst hvq; rw [lagW3Idx_lagW3_kw]; simp
                      · have hne : lagW3Idx v ≠ q := fun h ↦ hvq (by rw [← lagW3_lagW3Idx_kw v h3, h])
                        simp [hvq, hne, Ne.symm hne]
                    calc d v * _ ≤ d v * (if v = lagW3 q then 1 else 0) := Nat.mul_le_mul_left _ h1
                      _ = if v = lagW3 q then d v else 0 := by split_ifs <;> simp
                  · simp [h3]
              refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_ite_eq']
              split_ifs with hv
              · exact (monomial_le_degreeOf (lagW3 q) hd).trans (hWB_ma (lagW3 q))
              · exact Nat.zero_le _
            have hpd_he_null (q : Fin 4) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t) :
                eval t (pderiv q h_e) * topBForm c₁ c₂ t = 0 := by
              have hwr := nullPlane_wronskian_of_cross (Or.inr (Or.inl rfl)) hc hs hWB_ma hWR_ma hcross q (hH1 q) e t ht
              dsimp only at hwr
              -- Rewrite `eval t (pderiv q h_e) = (L_q/s) * eval (vec23 e z) (∂_{y_q} W_B)` and
              -- `eval t (pderiv q g_e) = α * eval t (pderiv q h_e) + 0` (since `∂_q topBForm = 0` on `nullPlane q`)!
              have hpderiv_diff (F : MvPolynomial (Vertex 4) K) (hF_ma : IsMultiAffine F) :
                  eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * update t q 1 r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) F -
                  eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * update t q 0 r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) F =
                  (eval e (starLPolyC 2 c₁ c₂ q) / s) *
                    eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
                      (pderiv (lagW3 q) F) := by
                have hu (v : K) : vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * update t q v r + eval e (starCPolyC 2 c₁ c₂ r)) / s) =
                    update (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
                      (lagW3 q) ((eval e (starLPolyC 2 c₁ c₂ q) * v + eval e (starCPolyC 2 c₁ c₂ q)) / s) := by
                  funext w; unfold vec23
                  by_cases hw : w = lagW3 q
                  · subst hw; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw q),
                      lagW3Idx_lagW3_kw]; dsimp only; rw [update_self]
                  · rw [update_of_ne hw]
                    by_cases h2 : Cube.weight w = 2
                    · simp [h2]
                    · rw [ite_eq_right h2, ite_eq_right h2]
                      by_cases h3 : Cube.weight w = 3
                      · rw [ite_eq_left h3, ite_eq_left h3]
                        have hne : lagW3Idx w ≠ q := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3, h])
                        dsimp only; rw [update_of_ne hne]
                      · simp [h3]
                have hl1 := eval_update_linear_kw (hF_ma (lagW3 q))
                  (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
                  ((eval e (starLPolyC 2 c₁ c₂ q) * 1 + eval e (starCPolyC 2 c₁ c₂ q)) / s)
                have hl0 := eval_update_linear_kw (hF_ma (lagW3 q))
                  (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s))
                  ((eval e (starLPolyC 2 c₁ c₂ q) * 0 + eval e (starCPolyC 2 c₁ c₂ q)) / s)
                rw [hu 1, hu 0, hl1, hl0]; ring
              have hpd_R := hpderiv_diff W_R hWR_ma
              have hpd_B := hpderiv_diff W_B hWB_ma
              rw [hβ, hβ, topBForm_update_eq_of_nullPlane c₁ c₂ q t 1 ht,
                topBForm_update_eq_of_nullPlane c₁ c₂ q t 0 ht] at hpd_R
              have hpd_eq : eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) (pderiv (lagW3 q) W_R) =
                  α * eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) (pderiv (lagW3 q) W_B) := by
                have hmul : (eval e (starLPolyC 2 c₁ c₂ q) / s) *
                    (eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) (pderiv (lagW3 q) W_R) -
                      α * eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) (pderiv (lagW3 q) W_B)) = 0 := by
                  linear_combination α * hpd_B - hpd_R
                exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (div_ne_zero (hL_e q) hs))
              rw [hβ t, hpd_eq] at hwr
              have h1 := eval_update_linear_kw (hh_ma q) t 1
              have hpd_he : eval t (pderiv q h_e) =
                  (eval e (starLPolyC 2 c₁ c₂ q) / s) *
                    eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) (pderiv (lagW3 q) W_B) := by
                have hd' : eval t (pderiv q h_e) = eval (update t q 1) h_e - eval (update t q 0) h_e := by
                  linear_combination -h1
                rw [hd', hh_eval, hh_eval]; exact hpd_B
              have hmul : β * (eval t (pderiv q h_e) * topBForm c₁ c₂ t) = 0 := by
                rw [hpd_he]; linear_combination (eval e (starLPolyC 2 c₁ c₂ q) / s) * hwr
              exact (mul_eq_zero.mp hmul).resolve_left hβ_ne
            -- Cancel `topBForm c₁ c₂ t ≠ 0` on `nullPlane c₁ c₂ q`!
            have hpd_he_zero (q : Fin 4) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t) :
                eval t (pderiv q h_e) = 0 := by
              -- Pick explicit `t_* ∈ nullPlane q` with `topBForm c₁ c₂ t_* ≠ 0`, and restrict to line `u ↦ t + u • t_*`?
              -- Even simpler: along `u ↦ u • t + (1 - u) • t_*` (`∈ nullPlane q`), `topBForm` is a nonzero quadratic in `u`!
              have hex_tstar : ∃ ts : Fin 4 → K, nullPlane c₁ c₂ q ts ∧ topBForm c₁ c₂ ts ≠ 0 := by
                have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
                  (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
                rcases hq with rfl | rfl | rfl | rfl
                · refine ⟨![0, c₂, -c₁, 0], by simp [nullPlane]; ring, ?_⟩
                  intro h0; simp [-mul_eq_zero, -neg_eq_zero, topBForm] at h0
                  exact mul_ne_zero (mul_ne_zero hc1 hc2) hc12 (by linear_combination h0)
                · refine ⟨![c₁ + c₂, 0, c₁, 0], by simp [nullPlane]; ring, ?_⟩
                  intro h0; simp [-mul_eq_zero, -neg_eq_zero, topBForm] at h0
                  exact mul_ne_zero (mul_ne_zero hc1 hc2) hc12 (by linear_combination h0)
                · refine ⟨![c₁ + c₂, c₂, 0, 0], by simp [nullPlane]; ring, ?_⟩
                  intro h0; simp [-mul_eq_zero, -neg_eq_zero, topBForm] at h0
                  exact mul_ne_zero (mul_ne_zero hc1 hc2) hc12 (by linear_combination h0)
                · refine ⟨![0, c₁, -c₂, 0], by simp [nullPlane]; ring, ?_⟩
                  intro h0; simp [-mul_eq_zero, -neg_eq_zero, topBForm] at h0
                  exact mul_ne_zero (mul_ne_zero hc1 hc2) hc12 (by linear_combination h0)
              obtain ⟨ts, hts_null, hts_tb⟩ := hex_tstar
              let pf : Polynomial K := eval₂ Polynomial.C (fun i ↦ Polynomial.C (t i) + Polynomial.C (ts i) * Polynomial.X) (pderiv q h_e)
              let ptb : Polynomial K := eval₂ Polynomial.C (fun i ↦ Polynomial.C (t i) + Polynomial.C (ts i) * Polynomial.X) (topBFormPoly c₁ c₂)
              have hpf_eval (u : K) : pf.eval u = eval (fun i ↦ t i + u * ts i) (pderiv q h_e) := by
                dsimp only [pf]
                induction (pderiv q h_e) using MvPolynomial.induction_on with
                | C a => simp
                | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
                | mul_X a i ih => simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, ih]; ring
              have hptb_eval (u : K) : ptb.eval u = topBForm c₁ c₂ (fun i ↦ t i + u * ts i) := by
                rw [← eval_topBFormPoly]; dsimp only [ptb]
                induction (topBFormPoly c₁ c₂) using MvPolynomial.induction_on with
                | C a => simp
                | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
                | mul_X a i ih => simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, ih]; ring
              have hprod0 : pf * ptb = 0 := Polynomial.funext fun u ↦ by
                rw [Polynomial.eval_mul, Polynomial.eval_zero, hpf_eval, hptb_eval]
                have hnu : nullPlane c₁ c₂ q (fun i ↦ t i + u * ts i) := by
                  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
                    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
                  rcases hq with rfl | rfl | rfl | rfl <;>
                    (dsimp only [nullPlane] at ht hts_null ⊢; linear_combination ht + u * hts_null)
                exact hpd_he_null q _ hnu
              have hptb_ne : ptb ≠ 0 := by
                intro h0
                -- Leading `u²` coeff of `ptb` is `topBForm c₁ c₂ ts ≠ 0`!
                have heq : ptb = Polynomial.C (topBForm c₁ c₂ ts) * Polynomial.X ^ 2 +
                    Polynomial.C (topBForm c₁ c₂ (fun i ↦ t i + ts i) - topBForm c₁ c₂ t - topBForm c₁ c₂ ts) * Polynomial.X +
                    Polynomial.C (topBForm c₁ c₂ t) := by
                  refine Polynomial.funext fun u ↦ ?_
                  rw [hptb_eval]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                    Polynomial.eval_pow, Polynomial.eval_X, topBForm]; ring
                rw [heq] at h0
                have hc2' := congrArg (fun f : Polynomial K ↦ f.coeff 2) h0
                simp [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc2'
                exact hts_tb hc2'
              have hpf0 : pf = 0 := (mul_eq_zero.mp hprod0).resolve_right hptb_ne
              have he0 := congrArg (fun f : Polynomial K ↦ f.eval 0) hpf0
              rw [hpf_eval, Polynomial.eval_zero] at he0
              have hfun : (fun i ↦ t i + 0 * ts i) = t := by funext i; simp
              rwa [hfun] at he0
            -- Apply `nullPlane_span_two` to `(h := 1, g := h_e)`!
            obtain ⟨γ, δ, hhe_eq⟩ := nullPlane_span_two (h := 1) hc (fun q ↦ by simp) hh_ma
              (fun q ↦ nullPlane_const c₁ c₂ 0 q) (by simp [topBForm]) (by simp)
              (fun q t ht ↦ by simp [pderiv_one, hpd_he_zero q t ht])
            -- Take mixed second diffs of `h_e = C γ + C δ * topBFormPoly c₁ c₂`!
            have hmd_he (a b : Fin 4) (hab : a ≠ b) :
                (eval e (starLPolyC 2 c₁ c₂ a) / s) * (eval e (starLPolyC 2 c₁ c₂ b) / s) *
                  (topBForm d₁ d₂ (update (update 0 a 1) b 1) - topBForm d₁ d₂ (update 0 a 1) -
                    topBForm d₁ d₂ (update 0 b 1) + topBForm d₁ d₂ 0) =
                δ * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
                  topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
              have hB := mixed_diff_t_vec23 hWB_ma e (fun r ↦ eval e (starLPolyC 2 c₁ c₂ r))
                (fun r ↦ eval e (starCPolyC 2 c₁ c₂ r)) s a b hab
              rw [hWB_y2_const a b hab] at hB
              rw [← hB]
              have hev (t : Fin 4 → K) : eval (vec23 e (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * t r + eval e (starCPolyC 2 c₁ c₂ r)) / s)) W_B =
                  γ + δ * topBForm c₁ c₂ t := by
                rw [← hh_eval, hhe_eq]; simp [eval_topBFormPoly]
              dsimp only; rw [hev, hev, hev, hev]; ring
            dsimp only [diffL] at hde; split_ifs at hde with hd1
            · have h01 := hmd_he 0 1 (by decide)
              have h23 := hmd_he 2 3 (by decide)
              have hd01 : topBForm d₁ d₂ (update (update 0 0 1) 1 1) - topBForm d₁ d₂ (update 0 0 1) -
                  topBForm d₁ d₂ (update 0 1 1) + topBForm d₁ d₂ 0 = d₁ := by simp [topBForm, update]
              have hd23 : topBForm d₁ d₂ (update (update 0 2 1) 3 1) - topBForm d₁ d₂ (update 0 2 1) -
                  topBForm d₁ d₂ (update 0 3 1) + topBForm d₁ d₂ 0 = d₁ := by simp [topBForm, update]
              have hc01 : topBForm c₁ c₂ (update (update 0 0 1) 1 1) - topBForm c₁ c₂ (update 0 0 1) -
                  topBForm c₁ c₂ (update 0 1 1) + topBForm c₁ c₂ 0 = c₁ := by simp [topBForm, update]
              have hc23 : topBForm c₁ c₂ (update (update 0 2 1) 3 1) - topBForm c₁ c₂ (update 0 2 1) -
                  topBForm c₁ c₂ (update 0 3 1) + topBForm c₁ c₂ 0 = c₁ := by simp [topBForm, update]
              rw [hd01, hc01] at h01; rw [hd23, hc23] at h23
              rw [map_sub, map_mul, map_mul] at hde
              have hmul : (d₁ / s ^ 2) * (eval e (starLPolyC 2 c₁ c₂ 0) * eval e (starLPolyC 2 c₁ c₂ 1) -
                  eval e (starLPolyC 2 c₁ c₂ 2) * eval e (starLPolyC 2 c₁ c₂ 3)) = 0 := by
                have hsub := h01.trans h23.symm
                field_simp [hs] at hsub ⊢; linear_combination d₁ * hsub
              exact hde ((mul_eq_zero.mp hmul).resolve_left (div_ne_zero hd1 (pow_ne_zero 2 hs)))
            · push Not at hd1
              have hd2 : d₂ ≠ 0 := hd.resolve_left (by simp [hd1])
              have h02 := hmd_he 0 2 (by decide)
              have h13 := hmd_he 1 3 (by decide)
              have hd02 : topBForm d₁ d₂ (update (update 0 0 1) 2 1) - topBForm d₁ d₂ (update 0 0 1) -
                  topBForm d₁ d₂ (update 0 2 1) + topBForm d₁ d₂ 0 = d₂ := by simp [topBForm, update]
              have hd13 : topBForm d₁ d₂ (update (update 0 1 1) 3 1) - topBForm d₁ d₂ (update 0 1 1) -
                  topBForm d₁ d₂ (update 0 3 1) + topBForm d₁ d₂ 0 = d₂ := by simp [topBForm, update]
              have hc02 : topBForm c₁ c₂ (update (update 0 0 1) 2 1) - topBForm c₁ c₂ (update 0 0 1) -
                  topBForm c₁ c₂ (update 0 2 1) + topBForm c₁ c₂ 0 = c₂ := by simp [topBForm, update]
              have hc13 : topBForm c₁ c₂ (update (update 0 1 1) 3 1) - topBForm c₁ c₂ (update 0 1 1) -
                  topBForm c₁ c₂ (update 0 3 1) + topBForm c₁ c₂ 0 = c₂ := by simp [topBForm, update]
              rw [hd02, hc02] at h02; rw [hd13, hc13] at h13
              rw [map_sub, map_mul, map_mul] at hde
              have hmul : (d₂ / s ^ 2) * (eval e (starLPolyC 2 c₁ c₂ 0) * eval e (starLPolyC 2 c₁ c₂ 2) -
                  eval e (starLPolyC 2 c₁ c₂ 1) * eval e (starLPolyC 2 c₁ c₂ 3)) = 0 := by
                have hsub := h02.trans h13.symm
                field_simp [hs] at hsub ⊢; linear_combination d₂ * hsub
              exact hde ((mul_eq_zero.mp hmul).resolve_left (div_ne_zero hd2 (pow_ne_zero 2 hs)))
          refine ⟨hoe, α, fun y ↦ ?_⟩
          let ty : Fin 4 → K := fun r ↦ (s * y r - eval e (starCPolyC 2 c₁ c₂ r)) / eval e (starLPolyC 2 c₁ c₂ r)
          have hzy : (fun r ↦ (eval e (starLPolyC 2 c₁ c₂ r) * ty r + eval e (starCPolyC 2 c₁ c₂ r)) / s) = y := by
            funext r; dsimp only [ty]; rw [mul_div_cancel₀ _ (hL_e r)]; field_simp [hs]; ring
          have hy := hβ ty; dsimp only at hy; rwa [hzy, hβ0, zero_mul, add_zero] at hy
  -- Lift `hβ_zero_open` from `Q_open ≠ 0` to ALL `(e, y, y')`!
  obtain ⟨Q_open, hQ_ne, hQ_spec⟩ := hβ_zero_open
  let diff14 : MvPolynomial (Fin 14) K :=
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else 0) W_B *
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else 0) W_R -
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else 0) W_B *
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else 0) W_R
  have hdiff14_eval (e : Fin 6 → K) (y y' : Fin 4 → K) :
      eval (Fin.append (Fin.append e y) y') diff14 =
        eval (vec23 e y) W_B * eval (vec23 e y') W_R - eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    dsimp only [diff14]; simp only [map_sub, map_mul, eval_eval₂_C_kw]
    have h1 (F : MvPolynomial (Vertex 4) K) :
        eval (fun v ↦ eval (Fin.append (Fin.append e y) y')
          (if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
            else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else (0 : MvPolynomial (Fin 14) K))) F =
        eval (vec23 e y) F := by
      congr 2; funext v; unfold vec23
      by_cases h2 : Cube.weight v = 2
      · rw [ite_eq_left h2, ite_eq_left h2, eval_X]
        change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 (w2Idx4 v))) = e (w2Idx4 v)
        rw [Fin.append_left, Fin.append_left]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3, ite_eq_left h3, eval_X, Fin.append_left, Fin.append_right]
        · rw [ite_eq_right h3, ite_eq_right h3, map_zero]
    have h2 (F : MvPolynomial (Vertex 4) K) :
        eval (fun v ↦ eval (Fin.append (Fin.append e y) y')
          (if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
            else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else (0 : MvPolynomial (Fin 14) K))) F =
        eval (vec23 e y') F := by
      congr 2; funext v; unfold vec23
      by_cases h2' : Cube.weight v = 2
      · rw [ite_eq_left h2', ite_eq_left h2', eval_X]
        change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 (w2Idx4 v))) = e (w2Idx4 v)
        rw [Fin.append_left, Fin.append_left]
      · rw [ite_eq_right h2', ite_eq_right h2']
        by_cases h3' : Cube.weight v = 3
        · rw [ite_eq_left h3', ite_eq_left h3', eval_X, Fin.append_right]
        · rw [ite_eq_right h3', ite_eq_right h3', map_zero]
    rw [h1 W_B, h2 W_R, h2 W_B, h1 W_R]
  have hdiff14_zero : diff14 = 0 := by
    have hQ14_ne : rename (Fin.castAdd 8) Q_open ≠ 0 :=
      fun h0 ↦ hQ_ne (MvPolynomial.rename_injective (Fin.castAdd 8) (Fin.castAdd_injective 6 8) (h0.trans (map_zero _).symm))
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hQ14_ne fun w hw ↦ ?_
    let e : Fin 6 → K := fun k ↦ w (Fin.castAdd 8 k)
    let y : Fin 4 → K := fun r ↦ w (Fin.castAdd 4 (Fin.natAdd 6 r))
    let y' : Fin 4 → K := fun r ↦ w (Fin.natAdd 10 r)
    have hw_eq : w = Fin.append (Fin.append e y) y' := by
      funext i; refine Fin.addCases (m := 10) (n := 4) (fun a ↦ ?_) (fun r ↦ ?_) i
      · rw [Fin.append_left]; refine Fin.addCases (m := 6) (n := 4) (fun k ↦ ?_) (fun r ↦ ?_) a
        · rw [Fin.append_left]; rfl
        · simp [y, Fin.append_right]
      · simp [y', Fin.append_right]
    rw [hw_eq] at hw ⊢
    rw [eval_rename] at hw
    have hc' : Fin.append (Fin.append e y) y' ∘ Fin.castAdd 8 = e := by
      funext k; change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 k)) = e k
      rw [Fin.append_left, Fin.append_left]
    rw [hc'] at hw
    obtain ⟨_, α, hα⟩ := hQ_spec e hw
    rw [hdiff14_eval, hα y, hα y']; ring
  intro e y y'
  have hev := congrArg (eval (Fin.append (Fin.append e y) y')) hdiff14_zero
  rw [map_zero, hdiff14_eval] at hev
  exact sub_eq_zero.mp hev

/-! ### 6. Cases `k_B ∈ {2, 3}` Pure `e` and `k_B = 3` with `w3Deg = 1` -/

/-- **3-Line Multiaffine Two-Hyperplane Kill:**
If multiaffine `Q : MvPolynomial (Fin 6) K` vanishes on two non-proportional hyperplanes
`α₁ X i + L₁ = 0` and `α₂ X i + L₂ = 0` that both involve `X i`, then `Q = 0`. -/
private theorem eq_zero_of_vanish_two_hyperplanes [Infinite K]
    {Q L₁ L₂ : MvPolynomial (Fin 6) K} {i : Fin 6} {α₁ α₂ : K}
    (hQ_i : Q.degreeOf i ≤ 1) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hL₁_i : L₁.degreeOf i = 0) (hL₂_i : L₂.degreeOf i = 0)
    (hnonprop : C α₂ * L₁ ≠ C α₁ * L₂)
    (h1 : ∀ e : Fin 6 → K, α₁ * e i + eval e L₁ = 0 → eval e Q = 0)
    (h2 : ∀ e : Fin 6 → K, α₂ * e i + eval e L₂ = 0 → eval e Q = 0) :
    Q = 0 := by
  have hfac (L : MvPolynomial (Fin 6) K) (α : K) (hα : α ≠ 0) (hLi : L.degreeOf i = 0)
      (hv : ∀ e : Fin 6 → K, α * e i + eval e L = 0 → eval e Q = 0) :
      C α * Q = (C α * X i + L) * pderiv i Q := by
    refine MvPolynomial.funext fun e ↦ ?_
    let e0 : Fin 6 → K := update e i (-eval e L / α)
    have hL_eq : eval e0 L = eval e L := eval_eq_of_degreeOf_eq_zero_kw hLi e0 e (fun j hj ↦ by simp [e0, hj])
    have hev0 : eval e0 Q = 0 := hv e0 (by dsimp only [e0]; rw [update_self, hL_eq]; field_simp [hα]; ring)
    have hlin_e := eval_update_linear_kw hQ_i e (e i)
    rw [update_eq_self] at hlin_e
    have hlin_0 := eval_update_linear_kw hQ_i e (-eval e L / α)
    change eval e0 Q = _ at hlin_0
    rw [hev0] at hlin_0
    simp only [map_mul, map_add, eval_C, eval_X]
    have hsub : eval e Q = (e i - (-eval e L / α)) * eval e (pderiv i Q) := by linear_combination hlin_e - hlin_0
    rw [hsub]; field_simp [hα]; ring
  have heq1 := hfac L₁ α₁ hα₁ hL₁_i h1
  have heq2 := hfac L₂ α₂ hα₂ hL₂_i h2
  have hmul : (C α₂ * L₁ - C α₁ * L₂) * pderiv i Q = 0 := by
    linear_combination -(C α₂ * heq1 - C α₁ * heq2)
  have hpd0 : pderiv i Q = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hnonprop)
  rw [hpd0, mul_zero] at heq1
  exact (mul_eq_zero.mp heq1).resolve_left (by simp [hα₁])

/-- Helper: `eval (vec23 e y) P` depends only on `e` when `P` has no weight-3 variables in its support. -/
private def w2PolyOfPureE (W : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 6) K :=
  eval₂ C (fun v ↦ if Cube.weight v = 2 then X (w2Idx4 v) else 0) W

private theorem eval_w2PolyOfPureE {W : MvPolynomial (Vertex 4) K}
    (hW_e : ∀ d ∈ W.support, ∀ v ∈ d.support, Cube.weight v = 2) (e : Fin 6 → K) (y : Fin 4 → K) :
    eval (vec23 e y) W = eval e (w2PolyOfPureE W) := by
  unfold w2PolyOfPureE; rw [eval_eval₂_C_kw]
  conv_lhs => rw [W.as_sum, map_sum]
  conv_rhs => rw [W.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval_monomial, eval_monomial]; congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have h2 := hW_e d hd v hv
  simp [vec23, h2]

private theorem isMultiAffine_w2PolyOfPureE {W : MvPolynomial (Vertex 4) K}
    (hW_ma : IsMultiAffine W) (k : Fin 6) : (w2PolyOfPureE W).degreeOf k ≤ 1 := by
  unfold w2PolyOfPureE
  conv_lhs => rw [W.as_sum, eval₂_sum]
  refine (degreeOf_sum_le k _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [eval₂_monomial]; refine (degreeOf_mul_le k _ _).trans ?_; rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le k _ _).trans ?_
  have hterm : ∀ v ∈ d.support,
      ((if Cube.weight v = 2 then X (w2Idx4 v) else (0 : MvPolynomial (Fin 6) K)) ^ d v).degreeOf k ≤
      if v = w2Vert4 k then d v else 0 := fun v _ ↦ by
    refine (degreeOf_pow_le k _ _).trans ?_
    by_cases h2 : Cube.weight v = 2
    · rw [ite_eq_left h2, degreeOf_X]
      by_cases hvk : v = w2Vert4 k
      · subst hvk; rw [w2Idx4_w2Vert4_kw]; simp
      · have hne : w2Idx4 v ≠ k := fun h ↦ hvk (by rw [← w2Vert4_w2Idx4_kw v h2, h])
        simp [hvk, hne, Ne.symm hne]
    · simp [h2]
  refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_ite_eq']
  split_ifs with hv
  · exact (monomial_le_degreeOf (w2Vert4 k) hd).trans (hW_ma (w2Vert4 k))
  · exact Nat.zero_le _

private theorem w2PolyOfPureE_ne_zero [Infinite K] {W : MvPolynomial (Vertex 4) K}
    (hW_e : ∀ d ∈ W.support, ∀ v ∈ d.support, Cube.weight v = 2) (hW_ne : W ≠ 0) :
    w2PolyOfPureE W ≠ 0 := by
  intro h0; apply hW_ne
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_zero]
  have hxeq : eval x W = eval (vec23 (fun k ↦ x (w2Vert4 k)) 0) W := by
    conv_lhs => rw [W.as_sum, map_sum]
    conv_rhs => rw [W.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have h2 := hW_e s hs v hv
    simp [vec23, h2, w2Vert4_w2Idx4_kw v h2]
  rw [hxeq, eval_w2PolyOfPureE hW_e, h0, map_zero]

/-- **10-Line Pure-`e` Domino Lemma:**
When `W_B` is pure `e` (`W_B ≠ 0`), if `∂_{y_{q₀}} W_R = 0` on `vec23` for even ONE `q₀ : Fin 4`,
then `∂_{y_q} W_R = 0` on `vec23` for ALL `q : Fin 4` (hence `W_R / W_B` is independent of `y`)! -/
private theorem pure_e_domino_all_y [CharZero K]
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_e : ∀ d ∈ W_B.support, ∀ v ∈ d.support, Cube.weight v = 2)
    (hWB_ne : W_B ≠ 0) (hWR_ma : IsMultiAffine W_R)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    {q₀ : Fin 4}
    (hq0 : ∀ e : Fin 6 → K, ∀ y : Fin 4 → K, eval (vec23 e y) (pderiv (lagW3 q₀) W_R) = 0) :
    ∀ (q : Fin 4) (e : Fin 6 → K) (y : Fin 4 → K), eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0 := by
  have hQB_ne : w2PolyOfPureE W_B ≠ 0 := w2PolyOfPureE_ne_zero hWB_e hWB_ne
  -- Core step: given `(ic, q)` with `j := ic.succAbove q` and `slot` such that `j.succAbove slot = ic`,
  -- if `∂_{y_slot} W_R = 0` on `vec23`, then `∂_{y_q} W_R = 0` on `vec23`!
  have hstep {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4) (q slot : Fin 4)
      (hslot : (ic.succAbove q).succAbove slot = ic)
      (hzero_slot : ∀ e : Fin 6 → K, ∀ y : Fin 4 → K, eval (vec23 e y) (pderiv (lagW3 slot) W_R) = 0) :
      ∀ e : Fin 6 → K, ∀ y : Fin 4 → K, eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0 := by
    set j := ic.succAbove q
    -- First show `faceW2 (starEtaC ic e t) j` does NOT depend on `t q`, and `ζ (j.succAbove r)` for `r ≠ slot` does NOT depend on `t q`!
    have hface_indep (e : Fin 6 → K) (t : Fin 4 → K) (v : K) :
        faceW2 (starEtaC ic e (update t q v)) j = faceW2 (starEtaC ic e t) j := by
      funext k; unfold faceW2 starEtaC
      have hnot : starIdxC ic (Fin.insertNth j true (w2Vert4 k)) ≠ some (Sum.inr q) := by
        intro heq
        have hst : Fin.insertNth j true (w2Vert4 k) = stVertC ic q := by
          have h3 : Cube.weight (Fin.insertNth j true (w2Vert4 k) : Vertex 5) = 3 := by
            rw [wt_ins_true_kw, wt_w2Vert4_kw]
          -- `starIdxC ic w = some (Sum.inr q)` iff `w = stVertC ic q`!
          have hiff : ∀ (ic' : Fin 5) (w : Vertex 5) (q' : Fin 4),
              starIdxC ic' w = some (Sum.inr q') → w = stVertC ic' q' := by decide
          exact hiff ic _ q heq
        have hj_true : (Fin.insertNth j true (w2Vert4 k) : Vertex 5) j = true := by simp
        have hst_false : stVertC ic q j = false := by
          rw [stVertC_eq_miss2Vert]; unfold miss2Vert; simp [j]
        rw [hst, hst_false] at hj_true; exact Bool.false_ne_true hj_true
      cases h : starIdxC ic (Fin.insertNth j true (w2Vert4 k)) with
      | none => rfl
      | some s' =>
        cases s' with
        | inl r => rfl
        | inr r =>
          have hrq : r ≠ q := fun h' ↦ hnot (by rw [h, h'])
          simp [update_of_ne hrq]
    have hWR_j_indep (e : Fin 6 → K) (t : Fin 4 → K) (v : K) :
        eval (vec23 (faceW2 (starEtaC ic e (update t q v)) j)
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (update t q v)
            (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s)) W_R =
        eval (vec23 (faceW2 (starEtaC ic e t) j)
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
            (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s)) W_R := by
      rw [hface_indep]
      set y1 : Fin 4 → K := fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (update t q v)
        (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s
      set y2 : Fin 4 → K := fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
        (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s
      have hy_eq : ∀ r : Fin 4, r ≠ slot → y1 r = y2 r := fun r hr ↦ by
        have hne_ic : j.succAbove r ≠ ic := fun h ↦ hr (Fin.succAbove_right_injective (h.trans hslot.symm))
        obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne_ic
        have hr'q : r' ≠ q := fun h ↦ by
          rw [h] at hr'; exact Fin.succAbove_ne j r hr'.symm
        dsimp only [y1, y2]; rw [← hr', (star_face_Z_evalC hic c₁ c₂ e (update t q v)).2 r',
          (star_face_Z_evalC hic c₁ c₂ e t).2 r', update_of_ne hr'q]
      have hvec : vec23 (faceW2 (starEtaC ic e t) j) y1 =
          update (vec23 (faceW2 (starEtaC ic e t) j) y2) (lagW3 slot) (y1 slot) := by
        funext w; unfold vec23
        by_cases hws : w = lagW3 slot
        · subst hws; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega),
            ite_eq_left (wt_lagW3_kw slot), lagW3Idx_lagW3_kw]
        · rw [update_of_ne hws]
          by_cases h2 : Cube.weight w = 2
          · simp [h2]
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : Cube.weight w = 3
            · rw [ite_eq_left h3, ite_eq_left h3]
              have hne : lagW3Idx w ≠ slot := fun h ↦ hws (by rw [← lagW3_lagW3Idx_kw w h3, h])
              exact hy_eq _ hne
            · simp [h3]
      rw [hvec, eval_update_linear_kw (hWR_ma (lagW3 slot))]
      have hlin2 := eval_update_linear_kw (hWR_ma (lagW3 slot)) (vec23 (faceW2 (starEtaC ic e t) j) y2) (y2 slot)
      have hself : update (vec23 (faceW2 (starEtaC ic e t) j) y2) (lagW3 slot) (y2 slot) =
          vec23 (faceW2 (starEtaC ic e t) j) y2 := by
        funext w; by_cases hws : w = lagW3 slot
        · subst hws; simp [vec23, wt_lagW3_kw, lagW3Idx_lagW3_kw]
        · rw [update_of_ne hws]
      rw [hself] at hlin2
      rw [hzero_slot, mul_zero] at hlin2 ⊢
      linear_combination -hlin2
    -- Differentiating `hcross ic j` in `t q` kills `QB(faceW2 j) * L_q(e) * ∂_{y_q} W_R(U_ic) = 0` for ALL `(e, t)`!
    have hprod_zero (e : Fin 6 → K) (t : Fin 4 → K) :
        eval (faceW2 (starEtaC ic e t) j) (w2PolyOfPureE W_B) *
          eval e (starLPolyC ic c₁ c₂ q) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (pderiv (lagW3 q) W_R) = 0 := by
      have h1 := hcross (starEtaC ic e (update t q 1)) (starEtaC_w3 ic e (update t q 1)) ic j
      have h0 := hcross (starEtaC ic e (update t q 0)) (starEtaC_w3 ic e (update t q 0)) ic j
      dsimp only at h1 h0
      rw [faceW2_starEtaC_self, eval_w2PolyOfPureE hWB_e, eval_w2PolyOfPureE hWB_e,
        hWR_j_indep, hface_indep] at h1 h0
      have hz_ic (v : K) : (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (update t q v)
          (miss2Vert (ic.succAbove r) ((ic.succAbove r).succAbove a))) / s) =
          update (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s) q
            ((eval e (starLPolyC ic c₁ c₂ q) * v + eval e (starCPolyC ic c₁ c₂ q)) / s) := by
        funext r; rw [(star_face_Z_evalC hic c₁ c₂ e (update t q v)).2 r]
        by_cases hrq : r = q
        · subst hrq; simp
        · simp [update_of_ne hrq]
      rw [hz_ic 1] at h1
      rw [hz_ic 0] at h0
      have hvec_u (v : K) :
          vec23 e (update (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s) q
            ((eval e (starLPolyC ic c₁ c₂ q) * v + eval e (starCPolyC ic c₁ c₂ q)) / s)) =
          update (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * v + eval e (starCPolyC ic c₁ c₂ q)) / s) := by
        funext w; unfold vec23
        by_cases hwq : w = lagW3 q
        · subst hwq; simp [wt_lagW3_kw, lagW3Idx_lagW3_kw]
        · rw [update_of_ne hwq]
          by_cases h2 : Cube.weight w = 2
          · simp [h2]
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : Cube.weight w = 3
            · rw [ite_eq_left h3, ite_eq_left h3]
              have hne : lagW3Idx w ≠ q := fun h ↦ hwq (by rw [← lagW3_lagW3Idx_kw w h3, h])
              rw [update_of_ne hne]
            · simp [h3]
      rw [hvec_u 1, eval_update_linear_kw (hWR_ma (lagW3 q))] at h1
      rw [hvec_u 0, eval_update_linear_kw (hWR_ma (lagW3 q))] at h0
      have hdiff : eval (faceW2 (starEtaC ic e t) j) (w2PolyOfPureE W_B) *
          ((eval e (starLPolyC ic c₁ c₂ q) / s) *
            eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
              (pderiv (lagW3 q) W_R)) = 0 := by
        have hsub : eval (faceW2 (starEtaC ic e t) j) (w2PolyOfPureE W_B) *
            (((eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s -
              (eval e (starLPolyC ic c₁ c₂ q) * 0 + eval e (starCPolyC ic c₁ c₂ q)) / s) *
              eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
                (pderiv (lagW3 q) W_R)) = 0 := by linear_combination h0 - h1
        have hrat : (eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s -
            (eval e (starLPolyC ic c₁ c₂ q) * 0 + eval e (starCPolyC ic c₁ c₂ q)) / s =
            eval e (starLPolyC ic c₁ c₂ q) / s := by ring
        rwa [hrat] at hsub
      have hmul : (eval (faceW2 (starEtaC ic e t) j) (w2PolyOfPureE W_B) * eval e (starLPolyC ic c₁ c₂ q) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (pderiv (lagW3 q) W_R)) / s = 0 := by
        linear_combination hdiff
      exact (div_eq_zero_iff.mp hmul).resolve_right hs
    -- Now cancel `QB(faceW2 j)` and `L_q(e)` in `MvPolynomial (Fin 10) K`!
    let P10_B : MvPolynomial (Fin 10) K :=
      eval₂ C (fun k : Fin 6 ↦
        match starIdxC ic (Fin.insertNth j true (w2Vert4 k)) with
        | some (Sum.inl r) => X (Fin.castAdd 4 r)
        | some (Sum.inr r) => X (Fin.natAdd 6 r)
        | none => 0) (w2PolyOfPureE W_B)
    let P10_L : MvPolynomial (Fin 10) K := rename (Fin.castAdd 4) (starLPolyC ic c₁ c₂ q)
    let P10_R : MvPolynomial (Fin 10) K :=
      eval₂ C (fun v : Vertex 4 ↦
        if Cube.weight v = 2 then X (Fin.castAdd 4 (w2Idx4 v))
        else if Cube.weight v = 3 then
          C (1 / s) * (rename (Fin.castAdd 4) (starLPolyC ic c₁ c₂ (lagW3Idx v)) * X (Fin.natAdd 6 (lagW3Idx v)) +
            rename (Fin.castAdd 4) (starCPolyC ic c₁ c₂ (lagW3Idx v)))
        else 0) (pderiv (lagW3 q) W_R)
    have hP10_B_ev (e : Fin 6 → K) (t : Fin 4 → K) :
        eval (Fin.append e t) P10_B = eval (faceW2 (starEtaC ic e t) j) (w2PolyOfPureE W_B) := by
      dsimp only [P10_B]; rw [eval_eval₂_C_kw]; congr 2; funext k; unfold faceW2 starEtaC
      cases starIdxC ic (Fin.insertNth j true (w2Vert4 k)) with
      | none => simp
      | some s' => cases s' with
        | inl r => simp [Fin.append_left]
        | inr r => simp [Fin.append_right]
    have hP10_R_ev (e : Fin 6 → K) (t : Fin 4 → K) :
        eval (Fin.append e t) P10_R =
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (pderiv (lagW3 q) W_R) := by
      dsimp only [P10_R]; rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
      by_cases h2 : Cube.weight v = 2
      · simp [h2, Fin.append_left]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3, ite_eq_left h3]
          simp only [map_mul, map_add, eval_C, eval_rename, eval_X, Fin.append_right]
          have hc' : Fin.append e t ∘ Fin.castAdd 4 = e := by funext k; simp [Fin.append_left]
          rw [hc']; ring
        · simp [h3]
    have hP10_B_ne : P10_B ≠ 0 := by
      intro h0; apply hQB_ne; refine MvPolynomial.funext fun e' ↦ ?_; rw [map_zero]
      -- `starIdxC ic (Fin.insertNth j true (w2Vert4 ·))` is injective on `Fin 6` (maps to 6 distinct indices in `Fin 6 ⊕ Fin 4`)!
      have hinj : Function.Injective (fun k : Fin 6 ↦ starIdxC ic (Fin.insertNth j true (w2Vert4 k))) := by
        intro a b hab
        have hfin : ∀ (ic' j' : Fin 5) (a' b' : Fin 6),
            starIdxC ic' (Fin.insertNth j' true (w2Vert4 a')) = starIdxC ic' (Fin.insertNth j' true (w2Vert4 b')) → a' = b' := by
          decide
        exact hfin ic j a b hab
      have hsome : ∀ k : Fin 6, (starIdxC ic (Fin.insertNth j true (w2Vert4 k))).isSome := fun k ↦ by
        have hfin : ∀ (ic' j' : Fin 5) (k' : Fin 6), (starIdxC ic' (Fin.insertNth j' true (w2Vert4 k'))).isSome := by decide
        exact hfin ic j k
      let e : Fin 6 → K := fun r ↦
        if h : ∃ k : Fin 6, starIdxC ic (Fin.insertNth j true (w2Vert4 k)) = some (Sum.inl r) then e' h.choose else 0
      let t : Fin 4 → K := fun r ↦
        if h : ∃ k : Fin 6, starIdxC ic (Fin.insertNth j true (w2Vert4 k)) = some (Sum.inr r) then e' h.choose else 0
      have hface_eq : faceW2 (starEtaC ic e t) j = e' := by
        funext k; unfold faceW2 starEtaC
        have hs' := hsome k
        cases h : starIdxC ic (Fin.insertNth j true (w2Vert4 k)) with
        | none => rw [h] at hs'; simp at hs'
        | some s' => cases s' with
          | inl r =>
            dsimp only [e]; have hex : ∃ k', starIdxC ic (Fin.insertNth j true (w2Vert4 k')) = some (Sum.inl r) := ⟨k, h⟩
            rw [dif_pos hex]; congr 1; exact hinj (hex.choose_spec.trans h.symm)
          | inr r =>
            dsimp only [t]; have hex : ∃ k', starIdxC ic (Fin.insertNth j true (w2Vert4 k')) = some (Sum.inr r) := ⟨k, h⟩
            rw [dif_pos hex]; congr 1; exact hinj (hex.choose_spec.trans h.symm)
      have hev := congrArg (eval (Fin.append e t)) h0
      rw [map_zero, hP10_B_ev, hface_eq] at hev; exact hev
    have hP10_L_ne : P10_L ≠ 0 := fun h0 ↦ starLPolyC_ne_zero hic hc q
      (MvPolynomial.rename_injective (Fin.castAdd 4) (Fin.castAdd_injective 6 4) (h0.trans (map_zero _).symm))
    have hP10_prod0 : P10_B * P10_L * P10_R = 0 := by
      refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero, map_mul, map_mul]
      let e : Fin 6 → K := fun k ↦ w (Fin.castAdd 4 k)
      let t : Fin 4 → K := fun r ↦ w (Fin.natAdd 6 r)
      have hw : w = Fin.append e t := by
        funext i; refine Fin.addCases (m := 6) (n := 4) (fun k ↦ by simp [e, Fin.append_left]) (fun r ↦ by simp [t, Fin.append_right]) i
      rw [hw, hP10_B_ev, hP10_R_ev]
      have hL : eval (Fin.append e t) P10_L = eval e (starLPolyC ic c₁ c₂ q) := by
        dsimp only [P10_L]; rw [eval_rename]; congr 2; funext k; simp [Fin.append_left]
      rw [hL]; exact hprod_zero e t
    have hP10_R0 : P10_R = 0 := (mul_eq_zero.mp hP10_prod0).resolve_left (mul_ne_zero hP10_B_ne hP10_L_ne)
    -- Lift from `z = (L t + C)/s` to ALL `(e, y)` on `∏_r starLPolyC ic c₁ c₂ r ≠ 0`!
    let P10_y : MvPolynomial (Fin 10) K :=
      eval₂ C (fun v : Vertex 4 ↦
        if Cube.weight v = 2 then X (Fin.castAdd 4 (w2Idx4 v))
        else if Cube.weight v = 3 then X (Fin.natAdd 6 (lagW3Idx v)) else 0) (pderiv (lagW3 q) W_R)
    have hP10_y_ev (e : Fin 6 → K) (y : Fin 4 → K) :
        eval (Fin.append e y) P10_y = eval (vec23 e y) (pderiv (lagW3 q) W_R) := by
      dsimp only [P10_y]; rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
      by_cases h2 : Cube.weight v = 2
      · simp [h2, Fin.append_left]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · simp [h3, Fin.append_right]
        · simp [h3]
    have hP10_y0 : P10_y = 0 := by
      let openL : MvPolynomial (Fin 10) K := rename (Fin.castAdd 4) (∏ r : Fin 4, starLPolyC ic c₁ c₂ r)
      have hopenL_ne : openL ≠ 0 := fun h0 ↦ (Finset.prod_ne_zero_iff.mpr fun r _ ↦ starLPolyC_ne_zero hic hc r)
        (MvPolynomial.rename_injective (Fin.castAdd 4) (Fin.castAdd_injective 6 4) (h0.trans (map_zero _).symm))
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopenL_ne fun w hw ↦ ?_
      let e : Fin 6 → K := fun k ↦ w (Fin.castAdd 4 k)
      let y : Fin 4 → K := fun r ↦ w (Fin.natAdd 6 r)
      have hw_eq : w = Fin.append e y := by
        funext i; refine Fin.addCases (m := 6) (n := 4) (fun k ↦ by simp [e, Fin.append_left]) (fun r ↦ by simp [y, Fin.append_right]) i
      rw [hw_eq] at hw ⊢
      dsimp only [openL] at hw; rw [eval_rename] at hw
      have hc' : Fin.append e y ∘ Fin.castAdd 4 = e := by funext k; simp [Fin.append_left]
      rw [hc', map_prod] at hw
      have hL_ne (r : Fin 4) : eval e (starLPolyC ic c₁ c₂ r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hw r (Finset.mem_univ r)
      let ty : Fin 4 → K := fun r ↦ (s * y r - eval e (starCPolyC ic c₁ c₂ r)) / eval e (starLPolyC ic c₁ c₂ r)
      have hzy : (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * ty r + eval e (starCPolyC ic c₁ c₂ r)) / s) = y := by
        funext r; dsimp only [ty]; rw [mul_div_cancel₀ _ (hL_ne r)]; field_simp [hs]; ring
      have hev := congrArg (eval (Fin.append e ty)) hP10_R0
      rw [map_zero, hP10_R_ev, hzy] at hev; rwa [hP10_y_ev]
    intro e y
    have hev := congrArg (eval (Fin.append e y)) hP10_y0
    rwa [map_zero, hP10_y_ev] at hev
  -- Now fire the 4-way domino from `q₀ ∈ {0, 1, 2, 3}`!
  have hq0_cases : q₀ = 0 ∨ q₀ = 1 ∨ q₀ = 2 ∨ q₀ = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q₀
  have hfrom0 (h0 : ∀ e y, eval (vec23 e y) (pderiv (lagW3 0) W_R) = 0) :
      ∀ q e y, eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0 := fun q ↦
    hstep (Or.inl rfl) q 0 (by fin_cases q <;> decide) h0
  have hfrom3 (h3 : ∀ e y, eval (vec23 e y) (pderiv (lagW3 3) W_R) = 0) :
      ∀ q e y, eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0 := fun q ↦
    hstep (Or.inr (Or.inr rfl)) q 3 (by fin_cases q <;> decide) h3
  rcases hq0_cases with rfl | rfl | rfl | rfl
  · exact hfrom0 hq0
  · exact hfrom0 (hstep (Or.inr (Or.inl rfl)) 0 1 (by decide) hq0)
  · exact hfrom3 (hstep (Or.inr (Or.inl rfl)) 3 2 (by decide) hq0)
  · exact hfrom3 hq0

set_option maxHeartbeats 1600000 in
/-- **Pure-`e` `W_B` Cross-Kill (`ratio_indep_y_of_pure_e`):**
For ANY nonzero multiaffine pure-`e` `W_B` (`∀ d ∈ W_B.support, ∀ v ∈ d.support, Cube.weight v = 2`)
and ANY multiaffine `W_R`, the cross identity forces `W_R / W_B` to be independent of `y`! -/
private theorem ratio_indep_y_of_pure_e [CharZero K]
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hWB_e : ∀ d ∈ W_B.support, ∀ v ∈ d.support, Cube.weight v = 2)
    (hWB_ne : W_B ≠ 0)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  set QB := w2PolyOfPureE W_B
  have hQB_ma : ∀ k : Fin 6, QB.degreeOf k ≤ 1 := isMultiAffine_w2PolyOfPureE hWB_ma
  have hQB_ne : QB ≠ 0 := w2PolyOfPureE_ne_zero hWB_e hWB_ne
  -- Helper 1: Good center `ic ∈ {0, 2, 4}` where all 4 `q` satisfy (H1) closes immediately via `ratio_indep_y_of_good_center_w3_le1`!
  have hdone_of_good {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
      (hH1 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
            (miss2Vert ((ic.succAbove q).succAbove r) (((ic.succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)) :
      ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
        eval (vec23 e y) W_B * eval (vec23 e y') W_R = eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    have hH2 : ¬ (∀ (e : Fin 6 → K) (u : K),
        eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * u + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B = 0) := by
      intro hall; apply hQB_ne; refine MvPolynomial.funext fun e ↦ ?_
      have h0 := hall e 0; rw [eval_w2PolyOfPureE hWB_e] at h0; simpa [QB] using h0
    exact ratio_indep_y_of_good_center_w3_le1 hic hc hs hWB_ma hWR_ma
      (fun a b hab x ↦ by
        have h0 : pderiv (lagW3 b) W_B = 0 := by
          ext d; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          by_cases hc0 : W_B.coeff (d + Finsupp.single (lagW3 b) 1) = 0
          · rw [hc0, zero_mul]
          · exfalso
            have h2 := hWB_e _ (mem_support_iff.mpr hc0) (lagW3 b) (Finsupp.mem_support_iff.mpr (by simp))
            rw [wt_lagW3_kw] at h2; omega
        rw [h0, map_zero, map_zero])
      hcross hH1 hH2
  -- Helper 2: If `∀ q e y, eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0`, then `W_R` is independent of `y`!
  have hdone_of_all_pderiv0 (hpd : ∀ (q : Fin 4) (e : Fin 6 → K) (y : Fin 4 → K),
      eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0) :
      ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
        eval (vec23 e y) W_B * eval (vec23 e y') W_R = eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    intro e y y'
    rw [eval_w2PolyOfPureE hWB_e, eval_w2PolyOfPureE hWB_e]
    have hR_eq : eval (vec23 e y') W_R = eval (vec23 e y) W_R := by
      have hstep (q : Fin 4) (u : Fin 4 → K) (v : K) :
          eval (vec23 e (update u q v)) W_R = eval (vec23 e u) W_R := by
        have hvu : vec23 e (update u q v) = update (vec23 e u) (lagW3 q) v := by
          funext w; unfold vec23
          by_cases hw : w = lagW3 q
          · subst hw; simp [wt_lagW3_kw, lagW3Idx_lagW3_kw]
          · rw [update_of_ne hw]
            by_cases h2 : Cube.weight w = 2
            · simp [h2]
            · rw [ite_eq_right h2, ite_eq_right h2]
              by_cases h3 : Cube.weight w = 3
              · rw [ite_eq_left h3, ite_eq_left h3]
                have hne : lagW3Idx w ≠ q := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3, h])
                rw [update_of_ne hne]
              · simp [h3]
        rw [hvu, eval_update_linear_kw (hWR_ma (lagW3 q))]
        have hself := eval_update_linear_kw (hWR_ma (lagW3 q)) (vec23 e u) (u q)
        have hu' : update (vec23 e u) (lagW3 q) (u q) = vec23 e u := by
          funext w; by_cases hw : w = lagW3 q
          · subst hw; simp [vec23, wt_lagW3_kw, lagW3Idx_lagW3_kw]
          · rw [update_of_ne hw]
        rw [hu'] at hself; rw [hpd q e u, mul_zero] at hself ⊢; linear_combination -hself
      have h0 := hstep 0 y (y' 0)
      have h1 := hstep 1 (update y 0 (y' 0)) (y' 1)
      have h2 := hstep 2 (update (update y 0 (y' 0)) 1 (y' 1)) (y' 2)
      have h3 := hstep 3 (update (update (update y 0 (y' 0)) 1 (y' 1)) 2 (y' 2)) (y' 3)
      have heq : update (update (update (update y 0 (y' 0)) 1 (y' 1)) 2 (y' 2)) 3 (y' 3) = y' := by
        funext i; fin_cases i <;> simp [update]
      rw [heq] at h3; exact h3.trans (h2.trans (h1.trans h0))
    rw [hR_eq]
  -- Helper 3: Failing (H1) at `(ic, q)` means `QB` vanishes on the hyperplane `Λ_{ic, q} = 0`!
  -- Package the 12 explicit hyperplane-vanishing consequences cleanly (non-dependent `match` avoids motive issues):
  let vanEq0 (q : Fin 4) (e' : Fin 6 → K) : Prop :=
    match q with
    | 0 => -(c₁ + c₂) * e' 3 + c₂ * e' 4 + c₁ * e' 5 = 0
    | 1 => c₂ * e' 3 - (c₁ + c₂) * e' 4 + c₁ * e' 5 = 0
    | 2 => c₁ * e' 3 - (c₁ + c₂) * e' 4 + c₂ * e' 5 = 0
    | 3 => c₁ * e' 3 + c₂ * e' 4 - (c₁ + c₂) * e' 5 = 0
  let vanEq2 (q : Fin 4) (e' : Fin 6 → K) : Prop :=
    match q with
    | 0 => -(c₁ + c₂) * e' 1 + c₂ * e' 2 + c₁ * e' 5 = 0
    | 1 => c₂ * e' 1 - (c₁ + c₂) * e' 2 + c₁ * e' 5 = 0
    | 2 => c₁ * e' 0 - (c₁ + c₂) * e' 2 + c₂ * e' 4 = 0
    | 3 => c₁ * e' 0 + c₂ * e' 2 - (c₁ + c₂) * e' 4 = 0
  let vanEq4 (q : Fin 4) (e' : Fin 6 → K) : Prop :=
    match q with
    | 0 => -(c₁ + c₂) * e' 0 + c₂ * e' 1 + c₁ * e' 3 = 0
    | 1 => c₂ * e' 0 - (c₁ + c₂) * e' 1 + c₁ * e' 3 = 0
    | 2 => c₁ * e' 0 - (c₁ + c₂) * e' 1 + c₂ * e' 3 = 0
    | 3 => c₁ * e' 0 + c₂ * e' 1 - (c₁ + c₂) * e' 3 = 0
  have hvan_ic0 (q : Fin 4)
      (hfail : ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 0 e t
            (miss2Vert (((0 : Fin 5).succAbove q).succAbove r) ((((0 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0) :
      ∀ e' : Fin 6 → K, vanEq0 q e' → eval e' QB = 0 := by
    intro e' heq
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    rcases hq with rfl | rfl | rfl | rfl
    · have h := hfail ![e' 0, e' 1, e' 2, 0, 0, 0] ![0, e' 5, e' 4, e' 3] (by dsimp only [vanEq0] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 0 ![e' 0, e' 1, e' 2, 0, 0, 0] ![0, e' 5, e' 4, e' 3]) ((0 : Fin 5).succAbove 0) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.1
        change (match starIdxC 0 (Fin.insertNth 1 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![e' 0, 0, 0, e' 1, e' 2, 0] ![e' 5, 0, e' 4, e' 3] (by dsimp only [vanEq0] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 0 ![e' 0, 0, 0, e' 1, e' 2, 0] ![e' 5, 0, e' 4, e' 3]) ((0 : Fin 5).succAbove 1) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.2.1
        change (match starIdxC 0 (Fin.insertNth 2 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, e' 0, 0, e' 1, 0, e' 2] ![e' 5, e' 4, 0, e' 3] (by dsimp only [vanEq0] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 0 ![0, e' 0, 0, e' 1, 0, e' 2] ![e' 5, e' 4, 0, e' 3]) ((0 : Fin 5).succAbove 2) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.2.2.1
        change (match starIdxC 0 (Fin.insertNth 3 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, 0, e' 0, 0, e' 1, e' 2] ![e' 5, e' 4, e' 3, 0] (by dsimp only [vanEq0] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 0 ![0, 0, e' 0, 0, e' 1, e' 2] ![e' 5, e' 4, e' 3, 0]) ((0 : Fin 5).succAbove 3) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.2.2.2
        change (match starIdxC 0 (Fin.insertNth 4 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
  have hvan_ic2 (q : Fin 4)
      (hfail : ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
            (miss2Vert (((2 : Fin 5).succAbove q).succAbove r) ((((2 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0) :
      ∀ e' : Fin 6 → K, vanEq2 q e' → eval e' QB = 0 := by
    intro e' heq
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    rcases hq with rfl | rfl | rfl | rfl
    · have h := hfail ![e' 0, e' 3, e' 4, 0, 0, 0] ![0, e' 5, e' 2, e' 1] (by dsimp only [vanEq2] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 2 ![e' 0, e' 3, e' 4, 0, 0, 0] ![0, e' 5, e' 2, e' 1]) ((2 : Fin 5).succAbove 0) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.1
        change (match starIdxC 2 (Fin.insertNth 0 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![e' 0, 0, 0, e' 3, e' 4, 0] ![e' 5, 0, e' 2, e' 1] (by dsimp only [vanEq2] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 2 ![e' 0, 0, 0, e' 3, e' 4, 0] ![e' 5, 0, e' 2, e' 1]) ((2 : Fin 5).succAbove 1) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.1
        change (match starIdxC 2 (Fin.insertNth 1 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, e' 1, 0, e' 3, 0, e' 5] ![e' 4, e' 2, 0, e' 0] (by dsimp only [vanEq2] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 2 ![0, e' 1, 0, e' 3, 0, e' 5] ![e' 4, e' 2, 0, e' 0]) ((2 : Fin 5).succAbove 2) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.2.1
        change (match starIdxC 2 (Fin.insertNth 3 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, 0, e' 1, 0, e' 3, e' 5] ![e' 4, e' 2, e' 0, 0] (by dsimp only [vanEq2] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 2 ![0, 0, e' 1, 0, e' 3, e' 5] ![e' 4, e' 2, e' 0, 0]) ((2 : Fin 5).succAbove 3) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.2.2
        change (match starIdxC 2 (Fin.insertNth 4 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
  have hvan_ic4 (q : Fin 4)
      (hfail : ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC 4 e t) ((4 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 4 e t
            (miss2Vert (((4 : Fin 5).succAbove q).succAbove r) ((((4 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0) :
      ∀ e' : Fin 6 → K, vanEq4 q e' → eval e' QB = 0 := by
    intro e' heq
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    rcases hq with rfl | rfl | rfl | rfl
    · have h := hfail ![e' 2, e' 4, e' 5, 0, 0, 0] ![0, e' 3, e' 1, e' 0] (by dsimp only [vanEq4] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 4 ![e' 2, e' 4, e' 5, 0, 0, 0] ![0, e' 3, e' 1, e' 0]) ((4 : Fin 5).succAbove 0) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.1
        change (match starIdxC 4 (Fin.insertNth 0 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![e' 2, 0, 0, e' 4, e' 5, 0] ![e' 3, 0, e' 1, e' 0] (by dsimp only [vanEq4] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 4 ![e' 2, 0, 0, e' 4, e' 5, 0] ![e' 3, 0, e' 1, e' 0]) ((4 : Fin 5).succAbove 1) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.2.1
        change (match starIdxC 4 (Fin.insertNth 1 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, e' 2, 0, e' 4, 0, e' 5] ![e' 3, e' 1, 0, e' 0] (by dsimp only [vanEq4] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 4 ![0, e' 2, 0, e' 4, 0, e' 5] ![e' 3, e' 1, 0, e' 0]) ((4 : Fin 5).succAbove 2) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.2.2.1
        change (match starIdxC 4 (Fin.insertNth 2 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, 0, e' 2, 0, e' 4, e' 5] ![e' 3, e' 1, e' 0, 0] (by dsimp only [vanEq4] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 4 ![0, 0, e' 2, 0, e' 4, e' 5] ![e' 3, e' 1, e' 0, 0]) ((4 : Fin 5).succAbove 3) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.2.2.2
        change (match starIdxC 4 (Fin.insertNth 3 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
  -- Helper 4: Given a single `(ic = 2, q)` satisfying (H1) in the degenerate cases `c₂ = 0` (`q ∈ {0, 1}`)
  -- or `c₁ + c₂ = 0` (`q ∈ {1, 2}`), kill `∂_{y_q} W_R = 0` on `vec23`, then fire `pure_e_domino_all_y`!
  have hkill_pderiv_ic2_two_eq (q r₁ r₂ r₃ : Fin 4)
      (hdistinct : r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ q ≠ r₁ ∧ q ≠ r₂ ∧ q ≠ r₃)
      (hnull_eq : ∀ t : Fin 4 → K, t r₁ = t r₂ → nullPlane c₁ c₂ q t)
      (hH1q : ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
            (miss2Vert (((2 : Fin 5).succAbove q).succAbove r) ((((2 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0))
      (hkill_BCD : ∀ (B C D : MvPolynomial (Fin 6) K),
        (∀ k : Fin 6, B.degreeOf k ≤ 1) → (∀ k : Fin 6, C.degreeOf k ≤ 1) → (∀ k : Fin 6, D.degreeOf k ≤ 1) →
        starLPolyC 2 c₁ c₂ r₁ * B + starLPolyC 2 c₁ c₂ r₂ * C = 0 →
        starCPolyC 2 c₁ c₂ r₁ * B + starCPolyC 2 c₁ c₂ r₂ * C + MvPolynomial.C s * D = 0 →
        B = 0 ∧ C = 0 ∧ D = 0) :
      ∀ (e : Fin 6 → K) (y : Fin 4 → K), eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0 := by
    have hWB_pd0 : pderiv (lagW3 q) W_B = 0 := by
      ext d; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hc0 : W_B.coeff (d + Finsupp.single (lagW3 q) 1) = 0
      · rw [hc0, zero_mul]
      · exfalso
        have h2 := hWB_e _ (mem_support_iff.mpr hc0) (lagW3 q) (Finsupp.mem_support_iff.mpr (by simp))
        rw [wt_lagW3_kw] at h2; omega
    set Pq := pderiv (lagW3 q) W_R
    have hPq_ma : IsMultiAffine Pq := fun v ↦ (pderiv_degreeOf_le_bt (lagW3 q) v W_R).trans (hWR_ma v)
    have hPq_q0 : Pq.degreeOf (lagW3 q) = 0 := degreeOf_pderiv_self_eq_zero_bt (hWR_ma (lagW3 q))
    -- Fix `y₃ : K` and slice `Pq` at `y r₃ = y₃, y r₁ = 0, y r₂ = 0` (and its `r₁, r₂` derivatives) into `Fin 6` polynomials `A, B, C, D`!
    have hfixed_y3 (y₃ : K) :
        ∀ (e : Fin 6 → K) (y : Fin 4 → K), y r₃ = y₃ → eval (vec23 e y) Pq = 0 := by
      let sub0 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
        if Cube.weight v = 2 then X (w2Idx4 v)
        else if v = lagW3 r₃ then MvPolynomial.C y₃ else 0
      let A : MvPolynomial (Fin 6) K := eval₂ MvPolynomial.C sub0 (pderiv (lagW3 r₁) (pderiv (lagW3 r₂) Pq))
      let B : MvPolynomial (Fin 6) K := eval₂ MvPolynomial.C sub0 (pderiv (lagW3 r₁) Pq)
      let C' : MvPolynomial (Fin 6) K := eval₂ MvPolynomial.C sub0 (pderiv (lagW3 r₂) Pq)
      let D : MvPolynomial (Fin 6) K := eval₂ MvPolynomial.C sub0 Pq
      have hsub0_ma (F : MvPolynomial (Vertex 4) K) (hF : IsMultiAffine F) (k : Fin 6) :
          (eval₂ MvPolynomial.C sub0 F).degreeOf k ≤ 1 := by
        conv_lhs => rw [F.as_sum, eval₂_sum]
        refine (degreeOf_sum_le k _ _).trans (Finset.sup_le fun d hd ↦ ?_)
        rw [eval₂_monomial]; refine (degreeOf_mul_le k _ _).trans ?_; rw [degreeOf_C, zero_add]
        refine (degreeOf_prod_le k _ _).trans ?_
        have hterm : ∀ v ∈ d.support, ((sub0 v) ^ d v).degreeOf k ≤ if v = w2Vert4 k then d v else 0 := fun v _ ↦ by
          refine (degreeOf_pow_le k _ _).trans ?_; dsimp only [sub0]
          by_cases h2 : Cube.weight v = 2
          · rw [ite_eq_left h2, degreeOf_X]
            by_cases hvk : v = w2Vert4 k
            · subst hvk; rw [w2Idx4_w2Vert4_kw]; simp
            · have hne : w2Idx4 v ≠ k := fun h ↦ hvk (by rw [← w2Vert4_w2Idx4_kw v h2, h])
              simp [hvk, hne, Ne.symm hne]
          · rw [ite_eq_right h2]
            split_ifs <;> simp [degreeOf_C, degreeOf_zero]
        refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_ite_eq']
        split_ifs with hv
        · exact (monomial_le_degreeOf (w2Vert4 k) hd).trans (hF (w2Vert4 k))
        · exact Nat.zero_le _
      have hdecomp (e : Fin 6 → K) (y : Fin 4 → K) (hy3 : y r₃ = y₃) :
          eval (vec23 e y) Pq =
            eval e A * y r₁ * y r₂ + eval e B * y r₁ + eval e C' * y r₂ + eval e D := by
        -- Expand linearly in `lagW3 r₁`, then in `lagW3 r₂`!
        let v0 : Vertex 4 → K := fun v ↦ eval e (sub0 v)
        have hsub_ev (F : MvPolynomial (Vertex 4) K) : eval e (eval₂ MvPolynomial.C sub0 F) = eval v0 F :=
          eval_eval₂_C_kw sub0 e F
        have hvec_eq : eval (vec23 e y) Pq = eval (update (update v0 (lagW3 r₁) (y r₁)) (lagW3 r₂) (y r₂)) Pq := by
          have hv_eq : ∀ w : Vertex 4, w ≠ lagW3 q →
              vec23 e y w = update (update v0 (lagW3 r₁) (y r₁)) (lagW3 r₂) (y r₂) w := fun w hwq ↦ by
            by_cases hwr2 : w = lagW3 r₂
            · subst hwr2; simp [vec23, wt_lagW3_kw, lagW3Idx_lagW3_kw]
            · rw [update_of_ne hwr2]
              by_cases hwr1 : w = lagW3 r₁
              · subst hwr1; simp [vec23, wt_lagW3_kw, lagW3Idx_lagW3_kw]
              · rw [update_of_ne hwr1]; unfold vec23 v0 sub0
                by_cases h2 : Cube.weight w = 2
                · simp [h2]
                · rw [ite_eq_right h2, ite_eq_right h2]
                  by_cases h3 : Cube.weight w = 3
                  · rw [ite_eq_left h3]
                    have hwr3 : w = lagW3 r₃ := by
                      have hall : ∀ (a b c d x : Fin 4), a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
                          x = a ∨ x = b ∨ x = c ∨ x = d := by decide
                      rcases hall r₁ r₂ r₃ q (lagW3Idx w) hdistinct.1 hdistinct.2.1 hdistinct.2.2.1
                          hdistinct.2.2.2.1 hdistinct.2.2.2.2.1 hdistinct.2.2.2.2.2 with h | h | h | h
                      · exact absurd (by rw [← lagW3_lagW3Idx_kw w h3, h]) hwr1
                      · exact absurd (by rw [← lagW3_lagW3Idx_kw w h3, h]) hwr2
                      · rw [← lagW3_lagW3Idx_kw w h3, h]
                      · exact absurd (by rw [← lagW3_lagW3Idx_kw w h3, h]) hwq
                    subst hwr3; simp [lagW3Idx_lagW3_kw, hy3]
                  · have hne3 : w ≠ lagW3 r₃ := fun h ↦ h3 (by rw [h, wt_lagW3_kw])
                    simp [h3, hne3]
          exact eval_eq_of_degreeOf_eq_zero_kw hPq_q0 _ _ hv_eq
        have hstep2 : eval (update (update v0 (lagW3 r₁) (y r₁)) (lagW3 r₂) (y r₂)) Pq =
            eval (update v0 (lagW3 r₁) (y r₁)) Pq +
            y r₂ * eval (update v0 (lagW3 r₁) (y r₁)) (pderiv (lagW3 r₂) Pq) := by
          have h := eval_update_linear_kw (hPq_ma (lagW3 r₂)) (update v0 (lagW3 r₁) (y r₁)) (y r₂)
          have hne12 : lagW3 r₁ ≠ lagW3 r₂ := fun h ↦ hdistinct.1 (by have := congrArg lagW3Idx h; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)
          have hcomm : update (update v0 (lagW3 r₁) (y r₁)) (lagW3 r₂) 0 = update v0 (lagW3 r₁) (y r₁) := by
            funext w; by_cases hw : w = lagW3 r₂
            · subst hw; rw [update_self, update_of_ne hne12.symm]
              simp [v0, sub0, show Cube.weight (lagW3 r₂) ≠ 2 by rw [wt_lagW3_kw]; omega,
                show lagW3 r₂ ≠ lagW3 r₃ from fun h ↦ hdistinct.2.2.1 (by have := congrArg lagW3Idx h; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)]
            · rw [update_of_ne hw]
          rw [hcomm, add_comm] at h; exact h
        have hzero_r1 : update v0 (lagW3 r₁) 0 = v0 := by
          funext w; by_cases hw : w = lagW3 r₁
          · subst hw; simp [v0, sub0, show Cube.weight (lagW3 r₁) ≠ 2 by rw [wt_lagW3_kw]; omega,
              show lagW3 r₁ ≠ lagW3 r₃ from fun h ↦ hdistinct.2.1 (by have := congrArg lagW3Idx h; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)]
          · rw [update_of_ne hw]
        have hstep1a := eval_update_linear_kw (hPq_ma (lagW3 r₁)) v0 (y r₁)
        rw [hzero_r1] at hstep1a
        have hstep1b := eval_update_linear_kw ((pderiv_degreeOf_le_bt (lagW3 r₂) (lagW3 r₁) Pq).trans (hPq_ma (lagW3 r₁))) v0 (y r₁)
        rw [hzero_r1] at hstep1b
        rw [hvec_eq, hstep2, hstep1a, hstep1b]
        dsimp only [A, B, C', D]; rw [hsub_ev, hsub_ev, hsub_ev, hsub_ev]; ring
      have hopen_ne : QB * starLPolyC 2 c₁ c₂ r₁ * starLPolyC 2 c₁ c₂ r₂ * starLPolyC 2 c₁ c₂ r₃ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hQB_ne (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc r₁))
          (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc r₂))
          (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc r₃)
      have hpoint (e : Fin 6 → K) (he : eval e (QB * starLPolyC 2 c₁ c₂ r₁ * starLPolyC 2 c₁ c₂ r₂ * starLPolyC 2 c₁ c₂ r₃) ≠ 0) :
          eval e A = 0 ∧
          eval e (starLPolyC 2 c₁ c₂ r₁ * B + starLPolyC 2 c₁ c₂ r₂ * C') = 0 ∧
          eval e (starCPolyC 2 c₁ c₂ r₁ * B + starCPolyC 2 c₁ c₂ r₂ * C' + MvPolynomial.C s * D) = 0 := by
        simp only [map_mul] at he
        have hQe := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul he))
        have hLr1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul he))
        have hLr2 := right_ne_zero_of_mul (left_ne_zero_of_mul he)
        have hLr3 := right_ne_zero_of_mul he
        let t_of (u : K) : Fin 4 → K := fun r ↦
          if r = r₁ ∨ r = r₂ then u
          else if r = r₃ then (s * y₃ - eval e (starCPolyC 2 c₁ c₂ r₃)) / eval e (starLPolyC 2 c₁ c₂ r₃)
          else 0
        have hnull_u (u : K) : nullPlane c₁ c₂ q (t_of u) :=
          hnull_eq (t_of u) (by simp [t_of])
        have hz_r1 (u : K) : (eval e (starLPolyC 2 c₁ c₂ r₁) * t_of u r₁ + eval e (starCPolyC 2 c₁ c₂ r₁)) / s =
            (eval e (starLPolyC 2 c₁ c₂ r₁) * u + eval e (starCPolyC 2 c₁ c₂ r₁)) / s := by simp [t_of]
        have hz_r2 (u : K) : (eval e (starLPolyC 2 c₁ c₂ r₂) * t_of u r₂ + eval e (starCPolyC 2 c₁ c₂ r₂)) / s =
            (eval e (starLPolyC 2 c₁ c₂ r₂) * u + eval e (starCPolyC 2 c₁ c₂ r₂)) / s := by simp [t_of]
        have hz_r3 (u : K) : (eval e (starLPolyC 2 c₁ c₂ r₃) * t_of u r₃ + eval e (starCPolyC 2 c₁ c₂ r₃)) / s = y₃ := by
          dsimp only [t_of]; rw [if_neg (by push Not; exact ⟨hdistinct.2.1.symm, hdistinct.2.2.1.symm⟩), if_pos rfl,
            mul_div_cancel₀ _ hLr3]; field_simp [hs]; ring
        set l1 := eval e (starLPolyC 2 c₁ c₂ r₁)
        set l2 := eval e (starLPolyC 2 c₁ c₂ r₂)
        set k1 := eval e (starCPolyC 2 c₁ c₂ r₁)
        set k2 := eval e (starCPolyC 2 c₁ c₂ r₂)
        let p : Polynomial K :=
          Polynomial.C (l1 * l2 * eval e A / s ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C ((l1 * k2 + l2 * k1) * eval e A / s ^ 2 + (l1 * eval e B + l2 * eval e C') / s) * Polynomial.X +
          Polynomial.C (k1 * k2 * eval e A / s ^ 2 + (k1 * eval e B + k2 * eval e C') / s + eval e D)
        have hp0 : p = 0 := Polynomial.funext fun u ↦ by
          have hwr := nullPlane_wronskian_of_cross (Or.inr (Or.inl rfl)) hc hs hWB_ma hWR_ma hcross q
            (by push Not at hH1q; exact hH1q) e (t_of u) (hnull_u u)
          dsimp only at hwr
          rw [hWB_pd0, map_zero, zero_mul, eval_w2PolyOfPureE hWB_e] at hwr
          have hval := (mul_eq_zero.mp hwr.symm).resolve_left hQe
          rw [hdecomp e _ (hz_r3 u)] at hval
          change eval e A * ((l1 * t_of u r₁ + k1) / s) * ((l2 * t_of u r₂ + k2) / s) +
              eval e B * ((l1 * t_of u r₁ + k1) / s) + eval e C' * ((l2 * t_of u r₂ + k2) / s) + eval e D = 0 at hval
          rw [hz_r1 u, hz_r2 u] at hval
          simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
          field_simp [hs] at hval ⊢; linear_combination hval
        have hc2 := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0
        have hc1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) hp0
        have hc0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) hp0
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          OfNat.one_ne_ofNat, zero_add, add_zero] at hc2 hc1 hc0
        have hA0 : eval e A = 0 :=
          (mul_eq_zero.mp ((div_eq_zero_iff.mp hc2).resolve_right (pow_ne_zero 2 hs))).resolve_left (mul_ne_zero hLr1 hLr2)
        rw [hA0, mul_zero, zero_div, zero_add] at hc1 hc0
        have h1 : eval e (starLPolyC 2 c₁ c₂ r₁ * B + starLPolyC 2 c₁ c₂ r₂ * C') = 0 := by
          simp only [map_add, map_mul]; exact (div_eq_zero_iff.mp hc1).resolve_right hs
        have h0 : eval e (starCPolyC 2 c₁ c₂ r₁ * B + starCPolyC 2 c₁ c₂ r₂ * C' + MvPolynomial.C s * D) = 0 := by
          simp only [map_add, map_mul, eval_C]
          field_simp [hs] at hc0; linear_combination hc0
        exact ⟨hA0, h1, h0⟩
      have hA0 : A = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_ne fun e he ↦ (hpoint e he).1
      have hBC : starLPolyC 2 c₁ c₂ r₁ * B + starLPolyC 2 c₁ c₂ r₂ * C' = 0 :=
        CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_ne fun e he ↦ (hpoint e he).2.1
      have hBCD : starCPolyC 2 c₁ c₂ r₁ * B + starCPolyC 2 c₁ c₂ r₂ * C' + MvPolynomial.C s * D = 0 :=
        CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_ne fun e he ↦ (hpoint e he).2.2
      have hB_ma : ∀ k : Fin 6, B.degreeOf k ≤ 1 := hsub0_ma _ (fun v ↦ (pderiv_degreeOf_le_bt (lagW3 r₁) v Pq).trans (hPq_ma v))
      have hC_ma : ∀ k : Fin 6, C'.degreeOf k ≤ 1 := hsub0_ma _ (fun v ↦ (pderiv_degreeOf_le_bt (lagW3 r₂) v Pq).trans (hPq_ma v))
      have hD_ma : ∀ k : Fin 6, D.degreeOf k ≤ 1 := hsub0_ma _ hPq_ma
      obtain ⟨hB0, hC0, hD0⟩ := hkill_BCD B C' D hB_ma hC_ma hD_ma hBC hBCD
      intro e y hy3
      rw [hdecomp e y hy3, hA0, hB0, hC0, hD0]; simp
    intro e y
    exact hfixed_y3 (y r₃) e y rfl
  -- Now dispatch the 4 cases of `(c₁, c₂)`!
  by_cases hc1 : c₁ = 0
  · -- Case 1: `c₁ = 0, c₂ ≠ 0`: one of `ic ∈ {0, 2, 4}` satisfies (H1) for all 4 `q`!
    have hc2 : c₂ ≠ 0 := hc.resolve_left (fun h ↦ h hc1)
    by_cases h0 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 0 e t
            (miss2Vert (((0 : Fin 5).succAbove q).succAbove r) ((((0 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)
    · exact hdone_of_good (Or.inl rfl) h0
    · by_cases h4 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
          eval (vec23 (faceW2 (starEtaC 4 e t) ((4 : Fin 5).succAbove q))
            (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 4 e t
              (miss2Vert (((4 : Fin 5).succAbove q).succAbove r) ((((4 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)
      · exact hdone_of_good (Or.inr (Or.inr rfl)) h4
      · refine hdone_of_good (Or.inr (Or.inl rfl)) fun q2 hfail2 ↦ ?_
        push Not at h0 h4
        obtain ⟨q0, hfail0⟩ := h0
        obtain ⟨q4, hfail4⟩ := h4
        have hv0 := hvan_ic0 q0 hfail0
        have hv2 := hvan_ic2 q2 hfail2
        have hv4 := hvan_ic4 q4 hfail4
        apply hQB_ne
        have hq2c : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 ∨ q2 = 3 :=
          (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q2
        have hq0c : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 ∨ q0 = 3 :=
          (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q0
        have hq4c : q4 = 0 ∨ q4 = 1 ∨ q4 = 2 ∨ q4 = 3 :=
          (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q4
        rcases hq2c with rfl | rfl | rfl | rfl
        · -- `q2 = 0`: `e_1 - e_2 = 0` vs `ic = 4` (`e_1 - e_0 = 0` or `e_1 - e_3 = 0`) at `i = 1`!
          have hv2' : ∀ e' : Fin 6 → K, (1 : K) * e' 1 + eval e' (-X 2) = 0 → eval e' QB = 0 := fun e' he ↦
            hv2 e' (by dsimp only [vanEq2]; rw [hc1]; simp at he; linear_combination -c₂ * he)
          rcases hq4c with rfl | rfl | rfl | rfl
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 0) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 0) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination c₂ * he))
        · -- `q2 = 1`: `e_1 - e_2 = 0` vs `ic = 4` at `i = 1`!
          have hv2' : ∀ e' : Fin 6 → K, (1 : K) * e' 1 + eval e' (-X 2) = 0 → eval e' QB = 0 := fun e' he ↦
            hv2 e' (by dsimp only [vanEq2]; rw [hc1]; simp at he; linear_combination c₂ * he)
          rcases hq4c with rfl | rfl | rfl | rfl
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 0) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 0) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination c₂ * he))
        · -- `q2 = 2`: `e_4 - e_2 = 0` vs `ic = 0` (`e_4 - e_3 = 0` or `e_4 - e_5 = 0`) at `i = 4`!
          have hv2' : ∀ e' : Fin 6 → K, (1 : K) * e' 4 + eval e' (-X 2) = 0 → eval e' QB = 0 := fun e' he ↦
            hv2 e' (by dsimp only [vanEq2]; rw [hc1]; simp at he; linear_combination c₂ * he)
          rcases hq0c with rfl | rfl | rfl | rfl
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 5) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 5) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination c₂ * he))
        · -- `q2 = 3`: `e_4 - e_2 = 0` vs `ic = 0` at `i = 4`!
          have hv2' : ∀ e' : Fin 6 → K, (1 : K) * e' 4 + eval e' (-X 2) = 0 → eval e' QB = 0 := fun e' he ↦
            hv2 e' (by dsimp only [vanEq2]; rw [hc1]; simp at he; linear_combination -c₂ * he)
          rcases hq0c with rfl | rfl | rfl | rfl
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 5) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 5) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination c₂ * he))
  · by_cases hc2 : c₂ = 0
    · -- Case 2: `c₂ = 0, c₁ ≠ 0`: on `ic = 2`, EITHER `q = 0` OR `q = 1` satisfies (H1)!
      have h01 : (¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ 0 t →
            eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 0))
              (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
                (miss2Vert (((2 : Fin 5).succAbove 0).succAbove r) ((((2 : Fin 5).succAbove 0).succAbove r).succAbove a))) / s)) W_B = 0)) ∨
          (¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ 1 t →
            eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 1))
              (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
                (miss2Vert (((2 : Fin 5).succAbove 1).succAbove r) ((((2 : Fin 5).succAbove 1).succAbove r).succAbove a))) / s)) W_B = 0)) := by
        by_contra hboth; push Not at hboth
        have hv0 := hvan_ic2 0 hboth.1
        have hv1 := hvan_ic2 1 hboth.2
        exact hQB_ne (eq_zero_of_vanish_two_hyperplanes (L₁ := -X 1) (L₂ := -X 2) (hQB_ma 5) one_ne_zero one_ne_zero
          (by simp [degreeOf_X]) (by simp [degreeOf_X])
          (fun h ↦ by have := congrArg (eval ![0, 1, 0, 0, 0, 0]) h; simp at this)
          (fun e' he ↦ hv0 e' (by dsimp only [vanEq2]; rw [hc2]; simp at he; linear_combination c₁ * he))
          (fun e' he ↦ hv1 e' (by dsimp only [vanEq2]; rw [hc2]; simp at he; linear_combination c₁ * he)))
      rcases h01 with hH1_0 | hH1_1
      · refine hdone_of_all_pderiv0 (pure_e_domino_all_y hc hs hWB_e hWB_ne hWR_ma hcross
          (hkill_pderiv_ic2_two_eq 0 1 3 2 (by decide) (fun t ht ↦ by simp [nullPlane, hc2, ht]) hH1_0 ?_))
        intro B C' D hB_ma hC_ma hD_ma hLC hCC
        -- `L_1 C_3 - L_3 C_1 = L_1 * L_3 * (X 1 - X 3)`, and `L_3 * (X 1 - X 3)` has `deg_1 = 2`, while `D` has `deg_1 ≤ 1`!
        have hid : starLPolyC 2 c₁ c₂ 1 * starCPolyC 2 c₁ c₂ 3 - starLPolyC 2 c₁ c₂ 3 * starCPolyC 2 c₁ c₂ 1 =
            starLPolyC 2 c₁ c₂ 1 * (starLPolyC 2 c₁ c₂ 3 * (X 1 - X 3)) := by
          unfold starLPolyC starCPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2, add_zero, zero_mul, sub_zero, map_zero]; ring
        have hmul0 : starLPolyC 2 c₁ c₂ 1 * (starLPolyC 2 c₁ c₂ 3 * (X 1 - X 3) * C' + MvPolynomial.C s * D) = 0 := by
          have h1 : starLPolyC 2 c₁ c₂ 1 * (starCPolyC 2 c₁ c₂ 1 * B + starCPolyC 2 c₁ c₂ 3 * C' + MvPolynomial.C s * D) -
              starCPolyC 2 c₁ c₂ 1 * (starLPolyC 2 c₁ c₂ 1 * B + starLPolyC 2 c₁ c₂ 3 * C') = 0 := by
            rw [hCC, hLC]; ring
          linear_combination h1 - C' * hid
        have hrel : (starLPolyC 2 c₁ c₂ 3 * (X 1 - X 3)) * C' = MvPolynomial.C (-s) * D := by
          have h0 := (mul_eq_zero.mp hmul0).resolve_left (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc 1)
          rw [map_neg]; linear_combination h0
        have hP2 : (starLPolyC 2 c₁ c₂ 3 * (X 1 - X 3)).degreeOf 1 = 2 := by
          refine degreeOf_lin_mul_eq_two hc1 one_ne_zero ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2, add_zero, zero_mul, sub_zero, map_zero]
            exact (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_mul_le 1 _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; simp))
              ((degreeOf_mul_le 1 _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; simp)))
          · exact (degreeOf_sub_le 1 _ _).trans (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, hc2, pderiv_X, Pi.single_apply]
          · simp [pderiv_X, Pi.single_apply]
        have hC0 : C' = 0 := eq_zero_of_deg2_mul_eq_deg0_mul_le1 hrel hP2 (by simp) (hD_ma 1)
        have hB0 : B = 0 := by
          rw [hC0, mul_zero, add_zero] at hLC
          exact (mul_eq_zero.mp hLC).resolve_left (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc 1)
        have hD0 : D = 0 := by
          rw [hB0, hC0, mul_zero, mul_zero, add_zero, zero_add] at hCC
          exact (mul_eq_zero.mp hCC).resolve_left (by simp [hs])
        exact ⟨hB0, hC0, hD0⟩
      · refine hdone_of_all_pderiv0 (pure_e_domino_all_y hc hs hWB_e hWB_ne hWR_ma hcross
          (hkill_pderiv_ic2_two_eq 1 0 2 3 (by decide) (fun t ht ↦ by simp [nullPlane, hc2, ht]) hH1_1 ?_))
        intro B C' D hB_ma hC_ma hD_ma hLC hCC
        -- `L_2 C_0 - L_0 C_2 = L_2 * L_0 * (X 4 - X 3)`, and `L_0 * (X 4 - X 3)` has `deg_4 = 2`, while `D` has `deg_4 ≤ 1`!
        have hid : starLPolyC 2 c₁ c₂ 2 * starCPolyC 2 c₁ c₂ 0 - starLPolyC 2 c₁ c₂ 0 * starCPolyC 2 c₁ c₂ 2 =
            starLPolyC 2 c₁ c₂ 2 * (starLPolyC 2 c₁ c₂ 0 * (X 4 - X 3)) := by
          unfold starLPolyC starCPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2, add_zero, zero_mul, sub_zero, map_zero]; ring
        have hmul0 : starLPolyC 2 c₁ c₂ 2 * (starLPolyC 2 c₁ c₂ 0 * (X 4 - X 3) * B + MvPolynomial.C s * D) = 0 := by
          have h1 : starLPolyC 2 c₁ c₂ 2 * (starCPolyC 2 c₁ c₂ 0 * B + starCPolyC 2 c₁ c₂ 2 * C' + MvPolynomial.C s * D) -
              starCPolyC 2 c₁ c₂ 2 * (starLPolyC 2 c₁ c₂ 0 * B + starLPolyC 2 c₁ c₂ 2 * C') = 0 := by
            rw [hCC, hLC]; ring
          linear_combination h1 - B * hid
        have hrel : (starLPolyC 2 c₁ c₂ 0 * (X 4 - X 3)) * B = MvPolynomial.C (-s) * D := by
          have h0 := (mul_eq_zero.mp hmul0).resolve_left (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc 2)
          rw [map_neg]; linear_combination h0
        have hP2 : (starLPolyC 2 c₁ c₂ 0 * (X 4 - X 3)).degreeOf 4 = 2 := by
          refine degreeOf_lin_mul_eq_two hc1 one_ne_zero ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2, add_zero, zero_mul, sub_zero, map_zero]
            exact (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_mul_le 4 _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; simp))
              ((degreeOf_mul_le 4 _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; simp)))
          · exact (degreeOf_sub_le 4 _ _).trans (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, hc2, pderiv_X, Pi.single_apply]
          · simp [pderiv_X, Pi.single_apply]
        have hB0 : B = 0 := eq_zero_of_deg2_mul_eq_deg0_mul_le1 hrel hP2 (by simp) (hD_ma 4)
        have hC0 : C' = 0 := by
          rw [hB0, mul_zero, zero_add] at hLC
          exact (mul_eq_zero.mp hLC).resolve_left (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc 2)
        have hD0 : D = 0 := by
          rw [hB0, hC0, mul_zero, mul_zero, add_zero, zero_add] at hCC
          exact (mul_eq_zero.mp hCC).resolve_left (by simp [hs])
        exact ⟨hB0, hC0, hD0⟩
    · by_cases hc12 : c₁ + c₂ = 0
      · -- Case 3: `c₁ + c₂ = 0, c₁ ≠ 0`: EITHER `ic = 0` satisfies (H1) for all 4 `q`, OR `ic = 2` satisfies (H1) at `q = 1` or `q = 2`!
        have hc2_eq : c₂ = -c₁ := by linear_combination hc12
        by_cases h0 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
            eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
              (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 0 e t
                (miss2Vert (((0 : Fin 5).succAbove q).succAbove r) ((((0 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)
        · exact hdone_of_good (Or.inl rfl) h0
        · have h12 : (¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ 1 t →
                eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 1))
                  (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
                    (miss2Vert (((2 : Fin 5).succAbove 1).succAbove r) ((((2 : Fin 5).succAbove 1).succAbove r).succAbove a))) / s)) W_B = 0)) ∨
              (¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ 2 t →
                eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 2))
                  (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
                    (miss2Vert (((2 : Fin 5).succAbove 2).succAbove r) ((((2 : Fin 5).succAbove 2).succAbove r).succAbove a))) / s)) W_B = 0)) := by
            by_contra hboth; push Not at hboth h0
            obtain ⟨q0, hfail0⟩ := h0
            have hv0 := hvan_ic0 q0 hfail0
            have hv1 := hvan_ic2 1 hboth.1
            have hv2 := hvan_ic2 2 hboth.2
            apply hQB_ne
            have hq0c : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 ∨ q0 = 3 :=
              (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q0
            rcases hq0c with rfl | rfl | rfl | rfl
            · exact eq_zero_of_vanish_two_hyperplanes (L₁ := -X 1) (L₂ := -X 4) (hQB_ma 5) one_ne_zero one_ne_zero
                (by simp [degreeOf_X]) (by simp [degreeOf_X])
                (fun h ↦ by have := congrArg (eval ![0, 1, 0, 0, 0, 0]) h; simp at this)
                (fun e' he ↦ hv1 e' (by dsimp only [vanEq2]; rw [hc2_eq]; simp at he; linear_combination c₁ * he))
                (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc2_eq]; simp at he; linear_combination c₁ * he))
            · exact eq_zero_of_vanish_two_hyperplanes (L₁ := -X 1) (L₂ := -X 3) (hQB_ma 5) one_ne_zero one_ne_zero
                (by simp [degreeOf_X]) (by simp [degreeOf_X])
                (fun h ↦ by have := congrArg (eval ![0, 1, 0, 0, 0, 0]) h; simp at this)
                (fun e' he ↦ hv1 e' (by dsimp only [vanEq2]; rw [hc2_eq]; simp at he; linear_combination c₁ * he))
                (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc2_eq]; simp at he; linear_combination c₁ * he))
            · exact eq_zero_of_vanish_two_hyperplanes (L₁ := -X 1) (L₂ := -X 3) (hQB_ma 5) one_ne_zero one_ne_zero
                (by simp [degreeOf_X]) (by simp [degreeOf_X])
                (fun h ↦ by have := congrArg (eval ![0, 1, 0, 0, 0, 0]) h; simp at this)
                (fun e' he ↦ hv1 e' (by dsimp only [vanEq2]; rw [hc2_eq]; simp at he; linear_combination c₁ * he))
                (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc2_eq]; simp at he; linear_combination -c₁ * he))
            · exact eq_zero_of_vanish_two_hyperplanes (L₁ := -X 0) (L₂ := -X 3) (hQB_ma 4) one_ne_zero one_ne_zero
                (by simp [degreeOf_X]) (by simp [degreeOf_X])
                (fun h ↦ by have := congrArg (eval ![1, 0, 0, 0, 0, 0]) h; simp at this)
                (fun e' he ↦ hv2 e' (by dsimp only [vanEq2]; rw [hc2_eq]; simp at he; linear_combination -c₁ * he))
                (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc2_eq]; simp at he; linear_combination -c₁ * he))
          -- Helper for both `q = 1` and `q = 2` (`r₁ = 0, r₂ = 3`): our 10-line `pderiv 3` kill!
          have hkill_03 : ∀ (B C' D : MvPolynomial (Fin 6) K),
              (∀ k : Fin 6, B.degreeOf k ≤ 1) → (∀ k : Fin 6, C'.degreeOf k ≤ 1) → (∀ k : Fin 6, D.degreeOf k ≤ 1) →
              starLPolyC 2 c₁ c₂ 0 * B + starLPolyC 2 c₁ c₂ 3 * C' = 0 →
              starCPolyC 2 c₁ c₂ 0 * B + starCPolyC 2 c₁ c₂ 3 * C' + MvPolynomial.C s * D = 0 →
              B = 0 ∧ C' = 0 ∧ D = 0 := by
            intro B C' D hB_ma hC_ma hD_ma hLC hCC
            have hid : starLPolyC 2 c₁ c₂ 0 * starCPolyC 2 c₁ c₂ 3 - starLPolyC 2 c₁ c₂ 3 * starCPolyC 2 c₁ c₂ 0 =
                starLPolyC 2 c₁ c₂ 0 * (starLPolyC 2 c₁ c₂ 3 * (X 4 - X 1)) := by
              unfold starLPolyC starCPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2_eq, add_neg_cancel, map_zero, map_neg]; ring
            have hmul0 : starLPolyC 2 c₁ c₂ 0 * (starLPolyC 2 c₁ c₂ 3 * (X 4 - X 1) * C' + MvPolynomial.C s * D) = 0 := by
              have h1 : starLPolyC 2 c₁ c₂ 0 * (starCPolyC 2 c₁ c₂ 0 * B + starCPolyC 2 c₁ c₂ 3 * C' + MvPolynomial.C s * D) -
                  starCPolyC 2 c₁ c₂ 0 * (starLPolyC 2 c₁ c₂ 0 * B + starLPolyC 2 c₁ c₂ 3 * C') = 0 := by
                rw [hCC, hLC]; ring
              linear_combination h1 - C' * hid
            have hrel : MvPolynomial.C c₁ * (X 3 - X 0) * (X 4 - X 1) * C' + MvPolynomial.C s * D = 0 := by
              have h0 := (mul_eq_zero.mp hmul0).resolve_left (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc 0)
              have hL3 : starLPolyC 2 c₁ c₂ 3 = MvPolynomial.C c₁ * (X 3 - X 0) := by
                unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2_eq, add_neg_cancel, map_zero, map_neg]; ring
              rw [hL3] at h0; linear_combination h0
            -- Take `pderiv 3 (pderiv 3 _)` of `hrel`: since `D.degreeOf 3 ≤ 1` and `C'.degreeOf 3 ≤ 1`,
            -- we get `2 * c₁ * (X 4 - X 1) * pderiv 3 C' = 0` ⇒ `pderiv 3 C' = 0`!
            have hpd2_zero (P : MvPolynomial (Fin 6) K) (hP : P.degreeOf 3 ≤ 1) : pderiv 3 (pderiv 3 P) = 0 := by
              have hd0 := degreeOf_pderiv_self_eq_zero_bt hP
              ext m; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
              have h0 : (pderiv 3 P).coeff (m + Finsupp.single 3 1) = 0 := by
                by_contra hne
                have := monomial_le_degreeOf 3 (mem_support_iff.mpr hne)
                rw [hd0, Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
              rw [h0, zero_mul]
            have hpd_rel := congrArg (fun P ↦ pderiv 3 (pderiv 3 P)) hrel
            simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
              show (0 : Fin 6) ≠ 3 by decide, show (1 : Fin 6) ≠ 3 by decide, show (4 : Fin 6) ≠ 3 by decide,
              ↓reduceIte, map_sub, zero_mul, mul_zero, zero_add, add_zero, sub_zero, one_mul, mul_one,
              hpd2_zero C' (hC_ma 3), hpd2_zero D (hD_ma 3)] at hpd_rel
            have hpdC_mul : (MvPolynomial.C (2 * c₁) * (X 4 - X 1)) * pderiv 3 C' = 0 := by
              simp only [map_mul, map_ofNat]; linear_combination hpd_rel
            have hfac_ne : (MvPolynomial.C (2 * c₁) * (X 4 - X 1) : MvPolynomial (Fin 6) K) ≠ 0 := fun h0 ↦ by
              have := congrArg (eval ![0, 0, 0, 0, 1, 0]) h0
              simp at this; exact hc1 this
            have hpdC0 : pderiv 3 C' = 0 := (mul_eq_zero.mp hpdC_mul).resolve_left hfac_ne
            -- Rewrite `hLC` as `C c₁ * ((X 3 - X 5) * B + (X 3 - X 0) * C') = 0`!
            have hLC' : (X 3 - X 5) * B + (X 3 - X 0) * C' = 0 := by
              have hL0 : starLPolyC 2 c₁ c₂ 0 = MvPolynomial.C c₁ * (X 3 - X 5) := by
                unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2_eq, add_neg_cancel, map_zero, map_neg]; ring
              have hL3 : starLPolyC 2 c₁ c₂ 3 = MvPolynomial.C c₁ * (X 3 - X 0) := by
                unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2_eq, add_neg_cancel, map_zero, map_neg]; ring
              rw [hL0, hL3] at hLC
              exact (mul_eq_zero.mp (by linear_combination hLC : MvPolynomial.C c₁ * ((X 3 - X 5) * B + (X 3 - X 0) * C') = 0)).resolve_left (by simp [hc1])
            -- `pderiv 3 (pderiv 3 hLC')` kills `pderiv 3 B = 0`!
            have hpd_LC2 := congrArg (fun P ↦ pderiv 3 (pderiv 3 P)) hLC'
            simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
              show (0 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 3 by decide, ↓reduceIte, map_sub,
              zero_mul, mul_zero, zero_add, add_zero, sub_zero, one_mul, mul_one,
              hpdC0, hpd2_zero B (hB_ma 3)] at hpd_LC2
            have hpdB0 : pderiv 3 B = 0 := by
              have h2 : MvPolynomial.C (2 : K) * pderiv 3 B = 0 := by simp only [map_ofNat]; linear_combination hpd_LC2
              exact (mul_eq_zero.mp h2).resolve_left (by simp)
            -- `pderiv 3 hLC'` gives `B + C' = 0`!
            have hpd_LC1 := congrArg (pderiv 3) hLC'
            simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
              show (0 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 3 by decide, ↓reduceIte, map_sub,
              zero_mul, mul_zero, zero_add, add_zero, sub_zero, one_mul, mul_one, hpdB0, hpdC0] at hpd_LC1
            have hB_eq : B = -C' := by linear_combination hpd_LC1
            rw [hB_eq] at hLC'
            have hC_mul : (X 5 - X 0) * C' = 0 := by linear_combination hLC'
            have h50_ne : (X 5 - X 0 : MvPolynomial (Fin 6) K) ≠ 0 := fun h0 ↦ by
              have := congrArg (eval ![0, 0, 0, 0, 0, 1]) h0; simp at this
            have hC0 : C' = 0 := (mul_eq_zero.mp hC_mul).resolve_left h50_ne
            have hB0 : B = 0 := by rw [hB_eq, hC0, neg_zero]
            have hD0 : D = 0 := by
              rw [hB0, hC0, mul_zero, mul_zero, add_zero, zero_add] at hCC
              exact (mul_eq_zero.mp hCC).resolve_left (by simp [hs])
            exact ⟨hB0, hC0, hD0⟩
          rcases h12 with hH1_1 | hH1_2
          · exact hdone_of_all_pderiv0 (pure_e_domino_all_y hc hs hWB_e hWB_ne hWR_ma hcross
              (hkill_pderiv_ic2_two_eq 1 0 3 2 (by decide) (fun t ht ↦ by simp [nullPlane, hc2_eq, ht]) hH1_1 hkill_03))
          · exact hdone_of_all_pderiv0 (pure_e_domino_all_y hc hs hWB_e hWB_ne hWR_ma hcross
              (hkill_pderiv_ic2_two_eq 2 0 3 1 (by decide) (fun t ht ↦ by simp [nullPlane, hc2_eq, ht]) hH1_2 hkill_03))
      · -- Case 4: Nondegenerate (`c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ + c₂ ≠ 0`): ONE of `ic ∈ {0, 4}` satisfies (H1) for all 4 `q`!
        by_cases h0 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
            eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
              (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 0 e t
                (miss2Vert (((0 : Fin 5).succAbove q).succAbove r) ((((0 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)
        · exact hdone_of_good (Or.inl rfl) h0
        · refine hdone_of_good (Or.inr (Or.inr rfl)) fun q4 hfail4 ↦ ?_
          push Not at h0
          obtain ⟨q0, hfail0⟩ := h0
          have hv0 := hvan_ic0 q0 hfail0
          have hv4 := hvan_ic4 q4 hfail4
          -- Extract `α₀ * e' 3 + eval e' L₀ = 0` (`L₀` in `{4, 5}`, `α₀ ≠ 0`) and `α₄ * e' 3 + eval e' L₄ = 0` (`L₄` in `{0, 1}`, `α₄ ≠ 0`)!
          let α₀ : K := match q0 with | 0 => -(c₁ + c₂) | 1 => c₂ | 2 => c₁ | 3 => c₁
          let L₀ : MvPolynomial (Fin 6) K := match q0 with
            | 0 => MvPolynomial.C c₂ * X 4 + MvPolynomial.C c₁ * X 5
            | 1 => MvPolynomial.C (-(c₁ + c₂)) * X 4 + MvPolynomial.C c₁ * X 5
            | 2 => MvPolynomial.C (-(c₁ + c₂)) * X 4 + MvPolynomial.C c₂ * X 5
            | 3 => MvPolynomial.C c₂ * X 4 + MvPolynomial.C (-(c₁ + c₂)) * X 5
          let α₄ : K := match q4 with | 0 => c₁ | 1 => c₁ | 2 => c₂ | 3 => -(c₁ + c₂)
          let L₄ : MvPolynomial (Fin 6) K := match q4 with
            | 0 => MvPolynomial.C (-(c₁ + c₂)) * X 0 + MvPolynomial.C c₂ * X 1
            | 1 => MvPolynomial.C c₂ * X 0 + MvPolynomial.C (-(c₁ + c₂)) * X 1
            | 2 => MvPolynomial.C c₁ * X 0 + MvPolynomial.C (-(c₁ + c₂)) * X 1
            | 3 => MvPolynomial.C c₁ * X 0 + MvPolynomial.C c₂ * X 1
          have hα0_ne : α₀ ≠ 0 := by fin_cases q0 <;> (dsimp only [α₀]; first | exact hc1 | exact hc2 | exact neg_ne_zero.mpr hc12)
          have hα4_ne : α₄ ≠ 0 := by fin_cases q4 <;> (dsimp only [α₄]; first | exact hc1 | exact hc2 | exact neg_ne_zero.mpr hc12)
          have hL0_deg3 : L₀.degreeOf 3 = 0 := by
            apply Nat.eq_zero_of_le_zero
            fin_cases q0 <;> (dsimp only [L₀]; refine (degreeOf_add_le 3 _ _).trans (max_le ?_ ?_) <;>
              (refine (degreeOf_mul_le 3 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp))
          have hL4_deg3 : L₄.degreeOf 3 = 0 := by
            apply Nat.eq_zero_of_le_zero
            fin_cases q4 <;> (dsimp only [L₄]; refine (degreeOf_add_le 3 _ _).trans (max_le ?_ ?_) <;>
              (refine (degreeOf_mul_le 3 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp))
          have hnonprop : MvPolynomial.C α₄ * L₀ ≠ MvPolynomial.C α₀ * L₄ := by
            intro heq
            have hev := congrArg (eval ![0, 0, 0, 0, 1, 0]) heq
            have hcoeff4_ne : eval ![0, 0, 0, 0, 1, 0] L₀ ≠ 0 := by
              have h4 : (![0, 0, 0, 0, 1, 0] : Fin 6 → K) 4 = 1 := rfl
              have h5 : (![0, 0, 0, 0, 1, 0] : Fin 6 → K) 5 = 0 := rfl
              fin_cases q0
              · dsimp only [L₀]; simp only [map_add, map_mul, eval_C, eval_X, h4, h5, mul_one, mul_zero, add_zero]; exact hc2
              · dsimp only [L₀]; simp only [map_add, map_mul, eval_C, eval_X, h4, h5, mul_one, mul_zero, add_zero]; exact neg_ne_zero.mpr hc12
              · dsimp only [L₀]; simp only [map_add, map_mul, eval_C, eval_X, h4, h5, mul_one, mul_zero, add_zero]; exact neg_ne_zero.mpr hc12
              · dsimp only [L₀]; simp only [map_add, map_mul, eval_C, eval_X, h4, h5, mul_one, mul_zero, add_zero]; exact hc2
            have hL4_0 : eval ![0, 0, 0, 0, 1, 0] L₄ = 0 := by
              fin_cases q4 <;> (dsimp only [L₄]; simp)
            simp only [map_mul, eval_C, hL4_0, mul_zero] at hev
            exact mul_ne_zero hα4_ne hcoeff4_ne hev
          exact hQB_ne (eq_zero_of_vanish_two_hyperplanes (hQB_ma 3) hα0_ne hα4_ne hL0_deg3 hL4_deg3 hnonprop
            (fun e' he ↦ hv0 e' (by fin_cases q0 <;> (dsimp only [α₀, L₀, vanEq0] at he ⊢; simp at he; linear_combination he)))
            (fun e' he ↦ hv4 e' (by fin_cases q4 <;> (dsimp only [α₄, L₄, vanEq4] at he ⊢; simp at he; linear_combination he))))

set_option maxHeartbeats 3200000 in
/-- **Case `k_B = 3` with `w3Deg = 1` Cross-Kill (`ratio_indep_y_of_k3_with_y`):**
When `W_B` has `wDeg23 = 3`, nonzero weight-3 derivative, and satisfies the `B_vanish_Wlow` sum
identities `∑_q a_{q, k} = 0` and `∑_k a_{q, k} = 0`, at least one of `ic ∈ {0, 4}` satisfies BOTH
(H1) and (H2), so `ratio_indep_y_of_good_center_w3_le1` forces `W_R / W_B` to be independent of `y`! -/
private theorem ratio_indep_y_of_k3_with_y [CharZero K]
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    (hWB_y_ne : ∃ q : Fin 4, pderiv (lagW3 q) W_B ≠ 0)
    (hsum_q : ∀ k : Fin 6, ∑ q : Fin 4, W_B.coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1) = 0)
    (hsum_k : ∀ q : Fin 4, ∑ k : Fin 6, W_B.coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1) = 0)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  let a : Fin 4 → Fin 6 → K := fun q k ↦ W_B.coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1)
  let LB : Fin 4 → MvPolynomial (Fin 6) K := fun q ↦ ∑ k : Fin 6, MvPolynomial.C (a q k) * X k
  let Q3 : MvPolynomial (Fin 6) K := eval₂ MvPolynomial.C (fun v ↦ if Cube.weight v = 2 then X (w2Idx4 v) else 0) W_B
  -- Step 1: Decompose `eval (vec23 e y) W_B = eval e Q3 + ∑ q, eval e (LB q) * y q`!
  have hWB_y2_zero : ∀ a' b' : Fin 4, a' ≠ b' → ∀ x : Vertex 4 → K, eval x (pderiv (lagW3 a') (pderiv (lagW3 b') W_B)) = 0 := by
    intro a' b' hab x
    have h0 : pderiv (lagW3 a') (pderiv (lagW3 b') W_B) = 0 := by
      ext d; rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hc0 : W_B.coeff (d + Finsupp.single (lagW3 a') 1 + Finsupp.single (lagW3 b') 1) = 0
      · rw [hc0, zero_mul, zero_mul]
      · exfalso
        have h3 := (hWB_supp _ (mem_support_iff.mpr hc0)).2
        have hne : lagW3 a' ≠ lagW3 b' := fun h ↦ hab (by have := congrArg lagW3Idx h; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)
        let t' : Vertex 4 →₀ ℕ := d + Finsupp.single (lagW3 a') 1 + Finsupp.single (lagW3 b') 1
        have hge2 : 2 ≤ w3Deg t' := by
          unfold w3Deg
          have hsub : ({lagW3 a', lagW3 b'} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> simp [wt_lagW3_kw]
          calc 2 = 1 + 1 := rfl
            _ ≤ t' (lagW3 a') + t' (lagW3 b') := by
                  simp [t', Finsupp.add_apply, Finsupp.single_apply, hne, hne.symm]; omega
            _ = ∑ w ∈ ({lagW3 a', lagW3 b'} : Finset (Vertex 4)), t' w := (Finset.sum_pair hne).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
        change wDeg23 t' = 3 at h3; unfold wDeg23 at h3; omega
    rw [h0, map_zero]
  have hQ3_ma (k : Fin 6) : Q3.degreeOf k ≤ 1 := isMultiAffine_w2PolyOfPureE hWB_ma k
  have hdecomp (e : Fin 6 → K) (y : Fin 4 → K) :
      eval (vec23 e y) W_B = eval e Q3 + ∑ q : Fin 4, eval e (LB q) * y q := by
    have hsplit : W_B.support =
        (W_B.support.filter (fun d ↦ w3Deg d = 0)) ∪ (W_B.support.filter (fun d ↦ w3Deg d = 1)) := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd; have h3 := (hWB_supp d hd).2; unfold wDeg23 at h3
        rcases (show w3Deg d = 0 ∨ w3Deg d = 1 by omega) with h | h
        · exact Or.inl ⟨hd, h⟩
        · exact Or.inr ⟨hd, h⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint (W_B.support.filter (fun d ↦ w3Deg d = 0)) (W_B.support.filter (fun d ↦ w3Deg d = 1)) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    conv_lhs => rw [W_B.as_sum, hsplit, Finset.sum_union hdisj, map_add]
    congr 1
    · -- `w3Deg = 0` part equals `eval e Q3`!
      dsimp only [Q3]; rw [eval_eval₂_C_kw]
      conv_rhs => rw [W_B.as_sum, hsplit, Finset.sum_union hdisj, map_add]
      have h1_zero : eval (fun v ↦ eval e (if Cube.weight v = 2 then X (w2Idx4 v) else (0 : MvPolynomial (Fin 6) K)))
          (∑ d ∈ W_B.support.filter (fun d ↦ w3Deg d = 1), monomial d (W_B.coeff d)) = 0 := by
        rw [map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
        obtain ⟨hd_s, hw3⟩ := Finset.mem_filter.mp hd
        -- Pick the unique weight-3 vertex in `d.support`!
        have hex3 : ∃ v ∈ d.support, Cube.weight v = 3 := by
          by_contra hno; push Not at hno
          have h0 : w3Deg d = 0 := by
            unfold w3Deg; refine Finset.sum_eq_zero fun v hv ↦ ?_
            by_contra hne; exact hno v (Finsupp.mem_support_iff.mpr hne) (Finset.mem_filter.mp hv).2
          omega
        obtain ⟨v3, hv3_m, hv3_w⟩ := hex3
        rw [eval_monomial, Finsupp.prod]
        have hzero : (eval e (if Cube.weight v3 = 2 then X (w2Idx4 v3) else (0 : MvPolynomial (Fin 6) K))) ^ d v3 = 0 := by
          rw [ite_eq_right (by omega), map_zero, zero_pow (Finsupp.mem_support_iff.mp hv3_m)]
        rw [Finset.prod_eq_zero hv3_m hzero, mul_zero]
      rw [h1_zero, add_zero, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      obtain ⟨hd_s, hw3⟩ := Finset.mem_filter.mp hd
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rcases (hWB_supp d hd_s).1 v hv with h2 | h3
      · simp [vec23, h2]
      · exfalso
        have hle : d v ≤ w3Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3⟩)
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
    · -- `w3Deg = 1` part equals `∑ q, eval e (LB q) * y q`!
      have heq_rhs : (∑ q : Fin 4, eval e (LB q) * y q) =
          ∑ p : Fin 4 × Fin 6, a p.1 p.2 * (e p.2 * y p.1) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [LB]; rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by simp; ring
      rw [heq_rhs, map_sum]
      -- Each `d` with `w3Deg d = 1` and `wDeg23 d = 3` is `Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1`!
      let phi : Fin 4 × Fin 6 → (Vertex 4 →₀ ℕ) := fun p ↦ Finsupp.single (w2Vert4 p.2) 1 + Finsupp.single (lagW3 p.1) 1
      have hphi_inj : Function.Injective phi := by
        intro p₁ p₂ h
        have hv2 : phi p₁ (w2Vert4 p₁.2) = 1 := by
          dsimp only [phi]; rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]
          · simp
          · intro heq; have := congrArg Cube.weight heq; rw [wt_lagW3_kw, wt_w2Vert4_kw] at this; omega
        rw [h] at hv2; dsimp only [phi] at hv2
        have hne23 : lagW3 p₂.1 ≠ w2Vert4 p₁.2 := fun heq ↦ by
          have := congrArg Cube.weight heq; rw [wt_lagW3_kw, wt_w2Vert4_kw] at this; omega
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne23.symm, add_zero] at hv2
        have hp2 : p₂.2 = p₁.2 := by
          by_contra hne
          have hne' : w2Vert4 p₂.2 ≠ w2Vert4 p₁.2 := fun heq ↦ hne (by have := congrArg w2Idx4 heq; rwa [w2Idx4_w2Vert4_kw, w2Idx4_w2Vert4_kw] at this)
          rw [Finsupp.single_eq_of_ne hne'.symm] at hv2; exact zero_ne_one hv2
        have hv3 : phi p₁ (lagW3 p₁.1) = 1 := by
          dsimp only [phi]
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne
            (fun heq ↦ by have := congrArg Cube.weight heq; rw [wt_lagW3_kw, wt_w2Vert4_kw] at this; omega)]
        rw [h] at hv3; dsimp only [phi] at hv3
        have hne32 : w2Vert4 p₂.2 ≠ lagW3 p₁.1 := fun heq ↦ by
          have := congrArg Cube.weight heq; rw [wt_w2Vert4_kw, wt_lagW3_kw] at this; omega
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne32.symm, zero_add] at hv3
        have hp1 : p₂.1 = p₁.1 := by
          by_contra hne
          have hne' : lagW3 p₂.1 ≠ lagW3 p₁.1 := fun heq ↦ hne (by have := congrArg lagW3Idx heq; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)
          rw [Finsupp.single_eq_of_ne hne'.symm] at hv3; exact zero_ne_one hv3
        exact Prod.ext hp1.symm hp2.symm
      have hsub : W_B.support.filter (fun d ↦ w3Deg d = 1) ⊆ Finset.univ.image phi := by
        intro d hd
        obtain ⟨hd_s, hw3⟩ := Finset.mem_filter.mp hd
        have hw2 : w2Deg d = 1 := by have h3 := (hWB_supp d hd_s).2; unfold wDeg23 at h3; omega
        have hex2 : ∃ v ∈ d.support, Cube.weight v = 2 := by
          by_contra hno; push Not at hno
          have h0 : w2Deg d = 0 := by
            unfold w2Deg; refine Finset.sum_eq_zero fun v hv ↦ ?_
            by_contra hne; exact hno v (Finsupp.mem_support_iff.mpr hne) (Finset.mem_filter.mp hv).2
          omega
        have hex3 : ∃ v ∈ d.support, Cube.weight v = 3 := by
          by_contra hno; push Not at hno
          have h0 : w3Deg d = 0 := by
            unfold w3Deg; refine Finset.sum_eq_zero fun v hv ↦ ?_
            by_contra hne; exact hno v (Finsupp.mem_support_iff.mpr hne) (Finset.mem_filter.mp hv).2
          omega
        obtain ⟨v2, hv2_m, hv2_w⟩ := hex2
        obtain ⟨v3, hv3_m, hv3_w⟩ := hex3
        refine Finset.mem_image.mpr ⟨(lagW3Idx v3, w2Idx4 v2), Finset.mem_univ _, ?_⟩
        dsimp only [phi]; rw [w2Vert4_w2Idx4_kw v2 hv2_w, lagW3_lagW3Idx_kw v3 hv3_w]
        have hv2_1 : d v2 = 1 := by
          have hle : d v2 ≤ w2Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ v2, hv2_w⟩)
          have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv2_m); omega
        have hv3_1 : d v3 = 1 := by
          have hle : d v3 ≤ w3Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ v3, hv3_w⟩)
          have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv3_m); omega
        ext w
        by_cases hww2 : w = v2
        · subst hww2; rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by intro h; rw [h, hv3_w] at hv2_w; omega), add_zero, hv2_1]
        · by_cases hww3 : w = v3
          · subst hww3; rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by intro h; rw [h, hv2_w] at hv3_w; omega), zero_add, hv3_1]
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hww2, Finsupp.single_eq_of_ne hww3, add_zero]
            by_contra hdw
            have hwm : w ∈ d.support := Finsupp.mem_support_iff.mpr (Ne.symm hdw)
            rcases (hWB_supp d hd_s).1 w hwm with hw2' | hw3'
            · have hsub2 : ({v2, w} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u = 2) := by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl <;> simp [hv2_w, hw2']
              have hge2 : 2 ≤ w2Deg d := by
                unfold w2Deg
                calc 2 = 1 + 1 := rfl
                  _ ≤ d v2 + d w := by have := Nat.pos_of_ne_zero (Ne.symm hdw); omega
                  _ = ∑ u ∈ ({v2, w} : Finset (Vertex 4)), d u := (Finset.sum_pair (Ne.symm hww2)).symm
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ Nat.zero_le _
              omega
            · have hsub3 : ({v3, w} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u = 3) := by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl <;> simp [hv3_w, hw3']
              have hge2 : 2 ≤ w3Deg d := by
                unfold w3Deg
                calc 2 = 1 + 1 := rfl
                  _ ≤ d v3 + d w := by have := Nat.pos_of_ne_zero (Ne.symm hdw); omega
                  _ = ∑ u ∈ ({v3, w} : Finset (Vertex 4)), d u := (Finset.sum_pair (Ne.symm hww3)).symm
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ Nat.zero_le _
              omega
      have hsum_eq : (∑ d ∈ W_B.support.filter (fun d ↦ w3Deg d = 1), eval (vec23 e y) (monomial d (W_B.coeff d))) =
          ∑ d ∈ Finset.univ.image phi, eval (vec23 e y) (monomial d (W_B.coeff d)) := by
        refine Finset.sum_subset hsub fun d hd_im hnot ↦ ?_
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd_im
        have hphi_w3 : w3Deg (phi p) = 1 := by
          unfold w3Deg phi
          rw [Finset.sum_eq_single (lagW3 p.1)]
          · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne
              (by intro h; have := congrArg Cube.weight h; rw [wt_w2Vert4_kw, wt_lagW3_kw] at this; omega), zero_add]
          · intro w hw hne
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero, Finsupp.single_eq_of_ne]
            intro h; have := (Finset.mem_filter.mp hw).2; rw [h, wt_w2Vert4_kw] at this; omega
          · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, wt_lagW3_kw p.1⟩)
        have hcoeff0 : W_B.coeff (phi p) = 0 := by
          by_contra hc0; exact hnot (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc0, hphi_w3⟩)
        rw [hcoeff0, map_zero, map_zero]
      rw [hsum_eq, Finset.sum_image (fun x _ y _ h ↦ hphi_inj h)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [eval_monomial]; dsimp only [phi, a]
      have hne23 : w2Vert4 p.2 ≠ lagW3 p.1 := fun h ↦ by
        have := congrArg Cube.weight h; rw [wt_w2Vert4_kw, wt_lagW3_kw] at this; omega
      have hprod : (Finsupp.single (w2Vert4 p.2) 1 + Finsupp.single (lagW3 p.1) 1).prod (fun v n ↦ vec23 e y v ^ n) =
          e p.2 * y p.1 := by
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index, vec23, wt_w2Vert4_kw, w2Idx4_w2Vert4_kw, wt_lagW3_kw, lagW3Idx_lagW3_kw]
      rw [hprod]
  have ha_nz : ∃ q k, a q k ≠ 0 := by
    obtain ⟨q, hq⟩ := hWB_y_ne
    by_contra hall; push Not at hall
    apply hq; refine MvPolynomial.funext fun x ↦ ?_; rw [map_zero]
    -- `pderiv (lagW3 q) W_B` only depends on weight-2 vars, and all its coeffs `a q k = 0`!
    conv_lhs => rw [(pderiv (lagW3 q) W_B).as_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    exfalso
    let dq : Vertex 4 →₀ ℕ := d + Finsupp.single (lagW3 q) 1
    have hc0 : W_B.coeff dq ≠ 0 := by
      have := mem_support_iff.mp hd; rw [coeff_pderiv] at this
      intro h0; change W_B.coeff dq = 0 at h0; rw [h0, zero_mul] at this; exact this rfl
    have hsup := hWB_supp _ (mem_support_iff.mpr hc0)
    have hw3_ge1 : 1 ≤ w3Deg dq := by
      unfold w3Deg
      calc 1 ≤ dq (lagW3 q) := by simp [dq]
        _ ≤ _ := Finset.single_le_sum (f := fun w ↦ dq w) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, wt_lagW3_kw q⟩)
    have hw3_eq1 : w3Deg dq = 1 := by unfold wDeg23 at hsup; omega
    have hw2_eq1 : w2Deg dq = 1 := by unfold wDeg23 at hsup; omega
    have hex2 : ∃ v ∈ dq.support, Cube.weight v = 2 := by
      by_contra hno; push Not at hno
      have h0 : w2Deg dq = 0 := by
        unfold w2Deg; refine Finset.sum_eq_zero fun v hv ↦ ?_
        by_contra hne; exact hno v (Finsupp.mem_support_iff.mpr hne) (Finset.mem_filter.mp hv).2
      omega
    obtain ⟨v2, hv2_m, hv2_w⟩ := hex2
    have hdeq : dq = Finsupp.single (w2Vert4 (w2Idx4 v2)) 1 + Finsupp.single (lagW3 q) 1 := by
      rw [w2Vert4_w2Idx4_kw v2 hv2_w]
      have hv2_1 : dq v2 = 1 := by
        have hle : dq v2 ≤ w2Deg dq :=
          Finset.single_le_sum (f := fun w ↦ dq w) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2_w⟩)
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv2_m); omega
      have hq_1 : dq (lagW3 q) = 1 := by
        have hle : dq (lagW3 q) ≤ w3Deg dq :=
          Finset.single_le_sum (f := fun w ↦ dq w) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, wt_lagW3_kw q⟩)
        have hge : 1 ≤ dq (lagW3 q) := by simp [dq]
        omega
      ext w
      by_cases hww2 : w = v2
      · subst hww2; rw [hv2_1, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by intro h; rw [h, wt_lagW3_kw] at hv2_w; omega), add_zero]
      · by_cases hww3 : w = lagW3 q
        · subst hww3; rw [hq_1, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by intro h; have := congrArg Cube.weight h; rw [wt_lagW3_kw, hv2_w] at this; omega), zero_add]
        · conv_rhs => rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hww2, Finsupp.single_eq_of_ne hww3, add_zero]
          by_contra hdw
          have hwm : w ∈ dq.support := Finsupp.mem_support_iff.mpr hdw
          rcases hsup.1 w hwm with hw2' | hw3'
          · have hsub2 : ({v2, w} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u = 2) := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> simp [hv2_w, hw2']
            have hge2 : 2 ≤ w2Deg dq := by
              unfold w2Deg
              calc 2 = 1 + 1 := rfl
                _ ≤ dq v2 + dq w := by have := Nat.pos_of_ne_zero hdw; omega
                _ = ∑ u ∈ ({v2, w} : Finset (Vertex 4)), dq u := (Finset.sum_pair (Ne.symm hww2)).symm
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ Nat.zero_le _
            omega
          · have hsub3 : ({lagW3 q, w} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u = 3) := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> simp [wt_lagW3_kw, hw3']
            have hge2 : 2 ≤ w3Deg dq := by
              unfold w3Deg
              calc 2 = 1 + 1 := rfl
                _ ≤ dq (lagW3 q) + dq w := by have := Nat.pos_of_ne_zero hdw; omega
                _ = ∑ u ∈ ({lagW3 q, w} : Finset (Vertex 4)), dq u := (Finset.sum_pair (Ne.symm hww3)).symm
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ Nat.zero_le _
            omega
    rw [hdeq] at hc0; exact hc0 (hall q (w2Idx4 v2))
  -- Step 2: Prove **(H2)** ALWAYS holds on BOTH `ic = 0` and `ic = 4`!
  have hH2_ic04 {ic : Fin 5} (hic : ic = 0 ∨ ic = 4) :
      ¬ (∀ (e : Fin 6 → K) (u : K),
        eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * u + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B = 0) := by
    intro hall
    -- Split into `u¹` coeff (`∑ q, LB q * starLPolyC ic c₁ c₂ q = 0`) and `u⁰` coeff (`C s * Q3 + ∑ q, LB q * starCPolyC ic c₁ c₂ q = 0`)!
    have hL_sum0 : ∑ q : Fin 4, LB q * starLPolyC ic c₁ c₂ q = 0 := by
      refine MvPolynomial.funext fun e ↦ ?_; rw [map_zero]
      have h1 := hall e 1; have h0 := hall e 0
      rw [hdecomp] at h1 h0
      have hdiff : (∑ q : Fin 4, eval e (LB q) * eval e (starLPolyC ic c₁ c₂ q)) / s = 0 := by
        have hsub : (∑ q : Fin 4, eval e (LB q) * ((eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s)) -
            (∑ q : Fin 4, eval e (LB q) * ((eval e (starLPolyC ic c₁ c₂ q) * 0 + eval e (starCPolyC ic c₁ c₂ q)) / s)) = 0 := by
          linear_combination h1 - h0
        rw [← Finset.sum_sub_distrib] at hsub
        have hrew : (∑ q : Fin 4, (eval e (LB q) * ((eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s) -
            eval e (LB q) * ((eval e (starLPolyC ic c₁ c₂ q) * 0 + eval e (starCPolyC ic c₁ c₂ q)) / s))) =
            (∑ q : Fin 4, eval e (LB q) * eval e (starLPolyC ic c₁ c₂ q)) / s := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun q _ ↦ by ring
        rwa [hrew] at hsub
      simpa [map_sum, map_mul] using (div_eq_zero_iff.mp hdiff).resolve_right hs
    have hC_sum0 : MvPolynomial.C s * Q3 + ∑ q : Fin 4, LB q * starCPolyC ic c₁ c₂ q = 0 := by
      refine MvPolynomial.funext fun e ↦ ?_; rw [map_zero]
      have h0 := hall e 0; rw [hdecomp] at h0
      have hrew : eval e Q3 + (∑ q : Fin 4, eval e (LB q) * eval e (starCPolyC ic c₁ c₂ q)) / s = 0 := by
        rw [Finset.sum_div]; convert h0 using 2; refine Finset.sum_congr rfl fun q _ ↦ by ring
      simp only [map_add, map_mul, eval_C, map_sum]
      field_simp [hs] at hrew; linear_combination hrew
    -- Because `Q3` is multiaffine, `coeff (2 * e_k + e_l) (∑ q, LB q * starCPolyC ic c₁ c₂ q) = 0` for all `k ≠ l`!
    have hcoeff_sq (k l : Fin 6) (hkl : k ≠ l) :
        (∑ q : Fin 4, LB q * starCPolyC ic c₁ c₂ q).coeff (Finsupp.single k 2 + Finsupp.single l 1) = 0 := by
      have hQ3_0 : (MvPolynomial.C s * Q3).coeff (Finsupp.single k 2 + Finsupp.single l 1) = 0 := by
        rw [coeff_C_mul]
        have h0 : Q3.coeff (Finsupp.single k 2 + Finsupp.single l 1) = 0 := by
          by_contra hne
          have hle := (monomial_le_degreeOf k (mem_support_iff.mpr hne)).trans (hQ3_ma k)
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hkl, add_zero] at hle; omega
        rw [h0, mul_zero]
      have hc0 := congrArg (fun P : MvPolynomial (Fin 6) K ↦ P.coeff (Finsupp.single k 2 + Finsupp.single l 1)) hC_sum0
      rw [MvPolynomial.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hQ3_0, zero_add] at hc0
      exact hc0
    -- Helper: extract `coeff (2*k + l)` of `LB q * (X i * X j)`!
    have hcoeff_LB_XX (q : Fin 4) (i j k l : Fin 6) (hij : i ≠ j) (hkl : k ≠ l) :
        (LB q * (X i * X j)).coeff (Finsupp.single k 2 + Finsupp.single l 1) =
          if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then a q k else 0 := by
      dsimp only [LB]; rw [Finset.sum_mul, coeff_sum]
      have hterm (m : Fin 6) : (MvPolynomial.C (a q m) * X m * (X i * X j)).coeff (Finsupp.single k 2 + Finsupp.single l 1) =
          if Finsupp.single m 1 + Finsupp.single i 1 + Finsupp.single j 1 = Finsupp.single k 2 + Finsupp.single l 1 then a q m else 0 := by
        have hmon : MvPolynomial.C (a q m) * X m * (X i * X j) =
            monomial (Finsupp.single m 1 + Finsupp.single i 1 + Finsupp.single j 1) (a q m) := by
          simp only [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one, add_assoc]
        rw [hmon, coeff_monomial]
      simp_rw [hterm]
      split_ifs with hmatch
      · rw [Finset.sum_eq_single k]
        · rw [if_pos]; rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (ext r; simp [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega)
        · intro m _ hmk; rw [if_neg]; intro heq
          have hk_val := congrArg (fun f : Fin 6 →₀ ℕ ↦ f k) heq
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [Finsupp.add_apply, Finsupp.single_apply, hkl, hkl.symm, hmk, hmk.symm] at hk_val
        · intro h; exact absurd (Finset.mem_univ k) h
      · refine Finset.sum_eq_zero fun m _ ↦ if_neg fun heq ↦ hmatch ?_
        have hdeg_sum (r : Fin 6) := congrArg (fun f : Fin 6 →₀ ℕ ↦ f r) heq
        have hk_eq := hdeg_sum k; have hl_eq := hdeg_sum l
        simp only [Finsupp.add_apply, Finsupp.single_apply, hkl, hkl.symm, ↓reduceIte, add_zero, zero_add] at hk_eq hl_eq
        -- `m = k` and one of `i, j` is `k` and the other is `l`!
        have h_in_k : (i = k ∨ j = k) := by by_contra h; push Not at h; simp [h.1, h.2] at hk_eq; split_ifs at hk_eq <;> omega
        rcases h_in_k with rfl | rfl
        · have hj_ne_i : j ≠ i := hij.symm
          have hj_l : j = l := by
            by_contra hjl
            have := hdeg_sum j
            simp [Finsupp.add_apply, Finsupp.single_apply, hj_ne_i, hjl, Ne.symm hjl] at this
          exact Or.inl ⟨rfl, hj_l⟩
        · have hi_l : i = l := by
            by_contra hil
            have := hdeg_sum i
            simp [Finsupp.add_apply, Finsupp.single_apply, hij, hil, Ne.symm hil] at this
          exact Or.inr ⟨hi_l, rfl⟩
    -- Kill all 12 diagonal entries `a 0 3, a 0 4, a 0 5, a 1 1, a 1 2, a 1 5, a 2 0, a 2 2, a 2 4, a 3 0, a 3 1, a 3 3 = 0`!
    have hpair_kill (q : Fin 4) (k l : Fin 6) (hkl : k ≠ l) (γ : K)
        (hγ_eq : (∑ r : Fin 4, LB r * starCPolyC ic c₁ c₂ r).coeff (Finsupp.single k 2 + Finsupp.single l 1) = γ * a q k) :
        γ * a q k = 0 := by rw [← hγ_eq]; exact hcoeff_sq k l hkl
    have hdiag_eval (q : Fin 4) (k l : Fin 6) (hkl : k ≠ l) :
        (∑ r : Fin 4, LB r * starCPolyC ic c₁ c₂ r).coeff (Finsupp.single k 2 + Finsupp.single l 1) =
          ∑ r : Fin 4, (LB r * starCPolyC ic c₁ c₂ r).coeff (Finsupp.single k 2 + Finsupp.single l 1) :=
      coeff_sum _ _ _
    -- Compute the 12 diagonal zeros explicitly for `ic = 0` and `ic = 4`!
    have hdiag0 : a 0 3 = 0 ∧ a 0 4 = 0 ∧ a 0 5 = 0 ∧ a 1 1 = 0 ∧ a 1 2 = 0 ∧ a 1 5 = 0 ∧
        a 2 0 = 0 ∧ a 2 2 = 0 ∧ a 2 4 = 0 ∧ a 3 0 = 0 ∧ a 3 1 = 0 ∧ a 3 3 = 0 := by
      have hfrom2 {x α β : K} (hne : α ≠ 0 ∨ β ≠ 0) (h1 : α * x = 0) (h2 : β * x = 0) : x = 0 :=
        hne.elim (fun h ↦ (mul_eq_zero.mp h1).resolve_left h) (fun h ↦ (mul_eq_zero.mp h2).resolve_left h)
      have hne_c1_c12 : -c₁ ≠ 0 ∨ c₁ + c₂ ≠ 0 := by
        by_cases h : c₁ = 0
        · right; rw [h, zero_add]; exact hc.resolve_left (not_not.mpr h)
        · left; exact neg_ne_zero.mpr h
      have hne_c2_c12 : -c₂ ≠ 0 ∨ c₁ + c₂ ≠ 0 := by
        by_cases h : c₂ = 0
        · right; rw [h, add_zero]; exact hc.resolve_right (not_not.mpr h)
        · left; exact neg_ne_zero.mpr h
      have hne_c1_c2 : -c₁ ≠ 0 ∨ -c₂ ≠ 0 := hc.imp neg_ne_zero.mpr neg_ne_zero.mpr
      -- Express `(LB r * starCPolyC ic c₁ c₂ r).coeff (2*k + l)` using `hcoeff_LB_XX`:
      have hC_coeff (r : Fin 4) (k l : Fin 6) (hkl : k ≠ l) (u v w : Fin 6) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
          (α₁ α₂ α₃ : K) (hCr : starCPolyC ic c₁ c₂ r = -(MvPolynomial.C α₁ * X u * X v + MvPolynomial.C α₂ * X w * X v - MvPolynomial.C α₃ * X w * X u)) :
          (LB r * starCPolyC ic c₁ c₂ r).coeff (Finsupp.single k 2 + Finsupp.single l 1) =
            -(α₁ * (if (u = k ∧ v = l) ∨ (u = l ∧ v = k) then a r k else 0) +
              α₂ * (if (w = k ∧ v = l) ∨ (w = l ∧ v = k) then a r k else 0) -
              α₃ * (if (w = k ∧ u = l) ∨ (w = l ∧ u = k) then a r k else 0)) := by
        have hrew : LB r * starCPolyC ic c₁ c₂ r =
            -(MvPolynomial.C α₁ * (LB r * (X u * X v)) + MvPolynomial.C α₂ * (LB r * (X w * X v)) - MvPolynomial.C α₃ * (LB r * (X w * X u))) := by
          rw [hCr]; ring
        rw [hrew, MvPolynomial.coeff_neg, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
          hcoeff_LB_XX r u v k l huv hkl, hcoeff_LB_XX r w v k l hvw.symm hkl, hcoeff_LB_XX r w u k l huw.symm hkl]
      -- Macro-like helper for one triple `{v0, v1, v2}`:
      have htriple (r0 : Fin 4) (v0 v1 v2 : Fin 6)
          (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
          (heq_01 : (∑ r : Fin 4, LB r * starCPolyC ic c₁ c₂ r).coeff (Finsupp.single v0 2 + Finsupp.single v1 1) = (-c₁) * a r0 v0 ∧
                    (∑ r : Fin 4, LB r * starCPolyC ic c₁ c₂ r).coeff (Finsupp.single v1 2 + Finsupp.single v0 1) = (-c₁) * a r0 v1)
          (heq_02 : (∑ r : Fin 4, LB r * starCPolyC ic c₁ c₂ r).coeff (Finsupp.single v0 2 + Finsupp.single v2 1) = (-c₂) * a r0 v0 ∧
                    (∑ r : Fin 4, LB r * starCPolyC ic c₁ c₂ r).coeff (Finsupp.single v2 2 + Finsupp.single v0 1) = (-c₂) * a r0 v2)
          (heq_12 : (∑ r : Fin 4, LB r * starCPolyC ic c₁ c₂ r).coeff (Finsupp.single v1 2 + Finsupp.single v2 1) = (c₁ + c₂) * a r0 v1 ∧
                    (∑ r : Fin 4, LB r * starCPolyC ic c₁ c₂ r).coeff (Finsupp.single v2 2 + Finsupp.single v1 1) = (c₁ + c₂) * a r0 v2) :
          a r0 v0 = 0 ∧ a r0 v1 = 0 ∧ a r0 v2 = 0 :=
        ⟨hfrom2 hne_c1_c2 (hpair_kill r0 v0 v1 h01 (-c₁) heq_01.1) (hpair_kill r0 v0 v2 h02 (-c₂) heq_02.1),
         hfrom2 hne_c1_c12 (hpair_kill r0 v1 v0 h01.symm (-c₁) heq_01.2) (hpair_kill r0 v1 v2 h12 (c₁ + c₂) heq_12.1),
         hfrom2 hne_c2_c12 (hpair_kill r0 v2 v0 h02.symm (-c₂) heq_02.2) (hpair_kill r0 v2 v1 h12.symm (c₁ + c₂) heq_12.2)⟩
      rcases hic with rfl | rfl
      · -- `ic = 0`: the 4 triples with `(v0, v1, v2)` matching `(c₁: v0 v1, c₂: v0 v2, -(c₁+c₂): v1 v2)`:
        -- `r=0`: `(3, 4, 5)`; `r=1`: `(1, 2, 5)`; `r=2`: `(0, 2, 4)`; `r=3`: `(0, 1, 3)`!
        have hsum_pair (k l : Fin 6) (hkl : k ≠ l) :
            (∑ r : Fin 4, LB r * starCPolyC 0 c₁ c₂ r).coeff (Finsupp.single k 2 + Finsupp.single l 1) =
            (LB 0 * starCPolyC 0 c₁ c₂ 0).coeff (Finsupp.single k 2 + Finsupp.single l 1) +
            (LB 1 * starCPolyC 0 c₁ c₂ 1).coeff (Finsupp.single k 2 + Finsupp.single l 1) +
            (LB 2 * starCPolyC 0 c₁ c₂ 2).coeff (Finsupp.single k 2 + Finsupp.single l 1) +
            (LB 3 * starCPolyC 0 c₁ c₂ 3).coeff (Finsupp.single k 2 + Finsupp.single l 1) := by
          rw [coeff_sum, Fin.sum_univ_four]
        have hC0 (k l : Fin 6) (hkl : k ≠ l) := hC_coeff 0 k l hkl 4 3 5 (by decide) (by decide) (by decide) c₁ c₂ (c₁ + c₂) (by simp [starCPolyC])
        have hC1 (k l : Fin 6) (hkl : k ≠ l) := hC_coeff 1 k l hkl 2 1 5 (by decide) (by decide) (by decide) c₁ c₂ (c₁ + c₂) (by simp [starCPolyC])
        have hC2 (k l : Fin 6) (hkl : k ≠ l) := hC_coeff 2 k l hkl 2 0 4 (by decide) (by decide) (by decide) c₁ c₂ (c₁ + c₂) (by simp [starCPolyC])
        have hC3 (k l : Fin 6) (hkl : k ≠ l) := hC_coeff 3 k l hkl 1 0 3 (by decide) (by decide) (by decide) c₁ c₂ (c₁ + c₂) (by simp [starCPolyC])
        have hsum_eval (k l : Fin 6) (hkl : k ≠ l) :=
          (hsum_pair k l hkl).trans (by rw [hC0 k l hkl, hC1 k l hkl, hC2 k l hkl, hC3 k l hkl])
        have ht0 := htriple 0 3 4 5 (by decide) (by decide) (by decide)
          ⟨by rw [hsum_eval 3 4 (by decide)]; simp <;> ring,
           by rw [hsum_eval 4 3 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 3 5 (by decide)]; simp <;> ring,
           by rw [hsum_eval 5 3 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 4 5 (by decide)]; simp <;> ring,
           by rw [hsum_eval 5 4 (by decide)]; simp <;> ring⟩
        have ht1 := htriple 1 1 2 5 (by decide) (by decide) (by decide)
          ⟨by rw [hsum_eval 1 2 (by decide)]; simp <;> ring,
           by rw [hsum_eval 2 1 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 1 5 (by decide)]; simp <;> ring,
           by rw [hsum_eval 5 1 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 2 5 (by decide)]; simp <;> ring,
           by rw [hsum_eval 5 2 (by decide)]; simp <;> ring⟩
        have ht2 := htriple 2 0 2 4 (by decide) (by decide) (by decide)
          ⟨by rw [hsum_eval 0 2 (by decide)]; simp <;> ring,
           by rw [hsum_eval 2 0 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 0 4 (by decide)]; simp <;> ring,
           by rw [hsum_eval 4 0 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 2 4 (by decide)]; simp <;> ring,
           by rw [hsum_eval 4 2 (by decide)]; simp <;> ring⟩
        have ht3 := htriple 3 0 1 3 (by decide) (by decide) (by decide)
          ⟨by rw [hsum_eval 0 1 (by decide)]; simp <;> ring,
           by rw [hsum_eval 1 0 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 0 3 (by decide)]; simp <;> ring,
           by rw [hsum_eval 3 0 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 1 3 (by decide)]; simp <;> ring,
           by rw [hsum_eval 3 1 (by decide)]; simp <;> ring⟩
        exact ⟨ht0.1, ht0.2.1, ht0.2.2, ht1.1, ht1.2.1, ht1.2.2, ht2.1, ht2.2.1, ht2.2.2, ht3.1, ht3.2.1, ht3.2.2⟩
      · -- `ic = 4`: the 4 triples with `(v0, v1, v2)` matching `(c₁: v0 v1, c₂: v0 v2, -(c₁+c₂): v1 v2)`:
        -- `r=0`: `(5, 4, 3)`; `r=1`: `(5, 2, 1)`; `r=2`: `(4, 2, 0)`; `r=3`: `(3, 1, 0)`!
        have hsum_pair (k l : Fin 6) (hkl : k ≠ l) :
            (∑ r : Fin 4, LB r * starCPolyC 4 c₁ c₂ r).coeff (Finsupp.single k 2 + Finsupp.single l 1) =
            (LB 0 * starCPolyC 4 c₁ c₂ 0).coeff (Finsupp.single k 2 + Finsupp.single l 1) +
            (LB 1 * starCPolyC 4 c₁ c₂ 1).coeff (Finsupp.single k 2 + Finsupp.single l 1) +
            (LB 2 * starCPolyC 4 c₁ c₂ 2).coeff (Finsupp.single k 2 + Finsupp.single l 1) +
            (LB 3 * starCPolyC 4 c₁ c₂ 3).coeff (Finsupp.single k 2 + Finsupp.single l 1) := by
          rw [coeff_sum, Fin.sum_univ_four]
        have hC0 (k l : Fin 6) (hkl : k ≠ l) := hC_coeff 0 k l hkl 4 5 3 (by decide) (by decide) (by decide) c₁ c₂ (c₁ + c₂) (by simp [starCPolyC]; ring)
        have hC1 (k l : Fin 6) (hkl : k ≠ l) := hC_coeff 1 k l hkl 2 5 1 (by decide) (by decide) (by decide) c₁ c₂ (c₁ + c₂) (by simp [starCPolyC]; ring)
        have hC2 (k l : Fin 6) (hkl : k ≠ l) := hC_coeff 2 k l hkl 2 4 0 (by decide) (by decide) (by decide) c₁ c₂ (c₁ + c₂) (by simp [starCPolyC]; ring)
        have hC3 (k l : Fin 6) (hkl : k ≠ l) := hC_coeff 3 k l hkl 1 3 0 (by decide) (by decide) (by decide) c₁ c₂ (c₁ + c₂) (by simp [starCPolyC]; ring)
        have hsum_eval (k l : Fin 6) (hkl : k ≠ l) :=
          (hsum_pair k l hkl).trans (by rw [hC0 k l hkl, hC1 k l hkl, hC2 k l hkl, hC3 k l hkl])
        have ht0 := htriple 0 5 4 3 (by decide) (by decide) (by decide)
          ⟨by rw [hsum_eval 5 4 (by decide)]; simp <;> ring,
           by rw [hsum_eval 4 5 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 5 3 (by decide)]; simp <;> ring,
           by rw [hsum_eval 3 5 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 4 3 (by decide)]; simp <;> ring,
           by rw [hsum_eval 3 4 (by decide)]; simp <;> ring⟩
        have ht1 := htriple 1 5 2 1 (by decide) (by decide) (by decide)
          ⟨by rw [hsum_eval 5 2 (by decide)]; simp <;> ring,
           by rw [hsum_eval 2 5 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 5 1 (by decide)]; simp <;> ring,
           by rw [hsum_eval 1 5 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 2 1 (by decide)]; simp <;> ring,
           by rw [hsum_eval 1 2 (by decide)]; simp <;> ring⟩
        have ht2 := htriple 2 4 2 0 (by decide) (by decide) (by decide)
          ⟨by rw [hsum_eval 4 2 (by decide)]; simp <;> ring,
           by rw [hsum_eval 2 4 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 4 0 (by decide)]; simp <;> ring,
           by rw [hsum_eval 0 4 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 2 0 (by decide)]; simp <;> ring,
           by rw [hsum_eval 0 2 (by decide)]; simp <;> ring⟩
        have ht3 := htriple 3 3 1 0 (by decide) (by decide) (by decide)
          ⟨by rw [hsum_eval 3 1 (by decide)]; simp <;> ring,
           by rw [hsum_eval 1 3 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 3 0 (by decide)]; simp <;> ring,
           by rw [hsum_eval 0 3 (by decide)]; simp <;> ring⟩
          ⟨by rw [hsum_eval 1 0 (by decide)]; simp <;> ring,
           by rw [hsum_eval 0 1 (by decide)]; simp <;> ring⟩
        exact ⟨ht0.2.2, ht0.2.1, ht0.1, ht1.2.2, ht1.2.1, ht1.1, ht2.2.2, ht2.2.1, ht2.1, ht3.2.2, ht3.2.1, ht3.1⟩
    -- Now reduce all 24 `a q k` to the 6 values `x0..x5` via `hsum_q` and kill all 6 via `hL_sum0`!
    obtain ⟨ha03, ha04, ha05, ha11, ha12, ha15, ha20, ha22, ha24, ha30, ha31, ha33⟩ := hdiag0
    set x0 := a 0 0; set x1 := a 0 1; set x2 := a 0 2
    set x3 := a 1 3; set x4 := a 1 4; set x5 := a 2 5
    have ha10 : a 1 0 = -x0 := by have h := hsum_q 0; rw [Fin.sum_univ_four] at h; linear_combination h - ha20 - ha30
    have ha21 : a 2 1 = -x1 := by have h := hsum_q 1; rw [Fin.sum_univ_four] at h; linear_combination h - ha11 - ha31
    have ha32 : a 3 2 = -x2 := by have h := hsum_q 2; rw [Fin.sum_univ_four] at h; linear_combination h - ha12 - ha22
    have ha23 : a 2 3 = -x3 := by have h := hsum_q 3; rw [Fin.sum_univ_four] at h; linear_combination h - ha03 - ha33
    have ha34 : a 3 4 = -x4 := by have h := hsum_q 4; rw [Fin.sum_univ_four] at h; linear_combination h - ha04 - ha24
    have ha35 : a 3 5 = -x5 := by have h := hsum_q 5; rw [Fin.sum_univ_four] at h; linear_combination h - ha05 - ha15
    have hx012 : x0 + x1 + x2 = 0 := by
      have h := hsum_k 0; rw [Fin.sum_univ_six] at h; linear_combination h - ha03 - ha04 - ha05
    -- Helper: extract mixed `(i, j)` coeff of `hL_sum0` by evaluating at `e_i + e_j`, `e_i`, `e_j`, `0`!
    have hmix_L (i j : Fin 6) :
        eval (update (update (0 : Fin 6 → K) i 1) j 1) (∑ q : Fin 4, LB q * starLPolyC ic c₁ c₂ q) -
        eval (update (0 : Fin 6 → K) i 1) (∑ q : Fin 4, LB q * starLPolyC ic c₁ c₂ q) -
        eval (update (0 : Fin 6 → K) j 1) (∑ q : Fin 4, LB q * starLPolyC ic c₁ c₂ q) +
        eval (0 : Fin 6 → K) (∑ q : Fin 4, LB q * starLPolyC ic c₁ c₂ q) = 0 := by
      rw [hL_sum0]; simp
    have hLB_ev (e : Fin 6 → K) :
        eval e (LB 0) = x0 * e 0 + x1 * e 1 + x2 * e 2 ∧
        eval e (LB 1) = -x0 * e 0 + x3 * e 3 + x4 * e 4 ∧
        eval e (LB 2) = -x1 * e 1 - x3 * e 3 + x5 * e 5 ∧
        eval e (LB 3) = -x2 * e 2 - x4 * e 4 - x5 * e 5 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (dsimp only [LB]; rw [map_sum, Fin.sum_univ_six]; simp only [map_mul, eval_C, eval_X];
         simp only [ha03, ha04, ha05, ha11, ha12, ha15, ha20, ha22, ha24, ha30, ha31, ha33,
           ha10, ha21, ha32, ha23, ha34, ha35]; ring)
    have hx_k1 : -x0 + x3 + x4 = 0 := by
      have h := hsum_k 1; rw [Fin.sum_univ_six] at h; linear_combination h - ha10 - ha11 - ha12 - ha15
    have hx_k2 : -x1 - x3 + x5 = 0 := by
      have h := hsum_k 2; rw [Fin.sum_univ_six] at h; linear_combination h - ha20 - ha21 - ha22 - ha23 - ha24
    have hx_k3 : -x2 - x4 - x5 = 0 := by
      have h := hsum_k 3; rw [Fin.sum_univ_six] at h; linear_combination h - ha30 - ha31 - ha32 - ha33 - ha34 - ha35
    have hall_x0 : x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 := by
      rcases hic with rfl | rfl
      · have heq (i j : Fin 6) := hmix_L i j
        have heval_sum (e : Fin 6 → K) :
            eval e (∑ q : Fin 4, LB q * starLPolyC 0 c₁ c₂ q) =
              (x0 * e 0 + x1 * e 1 + x2 * e 2) * ((c₁ + c₂) * e 3 - c₁ * e 5 - c₂ * e 4) +
              (-x0 * e 0 + x3 * e 3 + x4 * e 4) * ((c₁ + c₂) * e 1 - c₁ * e 5 - c₂ * e 2) +
              (-x1 * e 1 - x3 * e 3 + x5 * e 5) * ((c₁ + c₂) * e 0 - c₁ * e 4 - c₂ * e 2) +
              (-x2 * e 2 - x4 * e 4 - x5 * e 5) * ((c₁ + c₂) * e 0 - c₁ * e 3 - c₂ * e 1) := by
          rw [map_sum, Fin.sum_univ_four]; simp only [map_mul]
          rw [(hLB_ev e).1, (hLB_ev e).2.1, (hLB_ev e).2.2.1, (hLB_ev e).2.2.2]
          simp [starLPolyC] <;> ring
        have h45 : -c₁ * (x4 + x5) = 0 := by have h := heq 4 5; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h35 : -c₁ * (x3 - x5) = 0 := by have h := heq 3 5; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h34 : c₁ * (x3 + x4) = 0 := by have h := heq 3 4; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h25 : -c₁ * x2 - c₂ * x5 = 0 := by have h := heq 2 5; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h15 : -c₁ * x1 + c₂ * x5 = 0 := by have h := heq 1 5; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h23 : (2 * c₁ + c₂) * x2 = 0 := by have h := heq 2 3; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h24 : -c₂ * (x2 + x4) = 0 := by have h := heq 2 4; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h12 : c₂ * (x1 + x2) = 0 := by have h := heq 1 2; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h02 : -(c₁ + c₂) * x2 + c₂ * x0 = 0 := by have h := heq 0 2; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h03 : (c₁ + c₂) * (x0 - x3) = 0 := by have h := heq 0 3; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        by_cases hc1 : c₁ ≠ 0
        · have e45 : x4 + x5 = 0 := (mul_eq_zero.mp h45).resolve_left (neg_ne_zero.mpr hc1)
          have e35 : x3 - x5 = 0 := (mul_eq_zero.mp h35).resolve_left (neg_ne_zero.mpr hc1)
          have e34 : x3 + x4 = 0 := (mul_eq_zero.mp h34).resolve_left hc1
          have hx0 : x0 = 0 := by linear_combination e34 - hx_k1
          have hx1 : x1 = 0 := by linear_combination -e35 - hx_k2
          have hx2 : x2 = 0 := by linear_combination -e45 - hx_k3
          have hcx5 : c₁ * x5 = 0 := by
            linear_combination (c₁ + c₂) * hx0 - (c₁ + c₂) * e35 - h03 - h15 - c₁ * hx1
          have hx5 : x5 = 0 := (mul_eq_zero.mp hcx5).resolve_left hc1
          have hx3 : x3 = 0 := by linear_combination e35 + hx5
          have hx4 : x4 = 0 := by linear_combination e45 - hx5
          exact ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩
        · push Not at hc1
          have hc2 : c₂ ≠ 0 := hc.resolve_left (fun h ↦ h hc1)
          rw [hc1, mul_zero, zero_add] at h23; rw [hc1, zero_add] at h03
          rw [hc1, neg_zero, zero_mul, zero_sub] at h25
          have hx2 : x2 = 0 := (mul_eq_zero.mp h23).resolve_left hc2
          have hx5 : x5 = 0 := (mul_eq_zero.mp (by linear_combination h25 : -c₂ * x5 = 0)).resolve_left (neg_ne_zero.mpr hc2)
          have hx4 : x4 = 0 := by have := (mul_eq_zero.mp h24).resolve_left (neg_ne_zero.mpr hc2); linear_combination this - hx2
          have hx1 : x1 = 0 := by have := (mul_eq_zero.mp h12).resolve_left hc2; linear_combination this - hx2
          have hx0 : x0 = 0 := by
            rw [hc1, zero_add, hx2, mul_zero, zero_add] at h02
            exact (mul_eq_zero.mp h02).resolve_left hc2
          have hx3 : x3 = 0 := by have := (mul_eq_zero.mp h03).resolve_left hc2; linear_combination hx0 - this
          exact ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩
      · have heq (i j : Fin 6) := hmix_L i j
        have heval_sum (e : Fin 6 → K) :
            eval e (∑ q : Fin 4, LB q * starLPolyC 4 c₁ c₂ q) =
              (x0 * e 0 + x1 * e 1 + x2 * e 2) * ((c₁ + c₂) * e 5 - c₁ * e 3 - c₂ * e 4) +
              (-x0 * e 0 + x3 * e 3 + x4 * e 4) * ((c₁ + c₂) * e 5 - c₁ * e 1 - c₂ * e 2) +
              (-x1 * e 1 - x3 * e 3 + x5 * e 5) * ((c₁ + c₂) * e 4 - c₁ * e 0 - c₂ * e 2) +
              (-x2 * e 2 - x4 * e 4 - x5 * e 5) * ((c₁ + c₂) * e 3 - c₁ * e 0 - c₂ * e 1) := by
          rw [map_sum, Fin.sum_univ_four]; simp only [map_mul]
          rw [(hLB_ev e).1, (hLB_ev e).2.1, (hLB_ev e).2.2.1, (hLB_ev e).2.2.2]
          simp [starLPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] <;> ring
        have h45 : (c₁ + c₂) * (x4 + x5) = 0 := by have h := heq 4 5; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h35 : (c₁ + c₂) * (x3 - x5) = 0 := by have h := heq 3 5; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h34 : -(c₁ + c₂) * (x3 + x4) = 0 := by have h := heq 3 4; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h25 : (c₁ + c₂) * x2 - c₂ * x5 = 0 := by have h := heq 2 5; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h15 : (c₁ + c₂) * x1 + c₂ * x5 = 0 := by have h := heq 1 5; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h23 : -(2 * c₁ + c₂) * x2 = 0 := by have h := heq 2 3; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h24 : -c₂ * (x2 + x4) = 0 := by have h := heq 2 4; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h12 : c₂ * (x1 + x2) = 0 := by have h := heq 1 2; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h02 : c₁ * x2 + c₂ * x0 = 0 := by have h := heq 0 2; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        have h03 : -c₁ * (x0 - x3) = 0 := by have h := heq 0 3; rw [heval_sum, heval_sum, heval_sum, heval_sum] at h; simp [update] at h; linear_combination h
        by_cases hc12 : c₁ + c₂ ≠ 0
        · have e45 : x4 + x5 = 0 := (mul_eq_zero.mp h45).resolve_left hc12
          have e35 : x3 - x5 = 0 := (mul_eq_zero.mp h35).resolve_left hc12
          have e34 : x3 + x4 = 0 := (mul_eq_zero.mp h34).resolve_left (neg_ne_zero.mpr hc12)
          have hx0 : x0 = 0 := by linear_combination e34 - hx_k1
          have hx1 : x1 = 0 := by linear_combination -e35 - hx_k2
          have hx2 : x2 = 0 := by linear_combination -e45 - hx_k3
          have hcx5 : (c₁ + c₂) * x5 = 0 := by
            linear_combination c₁ * hx0 - c₁ * e35 + h03 + h15 - (c₁ + c₂) * hx1
          have hx5 : x5 = 0 := (mul_eq_zero.mp hcx5).resolve_left hc12
          have hx3 : x3 = 0 := by linear_combination e35 + hx5
          have hx4 : x4 = 0 := by linear_combination e45 - hx5
          exact ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩
        · push Not at hc12
          have hc2 : c₂ ≠ 0 := by intro h2; rw [h2, add_zero] at hc12; exact hc.elim (fun h ↦ h hc12) (fun h ↦ h h2)
          have hc1_eq : c₁ = -c₂ := by linear_combination hc12
          rw [hc12, zero_mul, zero_sub] at h25
          have hx5 : x5 = 0 := (mul_eq_zero.mp (by linear_combination h25 : -c₂ * x5 = 0)).resolve_left (neg_ne_zero.mpr hc2)
          have hx2 : x2 = 0 := by
            have h23' : c₂ * x2 = 0 := by rw [hc1_eq] at h23; linear_combination h23
            exact (mul_eq_zero.mp h23').resolve_left hc2
          have hx4 : x4 = 0 := by have := (mul_eq_zero.mp h24).resolve_left (neg_ne_zero.mpr hc2); linear_combination this - hx2
          have hx1 : x1 = 0 := by have := (mul_eq_zero.mp h12).resolve_left hc2; linear_combination this - hx2
          have hx0 : x0 = 0 := by rw [hx2, mul_zero, zero_add] at h02; exact (mul_eq_zero.mp h02).resolve_left hc2
          have hx3 : x3 = 0 := by
            have h03' : c₂ * (x0 - x3) = 0 := by rw [hc1_eq] at h03; linear_combination h03
            have := (mul_eq_zero.mp h03').resolve_left hc2; linear_combination hx0 - this
          exact ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩
    obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩ := hall_x0
    obtain ⟨q, k, hqk⟩ := ha_nz
    rcases (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q with rfl | rfl | rfl | rfl <;>
    rcases (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hqk ha03 | exact hqk ha04 | exact hqk ha05 | exact hqk ha11 | exact hqk ha12 | exact hqk ha15
            | exact hqk ha20 | exact hqk ha22 | exact hqk ha24 | exact hqk ha30 | exact hqk ha31 | exact hqk ha33
            | exact hqk hx0 | exact hqk hx1 | exact hqk hx2 | exact hqk hx3 | exact hqk hx4 | exact hqk hx5
            | (rw [ha10, hx0, neg_zero] at hqk; exact hqk rfl)
            | (rw [ha21, hx1, neg_zero] at hqk; exact hqk rfl)
            | (rw [ha32, hx2, neg_zero] at hqk; exact hqk rfl)
            | (rw [ha23, hx3, neg_zero] at hqk; exact hqk rfl)
            | (rw [ha34, hx4, neg_zero] at hqk; exact hqk rfl)
            | (rw [ha35, hx5, neg_zero] at hqk; exact hqk rfl)
  -- Step 3: Prove **(H1)** holds on AT LEAST ONE of `ic = 0` or `ic = 4` (by setting `t = 0` and toggling absent `e`-vars)!
  by_cases hH1_0 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
      eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
        (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 0 e t
          (miss2Vert (((0 : Fin 5).succAbove q).succAbove r) ((((0 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)
  · exact ratio_indep_y_of_good_center_w3_le1 (Or.inl rfl) hc hs hWB_ma hWR_ma hWB_y2_zero hcross hH1_0 (hH2_ic04 (Or.inl rfl))
  · refine ratio_indep_y_of_good_center_w3_le1 (Or.inr (Or.inr rfl)) hc hs hWB_ma hWR_ma hWB_y2_zero hcross ?_ (hH2_ic04 (Or.inr rfl))
    intro q4 hfail4
    push Not at hH1_0
    obtain ⟨q0, hfail0⟩ := hH1_0
    -- Helper: if `(α * u_a + β * u_b) * (c0 * u_0 + c1 * u_1 + c2 * u_2) = 0` for all `(u_0, u_1, u_2)` and `(α, β) ≠ (0, 0)`,
    -- then `c0 = c1 = c2 = 0`!
    have hlin_kill3 (α β γ0 γ1 γ2 : K) (i_a i_b : Fin 3) (hiab : i_a ≠ i_b) (hαβ : α ≠ 0 ∨ β ≠ 0)
        (hall : ∀ u : Fin 3 → K, (α * u i_a + β * u i_b) * (γ0 * u 0 + γ1 * u 1 + γ2 * u 2) = 0) :
        γ0 = 0 ∧ γ1 = 0 ∧ γ2 = 0 := by
      let P1 : MvPolynomial (Fin 3) K := MvPolynomial.C α * X i_a + MvPolynomial.C β * X i_b
      let P2 : MvPolynomial (Fin 3) K := MvPolynomial.C γ0 * X 0 + MvPolynomial.C γ1 * X 1 + MvPolynomial.C γ2 * X 2
      have hP1_ne : P1 ≠ 0 := by
        intro h0
        rcases hαβ with hα | hβ
        · have := congrArg (eval (update (0 : Fin 3 → K) i_a 1)) h0
          simp [P1, update, hiab, hiab.symm] at this; exact hα this
        · have := congrArg (eval (update (0 : Fin 3 → K) i_b 1)) h0
          simp [P1, update, hiab, hiab.symm] at this; exact hβ this
      have hprod0 : P1 * P2 = 0 := MvPolynomial.funext fun u ↦ by
        rw [map_mul, map_zero]; simpa [P1, P2] using hall u
      have hP2_0 : P2 = 0 := (mul_eq_zero.mp hprod0).resolve_left hP1_ne
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (eval ![1, 0, 0]) hP2_0; simpa [P2] using this
      · have := congrArg (eval ![0, 1, 0]) hP2_0; simpa [P2] using this
      · have := congrArg (eval ![0, 0, 1]) hP2_0; simpa [P2] using this
    -- From `hfail0` at `t = 0`: toggling each absent `e`-var kills `a r 0 = a r 1 = a r 2 = 0` for `r ∈ {1, 2, 3}`!
    have hkill_012 : ∀ r : Fin 4, a r 0 = 0 ∧ a r 1 = 0 ∧ a r 2 = 0 := by
      have h123 : (a 1 0 = 0 ∧ a 1 1 = 0 ∧ a 1 2 = 0) ∧
          (a 2 0 = 0 ∧ a 2 1 = 0 ∧ a 2 2 = 0) ∧
          (a 3 0 = 0 ∧ a 3 1 = 0 ∧ a 3 2 = 0) := by
        have hstep0 (e : Fin 6 → K) (k_abs : Fin 6) (r_slot : Fin 4)
            (hface_eq : faceW2 (starEtaC 0 (update e k_abs 1) 0) ((0 : Fin 5).succAbove q0) =
              faceW2 (starEtaC 0 (update e k_abs 0) 0) ((0 : Fin 5).succAbove q0))
            (hy_eq : ∀ r : Fin 4, r ≠ r_slot →
              -topBForm c₁ c₂ (fun x ↦ starEtaC 0 (update e k_abs 1) 0
                (miss2Vert (((0 : Fin 5).succAbove q0).succAbove r) ((((0 : Fin 5).succAbove q0).succAbove r).succAbove x))) / s =
              -topBForm c₁ c₂ (fun x ↦ starEtaC 0 (update e k_abs 0) 0
                (miss2Vert (((0 : Fin 5).succAbove q0).succAbove r) ((((0 : Fin 5).succAbove q0).succAbove r).succAbove x))) / s) :
            ((-topBForm c₁ c₂ (fun x ↦ starEtaC 0 (update e k_abs 1) 0
                (miss2Vert (((0 : Fin 5).succAbove q0).succAbove r_slot) ((((0 : Fin 5).succAbove q0).succAbove r_slot).succAbove x))) / s) -
             (-topBForm c₁ c₂ (fun x ↦ starEtaC 0 (update e k_abs 0) 0
                (miss2Vert (((0 : Fin 5).succAbove q0).succAbove r_slot) ((((0 : Fin 5).succAbove q0).succAbove r_slot).succAbove x))) / s)) *
            eval (faceW2 (starEtaC 0 (update e k_abs 0) 0) ((0 : Fin 5).succAbove q0)) (LB r_slot) = 0 := by
          have h1 := hfail0 (update e k_abs 1) 0 (nullPlane_const c₁ c₂ 0 q0)
          have h0 := hfail0 (update e k_abs 0) 0 (nullPlane_const c₁ c₂ 0 q0)
          rw [hdecomp, hface_eq] at h1; rw [hdecomp] at h0
          have hsub : (∑ r : Fin 4, eval (faceW2 (starEtaC 0 (update e k_abs 0) 0) ((0 : Fin 5).succAbove q0)) (LB r) *
              ((-topBForm c₁ c₂ (fun x ↦ starEtaC 0 (update e k_abs 1) 0
                  (miss2Vert (((0 : Fin 5).succAbove q0).succAbove r) ((((0 : Fin 5).succAbove q0).succAbove r).succAbove x))) / s) -
               (-topBForm c₁ c₂ (fun x ↦ starEtaC 0 (update e k_abs 0) 0
                  (miss2Vert (((0 : Fin 5).succAbove q0).succAbove r) ((((0 : Fin 5).succAbove q0).succAbove r).succAbove x))) / s))) = 0 := by
            have hd' :
                (∑ r : Fin 4, eval (faceW2 (starEtaC 0 (update e k_abs 0) 0) ((0 : Fin 5).succAbove q0)) (LB r) *
                  (-topBForm c₁ c₂ (fun x ↦ starEtaC 0 (update e k_abs 1) 0
                    (miss2Vert (((0 : Fin 5).succAbove q0).succAbove r) ((((0 : Fin 5).succAbove q0).succAbove r).succAbove x))) / s)) -
                (∑ r : Fin 4, eval (faceW2 (starEtaC 0 (update e k_abs 0) 0) ((0 : Fin 5).succAbove q0)) (LB r) *
                  (-topBForm c₁ c₂ (fun x ↦ starEtaC 0 (update e k_abs 0) 0
                    (miss2Vert (((0 : Fin 5).succAbove q0).succAbove r) ((((0 : Fin 5).succAbove q0).succAbove r).succAbove x))) / s)) = 0 := by
              linear_combination h1 - h0
            rw [← Finset.sum_sub_distrib] at hd'
            conv_rhs => rw [← hd']
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [Finset.sum_eq_single r_slot (fun r _ hr ↦ by rw [hy_eq r hr, sub_self, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ r_slot) h)] at hsub
          linear_combination hsub
        have hne_c12_c2 : c₁ + c₂ ≠ 0 ∨ -c₂ ≠ 0 := by
          by_cases h : c₂ = 0
          · left; rw [h, add_zero]; exact hc.resolve_right (not_not.mpr h)
          · right; exact neg_ne_zero.mpr h
        have hne_c12_c1 : c₁ + c₂ ≠ 0 ∨ -c₁ ≠ 0 := by
          by_cases h : c₁ = 0
          · left; rw [h, zero_add]; exact hc.resolve_left (not_not.mpr h)
          · right; exact neg_ne_zero.mpr h
        have hne_c1_c2 : -c₁ ≠ 0 ∨ -c₂ ≠ 0 := hc.imp neg_ne_zero.mpr neg_ne_zero.mpr
        have hq0c : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 ∨ q0 = 3 :=
          (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q0
        -- Helper to compute `eval (faceW2 (starEtaC 0 e 0) j) (LB r)` as `a r 0 * u 0 + a r 1 * u 1 + a r 2 * u 2`!
        have hLB_e0 (r : Fin 4) (u : Fin 3 → K) :
            eval (![u 0, u 1, u 2, 0, 0, 0] : Fin 6 → K) (LB r) = a r 0 * u 0 + a r 1 * u 1 + a r 2 * u 2 := by
          dsimp only [LB]; rw [map_sum, Fin.sum_univ_six]; simp <;> ring
        have hZ0_ctr (e : Fin 6 → K) (m : Fin 5) (hm : m = 0) :
            -topBForm c₁ c₂ (fun x ↦ starEtaC 0 e 0 (miss2Vert m (m.succAbove x))) = 0 := by
          subst hm; rw [(star_face_Z_evalC (Or.inl rfl) c₁ c₂ e 0).1]; simp [topBForm]
        have hZ0_off (e : Fin 6 → K) (m : Fin 5) (p : Fin 4) (hm : m = (0 : Fin 5).succAbove p) :
            -topBForm c₁ c₂ (fun x ↦ starEtaC 0 e 0 (miss2Vert m (m.succAbove x))) =
              eval e (starCPolyC 0 c₁ c₂ p) := by
          subst hm; rw [(star_face_Z_evalC (Or.inl rfl) c₁ c₂ e 0).2 p]; simp
        rcases hq0c with rfl | rfl | rfl | rfl
        · -- `q0 = 0` (`j = 1`): `e = ![u 0, u 1, u 2, 0, 0, 0]`, absent `k_abs = 5, 4, 3` for `r_slot = 1, 2, 3`!
          have hf_eq (u : Fin 3 → K) (k_abs : Fin 6) (hk : k_abs = 3 ∨ k_abs = 4 ∨ k_abs = 5) (v : K) :
              faceW2 (starEtaC 0 (update ![u 0, u 1, u 2, 0, 0, 0] k_abs v) 0) ((0 : Fin 5).succAbove 0) = ![u 0, u 1, u 2, 0, 0, 0] := by
            funext k; unfold faceW2 starEtaC
            have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.1
            rw [show ((0 : Fin 5).succAbove 0) = 1 by decide, htab]
            rcases hk with rfl | rfl | rfl <;> fin_cases k <;> simp [update]
          refine ⟨hlin_kill3 (c₁ + c₂) (-c₂) (a 1 0) (a 1 1) (a 1 2) 2 1 (by decide) hne_c12_c2 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₂) (a 2 0) (a 2 1) (a 2 2) 2 0 (by decide) hne_c12_c2 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₂) (a 3 0) (a 3 1) (a 3 2) 1 0 (by decide) hne_c12_c2 fun u ↦ ?_⟩
          · have h := hstep0 ![u 0, u 1, u 2, 0, 0, 0] 5 1
              (by rw [hf_eq u 5 (Or.inr (Or.inr rfl)) 1, hf_eq u 5 (Or.inr (Or.inr rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 1 → r' = 0 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 2 (by decide), hZ0_off _ _ 2 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 3 (by decide), hZ0_off _ _ 3 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 5 (Or.inr (Or.inr rfl)) 0, hLB_e0, hZ0_off _ _ 1 (by decide), hZ0_off _ _ 1 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 2 + -c₂ * u 1) * (a 1 0 * u 0 + a 1 1 * u 1 + a 1 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep0 ![u 0, u 1, u 2, 0, 0, 0] 4 2
              (by rw [hf_eq u 4 (Or.inr (Or.inl rfl)) 1, hf_eq u 4 (Or.inr (Or.inl rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 2 → r' = 0 ∨ r' = 1 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 1 (by decide), hZ0_off _ _ 1 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 3 (by decide), hZ0_off _ _ 3 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 4 (Or.inr (Or.inl rfl)) 0, hLB_e0, hZ0_off _ _ 2 (by decide), hZ0_off _ _ 2 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 2 + -c₂ * u 0) * (a 2 0 * u 0 + a 2 1 * u 1 + a 2 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep0 ![u 0, u 1, u 2, 0, 0, 0] 3 3
              (by rw [hf_eq u 3 (Or.inl rfl) 1, hf_eq u 3 (Or.inl rfl) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 2 := (show ∀ r' : Fin 4, r' ≠ 3 → r' = 0 ∨ r' = 1 ∨ r' = 2 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 1 (by decide), hZ0_off _ _ 1 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 2 (by decide), hZ0_off _ _ 2 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 3 (Or.inl rfl) 0, hLB_e0, hZ0_off _ _ 3 (by decide), hZ0_off _ _ 3 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 1 + -c₂ * u 0) * (a 3 0 * u 0 + a 3 1 * u 1 + a 3 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
        · -- `q0 = 1` (`j = 2`): `e = ![u 0, 0, 0, u 1, u 2, 0]`, absent `k_abs = 5, 2, 1` for `r_slot = 1, 2, 3`!
          have hf_eq (u : Fin 3 → K) (k_abs : Fin 6) (hk : k_abs = 1 ∨ k_abs = 2 ∨ k_abs = 5) (v : K) :
              faceW2 (starEtaC 0 (update ![u 0, 0, 0, u 1, u 2, 0] k_abs v) 0) ((0 : Fin 5).succAbove 1) = ![u 0, u 1, u 2, 0, 0, 0] := by
            funext k; unfold faceW2 starEtaC
            have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.2.1
            rw [show ((0 : Fin 5).succAbove 1) = 2 by decide, htab]
            rcases hk with rfl | rfl | rfl <;> fin_cases k <;> simp [update]
          refine ⟨hlin_kill3 (c₁ + c₂) (-c₂) (a 1 0) (a 1 1) (a 1 2) 2 1 (by decide) hne_c12_c2 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₁) (a 2 0) (a 2 1) (a 2 2) 2 0 (by decide) hne_c12_c1 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₁) (a 3 0) (a 3 1) (a 3 2) 1 0 (by decide) hne_c12_c1 fun u ↦ ?_⟩
          · have h := hstep0 ![u 0, 0, 0, u 1, u 2, 0] 5 1
              (by rw [hf_eq u 5 (Or.inr (Or.inr rfl)) 1, hf_eq u 5 (Or.inr (Or.inr rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 1 → r' = 0 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 2 (by decide), hZ0_off _ _ 2 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 3 (by decide), hZ0_off _ _ 3 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 5 (Or.inr (Or.inr rfl)) 0, hLB_e0, hZ0_off _ _ 0 (by decide), hZ0_off _ _ 0 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 2 + -c₂ * u 1) * (a 1 0 * u 0 + a 1 1 * u 1 + a 1 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep0 ![u 0, 0, 0, u 1, u 2, 0] 2 2
              (by rw [hf_eq u 2 (Or.inr (Or.inl rfl)) 1, hf_eq u 2 (Or.inr (Or.inl rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 2 → r' = 0 ∨ r' = 1 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 0 (by decide), hZ0_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 3 (by decide), hZ0_off _ _ 3 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 2 (Or.inr (Or.inl rfl)) 0, hLB_e0, hZ0_off _ _ 2 (by decide), hZ0_off _ _ 2 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 2 + -c₁ * u 0) * (a 2 0 * u 0 + a 2 1 * u 1 + a 2 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep0 ![u 0, 0, 0, u 1, u 2, 0] 1 3
              (by rw [hf_eq u 1 (Or.inl rfl) 1, hf_eq u 1 (Or.inl rfl) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 2 := (show ∀ r' : Fin 4, r' ≠ 3 → r' = 0 ∨ r' = 1 ∨ r' = 2 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 0 (by decide), hZ0_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 2 (by decide), hZ0_off _ _ 2 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 1 (Or.inl rfl) 0, hLB_e0, hZ0_off _ _ 3 (by decide), hZ0_off _ _ 3 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 1 + -c₁ * u 0) * (a 3 0 * u 0 + a 3 1 * u 1 + a 3 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
        · -- `q0 = 2` (`j = 3`): `e = ![0, u 0, 0, u 1, 0, u 2]`, absent `k_abs = 4, 2, 0` for `r_slot = 1, 2, 3`!
          have hf_eq (u : Fin 3 → K) (k_abs : Fin 6) (hk : k_abs = 0 ∨ k_abs = 2 ∨ k_abs = 4) (v : K) :
              faceW2 (starEtaC 0 (update ![0, u 0, 0, u 1, 0, u 2] k_abs v) 0) ((0 : Fin 5).succAbove 2) = ![u 0, u 1, u 2, 0, 0, 0] := by
            funext k; unfold faceW2 starEtaC
            have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.2.2.1
            rw [show ((0 : Fin 5).succAbove 2) = 3 by decide, htab]
            rcases hk with rfl | rfl | rfl <;> fin_cases k <;> simp [update]
          refine ⟨hlin_kill3 (c₁ + c₂) (-c₁) (a 1 0) (a 1 1) (a 1 2) 2 1 (by decide) hne_c12_c1 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₁) (a 2 0) (a 2 1) (a 2 2) 2 0 (by decide) hne_c12_c1 fun u ↦ ?_,
                  hlin_kill3 (-c₁) (-c₂) (a 3 0) (a 3 1) (a 3 2) 0 1 (by decide) hne_c1_c2 fun u ↦ ?_⟩
          · have h := hstep0 ![0, u 0, 0, u 1, 0, u 2] 4 1
              (by rw [hf_eq u 4 (Or.inr (Or.inr rfl)) 1, hf_eq u 4 (Or.inr (Or.inr rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 1 → r' = 0 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 1 (by decide), hZ0_off _ _ 1 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 3 (by decide), hZ0_off _ _ 3 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 4 (Or.inr (Or.inr rfl)) 0, hLB_e0, hZ0_off _ _ 0 (by decide), hZ0_off _ _ 0 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 2 + -c₁ * u 1) * (a 1 0 * u 0 + a 1 1 * u 1 + a 1 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep0 ![0, u 0, 0, u 1, 0, u 2] 2 2
              (by rw [hf_eq u 2 (Or.inr (Or.inl rfl)) 1, hf_eq u 2 (Or.inr (Or.inl rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 2 → r' = 0 ∨ r' = 1 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 0 (by decide), hZ0_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 3 (by decide), hZ0_off _ _ 3 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 2 (Or.inr (Or.inl rfl)) 0, hLB_e0, hZ0_off _ _ 1 (by decide), hZ0_off _ _ 1 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 2 + -c₁ * u 0) * (a 2 0 * u 0 + a 2 1 * u 1 + a 2 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep0 ![0, u 0, 0, u 1, 0, u 2] 0 3
              (by rw [hf_eq u 0 (Or.inl rfl) 1, hf_eq u 0 (Or.inl rfl) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 2 := (show ∀ r' : Fin 4, r' ≠ 3 → r' = 0 ∨ r' = 1 ∨ r' = 2 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 0 (by decide), hZ0_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 1 (by decide), hZ0_off _ _ 1 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 0 (Or.inl rfl) 0, hLB_e0, hZ0_off _ _ 3 (by decide), hZ0_off _ _ 3 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : (-c₁ * u 0 + -c₂ * u 1) * (a 3 0 * u 0 + a 3 1 * u 1 + a 3 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
        · -- `q0 = 3` (`j = 4`): `e = ![0, 0, u 0, 0, u 1, u 2]`, absent `k_abs = 3, 1, 0` for `r_slot = 1, 2, 3`!
          have hf_eq (u : Fin 3 → K) (k_abs : Fin 6) (hk : k_abs = 0 ∨ k_abs = 1 ∨ k_abs = 3) (v : K) :
              faceW2 (starEtaC 0 (update ![0, 0, u 0, 0, u 1, u 2] k_abs v) 0) ((0 : Fin 5).succAbove 3) = ![u 0, u 1, u 2, 0, 0, 0] := by
            funext k; unfold faceW2 starEtaC
            have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.2.2.2
            rw [show ((0 : Fin 5).succAbove 3) = 4 by decide, htab]
            rcases hk with rfl | rfl | rfl <;> fin_cases k <;> simp [update]
          refine ⟨hlin_kill3 (-c₁) (-c₂) (a 1 0) (a 1 1) (a 1 2) 1 2 (by decide) hne_c1_c2 fun u ↦ ?_,
                  hlin_kill3 (-c₁) (-c₂) (a 2 0) (a 2 1) (a 2 2) 0 2 (by decide) hne_c1_c2 fun u ↦ ?_,
                  hlin_kill3 (-c₁) (-c₂) (a 3 0) (a 3 1) (a 3 2) 0 1 (by decide) hne_c1_c2 fun u ↦ ?_⟩
          · have h := hstep0 ![0, 0, u 0, 0, u 1, u 2] 3 1
              (by rw [hf_eq u 3 (Or.inr (Or.inr rfl)) 1, hf_eq u 3 (Or.inr (Or.inr rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 1 → r' = 0 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 1 (by decide), hZ0_off _ _ 1 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 2 (by decide), hZ0_off _ _ 2 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 3 (Or.inr (Or.inr rfl)) 0, hLB_e0, hZ0_off _ _ 0 (by decide), hZ0_off _ _ 0 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : (-c₁ * u 1 + -c₂ * u 2) * (a 1 0 * u 0 + a 1 1 * u 1 + a 1 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep0 ![0, 0, u 0, 0, u 1, u 2] 1 2
              (by rw [hf_eq u 1 (Or.inr (Or.inl rfl)) 1, hf_eq u 1 (Or.inr (Or.inl rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 2 → r' = 0 ∨ r' = 1 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 0 (by decide), hZ0_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 2 (by decide), hZ0_off _ _ 2 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 1 (Or.inr (Or.inl rfl)) 0, hLB_e0, hZ0_off _ _ 1 (by decide), hZ0_off _ _ 1 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : (-c₁ * u 0 + -c₂ * u 2) * (a 2 0 * u 0 + a 2 1 * u 1 + a 2 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep0 ![0, 0, u 0, 0, u 1, u 2] 0 3
              (by rw [hf_eq u 0 (Or.inl rfl) 1, hf_eq u 0 (Or.inl rfl) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 2 := (show ∀ r' : Fin 4, r' ≠ 3 → r' = 0 ∨ r' = 1 ∨ r' = 2 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ0_ctr _ _ (by decide), hZ0_ctr _ _ (by decide)]
                · rw [hZ0_off _ _ 0 (by decide), hZ0_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ0_off _ _ 1 (by decide), hZ0_off _ _ 1 (by decide)]; simp [starCPolyC, update])
            rw [hf_eq u 0 (Or.inl rfl) 0, hLB_e0, hZ0_off _ _ 2 (by decide), hZ0_off _ _ 2 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : (-c₁ * u 0 + -c₂ * u 1) * (a 3 0 * u 0 + a 3 1 * u 1 + a 3 2 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
      intro r
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
        (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
      rcases hr with rfl | rfl | rfl | rfl
      · refine ⟨?_, ?_, ?_⟩
        · have h := hsum_q 0; rw [Fin.sum_univ_four] at h; linear_combination h - h123.1.1 - h123.2.1.1 - h123.2.2.1
        · have h := hsum_q 1; rw [Fin.sum_univ_four] at h; linear_combination h - h123.1.2.1 - h123.2.1.2.1 - h123.2.2.2.1
        · have h := hsum_q 2; rw [Fin.sum_univ_four] at h; linear_combination h - h123.1.2.2 - h123.2.1.2.2 - h123.2.2.2.2
      · exact h123.1
      · exact h123.2.1
      · exact h123.2.2
    -- From `hfail4` at `t = 0`: toggling each absent `e`-var kills `a r 2 = a r 4 = a r 5 = 0` for `r ∈ {0, 1, 2}`, hence all `r`!
    have hkill_245 : ∀ r : Fin 4, a r 2 = 0 ∧ a r 4 = 0 ∧ a r 5 = 0 := by
      have h012 : (a 0 2 = 0 ∧ a 0 4 = 0 ∧ a 0 5 = 0) ∧
          (a 1 2 = 0 ∧ a 1 4 = 0 ∧ a 1 5 = 0) ∧
          (a 2 2 = 0 ∧ a 2 4 = 0 ∧ a 2 5 = 0) := by
        have hstep4 (e : Fin 6 → K) (k_abs : Fin 6) (r_slot : Fin 4)
            (hface_eq : faceW2 (starEtaC 4 (update e k_abs 1) 0) ((4 : Fin 5).succAbove q4) =
              faceW2 (starEtaC 4 (update e k_abs 0) 0) ((4 : Fin 5).succAbove q4))
            (hy_eq : ∀ r : Fin 4, r ≠ r_slot →
              -topBForm c₁ c₂ (fun x ↦ starEtaC 4 (update e k_abs 1) 0
                (miss2Vert (((4 : Fin 5).succAbove q4).succAbove r) ((((4 : Fin 5).succAbove q4).succAbove r).succAbove x))) / s =
              -topBForm c₁ c₂ (fun x ↦ starEtaC 4 (update e k_abs 0) 0
                (miss2Vert (((4 : Fin 5).succAbove q4).succAbove r) ((((4 : Fin 5).succAbove q4).succAbove r).succAbove x))) / s) :
            ((-topBForm c₁ c₂ (fun x ↦ starEtaC 4 (update e k_abs 1) 0
                (miss2Vert (((4 : Fin 5).succAbove q4).succAbove r_slot) ((((4 : Fin 5).succAbove q4).succAbove r_slot).succAbove x))) / s) -
             (-topBForm c₁ c₂ (fun x ↦ starEtaC 4 (update e k_abs 0) 0
                (miss2Vert (((4 : Fin 5).succAbove q4).succAbove r_slot) ((((4 : Fin 5).succAbove q4).succAbove r_slot).succAbove x))) / s)) *
            eval (faceW2 (starEtaC 4 (update e k_abs 0) 0) ((4 : Fin 5).succAbove q4)) (LB r_slot) = 0 := by
          have h1 := hfail4 (update e k_abs 1) 0 (nullPlane_const c₁ c₂ 0 q4)
          have h0 := hfail4 (update e k_abs 0) 0 (nullPlane_const c₁ c₂ 0 q4)
          rw [hdecomp, hface_eq] at h1; rw [hdecomp] at h0
          have hsub : (∑ r : Fin 4, eval (faceW2 (starEtaC 4 (update e k_abs 0) 0) ((4 : Fin 5).succAbove q4)) (LB r) *
              ((-topBForm c₁ c₂ (fun x ↦ starEtaC 4 (update e k_abs 1) 0
                  (miss2Vert (((4 : Fin 5).succAbove q4).succAbove r) ((((4 : Fin 5).succAbove q4).succAbove r).succAbove x))) / s) -
               (-topBForm c₁ c₂ (fun x ↦ starEtaC 4 (update e k_abs 0) 0
                  (miss2Vert (((4 : Fin 5).succAbove q4).succAbove r) ((((4 : Fin 5).succAbove q4).succAbove r).succAbove x))) / s))) = 0 := by
            have hd' :
                (∑ r : Fin 4, eval (faceW2 (starEtaC 4 (update e k_abs 0) 0) ((4 : Fin 5).succAbove q4)) (LB r) *
                  (-topBForm c₁ c₂ (fun x ↦ starEtaC 4 (update e k_abs 1) 0
                    (miss2Vert (((4 : Fin 5).succAbove q4).succAbove r) ((((4 : Fin 5).succAbove q4).succAbove r).succAbove x))) / s)) -
                (∑ r : Fin 4, eval (faceW2 (starEtaC 4 (update e k_abs 0) 0) ((4 : Fin 5).succAbove q4)) (LB r) *
                  (-topBForm c₁ c₂ (fun x ↦ starEtaC 4 (update e k_abs 0) 0
                    (miss2Vert (((4 : Fin 5).succAbove q4).succAbove r) ((((4 : Fin 5).succAbove q4).succAbove r).succAbove x))) / s)) = 0 := by
              linear_combination h1 - h0
            rw [← Finset.sum_sub_distrib] at hd'
            conv_rhs => rw [← hd']
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [Finset.sum_eq_single r_slot (fun r _ hr ↦ by rw [hy_eq r hr, sub_self, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ r_slot) h)] at hsub
          linear_combination hsub
        have hne_c12_c2 : c₁ + c₂ ≠ 0 ∨ -c₂ ≠ 0 := by
          by_cases h : c₂ = 0
          · left; rw [h, add_zero]; exact hc.resolve_right (not_not.mpr h)
          · right; exact neg_ne_zero.mpr h
        have hne_c12_c1 : c₁ + c₂ ≠ 0 ∨ -c₁ ≠ 0 := by
          by_cases h : c₁ = 0
          · left; rw [h, zero_add]; exact hc.resolve_left (not_not.mpr h)
          · right; exact neg_ne_zero.mpr h
        have hne_c1_c2 : -c₁ ≠ 0 ∨ -c₂ ≠ 0 := hc.imp neg_ne_zero.mpr neg_ne_zero.mpr
        have hq4c : q4 = 0 ∨ q4 = 1 ∨ q4 = 2 ∨ q4 = 3 :=
          (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q4
        have hLB_e4 (r : Fin 4) (u : Fin 3 → K) :
            eval (![0, 0, u 0, 0, u 1, u 2] : Fin 6 → K) (LB r) = a r 2 * u 0 + a r 4 * u 1 + a r 5 * u 2 := by
          dsimp only [LB]; rw [map_sum, Fin.sum_univ_six]; simp <;> ring
        have hZ4_ctr (e : Fin 6 → K) (m : Fin 5) (hm : m = 4) :
            -topBForm c₁ c₂ (fun x ↦ starEtaC 4 e 0 (miss2Vert m (m.succAbove x))) = 0 := by
          subst hm; rw [(star_face_Z_evalC (Or.inr (Or.inr rfl)) c₁ c₂ e 0).1]; simp [topBForm]
        have hZ4_off (e : Fin 6 → K) (m : Fin 5) (p : Fin 4) (hm : m = (4 : Fin 5).succAbove p) :
            -topBForm c₁ c₂ (fun x ↦ starEtaC 4 e 0 (miss2Vert m (m.succAbove x))) =
              eval e (starCPolyC 4 c₁ c₂ p) := by
          subst hm; rw [(star_face_Z_evalC (Or.inr (Or.inr rfl)) c₁ c₂ e 0).2 p]; simp
        rcases hq4c with rfl | rfl | rfl | rfl
        · -- `q4 = 0` (`j = 0`): `e = ![u 0, u 1, u 2, 0, 0, 0]`, absent `k_abs = 5, 4, 3` for `r_slot = 0, 1, 2`!
          have hf_eq (u : Fin 3 → K) (k_abs : Fin 6) (hk : k_abs = 3 ∨ k_abs = 4 ∨ k_abs = 5) (v : K) :
              faceW2 (starEtaC 4 (update ![u 0, u 1, u 2, 0, 0, 0] k_abs v) 0) ((4 : Fin 5).succAbove 0) = ![0, 0, u 0, 0, u 1, u 2] := by
            funext k; unfold faceW2 starEtaC
            have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.1
            rw [show ((4 : Fin 5).succAbove 0) = 0 by decide, htab]
            rcases hk with rfl | rfl | rfl <;> fin_cases k <;> simp [update]
          refine ⟨hlin_kill3 (-c₁) (-c₂) (a 0 2) (a 0 4) (a 0 5) 2 1 (by decide) hne_c1_c2 fun u ↦ ?_,
                  hlin_kill3 (-c₁) (-c₂) (a 1 2) (a 1 4) (a 1 5) 2 0 (by decide) hne_c1_c2 fun u ↦ ?_,
                  hlin_kill3 (-c₁) (-c₂) (a 2 2) (a 2 4) (a 2 5) 1 0 (by decide) hne_c1_c2 fun u ↦ ?_⟩
          · have h := hstep4 ![u 0, u 1, u 2, 0, 0, 0] 5 0
              (by rw [hf_eq u 5 (Or.inr (Or.inr rfl)) 1, hf_eq u 5 (Or.inr (Or.inr rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 1 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 0 → r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 2 (by decide), hZ4_off _ _ 2 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 3 (by decide), hZ4_off _ _ 3 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 5 (Or.inr (Or.inr rfl)) 0, hLB_e4, hZ4_off _ _ 1 (by decide), hZ4_off _ _ 1 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : (-c₁ * u 2 + -c₂ * u 1) * (a 0 2 * u 0 + a 0 4 * u 1 + a 0 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep4 ![u 0, u 1, u 2, 0, 0, 0] 4 1
              (by rw [hf_eq u 4 (Or.inr (Or.inl rfl)) 1, hf_eq u 4 (Or.inr (Or.inl rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 1 → r' = 0 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 1 (by decide), hZ4_off _ _ 1 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 3 (by decide), hZ4_off _ _ 3 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 4 (Or.inr (Or.inl rfl)) 0, hLB_e4, hZ4_off _ _ 2 (by decide), hZ4_off _ _ 2 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : (-c₁ * u 2 + -c₂ * u 0) * (a 1 2 * u 0 + a 1 4 * u 1 + a 1 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep4 ![u 0, u 1, u 2, 0, 0, 0] 3 2
              (by rw [hf_eq u 3 (Or.inl rfl) 1, hf_eq u 3 (Or.inl rfl) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 2 → r' = 0 ∨ r' = 1 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 1 (by decide), hZ4_off _ _ 1 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 2 (by decide), hZ4_off _ _ 2 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 3 (Or.inl rfl) 0, hLB_e4, hZ4_off _ _ 3 (by decide), hZ4_off _ _ 3 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : (-c₁ * u 1 + -c₂ * u 0) * (a 2 2 * u 0 + a 2 4 * u 1 + a 2 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
        · -- `q4 = 1` (`j = 1`): `e = ![u 0, 0, 0, u 1, u 2, 0]`, absent `k_abs = 5, 2, 1` for `r_slot = 0, 1, 2`!
          have hf_eq (u : Fin 3 → K) (k_abs : Fin 6) (hk : k_abs = 1 ∨ k_abs = 2 ∨ k_abs = 5) (v : K) :
              faceW2 (starEtaC 4 (update ![u 0, 0, 0, u 1, u 2, 0] k_abs v) 0) ((4 : Fin 5).succAbove 1) = ![0, 0, u 0, 0, u 1, u 2] := by
            funext k; unfold faceW2 starEtaC
            have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.2.1
            rw [show ((4 : Fin 5).succAbove 1) = 1 by decide, htab]
            rcases hk with rfl | rfl | rfl <;> fin_cases k <;> simp [update]
          refine ⟨hlin_kill3 (-c₁) (-c₂) (a 0 2) (a 0 4) (a 0 5) 2 1 (by decide) hne_c1_c2 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₁) (a 1 2) (a 1 4) (a 1 5) 0 2 (by decide) hne_c12_c1 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₁) (a 2 2) (a 2 4) (a 2 5) 0 1 (by decide) hne_c12_c1 fun u ↦ ?_⟩
          · have h := hstep4 ![u 0, 0, 0, u 1, u 2, 0] 5 0
              (by rw [hf_eq u 5 (Or.inr (Or.inr rfl)) 1, hf_eq u 5 (Or.inr (Or.inr rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 1 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 0 → r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 2 (by decide), hZ4_off _ _ 2 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 3 (by decide), hZ4_off _ _ 3 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 5 (Or.inr (Or.inr rfl)) 0, hLB_e4, hZ4_off _ _ 0 (by decide), hZ4_off _ _ 0 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : (-c₁ * u 2 + -c₂ * u 1) * (a 0 2 * u 0 + a 0 4 * u 1 + a 0 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep4 ![u 0, 0, 0, u 1, u 2, 0] 2 1
              (by rw [hf_eq u 2 (Or.inr (Or.inl rfl)) 1, hf_eq u 2 (Or.inr (Or.inl rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 1 → r' = 0 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 0 (by decide), hZ4_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 3 (by decide), hZ4_off _ _ 3 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 2 (Or.inr (Or.inl rfl)) 0, hLB_e4, hZ4_off _ _ 2 (by decide), hZ4_off _ _ 2 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 0 + -c₁ * u 2) * (a 1 2 * u 0 + a 1 4 * u 1 + a 1 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep4 ![u 0, 0, 0, u 1, u 2, 0] 1 2
              (by rw [hf_eq u 1 (Or.inl rfl) 1, hf_eq u 1 (Or.inl rfl) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 2 → r' = 0 ∨ r' = 1 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 0 (by decide), hZ4_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 2 (by decide), hZ4_off _ _ 2 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 1 (Or.inl rfl) 0, hLB_e4, hZ4_off _ _ 3 (by decide), hZ4_off _ _ 3 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 0 + -c₁ * u 1) * (a 2 2 * u 0 + a 2 4 * u 1 + a 2 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
        · -- `q4 = 2` (`j = 2`): `e = ![0, u 0, 0, u 1, 0, u 2]`, absent `k_abs = 4, 2, 0` for `r_slot = 0, 1, 2`!
          have hf_eq (u : Fin 3 → K) (k_abs : Fin 6) (hk : k_abs = 0 ∨ k_abs = 2 ∨ k_abs = 4) (v : K) :
              faceW2 (starEtaC 4 (update ![0, u 0, 0, u 1, 0, u 2] k_abs v) 0) ((4 : Fin 5).succAbove 2) = ![0, 0, u 0, 0, u 1, u 2] := by
            funext k; unfold faceW2 starEtaC
            have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.2.2.1
            rw [show ((4 : Fin 5).succAbove 2) = 2 by decide, htab]
            rcases hk with rfl | rfl | rfl <;> fin_cases k <;> simp [update]
          refine ⟨hlin_kill3 (c₁ + c₂) (-c₁) (a 0 2) (a 0 4) (a 0 5) 1 2 (by decide) hne_c12_c1 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₁) (a 1 2) (a 1 4) (a 1 5) 0 2 (by decide) hne_c12_c1 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₂) (a 2 2) (a 2 4) (a 2 5) 0 1 (by decide) hne_c12_c2 fun u ↦ ?_⟩
          · have h := hstep4 ![0, u 0, 0, u 1, 0, u 2] 4 0
              (by rw [hf_eq u 4 (Or.inr (Or.inr rfl)) 1, hf_eq u 4 (Or.inr (Or.inr rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 1 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 0 → r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 1 (by decide), hZ4_off _ _ 1 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 3 (by decide), hZ4_off _ _ 3 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 4 (Or.inr (Or.inr rfl)) 0, hLB_e4, hZ4_off _ _ 0 (by decide), hZ4_off _ _ 0 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 1 + -c₁ * u 2) * (a 0 2 * u 0 + a 0 4 * u 1 + a 0 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep4 ![0, u 0, 0, u 1, 0, u 2] 2 1
              (by rw [hf_eq u 2 (Or.inr (Or.inl rfl)) 1, hf_eq u 2 (Or.inr (Or.inl rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 1 → r' = 0 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 0 (by decide), hZ4_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 3 (by decide), hZ4_off _ _ 3 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 2 (Or.inr (Or.inl rfl)) 0, hLB_e4, hZ4_off _ _ 1 (by decide), hZ4_off _ _ 1 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 0 + -c₁ * u 2) * (a 1 2 * u 0 + a 1 4 * u 1 + a 1 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep4 ![0, u 0, 0, u 1, 0, u 2] 0 2
              (by rw [hf_eq u 0 (Or.inl rfl) 1, hf_eq u 0 (Or.inl rfl) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 2 → r' = 0 ∨ r' = 1 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 0 (by decide), hZ4_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 1 (by decide), hZ4_off _ _ 1 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 0 (Or.inl rfl) 0, hLB_e4, hZ4_off _ _ 3 (by decide), hZ4_off _ _ 3 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 0 + -c₂ * u 1) * (a 2 2 * u 0 + a 2 4 * u 1 + a 2 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
        · -- `q4 = 3` (`j = 3`): `e = ![0, 0, u 0, 0, u 1, u 2]`, absent `k_abs = 3, 1, 0` for `r_slot = 0, 1, 2`!
          have hf_eq (u : Fin 3 → K) (k_abs : Fin 6) (hk : k_abs = 0 ∨ k_abs = 1 ∨ k_abs = 3) (v : K) :
              faceW2 (starEtaC 4 (update ![0, 0, u 0, 0, u 1, u 2] k_abs v) 0) ((4 : Fin 5).succAbove 3) = ![0, 0, u 0, 0, u 1, u 2] := by
            funext k; unfold faceW2 starEtaC
            have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.2.2.2
            rw [show ((4 : Fin 5).succAbove 3) = 3 by decide, htab]
            rcases hk with rfl | rfl | rfl <;> fin_cases k <;> simp [update]
          refine ⟨hlin_kill3 (c₁ + c₂) (-c₂) (a 0 2) (a 0 4) (a 0 5) 1 2 (by decide) hne_c12_c2 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₂) (a 1 2) (a 1 4) (a 1 5) 0 2 (by decide) hne_c12_c2 fun u ↦ ?_,
                  hlin_kill3 (c₁ + c₂) (-c₂) (a 2 2) (a 2 4) (a 2 5) 0 1 (by decide) hne_c12_c2 fun u ↦ ?_⟩
          · have h := hstep4 ![0, 0, u 0, 0, u 1, u 2] 3 0
              (by rw [hf_eq u 3 (Or.inr (Or.inr rfl)) 1, hf_eq u 3 (Or.inr (Or.inr rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 1 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 0 → r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 1 (by decide), hZ4_off _ _ 1 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 2 (by decide), hZ4_off _ _ 2 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 3 (Or.inr (Or.inr rfl)) 0, hLB_e4, hZ4_off _ _ 0 (by decide), hZ4_off _ _ 0 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 1 + -c₂ * u 2) * (a 0 2 * u 0 + a 0 4 * u 1 + a 0 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep4 ![0, 0, u 0, 0, u 1, u 2] 1 1
              (by rw [hf_eq u 1 (Or.inr (Or.inl rfl)) 1, hf_eq u 1 (Or.inr (Or.inl rfl)) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 2 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 1 → r' = 0 ∨ r' = 2 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 0 (by decide), hZ4_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 2 (by decide), hZ4_off _ _ 2 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 1 (Or.inr (Or.inl rfl)) 0, hLB_e4, hZ4_off _ _ 1 (by decide), hZ4_off _ _ 1 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 0 + -c₂ * u 2) * (a 1 2 * u 0 + a 1 4 * u 1 + a 1 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
          · have h := hstep4 ![0, 0, u 0, 0, u 1, u 2] 0 2
              (by rw [hf_eq u 0 (Or.inl rfl) 1, hf_eq u 0 (Or.inl rfl) 0])
              (fun r hr ↦ by
                have hr' : r = 0 ∨ r = 1 ∨ r = 3 := (show ∀ r' : Fin 4, r' ≠ 2 → r' = 0 ∨ r' = 1 ∨ r' = 3 by decide) r hr
                rcases hr' with rfl | rfl | rfl
                · rw [hZ4_off _ _ 0 (by decide), hZ4_off _ _ 0 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_off _ _ 1 (by decide), hZ4_off _ _ 1 (by decide)]; simp [starCPolyC, update]
                · rw [hZ4_ctr _ _ (by decide), hZ4_ctr _ _ (by decide)])
            rw [hf_eq u 0 (Or.inl rfl) 0, hLB_e4, hZ4_off _ _ 2 (by decide), hZ4_off _ _ 2 (by decide)] at h
            simp [-mul_eq_zero, -div_eq_zero_iff, starCPolyC, update] at h
            have hmul : ((c₁ + c₂) * u 0 + -c₂ * u 1) * (a 2 2 * u 0 + a 2 4 * u 1 + a 2 5 * u 2) / s = 0 := by
              field_simp [hs] at h ⊢; linear_combination h
            exact (div_eq_zero_iff.mp hmul).resolve_right hs
      intro r
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
        (show ∀ r' : Fin 4, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by decide) r
      rcases hr with rfl | rfl | rfl | rfl
      · exact h012.1
      · exact h012.2.1
      · exact h012.2.2
      · refine ⟨?_, ?_, ?_⟩
        · have h := hsum_q 2; rw [Fin.sum_univ_four] at h; linear_combination h - h012.1.1 - h012.2.1.1 - h012.2.2.1
        · have h := hsum_q 4; rw [Fin.sum_univ_four] at h; linear_combination h - h012.1.2.1 - h012.2.1.2.1 - h012.2.2.2.1
        · have h := hsum_q 5; rw [Fin.sum_univ_four] at h; linear_combination h - h012.1.2.2 - h012.2.1.2.2 - h012.2.2.2.2
    -- Combine `hkill_012`, `hkill_245`, and `hsum_k` to kill ALL `a r k = 0`, contradicting `ha_nz`!
    obtain ⟨q, k, hqk⟩ := ha_nz
    have hk3 : a q 3 = 0 := by
      have h := hsum_k q; rw [Fin.sum_univ_six] at h
      linear_combination h - (hkill_012 q).1 - (hkill_012 q).2.1 - (hkill_012 q).2.2 - (hkill_245 q).2.1 - (hkill_245 q).2.2
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
      (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hqk (hkill_012 q).1
    · exact hqk (hkill_012 q).2.1
    · exact hqk (hkill_012 q).2.2
    · exact hqk hk3
    · exact hqk (hkill_245 q).2.1
    · exact hqk (hkill_245 q).2.2

/-! ### 7. Master Inductive Step & Unconditional Closure of `topB Q ≠ 0` (`false_of_topB_ne_zero`) -/

private theorem missCoord_ins_true_wt3_kw (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
    missCoord (Fin.insertNth i true v) = i.succAbove (lagW3Idx v) := by
  revert i v hv; decide

private theorem lower4_top_kw (σ : InitialData 4 K) (j : Fin 5) : lower4 σ j top4V = 0 := by
  have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide
  simp [lower4, ext0, hw4]

private theorem layB_lower4_kw (x₀ x₁ x₂ x₃ : K) (l : Fin 5) :
    lower4 (layB x₀ x₁ x₂ x₃) l = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv; rw [lower4_top_kw, topProfile_top4V]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ l hv]; simp

private theorem layB_upLimB_zero_kw (x₀ x₁ x₂ x₃ : K) (i : Fin 5) :
    upLimB (layB x₀ x₁ x₂ x₃) (fun _ ↦ 0) i = topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0 := by
  funext v
  unfold upLimB layB w3PerturbInit topProfile
  have hweq := wt_ins_true_kw i v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h]
  · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]

private theorem poleUpSer_layB_le2_kw (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K)
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η) (offQA Q (layB x₀ x₁ x₂ x₃) η)
        (offQB Q (layB x₀ x₁ x₂ x₃) η) i v =
      PowerSeries.C (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0 v) +
        PowerSeries.C (upVel η i v) * PowerSeries.X := by
  have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by rw [wt_ins_true_kw]; omega
  unfold poleUpSer offPath upVel
  rw [dite_eq_left hlt, ite_eq_left hlt]
  congr 2
  have hlim := congrFun (layB_upLimB_zero_kw x₀ x₁ x₂ x₃ i) v
  unfold upLimB at hlim; rw [dite_eq_left hlt] at hlim; exact hlim

private theorem poleUpSer_w3_kw (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
    poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i v =
      -offQB Q b η (i.succAbove (lagW3Idx v)) *
        (offQA Q b η (i.succAbove (lagW3Idx v)))⁻¹ := by
  have h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by rw [wt_ins_true_kw, hv]
  unfold poleUpSer
  rw [dite_eq_right (by omega), ite_eq_left h4, missCoord_ins_true_wt3_kw i v hv]

private theorem poleUpSer_top4V_kw (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) :
    poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i top4V = 0 := by
  have h5 : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
    rw [wt_ins_true_kw, wt_top4V_kw]
  unfold poleUpSer; rw [dite_eq_right (by omega), ite_eq_right (by omega)]

private theorem upVec23_eq_vec23_kw (η : Vertex 5 → K) (ζ : Fin 5 → K) (i : Fin 5) :
    (fun v : Vertex 4 ↦ if Cube.weight v = 2 then upVel η i v
      else if Cube.weight v = 3 then ζ (i.succAbove (lagW3Idx v)) else 0) =
    vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q)) := by
  funext v; unfold vec23 faceW2
  by_cases h2 : Cube.weight v = 2
  · rw [ite_eq_left h2, ite_eq_left h2, w2Vert4_w2Idx4_kw v h2]
    unfold upVel
    have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by rw [wt_ins_true_kw, h2]; omega
    rw [ite_eq_left hlt]
  · rw [ite_eq_right h2, ite_eq_right h2]

private theorem offSB_w3Perturb_eq_kw [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hB_Wlow : BVanishWlow23 Q)
    (x₀ x₁ x₂ u : K) {η : Vertex 5 → K} (hη : ∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0)
    (m : Fin 5) :
    offSB Q (layB x₀ x₁ x₂ u) η m =
      PowerSeries.C (topBForm (eval ![x₀, x₁, x₂] (topBC1Poly Q))
        (eval ![x₀, x₁, x₂] (topBC2Poly Q)) (fun q ↦ η (miss2Vert m (m.succAbove q)))) *
        PowerSeries.X ^ 2 := by
  set c₁ := eval ![x₀, x₁, x₂] (topBC1Poly Q)
  set c₂ := eval ![x₀, x₁, x₂] (topBC2Poly Q)
  set yη : Fin 4 → K := fun q ↦ η (miss2Vert m (m.succAbove q))
  let pPoly : Polynomial K :=
    eval₂ Polynomial.C (fun v : Vertex 4 ↦
      Polynomial.C (lower4 (layB x₀ x₁ x₂ u) m v) +
        Polynomial.C (lowEta η m v) * Polynomial.X) (killVarBT top4V Q)
  have hp_lift : offSB Q (layB x₀ x₁ x₂ u) η m = (pPoly : PowerSeries K) := by
    unfold offSB linSer pPoly
    have hcoe : ∀ P : MvPolynomial (Vertex 4) K,
        ((eval₂ Polynomial.C (fun v : Vertex 4 ↦
          Polynomial.C (lower4 (layB x₀ x₁ x₂ u) m v) +
            Polynomial.C (lowEta η m v) * Polynomial.X) P : Polynomial K) : PowerSeries K) =
        eval₂ PowerSeries.C (fun v : Vertex 4 ↦
          PowerSeries.C (lower4 (layB x₀ x₁ x₂ u) m v) +
            PowerSeries.C (lowEta η m v) * PowerSeries.X) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, Polynomial.coe_add, hp, hq]
      | mul_X p v ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.coe_mul, Polynomial.coe_add,
          Polynomial.coe_C, Polynomial.coe_X, ih]
    exact (hcoe (killVarBT top4V Q)).symm
  have hp_eval (t : K) : pPoly.eval t = topBForm c₁ c₂ yη * t ^ 2 := by
    have hev : pPoly.eval t = eval (fun v ↦ lower4 (layB x₀ x₁ x₂ u) m v + lowEta η m v * t)
        (killVarBT top4V Q) := by
      dsimp only [pPoly]
      induction (killVarBT top4V Q) using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
      | mul_X p v ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, ih]
    rw [hev]
    have hprof : (fun v ↦ lower4 (layB x₀ x₁ x₂ u) m v + lowEta η m v * t) =
        topProfile x₀ x₁ x₂ (fun q ↦ u + t * yη q) 0 := by
      funext v; rw [layB_lower4_kw]; unfold lowEta
      by_cases h3 : Cube.weight v = 3
      · have hne_top : v ≠ top4V := fun h ↦ by rw [h, wt_top4V_kw] at h3; omega
        rw [ite_eq_right hne_top]
        have hv : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx_kw v h3).symm
        rw [hv, ins_false_lagW3_eq_miss2Vert_kw]
        simp only [topProfile, wt_lagW3_kw, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega,
          show ¬ (3 = 2) by omega, ↓reduceIte, lagW3Idx_lagW3_kw, yη]
        ring
      · by_cases htop : v = top4V
        · subst htop; simp [topProfile, wt_top4V_kw]
        · rw [ite_eq_right htop]
          have hne3 : Cube.weight (Fin.insertNth m false v : Vertex 5) ≠ 3 := by rw [wt_ins_false_kw]; exact h3
          rw [hη _ hne3, zero_mul, add_zero]
          unfold topProfile; split_ifs <;> first | exact absurd ‹_› h3 | rfl
    rw [hprof, topB_eq_topBForm_of_B_vanish_Wlow23 hMA hB_Wlow, topBForm_translate, topBForm_smul]; ring
  have hp_eq : pPoly = Polynomial.C (topBForm c₁ c₂ yη) * Polynomial.X ^ 2 :=
    Polynomial.funext fun t ↦ by rw [hp_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hp_lift, hp_eq]; simp

private theorem coeff_poleLowerSer_w3Perturb_kw [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hB_Wlow : BVanishWlow23 Q)
    (x₀ x₁ x₂ u : K)
    (hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) ≠ 0)
    {η : Vertex 5 → K} (hη : ∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) (m : Fin 5) :
    PowerSeries.coeff 0 (-offQB Q (layB x₀ x₁ x₂ u) η m * (offQA Q (layB x₀ x₁ x₂ u) η m)⁻¹) = 0 ∧
    PowerSeries.coeff 1 (-offQB Q (layB x₀ x₁ x₂ u) η m * (offQA Q (layB x₀ x₁ x₂ u) η m)⁻¹) = 0 ∧
    PowerSeries.coeff 2 (-offQB Q (layB x₀ x₁ x₂ u) η m * (offQA Q (layB x₀ x₁ x₂ u) η m)⁻¹) =
      -(topBForm (eval ![x₀, x₁, x₂] (topBC1Poly Q)) (eval ![x₀, x₁, x₂] (topBC2Poly Q))
          (fun q ↦ η (miss2Vert m (m.succAbove q)))) /
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) := by
  set b := layB x₀ x₁ x₂ u
  set A_ser := offQA Q b η m
  set B_ser := offQB Q b η m
  set z_ser := -B_ser * A_ser⁻¹
  set s := eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q)
  set val := topBForm (eval ![x₀, x₁, x₂] (topBC1Poly Q)) (eval ![x₀, x₁, x₂] (topBC2Poly Q))
    (fun q ↦ η (miss2Vert m (m.succAbove q)))
  have hnotInd : ¬ offInd Q b m := by unfold offInd; rw [layB_lower4_kw]; exact hA_reg
  have hA0_c : PowerSeries.coeff 0 A_ser = s := by
    dsimp only [A_ser]; rw [coeff_zero_offQA, ite_eq_right hnotInd, layB_lower4_kw]
  have hA_ne : PowerSeries.constantCoeff A_ser ≠ 0 := by rwa [← PowerSeries.coeff_zero_eq_constantCoeff, hA0_c]
  have hmul : A_ser * z_ser = -B_ser := by
    dsimp only [z_ser]; rw [mul_left_comm, PowerSeries.mul_inv_cancel A_ser hA_ne, mul_one]
  have hB_eq : B_ser = PowerSeries.C val * PowerSeries.X ^ 2 := by
    dsimp only [B_ser]; unfold offQB; rw [ite_eq_right hnotInd]
    exact offSB_w3Perturb_eq_kw hMA hB_Wlow x₀ x₁ x₂ u hη m
  have hB0 : PowerSeries.coeff 0 B_ser = 0 := by rw [hB_eq, mul_comm, PowerSeries.coeff_X_pow_mul']; simp
  have hB1 : PowerSeries.coeff 1 B_ser = 0 := by rw [hB_eq, mul_comm, PowerSeries.coeff_X_pow_mul']; simp
  have hB2 : PowerSeries.coeff 2 B_ser = val := by rw [hB_eq, mul_comm, PowerSeries.coeff_X_pow_mul']; simp
  have hc0 : PowerSeries.coeff 0 (A_ser * z_ser) = 0 := by rw [hmul, map_neg, hB0, neg_zero]
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide, Finset.sum_singleton, hA0_c] at hc0
  have hz0 : PowerSeries.coeff 0 z_ser = 0 := (mul_eq_zero.mp hc0).resolve_left hA_reg
  have hc1 : PowerSeries.coeff 1 (A_ser * z_ser) = 0 := by rw [hmul, map_neg, hB1, neg_zero]
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide), hA0_c, hz0, mul_zero, add_zero] at hc1
  have hz1 : PowerSeries.coeff 1 z_ser = 0 := (mul_eq_zero.mp hc1).resolve_left hA_reg
  have hc2 : PowerSeries.coeff 2 (A_ser * z_ser) = -val := by rw [hmul, map_neg, hB2]
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide] at hc2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Nat.reduceEqDiff, and_self, or_self, not_false_eq_true, Finset.sum_singleton] at hc2
  rw [hA0_c, hz0, hz1, mul_zero, mul_zero, add_zero, add_zero] at hc2
  exact ⟨hz0, hz1, by rw [eq_div_iff hA_reg]; linear_combination hc2⟩

private theorem eval_topProfile_A_eq_allDegA_kw {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x₀ x₁ x₂ x₃ : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) =
      eval ![x₀, x₁, x₂, x₃] (allDegA Q) := by
  have h1 := (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1
  rwa [eval_topA] at h1

private theorem eval_A_U_eq_zero_of_cleared_kw [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hA1 : clearedA1 Q = 0) (x₁ x₂ u : K) :
    eval (topProfile x₁ x₂ u (fun _ ↦ 0) 0) (pderiv top4V Q) = 0 := by
  let p3 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hp3_eval (v : Fin 3 → K) : eval v p3 = eval ![v 0, v 1, v 2, 0] (allDegA Q) := by
    dsimp only [p3]; rw [eval_aeval_eq]; congr 2; funext i; fin_cases i <;> simp
  have hp3_zero : p3 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun m hm ↦ ?_
    rw [hp3_eval]
    have h0 := congrArg (eval ![0, m 0, m 1, m 2]) hA1
    have hmid : midTriple (![0, m 0, m 1, m 2] : Fin 4 → K) = m := by funext i; fin_cases i <;> rfl
    have hα_m : eval (midTriple (![0, m 0, m 1, m 2] : Fin 4 → K)) (allDegAlpha Q) ≠ 0 := by rwa [hmid]
    rw [eval_clearedA1 Q _ hα_m, map_zero] at h0
    have hA_sh := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα_m)
    have hsh : shift4Val Q ![0, m 0, m 1, m 2] = ![m 0, m 1, m 2, 0] := by
      funext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · simp [shift4Val, x4Val, hβ]
    rwa [hsh] at hA_sh
  rw [eval_topProfile_A_eq_allDegA_kw hMA]
  have hev := congrArg (eval ![x₁, x₂, u]) hp3_zero
  rwa [hp3_eval, map_zero] at hev

set_option maxHeartbeats 3200000 in
/-- Structural facts about `PB := restrictW23 (shiftPolyBT U B)` from `B_vanish_Wlow`:
1. `wPart 0 PB = 0` and `wPart 1 PB = 0`;
2. `wPart 2 PB` is pure `e` (`∀ d ∈ support, ∀ v ∈ d.support, Cube.weight v = 2`);
3. `wPart 3 PB` satisfies the two sum identities `∑_q a_{q, k} = 0` and `∑_k a_{q, k} = 0`;
4. `eval (vec23 0 y) (wPart 4 PB) = topBForm d₁ d₂ y`. -/
private theorem wPart_PB_structure [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hB_Wlow : BVanishWlow23 Q)
    (x₁ x₂ u : K) :
    let U := topProfile x₁ x₂ u (fun _ ↦ 0) 0
    let PB := restrictW23 (shiftPolyBT U (killVarBT top4V Q))
    wPart 0 PB = 0 ∧ wPart 1 PB = 0 ∧
    (∀ d ∈ (wPart 2 PB).support, ∀ v ∈ d.support, Cube.weight v = 2) ∧
    (∀ k : Fin 6, ∑ q : Fin 4, (wPart 3 PB).coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1) = 0) ∧
    (∀ q : Fin 4, ∑ k : Fin 6, (wPart 3 PB).coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1) = 0) ∧
    (∀ y : Fin 4 → K, eval (vec23 0 y) (wPart 4 PB) =
      topBForm (eval ![x₁, x₂, u] (topBC1Poly Q)) (eval ![x₁, x₂, u] (topBC2Poly Q)) y) := by
  intro U PB
  set B := killVarBT top4V Q
  have hB_ma : IsMultiAffine B := fun v ↦ (degreeOf_killVarBT_le top4V v Q).trans (hMA v)
  have hPB_ma : IsMultiAffine PB := fun v ↦
    (degreeOf_restrictW23_le _ v).trans ((degreeOf_shiftPolyBT_le U B v).trans (hB_ma v))
  have hdeg_sum_eq (s : Vertex 4 →₀ ℕ) (hs : ∀ v ∈ s.support, Cube.weight v = 2 ∨ Cube.weight v = 3) :
      s.sum (fun _ n ↦ n) = w2Deg s + w3Deg s := by
    unfold w2Deg w3Deg
    rw [Finsupp.sum]
    have hsplit : s.support = (s.support.filter (fun v ↦ Cube.weight v = 2)) ∪ (s.support.filter (fun v ↦ Cube.weight v = 3)) := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hv ↦ (hs v hv).imp (fun h ↦ ⟨hv, h⟩) (fun h ↦ ⟨hv, h⟩), fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (s.support.filter (fun v ↦ Cube.weight v = 2)) (s.support.filter (fun v ↦ Cube.weight v = 3)) :=
      Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩)
        (fun v hv hnot ↦ Finsupp.notMem_support_iff.mp fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hv).2⟩))
    · exact Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩)
        (fun v hv hnot ↦ Finsupp.notMem_support_iff.mp fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hv).2⟩))
  have hcoeff_PB_eq0_of_tot_lt2 (s : Vertex 4 →₀ ℕ) (hs : s.sum (fun _ n ↦ n) < 2) : PB.coeff s = 0 := by
    rw [coeff_restrictW23]
    split_ifs with h23
    · exact hB_Wlow.coeff_of_tot_lt_two x₁ x₂ u 0 s hs h23
    · rfl
  -- (1) `wPart 0 PB = 0` and `wPart 1 PB = 0`!
  have hw0 : wPart 0 PB = 0 := by
    ext s; rw [coeff_wPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hs
    · by_contra hne
      have hsp := support_restrictW23_only_w23 _ (mem_support_iff.mpr hne)
      have htot := hdeg_sum_eq s hsp; unfold wDeg23 at hs
      exact hne (hcoeff_PB_eq0_of_tot_lt2 s (by omega))
    · rfl
  have hw1 : wPart 1 PB = 0 := by
    ext s; rw [coeff_wPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hs
    · by_contra hne
      have hsp := support_restrictW23_only_w23 _ (mem_support_iff.mpr hne)
      have htot := hdeg_sum_eq s hsp; unfold wDeg23 at hs
      exact hne (hcoeff_PB_eq0_of_tot_lt2 s (by omega))
    · rfl
  -- (2) `wPart 2 PB` is pure `e`!
  have hw2_e : ∀ d ∈ (wPart 2 PB).support, ∀ v ∈ d.support, Cube.weight v = 2 := by
    intro d hd v hv
    have hne : (wPart 2 PB).coeff d ≠ 0 := mem_support_iff.mp hd
    rw [coeff_wPart] at hne
    split_ifs at hne with h2
    · have hsp := support_restrictW23_only_w23 _ (mem_support_iff.mpr hne)
      rcases hsp v hv with hv2 | hv3
      · exact hv2
      · exfalso
        have hge1 : 1 ≤ w3Deg d := by
          have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          calc 1 ≤ d v := hpos
            _ ≤ w3Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩)
        have htot := hdeg_sum_eq d hsp; unfold wDeg23 at h2
        exact hne (hcoeff_PB_eq0_of_tot_lt2 d (by omega))
    · exact absurd rfl hne
  -- Helper: `pderiv v (shiftPolyBT U B) = shiftPolyBT U (pderiv v B)` and `eval (topProfile x₁ x₂ u' (fun _ ↦ x₃) 0) (pderiv v B) = 0`!
  have hpderiv_B_zero (v : Vertex 4) (hv : Cube.weight v = 2 ∨ Cube.weight v = 3)
      (u' x₃ : K) :
      eval (topProfile x₁ x₂ u' (fun _ ↦ x₃) 0) (pderiv v B) = 0 :=
    hB_Wlow.2 x₁ x₂ u' x₃ v hv
  -- Helper: `eval x (shiftPolyBT U P) = eval (fun v ↦ x v + U v) P`!
  have hsh_ev (x : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
      eval x (shiftPolyBT U P) = eval (fun v ↦ x v + U v) P := by
    unfold shiftPolyBT
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]
  -- Helper: `pderiv v (shiftPolyBT U B) = shiftPolyBT U (pderiv v B)`!
  have hsh_pderiv (v : Vertex 4) : pderiv v (shiftPolyBT U B) = shiftPolyBT U (pderiv v B) := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := eval_update_linear_kw ((degreeOf_shiftPolyBT_le U B v).trans (hB_ma v)) x 1
    have h1' := eval_update_linear_kw (hB_ma v) (fun w ↦ x w + U w) (1 + U v)
    have h0' := eval_update_linear_kw (hB_ma v) (fun w ↦ x w + U w) (0 + U v)
    have hu (t : K) : (fun w ↦ update x v t w + U w) = update (fun w ↦ x w + U w) v (t + U v) := by
      funext w; by_cases hw : w = v
      · subst hw; simp [update_self]
      · simp [update_of_ne hw]
    rw [hsh_ev, hsh_ev, hu 1, hu 0] at h1; rw [hsh_ev]
    linear_combination (h1' - h0') - h1
  -- (3a) `∀ k : Fin 6, ∑ q : Fin 4, coeff (e_k + y_q) (wPart 3 PB) = 0`!
  have hsum_q : ∀ k : Fin 6, ∑ q : Fin 4, (wPart 3 PB).coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1) = 0 := by
    intro k
    let p : Polynomial K := eval₂ Polynomial.C (fun v ↦ if Cube.weight v = 3 then Polynomial.X else 0) (pderiv (w2Vert4 k) PB)
    have hp0 : p = 0 := Polynomial.funext fun t ↦ by
      have hev : p.eval t = eval (vec23 0 (fun _ ↦ t)) (pderiv (w2Vert4 k) PB) := by
        dsimp only [p]
        induction (pderiv (w2Vert4 k) PB) using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
        | mul_X a v ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
          congr 1; unfold vec23
          by_cases h2 : Cube.weight v = 2
          · simp [h2, show Cube.weight v ≠ 3 by omega]
          · by_cases h3 : Cube.weight v = 3 <;> simp [h2, h3]
      rw [hev, Polynomial.eval_zero]
      -- `eval (vec23 0 (fun _ ↦ t)) (pderiv (w2Vert4 k) PB) = eval (topProfile x₁ x₂ u (fun _ ↦ t) 0) (pderiv (w2Vert4 k) B) = 0`!
      have hres_pd : pderiv (w2Vert4 k) PB = restrictW23 (pderiv (w2Vert4 k) (shiftPolyBT U B)) := by
        ext s; rw [coeff_pderiv, coeff_restrictW23, coeff_restrictW23, coeff_pderiv]
        by_cases hs : ∀ v ∈ s.support, Cube.weight v = 2 ∨ Cube.weight v = 3
        · have hs' : ∀ v ∈ (s + Finsupp.single (w2Vert4 k) 1).support, Cube.weight v = 2 ∨ Cube.weight v = 3 := by
            intro v hv; by_cases hvk : v = w2Vert4 k
            · subst hvk; exact Or.inl (wt_w2Vert4_kw k)
            · exact hs v (Finsupp.mem_support_iff.mpr (by
                have h := Finsupp.mem_support_iff.mp hv
                rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hvk, add_zero] at h))
          rw [ite_eq_left hs', ite_eq_left hs]
        · rw [ite_eq_right hs]
          have hs' : ¬ ∀ v ∈ (s + Finsupp.single (w2Vert4 k) 1).support, Cube.weight v = 2 ∨ Cube.weight v = 3 := by
            intro hall; apply hs; intro v hv
            exact hall v (Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hv; simp [Finsupp.add_apply]; omega))
          rw [ite_eq_right hs', zero_mul]
      rw [hres_pd, eval_restrictW23, hsh_pderiv, hsh_ev]
      have hprof : (fun v ↦ (if Cube.weight v = 2 ∨ Cube.weight v = 3 then vec23 0 (fun _ ↦ t) v else 0) + U v) =
          topProfile x₁ x₂ u (fun _ ↦ t) 0 := by
        funext v; have hle := Cube.CountingCompletion.weight_le v
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
        rcases hcases with h | h | h | h | h <;> simp [U, vec23, topProfile, h]
      rw [hprof]; exact hpderiv_B_zero (w2Vert4 k) (Or.inl (wt_w2Vert4_kw k)) u t
    have hc1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) hp0
    rw [Polynomial.coeff_zero] at hc1
    -- Compute `p.coeff 1 = ∑ q, (wPart 3 PB).coeff (single (w2Vert4 k) 1 + single (lagW3 q) 1)`!
    have hp_c1 : p.coeff 1 = ∑ q : Fin 4, (wPart 3 PB).coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1) := by
      dsimp only [p]
      rw [(pderiv (w2Vert4 k) PB).as_sum, eval₂_sum, Polynomial.finsetSum_coeff]
      have hterm (d : Vertex 4 →₀ ℕ) (hd : d ∈ (pderiv (w2Vert4 k) PB).support) :
          (eval₂ Polynomial.C (fun v ↦ if Cube.weight v = 3 then Polynomial.X else 0) (monomial d ((pderiv (w2Vert4 k) PB).coeff d))).coeff 1 =
            if ∃ q : Fin 4, d = Finsupp.single (lagW3 q) 1 then (pderiv (w2Vert4 k) PB).coeff d else 0 := by
        rw [eval₂_monomial, Polynomial.coeff_C_mul, Finsupp.prod]
        by_cases h3all : ∀ v ∈ d.support, Cube.weight v = 3
        · have hprod_X : (∏ v ∈ d.support, (if Cube.weight v = 3 then (Polynomial.X : Polynomial K) else 0) ^ d v) =
              Polynomial.X ^ (∑ v ∈ d.support, d v) := by
            rw [← Finset.prod_pow_eq_pow_sum]; refine Finset.prod_congr rfl fun v hv ↦ by rw [ite_eq_left (h3all v hv)]
          rw [hprod_X, Polynomial.coeff_X_pow]
          by_cases hsum1 : ∑ v ∈ d.support, d v = 1
          · have hex : ∃ q : Fin 4, d = Finsupp.single (lagW3 q) 1 := by
              have hcard : d.support.card = 1 := by
                have hge : d.support.card ≤ ∑ v ∈ d.support, d v :=
                  (Finset.card_eq_sum_ones _).symm ▸ Finset.sum_le_sum fun v hv ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
                have hne : d.support.Nonempty := by
                  by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he] at hsum1; simp at hsum1
                have hpos := Finset.card_pos.mpr hne; omega
              obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
              have hvm : v ∈ d.support := by rw [hv]; simp
              have hdv1 : d v = 1 := by rw [hv, Finset.sum_singleton] at hsum1; exact hsum1
              refine ⟨lagW3Idx v, ?_⟩; rw [lagW3_lagW3Idx_kw v (h3all v hvm)]
              ext w; by_cases hwv : w = v
              · subst hwv; rw [Finsupp.single_eq_same, hdv1]
              · rw [Finsupp.single_eq_of_ne hwv]
                by_contra hdw; have : w ∈ ({v} : Finset (Vertex 4)) := hv ▸ Finsupp.mem_support_iff.mpr hdw
                exact hwv (Finset.mem_singleton.mp this)
            rw [if_pos hsum1.symm, if_pos hex, mul_one]
          · have hnot : ¬ ∃ q : Fin 4, d = Finsupp.single (lagW3 q) 1 := by
              rintro ⟨q, rfl⟩; apply hsum1; simp
            rw [if_neg (Ne.symm hsum1), if_neg hnot, mul_zero]
        · push Not at h3all; obtain ⟨v0, hv0m, hv0w⟩ := h3all
          have hz : (∏ v ∈ d.support, (if Cube.weight v = 3 then (Polynomial.X : Polynomial K) else 0) ^ d v) = 0 :=
            Finset.prod_eq_zero hv0m (by rw [ite_eq_right hv0w, zero_pow (Finsupp.mem_support_iff.mp hv0m)])
          have hnot : ¬ ∃ q : Fin 4, d = Finsupp.single (lagW3 q) 1 := by
            rintro ⟨q, rfl⟩; simp at hv0m; rw [hv0m, wt_lagW3_kw] at hv0w; exact hv0w rfl
          rw [hz, Polynomial.coeff_zero, mul_zero, if_neg hnot]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      let phi : Fin 4 → (Vertex 4 →₀ ℕ) := fun q ↦ Finsupp.single (lagW3 q) 1
      have hphi_inj : Function.Injective phi := fun q₁ q₂ h ↦ by
        have h1 := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (lagW3 q₁)) h
        dsimp only [phi] at h1; rw [Finsupp.single_eq_same] at h1
        by_contra hne
        have hne' : lagW3 q₂ ≠ lagW3 q₁ := fun heq ↦ hne ((show q₂ = q₁ by have := congrArg lagW3Idx heq; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this).symm)
        rw [Finsupp.single_eq_of_ne hne'.symm] at h1; exact one_ne_zero h1
      have hsub : (pderiv (w2Vert4 k) PB).support.filter (fun d ↦ ∃ q : Fin 4, d = phi q) ⊆ Finset.univ.image phi := by
        intro d hd; obtain ⟨_, q, rfl⟩ := Finset.mem_filter.mp hd; exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
      rw [Finset.sum_subset hsub (fun d hd_im hnot ↦ by
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hd_im
        by_contra hc0; exact hnot (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc0, q, rfl⟩)),
        Finset.sum_image (fun _ _ _ _ h ↦ hphi_inj h)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [phi]; rw [coeff_pderiv, coeff_wPart]
      have hne23 : lagW3 q ≠ w2Vert4 k := fun h ↦ by have := congrArg Cube.weight h; rw [wt_lagW3_kw, wt_w2Vert4_kw] at this; omega
      have hdeg3 : wDeg23 (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1) = 3 := by
        unfold wDeg23 w2Deg w3Deg
        rw [Finset.sum_eq_single (w2Vert4 k), Finset.sum_eq_single (lagW3 q)]
        · simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne23, Finsupp.single_eq_of_ne hne23.symm]
        · intro w hw hne; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero, Finsupp.single_eq_of_ne]
          intro h; have := (Finset.mem_filter.mp hw).2; rw [h, wt_w2Vert4_kw] at this; omega
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (lagW3 q), wt_lagW3_kw q⟩) h
        · intro w hw hne; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add, Finsupp.single_eq_of_ne]
          intro h; have := (Finset.mem_filter.mp hw).2; rw [h, wt_lagW3_kw] at this; omega
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (w2Vert4 k), wt_w2Vert4_kw k⟩) h
      rw [if_pos hdeg3, add_comm (Finsupp.single (lagW3 q) 1), Finsupp.single_eq_of_ne hne23.symm]; simp
    exact hp_c1.symm.trans hc1
  -- (3b) `∀ q : Fin 4, ∑ k : Fin 6, coeff (e_k + y_q) (wPart 3 PB) = 0`!
  have hsum_k : ∀ q : Fin 4, ∑ k : Fin 6, (wPart 3 PB).coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1) = 0 := by
    intro q
    let p : Polynomial K := eval₂ Polynomial.C (fun v ↦ if Cube.weight v = 2 then Polynomial.X else 0) (pderiv (lagW3 q) PB)
    have hp0 : p = 0 := Polynomial.funext fun t ↦ by
      have hev : p.eval t = eval (vec23 (fun _ ↦ t) 0) (pderiv (lagW3 q) PB) := by
        dsimp only [p]
        induction (pderiv (lagW3 q) PB) using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
        | mul_X a v ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
          congr 1; unfold vec23
          by_cases h2 : Cube.weight v = 2
          · simp [h2]
          · by_cases h3 : Cube.weight v = 3 <;> simp [h2, h3]
      rw [hev, Polynomial.eval_zero]
      have hres_pd : pderiv (lagW3 q) PB = restrictW23 (pderiv (lagW3 q) (shiftPolyBT U B)) := by
        ext s; rw [coeff_pderiv, coeff_restrictW23, coeff_restrictW23, coeff_pderiv]
        by_cases hs : ∀ v ∈ s.support, Cube.weight v = 2 ∨ Cube.weight v = 3
        · have hs' : ∀ v ∈ (s + Finsupp.single (lagW3 q) 1).support, Cube.weight v = 2 ∨ Cube.weight v = 3 := by
            intro v hv; by_cases hvq : v = lagW3 q
            · subst hvq; exact Or.inr (wt_lagW3_kw q)
            · exact hs v (Finsupp.mem_support_iff.mpr (by
                have h := Finsupp.mem_support_iff.mp hv
                rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hvq, add_zero] at h))
          rw [ite_eq_left hs', ite_eq_left hs]
        · rw [ite_eq_right hs]
          have hs' : ¬ ∀ v ∈ (s + Finsupp.single (lagW3 q) 1).support, Cube.weight v = 2 ∨ Cube.weight v = 3 := by
            intro hall; apply hs; intro v hv
            exact hall v (Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hv; simp [Finsupp.add_apply]; omega))
          rw [ite_eq_right hs', zero_mul]
      rw [hres_pd, eval_restrictW23, hsh_pderiv, hsh_ev]
      have hprof : (fun v ↦ (if Cube.weight v = 2 ∨ Cube.weight v = 3 then vec23 (fun _ ↦ t) 0 v else 0) + U v) =
          topProfile x₁ x₂ (u + t) (fun _ ↦ 0) 0 := by
        funext v; have hle := Cube.CountingCompletion.weight_le v
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
        rcases hcases with h | h | h | h | h <;> simp [U, vec23, topProfile, h]
        ring
      rw [hprof]; exact hpderiv_B_zero (lagW3 q) (Or.inr (wt_lagW3_kw q)) (u + t) 0
    have hc1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) hp0
    rw [Polynomial.coeff_zero] at hc1
    have hp_c1 : p.coeff 1 = ∑ k : Fin 6, (wPart 3 PB).coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1) := by
      dsimp only [p]
      rw [(pderiv (lagW3 q) PB).as_sum, eval₂_sum, Polynomial.finsetSum_coeff]
      have hterm (d : Vertex 4 →₀ ℕ) (hd : d ∈ (pderiv (lagW3 q) PB).support) :
          (eval₂ Polynomial.C (fun v ↦ if Cube.weight v = 2 then Polynomial.X else 0) (monomial d ((pderiv (lagW3 q) PB).coeff d))).coeff 1 =
            if ∃ k : Fin 6, d = Finsupp.single (w2Vert4 k) 1 then (pderiv (lagW3 q) PB).coeff d else 0 := by
        rw [eval₂_monomial, Polynomial.coeff_C_mul, Finsupp.prod]
        by_cases h2all : ∀ v ∈ d.support, Cube.weight v = 2
        · have hprod_X : (∏ v ∈ d.support, (if Cube.weight v = 2 then (Polynomial.X : Polynomial K) else 0) ^ d v) =
              Polynomial.X ^ (∑ v ∈ d.support, d v) := by
            rw [← Finset.prod_pow_eq_pow_sum]; refine Finset.prod_congr rfl fun v hv ↦ by rw [ite_eq_left (h2all v hv)]
          rw [hprod_X, Polynomial.coeff_X_pow]
          by_cases hsum1 : ∑ v ∈ d.support, d v = 1
          · have hex : ∃ k : Fin 6, d = Finsupp.single (w2Vert4 k) 1 := by
              have hcard : d.support.card = 1 := by
                have hge : d.support.card ≤ ∑ v ∈ d.support, d v :=
                  (Finset.card_eq_sum_ones _).symm ▸ Finset.sum_le_sum fun v hv ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
                have hne : d.support.Nonempty := by
                  by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he] at hsum1; simp at hsum1
                have hpos := Finset.card_pos.mpr hne; omega
              obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
              have hvm : v ∈ d.support := by rw [hv]; simp
              have hdv1 : d v = 1 := by rw [hv, Finset.sum_singleton] at hsum1; exact hsum1
              refine ⟨w2Idx4 v, ?_⟩; rw [w2Vert4_w2Idx4_kw v (h2all v hvm)]
              ext w; by_cases hwv : w = v
              · subst hwv; rw [Finsupp.single_eq_same, hdv1]
              · rw [Finsupp.single_eq_of_ne hwv]
                by_contra hdw; have : w ∈ ({v} : Finset (Vertex 4)) := hv ▸ Finsupp.mem_support_iff.mpr hdw
                exact hwv (Finset.mem_singleton.mp this)
            rw [if_pos hsum1.symm, if_pos hex, mul_one]
          · have hnot : ¬ ∃ k : Fin 6, d = Finsupp.single (w2Vert4 k) 1 := by
              rintro ⟨k, rfl⟩; apply hsum1; simp
            rw [if_neg (Ne.symm hsum1), if_neg hnot, mul_zero]
        · push Not at h2all; obtain ⟨v0, hv0m, hv0w⟩ := h2all
          have hz : (∏ v ∈ d.support, (if Cube.weight v = 2 then (Polynomial.X : Polynomial K) else 0) ^ d v) = 0 :=
            Finset.prod_eq_zero hv0m (by rw [ite_eq_right hv0w, zero_pow (Finsupp.mem_support_iff.mp hv0m)])
          have hnot : ¬ ∃ k : Fin 6, d = Finsupp.single (w2Vert4 k) 1 := by
            rintro ⟨k, rfl⟩; simp at hv0m; rw [hv0m, wt_w2Vert4_kw] at hv0w; exact hv0w rfl
          rw [hz, Polynomial.coeff_zero, mul_zero, if_neg hnot]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      let phi : Fin 6 → (Vertex 4 →₀ ℕ) := fun k ↦ Finsupp.single (w2Vert4 k) 1
      have hphi_inj : Function.Injective phi := fun k₁ k₂ h ↦ by
        have h1 := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (w2Vert4 k₁)) h
        dsimp only [phi] at h1; rw [Finsupp.single_eq_same] at h1
        by_contra hne
        have hne' : w2Vert4 k₂ ≠ w2Vert4 k₁ := fun heq ↦ hne ((show k₂ = k₁ by have := congrArg w2Idx4 heq; rwa [w2Idx4_w2Vert4_kw, w2Idx4_w2Vert4_kw] at this).symm)
        rw [Finsupp.single_eq_of_ne hne'.symm] at h1; exact one_ne_zero h1
      have hsub : (pderiv (lagW3 q) PB).support.filter (fun d ↦ ∃ k : Fin 6, d = phi k) ⊆ Finset.univ.image phi := by
        intro d hd; obtain ⟨_, k, rfl⟩ := Finset.mem_filter.mp hd; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
      rw [Finset.sum_subset hsub (fun d hd_im hnot ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd_im
        by_contra hc0; exact hnot (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc0, k, rfl⟩)),
        Finset.sum_image (fun _ _ _ _ h ↦ hphi_inj h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [phi]; rw [coeff_pderiv, coeff_wPart]
      have hne23 : w2Vert4 k ≠ lagW3 q := fun h ↦ by have := congrArg Cube.weight h; rw [wt_w2Vert4_kw, wt_lagW3_kw] at this; omega
      have hdeg3 : wDeg23 (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 q) 1) = 3 := by
        unfold wDeg23 w2Deg w3Deg
        rw [Finset.sum_eq_single (w2Vert4 k), Finset.sum_eq_single (lagW3 q)]
        · simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne23, Finsupp.single_eq_of_ne hne23.symm]
        · intro w hw hne; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero, Finsupp.single_eq_of_ne]
          intro h; have := (Finset.mem_filter.mp hw).2; rw [h, wt_w2Vert4_kw] at this; omega
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (lagW3 q), wt_lagW3_kw q⟩) h
        · intro w hw hne; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add, Finsupp.single_eq_of_ne]
          intro h; have := (Finset.mem_filter.mp hw).2; rw [h, wt_lagW3_kw] at this; omega
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (w2Vert4 k), wt_w2Vert4_kw k⟩) h
      rw [if_pos hdeg3, Finsupp.single_eq_of_ne hne23.symm]; simp
    exact hp_c1.symm.trans hc1
  -- (4) `eval (vec23 0 y) (wPart 4 PB) = topBForm d₁ d₂ y`!
  have hw4_top : ∀ y : Fin 4 → K, eval (vec23 0 y) (wPart 4 PB) =
      topBForm (eval ![x₁, x₂, u] (topBC1Poly Q)) (eval ![x₁, x₂, u] (topBC2Poly Q)) y := by
    intro y
    -- Consider `p(t) := eval (vec23 0 (fun q ↦ t * y q)) PB`: on one hand it equals `topBForm d₁ d₂ y * t^2`;
    -- on the other hand its `t^2` coeff is `eval (vec23 0 y) (wPart 4 PB)`!
    let p : Polynomial K := eval₂ Polynomial.C (fun v ↦ if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X else 0) PB
    have hp_eval (t : K) : p.eval t = topBForm (eval ![x₁, x₂, u] (topBC1Poly Q)) (eval ![x₁, x₂, u] (topBC2Poly Q)) y * t ^ 2 := by
      have hev : p.eval t = eval (vec23 0 (fun q ↦ t * y q)) PB := by
        dsimp only [p]; rw [eval_eval₂_poly_kw]
        congr 2; funext v; unfold vec23
        by_cases h2 : Cube.weight v = 2
        · simp [h2, show Cube.weight v ≠ 3 by omega]
        · rw [ite_eq_right h2]
          by_cases h3 : Cube.weight v = 3
          · rw [ite_eq_left h3, ite_eq_left h3]
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
          · simp [h3]
      rw [hev, eval_restrictW23, hsh_ev]
      have hprof : (fun v ↦ (if Cube.weight v = 2 ∨ Cube.weight v = 3 then vec23 0 (fun q ↦ t * y q) v else 0) + U v) =
          topProfile x₁ x₂ u (fun q ↦ t * y q) 0 := by
        funext v; have hle := Cube.CountingCompletion.weight_le v
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
        rcases hcases with h | h | h | h | h <;> simp [U, vec23, topProfile, h]
      rw [hprof, topB_eq_topBForm_of_B_vanish_Wlow23 hMA hB_Wlow, topBForm_smul]; ring
    have hp_eq : p = Polynomial.C (topBForm (eval ![x₁, x₂, u] (topBC1Poly Q)) (eval ![x₁, x₂, u] (topBC2Poly Q)) y) * Polynomial.X ^ 2 :=
      Polynomial.funext fun t ↦ by rw [hp_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hc2 := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp_eq
    simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc2
    rw [← hc2]; dsimp only [p]
    conv_lhs => unfold wPart; rw [map_sum]
    conv_rhs => rw [PB.as_sum, eval₂_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval₂_monomial, Polynomial.coeff_C_mul, Finsupp.prod]
    by_cases h3only : ∀ v ∈ d.support, Cube.weight v = 3
    · have hw2_0 : w2Deg d = 0 := by
        unfold w2Deg; refine Finset.sum_eq_zero fun v hv ↦ ?_
        by_contra hne; have := h3only v (Finsupp.mem_support_iff.mpr hne); have := (Finset.mem_filter.mp hv).2; omega
      have hsum3 : (∑ v ∈ d.support, d v) = w3Deg d := by
        unfold w3Deg
        exact Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3only v hv⟩)
          (fun v _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)
      have hprod_X : (∏ v ∈ d.support, (if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X else 0) ^ d v) =
          Polynomial.C (d.prod fun v n ↦ vec23 0 y v ^ n) * Polynomial.X ^ (w3Deg d) := by
        rw [← hsum3, Finsupp.prod, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        rw [ite_eq_left (h3only v hv), mul_pow, ← map_pow]; congr 2
        simp [vec23, h3only v hv, show Cube.weight v ≠ 2 by rw [h3only v hv]; omega]
      rw [hprod_X, Polynomial.coeff_C_mul_X_pow]
      by_cases hw3 : w3Deg d = 2
      · have hw4 : wDeg23 d = 4 := by unfold wDeg23; omega
        rw [if_pos hw4, if_pos hw3.symm, eval_monomial]
      · have hnw4 : wDeg23 d ≠ 4 := by unfold wDeg23; omega
        rw [if_neg hnw4, if_neg (Ne.symm hw3), map_zero, mul_zero]
    · push Not at h3only; obtain ⟨v0, hv0m, hv0w⟩ := h3only
      have hz_lhs : (∏ v ∈ d.support, (if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X else 0) ^ d v) = 0 :=
        Finset.prod_eq_zero hv0m (by rw [ite_eq_right hv0w, zero_pow (Finsupp.mem_support_iff.mp hv0m)])
      have hv0_2 : Cube.weight v0 = 2 := (support_restrictW23_only_w23 _ hd v0 hv0m).resolve_right hv0w
      have hz_rhs : eval (vec23 0 y) (monomial d (PB.coeff d)) = 0 := by
        rw [eval_monomial, Finsupp.prod]
        rw [Finset.prod_eq_zero hv0m (by simp [vec23, hv0_2, zero_pow (Finsupp.mem_support_iff.mp hv0m)]), mul_zero]
      rw [hz_lhs, Polynomial.coeff_zero, mul_zero]; split_ifs
      · exact hz_rhs
      · simp
  exact ⟨hw0, hw1, hw2_e, hsum_q, hsum_k, hw4_top⟩

set_option maxHeartbeats 3200000 in
/-- **Universal Master Inductive Step (`wPart_step_zero_or_prop_all`):**
Given `PB := restrictW23 (shiftPolyBT U B)` with minimum nonzero weighted part `k_B ∈ {2, 3, 4}`,
for ANY multiaffine `R` with `R.degreeOf top4V = 0` satisfying `hcrossR` and `∀ r < k, wPart r PR = 0`:
- if `k = k_B`: `∃ c₀ : K, wPart k_B PR = C c₀ * wPart k_B PB`;
- if `k ≠ k_B`: `wPart k PR = 0`! -/
private theorem wPart_step_zero_or_prop_all [CharZero K] {Q R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hB_Wlow : BVanishWlow23 Q)
    (hR_ma : IsMultiAffine R) (hR_top : R.degreeOf top4V = 0)
    {x₀ x₁ x₂ u : K}
    (hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) ≠ 0)
    (hc : eval ![x₀, x₁, x₂] (topBC1Poly Q) ≠ 0 ∨ eval ![x₀, x₁, x₂] (topBC2Poly Q) ≠ 0)
    (hd : eval ![x₁, x₂, u] (topBC1Poly Q) ≠ 0 ∨ eval ![x₁, x₂, u] (topBC2Poly Q) ≠ 0)
    {k_B : ℕ} (hkB_mem : k_B = 2 ∨ k_B = 3 ∨ k_B = 4)
    (hPB_lt : ∀ r < k_B, wPart r (restrictW23 (shiftPolyBT (topProfile x₁ x₂ u (fun _ ↦ 0) 0) (killVarBT top4V Q))) = 0)
    (hPB_ne : wPart k_B (restrictW23 (shiftPolyBT (topProfile x₁ x₂ u (fun _ ↦ 0) 0) (killVarBT top4V Q))) ≠ 0)
    (hcrossR : ∀ (η : Vertex 5 → K) (i j : Fin 5),
      eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) R =
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) R)
    {k : ℕ}
    (hlt : ∀ r < k, wPart r (restrictW23 (shiftPolyBT (topProfile x₁ x₂ u (fun _ ↦ 0) 0) R)) = 0) :
    let U := topProfile x₁ x₂ u (fun _ ↦ 0) 0
    if k = k_B then
      ∃ c₀ : K, wPart k_B (restrictW23 (shiftPolyBT U R)) =
        MvPolynomial.C c₀ * wPart k_B (restrictW23 (shiftPolyBT U (killVarBT top4V Q)))
    else
      wPart k (restrictW23 (shiftPolyBT U R)) = 0 := by
  intro U
  set c₁ := eval ![x₀, x₁, x₂] (topBC1Poly Q)
  set c₂ := eval ![x₀, x₁, x₂] (topBC2Poly Q)
  set d₁ := eval ![x₁, x₂, u] (topBC1Poly Q)
  set d₂ := eval ![x₁, x₂, u] (topBC2Poly Q)
  set s := eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q)
  set PB := restrictW23 (shiftPolyBT U (killVarBT top4V Q))
  set PR := restrictW23 (shiftPolyBT U R)
  set W_B := wPart k_B PB
  set W_R := wPart k PR
  have hB_ma : IsMultiAffine (killVarBT top4V Q) := fun v ↦ (degreeOf_killVarBT_le top4V v Q).trans (hMA v)
  have hWB_ma : IsMultiAffine W_B := fun v ↦
    (degreeOf_wPart_le k_B PB v).trans ((degreeOf_restrictW23_le _ v).trans ((degreeOf_shiftPolyBT_le U _ v).trans (hB_ma v)))
  have hWR_ma : IsMultiAffine W_R := fun v ↦
    (degreeOf_wPart_le k PR v).trans ((degreeOf_restrictW23_le _ v).trans ((degreeOf_shiftPolyBT_le U _ v).trans (hR_ma v)))
  have hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = k_B := by
    intro d hd
    have hne := mem_support_iff.mp hd; rw [coeff_wPart] at hne
    split_ifs at hne with hdeg
    · exact ⟨support_restrictW23_only_w23 _ (mem_support_iff.mpr hne), hdeg⟩
    · exact absurd rfl hne
  have hWR_supp : ∀ d ∈ W_R.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = k := by
    intro d hd
    have hne := mem_support_iff.mp hd; rw [coeff_wPart] at hne
    split_ifs at hne with hdeg
    · exact ⟨support_restrictW23_only_w23 _ (mem_support_iff.mpr hne), hdeg⟩
    · exact absurd rfl hne
  have hU3 : ∀ v : Vertex 4, Cube.weight v = 3 → U v = 0 := fun v hv ↦ by simp [U, topProfile, hv]
  have hUtop : U top4V = 0 := by simp [U, topProfile, wt_top4V_kw]
  -- Extract the exact `(k_B + k)`-th cross identity for EVERY pure weight-3 `η`!
  have hW_cross (η : Vertex 5 → K) (hη : ∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0)
      (i j : Fin 5) :
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
      eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
      eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R := by
    intro ζ
    let f (l : Fin 5) := poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
      (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) l
    have hf01 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 1) : f l v = PowerSeries.C (U v) := by
      dsimp only [f]; rw [poleUpSer_layB_le2_kw Q x₀ x₁ x₂ u η l v (by omega)]
      have hup0 : upVel η l v = 0 := by
        unfold upVel
        have hlt4 : Cube.weight (Fin.insertNth l true v : Vertex 5) < 4 := by rw [wt_ins_true_kw]; omega
        rw [ite_eq_left hlt4]; exact hη _ (by rw [wt_ins_true_kw]; omega)
      rw [hup0, map_zero, zero_mul, add_zero]
    have hf2 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2) :
        f l v = PowerSeries.C (U v) + PowerSeries.C (upVel η l v) * PowerSeries.X :=
      poleUpSer_layB_le2_kw Q x₀ x₁ x₂ u η l v (by omega)
    have hf3 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
        PowerSeries.coeff 0 (f l v) = 0 ∧ PowerSeries.coeff 1 (f l v) = 0 ∧
        PowerSeries.coeff 2 (f l v) = ζ (l.succAbove (lagW3Idx v)) := by
      dsimp only [f]; rw [poleUpSer_w3_kw Q _ η l v hv]
      exact coeff_poleLowerSer_w3Perturb_kw hMA hB_Wlow x₀ x₁ x₂ u hA_reg hη (l.succAbove (lagW3Idx v))
    have hftop (l : Fin 5) : f l top4V = 0 := poleUpSer_top4V_kw Q _ η l
    have hB_ex (l : Fin 5) := coeff_eval₂_wPart hU3 hUtop (F := killVarBT top4V Q)
      (hf01 l) (hf2 l) (fun v hv ↦ (hf3 l v hv).1) (fun v hv ↦ (hf3 l v hv).2.1)
      (fun v hv ↦ (hf3 l v hv).2.2) (hftop l) hPB_lt
    have hR_ex (l : Fin 5) := coeff_eval₂_wPart hU3 hUtop (F := R)
      (hf01 l) (hf2 l) (fun v hv ↦ (hf3 l v hv).1) (fun v hv ↦ (hf3 l v hv).2.1)
      (fun v hv ↦ (hf3 l v hv).2.2) (hftop l) hlt
    have hextract (l₁ l₂ : Fin 5) :
        PowerSeries.coeff (k_B + k) (eval₂ PowerSeries.C (f l₁) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (f l₂) R) =
          eval (vec23 (faceW2 η l₁) (fun q ↦ ζ (l₁.succAbove q))) W_B *
            eval (vec23 (faceW2 η l₂) (fun q ↦ ζ (l₂.succAbove q))) W_R := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k_B, k)]
      · rw [(hB_ex l₁).2, (hR_ex l₂).2, upVec23_eq_vec23_kw, upVec23_eq_vec23_kw]
      · rintro ⟨p, q⟩ hpq hne
        have hsum : p + q = k_B + k := Finset.mem_antidiagonal.mp hpq
        rcases lt_or_ge p k_B with hp | hp
        · rw [(hB_ex l₁).1 p hp, zero_mul]
        · have hq : q < k := by by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
          rw [(hR_ex l₂).1 q hq, mul_zero]
      · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)
    have hc' := congrArg (PowerSeries.coeff (k_B + k)) (hcrossR η i j)
    rwa [hextract i j, hextract j i] at hc'
  -- Step 1: Prove `W_R / W_B` is independent of `y` in ALL three cases `k_B ∈ {2, 3, 4}`!
  have hPB_str := wPart_PB_structure hMA hB_Wlow x₁ x₂ u
  have hratio : ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R = eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    rcases hkB_mem with rfl | rfl | rfl
    · exact ratio_indep_y_of_pure_e hc hA_reg hWB_ma hWR_ma hPB_str.2.2.1 hPB_ne hW_cross
    · by_cases hy : ∃ q : Fin 4, pderiv (lagW3 q) W_B ≠ 0
      · exact ratio_indep_y_of_k3_with_y hc hA_reg hWB_ma hWR_ma hWB_supp hy hPB_str.2.2.2.1 hPB_str.2.2.2.2.1 hW_cross
      · push Not at hy
        have hWB_e : ∀ d ∈ W_B.support, ∀ v ∈ d.support, Cube.weight v = 2 := by
          intro d hd v hv
          rcases (hWB_supp d hd).1 v hv with h2 | h3
          · exact h2
          · exfalso
            have hvq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx_kw v h3).symm
            have hdv1 : d v = 1 := by
              have hle := (monomial_le_degreeOf v hd).trans (hWB_ma v)
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
            have h0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (d - Finsupp.single v 1)) (hy (lagW3Idx v))
            rw [← hvq, coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
            have hadd : d - Finsupp.single v 1 + Finsupp.single v 1 = d := by
              ext w; by_cases hwv : w = v
              · subst hwv; simp [hdv1]
              · simp [Finsupp.single_eq_of_ne hwv]
            have hdv0 : (d - Finsupp.single v 1 : Vertex 4 →₀ ℕ) v = 0 := by simp [hdv1]
            rw [hadd, hdv0] at h0; simp at h0
            exact (mem_support_iff.mp hd) h0
        exact ratio_indep_y_of_pure_e hc hA_reg hWB_ma hWR_ma hWB_e hPB_ne hW_cross
    · exact ratio_indep_y_of_k4 hc hd hA_reg hWB_ma hWR_ma hWB_supp hPB_str.2.2.2.2.2 hW_cross
  -- Step 2: Finish via `wPart_eq_C_mul_of_ratio_indep_y`!
  have hres := wPart_eq_C_mul_of_ratio_indep_y hc hA_reg hPB_ne hWB_supp hWR_supp hW_cross hratio
  split_ifs with hk
  · obtain ⟨c₀, hc₀⟩ := hres.2 hk; exact ⟨c₀, by subst hk; exact hc₀⟩
  · exact hres.1 hk

set_option maxHeartbeats 3200000 in
/-- Close the nonzero top-profile branch using only the restricted first jets. -/
theorem false_of_topB_ne_zero_core23 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hα : allDegAlpha Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hA1 : clearedA1 Q = 0)
    (hB_Wlow : BVanishWlow23 Q)
    (htopB : ∃ x₀ x₁ x₂ : K, ∃ y : Fin 4 → K,
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) ≠ 0) : False := by
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  have hF_ne : topBC1Poly Q ≠ 0 ∨ topBC2Poly Q ≠ 0 := by
    obtain ⟨x₀, x₁, x₂, y, hy⟩ := htopB
    rw [topB_eq_topBForm_of_B_vanish_Wlow23 hMA hB_Wlow] at hy
    by_contra hboth; push Not at hboth
    simp only [hboth.1, hboth.2, map_zero] at hy; simp [topBForm] at hy
  let F : MvPolynomial (Fin 3) K := if topBC1Poly Q ≠ 0 then topBC1Poly Q else topBC2Poly Q
  have hF_nz : F ≠ 0 := by
    dsimp only [F]
    split_ifs with h1
    · exact h1
    · exact hF_ne.resolve_left h1
  have hF_imp (a b c : K) (h : eval ![a, b, c] F ≠ 0) :
      eval ![a, b, c] (topBC1Poly Q) ≠ 0 ∨ eval ![a, b, c] (topBC2Poly Q) ≠ 0 := by
    dsimp only [F] at h
    split_ifs at h with h1
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨uF, huF⟩ := CubeType.exists_eval_ne_zero_iff.mpr hF_nz
  let g_nz : MvPolynomial (Fin 3) K :=
    eval₂ MvPolynomial.C (![MvPolynomial.C (uF 0), X 0, X 1] : Fin 3 → MvPolynomial (Fin 3) K) F
  have hg_eval (x₁ x₂ u : K) : eval ![x₁, x₂, u] g_nz = eval ![uF 0, x₁, x₂] F := by
    dsimp only [g_nz]; rw [eval_eval₂_C_kw]
    congr 2; funext i; fin_cases i <;> simp
  have hg_nz : g_nz ≠ 0 := by
    intro h0; have hev := congrArg (eval ![uF 1, uF 2, 0]) h0
    rw [hg_eval, map_zero] at hev
    have hu_eq : (![uF 0, uF 1, uF 2] : Fin 3 → K) = uF := by funext i; fin_cases i <;> rfl
    rw [hu_eq] at hev; exact huF hev
  -- For EVERY `(x₁, x₂, u)` where `(F * g_nz * allDegAlpha Q)(x₁, x₂, u) ≠ 0`, prove `∀ x₃, eval ![x₁, x₂, u, x₃] (allDegA Q) = 0`!
  have hA_zero_open (x₁ x₂ u : K) (hopen : eval ![x₁, x₂, u] (F * g_nz * allDegAlpha Q) ≠ 0) :
      ∀ x₃ : K, eval ![x₁, x₂, u, x₃] (allDegA Q) = 0 := by
    simp only [map_mul] at hopen
    have hF_12u : eval ![x₁, x₂, u] F ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hopen)
    have hg_12 : eval ![uF 0, x₁, x₂] F ≠ 0 := by rw [← hg_eval x₁ x₂ u]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hopen)
    have hα_12u : eval ![x₁, x₂, u] (allDegAlpha Q) ≠ 0 := right_ne_zero_of_mul hopen
    let pF0 : Polynomial K := eval₂ Polynomial.C (![Polynomial.X, Polynomial.C x₁, Polynomial.C x₂]) F
    have hpF0_eval (t : K) : pF0.eval t = eval ![t, x₁, x₂] F := by
      dsimp only [pF0]; rw [eval_eval₂_poly_kw]
      congr 2; funext i; fin_cases i <;> simp
    have hpF0_ne : pF0 ≠ 0 := fun h0 ↦ hg_12 (by rw [← hpF0_eval, h0, Polynomial.eval_zero])
    set x₀_bad : K := -eval ![x₁, x₂, u] (allDegGamma Q) / eval ![x₁, x₂, u] (allDegAlpha Q)
    obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (pF0.roots.toFinset ∪ {x₀_bad})
    simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hpF0_ne,
      Finset.mem_singleton, not_or] at hx₀
    have hF_012 : eval ![x₀, x₁, x₂] F ≠ 0 := by
      rw [← hpF0_eval]; intro h0; exact hx₀.1 (by rw [Polynomial.IsRoot.def]; exact h0)
    have hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) ≠ 0 := by
      rw [eval_topProfile_A_eq_allDegA_kw hMA]
      have hsucc : ((![x₀, x₁, x₂, u] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, u] := by funext i; fin_cases i <;> rfl
      unfold allDegA; simp only [map_add, map_mul, eval_rename, eval_X, hsucc, Matrix.cons_val_zero]
      intro h0; apply hx₀.2; dsimp only [x₀_bad]; rw [eq_div_iff hα_12u]; linear_combination h0
    have hreg_l : ∀ l : Fin 5, eval (lower4 (layB x₀ x₁ x₂ u) l) (pderiv top4V Q) ≠ 0 := fun l ↦ by
      rw [layB_lower4_kw]; exact hA_reg
    have hcrossA : ∀ (η : Vertex 5 → K) (i j : Fin 5),
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (pderiv top4V Q) =
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (pderiv top4V Q) :=
      fun η i j ↦ off_series_cross hMA hcross (layB x₀ x₁ x₂ u)
        (fun l hl ↦ absurd hl (hreg_l l)) η (fun l hl ↦ absurd hl (hreg_l l)) i j
    set U := topProfile x₁ x₂ u (fun _ ↦ 0) 0
    set PB := restrictW23 (shiftPolyBT U (killVarBT top4V Q))
    have hPB_str := wPart_PB_structure hMA hB_Wlow x₁ x₂ u
    have hPB_w4_ne : wPart 4 PB ≠ 0 := by
      intro h0
      have hd_12u := hF_imp x₁ x₂ u hF_12u
      rcases hd_12u with hd1 | hd2
      · have hev := congrArg (eval (vec23 0 ![1, 1, 0, 0])) h0
        rw [map_zero, hPB_str.2.2.2.2.2] at hev; simp [topBForm] at hev; exact hd1 hev
      · have hev := congrArg (eval (vec23 0 ![1, 0, 1, 0])) h0
        rw [map_zero, hPB_str.2.2.2.2.2] at hev; simp [topBForm] at hev; exact hd2 hev
    -- Pick the minimum `k_B ∈ {2, 3, 4}` with `wPart k_B PB ≠ 0`!
    have hex_kB : ∃ k_B : ℕ, (k_B = 2 ∨ k_B = 3 ∨ k_B = 4) ∧ (∀ r < k_B, wPart r PB = 0) ∧ wPart k_B PB ≠ 0 := by
      by_cases h2 : wPart 2 PB ≠ 0
      · exact ⟨2, Or.inl rfl, fun r hr ↦ by rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl; exact hPB_str.1; exact hPB_str.2.1, h2⟩
      · push Not at h2
        by_cases h3 : wPart 3 PB ≠ 0
        · exact ⟨3, Or.inr (Or.inl rfl), fun r hr ↦ by
            rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
            · exact hPB_str.1
            · exact hPB_str.2.1
            · exact h2, h3⟩
        · push Not at h3
          exact ⟨4, Or.inr (Or.inr rfl), fun r hr ↦ by
            rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
            · exact hPB_str.1
            · exact hPB_str.2.1
            · exact h2
            · exact h3, hPB_w4_ne⟩
    obtain ⟨k_B, hkB_mem, hPB_lt, hPB_ne⟩ := hex_kB
    have hA_ma : IsMultiAffine (pderiv top4V Q) := fun v ↦ (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)
    have hA_top : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    have hA_w0 : wPart 0 (restrictW23 (shiftPolyBT U (pderiv top4V Q))) = 0 := by
      ext s; rw [coeff_wPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hs
      · by_contra hne
        have hsp : s ∈ (restrictW23 (shiftPolyBT U (pderiv top4V Q))).support := mem_support_iff.mpr hne
        have hs0 : s = 0 := Finsupp.ext fun v ↦ by
          by_contra hv; have hpos : 0 < s v := Nat.pos_of_ne_zero hv
          rcases support_restrictW23_only_w23 _ hsp v (Finsupp.mem_support_iff.mpr hv) with hv2 | hv3
          · have hle : s v ≤ w2Deg s := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)
            unfold wDeg23 at hs; omega
          · have hle : s v ≤ w3Deg s := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩)
            unfold wDeg23 at hs; omega
        subst hs0; apply hne
        have hce : (restrictW23 (shiftPolyBT U (pderiv top4V Q))).coeff 0 =
            eval 0 (restrictW23 (shiftPolyBT U (pderiv top4V Q))) := by rw [← constantCoeff_eq, MvPolynomial.eval_zero]
        rw [hce, eval_restrictW23]
        have hsh_ev0 (P : MvPolynomial (Vertex 4) K) : eval 0 (shiftPolyBT U P) = eval U P := by
          unfold shiftPolyBT
          induction P using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
          | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih, Pi.zero_apply, zero_add]
        have h00 : (fun v : Vertex 4 ↦ if Cube.weight v = 2 ∨ Cube.weight v = 3 then (0 : Vertex 4 → K) v else 0) = 0 := by funext v; simp
        rw [h00, hsh_ev0]; exact eval_A_U_eq_zero_of_cleared_kw hMA hα hβ hA1 x₁ x₂ u
      · rfl
    have hA_lt : ∀ r < k_B, wPart r (restrictW23 (shiftPolyBT U (pderiv top4V Q))) = 0 := by
      intro r hr
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        by_cases hr0 : r = 0
        · subst hr0; exact hA_w0
        · have hstep := wPart_step_zero_or_prop_all hMA hB_Wlow hA_ma hA_top hA_reg
            (hF_imp x₀ x₁ x₂ hF_012) (hF_imp x₁ x₂ u hF_12u) hkB_mem hPB_lt hPB_ne hcrossA (fun q hq ↦ ih q hq (by omega))
          simpa [show r ≠ k_B by omega] using hstep
    have hstep_kB := wPart_step_zero_or_prop_all hMA hB_Wlow hA_ma hA_top hA_reg
      (hF_imp x₀ x₁ x₂ hF_012) (hF_imp x₁ x₂ u hF_12u) hkB_mem hPB_lt hPB_ne hcrossA hA_lt
    simp only [↓reduceIte] at hstep_kB
    obtain ⟨c₀, hc₀⟩ := hstep_kB
    set R := pderiv top4V Q - MvPolynomial.C c₀ * killVarBT top4V Q
    have hR_ma : IsMultiAffine R := fun v ↦
      (degreeOf_sub_le v _ _).trans (max_le (hA_ma v)
        ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (degreeOf_killVarBT_le top4V v Q).trans (hMA v))))
    have hR_top : R.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le (le_of_eq hA_top)
        ((degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, degreeOf_killVarBT_self]))))
    have hcrossR : ∀ (η : Vertex 5 → K) (i j : Fin 5),
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) R =
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) R := fun η i j ↦ by
      simp only [R, eval₂_sub, eval₂_mul, eval₂_C]; linear_combination hcrossA η i j
    have hPR_eq : restrictW23 (shiftPolyBT U R) =
        restrictW23 (shiftPolyBT U (pderiv top4V Q)) - MvPolynomial.C c₀ * PB := by
      simp [R, PB, shiftPolyBT, restrictW23]
    have hR_le : ∀ r ≤ k_B, wPart r (restrictW23 (shiftPolyBT U R)) = 0 := by
      intro r hr; ext s
      rw [hPR_eq, coeff_wPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hs
      · rw [MvPolynomial.coeff_sub, coeff_C_mul]
        rcases lt_or_eq_of_le hr with hlt | rfl
        · have h1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) (hA_lt r hlt)
          have h2 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) (hPB_lt r hlt)
          rw [coeff_wPart, ite_eq_left hs, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1 h2
          rw [h1, h2, mul_zero, sub_zero]
        · have h1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) hc₀
          rw [coeff_wPart, ite_eq_left hs, coeff_C_mul, coeff_wPart, ite_eq_left hs] at h1
          linear_combination h1
      · rfl
    have hR_all : ∀ k : ℕ, wPart k (restrictW23 (shiftPolyBT U R)) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hle : k ≤ k_B
        · exact hR_le k hle
        · have hstep := wPart_step_zero_or_prop_all hMA hB_Wlow hR_ma hR_top hA_reg
            (hF_imp x₀ x₁ x₂ hF_012) (hF_imp x₁ x₂ u hF_12u) hkB_mem hPB_lt hPB_ne hcrossR ih
          simpa [show k ≠ k_B by omega] using hstep
    have hPR_zero : restrictW23 (shiftPolyBT U R) = 0 := eq_zero_of_all_wPart_eq_zero hR_all
    intro x₃
    have hev := congrArg (eval (vec23 0 (fun _ ↦ x₃))) hPR_zero
    rw [map_zero, eval_restrictW23] at hev
    have hsh_ev (v0 : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
        eval v0 (shiftPolyBT U P) = eval (fun v ↦ v0 v + U v) P := by
      unfold shiftPolyBT
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]
    rw [hsh_ev] at hev
    have hprof : (fun v ↦ (if Cube.weight v = 2 ∨ Cube.weight v = 3 then vec23 0 (fun _ ↦ x₃) v else 0) + U v) =
        topProfile x₁ x₂ u (fun _ ↦ x₃) 0 := by
      funext v; have hle := Cube.CountingCompletion.weight_le v
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
      rcases hcases with h | h | h | h | h <;> simp [U, vec23, topProfile, h]
    rw [hprof] at hev
    simp only [R, map_sub, map_mul, eval_C] at hev
    have hB0 : eval (topProfile x₁ x₂ u (fun _ ↦ x₃) 0) (killVarBT top4V Q) = 0 := by
      rw [topB_eq_topBForm_of_B_vanish_Wlow23 hMA hB_Wlow]
      have := topBForm_three_eq (eval ![x₁, x₂, u] (topBC1Poly Q)) (eval ![x₁, x₂, u] (topBC2Poly Q)) x₃ x₃ 0
      have harg : update (fun _ : Fin 4 ↦ x₃) 0 x₃ = fun _ ↦ x₃ := by funext i; fin_cases i <;> rfl
      rwa [harg] at this
    rw [hB0, mul_zero, sub_zero, eval_topProfile_A_eq_allDegA_kw hMA] at hev
    exact hev
  -- Derive `allDegAlpha Q = 0` from `hA_zero_open`, contradicting `hα`!
  have hopen_nz : F * g_nz * allDegAlpha Q ≠ 0 := mul_ne_zero (mul_ne_zero hF_nz hg_nz) hα
  apply hα; refine MvPolynomial.funext fun m ↦ ?_; rw [map_zero]
  let aSlice : MvPolynomial (Fin 3) K :=
    X 0 * eval₂ MvPolynomial.C (![X 1, X 2, MvPolynomial.C (m 2)] : Fin 3 → MvPolynomial (Fin 3) K) (allDegAlpha Q) +
    eval₂ MvPolynomial.C (![X 1, X 2, MvPolynomial.C (m 2)] : Fin 3 → MvPolynomial (Fin 3) K) (allDegGamma Q)
  have haSlice_eval (v : Fin 3 → K) : eval v aSlice = eval ![v 0, v 1, v 2, m 2] (allDegA Q) := by
    have hev_sub (P : MvPolynomial (Fin 3) K) :
        eval v (eval₂ MvPolynomial.C (![X 1, X 2, MvPolynomial.C (m 2)] : Fin 3 → MvPolynomial (Fin 3) K) P) =
          eval ![v 1, v 2, m 2] P := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p i ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]; congr 1; fin_cases i <;> simp
    have hsucc : ((![v 0, v 1, v 2, m 2] : Fin 4 → K) ∘ Fin.succ) = ![v 1, v 2, m 2] := by funext i; fin_cases i <;> rfl
    dsimp only [aSlice]; unfold allDegA
    simp only [map_add, map_mul, eval_X, eval_rename, hsucc, hev_sub, Matrix.cons_val_zero]; ring
  have haSlice0 : aSlice = 0 :=
    CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_nz fun v hv ↦ by
      rw [haSlice_eval]
      have hv_eq : (![v 0, v 1, v 2] : Fin 3 → K) = v := by funext i; fin_cases i <;> rfl
      exact hA_zero_open (v 0) (v 1) (v 2) (by rwa [hv_eq]) (m 2)
  have h1 := congrArg (eval ![1, m 0, m 1]) haSlice0
  have h0 := congrArg (eval ![0, m 0, m 1]) haSlice0
  rw [haSlice_eval, map_zero] at h1; rw [haSlice_eval, map_zero] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1 h0
  have hsucc1 : ((![(1 : K), m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
  have hsucc0 : ((![(0 : K), m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
  unfold allDegA at h1 h0
  simp only [map_add, map_mul, eval_X, eval_rename, hsucc1, hsucc0, Matrix.cons_val_zero,
    mul_one, mul_zero, zero_add] at h1 h0
  linear_combination h1 - h0

/-- **Unconditional Closure of `topB Q ≠ 0` under `S2GZeroNorm` (`[CharZero K]`):**
Eliminates the **entire** `topB Q ≠ 0` half of World II Subcase S2 + `G ≡ 0` (covering ALL
`killW3 B ≠ 0` and `killW3 B = 0`, all `k_B ∈ {2, 3, 4}`!) in pure-kernel Lean 4! -/
theorem false_of_topB_ne_zero_core [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hα : allDegAlpha Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hA1 : clearedA1 Q = 0)
    (hB_Wlow : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < 2,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (htopB : ∃ x₀ x₁ x₂ : K, ∃ y : Fin 4 → K,
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) ≠ 0) : False :=
  false_of_topB_ne_zero_core23 hC hα hβ hA1 (bVanishWlow23_of_homog hB_Wlow) htopB

/-- Link 2 with the five-field normalization bundle. -/
theorem false_of_topB_ne_zero23 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm23 Q)
    (htopB : ∃ x₀ x₁ x₂ : K, ∃ y : Fin 4 → K,
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) ≠ 0) : False :=
  false_of_topB_ne_zero_core23 hN.cand hN.alpha_ne hN.beta_eq hN.clearedA1_eq hN.B_vanish_Wlow23 htopB

/-- **Unconditional Closure of `topB ≠ 0` under `S2GZeroNorm Q` (`[CharZero K]`):** -/
theorem false_of_topB_ne_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm Q)
    (htopB : ∃ x₀ x₁ x₂ : K, ∃ y : Fin 4 → K,
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) ≠ 0) : False :=
  false_of_topB_ne_zero23 hN.to23 htopB

end

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
